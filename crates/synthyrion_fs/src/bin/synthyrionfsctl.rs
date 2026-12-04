// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrionfsctl` -- host-side tool for SYNTHYRIONFS disk IMAGE FILES (never a device: it refuses anything that is
//! not a regular file). Used by the QEMU proofs to provision a disk before the guest boots and to read it
//! back after the guest is killed, so "the file survived the restart" is checked by a second, independent
//! reader of the bytes on disk and not only by the guest's own serial line.
//!
//! ```text
//! synthyrionfsctl mkimage <img> <mib> [--marker] [--partition]   blank image; --marker stamps the format-me marker,
//!                                                          --partition puts it inside an MBR 0xDA partition
//!                                                          that starts at sector 2048 behind a FAT boot entry
//! synthyrionfsctl format  <img>                                  format now (host provisioning)
//! synthyrionfsctl info    <img>                                  generation, free blocks, snapshots, bad blocks
//! synthyrionfsctl ls      <img> [path]
//! synthyrionfsctl cat     <img> <path>
//! synthyrionfsctl put     <img> <path> <hostfile>
//! synthyrionfsctl fsck    <img>                                  scrub every reachable block against its SHA-512
//! synthyrionfsctl snapshot <img> <label>
//! synthyrionfsctl flipbyte <img> <path> <offset>                 corrupt one byte of a file's data block ON DISK
//!                                                          (for the integrity proof; not a filesystem op)
//! ```

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::process::ExitCode;

use synthyrion_fs::format::{FsErr, KIND_DIR, KIND_FILE};
use synthyrion_fs::mount::{locate, Located, SubDisk, FORMAT_MARKER};
use synthyrion_fs::volume::DiskVolume;
use synthyrion_storage::partition::Region;
use synthyrion_storage::BlockDevice;

struct FileDisk {
    f: RefCell<File>,
    sectors: u64,
}

impl FileDisk {
    fn open(path: &str) -> Result<FileDisk, String> {
        let meta = std::fs::metadata(path).map_err(|e| format!("{path}: {e}"))?;
        if !meta.is_file() {
            return Err(format!("{path}: not a regular file -- synthyrionfsctl only works on disk image files"));
        }
        let f = OpenOptions::new().read(true).write(true).open(path).map_err(|e| format!("{path}: {e}"))?;
        Ok(FileDisk { f: RefCell::new(f), sectors: meta.len() / 512 })
    }
}

impl BlockDevice for FileDisk {
    fn sector_size(&self) -> usize {
        512
    }
    fn sector_count(&self) -> u64 {
        self.sectors
    }
    fn read_sector(&self, lba: u64, buf: &mut [u8]) -> bool {
        if lba >= self.sectors || buf.len() < 512 {
            return false;
        }
        let mut f = self.f.borrow_mut();
        f.seek(SeekFrom::Start(lba * 512)).is_ok() && f.read_exact(&mut buf[..512]).is_ok()
    }
    fn write_sector(&mut self, lba: u64, buf: &[u8]) -> bool {
        if lba >= self.sectors || buf.len() < 512 {
            return false;
        }
        let mut f = self.f.borrow_mut();
        f.seek(SeekFrom::Start(lba * 512)).is_ok() && f.write_all(&buf[..512]).is_ok()
    }
    fn flush(&mut self) -> bool {
        self.f.borrow_mut().sync_data().is_ok()
    }
}

type Vol = DiskVolume<SubDisk<FileDisk>>;

/// This run's volume authority: 64 bytes from the first-party hardware CSPRNG, drawn once per process. It only seals the capabilities this process mints (nothing on disk depends on it), so a
/// fresh secret per run is correct; a compiled-in constant would be a key every copy of this tool shares.
fn run_secret() -> Result<[u8; 64], String> {
    static S: std::sync::OnceLock<[u8; 64]> = std::sync::OnceLock::new();
    if let Some(s) = S.get() {
        return Ok(*s);
    }
    let mut rng = synthyrion_csprng::Csprng::from_hardware().map_err(|e| format!("no hardware entropy for the volume authority: {e:?}"))?;
    let mut out = [0u8; 64];
    out[..32].copy_from_slice(&rng.draw32());
    out[32..].copy_from_slice(&rng.draw32());
    Ok(*S.get_or_init(|| out))
}

fn open_vol(img: &str) -> Result<(Vol, synthyrion_fs::SealedCap), String> {
    let d = FileDisk::open(img)?;
    let r = match locate(&d) {
        Located::Synthyrionfs(r) => r,
        Located::BlankToFormat(_) => return Err(format!("{img}: blank (marked for format), not yet formatted")),
        Located::NotOurs => return Err(format!("{img}: not an SYNTHYRIONFS image")),
    };
    let sub = SubDisk::new(d, r).ok_or("region outside image")?;
    DiskVolume::mount(sub, run_secret()?).map_err(|e| format!("mount: {e:?}"))
}

fn mbr_with_partition(total_sectors: u64) -> Vec<u8> {
    let mut s = vec![0u8; 512];
    let start = 2048u32;
    s[446 + 4] = 0x0C;
    s[446 + 8..446 + 12].copy_from_slice(&1u32.to_le_bytes());
    s[446 + 12..446 + 16].copy_from_slice(&(start - 1).to_le_bytes());
    s[462 + 4] = 0xDA;
    s[462 + 8..462 + 12].copy_from_slice(&start.to_le_bytes());
    s[462 + 12..462 + 16].copy_from_slice(&((total_sectors as u32) - start).to_le_bytes());
    s[510] = 0x55;
    s[511] = 0xAA;
    s
}

fn run(args: &[String]) -> Result<(), String> {
    let cmd = args.get(1).map(String::as_str).ok_or("usage: synthyrionfsctl <cmd> ... (see the file header)")?;
    let img = args.get(2).map(String::as_str).ok_or("missing image path")?;
    match cmd {
        "mkimage" => {
            let mib: u64 = args.get(3).and_then(|s| s.parse().ok()).ok_or("mkimage <img> <mib>")?;
            if std::path::Path::new(img).exists() {
                return Err(format!("{img} exists; refusing to overwrite"));
            }
            let mut f = File::create(img).map_err(|e| e.to_string())?;
            f.set_len(mib * 1024 * 1024).map_err(|e| e.to_string())?;
            let total = mib * 2048;
            let marker = args.iter().any(|a| a == "--marker" || a == "--partition");
            let part = args.iter().any(|a| a == "--partition");
            if part {
                f.write_all(&mbr_with_partition(total)).map_err(|e| e.to_string())?;
                // a recognisable pattern in the boot partition so the proof can show it was not touched
                f.seek(SeekFrom::Start(512)).map_err(|e| e.to_string())?;
                let pat = vec![0xB0u8; 512 * 2047];
                f.write_all(&pat).map_err(|e| e.to_string())?;
            }
            if marker {
                let at = if part { 2048u64 * 512 } else { 0 };
                f.seek(SeekFrom::Start(at)).map_err(|e| e.to_string())?;
                f.write_all(FORMAT_MARKER).map_err(|e| e.to_string())?;
            }
            println!("created {img} ({mib} MiB){}{}", if part { " with MBR 0xDA partition at sector 2048" } else { "" }, if marker { " + format marker" } else { "" });
            Ok(())
        }
        "format" => {
            let d = FileDisk::open(img)?;
            let r = match locate(&d) {
                Located::BlankToFormat(r) => r,
                Located::Synthyrionfs(_) => return Err("already an SYNTHYRIONFS; refusing to reformat".into()),
                Located::NotOurs => return Err("not blank-and-marked; refusing to format".into()),
            };
            let sub = SubDisk::new(d, r).ok_or("region outside image")?;
            let (v, root) = DiskVolume::format(sub, run_secret()?).map_err(|e| format!("{e:?}"))?;
            let _ = (v, root);
            println!("formatted {img} region start={} sectors={}", r.start, r.count);
            Ok(())
        }
        "info" => {
            let (v, root) = open_vol(img)?;
            println!("generation={} free_blocks={} snapshots={:?} bad_blocks={:?}", v.generation(), v.free_blocks(), v.snapshots(), v.bad_blocks());
            let _ = root;
            Ok(())
        }
        "ls" => {
            let (v, root) = open_vol(img)?;
            let path = args.get(3).map(String::as_str).unwrap_or("");
            let (dir, k) = v.resolve(&root, path).map_err(|e| format!("{e:?}"))?;
            if k != KIND_DIR {
                return Err("not a directory".into());
            }
            for e in v.list(&dir).map_err(|e| format!("{e:?}"))? {
                let size = v.lookup(&dir, &e.name).and_then(|(c, _)| v.stat(&c)).map(|s| s.size).unwrap_or(0);
                println!("{} {:>10} {}", if e.kind == KIND_DIR { "d" } else { "-" }, size, e.name);
            }
            Ok(())
        }
        "cat" => {
            let (v, root) = open_vol(img)?;
            let path = args.get(3).ok_or("cat <img> <path>")?;
            let (f, k) = v.resolve(&root, path).map_err(|e| format!("{path}: {e:?}"))?;
            if k != KIND_FILE {
                return Err("not a file".into());
            }
            let b = v.read_all(&f).map_err(|e| format!("{e:?}"))?;
            std::io::stdout().write_all(&b).map_err(|e| e.to_string())
        }
        "put" => {
            let (mut v, root) = open_vol(img)?;
            let path = args.get(3).ok_or("put <img> <path> <hostfile>")?;
            let data = std::fs::read(args.get(4).ok_or("put <img> <path> <hostfile>")?).map_err(|e| e.to_string())?;
            let cap = match v.resolve(&root, path) {
                Ok((c, KIND_FILE)) => c,
                Err(FsErr::NotFound) => v.create_path(&root, path, KIND_FILE).map_err(|e| format!("{e:?}"))?,
                Ok(_) => return Err("not a file".into()),
                Err(e) => return Err(format!("{e:?}")),
            };
            v.replace(&cap, &data).map_err(|e| format!("{e:?}"))?;
            println!("put {path} ({} bytes) gen={}", data.len(), v.generation());
            Ok(())
        }
        "fsck" => {
            let (v, root) = open_vol(img)?;
            let rep = v.scrub(&root).map_err(|e| format!("{e:?}"))?;
            println!("fsck: gen={} nodes={} data_blocks={} bad={:?}", v.generation(), rep.nodes, rep.data_blocks, rep.bad);
            if rep.bad.is_empty() {
                Ok(())
            } else {
                Err(format!("{} corrupt block(s)", rep.bad.len()))
            }
        }
        "snapshot" => {
            let (mut v, root) = open_vol(img)?;
            let id = v.snapshot_create(&root, args.get(3).map(String::as_bytes).unwrap_or(b"snap")).map_err(|e| format!("{e:?}"))?;
            println!("snapshot {id} gen={}", v.generation());
            Ok(())
        }
        "flipbyte" => {
            // Corrupt one byte inside the DATA block that holds `offset` of `path`, on disk, bypassing the
            // filesystem. Finds the block by walking the file's first data pointer through the store API.
            let (v, root) = open_vol(img)?;
            let path = args.get(3).ok_or("flipbyte <img> <path> <offset>")?;
            let off: u64 = args.get(4).and_then(|s| s.parse().ok()).ok_or("offset")?;
            let (f, _) = v.resolve(&root, path).map_err(|e| format!("{e:?}"))?;
            let lba = v.data_block_of(&f, off / 4096).map_err(|e| format!("{e:?}"))?;
            drop(v);
            let d = FileDisk::open(img)?;
            let region = match locate(&d) {
                Located::Synthyrionfs(r) => r,
                _ => return Err("not synthyrionfs".into()),
            };
            let abs_sector = region.start + lba * 8 + (off % 4096) / 512;
            let mut d = d;
            let mut sec = vec![0u8; 512];
            if !d.read_sector(abs_sector, &mut sec) {
                return Err("read".into());
            }
            sec[(off % 512) as usize] ^= 0x01;
            if !d.write_sector(abs_sector, &sec) || !d.flush() {
                return Err("write".into());
            }
            println!("flipped one bit at file offset {off} (block {lba}, sector {abs_sector})");
            Ok(())
        }
        other => Err(format!("unknown command {other}")),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("synthyrionfsctl: {e}");
            ExitCode::from(2)
        }
    }
}

#[allow(dead_code)]
fn _region_used(_: Region) {}
