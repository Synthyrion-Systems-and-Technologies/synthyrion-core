// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
#![forbid(unsafe_code)]
//! `synthyrion_sigcheck`: verifies a release file against the Synthyrion release key.
//! usage: synthyrion_sigcheck --anchor synthyrion_release_anchor.bin <file>...   (reads <file>.sig)

use synthyrion_crypto as crypto;
use synthyrion_mldsa as mldsa;

// Shared by the exported verifier (`synthyrion_verify`) and the internal signer's self-check: ONE definition of what
// is signed and of what a valid signature file is. Expects `mldsa` and `crypto` to be in scope as aliases for the
// ML-DSA-87 and SHA-512 crates.

/// Domain separation: this key also signs other things; a release signature is only valid under this context.
pub const CTX: &[u8] = b"SYNTHYRION-RELEASE-SIGN-1";
pub const MAGIC: &str = "SYNTHYRION-SIG-1";

pub fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

pub fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len() / 2);
    for i in (0..b.len()).step_by(2) {
        let h = (b[i] as char).to_digit(16)?;
        let l = (b[i + 1] as char).to_digit(16)?;
        out.push((h * 16 + l) as u8);
    }
    Some(out)
}

/// The exact bytes that are signed for a file with this digest and size.
pub fn message(digest: &[u8; 64], size: u64) -> Vec<u8> {
    let mut m = Vec::with_capacity(MAGIC.len() + 64 + 8);
    m.extend_from_slice(MAGIC.as_bytes());
    m.extend_from_slice(digest);
    m.extend_from_slice(&size.to_le_bytes());
    m
}

pub fn render(digest: &[u8; 64], size: u64, pk: &[u8], sig: &[u8]) -> String {
    format!("{MAGIC}\nsha512 {}\nsize {size}\npubkey_sha512 {}\nsig {}\n", hex(digest), hex(&crypto::sha512::sha512(pk)), hex(sig))
}

pub struct Sidecar {
    pub digest: Vec<u8>,
    pub size: u64,
    pub pk_fp: Vec<u8>,
    pub sig: Vec<u8>,
}

/// Strict: exactly these five lines, in this order, nothing else.
pub fn parse(text: &str) -> Result<Sidecar, String> {
    let mut it = text.split('\n');
    if it.next() != Some(MAGIC) {
        return Err(format!("not a {MAGIC} signature file"));
    }
    let mut field = |name: &str| -> Result<String, String> {
        let l = it.next().ok_or_else(|| format!("missing {name} line"))?;
        l.strip_prefix(&format!("{name} ")).map(str::to_string).ok_or_else(|| format!("expected {name} line"))
    };
    let digest = unhex(&field("sha512")?).ok_or("bad sha512 hex")?;
    let size = field("size")?.parse::<u64>().map_err(|_| "bad size".to_string())?;
    let pk_fp = unhex(&field("pubkey_sha512")?).ok_or("bad pubkey_sha512 hex")?;
    let sig = unhex(&field("sig")?).ok_or("bad sig hex")?;
    if it.next() != Some("") || it.next().is_some() {
        return Err("trailing data after the sig line".into());
    }
    if digest.len() != 64 || pk_fp.len() != 64 || sig.len() != mldsa::SIG_LEN {
        return Err("a field has the wrong length".into());
    }
    Ok(Sidecar { digest, size, pk_fp, sig })
}

pub enum Verdict {
    Accept,
    Refused(String),
}

/// The whole decision as a function of its facts: the file's bytes, the signature file's text, the trusted key.
pub fn verdict(file: &[u8], sig_text: &str, anchor_pk: &[u8]) -> Verdict {
    let sc = match parse(sig_text) {
        Ok(s) => s,
        Err(e) => return Verdict::Refused(format!("signature file: {e}")),
    };
    if sc.pk_fp != crypto::sha512::sha512(anchor_pk) {
        return Verdict::Refused("the signature names a different key than the trusted release key".into());
    }
    let digest = crypto::sha512::sha512(file);
    if sc.size != file.len() as u64 {
        return Verdict::Refused(format!("size {} differs from the signed size {}", file.len(), sc.size));
    }
    if sc.digest != digest {
        return Verdict::Refused("SHA-512 of the file differs from the signed SHA-512 (the bytes changed)".into());
    }
    if !mldsa::verify(anchor_pk, &message(&digest, sc.size), CTX, &sc.sig) {
        return Verdict::Refused("ML-DSA-87 signature does not verify under the release key".into());
    }
    Verdict::Accept
}


fn sig_path(p: &std::path::Path) -> std::path::PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(".sig");
    std::path::PathBuf::from(s)
}

fn main() {
    // usage: synthyrion_verify --anchor <synthyrion_release_anchor.bin> <file>...
    let args: Vec<String> = std::env::args().skip(1).collect();
    let anchor_path = match args.iter().position(|a| a == "--anchor").and_then(|i| args.get(i + 1)) {
        Some(p) => p.clone(),
        None => {
            eprintln!("usage: synthyrion_verify --anchor <synthyrion_release_anchor.bin> <file>...");
            std::process::exit(2);
        }
    };
    let anchor = match std::fs::read(&anchor_path) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("cannot read {anchor_path}: {e}");
            std::process::exit(2);
        }
    };
    println!("release key SHA-512: {}", hex(&crypto::sha512::sha512(&anchor)));
    let mut files = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--anchor" {
            i += 2;
        } else {
            files.push(args[i].clone());
            i += 1;
        }
    }
    if files.is_empty() {
        eprintln!("no files to verify");
        std::process::exit(2);
    }
    let mut refused = 0;
    for f in &files {
        let data = match std::fs::read(f) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("cannot read {f}: {e}");
                std::process::exit(2);
            }
        };
        let sc = std::fs::read_to_string(sig_path(std::path::Path::new(f))).unwrap_or_default();
        match verdict(&data, &sc, &anchor) {
            Verdict::Accept => println!("ACCEPT  {f}"),
            Verdict::Refused(why) => {
                println!("REFUSED {f}: {why}");
                refused += 1;
            }
        }
    }
    std::process::exit(if refused > 0 { 3 } else { 0 });
}
