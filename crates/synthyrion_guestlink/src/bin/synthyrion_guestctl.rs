// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! `synthyrion_guestctl <tcp HOST:PORT | path> <hello|abi|calls|ping|signed|signed-tampered|signed-unsigned|signed-replay|signed-wrongkey> [command words]`: the reference host-side client of the guest-link protocol. Connect to the host end of a guest's virtio-console
//! port (QEMU: `-device virtio-serial -chardev socket,id=g,host=127.0.0.1,port=4555,server=on,wait=off -device virtserialport,chardev=g,name=synthyrion.guest.0`) or to a pipe/pty path.
#![forbid(unsafe_code)]
use synthyrion_guestlink::client::{Client, ClientError};
use std::io::{Read, Write};

struct Duplex<R: Read, W: Write>(R, W);
impl<R: Read, W: Write> Read for Duplex<R, W> {
    fn read(&mut self, b: &mut [u8]) -> std::io::Result<usize> {
        self.0.read(b)
    }
}
impl<R: Read, W: Write> Write for Duplex<R, W> {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.1.write(b)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.1.flush()
    }
}

/// The signing seed (32 bytes, hex) from `SYNTHYRION_GUESTCTL_SEED`: the owner key in a real deployment, the PUBLIC proof seed in a proof run.
#[cfg(feature = "remotecmd")]
fn seed_from_env(var: &str) -> Option<[u8; 32]> {
    let h = std::env::var(var).ok()?;
    if h.len() != 64 || !h.is_ascii() {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, o) in out.iter_mut().enumerate() {
        *o = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

#[cfg(feature = "remotecmd")]
fn show(r: &synthyrion_guestlink::client::CmdReply) {
    use synthyrion_guestlink::client::CmdReply;
    match r {
        CmdReply::Output(o) => println!("COMMAND-OUTPUT {}", String::from_utf8_lossy(o)),
        CmdReply::Refused { code, reason } => println!("COMMAND-REFUSED code={code} reason={reason}"),
        CmdReply::Staged => println!("COMMAND-STAGED"),
    }
}

/// `signed*`: the signed-command exchange. `signed` = as signed; `signed-tampered` = signed over one command, a different last byte sent; `signed-unsigned` = no signature chunks;
/// `signed-replay` = send a valid exchange, then send the SAME recorded packets again (the box has retired the challenge); `signed-wrongkey` = signed by a key the box does not trust
/// (seed from `SYNTHYRION_GUESTCTL_WRONG_SEED`).
#[cfg(feature = "remotecmd")]
fn signed<T: Read + Write>(c: &mut Client<T>, cmd: &str, rest: &[String]) -> Result<(), ClientError> {
    use synthyrion_guestlink::client::Damage;
    let words = rest.join(" ");
    if words.is_empty() {
        eprintln!("usage: ... {cmd} <command words>");
        std::process::exit(2);
    }
    let var = if cmd == "signed-wrongkey" { "SYNTHYRION_GUESTCTL_WRONG_SEED" } else { "SYNTHYRION_GUESTCTL_SEED" };
    let Some(seed) = seed_from_env(var) else {
        eprintln!("{var} must be 64 hex digits (a 32-byte ML-DSA seed)");
        std::process::exit(2);
    };
    let (_pk, sk) = synthyrion_mldsa::keygen_internal(&seed);
    let damage = match cmd {
        "signed-tampered" => Damage::TamperedCommand,
        "signed-unsigned" => Damage::Unsigned,
        _ => Damage::None,
    };
    if cmd == "signed-replay" {
        let ch = c.challenge()?;
        let packets = Client::<T>::prepare_signed(ch, &sk, words.as_bytes(), Damage::None).ok_or(ClientError::Malformed)?;
        print!("first:  ");
        show(&c.run_packets(&packets)?);
        print!("replay: ");
        show(&c.run_packets(&packets)?);
        return Ok(());
    }
    show(&c.signed_command(&sk, words.as_bytes(), damage)?);
    Ok(())
}

fn run<T: Read + Write>(io: T, cmd: &str, rest: &[String]) -> Result<(), ClientError> {
    let mut c = Client::new(io);
    let h = c.hello()?;
    println!("guest ABI {}.{}, table id {:016x} ({})", h.abi.0, h.abi.1, h.table_id, if h.same_table { "same table as this client" } else { "DIFFERENT table from this client" });
    match cmd {
        "hello" => {}
        "ping" => println!("pong {:?}", c.ping(b"synt")?),
        "abi" => {
            let (abi, id, n) = c.abi_info()?;
            println!("ABI {}.{}, {} calls, table id {:016x}", abi.0, abi.1, n, id);
        }
        "calls" => {
            for r in c.list_calls()? {
                println!("{:>6} {:>3} {} ({} args)", if r.gate == 1 { "kernel" } else { "domain" }, r.selector, r.name, r.argc);
            }
        }
        #[cfg(feature = "remotecmd")]
        c2 if c2.starts_with("signed") => signed(&mut c, c2, rest)?,
        other => eprintln!("unknown command {other}"),
    }
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() < 2 {
        eprintln!("usage: synthyrion_guestctl <tcp HOST:PORT | path> <hello|abi|calls|ping>");
        std::process::exit(2);
    }
    let (target, cmd, rest): (String, String, Vec<String>) =
        if a[0] == "tcp" && a.len() >= 3 { (format!("tcp:{}", a[1]), a[2].clone(), a[3..].to_vec()) } else { (a[0].clone(), a[1].clone(), a[2..].to_vec()) };
    let r = if let Some(addr) = target.strip_prefix("tcp:") {
        // synthyrion-sast: allow runtime-network -- this is a HOST-SIDE command-line client whose whole purpose is to connect to the address the operator typed (the host end of a guest console port); it is not library code and the address is never hard-coded
        match std::net::TcpStream::connect(addr) {
            Ok(s) => run(s, &cmd, &rest),
            Err(e) => Err(ClientError::Io(e)),
        }
    } else {
        match std::fs::OpenOptions::new().read(true).write(true).open(&target) {
            Ok(f) => match f.try_clone() {
                Ok(f2) => run(Duplex(f, f2), &cmd, &rest),
                Err(e) => Err(ClientError::Io(e)),
            },
            Err(e) => Err(ClientError::Io(e)),
        }
    };
    if let Err(e) = r {
        eprintln!("synthyrion_guestctl: {e:?}");
        std::process::exit(1);
    }
}
