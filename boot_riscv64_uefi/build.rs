// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! Makes the loader compile with a bare `cargo check`/`cargo build` (the Forge gate runs exactly that, from this directory, with no environment prepared).
//!
//! `SYNTHYRION_RV64_IMAGE`, when set, names the flat kernel binary to embed (`rv_uefi_proof.py` sets it; it is `llvm-objcopy -O binary boot_riscv64`); it is copied to
//! `$OUT_DIR/kernel.bin`. When it is NOT set an EMPTY placeholder is written instead and the loader REFUSES to boot ("no kernel image embedded"), so a build made without a
//! kernel can never start garbage. The assembler reads the file through `.incbin`, so the path is exported with forward slashes as `SYNTHYRION_RV64_KERNEL_BIN`.
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=SYNTHYRION_RV64_IMAGE");
    println!("cargo:rerun-if-changed=link.ld");
    let out = PathBuf::from(env::var("OUT_DIR").expect("cargo sets OUT_DIR")).join("kernel.bin");
    match env::var("SYNTHYRION_RV64_IMAGE") {
        Ok(p) if !p.is_empty() => {
            println!("cargo:rerun-if-changed={p}");
            fs::copy(&p, &out).unwrap_or_else(|e| panic!("SYNTHYRION_RV64_IMAGE={p} cannot be read: {e}"));
        }
        _ => fs::write(&out, []).expect("write the empty placeholder image"),
    }
    println!("cargo:rustc-env=SYNTHYRION_RV64_KERNEL_BIN={}", out.display().to_string().replace('\\', "/"));
}
