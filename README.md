<p align="center"><img src="brand/company-horizontal-960.jpg" alt="Synthyrion Systems and Technologies" width="600"></p>

# Synthyrion Core L5

> ## Licence first
> Synthyrion Core L5 is **source-available under the Synthyrion Core L5 Source-Available Community and Commercial Dual-Threshold License, version 2.6** (the file [LICENSE](LICENSE) at the root of this repository). **It is not an open-source licence and it is not the GNU General Public License.** Read it before you read, build, copy, modify or redistribute anything here. By downloading, copying, compiling, executing or otherwise using the Software you agree to be bound by it. The controlling text is the one posted at **https://synthyrion.com/legal/licence.html**.
>
> **Signed binaries (the bootable images) are not in this repository.** Download them from **https://synthyrion.com/core/downloads.html** and verify them with the `.sig` files and the release key digest (see "Verify a download" below).

Synthyrion Core L5 is a capability-based microkernel written in Rust, from Synthyrion Systems and Technologies. Release **1.0.0** is published for four architectures: **x86-64, AArch64, AArch32 and RISC-V 64**. Each architecture has its own signed package, and each package was booted to its own pass verdict before it was published (details and limits below).

> **Status, plainly.** Synthyrion Core L5 has **no safety, security or government certification**, **no whole-kernel functional-correctness proof** and is **not FIPS 140-3 validated**. Every claim carries the strength of its evidence: tested, bounded, panic-free or functionally proven; on a host, in a virtual machine, or on hardware. Synthyrion makes every reasonable effort to prevent failures and attacks and to fix the kernel promptly if it is found to be broken or compromised; it does not promise that the software is error-free, uninterrupted or secure against every attack (sections 8 and 9 of the licence state this in full).

## What this repository is

The clean **source export of release 1.0.0**: the kernel core crates and their tests, the proofs folder, the loader crates, the boot kernels for the four architectures, the C header of the syscall ABI, and the `synthyrion_sigcheck` signature verifier, together with the public documentation. The source is exactly the archive `synthyrion-core-l5-1.0.0-source.zip` that ships inside the signed release packages (its signature was verified before this repository was staged). Every source file carries the L5 licence header. There is no project history here: this is a clean export.

Documentation files added around the source: this README, [SECURITY.md](SECURITY.md), [CHANGELOG.md](CHANGELOG.md), `docs/` (architecture, status pages, kernel-interface reference), `brand/`, and `.gitattributes` (it keeps every file byte-for-byte, so the licence stays byte-identical on every platform).

**Not in this repository:** boot images, `.efi` loaders, disk images, signatures or any compiled binary (those are release assets and downloads); keys; private data.

## Verify a download

1. Download the package for your architecture from https://synthyrion.com/core/downloads.html. Check its SHA-512 against the sum published next to the download.
2. Every file in a package has a detached signature `<file>.sig`: ML-DSA-87 (FIPS 204) over the SHA-512 of the file, context `SYNTHYRION-RELEASE-SIGN-1`. The public key is `synthyrion_release_anchor.bin`. Compare **its SHA-512 with the release key digest below and with the one published on synthyrion.com**, not only with the copy in the package.
3. To check with a verifier you build yourself from this repository: `cd tools/synthyrion_sigcheck && cargo build --release --locked --offline` (no third-party crates), then `synthyrion_sigcheck --anchor synthyrion_release_anchor.bin <file>`. It first prints `release key SHA-512: <digest>` (compare it with the digest below) and then ACCEPT or REFUSED per file. A copy of the anchor is in `fixtures/synthyrion_release_anchor.bin`.

Release key SHA-512: `8f953d3e91caf5d8e316134dfa5f1d1e7cad744a4b02afaa22e0f0f084fcdcd81e445c646982f1f6fa9d1cad635f9c5a67c2187fde66129122c1a9ee0f1ec5b1`

## What release 1.0.0 is, and what was run

Release 1.0.0 is a **boot self-test and verdict image** for each architecture: a UEFI loader that carries the kernel, boots, runs the kernel's own checks and prints a verdict on the serial line. It is not an operating system you can work in; the image has no desktop, network or storage.

- **x86-64:** booted under QEMU with KVM and OVMF from the raw, qcow2, VHDX and VMDK forms of the disk to `SYNTHYRION RELEASE SELFTEST PASS`; three planted bad images (a corrupted loader, a stub loader, a blank disk) do not boot. Virtual-machine evidence. A Hyper-V Generation 2 boot of the VHDX and a VMware or VirtualBox import of the VMDK/OVA have **not** been run.
- **AArch64, AArch32, RISC-V 64:** each package was booted under QEMU in software emulation, through the firmware's UEFI boot, to the kernel's own scenario sweep (112 of 112 scenarios, the `BOOT-OK` line printed, 0 lines with FAIL or PANIC). Emulation evidence, not hardware.
- **Host tests:** the exported source builds standalone from a clean directory and its kernel-core tests pass (4058 passed, 0 failed, 18 ignored: 4 read the original repository layout, which this export does not contain; 14 are long sweeps ignored by default), with 0 third-party crates.
- **Bare metal:** the packages carry no bare-metal boot record for these exact images. A virtual machine is not hardware. Hardware evidence, where it exists, is published at synthyrion.com with its strength.
- **Proofs:** there is no whole-kernel functional-correctness proof. The proof status per component is on https://synthyrion.com/core/proofs.html.

See [CHANGELOG.md](CHANGELOG.md) and [docs/status-features.md](docs/status-features.md).

## Documentation

Start at [docs/README.md](docs/README.md).

- [Architecture](docs/architecture.md)
- [Features, with honest status](docs/status-features.md)
- [Assurance goals and the strength of each claim](docs/status-assurance.md)
- [Platforms and evidence](docs/status-platforms.md)
- [Kernel interface reference](docs/README.md), and the interface documents shipped with the source: [docs/KERNEL_INTERFACE.md](docs/KERNEL_INTERFACE.md), [docs/KERNEL_INTERFACE_IPC.md](docs/KERNEL_INTERFACE_IPC.md)

The status pages in `docs/` are snapshots dated 2026-11-27 and say so at their top; the website is the current record.

## Cryptography

What the signed image links is SHA-512 and HMAC-SHA-512 (`synthyrion_kcrypto`): it contains no cipher and verifies no signature. What this source export also carries, **not linked into the signed image**: ML-DSA-87 (FIPS 204, used by `tools/synthyrion_sigcheck`); `synthyrion_crypto` (SHA-2, SHA-3/SHAKE, HMAC, a classical Ed25519 module that nothing outside tests calls, and ChaCha20 per RFC 8439 with an HMAC-SHA-512 encrypt-then-MAC AEAD); the two components that use ChaCha20, the key vault (`keyvault`) and measured boot (`measured_boot`); and the crates `synthyrion_mlkem` (ML-KEM-1024, FIPS 203) and `synthyrion_kex` (a key exchange built on it), which are in the source tree but not in the loader's link closure. ChaCha20 has a 256-bit key, which is **below the project's own 512-bit symmetric floor**; both components that use it are scheduled for replacement. No AES, RSA or ECDSA. No hybrid schemes. No FIPS validation.

## Export

The Software contains encryption and is subject to the U.S. Export Administration Regulations (EAR). Its export classification is pending; until it is confirmed, treat it as ECCN 5D002. The licence (section 11) forbids transfer to embargoed countries and regions, to restricted parties, and for prohibited end uses. See https://synthyrion.com/legal/export.html.

## Licence summary

This summary is not a substitute for the text of [LICENSE](LICENSE).

- **Free** (Community) for personal, educational, research, evaluation and development use, and in production while your cumulative gross revenue from products using it is below US$100,000 **and** you run no more than 100 Active Devices (sections 3 and 4). Beyond that a paid licence is required, with a one-time evaluation allowance (section 4.7); pricing is on https://synthyrion.com.
- You may modify and redistribute only under the same licence, with notices and fingerprints intact, and only to people who accept the licence.
- **Export controls bind everyone who receives it** (section 11).
- Not certified for safety-critical use; no support obligation; efforts, not outcomes (sections 8 and 9).

Copyright 2026 Synthyrion Systems and Technologies. The documentation in this repository is published by Synthyrion for reading; the licence defines the Software to include its associated technical documentation, so copying it onward falls under the licence's redistribution terms.

## Security

Report vulnerabilities as described in [SECURITY.md](SECURITY.md).

## Contact

melissabgelfman@synthyrion.com

Synthyrion and Synthyrion Core L5 are trademarks of Synthyrion Systems and Technologies.
