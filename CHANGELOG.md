# Changelog

Releases are published at https://synthyrion.com. Each release is signed with ML-DSA-87; the release key digest is the same for every release below.

Release key SHA-512: `8f953d3e91caf5d8e316134dfa5f1d1e7cad744a4b02afaa22e0f0f084fcdcd81e445c646982f1f6fa9d1cad635f9c5a67c2187fde66129122c1a9ee0f1ec5b1`

## 1.0.0 (2026-12-04)

The first release of phase 1: one signed package for each of four architectures (x86-64, AArch64, AArch32, RISC-V 64), all built from the kernel source tag release-1.0.0 and signed with the same ML-DSA-87 release key. It supersedes the withdrawn 0.1.3 (which is not re-enabled). Licence: version 2.6.

| Architecture | Package SHA-512 | Boot evidence |
|---|---|---|
| x86-64 | `706c75d08cf3eb273f6b68319a73d4df5bb1af5664832ad812b964989a805f4054b7d7967b89b90e35a4cff7c2727318f617b124b6fccb6618658d7973e748bb` | QEMU with KVM and OVMF to the release self-test PASS from the raw, qcow2, VHDX and VMDK forms; three planted bad images do not boot. Virtual-machine evidence. |
| AArch64 | `25a5759ba8d3fdbdef2c7b7b63134bcbf91f344f6cb5255edba31a1cdfe3f778b6e117f680bf1333edfc2785fb47bbe4c0f0a4f1c54bf423d515cce671a7f938` | QEMU software emulation, UEFI boot, 112 of 112 scenarios, BOOT-OK, 0 FAIL or PANIC lines. Emulation evidence. |
| AArch32 | `8714fd2e3fc82de5fce94f55c8b074fbe18ffe6bb9afa6460d7922ac750860b7f6b580502c814c6315f56c183d8fca1afbdb7859b9eca1a77e28439b958496cb` | The same sweep: 112 of 112, BOOT-OK, 0 FAIL or PANIC lines. Emulation evidence. |
| RISC-V 64 | `c809f2c40258db1d2dd7e90590b93e3f2489369289f80e6932a21c1539e2f62afc71b0d6cb60575db03def1cb15d59a5ce90a5600e491cbe19831464ad200a78` | The same sweep: 112 of 112, BOOT-OK, 0 FAIL or PANIC lines. Emulation evidence. |

- Source export: this repository is that export (1,644 source files in the signed source archive, every file carrying the L5 licence header; no repository history). Kernel-core host tests: 4058 passed, 0 failed, 18 ignored (4 read the original repository layout, which the export does not contain; 14 are long sweeps ignored by default). 0 third-party crates.
- Not run: a Hyper-V Generation 2 boot of the VHDX; importing the VMDK/OVA into VMware or VirtualBox. Treat both as untested. A virtual machine is not hardware; the packages carry no bare-metal boot record for these exact images.
- Each image is a boot self-test and verdict image, not an operating system you can work in.
- There is no whole-kernel functional-correctness proof, no certification and no FIPS validation.
- Cryptography in the signed image: SHA-512 and HMAC-SHA-512 only. The source export also carries ML-DSA-87, SHA-2/SHA-3/SHAKE, HMAC, ChaCha20 with an HMAC-SHA-512 encrypt-then-MAC AEAD (below the project's 512-bit symmetric floor; scheduled for replacement), a classical Ed25519 module used only by tests, and the ML-KEM-1024 and key-exchange crates, none of which is linked into the signed image.
- Built from the tag release-1.0.0 (commit 66ea59d66e586f9d11a15abb1c4a1442e7304051). The x86-64 loader was built twice from clean directories and the two builds are byte-identical.

## History: status as of 2026-11-27 (before 1.0.0)

**No release was available at that date.** Release 0.1.3 was withdrawn on 2026-11-10 and the next version is being prepared. Four releases were published, all signed with the same ML-DSA-87 release key (dates are Pacific time, from the project's records; the website's downloads page carries the same table):

| Version | Went live | What happened to it |
|---|---|---|
| 0.1.0 | 2026-11-04, 00:05 (the first download) | Superseded by 0.1.1 the same day. |
| 0.1.1 | 2026-11-04, 12:15 | Its package README named an earlier licence version than its licence file and listed contact addresses that were not in use; the licence file (version 2.3) governed. Superseded by 0.1.2. |
| 0.1.2 | 2026-11-04, afternoon | README corrected. On 2026-11-05 the project found, by reading its code, that the source 0.1.2 was built from carries four isolation defects, fixed in 0.1.3. Superseded by 0.1.3. |
| 0.1.3 | 2026-11-09 | Fixes those four defects. Withdrawn on 2026-11-10 on the owners' instruction while the public package and pages were revised. |

The website's release notes (https://synthyrion.com/core/changelog.html) start at 0.1.2 and list the changes on the main line since 0.1.3, which are in no release. The entries for 0.1.0 and 0.1.1 below are kept as first published in this repository on 2026-11-04; the website is the current record where the two differ.

## 0.1.1 (2026-11-04)

The release self-test image for x86-64 UEFI, rebuilt from a newer kernel commit than 0.1.0 (feature rows moved; the per-row status and limits are in docs/status-features.md).

- Source export: 904 files. Kernel-core host tests: 1402 passed, 0 failed, 3 ignored. 0 third-party crates.
- Boot self-test: 104 kernel-gate rows with 513 individual checks, plus the boot-arm, gate, ring and boot-information scenes. Booted from the raw, qcow2, VHDX and VMDK forms under QEMU with KVM and OVMF. This is virtual-machine evidence, not hardware evidence. Three planted bad images (a corrupted loader, a stub loader, a blank disk) do not boot.
- Not run: a Hyper-V Generation 2 boot of the VHDX; importing the VMDK/OVA into VMware or VirtualBox. Treat both as untested.
- Package signature (ML-DSA-87) verified ACCEPT; a one-bit tampered copy is REFUSED.
- Package SHA-512: `506d2ceaf6efb1bdc799687f7e33e6edbab7de01f348191664565fa854a4bcfde3b9a8801b1e100b8eff6f885bbd231cf6173f696acea124a1ed6b79da8b8a16`
- Licence: version 2.3, unchanged.

## 0.1.0 (2026-11-04)

First public release: the release self-test image for x86-64 UEFI with the clean source export.

- Kernel-core host tests: 1265 passed, 0 failed, 1 ignored. 0 third-party crates.
- Boot self-test: 93 kernel-gate rows with 449 individual checks, plus the boot-arm, gate, ring and boot-information scenes (virtual-machine evidence).
- Licence: version 2.3.
- Superseded by 0.1.1.

## What is not in release 1.0.0

The 1.0.0 images are boot self-test and verdict images: no drivers, network stack, storage or desktop in the image. The kernel's validator rows are not all sealed. See docs/status-features.md and docs/status-assurance.md for the full picture (those pages are snapshots dated 2026-11-27; the website is the current record).
