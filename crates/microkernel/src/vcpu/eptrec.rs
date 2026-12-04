// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **AN EPT OBJECT'S KERNEL RECORD IS ONE WORD** (EPT-STATE-1, F6/F7 closure; the seL4 shape: an object's metadata is a word the kernel indexes, never a heap record). The EPT object's one charged
//! frame is its ROOT TABLE, all 512 entries of it, so the object's few facts have no spare word there. They are packed into the single `u64` `KernelH::epts` keeps per EPT id:
//!
//! ```text
//!  bits  0..44   the root table's FRAME NUMBER (the model address / 4096): `EPT_ROOT_FRAME_BITS` wide, so a root below 2^56 fits
//!  bit  44       the root came from the allocator (the legacy pre-seal creator): it goes back on destroy
//!  bits 45..47   the hardware family: 0 either, 1 Vmx, 2 Svm, 3 Arm
//! ```
//!
//! The fourth fact, the IO space bound to the guest as its device mirror, is NOT here: it is a word of the IO space's own record (`iospace/record.rs`, `W_GUEST`), so it cannot outlive the space.
//! A root that does not fit (not frame aligned, or at or above 2^56) is refused at creation (`pack` is `None`), never truncated.
//!
//! NO RUN-TIME SHIFT: a `<<` or `>>` by a non-literal amount carries an overflow assertion in the built MIR (a panic site the kernel-math census refuses, R1), so every field position is a CONST
//! item (evaluated at compile time) and the code only masks, compares, ORs and uses `checked_mul` by 4096 and `rotate_right` by 12.
use super::Backend;

/// Width of the root frame number field.
pub(crate) const EPT_ROOT_FRAME_BITS: u32 = 44;
/// The legacy flag's bit and the backend field's shift and width (named, and pinned by the const assertions below).
pub(crate) const EPT_LEGACY_BIT: u32 = EPT_ROOT_FRAME_BITS;
pub(crate) const EPT_BACKEND_SHIFT: u32 = EPT_ROOT_FRAME_BITS + 1;
pub(crate) const EPT_BACKEND_BITS: u32 = 2;
const _: () = assert!(EPT_BACKEND_SHIFT + EPT_BACKEND_BITS <= 64, "the three fields fit one word");
const _: () = assert!(EPT_ROOT_FRAME_BITS + 12 <= 64, "a root address is its frame number * 4096");

/// A frame is 4 KiB: the address of a frame number is `number * FRAME`.
const FRAME: u64 = 4096;
/// A frame number is the address rotated right by this many bits: for an address whose low `FRAME_SHIFT` bits are zero (checked first) a rotation IS the shift, and `rotate_right` carries no overflow assertion.
const FRAME_SHIFT: u32 = 12;
/// The low bits of a frame-aligned address (a const item: `FRAME - 1` in the function would carry an overflow assertion in the built MIR, a census R1 panic site).
const LOW_MASK: u64 = FRAME - 1;
const _: () = assert!(FRAME == 1u64 << FRAME_SHIFT, "a frame is 2^FRAME_SHIFT bytes");
/// The root frame number field, and the largest number it holds.
const FULL_ROOT_MASK: u64 = (1u64 << EPT_ROOT_FRAME_BITS) - 1;
/// The plant (`plant_ept_root_truncated`): the root field one bit too narrow, so the top bit of a large root frame number is lost on the way in.
#[cfg(not(feature = "plant_ept_root_truncated"))]
const ROOT_MASK: u64 = FULL_ROOT_MASK;
#[cfg(feature = "plant_ept_root_truncated")]
const ROOT_MASK: u64 = (1u64 << (EPT_ROOT_FRAME_BITS - 1)) - 1;
/// The legacy flag in place, and the four values of the backend field in place.
const LEGACY_MASK: u64 = 1u64 << EPT_LEGACY_BIT;
const BACKEND_MASK: u64 = 3u64 << EPT_BACKEND_SHIFT;
const VMX_BITS: u64 = 1u64 << EPT_BACKEND_SHIFT;
const SVM_BITS: u64 = 2u64 << EPT_BACKEND_SHIFT;
const ARM_BITS: u64 = 3u64 << EPT_BACKEND_SHIFT;

/// What the kernel knows of one EPT object.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))] // the derived `fmt` and `eq` are functions the WCET analyser would have to cost: test builds only
pub(crate) struct EptRec {
    /// The MODEL address of the root table's frame (4 KiB aligned).
    pub(crate) root: u64,
    pub(crate) legacy: bool,
    /// `None`: either backend may run under the space.
    pub(crate) backend: Option<Backend>,
}

/// The backend field of a backend, IN PLACE (every variant is named: a new family does not compile until it is given a value and the field is checked wide enough).
const fn backend_bits(b: Option<Backend>) -> u64 {
    match b {
        None => 0,
        Some(Backend::Vmx) => VMX_BITS,
        Some(Backend::Svm) => SVM_BITS,
        Some(Backend::Arm) => ARM_BITS,
    }
}

impl EptRec {
    /// The record as its word; `None` for a root that is not frame aligned or does not fit the field (never truncated).
    pub(crate) fn pack(&self) -> Option<u64> {
        if self.root & LOW_MASK != 0 {
            return None;
        }
        let frame = self.root.rotate_right(FRAME_SHIFT);
        if frame > FULL_ROOT_MASK {
            return None;
        }
        let legacy = if self.legacy { LEGACY_MASK } else { 0 };
        Some((frame & ROOT_MASK) | legacy | backend_bits(self.backend))
    }

    /// The record a word describes.
    pub(crate) fn unpack(w: u64) -> EptRec {
        let backend = match w & BACKEND_MASK {
            VMX_BITS => Some(Backend::Vmx),
            SVM_BITS => Some(Backend::Svm),
            ARM_BITS => Some(Backend::Arm),
            _ => None,
        };
        // a 44-bit frame number times 4096 is below 2^56: the multiply cannot overflow, and the `None` arm is never taken
        let root = match (w & FULL_ROOT_MASK).checked_mul(FRAME) {
            Some(r) => r,
            None => 0,
        };
        EptRec { root, legacy: w & LEGACY_MASK != 0, backend }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const BACKENDS: [Option<Backend>; 4] = [None, Some(Backend::Vmx), Some(Backend::Svm), Some(Backend::Arm)];

    /// **Every field round-trips at its extremes**: the lowest and the highest root frame number the field holds, both flag values, every backend. RED under `plant_ept_root_truncated` (the top root
    /// bit is lost, so the highest root comes back as a different address).
    #[test]
    fn the_record_round_trips_at_the_extremes_of_every_field() {
        let highest = FULL_ROOT_MASK * FRAME;
        for root in [0u64, 0x1000, 0x1000_0000, 1u64 << 55, highest, highest - 0x1000] {
            for legacy in [false, true] {
                for backend in BACKENDS {
                    let r = EptRec { root, legacy, backend };
                    let w = r.pack().unwrap_or_else(|| panic!("{r:?} must pack"));
                    assert_eq!(EptRec::unpack(w), r, "round trip of {r:?} through {w:#x}");
                }
            }
        }
    }

    /// **The one rotation in `pack` is a shift, and no wrapped bit can survive.** `pack` rotates the root right by `FRAME_SHIFT` only after checking that its low `FRAME_SHIFT` bits are zero, so
    /// the bits that wrap to the top are zeros and the result is the plain shift; a root with ANY low bit set (the case where the wrapped bits would be ones, landing in the top of the word) is
    /// refused before the rotation, for every one of the 12 low bit positions.
    #[test]
    fn the_rotation_is_a_shift_for_an_aligned_root_and_an_unaligned_root_never_reaches_it() {
        for root in [0u64, 0x1000, 0x1000_0000, 1u64 << 55, FULL_ROOT_MASK * FRAME] {
            assert_eq!(root.rotate_right(FRAME_SHIFT), root >> FRAME_SHIFT, "the rotation of the aligned root {root:#x} IS its shift");
        }
        for bit in 0..FRAME_SHIFT {
            let root = (0x1000_0000u64) | (1u64 << bit);
            assert_eq!(EptRec { root, legacy: false, backend: None }.pack(), None, "a root with low bit {bit} set is refused, so a wrapped one never reaches the word");
        }
    }

    /// **Each field at its maximum, with EVERY bit of its neighbours set, round-trips; and bits outside the three fields are ignored.** A wrapped or spilled bit would land in a neighbour field and change
    /// what comes back; the word's unused top bits (47..64), set, must not change the record.
    #[test]
    fn each_field_at_its_maximum_with_every_neighbouring_bit_set_round_trips_and_stray_high_bits_are_ignored() {
        let root_max = FULL_ROOT_MASK * FRAME;
        let cases = [
            EptRec { root: root_max, legacy: false, backend: None },
            EptRec { root: 0, legacy: true, backend: None },
            EptRec { root: 0, legacy: false, backend: Some(Backend::Arm) },
            EptRec { root: root_max, legacy: true, backend: None },
            EptRec { root: root_max, legacy: false, backend: Some(Backend::Arm) },
            EptRec { root: 0, legacy: true, backend: Some(Backend::Arm) },
            EptRec { root: root_max, legacy: true, backend: Some(Backend::Arm) },
        ];
        let unused_high = !((1u64 << (EPT_BACKEND_SHIFT + EPT_BACKEND_BITS)) - 1);
        for r in cases {
            let w = r.pack().unwrap_or_else(|| panic!("{r:?} must pack"));
            assert_eq!(EptRec::unpack(w), r, "{r:?} through {w:#x}");
            assert_eq!(EptRec::unpack(w | unused_high), r, "{r:?}: stray bits above the backend field must be ignored");
        }
        // every single bit of the word, set alone, lands in exactly one field and unpacks to a record that packs back to that same bit
        for bit in 0..(EPT_BACKEND_SHIFT + EPT_BACKEND_BITS) {
            let w = 1u64 << bit;
            let r = EptRec::unpack(w);
            if let Some(back) = r.pack() {
                // a one-bit backend field of 1 (Vmx) or 2 (Svm) and a single root bit each return the same bit
                assert_eq!(back, w, "bit {bit} must round-trip alone");
            }
        }
    }

    /// A root that does not fit is REFUSED, never truncated; the three fields do not overlap.
    #[test]
    fn a_root_that_does_not_fit_is_refused_and_the_fields_do_not_overlap() {
        assert_eq!(EptRec { root: 1u64 << 56, legacy: false, backend: None }.pack(), None, "one frame number bit too many");
        assert_eq!(EptRec { root: 0x1008, legacy: false, backend: None }.pack(), None, "not frame aligned");
        let all = EptRec { root: FULL_ROOT_MASK * FRAME, legacy: true, backend: Some(Backend::Arm) }.pack().unwrap_or(0);
        assert_eq!(all >> (EPT_BACKEND_SHIFT + EPT_BACKEND_BITS), 0, "nothing above the backend field");
        assert_eq!(all.count_ones(), EPT_ROOT_FRAME_BITS + 1 + EPT_BACKEND_BITS, "every bit of the three fields set, none shared");
        for (i, a) in BACKENDS.iter().enumerate() {
            for b in BACKENDS.iter().skip(i + 1) {
                assert_ne!(backend_bits(*a), backend_bits(*b), "two backends share a value");
            }
        }
    }
}
