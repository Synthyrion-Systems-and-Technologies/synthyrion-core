// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **F22c -- ARM VIRTUAL INTERRUPT INJECTION: the GICv2 virtual interface control block (GICH) list registers**, from the Arm GIC Architecture Specification v2 (IHI 0048B),
//! chapter 5 "Virtualization": nothing ported.
//!   * The hypervisor (EL2) owns the GICH block (`GICH_HCR` 0x000, `GICH_VTR` 0x004, `GICH_VMCR` 0x008, `GICH_MISR` 0x010, `GICH_EISR0` 0x020, `GICH_ELRSR0` 0x030, `GICH_APR`
//!     0x0F0, `GICH_LRn` from 0x100). The guest's own CPU interface is the GICV block (the same layout as GICC: CTLR 0x00, PMR 0x04, IAR 0x0C, EOIR 0x10) mapped into its
//!     address space through stage 2.
//!   * `GICH_HCR.En` (bit 0) enables the virtual CPU interface. `GICH_VTR.ListRegs` (bits [5:0]) is the number of list registers MINUS ONE. `GICH_ELRSR0` bit n set = list
//!     register n is empty (a free slot).
//!   * A list register: bit 31 `HW`, bit 30 `Grp1`, bits [29:28] `State` (`00` invalid / empty, `01` pending, `10` active, `11` pending and active), bits [27:23] `Priority`
//!     (the top five bits of the 8-bit priority), bit 19 `EOI` (maintenance interrupt on EOI), bits [12:10] `CPUID` (the source CPU of a virtual SGI), bits [9:0] `VirtualID`.
//!     With `HW = 0` the interrupt is purely virtual: no physical interrupt is deactivated by the guest's EOI.
//!   * A virtual interrupt with a pending list-register entry is signalled to the guest as a virtual IRQ when `HCR_EL2.IMO` is set, the guest's `PSTATE.I` is clear, its virtual
//!     priority mask admits it, and `GICV_CTLR.Enable` is set; the guest reads `GICV_IAR` for the virtual INTID and writes `GICV_EOIR` to end it.
pub const GICH_HCR: usize = 0x000;
pub const GICH_VTR: usize = 0x004;
pub const GICH_VMCR: usize = 0x008;
pub const GICH_MISR: usize = 0x010;
pub const GICH_ELRSR0: usize = 0x030;
pub const GICH_LR0: usize = 0x100;
/// `GICH_HCR.En`.
pub const GICH_HCR_EN: u32 = 1;
/// The lowest virtual INTID this model injects: 16 (a PPI). INTIDs 0..=15 are SGIs, which carry a source CPU and are not injected here.
pub const VIRQ_MIN: u32 = 16;
/// The highest INTID a list register can name for a non-special interrupt: 1019 (1020..=1023 are special).
pub const VIRQ_MAX: u32 = 1019;
/// Most list-register entries one batch carries (the model's cap; the hardware has `GICH_VTR.ListRegs + 1`, at least 4 on every implementation this port targets).
pub const BATCH_CAP: usize = 4;

/// List-register state field values.
pub const LR_STATE_INVALID: u32 = 0b00;
pub const LR_STATE_PENDING: u32 = 0b01;
pub const LR_STATE_ACTIVE: u32 = 0b10;

/// A purely virtual (`HW = 0`), Group-1-less (`Grp1 = 0`) PENDING list-register value for `intid` at `priority` (only the top five bits of the priority are stored), or `None`
/// when `intid` is outside `VIRQ_MIN..=VIRQ_MAX`.
pub const fn lr_pending(intid: u32, priority: u8) -> Option<u32> {
    if intid < VIRQ_MIN || intid > VIRQ_MAX {
        return None;
    }
    // PLANT (`plant_vgic_priority_unshifted`): the 8-bit priority goes into the 5-bit field unshifted.
    #[cfg(not(feature = "plant_vgic_priority_unshifted"))]
    let p = (priority >> 3) as u32;
    #[cfg(feature = "plant_vgic_priority_unshifted")]
    let p = (priority & 0x1F) as u32;
    Some((LR_STATE_PENDING << 28) | (p << 23) | intid)
}

/// What a list-register value says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LrView {
    pub state: u32,
    pub priority: u8,
    pub intid: u32,
    pub hw: bool,
}

pub const fn lr_decode(lr: u32) -> LrView {
    LrView { state: (lr >> 28) & 3, priority: (((lr >> 23) & 0x1F) as u8) << 3, intid: lr & 0x3FF, hw: lr & (1 << 31) != 0 }
}

/// How many list registers `GICH_VTR` reports.
pub const fn lr_count(vtr: u32) -> usize {
    ((vtr & 0x3F) + 1) as usize
}

/// A bounded batch of virtual interrupts the kernel hands the arch layer at an entry: at most [`BATCH_CAP`] `(intid, priority)` pairs, highest priority first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VirqBatch {
    len: u8,
    items: [(u32, u8); BATCH_CAP],
}

impl VirqBatch {
    pub const fn empty() -> Self {
        VirqBatch { len: 0, items: [(0, 0); BATCH_CAP] }
    }
    /// Append one entry; `false` when full.
    pub fn push(&mut self, intid: u32, priority: u8) -> bool {
        let n = self.len as usize;
        match self.items.get_mut(n) {
            Some(slot) => {
                *slot = (intid, priority);
                self.len = self.len.saturating_add(1);
                true
            }
            None => false,
        }
    }
    pub const fn len(&self) -> usize {
        self.len as usize
    }
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn iter(&self) -> impl Iterator<Item = (u32, u8)> + '_ {
        self.items.iter().take(self.len as usize).copied()
    }
}

/// Where each interrupt of `batch` goes: the arch layer writes `value` to `GICH_LR<index>`. Only EMPTY list registers (`elrsr` bit set, index below `nlr`) are used, so a live
/// entry is never overwritten; entries that do not fit a free register are NOT placed (the count returned says how many were), and the caller must give the rest back.
pub fn assign_lrs(elrsr: u32, nlr: usize, batch: &VirqBatch, out: &mut [(u8, u32); BATCH_CAP]) -> usize {
    let mut placed = 0usize;
    let mut next_reg = 0usize;
    for (intid, prio) in batch.iter() {
        // the next free register at or after `next_reg`, below the register count and the 32 the bitmap can name
        // PLANT (`plant_vgic_overwrite_busy`): the empty-register bitmap is not consulted.
        let found = (next_reg..nlr.min(32)).find(|r| elrsr.checked_shr(*r as u32).unwrap_or(0) & 1 != 0 || cfg!(feature = "plant_vgic_overwrite_busy"));
        let Some(reg) = found else { break };
        let Some(v) = lr_pending(intid, prio) else { continue };
        if let Some(slot) = out.get_mut(placed) {
            *slot = (reg as u8, v);
            placed = placed.saturating_add(1);
        }
        next_reg = reg.saturating_add(1);
    }
    placed
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The list-register fields are the specification's: state in 29:28, priority in 27:23 (top five bits), VirtualID in 9:0, HW clear.
    #[test]
    fn a_pending_list_register_has_the_documented_fields() {
        let lr = lr_pending(42, 0xA0).unwrap();
        assert_eq!((lr >> 28) & 3, LR_STATE_PENDING);
        assert_eq!((lr >> 23) & 0x1F, 0xA0 >> 3);
        assert_eq!(lr & 0x3FF, 42);
        assert_eq!(lr >> 31, 0, "HW = 0: purely virtual");
        assert_eq!(lr_decode(lr), LrView { state: LR_STATE_PENDING, priority: 0xA0, intid: 42, hw: false });
    }

    /// INTIDs outside 16..=1019 are refused (SGIs carry a source CPU; 1020.. are special).
    #[test]
    fn intids_outside_the_injectable_range_are_refused() {
        assert_eq!(lr_pending(15, 0), None);
        assert_eq!(lr_pending(1020, 0), None);
        assert!(lr_pending(16, 0).is_some());
        assert!(lr_pending(1019, 0).is_some());
    }

    #[test]
    fn vtr_reports_the_register_count_minus_one() {
        assert_eq!(lr_count(0), 1);
        assert_eq!(lr_count(3), 4);
        assert_eq!(lr_count(0x9000_0003), 4, "only bits 5:0");
    }

    /// Only EMPTY registers are written: a busy one is skipped, never overwritten; what does not fit is not placed.
    #[test]
    fn assignment_uses_only_empty_registers() {
        let mut b = VirqBatch::empty();
        assert!(b.push(40, 0x10) && b.push(41, 0x20) && b.push(42, 0x30));
        let mut out = [(0u8, 0u32); BATCH_CAP];
        // registers 0 and 2 are empty, 1 and 3 hold live entries
        let n = assign_lrs(0b0101, 4, &b, &mut out);
        assert_eq!(n, 2, "two free registers, three interrupts: two placed");
        assert_eq!(out[0].0, 0);
        assert_eq!(out[1].0, 2);
        assert_eq!(lr_decode(out[0].1).intid, 40);
        assert_eq!(lr_decode(out[1].1).intid, 41);
        // no free register at all
        assert_eq!(assign_lrs(0, 4, &b, &mut out), 0);
        // the register count bounds the search even if the bitmap claims more
        assert_eq!(assign_lrs(0b1000, 2, &b, &mut out), 0);
    }

    #[test]
    fn a_batch_is_bounded() {
        let mut b = VirqBatch::empty();
        for i in 0..BATCH_CAP as u32 {
            assert!(b.push(100 + i, 0));
        }
        assert!(!b.push(200, 0), "full");
        assert_eq!(b.len(), BATCH_CAP);
    }
}
