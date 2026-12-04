// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **Machine-check status decoding** (Intel SDM Vol.3 sections 15.3.1 and 15.3.2). The kernel's `#MC` handler reads `IA32_MCG_STATUS` and each bank's `IA32_MCi_STATUS` and reports them; this module is the pure
//! decoder, host-tested, so the report means what the architecture says it means. Nothing here touches the machine.

/// Decoded `IA32_MCG_STATUS`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct McgStatus {
    /// RIPV (bit 0): the program can be restarted at the pushed RIP.
    pub ripv: bool,
    /// EIPV (bit 1): the pushed RIP is directly associated with the error.
    pub eipv: bool,
    /// MCIP (bit 2): a machine check is in progress (a second one before this clears is a shutdown).
    pub mcip: bool,
}

/// Decode `IA32_MCG_STATUS`.
pub const fn decode_mcg(v: u64) -> McgStatus {
    McgStatus { ripv: v & 1 != 0, eipv: v & 2 != 0, mcip: v & 4 != 0 }
}

/// Decoded `IA32_MCi_STATUS`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BankStatus {
    /// VAL (bit 63): the register holds a valid error.
    pub valid: bool,
    /// OVER (bit 62): a second error overwrote an earlier one.
    pub overflow: bool,
    /// UC (bit 61): the error was NOT corrected.
    pub uncorrected: bool,
    /// EN (bit 60): reporting was enabled for this error.
    pub enabled: bool,
    /// MISCV (bit 59): the MISC register is valid.
    pub misc_valid: bool,
    /// ADDRV (bit 58): the ADDR register is valid.
    pub addr_valid: bool,
    /// PCC (bit 57): the processor context is corrupt: execution cannot be trusted.
    pub pcc: bool,
    /// MCA error code (bits 0..15).
    pub mca_code: u16,
    /// Model-specific error code (bits 16..31).
    pub model_code: u16,
}

/// Decode `IA32_MCi_STATUS`.
pub const fn decode_bank(v: u64) -> BankStatus {
    BankStatus {
        valid: v >> 63 & 1 != 0,
        overflow: v >> 62 & 1 != 0,
        uncorrected: v >> 61 & 1 != 0,
        enabled: v >> 60 & 1 != 0,
        misc_valid: v >> 59 & 1 != 0,
        addr_valid: v >> 58 & 1 != 0,
        pcc: v >> 57 & 1 != 0,
        mca_code: (v & 0xFFFF) as u16,
        model_code: (v >> 16 & 0xFFFF) as u16,
    }
}

/// Can execution continue after this machine check? Only a CORRECTED error, or an uncorrected one with the context intact (PCC clear) and a restartable program (RIPV set), is survivable; everything
/// else must stop the core.
pub const fn survivable(mcg: McgStatus, bank: BankStatus) -> bool {
    bank.valid && (!bank.uncorrected || (!bank.pcc && mcg.ripv))
}
