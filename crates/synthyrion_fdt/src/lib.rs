// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS -- Flattened Device Tree reader (`synthyrion_fdt`).
//!
//! Reads a devicetree blob (DTB) as defined by the Devicetree Specification v0.4 chapter 5 ("Flattened
//! Devicetree (DTB) Format"). Facts only: header fields (big-endian), the struct-block tokens, the strings
//! block, and the standard `#address-cells` / `#size-cells` / `reg` / `device_type` conventions. Every offset
//! and length from the blob is bounds-checked: a hostile or truncated blob returns `Err`, it never panics
//! and never reads outside the slice. No `unsafe`, no `alloc`, no dependencies.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

pub mod mem;
pub use mem::{free_ranges, CarveError, MAX_RESERVED};

/// DTB magic (header field 0).
pub const FDT_MAGIC: u32 = 0xd00d_feed;
const FDT_BEGIN_NODE: u32 = 1;
const FDT_END_NODE: u32 = 2;
const FDT_PROP: u32 = 3;
const FDT_NOP: u32 = 4;
const FDT_END: u32 = 9;
/// Deepest node nesting the walker accepts (a real tree is under 8).
pub const MAX_DEPTH: usize = 32;

/// Why a blob was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FdtError {
    /// Fewer than 40 header bytes.
    TooShort,
    /// Magic is not 0xd00dfeed.
    BadMagic,
    /// `last_comp_version` above 17 (we implement version 17 layout).
    BadVersion,
    /// A header offset/size points outside `totalsize` or outside the slice.
    BadHeader,
    /// The struct block ended inside a token.
    Truncated,
    /// A token value that the specification does not define.
    BadToken,
    /// A node or property name is not NUL-terminated inside its block.
    BadString,
    /// Nesting deeper than [`MAX_DEPTH`] or END_NODE without BEGIN_NODE.
    BadDepth,
}

/// One item of the structure block, in document order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event<'a> {
    /// A node starts. `depth` 0 is the root (name is empty).
    Begin { depth: usize, name: &'a [u8] },
    /// A property of the node at `depth`.
    Prop { depth: usize, name: &'a [u8], value: &'a [u8] },
    /// The node at `depth` ends.
    End { depth: usize },
}

/// A validated view over a DTB.
#[derive(Clone, Copy, Debug)]
pub struct Fdt<'a> {
    structs: &'a [u8],
    strings: &'a [u8],
}

fn be32(b: &[u8], off: usize) -> Option<u32> {
    let s = b.get(off..off.checked_add(4)?)?;
    Some(u32::from_be_bytes([s[0], s[1], s[2], s[3]]))
}

/// Big-endian integer of 1 or 2 cells (4 or 8 bytes) read from `b`; `None` for other widths.
pub fn cells_to_u64(b: &[u8]) -> Option<u64> {
    match b.len() {
        4 => Some(u32::from_be_bytes([b[0], b[1], b[2], b[3]]) as u64),
        8 => Some(u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])),
        _ => None,
    }
}

fn cstr_at(block: &[u8], off: usize) -> Result<&[u8], FdtError> {
    let rest = block.get(off..).ok_or(FdtError::BadString)?;
    let n = rest.iter().position(|&c| c == 0).ok_or(FdtError::BadString)?;
    Ok(&rest[..n])
}

impl<'a> Fdt<'a> {
    /// Validate the header and carve out the struct and strings blocks.
    pub fn parse(blob: &'a [u8]) -> Result<Fdt<'a>, FdtError> {
        if blob.len() < 40 {
            return Err(FdtError::TooShort);
        }
        if be32(blob, 0) != Some(FDT_MAGIC) {
            return Err(FdtError::BadMagic);
        }
        let total = be32(blob, 4).ok_or(FdtError::TooShort)? as usize;
        let off_struct = be32(blob, 8).ok_or(FdtError::TooShort)? as usize;
        let off_strings = be32(blob, 12).ok_or(FdtError::TooShort)? as usize;
        let last_comp = be32(blob, 24).ok_or(FdtError::TooShort)?;
        let size_strings = be32(blob, 32).ok_or(FdtError::TooShort)? as usize;
        let size_struct = be32(blob, 36).ok_or(FdtError::TooShort)? as usize;
        if last_comp > 17 {
            return Err(FdtError::BadVersion);
        }
        if total > blob.len() || total < 40 {
            return Err(FdtError::BadHeader);
        }
        let blob = &blob[..total];
        let s_end = off_struct.checked_add(size_struct).ok_or(FdtError::BadHeader)?;
        let t_end = off_strings.checked_add(size_strings).ok_or(FdtError::BadHeader)?;
        if s_end > total || t_end > total || off_struct % 4 != 0 || size_struct % 4 != 0 {
            return Err(FdtError::BadHeader);
        }
        Ok(Fdt { structs: &blob[off_struct..s_end], strings: &blob[off_strings..t_end] })
    }

    /// Visit every event in order. The visitor returns `false` to stop early. Errors are structural.
    pub fn walk<F: FnMut(Event<'a>) -> bool>(&self, mut f: F) -> Result<(), FdtError> {
        let mut off = 0usize;
        let mut depth = 0usize;
        let mut open = 0usize; // nodes currently open
        loop {
            let tok = be32(self.structs, off).ok_or(FdtError::Truncated)?;
            off += 4;
            match tok {
                FDT_BEGIN_NODE => {
                    let name = cstr_at(self.structs, off)?;
                    off = off.checked_add(name.len() + 1).ok_or(FdtError::Truncated)?;
                    off = (off + 3) & !3;
                    if open >= MAX_DEPTH {
                        return Err(FdtError::BadDepth);
                    }
                    depth = open;
                    open += 1;
                    if !f(Event::Begin { depth, name }) {
                        return Ok(());
                    }
                }
                FDT_END_NODE => {
                    if open == 0 {
                        return Err(FdtError::BadDepth);
                    }
                    open -= 1;
                    if !f(Event::End { depth: open }) {
                        return Ok(());
                    }
                }
                FDT_PROP => {
                    let len = be32(self.structs, off).ok_or(FdtError::Truncated)? as usize;
                    let nameoff = be32(self.structs, off + 4).ok_or(FdtError::Truncated)? as usize;
                    off += 8;
                    let end = off.checked_add(len).ok_or(FdtError::Truncated)?;
                    let value = self.structs.get(off..end).ok_or(FdtError::Truncated)?;
                    off = (end + 3) & !3;
                    if open == 0 {
                        return Err(FdtError::BadDepth);
                    }
                    let name = cstr_at(self.strings, nameoff)?;
                    if !f(Event::Prop { depth: open - 1, name, value }) {
                        return Ok(());
                    }
                }
                FDT_NOP => {}
                FDT_END => {
                    return if open == 0 { Ok(()) } else { Err(FdtError::BadDepth) };
                }
                _ => return Err(FdtError::BadToken),
            }
            let _ = depth;
        }
    }

    /// Value of property `prop` of the root's direct child node whose name is `child` or starts with
    /// `child@` (e.g. "memory"). First match wins.
    pub fn child_prop(&self, child: &[u8], prop: &[u8]) -> Result<Option<&'a [u8]>, FdtError> {
        let mut in_child = false;
        let mut found: Option<&'a [u8]> = None;
        self.walk(|e| {
            match e {
                Event::Begin { depth: 1, name } => in_child = name_matches(name, child),
                Event::End { depth: 1 } => in_child = false,
                Event::Prop { depth: 1, name, value } if in_child && name == prop && found.is_none() => {
                    found = Some(value);
                    return false;
                }
                _ => {}
            }
            true
        })?;
        Ok(found)
    }

    /// `#address-cells` / `#size-cells` of the root, defaulting to the specification's 2 and 1.
    pub fn root_cells(&self) -> Result<(usize, usize), FdtError> {
        let (mut a, mut s) = (2usize, 1usize);
        self.walk(|e| {
            if let Event::Prop { depth: 0, name, value } = e {
                if name == b"#address-cells" {
                    if let Some(v) = cells_to_u64(value) {
                        a = v as usize;
                    }
                } else if name == b"#size-cells" {
                    if let Some(v) = cells_to_u64(value) {
                        s = v as usize;
                    }
                }
            }
            true
        })?;
        Ok((a, s))
    }

    /// RAM described by root children with `device_type = "memory"`: fills `out` with (base, size)
    /// pairs and returns how many were found (extra regions beyond `out.len()` are counted but dropped).
    /// Only 1- and 2-cell address and size widths are decoded; anything else is skipped.
    pub fn memory_regions(&self, out: &mut [(u64, u64)]) -> Result<usize, FdtError> {
        let (ac, sc) = self.root_cells()?;
        let mut count = 0usize;
        let mut is_mem = false;
        let mut reg: Option<&[u8]> = None;
        let mut result: Result<(), FdtError> = Ok(());
        self.walk(|e| {
            match e {
                Event::Begin { depth: 1, .. } => {
                    is_mem = false;
                    reg = None;
                }
                Event::Prop { depth: 1, name, value } => {
                    if name == b"device_type" && value.starts_with(b"memory") {
                        is_mem = true;
                    } else if name == b"reg" {
                        reg = Some(value);
                    }
                }
                Event::End { depth: 1 } => {
                    if is_mem {
                        if let Some(r) = reg {
                            let (aw, sw) = (ac * 4, sc * 4);
                            let ent = aw + sw;
                            if (ac == 1 || ac == 2) && (sc == 1 || sc == 2) && ent > 0 {
                                let mut p = 0;
                                while p + ent <= r.len() {
                                    let base = cells_to_u64(&r[p..p + aw]);
                                    let size = cells_to_u64(&r[p + aw..p + ent]);
                                    if let (Some(b), Some(s)) = (base, size) {
                                        if count < out.len() {
                                            out[count] = (b, s);
                                        }
                                        count += 1;
                                    } else {
                                        result = Err(FdtError::BadHeader);
                                    }
                                    p += ent;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
            true
        })?;
        result?;
        Ok(count)
    }

    /// Number of `cpu@...` / `cpu` nodes directly under `/cpus`.
    pub fn cpu_count(&self) -> Result<usize, FdtError> {
        let mut in_cpus = false;
        let mut n = 0usize;
        self.walk(|e| {
            match e {
                Event::Begin { depth: 1, name } => in_cpus = name == b"cpus",
                Event::End { depth: 1 } => in_cpus = false,
                Event::Begin { depth: 2, name } if in_cpus && name_matches(name, b"cpu") => n += 1,
                _ => {}
            }
            true
        })?;
        Ok(n)
    }
}

fn name_matches(name: &[u8], base: &[u8]) -> bool {
    name == base || (name.len() > base.len() && name.starts_with(base) && name[base.len()] == b'@')
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Minimal DTB builder for tests: strings are interned, structure block assembled in order.
    struct B {
        structs: Vec<u8>,
        strings: Vec<u8>,
    }
    impl B {
        fn new() -> B {
            B { structs: Vec::new(), strings: Vec::new() }
        }
        fn pad(v: &mut Vec<u8>) {
            while v.len() % 4 != 0 {
                v.push(0);
            }
        }
        fn begin(&mut self, name: &str) {
            self.structs.extend_from_slice(&1u32.to_be_bytes());
            self.structs.extend_from_slice(name.as_bytes());
            self.structs.push(0);
            Self::pad(&mut self.structs);
        }
        fn end(&mut self) {
            self.structs.extend_from_slice(&2u32.to_be_bytes());
        }
        fn prop(&mut self, name: &str, val: &[u8]) {
            let off = self.strings.len() as u32;
            self.strings.extend_from_slice(name.as_bytes());
            self.strings.push(0);
            self.structs.extend_from_slice(&3u32.to_be_bytes());
            self.structs.extend_from_slice(&(val.len() as u32).to_be_bytes());
            self.structs.extend_from_slice(&off.to_be_bytes());
            self.structs.extend_from_slice(val);
            Self::pad(&mut self.structs);
        }
        fn u32p(&mut self, name: &str, v: u32) {
            self.prop(name, &v.to_be_bytes());
        }
        fn finish(mut self) -> Vec<u8> {
            self.structs.extend_from_slice(&9u32.to_be_bytes());
            let off_rsv = 40usize;
            let off_struct = off_rsv + 16; // one empty reservation entry
            let off_strings = off_struct + self.structs.len();
            let total = off_strings + self.strings.len();
            let mut out = Vec::new();
            for w in [FDT_MAGIC, total as u32, off_struct as u32, off_strings as u32, off_rsv as u32, 17, 16, 0, self.strings.len() as u32, self.structs.len() as u32] {
                out.extend_from_slice(&w.to_be_bytes());
            }
            out.extend_from_slice(&[0u8; 16]);
            out.extend_from_slice(&self.structs);
            out.extend_from_slice(&self.strings);
            out
        }
    }

    fn qemu_like() -> Vec<u8> {
        let mut b = B::new();
        b.begin("");
        b.u32p("#address-cells", 2);
        b.u32p("#size-cells", 2);
        b.begin("memory@40000000");
        b.prop("device_type", b"memory\0");
        let mut reg = Vec::new();
        reg.extend_from_slice(&0x4000_0000u64.to_be_bytes());
        reg.extend_from_slice(&0x1000_0000u64.to_be_bytes());
        b.prop("reg", &reg);
        b.end();
        b.begin("cpus");
        b.begin("cpu@0");
        b.end();
        b.begin("cpu@1");
        b.end();
        b.end();
        b.begin("uart@9000000");
        b.prop("reg", &[0u8; 16]);
        b.end();
        b.end();
        b.finish()
    }

    #[test]
    fn parses_memory_and_cpus() {
        let blob = qemu_like();
        let f = Fdt::parse(&blob).unwrap();
        assert_eq!(f.root_cells().unwrap(), (2, 2));
        let mut out = [(0u64, 0u64); 4];
        assert_eq!(f.memory_regions(&mut out).unwrap(), 1);
        assert_eq!(out[0], (0x4000_0000, 0x1000_0000));
        assert_eq!(f.cpu_count().unwrap(), 2);
    }

    #[test]
    fn defaults_to_two_and_one_cells() {
        let mut b = B::new();
        b.begin("");
        b.begin("memory");
        b.prop("device_type", b"memory\0");
        let mut reg = Vec::new();
        reg.extend_from_slice(&0x8000_0000u64.to_be_bytes());
        reg.extend_from_slice(&0x2000_0000u32.to_be_bytes());
        b.prop("reg", &reg);
        b.end();
        b.end();
        let blob = b.finish();
        let f = Fdt::parse(&blob).unwrap();
        assert_eq!(f.root_cells().unwrap(), (2, 1));
        let mut out = [(0u64, 0u64); 2];
        assert_eq!(f.memory_regions(&mut out).unwrap(), 1);
        assert_eq!(out[0], (0x8000_0000, 0x2000_0000));
    }

    #[test]
    fn child_prop_lookup() {
        let blob = qemu_like();
        let f = Fdt::parse(&blob).unwrap();
        assert_eq!(f.child_prop(b"memory", b"device_type").unwrap(), Some(&b"memory\0"[..]));
        assert_eq!(f.child_prop(b"memory", b"nothing").unwrap(), None);
        assert_eq!(f.child_prop(b"uart", b"reg").unwrap().map(|v| v.len()), Some(16));
        assert_eq!(f.child_prop(b"missing", b"reg").unwrap(), None);
    }

    #[test]
    fn rejects_bad_headers() {
        assert_eq!(Fdt::parse(&[0u8; 10]).unwrap_err(), FdtError::TooShort);
        let mut blob = qemu_like();
        blob[0] ^= 1;
        assert_eq!(Fdt::parse(&blob).unwrap_err(), FdtError::BadMagic);
        let mut blob = qemu_like();
        blob[27] = 18; // last_comp_version = 18
        assert_eq!(Fdt::parse(&blob).unwrap_err(), FdtError::BadVersion);
        let mut blob = qemu_like();
        let n = blob.len() as u32 + 4;
        blob[4..8].copy_from_slice(&n.to_be_bytes()); // totalsize beyond the slice
        assert_eq!(Fdt::parse(&blob).unwrap_err(), FdtError::BadHeader);
        let mut blob = qemu_like();
        blob[8..12].copy_from_slice(&0xffff_fff0u32.to_be_bytes()); // struct offset out of range
        assert_eq!(Fdt::parse(&blob).unwrap_err(), FdtError::BadHeader);
        let mut blob = qemu_like();
        blob[10] = 1; // off_struct = 0x...0140.. misaligned? make it not a multiple of 4
        blob[11] = 3;
        assert!(Fdt::parse(&blob).is_err());
    }

    #[test]
    fn truncation_never_panics() {
        let blob = qemu_like();
        // Cut the struct block short but keep the header consistent with the new length: every prefix must
        // be refused or parse to something walkable without a panic.
        for cut in 0..blob.len() {
            let mut t = blob[..cut].to_vec();
            if t.len() >= 8 {
                let n = t.len() as u32;
                t[4..8].copy_from_slice(&n.to_be_bytes());
            }
            if let Ok(f) = Fdt::parse(&t) {
                let _ = f.walk(|_| true);
                let mut out = [(0u64, 0u64); 2];
                let _ = f.memory_regions(&mut out);
                let _ = f.cpu_count();
            }
        }
    }

    #[test]
    fn hostile_structure_is_refused() {
        // END_NODE with nothing open
        let mut b = B::new();
        b.end();
        let blob = b.finish();
        assert_eq!(Fdt::parse(&blob).unwrap().walk(|_| true).unwrap_err(), FdtError::BadDepth);
        // unknown token
        let mut b = B::new();
        b.structs.extend_from_slice(&77u32.to_be_bytes());
        let blob = b.finish();
        assert_eq!(Fdt::parse(&blob).unwrap().walk(|_| true).unwrap_err(), FdtError::BadToken);
        // property whose length runs past the block
        let mut b = B::new();
        b.begin("");
        b.structs.extend_from_slice(&3u32.to_be_bytes());
        b.structs.extend_from_slice(&0x7fff_fff0u32.to_be_bytes());
        b.structs.extend_from_slice(&0u32.to_be_bytes());
        let blob = b.finish();
        assert_eq!(Fdt::parse(&blob).unwrap().walk(|_| true).unwrap_err(), FdtError::Truncated);
        // nesting deeper than MAX_DEPTH
        let mut b = B::new();
        for _ in 0..(MAX_DEPTH + 1) {
            b.begin("n");
        }
        let blob = b.finish();
        assert_eq!(Fdt::parse(&blob).unwrap().walk(|_| true).unwrap_err(), FdtError::BadDepth);
        // property name offset past the strings block
        let mut b = B::new();
        b.begin("");
        b.structs.extend_from_slice(&3u32.to_be_bytes());
        b.structs.extend_from_slice(&0u32.to_be_bytes());
        b.structs.extend_from_slice(&999u32.to_be_bytes());
        let blob = b.finish();
        assert_eq!(Fdt::parse(&blob).unwrap().walk(|_| true).unwrap_err(), FdtError::BadString);
    }

    #[test]
    fn cells_widths() {
        assert_eq!(cells_to_u64(&[0, 0, 1, 0]), Some(256));
        assert_eq!(cells_to_u64(&[0, 0, 0, 0, 0, 0, 1, 0]), Some(256));
        assert_eq!(cells_to_u64(&[1, 2, 3]), None);
    }
}
