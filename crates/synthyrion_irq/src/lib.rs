// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! SYNTHYRION OS — interrupt-management LOGIC (`synthyrion_irq`).
//!
//! The **safe** half of the interrupt subsystem (SYNTHYRION_KERNEL_BOM.md — `interrupts` group). When the CPU
//! takes an interrupt it vectors through the IDT to a numbered entry (0..255); this crate owns the *policy*
//! that decides **what runs** for a given vector and **when deferred work runs afterwards** — none of which
//! needs to touch hardware:
//!
//! - **CPU exception + external IRQ vector map** — the fixed vector numbers (0..31 are CPU exceptions;
//!   external device IRQs are remapped to `IRQ_BASE`+ so they never collide with them).
//! - **[`IsrTable`]** — the vector -> handler-id registry the trap entry consults to dispatch.
//! - **[`SoftirqQueue`]** — the bottom-half (deferred-work) FIFO: an ISR does the minimum up top, then
//!   *schedules* a work-item id here for the softirq pass to drain with interrupts enabled.
//!
//! Pure **safe Rust** — `#![forbid(unsafe_code)]`, `no_std`, **no `alloc`**, fixed-size tables only. The
//! actual APIC/x2APIC MMIO (End-Of-Interrupt, timer programming), IDT load (`lidt`) and the trap entry stubs
//! are `unsafe` and live in `synthyrion_hal`, **never here**.
#![forbid(unsafe_code)]
#![cfg_attr(not(test), no_std)]

// ── CPU exception vectors (Intel SDM Vol.3, Table 6-1) — vectors 0..31 are reserved for these. ──
/// #DE — divide error (DIV/IDIV by zero or overflow).
pub const DIVIDE_ERROR: u8 = 0;
/// #DB — debug exception.
pub const DEBUG: u8 = 1;
/// Non-maskable interrupt.
pub const NMI: u8 = 2;
/// #BP — breakpoint (INT3).
pub const BREAKPOINT: u8 = 3;
/// #DF — double fault (an exception while handling an exception).
pub const DOUBLE_FAULT: u8 = 8;
/// #GP — general protection fault.
pub const GP_FAULT: u8 = 13;
/// #PF — page fault.
pub const PAGE_FAULT: u8 = 14;

/// Base vector for external (device) IRQs. CPU exceptions occupy 0..31, so external IRQs are remapped to
/// start here (matches the conventional PIC/APIC remap of IRQ0 -> 0x20).
pub const IRQ_BASE: u8 = 0x20;

/// Vector for the periodic timer IRQ (IRQ0), the scheduler heartbeat.
pub const TIMER_VECTOR: u8 = 0x20;
/// Vector for the keyboard IRQ (IRQ1).
pub const KEYBOARD_VECTOR: u8 = 0x21;

/// Number of legacy external IRQ lines (IRQ0..IRQ15) mapped above [`IRQ_BASE`].
const IRQ_COUNT: u8 = 16;

/// Map an external IRQ line number to its interrupt vector (`IRQ_BASE + irq`).
pub const fn irq_to_vector(irq: u8) -> u8 {
    IRQ_BASE + irq
}

/// Map a vector back to its external IRQ line, if it names one.
///
/// `Some(vector - IRQ_BASE)` when `IRQ_BASE <= vector < IRQ_BASE + 16`; `None` otherwise (a CPU-exception
/// vector below the base, or a vector above the legacy IRQ window).
pub const fn vector_to_irq(vector: u8) -> Option<u8> {
    if vector >= IRQ_BASE && vector < IRQ_BASE + IRQ_COUNT {
        Some(vector - IRQ_BASE)
    } else {
        None
    }
}

/// Number of interrupt vectors in the IDT (x86_64: 0..=255).
pub const VECTOR_COUNT: usize = 256;

/// Vector -> handler-id registry. The trap entry looks up the numeric handler id for the vector it took and
/// hands it to the dispatcher. Fixed 256-entry table — no allocation, one slot per possible vector.
pub struct IsrTable {
    handlers: [Option<u32>; VECTOR_COUNT],
    count: usize,
}

impl IsrTable {
    /// A new, empty table — no vector has a handler.
    pub const fn new() -> Self {
        IsrTable { handlers: [None; VECTOR_COUNT], count: 0 }
    }

    /// Register (or overwrite) the handler id for `vector`. Overwriting an already-registered vector replaces
    /// its handler without changing the count.
    pub fn register(&mut self, vector: u8, handler: u32) {
        if self.handlers[vector as usize].is_none() {
            self.count += 1;
        }
        self.handlers[vector as usize] = Some(handler);
    }

    /// Remove the handler for `vector`. Returns `true` if one was present, `false` if it was already empty.
    pub fn unregister(&mut self, vector: u8) -> bool {
        if self.handlers[vector as usize].is_some() {
            self.handlers[vector as usize] = None;
            self.count -= 1;
            true
        } else {
            false
        }
    }

    /// The handler id registered for `vector`, if any.
    pub fn handler(&self, vector: u8) -> Option<u32> {
        self.handlers[vector as usize]
    }

    /// Whether `vector` has a handler registered.
    pub fn is_registered(&self, vector: u8) -> bool {
        self.handlers[vector as usize].is_some()
    }

    /// How many vectors currently have a handler.
    pub fn count(&self) -> usize {
        self.count
    }
}

impl Default for IsrTable {
    fn default() -> Self {
        Self::new()
    }
}

/// Capacity of the softirq ring — the number of pending bottom-half work-item ids it can hold.
pub const SOFTIRQ_CAPACITY: usize = 64;

/// Bottom-half (deferred-work) FIFO queue. An ISR does the minimum up top then `schedule`s a work-item id
/// here; the softirq pass `take`s them in FIFO order with interrupts enabled. Fixed-size ring — no alloc.
pub struct SoftirqQueue {
    ring: [u32; SOFTIRQ_CAPACITY],
    head: usize, // index of the next item to take
    tail: usize, // index of the next free slot to write
    len: usize,
}

impl SoftirqQueue {
    /// A new, empty softirq queue.
    pub const fn new() -> Self {
        SoftirqQueue { ring: [0; SOFTIRQ_CAPACITY], head: 0, tail: 0, len: 0 }
    }

    /// Schedule a work-item id for later. Returns `false` (and drops nothing) if the ring is full.
    pub fn schedule(&mut self, id: u32) -> bool {
        if self.len == SOFTIRQ_CAPACITY {
            return false;
        }
        self.ring[self.tail] = id;
        self.tail = (self.tail + 1) % SOFTIRQ_CAPACITY;
        self.len += 1;
        true
    }

    /// Take the oldest pending work-item id (FIFO), or `None` if the queue is empty.
    pub fn take(&mut self) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let id = self.ring[self.head];
        self.head = (self.head + 1) % SOFTIRQ_CAPACITY;
        self.len -= 1;
        Some(id)
    }

    /// Number of work items currently pending.
    pub fn pending(&self) -> usize {
        self.len
    }

    /// Whether the queue has no pending work.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

impl Default for SoftirqQueue {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn irq_maps_to_vector() {
        assert_eq!(irq_to_vector(0), 0x20);
        assert_eq!(irq_to_vector(1), 0x21);
        assert_eq!(irq_to_vector(0), TIMER_VECTOR);
        assert_eq!(irq_to_vector(1), KEYBOARD_VECTOR);
    }

    #[test]
    fn vector_maps_back_to_irq() {
        assert_eq!(vector_to_irq(0x20), Some(0));
        assert_eq!(vector_to_irq(0x2F), Some(15));
        assert_eq!(vector_to_irq(0x14), None); // 0x14 == 20, below IRQ_BASE (a CPU-exception-range vector)
        assert_eq!(vector_to_irq(0x30), None); // above the legacy IRQ window
    }

    #[test]
    fn irq_vector_roundtrip() {
        for irq in 0..16u8 {
            assert_eq!(vector_to_irq(irq_to_vector(irq)), Some(irq));
        }
    }

    #[test]
    fn isr_table_register_and_lookup() {
        let mut t = IsrTable::new();
        assert_eq!(t.count(), 0);
        assert!(!t.is_registered(TIMER_VECTOR));
        assert_eq!(t.handler(TIMER_VECTOR), None);

        t.register(TIMER_VECTOR, 42);
        assert!(t.is_registered(TIMER_VECTOR));
        assert_eq!(t.handler(TIMER_VECTOR), Some(42));
        assert_eq!(t.count(), 1);

        t.register(KEYBOARD_VECTOR, 7);
        assert_eq!(t.handler(KEYBOARD_VECTOR), Some(7));
        assert_eq!(t.count(), 2);
    }

    #[test]
    fn isr_table_unregister() {
        let mut t = IsrTable::new();
        t.register(TIMER_VECTOR, 42);
        t.register(KEYBOARD_VECTOR, 7);
        assert_eq!(t.count(), 2);

        assert!(t.unregister(TIMER_VECTOR));
        assert!(!t.is_registered(TIMER_VECTOR));
        assert_eq!(t.handler(TIMER_VECTOR), None);
        assert_eq!(t.count(), 1);

        // Unregistering an empty vector is a no-op returning false, count unchanged.
        assert!(!t.unregister(TIMER_VECTOR));
        assert_eq!(t.count(), 1);
    }

    #[test]
    fn isr_table_reregister_overwrites() {
        let mut t = IsrTable::new();
        t.register(PAGE_FAULT, 100);
        assert_eq!(t.handler(PAGE_FAULT), Some(100));
        assert_eq!(t.count(), 1);

        // Re-registering an already-registered vector overwrites without bumping the count.
        t.register(PAGE_FAULT, 200);
        assert_eq!(t.handler(PAGE_FAULT), Some(200));
        assert_eq!(t.count(), 1);
    }

    #[test]
    fn softirq_fifo_order() {
        let mut q = SoftirqQueue::new();
        assert!(q.is_empty());
        for id in 0..10u32 {
            assert!(q.schedule(id));
        }
        assert_eq!(q.pending(), 10);
        assert!(!q.is_empty());
        for id in 0..10u32 {
            assert_eq!(q.take(), Some(id)); // FIFO: taken in the order scheduled
        }
        assert!(q.is_empty());
        assert_eq!(q.pending(), 0);
    }

    #[test]
    fn softirq_full_rejects() {
        let mut q = SoftirqQueue::new();
        for id in 0..SOFTIRQ_CAPACITY as u32 {
            assert!(q.schedule(id));
        }
        assert_eq!(q.pending(), SOFTIRQ_CAPACITY);
        // 65th schedule (past the 64-slot ring) is rejected.
        assert!(!q.schedule(999));
        assert_eq!(q.pending(), SOFTIRQ_CAPACITY);
    }

    #[test]
    fn softirq_take_on_empty_is_none() {
        let mut q = SoftirqQueue::new();
        assert_eq!(q.take(), None);
        q.schedule(5);
        assert_eq!(q.take(), Some(5));
        assert_eq!(q.take(), None);
    }

    #[test]
    fn softirq_wraparound_preserves_fifo() {
        // Drive head/tail past the ring boundary and confirm ordering still holds.
        let mut q = SoftirqQueue::new();
        for id in 0..SOFTIRQ_CAPACITY as u32 {
            q.schedule(id);
        }
        for _ in 0..40 {
            q.take();
        }
        for id in 100..140u32 {
            assert!(q.schedule(id));
        }
        // Remaining originals 40..64, then 100..140.
        for id in 40..SOFTIRQ_CAPACITY as u32 {
            assert_eq!(q.take(), Some(id));
        }
        for id in 100..140u32 {
            assert_eq!(q.take(), Some(id));
        }
        assert!(q.is_empty());
    }

    #[test]
    fn exception_vector_consts() {
        assert_eq!(DIVIDE_ERROR, 0);
        assert_eq!(DEBUG, 1);
        assert_eq!(NMI, 2);
        assert_eq!(BREAKPOINT, 3);
        assert_eq!(DOUBLE_FAULT, 8);
        assert_eq!(GP_FAULT, 13);
        assert_eq!(PAGE_FAULT, 14);
    }
}
