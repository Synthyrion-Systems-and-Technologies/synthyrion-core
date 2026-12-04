// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! **DISPATCH-1 / F28a: the table-driven RING-3 test of the kernel gate** (feature `gate_table_scene`, which brings the gate scene's page-walk window; planted faults `gate_table_plant_dropsel`,
//! `gate_table_plant_wrongrefusal`; proof script `proofs/gate_table_proof.py`).
//!
//! `synthyrion_gatecases` builds, from the ABI definition's own row table, a fresh world and a script of calls for EVERY kernel-gate row marked Wired - a success script and the refusals the row's
//! capability text implies - each with the exact status it must answer (see that crate). On the host the same cases go straight into `Kernel::kernel_gate`. HERE a CPL-3 program issues them with
//! the `syscall` instruction: the program asks the hook for the next request (`SEL_NEXT`: the kernel side prepares the world and the program's buffer and writes the seven register words of the call into
//! the program's request area), loads them into the argument registers and makes the call; the hook walks the program's page tables (`microkernel::UserSpace`), calls the kernel gate for the world's root
//! task and JUDGES the answer against the case. A pointer the case passes is an address in the program's own buffer, so every memory argument crosses the real page walk.
//!
//! **Two ring-3 programs (F28a U2).** The calls of the *bystander* task (the other side of an IPC: it calls the root so that the root has something to receive, reply to or reply_recv) are made by a
//! SECOND ring-3 program (the same `prog_table` code on its own stack, its own saved context): when the next call belongs to the other program the hook parks the asker inside its `SEL_NEXT`, and
//! `synthyrion_hal::gate_resume` resumes the other one (first entry at the program's start, afterwards inside its own `SEL_NEXT`). Each call is made with the capability space of the task the case names; the
//! plant `gate_table_plant_bystander_as_root` makes the bystander's calls with the ROOT's. What stays the script's and not the kernel scheduler's: WHICH program runs next (the case table decides, a
//! bystander that blocks in the kernel is not rescheduled by `dispatch_core`), and the one action no gate call performs (making a fault of the target task happen, so `restart_task` has a fault to end),
//! which is the hook's (`Act`, printed as such). Single core: the programs run on the BSP.
use core::cell::UnsafeCell;
use core::fmt::Write;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use synthyrion_abi::def::CallDef;
use synthyrion_gatecases::{act, judge, prepare, request, scripts_of, wired_rows, Facts, Outcome, Step, Who, BUF_BYTES};
use synthyrion_hal::{GateOut, GateRegs};
use microkernel::{GateCall, UserMem};

/// The program asks for the next request: `args[0]` = the buffer address, `args[1]` = the request area (seven words). Answer: status 1 = a request is there, 0 = the table is done.
const SEL_NEXT: u64 = 0xFFFF_FFE1;
/// The program is finished.
const SEL_DONE: u64 = 0xFFFF_FFE2;

/// The program's buffer (the memory the cases' pointer arguments name): page aligned, user-accessible, `BUF_BYTES` long.
#[repr(C, align(4096))]
struct TableBuf([u8; BUF_BYTES as usize]);
static TABLE_BUF: TableBuf = TableBuf([0; BUF_BYTES as usize]);


/// The program's stack.
#[repr(C, align(4096))]
struct UStack([u8; 8192]);
static STACK: UStack = UStack([0; 8192]);
/// The bystander program's own stack.
static STACK_B: UStack = UStack([0; 8192]);

struct State {
    rows: Vec<&'static CallDef>,
    ri: usize,
    row: Option<&'static CallDef>,
    scripts: Vec<(String, Vec<Step>)>,
    si: usize,
    st: usize,
    facts: Option<Facts>,
    pending: Option<(String, Step)>,
    buf: u64,
    script_calls: usize,
    script_fail: Option<String>,
    lines: Vec<String>,
    scripts_pass: usize,
    scripts_fail: usize,
    calls: usize,
    typed: u64,
    ring3: u64,
    /// The call the kernel side has prepared and the program that owns it has not yet asked for.
    staged: Option<(String, Step)>,
    /// Which program runs (0 root, 1 bystander), whether each has started, the request area each is parked on, its saved context, its entry (rip, rsp), the task switches made and the calls each made.
    running: usize,
    started: [bool; 2],
    rps: [u64; 2],
    frames: [synthyrion_hal::GateFrame; 2],
    entry: [(u64, u64); 2],
    switches: u64,
    calls_by: [u64; 2],
    /// F6-LEAN U4d: the real memory every world's kernel is built over (one block, zeroed again per world), made on the first world.
    region: Option<crate::scene_mem::SceneRegion>,
}

impl State {
    fn new() -> State {
        State {
            rows: wired_rows(),
            ri: 0,
            row: None,
            scripts: Vec::new(),
            si: 0,
            st: 0,
            facts: None,
            pending: None,
            buf: 0,
            script_calls: 0,
            script_fail: None,
            lines: Vec::new(),
            scripts_pass: 0,
            scripts_fail: 0,
            calls: 0,
            typed: 0,
            ring3: 0,
            staged: None,
            running: 0,
            started: [true, false],
            rps: [0; 2],
            frames: [synthyrion_hal::GateFrame::default(); 2],
            entry: [(0, 0); 2],
            switches: 0,
            calls_by: [0; 2],
            region: None,
        }
    }

    fn fail(&mut self, msg: String) {
        if self.script_fail.is_none() {
            self.script_fail = Some(msg);
        }
    }

    fn finish_script(&mut self) {
        // F28d step 4: the F7 census over THIS script's real-memory kernel (a fresh world per script): no table page of any address space is on the kernel heap
        let (census_clean, census_detail) = crate::scene_mem::heap_table_census();
        if !census_clean {
            self.fail(format!("F7 census over the real-memory kernel: {census_detail}"));
        }
        let (label, _) = &self.scripts[self.si];
        let label = label.clone();
        match self.script_fail.take() {
            None => {
                self.scripts_pass += 1;
                self.lines.push(format!("GATE-TABLE PASS {} ({} calls)", label, self.script_calls));
            }
            Some(e) => {
                self.scripts_fail += 1;
                self.lines.push(format!("GATE-TABLE FAIL {} -- {}", label, e));
            }
        }
    }

    /// Load the next row's scripts. `false` when the table is done.
    fn advance_row(&mut self) -> bool {
        while self.ri < self.rows.len() {
            let row = self.rows[self.ri];
            self.ri += 1;
            match scripts_of(row) {
                Ok(s) => {
                    self.row = Some(row);
                    self.scripts = s;
                    self.si = 0;
                    self.st = 0;
                    return true;
                }
                Err(Outcome::NoScript) => {
                    self.scripts_fail += 1;
                    self.lines.push(format!("GATE-TABLE FAIL row {} '{}' is Wired and has no success script", row.selector, row.name));
                }
                Err(Outcome::Fail(e)) => {
                    self.scripts_fail += 1;
                    self.lines.push(format!("GATE-TABLE FAIL {e}"));
                }
                Err(Outcome::Pass(..)) => {}
            }
        }
        false
    }

    /// Stage the next step of the table: run the kernel-side parts (world, `prepare`, `act`) up to the next CALL, whichever task makes it. `false` when the table is done.
    fn stage(&mut self, mem: &mut dyn UserMem) -> bool {
        if let Some((label, step)) = self.pending.take() {
            self.fail(format!("the program never made the call '{}' [{}]", step.name, label));
        }
        loop {
            if self.row.is_none() || self.si >= self.scripts.len() {
                if !self.advance_row() {
                    return false;
                }
                continue;
            }
            if self.st == 0 {
                // a FRESH world for every script, built into the boot kernel's slot
                self.script_calls = 0;
                self.script_fail = None;
                // F6-LEAN U4d: the world's kernel is built over REAL, charged-frame object memory (never the model arena), the one region reused for every world
                if self.region.is_none() {
                    self.region = crate::scene_mem::SceneRegion::new();
                }
                let selector = self.row.map_or(0, |r| r.selector);
                let built = match self.region.as_mut().and_then(|r| r.kernel(crate::scene_secret64(), 4)) {
                    Some(k) => synthyrion_gatecases::world_on(k, selector),
                    None => Err(synthyrion_gatecases::WorldError("no real-memory kernel for the world (the object-memory window was not attached)")),
                };
                match built {
                    Ok(f) => self.facts = Some(f),
                    Err(e) => {
                        // the world could not be built: the script FAILS by name and is skipped
                        self.facts = None;
                        self.fail(format!("{e}"));
                        self.st = self.scripts[self.si].1.len().max(1);
                        continue;
                    }
                }
            }
            if self.st >= self.scripts[self.si].1.len() {
                self.finish_script();
                self.si += 1;
                self.st = 0;
                continue;
            }
            let (label, step) = {
                let (l, steps) = &self.scripts[self.si];
                (l.clone(), steps[self.st].clone())
            };
            self.st += 1;
            let (Some(f), Some(_row)) = (self.facts, self.row) else { return false };
            let Some(k) = crate::boot_kernel_slot().as_mut() else { return false };
            if !prepare(&step, mem, self.buf) {
                self.fail(format!("step '{}': the program's buffer cannot be written", step.name));
                self.st = self.scripts[self.si].1.len();
                continue;
            }
            act(&step, k, &f);
            self.staged = Some((label, step));
            return true;
        }
    }

    /// The program `asker` (0 = the root task's program, 1 = the bystander's) asks for its next call. If the staged call is its own, the seven register words go into its request area (`rp`); if it
    /// belongs to the OTHER program, the hook must switch to that program.
    fn next(&mut self, mem: &mut dyn UserMem, rp: u64, asker: usize) -> Next {
        loop {
            if self.staged.is_none() && !self.stage(mem) {
                return Next::Done;
            }
            let owner = match self.staged.as_ref().map(|(_, s)| s.who) {
                Some(Who::Bystander) => 1,
                _ => 0,
            };
            if owner != asker {
                return Next::Switch(owner);
            }
            let Some((label, step)) = self.staged.take() else { return Next::Done };
            let (Some(f), Some(k)) = (self.facts, crate::boot_kernel_slot().as_mut()) else { return Next::Done };
            let c = request(&step, self.buf, k, f.root);
            let mut words = Vec::with_capacity(56);
            for w in [c.selector, c.cptr, c.depth, c.args[0], c.args[1], c.args[2], c.args[3]] {
                words.extend_from_slice(&w.to_le_bytes());
            }
            if !mem.write(rp, &words) {
                self.fail(format!("step '{}': the program's request area cannot be written", step.name));
                self.st = self.scripts[self.si].1.len();
                continue;
            }
            self.pending = Some((label, step));
            return Next::Request;
        }
    }

    /// Switch from program `from` (its context is saved: it is parked inside its own `SEL_NEXT`) to program `to`. A program that never ran starts at its entry; one that did is resumed inside its
    /// `SEL_NEXT` with the answer to it (1 and its request area filled, or 0 when the table is done). The stub resumes `to` instead of returning to `from`.
    fn switch(&mut self, mem: &mut dyn UserMem, r: &GateRegs, from: usize, to: usize) {
        self.frames[from] = synthyrion_hal::gate_current_frame(r);
        // CTX-FPU-1: the outgoing program's x87/SSE file is part of its context (ring-0 Rust is soft-float: the registers still hold what that program left)
        PROG_FX.save(from);
        self.running = to;
        self.switches += 1;
        let (frame, status) = if !self.started[to] {
            self.started[to] = true;
            PROG_FX.reset(to); // a first entry runs on a CLEAN file
            (synthyrion_hal::GateFrame { r11: 0x202, rcx: self.entry[to].0, user_rsp: self.entry[to].1, ..Default::default() }, 0)
        } else {
            let more = matches!(self.next(mem, self.rps[to], to), Next::Request);
            (self.frames[to], u64::from(more))
        };
        PROG_FX.load(to);
        synthyrion_hal::gate_resume(&frame, status, 0);
    }

    /// The program that is running made a gate call: judge it against the pending case. The call is made with the capability space of the task the case names (the root task or the bystander);
    /// the plant `gate_table_plant_bystander_as_root` makes the bystander's calls with the ROOT's context.
    fn call(&mut self, r: &GateRegs, mem: &mut dyn UserMem) -> GateOut {
        let Some((label, step)) = self.pending.take() else {
            self.fail(format!("the program made an unexpected call: selector {}", r.selector));
            return GateOut { status: microkernel::gate_st::INVALID, value: 0 };
        };
        let (Some(f), Some(row)) = (self.facts, self.row) else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
        let Some(k) = crate::boot_kernel_slot().as_mut() else { return GateOut { status: microkernel::gate_st::INVALID, value: 0 } };
        let owner = usize::from(matches!(step.who, Who::Bystander));
        if owner != self.running {
            self.fail(format!("step '{}': the call was made by the wrong program (the {} program ran it)", step.name, if self.running == 1 { "bystander" } else { "root" }));
        }
        let want = request(&step, self.buf, k, f.root);
        let got_regs = GateCall { selector: r.selector, cptr: r.cptr, depth: r.depth, args: r.args };
        if want != got_regs {
            self.fail(format!("step '{}': the program issued different registers than requested (want {:?}, got {:?})", step.name, want, got_regs));
        }
        let caller = if owner == 1 { f.bystander } else { f.root };
        #[cfg(feature = "gate_table_plant_bystander_as_root")]
        let caller = f.root;
        let got = k.kernel_gate(caller, got_regs, mem);
        self.script_calls += 1;
        self.calls += 1;
        self.calls_by[self.running] += 1;
        if let Err(e) = judge(row, &label, &step, &got, mem, self.buf) {
            self.fail(e);
        }
        GateOut { status: got.status, value: got.value }
    }
}

/// What the hook does when a program asks for its next call.
enum Next {
    /// The request words are in the asker's request area.
    Request,
    /// The table is done.
    Done,
    /// The next call belongs to the other program: switch to it.
    Switch(usize),
}

/// The one mutable state of the scene: written by the ring-0 hook while the program runs, read by `run` afterwards. Single core, the hook is not re-entered (interrupts are masked on the gate path).
struct Cell(UnsafeCell<Option<State>>);
// SAFETY: CLASS 4 (boot cell): one core, the BSP; the only writers are the gate hook (ring-0, interrupts masked) and `run` after the program has exited; they never overlap.
#[allow(unsafe_code)]
unsafe impl Sync for Cell {}
static STATE: Cell = Cell(UnsafeCell::new(None));
/// CTX-FPU-1: each program's x87/SSE file (0 = the root program, 1 = the bystander), saved and loaded at every switch the hook makes. The root program's first
/// entry is `synthyrion_enter_ring3`'s, which loads a pristine image itself; the bystander's is reset by `switch` before it first runs.
static PROG_FX: crate::fpuctx::FxTable<2> = crate::fpuctx::FxTable::new();

fn state() -> &'static mut State {
    // SAFETY: CLASS 4 (boot cell): see `Cell`; no reference from an earlier call is alive when this one is made (each caller uses the borrow within one call).
    #[allow(unsafe_code)]
    unsafe {
        (*STATE.0.get()).get_or_insert_with(State::new)
    }
}

fn hook(r: &GateRegs) -> GateOut {
    // ARC-KERN-031 6b: the kernel lock FIRST; the kernel borrow and the caller's memory window exist only while it is held
    let held = crate::gate_scene::GATE_BKL.enter();
    let mut ident = crate::gate_scene::Identity;
    let mut mem = held.window(synthyrion_hal::read_cr3(), &mut ident);
    let s = state();
    match r.selector {
        SEL_NEXT => {
            let me = s.running;
            s.buf = r.args[0];
            s.rps[me] = r.args[1];
            match s.next(&mut mem, r.args[1], me) {
                Next::Request => GateOut { status: 1, value: 0 },
                Next::Done if me == 0 => GateOut { status: 0, value: 0 },
                // the bystander found the table done: the root program, parked in its own SEL_NEXT, is told so
                Next::Done => {
                    s.frames[1] = synthyrion_hal::gate_current_frame(r);
                    PROG_FX.save(1); // CTX-FPU-1: the bystander's file is saved, the root program's restored, as in `switch`
                    s.running = 0;
                    s.switches += 1;
                    PROG_FX.load(0);
                    synthyrion_hal::gate_resume(&s.frames[0], 0, 0);
                    GateOut { status: 0, value: 0 }
                }
                Next::Switch(to) => {
                    s.switch(&mut mem, r, me, to);
                    GateOut { status: 0, value: 0 }
                }
            }
        }
        SEL_DONE => {
            s.typed = r.args[0];
            s.ring3 = r.args[1];
            synthyrion_hal::gate_request_exit();
            GateOut { status: 0, value: 0 }
        }
        _ => s.call(r, &mut mem),
    }
}

/// One `syscall` through the gate: `(status, value)`.
macro_rules! sc {
    ($sel:expr, $cptr:expr, $depth:expr, $a0:expr, $a1:expr, $a2:expr, $a3:expr) => {{
        let st: u64;
        let val: u64;
        // SAFETY: CLASS 1 (asm): the ring-3 syscall sequence; every register the kernel may clobber is declared (rcx and r11 by the instruction itself).
        #[allow(unsafe_code)]
        unsafe {
            core::arch::asm!("syscall", inlateout("rax") ($sel as u64) => st, inlateout("rdi") ($cptr as u64) => _, inlateout("r9") ($depth as u64) => _, inlateout("rsi") ($a0 as u64) => _,
                inlateout("rdx") ($a1 as u64) => val, inlateout("r10") ($a2 as u64) => _, inlateout("r8") ($a3 as u64) => _, lateout("rcx") _, lateout("r11") _, options(nostack));
        }
        (st, val)
    }};
}

/// **F28b: the `syscall` transport of `synthyrion_client`'s `KernelTransport`.** `regs` = `[cptr, a0, a1, a2, a3]` go to `rdi, rsi, rdx, r10, r8`; `depth` (`r9`) is the transport's own, because the typed wrappers
/// take the capability address but not the depth it is resolved at. Result `[rax, rdx]` = `[status, value]`. Under the feature `gate_table_plant_wrapperswap` the transport swaps `a0` and `a1`, so a typed
/// wrapper's register image no longer matches the case: the hook must convict it.
struct SyscallTransport {
    depth: u64,
}

impl synthyrion_client::KernelTransport for SyscallTransport {
    #[inline(never)]
    fn invoke(&mut self, selector: u32, regs: [u64; 5]) -> [u64; 2] {
        #[cfg(feature = "gate_table_plant_wrapperswap")]
        let regs = [regs[0], regs[2], regs[1], regs[3], regs[4]];
        let (st, val) = sc!(selector, regs[0], self.depth, regs[1], regs[2], regs[3], regs[4]);
        [st, val]
    }
}

/// Make the call `req` (`[selector, cptr, depth, a0, a1, a2, a3, _]`) through the TYPED wrapper of `synthyrion_client` (there is one arm for EVERY kernel wrapper, generated from the same list as the client) when the request's unused argument words are zero (a wrapper cannot
/// carry them); `None` otherwise, and the program issues the raw registers. Every listed wrapper is one whose register image must equal the case's: the hook compares them.
#[inline(never)]
fn typed_call(t: &mut SyscallTransport, req: &[u64; 8]) -> Option<[u64; 2]> {
    use synthyrion_client::{kernel, sel_kernel as s};
    let (c, a, b, d, e) = (req[1], req[3], req[4], req[5], req[6]);
    let used = |n: usize| req[3 + n..7].iter().all(|&w| w == 0);
    t.depth = req[2];
    Some(match req[0] as u32 {
        s::YIELD if used(0) => kernel::yield_now(t, c),
        s::SEND if used(1) => kernel::send(t, c, a),
        s::RECV if used(0) => kernel::recv(t, c),
        s::MAP_MEMORY if used(3) => kernel::map_memory(t, c, a, b, d),
        s::UNMAP if used(2) => kernel::unmap(t, c, a, b),
        s::VAULT_OP if used(4) => kernel::vault_op(t, c, a, b, d, e),
        s::EXIT if used(1) => kernel::exit(t, c, a),
        s::SET_PARTITION_SCHEDULE if used(2) => kernel::set_partition_schedule(t, c, a, b),
        s::RESET_PARTITION_SCHEDULE if used(0) => kernel::reset_partition_schedule(t, c),
        s::CALL if used(4) => kernel::call(t, c, a, b, d, e),
        s::REPLY if used(3) => kernel::reply(t, c, a, b, d),
        s::SEND_CAPS if used(3) => kernel::send_caps(t, c, a, b, d),
        s::RECEIVE if used(3) => kernel::receive(t, c, a, b, d),
        s::SIGNAL if used(0) => kernel::signal(t, c),
        s::WAIT if used(0) => kernel::wait(t, c),
        s::BIND_NOTIFICATION if used(1) => kernel::bind_notification(t, c, a),
        s::UNBIND_NOTIFICATION if used(0) => kernel::unbind_notification(t, c),
        s::BIND_IRQ if used(1) => kernel::bind_irq(t, c, a),
        s::UNBIND_IRQ if used(0) => kernel::unbind_irq(t, c),
        s::SET_FAULT_HANDLER if used(1) => kernel::set_fault_handler(t, c, a),
        s::CLEAR_FAULT_HANDLER if used(0) => kernel::clear_fault_handler(t, c),
        s::RESTART_TASK if used(0) => kernel::restart_task(t, c),
        s::MOVE_TASK_PARTITION if used(2) => kernel::move_task_partition(t, c, a, b),
        s::RETYPE if used(4) => kernel::retype(t, c, a, b, d, e),
        s::REVOKE_UNTYPED_STEP if used(1) => kernel::revoke_untyped_step(t, c, a),
        s::DESTROY_ROOT_UNTYPED if used(0) => kernel::destroy_root_untyped(t, c),
        s::CREATE_SCHED_CONTEXT if used(4) => kernel::create_sched_context(t, c, a, b, d, e),
        s::SET_TIMEOUT_HANDLER if used(1) => kernel::set_timeout_handler(t, c, a),
        s::CLEAR_TIMEOUT_HANDLER if used(0) => kernel::clear_timeout_handler(t, c),
        s::SCHED_CONTEXT_CONSUMED if used(0) => kernel::sched_context_consumed(t, c),
        s::SCHED_CONTEXT_YIELD_TO if used(0) => kernel::sched_context_yield_to(t, c),
        s::CONFIGURE_SCHED_CONTEXT if used(4) => kernel::configure_sched_context(t, c, a, b, d, e),
        s::BIND_SCHED_CONTEXT if used(1) => kernel::bind_sched_context(t, c, a),
        s::UNBIND_SCHED_CONTEXT if used(0) => kernel::unbind_sched_context(t, c),
        s::REPLY_RECV if used(2) => kernel::reply_recv(t, c, a, b),
        s::MINT_BADGED_ENDPOINT if used(4) => kernel::mint_badged_endpoint(t, c, a, b, d, e),
        s::SET_TASK_PRIORITY if used(1) => kernel::set_task_priority(t, c, a),
        s::SET_TASK_MCP if used(1) => kernel::set_task_mcp(t, c, a),
        s::SET_TASK_MCP_SEALED if used(2) => kernel::set_task_mcp_sealed(t, c, a, b),
        s::CLEAR_TASK_PRIORITY_SEALED if used(1) => kernel::clear_task_priority_sealed(t, c, a),
        s::CNODE_INSTALL_INITIAL if used(3) => kernel::cnode_install_initial(t, c, a, b, d),
        s::CNODE_COPY if used(2) => kernel::cnode_copy(t, c, a, b),
        s::CNODE_MINT if used(3) => kernel::cnode_mint(t, c, a, b, d),
        s::CNODE_MOVE if used(1) => kernel::cnode_move(t, c, a),
        s::CNODE_MUTATE if used(4) => kernel::cnode_mutate(t, c, a, b, d, e),
        s::CNODE_DELETE if used(0) => kernel::cnode_delete(t, c),
        s::CNODE_REVOKE_STEP if used(1) => kernel::cnode_revoke_step(t, c, a),
        s::CNODE_LOOKUP if used(1) => kernel::cnode_lookup(t, c, a),
        s::SLOT_SEND if used(2) => kernel::slot_send(t, c, a, b),
        s::HV_PROTECT if used(2) => kernel::hv_protect(t, c, a, b),
        s::EPT_CREATE if used(1) => kernel::ept_create(t, c, a),
        s::EPT_MAP if used(3) => kernel::ept_map(t, c, a, b, d),
        s::EPT_UNMAP if used(1) => kernel::ept_unmap(t, c, a),
        s::EPT_ACCESS if used(2) => kernel::ept_access(t, c, a, b),
        s::VCPU_CREATE if used(3) => kernel::vcpu_create(t, c, a, b, d),
        s::VCPU_SET_REGS if used(1) => kernel::vcpu_set_regs(t, c, a),
        s::VCPU_REGS if used(1) => kernel::vcpu_regs(t, c, a),
        s::VCPU_EXIT_INFO if used(1) => kernel::vcpu_exit_info(t, c, a),
        s::VCPU_START if used(0) => kernel::vcpu_start(t, c),
        s::VCPU_DESTROY if used(0) => kernel::vcpu_destroy(t, c),
        s::VCPU_STATE if used(0) => kernel::vcpu_state(t, c),
        s::VCPU_EXIT_COUNT if used(0) => kernel::vcpu_exit_count(t, c),
        s::TCB_SUSPEND if used(0) => kernel::tcb_suspend(t, c),
        s::TCB_RESUME if used(0) => kernel::tcb_resume(t, c),
        s::TCB_WRITE_REGISTERS if used(1) => kernel::tcb_write_registers(t, c, a),
        s::TCB_READ_REGISTERS if used(1) => kernel::tcb_read_registers(t, c, a),
        s::TCB_CONFIGURE if used(1) => kernel::tcb_configure(t, c, a),
        s::MAP_FRAME if used(4) => kernel::map_frame(t, c, a, b, d, e),
        s::FREEZE_FRAME if used(0) => kernel::freeze_frame(t, c),
        s::ASID_ASSIGN if used(1) => kernel::asid_assign(t, c, a),
        s::FRAME_FLUSH if used(2) => kernel::frame_flush(t, c, a, b),
        s::FRAME_UNIFY if used(2) => kernel::frame_unify(t, c, a, b),
        s::FRAME_UNMAP if used(2) => kernel::frame_unmap(t, c, a, b),
        s::IOSPACE_CREATE if used(1) => kernel::iospace_create(t, c, a),
        s::IOSPACE_ATTACH_DEVICE if used(2) => kernel::iospace_attach_device(t, c, a, b),
        s::IOSPACE_MAP if used(3) => kernel::iospace_map(t, c, a, b, d),
        s::IOSPACE_UNMAP if used(1) => kernel::iospace_unmap(t, c, a),
        s::IOSPACE_INVALIDATE if used(0) => kernel::iospace_invalidate(t, c),
        s::IOSPACE_DESTROY if used(1) => kernel::iospace_destroy(t, c, a),
        s::SET_TASK_PASSIVE if used(2) => kernel::set_task_passive(t, c, a, b),
        s::RING_CREATE if used(4) => kernel::ring_create(t, c, a, b, d, e),
        s::RING_ENTER if used(1) => kernel::ring_enter(t, c, a),
        s::BIND_SCHED_CONTEXT_NOTIFICATION if used(2) => kernel::bind_sched_context_notification(t, c, a, b),
        s::IRQ_HANDLER_GET if used(2) => kernel::irq_handler_get(t, c, a, b),
        s::IRQ_HANDLER_SET_NOTIFICATION if used(1) => kernel::irq_handler_set_notification(t, c, a),
        s::IRQ_HANDLER_ACK if used(0) => kernel::irq_handler_ack(t, c),
        s::IRQ_HANDLER_CLEAR if used(0) => kernel::irq_handler_clear(t, c),
        s::IRQ_CONTROL_REVOKE if used(1) => kernel::irq_control_revoke(t, c, a),
        s::ASID_POOL_MAKE if used(4) => kernel::asid_pool_make(t, c, a, b, d, e),
        s::IOPORT_ISSUE if used(4) => kernel::ioport_issue(t, c, a, b, d, e),
        s::IOPORT_IN if used(2) => kernel::ioport_in(t, c, a, b),
        s::IOPORT_OUT if used(3) => kernel::ioport_out(t, c, a, b, d),
        s::IOPORT_REVOKE if used(1) => kernel::ioport_revoke(t, c, a),
        s::VCPU_BIND if used(2) => kernel::vcpu_bind(t, c, a, b),
        s::VCPU_INJECT if used(1) => kernel::vcpu_inject(t, c, a),
        s::VCPU_INJECT_EVENT if used(4) => kernel::vcpu_inject_event(t, c, a, b, d, e),
        s::VCPU_INJECT_VIRQ if used(2) => kernel::vcpu_inject_virq(t, c, a, b),
        s::VCPU_PENDING if used(1) => kernel::vcpu_pending(t, c, a),
        s::EPT_MAP_FRAME if used(3) => kernel::ept_map_frame(t, c, a, b, d),
        s::EPT_DESTROY if used(0) => kernel::ept_destroy(t, c),
        s::EPT_RETYPE if used(4) => kernel::ept_retype(t, c, a, b, d, e),
        s::EPT_INSTALL_TABLE if used(3) => kernel::ept_install_table(t, c, a, b, d),
        s::TASK_ADMIT if used(2) => kernel::task_admit(t, c, a, b),
        s::TASK_SET_CSPACE if used(2) => kernel::task_set_cspace(t, c, a, b),
        s::DRIVER_REPORT if used(2) => kernel::driver_report(t, c, a, b),
        s::DRIVER_REPORT_READ if used(1) => kernel::driver_report_read(t, c, a),
        // F24 root-path address space (rows 142/143/144/145/146/147/148; 144 and 145 were missing too, found by the full count): the typed arms. PLANT `gate_table_plant_noarm` removes the vspace_map_exec arm, so those calls take the raw-register path and the F28b count falls short.
        s::TASK_SET_VSPACE if used(2) => kernel::task_set_vspace(t, c, a, b),
        s::VSPACE_MAP_FRAME if used(3) => kernel::vspace_map_frame(t, c, a, b, d),
        s::FRAME_FREEZE if used(0) => kernel::frame_freeze(t, c),
        #[cfg(not(feature = "gate_table_plant_noarm"))]
        s::VSPACE_MAP_EXEC if used(3) => kernel::vspace_map_exec(t, c, a, b, d),
        s::VSPACE_DONATE_TABLE if used(1) => kernel::vspace_donate_table(t, c, a),
        s::TCB_SET_IPC_BUFFER if used(1) => kernel::tcb_set_ipc_buffer(t, c, a),
        s::TCB_BIND_VSPACE if used(1) => kernel::tcb_bind_vspace(t, c, a),
        s::RVCPU_SET_REGS if used(1) => kernel::rvcpu_set_regs(t, c, a),
        s::RVCPU_REGS if used(1) => kernel::rvcpu_regs(t, c, a),
        s::RVCPU_INJECT if used(1) => kernel::rvcpu_inject(t, c, a),
        s::RVCPU_CLEAR if used(1) => kernel::rvcpu_clear(t, c, a),
        s::RVCPU_EXIT_INFO if used(1) => kernel::rvcpu_exit_info(t, c, a),
        _ => return None,
    })
}

/// The CPL-3 program: ask for a request, make exactly that call (through a typed `synthyrion_client` wrapper where one is listed, else with the raw registers), repeat until the hook says the table is done.
/// It reports how many calls went through a wrapper in the last call. No statics but its buffer, no panics.
#[inline(never)]
extern "C" fn prog_table() -> ! {
    let mut req = [0u64; 8];
    let rp = req.as_mut_ptr() as u64;
    let bp = &TABLE_BUF as *const TableBuf as u64;
    let mut t = SyscallTransport { depth: 0 };
    let mut typed = 0u64;
    let mut total = 0u64;
    loop {
        let (more, _) = sc!(SEL_NEXT, 0, 0, bp, rp, 0, 0);
        if more == 0 {
            break;
        }
        total += 1;
        if typed_call(&mut t, &req).is_some() {
            typed += 1;
        } else {
            let _ = sc!(req[0], req[1], req[2], req[3], req[4], req[5], req[6]);
        }
    }
    let _ = sc!(SEL_DONE, 0, 0, typed, total, 0, 0);
    loop {}
}

/// Run the scene; `true` when every script of every Wired row passed. `#[inline(never)]`: the scene's frame belongs to this call, not to `efi_main` for the whole boot.
#[inline(never)]
pub(crate) fn run(com1: &mut synthyrion_hal::Serial) -> bool {
    let _ = writeln!(com1, "GATE-TABLE begin: a ring-3 program makes every call of the table-driven test (VM, not bare metal when under QEMU)");
    let s = state();
    *s = State::new();
    let n_rows = s.rows.len();
    let _ = writeln!(com1, "GATE-TABLE rows: {} kernel-gate rows are Wired in synthyrion_abi::def::CALLS", n_rows);
    synthyrion_hal::set_gate_hook(hook);
    // the GDT, the kernel stack and the syscall MSRs (the same sequence the other ring-3 scenes run)
    synthyrion_hal::demo_own_gdt(com1);
    crate::gatestack::install(); // the 192 KiB gate stack (shared with the other ring-3 scenes)
    // the program calls `typed_call` and the transport: their code (and the wrappers they inline or call) must be user-accessible too, so the window spans every function the program reaches
    let (pa, ta) = (prog_table as *const () as usize as u64, typed_call as *const () as usize as u64);
    let (lo, hi) = (pa.min(ta) & !0xFFF, pa.max(ta) & !0xFFF);
    // the image is about 1 MiB and the program sits inside it: 128 pages before it and 270 after its last function span the text and the read-only data (a match's jump table lives there)
    let code = lo.saturating_sub(0x80000);
    let n_code = (hi - code) / 0x1000 + 270;
    let _ = writeln!(com1, "GATE-TABLE prog {:#x}, typed_call {:#x}", pa, ta);
    let _ = writeln!(com1, "GATE-TABLE code window: {} pages from {:#x}", n_code, code);
    let stack = &STACK as *const UStack as u64;
    let buf = &TABLE_BUF as *const TableBuf as u64;
    let mut pages: Vec<u64> = (0..n_code).map(|n| code + 0x1000 * n).collect();
    pages.push(stack);
    pages.push(stack + 0x1000);
    for n in 0..(BUF_BYTES / 0x1000) {
        pages.push(buf + 0x1000 * n);
    }
    let rsp = stack + 8192 - 8;
    let stack_b = &STACK_B as *const UStack as u64;
    pages.push(stack_b);
    pages.push(stack_b + 0x1000);
    let rsp_b = stack_b + 8192 - 8;
    state().entry = [(pa, rsp), (pa, rsp_b)];
    synthyrion_hal::run_ring3_gate(com1, prog_table as *const () as usize as u64, rsp, &pages);
    // TEAR DOWN what the scene mapped: the code window is several hundred pages wide and, left open, it kept ring-3 reach over kernel pages (on the lean image it covered the gate scene's kernel
    // probe page, so the walk accepted a kernel pointer). Every page this scene passed to `run_ring3_gate` is closed again and the count is printed, so the lines below show it.
    let closed = synthyrion_hal::revoke_user_pages(&pages);
    let _ = writeln!(com1, "GATE-TABLE teardown: {} of {} user-accessible pages closed again", closed, pages.len());
    let s = state();
    if s.pending.is_some() {
        s.fail(String::from("the program ended with a call outstanding"));
    }
    let lines = core::mem::take(&mut s.lines);
    for l in &lines {
        let _ = writeln!(com1, "{l}");
    }
    let ok = s.scripts_fail == 0 && s.ri == n_rows && s.scripts_pass > 0;
    let _ = writeln!(com1, "GATE-TABLE typed: {} of {} ring-3 calls went through synthyrion_client wrappers over a syscall KernelTransport", s.typed, s.ring3);
    let _ = writeln!(com1, "GATE-TABLE bystander: {} of {} ring-3 calls were made by the bystander program (its own stack and context; {} task switches)", s.calls_by[1], s.calls_by[0] + s.calls_by[1], s.switches);
    let _ = writeln!(com1, "GATE-TABLE summary: {} rows, {} scripts passed, {} failed, {} calls made", n_rows, s.scripts_pass, s.scripts_fail, s.calls);
    let _ = writeln!(com1, "{}", if ok { "GATE-TABLE ALL PASS" } else { "GATE-TABLE FAILED" });
    ok
}
