// SPDX-License-Identifier: LicenseRef-Synthyrion-Core-L5
// Copyright 2026 Synthyrion Systems and Technologies
//! KERNEL-MATH-6: which drops cannot unwind. The proofs below each have a conviction beside them (the same shape with a destructor
//! that CAN run user code stays a reported site).

use super::*;

#[test]
fn collections_of_plain_data_drop_without_running_user_code() {
    for t in [
        "alloc::vec::Vec<u64>",
        "alloc::vec::Vec<(u64, u64, bool)>",
        "alloc::collections::BTreeMap<u64, (alloc::collections::BTreeSet<u64>, u64)>",
        "alloc::collections::VecDeque<u64>",
        "core::option::Option<[u8; 32]>",
        "core::iter::Enumerate<alloc::vec::IntoIter<u64>>",
        "&mut [u8]",
        "alloc::string::String",
    ] {
        assert!(plain_type(t), "{t}");
    }
}

/// CONVICTION: a trait object, a closure, a generic parameter, an unknown name and a type whose `Drop` is user code are NOT plain.
#[test]
fn a_destructor_that_can_run_user_code_is_not_plain() {
    for t in [
        "alloc::boxed::Box<dyn core::ops::Fn()>",
        "alloc::vec::Vec<Box<dyn Fn()>>",
        "{owner@example.org:1:1: 1:4}",
        "T",
        "std::sync::mpsc::Sender<u64>",
        "MindVoice",
        "synthyrion_crypto::zeroize::Zeroizing<32>",
        "alloc::vec::Vec<MindVoice>",
        "core::option::Option<DeviceBuffer>",
    ] {
        assert!(!plain_type(t), "{t}");
    }
}

fn cfg_with_drop(ty: &str) -> Cfg {
    let mir = format!(
        "fn f(_1: {ty}) -> () {{\n    debug v => _1;\n    let mut _0: ();\n\n    bb0: {{\n        drop(_1) -> [return: bb1, unwind continue];\n    }}\n\n    bb1: {{\n        return;\n    }}\n}}\n"
    );
    let mut cfgs = synthyrion_vmir::parse(&mir);
    cfgs.remove(0)
}

#[test]
fn a_plain_drop_becomes_a_goto_and_a_user_destructor_stays_a_site() {
    let (g, n) = discharge_total_drops(&cfg_with_drop("alloc::vec::Vec<u64>"));
    assert_eq!(n, 1);
    assert!(matches!(g.blocks[0].terminator, Terminator::Goto(_)), "{:?}", g.blocks[0].terminator);
    let (g, n) = discharge_total_drops(&cfg_with_drop("alloc::boxed::Box<dyn core::ops::Fn()>"));
    assert_eq!(n, 0);
    assert!(matches!(g.blocks[0].terminator, Terminator::Drop { .. }), "{:?}", g.blocks[0].terminator);
}

/// Names resolve to the declaration the PATH names, not to any declaration of that name anywhere in the workspace: `Window` of the
/// microkernel's `pure.rs` is a plain struct even though another crate declares a `Window` that is not.
#[test]
fn a_module_path_names_its_own_declaration() {
    assert!(within_crate("microkernel", || plain_type("pure::Window")));
    assert!(within_crate("microkernel", || plain_type("bindings::Share")));
    assert!(!within_crate("microkernel", || plain_type("keyvault::Vault")));
    // the non-zero integers are plain (a field of that type does not make a struct non-plain): `Share::peer` is a `NonZeroU64`
    assert!(plain_type("core::num::NonZeroU64") && plain_type("NonZeroUsize"));
    // a type that merely STARTS like one is not: only the exact `core::num` names are listed
    assert!(!within_crate("microkernel", || plain_type("NonZeroU64Wrapper")));
    // a bare name in a crate that does not declare it is not guessed at
    assert!(!within_crate("synthyrion_hal", || plain_type("Task")));
}

/// P3 (the classifier bug). `Made` (microkernel `objects.rs`) and `SealedCap` (`synthyrion_capauth`) hold only plain data, but their fields name
/// `synthyrion_caps::{ObjKind, Rights}` through `use` items; the field types were resolved against the CALLING crate, found nothing, and every
/// `Vec<Made>` / `Vec<SealedCap>` drop was refused. The REAL types must resolve.
#[test]
fn p3_the_real_vec_made_and_vec_sealedcap_resolve() {
    for t in [
        "objects::Made",
        "alloc::vec::Vec<objects::Made>",
        "Made",
        "synthyrion_capauth::SealedCap",
        "alloc::vec::Vec<synthyrion_capauth::SealedCap>",
        "core::option::Option<synthyrion_capauth::SealedCap>",
    ] {
        assert!(within_crate("microkernel", || plain_type(t)), "{t} must be plain (cross-crate field names resolve in the declaring crate)");
    }
}

/// PLANT (P3): with the pre-fix resolution switched on, the same real types are refused. The test above turns RED under exactly this.
#[test]
fn p3_plant_the_old_resolution_refuses_them() {
    for t in ["objects::Made", "alloc::vec::Vec<objects::Made>", "synthyrion_capauth::SealedCap", "alloc::vec::Vec<synthyrion_capauth::SealedCap>"] {
        assert!(!with_legacy_resolution(|| within_crate("microkernel", || plain_type(t))), "{t}: the legacy resolution should refuse it");
    }
}

/// The fix must not make anything plain that has a destructor or a non-plain part: a name resolved through an import still has to be a
/// plain declaration, and the `Drop`-impl / unknown-name refusals still apply.
#[test]
fn p3_resolution_through_imports_does_not_accept_the_unaccepted() {
    for t in ["keyvault::Vault", "alloc::vec::Vec<keyvault::Vault>", "MindVoice", "synthyrion_crypto::zeroize::Zeroizing<32>"] {
        assert!(!within_crate("microkernel", || plain_type(t)), "{t}");
    }
}

#[test]
fn p3_use_items_parse() {
    let i = parse_uses("use a::{b::C, d as E, f::*, g::{self, H}};
pub(crate) use super::*;
use x::Y;");
    assert_eq!(i.names.get("C"), Some(&vec!["a".to_string(), "b".into(), "C".into()]));
    assert_eq!(i.names.get("E"), Some(&vec!["a".to_string(), "d".into()]));
    assert_eq!(i.names.get("H"), Some(&vec!["a".to_string(), "g".into(), "H".into()]));
    assert_eq!(i.names.get("g"), Some(&vec!["a".to_string(), "g".into()]));
    assert_eq!(i.names.get("Y"), Some(&vec!["x".to_string(), "Y".into()]));
    assert!(i.globs.contains(&vec!["a".to_string(), "f".into()]) && i.globs.contains(&vec!["super".to_string()]));
}

// ── P1: core::cell::Ref / RefMut ─────────────────────────────────────────────────────────────────────────────────────────────────

const P1_ONLY: Premises = Premises { scoped: true, cell_ref: true, impl_drop: false };
const P1_OFF: Premises = Premises { scoped: true, cell_ref: false, impl_drop: false };

#[test]
fn p1_exact_core_cell_paths_are_plain_whatever_the_t_is() {
    with_premises(P1_ONLY, || {
        for t in [
            "core::cell::Ref<'_, u64>",
            "core::cell::RefMut<'_, u64>",
            "std::cell::Ref<'_, u64>",
            // the `T` is NOT dropped by a `Ref`: even a `T` that is not plain (a user destructor, a trait object) does not matter
            "core::cell::Ref<'_, synthyrion_crypto::zeroize::Zeroizing<32>>",
            "core::cell::RefMut<'_, alloc::boxed::Box<dyn core::ops::Fn()>>",
            "core::option::Option<core::cell::Ref<'_, MindVoice>>",
        ] {
            assert!(plain_type(t), "{t}");
        }
    });
    // CONVICTION: with P1 off the same types are refused, so the acceptance above is the premise's and nothing else's.
    with_premises(P1_OFF, || {
        for t in ["core::cell::Ref<'_, u64>", "core::cell::RefMut<'_, u64>", "std::cell::Ref<'_, u64>"] {
            assert!(!plain_type(t), "{t} must not be plain without P1");
        }
    });
}

/// PLANT: a look-alike `Ref` (a struct of that name in another crate, with a panicking `Drop`) must stay refused, spelled every way a MIR type can name it.
#[test]
fn p1_a_lookalike_ref_with_a_panicking_drop_stays_blocked() {
    let lib = "pub struct Ref { n: u64 }\nimpl Drop for Ref { fn drop(&mut self) { panic!(\"look-alike\"); } }\npub struct RefMut { n: u64 }\nimpl Drop for RefMut { fn drop(&mut self) { panic!(\"look-alike\"); } }\n";
    let cell = "pub struct Ref<'b, T> { v: &'b T }\nimpl<'b, T> Drop for Ref<'b, T> { fn drop(&mut self) { panic!(\"look-alike\"); } }\n";
    let mine = "use other::Ref;\npub struct Holds { r: Ref }\npub struct HoldsCell { r: other::cell::Ref<'static, u64> }\n";
    let manifest = "[dependencies]
other = { path = \"../other\" }
";
    with_fixture_universe(&[("other", "lib", lib), ("other", "cell", cell), ("mine", "lib", mine), ("mine", "Cargo.toml", manifest)], || {
        // every premise on, so only the exact-path rule can be what refuses them
        let all = Premises { scoped: true, cell_ref: true, impl_drop: true };
        with_premises(all, || {
            for t in ["other::Ref", "other::RefMut", "other::cell::Ref<'_, u64>", "cell::Ref<'_, u64>", "Ref", "mine::Holds", "Holds", "HoldsCell", "core::option::Option<other::Ref>"] {
                assert!(!within_crate("mine", || plain_type(t)), "{t} must stay BLOCKED");
            }
        });
    });
    // a bare `Ref` that the file IMPORTS from core::cell is the real one
    with_fixture_universe(&[("mine", "lib", "use core::cell::Ref;\npub struct Holds<'a> { r: Ref<'a, u64> }\n")], || {
        with_premises(P1_ONLY, || assert!(within_crate("mine", || plain_type("core::cell::Ref<'_, u64>"))));
    });
}

/// The `T` behind a `Ref` is not dropped by it. Run, not argued: a `RefCell<Noisy>` is borrowed and the borrow dropped; `Noisy::drop` must not have run.
#[test]
fn p1_dropping_a_ref_does_not_drop_the_t_it_points_to() {
    use std::cell::{Cell, RefCell};
    thread_local! { static DROPS: Cell<u32> = const { Cell::new(0) }; }
    struct Noisy;
    impl Drop for Noisy {
        fn drop(&mut self) {
            DROPS.with(|d| d.set(d.get() + 1));
        }
    }
    let c = RefCell::new(Noisy);
    {
        let r = c.borrow();
        let _ = &*r;
    }
    {
        let m = c.borrow_mut();
        let _ = &*m;
    }
    assert_eq!(DROPS.with(|d| d.get()), 0, "dropping a Ref / RefMut ran the T's destructor");
    // CONTROL: the owner does run it, so the counter can move.
    drop(c);
    assert_eq!(DROPS.with(|d| d.get()), 1);
}

/// The premise read from the toolchain's own `core/src/cell.rs`.
#[test]
fn p1_the_toolchain_source_has_the_audited_shape() {
    let src = toolchain_cell_source().expect("the installed toolchain's rust-src (core/src/cell.rs) must be present, or P1 is off");
    verify_core_cell_source(&src).expect("BorrowRef / BorrowRefMut / Ref / RefMut are not the audited shape");
}

/// PLANTS on the source check: each mutation of `cell.rs` that would make the premise false is refused.
#[test]
fn p1_plants_on_the_source_check_each_turn_it_red() {
    let src = toolchain_cell_source().expect("rust-src present");
    assert!(verify_core_cell_source(&src).is_ok());
    let at = src.find("Drop for BorrowRef<'_>").expect("BorrowRef drop");
    let line = src[at..].find("debug_assert!(is_reading(borrow));").expect("the assert") + at;
    // (1) a second panic site in BorrowRef::drop
    let mut a = src.clone();
    a.insert_str(line, "assert!(borrow != 7); ");
    assert!(verify_core_cell_source(&a).is_err(), "an extra assert! in BorrowRef::drop");
    // (2) a call to user code
    let mut b = src.clone();
    b.insert_str(line, "unsafe_hook(); ");
    assert!(verify_core_cell_source(&b).is_err(), "an extra call in BorrowRef::drop");
    // (3) the arithmetic inherits the caller's overflow checks
    let mut c = src.clone();
    c.insert_str(at - 60, "#[rustc_inherit_overflow_checks] ");
    assert!(verify_core_cell_source(&c).is_err(), "inherited overflow checks");
    // (4) a Ref that owns its T
    let d = src.replacen("value: NonNull<T>,\n    borrow: BorrowRef<'b>,", "value: T,\n    borrow: BorrowRef<'b>,", 1).replacen("value: NonNull<T>,\r\n    borrow: BorrowRef<'b>,", "value: T,\r\n    borrow: BorrowRef<'b>,", 1);
    assert_ne!(d, src, "the plant must change the source");
    assert!(verify_core_cell_source(&d).is_err(), "a Ref with an owned T");
}

#[test]
fn p1_the_condition_is_off_if_either_half_appears() {
    // the ruled condition, exactly: neither build-std nor debug assertions
    for (bs, da, want) in [(false, false, true), (true, false, false), (false, true, false), (true, true, false)] {
        assert_eq!(cell_ref_premise(&BuildFacts { build_std: bs, debug_assertions: da }), want, "build_std={bs} debug_assertions={da}");
    }
    // each half is read out of real config text, on its own
    assert_eq!(build_facts_of_text("[unstable]\nbuild-std = [\"core\", \"alloc\"]\n"), BuildFacts { build_std: true, debug_assertions: false });
    assert_eq!(build_facts_of_text("cargo build -Zbuild-std=core\n"), BuildFacts { build_std: true, debug_assertions: false });
    assert_eq!(build_facts_of_text("[profile.release]\ndebug-assertions = true\n"), BuildFacts { build_std: false, debug_assertions: true });
    assert_eq!(build_facts_of_text("rustflags = [\"-C\", \"debug-assertions\"]\n"), BuildFacts { build_std: false, debug_assertions: true });
    assert_eq!(build_facts_of_text("RUSTFLAGS=-Cdebug-assertions=yes\n"), BuildFacts { build_std: false, debug_assertions: true });
    // what is not "on": an explicit off, a comment
    assert_eq!(build_facts_of_text("debug-assertions = false\n# build-std debug-assertions = true\n"), BuildFacts::default());
}

/// The scan of REAL FILES, each half planted alone: a `build-std` alone turns P1 off; `debug-assertions = true` alone turns P1 off; a clean tree leaves it on.
#[test]
fn p1_the_scan_of_real_files_turns_the_premise_off_for_each_half() {
    let base = std::env::temp_dir().join(format!("synthyrion_p1_scan_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |name: &str, body: &str| {
        let dir = base.join(name).join(".cargo");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("config.toml"), body).unwrap();
        scan_build_facts(&base.join(name))
    };
    let clean = write("clean", "[profile.release]\nopt-level = \"z\"\ndebug-assertions = false\n");
    let bs = write("build_std_alone", "[unstable]\nbuild-std = [\"core\"]\n");
    let da = write("debug_assertions_alone", "[profile.dev]\ndebug-assertions = true\n");
    assert!(bs.build_std && !clean.build_std || clean.build_std, "build-std planted alone is seen");
    assert!(!cell_ref_premise(&bs), "build-std alone turns P1 off");
    assert!(da.debug_assertions, "debug-assertions planted alone is seen");
    assert!(!cell_ref_premise(&da), "debug-assertions alone turns P1 off");
    // the clean fixture keeps P1 on unless the environment of this test run itself enables one half
    if !clean.build_std && !clean.debug_assertions {
        assert!(cell_ref_premise(&clean));
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// **A SCRIPT that uses build-std (`regen.sh`) is judged by the manifest of ITS directory.** The census main drifted (2026-11-07, nine P1 rows PROVEN -> BLOCKED on bare main) because a committed
/// `tools/synthyrion_wcet_real/regen.sh` used `-Zbuild-std` while the fixture manifest it needed was written at run time, so the scan found no manifest and turned P1 off for the WHOLE tree. A directory with the
/// script and no manifest: P1 OFF (the RED case). The same script beside a manifest that states `[profile.dev] debug-assertions = false`: P1 ON. A stated-on dev profile, or a statement under release only:
/// OFF again. (The tree-wide guard is `p1_holds_in_this_tree`, which was RED on the drifted main.)
#[test]
fn p1_a_build_std_script_needs_the_stated_dev_profile_in_its_own_directory() {
    let base = std::env::temp_dir().join(format!("synthyrion_p1_script_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let script = "#!/bin/bash
cargo build --release -Zbuild-std=core,alloc --target x86_64-unknown-none
";
    let case = |name: &str, manifest: Option<&str>| {
        let d = base.join(name);
        std::fs::create_dir_all(&d).unwrap();
        std::fs::write(d.join("regen.sh"), script).unwrap();
        if let Some(m) = manifest {
            std::fs::write(d.join("Cargo.toml"), m).unwrap();
        }
        scan_build_facts(&d)
    };
    let env_clean = !scan_build_facts(&base.join("nothing")).build_std && !scan_build_facts(&base.join("nothing")).debug_assertions;
    if env_clean {
        let no_manifest = case("no_manifest", None);
        assert!(no_manifest.build_std && !cell_ref_premise(&no_manifest), "a build-std script with no manifest must turn P1 off: {no_manifest:?}");
        let stated = case("stated_off", Some("[package]
name = \"f\"
[workspace]
[profile.release]
debug-assertions = false
[profile.dev]
debug-assertions = false
"));
        assert!(!stated.build_std && cell_ref_premise(&stated), "the stated dev profile beside the script keeps P1 on: {stated:?}");
        let dev_on = case("dev_on", Some("[package]
name = \"f\"
[workspace]
[profile.dev]
debug-assertions = true
"));
        assert!(!cell_ref_premise(&dev_on), "{dev_on:?}");
        let release_only = case("release_only", Some("[package]
name = \"f\"
[workspace]
[profile.release]
debug-assertions = false
"));
        assert!(!cell_ref_premise(&release_only), "{release_only:?}");
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// **CENSUS-P1-PREMISE-1: the EFFECTIVE scan.** P1 is off only where a build-std compilation of `core` can have debug assertions on. Four trees, planted:
///  (a) a plain HOST crate whose `Cargo.toml` states `[profile.dev] debug-assertions = true` (what the opt-2 profile unit did; it restated the default): the effective scan keeps P1 ON, the text rule (kept) turns it OFF;
///  (b) a build-std crate that states it in its OWN manifest: P1 OFF (both rules);
///  (c) a build-std crate whose WORKSPACE ROOT's `[profile.release]` states it: P1 OFF (the root is the profile root);
///  (d) a host crate stating it NEXT TO a clean build-std crate: P1 stays ON.
/// And a `debug-assertions = true` in a config file or script is still counted anywhere (only a plain-host `Cargo.toml` stops counting).
#[test]
fn p1_the_effective_scan_counts_debug_assertions_only_where_a_build_std_build_can_see_them() {
    let base = std::env::temp_dir().join(format!("synthyrion_p1_effective_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let put = |rel: &str, body: &str| {
        let f = base.join(rel);
        std::fs::create_dir_all(f.parent().unwrap()).unwrap();
        std::fs::write(f, body).unwrap();
    };
    let std_cfg = "[unstable]\nbuild-std = [\"core\"]\n";
    let off = "[package]\nname = \"c\"\n[workspace]\n[profile.dev]\ndebug-assertions = false\n";
    // (a)
    put("a_host/crates/h/Cargo.toml", "[package]\nname = \"h\"\n[profile.dev]\ndebug-assertions = true\n");
    // (b)
    put("b_own/img/.cargo/config.toml", std_cfg);
    put("b_own/img/Cargo.toml", "[package]\nname = \"i\"\n[workspace]\n[profile.dev]\ndebug-assertions = false\n[profile.release]\ndebug-assertions = true\n");
    // (c) the member states nothing; the workspace root above it states release = true and dev = false
    put("c_root/Cargo.toml", "[workspace]\nmembers = [\"img\"]\n[profile.dev]\ndebug-assertions = false\n[profile.release]\ndebug-assertions = true\n");
    put("c_root/img/.cargo/config.toml", std_cfg);
    put("c_root/img/Cargo.toml", "[package]\nname = \"i\"\n");
    // (d) a clean build-std crate and, beside it, a host crate that states it
    put("d_both/img/.cargo/config.toml", std_cfg);
    put("d_both/img/Cargo.toml", off);
    put("d_both/host/Cargo.toml", "[package]\nname = \"h\"\n[profile.dev]\ndebug-assertions = true\n");
    // a script outside any manifest: still counted
    put("e_script/run.sh", "RUSTFLAGS=\"-C debug-assertions=on\" cargo build\n");
    let env_clean = !scan_build_facts(&base.join("nothing")).build_std && !scan_build_facts(&base.join("nothing")).debug_assertions;
    if env_clean {
        let a = (scan_build_facts(&base.join("a_host")), scan_build_facts_text_rule(&base.join("a_host")));
        assert!(cell_ref_premise(&a.0), "(a) a host manifest stating debug-assertions does not turn P1 off: {:?}", a.0);
        assert!(!cell_ref_premise(&a.1), "(a) the text rule (kept) did turn it off: that is the false positive this fixes: {:?}", a.1);
        for (name, rule) in [("b_own", "own manifest"), ("c_root", "workspace root's [profile.release]")] {
            let (eff, txt) = (scan_build_facts(&base.join(name)), scan_build_facts_text_rule(&base.join(name)));
            assert!(eff.debug_assertions && !cell_ref_premise(&eff), "({name}) a build-std crate stating it in its {rule} turns P1 off: {eff:?}");
            assert_eq!(eff, txt, "({name}) both rules agree where a build-std build can see the statement");
        }
        let d = scan_build_facts(&base.join("d_both"));
        assert!(!d.build_std && !d.debug_assertions && cell_ref_premise(&d), "(d) a host crate stating it beside a clean build-std crate keeps P1 on: {d:?}");
        let e = scan_build_facts(&base.join("e_script"));
        assert!(e.debug_assertions && !cell_ref_premise(&e), "a script that sets it is still counted: {e:?}");
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// THIS tree: the kernel's build configuration enables neither, and the premise holds. (If this goes red, P1 is off in the census and the message names the half.)
#[test]
fn p1_holds_in_this_tree() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
    let f = scan_build_facts(&root);
    assert!(!f.build_std, "a build-std appears under 10_core/synthyrion_os: P1 is off");
    assert!(!f.debug_assertions, "debug assertions are enabled in a profile or RUSTFLAGS under 10_core/synthyrion_os: P1 is off");
    assert!(cell_ref_premise_holds());
}

/// MEASURED, not argued: with debug assertions ON for the user crate, the prebuilt `core`'s `BorrowRef::drop` contains no panic path (the `debug_assert!` was expanded
/// when `core` was compiled). The CONTROL compiles a `debug_assert!` of its own under the same flags and does contain one, so the probe can fail.
#[test]
fn p1_the_prebuilt_core_drop_has_no_panic_even_with_debug_assertions_on() {
    let dir = std::env::temp_dir().join(format!("synthyrion_p1_probe_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let ir_of = |name: &str, src: &str| -> String {
        let f = dir.join(format!("{name}.rs"));
        std::fs::write(&f, src).unwrap();
        let out = dir.join(format!("{name}.ll"));
        // synthyrion-sast: allow runtime-process-spawn -- a TEST that compiles a two-line probe with the host rustc under `-C debug-assertions=on` to measure that the prebuilt core's BorrowRef::drop has no panic path (fixed arguments, a temp directory, no network); not shipped code
        let o = std::process::Command::new("rustc")
            .args(["--edition", "2021", "--crate-type=lib", "-C", "debug-assertions=on", "-C", "opt-level=0", "--emit=llvm-ir", "-o"])
            .arg(&out)
            .arg(&f)
            .output()
            .expect("rustc runs");
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        std::fs::read_to_string(out).unwrap()
    };
    let probe = ir_of("probe", "pub fn f(r: core::cell::Ref<'_, u64>, m: core::cell::RefMut<'_, u64>) -> u64 { *r ^ (*m & 1) }\n");
    let ir_lines: Vec<&str> = probe.lines().collect();
    let mut checked = 0;
    for (i, l) in ir_lines.iter().enumerate() {
        if l.starts_with("define ") && l.contains("BorrowRef") && l.contains("drop") && !l.contains("drop_in_place") {
            let end = ir_lines[i..].iter().position(|x| *x == "}").map(|e| i + e).unwrap_or(ir_lines.len() - 1);
            let body = ir_lines[i..=end].join("\n");
            assert!(!body.contains("panic"), "a BorrowRef drop contains a panic path:\n{body}");
            checked += 1;
        }
    }
    assert_eq!(checked, 2, "both BorrowRef::drop and BorrowRefMut::drop must be instantiated in the probe IR and checked");
    // CONTROL: the same flags DO compile a debug_assert! into user code
    let control = ir_of("control", "pub fn g(x: u64) { debug_assert!(x > 1); }\n");
    assert!(control.contains("panic"), "the control must contain a panic path, or this probe cannot fail");
    let _ = std::fs::remove_dir_all(&dir);
}

// ── P2: a Drop type whose drop fn is measured PROVEN ─────────────────────────────────────────────────────────────────────────────

const FX: &str = "\
pub struct Guard { n: u64 }
impl Drop for Guard { fn drop(&mut self) { self.n = 0; } }
pub struct Holder { g: Guard, k: u32 }
pub struct Panicky { n: u64 }
impl Drop for Panicky { fn drop(&mut self) { panic!(\"boom\"); } }
pub struct Wraps { p: Panicky }
pub struct VecDrop { v: Vec<u64> }
impl Drop for VecDrop { fn drop(&mut self) { self.v.clear(); } }
pub struct HoldsVecDrop { x: VecDrop }
pub struct Gen<T> { t: T }
impl<T> Drop for Gen<T> { fn drop(&mut self) {} }
";
const P2_ON: Premises = Premises { scoped: true, cell_ref: false, impl_drop: true };

fn proven(types: &[&str]) -> BTreeSet<String> {
    types.iter().map(|t| format!("fx::{t}")).collect()
}

#[test]
fn p2_a_drop_type_is_plain_only_when_its_drop_fn_is_in_the_proven_set_and_it_is_recursive() {
    with_fixture_universe(&[("fx", "lib", FX)], || {
        with_premises(P2_ON, || {
            let at = |t: &str, set: &[&str]| within_crate("fx", || with_proven_drops(&proven(set), || plain_type(t)));
            // nothing proven: nothing accepted, and every dependant is refused with it
            assert!(!at("Guard", &[]) && !at("Holder", &[]) && !at("alloc::vec::Vec<Holder>", &[]));
            // Guard's drop proven: Guard, and the struct that holds it, and an Option of that, are accepted
            assert!(at("Guard", &["Guard"]) && at("Holder", &["Guard"]) && at("core::option::Option<Holder>", &["Guard"]));
            // PLANT: Guard's drop becomes BLOCKED (not in the set) -> every dependant is re-blocked
            assert!(!at("Holder", &[]) && !at("core::option::Option<Holder>", &[]));
            // a type with a panicking Drop stays BLOCKED, and so does whatever holds it: it is never in the set
            assert!(!at("Panicky", &["Guard"]) && !at("Wraps", &["Guard"]));
            // CONTROL (the plant can fail): were the panicking type's drop wrongly listed as proven, it WOULD be accepted
            assert!(at("Panicky", &["Panicky"]) && at("Wraps", &["Panicky"]));
            // P2 off: nothing with an impl Drop is accepted whatever the set says
            assert!(!within_crate("fx", || with_premises(Premises { impl_drop: false, ..P2_ON }, || with_proven_drops(&proven(&["Guard"]), || plain_type("Guard")))));
        });
    });
}

/// P2 ruling 2: heap deallocation is not accepted inside a Drop type while the allocator is not measured PROVEN. And a generic Drop type is never accepted.
#[test]
fn p2_box_vec_and_generic_drop_types_are_not_accepted() {
    with_fixture_universe(&[("fx", "lib", FX)], || {
        with_premises(P2_ON, || {
            let all = proven(&["Guard", "VecDrop", "Gen", "Panicky"]);
            let at = |t: &str| within_crate("fx", || with_proven_drops(&all, || with_heap_premise(false, || plain_type(t))));
            assert!(!at("VecDrop") && !at("HoldsVecDrop"), "a Drop type that owns a Vec");
            assert!(at("Gen<u64>"), "a generic Drop type is judged by its fields with the arguments substituted (see the generic tests)");
            assert!(!at("Gen<alloc::vec::Vec<u64>>"), "a heap-owning T stays refused with the premise off");
            assert!(at("Guard"), "control: the plain one is accepted from the same set");
        });
    });
}

#[test]
fn p2_a_name_declared_twice_is_never_accepted() {
    let other = "pub struct Guard { n: u64 }\nimpl Drop for Guard { fn drop(&mut self) {} }\n";
    with_fixture_universe(&[("fx", "lib", FX), ("fy", "lib", other)], || {
        with_premises(P2_ON, || {
            assert!(!within_crate("fx", || with_proven_drops(&proven(&["Guard"]), || plain_type("Guard"))), "two declarations of one name: the path could name either");
        });
    });
}

fn temp_crate(tag: &str, lib: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("synthyrion_p2_{}_{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Cargo.toml"), format!("[package]\nname = \"fxp2_{tag}\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[lib]\npath = \"src/lib.rs\"\n\n[workspace]\n")).unwrap();
    std::fs::write(dir.join("src").join("lib.rs"), lib).unwrap();
    dir
}

/// END TO END, through the real census machinery (extract MIR, classify, fixpoint): `user` drops a `Holder` that holds a `Guard`. With a Guard whose `drop` is PROVEN, `user`
/// is PROVEN by P2; with the same Guard given an unchecked add (`drop` BLOCKED), `user` is BLOCKED again: the dependant re-blocks. With P2 off it is BLOCKED too.
#[test]
fn p2_end_to_end_a_blocked_drop_fn_re_blocks_every_dependant() {
    let lib = |guard_body: &str| {
        format!("#![forbid(unsafe_code)]\npub struct Guard {{ pub n: u64 }}\nimpl Drop for Guard {{ fn drop(&mut self) {{ {guard_body} }} }}\npub struct Holder {{ pub g: Guard, pub k: u32 }}\npub fn user(h: Holder) -> u64 {{ h.k as u64 }}\n")
    };
    let run = |tag: &str, text: String, p: Premises| -> bool {
        let dir = temp_crate(tag, &text);
        let krate = dir.file_name().unwrap().to_string_lossy().to_string();
        let r = with_fixture_universe(&[(krate.as_str(), "lib", text.as_str())], || {
            with_premises(p, || with_heap_premise(false, || crate::loops::classify_crate(&dir).expect("the fixture crate classifies")))
        });
        let state: Vec<bool> = r.functions.iter().filter(|(n, _)| n.ends_with("user")).map(|(_, v)| v.panic_free_proven()).collect();
        let _ = std::fs::remove_dir_all(&dir);
        assert!(!state.is_empty(), "the fixture's `user` was not found");
        state.iter().all(|b| *b)
    };
    assert!(run("good", lib("self.n = 0;"), P2_ON), "user must be PROVEN through a PROVEN Guard::drop");
    // PLANT: an unchecked add in Guard::drop -> BLOCKED drop fn -> the dependant is BLOCKED
    assert!(!run("planted", lib("self.n = self.n + 1;"), P2_ON), "user must re-block when Guard::drop is BLOCKED");
    // P2 off: the proven Guard is not enough (the drop is a site again)
    assert!(!run("off", lib("self.n = 0;"), Premises { impl_drop: false, ..P2_ON }), "with P2 off the Holder drop stays a site");
}

// ── THE PREMISES SWITCH CAN ONLY TURN THINGS OFF ─────────────────────────────────────────────────────────────────────────────────

/// PLANT: with `build-std` planted in (alone), then `debug-assertions` planted in (alone), then both, a switch that asks for EVERYTHING (`p3,p1,p2`, `all`, or nothing)
/// still leaves P1 OFF: the switch is bounded by the measured condition. A request can only subtract.
#[test]
fn the_premises_switch_can_never_turn_p1_on_against_the_build_facts() {
    for (what, facts) in [
        ("build-std alone", BuildFacts { build_std: true, debug_assertions: false }),
        ("debug-assertions alone", BuildFacts { build_std: false, debug_assertions: true }),
        ("both", BuildFacts { build_std: true, debug_assertions: true }),
    ] {
        for want in ["p3,p1,p2", "all", "", "P1", "p1"] {
            let p = premises_from_facts(want, &facts, true);
            assert!(!p.cell_ref, "{what} is planted in, SYNTHYRION_CENSUS_PREMISES={want:?} asked for p1, and P1 came ON: the switch must only subtract");
        }
        // the other premises are not touched by a P1 fact
        let p = premises_from_facts("p3,p1,p2", &facts, true);
        assert!(p.scoped && p.impl_drop, "{what}: only P1 depends on the build facts");
    }
    // an unverifiable toolchain source is the same: P1 off however it is asked for
    assert!(!premises_from_facts("p3,p1,p2", &BuildFacts::default(), false).cell_ref);
    // CONTROL: with a clean configuration and a verified source the same request does turn P1 on, so the assertions above can fail
    assert_eq!(premises_from_facts("p3,p1,p2", &BuildFacts::default(), true), Premises { scoped: true, cell_ref: true, impl_drop: true });
}

/// Any request is a SUBSET of the full set; none is ever more.
#[test]
fn the_premises_switch_only_ever_yields_a_subset_of_the_full_set() {
    let full = premises_from_facts("all", &BuildFacts::default(), true);
    let le = |a: bool, b: bool| !a || b;
    for want in ["legacy", "p3", "p1", "p2", "p3,p1", "p1,p2", "", "garbage", "p9,p1", "ALL"] {
        for ok in [true, false] {
            let p = premises_from_facts(want, &BuildFacts::default(), ok);
            assert!(le(p.scoped, full.scoped) && le(p.cell_ref, full.cell_ref) && le(p.impl_drop, full.impl_drop), "{want:?} ok={ok}");
        }
    }
    assert_eq!(premises_from_facts("legacy", &BuildFacts::default(), true), Premises::LEGACY);
}

/// The switch reads nothing but the premise names: it cannot set the allocator premise, which is computed from the measurement (HEAP-POINTER-HALF-1).
#[test]
fn the_premises_switch_cannot_reach_the_allocator_or_pointer_half_switches() {
    let drop_src = include_str!("dropfree.rs");
    let census_src = include_str!("census.rs");
    let needle = concat!("SYNTHYRION_CENSUS", "_PREMISES");
    assert_eq!(drop_src.matches(&format!("env::var(\"{needle}\")")).count(), 1, "the environment knob is read in exactly one place");
    assert!(!census_src.contains(&format!("env::var(\"{needle}\")")), "census.rs must not read the premises knob");
    // there is no constant to flip: both are computed from the measurement
    assert!(!census_src.contains("POINTER_HALF_OWNER_ACCEPTED: bool") && !drop_src.contains("const ALLOCATOR_DEALLOC_PROVEN"));
}

// ── HEAP-POINTER-HALF-1: the heap clause of P2 ────────────────────────────────────────────────────────────────────────────────────

/// With the allocator premise OFF a Drop type that owns a Vec is refused; with it ON (forced here, as the census only does from a measurement) it is accepted when its `drop`
/// fn is in the proven set; a generic one and one whose drop is not proven stay refused either way.
#[test]
fn p2_heap_clause_follows_the_allocator_premise() {
    with_fixture_universe(&[("fx", "lib", FX)], || {
        with_premises(P2_ON, || {
            let all = proven(&["Guard", "VecDrop", "Gen"]);
            let at = |t: &str, heap: bool| within_crate("fx", || with_proven_drops(&all, || with_heap_premise(heap, || plain_type(t))));
            assert!(!at("VecDrop", false) && !at("HoldsVecDrop", false), "premise off: a Drop type that owns a Vec is refused");
            assert!(at("VecDrop", true) && at("HoldsVecDrop", true), "premise on: accepted through its proven drop fn");
            assert!(!at("Gen<Panicky>", true), "a generic Drop type owning a T with a panicking Drop is refused whatever the premise says");
            assert!(!at("Panicky", true) && !at("Wraps", true), "a drop fn that is not proven stays BLOCKED with the premise on");
            // the premise on without the type in the proven set: still refused (the premise widens the glue, never the drop fn requirement)
            assert!(!within_crate("fx", || with_proven_drops(&proven(&[]), || with_heap_premise(true, || plain_type("VecDrop")))));
        });
    });
}

/// The premise is the conjunction of its measured halves; removing any one drops it. PLANT (b): without the pointer half's tests the frees are BLOCKED again.
#[test]
fn p2_heap_premise_needs_the_rows_and_both_pointer_half_tests() {
    let ok = crate::census::HeapFacts { in_scope: true, rows: 12, rows_proven: 12, mapping_test: true, isr_scan_test: true };
    assert!(crate::census::allocator_premise(&ok), "control: every condition present");
    let broken = [
        crate::census::HeapFacts { in_scope: false, ..ok },
        crate::census::HeapFacts { rows: 0, rows_proven: 0, ..ok },
        crate::census::HeapFacts { rows_proven: 11, ..ok },
        crate::census::HeapFacts { mapping_test: false, ..ok },
        crate::census::HeapFacts { isr_scan_test: false, ..ok },
    ];
    for f in broken {
        assert!(!crate::census::allocator_premise(&f), "{f:?}");
    }
    // and through the classifier: the premise computed WITHOUT the mapping test is what the heap clause sees
    let no_mapping = crate::census::allocator_premise(&crate::census::HeapFacts { mapping_test: false, ..ok });
    with_fixture_universe(&[("fx", "lib", FX)], || {
        with_premises(P2_ON, || {
            let all = proven(&["VecDrop"]);
            let with_ok = within_crate("fx", || with_proven_drops(&all, || with_heap_premise(crate::census::allocator_premise(&ok), || plain_type("VecDrop"))));
            let without = within_crate("fx", || with_proven_drops(&all, || with_heap_premise(no_mapping, || plain_type("VecDrop"))));
            assert!(with_ok && !without, "removing the pointer half's mapping test must send the free back to BLOCKED");
        });
    });
}

/// The env switch only subtracts the heap clause too: `noheap`, `legacy` and any list without `p2` turn it off; nothing turns it on.
#[test]
fn p2_the_switch_can_only_turn_the_heap_clause_off() {
    assert!(heap_switch_allows("") && heap_switch_allows("all") && heap_switch_allows("p3,p1,p2"));
    assert!(!heap_switch_allows("noheap") && !heap_switch_allows("p3,p1,p2,NoHeap"));
    // with the MEASURED premise true, only a configuration that keeps p2 and does not say noheap leaves the clause on; every request is a subtraction
    assert!(heap_clause(true, "", true) && heap_clause(true, "all", true) && heap_clause(true, "p3,p1,p2", true));
    for want in ["legacy", "p3,p1", "p1", "noheap", "p3,p1,p2,noheap"] {
        let p = premises_from_facts(want, &BuildFacts::default(), true);
        assert!(!heap_clause(p.impl_drop, want, true), "{want}: the clause must be off");
    }
    // and it is never on without the measurement, whatever is requested
    assert!(!heap_clause(true, "all", false));
    // and the premise is not a constant anywhere
    assert!(!include_str!("dropfree.rs").contains("pub const ALLOCATOR_DEALLOC_PROVEN"));
    assert!(!include_str!("census.rs").contains("pub const POINTER_HALF_OWNER_ACCEPTED"));
    assert_eq!(crate::census::POINTER_HALF_RULING, "HEAP-POINTER-HALF-1");
}

/// END TO END through the census machinery: a pool whose Drop frees a Vec. Premise off: its user is BLOCKED. Premise on (forced): PROVEN, and the row's note reads
/// "P2 (pointer half argued, not proven)", never plain.
#[test]
fn p2_end_to_end_a_vec_owning_drop_type_rests_on_the_heap_premise_and_says_so() {
    let lib = "#![forbid(unsafe_code)]\npub struct Pool { pub v: Vec<u64> }\nimpl Drop for Pool { fn drop(&mut self) { self.v.clear(); } }\npub fn use_pool(p: Pool) -> u64 { 7 }\n";
    let run = |tag: &str, heap: bool| -> (bool, Vec<String>) {
        let dir = temp_crate(tag, lib);
        let krate = dir.file_name().unwrap().to_string_lossy().to_string();
        let r = with_fixture_universe(&[(krate.as_str(), "lib", lib)], || {
            with_premises(P2_ON, || with_heap_premise(heap, || crate::loops::classify_crate(&dir).expect("the fixture crate classifies")))
        });
        let proven = r.functions.iter().filter(|(n, _)| n.ends_with("use_pool")).all(|(_, v)| v.panic_free_proven());
        let notes = r.drop_premises.iter().filter(|(n, _)| n.ends_with("use_pool")).flat_map(|(_, v)| v.clone()).collect();
        let _ = std::fs::remove_dir_all(&dir);
        (proven, notes)
    };
    let (off, _) = run("heap_off", false);
    assert!(!off, "without the allocator premise the Vec-owning Drop type is a site");
    let (on, notes) = run("heap_on", true);
    assert!(on, "with the allocator premise its user is PROVEN");
    assert!(notes.iter().any(|n| n == "P2 (pointer half argued, not proven)"), "the flipped row must say what it rests on: {notes:?}");
}

/// MIR prints `core::cell::Ref` as a bare `Ref<'_, T>` (rustc trims a path whose name is unique in the build). A bare `Ref` / `RefMut` at the top level is accepted ONLY when no
/// declaration of that name is visible to the unit (its own crate or a workspace dependency); a look-alike there keeps it BLOCKED.
#[test]
fn p1_a_bare_ref_is_core_cell_ref_only_when_nothing_of_that_name_is_visible() {
    let bare = |krate: &str, p: Premises| within_crate(krate, || with_premises(p, || plain_type("Ref<'_, synthyrion_crypto::zeroize::Zeroizing<32>>") && plain_type("RefMut<'_, u64>")));
    let dep = "[dependencies]
other = { path = \"../other\" }
";
    // nothing named Ref anywhere: the real one
    with_fixture_universe(&[("mine", "lib", "pub struct X { n: u64 }
")], || {
        assert!(bare("mine", P1_ONLY));
        assert!(!bare("mine", P1_OFF), "with P1 off it is refused");
        assert!(!bare("", P1_ONLY), "no unit context: refused");
    });
    // a look-alike in the unit itself, as a struct / as a trait: refused
    with_fixture_universe(&[("mine", "lib", "pub struct Ref { n: u64 }
impl Drop for Ref { fn drop(&mut self) { panic!(); } }
")], || assert!(!bare("mine", P1_ONLY)));
    with_fixture_universe(&[("mine", "lib", "pub trait Ref {}
")], || assert!(!bare("mine", P1_ONLY)));
    // a look-alike in a crate the unit depends on: refused; in an unrelated crate (not in this build): the real one
    let other = "pub struct Ref { n: u64 }
impl Drop for Ref { fn drop(&mut self) { panic!(); } }
pub struct RefMut { n: u64 }
";
    with_fixture_universe(&[("other", "lib", other), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", dep)], || assert!(!bare("mine", P1_ONLY)));
    with_fixture_universe(&[("other", "lib", other), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", "[dependencies]
")], || assert!(bare("mine", P1_ONLY)));
    // the dependency is followed transitively
    let mid = "[dependencies]
other = { path = \"../other\" }
";
    with_fixture_universe(&[("other", "lib", other), ("mid", "lib", "pub struct M;
"), ("mid", "Cargo.toml", mid), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", "[dependencies]
mid = { path = \"../mid\" }
")], || {
        assert!(!bare("mine", P1_ONLY))
    });
}

/// MIR prints a dependency's type by its bare name (`Vec<SealedCap>`). At the top level a bare name the unit's crate does not declare resolves to the ONE declaration in its
/// dependency closure; none, two, or one outside the closure leave it BLOCKED; one with a destructor is still refused.
#[test]
fn p3_a_bare_dependency_type_resolves_only_to_the_unique_declaration_in_the_closure() {
    let dep = "pub struct Cap { a: u64, b: [u8; 4] }
";
    let manifest = "[dependencies]
dep = { path = \"../dep\" }
";
    let at = |sources: &[(&str, &str, &str)], t: &str| with_fixture_universe(sources, || with_premises(P2_ON, || within_crate("mine", || plain_type(t))));
    let base = [("dep", "lib", dep), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", manifest)];
    assert!(at(&base, "Cap") && at(&base, "alloc::vec::Vec<Cap>") && at(&base, "core::option::Option<Cap>"), "the unique dependency declaration resolves");
    // not a dependency: the declaration is not part of this build
    assert!(!at(&[("dep", "lib", dep), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", "[dependencies]
")], "Cap"));
    // two declarations in the closure: ambiguous
    assert!(!at(&[("dep", "lib", dep), ("dep2", "lib", dep), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", "[dependencies]
dep = {}
dep2 = {}
")], "Cap"));
    // a dependency type with a user destructor is still refused
    let bad = "pub struct Cap { a: u64 }
impl Drop for Cap { fn drop(&mut self) { panic!(); } }
";
    assert!(!at(&[("dep", "lib", bad), ("mine", "lib", "pub struct X;
"), ("mine", "Cargo.toml", manifest)], "Cap"));
    // and with the pre-P3 resolution (the plant) it is not found at all
    assert!(!with_fixture_universe(&base, || with_legacy_resolution(|| within_crate("mine", || plain_type("Cap")))));
}

// ── P2 for generic Drop types: arguments substituted into the fields ─────────────────────────────────────────────────────────────

const FXG: &str = "\
pub struct Guard { n: u64 }
impl Drop for Guard { fn drop(&mut self) { self.n = 0; } }
pub struct Panicky { n: u64 }
impl Drop for Panicky { fn drop(&mut self) { panic!(\"boom\"); } }
pub struct Wraps { p: Panicky }
pub struct Gen<T> { t: T, n: u64 }
impl<T> Drop for Gen<T> { fn drop(&mut self) { self.n = 0; } }
pub struct Hold<'a, T> { r: &'a mut T, k: u64 }
impl<'a, T> Drop for Hold<'a, T> { fn drop(&mut self) { self.k = 0; } }
pub struct Pair<A, B> { a: A, b: B }
impl<A, B> Drop for Pair<A, B> { fn drop(&mut self) {} }
pub struct Tbl<const N: usize> { a: [u64; N], v: Vec<u64> }
pub struct TblT<const N: usize, T> { a: [u64; N], t: T }
pub struct TblP<const N: usize> { p: Panicky }
pub struct Plain2<T> { t: T, n: u64 }
pub struct Nest<T> { inner: Plain2<T>, v: Vec<T> }
pub enum Choice<T> { A(T), B }
pub struct LtP<'a> { r: &'a u64, p: Panicky }
pub struct LtOk<'a> { r: &'a u64, n: u64 }
";

#[test]
fn p2_a_generic_drop_type_is_judged_by_its_fields_with_the_arguments_substituted() {
    with_fixture_universe(&[("fx", "lib", FXG)], || {
        with_premises(P2_ON, || {
            let set = proven(&["Gen", "Hold", "Pair", "Guard"]);
            let at = |t: &str, heap: bool| within_crate("fx", || with_proven_drops(&set, || with_heap_premise(heap, || plain_type(t))));
            // a plain argument: accepted
            assert!(at("Gen<u64>", false) && at("Gen<Guard>", false), "Gen<u64> / Gen<Guard> (Guard's drop is proven)");
            assert!(at("Pair<u64, Guard>", false));
            // PLANT: a generic wrapper that OWNS a T whose Drop panics (Panicky's drop is not proven) stays BLOCKED, however the wrapper is spelled
            assert!(!at("Gen<Panicky>", false) && !at("Gen<Wraps>", false) && !at("Pair<u64, Panicky>", false) && !at("core::option::Option<Gen<Panicky>>", false));
            // CONTROL: were Panicky's drop wrongly proven, the same type WOULD be accepted, so the plant can fail
            assert!(within_crate("fx", || with_proven_drops(&proven(&["Gen", "Panicky"]), || with_heap_premise(false, || plain_type("Gen<Panicky>")))));
            // a wrapper that holds only a REFERENCE to its T never drops the T: judged by its actual fields, any T
            assert!(at("Hold<'_, Panicky>", false) && at("Hold<'_, u64>", false));
            // the wrapper's own drop must be proven
            assert!(!within_crate("fx", || with_proven_drops(&proven(&["Guard"]), || plain_type("Gen<u64>"))));
            // argument count mismatch, and a bare generic Drop type (no arguments to substitute)
            assert!(!at("Gen<u64, u64>", false) && !at("Gen", false) && !at("Hold<u64>", false));
            // heap-owning argument: refused with the allocator premise off (the argument is judged under the same rule as the fields), accepted with it on
            assert!(!at("Gen<alloc::vec::Vec<u64>>", false) && !at("Pair<u64, alloc::boxed::Box<u64>>", false));
            assert!(at("Gen<alloc::vec::Vec<u64>>", true) && at("Pair<u64, alloc::boxed::Box<u64>>", true));
        });
    });
}

// ── P4: generic only over lifetimes / consts (PREPARED, OFF) ──────────────────────────────────────────────────────────────────

#[test]
fn p4_is_on_by_the_owner_ruling_and_lifts_only_lifetime_and_const_generics() {
    assert!(P4_OWNER_RULING.is_some_and(|r| r.contains("CENSUS-P4")), "P4 cites the owner's ruling CENSUS-P4");
    assert!(!include_str!("dropfree.rs").contains("SYNTHYRION_CENSUS_P4"), "nothing in the environment turns P4 on");
    with_fixture_universe(&[("fx", "lib", FXG)], || {
        with_premises(P2_ON, || {
            let at = |t: &str| within_crate("fx", || plain_type(t));
            // the ruling: on
            assert!(at("Tbl<4>") && at("core::option::Option<Tbl<4>>"), "consts only: judged by its fields (an array and a Vec of plain words)");
            assert!(with_p4(false, || !at("Tbl<4>")), "CONTROL: with P4 forced off the same type is refused, so the acceptance is P4's");
            assert!(at("TblT<4, u64>") && !at("TblT<4, Panicky>"), "a type parameter is substituted (a plain argument is plain, a panicking-Drop one is not)");
            // PLANTS: a lifetime- or const-generic wrapper holding a field with a panicking Drop stays BLOCKED
            assert!(!at("TblP<4>") && !at("LtP<'_>") && !at("core::option::Option<LtP<'_>>"), "its field is a type with a panicking Drop");
            assert!(at("LtOk<'_>"), "control: a lifetime-generic wrapper of plain fields");
            assert!(!at("Tbl<4, 5>"), "argument count mismatch");
            assert!(at("Tbl"), "bare, no type parameter: the same fields");
        });
    });
}

/// The `synthyrion_kheal` tables P4 would admit have no destructor of their own and hold only words: arrays and Vecs of `u64` / `u32`.
#[test]
fn p4_the_guarded_tables_are_drop_free_by_their_fields() {
    let kheal = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("synthyrion_kheal").join("src");
    let mut text = String::new();
    for e in std::fs::read_dir(&kheal).unwrap().filter_map(|e| e.ok()) {
        if e.path().extension().is_some_and(|x| x == "rs") {
            text.push_str(&std::fs::read_to_string(e.path()).unwrap());
        }
    }
    assert!(!text.contains("Drop for"), "synthyrion_kheal has a Drop impl: P4 would have to examine it");
    let at = |t: &str| within_crate("microkernel", || plain_type(t));
    with_p4(false, || {
        assert!(!at("synthyrion_kheal::Guarded<512, 18446744073709551519>") && !at("synthyrion_kheal::GuardedVec<18446744073709551615>"), "P4 off: refused");
    });
    with_p4(true, || {
        assert!(at("synthyrion_kheal::Guarded<512, 18446744073709551519>"), "Guarded");
        assert!(at("synthyrion_kheal::GuardedVec<18446744073709551615>"), "GuardedVec");
        assert!(at("alloc::boxed::Box<synthyrion_kheal::Guarded<512, 18446744073709551519>>"));
    });
}

/// END TO END through the census machinery: a generic wrapper with a PROVEN drop around a plain T is PROVEN; around a T whose drop is BLOCKED it is BLOCKED (the plant).
#[test]
fn p2_end_to_end_a_generic_wrapper_follows_the_drop_of_its_argument() {
    let lib = "#![forbid(unsafe_code)]\n\
pub struct Wrap<T> { pub t: T, pub n: u64 }\n\
impl<T> Drop for Wrap<T> { fn drop(&mut self) { self.n = 0; } }\n\
pub struct Good { pub n: u64 }\n\
impl Drop for Good { fn drop(&mut self) { self.n = 0; } }\n\
pub struct Bad { pub n: u64 }\n\
impl Drop for Bad { fn drop(&mut self) { self.n = self.n + 1; } }\n\
pub fn use_plain(w: Wrap<u64>) -> u64 { 1 }\n\
pub fn use_good(w: Wrap<Good>) -> u64 { 1 }\n\
pub fn use_bad(w: Wrap<Bad>) -> u64 { 1 }\n";
    let dir = temp_crate("generic", lib);
    let krate = dir.file_name().unwrap().to_string_lossy().to_string();
    let r = with_fixture_universe(&[(krate.as_str(), "lib", lib)], || {
        with_premises(P2_ON, || with_heap_premise(false, || crate::loops::classify_crate(&dir).expect("the fixture crate classifies")))
    });
    let state = |n: &str| -> bool {
        let v: Vec<bool> = r.functions.iter().filter(|(f, _)| f.ends_with(n)).map(|(_, x)| x.panic_free_proven()).collect();
        assert!(!v.is_empty(), "{n} not found");
        v.iter().all(|b| *b)
    };
    assert!(state("use_plain"), "Wrap<u64>: the wrapper's drop is proven and u64 is plain");
    assert!(state("use_good"), "Wrap<Good>: Good's drop is proven too");
    assert!(!state("use_bad"), "Wrap<Bad>: Bad's drop has an unchecked add (BLOCKED), so the wrapper that owns a Bad stays BLOCKED");
    let _ = std::fs::remove_dir_all(&dir);
}

/// THE AARCH32 CASE (2026-10-25): the AArch32 images use `build-std` and ship `--release`. build-std alone no longer turns P1 off: it matters where a profile that can apply to it
/// leaves debug assertions on, so a directory using build-std must state `[profile.dev] debug-assertions = false`. Each shape, planted:
#[test]
fn p1_build_std_is_safe_only_with_its_dev_profile_stated_off() {
    let base = std::env::temp_dir().join(format!("synthyrion_p1_bs_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let cfg = "[unstable]
build-std = [\"core\"]
";
    let case = |name: &str, manifest: Option<&str>| {
        let d = base.join(name);
        std::fs::create_dir_all(d.join(".cargo")).unwrap();
        std::fs::write(d.join(".cargo").join("config.toml"), cfg).unwrap();
        if let Some(m) = manifest {
            std::fs::write(d.join("Cargo.toml"), m).unwrap();
        }
        scan_build_facts(&d)
    };
    let env_clean = !scan_build_facts(&base.join("nothing")).build_std && !scan_build_facts(&base.join("nothing")).debug_assertions;
    if env_clean {
        // build-std with its dev profile stated off (and a release profile at its default): P1 stays ON
        let ok = case("stated_off", Some("[profile.release]
opt-level = \"z\"

[profile.dev]
panic = \"abort\"
debug-assertions = false
"));
        assert!(!ok.build_std && !ok.debug_assertions && cell_ref_premise(&ok), "{ok:?}");
        // PLANTS, each turning P1 off: the aarch32 shape (dev profile present but debug-assertions not stated), no manifest at all, dev explicitly ON, the statement only under release
        for (name, m) in [
            ("aarch32_shape", Some("[profile.release]
opt-level = \"z\"

[profile.dev]
panic = \"abort\"
")),
            ("no_manifest", None),
            ("dev_on", Some("[profile.dev]
debug-assertions = true
")),
            ("release_only", Some("[profile.release]
debug-assertions = false
")),
        ] {
            let f = case(name, m);
            assert!(!cell_ref_premise(&f), "{name}: {f:?}");
        }
    }
    assert!(dev_profile_debug_assertions_off("[profile.dev]
debug-assertions = false # no asserts
"));
    assert!(!dev_profile_debug_assertions_off("[profile.release]
debug-assertions = false
[profile.dev]
"));
    assert!(!dev_profile_debug_assertions_off("[profile.dev]
debug-assertions = true
"));
    let _ = std::fs::remove_dir_all(&base);
}

/// Cargo reads `[profile.*]` from the WORKSPACE ROOT only. A build-std directory that is a MEMBER of a parent workspace is judged by the ROOT's manifest, whatever its own says; one that
/// declares its own `[workspace]`, or is excluded from the parent, is its own root; a `-C debug-assertions` in its cargo config overrides a stated-off profile.
#[test]
fn p1_build_std_dev_profile_is_read_from_the_workspace_root() {
    let base = std::env::temp_dir().join(format!("synthyrion_p1_ws_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let off = "[profile.dev]\ndebug-assertions = false\n";
    let cfg = "[unstable]\nbuild-std = [\"core\"]\n";
    let make = |name: &str, root: Option<&str>, member: &str, config: &str| {
        let r = base.join(name);
        std::fs::create_dir_all(r.join("img").join(".cargo")).unwrap();
        if let Some(rm) = root {
            std::fs::write(r.join("Cargo.toml"), rm).unwrap();
        }
        std::fs::write(r.join("img").join("Cargo.toml"), member).unwrap();
        std::fs::write(r.join("img").join(".cargo").join("config.toml"), config).unwrap();
        scan_build_facts(&r)
    };
    let clean = !scan_build_facts(&base.join("none")).build_std && !scan_build_facts(&base.join("none")).debug_assertions;
    if clean {
        // MEMBER stating it off under a root that does not: P1 OFF (Cargo ignores the member's table)
        let f = make("member_off_root_silent", Some("[workspace]\nmembers = [\"img\"]\n"), &format!("[package]\nname = \"img\"\n{off}"), cfg);
        assert!(!cell_ref_premise(&f), "member stating off under a silent root: {f:?}");
        // MEMBER under a root that states it off: ON (the root's table is the one that applies)
        let f = make("root_off", Some(&format!("[workspace]\nmembers = [\"img\"]\n{off}")), "[package]\nname = \"img\"\n", cfg);
        assert!(cell_ref_premise(&f), "member under a root that states it off: {f:?}");
        // its own [workspace]: its own table applies -> ON
        let f = make("own_workspace", Some("[workspace]\nmembers = []\n"), &format!("[package]\nname = \"img\"\n[workspace]\n{off}"), cfg);
        assert!(cell_ref_premise(&f), "own workspace: {f:?}");
        // EXCLUDED from the parent: stands alone, its own table applies -> ON
        let f = make("excluded", Some("[workspace]\nexclude = [\"img\"]\n"), &format!("[package]\nname = \"img\"\n{off}"), cfg);
        assert!(cell_ref_premise(&f), "excluded from the parent: {f:?}");
        // a debug-assertions flag in the cargo config overrides a stated-off profile -> OFF
        let f = make("rustflag_on", Some("[workspace]\nmembers = []\n"), &format!("[package]\nname = \"img\"\n[workspace]\n{off}"), "[unstable]\nbuild-std = [\"core\"]\n[build]\nrustflags = [\"-C\", \"debug-assertions=on\"]\n");
        assert!(!cell_ref_premise(&f), "a -C debug-assertions in the config: {f:?}");
    }
    assert_eq!(manifest_workspace_excludes("[workspace]\nexclude = [\"a/b\", \"c\"]\n"), vec!["a/b".to_string(), "c".to_string()]);
    let _ = std::fs::remove_dir_all(&base);
}

/// A generic type WITHOUT an `impl Drop` (`Entry<T>` of the guard map) is judged by substitution too: its glue is its fields' glue at the arguments.
#[test]
fn p2_a_generic_type_without_a_destructor_is_judged_by_substitution() {
    with_fixture_universe(&[("fx", "lib", FXG)], || {
        with_premises(P2_ON, || {
            let set = proven(&["Guard"]);
            let at = |t: &str| within_crate("fx", || with_proven_drops(&set, || with_heap_premise(false, || plain_type(t))));
            assert!(at("Plain2<u64>") && at("alloc::boxed::Box<Plain2<u64>>") && at("core::option::Option<Plain2<Guard>>") && at("Nest<u64>") && at("Choice<u64>"));
            // PLANT: the argument owns a Drop that is not proven: every spelling stays BLOCKED, nested and through Box / Option / enum
            assert!(!at("Plain2<Panicky>") && !at("alloc::boxed::Box<Plain2<Panicky>>") && !at("Nest<Panicky>") && !at("Choice<Panicky>") && !at("core::option::Option<Plain2<Wraps>>"));
            // the enclosing function's own type parameter is not a type: unknown, refused (needs the closed-trait premise, not decided here)
            assert!(!at("Plain2<T>") && !at("alloc::boxed::Box<Plain2<T>>"));
            // CONTROL: were Panicky's drop proven the same type would be plain
            assert!(within_crate("fx", || with_proven_drops(&proven(&["Panicky"]), || plain_type("Plain2<Panicky>"))));
            // wrong arity
            assert!(!at("Plain2<u64, u64>") && !at("Plain2"));
        });
    });
}

/// STEP A2: `Guarded<GUARD_WORDS>` names one argument of `Guarded<const N, const MASK = ..>`. A missing trailing const WITH a default is not an arity mismatch; one WITHOUT a default,
/// a missing lifetime or type parameter, and too many arguments still are.
#[test]
fn a2_a_missing_trailing_const_with_a_default_is_not_an_arity_mismatch() {
    let src = "\
pub struct Gd<const N: usize, const MASK: u64 = { u64::MAX }> { w: [u64; N], v: Vec<u64> }
pub struct NoDef<const N: usize, const M: usize> { w: [u64; N] }
pub struct Ty<T, const N: usize = 4> { t: T, w: [u64; N] }
pub struct Holder { a: Gd<10>, b: Gd<10, 5>, c: Gd }
pub struct HolderBad { a: NoDef<10> }
pub struct Panicky { n: u64 }
impl Drop for Panicky { fn drop(&mut self) { panic!(); } }
pub struct TyBad { t: Panicky, w: [u64; 4] }
";
    with_fixture_universe(&[("fx", "lib", src)], || {
        with_premises(P2_ON, || {
            let at = |t: &str| within_crate("fx", || plain_type(t));
            assert!(at("Gd<10>") && at("Gd<10, 5>") && at("Gd") && at("Holder"), "defaulted trailing const omitted: judged by the fields");
            assert!(at("Ty<u64>"), "a defaulted const after a plain type argument");
            // PLANTS: refused sides
            assert!(!at("NoDef<10>") && !at("HolderBad"), "a missing const WITHOUT a default is still an arity mismatch");
            assert!(!at("Gd<10, 5, 6>"), "too many arguments");
            assert!(!at("Ty<>") && !at("Ty<4>"), "a missing TYPE parameter is refused (it has no default we can read)");
            assert!(!at("Ty<Panicky>"), "the type argument is still judged: Panicky's drop is not proven");
        });
    });
}

/// STEP A2 on the real tree: `Entry<Obj>` (fields `Obj`, `Guarded<GUARD_WORDS>`, `GuardedVec`) is judged by substitution now that its defaulted const argument may be omitted.
#[test]
fn a2_the_real_guard_map_entry_at_a_plain_record_is_plain() {
    let at = |t: &str| within_crate("microkernel", || plain_type(t));
    for t in ["guardmap::Entry<objects::Obj>", "guardmap::Entry<objects::Sc>", "guardmap::Entry<cspace::CapNode>", "alloc::boxed::Box<guardmap::Entry<objects::Obj>>", "core::option::Option<guardmap::Entry<objects::Obj>>"] {
        assert!(at(t), "{t}");
    }
    assert!(!with_p5(false, || at("guardmap::Entry<T>")), "with P5 forced off the enclosing fn's own T is refused (A2 alone does not decide it)");
}

// ── P5 (PREPARED, OFF; owner ruling CENSUS-P5 pending): a type parameter bounded by a CLOSED trait ─────────────────────────────

const FX5: &str = "\
pub(crate) trait Rec: Clone {}
#[derive(Clone)]
pub struct Obj { n: u64 }
impl Rec for Obj {}
#[derive(Clone)]
pub struct Sc { v: Vec<u64> }
impl Rec for Sc {}
pub struct Entry<T: Rec> { node: T, n: u64 }
pub struct Wrapper<T: Rec> { e: Entry<T>, k: u64 }
";

fn p5_at(sources: &[(&str, &str, &str)], t: &str, p5: bool) -> bool {
    with_fixture_universe(sources, || with_premises(P2_ON, || with_p5(p5, || within_crate("fx5", || with_proven_drops(&BTreeSet::new(), || with_heap_premise(false, || plain_type(t)))))))
}

#[test]
fn p5_is_on_by_the_owner_ruling_and_only_by_it() {
    assert!(P5_OWNER_RULING.is_some(), "CENSUS-P5 was answered YES 2026-10-29; the constant records it");
    assert!(!include_str!("dropfree.rs").contains("SYNTHYRION_CENSUS_P5"), "nothing in the environment turns P5 on");
    let src = [("fx5", "lib", FX5)];
    // default (no override): ON by the ruling, the enclosing fn's own T is plain at a closed trait
    assert!(with_fixture_universe(&src, || with_premises(P2_ON, || within_crate("fx5", || plain_type("Entry<T>")))));
    // PLANT: forced off, it is refused again
    assert!(!with_fixture_universe(&src, || with_premises(P2_ON, || with_p5(false, || within_crate("fx5", || plain_type("Entry<T>"))))));
}

#[test]
fn p5_a_closed_trait_makes_its_parameter_as_plain_as_its_implementors() {
    let src = [("fx5", "lib", FX5)];
    for t in ["Entry<T>", "alloc::boxed::Box<Entry<T>>", "Wrapper<T>", "core::option::Option<Entry<T>>", "Entry<Obj>"] {
        assert!(p5_at(&src, t, true), "{t} with P5 on");
    }
    assert!(!p5_at(&src, "Entry<T>", false) && !p5_at(&src, "Wrapper<T>", false), "CONTROL: P5 off refuses the same types, so the acceptance is P5's");
}

/// PLANTS: each way the closed world can be broken re-blocks `Entry<T>`, even with P5 on.
#[test]
fn p5_plants_a_fourth_non_plain_implementor_a_blanket_impl_a_pub_trait_and_more_reblock() {
    let with = |extra: &str| format!("{FX5}{extra}");
    let blocked = |text: String| -> bool { !p5_at(&[("fx5", "lib", text.as_str())], "Entry<T>", true) };
    // a 4th implementor that is not plain (its Drop panics and is not proven)
    assert!(blocked(with("pub struct Bad { n: u64 }\nimpl Drop for Bad { fn drop(&mut self) { panic!(); } }\n#[derive(Clone)]\nstruct Dummy;\nimpl Rec for Bad {}\nimpl Clone for Bad { fn clone(&self) -> Bad { Bad { n: 0 } } }\n")));
    // a blanket impl: unboundedly many implementors
    assert!(blocked(with("impl<U: Clone> Rec for U {}\n")));
    // a conditional generic impl
    assert!(blocked(with("impl<U: Rec> Rec for Vec<U> {}\n")));
    // a macro that can generate impls of it
    assert!(blocked(with("macro_rules! mk { ($t:ty) => { impl Rec for $t {} }; }\n")));
    // a PUBLIC trait: another crate may implement it
    assert!(blocked(FX5.replace("pub(crate) trait Rec", "pub trait Rec")));
    // a generic trait
    assert!(blocked(FX5.replace("pub(crate) trait Rec: Clone", "pub(crate) trait Rec<X>: Clone")));
    // no implementor at all (a vacuous world is not a proof)
    assert!(blocked("pub(crate) trait Rec: Clone {}\npub struct Entry<T: Rec> { node: T, n: u64 }\n".to_string()));
    // the bound only in a where-clause is not read
    assert!(blocked(FX5.replace("pub struct Entry<T: Rec> { node: T, n: u64 }", "pub struct Entry<T> where T: Rec { node: T, n: u64 }")));
    // CONTROL: the unmodified world is accepted
    assert!(!blocked(FX5.to_string()));
    // two crates declaring a trait of that name: ambiguous
    assert!(!p5_at(&[("fx5", "lib", FX5), ("other", "lib", "pub(crate) trait Rec {}\nstruct Z;\nimpl Rec for Z {}\n")], "Entry<T>", true));
}

/// MEASURED on the real tree (P5 forced on): `Entry<T>` of the guard map, whose `T: Rec` has the three implementors CapNode, Obj and Sc.
#[test]
fn p5_the_real_guard_map_entry_follows_its_three_implementors() {
    let at = |p5: bool| with_p5(p5, || within_crate("microkernel", || plain_type("guardmap::Entry<T>")));
    assert!(!at(false));
    let on = at(true);
    eprintln!("P5 plain(guardmap::Entry<T>) in the microkernel = {on}");
    assert!(on, "Rec has exactly three implementors (CapNode, Obj, Sc) and all are plain");
}
