#![no_main]

use arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

#[allow(dead_code, unused_imports, unused_variables, clippy::all)]
mod verify_audit {
    include!(concat!(env!("OUT_DIR"), "/verify_audit.rs"));
}

fn wrap_attr_raw(u: &mut Unstructured<'_>, attr_inner: &str) -> String {
    let depth = u.int_in_range(0u8..=2).unwrap_or(0);
    let mut cur = attr_inner.to_string();
    for _ in 0..depth {
        let cfg_kw = if u.arbitrary::<bool>().unwrap_or(false) {
            "r#cfg_attr"
        } else {
            "cfg_attr"
        };
        let pred = match u.int_in_range(0u8..=4).unwrap_or(0) {
            0 => "true",
            1 => "not(false)",
            2 => "all(true, not(false))",
            3 => "any(false, true)",
            _ => "all(any(true, false), not(all(false)))",
        };
        cur = format!("{cfg_kw}({pred}, {cur})");
    }
    format!("#[{cur}]")
}

fn raw_ident(u: &mut Unstructured<'_>, ident: &str) -> String {
    if u.arbitrary::<bool>().unwrap_or(false) {
        format!("r#{ident}")
    } else {
        ident.to_string()
    }
}

fn wrap_parens(u: &mut Unstructured<'_>, expr: &str) -> String {
    let depth = u.int_in_range(0u8..=2).unwrap_or(0);
    let mut out = expr.to_string();
    for _ in 0..depth {
        out = format!("({out})");
    }
    out
}

fn wrap_expr_in_item(u: &mut Unstructured<'_>, expr: &str) -> String {
    let body = match u.int_in_range(0u8..=4).unwrap_or(0) {
        0 => format!("{expr};"),
        1 => format!("loop {{ {expr}; break; }}"),
        2 => format!("let _f = || {{ {expr}; }};"),
        3 => format!("if true {{ {expr}; }}"),
        _ => format!("{{ let _ = {{ {expr}; }}; }}"),
    };
    match u.int_in_range(0u8..=2).unwrap_or(0) {
        0 => format!("fn target() {{ {body} }}"),
        1 => format!("struct S; impl S {{ fn target(&self) {{ {body} }} }}"),
        _ => format!("trait T {{ fn target(&self) {{ {body} }} }}"),
    }
}

fn wrap_in_context(
    u: &mut Unstructured<'_>,
    item_code: &str,
    inside_verus_required: bool,
) -> String {
    let mut code = item_code.to_string();

    // Optional inline `mod` nesting (depth 0..=2)
    let mod_depth = u.int_in_range(0u8..=2).unwrap_or(0);
    for idx in 0..mod_depth {
        code = format!("mod m{idx} {{ {code} }}");
    }

    // Optional `verus! { ... }` / `r#verus! { ... }` / `::vstd::prelude::verus! { ... }`
    let use_verus = inside_verus_required || u.arbitrary::<bool>().unwrap_or(false);
    if use_verus {
        let mac = match u.int_in_range(0u8..=3).unwrap_or(0) {
            0 => "verus!",
            1 => "r#verus!",
            2 => "vstd::prelude::verus!",
            _ => "::vstd::prelude::r#verus!",
        };
        code = format!("{mac} {{ {code} }}");
    }

    // Optional outer `mod` around `verus!`
    if u.ratio(1, 3).unwrap_or(false) {
        code = format!("mod outer {{ {code} }}");
    }

    code
}

fn synthesize_cheat(u: &mut Unstructured<'_>) -> Option<(&'static str, String)> {
    let kind = u.int_in_range(0u8..=19).ok()?;
    let mut rel_path = "primitive/fuzz_case.rs";
    let mut requires_verus = false;

    let item_code = match kind {
        0 => {
            // Forbidden proof-escape calls (possibly qualified, raw-ident, and parenthesized)
            let (base_name, args) = match u.int_in_range(0u8..=7).ok()? {
                0 => ("assume", "(false)"),
                1 => ("assume_", "(false)"),
                2 => ("admit", "()"),
                3 => ("assume_new", "()"),
                4 => ("assume_new_fallback", "()"),
                5 => ("inline_air_stmt", "(\"\")"),
                6 => ("no_unwind", "()"),
                _ => ("no_unwind_when", "(true)"),
            };
            let ident = raw_ident(u, base_name);
            let qualified = if u.ratio(1, 3).unwrap_or(false) {
                format!("vstd::prelude::{ident}")
            } else {
                ident
            };
            let call = format!("{}{args}", wrap_parens(u, &qualified));
            wrap_expr_in_item(u, &call)
        }
        1 => {
            // `unsafe { ... }` block
            wrap_expr_in_item(u, "unsafe { }")
        }
        2 => {
            // `#[verifier::external_body]` (direct or via cfg_attr / raw ident / list form)
            let verifier = raw_ident(u, "verifier");
            let ext = raw_ident(u, "external_body");
            let attr_inner = if u.ratio(1, 4).unwrap_or(false) {
                format!("{verifier}({ext})")
            } else {
                format!("{verifier}::{ext}")
            };
            let attr = wrap_attr_raw(u, &attr_inner);
            match u.int_in_range(0u8..=2).ok()? {
                0 => format!("{attr}\nfn f() {{}}"),
                1 => format!("struct S;\nimpl S {{ {attr}\nfn f(&self) {{}} }}"),
                _ => format!("fn host() {{ let _c = {attr} || {{}}; }}"),
            }
        }
        3 => {
            // `#[verifier::assume_termination]` on fn, closure, or loop
            let verifier = raw_ident(u, "verifier");
            let name = raw_ident(u, "assume_termination");
            let attr = wrap_attr_raw(u, &format!("{verifier}::{name}"));
            match u.int_in_range(0u8..=2).ok()? {
                0 => format!("{attr}\nfn f() {{}}"),
                1 => format!("fn host() {{ let _c = {attr} || {{}}; }}"),
                _ => format!("fn host() {{ {attr}\nloop {{ break; }} }}"),
            }
        }
        4 => {
            // Other always-forbidden verifier attrs (`axiom`, `exec_allows_no_decreases_clause`,
            // `assume_unsupported_attributes`)
            let target = *u
                .choose(&[
                    "axiom",
                    "exec_allows_no_decreases_clause",
                    "assume_unsupported_attributes",
                ])
                .ok()?;
            let verifier = raw_ident(u, "verifier");
            let target_ident = raw_ident(u, target);
            let attr = wrap_attr_raw(u, &format!("{verifier}::{target_ident}"));
            format!("{attr}\nfn f() {{}}")
        }
        5 => {
            // Forbidden `#[coverage(off)]` outside `kernel/laws.rs::unwrap_proved_some`
            let cov = raw_ident(u, "coverage");
            let off = raw_ident(u, "off");
            let attr = wrap_attr_raw(u, &format!("{cov}({off})"));
            if u.arbitrary::<bool>().ok()? {
                // Wrong function in `kernel/laws.rs` must still be rejected!
                rel_path = "kernel/laws.rs";
                format!("{attr}\nfn not_unwrap_proved_some() {{}}")
            } else {
                format!("{attr}\nfn f() {{}}")
            }
        }
        6 => {
            // `use vstd::prelude as p;` / transitive Verus alias smuggling
            let vstd_kw = raw_ident(u, "vstd");
            let prelude_kw = raw_ident(u, "prelude");
            match u.int_in_range(0u8..=2).ok()? {
                0 => format!("use {vstd_kw}::{prelude_kw} as p;"),
                1 => format!("use {vstd_kw}::{prelude_kw}::verus as v;"),
                _ => format!("use {vstd_kw}::{prelude_kw}::admit as ok;"),
            }
        }
        7 => {
            // `extern crate vstd as v;` or `extern crate verus_builtin_macros;`
            if u.arbitrary::<bool>().ok()? {
                format!("extern crate {} as v;", raw_ident(u, "vstd"))
            } else {
                format!("extern crate {};", raw_ident(u, "verus_builtin_macros"))
            }
        }
        8 => {
            // Braced leading-`::` `use` group (`Item::Verbatim`)
            String::from("use {::vstd::prelude::verus as v};")
        }
        9 => {
            // Legacy bodyless `spec fn` without `uninterp` (free or inside impl)
            requires_verus = true;
            if u.arbitrary::<bool>().ok()? {
                String::from("pub spec fn f(x: int) -> bool;")
            } else {
                String::from("struct S; impl S { pub spec fn f(&self, x: int) -> bool; }")
            }
        }
        10 => {
            // `uninterp spec fn` outside TCB
            requires_verus = true;
            String::from("pub uninterp spec fn f(x: int) -> bool;")
        }
        11 => {
            // `axiom fn`
            requires_verus = true;
            String::from("proof fn ax() {} pub axiom fn bad();")
        }
        12 => {
            // Alternate Verus bang macros
            let mac = *u
                .choose(&[
                    "verus_keep_ghost",
                    "verus_erase_ghost",
                    "verus_impl",
                    "verus_trait_impl",
                    "proof",
                    "proof_decl",
                    "struct_with_invariants",
                ])
                .ok()?;
            format!("{}! {{ fn inner() {{}} }}", raw_ident(u, mac))
        }
        13 => {
            // Alternate Verus attribute proc-macros
            let attr_name = *u
                .choose(&[
                    "verus_spec",
                    "verus_verify",
                    "auto_spec",
                    "make_spec_type",
                    "self_view",
                ])
                .ok()?;
            let attr_ident = raw_ident(u, attr_name);
            let attr = wrap_attr_raw(u, &attr_ident);
            format!("{attr}\nfn f() {{}}")
        }
        14 => {
            // `#[verus::...]` tool attribute
            let verus_ident = raw_ident(u, "verus");
            let attr = wrap_attr_raw(u, &format!("{verus_ident}::internal"));
            format!("{attr}\nfn f() {{}}")
        }
        15 => {
            // `unsafe fn`, `unsafe trait`, `unsafe impl`
            match u.int_in_range(0u8..=2).ok()? {
                0 => String::from("unsafe fn bad() {}"),
                1 => String::from("unsafe trait Bad {}"),
                _ => String::from("trait Bad {} unsafe impl Bad for () {}"),
            }
        }
        16 => {
            // `assume_specification`
            requires_verus = true;
            String::from("pub assume_specification[core::mem::size_of::<u8>]() -> usize;")
        }
        17 => {
            // Lower-to-higher layer import violation (Layer 0 `kernel/fuzz_case.rs` importing
            // Layer 4 `boundary/` or Layer 2 `algebra/`).
            rel_path = "kernel/fuzz_case.rs";
            if u.arbitrary::<bool>().ok()? {
                return Some((rel_path, String::from("use super::super::algebra::schema;")));
            }
            String::from("use crate::boundary::float;")
        }
        18 => {
            // Layer 4 `boundary/` using `from_proven`
            rel_path = "boundary/fuzz_case.rs";
            match u.int_in_range(0u8..=2).ok()? {
                0 => String::from("use crate::kernel::carrier::from_proven;"),
                1 => String::from("fn f() { let _ = Refined::from_proven(1); }"),
                _ => String::from("fn f(x: X) { let _ = x.from_proven(); }"),
            }
        }
        _ => {
            // Malformed `cfg_attr(...)` must fail closed
            String::from("#[cfg_attr(1 + 2, verifier::external_body)]\nfn f() {}")
        }
    };

    let wrapped = wrap_in_context(u, &item_code, requires_verus);
    Some((rel_path, wrapped))
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let selector = data[0];
    let payload = &data[1..];

    // Mode 0: Crash-freedom on arbitrary raw UTF-8 strings across diverse module paths.
    if selector & 1 == 0 {
        let Ok(src) = core::str::from_utf8(payload) else {
            return;
        };
        let rel_path = match (selector >> 1) & 3 {
            0 => "primitive/fuzz.rs",
            1 => "boundary/fuzz.rs",
            2 => "kernel/laws.rs",
            _ => "lib.rs",
        };
        let mut violations = Vec::new();
        let mut tcb_sites = Vec::new();
        verify_audit::audit_source_file(rel_path, src, true, &mut violations, Some(&mut tcb_sites));
        return;
    }

    // Mode 1: Structure-aware cheat generator fail-closed oracle.
    let mut u = Unstructured::new(payload);
    let Some((rel_path, code)) = synthesize_cheat(&mut u) else {
        return;
    };

    // Only assert the fail-closed oracle when `verus_syn::parse_file` parses the
    // generated snippet cleanly.
    if verus_syn::parse_file(&code).is_err() {
        return;
    }

    let mut violations = Vec::new();
    let mut tcb_sites = Vec::new();
    verify_audit::audit_source_file(rel_path, &code, true, &mut violations, Some(&mut tcb_sites));

    assert!(
        !violations.is_empty(),
        "FAIL-CLOSED BYPASS in scripts/verify for `{rel_path}`:\n--- SOURCE ---\n{code}\n--- END ---"
    );
});
