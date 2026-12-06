use std::{env, fs, path::PathBuf};

fn strip_leading_inner_attrs_and_shebang(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut skipping_inner_attr = false;
    let mut bracket_depth: usize = 0;

    for line in src.lines() {
        let trimmed = line.trim_start();
        if skipping_inner_attr {
            for ch in line.chars() {
                match ch {
                    '[' => bracket_depth += 1,
                    ']' => {
                        bracket_depth = bracket_depth.saturating_sub(1);
                        if bracket_depth == 0 {
                            skipping_inner_attr = false;
                        }
                    }
                    _ => {}
                }
            }
            continue;
        }
        if trimmed.starts_with("#!") && !trimmed.starts_with("#![") {
            // Shebang line.
            continue;
        }
        if trimmed.starts_with("//!") {
            // Inner module doc comment / rust-script frontmatter.
            continue;
        }
        if trimmed.starts_with("#![") {
            bracket_depth = 0;
            for ch in line.chars() {
                match ch {
                    '[' => bracket_depth += 1,
                    ']' => bracket_depth = bracket_depth.saturating_sub(1),
                    _ => {}
                }
            }
            if bracket_depth > 0 {
                skipping_inner_attr = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn generate_verify_audit(out_dir: &PathBuf) {
    let verify_path = PathBuf::from("../scripts/verify");
    let support_path = PathBuf::from("../scripts/support.rs");
    println!("cargo:rerun-if-changed={}", verify_path.display());
    println!("cargo:rerun-if-changed={}", support_path.display());

    let verify_raw = fs::read_to_string(&verify_path).expect("failed to read ../scripts/verify");
    let support_raw =
        fs::read_to_string(&support_path).expect("failed to read ../scripts/support.rs");

    let support_body = strip_leading_inner_attrs_and_shebang(&support_raw);
    let mut verify_body = strip_leading_inner_attrs_and_shebang(&verify_raw);

    let mod_support_needle = "mod support;\n";
    assert!(
        verify_body.contains(mod_support_needle),
        "expected `mod support;` in scripts/verify"
    );
    let inline_support = format!("mod support {{\n{support_body}\n}}\n");
    verify_body = verify_body.replacen(mod_support_needle, &inline_support, 1);

    let main_needle = "fn main() {";
    assert!(
        verify_body.contains(main_needle),
        "expected `fn main() {{` in scripts/verify"
    );
    verify_body = verify_body.replacen(main_needle, "fn _script_main() {", 1);

    let audit_needle = "fn audit_source_file(";
    assert!(
        verify_body.contains(audit_needle),
        "expected `fn audit_source_file(` in scripts/verify"
    );
    verify_body = verify_body.replacen(audit_needle, "pub fn audit_source_file(", 1);

    let tcb_needle = "struct TcbSite {";
    assert!(
        verify_body.contains(tcb_needle),
        "expected `struct TcbSite {{` in scripts/verify"
    );
    verify_body = verify_body.replacen(tcb_needle, "pub struct TcbSite {", 1);

    fs::write(out_dir.join("verify_audit.rs"), verify_body)
        .expect("failed to write verify_audit.rs");
}

fn extract_fn_block(src: &str, signature_prefix: &str) -> String {
    let start = src
        .find(signature_prefix)
        .unwrap_or_else(|| panic!("failed to locate `{signature_prefix}` in source"));
    let slice = &src[start..];
    let mut brace_depth: usize = 0;
    let mut saw_open = false;
    let mut end_offset = None;

    for (idx, ch) in slice.char_indices() {
        match ch {
            '{' => {
                brace_depth += 1;
                saw_open = true;
            }
            '}' => {
                brace_depth = brace_depth.saturating_sub(1);
                if saw_open && brace_depth == 0 {
                    end_offset = Some(idx + ch.len_utf8());
                    break;
                }
            }
            _ => {}
        }
    }

    let end = end_offset
        .unwrap_or_else(|| panic!("unterminated function block for `{signature_prefix}`"));
    slice[..end].to_string()
}

fn generate_pattern_anchors(out_dir: &PathBuf) {
    let pattern_path = PathBuf::from("../crates/vs-core/src/boundary/pattern.rs");
    println!("cargo:rerun-if-changed={}", pattern_path.display());

    let pattern_raw = fs::read_to_string(&pattern_path)
        .expect("failed to read crates/vs-core/src/boundary/pattern.rs");

    let bounds_fn = extract_fn_block(&pattern_raw, "const fn outer_anchor_strip_bounds(");
    let strip_fn = extract_fn_block(&pattern_raw, "fn strip_outer_anchors(").replacen(
        "fn strip_outer_anchors(",
        "pub fn strip_outer_anchors(",
        1,
    );

    let generated = format!("use vstd::prelude::*;\n\nverus! {{\n{bounds_fn}\n}}\n\n{strip_fn}\n");
    fs::write(out_dir.join("pattern_anchors.rs"), generated)
        .expect("failed to write pattern_anchors.rs");
}

fn main() {
    println!("cargo:rustc-check-cfg=cfg(verus_only)");
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR missing"));
    generate_verify_audit(&out_dir);
    generate_pattern_anchors(&out_dir);
}
