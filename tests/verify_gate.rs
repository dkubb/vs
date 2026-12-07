//! Integration tests exercising `scripts/verify` and the standalone
//! `tests/verus_downstream` negative-control fixture crate (`BOOT-03`,
//! `VS-VERUS-04`, `VS-TEST-01`, `VS-GATE-01`, `ARC-TC-01`).
//!
//! Every subprocess fixture test is marked `#[ignore = "verify-gate harness"]`
//! so inner-loop `just test` and `just coverage` remain fast. Run the full
//! parallel suite via `just verify-gate`.

use core::sync::atomic::{AtomicU64, Ordering};
use std::env;
use std::fs;
use std::io;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

/// Minimal Verus-verified `vs-core` library fixture used by `VerifyGate` tests.
const SENTINEL_LIB: &str = "//! `vs-core` test fixture.
#![no_std]

use vstd::prelude::*;

verus! {

/// Sentinel proof body.
#[must_use]
pub const fn sentinel_non_negative_increment(value: u32) -> (result: Option<u32>)
    ensures
        match result {
            Some(next) => value < u32::MAX && next == value + 1,
            None => value == u32::MAX,
        },
{
    if value < u32::MAX {
        Some(value.wrapping_add(1))
    } else {
        None
    }
}

} // verus!
";

/// Process-unique sequence counter preventing temp-directory collisions across
/// parallel test threads or processes.
static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

/// Repository copy topology for a subprocess fixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FixtureScope {
    /// Exclude `tests/verus_downstream` so `scripts/verify` focuses on the
    /// sentinel `vs-core` library and active `docs/ARCHITECTURE.md` blocks.
    VerifyGate,
    /// Include `tests/verus_downstream` to test downstream seal, visibility,
    /// two-stage Verus proof-bypass, and AST-hygiene controls.
    Downstream,
}

/// RAII temporary directory cleaned up automatically on drop.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    /// Atomically claim a fresh directory under `std::env::temp_dir()`.
    #[expect(
        clippy::create_dir,
        reason = "fs::create_dir atomically rejects existing directories to prevent parallel test collisions"
    )]
    fn new(prefix: &str) -> Self {
        let base = env::temp_dir();
        let pid = std::process::id();
        loop {
            let seq = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("{prefix}-{pid}-{seq}"));
            match fs::create_dir(&candidate) {
                Ok(()) => return Self { path: candidate },
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                Err(err) => {
                    assert!(
                        err.kind() == io::ErrorKind::AlreadyExists,
                        "failed to create temp dir {}: {err}",
                        candidate.display()
                    );
                }
            }
        }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        if fs::remove_dir_all(&self.path).is_err() {
            // Best-effort cleanup during drop; avoid double-panic while unwinding.
        }
    }
}

/// Captured subprocess exit status and decoded UTF-8 streams.
struct CommandResult {
    status: ExitStatus,
    stdout: String,
    stderr: String,
}

impl CommandResult {
    fn run(command: &mut Command) -> Self {
        let output = command.output().expect("spawn fixture subprocess");
        Self {
            status: output.status,
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        }
    }

    fn assert_success(&self, label: &str) {
        assert!(
            self.status.success(),
            "{label} unexpectedly failed with status {}\n--- stdout ---\n{}\n--- stderr ---\n{}",
            self.status,
            self.stdout,
            self.stderr
        );
    }

    fn assert_failure(&self, label: &str) {
        assert!(
            !self.status.success(),
            "{label} unexpectedly succeeded\n--- stdout ---\n{}\n--- stderr ---\n{}",
            self.stdout,
            self.stderr
        );
    }

    fn assert_stdout_contains(&self, needle: &str) {
        assert!(
            self.stdout.contains(needle),
            "expected stdout to contain `{needle}`\n--- stdout ---\n{}\n--- stderr ---\n{}",
            self.stdout,
            self.stderr
        );
    }

    fn assert_stderr_contains(&self, needle: &str) {
        assert!(
            self.stderr.contains(needle),
            "expected stderr to contain `{needle}`\n--- stdout ---\n{}\n--- stderr ---\n{}",
            self.stdout,
            self.stderr
        );
    }
}

/// Replace an exact single occurrence of `needle` with `replacement`, panicking
/// if the needle is missing or ambiguous so negative controls can never become
/// silent no-ops.
fn replace_unique(source: &str, needle: &str, replacement: &str) -> String {
    let matches = source.matches(needle).count();
    assert_eq!(
        matches, 1,
        "expected exactly 1 occurrence of `{needle}`, found {matches}"
    );
    let mutated = source.replacen(needle, replacement, 1);
    assert_ne!(
        mutated, source,
        "replacing `{needle}` must change fixture content"
    );
    mutated
}

/// Determine whether a directory entry should be skipped when cloning a fixture.
fn should_ignore(name: &str, scope: FixtureScope) -> bool {
    if matches!(name, ".git" | ".tools" | "target" | "__pycache__") {
        return true;
    }
    if Path::new(name)
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("lock"))
        && name.ends_with(".yaml.lock")
    {
        return true;
    }
    scope == FixtureScope::VerifyGate && name == "verus_downstream"
}

/// Recursively copy `src` into `dst`, skipping ignored entries and preserving
/// regular files, directories, and non-ignored symlinks.
fn copy_tree(src: &Path, dst: &Path, scope: FixtureScope) {
    fs::create_dir_all(dst).expect("create destination fixture directory");
    let entries = fs::read_dir(src).expect("read source fixture directory");
    for entry in entries {
        let entry = entry.expect("read directory entry");
        let file_name = entry.file_name();
        let name = file_name.to_string_lossy();
        if should_ignore(&name, scope) {
            continue;
        }
        let src_path = entry.path();
        let dst_path = dst.join(&file_name);
        let file_type = entry.file_type().expect("read entry file type");
        if file_type.is_dir() {
            copy_tree(&src_path, &dst_path, scope);
        } else if file_type.is_symlink() {
            let target = fs::read_link(&src_path).expect("read fixture symlink target");
            symlink(&target, &dst_path).expect("recreate fixture symlink");
        } else {
            let _bytes = fs::copy(&src_path, &dst_path).expect("copy fixture file");
        }
    }
}

/// Clone the repository into a fresh temp directory and symlink `.tools`.
fn clone_repo(prefix: &str, scope: FixtureScope) -> (TempDir, PathBuf) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"));
    let temp = TempDir::new(prefix);
    let repo = temp.path().join("repo");
    copy_tree(source, &repo, scope);
    let tools_target = fs::canonicalize(source.join(".tools"))
        .expect("repository must contain a .tools directory or valid symlink");
    symlink(&tools_target, repo.join(".tools")).expect("symlink .tools into fixture repo");
    (temp, repo)
}

/// Isolated repository fixture configured with `SENTINEL_LIB` for `VerifyGate`
/// tests.
struct VerifyGateFixture {
    _temp: TempDir,
    repo: PathBuf,
    vs_core_manifest: String,
}

impl VerifyGateFixture {
    fn new() -> Self {
        let (temp, repo) = clone_repo("vs-verify-gate", FixtureScope::VerifyGate);
        let vs_core_manifest = fs::read_to_string(repo.join("crates/vs-core/Cargo.toml"))
            .expect("read vs-core Cargo.toml");
        fs::write(repo.join("crates/vs-core/src/lib.rs"), SENTINEL_LIB)
            .expect("write sentinel vs-core lib.rs");
        for extra in [
            repo.join("crates/vs-core/src/kernel"),
            repo.join("crates/vs-core/src/algebra"),
        ] {
            if extra.exists() {
                fs::remove_dir_all(&extra).expect("remove extra source dir from sentinel fixture");
            }
        }
        let sentinel_kernel = repo.join("crates/vs-core/src/kernel");
        fs::create_dir_all(&sentinel_kernel).expect("create sentinel kernel dir");
        fs::write(
            sentinel_kernel.join("carriers.rs"),
            "use vstd::prelude::*;\nverus! {\n#[verifier::opaque]\npub open spec fn btree_map_model(x: int) -> int { x }\n}\n",
        )
        .expect("write sentinel kernel/carriers.rs");
        let sentinel_algebra = repo.join("crates/vs-core/src/algebra");
        fs::create_dir_all(&sentinel_algebra).expect("create sentinel algebra dir");
        fs::write(
            sentinel_algebra.join("schema.rs"),
            "use vstd::prelude::*;\nverus! {\npub uninterp spec fn spec_regex_denotes(pattern: Seq<char>, input: Seq<char>) -> bool;\nstruct SpecSchema;\nimpl SpecSchema {\n    #[verifier::opaque]\n    pub open spec fn is_canonical(self, x: int) -> bool { x > 0 }\n}\n#[verifier::opaque]\npub open spec fn spec_branch_models_canonical(x: int) -> bool { x > 0 }\n#[verifier::opaque]\npub open spec fn spec_charset_is_ascii(x: int) -> bool { x > 0 }\n#[verifier::opaque]\npub open spec fn spec_decimal_interval_intersect(x: int) -> int { x }\n#[verifier::opaque]\npub open spec fn spec_fuse_str_schemas(x: int) -> int { x }\n#[verifier::opaque]\npub open spec fn spec_schemas_incompatible(x: int) -> bool { x > 0 }\n}\n",
        )
        .expect("write sentinel algebra/schema.rs");
        Self {
            _temp: temp,
            repo,
            vs_core_manifest,
        }
    }

    fn write_manifest(&self, content: &str) {
        fs::write(self.repo.join("crates/vs-core/Cargo.toml"), content)
            .expect("write mutated vs-core Cargo.toml");
    }

    fn write_lib(&self, content: &str) {
        fs::write(self.repo.join("crates/vs-core/src/lib.rs"), content)
            .expect("write mutated vs-core lib.rs");
    }

    fn verify(&self) -> CommandResult {
        CommandResult::run(
            Command::new(self.repo.join("scripts/verify"))
                .current_dir(&self.repo)
                .env_remove("CARGO_TARGET_DIR")
                .env("VS_VERIFY_ALLOW_MISSING_DOWNSTREAM", "1")
                .env("VS_VERIFY_MIN_BODIES_OVERRIDE", "1"),
        )
    }

    fn verify_with_env(&self, extra_env: &[(&str, &str)]) -> CommandResult {
        let mut cmd = Command::new(self.repo.join("scripts/verify"));
        cmd.current_dir(&self.repo)
            .env_remove("CARGO_TARGET_DIR")
            .env_remove("VS_VERIFY_ALLOW_MISSING_DOWNSTREAM")
            .env_remove("VS_VERIFY_MIN_BODIES_OVERRIDE");
        for &(key, val) in extra_env {
            cmd.env(key, val);
        }
        CommandResult::run(&mut cmd)
    }

    fn cargo_check_vs_core_in_verus_target(&self) -> CommandResult {
        CommandResult::run(
            Command::new("cargo")
                .args([
                    "check",
                    "--locked",
                    "--offline",
                    "-p",
                    "vs-core",
                    "--no-default-features",
                    "--lib",
                ])
                .current_dir(&self.repo)
                .env(
                    "CARGO_TARGET_DIR",
                    self.repo.join("target/verus/profile-default"),
                ),
        )
    }
}

/// Isolated repository fixture including `tests/verus_downstream` for
/// downstream seal, encapsulation, proof-bypass, and AST-hygiene controls.
struct DownstreamFixture {
    _temp: TempDir,
    repo: PathBuf,
    downstream: PathBuf,
    lib_path: PathBuf,
    orig_lib: String,
    check_target: PathBuf,
    verus_target: PathBuf,
    verus_bin: PathBuf,
}

impl DownstreamFixture {
    fn new() -> Self {
        let (temp, repo) = clone_repo("vs-downstream-controls", FixtureScope::Downstream);
        let downstream = repo.join("tests/verus_downstream");
        let lib_path = downstream.join("src/lib.rs");
        let orig_lib = fs::read_to_string(&lib_path).expect("read downstream lib.rs");
        let check_target = repo.join("target/downstream-check");
        let verus_target = repo.join("target/downstream-verus");
        let verus_dir_name = match (env::consts::OS, env::consts::ARCH) {
            ("macos", "aarch64") => Some("verus-arm64-macos"),
            ("linux", "x86_64") => Some("verus-x86-linux"),
            _ => None,
        }
        .expect("unsupported Verus host: expected macos/aarch64 or linux/x86_64");
        let verus_bin = repo.join(".tools").join(verus_dir_name);
        Self {
            _temp: temp,
            repo,
            downstream,
            lib_path,
            orig_lib,
            check_target,
            verus_target,
            verus_bin,
        }
    }

    fn append_lib(&self, snippet: &str) {
        let combined = format!("{}{snippet}", self.orig_lib);
        fs::write(&self.lib_path, combined).expect("write appended downstream lib.rs");
    }

    fn write_lib(&self, content: &str) {
        fs::write(&self.lib_path, content).expect("write mutated downstream lib.rs");
    }

    fn cargo_check(&self) -> CommandResult {
        CommandResult::run(
            Command::new("cargo")
                .args(["check", "--locked", "--offline", "--lib"])
                .current_dir(&self.downstream)
                .env("CARGO_TARGET_DIR", &self.check_target),
        )
    }

    fn cargo_build(&self) -> CommandResult {
        CommandResult::run(
            Command::new("cargo")
                .args(["build", "--locked", "--offline", "--lib"])
                .current_dir(&self.downstream)
                .env("CARGO_TARGET_DIR", &self.check_target),
        )
    }

    fn cargo_test_with_args(&self, extra_args: &[&str]) -> CommandResult {
        CommandResult::run(
            Command::new("cargo")
                .args(["test", "--locked", "--offline"])
                .args(extra_args)
                .current_dir(&self.downstream)
                .env("CARGO_TARGET_DIR", &self.check_target),
        )
    }

    fn cargo_metadata_no_deps(&self) -> CommandResult {
        CommandResult::run(
            Command::new("cargo")
                .args([
                    "metadata",
                    "--locked",
                    "--offline",
                    "--no-deps",
                    "--format-version",
                    "1",
                ])
                .current_dir(&self.downstream),
        )
    }

    fn verus_verify(&self) -> CommandResult {
        self.verus_verify_with_args(&[])
    }

    fn verus_verify_all_features(&self) -> CommandResult {
        self.verus_verify_with_args(&["--all-features"])
    }

    fn verus_verify_with_args(&self, extra_args: &[&str]) -> CommandResult {
        let mut paths = vec![self.verus_bin.clone()];
        if let Some(existing) = env::var_os("PATH") {
            paths.extend(env::split_paths(&existing));
        }
        let path = env::join_paths(paths).expect("join PATH with pinned Verus directory");
        CommandResult::run(
            Command::new("cargo")
                .args(["verus", "verify", "--locked", "--offline"])
                .args(extra_args)
                .arg("--lib")
                .current_dir(&self.downstream)
                .env("PATH", path)
                .env("CARGO_TARGET_DIR", &self.verus_target),
        )
    }

    fn verify(&self) -> CommandResult {
        CommandResult::run(
            Command::new(self.repo.join("scripts/verify"))
                .current_dir(&self.repo)
                .env_remove("CARGO_TARGET_DIR")
                .env_remove("VS_VERIFY_ALLOW_MISSING_DOWNSTREAM")
                .env_remove("VS_VERIFY_MIN_BODIES_OVERRIDE"),
        )
    }
}

// ---------------------------------------------------------------------------
// VerifyGate controls (36 tests)
// ---------------------------------------------------------------------------

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_accepts_verified_library() {
    let fixture = VerifyGateFixture::new();
    let result = fixture.verify();
    result.assert_success("scripts/verify on sentinel verified library");
    result.assert_stdout_contains("verification results:: 1 verified, 0 errors");
    result.assert_stderr_contains(
        "scripts/verify: WARNING: VS_VERIFY_ALLOW_MISSING_DOWNSTREAM=1 is set",
    );
    result
        .assert_stderr_contains("scripts/verify: WARNING: VS_VERIFY_MIN_BODIES_OVERRIDE=1 is set");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_project_opt_out() {
    let fixture = VerifyGateFixture::new();
    let manifest = replace_unique(
        &fixture.vs_core_manifest,
        "[package.metadata.verus]\nverify = true",
        "[package.metadata.verus]\nverify = false",
    );
    fixture.write_manifest(&manifest);
    let result = fixture.verify();
    result.assert_failure("scripts/verify with verify = false");
    result.assert_stderr_contains("must opt into Verus verification");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_zero_verified_project_bodies() {
    let fixture = VerifyGateFixture::new();
    fixture.write_lib(
        "//! Empty.\n#![no_std]\n#[expect(unused_imports, reason = \"verus prelude\")]\nuse vstd::prelude::*;\n/// Constant.\npub const X: u32 = 1;\n",
    );
    let result = fixture.verify();
    result.assert_failure("scripts/verify with zero verified project bodies");
    result.assert_stderr_contains("no verified project library bodies");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_failing_proof_control_after_ordinary_cargo_check() {
    let fixture = VerifyGateFixture::new();
    let broken = replace_unique(SENTINEL_LIB, "next == value + 1", "next == value + 2");
    fixture.write_lib(&broken);
    let check = fixture.cargo_check_vs_core_in_verus_target();
    check.assert_success("ordinary cargo check on broken proof control");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on broken proof control");
    result.assert_stderr_contains("postcondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_ast_hygiene_violation_control() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "Some(value.wrapping_add(1))",
        "proof { admit(); }\n        Some(value.wrapping_add(1))",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on AST hygiene admit() control");
    result.assert_stderr_contains("forbidden call `admit(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_forbidden_lower_to_higher_layer_import_control() {
    let fixture = VerifyGateFixture::new();
    let kernel_dir = fixture.repo.join("crates/vs-core/src/kernel");
    let algebra_dir = fixture.repo.join("crates/vs-core/src/algebra");
    fs::create_dir_all(&kernel_dir).expect("create kernel fixture dir");
    fs::create_dir_all(&algebra_dir).expect("create algebra fixture dir");
    fs::write(algebra_dir.join("mod.rs"), "pub struct Dummy;\n").expect("write algebra/mod.rs");
    fs::write(kernel_dir.join("mod.rs"), "use crate::algebra::Dummy;\n")
        .expect("write kernel/mod.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on lower-to-higher layer import control");
    result.assert_stderr_contains("forbidden lower-to-higher layer import");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_assume_inside_tcb_module() {
    let fixture = VerifyGateFixture::new();
    let url_path = fixture.repo.join("crates/vs-core/src/boundary/url.rs");
    let orig = fs::read_to_string(&url_path).expect("read boundary/url.rs");
    let mutated = replace_unique(
        &orig,
        "/// Layer 4 TCB projection borrowing `url.as_str()`.",
        "proof fn injected_tcb_assume_control() {\n    assume(false);\n}\n\n/// Layer 4 TCB projection borrowing `url.as_str()`.",
    );
    fs::write(&url_path, mutated).expect("write mutated boundary/url.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on assume(false) inside TCB module");
    result.assert_stderr_contains("boundary/url.rs: forbidden `assume(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_unlisted_external_body_inside_tcb_module() {
    let fixture = VerifyGateFixture::new();
    let url_path = fixture.repo.join("crates/vs-core/src/boundary/url.rs");
    let orig = fs::read_to_string(&url_path).expect("read boundary/url.rs");
    let mutated = replace_unique(
        &orig,
        "/// Layer 4 TCB projection borrowing `url.as_str()`.",
        "#[verifier::external_body]\nfn unlisted_tcb_bridge_control() {}\n\n/// Layer 4 TCB projection borrowing `url.as_str()`.",
    );
    fs::write(&url_path, mutated).expect("write mutated boundary/url.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on unlisted external_body inside TCB module");
    result
        .assert_stderr_contains("unlisted TCB site (external_body, `unlisted_tcb_bridge_control`)");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_from_proven_inside_boundary_module() {
    let fixture = VerifyGateFixture::new();
    let url_path = fixture.repo.join("crates/vs-core/src/boundary/url.rs");
    let orig = fs::read_to_string(&url_path).expect("read boundary/url.rs");
    let mutated = replace_unique(
        &orig,
        "/// Layer 4 TCB projection borrowing `url.as_str()`.",
        "fn forged_boundary_from_proven(u: Url) -> crate::Refined<Url, HttpUrl> {\n    crate::Refined::<Url, HttpUrl>::from_proven(u)\n}\n\n/// Layer 4 TCB projection borrowing `url.as_str()`.",
    );
    fs::write(&url_path, mutated).expect("write mutated boundary/url.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on Refined::from_proven inside boundary/url.rs");
    result.assert_stderr_contains("forbidden `from_proven` reference in Layer 4 boundary module");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_relative_super_layer_crossing_import() {
    let fixture = VerifyGateFixture::new();
    let implies_path = fixture.repo.join("crates/vs-core/src/implies.rs");
    let orig = fs::read_to_string(&implies_path).expect("read implies.rs");
    let mutated = format!("{orig}\nuse super::boundary::url::HttpUrl;\n");
    fs::write(&implies_path, mutated).expect("write mutated implies.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on relative super:: layer-crossing import");
    result.assert_stderr_contains("forbidden lower-to-higher layer import `super::boundary`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_unauthorized_coverage_off_attribute() {
    let fixture = VerifyGateFixture::new();
    let bad = format!("{SENTINEL_LIB}\n#[coverage(off)]\npub fn sneaky_uncovered_control() {{}}\n");
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on unauthorized #[coverage(off)] attribute");
    result.assert_stderr_contains("forbidden `coverage(off)` attribute");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_list_form_verifier_attribute() {
    let fixture = VerifyGateFixture::new();
    let kernel_dir = fixture.repo.join("crates/vs-core/src/kernel");
    fs::create_dir_all(&kernel_dir).expect("create kernel fixture dir");
    fs::write(
        kernel_dir.join("carrier.rs"),
        "use vstd::prelude::*;\nverus! {\n#[verifier(external_body)]\npub fn forged_list_form_external_body() {}\n}\n",
    )
    .expect("write kernel/carrier.rs");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on list-form #[verifier(external_body)] attribute");
    result.assert_stderr_contains(
        "kernel/carrier.rs: forbidden list-form `#[verifier(...)]` attribute; use canonical `#[verifier::...]` syntax",
    );
    result.assert_stderr_contains(
        "kernel/carrier.rs: forbidden verifier attribute `#[verifier::external_body]`",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_alternate_verus_macro_entrypoint() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nverus_keep_ghost! {{\n    pub proof fn cheat()\n        ensures\n            false,\n    {{\n        assume(false);\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on alternate Verus macro verus_keep_ghost!");
    result.assert_stderr_contains(
        "forbidden alternate Verus macro `verus_keep_ghost!` (only `verus! { ... }` is permitted)",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_cfg_attr_boolean_literal_external_body_bypass() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nverus! {{\n    #[cfg_attr(true, verifier::external_body)]\n    pub fn forged_cfg_true_external_body()\n        ensures\n            false,\n    {{}}\n\n    #[cfg_attr(not(false), verifier::external_body)]\n    pub fn forged_cfg_not_false_external_body()\n        ensures\n            false,\n    {{}}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on cfg_attr(true/not(false), verifier::external_body)");
    result.assert_stderr_contains(
        "lib.rs: forbidden verifier attribute `#[verifier::external_body]`",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_transitive_alias_smuggling_bypass() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nuse vstd::prelude as p;\nuse p::verus as v;\nuse p::admit as ok;\n\nv! {{\n    pub proof fn forged_aliased_admit()\n        ensures\n            false,\n    {{\n        ok();\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on two-step vstd::prelude alias smuggling");
    result.assert_stderr_contains(
        "lib.rs: forbidden renaming of Verus import `vstd::prelude` (`prelude as p`)",
    );
    result.assert_stderr_contains(
        "lib.rs: forbidden renaming of `verus` macro import (`verus as v`)",
    );
    result.assert_stderr_contains(
        "lib.rs: forbidden renaming of Verus directive import `p::admit` (`admit as ok`)",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_extern_crate_vstd_alias() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nextern crate vstd as v;\n\nv::prelude::verus! {{\n    pub proof fn aliased_extern_crate_vstd() {{}}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on extern crate vstd as v aliasing");
    result.assert_stderr_contains(
        "lib.rs: forbidden aliasing of Verus crate (`extern crate vstd as v`)",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_raw_ident_bypass_attempts() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nr#verus! {{\n    #[r#verifier::external_body]\n    pub fn forged_raw_external_body()\n        ensures\n            false,\n    {{}}\n\n    pub proof fn forged_raw_admit()\n        ensures\n            false,\n    {{\n        r#admit();\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on raw-identifier r#verus!/r#verifier/r#admit bypass");
    result.assert_stderr_contains(
        "lib.rs: forbidden verifier attribute `#[verifier::external_body]`",
    );
    result.assert_stderr_contains("lib.rs: forbidden call `admit(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_desugared_assume_underscore_builtin() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nverus! {{\n    pub proof fn forged_assume_underscore()\n        ensures\n            false,\n    {{\n        assume_(false);\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on desugared assume_(false) builtin inside verus!");
    result.assert_stderr_contains("lib.rs: forbidden call `assume_(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_assume_termination_attribute() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nverus! {{\n    #[verifier::assume_termination]\n    pub fn forged_assume_termination() {{\n        loop {{}}\n    }}\n\n    pub fn forged_loop_assume_termination() {{\n        #[verifier::assume_termination]\n        loop {{}}\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on #[verifier::assume_termination] inside verus!");
    result.assert_stderr_contains(
        "lib.rs: forbidden verifier attribute `#[verifier::assume_termination]`",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_verbatim_braced_leading_colon_use_bypass() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nuse {{::vstd::prelude::verus as v, ::vstd::prelude::admit as ok}};\n\nv! {{\n    pub proof fn forged()\n        ensures\n            false,\n    {{\n        ok();\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on Item::Verbatim braced leading-:: use bypass");
    result.assert_stderr_contains(
        "lib.rs: forbidden unparsed `Item::Verbatim` AST drop (fail-closed)",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_legacy_bodyless_spec_fn_free_and_impl() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nverus! {{\n    pub spec fn foo(x: int) -> bool;\n\n    pub struct S;\n\n    impl S {{\n        pub spec fn bar(x: int) -> bool;\n    }}\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on legacy bodyless spec fn (free and impl)");
    result.assert_stderr_contains("lib.rs: forbidden bodyless function `foo` without `uninterp`");
    result
        .assert_stderr_contains("lib.rs: forbidden bodyless function `S::bar` without `uninterp`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_macro_rules_hiding_external_body_and_admit() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nmacro_rules! m {{\n    () => {{\n        verus! {{\n            #[verifier::external_body]\n            pub fn f() {{}}\n            pub proof fn g() {{ admit(); }}\n        }}\n    }};\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on macro_rules! hiding external_body and admit");
    result.assert_stderr_contains(
        "lib.rs: forbidden identifier `external_body` inside macro token stream",
    );
    result.assert_stderr_contains("lib.rs: forbidden identifier `admit` inside macro token stream");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_non_verus_macro_argument_admit() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nextern crate alloc;\npub fn h() -> alloc::vec::Vec<u32> {{\n    alloc::vec![{{ admit(); 1 }}]\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on vec![{ admit(); 1 }] non-verus! macro argument");
    result.assert_stderr_contains("lib.rs: forbidden identifier `admit` inside macro token stream");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_macro_rules_forging_refined_struct_literal() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nmacro_rules! forge {{\n    ($x:expr) => {{\n        Refined {{ inner: $x, rule: RuleMarker::new() }}\n    }};\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on macro_rules! forging Refined { ... } struct literal");
    result.assert_stderr_contains(
        "lib.rs: forbidden `Refined { ... }` struct literal inside macro token stream",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_missing_downstream_crate_without_override() {
    let fixture = VerifyGateFixture::new();
    let result = fixture.verify_with_env(&[]);
    result.assert_failure("scripts/verify without tests/verus_downstream and without override");
    result.assert_stderr_contains("required downstream verification crate manifest");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_under_floor_verified_body_count() {
    let fixture = VerifyGateFixture::new();
    let result = fixture.verify_with_env(&[("VS_VERIFY_ALLOW_MISSING_DOWNSTREAM", "1")]);
    result.assert_failure("scripts/verify when 1-body sentinel is below vs-core body floor");
    result.assert_stderr_contains("below required minimum floor of 3000");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_admit_in_architecture_md_block() {
    let fixture = VerifyGateFixture::new();
    let arch_path = fixture.repo.join("docs/ARCHITECTURE.md");
    let orig = fs::read_to_string(&arch_path).expect("read docs/ARCHITECTURE.md");
    let mutated = replace_unique(
        &orig,
        "proof { use_type_invariant(&self); }\n        self.inner",
        "proof { admit(); use_type_invariant(&self); }\n        self.inner",
    );
    fs::write(&arch_path, mutated).expect("write mutated docs/ARCHITECTURE.md");
    let result = fixture.verify();
    result.assert_failure("scripts/verify on admit() inside docs/ARCHITECTURE.md block");
    result.assert_stderr_contains("docs/ARCHITECTURE.md#ARC-L0-01");
    result.assert_stderr_contains("forbidden call `admit(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_include_macro() {
    let fixture = VerifyGateFixture::new();
    fs::write(
        fixture.repo.join("crates/vs-core/src/sneaky.in"),
        "verus! { #[verifier::external_body] pub fn sneaky() {} }\n",
    )
    .expect("write sneaky.in");
    let bad = format!("{SENTINEL_LIB}\ninclude!(\"sneaky.in\");\n");
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on include! pulling non-.rs source");
    result.assert_stderr_contains("lib.rs: forbidden `include!` macro");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_non_rs_mod_path_attribute() {
    let fixture = VerifyGateFixture::new();
    fs::write(
        fixture.repo.join("crates/vs-core/src/sneaky.txt"),
        "verus! { #[verifier::external_body] pub fn sneaky() {} }\n",
    )
    .expect("write sneaky.txt");
    let bad = format!("{SENTINEL_LIB}\n#[path = \"sneaky.txt\"]\nmod sneaky;\n");
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on non-.rs #[path] attribute");
    result.assert_stderr_contains("lib.rs: forbidden `#[path = \"sneaky.txt\"]` attribute");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_macro_rules_forging_refined_turbofish_and_self_inner() {
    let fixture = VerifyGateFixture::new();
    let bad = format!(
        "{SENTINEL_LIB}\nmacro_rules! forge_turbofish {{\n    ($x:expr) => {{\n        Refined::<u8, R> {{ inner: $x, rule: RuleMarker::new() }}\n    }};\n}}\nmacro_rules! forge_self_inner {{\n    ($x:expr) => {{\n        Self {{ inner: $x, rule: RuleMarker::new() }}\n    }};\n}}\n"
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure(
        "scripts/verify on macro_rules! forging Refined::<...>{} and Self { inner: ... }",
    );
    result.assert_stderr_contains(
        "lib.rs: forbidden `Refined { ... }` struct literal inside macro token stream",
    );
    result.assert_stderr_contains(
        "lib.rs: forbidden `Refined { ... }` construction via `Self { ... }` inside macro token stream",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_missing_tcb_inventory_heading() {
    let fixture = VerifyGateFixture::new();
    let doc_path = fixture.repo.join("docs/verification.md");
    let orig = fs::read_to_string(&doc_path).expect("read docs/verification.md");
    let mutated = replace_unique(
        &orig,
        "## 3. Trusted Computing Base (TCB) Inventory",
        "## 3. Removed Heading",
    );
    fs::write(&doc_path, mutated).expect("write mutated docs/verification.md");
    let result = fixture.verify();
    result.assert_failure("scripts/verify when docs/verification.md lacks level-2 TCB heading");
    result.assert_stderr_contains("docs/verification.md: missing required level-2");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_auto_chosen_verus_triggers() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "} // verus!",
        "/// Negative control with competing `Seq::index` tuple triggers emitting Verus auto-trigger notes.
pub proof fn lemma_unannotated_auto_trigger(a: Seq<(int, int)>, b: Seq<(int, int)>)
    requires
        a == b,
    ensures
        forall|i: int| 0 <= i < a.len() ==> a[i].0 == b[i].0 && a[i].1 == b[i].1,
{
}

} // verus!",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on unannotated Verus quantifier emitting auto triggers");
    result.assert_stderr_contains("`automatically chose triggers` note(s) for vs-core profile");
    result.assert_stderr_contains("note: automatically chose triggers for this expression:");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_opaque_constant_bool_stub() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "} // verus!",
        "/// Disguised `uninterp` stub hiding `{ false }` behind `#[verifier::opaque]`.
#[verifier::opaque]
pub closed spec fn fake(_pattern: Seq<char>, _input: Seq<char>) -> bool {
    false
}

} // verus!",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on #[verifier::opaque] constant-bool stub");
    result.assert_stderr_contains(
        "lib.rs: forbidden `#[verifier::opaque]` spec function `fake` with constant boolean body `false`",
    );
    result.assert_stderr_contains("lib.rs: unlisted `#[verifier::opaque]` site `fake`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_unlisted_multi_stmt_opaque_const_stub() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "} // verus!",
        "/// Disguised multi-statement constant-bool `#[verifier::opaque]` stub.
#[verifier::opaque]
pub closed spec fn fake_multi(_x: int) -> bool {
    let hidden = 0int;
    true
}

} // verus!",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on multi-stmt #[verifier::opaque] constant-bool stub");
    result.assert_stderr_contains(
        "lib.rs: forbidden `#[verifier::opaque]` spec function `fake_multi` with constant boolean body `true`",
    );
    result.assert_stderr_contains("lib.rs: unlisted `#[verifier::opaque]` site `fake_multi`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_unlisted_non_constant_opaque_spec_fn() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "} // verus!",
        "/// Unlisted non-constant `#[verifier::opaque]` spec function.
#[verifier::opaque]
pub open spec fn unlisted_real(x: int) -> bool {
    x > 0
}

} // verus!",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on unlisted non-constant #[verifier::opaque] spec fn");
    result.assert_stderr_contains("lib.rs: unlisted `#[verifier::opaque]` site `unlisted_real`");
}

#[test]
#[ignore = "verify-gate harness"]
fn verify_gate_rejects_unlisted_opaque_outside_module_stub() {
    let fixture = VerifyGateFixture::new();
    let bad = replace_unique(
        SENTINEL_LIB,
        "} // verus!",
        "/// Disguised `#[verifier::opaque_outside_module]` constant-bool stub.
#[verifier::opaque_outside_module]
pub open spec fn smuggled_outside_module(_x: int) -> bool {
    let b: bool = true;
    b
}

} // verus!",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on #[verifier::opaque_outside_module] stub");
    result.assert_stderr_contains(
        "lib.rs: forbidden `#[verifier::opaque_outside_module]` spec function `smuggled_outside_module` with constant boolean body `true`",
    );
    result.assert_stderr_contains(
        "lib.rs: unlisted `#[verifier::opaque]` site `smuggled_outside_module`",
    );
}

// ---------------------------------------------------------------------------
// DownstreamControls (17 tests)
// ---------------------------------------------------------------------------

#[test]
#[ignore = "verify-gate harness"]
fn downstream_baseline_builds_and_verifies() {
    let fixture = DownstreamFixture::new();
    let check = fixture.cargo_check();
    check.assert_success("downstream baseline cargo check");
    let verify = fixture.verus_verify();
    verify.assert_success("downstream baseline cargo verus verify");
    verify.assert_stdout_contains("verified, 0 errors");
    let verify_all = fixture.verus_verify_all_features();
    verify_all.assert_success("downstream baseline cargo verus verify --all-features");
    verify_all.assert_stdout_contains("verified, 0 errors");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_forged_gate_impl() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Attempted downstream forge of sealed `vs_core::Gate`.
pub struct ForgedGate;

impl vs_core::Gate for ForgedGate {
    const VALID: () = ();

    open spec fn gate_wf() -> bool {
        false
    }
}
} // verus!
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream forged Gate impl");
    result.assert_stderr_contains("E0277");
    result.assert_stderr_contains("GateSealed");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_forged_pure_filter_impl() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
impl vs_core::PureFilter<String> for NonEmpty {
    proof fn lemma_pure_filter(_x: Seq<char>) {}
}
} // verus!
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream forged PureFilter impl");
    result.assert_stderr_contains("E0277");
    result.assert_stderr_contains("PureSealed");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_forged_implies_impl() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
impl vs_core::Implies<String, NonEmpty> for NonEmpty {
    type EdgeGate = vs_core::trusted_std::AlwaysValidGate;

    open spec fn edge_valid() -> bool { true }
    proof fn lemma_gate_implies_edge() {}
    proof fn lemma_implies_wf() {}
    proof fn lemma_implies_admits(_x: Seq<char>) {}
    proof fn lemma_implies_carried(_x: Seq<char>) {}
}
} // verus!
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream forged Implies impl");
    result.assert_stderr_contains("E0277");
    result.assert_stderr_contains("EdgeSealed");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_refined_from_proven_bypass() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
/// Attempted downstream call to crate-internal `Refined::from_proven`.
pub fn bypass_refined() -> Refined<String, NonEmpty> {
    Refined::<String, NonEmpty>::from_proven(String::new())
}
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream Refined::from_proven bypass");
    result.assert_stderr_contains("E0624");
    result.assert_stderr_contains("from_proven");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_rejected_new_bypass() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Attempted downstream forgery of `Rejected<String, NonEmpty>`.
pub fn bypass_rejected() -> vs_core::Rejected<String, NonEmpty> {
    vs_core::Rejected::<String, NonEmpty>::new(StubError::Empty, Ghost(Seq::empty()))
}
} // verus!
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream Rejected::new bypass");
    result.assert_stderr_contains("E0624");
    result.assert_stderr_contains("new");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_false_postcondition_in_verus_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// False postcondition control: claims arbitrary `DomainType` has length > 10.
pub fn false_postcondition_control(d: &DomainType) -> (len: usize)
    ensures
        len > 10,
{
    d.byte_len()
}
} // verus!
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream false postcondition cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream false postcondition cargo verus verify");
    verify.assert_stderr_contains("postcondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_forged_rule_bypass_in_verus_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Forged rule claiming `NonEmpty` spec while returning `Ok(raw)` unchecked.
pub struct ForgedBypassRule;

impl SpecRule<String> for ForgedBypassRule {
    type Error = StubError;
    open spec fn rule_wf() -> bool { true }
    open spec fn spec_admits(raw: Seq<char>) -> bool { raw.len() > 0 }
    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> { raw }
    open spec fn spec_carried(val: Seq<char>) -> bool { val.len() > 0 }
    open spec fn spec_error(_raw: Seq<char>) -> StubError { StubError::Empty }
    proof fn lemma_canon_carried(_raw: Seq<char>) {}
    proof fn lemma_carried_admits(_val: Seq<char>) {}
    proof fn lemma_carried_idempotent(_val: Seq<char>) {}
}

impl Rule<String> for ForgedBypassRule {
    fn refine(raw: String) -> (res: Result<String, StubError>) {
        Ok(raw)
    }
}

/// Attempts to wrap an empty string using the forged bypass rule.
pub fn forge_refined_empty() -> Result<Refined<String, ForgedBypassRule>, StubError> {
    Refined::<String, ForgedBypassRule>::try_new(String::new())
}
} // verus!
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream forged rule bypass cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream forged rule bypass cargo verus verify");
    verify.assert_stderr_contains("postcondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_unproved_rule_wf_refined_construction_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Ill-formed rule (`rule_wf() == false`) used without establishing `rule_wf`.
pub struct IllFormedRule;

impl SpecRule<String> for IllFormedRule {
    type Error = StubError;
    open spec fn rule_wf() -> bool { false }
    open spec fn spec_admits(_raw: Seq<char>) -> bool { true }
    open spec fn spec_canon(raw: Seq<char>) -> Seq<char> { raw }
    open spec fn spec_carried(_val: Seq<char>) -> bool { true }
    open spec fn spec_error(_raw: Seq<char>) -> StubError { StubError::Empty }
    proof fn lemma_canon_carried(_raw: Seq<char>) {}
    proof fn lemma_carried_admits(_val: Seq<char>) {}
    proof fn lemma_carried_idempotent(_val: Seq<char>) {}
}

impl Rule<String> for IllFormedRule {
    fn refine(raw: String) -> (res: Result<String, StubError>) {
        Ok(raw)
    }
}

/// Attempts to call `Refined::try_new` when `IllFormedRule::rule_wf()` is false.
pub fn unproved_wf_construction(raw: String) -> Result<Refined<String, IllFormedRule>, StubError> {
    Refined::<String, IllFormedRule>::try_new(raw)
}
} // verus!
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream unproved rule_wf cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream unproved rule_wf cargo verus verify");
    verify.assert_stderr_contains("precondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_unsound_unreachable_arm_in_verus_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
/// Two-stage dead-arm negative proof control (`VS-VERUS-05`, `ARC-L3-01`):
/// places the reachable `StringError::BadChar` variant for
/// `And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>` inside `unreachable`.
/// Ordinary `cargo check` accepts the code; Verus MUST reject it because Z3
/// cannot discharge `unwrap_proved_some`'s `opt.is_some()` precondition.
pub mod unsound_dead_arm_control {
    use alloc::string::String;
    use vs::primitive::{AsciiAlphanumeric, EachChar, LenChars, StringError};
    use vs::And;

    vs::refinement! {
        /// Unsound error-mapping control.
        #[derive(Debug, Clone, PartialEq, Eq)]
        pub UnsoundFlightCode: String, And<LenChars<3, 8>, EachChar<AsciiAlphanumeric>>;

        /// Unsound error enum omitting reachable `BadChar`.
        #[derive(Clone, Copy)]
        error StringError => pub UnsoundFlightCodeError {
            /// Character count outside `3..=8`.
            StringError::CharCountOutOfRange { actual } => Length {
                /// Observed character count.
                actual: usize,
            }: \"length {actual} not in 3..=8\",
            unreachable StringError::BadChar { .. }
                | StringError::ByteLenOutOfRange { .. }
                | StringError::Empty
                | StringError::BadFirstChar
                | StringError::BadHexLength { .. },
        }
    }
}
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream unsound dead-arm control cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream unsound dead-arm control cargo verus verify");
    verify.assert_stderr_contains("precondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_ast_hygiene_admit() {
    let fixture = DownstreamFixture::new();
    let bad = replace_unique(
        &fixture.orig_lib,
        "broadcast use DomainType::lemma_carried_ascii_byte_eq_char;",
        "admit();",
    );
    fixture.write_lib(&bad);
    let result = fixture.verify();
    result.assert_failure("scripts/verify on downstream AST hygiene admit() control");
    result.assert_stderr_contains("forbidden call `admit(...)`");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_zero_mirrored_features_dispatches_serde_and_proptest() {
    let fixture = DownstreamFixture::new();

    // 1. Mechanically verify `tests/verus_downstream` declares ZERO mirrored
    //    upstream Cargo feature names (`ARC-STRAT-01`, `L4-03b`).
    let meta = fixture.cargo_metadata_no_deps();
    meta.assert_success("downstream cargo metadata --no-deps");
    let parsed: serde_json::Value =
        serde_json::from_str(&meta.stdout).expect("parse downstream cargo metadata JSON");
    let pkg = parsed
        .get("packages")
        .and_then(serde_json::Value::as_array)
        .and_then(|pkgs| {
            pkgs.iter().find(|p| {
                p.get("name").and_then(serde_json::Value::as_str) == Some("verus_downstream")
            })
        })
        .expect("find verus_downstream package in metadata");
    let features = pkg
        .get("features")
        .and_then(serde_json::Value::as_object)
        .expect("read verus_downstream features object");

    for forbidden in [
        "chrono", "decimal", "hex", "literals", "proptest", "regex", "serde", "unicode", "url",
    ] {
        assert!(
            !features.contains_key(forbidden),
            "tests/verus_downstream must not mirror upstream feature `{forbidden}`"
        );
    }

    // 2. Verify runtime tests across default, serde-only, proptest-only, and
    //    all-features consumer profiles without mirrored features.
    let default_test = fixture.cargo_test_with_args(&["--no-default-features"]);
    default_test.assert_success("downstream cargo test --no-default-features");
    default_test.assert_stdout_contains("l3_production_refinement_macro_works_downstream");

    let codecs_test = fixture.cargo_test_with_args(&["--features", "downstream_codecs"]);
    codecs_test.assert_success("downstream cargo test --features downstream_codecs");
    codecs_test.assert_stdout_contains("downstream_serde_dispatches_without_mirrored_feature");

    let props_test = fixture.cargo_test_with_args(&["--features", "downstream_props"]);
    props_test.assert_success("downstream cargo test --features downstream_props");
    props_test.assert_stdout_contains("downstream_proptest_dispatches_without_mirrored_feature");

    let all_test = fixture.cargo_test_with_args(&["--all-features"]);
    all_test.assert_success("downstream cargo test --all-features");
    all_test.assert_stdout_contains("downstream_serde_dispatches_without_mirrored_feature");
    all_test.assert_stdout_contains("downstream_proptest_dispatches_without_mirrored_feature");
    all_test.assert_stdout_contains(
        "downstream_proptest_and_serde_round_trip_without_mirrored_features",
    );
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_forged_pipeline_compatible_impl() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Attempted downstream forge of sealed `vs_core::PipelineCompatible`
/// pairing `NonEmpty` before canonicalising `Trim<NonEmpty>`.
impl vs_core::PipelineCompatible<String, Trim<NonEmpty>> for NonEmpty {
    proof fn lemma_pipeline_compatible(_mid: Seq<char>) {}
}
} // verus!
",
    );
    let result = fixture.cargo_check();
    result.assert_failure("downstream forged PipelineCompatible impl");
    result.assert_stderr_contains("E0277");
    result.assert_stderr_contains("PipelineSealed");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_unproved_strengthening_on_prod_refinement_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Consumer proof-bypass negative control (`VS-VERUS-04`, `ARC-TC-01`):
/// claims an unproved strengthening postcondition (`>= 1024`) on a production
/// `vs::refinement!` carrier (`ActivePort: Within<1, 60_000>`).
/// Ordinary `cargo check` passes; Verus MUST reject the unproved claim.
pub fn unproved_active_port_strengthening(port: l3_production::active_ports::ActivePort) -> (p: u16)
    ensures
        p >= 1024,
{
    port.into_inner()
}
} // verus!
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream unproved prod refinement strengthening cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream unproved prod refinement strengthening cargo verus verify");
    verify.assert_stderr_contains("postcondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_unsound_record_proof_equiv_bypass_in_verus_after_cargo_check() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
/// Consumer proof-bypass negative control (`VS-VERUS-04`, `ARC-L3-02`):
/// spoofs `exec_rule` in split `vs::record!` to accept every `(lo, hi)` while
/// `spec_rule` promises `lo <= hi` with an empty `proof_equiv` body.
/// Ordinary `cargo check` accepts the code; Verus MUST reject it.
pub mod unsound_record_bypass_control {
    #[cfg(verus_only)]
    use vs::Model;
    #[cfg(verus_only)]
    use vstd::prelude::*;

    vs::record! {
        /// Spoofed record attempting to forge `lo <= hi` without checking it.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct ForgedBounds {
            /// Lower bound.
            lo: u32,
            /// Upper bound.
            hi: u32,
        }

        exec_rule(lo, hi) {
            let _ = (lo, hi);
            Ok(())
        }

        spec_rule(lo, hi) {
            if lo <= hi {
                Ok(())
            } else {
                Err(ForgedBoundsError::Inverted)
            }
        }

        proof_equiv(lo, hi) {
            let _ = (lo, hi);
        }

        /// Rejection error.
        #[derive(Clone, Copy)]
        error ForgedBoundsError {
            /// Lower bound exceeded upper bound.
            Inverted => \"lo must be <= hi\",
        }
    }
}
",
    );
    let check = fixture.cargo_check();
    check.assert_success("downstream unsound record proof_equiv bypass cargo check");
    let verify = fixture.verus_verify();
    verify.assert_failure("downstream unsound record proof_equiv bypass cargo verus verify");
    verify.assert_stderr_contains("postcondition not satisfied");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_invalid_consumer_weaken_direction_on_build() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
/// Consumer proof-bypass negative control (`VS-API-02`, `ARC-TC-01`):
/// attempts to weaken a wider production `vs::refinement!` (`Within<0, 60_000>`)
/// into a strictly narrower target (`Within<1, 60_000>`). Even without Verus,
/// `cargo build` MUST reject the inverted `Gate::VALID` at compile time (`E0080`).
pub mod invalid_weaken_control {
    use vs::primitive::Within;

    vs::refinement! {
        /// Attempted unsound weakening from `0..=60_000` into `1..=60_000`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub InvalidWeakenPort: u16, Within<0, 60_000>;
        weaken into_active => super::l3_production::active_ports::ActivePort;
    }

    /// Force monomorphisation of the invalid `weaken` method.
    pub fn force_invalid_weaken(
        p: InvalidWeakenPort,
    ) -> super::l3_production::active_ports::ActivePort {
        p.into_active()
    }
}
",
    );
    let build = fixture.cargo_build();
    build.assert_failure("downstream invalid consumer weaken direction cargo build");
    build.assert_stderr_contains("E0080");
}

#[test]
#[ignore = "verify-gate harness"]
fn downstream_rejects_external_body_proof_bypass_in_verify_gate() {
    let fixture = DownstreamFixture::new();
    fixture.append_lib(
        "
verus! {
/// Consumer proof-bypass negative control (`VS-VERUS-04`, `ARC-TC-01`):
/// attempts to skip Verus proof verification via `#[verifier::external_body]`.
#[verifier::external_body]
pub fn external_body_bypass(port: l3_production::active_ports::ActivePort) -> (p: u16)
    ensures
        p >= 1024,
{
    port.into_inner()
}
} // verus!
",
    );
    let result = fixture.verify();
    result.assert_failure("scripts/verify on downstream external_body proof bypass");
    result.assert_stderr_contains("forbidden verifier attribute `#[verifier::external_body]`");
}
