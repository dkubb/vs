"""Exercise the real `vs` Verus verification, AST hygiene, and layer-import gates."""

import os
import pathlib
import shutil
import subprocess
import tempfile
import unittest


SENTINEL_LIB = """//! `vs-core` test fixture.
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
"""


class VerifyGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = pathlib.Path(__file__).resolve().parent.parent
        cls.temp = tempfile.TemporaryDirectory(prefix="vs-verify-gate-")
        cls.repo = pathlib.Path(cls.temp.name) / "repo"
        shutil.copytree(
            cls.source,
            cls.repo,
            ignore=shutil.ignore_patterns(
                ".git", ".tools", "target", "*.yaml.lock", "verus_downstream"
            ),
        )
        (cls.repo / ".tools").symlink_to(
            cls.source / ".tools", target_is_directory=True
        )
        cls.vs_core_manifest = (cls.repo / "crates/vs-core/Cargo.toml").read_text()
        cls.vs_core_lib = SENTINEL_LIB

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def setUp(self):
        (self.repo / "crates/vs-core/Cargo.toml").write_text(self.vs_core_manifest)
        (self.repo / "crates/vs-core/src/lib.rs").write_text(self.vs_core_lib)
        for extra in [
            self.repo / "crates/vs-core/src/kernel",
            self.repo / "crates/vs-core/src/algebra",
        ]:
            if extra.exists():
                shutil.rmtree(extra)

    def verify(self):
        return subprocess.run(
            ["scripts/verify"],
            cwd=self.repo,
            text=True,
            capture_output=True,
            check=False,
        )

    def test_accepts_verified_library(self):
        result = self.verify()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("verification results:: 1 verified, 0 errors", result.stdout)

    def test_rejects_project_opt_out(self):
        manifest = self.vs_core_manifest.replace(
            "[package.metadata.verus]\nverify = true",
            "[package.metadata.verus]\nverify = false",
        )
        self.assertNotEqual(manifest, self.vs_core_manifest)
        (self.repo / "crates/vs-core/Cargo.toml").write_text(manifest)
        result = self.verify()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("must opt into Verus verification", result.stderr)

    def test_rejects_zero_verified_project_bodies(self):
        (self.repo / "crates/vs-core/src/lib.rs").write_text(
            "//! Empty.\n#![no_std]\n#[expect(unused_imports, reason = \"verus prelude\")]\nuse vstd::prelude::*;\n/// Constant.\npub const X: u32 = 1;\n"
        )
        result = self.verify()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("no verified project library bodies", result.stderr)

    def test_rejects_failing_proof_control_after_ordinary_cargo_check(self):
        broken = self.vs_core_lib.replace("next == value + 1", "next == value + 2")
        self.assertNotEqual(broken, self.vs_core_lib)
        (self.repo / "crates/vs-core/src/lib.rs").write_text(broken)
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(self.repo / "target/verus")
        check = subprocess.run(
            ["cargo", "check", "--locked", "--offline", "-p", "vs-core", "--lib"],
            cwd=self.repo,
            text=True,
            capture_output=True,
            check=False,
            env=env,
        )
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        result = self.verify()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("postcondition not satisfied", result.stderr)

    def test_rejects_ast_hygiene_violation_control(self):
        bad = self.vs_core_lib.replace(
            "Some(value.wrapping_add(1))",
            "proof { admit(); }\n        Some(value.wrapping_add(1))",
        )
        (self.repo / "crates/vs-core/src/lib.rs").write_text(bad)
        result = self.verify()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("forbidden call `admit(...)`", result.stderr)

    def test_rejects_forbidden_lower_to_higher_layer_import_control(self):
        kernel_dir = self.repo / "crates/vs-core/src/kernel"
        algebra_dir = self.repo / "crates/vs-core/src/algebra"
        kernel_dir.mkdir(parents=True)
        algebra_dir.mkdir(parents=True)
        (algebra_dir / "mod.rs").write_text("pub struct Dummy;\n")
        (kernel_dir / "mod.rs").write_text("use crate::algebra::Dummy;\n")
        result = self.verify()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("forbidden lower-to-higher layer import", result.stderr)


class DownstreamControls(unittest.TestCase):
    """Negative seal, encapsulation, proof-bypass, and AST-hygiene controls for
    the standalone `tests/verus_downstream` consumer crate (`SPIKE-01`)."""

    @classmethod
    def setUpClass(cls):
        cls.source = pathlib.Path(__file__).resolve().parent.parent
        cls.temp = tempfile.TemporaryDirectory(prefix="vs-downstream-controls-")
        cls.repo = pathlib.Path(cls.temp.name) / "repo"
        shutil.copytree(
            cls.source,
            cls.repo,
            ignore=shutil.ignore_patterns(".git", ".tools", "target", "*.yaml.lock"),
        )
        (cls.repo / ".tools").symlink_to(
            cls.source / ".tools", target_is_directory=True
        )
        cls.downstream = cls.repo / "tests/verus_downstream"
        cls.lib_path = cls.downstream / "src/lib.rs"
        cls.orig_lib = cls.lib_path.read_text()
        cls.check_target = cls.repo / "target/downstream-check"
        cls.verus_target = cls.repo / "target/downstream-verus"
        cls.verus_bin = cls.repo / ".tools/verus-arm64-macos"

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def setUp(self):
        self.lib_path.write_text(self.orig_lib)

    def cargo_check(self):
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(self.check_target)
        return subprocess.run(
            ["cargo", "check", "--locked", "--offline", "--lib"],
            cwd=self.downstream,
            text=True,
            capture_output=True,
            check=False,
            env=env,
        )

    def verus_verify(self):
        env = os.environ.copy()
        env["PATH"] = f"{self.verus_bin}{os.pathsep}{env.get('PATH', '')}"
        env["CARGO_TARGET_DIR"] = str(self.verus_target)
        return subprocess.run(
            ["cargo", "verus", "verify", "--locked", "--offline", "--lib"],
            cwd=self.downstream,
            text=True,
            capture_output=True,
            check=False,
            env=env,
        )

    def test_baseline_downstream_builds_and_verifies(self):
        check = self.cargo_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        verify = self.verus_verify()
        self.assertEqual(verify.returncode, 0, verify.stdout + verify.stderr)
        self.assertIn("verified, 0 errors", verify.stdout)

    def test_rejects_forged_downstream_gate_impl(self):
        snippet = """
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
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        result = self.cargo_check()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("E0277", result.stderr)
        self.assertIn("GateSealed", result.stderr)

    def test_rejects_forged_downstream_pure_filter_impl(self):
        snippet = """
verus! {
impl vs_core::PureFilter<String> for NonEmpty {
    proof fn lemma_pure_filter(_x: Seq<char>) {}
}
} // verus!
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        result = self.cargo_check()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("E0277", result.stderr)
        self.assertIn("PureSealed", result.stderr)

    def test_rejects_forged_downstream_implies_impl(self):
        snippet = """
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
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        result = self.cargo_check()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("E0277", result.stderr)
        self.assertIn("EdgeSealed", result.stderr)

    def test_rejects_downstream_refined_from_proven_bypass(self):
        snippet = """
/// Attempted downstream call to crate-internal `Refined::from_proven`.
pub fn bypass_refined() -> Refined<String, NonEmpty> {
    Refined::<String, NonEmpty>::from_proven(String::new())
}
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        result = self.cargo_check()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("E0624", result.stderr)
        self.assertIn("from_proven", result.stderr)

    def test_rejects_downstream_rejected_new_bypass(self):
        snippet = """
verus! {
/// Attempted downstream forgery of `Rejected<String, NonEmpty>`.
pub fn bypass_rejected() -> vs_core::Rejected<String, NonEmpty> {
    vs_core::Rejected::<String, NonEmpty>::new(StubError::Empty, Ghost(Seq::empty()))
}
} // verus!
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        result = self.cargo_check()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("E0624", result.stderr)
        self.assertIn("new", result.stderr)

    def test_rejects_false_postcondition_in_verus_after_cargo_check(self):
        snippet = """
verus! {
/// False postcondition control: claims arbitrary `DomainType` has length > 10.
pub fn false_postcondition_control(d: &DomainType) -> (len: usize)
    ensures
        len > 10,
{
    d.byte_len()
}
} // verus!
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        check = self.cargo_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        verify = self.verus_verify()
        self.assertNotEqual(verify.returncode, 0)
        self.assertIn("postcondition not satisfied", verify.stderr)

    def test_rejects_forged_rule_bypass_in_verus_after_cargo_check(self):
        snippet = """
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
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        check = self.cargo_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        verify = self.verus_verify()
        self.assertNotEqual(verify.returncode, 0)
        self.assertIn("postcondition not satisfied", verify.stderr)

    def test_rejects_unproved_rule_wf_refined_construction_after_cargo_check(self):
        snippet = """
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
"""
        self.lib_path.write_text(self.orig_lib + snippet)
        check = self.cargo_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        verify = self.verus_verify()
        self.assertNotEqual(verify.returncode, 0)
        self.assertIn("precondition not satisfied", verify.stderr)

    def test_rejects_ast_hygiene_admit_in_downstream(self):
        bad = self.orig_lib.replace(
            "broadcast use DomainType::lemma_carried_ascii_byte_eq_char;",
            "admit();",
        )
        self.assertNotEqual(bad, self.orig_lib)
        self.lib_path.write_text(bad)
        result = subprocess.run(
            ["scripts/verify"],
            cwd=self.repo,
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("forbidden call `admit(...)`", result.stderr)


if __name__ == "__main__":
    unittest.main()
