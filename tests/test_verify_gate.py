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
            ignore=shutil.ignore_patterns(".git", ".tools", "target", "*.yaml.lock"),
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


if __name__ == "__main__":
    unittest.main()
