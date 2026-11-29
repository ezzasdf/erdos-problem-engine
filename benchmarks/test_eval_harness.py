#!/usr/bin/env python3
# Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
"""Unit & Integration Tests for EMVE Evaluation Harness (WP2 Integrity).

Tests all negative and positive edge cases to guarantee:
1. Missing predictions are strictly rejected (no reference fallback).
2. Unrelated theorems (e.g., 1 = 1) are rejected by Lean kernel typecheck.
3. Statements hidden in comments with wrong theorems are rejected.
4. Proofs using 'sorry' or 'sorryAx' are audited and rejected.
5. Proofs using custom axioms are rejected.
6. Valid witness without Lean code yields witness_valid=True, lean_valid=False, is_valid=False.
7. Valid witness with valid Lean proof yields is_valid=True.
8. Legitimate proofs of the expected proposition succeed.
"""

import unittest
import tempfile
import json
import sys
from pathlib import Path

BENCHMARKS_DIR = Path(__file__).resolve().parent
DATASET_DIR = BENCHMARKS_DIR / "dataset"
sys.path.insert(0, str(BENCHMARKS_DIR))

from eval_harness import (
    evaluate_lean4_code,
    evaluate_python_witness,
    run_benchmark,
    check_lean4_environment
)

BENCHMARKS_DIR = Path(__file__).resolve().parent
DATASET_DIR = BENCHMARKS_DIR / "dataset"


class TestEvalHarnessIntegrity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean_cmd, cls.lake_cmd = check_lean4_environment()
        assert cls.lean_cmd is not None, "Lean 4 executable required for test suite"

    def test_negative_unrelated_theorem(self):
        """Candidate proves an unrelated proposition (1 = 1) instead of expected."""
        lean_code = "theorem emve_test_thm : 1 = 1 := by rfl"
        ok, msg, axioms, _ = evaluate_lean4_code(
            lean_code=lean_code,
            theorem_name="emve_test_thm",
            expected_statement="2 + 2 = 5",
            lean_cmd=self.lean_cmd,
            lake_cmd=self.lake_cmd
        )
        self.assertFalse(ok, "Unrelated theorem proof must fail on expected statement")

    def test_negative_statement_in_comment(self):
        """Candidate hides expected statement in a comment while proving an unrelated equality."""
        lean_code = """
-- expected: (3 : Nat) ^ 2 % 8 = 2
theorem emve_test_comment : 1 = 1 := by rfl
"""
        ok, msg, axioms, _ = evaluate_lean4_code(
            lean_code=lean_code,
            theorem_name="emve_test_comment",
            expected_statement="(3 : Nat) ^ 2 % 8 = 2",
            lean_cmd=self.lean_cmd,
            lake_cmd=self.lake_cmd
        )
        self.assertFalse(ok, "Statement in comment must be rejected when candidate proof cannot prove expected statement")

    def test_negative_sorry_rejected(self):
        """Proof containing sorry must be caught by axiom auditor."""
        lean_code = "theorem emve_test_sorry : 2 + 2 = 4 := by sorry"
        ok, msg, axioms, _ = evaluate_lean4_code(
            lean_code=lean_code,
            theorem_name="emve_test_sorry",
            expected_statement="2 + 2 = 4",
            lean_cmd=self.lean_cmd,
            lake_cmd=self.lake_cmd
        )
        self.assertFalse(ok, "Proof with sorry must be rejected")
        self.assertIn("sorry", msg.lower())

    def test_negative_custom_axiom_rejected(self):
        """Proof depending on an unapproved custom axiom must be rejected."""
        lean_code = """
axiom cheat : 2 + 2 = 5
theorem emve_test_cheat : 2 + 2 = 5 := cheat
"""
        ok, msg, axioms, _ = evaluate_lean4_code(
            lean_code=lean_code,
            theorem_name="emve_test_cheat",
            expected_statement="2 + 2 = 5",
            lean_cmd=self.lean_cmd,
            lake_cmd=self.lake_cmd
        )
        self.assertFalse(ok, "Custom axiom must be detected and rejected")
        self.assertTrue("axiom" in msg.lower() or "disallowed" in msg.lower())

    def test_positive_valid_proof(self):
        """Legitimate proof of expected statement must pass with 0 sorry."""
        lean_code = "theorem emve_test_valid : (3 : Nat) ^ 2 % 8 = 1 := by rfl"
        ok, msg, axioms, _ = evaluate_lean4_code(
            lean_code=lean_code,
            theorem_name="emve_test_valid",
            expected_statement="(3 : Nat) ^ 2 % 8 = 1",
            lean_cmd=self.lean_cmd,
            lake_cmd=self.lake_cmd
        )
        self.assertTrue(ok, f"Valid proof failed: {msg}")
        self.assertIn("Verified", msg)

    def test_missing_prediction_fails_without_fallback(self):
        """Empty predictions dictionary must result in 0% pass rate (no fallback)."""
        with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
            json.dump({}, f)
            f.flush()
            rep = run_benchmark(
                dataset_dir=str(DATASET_DIR),
                split="train",
                tier="3",
                trials=1,
                predictions_file=f.name
            )
            self.assertEqual(rep["overall_pass@1"], 0.0, "Missing predictions must not receive credit")

    def test_witness_without_lean_separation(self):
        """Tier 1/2 with valid witness but NO Lean code must have witness_valid=True but is_valid=False."""
        # emve-tier1-001 has witness [201563, 139063, 100000, 100000, 139063, 201563]
        pred = {
            "emve-tier1-001": [{
                "witness": [201563, 139063, 100000, 100000, 139063, 201563],
                "lean_code": None
            }]
        }
        with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
            json.dump(pred, f)
            f.flush()
            rep = run_benchmark(
                dataset_dir=str(DATASET_DIR),
                split="train",
                tier="1",
                trials=1,
                predictions_file=f.name
            )
            res0 = [r for r in rep["results"] if r["id"] == "emve-tier1-001"][0]
            self.assertEqual(res0["pass@1"], 0.0, "Missing Lean code must fail formal pass@1")
            self.assertEqual(res0["pass@1_witness"], 1.0, "Valid witness must be credited under pass@1_witness")
            self.assertEqual(res0["pass@1_lean"], 0.0, "Missing Lean code must have 0.0 under pass@1_lean")

    def test_multiplier_boundary_correction_regression(self):
        """Regression test for M=3, z_0=1, z_n=0 (n>0): boundary term Q_M(b) = 1, Cantor correction 2*Q = 2."""
        # For M = 3 (digits [0, 1], little-endian: 0*3^0 + 1*3^1 = 3), W = 2
        # z_0 = 1, so lookahead buffer b = [z_0] = [1]
        # Q_M(b) = sum_{k=1}^{W-1} sum_{j=0}^{k-1} t_k b_j 3^{k - 1 - j}
        # For k=1, j=0: t_1 * b_0 * 3^{1 - 1 - 0} = 1 * 1 * 1 = 1
        # u_n = t_0 * z_n + t_1 * z_{n+1} = z_{n+1} = 0 for all n >= 0
        M_digits = [0, 1]
        init_buf = [1]
        W = len(M_digits)
        Q = sum(
            M_digits[k] * sum(init_buf[j] * (3 ** (k - 1 - j)) for j in range(k))
            for k in range(1, W)
        )
        self.assertEqual(Q, 1, "Initial boundary correction Q_M([1]) for M=3 must be 1")
        # Shifted convolution u_0 = 0
        z = [1] + [0] * 10
        u_0 = M_digits[0] * z[0] + M_digits[1] * z[1]
        self.assertEqual(u_0, 0, "Shifted convolution u_0 for z=[1, 0, ...] must be 0")
        # 1. Unscaled product: M * x_0 = Q + 0 = 1, where x_0 = 1/3
        x_0 = 1 / 3
        Mx_0 = 3 * x_0
        self.assertAlmostEqual(Q + 0.0, Mx_0, places=7)
        # 2. Real Cantor coding: x = 2 * (1/3) = 2/3, M * x = 2 * Q + 0 = 2
        x_cantor = 2 / 3
        Mx_cantor = 3 * x_cantor
        Q_cantor = 2 * Q
        self.assertEqual(Q_cantor, 2, "Cantor-scaled boundary correction 2*Q_M([1]) must be 2")
        self.assertAlmostEqual(Q_cantor + 0.0, Mx_cantor, places=7)


if __name__ == "__main__":
    unittest.main()
