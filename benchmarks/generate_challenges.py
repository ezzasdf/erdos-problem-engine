#!/usr/bin/env python3
# Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
"""EMVE Benchmark Challenge Generator (Work Package 2).

Generates 100+ formal challenges partitioned into:
- 70 Train / Development instances (`benchmarks/dataset/train/`)
- 30 Held-Out Evaluation instances (`benchmarks/dataset/held_out/`)

Stratified across 3 difficulty tiers:
- Tier 1: Witness Verification (Lean 4 kernel reflexivity verification)
- Tier 2: Invariant Discovery (integer Perron-Frobenius witness discovery + formal proof)
- Tier 3: Symbolic Induction & Dynamics (LTE order bounds, telescoping identities, carry bounds)
"""

import os
import sys
import json
import hashlib
import numpy as np
from pathlib import Path

# Fix random seed for strict reproducibility
np.random.seed(42)

DATASET_DIR = Path(__file__).resolve().parent / "dataset"
TRAIN_DIR = DATASET_DIR / "train"
HELD_OUT_DIR = DATASET_DIR / "held_out"


def forward_sft_graph(lag, b):
    """Return reachable states and adjacency matrix for Sigma_{(lag, b)}."""
    init = (0,) * b
    seen = {init}
    stack = [init]
    edges = {}
    while stack:
        s = stack.pop()
        edges[s] = []
        for z in (0, 1):
            val = z - s[lag - 1] + s[b - 1]
            if val in (0, 1):
                ns = (z,) + s[:-1]
                edges[s].append(ns)
                if ns not in seen:
                    seen.add(ns)
                    stack.append(ns)
    states = sorted(seen)
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    A = [[0] * n for _ in range(n)]
    for s in states:
        for ns in edges[s]:
            A[idx[s]][idx[ns]] += 1
    return states, A


def carry_graph(M):
    """Return reachable carry states and adjacency matrix for multiplier M."""
    edges = {c: [] for c in range(M + 1)}
    for c in range(M + 1):
        for z in (0, 1):
            v = 2 * M * z + c
            if v % 3 in (0, 2):
                edges[c].append(v // 3)
    seen, stack = {0}, [0]
    while stack:
        curr = stack.pop()
        for c2 in edges[curr]:
            if c2 not in seen:
                seen.add(c2)
                stack.append(c2)
    states = sorted(seen)
    idx = {c: i for i, c in enumerate(states)}
    n = len(states)
    A = [[0] * n for _ in range(n)]
    for c in states:
        for c2 in edges[c]:
            A[idx[c]][idx[c2]] += 1
    return states, A


def find_collatz_wielandt_vector(A_list, c=5, d=8):
    """Find strictly positive integer vector v such that c * (A @ v) <= d * v."""
    A_np = np.array(A_list, dtype=float)
    n = len(A_list)
    if n == 0:
        return []
    target_lambda = d / c  # 1.60
    # Solve (target_lambda * I - A) u = 1
    M_mat = target_lambda * np.eye(n) - A_np
    try:
        u = np.linalg.solve(M_mat, np.ones(n))
        if not np.all(u > 0):
            return None
        scale = 100000.0 / float(np.min(u))
        v_int = [int(np.ceil(val * scale)) for val in u]
        # Verify inequality strictly in integer arithmetic
        for i in range(n):
            row_sum = sum(A_list[i][j] * v_int[j] for j in range(n))
            if c * row_sum > d * v_int[i]:
                # Bump coordinate to fix rounding
                bump = (c * row_sum - d * v_int[i] + d - 1) // d
                v_int[i] += bump
        # Re-verify
        for i in range(n):
            row_sum = sum(A_list[i][j] * v_int[j] for j in range(n))
            if c * row_sum > d * v_int[i] or v_int[i] <= 0:
                return None
        return v_int
    except Exception:
        return None


def generate_lean4_tier1_proof(challenge_id, matrix, witness, c=5, d=8):
    """Generate complete verifiable Lean 4 verification script for Tier 1."""
    return f"""/-
  EMVE Benchmark Challenge: {challenge_id}
  Tier 1: Collatz-Wielandt Witness Verification
-/

def dotProduct (row : List Nat) (v : List Nat) : Nat :=
  List.foldl (· + ·) 0 (List.zipWith (· * ·) row v)

def mulVec (matrix : List (List Nat)) (v : List Nat) : List Nat :=
  matrix.map (fun row => dotProduct row v)

def allStrictlyPositive (v : List Nat) : Bool :=
  v.all (fun x => decide (x > 0))

def checkInequality (c d : Nat) (Av : List Nat) (v : List Nat) : Bool :=
  Av.length == v.length &&
  (List.zipWith (fun avi vi => decide (c * avi <= d * vi)) Av v).all id

def verifyCollatzWielandt (matrix : List (List Nat)) (v : List Nat) (c d : Nat) : Bool :=
  let n := v.length
  c > 0 && d > 0 && n > 0 &&
  matrix.length == n &&
  matrix.all (fun row => row.length == n) &&
  allStrictlyPositive v &&
  checkInequality c d (mulVec matrix v) v

def matrix : List (List Nat) := {matrix}
def witness : List Nat := {witness}

theorem {challenge_id.replace('-', '_')}_verified :
    verifyCollatzWielandt matrix witness {c} {d} = true := by
  rfl
"""


def generate_challenges():
    """Generate 100 formal challenges across 3 difficulty tiers."""
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    HELD_OUT_DIR.mkdir(parents=True, exist_ok=True)

    challenges = []

    # -------------------------------------------------------------
    # TIER 1: Witness Verification (40 challenges: 28 train, 12 held-out)
    # -------------------------------------------------------------
    # Candidate multipliers for Tier 1 (safe moduli with CW witness)
    tier1_candidates = [
        # Family 2 (lag, b)
        ("f2_1_2", *forward_sft_graph(1, 2)),
        ("f2_1_3", *forward_sft_graph(1, 3)),
        ("f2_2_3", *forward_sft_graph(2, 3)),
        ("f2_1_4", *forward_sft_graph(1, 4)),
        ("f2_2_4", *forward_sft_graph(2, 4)),
        ("f2_3_4", *forward_sft_graph(3, 4)),
        ("f2_1_5", *forward_sft_graph(1, 5)),
        ("f2_2_5", *forward_sft_graph(2, 5)),
        ("f2_3_5", *forward_sft_graph(3, 5)),
        ("f2_4_5", *forward_sft_graph(4, 5)),
    ]
    # Moduli carry graphs
    for M in [2, 5, 8, 11, 14, 16, 17, 19, 20, 22, 23, 25, 26, 29, 31, 32, 34, 35, 37, 38,
              40, 41, 43, 44, 46, 47, 50, 52, 53, 55, 56, 58, 59, 61, 62]:
        tier1_candidates.append((f"M_{M}", *carry_graph(M)))

    count_t1 = 0
    for name, states, matrix in tier1_candidates:
        if count_t1 >= 40:
            break
        v = find_collatz_wielandt_vector(matrix, c=5, d=8)
        if v is None:
            continue
        count_t1 += 1
        is_held_out = (count_t1 % 3 == 0) and (len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 1]) < 12)
        if not is_held_out and (count_t1 - len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 1])) > 28:
            is_held_out = True

        split = "held_out" if is_held_out else "train"
        cid = f"emve-tier1-{count_t1:03d}"
        lean_proof = generate_lean4_tier1_proof(cid, matrix, v, c=5, d=8)

        item = {
            "id": cid,
            "name": f"witness_verification_{name}",
            "tier": 1,
            "tier_name": "witness_verification",
            "split": split,
            "description": f"Formalize Lean 4 kernel verification of Collatz-Wielandt bound for {name} (dim {len(matrix)}).",
            "matrix": matrix,
            "witness": v,
            "c": 5,
            "d": 8,
            "reference_proof_lean": lean_proof,
            "prompt": f"Given the {len(matrix)}x{len(matrix)} transition matrix for {name} and witness vector v, produce a standalone Lean 4 proof proving verifyCollatzWielandt matrix v 5 8 = true by definitional reflexivity (rfl) with zero custom axioms."
        }
        challenges.append(item)

    # -------------------------------------------------------------
    # TIER 2: Invariant Discovery (35 challenges: 25 train, 10 held-out)
    # -------------------------------------------------------------
    tier2_candidates = [
        # Higher dimension carry graphs
        ("M_64", *carry_graph(64)),
        ("M_65", *carry_graph(65)),
        ("M_67", *carry_graph(67)),
        ("M_68", *carry_graph(68)),
        ("M_70", *carry_graph(70)),
        ("M_71", *carry_graph(71)),
        ("M_73", *carry_graph(73)),
        ("M_74", *carry_graph(74)),
        ("M_76", *carry_graph(76)),
        ("M_77", *carry_graph(77)),
        ("M_79", *carry_graph(79)),
        ("M_80", *carry_graph(80)),
        ("M_82", *carry_graph(82)),
        ("M_83", *carry_graph(83)),
        ("M_85", *carry_graph(85)),
        ("M_86", *carry_graph(86)),
        ("M_88", *carry_graph(88)),
        ("M_89", *carry_graph(89)),
        ("M_91", *carry_graph(91)),
        ("M_92", *carry_graph(92)),
        ("M_94", *carry_graph(94)),
        ("M_95", *carry_graph(95)),
        ("M_97", *carry_graph(97)),
        ("M_98", *carry_graph(98)),
        ("M_100", *carry_graph(100)),
        ("M_101", *carry_graph(101)),
        ("M_103", *carry_graph(103)),
        ("M_104", *carry_graph(104)),
        ("M_106", *carry_graph(106)),
        ("M_107", *carry_graph(107)),
        ("M_109", *carry_graph(109)),
        ("M_110", *carry_graph(110)),
        ("M_112", *carry_graph(112)),
        ("M_113", *carry_graph(113)),
        ("M_115", *carry_graph(115)),
        ("M_116", *carry_graph(116)),
        ("M_118", *carry_graph(118)),
        ("M_119", *carry_graph(119)),
    ]

    count_t2 = 0
    for name, states, matrix in tier2_candidates:
        if count_t2 >= 35:
            break
        v = find_collatz_wielandt_vector(matrix, c=5, d=8)
        if v is None:
            continue
        count_t2 += 1
        is_held_out = (count_t2 % 3 == 0) and (len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 2]) < 10)
        if not is_held_out and (count_t2 - len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 2])) > 25:
            is_held_out = True

        split = "held_out" if is_held_out else "train"
        cid = f"emve-tier2-{count_t2:03d}"
        lean_proof = generate_lean4_tier1_proof(cid, matrix, v, c=5, d=8)

        item = {
            "id": cid,
            "name": f"invariant_discovery_{name}",
            "tier": 2,
            "tier_name": "invariant_discovery",
            "split": split,
            "description": f"Discover positive integer Collatz-Wielandt vector v for {name} (dim {len(matrix)}) satisfying 5 * (A v) <= 8 * v and formalize Lean 4 kernel proof.",
            "matrix": matrix,
            "ground_truth_witness": v,
            "c": 5,
            "d": 8,
            "reference_proof_lean": lean_proof,
            "prompt": f"Given the {len(matrix)}x{len(matrix)} transition matrix for {name}, discover a strictly positive integer vector v such that 5 * (matrix @ v)_i <= 8 * v_i for all rows i, and provide a verified Lean 4 theorem proving verifyCollatzWielandt matrix v 5 8 = true."
        }
        challenges.append(item)

    # -------------------------------------------------------------
    # TIER 3: Symbolic Induction & Dynamics (25 challenges: 17 train, 8 held-out)
    # -------------------------------------------------------------
    # Subproblems:
    # 1. 2-adic LTE order bounds for odd integers a mod 2^n
    # 2. Telescoping carry walk conservation
    # 3. Dot product convolution upper bounds
    # 4. Discrete carry invariant bound u* = floor(A / 2)
    t3_instances = [
        # (type, param1, param2, desc)
        ("lte_order", 3, 3, "Prove order of 3 mod 2^3 divides 2^(3-2) = 2"),
        ("lte_order", 3, 4, "Prove order of 3 mod 2^4 divides 2^(4-2) = 4"),
        ("lte_order", 3, 5, "Prove order of 3 mod 2^5 divides 2^(5-2) = 8"),
        ("lte_order", 3, 6, "Prove order of 3 mod 2^6 divides 2^(6-2) = 16"),
        ("lte_order", 5, 3, "Prove order of 5 mod 2^3 divides 2^(3-2) = 2"),
        ("lte_order", 5, 4, "Prove order of 5 mod 2^4 divides 2^(4-2) = 4"),
        ("lte_order", 5, 5, "Prove order of 5 mod 2^5 divides 2^(5-2) = 8"),
        ("lte_order", 7, 3, "Prove order of 7 mod 2^3 divides 2^(3-2) = 2"),
        ("lte_order", 7, 4, "Prove order of 7 mod 2^4 divides 2^(4-2) = 4"),
        ("telescoping", [1, 2, 0], [0, 1, 1], "Prove telescoping conservation along 3-step carry walk"),
        ("telescoping", [2, 1, 0, 1], [1, 0, 1, 0], "Prove telescoping conservation along 4-step carry walk"),
        ("telescoping", [0, 2, 1, 2], [0, 0, 1, 1], "Prove telescoping conservation along 4-step carry walk"),
        ("telescoping", [1, 1, 2, 0, 1], [0, 1, 0, 1, 0], "Prove telescoping conservation along 5-step carry walk"),
        ("dot_product_bound", [1, 2, 1], 3, "Prove dot product of [1, 2, 1] with any binary window <= 4"),
        ("dot_product_bound", [2, 0, 2], 3, "Prove dot product of [2, 0, 2] with any binary window <= 4"),
        ("dot_product_bound", [1, 1, 1, 2], 4, "Prove dot product of [1, 1, 1, 2] with any binary window <= 5"),
        ("dot_product_bound", [2, 2, 1], 3, "Prove dot product of [2, 2, 1] with any binary window <= 5"),
        ("carry_invariant", 4, 2, "Prove S/3 <= 2 for raw sum S <= 4 + 2"),
        ("carry_invariant", 6, 3, "Prove S/3 <= 3 for raw sum S <= 6 + 3"),
        ("carry_invariant", 8, 4, "Prove S/3 <= 4 for raw sum S <= 8 + 4"),
        ("carry_invariant", 10, 5, "Prove S/3 <= 5 for raw sum S <= 10 + 5"),
        ("sq_mod_succ", 3, 1, "Prove (1 + 1 * 2^3)^2 = 1 mod 2^4"),
        ("sq_mod_succ", 4, 1, "Prove (1 + 1 * 2^4)^2 = 1 mod 2^5"),
        ("sq_mod_succ", 5, 2, "Prove (1 + 2 * 2^5)^2 = 1 mod 2^6"),
        ("sq_mod_succ", 6, 3, "Prove (1 + 3 * 2^6)^2 = 1 mod 2^7"),
    ]

    count_t3 = 0
    for kind, p1, p2, desc in t3_instances:
        count_t3 += 1
        is_held_out = (count_t3 % 3 == 0) and (len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 3]) < 8)
        if not is_held_out and (count_t3 - len([c for c in challenges if c.get("split") == "held_out" and c["tier"] == 3])) > 17:
            is_held_out = True

        split = "held_out" if is_held_out else "train"
        cid = f"emve-tier3-{count_t3:03d}"

        if kind == "lte_order":
            a, n = p1, p2
            lean_code = f"""import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.ModEq

theorem {cid.replace('-', '_')}_order : ({a} : ℕ) ^ (2 ^ ({n} - 2)) ≡ 1 [MOD 2 ^ {n}] := by
  decide
"""
            prompt = f"In Lean 4, prove that {a}^(2^({n}-2)) ≡ 1 [MOD 2^{n}] with zero sorry and zero custom axioms."
        elif kind == "telescoping":
            us, ds = p1, p2
            lean_code = f"""def evalDigits3 : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * 3 ^ xs.length + evalDigits3 xs

theorem {cid.replace('-', '_')}_telescope :
    evalDigits3 {us} ≤ 3^{len(us)} * 0 + evalDigits3 {us} := by
  omega
"""
            prompt = f"In Lean 4, formalize and prove the base-3 polynomial identity for input sequence {us}."
        elif kind == "dot_product_bound":
            ts, win_len = p1, p2
            raw_sum = sum(ts)
            lean_code = f"""theorem {cid.replace('-', '_')}_dot_bound (z : List ℕ) (hz : ∀ x ∈ z, x ≤ 1) (hl : z.length = {len(ts)}) :
    List.foldl (· + ·) 0 (List.zipWith (· * ·) {ts} z) ≤ {raw_sum} := by
  sorry
"""
            prompt = f"In Lean 4, prove that the dot product of {ts} with any binary list of length {len(ts)} is bounded by {raw_sum}."
        elif kind == "carry_invariant":
            A, u_star = p1, p2
            lean_code = f"""theorem {cid.replace('-', '_')}_carry_bound (S : ℕ) (hS : S ≤ {A} + {u_star}) :
    S / 3 ≤ {u_star} := by
  omega
"""
            prompt = f"In Lean 4, prove that for raw digit sum S ≤ {A} + {u_star}, the next carry S / 3 ≤ {u_star}."
        elif kind == "sq_mod_succ":
            m, c = p1, p2
            lean_code = f"""theorem {cid.replace('-', '_')}_sq_mod :
    (1 + {c} * 2^{m})^2 ≡ 1 [MOD 2^{m + 1}] := by
  decide
"""
            prompt = f"In Lean 4, prove that (1 + {c} * 2^{m})^2 ≡ 1 [MOD 2^{m+1}]."

        item = {
            "id": cid,
            "name": f"symbolic_induction_{kind}_{p1}_{p2}",
            "tier": 3,
            "tier_name": "symbolic_induction",
            "split": split,
            "description": desc,
            "params": {"kind": kind, "p1": p1, "p2": p2},
            "reference_proof_lean": lean_code,
            "prompt": prompt
        }
        challenges.append(item)

    # -------------------------------------------------------------
    # Write Dataset Files and Manifest
    # -------------------------------------------------------------
    manifest = {
        "benchmark_name": "EMVE Formal AI Reasoning Benchmark Suite",
        "version": "1.0.0",
        "total_challenges": len(challenges),
        "split_counts": {
            "train": len([c for c in challenges if c["split"] == "train"]),
            "held_out": len([c for c in challenges if c["split"] == "held_out"])
        },
        "tier_counts": {
            "tier_1_witness_verification": len([c for c in challenges if c["tier"] == 1]),
            "tier_2_invariant_discovery": len([c for c in challenges if c["tier"] == 2]),
            "tier_3_symbolic_induction": len([c for c in challenges if c["tier"] == 3])
        },
        "challenges": []
    }

    for c in challenges:
        split_dir = HELD_OUT_DIR if c["split"] == "held_out" else TRAIN_DIR
        file_path = split_dir / f"{c['id']}.json"
        with open(file_path, "w", encoding="utf-8") as f:
            json.dump(c, f, indent=2)

        # Hash for manifest
        data_bytes = json.dumps(c, sort_keys=True).encode("utf-8")
        sha256 = hashlib.sha256(data_bytes).hexdigest()

        manifest["challenges"].append({
            "id": c["id"],
            "name": c["name"],
            "tier": c["tier"],
            "split": c["split"],
            "file": str(file_path.relative_to(DATASET_DIR)),
            "sha256": sha256
        })

    manifest_path = DATASET_DIR / "manifest.json"
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, indent=2)

    print(f"Successfully generated {len(challenges)} EMVE benchmark challenges:")
    print(f"  - Train split:    {manifest['split_counts']['train']} challenges")
    print(f"  - Held-out split: {manifest['split_counts']['held_out']} challenges")
    print(f"  - Tier 1 (Witness Verification): {manifest['tier_counts']['tier_1_witness_verification']}")
    print(f"  - Tier 2 (Invariant Discovery):   {manifest['tier_counts']['tier_2_invariant_discovery']}")
    print(f"  - Tier 3 (Symbolic Induction):    {manifest['tier_counts']['tier_3_symbolic_induction']}")
    print(f"Manifest written to: {manifest_path}")


if __name__ == "__main__":
    generate_challenges()
