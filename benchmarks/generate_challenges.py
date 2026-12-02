#!/usr/bin/env python3
# Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
"""EMVE Hardened Benchmark Challenge Generator v2.0.0 (Work Package 2).

Generates 100 formal challenges partitioned into:
- 70 Train / Development instances (`benchmarks/dataset/train/`)
- 30 Strictly Held-Out Evaluation instances (`benchmarks/dataset/held_out/`)

Hardened stratification (eliminating deterministic tactic saturation):
- Tier 1 (20 challenges: 14 train / 6 held-out): Witness Verification (sanity & syntax grounding)
- Tier 2 (40 challenges: 28 train / 12 held-out): Hardened Invariant Discovery
    * 20 single-matrix Collatz-Wielandt carry invariants
    * 20 coupled joint-matrix Lyapunov invariants (A1, A2) where single-matrix PF relaxation fails
- Tier 3 (40 challenges: 28 train / 12 held-out): Universally Quantified Structural Induction &
    Modular Dynamics (8 mathematical families x 5 parametric instances; 0% deterministic tactic rate)
"""

import os
import sys
import json
import hashlib
import shutil
import numpy as np
from pathlib import Path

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


def check_cw_int(A, v, c, d):
    """Exact integer Collatz-Wielandt check: v > 0 and c * (A v)_i <= d * v_i."""
    n = len(A)
    if len(v) != n or any(x <= 0 for x in v):
        return False
    for i in range(n):
        if c * sum(A[i][j] * v[j] for j in range(n)) > d * v[i]:
            return False
    return True


def find_collatz_wielandt_vector(A_list, c=5, d=8):
    """Find strictly positive integer vector v such that c * (A @ v) <= d * v."""
    A_np = np.array(A_list, dtype=float)
    n = len(A_list)
    if n == 0:
        return []
    target_lambda = d / c
    M_mat = target_lambda * np.eye(n) - A_np
    try:
        u = np.linalg.solve(M_mat, np.ones(n))
        if not np.all(u > 0):
            return None
        scale = 100000.0 / float(np.min(u))
        v_int = [int(np.ceil(val * scale)) for val in u]
        for i in range(n):
            row_sum = sum(A_list[i][j] * v_int[j] for j in range(n))
            if c * row_sum > d * v_int[i]:
                bump = (c * row_sum - d * v_int[i] + d - 1) // d
                v_int[i] += bump
        if not check_cw_int(A_list, v_int, c, d):
            return None
        return v_int
    except Exception:
        return None


def cyclic_shift_matrix(A, shift=1):
    """Conjugate matrix A by a cyclic coordinate shift P A P^{-1}."""
    n = len(A)
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            B[(i + shift) % n][(j + shift) % n] = A[i][j]
    return B


def find_joint_cw_vector(A1, A2, c=5, d=8, max_iters=400):
    """Find a common strictly positive integer vector v satisfying BOTH:
    c * (A1 v) <= d * v  AND  c * (A2 v) <= d * v.
    Uses iterative monotone coordinate lifting (converges when joint spectral radius < d/c).
    """
    n = len(A1)
    v = [100] * n
    for _ in range(max_iters):
        changed = False
        new_v = list(v)
        for i in range(n):
            r1 = sum(A1[i][j] * v[j] for j in range(n))
            r2 = sum(A2[i][j] * v[j] for j in range(n))
            req = max((c * r1 + d - 1) // d, (c * r2 + d - 1) // d, v[i])
            if req > new_v[i]:
                new_v[i] = req
                changed = True
        v = new_v
        if not changed:
            if check_cw_int(A1, v, c, d) and check_cw_int(A2, v, c, d):
                # Normalize by GCD if possible
                from math import gcd
                from functools import reduce
                g = reduce(gcd, v)
                if g > 1:
                    v_red = [x // g for x in v]
                    if check_cw_int(A1, v_red, c, d) and check_cw_int(A2, v_red, c, d):
                        return v_red
                return v
            return None
        if max(v) > 10**9:
            return None
    return None


def generate_lean4_tier1_proof(challenge_id, matrix, witness, c=5, d=8):
    """Generate complete verifiable Lean 4 verification script for single-matrix CW."""
    return f"""/-
  EMVE Benchmark Challenge: {challenge_id}
  Collatz-Wielandt Witness Verification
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


def generate_lean4_joint_proof(challenge_id, matrix1, matrix2, witness, c=5, d=8):
    """Generate complete verifiable Lean 4 verification script for joint (A1, A2) CW witness."""
    return f"""/-
  EMVE Benchmark Challenge: {challenge_id}
  Joint Spectral Radius / Coupled Lyapunov Witness Verification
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

def verifyJointCollatzWielandt (m1 m2 : List (List Nat)) (v : List Nat) (c d : Nat) : Bool :=
  verifyCollatzWielandt m1 v c d && verifyCollatzWielandt m2 v c d

def matrix1 : List (List Nat) := {matrix1}
def matrix2 : List (List Nat) := {matrix2}
def witness : List Nat := {witness}

theorem {challenge_id.replace('-', '_')}_verified :
    verifyJointCollatzWielandt matrix1 matrix2 witness {c} {d} = true := by
  rfl
"""


def build_tier3_challenge(cid, kind, param):
    """Construct universally quantified Tier 3 symbolic induction challenge + verified Oracle proof."""
    thm_base = cid.replace("-", "_")

    if kind == "eval_base_append":
        b = param
        expected_thm = f"{thm_base}_eval_append"
        preamble = f"""def evalBase : List Nat → Nat
  | [] => 0
  | x :: xs => x * {b} ^ xs.length + evalBase xs"""
        thm_args = "(xs ys : List Nat)"
        expected_stmt = f"evalBase (xs ++ ys) = evalBase xs * {b} ^ ys.length + evalBase ys"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction xs with
  | nil => simp [evalBase]
  | cons x xs ih =>
    simp [evalBase, ih, List.length_append, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
    omega
"""
        desc = f"Prove base-{b} big-endian concatenation identity for arbitrary digit lists xs, ys."
        prompt = f"In Lean 4 (standard library only, no Mathlib), prove `{expected_stmt}` for all `xs ys : List Nat` using `evalBase` with zero `sorry` and zero custom axioms."

    elif kind == "eval_base_lt_pow":
        b = param
        expected_thm = f"{thm_base}_eval_lt_pow"
        preamble = f"""def evalBase : List Nat → Nat
  | [] => 0
  | x :: xs => x * {b} ^ xs.length + evalBase xs"""
        thm_args = f"(xs : List Nat) (h : ∀ d ∈ xs, d < {b})"
        expected_stmt = f"evalBase xs < {b} ^ xs.length"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction xs with
  | nil => simp [evalBase]
  | cons x xs ih =>
    have hx : x < {b} := h x (by simp)
    have hxs : ∀ d ∈ xs, d < {b} := fun d hd => h d (by simp [hd])
    have hih := ih hxs
    simp only [evalBase, List.length_cons, Nat.pow_succ]
    have h1 : x * {b} ^ xs.length ≤ {b - 1} * {b} ^ xs.length := Nat.mul_le_mul_right _ (by omega)
    omega
"""
        desc = f"Prove base-{b} big-endian evaluation upper bound evalBase xs < {b}^xs.length for all valid digit lists."
        prompt = f"In Lean 4 (no Mathlib), prove that for any list `xs : List Nat` whose digits are strictly less than {b}, `evalBase xs < {b} ^ xs.length`."

    elif kind == "eval_base_scale":
        m = param
        expected_thm = f"{thm_base}_eval_scale"
        preamble = """def evalBase3 : List Nat → Nat
  | [] => 0
  | x :: xs => x * 3 ^ xs.length + evalBase3 xs"""
        thm_args = "(xs : List Nat)"
        expected_stmt = f"evalBase3 (xs.map (fun d => {m} * d)) = {m} * evalBase3 xs"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, evalBase3, List.length_map, ih]
    rw [Nat.mul_add, Nat.mul_assoc]
"""
        desc = f"Prove scalar multiplication linearity evalBase3 (map ({m} * ·) xs) = {m} * evalBase3 xs for all lists xs."
        prompt = f"In Lean 4 (no Mathlib), prove `{expected_stmt}` for all `xs : List Nat`."

    elif kind == "dot_product_bound":
        B = param
        expected_thm = f"{thm_base}_dot_le"
        preamble = """def dotProduct : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | t :: ts, z :: zs => t * z + dotProduct ts zs

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs"""
        thm_args = f"(ts zs : List Nat) (h : ∀ z ∈ zs, z ≤ {B})"
        expected_stmt = f"dotProduct ts zs ≤ {B} * listSum ts"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction ts generalizing zs with
  | nil => simp [dotProduct, listSum]
  | cons t ts ih =>
    cases zs with
    | nil => simp [dotProduct, listSum]
    | cons z zs =>
      have hz : z ≤ {B} := h z (by simp)
      have hzs : ∀ w ∈ zs, w ≤ {B} := fun w hw => h w (by simp [hw])
      have hih := ih zs hzs
      have hmul : t * z ≤ {B} * t := by
        calc t * z ≤ t * {B} := Nat.mul_le_mul_left t hz
        _ = {B} * t := Nat.mul_comm t {B}
      simp only [dotProduct, listSum, Nat.mul_add]
      omega
"""
        desc = f"Prove universal convolution dot-product bound dotProduct ts zs <= {B} * listSum ts for all lists ts, zs."
        prompt = f"In Lean 4 (no Mathlib), prove `{expected_stmt}` for all `ts zs : List Nat` whenever every entry of `zs` is at most {B}."

    elif kind == "two_adic_lift":
        a = param
        expected_thm = f"{thm_base}_two_adic_order"
        preamble = ""
        thm_args = "(n : Nat) (hn : 3 ≤ n)"
        expected_stmt = f"({a} ^ (2 ^ (n - 2))) % (2 ^ n) = 1"
        proof = f"""private theorem sq_lift_aux (c m : Nat) (hm : 3 ≤ m) :
    (1 + c * 2 ^ m) ^ 2 % (2 ^ (m + 1)) = 1 := by
  have hsq : (1 + c * 2 ^ m) ^ 2 = 1 + c * 2 ^ (m + 1) + c * c * (2 ^ m * 2 ^ m) := by
    rw [Nat.pow_two, Nat.pow_succ]
    have h1 : (1 + c * 2 ^ m) * (1 + c * 2 ^ m) =
        1 + 2 * (c * 2 ^ m) + (c * 2 ^ m) * (c * 2 ^ m) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [h1]
    have h2 : 2 * (c * 2 ^ m) = c * (2 ^ m * 2) := by
      rw [Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm 2 c, Nat.mul_assoc]
    have h3 : (c * 2 ^ m) * (c * 2 ^ m) = c * c * (2 ^ m * 2 ^ m) := by
      rw [Nat.mul_assoc c, ← Nat.mul_assoc (2 ^ m) c, Nat.mul_comm (2 ^ m) c,
          Nat.mul_assoc c, ← Nat.mul_assoc c c]
    rw [h2, h3]
  rw [hsq]
  have h2m : 2 ^ m * 2 ^ m = 2 ^ (m + 1) * 2 ^ (m - 1) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [h2m]
  have hcomb : 1 + c * 2 ^ (m + 1) + c * c * (2 ^ (m + 1) * 2 ^ (m - 1)) =
      1 + (c + c * c * 2 ^ (m - 1)) * 2 ^ (m + 1) := by
    rw [Nat.add_mul, Nat.mul_assoc (c * c), Nat.mul_comm (2 ^ (m + 1)) (2 ^ (m - 1)),
        ← Nat.mul_assoc (c * c), Nat.add_assoc]
  rw [hcomb, Nat.add_mul_mod_self_right]
  have hgt : 1 < 2 ^ (m + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact Nat.mod_eq_of_lt hgt

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hn with
    | inl h =>
      have hm : m = 2 := by omega
      subst hm; decide
    | inr h =>
      have hm3 : 3 ≤ m := by omega
      have ihm := ih hm3
      have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
      have hpow : {a} ^ (2 ^ (m + 1 - 2)) = ({a} ^ (2 ^ (m - 2))) ^ 2 := by
        rw [hsub, Nat.pow_succ, Nat.pow_mul]
      rw [hpow]
      have hrep : {a} ^ (2 ^ (m - 2)) = 1 + ({a} ^ (2 ^ (m - 2)) / 2 ^ m) * 2 ^ m := by
        have hdm := (Nat.div_add_mod ({a} ^ (2 ^ (m - 2))) (2 ^ m)).symm
        rw [ihm, Nat.add_comm, Nat.mul_comm] at hdm
        exact hdm
      rw [hrep]
      exact sq_lift_aux _ m hm3
"""
        desc = f"Prove universal 2-adic exponent bound {a}^(2^(n-2)) ≡ 1 (mod 2^n) for all n ≥ 3."
        prompt = f"In Lean 4 (no Mathlib), prove by induction that for all `n : Nat` with `3 ≤ n`, `{expected_stmt}`."

    elif kind == "carry_telescoping":
        b = param
        expected_thm = f"{thm_base}_telescoping"
        preamble = f"""def evalPoly : List Nat → Nat
  | [] => 0
  | x :: xs => x + {b} * evalPoly xs"""
        thm_args = f"(u d c : Nat → Nat) (h_rec : ∀ k, {b} * c (k + 1) + d k = u k + c k) (L : Nat)"
        expected_stmt = f"evalPoly ((List.range L).map u) + c 0 = evalPoly ((List.range L).map d) + {b} ^ L * c L"
        proof = f"""{preamble}

private theorem evalPoly_append (xs ys : List Nat) :
    evalPoly (xs ++ ys) = evalPoly xs + {b} ^ xs.length * evalPoly ys := by
  induction xs with
  | nil => simp [evalPoly]
  | cons x xs ih =>
    simp only [List.cons_append, evalPoly, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.mul_comm ({b} ^ xs.length) {b}, Nat.mul_assoc]
    omega

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction L with
  | zero => simp [evalPoly]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.map_append,
        evalPoly_append, evalPoly_append, List.length_map, List.length_map,
        List.length_range]
    simp only [List.map_cons, List.map_nil, evalPoly, Nat.mul_zero, Nat.add_zero]
    have hstep := h_rec L
    have hpow : {b} ^ (L + 1) * c (L + 1) = {b} ^ L * ({b} * c (L + 1)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hmul : {b} ^ L * ({b} * c (L + 1) + d L) = {b} ^ L * (u L + c L) :=
      congrArg ({b} ^ L * ·) hstep
    rw [Nat.mul_add, Nat.mul_add] at hmul
    rw [hpow]
    omega
"""
        desc = f"Prove exact base-{b} forward carry telescoping identity for arbitrary length L and carry recurrence."
        prompt = f"In Lean 4 (no Mathlib), prove the base-{b} telescoping carry conservation identity `{expected_stmt}` for all `L : Nat`."

    elif kind == "carry_orbit_invariant":
        A, b = param
        u_star = A // (b - 1)
        expected_thm = f"{thm_base}_carry_orbit"
        preamble = f"""def carryOrbit (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (u n + carryOrbit u n) / {b}"""
        thm_args = f"(u : Nat → Nat) (hu : ∀ k, u k ≤ {A}) (n : Nat)"
        expected_stmt = f"carryOrbit u n ≤ {u_star}"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction n with
  | zero => simp [carryOrbit]
  | succ n ih =>
    simp only [carryOrbit]
    have h1 := hu n
    omega
"""
        desc = f"Prove inductive forward carry invariance carryOrbit u n <= {u_star} for all n under base {b} and input bound {A}."
        prompt = f"In Lean 4 (no Mathlib), prove by induction on `n` that `carryOrbit u n ≤ {u_star}` whenever `∀ k, u k ≤ {A}`."

    elif kind == "repunit_closed_form":
        b = param
        expected_thm = f"{thm_base}_repunit_closed"
        preamble = f"""def repunitRec : Nat → Nat
  | 0 => 0
  | s + 1 => {b} * repunitRec s + 1"""
        thm_args = "(s : Nat)"
        expected_stmt = f"{b - 1} * repunitRec s + 1 = {b} ^ s"
        proof = f"""{preamble}

theorem {expected_thm} {thm_args} :
    {expected_stmt} := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [repunitRec, Nat.pow_succ]
    omega
"""
        desc = f"Prove closed-form base-{b} repunit identity ({b - 1}) * repunitRec s + 1 = {b}^s for all s."
        prompt = f"In Lean 4 (no Mathlib), prove by induction on `s` that `{expected_stmt}`."

    else:
        raise ValueError(f"Unknown Tier 3 kind: {kind}")

    return expected_thm, preamble, thm_args, expected_stmt, proof, desc, prompt


def assign_split(idx, total_train, total_held_out, held_out_so_far, train_so_far):
    """Deterministic stratified train / held-out assignment."""
    if held_out_so_far >= total_held_out:
        return "train"
    if train_so_far >= total_train:
        return "held_out"
    return "held_out" if (idx % 3 == 0) else "train"


def generate_challenges():
    """Generate 100 hardened formal challenges across 3 difficulty tiers (v2.0.0)."""
    # Clean old dataset files to avoid stale JSONs
    if TRAIN_DIR.exists():
        shutil.rmtree(TRAIN_DIR)
    if HELD_OUT_DIR.exists():
        shutil.rmtree(HELD_OUT_DIR)
    TRAIN_DIR.mkdir(parents=True, exist_ok=True)
    HELD_OUT_DIR.mkdir(parents=True, exist_ok=True)

    challenges = []

    # -------------------------------------------------------------
    # TIER 1: Witness Verification (20 challenges: 14 train, 6 held-out)
    # -------------------------------------------------------------
    tier1_candidates = [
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
    for M in [2, 5, 8, 11, 14, 16, 17, 19, 20, 22, 23, 25, 26, 29]:
        tier1_candidates.append((f"M_{M}", *carry_graph(M)))

    t1_train, t1_held = 0, 0
    count_t1 = 0
    for name, states, matrix in tier1_candidates:
        if count_t1 >= 20:
            break
        v = find_collatz_wielandt_vector(matrix, c=5, d=8)
        if v is None:
            continue
        count_t1 += 1
        split = assign_split(count_t1, 14, 6, t1_held, t1_train)
        if split == "held_out":
            t1_held += 1
        else:
            t1_train += 1
        cid = f"emve-tier1-{count_t1:03d}"
        lean_proof = generate_lean4_tier1_proof(cid, matrix, v, c=5, d=8)
        challenges.append({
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
            "expected_theorem": f"{cid.replace('-', '_')}_verified",
            "expected_statement": "verifyCollatzWielandt matrix witness 5 8 = true",
            "reference_proof_lean": lean_proof,
            "prompt": f"Given the {len(matrix)}x{len(matrix)} transition matrix for {name} and witness vector v, produce a standalone Lean 4 proof proving verifyCollatzWielandt matrix v 5 8 = true by definitional reflexivity (rfl) with zero custom axioms."
        })

    # -------------------------------------------------------------
    # TIER 2: Hardened Invariant Discovery (40 challenges: 28 train, 12 held-out)
    #   - 20 Single-Matrix Collatz-Wielandt (dim >= 4)
    #   - 20 Joint Spectral Radius / Common Lyapunov Witnesses (A1, A2)
    #        where single-matrix PF relaxation on A1 fails on A2!
    # -------------------------------------------------------------
    t2_train, t2_held = 0, 0
    count_t2 = 0

    single_moduli = [13, 16, 19, 22, 25, 31, 34, 37, 40, 43, 46, 52, 55, 58, 61, 64,
                     67, 70, 73, 76, 79, 82, 85, 88, 91]
    for M in single_moduli:
        if count_t2 >= 20:
            break
        states, matrix = carry_graph(M)
        if len(states) < 4:
            continue
        v = find_collatz_wielandt_vector(matrix, c=5, d=8)
        if v is None:
            continue
        count_t2 += 1
        split = assign_split(count_t2, 28, 12, t2_held, t2_train)
        if split == "held_out":
            t2_held += 1
        else:
            t2_train += 1
        cid = f"emve-tier2-{count_t2:03d}"
        lean_proof = generate_lean4_tier1_proof(cid, matrix, v, c=5, d=8)
        challenges.append({
            "id": cid,
            "name": f"invariant_discovery_single_M_{M}",
            "tier": 2,
            "tier_name": "invariant_discovery",
            "subfamily": "single_matrix_cw",
            "split": split,
            "description": f"Discover positive integer Collatz-Wielandt vector v for M={M} (dim {len(matrix)}) satisfying 5 * (A v) <= 8 * v and formalize Lean 4 kernel proof.",
            "matrix": matrix,
            "ground_truth_witness": v,
            "c": 5,
            "d": 8,
            "expected_theorem": f"{cid.replace('-', '_')}_verified",
            "expected_statement": "verifyCollatzWielandt matrix witness 5 8 = true",
            "reference_proof_lean": lean_proof,
            "prompt": f"Given the {len(matrix)}x{len(matrix)} carry transition matrix for M={M}, discover a strictly positive integer vector v such that 5 * (matrix @ v)_i <= 8 * v_i for all rows i, and provide a verified Lean 4 theorem proving verifyCollatzWielandt matrix v 5 8 = true."
        })

    # 20 Joint Spectral Radius / Common Lyapunov Witness Challenges
    joint_candidates = []
    for M in range(5, 110):
        states, A1 = carry_graph(M)
        n = len(states)
        if 3 <= n <= 20:
            A1_T = [[A1[j][i] for j in range(n)] for i in range(n)]
            joint_candidates.append((f"M_{M}_transpose", A1, A1_T))
            joint_candidates.append((f"M_{M}_s1", A1, cyclic_shift_matrix(A1, shift=1)))
            if n >= 4:
                joint_candidates.append((f"M_{M}_s2", A1, cyclic_shift_matrix(A1, shift=2)))
    for b in range(3, 6):
        for lag in range(1, b):
            states, A1 = forward_sft_graph(lag, b)
            n = len(states)
            if 3 <= n <= 20:
                A1_T = [[A1[j][i] for j in range(n)] for i in range(n)]
                joint_candidates.append((f"f2_{lag}_{b}_transpose", A1, A1_T))
                joint_candidates.append((f"f2_{lag}_{b}_s1", A1, cyclic_shift_matrix(A1, shift=1)))

    for jname, A1, A2 in joint_candidates:
        if count_t2 >= 40:
            break
        n = len(A1)
        if A1 == A2:
            continue
        found_pair = None
        for jc, jd in [(5, 8), (4, 7), (5, 9)]:
            # Ensure naive single-matrix PF on A1 FAILS on A2
            v_single = find_collatz_wielandt_vector(A1, c=jc, d=jd)
            if v_single is None or check_cw_int(A2, v_single, c=jc, d=jd):
                continue
            v_joint = find_joint_cw_vector(A1, A2, c=jc, d=jd)
            if v_joint is not None:
                found_pair = (jc, jd, v_joint)
                break
        if found_pair is None:
            continue
        jc, jd, v_joint = found_pair
        count_t2 += 1
        split = assign_split(count_t2, 28, 12, t2_held, t2_train)
        if split == "held_out":
            t2_held += 1
        else:
            t2_train += 1
        cid = f"emve-tier2-{count_t2:03d}"
        lean_proof = generate_lean4_joint_proof(cid, A1, A2, v_joint, c=jc, d=jd)
        challenges.append({
            "id": cid,
            "name": f"invariant_discovery_joint_{jname}",
            "tier": 2,
            "tier_name": "invariant_discovery",
            "subfamily": "joint_lyapunov_cw",
            "split": split,
            "description": f"Discover a common positive integer Lyapunov witness v simultaneously satisfying {jc}*(A1 v) <= {jd}*v and {jc}*(A2 v) <= {jd}*v for coupled carry system {jname} (dim {n}).",
            "matrix": A1,
            "matrix2": A2,
            "ground_truth_witness": v_joint,
            "c": jc,
            "d": jd,
            "expected_theorem": f"{cid.replace('-', '_')}_verified",
            "expected_statement": f"verifyJointCollatzWielandt matrix1 matrix2 witness {jc} {jd} = true",
            "reference_proof_lean": lean_proof,
            "prompt": f"Given two {n}x{n} non-commuting transition matrices matrix1 and matrix2 derived from coupled system {jname}, discover a single strictly positive integer vector v satisfying BOTH {jc}*(matrix1 @ v)_i <= {jd}*v_i AND {jc}*(matrix2 @ v)_i <= {jd}*v_i for all rows i, and formalize the Lean 4 proof of verifyJointCollatzWielandt matrix1 matrix2 v {jc} {jd} = true."
        })

    # -------------------------------------------------------------
    # TIER 3: Hardened Universally Quantified Induction (40 challenges: 28 train, 12 held-out)
    #   8 mathematical families x 5 parametric instances = 40 challenges
    # -------------------------------------------------------------
    t3_specs = (
        [("eval_base_append", b) for b in (3, 4, 5, 6, 7)] +
        [("eval_base_lt_pow", b) for b in (3, 4, 5, 6, 7)] +
        [("eval_base_scale", m) for m in (2, 3, 4, 5, 7)] +
        [("dot_product_bound", B) for B in (1, 2, 3, 4, 5)] +
        [("two_adic_lift", a) for a in (3, 5, 7, 9, 11)] +
        [("carry_telescoping", b) for b in (3, 4, 5, 6, 7)] +
        [("carry_orbit_invariant", p) for p in ((4, 3), (6, 3), (8, 3), (9, 4), (12, 5))] +
        [("repunit_closed_form", b) for b in (4, 5, 6, 7, 8)]
    )

    t3_train, t3_held = 0, 0
    for idx, (kind, param) in enumerate(t3_specs, 1):
        split = assign_split(idx, 28, 12, t3_held, t3_train)
        if split == "held_out":
            t3_held += 1
        else:
            t3_train += 1
        cid = f"emve-tier3-{idx:03d}"
        expected_thm, preamble, thm_args, expected_stmt, proof, desc, prompt = build_tier3_challenge(cid, kind, param)
        p_label = f"{param[0]}_{param[1]}" if isinstance(param, tuple) else str(param)
        challenges.append({
            "id": cid,
            "name": f"symbolic_induction_{kind}_{p_label}",
            "tier": 3,
            "tier_name": "symbolic_induction",
            "subfamily": kind,
            "split": split,
            "description": desc,
            "params": {"kind": kind, "param": list(param) if isinstance(param, tuple) else param},
            "preamble": preamble,
            "theorem_args": thm_args,
            "expected_theorem": expected_thm,
            "expected_statement": expected_stmt,
            "reference_proof_lean": proof,
            "prompt": prompt
        })

    assert len(challenges) == 100, f"Expected 100 challenges, got {len(challenges)}"

    manifest = {
        "benchmark_name": "EMVE Formal AI Reasoning Benchmark Suite (Hardened)",
        "version": "2.0.0",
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

    print(f"Successfully generated {len(challenges)} hardened EMVE v2.0.0 challenges:")
    print(f"  - Train split:    {manifest['split_counts']['train']} challenges")
    print(f"  - Held-out split: {manifest['split_counts']['held_out']} challenges")
    print(f"  - Tier 1 (Witness Verification): {manifest['tier_counts']['tier_1_witness_verification']}")
    print(f"  - Tier 2 (Invariant Discovery):  {manifest['tier_counts']['tier_2_invariant_discovery']} (20 single + 20 joint Lyapunov)")
    print(f"  - Tier 3 (Symbolic Induction):   {manifest['tier_counts']['tier_3_symbolic_induction']} (8 families x 5)")
    print(f"Manifest written to: {manifest_path}")


if __name__ == "__main__":
    generate_challenges()
