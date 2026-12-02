/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import ErdosTernary.WP3_Automata.CarryAutomaton
import ErdosTernary.WP3_Automata.CylinderCover

/-!
# Work Package 3: Spectral Growth, Representation, Trajectory Lifting, and Certificate Bridges

This module formalizes four core algebraic/combinatorial bridges of Work Package 3 on Lean 4.36.0
and instantiates them concretely for the Golden-Mean multiplier `M = 5` (`digits = [2, 1]`):

1. **Bridge 3A (Collatz-Wielandt Matrix-Power Growth Bound):**
   Given a positive Collatz-Wielandt witness `v : State → ℝ` (or integer certificate `v : State → ℕ`)
   satisfying `(A v)_s ≤ mu * v_s` on `V`, proves `totalStreamWalkCount(L) ≤ C * mu^L` for all `L`.
2. **Bridge 1 (Convolution Prefix Identity & Representation Equality):**
   Proves the exact natural-number lookahead convolution identity and uniform right-edge bound,
   eliminating the external `h_conv` / `h_finite_step` hypothesis from `CylinderCover.lean`
   (still taking the bounded fractional carry recurrence and real coding correspondences).
3. **Bridge 2 (Non-Dead-End Subgraph Pruning & Finite-to-Infinite Trajectory Lifting):**
   Proves that any finite valid walk terminating in a non-dead-end viable subgraph `S` lifts to
   an infinite valid trajectory preserving its prefix inputs and targets.
4. **Bridge 4 (End-to-End Conditional Certificate Theorem):**
   Composes Bridges 3A and coding monotonicity into `hausdorffDimensionBoundSpec_of_int_collatz_wielandt`,
   explicitly isolating the two remaining obligations: (i) an integer Collatz-Wielandt certificate
   `(v, c, d)` and (ii) the universal coding/trajectory hypothesis `h_traj`.
5. **Concrete Instantiation (`M = 5`, `digits = [2, 1]`):**
   Discharges obligation (i) and the continuation guarantee unconditionally by kernel reduction,
   yielding the concrete exponential walk-count bound
   `totalStreamWalkCount M5 L ≤ 5 * (5 / 3)^L` for all `L : ℕ`.
-/

namespace WP3.CarryAutomata

/-! ## Helper Lemmas for Real List Sums -/

private lemma listSum_eq_sum (l : List ℕ) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

private lemma real_listSum_cast (l : List ℕ) :
    (listSum l : ℝ) = (l.map (fun n : ℕ => (n : ℝ))).sum := by
  rw [listSum_eq_sum]
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    linarith

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_sum_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℝ) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum =
      (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction l2 with
    | nil => simp
    | cons b bs ih2 =>
      simp only [List.map_cons, List.sum_cons, zero_add]
      exact ih2
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private lemma list_sum_indicator_zero {α : Type*} [DecidableEq α] (s : α) (l : List α)
    (v : α → ℝ) (h_not : s ∉ l) :
    (l.map (fun s' => ((if s = s' then (1 : ℕ) else 0 : ℕ) : ℝ) * v s')).sum = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hne : s ≠ x := fun h => h_not (by simp [h])
    have hxs : s ∉ xs := fun h => h_not (by simp [h])
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.cast_zero, zero_mul, zero_add]
    exact ih hxs

private lemma list_sum_indicator_mem {α : Type*} [DecidableEq α] (s : α) (l : List α)
    (v : α → ℝ) (h_mem : s ∈ l) (h_nd : l.Nodup) :
    (l.map (fun s' => ((if s = s' then (1 : ℕ) else 0 : ℕ) : ℝ) * v s')).sum = v s := by
  induction l with
  | nil => cases h_mem
  | cons x xs ih =>
    rw [List.nodup_cons] at h_nd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h_mem with rfl | h_in
    · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Nat.cast_one, one_mul,
          list_sum_indicator_zero s xs v h_nd.1, add_zero]
    · have hne : s ≠ x := fun h => h_nd.1 (h ▸ h_in)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.cast_zero, zero_mul, zero_add]
      exact ih h_in h_nd.2

/-! ## Part 1 (Bridge 3A): Unconditional Collatz-Wielandt Spectral Growth Bound -/

/-- Matrix-power Collatz-Wielandt propagation:
If `v : State → ℝ` satisfies `(A v)_s ≤ mu * v_s` for all `s ∈ V` with `0 ≤ mu`,
then for every step count `L : ℕ` and every `s ∈ V`:
  `\sum_{s' ∈ V} (A^L)(s, s') * v(s') ≤ mu^L * v(s)`. -/
theorem matrixPow_mul_vec_le (V : List State) (h_nd : V.Nodup)
    (A : State → State → ℕ) (v : State → ℝ) (mu : ℝ) (h_mu : 0 ≤ mu)
    (h_cw : ∀ s ∈ V, (V.map (fun s' => (A s s' : ℝ) * v s')).sum ≤ mu * v s)
    (L : ℕ) :
    ∀ s ∈ V, (V.map (fun s' => (matrixPow V A L s s' : ℝ) * v s')).sum ≤ mu ^ L * v s := by
  induction L with
  | zero =>
    intro s hs
    simp only [matrixPow_zero, pow_zero, one_mul]
    exact le_of_eq (list_sum_indicator_mem s V v hs h_nd)
  | succ L ih =>
    intro s hs
    have h_expand :
        (V.map (fun s' => (matrixPow V A (L + 1) s s' : ℝ) * v s')).sum =
        (V.map (fun mid => (matrixPow V A L s mid : ℝ) *
          (V.map (fun s' => (A mid s' : ℝ) * v s')).sum)).sum := by
      have h_each : ∀ s' ∈ V,
          (matrixPow V A (L + 1) s s' : ℝ) * v s' =
          (V.map (fun mid => (matrixPow V A L s mid : ℝ) * ((A mid s' : ℝ) * v s'))).sum := by
        intro s' _
        rw [matrixPow_succ, real_listSum_cast, List.map_map, ← list_sum_map_mul_right]
        congr 1
        apply List.map_congr_left
        intro mid _
        simp only [Function.comp_apply, Nat.cast_mul]
        ring
      have h_congr :
          V.map (fun s' => (matrixPow V A (L + 1) s s' : ℝ) * v s') =
          V.map (fun s' => (V.map (fun mid => (matrixPow V A L s mid : ℝ) * ((A mid s' : ℝ) * v s'))).sum) :=
        List.map_congr_left h_each
      rw [h_congr, list_sum_swap]
      congr 1
      apply List.map_congr_left
      intro mid _
      rw [list_sum_map_mul_left]
    rw [h_expand]
    have h_step1 :
        (V.map (fun mid => (matrixPow V A L s mid : ℝ) *
          (V.map (fun s' => (A mid s' : ℝ) * v s')).sum)).sum ≤
        (V.map (fun mid => (matrixPow V A L s mid : ℝ) * (mu * v mid))).sum := by
      apply list_sum_map_le
      intro mid hmid
      exact mul_le_mul_of_nonneg_left (h_cw mid hmid) (Nat.cast_nonneg _)
    have h_step2 :
        (V.map (fun mid => (matrixPow V A L s mid : ℝ) * (mu * v mid))).sum =
        mu * (V.map (fun mid => (matrixPow V A L s mid : ℝ) * v mid)).sum := by
      rw [← list_sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro mid _
      ring
    calc (V.map (fun mid => (matrixPow V A L s mid : ℝ) *
            (V.map (fun s' => (A mid s' : ℝ) * v s')).sum)).sum
      _ ≤ mu * (V.map (fun mid => (matrixPow V A L s mid : ℝ) * v mid)).sum := by
            rw [← h_step2]; exact h_step1
      _ ≤ mu * (mu ^ L * v s) := mul_le_mul_of_nonneg_left (ih s hs) h_mu
      _ = mu ^ (L + 1) * v s := by rw [pow_succ]; ring

/-- Row-sum growth bound from a positive Collatz-Wielandt witness `v(s) ≥ v_min > 0`. -/
theorem matrixPow_row_sum_le (V : List State) (h_nd : V.Nodup)
    (A : State → State → ℕ) (v : State → ℝ) (v_min mu : ℝ)
    (hv_min : 0 < v_min) (hv_ge : ∀ s ∈ V, v_min ≤ v s) (h_mu : 0 ≤ mu)
    (h_cw : ∀ s ∈ V, (V.map (fun s' => (A s s' : ℝ) * v s')).sum ≤ mu * v s)
    (L : ℕ) (s : State) (hs : s ∈ V) :
    (listSum (V.map (fun s' => matrixPow V A L s s')) : ℝ) ≤ (v s / v_min) * mu ^ L := by
  have h1 : v_min * (listSum (V.map (fun s' => matrixPow V A L s s')) : ℝ) ≤
      (V.map (fun s' => (matrixPow V A L s s' : ℝ) * v s')).sum := by
    rw [real_listSum_cast, List.map_map, ← list_sum_map_mul_left]
    apply list_sum_map_le
    intro s' hs'
    simp only [Function.comp_apply]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hv_ge s' hs') (Nat.cast_nonneg _)
  have h2 := matrixPow_mul_vec_le V h_nd A v mu h_mu h_cw L s hs
  have h3 : v_min * (listSum (V.map (fun s' => matrixPow V A L s s')) : ℝ) ≤ mu ^ L * v s :=
    h1.trans h2
  rw [show (v s / v_min) * mu ^ L = (mu ^ L * v s) / v_min by ring]
  rw [le_div_iff₀ hv_min]
  linarith

/-- Unconditional Total Stream Walk Count Growth Bound (Bridge 3A):
Any strictly positive Collatz-Wielandt witness `v` on `V = allBoundedStates (carryBound M) M.width`
yields an explicit exponential upper bound `totalStreamWalkCount(L) ≤ C * mu^L` for all `L`. -/
theorem totalStreamWalkCount_le_of_collatz_wielandt (M : Multiplier)
    (v : State → ℝ) (v_min mu : ℝ)
    (hv_min : 0 < v_min)
    (hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, v_min ≤ v s)
    (h_mu : 0 ≤ mu)
    (h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (transferMatrix M.digits s s' : ℝ) * v s')).sum ≤ mu * v s)
    (L : ℕ) :
    (totalStreamWalkCount M.digits (carryBound M) M.width L : ℝ) ≤
      ((allBinaryBuffers (M.width - 1)).map (fun b => v ⟨0, b⟩ / v_min)).sum * mu ^ L := by
  unfold totalStreamWalkCount
  rw [real_listSum_cast, List.map_map, ← list_sum_map_mul_right]
  apply list_sum_map_le
  intro b hb
  simp only [Function.comp_apply]
  have h_mem : (⟨0, b⟩ : State) ∈ allBoundedStates (carryBound M) M.width :=
    mem_allBoundedStates_init (carryBound M) M.width b hb
  exact matrixPow_row_sum_le
    (allBoundedStates (carryBound M) M.width)
    (allBoundedStates_nodup (carryBound M) M.width)
    (transferMatrix M.digits) v v_min mu hv_min hv_ge h_mu h_cw L ⟨0, b⟩ h_mem

/-- Integer Collatz-Wielandt Certificate Bridge:
Directly converts an integer Collatz-Wielandt certificate `v : State → ℕ`
with `1 ≤ v s` and `c * (A v)_s ≤ d * v_s` into the real spectral growth bound with `mu = d / c`. -/
theorem totalStreamWalkCount_le_of_int_collatz_wielandt (M : Multiplier)
    (v : State → ℕ) (c d : ℕ) (hc : 0 < c)
    (hv_pos : ∀ s ∈ allBoundedStates (carryBound M) M.width, 1 ≤ v s)
    (h_cw_int : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      c * listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) ≤ d * v s)
    (L : ℕ) :
    (totalStreamWalkCount M.digits (carryBound M) M.width L : ℝ) ≤
      ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ : ℝ))).sum *
        ((d : ℝ) / (c : ℝ)) ^ L := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have h_mu : 0 ≤ (d : ℝ) / (c : ℝ) := by positivity
  have hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, (1 : ℝ) ≤ (v s : ℝ) := by
    intro s hs; exact_mod_cast hv_pos s hs
  have h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (transferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum ≤
        ((d : ℝ) / (c : ℝ)) * (v s : ℝ) := by
    intro s hs
    have hint : ((c : ℝ) * (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) : ℝ)) ≤ (d : ℝ) * (v s : ℝ) := by
      exact_mod_cast h_cw_int s hs
    have hsum : (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) : ℝ) =
        ((allBoundedStates (carryBound M) M.width).map
          (fun s' => (transferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum := by
      rw [real_listSum_cast, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s' _; simp
    rw [hsum] at hint
    rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
    linarith
  have h_res := totalStreamWalkCount_le_of_collatz_wielandt M
    (fun s => (v s : ℝ)) 1 ((d : ℝ) / (c : ℝ)) (by norm_num) hv_ge h_mu h_cw L
  simpa using h_res

/-- Unconditional Hausdorff Dimension Bound Specification from a Collatz-Wielandt Witness:
Plugs Bridge 3A directly into `hausdorffDimensionBoundSpec_of_growth_and_cover`. -/
theorem hausdorffDimensionBoundSpec_of_collatz_wielandt (M : Multiplier)
    (v : State → ℝ) (v_min mu : ℝ)
    (hv_min : 0 < v_min)
    (hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, v_min ≤ v s)
    (h_mu : 1 < mu)
    (h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (transferMatrix M.digits s s' : ℝ) * v s')).sum ≤ mu * v s)
    (h_cover : ∀ L, IsAdmissibleCylinderCover M L) :
    HausdorffDimensionBoundSpec M mu := by
  let C := ((allBinaryBuffers (M.width - 1)).map (fun b => v ⟨0, b⟩ / v_min)).sum
  have hC_pos : 0 < C := by
    have h_ne : allBinaryBuffers (M.width - 1) ≠ [] := by
      intro h_emp
      have hlen := allBinaryBuffers_length (M.width - 1)
      rw [h_emp, List.length_nil] at hlen
      have hpos : 0 < 2 ^ (M.width - 1) := by positivity
      omega
    obtain ⟨b0, bs, h_eq⟩ := List.exists_cons_of_ne_nil h_ne
    have hb0 : b0 ∈ allBinaryBuffers (M.width - 1) := by rw [h_eq]; simp
    have hmem0 : (⟨0, b0⟩ : State) ∈ allBoundedStates (carryBound M) M.width :=
      mem_allBoundedStates_init (carryBound M) M.width b0 hb0
    have hv0 : 0 < v ⟨0, b0⟩ / v_min := div_pos (lt_of_lt_of_le hv_min (hv_ge _ hmem0)) hv_min
    have h_nonneg : ∀ b ∈ bs, 0 ≤ v ⟨0, b⟩ / v_min := by
      intro b hb
      have hb' : b ∈ allBinaryBuffers (M.width - 1) := by rw [h_eq]; simp [hb]
      have hm := mem_allBoundedStates_init (carryBound M) M.width b hb'
      exact div_nonneg (le_of_lt (lt_of_lt_of_le hv_min (hv_ge _ hm))) (le_of_lt hv_min)
    have h_bs_nonneg : 0 ≤ (bs.map (fun b => v ⟨0, b⟩ / v_min)).sum := by
      have h0 : (bs.map (fun _ => (0 : ℝ))).sum = 0 := by
        induction bs with
        | nil => simp
        | cons _ _ _ => simp
      rw [← h0]
      exact list_sum_map_le bs (fun _ => 0) (fun b => v ⟨0, b⟩ / v_min) h_nonneg
    dsimp [C]
    rw [h_eq, List.map_cons, List.sum_cons]
    linarith
  exact hausdorffDimensionBoundSpec_of_growth_and_cover M mu C hC_pos h_mu h_cover
    (totalStreamWalkCount_le_of_collatz_wielandt M v v_min mu hv_min hv_ge (by linarith) h_cw)

/-! ## Part 2 (Bridge 1): Unconditional Convolution Prefix Identity & Real Representation -/

/-- Single-digit lookahead window sum at offset `L` of width `k`:
`shiftedWindowSum z k L = \sum_{i=0}^{k-1} z(L + i) * 3^(k - 1 - i)`. -/
def shiftedWindowSum (z : ℕ → ℕ) (k L : ℕ) : ℕ :=
  listSum ((List.range k).map (fun i => z (L + i) * 3 ^ (k - 1 - i)))

private lemma evalDigits3_append_singleton (xs : List ℕ) (a : ℕ) :
    evalDigits3 (xs ++ [a]) = 3 * evalDigits3 xs + a := by
  induction xs with
  | nil => simp [evalDigits3]
  | cons x xs ih =>
    simp only [List.cons_append, evalDigits3, List.length_append, List.length_singleton, ih,
      pow_succ]
    ring

private lemma evalDigits3_range_succ (f : ℕ → ℕ) (L : ℕ) :
    evalDigits3 ((List.range (L + 1)).map f) =
      3 * evalDigits3 ((List.range L).map f) + f L := by
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, evalDigits3_append_singleton]

private lemma listSum_map_add_nat {α : Type*} (l : List α) (f g : α → ℕ) :
    listSum (l.map (fun x => f x + g x)) = listSum (l.map f) + listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    omega

private lemma listSum_map_mul_left_nat {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    listSum (l.map (fun x => c * f x)) = c * listSum (l.map f) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.map_cons, listSum, ih]
    ring

private lemma listSum_append_nat (l1 l2 : List ℕ) :
    listSum (l1 ++ l2) = listSum l1 + listSum l2 := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih]
    omega

private lemma shiftedWindowSum_step (z : ℕ → ℕ) (k L : ℕ) :
    3 * shiftedWindowSum z k L + z (L + k) =
      z L * 3 ^ k + shiftedWindowSum z k (L + 1) := by
  cases k with
  | zero =>
    simp [shiftedWindowSum, listSum]
  | succ k =>
    unfold shiftedWindowSum
    have h_lhs :
        listSum ((List.range (k + 1)).map (fun i => z (L + i) * 3 ^ (k + 1 - 1 - i))) =
        z L * 3 ^ k +
        listSum ((List.range k).map (fun j => z (L + (j + 1)) * 3 ^ (k - 1 - j))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, listSum]
      simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      have : k - (j + 1) = k - 1 - j := by omega
      rw [this]
    have h_rhs :
        listSum ((List.range (k + 1)).map (fun i => z (L + 1 + i) * 3 ^ (k + 1 - 1 - i))) =
        3 * listSum ((List.range k).map (fun j => z (L + (j + 1)) * 3 ^ (k - 1 - j))) +
          z (L + (k + 1)) := by
      rw [List.range_succ, List.map_append, listSum_append_nat]
      simp only [List.map_cons, List.map_nil, listSum, Nat.add_zero, Nat.add_sub_cancel,
        Nat.sub_self, pow_zero, mul_one]
      have h_last : L + 1 + k = L + (k + 1) := by omega
      rw [h_last]
      congr 1
      rw [← listSum_map_mul_left_nat]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      have hidx : L + 1 + j = L + (j + 1) := by omega
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hidx, hexp, pow_succ]
      ring
    rw [h_lhs, h_rhs, pow_succ]
    ring

/-- Fundamental Shifted Evaluation Identity (for any digit shift `k` and prefix length `L`):
`3^k * evalDigits3 (z|_L) + shiftedWindowSum z k L = shiftedWindowSum z k 0 * 3^L + evalDigits3 (z(·+k)|_L)`. -/
theorem shifted_evalDigits3_identity (z : ℕ → ℕ) (k L : ℕ) :
    3 ^ k * evalDigits3 ((List.range L).map z) + shiftedWindowSum z k L =
      shiftedWindowSum z k 0 * 3 ^ L + evalDigits3 ((List.range L).map (fun n => z (n + k))) := by
  induction L with
  | zero =>
    simp [evalDigits3]
  | succ L ih =>
    rw [evalDigits3_range_succ, evalDigits3_range_succ]
    have hstep := shiftedWindowSum_step z k L
    have hmul :
        3 * (3 ^ k * evalDigits3 ((List.range L).map z) + shiftedWindowSum z k L) =
        3 * (shiftedWindowSum z k 0 * 3 ^ L +
          evalDigits3 ((List.range L).map (fun n => z (n + k)))) :=
      congrArg (3 * ·) ih
    rw [pow_succ]
    linarith

/-- Right-edge lookahead correction at offset `L`: `Q_M([z_L, ..., z_{L+W-2}])`. -/
def rightEdgeCorrection (M_digits : List ℕ) (z : ℕ → ℕ) (L : ℕ) : ℕ :=
  initialPrefixCorrection M_digits ((List.range (M_digits.length - 1)).map (fun i => z (L + i)))

private lemma initialPrefixCorrection_eq_sum_shifted (M_digits : List ℕ) (z : ℕ → ℕ) (L : ℕ) :
    rightEdgeCorrection M_digits z L =
      listSum ((List.range M_digits.length).map
        (fun k => M_digits.getD k 0 * shiftedWindowSum z k L)) := by
  unfold rightEdgeCorrection initialPrefixCorrection shiftedWindowSum
  cases hW : M_digits.length with
  | zero => simp [listSum]
  | succ W' =>
    rw [Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, List.map_map, listSum]
    simp only [List.range_zero, List.map_nil, listSum, mul_zero, zero_add]
    congr 1
    apply List.map_congr_left
    intro idx hidx
    rw [List.mem_range] at hidx
    congr 1
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hj_lt : j < W' := by omega
    have hget : ((List.range W').map (fun i => z (L + i))).getD j 0 = z (L + j) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_lt]
      rfl
    rw [hget]

private lemma evalPoly3_eq_sum_getD (ds : List ℕ) :
    evalPoly3 ds = listSum ((List.range ds.length).map (fun k => ds.getD k 0 * 3 ^ k)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [evalPoly3, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      listSum, List.getD_cons_zero, pow_zero, mul_one]
    rw [ih, ← listSum_map_mul_left_nat]
    congr 1
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, List.getD_cons_succ]
    rw [pow_succ]
    ring

private lemma evalDigits3_linear_sum {α : Type*} (l : List α) (f : α → ℕ → ℕ) (L : ℕ) :
    evalDigits3 ((List.range L).map (fun n => listSum (l.map (fun a => f a n)))) =
      listSum (l.map (fun a => evalDigits3 ((List.range L).map (fun n => f a n)))) := by
  induction L with
  | zero =>
    simp only [List.range_zero, List.map_nil, evalDigits3]
    induction l with
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons, listSum, zero_add]
      exact ih
  | succ L ih =>
    rw [evalDigits3_range_succ, ih, ← listSum_map_mul_left_nat, ← listSum_map_add_nat]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [evalDigits3_range_succ]

private lemma evalDigits3_scale_nat (c : ℕ) (f : ℕ → ℕ) (L : ℕ) :
    evalDigits3 ((List.range L).map (fun n => c * f n)) =
      c * evalDigits3 ((List.range L).map f) := by
  induction L with
  | zero => simp [evalDigits3]
  | succ L ih =>
    rw [evalDigits3_range_succ, evalDigits3_range_succ, ih]
    ring

/-- Unconditional Discrete Convolution Prefix Identity (Bridge 1 Core):
For ANY multiplier `M`, ANY digit stream `z : ℕ → ℕ`, and ANY prefix length `L : ℕ`,
with sliding convolution `u n = listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k)))`:
  `M.val * evalDigits3 (z|_L) + rightEdgeCorrection M.digits z L =
     initialPrefixCorrection M.digits (z|_{[0, W-1)}) * 3^L + evalDigits3 (u|_L)`. -/
theorem convolution_prefix_identity_nat (M : Multiplier) (z : ℕ → ℕ) (L : ℕ) :
    M.val * evalDigits3 ((List.range L).map z) + rightEdgeCorrection M.digits z L =
      initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) * 3 ^ L +
        evalDigits3 ((List.range L).map (fun n =>
          listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k))))) := by
  have h0 : initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) =
      rightEdgeCorrection M.digits z 0 := by
    unfold rightEdgeCorrection Multiplier.width
    congr 1
    apply List.map_congr_left
    intro i _; simp
  rw [h0, Multiplier.val, evalPoly3_eq_sum_getD, initialPrefixCorrection_eq_sum_shifted,
      initialPrefixCorrection_eq_sum_shifted, evalDigits3_linear_sum]
  rw [mul_comm _ (evalDigits3 ((List.range L).map z)), ← listSum_map_mul_left_nat]
  rw [mul_comm _ (3 ^ L), ← listSum_map_mul_left_nat]
  rw [← listSum_map_add_nat, ← listSum_map_add_nat]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [evalDigits3_scale_nat]
  have hshift := shifted_evalDigits3_identity z k L
  have hmul := congrArg (M.digits.getD k 0 * ·) hshift
  linarith

private lemma listSum_map_le_nat (l : List ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : listSum (l.map f) ≤ listSum (l.map g) := by
  induction l with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, listSum]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

/-- Uniform upper bound on the right-edge lookahead correction for any binary stream `z n ≤ 1`. -/
def maxLookaheadCorrection (M_digits : List ℕ) : ℕ :=
  initialPrefixCorrection M_digits (List.replicate (M_digits.length - 1) 1)

theorem rightEdgeCorrection_le_max (M_digits : List ℕ) (z : ℕ → ℕ) (hz : ∀ n, z n ≤ 1) (L : ℕ) :
    rightEdgeCorrection M_digits z L ≤ maxLookaheadCorrection M_digits := by
  unfold rightEdgeCorrection maxLookaheadCorrection initialPrefixCorrection
  dsimp only
  apply listSum_map_le_nat
  intro idx hidx
  apply Nat.mul_le_mul_left
  apply listSum_map_le_nat
  intro j hj
  rw [List.mem_range] at hidx hj
  have hj_lt : j < M_digits.length - 1 := by omega
  have hget1 : ((List.range (M_digits.length - 1)).map (fun i => z (L + i))).getD j 0 = z (L + j) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj_lt]
    rfl
  have hget2 : (List.replicate (M_digits.length - 1) 1).getD j 0 = 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hj_lt]
  rw [hget1, hget2]
  exact Nat.mul_le_mul_right _ (hz (L + j))

/-- Unconditional Real Cylinder Estimate (Bridge 1):
Derives the finite-scale real approximation bound directly from the fractional carry recurrence
and sliding convolution, with ZERO `h_conv` or `h_finite_step` assumption. -/
theorem unconditional_real_cylinder_bound
    (M : Multiplier) (z d : ℕ → ℕ) (c : ℕ → ℕ) (hc0 : c 0 = 0)
    (h_rec : ∀ n,
      listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k))) + c (n + 1) =
        d n + 3 * c n)
    (L : ℕ) :
    |((M.val : ℝ) * realCylinderBase ((List.range L).map z) -
      (cantorPrefixCorrection M.digits ((List.range (M.width - 1)).map z) : ℝ)) -
      realCylinderBase ((List.range L).map d)| ≤
      2 * (((c L : ℝ) + (rightEdgeCorrection M.digits z L : ℝ)) / (3 : ℝ) ^ L) := by
  let u : ℕ → ℕ := fun n =>
    listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k)))
  have h_conv : ∀ k : ℕ,
      (M.val : ℝ) * (evalDigits3 ((List.range k).map z) : ℝ) -
        (initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) : ℝ) * (3 : ℝ) ^ k =
        (evalDigits3 ((List.range k).map u) : ℝ) - (rightEdgeCorrection M.digits z k : ℝ) := by
    intro k
    have hnat : ((M.val * evalDigits3 ((List.range k).map z) + rightEdgeCorrection M.digits z k : ℕ) : ℝ) =
        ((initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) * 3 ^ k +
          evalDigits3 ((List.range k).map u) : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) (convolution_prefix_identity_nat M z k)
    push_cast at hnat
    linarith
  exact real_cylinder_bound_of_fractional_tel M M.width z d u c
    (fun k => (rightEdgeCorrection M.digits z k : ℝ))
    (fun k => Nat.cast_nonneg _) hc0 h_rec h_conv L

/-- Unconditional Real Multiplier Representation Equality (Bridge 1 Main Theorem):
Proves `(M.val : ℝ) * x = cantorPrefixCorrection M.digits b + y` unconditionally from:
1. Binary real coding correspondences `RealCodingCorrespondence z x` and `RealCodingCorrespondence d y`,
2. Bounded fractional carry recurrence `u(n) + c(n+1) = d(n) + 3*c(n)` with `c(0) = 0` and `c(n) ≤ C`,
with ZERO external `h_conv` or `h_finite_step` hypothesis. -/
theorem unconditional_real_multiplier_representation_equality
    (M : Multiplier) (hW : 2 ≤ M.width)
    (x y : ℝ) (z d : ℕ → ℕ) (hz : ∀ n, z n ≤ 1) (hd : ∀ n, d n ≤ 1)
    (c : ℕ → ℕ) (hc0 : c 0 = 0) (C : ℝ) (hc_le : ∀ n, (c n : ℝ) ≤ C)
    (h_rec : ∀ n,
      listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k))) + c (n + 1) =
        d n + 3 * c n)
    (hx : RealCodingCorrespondence z x) (hy : RealCodingCorrespondence d y) :
    (M.val : ℝ) * x =
      (cantorPrefixCorrection M.digits ((List.range (M.width - 1)).map z) : ℝ) + y := by
  let u : ℕ → ℕ := fun n =>
    listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k)))
  have h_conv : ∀ k : ℕ,
      (M.val : ℝ) * (evalDigits3 ((List.range k).map z) : ℝ) -
        (initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) : ℝ) * (3 : ℝ) ^ k =
        (evalDigits3 ((List.range k).map u) : ℝ) - (rightEdgeCorrection M.digits z k : ℝ) := by
    intro k
    have hnat : ((M.val * evalDigits3 ((List.range k).map z) + rightEdgeCorrection M.digits z k : ℕ) : ℝ) =
        ((initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) * 3 ^ k +
          evalDigits3 ((List.range k).map u) : ℕ) : ℝ) :=
      congrArg (Nat.cast : ℕ → ℝ) (convolution_prefix_identity_nat M z k)
    push_cast at hnat
    linarith
  have hR_le : ∀ k : ℕ, (rightEdgeCorrection M.digits z k : ℝ) ≤ (maxLookaheadCorrection M.digits : ℝ) := by
    intro k
    exact_mod_cast rightEdgeCorrection_le_max M.digits z hz k
  exact real_multiplier_representation_equality_of_lookahead_bound
    M M.width hW z d u hz hd c hc0 C hc_le
    (fun k => (rightEdgeCorrection M.digits z k : ℝ))
    (fun k => Nat.cast_nonneg _)
    (maxLookaheadCorrection M.digits : ℝ)
    hR_le h_rec h_conv x y hx hy

/-! ## Part 3 (Bridge 2): Non-Dead-End Pruning & Finite-to-Infinite Trajectory Lifting -/

/-- A subset `S : Set State` is a non-dead-end (viable) subgraph for multiplier `M` if every
state `s ∈ S` has at least one valid transition staying inside `S`. -/
def IsNonDeadEndSubgraph (M_digits : List ℕ) (S : Set State) : Prop :=
  ∀ s ∈ S, ∃ (z d : ℕ) (s' : State),
    z ≤ 1 ∧ d ≤ 1 ∧ s' ∈ S ∧ ValidTransition M_digits s z d s'

/-- Every `TransitionContinuationGuarantee` makes `allBoundedStates` a non-dead-end subgraph. -/
theorem isNonDeadEndSubgraph_of_continuation (M : Multiplier) (W : ℕ)
    (h_cont : TransitionContinuationGuarantee M W) :
    IsNonDeadEndSubgraph M.digits { s | s ∈ allBoundedStates (carryBound M) W } :=
  h_cont

/-- Coinductive Infinite Trajectory Construction on a Non-Dead-End Subgraph:
From any state `s_0 ∈ S` in a non-dead-end subgraph `S`, there exists an infinite valid
trajectory `traj : InfiniteTrajectoryFrom M_digits s_0` whose states all remain in `S`. -/
theorem infiniteTrajectoryFrom_of_nonDeadEnd (M_digits : List ℕ) (S : Set State)
    (hS : IsNonDeadEndSubgraph M_digits S) (s_0 : State) (hs_0 : s_0 ∈ S) :
    ∃ (traj : InfiniteTrajectoryFrom M_digits s_0), ∀ n : ℕ, traj.state n ∈ S := by
  classical
  -- Dependent recursion producing (state n, proof state n ∈ S)
  let nextSub : { s : State // s ∈ S } → { s : State // s ∈ S } := fun ⟨s, hs⟩ =>
    let h := hS s hs
    let z := Classical.choose h
    let h1 := Classical.choose_spec h
    let d := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let s' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    ⟨s', h3.2.2.1⟩
  let seq : ℕ → { s : State // s ∈ S } := fun n => Nat.rec ⟨s_0, hs_0⟩ (fun _ prev => nextSub prev) n
  let stepInput : ℕ → ℕ := fun n => Classical.choose (hS (seq n).1 (seq n).2)
  let stepTarget : ℕ → ℕ := fun n =>
    Classical.choose (Classical.choose_spec (hS (seq n).1 (seq n).2))
  have h_step : ∀ n, ValidTransition M_digits (seq n).1 (stepInput n) (stepTarget n) (seq (n + 1)).1 := by
    intro n
    have h := hS (seq n).1 (seq n).2
    have h1 := Classical.choose_spec h
    have h2 := Classical.choose_spec h1
    have h3 := Classical.choose_spec h2
    exact h3.2.2.2
  refine ⟨⟨fun n => (seq n).1, stepInput, stepTarget, rfl, h_step⟩, fun n => (seq n).2⟩

/-- Helper: prepend a single valid transition onto an infinite trajectory. -/
def InfiniteTrajectoryFrom.cons {M_digits : List ℕ} {s_0 s_1 : State} {z d : ℕ}
    (htrans : ValidTransition M_digits s_0 z d s_1)
    (tail : InfiniteTrajectoryFrom M_digits s_1) :
    InfiniteTrajectoryFrom M_digits s_0 where
  state
    | 0 => s_0
    | n + 1 => tail.state n
  input
    | 0 => z
    | n + 1 => tail.input n
  target
    | 0 => d
    | n + 1 => tail.target n
  init_eq := rfl
  trans_step := by
    intro n
    cases n with
    | zero =>
      dsimp
      rw [tail.init_eq]
      exact htrans
    | succ k =>
      exact tail.trans_step k

/-- Finite-to-Infinite Trajectory Lifting Theorem (Bridge 2 Main Theorem):
Every finite valid walk `StateWalk M_digits s_0 s_mid zs ds` terminating in a non-dead-end
subgraph `S` lifts to an infinite trajectory `traj : InfiniteTrajectoryFrom M_digits s_0`
whose prefix inputs equal `zs`, prefix targets equal `ds`, and `traj.state zs.length = s_mid`. -/
theorem stateWalk_lift_to_infiniteTrajectory (M_digits : List ℕ) (S : Set State)
    (hS : IsNonDeadEndSubgraph M_digits S)
    {s_0 s_mid : State} {zs ds : List ℕ}
    (hsw : StateWalk M_digits s_0 s_mid zs ds)
    (h_mid : s_mid ∈ S) :
    ∃ (traj : InfiniteTrajectoryFrom M_digits s_0),
      (List.range zs.length).map traj.input = zs ∧
      (List.range ds.length).map traj.target = ds ∧
      traj.state zs.length = s_mid := by
  induction hsw with
  | nil s =>
    rcases infiniteTrajectoryFrom_of_nonDeadEnd M_digits S hS s h_mid with ⟨tail, _⟩
    exact ⟨tail, by simp, by simp, tail.init_eq⟩
  | cons htrans rest ih =>
    rcases ih h_mid with ⟨tail, h_in, h_out, h_end⟩
    refine ⟨InfiniteTrajectoryFrom.cons htrans tail, ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (List.cons _) h_in
    · simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg (List.cons _) h_out
    · simp only [List.length_cons]
      exact h_end

/-! ## Part 4 (Bridge 4): Monotone Coding Lower Bound & End-to-End Dimension Theorem -/

/-- Step monotonicity of `realCylinderBase`: appending one more digit never decreases the base point. -/
theorem realCylinderBase_range_mono_step (z : ℕ → ℕ) (L : ℕ) :
    realCylinderBase ((List.range L).map z) ≤ realCylinderBase ((List.range (L + 1)).map z) := by
  rw [realCylinderBase_eq_two_mul_evalDigits3, realCylinderBase_eq_two_mul_evalDigits3]
  simp only [List.length_map, List.length_range]
  rw [evalDigits3_range_succ]
  push_cast
  have h3L : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
  have h3L1 : (0 : ℝ) < (3 : ℝ) ^ (L + 1) := by positivity
  rw [div_le_div_iff₀ h3L h3L1, pow_succ]
  have hz : (0 : ℝ) ≤ (z L : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- General monotonicity of `realCylinderBase` along a coding stream. -/
theorem realCylinderBase_range_mono (z : ℕ → ℕ) {L K : ℕ} (hLK : L ≤ K) :
    realCylinderBase ((List.range L).map z) ≤ realCylinderBase ((List.range K).map z) := by
  induction hLK with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (realCylinderBase_range_mono_step z _)

/-- Automatic Lower Bound from Real Coding Correspondence:
Eliminates the external `realCylinderBase ((List.range L).map z) ≤ x` hypothesis in `CylinderCover`. -/
theorem realCylinderBase_le_of_coding (z : ℕ → ℕ) (x : ℝ)
    (h_corr : RealCodingCorrespondence z x) (L : ℕ) :
    realCylinderBase ((List.range L).map z) ≤ x := by
  by_contra h_not
  have h_gt : x < realCylinderBase ((List.range L).map z) := lt_of_not_ge h_not
  set ε := realCylinderBase ((List.range L).map z) - x
  have hε : 0 < ε := by linarith
  obtain ⟨K0, hK0⟩ := geom_pow_three_decay 1 ε (by norm_num) hε
  let K := max L K0
  have h_mono := realCylinderBase_range_mono z (le_max_left L K0)
  have h_approx := h_corr.2 K
  have h_upper : realCylinderBase ((List.range K).map z) - x ≤ (3 : ℝ) ^ (-(K : ℝ)) := by
    have h1 := (abs_le.mp h_approx).1
    linarith
  have h_small : (3 : ℝ) ^ (-(K : ℝ)) < ε := by
    have h1 := hK0 K (le_max_right L K0)
    simpa [one_mul] using h1
  linarith

/-- Streamlined Admissible Cylinder Cover without the manual lower-bound hypothesis. -/
theorem admissible_cylinder_cover_of_coding_trajectory (M : Multiplier) (L : ℕ)
    (h_traj : ∀ x ∈ CantorMultiplierSet M,
      ∃ (z : ℕ → ℕ) (traj : StreamTrajectory M.digits M.width z),
        RealCodingCorrespondence z x ∧
        traj.state 0 = mkStreamInitialState M.width z ∧
        (∀ n, traj.input n = z (n + (M.width - 1)))) :
    IsAdmissibleCylinderCover M L := by
  apply admissible_cylinder_cover_of_trajectory M L
  intro x hx
  rcases h_traj x hx with ⟨z, traj, h_corr, h_init, h_inp⟩
  exact ⟨z, h_corr.1, traj, h_corr, realCylinderBase_le_of_coding z x h_corr L, h_init, h_inp⟩

/-- End-to-End Conditional Certificate Theorem for Hausdorff Dimension Bounds
(Bridge 4 Master Theorem):
Given:
1. An integer Collatz-Wielandt certificate `(v : State → ℕ, c, d)` with `0 < c < d` and
   `c * (A v)_s ≤ d * v_s` on all bounded states `V` (discharged concretely below for `M = 5`),
2. The universal trajectory/coding hypothesis `h_traj` for `x ∈ CantorMultiplierSet M`,
establishes `HausdorffDimensionBoundSpec M (d / c)` without external spectral-radius assumptions. -/
theorem hausdorffDimensionBoundSpec_of_int_collatz_wielandt (M : Multiplier)
    (v : State → ℕ) (c d : ℕ) (hc : 0 < c) (hcd : c < d)
    (hv_pos : ∀ s ∈ allBoundedStates (carryBound M) M.width, 1 ≤ v s)
    (h_cw_int : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      c * listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) ≤ d * v s)
    (h_traj : ∀ x ∈ CantorMultiplierSet M,
      ∃ (z : ℕ → ℕ) (traj : StreamTrajectory M.digits M.width z),
        RealCodingCorrespondence z x ∧
        traj.state 0 = mkStreamInitialState M.width z ∧
        (∀ n, traj.input n = z (n + (M.width - 1)))) :
    HausdorffDimensionBoundSpec M ((d : ℝ) / (c : ℝ)) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hcdR : (c : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hcd
  have h_mu : 1 < (d : ℝ) / (c : ℝ) := (one_lt_div hcR).mpr hcdR
  have hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, (1 : ℝ) ≤ (v s : ℝ) := by
    intro s hs; exact_mod_cast hv_pos s hs
  have h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (transferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum ≤
        ((d : ℝ) / (c : ℝ)) * (v s : ℝ) := by
    intro s hs
    have hint : ((c : ℝ) * (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) : ℝ)) ≤ (d : ℝ) * (v s : ℝ) := by
      exact_mod_cast h_cw_int s hs
    have hsum : (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => transferMatrix M.digits s s' * v s')) : ℝ) =
        ((allBoundedStates (carryBound M) M.width).map
          (fun s' => (transferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum := by
      rw [real_listSum_cast, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s' _; simp
    rw [hsum] at hint
    rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
    linarith
  exact hausdorffDimensionBoundSpec_of_collatz_wielandt M
    (fun s => (v s : ℝ)) 1 ((d : ℝ) / (c : ℝ)) (by norm_num) hv_ge h_mu h_cw
    (fun L => admissible_cylinder_cover_of_coding_trajectory M L h_traj)

/-! ## Part 5: Concrete Kernel-Verified Instantiation for Multiplier `M = 5` (`[2, 1]`) -/

/-- Concrete multiplier `M = 5 = 2 + 1 * 3` (`digits = [2, 1]`, `width = 2`, `carryBound = 1`). -/
def multiplierFive : Multiplier where
  digits := [2, 1]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- Concrete integer Collatz-Wielandt witness for `M = 5` on its 4-state carry automaton:
`v(0, [0]) = 3`, `v(0, [1]) = 2`, `v(1, [0]) = 2`, `v(1, [1]) = 3`, achieving `3 * (A v)_s ≤ 5 * v_s`. -/
def witnessFive (s : State) : ℕ :=
  match s.carry, s.buf with
  | 0, [0] => 3
  | 0, [1] => 2
  | 1, [0] => 2
  | 1, [1] => 3
  | _, _   => 1

/-- Kernel-verified positivity of `witnessFive` on all 4 bounded states of `M = 5`. -/
theorem witnessFive_pos :
    ∀ s ∈ allBoundedStates (carryBound multiplierFive) multiplierFive.width,
      1 ≤ witnessFive s := by
  decide

/-- Kernel-verified integer Collatz-Wielandt inequality `3 * (A v)_s ≤ 5 * v_s` for `M = 5`. -/
theorem witnessFive_collatz_wielandt :
    ∀ s ∈ allBoundedStates (carryBound multiplierFive) multiplierFive.width,
      3 * listSum ((allBoundedStates (carryBound multiplierFive) multiplierFive.width).map
        (fun s' => transferMatrix multiplierFive.digits s s' * witnessFive s')) ≤
      5 * witnessFive s := by
  decide

/-- Unconditional kernel-verified continuation guarantee for `M = 5`:
every bounded state of `M = 5` has at least one valid successor transition (no dead ends). -/
theorem multiplierFive_continuation_guarantee :
    TransitionContinuationGuarantee multiplierFive multiplierFive.width := by
  intro s hs
  have hV : allBoundedStates (carryBound multiplierFive) multiplierFive.width =
      [⟨0, [0]⟩, ⟨0, [1]⟩, ⟨1, [0]⟩, ⟨1, [1]⟩] := by
    decide
  rw [hV] at hs
  have hs_cases : s = ⟨0, [0]⟩ ∨ s = ⟨0, [1]⟩ ∨ s = ⟨1, [0]⟩ ∨ s = ⟨1, [1]⟩ := by
    simpa using hs
  rcases hs_cases with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, ⟨0, [0]⟩, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 0, ⟨1, [1]⟩, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, ⟨0, [0]⟩, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 0, ⟨1, [0]⟩, by decide, by decide, by decide, by decide⟩

/-- Unconditional Concrete Walk-Count Bound for `M = 5`:
For EVERY `L : ℕ`, the total number of valid length-`L` carry walks of `M = 5` is strictly bounded
by `5 * (5 / 3)^L` — proved with ZERO hypotheses beyond standard Lean axioms. -/
theorem multiplierFive_totalStreamWalkCount_bound (L : ℕ) :
    (totalStreamWalkCount multiplierFive.digits (carryBound multiplierFive) multiplierFive.width L : ℝ) ≤
      5 * ((5 : ℝ) / 3) ^ L := by
  have h := totalStreamWalkCount_le_of_int_collatz_wielandt multiplierFive
    witnessFive 3 5 (by norm_num) witnessFive_pos witnessFive_collatz_wielandt L
  have hC : ((allBinaryBuffers (multiplierFive.width - 1)).map
      (fun b => (witnessFive ⟨0, b⟩ : ℝ))).sum = 5 := by
    norm_num [multiplierFive, Multiplier.width, allBinaryBuffers, witnessFive]
  rw [hC] at h
  exact h

/-- Concrete Hausdorff Dimension Bound for `M = 5` (`mu = 5/3`, `log_3(5/3) ≈ 0.4650`):
Discharges the integer Collatz-Wielandt certificate obligation completely by kernel verification,
isolating `h_traj` as the single remaining obligation for `C(1, 5)`. -/
theorem multiplierFive_hausdorffDimensionBound_of_trajectory
    (h_traj : ∀ x ∈ CantorMultiplierSet multiplierFive,
      ∃ (z : ℕ → ℕ) (traj : StreamTrajectory multiplierFive.digits multiplierFive.width z),
        RealCodingCorrespondence z x ∧
        traj.state 0 = mkStreamInitialState multiplierFive.width z ∧
        (∀ n, traj.input n = z (n + (multiplierFive.width - 1)))) :
    HausdorffDimensionBoundSpec multiplierFive ((5 : ℝ) / 3) :=
  hausdorffDimensionBoundSpec_of_int_collatz_wielandt multiplierFive
    witnessFive 3 5 (by norm_num) (by norm_num)
    witnessFive_pos witnessFive_collatz_wielandt h_traj

end WP3.CarryAutomata
