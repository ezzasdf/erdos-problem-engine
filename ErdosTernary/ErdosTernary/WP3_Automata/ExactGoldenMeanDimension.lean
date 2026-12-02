/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import ErdosTernary.WP3_Automata.UnconditionalHausdorffBound
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Work Package 3 (Phase 2): Exact Golden Mean Hausdorff Dimension & Sharp Spectral Upper Bounds

This module upgrades the rational upper bounds `dimH ≤ log_3(5/3)` from
`UnconditionalHausdorffBound.lean` to the **sharp Perron–Frobenius spectral threshold**
`log_3(φ)` (`φ = Real.goldenRatio = (1 + √5) / 2 ≈ 1.618034`, `log_3(φ) ≈ 0.438018`),
and proves the **matching Hausdorff-dimension lower bound** for `M = 4`:

1. **Sharp Upper Bounds (`≤ log_3(φ)`):**
   - `multiplierSeven_dimH_le_goldenRatio`:
     `dimH (CantorMultiplierSet multiplierSeven) ≤ ENNReal.ofReal (dim_growth Real.goldenRatio)`
     via the exact positive eigenvector `v = [φ, 1, 1, φ]`.
   - `multiplierFour_dimH_le_goldenRatio`:
     `dimH (CantorMultiplierSet multiplierFour) ≤ ENNReal.ofReal (dim_growth Real.goldenRatio)`
     via the `ε`-perturbed real Collatz–Wielandt family `v_ε = [φ, 1, ε, 1]` with `μ = φ + ε`.
2. **Matching Lower Bound (`≥ log_3(φ)`) & Exact Equality for `M = 4`:**
   - `multiplierFour_dimH_ge_goldenRatio`:
     `ENNReal.ofReal (dim_growth Real.goldenRatio) ≤ dimH (CantorMultiplierSet multiplierFour)`
     via the Parry probability weights on the compact Golden Mean Shift subset `GoldenCantorSet ⊆ C(1, 4)`
     and middle-thirds cylinder separation (`3^(-k)`).
   - `multiplierFour_dimH_eq_goldenRatio`:
     `dimH (CantorMultiplierSet multiplierFour) = ENNReal.ofReal (dim_growth Real.goldenRatio)`.
-/

namespace WP3.CarryAutomata

/-! ## 1. Real Collatz–Wielandt Wrapper & Sharp `log_3(φ)` Upper Bounds -/

/-- General real-valued Collatz–Wielandt walk-count bound for `totalFractionalStreamWalkCount`. -/
theorem totalFractionalStreamWalkCount_le_of_real_cw (M : Multiplier)
    (v : State → ℝ) (v_min μ : ℝ) (hv_min : 0 < v_min) (hμ : 0 ≤ μ)
    (hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, v_min ≤ v s)
    (h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (fractionalTransferMatrix M.digits s s' : ℝ) * v s')).sum ≤ μ * v s)
    (L : ℕ) :
    (totalFractionalStreamWalkCount M.digits (carryBound M) M.width L : ℝ) ≤
      (((allBinaryBuffers (M.width - 1)).map (fun b => v ⟨0, b⟩)).sum / v_min) * μ ^ L := by
  unfold totalFractionalStreamWalkCount
  have hcast : ∀ l : List ℕ, (listSum l : ℝ) = (l.map (fun n : ℕ => (n : ℝ))).sum := by
    intro l; induction l with | nil => simp [listSum] | cons a as ih => simp [listSum, ih]
  rw [hcast, List.map_map]
  have h_mul_r :
      (((allBinaryBuffers (M.width - 1)).map (fun b => v ⟨0, b⟩)).sum / v_min) * μ ^ L =
      ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ / v_min) * μ ^ L)).sum := by
    induction (allBinaryBuffers (M.width - 1)) with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      ring
  rw [h_mul_r]
  have h_le_list : ∀ (l : List (List ℕ)) (f g : List ℕ → ℝ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x (by simp)
      have hxs := ih (fun y hy => h y (by simp [hy]))
      linarith
  apply h_le_list
  intro b hb
  simp only [Function.comp_apply]
  have h_mem : (⟨0, b⟩ : State) ∈ allBoundedStates (carryBound M) M.width :=
    mem_allBoundedStates_init (carryBound M) M.width b hb
  have hrow := matrixPow_row_sum_le
    (allBoundedStates (carryBound M) M.width)
    (allBoundedStates_nodup (carryBound M) M.width)
    (fractionalTransferMatrix M.digits) v v_min μ
    hv_min hv_ge hμ h_cw L ⟨0, b⟩ h_mem
  simpa using hrow

/-- Exact positive Perron–Frobenius eigenvector for `M = 7`'s fractional transfer matrix:
`v = [φ, 1, 1, φ]` with exact eigenvalue `φ = Real.goldenRatio`. -/
noncomputable def goldenEigenvectorSeven (s : State) : ℝ :=
  match s.carry, s.buf with
  | 0, [0] => Real.goldenRatio
  | 0, [1] => 1
  | 1, [0] => 1
  | 1, [1] => Real.goldenRatio
  | _, _   => 1

private lemma allBoundedStates_multiplierSeven :
    allBoundedStates (carryBound multiplierSeven) multiplierSeven.width =
      [⟨0, [0]⟩, ⟨0, [1]⟩, ⟨1, [0]⟩, ⟨1, [1]⟩] := by
  decide

private lemma allBoundedStates_multiplierFour :
    allBoundedStates (carryBound multiplierFour) multiplierFour.width =
      [⟨0, [0]⟩, ⟨0, [1]⟩, ⟨1, [0]⟩, ⟨1, [1]⟩] := by
  decide

/-- **Sharp Spectral Upper Bound for `M = 7`:**
`dimH (CantorMultiplierSet multiplierSeven) ≤ ENNReal.ofReal (log_3 φ)` (`≈ 0.438018`),
proved via the exact Perron–Frobenius eigenvector `v = [φ, 1, 1, φ]`. -/
theorem multiplierSeven_dimH_le_goldenRatio :
    dimH (CantorMultiplierSet multiplierSeven) ≤ ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h_count : ∀ L : ℕ,
      (totalFractionalStreamWalkCount multiplierSeven.digits (carryBound multiplierSeven)
        multiplierSeven.width L : ℝ) ≤ (Real.goldenRatio + 1) * Real.goldenRatio ^ L := by
    intro L
    have h := totalFractionalStreamWalkCount_le_of_real_cw multiplierSeven
      goldenEigenvectorSeven 1 Real.goldenRatio (by norm_num) (by linarith)
      (by
        rw [allBoundedStates_multiplierSeven]
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [goldenEigenvectorSeven] <;> linarith)
      (by
        rw [allBoundedStates_multiplierSeven]
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            goldenEigenvectorSeven] <;>
          norm_num [fractionalTransferMatrix, validFractionalTransitionPairs,
            multiplierSeven, ValidFractionalTransition, dotProduct] <;>
          nlinarith)
      L
    have hsum : ((allBinaryBuffers (multiplierSeven.width - 1)).map
        (fun b => goldenEigenvectorSeven ⟨0, b⟩)).sum / 1 = Real.goldenRatio + 1 := by
      have hb : allBinaryBuffers (multiplierSeven.width - 1) = [[0], [1]] := by decide
      rw [hb]
      simp [goldenEigenvectorSeven]
    rwa [hsum] at h
  apply dimH_le
  intro d' hd'
  by_contra h_not_le
  have h_dim_lt : dim_growth Real.goldenRatio < (d' : ℝ) := by
    by_contra h_ge
    have h_ge' : (d' : ℝ) ≤ dim_growth Real.goldenRatio := le_of_not_gt h_ge
    apply h_not_le
    calc (d' : ENNReal)
        = ENNReal.ofReal (d' : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (dim_growth Real.goldenRatio) := ENNReal.ofReal_le_ofReal h_ge'
  have h_zero := hausdorffMeasure_cantorMultiplierSet_eq_zero multiplierSeven (by decide)
    (Real.goldenRatio + 1) Real.goldenRatio (by linarith) hφ_gt h_count (d' : ℝ) h_dim_lt
  rw [h_zero] at hd'
  exact ENNReal.zero_ne_top hd'

/-- `ε`-perturbed real Collatz–Wielandt witness for `M = 4` (`v_ε = [φ, 1, ε, 1]`). -/
noncomputable def goldenWitnessFour (ε : ℝ) (s : State) : ℝ :=
  match s.carry, s.buf with
  | 0, [0] => Real.goldenRatio
  | 0, [1] => 1
  | 1, [0] => ε
  | 1, [1] => 1
  | _, _   => 1

/-- **Sharp Spectral Upper Bound for `M = 4` (Golden Mean Shift):**
`dimH (CantorMultiplierSet multiplierFour) ≤ ENNReal.ofReal (log_3 φ)` (`≈ 0.438018`),
proved via the `ε`-perturbed Collatz–Wielandt family `v_ε = [φ, 1, ε, 1]` with `μ = φ + ε`. -/
theorem multiplierFour_dimH_le_goldenRatio :
    dimH (CantorMultiplierSet multiplierFour) ≤ ENNReal.ofReal (dim_growth Real.goldenRatio) := by
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  apply dimH_le
  intro d' hd'
  by_contra h_not_le
  have h_dim_lt : dim_growth Real.goldenRatio < (d' : ℝ) := by
    by_contra h_ge
    have h_ge' : (d' : ℝ) ≤ dim_growth Real.goldenRatio := le_of_not_gt h_ge
    apply h_not_le
    calc (d' : ENNReal)
        = ENNReal.ofReal (d' : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (dim_growth Real.goldenRatio) := ENNReal.ofReal_le_ofReal h_ge'
  -- Pick ε = (3^d' - φ) / 2 > 0 so that φ < φ + ε < 3^d', hence dim_growth (φ + ε) < d'.
  have hφ_lt_3d : Real.goldenRatio < (3 : ℝ) ^ (d' : ℝ) := by
    have h1 : Real.log Real.goldenRatio < (d' : ℝ) * Real.log 3 :=
      (div_lt_iff₀ hlog3_pos).mp h_dim_lt
    have h2 : Real.log Real.goldenRatio < Real.log ((3 : ℝ) ^ (d' : ℝ)) := by
      rw [Real.log_rpow (by norm_num)]; exact h1
    exact (Real.log_lt_log_iff (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)).mp h2
  let ε : ℝ := ((3 : ℝ) ^ (d' : ℝ) - Real.goldenRatio) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let μ : ℝ := Real.goldenRatio + ε
  have hμ_gt : 1 < μ := by dsimp [μ]; linarith
  have hμ_lt_3d : μ < (3 : ℝ) ^ (d' : ℝ) := by dsimp [μ, ε]; linarith
  have h_dim_μ_lt : dim_growth μ < (d' : ℝ) := by
    unfold dim_growth
    rw [div_lt_iff₀ hlog3_pos, ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by linarith) hμ_lt_3d
  let v_min : ℝ := min 1 ε
  have hv_min_pos : 0 < v_min := lt_min (by norm_num) hε_pos
  have h_count : ∀ L : ℕ,
      (totalFractionalStreamWalkCount multiplierFour.digits (carryBound multiplierFour)
        multiplierFour.width L : ℝ) ≤ ((Real.goldenRatio + 1) / v_min) * μ ^ L := by
    intro L
    have h := totalFractionalStreamWalkCount_le_of_real_cw multiplierFour
      (goldenWitnessFour ε) v_min μ hv_min_pos (by linarith)
      (by
        rw [allBoundedStates_multiplierFour]
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [goldenWitnessFour, v_min]
        · exact le_trans (min_le_left 1 ε) hφ_gt.le
        · exact min_le_left 1 ε
        · exact min_le_right 1 ε
        · exact min_le_left 1 ε)
      (by
        rw [allBoundedStates_multiplierFour]
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            goldenWitnessFour, μ] <;>
          norm_num [fractionalTransferMatrix, validFractionalTransitionPairs,
            multiplierFour, ValidFractionalTransition, dotProduct] <;>
          nlinarith)
      L
    have hsum : ((allBinaryBuffers (multiplierFour.width - 1)).map
        (fun b => goldenWitnessFour ε ⟨0, b⟩)).sum / v_min = (Real.goldenRatio + 1) / v_min := by
      have hb : allBinaryBuffers (multiplierFour.width - 1) = [[0], [1]] := by decide
      rw [hb]
      simp [goldenWitnessFour]
    rwa [hsum] at h
  have h_zero := hausdorffMeasure_cantorMultiplierSet_eq_zero multiplierFour (by decide)
    ((Real.goldenRatio + 1) / v_min) μ (div_pos (by linarith) hv_min_pos) hμ_gt
    h_count (d' : ℝ) h_dim_μ_lt
  rw [h_zero] at hd'
  exact ENNReal.zero_ne_top hd'

/-! ## 2. Golden Mean Words, Parry Weights, and Exact Mass Conservation -/

/-- Golden Mean Shift words of length `n + 1` starting with `0` and containing no adjacent `1`s. -/
def goldenWordsAux : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
      (goldenWordsAux n).flatMap (fun w =>
        if w.getLast? = some 0 then [w ++ [0], w ++ [1]] else [w ++ [0]])

lemma goldenWordsAux_len (n : ℕ) :
    ∀ w ∈ goldenWordsAux n, w.length = n + 1 := by
  induction n with
  | zero => intro w hw; simp [goldenWordsAux] at hw; subst hw; rfl
  | succ n ih =>
    intro w hw
    dsimp [goldenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    split_ifs at hwu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      rcases hwu with rfl | rfl <;> simp [ih u hu]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      subst hwu; simp [ih u hu]

lemma goldenWordsAux_bin (n : ℕ) :
    ∀ w ∈ goldenWordsAux n, ∀ d ∈ w, d ≤ 1 := by
  induction n with
  | zero => intro w hw d hd; simp [goldenWordsAux] at hw; subst hw; simp at hd; omega
  | succ n ih =>
    intro w hw d hd
    dsimp [goldenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    split_ifs at hwu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      rcases hwu with rfl | rfl <;>
        (rw [List.mem_append] at hd; rcases hd with h | h; exact ih u hu d h; simp at h; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      subst hwu
      rw [List.mem_append] at hd
      rcases hd with h | h
      · exact ih u hu d h
      · simp at h; omega

lemma goldenWordsAux_head (n : ℕ) :
    ∀ w ∈ goldenWordsAux n, w.getD 0 1 = 0 := by
  induction n with
  | zero => intro w hw; simp [goldenWordsAux] at hw; subst hw; rfl
  | succ n ih =>
    intro w hw
    dsimp [goldenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    have hu_len : 0 < u.length := by rw [goldenWordsAux_len n u hu]; omega
    have h_app : ∀ b, (u ++ [b]).getD 0 1 = u.getD 0 1 := by
      intro b
      cases u with
      | nil => simp at hu_len
      | cons a as => rfl
    split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    · rcases hwu with rfl | rfl <;> rw [h_app] <;> exact ih u hu
    · subst hwu; rw [h_app]; exact ih u hu

lemma goldenWordsAux_no_adj_one (n : ℕ) :
    ∀ w ∈ goldenWordsAux n, ∀ i, i + 1 < w.length → w.getD i 0 + w.getD (i + 1) 0 ≤ 1 := by
  induction n with
  | zero =>
    intro w hw i hi
    have hlen := goldenWordsAux_len 0 w hw
    omega
  | succ n ih =>
    intro w hw i hi
    dsimp [goldenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    have hu_len : u.length = n + 1 := goldenWordsAux_len n u hu
    have h_getD_app_lt : ∀ (b : ℕ) (j : ℕ), j < u.length → (u ++ [b]).getD j 0 = u.getD j 0 := by
      intro b j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have h_getD_app_eq : ∀ (b : ℕ), (u ++ [b]).getD u.length 0 = b := by
      intro b
      simp [List.getD_eq_getElem?_getD]
    have h_last_eq : u.getLast? = some (u.getD n 0) := by
      rw [List.getLast?_eq_getElem?]
      simp [List.getD_eq_getElem?_getD, hu_len]
    split_ifs at hwu with hlast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      rcases hwu with rfl | rfl
      · simp [hu_len] at hi
        by_cases hlt : i + 1 < u.length
        · rw [h_getD_app_lt 0 i (by omega), h_getD_app_lt 0 (i + 1) hlt]
          exact ih u hu i hlt
        · have hi_eq : i = n := by omega
          rw [hi_eq, h_getD_app_lt 0 n (by omega), ← hu_len, h_getD_app_eq 0]
          have hbin : u.getD n 0 ≤ 1 := by
            have hmem : u.getD n 0 ∈ u := by
              have hlt' : n < u.length := by omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
            exact goldenWordsAux_bin n u hu _ hmem
          omega
      · simp [hu_len] at hi
        by_cases hlt : i + 1 < u.length
        · rw [h_getD_app_lt 1 i (by omega), h_getD_app_lt 1 (i + 1) hlt]
          exact ih u hu i hlt
        · have hi_eq : i = n := by omega
          rw [hi_eq, h_getD_app_lt 1 n (by omega), ← hu_len, h_getD_app_eq 1]
          rw [h_last_eq] at hlast
          have : u.getD n 0 = 0 := Option.some.inj hlast
          omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      subst hwu
      simp [hu_len] at hi
      by_cases hlt : i + 1 < u.length
      · rw [h_getD_app_lt 0 i (by omega), h_getD_app_lt 0 (i + 1) hlt]
        exact ih u hu i hlt
      · have hi_eq : i = n := by omega
        rw [hi_eq, h_getD_app_lt 0 n (by omega), ← hu_len, h_getD_app_eq 0]
        have hbin : u.getD n 0 ≤ 1 := by
          have hmem : u.getD n 0 ∈ u := by
            have hlt' : n < u.length := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
          exact goldenWordsAux_bin n u hu _ hmem
        omega

lemma goldenWordsAux_nodup (n : ℕ) : (goldenWordsAux n).Nodup := by
  induction n with
  | zero => simp [goldenWordsAux]
  | succ n ih =>
    dsimp [goldenWordsAux]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro u _
      split_ifs
      · simp
      · simp
    · apply ih.imp_of_mem
      intro u v hu hv huv w hw1 hw2
      dsimp at hw1 hw2
      have hu_len := goldenWordsAux_len n u hu
      have hv_len := goldenWordsAux_len n v hv
      have h_take : ∀ (a : List ℕ) (b : ℕ), a.length = n + 1 → (a ++ [b]).take (n + 1) = a := by
        intro a b ha; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hw_u : w.take (n + 1) = u := by
        split_ifs at hw1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
        · rcases hw1 with rfl | rfl <;> exact h_take u _ hu_len
        · subst hw1; exact h_take u _ hu_len
      have hw_v : w.take (n + 1) = v := by
        split_ifs at hw2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
        · rcases hw2 with rfl | rfl <;> exact h_take v _ hv_len
        · subst hw2; exact h_take v _ hv_len
      exact huv (hw_u.symm.trans hw_v)

lemma goldenWordsAux_take_mem {n m : ℕ} (hmn : m ≤ n) :
    ∀ w ∈ goldenWordsAux n, w.take (m + 1) ∈ goldenWordsAux m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    intro w hw
    have hlen := goldenWordsAux_len 0 w hw
    rwa [List.take_of_length_le (by omega)]
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      intro w hw
      have hlen := goldenWordsAux_len (n + 1) w hw
      rwa [List.take_of_length_le (by omega)]
    · have hmn' : m ≤ n := by omega
      intro w hw
      dsimp [goldenWordsAux] at hw
      rw [List.mem_flatMap] at hw
      rcases hw with ⟨u, hu, hwu⟩
      have hu_len := goldenWordsAux_len n u hu
      have h_take : ∀ b, (u ++ [b]).take (m + 1) = u.take (m + 1) := by
        intro b; exact List.take_append_of_le_length (by omega)
      split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      · rcases hwu with rfl | rfl <;> rw [h_take] <;> exact ih hmn' u hu
      · subst hwu; rw [h_take]; exact ih hmn' u hu

lemma goldenWordsAux_append_zeros {n : ℕ} (k : ℕ) :
    ∀ w ∈ goldenWordsAux n, w ++ List.replicate k 0 ∈ goldenWordsAux (n + k) := by
  induction k with
  | zero =>
    intro w hw; simpa using hw
  | succ k ih =>
    intro w hw
    have h1 := ih w hw
    have h_eq : w ++ List.replicate (k + 1) 0 = (w ++ List.replicate k 0) ++ [0] := by
      rw [List.replicate_succ', List.append_assoc]
    rw [show n + (k + 1) = (n + k) + 1 by omega, h_eq]
    dsimp [goldenWordsAux]
    rw [List.mem_flatMap]
    refine ⟨w ++ List.replicate k 0, h1, ?_⟩
    split_ifs <;> simp

/-- Parry probability weight on Golden Mean Shift words. -/
noncomputable def parryWeight (w : List ℕ) : ℝ :=
  if w.getLast? = some 0 then Real.goldenRatio ^ (-((w.length - 1 : ℕ) : ℝ))
  else Real.goldenRatio ^ (-(w.length : ℝ))

lemma parryWeight_pos (w : List ℕ) : 0 < parryWeight w := by
  unfold parryWeight
  have hφ : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  split_ifs <;> exact Real.rpow_pos_of_pos hφ _

lemma parryWeight_le_rpow (w : List ℕ) (n : ℕ) (hlen : w.length = n + 1) :
    parryWeight w ≤ Real.goldenRatio ^ (-(n : ℝ)) := by
  unfold parryWeight
  have hφ : (1 : ℝ) ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  split_ifs
  · rw [hlen]; simp
  · rw [hlen]
    apply Real.rpow_le_rpow_of_exponent_le hφ
    push_cast; linarith

private lemma parryWeight_split (w : List ℕ) (n : ℕ) (hlen : w.length = n + 1) :
    ((if w.getLast? = some 0 then [w ++ [0], w ++ [1]] else [w ++ [0]]).map parryWeight).sum =
      parryWeight w := by
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h_last0 : (w ++ [0]).getLast? = some 0 := by simp
  have h_last1 : (w ++ [1]).getLast? = some 1 := by simp
  split_ifs with hlast
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold parryWeight
    simp only [h_last0, h_last1, hlast, ↓reduceIte, Option.some.injEq, one_ne_zero]
    simp only [List.length_append, List.length_singleton, hlen, Nat.add_sub_cancel]
    have h1 : Real.goldenRatio ^ (-(((n + 1 : ℕ) : ℝ))) =
        Real.goldenRatio * Real.goldenRatio ^ (-(((n + 2 : ℕ) : ℝ))) := by
      rw [← Real.rpow_one_add' hφ_pos.le (by push_cast; linarith)]
      congr 1; push_cast; ring
    have h2 : Real.goldenRatio ^ (-(n : ℝ)) =
        Real.goldenRatio ^ (2 : ℝ) * Real.goldenRatio ^ (-(((n + 2 : ℕ) : ℝ))) := by
      rw [← Real.rpow_add hφ_pos]
      congr 1; push_cast; ring
    have hsq_rpow : Real.goldenRatio ^ (2 : ℝ) = Real.goldenRatio + 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hφ_sq
    rw [h1, h2, hsq_rpow]
    ring
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold parryWeight
    simp only [h_last0, hlast, ↓reduceIte]
    simp only [List.length_append, List.length_singleton, hlen, Nat.add_sub_cancel]

/-- Exact Mass Conservation: the Parry weights of all Golden Mean words of length `n + 1` sum to `1`. -/
theorem parryWeight_sum_eq_one (n : ℕ) :
    ((goldenWordsAux n).map parryWeight).sum = 1 := by
  induction n with
  | zero =>
    simp [goldenWordsAux, parryWeight]
  | succ n ih =>
    dsimp [goldenWordsAux]
    have h_flatMap : ∀ (l : List (List ℕ)) (f : List ℕ → List (List ℕ)),
        ((l.flatMap f).map parryWeight).sum = (l.map (fun u => ((f u).map parryWeight).sum)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a as ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
    rw [h_flatMap]
    have h_congr : (goldenWordsAux n).map (fun u =>
        (((if u.getLast? = some 0 then [u ++ [0], u ++ [1]] else [u ++ [0]]).map parryWeight).sum)) =
        (goldenWordsAux n).map parryWeight := by
      apply List.map_congr_left
      intro u hu
      exact parryWeight_split u n (goldenWordsAux_len n u hu)
    rw [h_congr, ih]

/-- Prefix Mass Conservation: for `k ≤ n` and any fixed word `v` of length `k + 1`,
the Parry weights of all extensions `w ∈ goldenWordsAux n` with `w.take (k + 1) = v` sum to
at most `parryWeight v`. -/
theorem parryWeight_filter_take_le {k n : ℕ} (hkn : k ≤ n) (v : List ℕ) :
    (((goldenWordsAux n).filter (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum ≤
      parryWeight v := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    dsimp [goldenWordsAux]
    by_cases hv : [0] = v
    · subst hv; simp
    · simp [hv, (parryWeight_pos v).le]
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h
      have h_filt : (goldenWordsAux (n + 1)).filter
          (fun w => decide (w.take (n + 1 + 1) = v)) =
          (goldenWordsAux (n + 1)).filter (fun w => decide (w = v)) := by
        apply List.filter_congr
        intro w hw
        have hlen := goldenWordsAux_len (n + 1) w hw
        rw [List.take_of_length_le (by omega)]
      rw [h_filt]
      have hnd := goldenWordsAux_nodup (n + 1)
      have h_sub : ∀ (l : List (List ℕ)), l.Nodup →
          ((l.filter (fun w => decide (w = v))).map parryWeight).sum ≤ parryWeight v := by
        intro l hl
        induction l with
        | nil => simp [(parryWeight_pos v).le]
        | cons a as ihl =>
          cases hl with
          | cons hnot hnd' =>
            by_cases hav : a = v
            · subst hav
              have h_emp : as.filter (fun w => decide (w = a)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx
                simp only [decide_eq_true_eq]
                exact fun hxa => hnot x hx hxa.symm
              simp [h_emp]
            · simp [hav, ihl hnd']
      exact h_sub (goldenWordsAux (n + 1)) hnd
    · have hkn' : k ≤ n := by omega
      dsimp [goldenWordsAux]
      have h_flatMap_filter : ∀ (l : List (List ℕ)) (f : List ℕ → List (List ℕ)) (p : List ℕ → Bool),
          (((l.flatMap f).filter p).map parryWeight).sum =
            (l.map (fun u => (((f u).filter p).map parryWeight).sum)).sum := by
        intro l f p
        induction l with
        | nil => simp
        | cons a as ihl =>
          simp [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ihl]
      rw [h_flatMap_filter]
      have h_step : ((goldenWordsAux n).map (fun u =>
          ((((if u.getLast? = some 0 then [u ++ [0], u ++ [1]] else [u ++ [0]]).filter
            (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum))).sum =
          (((goldenWordsAux n).filter (fun u => decide (u.take (k + 1) = v))).map parryWeight).sum := by
        have h_gen : ∀ (l : List (List ℕ)), (∀ u ∈ l, u.length = n + 1) →
            (l.map (fun u =>
              ((((if u.getLast? = some 0 then [u ++ [0], u ++ [1]] else [u ++ [0]]).filter
                (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum))).sum =
            ((l.filter (fun u => decide (u.take (k + 1) = v))).map parryWeight).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons u us ihl =>
            have hu_len := hl u (by simp)
            have hus := ihl (fun a ha => hl a (by simp [ha]))
            have ht0 : (u ++ [0]).take (k + 1) = u.take (k + 1) :=
              List.take_append_of_le_length (by omega)
            have ht1 : (u ++ [1]).take (k + 1) = u.take (k + 1) :=
              List.take_append_of_le_length (by omega)
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases huv : u.take (k + 1) = v
            · have hsplit := parryWeight_split u n hu_len
              simp only [huv, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [← hus]
              congr 1
              split_ifs at hsplit ⊢
              · simp [ht0, ht1, huv] at hsplit ⊢; exact hsplit
              · simp [ht0, huv] at hsplit ⊢; exact hsplit
            · simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [← hus]
              have hzero : (((if u.getLast? = some 0 then [u ++ [0], u ++ [1]] else [u ++ [0]]).filter
                  (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum = 0 := by
                split_ifs <;> simp [ht0, ht1, huv]
              rw [hzero, zero_add]
        exact h_gen (goldenWordsAux n) (goldenWordsAux_len n)
      rw [h_step]
      exact ih hkn'

/-! ## 3. Middle-Thirds Cylinder Separation & Compact Golden Cantor Set -/

private lemma cylinderBase_even (w : List ℕ) : 2 ∣ cylinderBase w := by
  unfold cylinderBase
  induction w with
  | nil => simp [evalDigits3]
  | cons z zs ih =>
    simp only [List.map_cons, evalDigits3]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right 2 z) _) ih

/-- Middle-Thirds Separation: distinct binary words of equal length `L` have cylinder intervals
separated by distance at least `3^(-L)`. -/
theorem dist_ge_of_ne_cylinder {w1 w2 : List ℕ}
    (hlen : w1.length = w2.length)
    (hb1 : ∀ z ∈ w1, z ≤ 1) (hb2 : ∀ z ∈ w2, z ≤ 1)
    (hne : w1 ≠ w2)
    {x y : ℝ} (hx : x ∈ realCylinderInterval w1) (hy : y ∈ realCylinderInterval w2) :
    (3 : ℝ) ^ (-(w1.length : ℝ)) ≤ dist x y := by
  have hbase_ne : cylinderBase w1 ≠ cylinderBase w2 := fun h =>
    hne (cylinderBase_injective w1 w2 hlen hb1 hb2 h)
  rcases cylinderBase_even w1 with ⟨k1, hk1⟩
  rcases cylinderBase_even w2 with ⟨k2, hk2⟩
  have hk_ne : k1 ≠ k2 := fun h => hbase_ne (by omega)
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ w1.length := by positivity
  have hpow : (3 : ℝ) ^ (-(w1.length : ℝ)) = 1 / (3 : ℝ) ^ w1.length := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hbase1 : realCylinderBase w1 = (cylinderBase w1 : ℝ) / (3 : ℝ) ^ w1.length := rfl
  have hbase2 : realCylinderBase w2 = (cylinderBase w2 : ℝ) / (3 : ℝ) ^ w1.length := by
    unfold realCylinderBase; rw [← hlen]
  rw [Real.dist_eq, hpow]
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  rw [hbase1] at hx1 hx2
  rw [hpow] at hx2
  rw [hbase2] at hy1 hy2
  rw [← hlen, hpow] at hy2
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hgap : (cylinderBase w1 : ℝ) + 2 ≤ (cylinderBase w2 : ℝ) := by
      have : cylinderBase w1 + 2 ≤ cylinderBase w2 := by omega
      exact_mod_cast this
    have hdiff : 1 / (3 : ℝ) ^ w1.length ≤ y - x := by
      have h1 : ((cylinderBase w1 : ℝ) + 1) / (3 : ℝ) ^ w1.length + 1 / (3 : ℝ) ^ w1.length ≤
          (cylinderBase w2 : ℝ) / (3 : ℝ) ^ w1.length := by
        rw [← add_div, div_le_div_iff_of_pos_right h3_pos]
        linarith
      have h2 : x ≤ ((cylinderBase w1 : ℝ) + 1) / (3 : ℝ) ^ w1.length := by
        rw [add_div]; exact hx2
      linarith
    exact le_trans hdiff (by rw [abs_sub_comm]; exact le_abs_self (y - x))
  · have hgap : (cylinderBase w2 : ℝ) + 2 ≤ (cylinderBase w1 : ℝ) := by
      have : cylinderBase w2 + 2 ≤ cylinderBase w1 := by omega
      exact_mod_cast this
    have hdiff : 1 / (3 : ℝ) ^ w1.length ≤ x - y := by
      have h1 : ((cylinderBase w2 : ℝ) + 1) / (3 : ℝ) ^ w1.length + 1 / (3 : ℝ) ^ w1.length ≤
          (cylinderBase w1 : ℝ) / (3 : ℝ) ^ w1.length := by
        rw [← add_div, div_le_div_iff_of_pos_right h3_pos]
        linarith
      have h2 : y ≤ ((cylinderBase w2 : ℝ) + 1) / (3 : ℝ) ^ w1.length := by
        rw [add_div]; exact hy2
      linarith
    exact le_trans hdiff (le_abs_self (x - y))

/-- The Golden Mean Shift Cantor subset `G ⊆ C(1, 4)`, defined directly as the nested
intersection of finite unions of Golden Mean cylinder intervals. -/
noncomputable def GoldenCantorSet : Set ℝ :=
  ⋂ n : ℕ, ⋃ w ∈ goldenWordsAux n, realCylinderInterval w

theorem isCompact_goldenCantorSet : IsCompact GoldenCantorSet := by
  have h_closed : IsClosed GoldenCantorSet := by
    apply isClosed_iInter
    intro n
    have hfin : (Set.Finite {w : List ℕ | w ∈ goldenWordsAux n}) := List.finite_toSet _
    exact hfin.isClosed_biUnion (fun w _ => isClosed_Icc)
  have h_sub : GoldenCantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hx0 := Set.mem_iInter.mp hx 0
    rw [Set.mem_iUnion₂] at hx0
    rcases hx0 with ⟨w, hw, hxw⟩
    simp [goldenWordsAux] at hw
    subst hw
    rcases hxw with ⟨h1, h2⟩
    have hb0 : realCylinderBase [0] = 0 := by simp [realCylinderBase, cylinderBase, evalDigits3]
    rw [hb0] at h1 h2
    have h3 : (3 : ℝ) ^ (-(([0] : List ℕ).length : ℝ)) ≤ 1 := by
      simp only [List.length_singleton, Nat.cast_one, Real.rpow_neg_one]
      norm_num
    exact ⟨h1, by linarith⟩
  exact isCompact_Icc.of_isClosed_subset h_closed h_sub

private lemma realCylinderBase_append_zero (w : List ℕ) :
    realCylinderBase (w ++ [0]) = realCylinderBase w := by
  unfold realCylinderBase cylinderBase
  have h_map : (w ++ [0]).map (fun z => 2 * z) = w.map (fun z => 2 * z) ++ [0] := by simp
  rw [h_map]
  have h_eval : ∀ l : List ℕ, evalDigits3 (l ++ [0]) = 3 * evalDigits3 l := by
    intro l
    induction l with
    | nil => simp [evalDigits3]
    | cons a as ih =>
      simp only [List.cons_append, evalDigits3, ih, List.length_append, List.length_singleton]
      rw [pow_succ]; ring
  rw [h_eval, List.length_append, List.length_singleton, pow_succ]
  push_cast
  field_simp

private lemma realCylinderBase_append_replicate_zero (w : List ℕ) (k : ℕ) :
    realCylinderBase (w ++ List.replicate k 0) = realCylinderBase w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, realCylinderBase_append_zero, ih]

private lemma realCylinderBase_mem_take_interval (w : List ℕ) (hb : ∀ z ∈ w, z ≤ 1)
    {m : ℕ} (hm : m ≤ w.length) :
    realCylinderBase w ∈ realCylinderInterval (w.take m) := by
  have hsplit : w = w.take m ++ w.drop m := (List.take_append_drop m w).symm
  have hlen_take : (w.take m).length = m := List.length_take_of_le hm
  have hlen_drop : (w.drop m).length = w.length - m := List.length_drop
  have h_eval : evalDigits3 (w.map (fun z => 2 * z)) =
      evalDigits3 ((w.take m).map (fun z => 2 * z)) * 3 ^ (w.length - m) +
        evalDigits3 ((w.drop m).map (fun z => 2 * z)) := by
    conv_lhs => rw [hsplit, List.map_append]
    have h_app : ∀ (l1 l2 : List ℕ),
        evalDigits3 (l1 ++ l2) = evalDigits3 l1 * 3 ^ l2.length + evalDigits3 l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [evalDigits3]
      | cons a as ih =>
        simp only [List.cons_append, evalDigits3, ih, List.length_append]
        rw [pow_add]; ring
    rw [h_app, List.length_map, hlen_drop]
  have hdrop_bin : ∀ z ∈ w.drop m, z ≤ 1 := fun z hz => hb z (List.mem_of_mem_drop hz)
  have hdrop_lt : cylinderBase (w.drop m) < 3 ^ (w.length - m) := by
    have := cylinderBase_lt_pow3 (w.drop m) hdrop_bin
    rwa [hlen_drop] at this
  unfold realCylinderInterval
  have h3w_pos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hpow_w : (3 : ℝ) ^ (-(w.length : ℝ)) = 1 / (3 : ℝ) ^ w.length := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hpow_m : (3 : ℝ) ^ (-((w.take m).length : ℝ)) = 1 / (3 : ℝ) ^ m := by
    rw [hlen_take, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hpow_split : (3 : ℝ) ^ w.length = (3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hB_eq : (cylinderBase w : ℝ) =
      (cylinderBase (w.take m) : ℝ) * (3 : ℝ) ^ (w.length - m) + (cylinderBase (w.drop m) : ℝ) := by
    unfold cylinderBase; exact_mod_cast h_eval
  have hdrop_le : (cylinderBase (w.drop m) : ℝ) ≤ (3 : ℝ) ^ (w.length - m) := by
    exact_mod_cast hdrop_lt.le
  have hdrop_nonneg : (0 : ℝ) ≤ (cylinderBase (w.drop m) : ℝ) := Nat.cast_nonneg _
  have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ (w.length - m) := by positivity
  unfold realCylinderBase
  rw [hpow_m, hlen_take, hB_eq, hpow_split]
  constructor
  · have h1 : (cylinderBase (w.take m) : ℝ) / (3 : ℝ) ^ m =
        ((cylinderBase (w.take m) : ℝ) * (3 : ℝ) ^ (w.length - m)) /
          ((3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m)) := by
      field_simp
    rw [h1, div_le_div_iff_of_pos_right (mul_pos h3m_pos h3d_pos)]
    linarith
  · have h2 : (cylinderBase (w.take m) : ℝ) / (3 : ℝ) ^ m + 1 / (3 : ℝ) ^ m =
        ((cylinderBase (w.take m) : ℝ) * (3 : ℝ) ^ (w.length - m) + (3 : ℝ) ^ (w.length - m)) /
          ((3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m)) := by
      field_simp
    rw [h2, div_le_div_iff_of_pos_right (mul_pos h3m_pos h3d_pos)]
    linarith

/-- Every Golden Mean word `w ∈ goldenWordsAux n` has its left endpoint `realCylinderBase w`
inside `GoldenCantorSet`. -/
theorem realCylinderBase_mem_goldenCantorSet {n : ℕ} {w : List ℕ} (hw : w ∈ goldenWordsAux n) :
    realCylinderBase w ∈ GoldenCantorSet := by
  rw [GoldenCantorSet, Set.mem_iInter]
  intro m
  rw [Set.mem_iUnion₂]
  have hw_len := goldenWordsAux_len n w hw
  have hw_bin := goldenWordsAux_bin n w hw
  by_cases hmn : m ≤ n
  · refine ⟨w.take (m + 1), goldenWordsAux_take_mem hmn w hw, ?_⟩
    exact realCylinderBase_mem_take_interval w hw_bin (by omega)
  · have hnm : n ≤ m := by omega
    let k := m - n
    have hmk : n + k = m := by omega
    have hw_ext : w ++ List.replicate k 0 ∈ goldenWordsAux m := by
      rw [← hmk]; exact goldenWordsAux_append_zeros k w hw
    refine ⟨w ++ List.replicate k 0, hw_ext, ?_⟩
    rw [← realCylinderBase_append_replicate_zero w k]
    unfold realCylinderInterval
    exact ⟨le_rfl, by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-((w ++ List.replicate k 0).length : ℝ))]⟩

/-- `GoldenCantorSet` is a subset of `CantorMultiplierSet multiplierFour`. -/
theorem goldenCantorSet_subset_multiplierFour :
    GoldenCantorSet ⊆ CantorMultiplierSet multiplierFour := by
  intro x hx
  -- Choose the unique word w_n ∈ goldenWordsAux n containing x at each scale n.
  have hex : ∀ n : ℕ, ∃ w ∈ goldenWordsAux n, x ∈ realCylinderInterval w := by
    intro n
    have hxn := Set.mem_iInter.mp hx n
    simpa only [Set.mem_iUnion, exists_prop] using hxn
  choose w hw_mem hxw using hex
  -- Consistency: (w (n + 1)).take (n + 1) = w n, by middle-thirds separation!
  have hcons : ∀ n : ℕ, (w (n + 1)).take (n + 1) = w n := by
    intro n
    have h_take_mem : (w (n + 1)).take (n + 1) ∈ goldenWordsAux n :=
      goldenWordsAux_take_mem (Nat.le_succ n) (w (n + 1)) (hw_mem (n + 1))
    have h_take_len : ((w (n + 1)).take (n + 1)).length = (w n).length := by
      rw [goldenWordsAux_len n _ h_take_mem, goldenWordsAux_len n _ (hw_mem n)]
    have hx_take : x ∈ realCylinderInterval ((w (n + 1)).take (n + 1)) := by
      have hlen1 : (w (n + 1)).length = n + 2 := goldenWordsAux_len (n + 1) _ (hw_mem (n + 1))
      have hsub : realCylinderInterval (w (n + 1)) ⊆ realCylinderInterval ((w (n + 1)).take (n + 1)) := by
        intro y hy
        have hbase_mem := realCylinderBase_mem_take_interval (w (n + 1))
          (goldenWordsAux_bin (n + 1) _ (hw_mem (n + 1))) (m := n + 1) (by omega)
        -- Left endpoint is ≥ take's left endpoint; right endpoint is ≤ take's right endpoint
        rcases hy with ⟨hy1, hy2⟩
        rcases hbase_mem with ⟨hb1, _⟩
        refine ⟨le_trans hb1 hy1, ?_⟩
        have h_eval : evalDigits3 ((w (n + 1)).map (fun z => 2 * z)) =
            evalDigits3 (((w (n + 1)).take (n + 1)).map (fun z => 2 * z)) * 3 +
              evalDigits3 (((w (n + 1)).drop (n + 1)).map (fun z => 2 * z)) := by
          have hsp : w (n + 1) = (w (n + 1)).take (n + 1) ++ (w (n + 1)).drop (n + 1) :=
            (List.take_append_drop (n + 1) (w (n + 1))).symm
          conv_lhs => rw [hsp, List.map_append]
          have h_app : ∀ (l1 l2 : List ℕ),
              evalDigits3 (l1 ++ l2) = evalDigits3 l1 * 3 ^ l2.length + evalDigits3 l2 := by
            intro l1 l2
            induction l1 with
            | nil => simp [evalDigits3]
            | cons a as ih =>
              simp only [List.cons_append, evalDigits3, ih, List.length_append]
              rw [pow_add]; ring
          rw [h_app, List.length_map, List.length_drop, hlen1]
          simp
        have hdrop_len : ((w (n + 1)).drop (n + 1)).length = 1 := by
          rw [List.length_drop, hlen1]; omega
        have hdrop_le2 : cylinderBase ((w (n + 1)).drop (n + 1)) ≤ 2 := by
          have hlt := cylinderBase_lt_pow3 ((w (n + 1)).drop (n + 1))
            (fun z hz => goldenWordsAux_bin (n + 1) _ (hw_mem (n + 1)) z (List.mem_of_mem_drop hz))
          rw [hdrop_len] at hlt
          omega
        have h_nat : cylinderBase (w (n + 1)) + 1 ≤
            (cylinderBase ((w (n + 1)).take (n + 1)) + 1) * 3 := by
          unfold cylinderBase at hdrop_le2 ⊢
          omega
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (n + 2) := by positivity
        have h_real : ((cylinderBase (w (n + 1)) : ℝ) + 1) / (3 : ℝ) ^ (n + 2) ≤
            ((cylinderBase ((w (n + 1)).take (n + 1)) : ℝ) + 1) / (3 : ℝ) ^ (n + 1) := by
          have hcast : (cylinderBase (w (n + 1)) : ℝ) + 1 ≤
              ((cylinderBase ((w (n + 1)).take (n + 1)) : ℝ) + 1) * 3 := by
            exact_mod_cast h_nat
          rw [div_le_div_iff₀ h3_pos (by positivity)]
          rw [show (3 : ℝ) ^ (n + 2) = (3 : ℝ) ^ (n + 1) * 3 by rw [pow_succ]]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (n + 1)]
        have hlen_t : ((w (n + 1)).take (n + 1)).length = n + 1 := List.length_take_of_le (by omega)
        have hR1 : realCylinderBase (w (n + 1)) + (3 : ℝ) ^ (-((w (n + 1)).length : ℝ)) =
            ((cylinderBase (w (n + 1)) : ℝ) + 1) / (3 : ℝ) ^ (n + 2) := by
          unfold realCylinderBase
          rw [hlen1, Real.rpow_neg (by norm_num), Real.rpow_natCast]
          ring
        have hR2 : realCylinderBase ((w (n + 1)).take (n + 1)) +
            (3 : ℝ) ^ (-(((w (n + 1)).take (n + 1)).length : ℝ)) =
            ((cylinderBase ((w (n + 1)).take (n + 1)) : ℝ) + 1) / (3 : ℝ) ^ (n + 1) := by
          unfold realCylinderBase
          rw [hlen_t, Real.rpow_neg (by norm_num), Real.rpow_natCast]
          ring
        rw [hR1] at hy2
        rw [hR2]
        exact le_trans hy2 h_real
      exact hsub (hxw (n + 1))
    by_contra hne
    have hsep := dist_ge_of_ne_cylinder h_take_len
      (goldenWordsAux_bin n _ h_take_mem) (goldenWordsAux_bin n _ (hw_mem n))
      hne hx_take (hxw n)
    rw [dist_self] at hsep
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-(((w (n + 1)).take (n + 1)).length : ℝ))]
  -- Extract the consistent binary stream z : ℕ → ℕ
  let z : ℕ → ℕ := fun n => (w n).getD n 0
  have hw_eq_range : ∀ n : ℕ, w n = (List.range (n + 1)).map z := by
    intro n
    induction n with
    | zero =>
      have hlen := goldenWordsAux_len 0 (w 0) (hw_mem 0)
      cases h0 : w 0 with
      | nil => simp [h0] at hlen
      | cons a as =>
        simp [h0] at hlen
        subst hlen
        simp [z, h0]
    | succ n ih =>
      have hlen := goldenWordsAux_len (n + 1) (w (n + 1)) (hw_mem (n + 1))
      have hsp : w (n + 1) = (w (n + 1)).take (n + 1) ++ [(w (n + 1)).getD (n + 1) 0] := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          by_cases hlt : i < n + 1
          · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
          · have hi_eq : i = n + 1 := by omega
            subst hi_eq
            rw [List.getElem_append_right (by simp [hlen])]
            simp [List.getD_eq_getElem?_getD, hlen]
      rw [hsp, hcons n, ih]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
  have hz_bin : ∀ n, z n ≤ 1 := by
    intro n
    have hlen := goldenWordsAux_len n (w n) (hw_mem n)
    have hmem : z n ∈ w n := by
      dsimp [z]
      have hlt : n < (w n).length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact goldenWordsAux_bin n (w n) (hw_mem n) _ hmem
  have hz0 : z 0 = 0 := by
    have := goldenWordsAux_head 0 (w 0) (hw_mem 0)
    have hlen := goldenWordsAux_len 0 (w 0) (hw_mem 0)
    cases h0 : w 0 with
    | nil => simp [h0] at hlen
    | cons a as =>
      simp [h0] at this
      simp [z, h0, this]
  have hz_adj : ∀ n, z n + z (n + 1) ≤ 1 := by
    intro n
    have h1 := goldenWordsAux_no_adj_one (n + 1) (w (n + 1)) (hw_mem (n + 1)) n
      (by rw [goldenWordsAux_len (n + 1) _ (hw_mem (n + 1))]; omega)
    rw [hw_eq_range (n + 1)] at h1
    have hget : ∀ k, k < n + 2 → ((List.range (n + 2)).map z).getD k 0 = z k := by
      intro k hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : k < ((List.range (n + 2)).map z).length)]
    rwa [hget n (by omega), hget (n + 1) (by omega)] at h1
  have hx_coding : RealCodingCorrespondence z x := by
    refine ⟨hz_bin, ?_⟩
    intro L
    cases L with
    | zero =>
      have hx0 := hxw 0
      rcases hx0 with ⟨h1, h2⟩
      have h0 : w 0 = [0] := by have := hw_mem 0; simp [goldenWordsAux] at this; exact this
      rw [h0] at h1 h2
      have hb0 : realCylinderBase [0] = 0 := by simp [realCylinderBase, cylinderBase, evalDigits3]
      rw [hb0] at h1 h2
      simp only [List.range_zero, List.map_nil, Nat.cast_zero, neg_zero, Real.rpow_zero]
      have hbnil : realCylinderBase [] = 0 := by simp [realCylinderBase, cylinderBase, evalDigits3]
      rw [hbnil, sub_zero, abs_of_nonneg h1]
      have h3 : (3 : ℝ) ^ (-(([0] : List ℕ).length : ℝ)) ≤ 1 := by
        simp only [List.length_singleton, Nat.cast_one, Real.rpow_neg_one]; norm_num
      linarith
    | succ L =>
      have hL := hxw L
      rw [hw_eq_range L] at hL
      rcases hL with ⟨h1, h2⟩
      have hlen : ((List.range (L + 1)).map z).length = L + 1 := by simp
      rw [hlen] at h2
      rw [abs_le]
      constructor
      · linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-((L + 1 : ℕ) : ℝ))]
      · linarith
  -- Now show 4 * x ∈ RealCantorSet using d n = z n + z (n + 1)
  have hx_cantor : x ∈ RealCantorSet := ⟨z, hx_coding⟩
  let d : ℕ → ℕ := fun n => z n + z (n + 1)
  have hd_bin : ∀ n, d n ≤ 1 := hz_adj
  -- Key algebraic identity: evalDigits3 (d|_K) = 4 * evalDigits3 (z|_K) + z K
  have h_eval_d : ∀ K : ℕ,
      evalDigits3 ((List.range K).map d) = 4 * evalDigits3 ((List.range K).map z) + z K := by
    intro K
    induction K with
    | zero => simp [evalDigits3, hz0]
    | succ K ih =>
      have h_succ : ∀ (f : ℕ → ℕ),
          evalDigits3 ((List.range (K + 1)).map f) =
            3 * evalDigits3 ((List.range K).map f) + f K := by
        intro f
        rw [List.range_succ, List.map_append, List.map_singleton]
        have h_app : ∀ (l : List ℕ) (a : ℕ), evalDigits3 (l ++ [a]) = 3 * evalDigits3 l + a := by
          intro l a
          induction l with
          | nil => simp [evalDigits3]
          | cons b bs ihl =>
            simp only [List.cons_append, evalDigits3, ihl, List.length_append, List.length_singleton]
            rw [pow_succ]; ring
        exact h_app _ _
      rw [h_succ d, h_succ z, ih]
      dsimp [d]
      ring
  have h4x_cantor : ((multiplierFour.val : ℝ) * x) ∈ RealCantorSet := by
    have hM4 : (multiplierFour.val : ℝ) = 4 := by
      have : multiplierFour.val = 4 := by decide
      exact_mod_cast this
    rw [hM4]
    refine ⟨d, hd_bin, ?_⟩
    intro L
    -- Bound |4 * x - realCylinderBase (d|_L)| ≤ 3^(-L) by comparing at depth L + K as K → ∞
    have h_forall_K : ∀ K : ℕ,
        |4 * x - realCylinderBase ((List.range L).map d)| ≤
          (3 : ℝ) ^ (-(L : ℝ)) + 6 * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := by
      intro K
      have h_d_eq : realCylinderBase ((List.range (L + K)).map d) =
          4 * realCylinderBase ((List.range (L + K)).map z) +
            (2 * (z (L + K) : ℝ)) * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := by
        unfold realCylinderBase cylinderBase
        have h2 : ∀ (f : ℕ → ℕ) (N : ℕ),
            evalDigits3 (((List.range N).map f).map (fun a => 2 * a)) =
              2 * evalDigits3 ((List.range N).map f) := by
          intro f N
          have hgen : ∀ l : List ℕ, evalDigits3 (l.map (fun a => 2 * a)) = 2 * evalDigits3 l := by
            intro l
            induction l with
            | nil => simp [evalDigits3]
            | cons a as ihl => simp only [List.map_cons, evalDigits3, List.length_map, ihl]; ring
          exact hgen _
        rw [h2 d (L + K), h2 z (L + K), h_eval_d (L + K)]
        simp only [List.length_map, List.length_range]
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        push_cast
        ring
      have h_d_diff : 0 ≤ realCylinderBase ((List.range (L + K)).map d) -
          realCylinderBase ((List.range L).map d) ∧
          realCylinderBase ((List.range (L + K)).map d) -
            realCylinderBase ((List.range L).map d) ≤ (3 : ℝ) ^ (-(L : ℝ)) := by
        have htake : ((List.range (L + K)).map d).take L = (List.range L).map d := by
          rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
        have hmem := realCylinderBase_mem_take_interval ((List.range (L + K)).map d)
          (fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨i, _, rfl⟩; exact hd_bin i)
          (m := L) (by simp)
        rw [htake] at hmem
        rcases hmem with ⟨h1, h2⟩
        simp only [List.length_map, List.length_range] at h2
        exact ⟨by linarith, by linarith⟩
      have hx_LK := hx_coding.2 (L + K)
      have hz_le1 : (z (L + K) : ℝ) ≤ 1 := by exact_mod_cast hz_bin (L + K)
      have hz_nonneg : (0 : ℝ) ≤ (z (L + K) : ℝ) := Nat.cast_nonneg _
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      rw [abs_le] at hx_LK ⊢
      constructor <;> nlinarith [h_d_eq, h_d_diff.1, h_d_diff.2]
    by_contra hgt
    have hgt' : (3 : ℝ) ^ (-(L : ℝ)) < |4 * x - realCylinderBase ((List.range L).map d)| := lt_of_not_ge hgt
    let δ := |4 * x - realCylinderBase ((List.range L).map d)| - (3 : ℝ) ^ (-(L : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (6 / δ)
    have h3_ge : (K : ℝ) ≤ (3 : ℝ) ^ (L + K) := by
      have h1 : (K : ℝ) ≤ (3 : ℝ) ^ K := by
        clear hK
        induction K with
        | zero => norm_num
        | succ m ihm =>
          push_cast
          have hpow1 : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
      have h2 : (3 : ℝ) ^ K ≤ (3 : ℝ) ^ (L + K) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h6_lt : 6 * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) < δ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (L + K) := by positivity
      have h_gt : 6 / δ < (3 : ℝ) ^ (L + K) := lt_of_lt_of_le hK h3_ge
      rw [div_lt_iff₀ hδ] at h_gt
      rw [mul_inv_lt_iff₀ h3_pos]
      linarith
    linarith [h_forall_K K]
  exact ⟨hx_cantor, h4x_cantor⟩

/-! ## 4. Mass Distribution Lower Bound & Exact Golden Mean Dimension Theorem -/

/-- Exact identity `3 ^ (dim_growth φ) = φ`. -/
lemma three_rpow_dim_growth_goldenRatio :
    (3 : ℝ) ^ (dim_growth Real.goldenRatio) = Real.goldenRatio := by
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold dim_growth
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_div_cancel₀ _ hlog3_ne,
    Real.exp_log hφ_pos]

/-- For any set `U ⊆ ℝ` with `0 < diam U < 1/3`, the Parry weight of all Golden Mean words
of depth `N` whose left endpoints lie in `U` is bounded by `φ^2 * (diam U)^(log_3 φ)`. -/
private lemma parryWeight_subset_ball_le (N : ℕ) (U : Set ℝ) (δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 3)
    (h_diam : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ δ)
    (k : ℕ) (hk_le : k ≤ N)
    (hk_lower : (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) ≤ δ)
    (hk_upper : δ < (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))) :
    (((goldenWordsAux N).filter (fun w => @decide (realCylinderBase w ∈ U) (Classical.propDecidable _))).map
      parryWeight).sum ≤ Real.goldenRatio ^ 2 * δ ^ (dim_growth Real.goldenRatio) := by
  classical
  let s₀ := dim_growth Real.goldenRatio
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos hφ_gt) (Real.log_pos (by norm_num))
  -- Case split: either no word in goldenWordsAux N has its base in U, or some word w0 does.
  by_cases h_ex : ∃ w0 ∈ goldenWordsAux N, realCylinderBase w0 ∈ U
  · rcases h_ex with ⟨w0, hw0_mem, hw0_U⟩
    let v := w0.take (k + 1)
    have hv_mem : v ∈ goldenWordsAux k := goldenWordsAux_take_mem hk_le w0 hw0_mem
    have hv_len : v.length = k + 1 := goldenWordsAux_len k v hv_mem
    -- Every w ∈ goldenWordsAux N with realCylinderBase w ∈ U MUST satisfy w.take (k + 1) = v!
    have h_same_prefix : ∀ w ∈ goldenWordsAux N, realCylinderBase w ∈ U → w.take (k + 1) = v := by
      intro w hw_mem hw_U
      by_contra hne
      have hwt_mem : w.take (k + 1) ∈ goldenWordsAux k := goldenWordsAux_take_mem hk_le w hw_mem
      have hwt_len : (w.take (k + 1)).length = v.length := by
        rw [goldenWordsAux_len k _ hwt_mem, hv_len]
      have hx_in : realCylinderBase w ∈ realCylinderInterval (w.take (k + 1)) :=
        realCylinderBase_mem_take_interval w (goldenWordsAux_bin N w hw_mem)
          (by rw [goldenWordsAux_len N w hw_mem]; omega)
      have hy_in : realCylinderBase w0 ∈ realCylinderInterval v :=
        realCylinderBase_mem_take_interval w0 (goldenWordsAux_bin N w0 hw0_mem)
          (by rw [goldenWordsAux_len N w0 hw0_mem]; omega)
      have hsep := dist_ge_of_ne_cylinder hwt_len
        (goldenWordsAux_bin k _ hwt_mem) (goldenWordsAux_bin k _ hv_mem) hne hx_in hy_in
      rw [hwt_len, hv_len] at hsep
      have hdist := h_diam (realCylinderBase w) hw_U (realCylinderBase w0) hw0_U
      linarith
    -- Therefore the filter by `∈ U` is dominated by the filter by `w.take (k + 1) = v`
    have h_sum_le :
        (((goldenWordsAux N).filter (fun w => @decide (realCylinderBase w ∈ U) (Classical.propDecidable _))).map
          parryWeight).sum ≤
        (((goldenWordsAux N).filter (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum := by
      have h_gen : ∀ l : List (List ℕ),
          (∀ w ∈ l, realCylinderBase w ∈ U → w.take (k + 1) = v) →
          ((l.filter (fun w => @decide (realCylinderBase w ∈ U) (Classical.propDecidable _))).map parryWeight).sum ≤
          ((l.filter (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
          have iha := ihl (fun w hw => hl w (by simp [hw]))
          simp only [List.filter_cons]
          by_cases haU : realCylinderBase a ∈ U
          · have hav : a.take (k + 1) = v := hl a (by simp) haU
            simp [haU, hav, iha]
          · by_cases hav : a.take (k + 1) = v
            · simp [haU, hav]; linarith [parryWeight_pos a]
            · simp [haU, hav, iha]
      exact h_gen (goldenWordsAux N) h_same_prefix
    have h_mass : (((goldenWordsAux N).filter (fun w => decide (w.take (k + 1) = v))).map parryWeight).sum ≤
        Real.goldenRatio ^ (-(k : ℝ)) :=
      le_trans (parryWeight_filter_take_le hk_le v) (parryWeight_le_rpow v k hv_len)
    -- Convert φ^(-k) ≤ φ^2 * δ^s₀ using 3^(-(k+2)) ≤ δ and 3^s₀ = φ
    have h_rpow_eq : Real.goldenRatio ^ (-(k : ℝ)) =
        Real.goldenRatio ^ 2 * ((3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ s₀ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (-((k + 2 : ℕ) : ℝ)) * s₀ = s₀ * (-((k + 2 : ℕ) : ℝ)) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_dim_growth_goldenRatio,
        ← Real.rpow_natCast Real.goldenRatio 2, ← Real.rpow_add hφ_pos]
      congr 1; push_cast; ring
    have h_mono : ((3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ s₀ ≤ δ ^ s₀ :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hk_lower hs₀_pos.le
    calc (((goldenWordsAux N).filter (fun w => @decide (realCylinderBase w ∈ U) (Classical.propDecidable _))).map
            parryWeight).sum
        ≤ Real.goldenRatio ^ (-(k : ℝ)) := le_trans h_sum_le h_mass
      _ = Real.goldenRatio ^ 2 * ((3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) ^ s₀ := h_rpow_eq
      _ ≤ Real.goldenRatio ^ 2 * δ ^ s₀ := mul_le_mul_of_nonneg_left h_mono (by positivity)
  · have h_emp : (goldenWordsAux N).filter
        (fun w => @decide (realCylinderBase w ∈ U) (Classical.propDecidable _)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      simp only [decide_eq_true_eq]
      exact fun hU => h_ex ⟨w, hw, hU⟩
    rw [h_emp]
    simp only [List.map_nil, List.sum_nil]
    positivity

private lemma exists_scale_for_diam {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 3) :
    ∃ k : ℕ, (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) ≤ δ ∧ δ < (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
  -- Find the largest m ≥ 1 with δ < 3^(-m), then set k = m - 1.
  have h_ex : ∃ m : ℕ, (3 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) ≤ δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    refine ⟨m, ?_⟩
    have h3 : (m : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
      have h1 : (m : ℝ) ≤ (3 : ℝ) ^ m := by
        clear hm
        induction m with
        | zero => norm_num
        | succ n ih =>
          push_cast
          have hp : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
      have h2 : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hgt : 1 / δ < (3 : ℝ) ^ (m + 1) := lt_of_lt_of_le hm h3
    rw [div_lt_iff₀ hδ_pos] at hgt
    linarith
  classical
  let m0 := Nat.find h_ex
  have hm0_le : (3 : ℝ) ^ (-((m0 + 1 : ℕ) : ℝ)) ≤ δ := Nat.find_spec h_ex
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0
    have hm0_eq : m0 = 0 := by omega
    rw [hm0_eq] at hm0_le
    simp only [zero_add, Nat.cast_one, Real.rpow_neg_one] at hm0_le
    linarith
  refine ⟨m0 - 1, ?_, ?_⟩
  · have : m0 - 1 + 2 = m0 + 1 := by omega
    rw [this]; exact hm0_le
  · have hlt : m0 - 1 < m0 := by omega
    exact lt_of_not_ge (Nat.find_min h_ex hlt)

/-- Positive `log_3(φ)`-dimensional Hausdorff measure of `GoldenCantorSet`:
`μH[dim_growth φ] GoldenCantorSet ≥ ENNReal.ofReal (1 / (φ^2 * 4^(dim_growth φ))) > 0`. -/
theorem hausdorffMeasure_goldenCantorSet_pos :
    ENNReal.ofReal (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) ≤
      MeasureTheory.Measure.hausdorffMeasure (dim_growth Real.goldenRatio) GoldenCantorSet := by
  classical
  let s₀ := dim_growth Real.goldenRatio
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos hφ_gt) (Real.log_pos (by norm_num))
  have h4s_pos : (0 : ℝ) < (4 : ℝ) ^ s₀ := Real.rpow_pos_of_pos (by norm_num) s₀
  have hC_pos : (0 : ℝ) < Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ := by positivity
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 12)) (ENNReal.ofReal_pos.mpr (by norm_num)) ?_
  apply le_iInf; intro t
  apply le_iInf; intro ht_cover
  apply le_iInf; intro ht_diam
  let S : ENNReal := ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀
  change ENNReal.ofReal (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀)) ≤ S
  by_cases hS_top : S = ⊤
  · rw [hS_top]; exact le_top
  -- Show for every δ > 0 that 1 ≤ φ^2 * 4^s₀ * (S.toReal + δ)
  have h_forall_δ : ∀ δ : ℝ, 0 < δ →
      1 ≤ Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ * (S.toReal + δ) := by
    intro δ hδ_pos
    -- For each n, define an open ball U n containing t n with diameter ≤ 2*(diam(t n) + ε_n) < 1/3
    let ε : ℕ → ℝ := fun n => min (1 / 24) ((δ / (2 : ℝ) ^ (n + 1)) ^ (1 / s₀))
    have hε_pos : ∀ n, 0 < ε n := fun n =>
      lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hδ_pos (by positivity)) _)
    have hε_le : ∀ n, ε n ≤ 1 / 24 := fun n => min_le_left _ _
    have hε_rpow : ∀ n, (ε n) ^ s₀ ≤ δ / (2 : ℝ) ^ (n + 1) := by
      intro n
      calc (ε n) ^ s₀
          ≤ ((δ / (2 : ℝ) ^ (n + 1)) ^ (1 / s₀)) ^ s₀ :=
            Real.rpow_le_rpow (hε_pos n).le (min_le_right _ _) hs₀_pos.le
        _ = δ / (2 : ℝ) ^ (n + 1) := by
            rw [← Real.rpow_mul (div_pos hδ_pos (by positivity)).le, one_div_mul_cancel hs₀_pos.ne',
              Real.rpow_one]
    let rad : ℕ → ℝ := fun n => (Metric.ediam (t n)).toReal + ε n
    have hrad_pos : ∀ n, 0 < rad n := fun n => add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (hε_pos n)
    have hdiam_le : ∀ n, (Metric.ediam (t n)).toReal ≤ 1 / 12 := by
      intro n
      have h1 := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (ht_diam n)
      rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 12)] at h1
    have h2rad_lt : ∀ n, 2 * rad n < 1 / 3 := by
      intro n
      dsimp [rad]
      linarith [hdiam_le n, hε_le n]
    let U : ℕ → Set ℝ := fun n =>
      if h : (t n).Nonempty then Metric.ball h.some (rad n) else ∅
    have hU_open : ∀ n, IsOpen (U n) := by
      intro n; dsimp [U]; split_ifs; exact Metric.isOpen_ball; exact isOpen_empty
    have ht_sub_U : ∀ n, t n ⊆ U n := by
      intro n x hx
      have hne : (t n).Nonempty := ⟨x, hx⟩
      have hU_eq : U n = Metric.ball hne.some (rad n) := by simp [U, hne]
      rw [hU_eq, Metric.mem_ball]
      have hdist_le : dist x hne.some ≤ (Metric.ediam (t n)).toReal := by
        have h_ed : edist x hne.some ≤ Metric.ediam (t n) := Metric.edist_le_ediam_of_mem hx hne.some_mem
        have h_ne_top : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n)
        rw [edist_dist] at h_ed
        have h1 := ENNReal.toReal_mono h_ne_top h_ed
        rwa [ENNReal.toReal_ofReal dist_nonneg] at h1
      dsimp [rad]
      linarith [hε_pos n]
    have hG_cover : GoldenCantorSet ⊆ ⋃ n, U n :=
      Set.Subset.trans ht_cover (Set.iUnion_mono ht_sub_U)
    obtain ⟨F, hF_cover⟩ := isCompact_goldenCantorSet.elim_finite_subcover U hU_open hG_cover
    -- Choose scale k_n for each n ∈ F
    have hk_ex : ∀ n : ℕ, ∃ k : ℕ,
        (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) ≤ 2 * rad n ∧ 2 * rad n < (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) :=
      fun n => exists_scale_for_diam (by linarith [hrad_pos n]) (h2rad_lt n)
    choose k hk_lower hk_upper using hk_ex
    let N : ℕ := F.sup k
    -- Every w ∈ goldenWordsAux N has realCylinderBase w ∈ U n for some n ∈ F
    have hw_cov : ∀ w ∈ goldenWordsAux N, ∃ n ∈ F, realCylinderBase w ∈ U n := by
      intro w hw
      have hmem := hF_cover (realCylinderBase_mem_goldenCantorSet hw)
      simpa only [Set.mem_iUnion, exists_prop] using hmem
    -- Sum of parryWeight over goldenWordsAux N is ≤ ∑ n ∈ F, sum over w with base ∈ U n
    have h_union_le :
        ((goldenWordsAux N).map parryWeight).sum ≤
          ∑ n ∈ F, (((goldenWordsAux N).filter
            (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum := by
      have h_gen : ∀ l : List (List ℕ),
          (∀ w ∈ l, ∃ n ∈ F, realCylinderBase w ∈ U n) →
          (l.map parryWeight).sum ≤
            ∑ n ∈ F, ((l.filter (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map
              parryWeight).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
          have iha := ihl (fun w hw => hl w (by simp [hw]))
          rcases hl a (by simp) with ⟨n0, hn0_F, ha_U⟩
          simp only [List.map_cons, List.sum_cons]
          have h_split : ∑ n ∈ F, (((a :: as).filter
              (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum =
              (∑ n ∈ F, (if realCylinderBase a ∈ U n then parryWeight a else 0)) +
              (∑ n ∈ F, ((as.filter
                (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro n _
            simp only [List.filter_cons]
            by_cases h : realCylinderBase a ∈ U n
            · simp [h]
            · simp [h]
          rw [h_split]
          have ha_le : parryWeight a ≤ ∑ n ∈ F, (if realCylinderBase a ∈ U n then parryWeight a else 0) := by
            have := Finset.single_le_sum (f := fun n => if realCylinderBase a ∈ U n then parryWeight a else 0)
              (fun n _ => by split_ifs; exact (parryWeight_pos a).le; exact le_rfl) hn0_F
            simpa [ha_U] using this
          linarith
      exact h_gen (goldenWordsAux N) hw_cov
    -- Bound each term n ∈ F using parryWeight_subset_ball_le
    have h_each_le : ∀ n ∈ F,
        (((goldenWordsAux N).filter
          (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum ≤
          Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ *
            ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal + δ / (2 : ℝ) ^ (n + 1)) := by
      intro n hn
      by_cases hne : (t n).Nonempty
      · have hU_diam : ∀ a ∈ U n, ∀ b ∈ U n, dist a b ≤ 2 * rad n := by
          intro a ha b hb
          have hU_eq : U n = Metric.ball hne.some (rad n) := by simp [U, hne]
          rw [hU_eq, Metric.mem_ball] at ha hb
          calc dist a b ≤ dist a hne.some + dist hne.some b := dist_triangle a hne.some b
            _ = dist a hne.some + dist b hne.some := by rw [dist_comm hne.some b]
            _ ≤ rad n + rad n := by linarith
            _ = 2 * rad n := by ring
        have hstep := parryWeight_subset_ball_le N (U n) (2 * rad n)
          (by linarith [hrad_pos n]) (h2rad_lt n) hU_diam (k n) (Finset.le_sup hn) (hk_lower n) (hk_upper n)
        -- Bound (2 * rad n)^s₀ ≤ 4^s₀ * ((ediam (t n)).toReal^s₀ + (ε n)^s₀)
        have h_pow_bound : (2 * rad n) ^ s₀ ≤
            (4 : ℝ) ^ s₀ * ((Metric.ediam (t n)).toReal ^ s₀ + (ε n) ^ s₀) := by
          have ha_nn : (0 : ℝ) ≤ (Metric.ediam (t n)).toReal := ENNReal.toReal_nonneg
          have hb_nn : (0 : ℝ) ≤ ε n := (hε_pos n).le
          have hmax : 2 * rad n ≤ 4 * max (Metric.ediam (t n)).toReal (ε n) := by
            dsimp [rad]
            have h1 := le_max_left (Metric.ediam (t n)).toReal (ε n)
            have h2 := le_max_right (Metric.ediam (t n)).toReal (ε n)
            linarith
          have hmax_nn : 0 ≤ max (Metric.ediam (t n)).toReal (ε n) := le_trans hb_nn (le_max_right _ _)
          calc (2 * rad n) ^ s₀
              ≤ (4 * max (Metric.ediam (t n)).toReal (ε n)) ^ s₀ :=
                Real.rpow_le_rpow (by linarith [hrad_pos n]) hmax hs₀_pos.le
            _ = (4 : ℝ) ^ s₀ * (max (Metric.ediam (t n)).toReal (ε n)) ^ s₀ :=
                Real.mul_rpow (by norm_num) hmax_nn
            _ ≤ (4 : ℝ) ^ s₀ * ((Metric.ediam (t n)).toReal ^ s₀ + (ε n) ^ s₀) := by
                apply mul_le_mul_of_nonneg_left _ h4s_pos.le
                rcases le_total (Metric.ediam (t n)).toReal (ε n) with hle | hle
                · rw [max_eq_right hle]
                  linarith [Real.rpow_nonneg ha_nn s₀]
                · rw [max_eq_left hle]
                  linarith [Real.rpow_nonneg hb_nn s₀]
        have h_toReal_eq : (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal =
            (Metric.ediam (t n)).toReal ^ s₀ := by
          rw [ciSup_pos hne, ENNReal.toReal_rpow]
        rw [h_toReal_eq]
        have h_comb : (2 * rad n) ^ s₀ ≤
            (4 : ℝ) ^ s₀ * ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1)) :=
          le_trans h_pow_bound (mul_le_mul_of_nonneg_left (by linarith [hε_rpow n]) h4s_pos.le)
        calc (((goldenWordsAux N).filter
              (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum
            ≤ Real.goldenRatio ^ 2 * (2 * rad n) ^ s₀ := hstep
          _ ≤ Real.goldenRatio ^ 2 * ((4 : ℝ) ^ s₀ *
                ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left h_comb (by positivity)
          _ = Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ *
                ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1)) := by ring
      · have hU_emp : U n = ∅ := by simp [U, hne]
        have h_filt : (goldenWordsAux N).filter
            (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _)) = [] := by
          rw [hU_emp]; simp
        rw [h_filt]
        simp only [List.map_nil, List.sum_nil]
        have h1 : 0 ≤ (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ δ / (2 : ℝ) ^ (n + 1) := by positivity
        nlinarith
    -- Bound the finite sum of S terms by S.toReal and the geometric tail by δ
    have h_S_sum : ∑ n ∈ F, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal ≤ S.toReal := by
      have h_enn : ∑ n ∈ F, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀) ≤ S :=
        sum_le_tsum F
      have h_ne_top : ∀ n ∈ F, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀) ≠ ⊤ := fun n hn =>
        ne_top_of_le_ne_top hS_top
          (le_trans (Finset.single_le_sum (f := fun i => ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ s₀)
            (fun _ _ => zero_le) hn) h_enn)
      rw [← ENNReal.toReal_sum h_ne_top]
      exact ENNReal.toReal_mono hS_top h_enn
    have h_geom_sum : ∑ n ∈ F, δ / (2 : ℝ) ^ (n + 1) ≤ δ := by
      let M := F.sup id + 1
      have hF_sub : F ⊆ Finset.range M := fun n hn =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
      have h_le_range : ∑ n ∈ F, δ / (2 : ℝ) ^ (n + 1) ≤ ∑ n ∈ Finset.range M, δ / (2 : ℝ) ^ (n + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)
      have h_range_eq : ∑ n ∈ Finset.range M, δ / (2 : ℝ) ^ (n + 1) = δ * (1 - (1 / 2 : ℝ) ^ M) := by
        induction M with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ, one_div_pow, one_div_pow]
          field_simp
          ring
      rw [h_range_eq] at h_le_range
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
      nlinarith
    calc (1 : ℝ)
        = ((goldenWordsAux N).map parryWeight).sum := (parryWeight_sum_eq_one N).symm
      _ ≤ ∑ n ∈ F, (((goldenWordsAux N).filter
            (fun w => @decide (realCylinderBase w ∈ U n) (Classical.propDecidable _))).map parryWeight).sum :=
          h_union_le
      _ ≤ ∑ n ∈ F, Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ *
            ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal + δ / (2 : ℝ) ^ (n + 1)) :=
          Finset.sum_le_sum h_each_le
      _ = Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ *
            ((∑ n ∈ F, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal) +
              (∑ n ∈ F, δ / (2 : ℝ) ^ (n + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ * (S.toReal + δ) := by
          apply mul_le_mul_of_nonneg_left _ hC_pos.le
          linarith
  -- Letting δ → 0+ gives 1 / (φ^2 * 4^s₀) ≤ S.toReal, hence ENNReal.ofReal (...) ≤ S
  have h_inv_le : 1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀) ≤ S.toReal := by
    by_contra hlt
    have hlt' : S.toReal < 1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀) := lt_of_not_ge hlt
    let δ := (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀) - S.toReal) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have h1 := h_forall_δ δ hδ_pos
    have h2 : S.toReal + δ < 1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀) := by dsimp [δ]; linarith
    have h3 : Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ * (S.toReal + δ) < 1 := by
      calc Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ * (S.toReal + δ)
          < Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀ * (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀)) :=
            mul_lt_mul_of_pos_left h2 hC_pos
        _ = 1 := by field_simp
    linarith
  calc ENNReal.ofReal (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ s₀))
      ≤ ENNReal.ofReal S.toReal := ENNReal.ofReal_le_ofReal h_inv_le
    _ = S := ENNReal.ofReal_toReal hS_top

/-- **Matching Hausdorff Dimension Lower Bound for `M = 4` (Golden Mean Shift):**
`ENNReal.ofReal (log_3 φ) ≤ dimH (CantorMultiplierSet multiplierFour)`. -/
theorem multiplierFour_dimH_ge_goldenRatio :
    ENNReal.ofReal (dim_growth Real.goldenRatio) ≤ dimH (CantorMultiplierSet multiplierFour) := by
  have hdim_nn : 0 ≤ dim_growth Real.goldenRatio :=
    (div_pos (Real.log_pos Real.one_lt_goldenRatio) (Real.log_pos (by norm_num))).le
  let d₀ : NNReal := ⟨dim_growth Real.goldenRatio, hdim_nn⟩
  have h_ne_zero :
      MeasureTheory.Measure.hausdorffMeasure (d₀ : ℝ) GoldenCantorSet ≠ 0 := by
    intro h0
    have hpos := hausdorffMeasure_goldenCantorSet_pos
    change ENNReal.ofReal (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) ≤
      MeasureTheory.Measure.hausdorffMeasure (d₀ : ℝ) GoldenCantorSet at hpos
    rw [h0] at hpos
    have h_gt : (0 : ENNReal) <
        ENNReal.ofReal (1 / (Real.goldenRatio ^ 2 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) := by
      apply ENNReal.ofReal_pos.mpr
      have hφ : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
      have h4 : (0 : ℝ) < (4 : ℝ) ^ (dim_growth Real.goldenRatio) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact not_lt_of_ge hpos h_gt
  have hG_ge : (d₀ : ENNReal) ≤ dimH GoldenCantorSet :=
    le_dimH_of_hausdorffMeasure_ne_zero h_ne_zero
  have h_eq_d0 : ENNReal.ofReal (dim_growth Real.goldenRatio) = (d₀ : ENNReal) := by
    exact ENNReal.ofReal_eq_coe_nnreal hdim_nn
  rw [h_eq_d0]
  exact le_trans hG_ge (dimH_mono goldenCantorSet_subset_multiplierFour)

/-- **EXACT HAUSDORFF DIMENSION THEOREM FOR `M = 4` (Golden Mean Shift):**
The Mathlib Hausdorff dimension of `CantorMultiplierSet multiplierFour` is **identically**
`log_3(φ) = Real.log Real.goldenRatio / Real.log 3 ≈ 0.43801788`,
proved unconditionally with zero `sorry` and standard Lean axioms only. -/
theorem multiplierFour_dimH_eq_goldenRatio :
    dimH (CantorMultiplierSet multiplierFour) = ENNReal.ofReal (dim_growth Real.goldenRatio) :=
  le_antisymm multiplierFour_dimH_le_goldenRatio multiplierFour_dimH_ge_goldenRatio

/-! ## 5. Larger Concrete Multiplier Instantiation: `M = 19` (Width 3, 8 Bounded States) -/

/-- Multiplier `M = 19 = 1 + 0 * 3 + 2 * 9` (`digits = [1, 0, 2]`, width 3, 8 bounded states). -/
def multiplierNineteen : Multiplier where
  digits := [1, 0, 2]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- Integer Collatz–Wielandt witness for `M = 19`'s 8-state fractional automaton
(`v = [68, 100, 47, 32, 32, 47, 100, 68]`, `17 * (A v)_s ≤ 25 * v_s`, `25 / 17 ≈ 1.470588`). -/
def fracWitnessNineteen (s : State) : ℕ :=
  match s.carry, s.buf with
  | 0, [0, 0] => 68
  | 0, [0, 1] => 100
  | 0, [1, 0] => 47
  | 0, [1, 1] => 32
  | 1, [0, 0] => 32
  | 1, [0, 1] => 47
  | 1, [1, 0] => 100
  | 1, [1, 1] => 68
  | _, _      => 1

theorem fracWitnessNineteen_pos :
    ∀ s ∈ allBoundedStates (carryBound multiplierNineteen) multiplierNineteen.width,
      1 ≤ fracWitnessNineteen s := by
  decide

theorem fracWitnessNineteen_collatz_wielandt :
    ∀ s ∈ allBoundedStates (carryBound multiplierNineteen) multiplierNineteen.width,
      17 * listSum ((allBoundedStates (carryBound multiplierNineteen) multiplierNineteen.width).map
        (fun s' => fractionalTransferMatrix multiplierNineteen.digits s s' * fracWitnessNineteen s')) ≤
      25 * fracWitnessNineteen s := by
  decide

/-- **Zero-Hypothesis Mathlib Hausdorff Dimension Upper Bound for `M = 19`:**
`dimH (CantorMultiplierSet multiplierNineteen) ≤ ENNReal.ofReal (Real.log (25 / 17) / Real.log 3)`
(`≈ 0.351045`, within `0.0032` of the supergolden spectral radius `log_3(ρ) ≈ 0.347934`),
proved unconditionally with zero `sorry` and standard Lean axioms only. -/
theorem multiplierNineteen_dimH_le :
    dimH (CantorMultiplierSet multiplierNineteen) ≤ ENNReal.ofReal (dim_growth ((25 : ℝ) / 17)) :=
  unconditional_dimH_le_of_frac_int_cert multiplierNineteen (by decide)
    fracWitnessNineteen 17 25 (by norm_num) (by norm_num)
    fracWitnessNineteen_pos fracWitnessNineteen_collatz_wielandt

end WP3.CarryAutomata
