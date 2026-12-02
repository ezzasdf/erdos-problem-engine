/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import ErdosTernary.WP3_Automata.ExactGoldenMeanDimension

/-!
# Work Package 3 (Phase 3): Second Exact Hausdorff Dimension Theorem (`M = 7`)

This module proves the **matching Hausdorff-dimension lower bound** for `M = 7` (`digits = [1, 2]`),
upgrading `multiplierSeven_dimH_le_goldenRatio` from an upper bound to an **exact equality theorem**:

`dimH (CantorMultiplierSet multiplierSeven) = ENNReal.ofReal (dim_growth Real.goldenRatio)`
(`log_3(φ) ≈ 0.43801788`).

## Mathematical Structure
For `M = 7 = 1 + 2 * 3`, any binary stream `z : ℕ → {0, 1}` starting with `z 0 = z 1 = 0`
and containing no isolated bits (no `010` and no `101` triple, i.e., every run has length ≥ 2)
satisfies:
- `d n := z n + z (n + 2) - z (n + 1) ∈ {0, 1}` for all `n`, and
- `evalDigits3 (d|_K) = 7 * evalDigits3 (z|_K) + 2 * z K + z (K + 1)` for all `K`,
so `x ∈ CantorMultiplierSet multiplierSeven`.

Assigning exact Parry probability weights (`φ^(-n)` for words ending in `00`/`11`,
`φ^(-(n+1))` for words ending in `01`/`10`) and using middle-thirds cylinder separation
(`dist_ge_of_ne_cylinder`) yields `μH[log_3 φ] GoldenSevenCantorSet > 0`, hence
`dimH (CantorMultiplierSet multiplierSeven) ≥ log_3 φ`.
-/

namespace WP3.CarryAutomata

/-! ## 1. Run-Length-≥-2 Golden Words (`sevenWordsAux`) & Parry Weights -/

/-- True iff the last two digits of `w` are equal (for `w.length ≥ 2`). -/
def lastTwoEq (w : List ℕ) : Bool :=
  w.getD (w.length - 2) 0 == w.getD (w.length - 1) 0

/-- Valid 1-step extensions of a run-length-≥-2 binary word `w`:
- if the last two digits are equal (`00` or `11`), either continue the run or start a flip;
- if the last two digits differ (`01` or `10`), we must repeat the last digit to avoid `010`/`101`. -/
def sevenChildren (w : List ℕ) : List (List ℕ) :=
  let last := w.getD (w.length - 1) 0
  if lastTwoEq w then [w ++ [last], w ++ [1 - last]] else [w ++ [last]]

/-- Run-length-≥-2 binary words of length `n + 2` starting with `[0, 0]`. -/
def sevenWordsAux : ℕ → List (List ℕ)
  | 0 => [[0, 0]]
  | n + 1 => (sevenWordsAux n).flatMap sevenChildren

lemma sevenWordsAux_len (n : ℕ) :
    ∀ w ∈ sevenWordsAux n, w.length = n + 2 := by
  induction n with
  | zero => intro w hw; simp [sevenWordsAux] at hw; subst hw; rfl
  | succ n ih =>
    intro w hw
    dsimp [sevenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    dsimp [sevenChildren] at hwu
    split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    · rcases hwu with rfl | rfl <;> simp [ih u hu]
    · subst hwu; simp [ih u hu]

lemma sevenWordsAux_bin (n : ℕ) :
    ∀ w ∈ sevenWordsAux n, ∀ d ∈ w, d ≤ 1 := by
  induction n with
  | zero => intro w hw d hd; simp [sevenWordsAux] at hw; subst hw; simp at hd; omega
  | succ n ih =>
    intro w hw d hd
    dsimp [sevenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    have hu_len := sevenWordsAux_len n u hu
    have hlast_le : u.getD (u.length - 1) 0 ≤ 1 := by
      have hlt : u.length - 1 < u.length := by omega
      have hmem : u.getD (u.length - 1) 0 ∈ u := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact ih u hu _ hmem
    dsimp [sevenChildren] at hwu
    split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    · rcases hwu with rfl | rfl <;>
        (rw [List.mem_append] at hd; rcases hd with h | h; exact ih u hu d h; simp only [List.mem_singleton] at h; omega)
    · subst hwu
      rw [List.mem_append] at hd
      rcases hd with h | h
      · exact ih u hu d h
      · simp only [List.mem_singleton] at h; omega

lemma sevenWordsAux_prefix00 (n : ℕ) :
    ∀ w ∈ sevenWordsAux n, w.getD 0 1 = 0 ∧ w.getD 1 1 = 0 := by
  induction n with
  | zero => intro w hw; simp [sevenWordsAux] at hw; subst hw; decide
  | succ n ih =>
    intro w hw
    dsimp [sevenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    have hu_len := sevenWordsAux_len n u hu
    have h_app : ∀ (b j : ℕ), j < u.length → (u ++ [b]).getD j 1 = u.getD j 1 := by
      intro b j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    dsimp [sevenChildren] at hwu
    split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    · rcases hwu with rfl | rfl <;>
        exact ⟨by rw [h_app _ 0 (by omega)]; exact (ih u hu).1,
               by rw [h_app _ 1 (by omega)]; exact (ih u hu).2⟩
    · subst hwu
      exact ⟨by rw [h_app _ 0 (by omega)]; exact (ih u hu).1,
             by rw [h_app _ 1 (by omega)]; exact (ih u hu).2⟩

/-- No isolated bits: for every `w ∈ sevenWordsAux n` and every triple `(a, b, c)` at `(i, i+1, i+2)`,
`b ≤ a + c ≤ b + 1` (equivalently `(a, b, c) ∉ {(0, 1, 0), (1, 0, 1)}`). -/
lemma sevenWordsAux_no_isolated (n : ℕ) :
    ∀ w ∈ sevenWordsAux n, ∀ i, i + 2 < w.length →
      w.getD (i + 1) 0 ≤ w.getD i 0 + w.getD (i + 2) 0 ∧
      w.getD i 0 + w.getD (i + 2) 0 ≤ w.getD (i + 1) 0 + 1 := by
  induction n with
  | zero =>
    intro w hw i hi
    have hlen := sevenWordsAux_len 0 w hw
    omega
  | succ n ih =>
    intro w hw i hi
    dsimp [sevenWordsAux] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨u, hu, hwu⟩
    have hu_len := sevenWordsAux_len n u hu
    have h_lt : ∀ (b j : ℕ), j < u.length → (u ++ [b]).getD j 0 = u.getD j 0 := by
      intro b j hj; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have h_eq : ∀ (b : ℕ), (u ++ [b]).getD u.length 0 = b := by
      intro b; simp [List.getD_eq_getElem?_getD]
    have hbin_u : ∀ j, j < u.length → u.getD j 0 ≤ 1 := by
      intro j hj
      have hmem : u.getD j 0 ∈ u := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact sevenWordsAux_bin n u hu _ hmem
    dsimp [sevenChildren] at hwu
    split_ifs at hwu with h2eq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
    · rcases hwu with rfl | rfl
      · simp [hu_len] at hi
        by_cases hlt : i + 2 < u.length
        · rw [h_lt _ i (by omega), h_lt _ (i + 1) (by omega), h_lt _ (i + 2) hlt]
          exact ih u hu i hlt
        · have hi_eq : i = n := by omega
          have h1 : u.getD n 0 = u.getD (n + 1) 0 := by
            unfold lastTwoEq at h2eq
            have h_sub1 : u.length - 2 = n := by omega
            have h_sub2 : u.length - 1 = n + 1 := by omega
            rw [h_sub1, h_sub2, beq_iff_eq] at h2eq
            exact h2eq
          have hsub : u.length - 1 = n + 1 := by omega
          rw [hi_eq, h_lt _ n (by omega), h_lt _ (n + 1) (by omega),
            show n + 2 = u.length by omega, h_eq, hsub]
          have hb1 := hbin_u (n + 1) (by omega)
          omega
      · simp [hu_len] at hi
        by_cases hlt : i + 2 < u.length
        · rw [h_lt _ i (by omega), h_lt _ (i + 1) (by omega), h_lt _ (i + 2) hlt]
          exact ih u hu i hlt
        · have hi_eq : i = n := by omega
          have h1 : u.getD n 0 = u.getD (n + 1) 0 := by
            unfold lastTwoEq at h2eq
            have h_sub1 : u.length - 2 = n := by omega
            have h_sub2 : u.length - 1 = n + 1 := by omega
            rw [h_sub1, h_sub2, beq_iff_eq] at h2eq
            exact h2eq
          have hsub : u.length - 1 = n + 1 := by omega
          rw [hi_eq, h_lt _ n (by omega), h_lt _ (n + 1) (by omega),
            show n + 2 = u.length by omega, h_eq, hsub]
          have hb1 := hbin_u (n + 1) (by omega)
          omega
    · subst hwu
      simp [hu_len] at hi
      by_cases hlt : i + 2 < u.length
      · rw [h_lt _ i (by omega), h_lt _ (i + 1) (by omega), h_lt _ (i + 2) hlt]
        exact ih u hu i hlt
      · have hi_eq : i = n := by omega
        have hsub : u.length - 1 = n + 1 := by omega
        rw [hi_eq, h_lt _ n (by omega), h_lt _ (n + 1) (by omega),
          show n + 2 = u.length by omega, h_eq, hsub]
        have hb0 := hbin_u n (by omega)
        have hb1 := hbin_u (n + 1) (by omega)
        omega

lemma sevenWordsAux_nodup (n : ℕ) : (sevenWordsAux n).Nodup := by
  induction n with
  | zero => simp [sevenWordsAux]
  | succ n ih =>
    dsimp [sevenWordsAux]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu_len := sevenWordsAux_len n u hu
      have hlast_le : u.getD (u.length - 1) 0 ≤ 1 := by
        have hlt : u.length - 1 < u.length := by omega
        have hmem : u.getD (u.length - 1) 0 ∈ u := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact sevenWordsAux_bin n u hu _ hmem
      dsimp [sevenChildren]
      split_ifs
      · simp; omega
      · simp
    · apply ih.imp_of_mem
      intro u v hu hv huv w hw1 hw2
      dsimp [sevenChildren] at hw1 hw2
      have hu_len := sevenWordsAux_len n u hu
      have hv_len := sevenWordsAux_len n v hv
      have h_take : ∀ (a : List ℕ) (b : ℕ), a.length = n + 2 → (a ++ [b]).take (n + 2) = a := by
        intro a b ha; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hw_u : w.take (n + 2) = u := by
        split_ifs at hw1 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
        · rcases hw1 with rfl | rfl <;> exact h_take u _ hu_len
        · subst hw1; exact h_take u _ hu_len
      have hw_v : w.take (n + 2) = v := by
        split_ifs at hw2 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
        · rcases hw2 with rfl | rfl <;> exact h_take v _ hv_len
        · subst hw2; exact h_take v _ hv_len
      exact huv (hw_u.symm.trans hw_v)

lemma sevenWordsAux_take_mem {n m : ℕ} (hmn : m ≤ n) :
    ∀ w ∈ sevenWordsAux n, w.take (m + 2) ∈ sevenWordsAux m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    intro w hw
    have hlen := sevenWordsAux_len 0 w hw
    rwa [List.take_of_length_le (by omega)]
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      intro w hw
      have hlen := sevenWordsAux_len (n + 1) w hw
      rwa [List.take_of_length_le (by omega)]
    · have hmn' : m ≤ n := by omega
      intro w hw
      dsimp [sevenWordsAux] at hw
      rw [List.mem_flatMap] at hw
      rcases hw with ⟨u, hu, hwu⟩
      have hu_len := sevenWordsAux_len n u hu
      have h_take : ∀ b, (u ++ [b]).take (m + 2) = u.take (m + 2) := by
        intro b; exact List.take_append_of_le_length (by omega)
      dsimp [sevenChildren] at hwu
      split_ifs at hwu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu
      · rcases hwu with rfl | rfl <;> rw [h_take] <;> exact ih hmn' u hu
      · subst hwu; rw [h_take]; exact ih hmn' u hu

/-- Extending any `w ∈ sevenWordsAux n` by repeating its last digit stays in `sevenWordsAux`. -/
lemma sevenWordsAux_append_last {n : ℕ} (k : ℕ) :
    ∀ w ∈ sevenWordsAux n,
      w ++ List.replicate k (w.getD (w.length - 1) 0) ∈ sevenWordsAux (n + k) := by
  induction k with
  | zero => intro w hw; simpa using hw
  | succ k ih =>
    intro w hw
    have h1 := ih w hw
    let last := w.getD (w.length - 1) 0
    have h_eq : w ++ List.replicate (k + 1) last = (w ++ List.replicate k last) ++ [last] := by
      rw [List.replicate_succ', List.append_assoc]
    have h_last_ext : (w ++ List.replicate k last).getD ((w ++ List.replicate k last).length - 1) 0 = last := by
      cases k with
      | zero => simp [last]
      | succ k' =>
        have hlen_w := sevenWordsAux_len n w hw
        have hlen_ext : (w ++ List.replicate (k' + 1) last).length - 1 = w.length + k' := by
          simp [hlen_w]
        rw [hlen_ext, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp
    rw [show n + (k + 1) = (n + k) + 1 by omega, h_eq]
    dsimp [sevenWordsAux]
    rw [List.mem_flatMap]
    refine ⟨w ++ List.replicate k last, h1, ?_⟩
    dsimp [sevenChildren]
    rw [h_last_ext]
    split_ifs <;> simp

/-- Parry probability weight on run-length-≥-2 Golden Mean words. -/
noncomputable def sevenParryWeight (w : List ℕ) : ℝ :=
  if lastTwoEq w then Real.goldenRatio ^ (-((w.length - 2 : ℕ) : ℝ))
  else Real.goldenRatio ^ (-((w.length - 1 : ℕ) : ℝ))

lemma sevenParryWeight_pos (w : List ℕ) : 0 < sevenParryWeight w := by
  unfold sevenParryWeight
  have hφ : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  split_ifs <;> exact Real.rpow_pos_of_pos hφ _

lemma sevenParryWeight_le_rpow (w : List ℕ) (n : ℕ) (hlen : w.length = n + 2) :
    sevenParryWeight w ≤ Real.goldenRatio ^ (-(n : ℝ)) := by
  unfold sevenParryWeight
  have hφ : (1 : ℝ) ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  split_ifs
  · rw [hlen]; simp
  · rw [hlen]
    apply Real.rpow_le_rpow_of_exponent_le hφ
    have : n + 2 - 1 = n + 1 := by omega
    rw [this]; push_cast; linarith

private lemma lastTwoEq_append_same (w : List ℕ) (n : ℕ) (hlen : w.length = n + 2) :
    lastTwoEq (w ++ [w.getD (w.length - 1) 0]) = true := by
  unfold lastTwoEq
  have hlen' : (w ++ [w.getD (w.length - 1) 0]).length = n + 3 := by simp [hlen]
  rw [hlen']
  have h1 : (w ++ [w.getD (w.length - 1) 0]).getD (n + 3 - 2) 0 = w.getD (n + 1) 0 := by
    have hsub : n + 3 - 2 = n + 1 := by omega
    rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : n + 1 < w.length),
      ← List.getD_eq_getElem?_getD]
  have h2 : (w ++ [w.getD (w.length - 1) 0]).getD (n + 3 - 1) 0 = w.getD (n + 1) 0 := by
    have : n + 3 - 1 = w.length := by omega
    rw [this]
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [h1, h2, beq_self_eq_true]

private lemma lastTwoEq_append_flip (w : List ℕ) (n : ℕ) (hlen : w.length = n + 2)
    (hlast_bin : w.getD (w.length - 1) 0 ≤ 1) :
    lastTwoEq (w ++ [1 - w.getD (w.length - 1) 0]) = false := by
  unfold lastTwoEq
  have hlen' : (w ++ [1 - w.getD (w.length - 1) 0]).length = n + 3 := by simp [hlen]
  rw [hlen']
  have h1 : (w ++ [1 - w.getD (w.length - 1) 0]).getD (n + 3 - 2) 0 = w.getD (n + 1) 0 := by
    have hsub : n + 3 - 2 = n + 1 := by omega
    rw [hsub, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : n + 1 < w.length),
      ← List.getD_eq_getElem?_getD]
  have h2 : (w ++ [1 - w.getD (w.length - 1) 0]).getD (n + 3 - 1) 0 = 1 - w.getD (n + 1) 0 := by
    have : n + 3 - 1 = w.length := by omega
    rw [this]
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [h1, h2, beq_eq_false_iff_ne]
  have : w.getD (n + 1) 0 ≤ 1 := by simpa [hlen] using hlast_bin
  omega

private lemma sevenParryWeight_split (w : List ℕ) (n : ℕ) (hlen : w.length = n + 2)
    (hlast_bin : w.getD (w.length - 1) 0 ≤ 1) :
    ((sevenChildren w).map sevenParryWeight).sum = sevenParryWeight w := by
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hsame := lastTwoEq_append_same w n hlen
  have hflip := lastTwoEq_append_flip w n hlen hlast_bin
  dsimp [sevenChildren]
  split_ifs with h2eq
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold sevenParryWeight
    simp only [hsame, hflip, h2eq, ↓reduceIte, Bool.false_eq_true]
    simp only [List.length_append, List.length_singleton, hlen]
    have ha : n + 2 + 1 - 2 = n + 1 := by omega
    have hb : n + 2 + 1 - 1 = n + 2 := by omega
    have hc : n + 2 - 2 = n := by omega
    rw [ha, hb, hc]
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
    unfold sevenParryWeight
    simp only [hsame, h2eq, ↓reduceIte, Bool.false_eq_true]
    simp only [List.length_append, List.length_singleton, hlen]
    have ha : n + 2 + 1 - 2 = n + 1 := by omega
    have hb : n + 2 - 1 = n + 1 := by omega
    rw [ha, hb]

/-- Exact Mass Conservation: Parry weights on `sevenWordsAux n` sum identically to `1`. -/
theorem sevenParryWeight_sum_eq_one (n : ℕ) :
    ((sevenWordsAux n).map sevenParryWeight).sum = 1 := by
  induction n with
  | zero =>
    simp [sevenWordsAux, sevenParryWeight, lastTwoEq]
  | succ n ih =>
    dsimp [sevenWordsAux]
    have h_flatMap : ∀ (l : List (List ℕ)) (f : List ℕ → List (List ℕ)),
        ((l.flatMap f).map sevenParryWeight).sum =
          (l.map (fun u => ((f u).map sevenParryWeight).sum)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a as ihl => simp [List.flatMap_cons, List.map_append, List.sum_append, ihl]
    rw [h_flatMap]
    have h_congr : (sevenWordsAux n).map (fun u => ((sevenChildren u).map sevenParryWeight).sum) =
        (sevenWordsAux n).map sevenParryWeight := by
      apply List.map_congr_left
      intro u hu
      have hu_len := sevenWordsAux_len n u hu
      have hlast_bin : u.getD (u.length - 1) 0 ≤ 1 := by
        have hlt : u.length - 1 < u.length := by omega
        have hmem : u.getD (u.length - 1) 0 ∈ u := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact sevenWordsAux_bin n u hu _ hmem
      exact sevenParryWeight_split u n hu_len hlast_bin
    rw [h_congr, ih]

/-- Prefix Mass Conservation for `sevenWordsAux`. -/
theorem sevenParryWeight_filter_take_le {k n : ℕ} (hkn : k ≤ n) (v : List ℕ) :
    (((sevenWordsAux n).filter (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum ≤
      sevenParryWeight v := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    dsimp [sevenWordsAux]
    by_cases hv : [0, 0] = v
    · subst hv; simp
    · simp [hv, (sevenParryWeight_pos v).le]
  | succ n ih =>
    by_cases h : k = n + 1
    · subst h
      have h_filt : (sevenWordsAux (n + 1)).filter
          (fun w => decide (w.take (n + 1 + 2) = v)) =
          (sevenWordsAux (n + 1)).filter (fun w => decide (w = v)) := by
        apply List.filter_congr
        intro w hw
        have hlen := sevenWordsAux_len (n + 1) w hw
        rw [List.take_of_length_le (by omega)]
      rw [h_filt]
      have hnd := sevenWordsAux_nodup (n + 1)
      have h_sub : ∀ (l : List (List ℕ)), l.Nodup →
          ((l.filter (fun w => decide (w = v))).map sevenParryWeight).sum ≤ sevenParryWeight v := by
        intro l hl
        induction l with
        | nil => simp [(sevenParryWeight_pos v).le]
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
      exact h_sub (sevenWordsAux (n + 1)) hnd
    · have hkn' : k ≤ n := by omega
      dsimp [sevenWordsAux]
      have h_flatMap_filter : ∀ (l : List (List ℕ)) (f : List ℕ → List (List ℕ)) (p : List ℕ → Bool),
          (((l.flatMap f).filter p).map sevenParryWeight).sum =
            (l.map (fun u => (((f u).filter p).map sevenParryWeight).sum)).sum := by
        intro l f p
        induction l with
        | nil => simp
        | cons a as ihl =>
          simp [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ihl]
      rw [h_flatMap_filter]
      have h_step : ((sevenWordsAux n).map (fun u =>
          (((sevenChildren u).filter
            (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum)).sum =
          (((sevenWordsAux n).filter (fun u => decide (u.take (k + 2) = v))).map sevenParryWeight).sum := by
        have h_gen : ∀ (l : List (List ℕ)),
            (∀ u ∈ l, u.length = n + 2 ∧ u.getD (u.length - 1) 0 ≤ 1) →
            (l.map (fun u =>
              (((sevenChildren u).filter
                (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum)).sum =
            ((l.filter (fun u => decide (u.take (k + 2) = v))).map sevenParryWeight).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons u us ihl =>
            rcases hl u (by simp) with ⟨hu_len, hu_last⟩
            have hus := ihl (fun a ha => hl a (by simp [ha]))
            have ht : ∀ b, (u ++ [b]).take (k + 2) = u.take (k + 2) :=
              fun b => List.take_append_of_le_length (by omega)
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            by_cases huv : u.take (k + 2) = v
            · have hsplit := sevenParryWeight_split u n hu_len hu_last
              simp only [huv, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [← hus]
              congr 1
              dsimp [sevenChildren] at hsplit ⊢
              split_ifs at hsplit ⊢
              · simp [ht, huv] at hsplit ⊢; exact hsplit
              · simp [ht, huv] at hsplit ⊢; exact hsplit
            · simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [← hus]
              have hzero : (((sevenChildren u).filter
                  (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum = 0 := by
                dsimp [sevenChildren]
                split_ifs <;> simp [ht, huv]
              rw [hzero, zero_add]
        apply h_gen (sevenWordsAux n)
        intro u hu
        have hu_len := sevenWordsAux_len n u hu
        have hlast_bin : u.getD (u.length - 1) 0 ≤ 1 := by
          have hlt : u.length - 1 < u.length := by omega
          have hmem : u.getD (u.length - 1) 0 ∈ u := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact sevenWordsAux_bin n u hu _ hmem
        exact ⟨hu_len, hlast_bin⟩
      rw [h_step]
      exact ih hkn'

/-! ## 2. Compact `GoldenSevenCantorSet ⊆ C(1, 7)` & Anchor Points -/

/-- The run-length-≥-2 Golden Mean Cantor subset `G_7 ⊆ C(1, 7)`. -/
noncomputable def GoldenSevenCantorSet : Set ℝ :=
  ⋂ n : ℕ, ⋃ w ∈ sevenWordsAux n, realCylinderInterval w

theorem isCompact_goldenSevenCantorSet : IsCompact GoldenSevenCantorSet := by
  have h_closed : IsClosed GoldenSevenCantorSet := by
    apply isClosed_iInter
    intro n
    have hfin : (Set.Finite {w : List ℕ | w ∈ sevenWordsAux n}) := List.finite_toSet _
    exact hfin.isClosed_biUnion (fun w _ => isClosed_Icc)
  have h_sub : GoldenSevenCantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hx0 := Set.mem_iInter.mp hx 0
    rw [Set.mem_iUnion₂] at hx0
    rcases hx0 with ⟨w, hw, hxw⟩
    simp [sevenWordsAux] at hw
    subst hw
    rcases hxw with ⟨h1, h2⟩
    have hb0 : realCylinderBase [0, 0] = 0 := by simp [realCylinderBase, cylinderBase, evalDigits3]
    rw [hb0] at h1 h2
    have h3 : (3 : ℝ) ^ (-(([0, 0] : List ℕ).length : ℝ)) ≤ 1 := by
      have hlen : ([0, 0] : List ℕ).length = 2 := rfl
      rw [hlen, Nat.cast_ofNat, Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num
    exact ⟨h1, by linarith⟩
  exact isCompact_Icc.of_isClosed_subset h_closed h_sub

/-- Anchor point inside `realCylinderInterval w`:
left endpoint if `w` ends in `0`, right endpoint if `w` ends in `1`.
Preserved under repeating the last digit, so it always lies in `GoldenSevenCantorSet`! -/
noncomputable def sevenAnchorPoint (w : List ℕ) : ℝ :=
  if w.getD (w.length - 1) 0 = 0 then realCylinderBase w
  else realCylinderBase w + (3 : ℝ) ^ (-(w.length : ℝ))

private lemma realCylinderInterval_subset_take (w : List ℕ) (hb : ∀ z ∈ w, z ≤ 1)
    {m : ℕ} (hm : m ≤ w.length) :
    realCylinderInterval w ⊆ realCylinderInterval (w.take m) := by
  intro y hy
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
  have hdrop_lt : cylinderBase (w.drop m) < 3 ^ (w.length - m) := by
    have := cylinderBase_lt_pow3 (w.drop m) (fun z hz => hb z (List.mem_of_mem_drop hz))
    rwa [hlen_drop] at this
  have hB_eq : (cylinderBase w : ℝ) =
      (cylinderBase (w.take m) : ℝ) * (3 : ℝ) ^ (w.length - m) + (cylinderBase (w.drop m) : ℝ) := by
    unfold cylinderBase; exact_mod_cast h_eval
  have hdrop_le : (cylinderBase (w.drop m) : ℝ) + 1 ≤ (3 : ℝ) ^ (w.length - m) := by
    have : cylinderBase (w.drop m) + 1 ≤ 3 ^ (w.length - m) := hdrop_lt
    exact_mod_cast this
  have hdrop_nn : (0 : ℝ) ≤ (cylinderBase (w.drop m) : ℝ) := Nat.cast_nonneg _
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ (w.length - m) := by positivity
  have hpow_split : (3 : ℝ) ^ w.length = (3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hpow_w : (3 : ℝ) ^ (-(w.length : ℝ)) = 1 / (3 : ℝ) ^ w.length := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hpow_m : (3 : ℝ) ^ (-((w.take m).length : ℝ)) = 1 / (3 : ℝ) ^ m := by
    rw [hlen_take, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rcases hy with ⟨hy1, hy2⟩
  unfold realCylinderInterval
  unfold realCylinderBase at hy1 hy2 ⊢
  rw [hpow_w] at hy2
  rw [hpow_m, hlen_take]
  constructor
  · have hleft : (cylinderBase (w.take m) : ℝ) / (3 : ℝ) ^ m ≤
        (cylinderBase w : ℝ) / (3 : ℝ) ^ w.length := by
      rw [hB_eq, hpow_split]
      have h1 : (cylinderBase (w.take m) : ℝ) / (3 : ℝ) ^ m =
          ((cylinderBase (w.take m) : ℝ) * (3 : ℝ) ^ (w.length - m)) /
            ((3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m)) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right (mul_pos h3m_pos h3d_pos)]
      linarith
    exact le_trans hleft hy1
  · have hright : (cylinderBase w : ℝ) / (3 : ℝ) ^ w.length + 1 / (3 : ℝ) ^ w.length ≤
        (cylinderBase (w.take m) : ℝ) / (3 : ℝ) ^ m + 1 / (3 : ℝ) ^ m := by
      rw [← add_div, ← add_div, hB_eq, hpow_split]
      have h1 : ((cylinderBase (w.take m) : ℝ) + 1) / (3 : ℝ) ^ m =
          (((cylinderBase (w.take m) : ℝ) + 1) * (3 : ℝ) ^ (w.length - m)) /
            ((3 : ℝ) ^ m * (3 : ℝ) ^ (w.length - m)) := by field_simp
      rw [h1, div_le_div_iff_of_pos_right (mul_pos h3m_pos h3d_pos)]
      nlinarith
    exact le_trans hy2 hright

private lemma sevenAnchorPoint_mem_interval (w : List ℕ) :
    sevenAnchorPoint w ∈ realCylinderInterval w := by
  unfold sevenAnchorPoint realCylinderInterval
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (-(w.length : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  split_ifs
  · exact ⟨le_rfl, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

private lemma realCylinderBase_append_zero_eq (w : List ℕ) :
    realCylinderBase (w ++ [0]) = realCylinderBase w := by
  unfold realCylinderBase cylinderBase
  have h_eval : ∀ l : List ℕ, evalDigits3 (l ++ [0]) = 3 * evalDigits3 l := by
    intro l
    induction l with
    | nil => simp [evalDigits3]
    | cons a as ih =>
      simp only [List.cons_append, evalDigits3, ih, List.length_append, List.length_singleton]
      rw [pow_succ]; ring
  rw [List.map_append, List.map_singleton, Nat.mul_zero, h_eval,
    List.length_append, List.length_singleton, pow_succ]
  push_cast
  field_simp

private lemma realCylinderRight_append_one_eq (w : List ℕ) :
    realCylinderBase (w ++ [1]) + (3 : ℝ) ^ (-((w ++ [1]).length : ℝ)) =
      realCylinderBase w + (3 : ℝ) ^ (-(w.length : ℝ)) := by
  unfold realCylinderBase cylinderBase
  have h_eval : ∀ l : List ℕ, evalDigits3 (l ++ [2]) = 3 * evalDigits3 l + 2 := by
    intro l
    induction l with
    | nil => simp [evalDigits3]
    | cons a as ih =>
      simp only [List.cons_append, evalDigits3, ih, List.length_append, List.length_singleton]
      rw [pow_succ]; ring
  rw [List.map_append, List.map_singleton, Nat.mul_one, h_eval,
    List.length_append, List.length_singleton]
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast,
    Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_succ]
  push_cast
  field_simp
  ring

private lemma sevenAnchorPoint_append_replicate_last (w : List ℕ) (hlast_bin : w.getD (w.length - 1) 0 ≤ 1)
    (k : ℕ) :
    sevenAnchorPoint (w ++ List.replicate k (w.getD (w.length - 1) 0)) = sevenAnchorPoint w := by
  let last := w.getD (w.length - 1) 0
  have h_cases : last = 0 ∨ last = 1 := by omega
  rcases h_cases with h0 | h1
  · induction k with
    | zero => simp
    | succ k ih =>
      have h_eq : w ++ List.replicate (k + 1) last = (w ++ List.replicate k last) ++ [0] := by
        rw [List.replicate_succ', List.append_assoc, h0]
      have h_last0 : ((w ++ List.replicate k last) ++ [0]).getD (((w ++ List.replicate k last) ++ [0]).length - 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      have h_lastk : (w ++ List.replicate k last).getD ((w ++ List.replicate k last).length - 1) 0 = 0 := by
        cases k with
        | zero => simpa [last] using h0
        | succ k' =>
          have hidx : (w ++ List.replicate (k' + 1) last).length - 1 = w.length + k' := by simp
          rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [h0]
      change sevenAnchorPoint (w ++ List.replicate (k + 1) last) = sevenAnchorPoint w
      change sevenAnchorPoint (w ++ List.replicate k last) = sevenAnchorPoint w at ih
      rw [h_eq]
      unfold sevenAnchorPoint at ih ⊢
      rw [h_last0]
      rw [h_lastk] at ih
      simp only [↓reduceIte] at ih ⊢
      rw [realCylinderBase_append_zero_eq, ih]
  · induction k with
    | zero => simp
    | succ k ih =>
      have h_eq : w ++ List.replicate (k + 1) last = (w ++ List.replicate k last) ++ [1] := by
        rw [List.replicate_succ', List.append_assoc, h1]
      have h_last1 : ((w ++ List.replicate k last) ++ [1]).getD (((w ++ List.replicate k last) ++ [1]).length - 1) 0 = 1 := by
        simp [List.getD_eq_getElem?_getD]
      have h_lastk : (w ++ List.replicate k last).getD ((w ++ List.replicate k last).length - 1) 0 = 1 := by
        cases k with
        | zero => simpa [last] using h1
        | succ k' =>
          have hidx : (w ++ List.replicate (k' + 1) last).length - 1 = w.length + k' := by simp
          rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [h1]
      change sevenAnchorPoint (w ++ List.replicate (k + 1) last) = sevenAnchorPoint w
      change sevenAnchorPoint (w ++ List.replicate k last) = sevenAnchorPoint w at ih
      rw [h_eq]
      unfold sevenAnchorPoint at ih ⊢
      rw [h_last1]
      rw [h_lastk] at ih
      simp only [one_ne_zero, ↓reduceIte] at ih ⊢
      rw [realCylinderRight_append_one_eq, ih]

/-- Every `w ∈ sevenWordsAux n` has its anchor point inside `GoldenSevenCantorSet`. -/
theorem sevenAnchorPoint_mem_goldenSevenCantorSet {n : ℕ} {w : List ℕ} (hw : w ∈ sevenWordsAux n) :
    sevenAnchorPoint w ∈ GoldenSevenCantorSet := by
  rw [GoldenSevenCantorSet, Set.mem_iInter]
  intro m
  rw [Set.mem_iUnion₂]
  have hw_len := sevenWordsAux_len n w hw
  have hw_bin := sevenWordsAux_bin n w hw
  by_cases hmn : m ≤ n
  · refine ⟨w.take (m + 2), sevenWordsAux_take_mem hmn w hw, ?_⟩
    exact realCylinderInterval_subset_take w hw_bin (by omega) (sevenAnchorPoint_mem_interval w)
  · let k := m - n
    have hmk : n + k = m := by omega
    have hlast_bin : w.getD (w.length - 1) 0 ≤ 1 := by
      have hlt : w.length - 1 < w.length := by omega
      have hmem : w.getD (w.length - 1) 0 ∈ w := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hw_bin _ hmem
    have hw_ext : w ++ List.replicate k (w.getD (w.length - 1) 0) ∈ sevenWordsAux m := by
      rw [← hmk]; exact sevenWordsAux_append_last k w hw
    refine ⟨w ++ List.replicate k (w.getD (w.length - 1) 0), hw_ext, ?_⟩
    rw [← sevenAnchorPoint_append_replicate_last w hlast_bin k]
    exact sevenAnchorPoint_mem_interval _

/-- `GoldenSevenCantorSet` is a subset of `CantorMultiplierSet multiplierSeven`. -/
theorem goldenSevenCantorSet_subset_multiplierSeven :
    GoldenSevenCantorSet ⊆ CantorMultiplierSet multiplierSeven := by
  intro x hx
  have hex : ∀ n : ℕ, ∃ w ∈ sevenWordsAux n, x ∈ realCylinderInterval w := by
    intro n
    have hxn := Set.mem_iInter.mp hx n
    simpa only [Set.mem_iUnion, exists_prop] using hxn
  choose w hw_mem hxw using hex
  -- Consistency: (w (n + 1)).take (n + 2) = w n
  have hcons : ∀ n : ℕ, (w (n + 1)).take (n + 2) = w n := by
    intro n
    have h_take_mem : (w (n + 1)).take (n + 2) ∈ sevenWordsAux n :=
      sevenWordsAux_take_mem (Nat.le_succ n) (w (n + 1)) (hw_mem (n + 1))
    have h_take_len : ((w (n + 1)).take (n + 2)).length = (w n).length := by
      rw [sevenWordsAux_len n _ h_take_mem, sevenWordsAux_len n _ (hw_mem n)]
    have hx_take : x ∈ realCylinderInterval ((w (n + 1)).take (n + 2)) :=
      realCylinderInterval_subset_take (w (n + 1)) (sevenWordsAux_bin (n + 1) _ (hw_mem (n + 1)))
        (by rw [sevenWordsAux_len (n + 1) _ (hw_mem (n + 1))]; omega) (hxw (n + 1))
    by_contra hne
    have hsep := dist_ge_of_ne_cylinder h_take_len
      (sevenWordsAux_bin n _ h_take_mem) (sevenWordsAux_bin n _ (hw_mem n))
      hne hx_take (hxw n)
    rw [dist_self] at hsep
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-(((w (n + 1)).take (n + 2)).length : ℝ))]
  -- Extract the consistent binary stream z : ℕ → ℕ
  let z : ℕ → ℕ := fun i =>
    match i with
    | 0 => 0
    | 1 => 0
    | k + 2 => (w (k + 1)).getD (k + 2) 0
  have hw_eq_range : ∀ n : ℕ, w n = (List.range (n + 2)).map z := by
    intro n
    induction n with
    | zero =>
      have h0 : w 0 = [0, 0] := by have := hw_mem 0; simp [sevenWordsAux] at this; exact this
      rw [h0]
      rfl
    | succ n ih =>
      have hlen := sevenWordsAux_len (n + 1) (w (n + 1)) (hw_mem (n + 1))
      have hsp : w (n + 1) = (w (n + 1)).take (n + 2) ++ [(w (n + 1)).getD (n + 2) 0] := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          by_cases hlt : i < n + 2
          · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
          · have hi_eq : i = n + 2 := by omega
            subst hi_eq
            rw [List.getElem_append_right (by simp [hlen])]
            simp [List.getD_eq_getElem?_getD, hlen]
      rw [hsp, hcons n, ih]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
  have hz_bin : ∀ n, z n ≤ 1 := by
    intro n
    cases n with
    | zero => simp [z]
    | succ n =>
      cases n with
      | zero => simp [z]
      | succ k =>
        dsimp [z]
        have hlen := sevenWordsAux_len (k + 1) (w (k + 1)) (hw_mem (k + 1))
        have hlt : k + 2 < (w (k + 1)).length := by omega
        have hmem : (w (k + 1)).getD (k + 2) 0 ∈ w (k + 1) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        exact sevenWordsAux_bin (k + 1) (w (k + 1)) (hw_mem (k + 1)) _ hmem
  have hz_no_iso : ∀ n, z (n + 1) ≤ z n + z (n + 2) ∧ z n + z (n + 2) ≤ z (n + 1) + 1 := by
    intro n
    have h1 := sevenWordsAux_no_isolated (n + 1) (w (n + 1)) (hw_mem (n + 1)) n
      (by rw [sevenWordsAux_len (n + 1) _ (hw_mem (n + 1))]; omega)
    rw [hw_eq_range (n + 1)] at h1
    have hget : ∀ k, k < n + 3 → ((List.range (n + 3)).map z).getD k 0 = z k := by
      intro k hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : k < ((List.range (n + 3)).map z).length)]
    rwa [hget n (by omega), hget (n + 1) (by omega), hget (n + 2) (by omega)] at h1
  have hx_coding : RealCodingCorrespondence z x := by
    refine ⟨hz_bin, ?_⟩
    intro L
    have hL_in : x ∈ realCylinderInterval ((List.range L).map z) := by
      have h0 := hxw L
      rw [hw_eq_range L] at h0
      have htake : ((List.range (L + 2)).map z).take L = (List.range L).map z := by
        rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
      have hsub := realCylinderInterval_subset_take ((List.range (L + 2)).map z)
        (fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨i, _, rfl⟩; exact hz_bin i)
        (m := L) (by simp)
      rw [htake] at hsub
      exact hsub h0
    rcases hL_in with ⟨h1, h2⟩
    simp only [List.length_map, List.length_range] at h2
    rw [abs_le]
    exact ⟨by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-(L : ℝ))], by linarith⟩
  have hx_cantor : x ∈ RealCantorSet := ⟨z, hx_coding⟩
  -- Output stream d n = z n + z (n + 2) - z (n + 1) ∈ {0, 1}
  let d : ℕ → ℕ := fun n => z n + z (n + 2) - z (n + 1)
  have hd_bin : ∀ n, d n ≤ 1 := fun n => by
    have := hz_no_iso n; dsimp [d]; omega
  -- Key algebraic identity: evalDigits3 (d|_K) = 7 * evalDigits3 (z|_K) + 2 * z K + z (K + 1)
  have h_eval_d : ∀ K : ℕ,
      evalDigits3 ((List.range K).map d) =
        7 * evalDigits3 ((List.range K).map z) + 2 * z K + z (K + 1) := by
    intro K
    induction K with
    | zero => simp [evalDigits3, z]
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
      have h_iso := hz_no_iso K
      have hK2 : K + 1 + 1 = K + 2 := rfl
      rw [hK2]
      dsimp [d]
      omega
  have h7x_cantor : ((multiplierSeven.val : ℝ) * x) ∈ RealCantorSet := by
    have hM7 : (multiplierSeven.val : ℝ) = 7 := by
      have : multiplierSeven.val = 7 := by decide
      exact_mod_cast this
    rw [hM7]
    refine ⟨d, hd_bin, ?_⟩
    intro L
    have h_forall_K : ∀ K : ℕ,
        |7 * x - realCylinderBase ((List.range L).map d)| ≤
          (3 : ℝ) ^ (-(L : ℝ)) + 13 * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := by
      intro K
      have h_d_eq : realCylinderBase ((List.range (L + K)).map d) =
          7 * realCylinderBase ((List.range (L + K)).map z) +
            (4 * (z (L + K) : ℝ) + 2 * (z (L + K + 1) : ℝ)) * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := by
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
        have hsub := realCylinderInterval_subset_take ((List.range (L + K)).map d)
          (fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨i, _, rfl⟩; exact hd_bin i)
          (m := L) (by simp)
        rw [htake] at hsub
        have hmem := hsub ⟨le_rfl, by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (-(((List.range (L + K)).map d).length : ℝ))]⟩
        rcases hmem with ⟨h1, h2⟩
        simp only [List.length_map, List.length_range] at h2
        exact ⟨by linarith, by linarith⟩
      have hx_LK := hx_coding.2 (L + K)
      have hz1_le : (z (L + K) : ℝ) ≤ 1 := by exact_mod_cast hz_bin (L + K)
      have hz2_le : (z (L + K + 1) : ℝ) ≤ 1 := by exact_mod_cast hz_bin (L + K + 1)
      have hz1_nn : (0 : ℝ) ≤ (z (L + K) : ℝ) := Nat.cast_nonneg _
      have hz2_nn : (0 : ℝ) ≤ (z (L + K + 1) : ℝ) := Nat.cast_nonneg _
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      rw [abs_le] at hx_LK ⊢
      constructor <;> nlinarith [h_d_eq, h_d_diff.1, h_d_diff.2]
    by_contra hgt
    have hgt' : (3 : ℝ) ^ (-(L : ℝ)) < |7 * x - realCylinderBase ((List.range L).map d)| := lt_of_not_ge hgt
    let δ := |7 * x - realCylinderBase ((List.range L).map d)| - (3 : ℝ) ^ (-(L : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (13 / δ)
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
    have h13_lt : 13 * (3 : ℝ) ^ (-((L + K : ℕ) : ℝ)) < δ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (L + K) := by positivity
      have h_gt : 13 / δ < (3 : ℝ) ^ (L + K) := lt_of_lt_of_le hK h3_ge
      rw [div_lt_iff₀ hδ] at h_gt
      rw [mul_inv_lt_iff₀ h3_pos]
      linarith
    linarith [h_forall_K K]
  exact ⟨hx_cantor, h7x_cantor⟩

/-! ## 3. Mass Distribution Lower Bound & Exact `M = 7` Hausdorff Dimension Theorem -/

private lemma sevenParryWeight_subset_ball_le (N : ℕ) (U : Set ℝ) (δ : ℝ)
    (hδ_pos : 0 < δ) (_hδ_lt : δ < 1 / 9)
    (h_diam : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ δ)
    (k : ℕ) (hk_le : k ≤ N)
    (hk_lower : (3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ)) ≤ δ)
    (hk_upper : δ < (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) :
    (((sevenWordsAux N).filter (fun w => @decide (sevenAnchorPoint w ∈ U) (Classical.propDecidable _))).map
      sevenParryWeight).sum ≤ Real.goldenRatio ^ 3 * δ ^ (dim_growth Real.goldenRatio) := by
  classical
  let s₀ := dim_growth Real.goldenRatio
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos hφ_gt) (Real.log_pos (by norm_num))
  by_cases h_ex : ∃ w0 ∈ sevenWordsAux N, sevenAnchorPoint w0 ∈ U
  · rcases h_ex with ⟨w0, hw0_mem, hw0_U⟩
    let v := w0.take (k + 2)
    have hv_mem : v ∈ sevenWordsAux k := sevenWordsAux_take_mem hk_le w0 hw0_mem
    have hv_len : v.length = k + 2 := sevenWordsAux_len k v hv_mem
    have h_same_prefix : ∀ w ∈ sevenWordsAux N, sevenAnchorPoint w ∈ U → w.take (k + 2) = v := by
      intro w hw_mem hw_U
      by_contra hne
      have hwt_mem : w.take (k + 2) ∈ sevenWordsAux k := sevenWordsAux_take_mem hk_le w hw_mem
      have hwt_len : (w.take (k + 2)).length = v.length := by
        rw [sevenWordsAux_len k _ hwt_mem, hv_len]
      have hx_in : sevenAnchorPoint w ∈ realCylinderInterval (w.take (k + 2)) :=
        realCylinderInterval_subset_take w (sevenWordsAux_bin N w hw_mem)
          (by rw [sevenWordsAux_len N w hw_mem]; omega) (sevenAnchorPoint_mem_interval w)
      have hy_in : sevenAnchorPoint w0 ∈ realCylinderInterval v :=
        realCylinderInterval_subset_take w0 (sevenWordsAux_bin N w0 hw0_mem)
          (by rw [sevenWordsAux_len N w0 hw0_mem]; omega) (sevenAnchorPoint_mem_interval w0)
      have hsep := dist_ge_of_ne_cylinder hwt_len
        (sevenWordsAux_bin k _ hwt_mem) (sevenWordsAux_bin k _ hv_mem) hne hx_in hy_in
      rw [hwt_len, hv_len] at hsep
      have hdist := h_diam (sevenAnchorPoint w) hw_U (sevenAnchorPoint w0) hw0_U
      linarith
    have h_sum_le :
        (((sevenWordsAux N).filter (fun w => @decide (sevenAnchorPoint w ∈ U) (Classical.propDecidable _))).map
          sevenParryWeight).sum ≤
        (((sevenWordsAux N).filter (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum := by
      have h_gen : ∀ l : List (List ℕ),
          (∀ w ∈ l, sevenAnchorPoint w ∈ U → w.take (k + 2) = v) →
          ((l.filter (fun w => @decide (sevenAnchorPoint w ∈ U) (Classical.propDecidable _))).map sevenParryWeight).sum ≤
          ((l.filter (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
          have iha := ihl (fun w hw => hl w (by simp [hw]))
          simp only [List.filter_cons]
          by_cases haU : sevenAnchorPoint a ∈ U
          · have hav : a.take (k + 2) = v := hl a (by simp) haU
            simp [haU, hav, iha]
          · by_cases hav : a.take (k + 2) = v
            · simp [haU, hav]; linarith [sevenParryWeight_pos a]
            · simp [haU, hav, iha]
      exact h_gen (sevenWordsAux N) h_same_prefix
    have h_mass : (((sevenWordsAux N).filter (fun w => decide (w.take (k + 2) = v))).map sevenParryWeight).sum ≤
        Real.goldenRatio ^ (-(k : ℝ)) :=
      le_trans (sevenParryWeight_filter_take_le hk_le v) (sevenParryWeight_le_rpow v k hv_len)
    have h_rpow_eq : Real.goldenRatio ^ (-(k : ℝ)) =
        Real.goldenRatio ^ 3 * ((3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ))) ^ s₀ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (-((k + 3 : ℕ) : ℝ)) * s₀ = s₀ * (-((k + 3 : ℕ) : ℝ)) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_dim_growth_goldenRatio,
        ← Real.rpow_natCast Real.goldenRatio 3, ← Real.rpow_add hφ_pos]
      congr 1; push_cast; ring
    have h_mono : ((3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ))) ^ s₀ ≤ δ ^ s₀ :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) _).le hk_lower hs₀_pos.le
    calc (((sevenWordsAux N).filter (fun w => @decide (sevenAnchorPoint w ∈ U) (Classical.propDecidable _))).map
            sevenParryWeight).sum
        ≤ Real.goldenRatio ^ (-(k : ℝ)) := le_trans h_sum_le h_mass
      _ = Real.goldenRatio ^ 3 * ((3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ))) ^ s₀ := h_rpow_eq
      _ ≤ Real.goldenRatio ^ 3 * δ ^ s₀ := mul_le_mul_of_nonneg_left h_mono (by positivity)
  · have h_emp : (sevenWordsAux N).filter
        (fun w => @decide (sevenAnchorPoint w ∈ U) (Classical.propDecidable _)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      simp only [decide_eq_true_eq]
      exact fun hU => h_ex ⟨w, hw, hU⟩
    rw [h_emp]
    simp only [List.map_nil, List.sum_nil]
    positivity

private lemma exists_scale_for_diam_seven {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 9) :
    ∃ k : ℕ, (3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ)) ≤ δ ∧ δ < (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) := by
  have h_ex : ∃ m : ℕ, (3 : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) ≤ δ := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    refine ⟨m, ?_⟩
    have h3 : (m : ℝ) ≤ (3 : ℝ) ^ (m + 2) := by
      have h1 : (m : ℝ) ≤ (3 : ℝ) ^ m := by
        clear hm
        induction m with
        | zero => norm_num
        | succ n ih =>
          push_cast
          have hp : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
      have h2 : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hgt : 1 / δ < (3 : ℝ) ^ (m + 2) := lt_of_lt_of_le hm h3
    rw [div_lt_iff₀ hδ_pos] at hgt
    linarith
  classical
  let m0 := Nat.find h_ex
  have hm0_le : (3 : ℝ) ^ (-((m0 + 2 : ℕ) : ℝ)) ≤ δ := Nat.find_spec h_ex
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0
    have hm0_eq : m0 = 0 := by omega
    rw [hm0_eq] at hm0_le
    simp only [zero_add, Nat.cast_ofNat] at hm0_le
    rw [Real.rpow_neg (by norm_num), Real.rpow_two] at hm0_le
    norm_num at hm0_le
    linarith
  refine ⟨m0 - 1, ?_, ?_⟩
  · have : m0 - 1 + 3 = m0 + 2 := by omega
    rw [this]; exact hm0_le
  · have hlt : m0 - 1 < m0 := by omega
    exact lt_of_not_ge (Nat.find_min h_ex hlt)

/-- Positive `log_3(φ)`-dimensional Hausdorff measure of `GoldenSevenCantorSet`:
`μH[dim_growth φ] GoldenSevenCantorSet ≥ ENNReal.ofReal (1 / (φ^3 * 4^(dim_growth φ))) > 0`. -/
theorem hausdorffMeasure_goldenSevenCantorSet_pos :
    ENNReal.ofReal (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) ≤
      MeasureTheory.Measure.hausdorffMeasure (dim_growth Real.goldenRatio) GoldenSevenCantorSet := by
  classical
  let s₀ := dim_growth Real.goldenRatio
  have hφ_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : (0 : ℝ) < Real.goldenRatio := by linarith
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos hφ_gt) (Real.log_pos (by norm_num))
  have h4s_pos : (0 : ℝ) < (4 : ℝ) ^ s₀ := Real.rpow_pos_of_pos (by norm_num) s₀
  have hC_pos : (0 : ℝ) < Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ := by positivity
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal (1 / 36)) (ENNReal.ofReal_pos.mpr (by norm_num)) ?_
  apply le_iInf; intro t
  apply le_iInf; intro ht_cover
  apply le_iInf; intro ht_diam
  let S : ENNReal := ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀
  change ENNReal.ofReal (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀)) ≤ S
  by_cases hS_top : S = ⊤
  · rw [hS_top]; exact le_top
  have h_forall_δ : ∀ δ : ℝ, 0 < δ →
      1 ≤ Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ * (S.toReal + δ) := by
    intro δ hδ_pos
    let ε : ℕ → ℝ := fun n => min (1 / 72) ((δ / (2 : ℝ) ^ (n + 1)) ^ (1 / s₀))
    have hε_pos : ∀ n, 0 < ε n := fun n =>
      lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hδ_pos (by positivity)) _)
    have hε_le : ∀ n, ε n ≤ 1 / 72 := fun n => min_le_left _ _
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
    have hdiam_le : ∀ n, (Metric.ediam (t n)).toReal ≤ 1 / 36 := by
      intro n
      have h1 := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (ht_diam n)
      rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 36)] at h1
    have h2rad_lt : ∀ n, 2 * rad n < 1 / 9 := by
      intro n; dsimp [rad]; linarith [hdiam_le n, hε_le n]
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
    have hG_cover : GoldenSevenCantorSet ⊆ ⋃ n, U n :=
      Set.Subset.trans ht_cover (Set.iUnion_mono ht_sub_U)
    obtain ⟨F, hF_cover⟩ := isCompact_goldenSevenCantorSet.elim_finite_subcover U hU_open hG_cover
    have hk_ex : ∀ n : ℕ, ∃ k : ℕ,
        (3 : ℝ) ^ (-((k + 3 : ℕ) : ℝ)) ≤ 2 * rad n ∧ 2 * rad n < (3 : ℝ) ^ (-((k + 2 : ℕ) : ℝ)) :=
      fun n => exists_scale_for_diam_seven (by linarith [hrad_pos n]) (h2rad_lt n)
    choose k hk_lower hk_upper using hk_ex
    let N : ℕ := F.sup k
    have hw_cov : ∀ w ∈ sevenWordsAux N, ∃ n ∈ F, sevenAnchorPoint w ∈ U n := by
      intro w hw
      have hmem := hF_cover (sevenAnchorPoint_mem_goldenSevenCantorSet hw)
      simpa only [Set.mem_iUnion, exists_prop] using hmem
    have h_union_le :
        ((sevenWordsAux N).map sevenParryWeight).sum ≤
          ∑ n ∈ F, (((sevenWordsAux N).filter
            (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum := by
      have h_gen : ∀ l : List (List ℕ),
          (∀ w ∈ l, ∃ n ∈ F, sevenAnchorPoint w ∈ U n) →
          (l.map sevenParryWeight).sum ≤
            ∑ n ∈ F, ((l.filter (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map
              sevenParryWeight).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
          have iha := ihl (fun w hw => hl w (by simp [hw]))
          rcases hl a (by simp) with ⟨n0, hn0_F, ha_U⟩
          simp only [List.map_cons, List.sum_cons]
          have h_split : ∑ n ∈ F, (((a :: as).filter
              (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum =
              (∑ n ∈ F, (if sevenAnchorPoint a ∈ U n then sevenParryWeight a else 0)) +
              (∑ n ∈ F, ((as.filter
                (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro n _
            simp only [List.filter_cons]
            by_cases h : sevenAnchorPoint a ∈ U n <;> simp [h]
          rw [h_split]
          have ha_le : sevenParryWeight a ≤ ∑ n ∈ F, (if sevenAnchorPoint a ∈ U n then sevenParryWeight a else 0) := by
            have := Finset.single_le_sum (f := fun n => if sevenAnchorPoint a ∈ U n then sevenParryWeight a else 0)
              (fun n _ => by split_ifs; exact (sevenParryWeight_pos a).le; exact le_rfl) hn0_F
            simpa [ha_U] using this
          linarith
      exact h_gen (sevenWordsAux N) hw_cov
    have h_each_le : ∀ n ∈ F,
        (((sevenWordsAux N).filter
          (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum ≤
          Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ *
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
        have hstep := sevenParryWeight_subset_ball_le N (U n) (2 * rad n)
          (by linarith [hrad_pos n]) (h2rad_lt n) hU_diam (k n) (Finset.le_sup hn) (hk_lower n) (hk_upper n)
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
                · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha_nn s₀]
                · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb_nn s₀]
        have h_toReal_eq : (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal =
            (Metric.ediam (t n)).toReal ^ s₀ := by
          rw [ciSup_pos hne, ENNReal.toReal_rpow]
        rw [h_toReal_eq]
        have h_comb : (2 * rad n) ^ s₀ ≤
            (4 : ℝ) ^ s₀ * ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1)) :=
          le_trans h_pow_bound (mul_le_mul_of_nonneg_left (by linarith [hε_rpow n]) h4s_pos.le)
        calc (((sevenWordsAux N).filter
              (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum
            ≤ Real.goldenRatio ^ 3 * (2 * rad n) ^ s₀ := hstep
          _ ≤ Real.goldenRatio ^ 3 * ((4 : ℝ) ^ s₀ *
                ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left h_comb (by positivity)
          _ = Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ *
                ((Metric.ediam (t n)).toReal ^ s₀ + δ / (2 : ℝ) ^ (n + 1)) := by ring
      · have hU_emp : U n = ∅ := by simp [U, hne]
        have h_filt : (sevenWordsAux N).filter
            (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _)) = [] := by
          rw [hU_emp]; simp
        rw [h_filt]
        simp only [List.map_nil, List.sum_nil]
        have h1 : 0 ≤ (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal := ENNReal.toReal_nonneg
        have h2 : 0 ≤ δ / (2 : ℝ) ^ (n + 1) := by positivity
        nlinarith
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
        = ((sevenWordsAux N).map sevenParryWeight).sum := (sevenParryWeight_sum_eq_one N).symm
      _ ≤ ∑ n ∈ F, (((sevenWordsAux N).filter
            (fun w => @decide (sevenAnchorPoint w ∈ U n) (Classical.propDecidable _))).map sevenParryWeight).sum :=
          h_union_le
      _ ≤ ∑ n ∈ F, Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ *
            ((⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal + δ / (2 : ℝ) ^ (n + 1)) :=
          Finset.sum_le_sum h_each_le
      _ = Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ *
            ((∑ n ∈ F, (⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ s₀).toReal) +
              (∑ n ∈ F, δ / (2 : ℝ) ^ (n + 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ * (S.toReal + δ) := by
          apply mul_le_mul_of_nonneg_left _ hC_pos.le
          linarith
  have h_inv_le : 1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀) ≤ S.toReal := by
    by_contra hlt
    have hlt' : S.toReal < 1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀) := lt_of_not_ge hlt
    let δ := (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀) - S.toReal) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have h1 := h_forall_δ δ hδ_pos
    have h2 : S.toReal + δ < 1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀) := by dsimp [δ]; linarith
    have h3 : Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ * (S.toReal + δ) < 1 := by
      calc Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ * (S.toReal + δ)
          < Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀ * (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀)) :=
            mul_lt_mul_of_pos_left h2 hC_pos
        _ = 1 := by field_simp
    linarith
  calc ENNReal.ofReal (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ s₀))
      ≤ ENNReal.ofReal S.toReal := ENNReal.ofReal_le_ofReal h_inv_le
    _ = S := ENNReal.ofReal_toReal hS_top

/-- **Matching Hausdorff Dimension Lower Bound for `M = 7`:**
`ENNReal.ofReal (log_3 φ) ≤ dimH (CantorMultiplierSet multiplierSeven)`. -/
theorem multiplierSeven_dimH_ge_goldenRatio :
    ENNReal.ofReal (dim_growth Real.goldenRatio) ≤ dimH (CantorMultiplierSet multiplierSeven) := by
  have hdim_nn : 0 ≤ dim_growth Real.goldenRatio :=
    (div_pos (Real.log_pos Real.one_lt_goldenRatio) (Real.log_pos (by norm_num))).le
  let d₀ : NNReal := ⟨dim_growth Real.goldenRatio, hdim_nn⟩
  have h_ne_zero :
      MeasureTheory.Measure.hausdorffMeasure (d₀ : ℝ) GoldenSevenCantorSet ≠ 0 := by
    intro h0
    have hpos := hausdorffMeasure_goldenSevenCantorSet_pos
    change ENNReal.ofReal (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) ≤
      MeasureTheory.Measure.hausdorffMeasure (d₀ : ℝ) GoldenSevenCantorSet at hpos
    rw [h0] at hpos
    have h_gt : (0 : ENNReal) <
        ENNReal.ofReal (1 / (Real.goldenRatio ^ 3 * (4 : ℝ) ^ (dim_growth Real.goldenRatio))) := by
      apply ENNReal.ofReal_pos.mpr
      have hφ : (0 : ℝ) < Real.goldenRatio := by linarith [Real.one_lt_goldenRatio]
      have h4 : (0 : ℝ) < (4 : ℝ) ^ (dim_growth Real.goldenRatio) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact not_lt_of_ge hpos h_gt
  have hG_ge : (d₀ : ENNReal) ≤ dimH GoldenSevenCantorSet :=
    le_dimH_of_hausdorffMeasure_ne_zero h_ne_zero
  have h_eq_d0 : ENNReal.ofReal (dim_growth Real.goldenRatio) = (d₀ : ENNReal) :=
    ENNReal.ofReal_eq_coe_nnreal hdim_nn
  rw [h_eq_d0]
  exact le_trans hG_ge (dimH_mono goldenSevenCantorSet_subset_multiplierSeven)

/-- **SECOND EXACT HAUSDORFF DIMENSION THEOREM (`M = 7`):**
The Mathlib Hausdorff dimension of `CantorMultiplierSet multiplierSeven` is **identically**
`log_3(φ) = Real.log Real.goldenRatio / Real.log 3 ≈ 0.43801788`,
proved unconditionally with zero `sorry` and standard Lean axioms only. -/
theorem multiplierSeven_dimH_eq_goldenRatio :
    dimH (CantorMultiplierSet multiplierSeven) = ENNReal.ofReal (dim_growth Real.goldenRatio) :=
  le_antisymm multiplierSeven_dimH_le_goldenRatio multiplierSeven_dimH_ge_goldenRatio

end WP3.CarryAutomata
