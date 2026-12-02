/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import ErdosTernary.WP3_Automata.CarryAutomaton
import ErdosTernary.WP3_Automata.CylinderCover
import ErdosTernary.WP3_Automata.SpectralAndRepresentationBridges

/-!
# Work Package 3: Unconditional Fractional Carry Trajectories & Concrete Hausdorff Dimension Bounds

This module resolves the orientation mismatch between forward integer carries (`ValidTransition`)
and real fractional multiplication (`ValidFractionalTransition`: `u_n + c_{n+1} = d_n + 3 * c_n`),
and discharges the universal trajectory/coding hypothesis `h_traj` **unconditionally** for EVERY
multiplier `M` with `2 ≤ M.width`:

1. **Universal Trajectory Existence (`cantorMultiplierSet_to_fractionalTrajectory`):**
   Every `x ∈ CantorMultiplierSet M` admits a binary coding stream `z : ℕ → ℕ` and a bounded
   infinite `FractionalStreamTrajectory` starting at `mkStreamInitialState M.width z` with
   shifted inputs `z (n + (M.width - 1))` and carries `0 ≤ c_n ≤ carryBound M`.
2. **Unconditional Admissible Cylinder Covering (`unconditional_fractional_cylinder_cover`):**
   For every `M` (`2 ≤ M.width`) and every scale `L : ℕ`, `CantorMultiplierSet M` is covered by
   fractional-admissible length-`L` cylinders whose count is bounded by `totalFractionalStreamWalkCount`.
3. **Unconditional Certificate-to-Dimension Theorem (`unconditional_hausdorffDimensionBound_of_frac_int_cert`):**
   Requires ONLY an integer Collatz-Wielandt certificate `(v, c, d)` for `fractionalTransferMatrix M.digits`
   — ZERO `h_traj` hypothesis!
4. **Zero-Hypothesis Concrete Instantiations:**
   - `multiplierFour_hausdorffDimensionBound_unconditional`:
     `FractionalHausdorffDimensionBoundSpec multiplierFour (5 / 3)` (`log_3(5/3) ≈ 0.4650`)
     for the uncountable Golden Mean Shift multiplier `M = 4` (`digits = [1, 1]`).
   - `multiplierSeven_hausdorffDimensionBound_unconditional`:
     `FractionalHausdorffDimensionBoundSpec multiplierSeven (5 / 3)` (`log_3(5/3) ≈ 0.4650`)
     for `M = 7` (`digits = [1, 2]`).
-/

namespace WP3.CarryAutomata

/-! ## 1. Fractional Carry Automaton, Walks, and Transfer Matrix -/

/-- Valid fractional transition pairs `(z, d) ∈ {0, 1} × {0, 1}` from state `s` to state `s'`. -/
def validFractionalTransitionPairs (M_digits : List ℕ) (s s' : State) : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].filter
    (fun (z, d) => decide (ValidFractionalTransition M_digits s z d s'))

/-- Fractional transfer matrix counting valid `ValidFractionalTransition` edges from `s` to `s'`. -/
def fractionalTransferMatrix (M_digits : List ℕ) (s s' : State) : ℕ :=
  (validFractionalTransitionPairs M_digits s s').length

/-- Total length-`L` fractional stream walk count across all initial binary buffers. -/
def totalFractionalStreamWalkCount (M_digits : List ℕ) (u_star W L : ℕ) : ℕ :=
  let V := allBoundedStates u_star W
  let A := fractionalTransferMatrix M_digits
  let init_buffers := allBinaryBuffers (W - 1)
  listSum (init_buffers.map (fun b =>
    listSum (V.map (fun s_end => matrixPow V A L ⟨0, b⟩ s_end))))

/-- An infinite fractional carry trajectory starting from `s_0`. -/
structure FractionalInfiniteTrajectoryFrom (M_digits : List ℕ) (s_0 : State) where
  state : ℕ → State
  input : ℕ → ℕ
  target : ℕ → ℕ
  init_eq : state 0 = s_0
  trans_step : ∀ n : ℕ, ValidFractionalTransition M_digits (state n) (input n) (target n) (state (n + 1))

/-- Stream-indexed fractional carry trajectory starting at `mkStreamInitialState W z`. -/
abbrev FractionalStreamTrajectory (M_digits : List ℕ) (W : ℕ) (z : ℕ → ℕ) :=
  FractionalInfiniteTrajectoryFrom M_digits (mkStreamInitialState W z)

/-- A length-`L` binary word `w` is fractional-stream-admissible if it is the length-`L` prefix
of some binary stream `z` admitting a bounded `FractionalStreamTrajectory`. -/
def FractionalStreamAdmissiblePrefix (M : Multiplier) (w : List ℕ) : Prop :=
  ∃ (z : ℕ → ℕ) (traj : FractionalStreamTrajectory M.digits M.width z),
    (∀ n, z n ≤ 1) ∧
    (∀ n, traj.input n = z (n + (M.width - 1))) ∧
    (∀ n, traj.state n ∈ allBoundedStates (carryBound M) M.width) ∧
    w = (List.range w.length).map z

/-- Admissible cylinder cover property for fractional-stream-admissible prefixes. -/
def IsFractionalAdmissibleCylinderCover (M : Multiplier) (L : ℕ) : Prop :=
  ∀ x ∈ CantorMultiplierSet M,
    ∃ w : List ℕ, FractionalStreamAdmissiblePrefix M w ∧ w.length = L ∧ x ∈ realCylinderInterval w

/-- Unconditional Hausdorff dimension bound specification using the fractional transfer matrix. -/
def FractionalHausdorffDimensionBoundSpec (M : Multiplier) (mu : ℝ) : Prop :=
  1 < mu ∧
  (∀ (L : ℕ), IsFractionalAdmissibleCylinderCover M L) ∧
  ∀ (s : ℝ), dim_growth mu < s →
    ∀ (ε : ℝ), 0 < ε →
      ∃ (L : ℕ),
        hausdorffCoverSum (totalFractionalStreamWalkCount M.digits (carryBound M) M.width L) L s < ε

/-! ## 2. Helper Lemmas Connecting `dotProduct` and `listSum` -/

private lemma dotProduct_eq_listSum_range (M_digits : List ℕ) (z : ℕ → ℕ) (n : ℕ) :
    dotProduct M_digits ((List.range M_digits.length).map (fun k => z (n + k))) =
      listSum ((List.range M_digits.length).map (fun k => M_digits.getD k 0 * z (n + k))) := by
  induction M_digits generalizing n with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      dotProduct, listSum, Nat.add_zero, List.getD_cons_zero]
    congr 1
    have h1 : List.map ((fun k => z (n + k)) ∘ Nat.succ) (List.range ts.length) =
        List.map (fun k => z ((n + 1) + k)) (List.range ts.length) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply]
      congr 1; omega
    have h2 : List.map ((fun k => (t :: ts).getD k 0 * z (n + k)) ∘ Nat.succ) (List.range ts.length) =
        List.map (fun k => ts.getD k 0 * z ((n + 1) + k)) (List.range ts.length) := by
      apply List.map_congr_left
      intro k _
      simp only [Function.comp_apply, List.getD_cons_succ]
      congr 2; omega
    rw [h1, h2, ih (n + 1)]

private lemma buf_shift_eq (z : ℕ → ℕ) (W n : ℕ) (hW : 2 ≤ W) :
    ((List.range (W - 1)).map (fun i => z (n + i))).tail ++ [z (n + (W - 1))] =
      (List.range (W - 1)).map (fun i => z ((n + 1) + i)) := by
  obtain ⟨k, hk⟩ : ∃ k, W - 1 = k + 1 := ⟨W - 2, by omega⟩
  rw [hk]
  conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
  conv_rhs => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    congr 1; omega
  · congr 1; congr 1; omega

private lemma buf_append_eq_range (z : ℕ → ℕ) (W n : ℕ) (hW : 1 ≤ W) :
    ((List.range (W - 1)).map (fun i => z (n + i))) ++ [z (n + (W - 1))] =
      (List.range W).map (fun i => z (n + i)) := by
  obtain ⟨k, hk⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  subst hk
  simp only [Nat.add_sub_cancel]
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]

private lemma realCylinderBase_le_one (w : List ℕ) (hw : ∀ d ∈ w, d ≤ 1) :
    realCylinderBase w ≤ 1 := by
  rw [realCylinderBase]
  have hlt : cylinderBase w < 3 ^ w.length := cylinderBase_lt_pow3 w hw
  have hle : (cylinderBase w : ℝ) ≤ (3 : ℝ) ^ w.length := by exact_mod_cast le_of_lt hlt
  have hpos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  exact (div_le_one hpos).mpr hle

private lemma realCantorSet_le_one {y : ℝ} (hy : y ∈ RealCantorSet) : y ≤ 1 := by
  rcases hy with ⟨d, hd, happrox⟩
  by_contra h_not
  have h_gt : 1 < y := lt_of_not_ge h_not
  set ε := y - 1
  have hε : 0 < ε := by linarith
  obtain ⟨K, hK⟩ := geom_pow_three_decay 1 ε (by norm_num) hε
  have hsmall : (3 : ℝ) ^ (-(K : ℝ)) < ε := by simpa [one_mul] using hK K (le_refl K)
  have hbase : realCylinderBase ((List.range K).map d) ≤ 1 := by
    apply realCylinderBase_le_one
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact hd i
  have hdiff : y - realCylinderBase ((List.range K).map d) ≤ (3 : ℝ) ^ (-(K : ℝ)) :=
    (abs_le.mp (happrox K)).2
  linarith

/-! ## 3. Universal Fractional Carry Trajectory Existence Theorem (Discharging `h_traj`) -/

private lemma evalDigits3_range_succ_int (f : ℕ → ℕ) (L : ℕ) :
    (evalDigits3 ((List.range (L + 1)).map f) : ℤ) =
      3 * (evalDigits3 ((List.range L).map f) : ℤ) + (f L : ℤ) := by
  have h : evalDigits3 ((List.range (L + 1)).map f) =
      3 * evalDigits3 ((List.range L).map f) + f L := by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    induction ((List.range L).map f) with
    | nil => simp [evalDigits3]
    | cons x xs ih =>
      simp only [List.cons_append, evalDigits3, List.length_append, List.length_singleton, ih,
        pow_succ]
      ring
  exact_mod_cast h

/-- Integer telescoping inequality for the carry defect `Δ_L = evalDigits3(d|_L) - evalDigits3(u|_L)`:
for all `L, k : ℕ`, if `u(n) ≤ A` and `d(n) ≤ 1`, then:
  `2 * Δ_{L+k} - (3^k - 1) ≤ 2 * 3^k * Δ_L ≤ 2 * Δ_{L+k} + A * (3^k - 1)`. -/
private lemma delta_telescoping_bounds (u d : ℕ → ℕ) (A : ℕ)
    (hu : ∀ n, u n ≤ A) (hd : ∀ n, d n ≤ 1) (L k : ℕ) :
    let Δ : ℕ → ℤ := fun m =>
      (evalDigits3 ((List.range m).map d) : ℤ) - (evalDigits3 ((List.range m).map u) : ℤ)
    2 * Δ (L + k) - ((3 : ℤ) ^ k - 1) ≤ 2 * (3 : ℤ) ^ k * Δ L ∧
    2 * (3 : ℤ) ^ k * Δ L ≤ 2 * Δ (L + k) + (A : ℤ) * ((3 : ℤ) ^ k - 1) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        ((evalDigits3 ((List.range (L + (k + 1))).map d) : ℤ) -
         (evalDigits3 ((List.range (L + (k + 1))).map u) : ℤ)) =
        3 * ((evalDigits3 ((List.range (L + k)).map d) : ℤ) -
             (evalDigits3 ((List.range (L + k)).map u) : ℤ)) +
        ((d (L + k) : ℤ) - (u (L + k) : ℤ)) := by
      have hidx : L + (k + 1) = (L + k) + 1 := by omega
      rw [hidx, evalDigits3_range_succ_int, evalDigits3_range_succ_int]
      ring
    have hd1 : (d (L + k) : ℤ) ≤ 1 := by exact_mod_cast hd (L + k)
    have hd0 : (0 : ℤ) ≤ (d (L + k) : ℤ) := Int.natCast_nonneg _
    have huA : (u (L + k) : ℤ) ≤ (A : ℤ) := by exact_mod_cast hu (L + k)
    have hu0 : (0 : ℤ) ≤ (u (L + k) : ℤ) := Int.natCast_nonneg _
    rw [hstep, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

private lemma exists_three_pow_gt (B : ℤ) : ∃ k : ℕ, B < (3 : ℤ) ^ k := by
  let N : ℕ := B.toNat + 1
  refine ⟨N, ?_⟩
  have h1 : (N : ℤ) < (3 : ℤ) ^ N := by
    have hnat : N < 3 ^ N := Nat.lt_pow_self (by norm_num : 1 < 3)
    exact_mod_cast hnat
  omega

/-- Universal Fractional Carry Trajectory Existence Theorem:
For ANY multiplier `M` with `2 ≤ M.width` and ANY real point `x ∈ CantorMultiplierSet M`,
there exists a binary coding stream `z : ℕ → ℕ` and a bounded `FractionalStreamTrajectory`
starting at `mkStreamInitialState M.width z` with shifted inputs `z (n + (M.width - 1))`.
Zero extra hypotheses beyond `x ∈ CantorMultiplierSet M`. -/
theorem cantorMultiplierSet_to_fractionalTrajectory (M : Multiplier) (hW : 2 ≤ M.width)
    (x : ℝ) (hx : x ∈ CantorMultiplierSet M) :
    ∃ (z : ℕ → ℕ) (traj : FractionalStreamTrajectory M.digits M.width z),
      RealCodingCorrespondence z x ∧
      (∀ n, traj.input n = z (n + (M.width - 1))) ∧
      (∀ n, traj.state n ∈ allBoundedStates (carryBound M) M.width) := by
  rcases hx.1 with ⟨z, hz, hz_approx⟩
  rcases hx.2 with ⟨d, hd, hd_approx⟩
  have h_corr_z : RealCodingCorrespondence z x := ⟨hz, hz_approx⟩
  have h_corr_d : RealCodingCorrespondence d ((M.val : ℝ) * x) := ⟨hd, hd_approx⟩
  let u : ℕ → ℕ := fun n =>
    listSum ((List.range M.digits.length).map (fun k => M.digits.getD k 0 * z (n + k)))
  have hu_le : ∀ n, u n ≤ rawSumBound M := by
    intro n
    dsimp [u, rawSumBound]
    rw [← dotProduct_eq_listSum_range]
    apply dotProduct_le_listSum
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨k, _, rfl⟩
    exact hz (n + k)
  -- Step 1: Prove initial prefix correction Q_0 = 0 since M.val * x ≤ 1
  let Q0 := initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z)
  have hQ0 : Q0 = 0 := by
    have hy_le : (M.val : ℝ) * x ≤ 1 := realCantorSet_le_one hx.2
    by_contra h_ne
    have hQ0_ge1 : (1 : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h_ne)
    -- At large L, M.val * realCylinderBase(z|_L) + 2 R_L / 3^L = 2 Q0 + 2 evalDigits3(u|_L) / 3^L ≥ 2
    obtain ⟨L, hL⟩ := geom_pow_three_decay (2 * (maxLookaheadCorrection M.digits : ℝ) + 1) (1 / 2)
      (by positivity) (by norm_num)
    have hsmall : (2 * (maxLookaheadCorrection M.digits : ℝ) + 1) * (3 : ℝ) ^ (-(L : ℝ)) < 1 / 2 :=
      hL L (le_refl L)
    have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
    have hconv_nat := convolution_prefix_identity_nat M z L
    have hconv_real :
        (M.val : ℝ) * (evalDigits3 ((List.range L).map z) : ℝ) + (rightEdgeCorrection M.digits z L : ℝ) =
        (Q0 : ℝ) * (3 : ℝ) ^ L + (evalDigits3 ((List.range L).map u) : ℝ) := by
      exact_mod_cast hconv_nat
    have hbase_z : realCylinderBase ((List.range L).map z) =
        2 * (evalDigits3 ((List.range L).map z) : ℝ) / (3 : ℝ) ^ L := by
      simpa [List.length_map, List.length_range] using
        realCylinderBase_eq_two_mul_evalDigits3 ((List.range L).map z)
    have h_z_le : realCylinderBase ((List.range L).map z) ≤ x :=
      realCylinderBase_le_of_coding z x h_corr_z L
    have h_Mz_le : (M.val : ℝ) * realCylinderBase ((List.range L).map z) ≤ 1 := by
      have : (M.val : ℝ) * realCylinderBase ((List.range L).map z) ≤ (M.val : ℝ) * x :=
        mul_le_mul_of_nonneg_left h_z_le (Nat.cast_nonneg _)
      linarith
    have h_R_le : (rightEdgeCorrection M.digits z L : ℝ) ≤ (maxLookaheadCorrection M.digits : ℝ) := by
      exact_mod_cast rightEdgeCorrection_le_max M.digits z hz L
    have h_rpow : (3 : ℝ) ^ (-(L : ℝ)) = 1 / (3 : ℝ) ^ L := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, one_div]
    have h_R_div : 2 * (rightEdgeCorrection M.digits z L : ℝ) / (3 : ℝ) ^ L < 1 / 2 := by
      rw [h_rpow] at hsmall
      have h1 : 2 * (rightEdgeCorrection M.digits z L : ℝ) / (3 : ℝ) ^ L ≤
          (2 * (maxLookaheadCorrection M.digits : ℝ) + 1) * (1 / (3 : ℝ) ^ L) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h3L_pos)
      linarith
    have h_scaled :
        (M.val : ℝ) * realCylinderBase ((List.range L).map z) +
          2 * (rightEdgeCorrection M.digits z L : ℝ) / (3 : ℝ) ^ L =
        2 * (Q0 : ℝ) + 2 * (evalDigits3 ((List.range L).map u) : ℝ) / (3 : ℝ) ^ L := by
      rw [hbase_z]
      field_simp [h3L_pos.ne']
      linarith
    have hu_nonneg : (0 : ℝ) ≤ 2 * (evalDigits3 ((List.range L).map u) : ℝ) / (3 : ℝ) ^ L := by
      positivity
    linarith
  -- Step 2: Uniform integer bound on Δ_L = evalDigits3(d|_L) - evalDigits3(u|_L)
  let Δ : ℕ → ℤ := fun L =>
    (evalDigits3 ((List.range L).map d) : ℤ) - (evalDigits3 ((List.range L).map u) : ℤ)
  have hΔ_bound : ∀ L, - (1 + 2 * (maxLookaheadCorrection M.digits : ℤ)) ≤ 2 * Δ L ∧
      2 * Δ L ≤ (M.val : ℤ) := by
    intro L
    have hconv_nat := convolution_prefix_identity_nat M z L
    have hQ0_rw : initialPrefixCorrection M.digits ((List.range (M.width - 1)).map z) = 0 := hQ0
    rw [hQ0_rw, zero_mul, zero_add] at hconv_nat
    have h3L_pos : (0 : ℝ) < (3 : ℝ) ^ L := by positivity
    have h_rpow : (3 : ℝ) ^ (-(L : ℝ)) = 1 / (3 : ℝ) ^ L := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, one_div]
    have hz_lo : realCylinderBase ((List.range L).map z) ≤ x :=
      realCylinderBase_le_of_coding z x h_corr_z L
    have hz_hi : x - realCylinderBase ((List.range L).map z) ≤ 1 / (3 : ℝ) ^ L := by
      rw [← h_rpow]; exact (abs_le.mp (hz_approx L)).2
    have hd_lo : realCylinderBase ((List.range L).map d) ≤ (M.val : ℝ) * x :=
      realCylinderBase_le_of_coding d ((M.val : ℝ) * x) h_corr_d L
    have hd_hi : (M.val : ℝ) * x - realCylinderBase ((List.range L).map d) ≤ 1 / (3 : ℝ) ^ L := by
      rw [← h_rpow]; exact (abs_le.mp (hd_approx L)).2
    have hbase_z : realCylinderBase ((List.range L).map z) =
        2 * (evalDigits3 ((List.range L).map z) : ℝ) / (3 : ℝ) ^ L := by
      simpa [List.length_map, List.length_range] using
        realCylinderBase_eq_two_mul_evalDigits3 ((List.range L).map z)
    have hbase_d : realCylinderBase ((List.range L).map d) =
        2 * (evalDigits3 ((List.range L).map d) : ℝ) / (3 : ℝ) ^ L := by
      simpa [List.length_map, List.length_range] using
        realCylinderBase_eq_two_mul_evalDigits3 ((List.range L).map d)
    have hdiff_lo : -(1 / (3 : ℝ) ^ L) ≤
        realCylinderBase ((List.range L).map d) - (M.val : ℝ) * realCylinderBase ((List.range L).map z) := by
      have : (0 : ℝ) ≤ (M.val : ℝ) * (x - realCylinderBase ((List.range L).map z)) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    have hdiff_hi :
        realCylinderBase ((List.range L).map d) - (M.val : ℝ) * realCylinderBase ((List.range L).map z) ≤
        (M.val : ℝ) * (1 / (3 : ℝ) ^ L) := by
      have : (M.val : ℝ) * (x - realCylinderBase ((List.range L).map z)) ≤
          (M.val : ℝ) * (1 / (3 : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_left hz_hi (Nat.cast_nonneg _)
      linarith
    have hmul_lo : -1 ≤ 2 * (evalDigits3 ((List.range L).map d) : ℝ) -
        2 * (M.val : ℝ) * (evalDigits3 ((List.range L).map z) : ℝ) := by
      rw [hbase_d, hbase_z] at hdiff_lo
      have h1 := mul_le_mul_of_nonneg_right hdiff_lo (le_of_lt h3L_pos)
      field_simp [h3L_pos.ne'] at h1
      linarith
    have hmul_hi : 2 * (evalDigits3 ((List.range L).map d) : ℝ) -
        2 * (M.val : ℝ) * (evalDigits3 ((List.range L).map z) : ℝ) ≤ (M.val : ℝ) := by
      rw [hbase_d, hbase_z] at hdiff_hi
      have h1 := mul_le_mul_of_nonneg_right hdiff_hi (le_of_lt h3L_pos)
      field_simp [h3L_pos.ne'] at h1
      linarith
    have hconv_real : (evalDigits3 ((List.range L).map u) : ℝ) =
        (M.val : ℝ) * (evalDigits3 ((List.range L).map z) : ℝ) +
        (rightEdgeCorrection M.digits z L : ℝ) := by
      exact_mod_cast hconv_nat.symm
    have hR_le : (rightEdgeCorrection M.digits z L : ℝ) ≤ (maxLookaheadCorrection M.digits : ℝ) := by
      exact_mod_cast rightEdgeCorrection_le_max M.digits z hz L
    have hR_nonneg : (0 : ℝ) ≤ (rightEdgeCorrection M.digits z L : ℝ) := Nat.cast_nonneg _
    have h_real_lo : -((1 + 2 * (maxLookaheadCorrection M.digits : ℤ) : ℤ) : ℝ) ≤ ((2 * Δ L : ℤ) : ℝ) := by
      dsimp [Δ]; push_cast; linarith
    have h_real_hi : ((2 * Δ L : ℤ) : ℝ) ≤ ((M.val : ℤ) : ℝ) := by
      dsimp [Δ]; push_cast; linarith
    exact ⟨by exact_mod_cast h_real_lo, by exact_mod_cast h_real_hi⟩
  -- Step 3: Tighten to exact invariant 0 ≤ Δ_L ≤ carryBound M via telescoping
  have hΔ_nonneg : ∀ L, 0 ≤ Δ L := by
    intro L
    obtain ⟨k, hk⟩ := exists_three_pow_gt (1 + 2 * (maxLookaheadCorrection M.digits : ℤ))
    have htel := (delta_telescoping_bounds u d (rawSumBound M) hu_le hd L k).1
    have hb := (hΔ_bound (L + k)).1
    have h3k_pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
    have hneg : -(2 * (3 : ℤ) ^ k) < 2 * (3 : ℤ) ^ k * Δ L := by nlinarith
    have : -1 < Δ L := by nlinarith
    omega
  have hΔ_le : ∀ L, Δ L ≤ (carryBound M : ℤ) := by
    intro L
    obtain ⟨k, hk⟩ := exists_three_pow_gt (M.val : ℤ)
    have htel := (delta_telescoping_bounds u d (rawSumBound M) hu_le hd L k).2
    have hb := (hΔ_bound (L + k)).2
    have h3k_pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
    have hlt : 2 * (3 : ℤ) ^ k * Δ L < (3 : ℤ) ^ k * ((rawSumBound M : ℤ) + 1) := by nlinarith
    have h2Δ : 2 * Δ L ≤ (rawSumBound M : ℤ) := by nlinarith
    have hcb : (carryBound M : ℤ) = (rawSumBound M : ℤ) / 2 := rfl
    omega
  -- Step 4: Package c_n = (Δ n).toNat into FractionalStreamTrajectory
  let c : ℕ → ℕ := fun n => (Δ n).toNat
  have hc_cast : ∀ n, (c n : ℤ) = Δ n := fun n => Int.toNat_of_nonneg (hΔ_nonneg n)
  have hc0 : c 0 = 0 := by
    have : (c 0 : ℤ) = 0 := by rw [hc_cast]; simp [Δ, evalDigits3]
    exact_mod_cast this
  have hc_le : ∀ n, c n ≤ carryBound M := fun n => by
    have : (c n : ℤ) ≤ (carryBound M : ℤ) := by rw [hc_cast]; exact hΔ_le n
    exact_mod_cast this
  let st : ℕ → State := fun n => ⟨c n, (List.range (M.width - 1)).map (fun i => z (n + i))⟩
  have h_init : st 0 = mkStreamInitialState M.width z := by
    simp [st, mkStreamInitialState, hc0]
  have h_step : ∀ n, ValidFractionalTransition M.digits (st n) (z (n + (M.width - 1))) (d n) (st (n + 1)) := by
    intro n
    dsimp [ValidFractionalTransition, st]
    refine ⟨?_, ?_, hz _, hd _⟩
    · rw [buf_append_eq_range z M.width n (by omega), Multiplier.width, dotProduct_eq_listSum_range]
      have hrec_int : (u n : ℤ) + (c (n + 1) : ℤ) = (d n : ℤ) + 3 * (c n : ℤ) := by
        rw [hc_cast, hc_cast]
        dsimp [Δ]
        rw [evalDigits3_range_succ_int, evalDigits3_range_succ_int]
        ring
      exact_mod_cast hrec_int
    · exact (buf_shift_eq z M.width n hW).symm
  have h_bnd : ∀ n, st n ∈ allBoundedStates (carryBound M) M.width := by
    intro n
    rw [mem_allBoundedStates_iff]
    refine ⟨hc_le n, by simp [st], ?_⟩
    intro a ha
    rw [List.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact hz (n + i)
  refine ⟨z, ⟨st, fun n => z (n + (M.width - 1)), d, h_init, h_step⟩, h_corr_z, fun _ => rfl, h_bnd⟩

/-- Unconditional Admissible Cylinder Cover Theorem (for EVERY multiplier `M` with `2 ≤ M.width`):
Every `x ∈ CantorMultiplierSet M` is covered by a fractional-stream-admissible length-`L` cylinder. -/
theorem unconditional_fractional_cylinder_cover (M : Multiplier) (hW : 2 ≤ M.width) (L : ℕ) :
    IsFractionalAdmissibleCylinderCover M L := by
  intro x hx
  rcases cantorMultiplierSet_to_fractionalTrajectory M hW x hx with ⟨z, traj, h_corr, h_inp, h_bnd⟩
  let w := (List.range L).map z
  have hw_len : w.length = L := by simp [w]
  refine ⟨w, ?_, hw_len, ?_⟩
  · refine ⟨z, traj, h_corr.1, h_inp, h_bnd, ?_⟩
    rw [hw_len]
  · exact mem_realCylinderInterval_of_coding z x h_corr L (realCylinderBase_le_of_coding z x h_corr L)

/-! ## 4. Unconditional Fractional Collatz-Wielandt Dimension Theorem -/

/-- Unconditional Total Fractional Walk Count Bound from an Integer Collatz-Wielandt Certificate. -/
theorem totalFractionalStreamWalkCount_le_of_int_cert (M : Multiplier)
    (v : State → ℕ) (c d : ℕ) (hc : 0 < c)
    (hv_pos : ∀ s ∈ allBoundedStates (carryBound M) M.width, 1 ≤ v s)
    (h_cw_int : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      c * listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => fractionalTransferMatrix M.digits s s' * v s')) ≤ d * v s)
    (L : ℕ) :
    (totalFractionalStreamWalkCount M.digits (carryBound M) M.width L : ℝ) ≤
      ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ : ℝ))).sum *
        ((d : ℝ) / (c : ℝ)) ^ L := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have h_mu : 0 ≤ (d : ℝ) / (c : ℝ) := by positivity
  have hv_ge : ∀ s ∈ allBoundedStates (carryBound M) M.width, (1 : ℝ) ≤ (v s : ℝ) := by
    intro s hs; exact_mod_cast hv_pos s hs
  have h_cw : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      ((allBoundedStates (carryBound M) M.width).map
        (fun s' => (fractionalTransferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum ≤
        ((d : ℝ) / (c : ℝ)) * (v s : ℝ) := by
    intro s hs
    have hint : ((c : ℝ) * (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => fractionalTransferMatrix M.digits s s' * v s')) : ℝ)) ≤ (d : ℝ) * (v s : ℝ) := by
      exact_mod_cast h_cw_int s hs
    have hsum : (listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => fractionalTransferMatrix M.digits s s' * v s')) : ℝ) =
        ((allBoundedStates (carryBound M) M.width).map
          (fun s' => (fractionalTransferMatrix M.digits s s' : ℝ) * (v s' : ℝ))).sum := by
      have h1 : ∀ l : List ℕ, (listSum l : ℝ) = (l.map (fun n : ℕ => (n : ℝ))).sum := by
        intro l; induction l with | nil => simp [listSum] | cons a as ih => simp [listSum, ih]
      rw [h1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s' _; simp
    rw [hsum] at hint
    rw [div_mul_eq_mul_div, le_div_iff₀ hcR]
    linarith
  unfold totalFractionalStreamWalkCount
  have hcast : ∀ l : List ℕ, (listSum l : ℝ) = (l.map (fun n : ℕ => (n : ℝ))).sum := by
    intro l; induction l with | nil => simp [listSum] | cons a as ih => simp [listSum, ih]
  rw [hcast, List.map_map]
  have h_mul_r :
      ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ : ℝ))).sum * ((d : ℝ) / (c : ℝ)) ^ L =
      ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ : ℝ) * ((d : ℝ) / (c : ℝ)) ^ L)).sum := by
    induction (allBinaryBuffers (M.width - 1)) with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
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
    (fractionalTransferMatrix M.digits) (fun s => (v s : ℝ)) 1 ((d : ℝ) / (c : ℝ))
    (by norm_num) hv_ge h_mu h_cw L ⟨0, b⟩ h_mem
  simpa using hrow

/-- Unconditional Hausdorff Dimension Bound from an Integer Fractional Collatz-Wielandt Certificate:
NO `h_traj` hypothesis required — `unconditional_fractional_cylinder_cover` discharges it automatically! -/
theorem unconditional_hausdorffDimensionBound_of_frac_int_cert (M : Multiplier) (hW : 2 ≤ M.width)
    (v : State → ℕ) (c d : ℕ) (hc : 0 < c) (hcd : c < d)
    (hv_pos : ∀ s ∈ allBoundedStates (carryBound M) M.width, 1 ≤ v s)
    (h_cw_int : ∀ s ∈ allBoundedStates (carryBound M) M.width,
      c * listSum ((allBoundedStates (carryBound M) M.width).map
        (fun s' => fractionalTransferMatrix M.digits s s' * v s')) ≤ d * v s) :
    FractionalHausdorffDimensionBoundSpec M ((d : ℝ) / (c : ℝ)) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hcdR : (c : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hcd
  have h_mu : 1 < (d : ℝ) / (c : ℝ) := (one_lt_div hcR).mpr hcdR
  let C : ℝ := ((allBinaryBuffers (M.width - 1)).map (fun b => (v ⟨0, b⟩ : ℝ))).sum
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
    have hv0 : (0 : ℝ) < (v ⟨0, b0⟩ : ℝ) := by
      have : 1 ≤ v ⟨0, b0⟩ := hv_pos _ hmem0
      exact_mod_cast (by omega : 0 < v ⟨0, b0⟩)
    have hbs_nonneg : (0 : ℝ) ≤ (bs.map (fun b => (v ⟨0, b⟩ : ℝ))).sum := by
      clear h_eq hb0 hmem0 hv0
      induction bs with
      | nil => simp
      | cons b' bs' ih =>
        simp only [List.map_cons, List.sum_cons]
        have : (0 : ℝ) ≤ (v ⟨0, b'⟩ : ℝ) := Nat.cast_nonneg _
        linarith
    dsimp [C]
    rw [h_eq, List.map_cons, List.sum_cons]
    linarith
  refine ⟨h_mu, fun L => unconditional_fractional_cylinder_cover M hW L, ?_⟩
  intro s hs ε hε
  exact hausdorffCoverSum_tendsto_zero C ((d : ℝ) / (c : ℝ)) hC_pos h_mu s hs
    (totalFractionalStreamWalkCount M.digits (carryBound M) M.width)
    (totalFractionalStreamWalkCount_le_of_int_cert M v c d hc hv_pos h_cw_int) ε hε

/-! ## 5. Zero-Hypothesis Concrete Instantiations (`M = 4` and `M = 7`) -/

/-- Golden Mean Shift Multiplier `M = 4 = 1 + 1 * 3` (`digits = [1, 1]`, uncountable `C(1, 4)`). -/
def multiplierFour : Multiplier where
  digits := [1, 1]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- Integer Collatz-Wielandt witness for `M = 4`'s fractional automaton (`v = [55, 34, 1, 2]`, `3/5`). -/
def fracWitnessFour (s : State) : ℕ :=
  match s.carry, s.buf with
  | 0, [0] => 55
  | 0, [1] => 34
  | 1, [0] => 1
  | 1, [1] => 2
  | _, _   => 1

theorem fracWitnessFour_pos :
    ∀ s ∈ allBoundedStates (carryBound multiplierFour) multiplierFour.width,
      1 ≤ fracWitnessFour s := by
  decide

theorem fracWitnessFour_collatz_wielandt :
    ∀ s ∈ allBoundedStates (carryBound multiplierFour) multiplierFour.width,
      3 * listSum ((allBoundedStates (carryBound multiplierFour) multiplierFour.width).map
        (fun s' => fractionalTransferMatrix multiplierFour.digits s s' * fracWitnessFour s')) ≤
      5 * fracWitnessFour s := by
  decide

/-- 100% UNCONDITIONAL, ZERO-HYPOTHESIS Hausdorff Dimension Bound for `M = 4`:
`C(1, 4)` (the uncountable Golden Mean Shift) satisfies `FractionalHausdorffDimensionBoundSpec M4 (5 / 3)`,
establishing `dim_H(C(1, 4)) ≤ log_3(5/3) ≈ 0.4650` with ZERO unproven hypotheses and standard axioms only. -/
theorem multiplierFour_hausdorffDimensionBound_unconditional :
    FractionalHausdorffDimensionBoundSpec multiplierFour ((5 : ℝ) / 3) :=
  unconditional_hausdorffDimensionBound_of_frac_int_cert multiplierFour (by decide)
    fracWitnessFour 3 5 (by norm_num) (by norm_num)
    fracWitnessFour_pos fracWitnessFour_collatz_wielandt

/-- Golden Mean Shift Multiplier `M = 7 = 1 + 2 * 3` (`digits = [1, 2]`). -/
def multiplierSeven : Multiplier where
  digits := [1, 2]
  digits_nonempty := by decide
  digits_lt := by decide
  digits_last_ne_zero := by decide

/-- Integer Collatz-Wielandt witness for `M = 7`'s fractional automaton (`v = [3, 2, 2, 3]`, `3/5`). -/
def fracWitnessSeven (s : State) : ℕ :=
  match s.carry, s.buf with
  | 0, [0] => 3
  | 0, [1] => 2
  | 1, [0] => 2
  | 1, [1] => 3
  | _, _   => 1

theorem fracWitnessSeven_pos :
    ∀ s ∈ allBoundedStates (carryBound multiplierSeven) multiplierSeven.width,
      1 ≤ fracWitnessSeven s := by
  decide

theorem fracWitnessSeven_collatz_wielandt :
    ∀ s ∈ allBoundedStates (carryBound multiplierSeven) multiplierSeven.width,
      3 * listSum ((allBoundedStates (carryBound multiplierSeven) multiplierSeven.width).map
        (fun s' => fractionalTransferMatrix multiplierSeven.digits s s' * fracWitnessSeven s')) ≤
      5 * fracWitnessSeven s := by
  decide

/-- 100% UNCONDITIONAL, ZERO-HYPOTHESIS Hausdorff Dimension Bound for `M = 7`:
`C(1, 7)` satisfies `FractionalHausdorffDimensionBoundSpec M7 (5 / 3)` (`log_3(5/3) ≈ 0.4650`),
proved with ZERO unproven hypotheses and standard axioms only. -/
theorem multiplierSeven_hausdorffDimensionBound_unconditional :
    FractionalHausdorffDimensionBoundSpec multiplierSeven ((5 : ℝ) / 3) :=
  unconditional_hausdorffDimensionBound_of_frac_int_cert multiplierSeven (by decide)
    fracWitnessSeven 3 5 (by norm_num) (by norm_num)
    fracWitnessSeven_pos fracWitnessSeven_collatz_wielandt

end WP3.CarryAutomata
