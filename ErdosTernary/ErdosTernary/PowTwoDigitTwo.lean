/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the PolyForm Strict License 1.0.0 as described in the file LICENSE-CODE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Erdős Ternary Conjecture: Powers of 2 and Digit 2 in Base 3

Proves the exact ternary digit behavior of powers of 2 for small exponents:
The only powers $2^k$ for $k \le 16$ that omit digit 2 in base 3 are:
$2^0 = 1$, $2^2 = 4$, and $2^8 = 256$.

All results are kernel-verified by rewriting with Mathlib's `Nat.digits`
equations and reducing, with standard axioms only (zero custom axioms, zero
`native_decide`).
-/

namespace ErdosTernary.PowersOfTwo

/-- A natural number omits the digit 2 in base 3. -/
def omitsDigitTwo (n : ℕ) : Prop :=
  2 ∉ Nat.digits 3 n

instance (n : ℕ) : Decidable (omitsDigitTwo n) :=
  inferInstanceAs (Decidable (2 ∉ Nat.digits 3 n))

/-- Powers of 2 omitting digit 2 in base 3. -/
theorem pow0_omits_two : omitsDigitTwo (2 ^ 0) := by simp [omitsDigitTwo]
theorem pow1_has_two   : ¬ omitsDigitTwo (2 ^ 1) := by simp [omitsDigitTwo]
theorem pow2_omits_two : omitsDigitTwo (2 ^ 2) := by simp [omitsDigitTwo]
theorem pow3_has_two   : ¬ omitsDigitTwo (2 ^ 3) := by simp [omitsDigitTwo]
theorem pow4_has_two   : ¬ omitsDigitTwo (2 ^ 4) := by simp [omitsDigitTwo]
theorem pow5_has_two   : ¬ omitsDigitTwo (2 ^ 5) := by simp [omitsDigitTwo]
theorem pow6_has_two   : ¬ omitsDigitTwo (2 ^ 6) := by simp [omitsDigitTwo]
theorem pow7_has_two   : ¬ omitsDigitTwo (2 ^ 7) := by simp [omitsDigitTwo]
theorem pow8_omits_two : omitsDigitTwo (2 ^ 8) := by simp [omitsDigitTwo]
theorem pow9_has_two   : ¬ omitsDigitTwo (2 ^ 9) := by simp [omitsDigitTwo]
theorem pow10_has_two  : ¬ omitsDigitTwo (2 ^ 10) := by simp [omitsDigitTwo]
theorem pow11_has_two  : ¬ omitsDigitTwo (2 ^ 11) := by simp [omitsDigitTwo]
theorem pow12_has_two  : ¬ omitsDigitTwo (2 ^ 12) := by simp [omitsDigitTwo]
theorem pow13_has_two  : ¬ omitsDigitTwo (2 ^ 13) := by simp [omitsDigitTwo]
theorem pow14_has_two  : ¬ omitsDigitTwo (2 ^ 14) := by simp [omitsDigitTwo]
theorem pow15_has_two  : ¬ omitsDigitTwo (2 ^ 15) := by simp [omitsDigitTwo]
theorem pow16_has_two  : ¬ omitsDigitTwo (2 ^ 16) := by simp [omitsDigitTwo]

/-- Exact classification of powers of 2 omitting digit 2 for k ≤ 16. -/
theorem erdos_classification_up_to_16 (k : ℕ) (hk : k ≤ 16) :
    omitsDigitTwo (2 ^ k) ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
  interval_cases k <;> simp [omitsDigitTwo]

end ErdosTernary.PowersOfTwo
