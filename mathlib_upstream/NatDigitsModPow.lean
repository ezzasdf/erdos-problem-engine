/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Pointwise Digit Identities Modulo and Divided by Powers of the Base

Staged upstream candidate for `Mathlib.Data.Nat.Digits.Lemmas` (placed alongside `Nat.getD_digits`).

## Main Results
- `Nat.getD_digits_div_pow`: `(digits b (n / b ^ k)).getD i 0 = (digits b n).getD (i + k) 0`
- `Nat.getD_digits_mod_pow`:
  `(digits b (n % b ^ k)).getD i 0 = if i < k then (digits b n).getD i 0 else 0`
-/

namespace Nat

/-- Shifting a base-`b` representation right by `k` digits corresponds to dividing by `b ^ k`. -/
theorem getD_digits_div_pow (n k i : ℕ) {b : ℕ} (h : 2 ≤ b) :
    (digits b (n / b ^ k)).getD i 0 = (digits b n).getD (i + k) 0 := by
  rw [getD_digits _ _ h, getD_digits _ _ h, Nat.div_div_eq_div_mul, ← pow_add, add_comm]

/-- Reducing `n` modulo `b ^ k` preserves its first `k` base-`b` digits and zeroes all higher
digits. -/
theorem getD_digits_mod_pow (n k i : ℕ) {b : ℕ} (h : 2 ≤ b) :
    (digits b (n % b ^ k)).getD i 0 = if i < k then (digits b n).getD i 0 else 0 := by
  rw [getD_digits _ _ h]
  split_ifs with hik
  · rw [getD_digits _ _ h]
    have hk : k = i + (k - i) := (Nat.add_sub_cancel' hik.le).symm
    have hdvd : b ∣ b ^ (k - i) := dvd_pow_self b (by omega)
    rw [hk, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdvd]
  · have hlt : n % b ^ k < b ^ i :=
      (Nat.mod_lt _ (pow_pos (by omega) k)).trans_le
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hik))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-! ### Edge-Case Verification (`k = 0`, `i = k`, `i > k`, `i < k`) -/

example (n i : ℕ) {b : ℕ} (h : 2 ≤ b) :
    (digits b (n % b ^ 0)).getD i 0 = 0 := by
  rw [getD_digits_mod_pow n 0 i h]
  simp

example (n k : ℕ) {b : ℕ} (h : 2 ≤ b) :
    (digits b (n % b ^ k)).getD k 0 = 0 := by
  rw [getD_digits_mod_pow n k k h]
  simp

example (n k i : ℕ) {b : ℕ} (h : 2 ≤ b) (hi : k < i) :
    (digits b (n % b ^ k)).getD i 0 = 0 := by
  rw [getD_digits_mod_pow n k i h]
  simp [hi.not_gt]

example (n k i : ℕ) {b : ℕ} (h : 2 ≤ b) (hi : i < k) :
    (digits b (n % b ^ k)).getD i 0 = (digits b n).getD i 0 := by
  rw [getD_digits_mod_pow n k i h]
  simp [hi]

end Nat
