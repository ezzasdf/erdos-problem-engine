/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Elementary 2-Adic Lifting and Unit Order Bounds

This module establishes elementary 2-adic quadratic lifting lemmas for odd natural
numbers and proves the universal exponent bound for odd integers modulo $2^n$:
for all $n \ge 3$ and any odd $a$, $a^{2^{n-2}} \equiv 1 \pmod{2^n}$.
(Note: This module formalizes elementary 2-adic lifting and order bounds rather
than the full classical Lifting The Exponent $v_2$ valuation formula.)

## Main Formalized Theorems:
1. `IsOdd`: Formal definition of odd natural numbers ($a \equiv 1 \pmod 2$).
2. `odd_sq_mod_eight`: Every odd integer satisfies $a^2 \equiv 1 \pmod 8$.
3. `pow_two_succ_sub_one`: Factorization $a^{2^{k+1}} - 1 = (a^{2^k} - 1)(a^{2^k} + 1)$.
4. `sq_mod_two_pow_succ`: Quadratic lifting step $(1 + c \cdot 2^m)^2 \equiv 1 \pmod{2^{m+1}}$ for $m \ge 3$.
5. `unit_mod_two_pow_order_bound`: For all $n \ge 3$ and any odd $a$,
   $$a^{2^{n-2}} \equiv 1 \pmod{2^n}.$$
   Hence the exponent of the group of units `(ℤ / 2^n ℤ)ˣ` divides $2^{n-2}$.
6. `order_of_three_mod_eight`: The element $3$ has order $2$ in `(ℤ / 8ℤ)ˣ`.
-/

namespace WP1.TwoAdicLTE

/-- Parity: An integer is odd if its remainder modulo 2 is 1. -/
def IsOdd (n : ℕ) : Prop := n % 2 = 1

/-- Odd square mod 8 identity: Every odd number squared is 1 mod 8. -/
theorem odd_sq_mod_eight (a : ℕ) (ha : IsOdd a) : (a ^ 2) % 8 = 1 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
    dsimp [IsOdd] at ha
    omega
  have hsq : a ^ 2 % 8 = (a % 8 * (a % 8)) % 8 := by
    rw [Nat.pow_two, Nat.mul_mod]
  rcases ha8 with h | h | h | h
  · rw [hsq, h]
  · rw [hsq, h]
  · rw [hsq, h]
  · rw [hsq, h]

/-- Difference of squares factoring for ℕ: (X + 1)^2 - 1 = ((X + 1) - 1) * ((X + 1) + 1). -/
theorem nat_diff_sq (X : ℕ) : (X + 1) * (X + 1) - 1 = ((X + 1) - 1) * ((X + 1) + 1) := by
  have h1 : (X + 1) * (X + 1) = X * (X + 2) + 1 := by ring
  have h2 : ((X + 1) - 1) * ((X + 1) + 1) = X * (X + 2) := by
    rw [Nat.add_sub_cancel]
  rw [h1, Nat.add_sub_cancel, h2]

/-- Difference of squares factoring for 2-adic lifting:
a^(2^(k+1)) - 1 = (a^(2^k) - 1) * (a^(2^k) + 1). -/
theorem pow_two_succ_sub_one (a k : ℕ) :
    a ^ (2 ^ (k + 1)) - 1 = (a ^ (2 ^ k) - 1) * (a ^ (2 ^ k) + 1) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.pow_mul]
  have hsq : (a ^ (2 ^ k)) ^ 2 = (a ^ (2 ^ k)) * (a ^ (2 ^ k)) := Nat.pow_two _
  rw [hsq]
  generalize a ^ (2 ^ k) = X
  cases X with
  | zero => rfl
  | succ X =>
    exact nat_diff_sq X

/-- Modulo quotient representation: If X % M = 1, then X = 1 + c * M. -/
theorem eq_one_add_mul_of_mod_one (X M : ℕ) (hX : X % M = 1) : ∃ c, X = 1 + c * M := by
  use X / M
  have h := (Nat.div_add_mod X M).symm
  rw [hX] at h
  have h2 : M * (X / M) + 1 = 1 + (X / M) * M := by
    rw [Nat.add_comm, Nat.mul_comm]
  exact h.trans h2

/-- Quadratic lifting step: (1 + c * 2^m)^2 ≡ 1 (mod 2^(m+1)) for any m ≥ 3. -/
theorem sq_mod_two_pow_succ (c m : ℕ) (hm : 3 ≤ m) :
    (1 + c * 2 ^ m) ^ 2 % (2 ^ (m + 1)) = 1 := by
  have hsq : (1 + c * 2 ^ m) ^ 2 = (1 + c * 2 ^ m) * (1 + c * 2 ^ m) := Nat.pow_two _
  rw [hsq]
  have h1 : (2 ^ m) * (2 ^ m) = 2 ^ (2 * m) := by
    rw [← Nat.pow_add]
    have : m + m = 2 * m := by omega
    rw [this]
  have h2 : 2 * (c * 2 ^ m) = c * 2 ^ (m + 1) := by
    calc
      2 * (c * 2 ^ m) = c * (2 ^ m * 2) := by ring
      _ = c * 2 ^ (m + 1) := by rfl
  have hmul : (1 + c * 2 ^ m) * (1 + c * 2 ^ m) = 1 + c * 2 ^ (m + 1) + c ^ 2 * 2 ^ (2 * m) := by
    calc
      (1 + c * 2 ^ m) * (1 + c * 2 ^ m)
        = 1 + 2 * (c * 2 ^ m) + c ^ 2 * (2 ^ m * 2 ^ m) := by ring
      _ = 1 + c * 2 ^ (m + 1) + c ^ 2 * 2 ^ (2 * m) := by rw [h2, h1]
  rw [hmul]
  have hle : m + 1 ≤ 2 * m := by omega
  have hdvd : 2 ^ (m + 1) ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 hle
  rcases hdvd with ⟨d, hd⟩
  rw [hd]
  have : 1 + c * 2 ^ (m + 1) + c ^ 2 * (2 ^ (m + 1) * d) =
         1 + (c + c ^ 2 * d) * 2 ^ (m + 1) := by ring
  rw [this, Nat.add_mul_mod_self_right]
  have hpos : 2 ^ (m + 1) > 1 := Nat.one_lt_two_pow (by omega)
  exact Nat.mod_eq_of_lt hpos

/-- Universal Order Bound for Units mod 2^n:
For any odd integer a and any n ≥ 3,
  a^(2^(n-2)) ≡ 1 (mod 2^n).
This formally bounds the exponent of the group (ℤ / 2^n ℤ)ˣ by 2^(n-2). -/
theorem unit_mod_two_pow_order_bound (a : ℕ) (ha : IsOdd a) :
    ∀ n ≥ 3, (a ^ (2 ^ (n - 2))) % (2 ^ n) = 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact odd_sq_mod_eight a ha
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    have hpow_succ : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) * 2 := by
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hpow_sq : a ^ (2 ^ (m + 1 - 2)) = (a ^ (2 ^ (m - 2))) ^ 2 := by
      rw [hpow_succ, Nat.pow_mul]
    have h_c := eq_one_add_mul_of_mod_one (a ^ (2 ^ (m - 2))) (2 ^ m) ih
    rcases h_c with ⟨c, hc⟩
    rw [hpow_sq, hc]
    exact sq_mod_two_pow_succ c m hm

/-- The element 3 has order dividing 2 mod 8: 3^2 ≡ 1 (mod 8). -/
theorem three_sq_mod_eight : (3 ^ 2) % 8 = 1 := by decide

/-- The element 3 has order strictly greater than 1 mod 8: 3 ≢ 1 (mod 8). -/
theorem three_not_one_mod_eight : 3 % 8 ≠ 1 := by decide

/-- Exact order of 3 mod 8 is 2: 3^1 ≢ 1 (mod 8) and 3^2 ≡ 1 (mod 8). -/
theorem order_of_three_mod_eight : 3 % 8 ≠ 1 ∧ (3 ^ 2) % 8 = 1 :=
  ⟨three_not_one_mod_eight, three_sq_mod_eight⟩

/-- Maximal order of 3 mod 16: 3^2 ≢ 1 (mod 16) and 3^4 ≡ 1 (mod 16). -/
theorem order_of_three_mod_sixteen : (3 ^ 2) % 16 ≠ 1 ∧ (3 ^ 4) % 16 = 1 := by
  decide

/-- Maximal order of 5 mod 16: 5^2 ≢ 1 (mod 16) and 5^4 ≡ 1 (mod 16). -/
theorem order_of_five_mod_sixteen : (5 ^ 2) % 16 ≠ 1 ∧ (5 ^ 4) % 16 = 1 := by
  decide

end WP1.TwoAdicLTE

#print axioms WP1.TwoAdicLTE.odd_sq_mod_eight
#print axioms WP1.TwoAdicLTE.pow_two_succ_sub_one
#print axioms WP1.TwoAdicLTE.sq_mod_two_pow_succ
#print axioms WP1.TwoAdicLTE.unit_mod_two_pow_order_bound
#print axioms WP1.TwoAdicLTE.order_of_three_mod_sixteen
