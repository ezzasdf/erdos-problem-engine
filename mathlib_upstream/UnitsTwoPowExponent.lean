/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Universal Unit Exponent Bound and Exact Group Exponent for `(ZMod (2 ^ n))ˣ`

Staged companion candidate for `Mathlib.RingTheory.ZMod.UnitsCyclic` (held locally until
PR #46737 merges into Mathlib `master`).

## Main Results
- `ZMod.units_two_pow_pow_eq_one`: For `3 ≤ n` and any `u : (ZMod (2 ^ n))ˣ`,
  `u ^ (2 ^ (n - 2)) = 1`.
  (Strictly requires `3 ≤ n`: for `n = 2`, `3 ∈ (ZMod 4)ˣ` has order `2`, while `2 ^ (2 - 2) = 1`.)
- `ZMod.exponent_units_two_pow`: For `3 ≤ n`, `Monoid.exponent (ZMod (2 ^ n))ˣ = 2 ^ (n - 2)`.
-/

namespace ZMod

/-- For `3 ≤ n`, every unit `u` of `ZMod (2 ^ n)` satisfies `u ^ (2 ^ (n - 2)) = 1`.
Note that this fails for `n = 2`, where `3 ∈ (ZMod 4)ˣ` has order `2` while `2 ^ (2 - 2) = 1`. -/
theorem units_two_pow_pow_eq_one {n : ℕ} (hn : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ) :
    u ^ (2 ^ (n - 2)) = 1 := by
  let e := unitsTwoPowMulEquiv n (by omega)
  apply e.injective
  rw [map_pow, map_one]
  obtain ⟨a, b⟩ := e u
  ext
  · change a ^ (2 ^ (n - 2)) = 1
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : n - 2 ≠ 0)
    rw [hk, pow_mul]
    have ha : a ^ 2 = 1 :=
      Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]; left; decide)
    rw [ha, one_pow]
  · change b ^ (2 ^ (n - 2)) = 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])

/-- For `3 ≤ n`, the exponent of the unit group `(ZMod (2 ^ n))ˣ` is `2 ^ (n - 2)`. -/
theorem exponent_units_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Monoid.exponent (ZMod (2 ^ n))ˣ = 2 ^ (n - 2) := by
  apply Nat.dvd_antisymm
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one (units_two_pow_pow_eq_one hn)
  · have h5 : orderOf (unitFive (n := n)) = 2 ^ (n - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      rw [← orderOf_units, coe_unitFive, orderOf_five, Nat.add_sub_cancel_right]
    rw [← h5]
    exact Monoid.order_dvd_exponent (unitFive (n := n))

end ZMod
