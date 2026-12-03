/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.Tactic

#eval (5 : Nat) % 0
#check @Nat.mod_zero
#check @Nat.zero_mod

example : (5 : Nat) % 0 = 0 := by native_decide
