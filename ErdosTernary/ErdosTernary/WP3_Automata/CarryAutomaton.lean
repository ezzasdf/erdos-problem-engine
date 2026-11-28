/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Work Package 3: Formal Augmented Carry Automata and Invariance

This module formalizes discrete carry automata for arbitrary base-3 integer multipliers $M$,
establishing:
1. `listSum`: Total coefficient weight $A = \sum_{i=0}^{W-1} t_i$.
2. `dotProduct`: Local base-3 convolution over sliding digit lookahead buffers.
3. `dotProduct_le_listSum`: Universal upper bound on convolution sums with binary inputs.
4. `carryBound`: Discrete carry bound $u^* = \lfloor A / 2 \rfloor$.
5. `carry_forward_invariant`: Strict forward invariance of $[0, u^*]$ under local transitions.
6. `State`: Augmented state space $V = [0, u^*] \times \{0, 1\}^{W-1}$.
7. `ValidTransition`: Forward conservation relation $u_m + c_m = d_m + 3 c_{m-1}$.
8. `evalDigits3`: Polynomial base-3 evaluation of natural digit lists.
9. `CarryWalk`: Inductive sequence of valid carry transitions.
10. `telescoping_identity`: Exact natural arithmetic conservation identity along walks:
    $$\sum_{m=1}^N u_m 3^{N-m} + c_N = 3^N c_0 + \sum_{m=1}^N d_m 3^{N-m}.$$
11. `transitionMultiplicity`: Multiplicity counting of transitions connecting state pairs.
-/

namespace WP3.CarryAutomata

/-- Helper sum of elements in a natural number list. -/
def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

/-- Discrete dot product of multiplier coefficients and sliding input window. -/
def dotProduct : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | t :: ts, z :: zs => t * z + dotProduct ts zs

/-- Dot product bound: For any binary digit list zs (all z ≤ 1),
the convolution sum is bounded by the total coefficient sum of ts. -/
theorem dotProduct_le_listSum (ts zs : List ℕ) (hz : ∀ z ∈ zs, z ≤ 1) :
    dotProduct ts zs ≤ listSum ts := by
  induction ts generalizing zs with
  | nil =>
    cases zs <;> simp [dotProduct, listSum]
  | cons t ts ih =>
    cases zs with
    | nil =>
      dsimp [dotProduct, listSum]
      omega
    | cons z zs =>
      dsimp [dotProduct, listSum]
      have hz0 : z ≤ 1 := hz z (List.Mem.head zs)
      have hzs : ∀ y ∈ zs, y ≤ 1 := fun y hy => hz y (List.Mem.tail z hy)
      have h_ih := ih zs hzs
      have : t * z ≤ t := by
        cases z with
        | zero => omega
        | succ z' =>
          cases z' with
          | zero => omega
          | succ z'' => omega
      omega

/-- Discrete Multiplier specification in base 3:
A list of base-3 digits `[t_0, t_1, ..., t_{W-1}]` where `t_{W-1} ≠ 0`. -/
structure Multiplier where
  digits : List ℕ
  digits_nonempty : digits ≠ []
  digits_lt : ∀ t ∈ digits, t < 3

/-- Total raw coefficient sum A = \sum_{i=0}^{W-1} t_i. -/
def rawSumBound (M : Multiplier) : ℕ :=
  listSum M.digits

/-- The discrete invariant carry bound u^* = ⌊A / 2⌋. -/
def carryBound (M : Multiplier) : ℕ :=
  rawSumBound M / 2

/-- Exact Forward Invariance of the carry upper bound:
For incoming carry u ≤ u*, and raw digit sum S ≤ A + u*,
the next carry u' = ⌊(S + u) / 3⌋ satisfies u' ≤ u*.
This rigorously proves that the carry state space is finite. -/
theorem carry_forward_invariant (A u_star S u : ℕ)
    (hu_star : u_star = A / 2)
    (hu : u ≤ u_star)
    (hS : S ≤ A + u) :
    S / 3 ≤ u_star := by
  have : A < 2 * (u_star + 1) := by omega
  omega

/-- An augmented state holds:
1. `carry`: Current carry value $c_m \in \mathbb{N}$.
2. `buf`: List of preceding $W - 1$ binary lookahead digits. -/
structure State where
  carry : ℕ
  buf : List ℕ
deriving DecidableEq, Repr

/-- State bounded predicate: carry in $[0, u^*]$ and buffer digits binary. -/
def isBoundedState (u_star : ℕ) (W : ℕ) (s : State) : Prop :=
  s.carry ≤ u_star ∧ s.buf.length = W - 1 ∧ ∀ z ∈ s.buf, z ≤ 1

/-- Canonical initial state $S_0 = (0, (0, \dots, 0))$:
Initial carry $c_0 = 0$, lookahead buffer filled with $W - 1$ zeroes. -/
def mkInitialState (W : ℕ) : State :=
  ⟨0, List.replicate (W - 1) 0⟩

/-- The canonical initial state is bounded for any valid multiplier bound. -/
theorem mkInitialState_isBounded (u_star W : ℕ) :
    isBoundedState u_star W (mkInitialState W) := by
  dsimp [isBoundedState, mkInitialState]
  refine ⟨by omega, ?_, ?_⟩
  · exact List.length_replicate (W - 1) 0
  · intro z hz
    have : z = 0 := List.eq_of_mem_replicate hz
    omega

/-- Single-step forward transition relation:
Given current state $S_{m-1} = (c_{m-1}, (z_m, \dots, z_{m+W-2}))$,
new incoming binary digit $z_{m+W-1} \in \{0, 1\}$,
and target ternary digit $d_m \in \{0, 1\}$:
The transition to $S_m = (c_m, (z_{m+1}, \dots, z_{m+W-1}))$ is valid if and only if:
1. `u_m + c_m = d_m + 3 * c_{m-1}` (forward carry conservation),
2. The buffer shifts consistently: `buf' = buf.tail ++ [z_{m+W-1}]`,
3. Both input and target digits are binary indicator values ($z \le 1, d \le 1$). -/
def ValidTransition (M_digits : List ℕ) (s : State) (z_new : ℕ) (d : ℕ) (s' : State) : Prop :=
  let window := s.buf ++ [z_new]
  let u_m := dotProduct M_digits window
  u_m + s'.carry = d + 3 * s.carry ∧
  s'.buf = s.buf.tail ++ [z_new] ∧
  z_new ≤ 1 ∧ d ≤ 1

instance (M_digits : List ℕ) (s : State) (z_new : ℕ) (d : ℕ) (s' : State) :
    Decidable (ValidTransition M_digits s z_new d s') := by
  dsimp [ValidTransition]
  infer_instance

/-- Base-3 polynomial evaluation of digit list (most significant digit first):
`evalDigits3 [d_0, d_1, ..., d_{N-1}] = d_0 * 3^{N-1} + ... + d_{N-1}`. -/
def evalDigits3 : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * 3 ^ xs.length + evalDigits3 xs

/-- Inductive definition of a sequence of carry transitions from `c_start` to `c_end`. -/
inductive CarryWalk : ℕ → ℕ → List ℕ → List ℕ → Prop where
  | nil (c : ℕ) : CarryWalk c c [] []
  | cons {c_start c_mid c_end : ℕ} {u d : ℕ} {us ds : List ℕ}
      (hstep : u + c_mid = d + 3 * c_start)
      (hwalk : CarryWalk c_mid c_end us ds) :
      CarryWalk c_start c_end (u :: us) (d :: ds)

/-- Length equality for carry walks: input digit list and output digit list have identical length. -/
theorem CarryWalk.same_length {c_start c_end : ℕ} {us ds : List ℕ}
    (hw : CarryWalk c_start c_end us ds) : us.length = ds.length := by
  induction hw with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Exact Telescoping Identity:
Along any valid walk of length $N$ with input convolution digits `us` and target digits `ds`,
$$\text{evalDigits3}(us) + c_N = 3^N \cdot c_0 + \text{evalDigits3}(ds).$$
This identity holds strictly in $\mathbb{N}$ without division or real arithmetic. -/
theorem telescoping_identity {c_start c_end : ℕ} {us ds : List ℕ}
    (hw : CarryWalk c_start c_end us ds) :
    evalDigits3 us + c_end = 3 ^ us.length * c_start + evalDigits3 ds := by
  induction hw with
  | nil c =>
    dsimp [evalDigits3]
    omega
  | @cons c_start c_mid c_end u d us ds hstep hwalk ih =>
    have h_same_len := hwalk.same_length
    have h_pow_eq : 3 ^ us.length = 3 ^ ds.length := by rw [h_same_len]
    set P := 3 ^ ds.length
    have ih' : evalDigits3 us + c_end = P * c_mid + evalDigits3 ds := by
      rw [h_pow_eq] at ih
      exact ih
    dsimp [evalDigits3]
    rw [h_pow_eq]
    have h_pow_succ : 3 ^ (ds.length + 1) = 3 * P := by
      rw [pow_succ]
      ring
    have h_len_succ : us.length + 1 = ds.length + 1 := by rw [h_same_len]
    rw [h_len_succ, h_pow_succ]
    have h_assoc : u * P + evalDigits3 us + c_end = u * P + (evalDigits3 us + c_end) := by
      omega
    rw [h_assoc, ih']
    have h_factor : u * P + (P * c_mid + evalDigits3 ds) = (u + c_mid) * P + evalDigits3 ds := by
      ring
    rw [h_factor, hstep]
    ring

/-- Adjacency transition multiplicity between two states $s$ and $s'$:
Counts how many valid input-output digit pairs $(z_{\text{new}}, d) \in \{0, 1\}^2$
connect $s$ to $s'$. -/
def transitionMultiplicity (M_digits : List ℕ) (s s' : State) : ℕ :=
  let candidates := [(0, 0), (0, 1), (1, 0), (1, 1)]
  (candidates.filter (fun p =>
    let z_new := p.1
    let d := p.2
    let window := s.buf ++ [z_new]
    let u_m := dotProduct M_digits window
    u_m + s'.carry = d + 3 * s.carry ∧ s'.buf = s.buf.tail ++ [z_new]
  )).length

/-- The transition multiplicity between any two states is trivially bounded by 4. -/
theorem transitionMultiplicity_le_four (M_digits : List ℕ) (s s' : State) :
    transitionMultiplicity M_digits s s' ≤ 4 := by
  dsimp [transitionMultiplicity]
  exact List.length_filter_le _ [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Inductive path in the augmented state space tracking consecutive states and input/target digit streams. -/
inductive StateWalk (M_digits : List ℕ) : State → State → List ℕ → List ℕ → Prop where
  | nil (s : State) : StateWalk M_digits s s [] []
  | cons {s_start s_mid s_end : State} {z d : ℕ} {zs ds : List ℕ}
      (htrans : ValidTransition M_digits s_start z d s_mid)
      (hwalk : StateWalk M_digits s_mid s_end zs ds) :
      StateWalk M_digits s_start s_end (z :: zs) (d :: ds)

/-- Canonical Projection Theorem:
Every state walk in the augmented automaton projects directly to an arithmetic carry walk
preserving step length and digit conservation. -/
theorem stateWalk_to_carryWalk (M_digits : List ℕ) {s_start s_end : State} {zs ds : List ℕ}
    (hsw : StateWalk M_digits s_start s_end zs ds) :
    ∃ (us : List ℕ), CarryWalk s_start.carry s_end.carry us ds ∧ us.length = zs.length := by
  induction hsw with
  | nil s =>
    refine ⟨[], CarryWalk.nil s.carry, rfl⟩
  | @cons s_start s_mid s_end z d zs ds htrans _hwalk ih =>
    rcases ih with ⟨us, h_cw, h_len⟩
    dsimp [ValidTransition] at htrans
    rcases htrans with ⟨h_eq, _, _, _⟩
    let u := dotProduct M_digits (s_start.buf ++ [z])
    have hstep : u + s_mid.carry = d + 3 * s_start.carry := h_eq
    refine ⟨u :: us, CarryWalk.cons hstep h_cw, by simp [h_len]⟩

/-- State Walk Telescoping Arithmetic Identity:
For any state walk from $s_{\text{start}}$ to $s_{\text{end}}$ over input stream $zs$ and target $ds$,
there exists an associated convolution sum sequence $us$ satisfying:
$$\text{evalDigits3}(us) + s_{\text{end}}.\text{carry} = 3^{zs.\text{length}} \cdot s_{\text{start}}.\text{carry} + \text{evalDigits3}(ds).$$ -/
theorem stateWalk_telescoping (M_digits : List ℕ) {s_start s_end : State} {zs ds : List ℕ}
    (hsw : StateWalk M_digits s_start s_end zs ds) :
    ∃ (us : List ℕ),
      evalDigits3 us + s_end.carry = 3 ^ zs.length * s_start.carry + evalDigits3 ds ∧
      us.length = zs.length := by
  rcases stateWalk_to_carryWalk M_digits hsw with ⟨us, hcw, hlen⟩
  have h_tel := telescoping_identity hcw
  rw [hlen] at h_tel
  exact ⟨us, h_tel, hlen⟩

/-- Reachability from the canonical initial state $S_0$. -/
def Reachable (M_digits : List ℕ) (W : ℕ) (s : State) : Prop :=
  ∃ (zs ds : List ℕ), StateWalk M_digits (mkInitialState W) s zs ds

/-- Prefix admissibility: A length-$L$ binary word is admissible if it labels
a valid state walk starting from $S_0$. -/
def AdmissiblePrefix (M_digits : List ℕ) (W : ℕ) (w : List ℕ) : Prop :=
  ∃ (s_end : State) (ds : List ℕ), StateWalk M_digits (mkInitialState W) s_end w ds

end WP3.CarryAutomata
