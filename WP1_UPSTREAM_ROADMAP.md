# Work Package 1: Upstream Mathematical Foundations Roadmap

**Project:** Erdős Multi-Model Verification Engine (EMVE)  
**Lead:** Ezzeldin Ashraf Mohamed Shafey Wahba (`@ezzasdf`)  
**Scope:** Months 1–2 ($10,000 funding milestone)  
**Status:** In Active Execution (PR 1 Green on Mathlib Review Queue; Core Modules Modernized)

---

## 1. Executive Summary

Work Package 1 (WP1) establishes the verified mathematical foundations required for both the Erdős ternary verification engine and its AI reasoning benchmark (WP2). Rather than keeping arithmetic lemmas isolated in an internal repository, WP1 packages and upstreams reusable modular arithmetic decompositions directly into Lean 4’s standard library (**Mathlib**), while modernizing the local engine to modern toolchains (`v4.37.0-rc1` / latest stable).

---

## 2. Status of Mathlib Contributions

### Item 1.1: Explicit Direct Product Decomposition of $(\mathbb{Z}/2^n\mathbb{Z})^\times$ (COMPLETE / IN REVIEW)
- **Upstream Location:** `Mathlib.RingTheory.ZMod.UnitsCyclic`
- **Pull Request:** [leanprover-community/mathlib4#46737](https://github.com/leanprover-community/mathlib4/pull/46737)
- **CI Status:** **100% Green** (`Build`, `Lint style`, `Test and lint`, `Upload to cache` all passed).
- **Review Queue:** Undrafted (`isDraft: false`) and tracked on the [Mathlib Review Dashboard](https://leanprover-community.github.io/queueboard/on_the_queue.html?search=46737).
- **Core Results Formalized:**
  - `unitsTwoPowAddTwoMulEquiv (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ n))`
  - `unitsTwoPowMulEquiv (n : ℕ) (hn : 2 ≤ n) : (ZMod (2 ^ n))ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 2)))`
  - Internal product homomorphism `prodSubgroupsMulHom` and equivalence `prodMulEquivOfIsComplement'` for commutative groups.
  - Subgroup generator equivalence `zpowersMulEquivZMod`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms.

---

## 3. Upstream Pipeline: Next Target Candidates

Following community feedback from Kevin Buzzard, Junyan Xu, and Aaron Liu, the following self-contained modules in `ErdosTernary` are prepared for staged upstreaming:

### Item 1.2: Elementary 2-Adic Order Bounds on $\mathbb{N}$ (`TwoAdicLTE`)
- **Source File:** `ErdosTernary/ErdosTernary/WP1_LTE/TwoAdicLTE.lean`
- **Target Location:** `Mathlib.Data.Nat.ModEq` / `Mathlib.Data.Nat.TwoAdic`
- **Mathematical Value:** Provides elementary quadratic Hensel lifting and order bounds for all odd natural numbers on `ℕ` without requiring the `ZMod` quotient ring hierarchy.
- **Theorems:**
  1. `odd_sq_mod_eight (a : ℕ) (ha : a % 2 = 1) : (a ^ 2) % 8 = 1`
  2. `pow_two_succ_sub_one (a k : ℕ) : a ^ (2 ^ (k + 1)) - 1 = (a ^ (2 ^ k) - 1) * (a ^ (2 ^ k) + 1)`
  3. `sq_mod_two_pow_succ (c m : ℕ) (hm : 3 ≤ m) : (1 + c * 2 ^ m) ^ 2 % (2 ^ (m + 1)) = 1`
  4. `unit_mod_two_pow_order_bound (a : ℕ) (ha : a % 2 = 1) : ∀ n ≥ 3, (a ^ (2 ^ (n - 2))) % (2 ^ n) = 1`
  5. `order_of_three_mod_eight` and `order_of_three_mod_sixteen` (elementary generators).
- **Verification:** Successfully verified on remote `kali` against modern Mathlib toolchain with standard axioms only.

### Item 1.3: Base-$b$ Digit-Modular Invariance (`Nat.digits`)
- **Source File:** `ErdosTernary/ErdosTernary/NarkiewiczBound.lean`
- **Target Location:** `Mathlib.Data.Nat.Digits.Lemmas`
- **Mathematical Value:** Connects `Nat.digits b m` to arithmetic modulo $b^K$. Currently missing from Mathlib for arbitrary base $b \ge 2$.
- **Theorems:**
  1. **Low-digit preservation:** For any base $b \ge 2$ and index $i < K$,
     $$\text{digit}_b(m \pmod{b^K}, i) = \text{digit}_b(m, i).$$
  2. **High-digit vanishing:** For any base $b \ge 2$ and index $i \ge K$,
     $$\text{digit}_b(m \pmod{b^K}, i) = 0.$$
  3. **Cantor set stability:** Reduction modulo $3^K$ preserves membership in the base-3 Cantor submonoid.

---

## 4. Modernization of the Core Engine

### Elimination of Custom Axioms & `native_decide`
- In earlier legacy versions (`v4.12.0`), `ErdosTernary/ErdosTernary/PowTwoDigitTwo.lean` relied on:
  - Custom recursive functions `ternaryAux` and `toTernary`.
  - External C++ evaluation (`by native_decide`).
  - Unproven `#eval` comments for exponents where the kernel timed out.
- **Modernized Status:**
  - Refactored to standard `Mathlib.Data.Nat.Digits.Lemmas`.
  - Replaced `native_decide` with pure kernel `decide` and `interval_cases`.
  - **Formally Proved Theorem:**
    ```lean
    theorem erdos_classification_up_to_16 (k : ℕ) (hk : k ≤ 16) :
        omitsDigitTwo (2 ^ k) ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
      interval_cases k <;> decide
    ```
  - Eliminates all custom axioms; kernel-verified in $<1$ second on modern Mathlib.

---

## 5. WP1 Milestone Deliverables & Timeline

| Timeline | Milestone Deliverable | Acceptance Criteria |
| :--- | :--- | :--- |
| **Month 1, Week 1–2** | **Mathlib PR #46737 Merge** | Address maintainer review comments; PR merged by `bors` into Mathlib master. |
| **Month 1, Week 3–4** | **TwoAdicLTE Upstream Submission** | Package elementary 2-adic order bounds on `ℕ` into Mathlib PR #2. |
| **Month 2, Week 1–2** | **Digit-Modular Invariance Submission** | Package generalized `digit_b_mod_pow` into `Mathlib.Data.Nat.Digits.Lemmas`. |
| **Month 2, Week 3–4** | **Engine Toolchain Migration** | Bump `ErdosTernary/lakefile.lean` to current Mathlib stable release; zero deprecation warnings. |

---

*Document finalized November 30, 2026. Maintained in canonical repository `ezzasdf/erdos-problem-engine`.*
