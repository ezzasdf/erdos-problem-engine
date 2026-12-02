# Work Package 1: Upstream Mathematical Foundations Roadmap

**Project:** Erdős Multi-Model Verification Engine (EMVE)  
**Lead:** Ezzeldin Ashraf Mohamed Shafey Wahba (`@ezzasdf`)  
**Scope:** Months 1–2 ($10,000 funding milestone)  
**Status:** In Active Execution (PR 1 Green on Mathlib Review Queue; Core Modules Standalone-Verified)

---

## 1. Executive Summary

Work Package 1 (WP1) establishes the verified mathematical foundations required for both the Erdős ternary verification engine and its AI reasoning benchmark (WP2). Rather than keeping arithmetic lemmas isolated in an internal repository, WP1 packages and upstreams reusable modular arithmetic decompositions directly into Lean 4’s standard library (**Mathlib**), while preparing the repository for migration from its legacy pin (`v4.12.0`) to a modern stable Mathlib release.

> [!NOTE]
> **Toolchain Status Clarification:** The main repository `ErdosTernary/lakefile.lean` is currently pinned to `leanprover/lean4:v4.12.0`. Standalone core mathematical modules (`TwoAdicLTE`, `PowTwoDigitTwo`) have been ported and verified on remote build environments against modern Mathlib toolchains (`leanprover/lean4:v4.37.0-rc1`). Full repository migration will take place in Month 2.

---

## 2. Status of Mathlib Contributions

### Item 1.1: Explicit Direct Product Decomposition of $(\mathbb{Z}/2^n\mathbb{Z})^\times$ (SUBMITTED / IN REVIEW)
- **Upstream Location:** `Mathlib.RingTheory.ZMod.UnitsCyclic`
- **Pull Request:** [leanprover-community/mathlib4#46737](https://github.com/leanprover-community/mathlib4/pull/46737)
- **Status:** **Ready for Review** (`isDraft: false`), awaiting maintainer review.
- **CI Status:** **100% Green** (`ci (fork) / Build`, `ci (fork) / Lint style`, `ci (fork) / Test and lint`, `ci (fork) / Upload to cache` all passed).
- **Review Queue:** Tracked on the official [Mathlib Review Dashboard (PR 46737)](https://leanprover-community.github.io/queueboard/on_the_queue.html?search=46737).
- **Core Results Formalized:**
  - `unitsTwoPowAddTwoMulEquiv (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ n))`
  - `unitsTwoPowMulEquiv (n : ℕ) (hn : 2 ≤ n) : (ZMod (2 ^ n))ˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 2)))`
  - Internal product homomorphism `prodSubgroupsMulHom` and equivalence `prodMulEquivOfIsComplement'` for commutative groups.
  - Subgroup generator equivalence `zpowersMulEquivZMod`.
- **Axioms:** Strictly standard foundations `[propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom axioms.

---

## 3. Mathlib Coverage Audit & Candidate Evaluation

A theorem being useful to EMVE does not automatically mean it belongs in Mathlib. Upstream contributions must provide **reusable, minimal mathematics** that fits naturally into Mathlib's mathematical architecture. We do not open upstream PRs merely to meet the calendar; mathematical fit, maintainability, and clean review come first.

### Mathlib Coverage Audit Findings

| Mathematical Fact | Existing Mathlib Status | Genuine Gap / Missing Reusable Result |
| :--- | :--- | :--- |
| **Odd squares $\equiv 1 \pmod 8$** | **Already in Mathlib:**<br>`Mathlib.Algebra.Ring.Parity.eight_dvd_sq_sub_one_of_odd` (`8 ∣ k^2 - 1` for odd `k`). | Do **not** duplicate in Mathlib; use existing lemma directly. |
| **Order of $1 + 4a$ mod $2^{n+2}$** | **Already in Mathlib:**<br>`ZMod.orderOf_one_add_four_mul` and `ZMod.orderOf_five`. | Mathlib has element orders, but **lacks the universal exponent bound** on the unit group. |
| **Universal Unit Exponent Mod $2^n$** | **Missing in Mathlib:**<br>Neither `Monoid.exponent (ZMod (2 ^ n))ˣ` nor `∀ u : (ZMod (2 ^ n))ˣ, u ^ (2 ^ (n - 2)) = 1` is formalized. | **Candidate A:** Direct corollary of PR #46737 for $n \ge 3$. |
| **Digit Truncation Mod $b^K$** | **Partially in Mathlib:**<br>`n % p ^ i = ofDigits p ((p.digits n).take i)` in `Mathlib.Data.Nat.Digits.Defs`, and `(digits b n).getD i 0 = n / b ^ i % b`. | **Candidate B:** Pointwise digit identity testing $K=0$, $i=K$, and $i > K$. |

---

## 4. Evaluated Upstream Targets

### Target Candidate A: Universal Unit Exponent Mod $2^n$ (`ZMod.UnitsCyclic`)
- **Scope:** Natural companion lemma to PR #46737.
- **Mathematical Hypothesis & Edge Case Analysis:**
  The bound $u^{2^{n-2}} = 1$ is **strictly valid for $n \ge 3$**.
  > [!IMPORTANT]
  > **The $n=2$ Exceptional Case:** For $n = 2$, $(\mathbb{Z}/4\mathbb{Z})^\times = \{1, 3\}$. The unit $u = 3$ has order 2, but the exponent formula yields $2^{2-2} = 2^0 = 1$. Since $3^1 \not\equiv 1 \pmod 4$, the hypothesis **must require $3 \le n$**.
  For $n \ge 3$, $1 \le n - 2$, so $2 \mid 2^{n-2}$ is even. Thus $2^{n-2} = 2k$, which kills the order-2 $\mathbb{Z}/2\mathbb{Z}$ factor while $2^{n-2}$ kills the $\mathbb{Z}/(2^{n-2}\mathbb{Z})$ factor.
- **Formal Statement:**
  ```lean
  theorem units_two_pow_order_dvd (n : ℕ) (hn : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ) :
      u ^ (2 ^ (n - 2)) = 1
  ```
- **Proof Status:** Verified on remote build environment with standard axioms only, derived cleanly via `unitsTwoPowMulEquiv`. Submission will occur after PR #46737 merges upstream.

### Target Candidate B: Pointwise Digit Modular Invariance (`Nat.Digits.Lemmas`)
- **Scope:** Generalization to arbitrary base $b \ge 2$.
- **Formal Statement:**
  ```lean
  theorem getD_digits_mod_pow {b : ℕ} (hb : 2 ≤ b) (n K i : ℕ) :
      (digits b (n % b ^ K)).getD i 0 = if i < K then (digits b n).getD i 0 else 0
  ```
- **Edge-Case Test Protocol:**
  - $K = 0$: $n \pmod{b^0} = 0$, `digits b 0 = []`, both sides reduce to `0`.
  - $i = K$: $i < K$ is false (RHS = 0); $n \pmod{b^K} < b^K = b^i$, so quotient is 0 (LHS = 0).
  - $i > K$: $i < K$ is false (RHS = 0); $n \pmod{b^K} < b^K < b^i$, so quotient is 0 (LHS = 0).
  - $i < K$: $i < K$ is true (RHS = $(digits\ b\ n).getD\ i\ 0$); follows from $n = q \cdot b^K + r$ since $b \mid b^{K-i}$.

---

## 5. Core Engine Modernization (Internal)

### Elimination of Custom Axioms & `native_decide`
- **Previous Legacy State:** `ErdosTernary/ErdosTernary/PowTwoDigitTwo.lean` relied on custom recursive `toTernary`, external C++ evaluation (`by native_decide`), and `#eval` workarounds.
- **Modernized Status:**
  - Refactored to standard `Mathlib.Data.Nat.Digits` (migrating to `Mathlib.Data.Nat.Digits.Lemmas` in the `v4.36.0` toolchain bump) and `Mathlib.Tactic.IntervalCases`.
  - Kernel-verified classification (rewriting with Mathlib's `Nat.digits` equations via `simp`):
    ```lean
    theorem erdos_classification_up_to_16 (k : ℕ) (hk : k ≤ 16) :
        omitsDigitTwo (2 ^ k) ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
      interval_cases k <;> simp [omitsDigitTwo]
    ```
  - Standard axioms only (`[propext, Classical.choice, Quot.sound]`), 0 custom axioms, 0 `native_decide`.

---

## 6. WP1 Milestone Deliverables & Timeline

| Timeline | Milestone Deliverable | Acceptance Criteria |
| :--- | :--- | :--- |
| **Month 1, Week 1–2** | **Mathlib PR #46737 Review & Merge** | Respond to maintainer review comments; PR merged by `bors` into Mathlib master. |
| **Month 1, Week 3–4** | **Universal Exponent Lemma Companion** | Package minimal `units_two_pow_order_dvd` ($3 \le n$) following PR #46737 merge. |
| **Month 2, Week 1–2** | **Digit-Modular Invariance Submission** | Package generalized `getD_digits_mod_pow` into `Mathlib.Data.Nat.Digits.Lemmas` with all edge-case tests. |
| **Month 2, Week 3–4** | **Engine Toolchain Migration** | Bump `ErdosTernary/lakefile.lean` from `v4.12.0` to modern stable Mathlib; zero deprecation warnings. |

---

*Document updated November 30, 2026. Maintained in canonical repository `ezzasdf/erdos-problem-engine`.*
