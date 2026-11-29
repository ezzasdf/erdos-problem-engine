# Grant Proposal: EMVE — Machine-Verifiable Mathematical Challenges & AI Reasoning Evaluation in Lean 4

**Project Title:** EMVE: Formal Infrastructure for Machine-Verifiable Discrete Problems and AI Mathematical Reasoning Evaluation  
**Applicant / Principal Investigator:** Ezzeldin Ashraf Mohamed Shafey Wahba (GitHub: [`@ezzasdf`](https://github.com/ezzasdf))  
**Contact:** `ezzeldinashraf.web@gmail.com`  
**GitHub Repository:** [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Permanent Research DOIs:** 
- Verification Engine & Software: [10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)
- Dynamical Systems / SFT Paper: [10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631)
- Number Theory / Repunit Dynamics Paper: [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)
**Funding Request:** **$45,000** (6-Month Full-Time Research Grant)  
**Target Grant Programs:** Manifund / ACX Grants, Survival and Flourishing Fund (SFF), Renaissance Philanthropy, Ethereum Foundation Academic Grants  
**Manifund Category:** Formal Mathematics / AI Evaluation Infrastructure (Measuring Reasoning vs. Memorization)  

---

## 1. Executive Summary & Central Mission

Frontier AI labs and automated reasoning systems face a critical evaluation bottleneck: **determining whether language models and automated provers can genuinely perform non-trivial discrete mathematical reasoning, or whether they simply memorize known proofs from internet training corpora.**

Existing benchmark suites (e.g., GSM8k, MATH, MiniF2F) suffer from data contamination and binary pass/fail grading without intermediate feedback. In contrast, discrete dynamical systems, carry cascades, and transfer-matrix spectra generate **infinite parametric families of hard, non-trivial problems** whose truth is certified by compact, machine-verifiable witnesses (such as integer Collatz-Wielandt vectors and quadratic-field Sturm sign chains).

**The central mission of EMVE (Erdős Mathematical Verification Engine):**
> *To build end-to-end formal infrastructure for transforming hard discrete mathematical problems into machine-verifiable challenges, and to use those challenges to evaluate and advance automated AI mathematical reasoning.*

This project connects three tightly integrated pillars:
1. **Rigorous Foundations (WP1):** Formalizing the explicit direct-product decomposition of unit groups $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \operatorname{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$ for $n \ge 2$, contributing upstream to Mathlib and modernizing repository toolchains.
2. **Computational Automata & Dimension Theory (WP3):** Formal discrete carry automata and transfer matrices connecting digit dynamics to spectral bounds and Hausdorff dimension.
3. **AI Evaluation Infrastructure (WP2):** A standardized, stratified benchmark suite of 100+ formal challenge instances testing whether modern AI reasoning systems can discover mathematical invariants and produce kernel-valid Lean proofs without tactic saturation.

---

## 2. Technical De-Risking Accomplished to Date (Feasibility Foundations)

To demonstrate execution capability and de-risk the research before receiving funding, the applicant has independently built and machine-checked foundational formalizations across all three work packages:

* **Publicly Available Verification Engine:** The core EMVE verification prototype is archived on Zenodo ([DOI: 10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)). It features a portable JSON certificate schema (`emve-cert-v1`), a 23-multiplier catalog, and a standalone Python auditor verifying certificates in 0.001 seconds using pure integer arithmetic.
* **Feasibility Foundations for WP1 (DeepMind PR #8370 & Upstream Modular Structures):** Authored Google DeepMind formal conjectures PR [`google-deepmind/formal-conjectures#8370`](https://github.com/google-deepmind/formal-conjectures/pull/8370) (*feat(ErdosProblems/406): add the strong form*), successfully passing all CI checks and incorporating review refinements. For modular unit group structures, authored and verified in Lean 4 without external assumptions ([`TwoAdicLTE.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP1_LTE/TwoAdicLTE.lean)) with **zero warnings, zero custom axioms, and zero `sorry`**, establishing universal power-of-two order bounds and exponent structures (`orderOf_units_mod_two_pow_le`), with an exploratory draft PR staged at [`leanprover-community/mathlib4#46737`](https://github.com/leanprover-community/mathlib4/pull/46737). *(Crucial scope clarification: Mathlib already formalizes the cyclicity classification and subgroup complements in `Mathlib.RingTheory.ZMod.UnitsCyclic`; WP1 grant funding is strictly scoped to delivering the missing explicit internal direct product isomorphism $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \text{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \text{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$ and modernizing the repository toolchain to current Mathlib).*
* **Feasibility Foundations for WP2 (100-Challenge AI Benchmark & Harness):** Generated 100 formal challenges (70 development / 30 strictly held-out) with automated Python evaluation harness ([`eval_harness.py`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/benchmarks/eval_harness.py)) and completed preliminary control harness verification across 900 kernel verification trials ([`BASELINE_EVALUATION_REPORT.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/benchmarks/BASELINE_EVALUATION_REPORT.md)), validating task-specific signature matching, `#print axioms` auditing, and ground-truth isolation.
* **Feasibility Foundations for WP3 (Carry Automata, Telescoping, & Cylinders):** Formalized discrete carry arithmetic, forward invariant bounds $u^* = \lfloor A / 2 \rfloor$, duplicate-free finite state enumeration (`allBoundedStates_nodup`), transition multiplicities, concrete transfer-matrix path enumeration (`pathsBetween`, `allStreamWalks`, `allStreamWalks_length`), exact forward telescoping identities ($\operatorname{evalPoly3}(u) + c_0 = \operatorname{evalPoly3}(d) + 3^L c_L$), lookahead boundary corrections ($Q_M(b) = \operatorname{initialPrefixCorrection}$ and Cantor-scaled $2 Q_M(b) = \operatorname{cantorPrefixCorrection}$), stream-admissible prefix unification (`StreamAdmissiblePrefix`), trajectory-to-walk extraction (`streamTrajectory_to_stateWalk`, `streamTrajectory_prefix_is_admissible`), finite-walk projection & walk-to-prefix surjections, finite surjection counting principle (`length_le_of_surjective_projection`), concrete transfer-matrix prefix bound (`allStreamWalks_prefix_bound`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount`), unconditional trajectory prefix bounds (`streamTrajectory_prefix_mem_allStreamWalks`, `streamTrajectory_prefixes_le_totalStreamWalkCount`, `trajectory_prefix_witness`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_trajectory`), finite walk truncation and concatenation (`stateWalk_take`, `stateWalk_append`), transition continuation guarantees and finite-state extension (`stateWalk_extend`, `admissible_prefix_trajectory_extension`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_continuation`), prefix cardinality bounds ($|\text{streamAdmissiblePrefixList}| \le 2^L$), total stream path counting across binary initial buffers (`totalStreamWalkCount`), unconditional base walk counting at $L=0$ (`totalStreamWalkCount_zero`, `admissiblePrefixCountBound_zero`), infinite-trajectory extraction, full machine-checked discrete arithmetic representation equivalence (`arithmetic_representation_equivalence_theorem`) ([`CarryAutomaton.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CarryAutomaton.lean)), real carry telescoping, terminal residue decay, geometric contraction decay (`geom_pow_three_decay`), cylinder-interval coding containment (`mem_realCylinderInterval_of_coding`), limit passage reduction theorems reducing the real representation identity to finite-scale telescoping residues (`real_carry_telescoping`, `real_telescoping_limit_zero`, `real_multiplier_representation_bound`, `real_multiplier_representation_approx_bound`, `real_multiplier_representation_equality`, `real_multiplier_representation_equality_of_finite_step`), geometric cylinder separation, dimension-bridge contraction, analytical Hausdorff measure decay (`pow_decay_exists`, `ratio_lt_one_of_dim_growth_lt`, `hausdorffCoverSum_tendsto_zero`), and conditional Hausdorff dimension specification bridges (`admissible_cylinder_cover_of_trajectory`, `hausdorffDimensionBoundSpec_of_growth_and_cover`, `hausdorffDimensionBoundSpec_of_spectral_growth_and_cover`) ([`CylinderCover.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CylinderCover.lean)) with zero `sorry` and zero custom axioms. *(Crucial mathematical distinction: these machine-checked theorems establish the rigorous analytical reduction pipelines and discrete equivalences; unconditionally deriving the discrete finite-scale residue bound `h_finite_step` directly from the carry recurrence, proving backward trajectory lifting, and closing the final unconditional Hausdorff dimension bound remain open research objectives funded under the $20,000 WP3 scope).*
* **Two Substantive Research Preprints:** Discovered a second infinite family of extremal Cantor multipliers ($M = 3^{2a} - 3^a + 1$) and proved the analytical dimension bridge, published with permanent DOIs ([10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631) and [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)).

### Explicit Clean-Room Open-Source Licensing Commitments
As the author and copyright holder, the applicant commits to a 100% open-source licensing boundary for all grant deliverables:
* **Independence of Public Code:** All newly funded software deliverables—including the benchmark evaluation harness, challenge dataset, and formal Lean 4 modules—are authored as clean, standalone implementations distributed under permissive open licenses:
  * **Upstream Mathlib Contributions (WP1):** Licensed under **Apache-2.0** (standard Mathlib requirement).
  * **Benchmark Challenge Dataset (WP2):** Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)**.
  * **Evaluation Harness & Test Pipeline (WP2):** Released under **Apache-2.0**.
  * **Carry Automata Formal Modules (WP3):** Licensed under **Apache-2.0** for upstream integration.
* **Sequestering Commercial Material:** All commercial materials, exploratory product pitch decks, and external customer agreement templates have been completely removed from this open-science repository. The repository contains only pure mathematical research, benchmarks, and formal verification code.

---

## 3. Tiered Deliverables: Core Commitments vs. Stretch Goals

To ensure rigorous project execution while managing research risk, deliverables are explicitly tiered into **Core Deliverables** (guaranteed within the 6-month budget) and **Stretch Goals** (high-value expansions):

| Priority | Deliverable | Target Delivery |
| :--- | :--- | :--- |
| **Core (Required)** | Upstream PR to official Mathlib4 for units mod $2^n$ & toolchain migration | Months 1–2 |
| **Core (Required)** | Hardened 100-challenge suite, multi-model evaluation harness, & frontier reasoning benchmark report | Months 3–4 |
| **Core (Required)** | Unconditional arithmetic carry bridge, trajectory lifting, & formal Hausdorff dimension bound | Months 5–6 |
| **Stretch Goal** | Fully generalized base-$b$ parametric carry framework | Month 6 |
| **Stretch Goal** | Formal spectral-radius Jordan theorem and interactive web visualizer | Month 6 |

---

## 4. Detailed Six-Month Work Packages

```
       MONTHS 1–2                    MONTHS 3–4                    MONTHS 5–6
┌────────────────────────┐    ┌────────────────────────┐    ┌────────────────────────┐
│   Work Package 1:      │    │   Work Package 2:      │    │   Work Package 3:      │
│ Upstream Mathlib PR    │───▶│ EMVE Formal Benchmark  │───▶│ Carry Automata & Path  │
│ (Units Mod 2^n & CI)   │    │   & AI Eval Harness    │    │ Duality Formalization  │
└────────────────────────┘    └────────────────────────┘    └────────────────────────┘
            │                             │                             │
            ▼                             ▼                             ▼
   Merged Mathlib PR             100+ validated tests         Unconditional bridges
   & upgraded toolchain          (70 train / 30 held-out)     & Hausdorff dimension
```

### Work Package 1 (Months 1–2): Upstream Mathlib Pull Request (Direct Product Isomorphism for Units Mod $2^n$) & Toolchain Migration
* **Objective:** Formulate, prove, and submit to official Mathlib the explicit internal direct product isomorphism for the unit group $(\mathbb{Z}/2^n\mathbb{Z})^\times$ for $n \ge 2$, engage actively with maintainers on the Lean Zulip, and modernize the project repository toolchain from Lean v4.12.0 to current Mathlib.
* **Technical Scope & Mathlib Context:**
  - **Accurate Scope Delineation:** Mathlib already establishes the general Lifting-The-Exponent valuation lemma for odd primes (`padicValNat.pow_sub_pow`), 2-adic valuations (`Int.two_pow_sub_pow`), the cyclicity classification (`ZMod.isCyclic_units_two_pow_iff`), the specific order of the generator $5$ (`orderOf_unitFive`), and the complementary subgroup property (`ZMod.isComplement'_zpowers_unitFive_neg_one`) in `Mathlib.RingTheory.ZMod.UnitsCyclic`. Grant funding is strictly NOT allocated to re-proving these existing theorems.
  - **What Is Genuinely Missing in Mathlib:** Mathlib currently establishes that $\langle \text{unitFive} \rangle$ and $\langle -1 \rangle$ are complementary subgroups, but lacks the packaged explicit group isomorphism identifying the unit group with the direct product of cyclic groups. WP1 formalizes and upstreams this canonical structural isomorphism:
    - For $n \ge 2$, constructs the explicit multiplicative equivalence:
      $$(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \operatorname{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$$
      (noting that the hypothesis $n \ge 2$ is mathematically sharp: at $n = 1$, the unit group is trivial while the right-hand product contains a non-trivial factor).
    - Proves the isomorphism by composing the subgroup complement equivalence with the canonical identifications $\langle -1 \rangle \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and $\langle \text{unitFive} \rangle \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$.
  - **Toolchain Modernization:** The original EMVE verification prototype was authored on Lean v4.12.0. Upgrading the entire repository dependency graph to current stable Lean and Mathlib is an explicit funded deliverable in Month 1.
* **Measurable Deliverables:**
  - Upstream Pull Request submitted to `leanprover-community/mathlib4` (`Mathlib/RingTheory/ZMod/UnitsCyclic.lean` or `Mathlib/Data/ZMod/`) establishing the explicit direct product isomorphism for $n \ge 2$.
  - Active engagement with Mathlib maintainers on the Lean Zulip channel (e.g. topic *"Structure of (ZMod n)ˣ"*), pursuing upstream review and addressing community feedback toward acceptance.
  - Complete migration of `ErdosTernary` and all submodules to current stable Lean 4 / Mathlib.

### Work Package 2 (Months 3–4): The EMVE AI Reasoning Benchmark Suite
* **Objective:** Turn discrete certificate problems into a standardized, machine-verifiable evaluation benchmark for AI mathematical reasoning with rigorous scientific design.
* **Technical Scope:**
  - **100+ Validated Lean 4 Challenges with Strict Held-Out Partitioning:** Generate 100+ formal problem statements partitioned into a **70-instance development set** and a **30-instance strictly held-out evaluation set**. The 30 held-out instances will be strictly quarantined: zero prompt tuning, zero few-shot exemplars, and zero parameter exploration will be conducted on them.
  - **Stratified Difficulty Levels:**
    - *Level 1 (Witness Verification):* The model is provided an integer candidate vector $v$ and must formalize the certificate inequality $M v \le \lambda v$ in Lean 4.
    - *Level 2 (Invariant Discovery):* The model is given a discrete transition matrix and must discover both the integer Collatz-Wielandt witness vector and its formal Lean proof.
    - *Level 3 (Symbolic Induction):* The model must prove parameterized carry bounds across variable lag families (e.g., induction over lag $b > a$).
  - **Machine-Verifiable Correctness Criteria:** Verification requires zero `sorryAx`/`sorry` and zero project-defined custom axioms across the **entire dependency closure** evaluated via `#print axioms`, while explicitly documenting standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`).
  - **Dual Metric Evaluation:** Separate reporting for:
    1. *Witness Discovery:* Accuracy in discovering valid integer invariant vectors $v \in \mathbb{Z}_{>0}^n$.
    2. *Proof Formalization:* Success rate in generating kernel-accepted Lean 4 syntax.
  - **Reproducible Evaluation Harness (Apache-2.0):** Python runner conducting 3 repeated trials per instance (reporting pass@1 and pass@3 metrics).
  - **Model-Selection Policy & Baseline Roles:**
    - Benchmark the **strongest open-weights automated theorem prover alongside two current frontier reasoning APIs at evaluation time**. Rather than freezing soon-to-be-stale model checkpoints, model selection will follow a principled evaluation-time matrix covering three distinct functional roles:
      * *The Strongest Available Open Formal Theorem Prover* (domain-adapted proof search, auto-formalization tactics, and premise selection).
      * *Two Current Frontier Reasoning APIs* (evaluating multi-step strategic planning, invariant discovery, and self-correction on formal challenges).
    - *Policy Protocol:* Published reports will record exact snapshot identifiers/model hashes, decoding settings (temperature, top-p, token caps), prompt templates, and evaluation dates. If any target commercial API becomes unavailable, it will be formally documented rather than silently swapped.
* **Measurable Deliverables:**
  - Public GitHub repository containing the 100+ challenge dataset (CC BY 4.0) and automated evaluation harness (Apache-2.0).
  - Public benchmark report documenting baseline performance, pass rates across difficulty tiers, and qualitative failure modes.
  - **Empirical Baseline Benchmark Results (Delivered in [`BASELINE_EVALUATION_REPORT.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/benchmarks/BASELINE_EVALUATION_REPORT.md)):**
    * Evaluated across 900 Lean 4 kernel verification trials (100 challenges $\times$ 3 trials $\times$ 3 baselines) under strict reference isolation and kernel axiom auditing:
      | Prover Baseline | Overall Pass@1 | Overall Pass@3 | Tier 1 (Witness Verification) | Tier 2 (Invariant Discovery) | Tier 3 (Symbolic Induction) |
      | :--- | :---: | :---: | :---: | :---: | :---: |
      | **Random Search Prover** | **40.0%** | **40.0%** | 100.0% | 0.0% | 0.0% |
      | **Heuristic Tactic & Linear Solver** | **92.0%** | **100.0%** | 100.0% | 100.0% | 68.0% |
      | **Oracle Reference Ceiling** | **100.0%** | **100.0%** | 100.0% | 100.0% | 100.0% |
    * *Quarantine Verification:* Strict separation between the 70 development instances (Train Pass@1: Random 40.0% / Heuristic 92.9% / Oracle 100%) and the 30 quarantined evaluation instances (Held-Out Pass@1: Random 40.0% / Heuristic 90.0% / Oracle 100%) with zero parameter exploration on held-out tests.
    * *Methodological Validation:* Unguided random search achieves 0.0% on both Invariant Discovery (Tier 2) and Symbolic Induction (Tier 3), confirming the extreme sparsity of unguided certificates. Heuristic automation achieves 68.0% Pass@1 on Tier 3 (succeeding on direct Presburger equalities but failing 100% of structural list-induction challenges).

### Work Package 3 (Months 5–6): Tightly Scoped Carry Automata & Path Duality
* **Objective:** Formalize a concrete, foundational computational representation of discrete carry machines in Lean 4.
* **Technical Scope:**
  - **Mathematical Carry-State Bound (Exact Invariance Proof):**
    - Let $M = \sum_{i=0}^{W-1} t_i b^i$ be an integer multiplier with base-$b$ digits $t_i \in \{0, \dots, b-1\}$.
    - For input stream digits $a_j \in \{0, \dots, a_{\max}\}$, incoming carry $u \in \mathbb{N}$ produces raw sum $S = \sum_{i=0}^{W-1} t_i a_{k-i} + u$ and outgoing carry $u' = \lfloor S / b \rfloor$.
    - Define $A := a_{\max} \sum_{i=0}^{W-1} t_i$ and the upper bound $u^* := \lfloor \frac{A}{b-1} \rfloor$.
    - Since $A, b, u^*$ are integers and $u^* = \lfloor \frac{A}{b-1} \rfloor$, we have $A < (b-1)(u^* + 1)$.
    - For any incoming carry $u \le u^*$, the raw sum satisfies:
      $$S \le A + u^* < (b-1)(u^* + 1) + u^* = b u^* + b - 1 < b(u^* + 1).$$
    - Dividing by $b$ yields $\frac{A + u^*}{b} < u^* + 1$. Because $u'$ is an integer:
      $$u' = \left\lfloor \frac{S}{b} \right\rfloor \le \left\lfloor \frac{A + u^*}{b} \right\rfloor \le u^*.$$
    - Thus the discrete carry space $[0, u^*]$ is strictly forward-invariant, rigorously proving the automaton is finite with at most $u^* + 1$ states.
  - **Ternary Arithmetic Instantiation ($b = 3$, $a_{\max} = 1$):**
    - Instantiate the general carry bound on ternary Cantor multiplier sets $C(1, M) = \Sigma \cap M^{-1}\Sigma$.
    - **Exact Arithmetic Representation, Integer Part Decomposition, & Dilate Formulation:**
      * Every point $x \in \Sigma$ has a unique base-$3$ expansion $x = \sum_{j=1}^\infty (2 z_j) 3^{-j}$ with binary indicator digits $z_j \in \{0, 1\}$.
      * Testing membership $M x \in \Sigma$ (where $\Sigma \subset [0, 1]$ has ternary digits in $\{0, 2\}$) is equivalent to examining the half-dilate $y = \frac{M x}{2} = \sum_{m=1}^\infty d_m 3^{-m}$, which must have target canonical ternary digits $d_m \in \{0, 1\}$ and strictly vanishing integer part $\lfloor M x / 2 \rfloor = 0$.
      * With $M = \sum_{i=0}^{W-1} t_i 3^i$ ($t_i \in \{0, 1, 2\}$, $t_{W-1} \ne 0$), expanding the product $\frac{M x}{2} = \sum_{i=0}^{W-1} t_i 3^i \sum_{j=1}^\infty z_j 3^{-j}$ splits into non-negative powers of $3$ ($i \ge j$) and purely fractional powers ($i < j$, setting $m = j - i \ge 1$):
        $$\frac{M x}{2} = Q(z) + \sum_{m=1}^\infty u_m 3^{-m}, \quad \text{where } Q(z) = \sum_{j=1}^{W-1} \sum_{i=j}^{W-1} t_i z_j 3^{i-j} \in \mathbb{N}_{\ge 0}, \quad u_m = \sum_{i=0}^{W-1} t_i z_{m+i}.$$
      * For any valid fractional carry sequence satisfying $u_m + c_m = d_m + 3 c_{m-1}$ with carries in the bounded range $[0, u^*]$, multiplying by $3^{-m}$ and summing over $m = 1, \dots, N$ yields the telescoping sum $\sum_{m=1}^N u_m 3^{-m} + c_N 3^{-N} = c_0 + \sum_{m=1}^N d_m 3^{-m}$. Since carries are uniformly bounded by $u^*$, the scaled terminal remainder vanishes ($0 \le c_N 3^{-N} \le u^* 3^{-N} \to 0$ as $N \to \infty$), establishing the exact infinite series identity:
        $$\sum_{m=1}^\infty u_m 3^{-m} = c_0 + \sum_{m=1}^\infty d_m 3^{-m} \implies \frac{M x}{2} = Q(z) + c_0 + \sum_{m=1}^\infty d_m 3^{-m}.$$
      * Since target digits satisfy $\sum_{m=1}^\infty d_m 3^{-m} \in [0, 1/2]$ (with $1/2$ reached only if all $d_m = 1$), the integer part of $\frac{M x}{2}$ is given by $Q(z) + c_0$. Because $t_{W-1} > 0$ and $z_j \ge 0$, the non-negative integer $Q(z)$ vanishes if and only if the initial $W-1$ indicator digits vanish:
        $$Q(z) = 0 \iff z_1 = z_2 = \dots = z_{W-1} = 0.$$
      * Combined with boundary carry $c_0 = 0$, this condition guarantees that $\frac{M x}{2}$ has vanishing integer part and falls completely into the fractional carry recurrence.
    - **Explicit Representation Theorem Formulation (Planned WP3 Formalization):**
      * *Admissible Finite Words:* For prefix length $L \ge W-1$, let $\mathcal{W}_L \subset \{0, 1\}^L$ denote the set of length-$L$ binary words $w = (z_1, \dots, z_L)$ satisfying the mandatory initial prefix constraint $z_1 = \dots = z_{W-1} = 0$, such that the cylinder set $[w]$ has at least one valid infinite extension $z \in \{0, 1\}^\mathbb{N}$ with $\pi(z) \in C(1, M)$.
      * *Finite Carry Walks:* A carry walk of length $L$ over binary sequence $w = (z_1, \dots, z_L)$ with $z_1 = \dots = z_{W-1} = 0$ is a sequence of carry states $(c_0, c_1, \dots, c_L)$ in $[0, u^*]$ satisfying the local base-$3$ carry conservation recurrence:
        $$u_m + c_m = d_m + 3 c_{m-1}, \quad \text{where } u_m = \sum_{i=0}^{W-1} t_i z_{m+i} \text{ and } d_m \in \{0, 1\},$$
        for all $m \in \{1, \dots, L\}$. In this fractional indexing convention, carry $c_m$ propagates from position $m+1$ into position $m$, and $c_{m-1}$ is the outgoing carry from position $m$ to position $m-1$ (toward the more significant fractional digit). Boundary terms with $m+i > L$ are constrained by the existence of a valid infinite continuation.
      * *Boundary Conditions & Orientation Bridge:*
        - Most significant boundary (position 1): requires outgoing carry $c_0 = 0$, which together with $z_1 = \dots = z_{W-1} = 0$ ($Q(z) = 0$) enforces the vanishing integer part $\lfloor M x / 2 \rfloor = 0$.
        - Least significant boundary (position $L$): incoming carry $c_L \in [0, u^*]$ must be extendable to an infinite valid carry walk $(c_m)_{m=L}^\infty$.
      * *Existential Representation Correspondence:* The formal theorem proves that length-$L$ cylinder admissibility is equivalent to the existence of an extendable carry walk:
        $$w \in \mathcal{W}_L \iff \left( z_1 = \dots = z_{W-1} = 0 \quad \text{and} \quad \exists \text{ a valid carry walk } (c_0, \dots, c_L) \text{ with } c_0 = 0 \text{ extending infinitely} \right).$$
        This equivalence provides the exact bridge needed to bound non-empty cylinder counts without requiring an over-constrained one-to-one uniqueness between individual walks and prefixes.
      *(Status Note: In the feasibility foundations, the finite-scale reduction `real_multiplier_representation_equality_of_finite_step` has been fully machine-checked in `CylinderCover.lean` without `sorry`. Fully establishing the existential representation correspondence and deriving the finite error bound unconditionally from primary discrete carry recurrences is a core funded deliverable of WP3.)*
  - **The Tripartite Formalization Bridge (Decoupling the 3 Proof Obligations):**
    To rigorously connect dynamic multiplier arithmetic on the real line to spectral Hausdorff bounds without circularity or missing steps, WP3 formalizes three distinct, decoupled mathematical obligations:
    1. **Obligation 1: Real Dilates to Infinite Trajectories (Arithmetic Reduction):**
       - Formalize the exact real-series identity under lookahead shifting: $M \cdot x = 2 Q_M(b) + \sum_{n=0}^\infty (2 u_n) 3^{-(n+1)}$, where $2 Q_M(b) = \operatorname{cantorPrefixCorrection}(M.\text{digits}, b)$ is the exact integer boundary correction depending on initial buffer $b = (z_0, \dots, z_{W-2}) \in \{0, 1\}^{W-1}$ (and $Q_M(b) = \operatorname{initialPrefixCorrection}(M.\text{digits}, b)$ for unscaled binary indicator series).
       - Prove that $x = \sum_{j=0}^\infty (2 z_j) 3^{-(j+1)} \in C(1, M) \iff \exists \text{ an initial buffer } b \in \{0, 1\}^{W-1}, c_0 = 0$, and an infinite bounded carry trajectory $(c_n)_{n=0}^\infty \in [0, u^*]^\mathbb{N}$ satisfying $3 c_{n+1} + d_n = u_n + c_n$ with target $d_n \in \{0, 1\}$, where $(M.\text{val} : \mathbb{R}) \cdot x = 2 Q_M(b) + \sum_{n=0}^\infty (2 d_n) 3^{-(n+1)}$. The reduction to finite-scale telescoping residues (`real_multiplier_representation_equality_of_finite_step`) is established; deriving the residue bound `h_finite_step` unconditionally from discrete recurrence is funded under WP3.
    2. **Obligation 2: Infinite Trajectories to Augmented Finite Carry Automata (Memory & Reachability):**
       - *Augmented Finite State Space:* Because the raw sum $u_m = \sum_{i=0}^{W-1} t_i z_{m+i}$ depends on a sliding window of $W$ binary input digits, the standard forward automaton state at step $m$ must maintain the incoming carry and the preceding $W-1$ digit lookahead buffer:
         $$S_m = \big(c_m, (z_{m+1}, \dots, z_{m+W-1})\big) \in V = [0, u^*] \times \{0, 1\}^{W-1}.$$
         The state space is strictly finite with $|V| = (u^* + 1) \cdot 2^{W-1}$ states.
       - *Forward Transition Relation:* Reading the next incoming input digit $z_{n+W-1} \in \{0, 1\}$, a forward transition $S_n \xrightarrow{(z_{n+W-1}, d_n)} S_{n+1}$ from state $S_n = (c_n, (z_n, \dots, z_{n+W-2}))$ to $S_{n+1} = (c_{n+1}, (z_{n+1}, \dots, z_{n+W-1}))$ is valid if and only if target digit $d_n \in \{0, 1\}$ satisfies the exact forward carry conservation equation:
         $$3 c_{n+1} + d_n = u_n + c_n, \quad \text{where } u_n = \sum_{k=0}^{W-1} t_k z_{n+k},$$
         satisfying the finite forward telescoping identity $\operatorname{evalPoly3}(u) + c_0 = \operatorname{evalPoly3}(d) + 3^L c_L$. Here $c_n$ is the incoming carry, $c_{n+1}$ is the next carry state, and consecutive $(W-1)$-digit window buffers shift consistently from $(z_n, \dots, z_{n+W-2})$ to $(z_{n+1}, \dots, z_{n+W-1})$.
       - *Initial States & Stream Lookahead Buffers:* To connect directly to the real coding sequence $\pi(z) = \sum_{j=0}^\infty (2 z_j) 3^{-(j+1)}$ without artificial initial zeros, the automaton supports arbitrary initial binary lookahead buffers $b = (z_0, \dots, z_{W-2}) \in \{0, 1\}^{W-1}$ with initial state $S_0 = \langle 0, b \rangle$ (`mkStreamInitialState`).
       - *Stream-Admissible Prefixes & Walk Projection:* A binary word $w \in \{0, 1\}^L$ is stream-admissible (`StreamAdmissiblePrefix`) if there exists an initial lookahead buffer $b \in \{0, 1\}^{W-1}$ and a valid state walk starting at $\langle 0, b \rangle$ such that $w = (b ++ zs).\text{take } L$. Every finite prefix of an infinite stream trajectory is proven to be stream-admissible (`streamTrajectory_prefix_is_admissible`), and every stream-admissible prefix unpacks to a valid finite state walk (`streamAdmissiblePrefix_to_stateWalk`). The total count of length-$L$ stream-admissible prefixes is bounded by the total stream walk count across all initial buffers:
         $$|\text{streamAdmissiblePrefixList}(L)| \le \text{totalStreamWalkCount}(L) = \sum_{b \in \{0, 1\}^{W-1}} \sum_{s_{\text{end}} \in V} (A_M^L)_{\langle 0, b \rangle, s_{\text{end}}}.$$
    3. **Obligation 3: Finite Prefix Growth to Hausdorff Dimension (Multiplicities & Geometric Covering):**
       - *Transition Matrix with Multiplicities:* Let $V_{\text{reach}} \subseteq V$ denote the set of states reachable from $S_0$. Define the non-negative adjacency matrix $A_M \in \mathbb{N}^{V_{\text{reach}} \times V_{\text{reach}}}$ where entry $(A_M)_{u, v}$ counts the exact number of distinct labeled transitions (input/target digit pairs $(z_{m+W-1}, d_m)$) connecting state $u$ to state $v$.
       - *Spectral Radius over Reachable Cycles:* Decompose the reachable graph into strongly connected components (SCCs). Let $\lambda_0 := \max \{ \rho(A_{\mathcal{C}}) : \mathcal{C} \text{ is a reachable SCC containing at least one directed cycle} \}$.
       - *Exact Definition of the Polynomial Exponent $r$:* For $\lambda_0 \ge 1$, define $r \ge 1$ precisely as the maximum number of critical SCCs (SCCs with spectral radius equal to $\lambda_0$) on any directed path in the SCC condensation graph of $V_{\text{reach}}$. By Perron-Frobenius theory for reducible non-negative matrices, chains of $r$ critical components dominate the polynomial growth factor $L^{r-1}$, while subcritical components ($\rho < \lambda_0$) do not affect the leading exponent.
       - *Acyclic Edge Case ($\lambda_0 = 0$):* If the reachable graph contains no directed cycles, $A_M$ is strictly nilpotent ($A_M^{|V_{\text{reach}}|} = 0$). There are no infinite valid paths from $S_0$, which immediately implies $C(1, M) = \emptyset$ without substituting $\lambda_0 = 0$ into $\log_3 \lambda_0$ (conventionally $\dimH \emptyset = -\infty$, or $0$ under non-negative metric conventions).
       - *Prefix Projection Bound:* When $\lambda_0 \ge 1$, projecting length-$L$ walks onto their first $L$ input digits maps surjectively onto admissible length-$L$ prefixes (with multiple walks for the same prefix only increasing the walk count). Thus, the number of non-empty length-$L$ cylinders satisfies:
         $$|\mathcal{W}_L| \le N_0(L) = \sum_{v \in V_{\text{reach}}} (A_M^L)_{S_0, v} \le C L^{r-1} \lambda_0^L.$$
       - *Geometric Cylinder Separation & Dimension Bound:* Because distinct binary prefixes $w \in \mathcal{W}_L$ define disjoint ternary Cantor cylinders of diameter $\le 3^{-L}$ separated by at least $3^{-L}$ on $\mathbb{R}$, the collection $\{ \pi([w]) : w \in \mathcal{W}_L \}$ forms a valid $3^{-L}$-covering. For any test dimension $s > \log_3 \lambda_0$:
         $$\mathcal{H}^s(C(1, M)) \le \liminf_{L \to \infty} |\mathcal{W}_L| (3^{-L})^s \le \liminf_{L \to \infty} C L^{r-1} 3^{(\log_3 \lambda_0 - s)L} = 0,$$
         establishing the rigorous Hausdorff-dimension upper bound $\dimH C(1, M) \le \log_3 \lambda_0$.
  - **Transfer-Matrix Spectral Path Bounds & Dimension Boundary Cases:**
    - For a finite-dimensional non-negative adjacency matrix $A \in \mathbb{N}^{V \times V}$ on the zero-reachable component with spectral radius $\rho(A) = \lambda_0$:
    - **Acyclic Case ($\lambda_0 = 0$):** If the zero-reachable graph is acyclic, $A$ is nilpotent ($A^{|V|} = 0$) and contains no infinite directed walks. Under the representation correspondence, every point in $C(1, M)$ requires an infinite admissible walk, so $C(1, M) = \emptyset$ is strictly empty. Under the standard geometric measure convention $\dimH \emptyset = -\infty$ (or $0$ under non-negative conventions), the dimension is non-positive.
    - **Cyclic Case ($\lambda_0 \ge 1$):** If the zero-reachable graph contains at least one directed cycle, the non-negative integer matrix satisfies $\lambda_0 \ge 1$ by Perron-Frobenius theory. Path counts satisfy $N_0(L) = \sum_{j \in V} (A^L)_{0, j} \le C L^{r-1} \lambda_0^L$ (where $r \ge 1$ is the maximal Jordan block dimension for eigenvalues of modulus $\lambda_0$).
    - **Dimension Bridge Connection:** Under the canonical ternary coding map $\pi : \{0, 1\}^\mathbb{N} \to \Sigma \subset [0, 1]$, strict injectivity holds on the digit alphabet $\{0, 2\}$ because the omitted digit 1 prevents adjacent carry coalescing (geometric separation between distinct length-$L$ cylinder images is at least $3^{-L}$). Consequently, each admissible walk corresponds to a geometrically isolated cylinder, preventing path collapse and ensuring that the path count $N_0(L)$ directly bounds the minimal cover count of $C(1, M)$, yielding the well-defined analytical bound $\dimH C(1, M) \le \log_3 \lambda_0$ (with $\log_3 \lambda_0 \ge 0$).
* **Measurable Deliverables:**
  - Clean Lean 4 module (Apache-2.0) containing the carry automaton type, path-counting theorems, and verified examples.
  - **Feasibility Foundations (Technical De-risking Accomplished to Date):**
    * Discrete carry automaton, duplicate-free finite state enumeration $V = [0, u^*] \times \{0, 1\}^{W-1}$ (`allBoundedStates`, `mem_allBoundedStates_iff`, `allBoundedStates_nodup`, `mem_allBoundedStates_init`, `mem_allBoundedStates_mkInitialState`), transition multiplicities bounded by 4 (`transferMatrix_le_four`, `validTransitionPairs`), finite matrix multiplication & powers (`matrixPow_succ`), concrete transfer-matrix path enumeration (`pathsBetween`, `pathsBetween_length`, `allStreamWalks`, `allStreamWalks_length`, `allStreamWalks_prefix_bound`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount`), unconditional base-case initial path counts (`totalWalkCount_zero`, `totalStreamWalkCount_zero`, `admissiblePrefixCountBound_zero`), genuine forward carry invariance (`validTransition_preserves_isBoundedState`, `carry_recurrence_bound`), and exact forward arithmetic telescoping identities $\text{evalPoly3}(us) + c(0) = \text{evalPoly3}(ds) + 3^L c(L)$ (`telescoping_identity`, `stateWalk_telescoping`, `trajectory_telescoping_step`) formalized in [`CarryAutomaton.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CarryAutomaton.lean) with zero sorry and zero custom axioms.
    * Stream-indexed lookahead buffers (`mkStreamInitialState`, `mkStreamInitialState_isBounded`), finite-walk projection & walk-to-prefix surjection (`finite_prefix_representation`, `admissiblePrefix_surjection`, `mem_admissiblePrefixList`), infinite-trajectory boundedness and finite-prefix extraction (`infinite_representation_theorem`, `infiniteTrajectory_isBounded`, `streamTrajectory_isBounded`), constructive two-way carry data lifting (`trajectory_to_consistent_carries`, `consistent_carries_to_streamTrajectory`), internal trajectory walk-witness construction (`trajectory_prefix_witness`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_trajectory`), and finite walk extension (`stateWalk_extend`, `admissible_prefix_trajectory_extension`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_continuation`).
    * Real terminal carry residue convergence $\lim_{L \to \infty} c_L \cdot 3^{-L} = 0$ (`terminalResidue_le`, `terminalResidue_tendsto_zero`), real cylinder coding maps (`realCylinderBase`, `RealCantorSet`, `CantorMultiplierSet`), coding interval containment (`mem_realCylinderInterval_of_coding`), limit passage reduction theorems (`real_multiplier_representation_equality`, `real_multiplier_representation_approx_bound`, `real_multiplier_representation_equality_of_finite_step`), geometric cylinder separation (`cylinder_disjointness`, `cylinder_diameter_width`), geometric contraction decay (`geom_pow_three_decay`), and conditional dimension bridge theorems (`admissible_cylinder_cover_of_trajectory`, `ratio_lt_one_of_dim_growth_lt`, `geometric_ratio_decay`, `geometric_cover_bound_decay`, `hausdorffCoverSum_tendsto_zero`, `hausdorffDimensionBoundSpec_of_growth_and_cover`, `hausdorffDimensionBoundSpec_of_spectral_growth_and_cover`) formalized in [`CylinderCover.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CylinderCover.lean).
  - **Funded Core 6-Month Deliverables ($20,000 Scope for WP3):**
    * **Unconditional Arithmetic Carry Bridge:** Formally derive the finite-scale telescoping residue bound (`h_finite_step` in `real_multiplier_representation_equality_of_finite_step`) without an additional finite-scale residue hypothesis, from the established coding correspondences, carry recurrence, and invariant bounds, closing the representation identity $M x = 2 Q_M(b) + y$.
    * **Backward Trajectory Lifting:** Prove the converse direction: that every finite stream-admissible walk extends backward and forward to an infinite valid trajectory, closing the existential equivalence in `ArithmeticRepresentationEquivalenceSpec`.
    * **Transfer-Matrix Spectral Radius Bounds:** Formalize the Perron-Frobenius spectral radius estimate ($\|A_M^L\| \le C \mu^L$ for any $\mu > \rho(A_M)$, `SpectralGrowthTarget`), replacing conditional growth hypotheses.
    * **Unconditional Machine-Checked Hausdorff Dimension:** Unconditionally connect cylinder covers to spectral path bounds to close the formal upper bound $\dim_H C(1, M) \le \log_3 \lambda_0$ (`HausdorffDimensionBoundSpec`).
  - **Stretch Goals:**
    * Full Mathlib-integrated Perron-Frobenius spectral radius theorem on reducible matrices, SCC condensation with exact polynomial factors ($C L^{r-1} \lambda_0^L$), parameterized base-$b$ framework, and interactive web graph visualization portal.

---

## 5. Cross-Project Outputs & Transparency

Throughout the 6-month period, the project will maintain open-science transparency:
1. **Monthly Public Progress Reports:** Published on GitHub Discussions detailing PR progress, benchmark findings, and technical roadmaps.
2. **Continuous Verification:** Every formal theorem backed by GitHub Actions CI running `lake build` against pinned Mathlib releases.
3. **Comprehensive Final Technical Report:** Summarizing the formalized theorems, the AI benchmark leaderboard, and lessons for neural-symbolic automated theorem proving.

---

## 6. Budget Justification & Financial Breakdown

The requested grant of **$45,000** covers six months of dedicated full-time execution.

| Budget Category | Monthly Rate | 6-Month Total | Percentage | Notes |
| :--- | :---: | :---: | :---: | :--- |
| **Full-Time Lead Researcher** | $6,500 / month | **$39,000** | 86.7% | 100% dedicated time (40+ hrs/week) on WP1, WP2, and WP3 formalizations |
| **Compute & Prover Evaluation** | $500 / month | **$3,000** | 6.7% | API compute credits for frontier reasoning models and provers at evaluation time, plus cloud runner compute |
| **Open Access & Dissemination** | $300 / month | **$1,800** | 4.0% | Zenodo DOI hosting, preprint archiving, documentation |
| **Tooling & Infrastructure** | $200 / month | **$1,200** | 2.6% | Upgrading repository toolchain to current Mathlib, CI runners, and verification hardware |
| **Total Requested Funding** | | **$45,000** | **100.0%** | |

### Detailed Budget Justification:
* **Researcher Stipend ($39,000):** Calculated at $6,500/month, reflecting standard compensation for an independent mathematical researcher and formal methods developer. This rate enables 100% full-time commitment on EMVE without dividing attention across external freelance or consulting contracts.
* **Compute & Benchmarking ($3,000):** Covers cloud GPU/CPU instances (e.g., RunPod / Lambda Labs / AWS) required to host and run open-weights provers across 100 benchmark instances at multiple temperature samplings (pass@1, pass@3), alongside commercial API credits for frontier reasoning models and dedicated GitHub Actions runners for continuous Lean 4 compilation.
* **Open Access & Dissemination ($1,800):** Covers permanent artifact preservation storage on Zenodo/IPFS, preprint open-access publication collateral, and public release hosting.
* **Tooling & Infrastructure ($1,200):** Covers repository migration costs to current Mathlib, backup hardware, high-volume persistent storage for proof transcripts, and CI infrastructure.

---

## 7. Project Timeline & Summary Matrix

| Period | Primary Work Package | Core Deliverable | Priority |
| :--- | :--- | :--- | :--- |
| **Month 1** | Mathlib direct product PR & toolchain migration | Submission of explicit direct-product isomorphism PR for $(\mathbb{Z}/2^n\mathbb{Z})^\times$ ($n \ge 2$), community engagement on Zulip, and full repository toolchain migration from v4.12.0 to current Mathlib | **Core** |
| **Month 2** | Mathlib review response & challenge hardening | Pursuing upstream acceptance through review feedback; hardening the 100-challenge suite to prevent deterministic tactic saturation | **Core** |
| **Month 3** | Benchmark evaluation harness | Deployment of multi-model evaluation harness across open provers and frontier reasoning APIs | **Core** |
| **Month 4** | AI Mathematical Reasoning Report | Public benchmark report documenting baseline performance, pass rates across difficulty tiers, and failure modes | **Core** |
| **Month 5** | Arithmetic carry bridge & trajectory lifting | Unconditional derivation of finite-scale approximation bound (`h_finite_step`) and backward trajectory lifting in Lean 4 | **Core** |
| **Month 6** | Spectral radius & Hausdorff dimension bound | Machine-checked transfer-matrix spectral bounds ($\|A^L\| \le C \mu^L$) and formal Hausdorff dimension upper bound | **Core / Stretch** |

---

## 8. Why Fund EMVE?

1. **Strategic Relevance:** Bridging formal proof assistants with external mathematical computation and automated AI evaluation is one of the highest-impact areas in modern AI and formal mathematics.
2. **De-risked Execution:** The applicant has already proved the ability to deliver working, kernel-checked code, published preprints, and reproducible artifacts independently.
3. **High Return on Investment:** A modest $45,000 grant yields an upstream Mathlib formalization, a public 100-challenge AI reasoning benchmark, and the foundational machine-checked bridges connecting discrete carry automata to fractal dimension theory.

---

*Submitted by Ezzeldin Ashraf Mohamed Shafey Wahba — November 2026*
