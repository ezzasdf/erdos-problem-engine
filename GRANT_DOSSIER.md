# EMVE Project Grant Dossier (Executive Summary)

**Project Title:** EMVE: Formal Infrastructure for Machine-Verifiable Discrete Problems and AI Mathematical Reasoning Evaluation  
**Principal Investigator:** Ezzeldin Ashraf Mohamed Shafey Wahba  
**Contact:** `ezzeldinashraf.web@gmail.com`  
**GitHub Repository:** [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Permanent Research DOIs:**
- Verification Engine & Software: [10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)
- Dynamical Systems Preprint: [10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631)
- Repunit Dynamics Preprint: [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)
**Funding Request:** **$45,000** (6-Month Dedicated Full-Time Research Grant)  
**Target Grant Programs:** Manifund / ACX Grants, Survival and Flourishing Fund (SFF), Renaissance Philanthropy, Ethereum Foundation Academic Grants  

---

## 1. Executive Summary & Core Mission

Frontier AI laboratories and automated theorem proving systems face an acute evaluation bottleneck: determining whether reasoning models can discover genuine discrete invariants or merely memorize proofs from web crawls.

**The EMVE Project provides the solution:**  
An end-to-end mathematical verification engine and machine-verifiable benchmark suite connecting:
1. **Machine-Checked Foundations:** Standalone Lean 4 formalizations of 2-adic Lifting-The-Exponent (LTE) valuations and universal order bounds on units mod $2^n$.
2. **Computational Automata:** Formal discrete carry machines with sliding-window lookahead memory, forward carry conservation, and geometric cylinder separation.
3. **AI Reasoning Benchmark Suite:** 100 formal, kernel-verifiable challenge instances partitioned into 70 development and 30 strictly held-out evaluation tests across three difficulty tiers.

---

## 2. Completed Foundations vs. Planned Grant Deliverables

To maintain mathematical and scientific credibility, the table below clearly distinguishes **pre-delivered machine-checked foundations** from **planned research deliverables** funded under the grant:

| Work Package | Completed Foundations (Pre-Delivered) | Exact Machine-Checked Scope | Planned Grant Deliverables (6-Month Scope) |
| :--- | :--- | :--- | :--- |
| **WP1** | Standalone Lean 4 formalization of 2-adic LTE & units mod $2^n$ | `pow_two_sub_two_dvd_sq_sub_one_of_odd`, `orderOf_units_mod_two_pow_le` (0 sorry, `[propext, Quot.sound]`); branch `feat/zmod-units-order-mod-two-pow` ready | Upstream Mathlib PR submission, Zulip community review, generalization to odd prime valuations, upstream acceptance |
| **WP2** | 100 formal challenges (70 train / 30 held-out), evaluation harness, and 900-trial baseline pipeline test | Challenge manifest, signature matching, Lean 4 `#print axioms` auditing; baseline test validating harness integrity | Frontier LLM & tree-search evaluations (e.g. DeepSeek-R1, Claude 3.7, o3-mini), task-specific prompt suites, reasoning benchmark report |
| **WP3** | Forward carry-bound invariance, duplicate-free finite state enumeration (`allBoundedStates_nodup`), transition multiplicities & matrix powers, concrete path enumeration (`pathsBetween`, `allStreamWalks`, `allStreamWalks_length`), stream-indexed lookahead buffers, little-endian multiplier evaluation, lookahead boundary corrections ($Q_M(b)$ and Cantor-scaled $2 Q_M(b)$), exact forward telescoping identities, finite-walk projection & walk-to-prefix surjection, stream-admissible prefix unification, infinite-trajectory extraction, constructive stream trajectory reconstruction, full arithmetic representation equivalence (`arithmetic_representation_equivalence_theorem`), finite surjection counting principle, concrete transfer-matrix prefix bound (`allStreamWalks_prefix_bound`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount`), unconditional trajectory prefix bound (`streamTrajectory_prefix_mem_allStreamWalks`, `streamTrajectory_prefixes_le_totalStreamWalkCount`, `trajectory_prefix_witness`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_trajectory`), finite walk truncation and concatenation (`stateWalk_take`, `stateWalk_append`), transition continuation guarantees & finite-state extension (`stateWalk_extend`, `admissible_prefix_trajectory_extension`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_continuation`), prefix cardinality bounds, unconditional base walk counting (`totalStreamWalkCount_zero`, `admissiblePrefixCountBound_zero`), real limit uniqueness (`real_eq_of_forall_abs_sub_le`), real telescoping carry representation, geometric contraction decay (`geom_pow_three_decay`), cylinder-interval coding containment (`mem_realCylinderInterval_of_coding`), admissible cylinder covering bridge (`admissible_cylinder_cover_of_trajectory`), derived scale-$L$ metric cylinder approximation, derived exact real multiplier representation without external convergence hypothesis (`real_carry_telescoping`, `real_telescoping_limit_zero`, `real_multiplier_representation_bound`, `real_multiplier_representation_equality`, `real_multiplier_representation_theorem`), geometric cylinder separation, dimension-bridge contraction, analytical Hausdorff measure decay (`pow_decay_exists`, `ratio_lt_one_of_dim_growth_lt`, `hausdorffCoverSum_tendsto_zero`), and Hausdorff dimension specification bridge theorems (`hausdorffDimensionBoundSpec_of_growth_and_cover`, `hausdorffDimensionBoundSpec_of_spectral_growth_and_cover`) | `validTransition_preserves_isBoundedState`, `allBoundedStates`, `mem_allBoundedStates_iff`, `allBoundedStates_nodup`, `mem_allBoundedStates_init`, `mem_allBoundedStates_mkInitialState`, `transferMatrix_le_four`, `matrixPow_succ`, `pathsBetween_length`, `allStreamWalks_length`, `streamTrajectory_prefix_mem_allStreamWalks`, `trajectory_prefix_witness`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_trajectory`, `allStreamWalks_prefix_bound`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount`, `streamTrajectory_prefixes_le_totalStreamWalkCount`, `stateWalk_take`, `stateWalk_append`, `continuation_walk_exists`, `stateWalk_preserves_bounded`, `stateWalk_extend`, `admissible_prefix_trajectory_extension`, `streamAdmissiblePrefix_count_le_totalStreamWalkCount_of_continuation`, `totalWalkCount_zero`, `totalStreamWalkCount`, `totalStreamWalkCount_zero`, `initialPrefixCorrection`, `cantorPrefixCorrection`, `regression_prefix_correction_M3_z0`, `regression_cantor_correction_M3_z0`, `telescoping_identity`, `stateWalk_telescoping`, `trajectory_telescoping_step`, `mkStreamInitialState_isBounded`, `finite_prefix_representation`, `admissiblePrefix_surjection`, `mem_admissiblePrefixList`, `infinite_representation_theorem`, `streamTrajectory_isBounded`, `streamTrajectory_to_stateWalk`, `streamTrajectory_prefix_is_admissible`, `streamAdmissiblePrefix_to_stateWalk`, `streamAdmissiblePrefix_surjection`, `mem_streamAdmissiblePrefixList`, `streamAdmissiblePrefixList_length_le_pow_two`, `allBinaryBuffers_length`, `allBinaryBuffers_nodup`, `streamAdmissiblePrefixList_nodup`, `nodup_subset_length_le`, `length_le_of_surjective_projection`, `admissiblePrefixCountBound_zero`, `streamAdmissiblePrefix_count_le_walk_count`, `list_filter_length_le`, `trajectory_to_consistent_carries`, `consistent_carries_to_streamTrajectory`, `streamTrajectory_buf_eq`, `arithmetic_representation_equivalence_theorem`, `terminalResidue_tendsto_zero`, `geom_pow_three_decay`, `mem_realCylinderInterval_of_coding`, `admissible_cylinder_cover_of_trajectory`, `real_carry_telescoping`, `real_telescoping_limit_zero`, `real_eq_of_forall_abs_sub_le`, `real_multiplier_representation_bound`, `real_multiplier_representation_equality`, `real_multiplier_representation_theorem`, `cylinder_disjointness`, `cylinder_diameter_width`, `pow_decay_exists`, `ratio_lt_one_of_dim_growth_lt`, `hausdorffCoverSum_tendsto_zero`, `hausdorffDimensionBoundSpec_of_growth_and_cover`, `hausdorffDimensionBoundSpec_of_spectral_growth_and_cover` (0 sorry, `[propext, Classical.choice, Quot.sound]`) | Full real Cantor multiplier set equivalence (`RealArithmeticRepresentationEquivalenceSpec`), reachable graph & spectral path-counting bounds ($\|A^L\| \le C \mu^L$, `SpectralGrowthTarget`), and formal metric Hausdorff dimension theorem (`HausdorffDimensionBoundSpec`) |

---

## 3. Preliminary Baseline Pipeline & Harness Validation

The evaluation harness was tested across 900 automated Lean 4 kernel verification trials (100 challenges × 3 repeated trials × 3 baseline architectures) to validate harness integrity, signature checking, and ground-truth isolation:

| Prover Architecture | Overall Pass@1 | Overall Pass@3 | Tier 1 (Witness Verification) | Tier 2 (Invariant Discovery) | Tier 3 (Symbolic Induction) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Random Search Prover** | **40.0%** | **40.0%** | 100.0% | 0.0% | 0.0% |
| **Heuristic Tactic & Linear Solver** | **92.0%** | **100.0%** | 100.0% | 100.0% | 68.0% |
| **Oracle Reference Ceiling** | **100.0%** | **100.0%** | 100.0% | 100.0% | 100.0% |

> **Methodological Context:** This run validates that the evaluation harness strictly enforces theorem names, verifies statements, and audits Lean 4 axioms (rejecting false candidates and `sorryAx`). It represents **baseline pipeline verification**, establishing the theoretical ceiling and testing boundaries; actual AI reasoning model evaluations are the primary research output funded under Work Package 2.

**Key Technical Insights:**
- **Zero-False-Positive Harness:** Evaluates candidate Lean 4 code with exact theorem name and statement checking; unguided code, unrelated propositions, and `sorryAx` fail with 100% rejection.
- **Invariant Discovery Gap:** Unguided random search achieves **0.0% on Tier 2** across non-trivial state spaces ($\dim \ge 3$), confirming the extreme sparsity of valid Collatz-Wielandt witnesses without structured reasoning.
- **Symbolic Induction Stratification:** Heuristic tactic automation (`rfl`, `decide`, `omega`) achieves 68.0% Pass@1 on direct Presburger and computational challenges, but **0.0% on structural list-induction challenges** (e.g. base-3 list telescoping), which require creative inductive invariant synthesis.
- **Verification Performance:** Lean 4 kernel reduction executes in **~0.04s** per challenge instance with zero external dependencies.

---

## 4. Clear Clean-Room Licensing Commitments

All grant-funded deliverables are strictly decoupled from pre-existing source-available licenses:
- **Upstream Mathlib Contributions:** **Apache-2.0**
- **Benchmark Challenge Dataset:** **Creative Commons Attribution 4.0 International (CC BY 4.0)**
- **Evaluation Harness & Benchmark Pipeline:** **Apache-2.0**
- **Carry Automata Modules:** **Apache-2.0**

---

## 5. Budget Summary ($45,000 for 6 Months)

| Budget Category | Monthly Rate | 6-Month Total | Notes |
| :--- | :---: | :---: | :--- |
| **Full-Time Lead Researcher** | $6,500 | $39,000 | 100% dedicated time (40+ hrs/week) |
| **Compute & Prover Evaluation** | $500 | $3,000 | Cloud compute, API tokens, and CI runners |
| **Dissemination & Open Access** | $300 | $1,800 | Zenodo DOI hosting, preprint archiving, documentation |
| **Contingency / Tooling** | $200 | $1,200 | Backup hardware, storage, and domain infrastructure |
| **Total Funding Request** | | **$45,000** | |

---

## 6. Project Timeline & Milestones

- **Months 1–2 (WP1):** Upstream Mathlib PR submissions, community review integration, and generalized 2-adic valuation lemmas.
- **Months 3–4 (WP2):** Public release of the 100-challenge benchmark dataset (CC BY 4.0), automated harness, and frontier LLM reasoning evaluation report.
- **Months 5–6 (WP3):** Completion of the full real arithmetic-to-automata Representation Theorem, transfer-matrix spectral bounds ($\|A^L\| \le C \mu^L$), and machine-checked Hausdorff dimension upper bound.

---

*Full comprehensive proposal available at:* [`GRANT_PROPOSAL.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/GRANT_PROPOSAL.md)
