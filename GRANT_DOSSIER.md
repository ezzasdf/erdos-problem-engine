# EMVE Project Grant Dossier (Executive Summary)

**Project Title:** EMVE: Formal Infrastructure for Machine-Verifiable Discrete Problems and AI Mathematical Reasoning Evaluation  
**Principal Investigator & Author:** Ezzeldin Ashraf Mohamed Shafey Wahba (GitHub: [`@ezzasdf`](https://github.com/ezzasdf))  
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
1. **Machine-Checked Upstream Contributions (WP1):** Standalone Lean 4 formalization of universal order bounds on units mod $2^n$, staged for upstream Mathlib integration.
2. **AI Reasoning Benchmark Suite (WP2):** 100 formal, kernel-verifiable challenge instances across three difficulty tiers with automated evaluation harnesses designed to measure deep mathematical reasoning in frontier LLMs.
3. **Discrete Carry Automata & Dimension Theory (WP3):** Formal discrete carry machines with sliding-window lookahead memory, forward carry conservation, geometric cylinder separation, and Hausdorff dimension bridge specifications.

---

## 2. Pre-Existing Feasibility Foundations vs. Funded Grant Deliverables

To maintain mathematical and scientific credibility, the table below clearly distinguishes **pre-existing feasibility foundations (completed to de-risk the project)** from the **new research deliverables funded under the 6-month $45,000 grant**:

| Work Package | Technical De-Risking Accomplished to Date (Feasibility Foundations) | Exact Machine-Checked Scope | Planned Grant Deliverables ($45,000 Funded Scope) |
| :--- | :--- | :--- | :--- |
| **WP1** | Authored DeepMind formal conjectures PR [`#8370`](https://github.com/google-deepmind/formal-conjectures/pull/8370) (all CI passed); formalized unit order bound mod $2^n$ (`orderOf_units_mod_two_pow_le` in `TwoAdicLTE.lean`, 0 sorry, `[propext, Quot.sound]`); draft PR staged at Mathlib [`#46737`](https://github.com/leanprover-community/mathlib4/pull/46737) | `pow_two_sub_two_dvd_sq_sub_one_of_odd`, `orderOf_units_mod_two_pow_le` | Reframing toward the missing explicit direct product isomorphism $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \text{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \text{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$ via Zulip consultation, upstream acceptance, and repository toolchain migration |
| **WP2** | 100 formal challenge specifications, automated Lean 4 evaluation harness, and 900-trial control harness integrity test | Exact signature checking, `#print axioms` auditing (rejecting false candidates and `sorryAx`), kernel reduction benchmarking (~0.04s/eval) | Hardening the challenge suite to prevent saturation by deterministic tactics; benchmarking the strongest open automated theorem prover alongside two current frontier reasoning APIs at evaluation time with cloud API compute; producing the AI Mathematical Reasoning Report |
| **WP3** | Discrete carry automaton graph, forward carry invariance ($u^* = \lfloor A / 2 \rfloor$), duplicate-free state enumeration (`allBoundedStates_nodup`), finite transfer-matrix powers and path counts (`pathsBetween_length`, `allStreamWalks_length`), finite forward telescoping identities, stream-indexed lookahead buffers, trajectory-to-walk extraction (`streamTrajectory_prefix_mem_allStreamWalks`, `trajectory_prefix_witness`), finite walk truncation/concatenation, limit passage reduction theorem (`real_multiplier_representation_equality`, `real_multiplier_representation_approx_bound`, `real_multiplier_representation_equality_of_finite_step`), geometric contraction decay (`geom_pow_three_decay`), cylinder coding containment (`mem_realCylinderInterval_of_coding`), and conditional dimension bridge theorems (`admissible_cylinder_cover_of_trajectory`, `hausdorffCoverSum_tendsto_zero`, `hausdorffDimensionBoundSpec_of_growth_and_cover`, `hausdorffDimensionBoundSpec_of_spectral_growth_and_cover`) | 45+ verified theorems in `CarryAutomaton.lean` and `CylinderCover.lean` (0 sorry, `[propext, Classical.choice, Quot.sound]`) | **The Core Mathematical Bridges (Funded Scope):** (1) Proving the finite-scale approximation bound (`h_finite_step`) without an additional finite-scale residue hypothesis, from the established coding correspondences, carry recurrence, and invariant bounds; (2) Proving backward trajectory lifting (every finite admissible walk extends to an infinite trajectory); (3) Transfer-matrix spectral radius proof ($\|A^L\| \le C \mu^L$) via Perron-Frobenius theory; (4) Unconditional cylinder covering and machine-checked Hausdorff dimension bound |

---

## 3. Harness Infrastructure & Pipeline Integrity Validation

To strictly validate harness integrity, signature checking, and ground-truth isolation prior to running expensive frontier LLM evaluations, the evaluation harness was tested across 900 automated Lean 4 kernel verification trials (100 challenges × 3 repeated trials × 3 control architectures):

| Control Harness Architecture | Overall Pass@1 | Overall Pass@3 | Tier 1 (Witness Verification) | Tier 2 (Invariant Discovery) | Tier 3 (Symbolic Induction) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Random Search Baseline** | **40.0%** | **40.0%** | 100.0% | 0.0% | 0.0% |
| **Deterministic Tactic ATP Baseline (`linarith`/`omega`)** | **92.0%** | **100.0%** | 100.0% | 100.0% | 68.0% |
| **Ground-Truth Oracle Reference Ceiling** | **100.0%** | **100.0%** | 100.0% | 100.0% | 100.0% |

> **Important Methodological Note:** This run validates **harness mechanics and kernel auditing**, NOT actual AI reasoning models. 
> - The deterministic tactic solver represents the classical automated theorem proving (ATP) baseline: it solves simple Presburger arithmetic and decidable finite checks, but completely fails on Tier 3 structural inductions (0.0%).
> - Under WP2 grant funding, the benchmark challenge suite is being recalibrated to prevent trivial tactic saturation, and actual frontier AI models (the strongest open automated theorem prover alongside two current frontier reasoning APIs at evaluation time) will be evaluated using dedicated API compute credits.

**Key Technical Insights:**
- **Zero-False-Positive Harness:** Evaluates candidate Lean 4 code with exact theorem name and statement checking; unguided code, unrelated propositions, and `sorryAx` fail with 100% rejection.
- **Invariant Discovery Gap:** Unguided random search achieves **0.0% on Tier 2** across non-trivial state spaces ($\dim \ge 3$), confirming the extreme sparsity of valid Collatz-Wielandt witnesses without structured reasoning.
- **Symbolic Induction Stratification:** Heuristic tactic automation (`rfl`, `decide`, `omega`) achieves 68.0% Pass@1 on direct Presburger and computational challenges, but **0.0% on structural list-induction challenges** (e.g. base-3 list telescoping), which require creative inductive invariant synthesis.
- **Verification Performance:** Lean 4 kernel reduction executes in **~0.04s** per challenge instance with zero external dependencies.

---

## 4. Clear Clean-Room Open-Source Licensing Commitments

All grant-funded deliverables are 100% open-source under permissive community licenses, with zero proprietary claims:
- **Upstream Mathlib Contributions:** **Apache-2.0**
- **Benchmark Challenge Dataset:** **Creative Commons Attribution 4.0 International (CC BY 4.0)**
- **Evaluation Harness & Benchmark Pipeline:** **Apache-2.0**
- **Carry Automata Modules:** **Apache-2.0**

*All commercial explorations and external business models have been completely sequestered from this open-science repository into private repositories.*

---

## 5. Budget Summary ($45,000 for 6 Months)

| Budget Category | Monthly Rate | 6-Month Total | Notes & Funded Work |
| :--- | :---: | :---: | :--- |
| **Full-Time Lead Researcher** | $6,500 | $39,000 | 100% dedicated time (40+ hrs/week) on WP1, WP2, and WP3 mathematical proofs |
| **Frontier AI API Compute & Cloud** | $500 | $3,000 | API compute credits for frontier reasoning models and provers at evaluation time, plus cloud runner compute |
| **Dissemination & Open Access** | $300 | $1,800 | Zenodo DOI hosting, preprint updates, open-access publication documentation |
| **Tooling & Infrastructure** | $200 | $1,200 | Upgrading repository toolchain to current Mathlib, CI runners, and verification hardware |
| **Total Funding Request** | | **$45,000** | Fully delivers all three work packages |

---

## 6. Project Timeline & Milestones

- **Months 1–2 (Work Package 1):** Submitting and pursuing upstream review for the explicit direct product isomorphism $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \operatorname{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$ ($n \ge 2$) in Mathlib, active community engagement on Zulip, and full repository toolchain migration from v4.12.0 to current Mathlib.
- **Months 3–4 (Work Package 2):** Challenge suite hardening to eliminate deterministic tactic saturation, multi-model evaluation harness deployment, API evaluation across provers and frontier reasoning models, and publication of the AI Mathematical Reasoning Report.
- **Months 5–6 (Work Package 3):** Mathematical bridge formalizations: unconditional derivation of the finite-scale approximation bound (`h_finite_step`), backward trajectory lifting, transfer-matrix spectral bounds ($\|A^L\| \le C \mu^L$), and machine-checked Hausdorff dimension upper bound.

---

*Full comprehensive proposal available at:* [`GRANT_PROPOSAL.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/GRANT_PROPOSAL.md)
