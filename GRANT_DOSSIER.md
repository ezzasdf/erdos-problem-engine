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

## 2. Completed Milestones & Pre-Delivered Deliverables

Unlike early-stage proposals that begin from scratch, the applicant has already designed, implemented, and kernel-verified core foundations across all three project work packages:

| Work Package | Deliverable | Status | Primary Code / Artifact Link | Verification Standard |
| :--- | :--- | :---: | :--- | :--- |
| **WP1** | 2-Adic LTE & Modular Units | **100% Verified** | [`TwoAdicLTE.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP1_LTE/TwoAdicLTE.lean) | 0 sorry, 0 custom axioms, `[propext, Quot.sound]` |
| **WP1** | Upstream Mathlib4 Feature Branch | **Branch Ready** | [`ezzasdf/mathlib4:feat/zmod-units-order-mod-two-pow`](https://github.com/ezzasdf/mathlib4/tree/feat/zmod-units-order-mod-two-pow) | Typechecked with Lean 4.12.0 against Mathlib |
| **WP2** | 100-Challenge Benchmark Suite | **Delivered** | [`benchmarks/dataset/`](https://github.com/ezzasdf/erdos-problem-engine/tree/main/benchmarks/dataset) | 70 Train / 30 Quarantined Held-Out instances |
| **WP2** | Automated Evaluation Harness | **Delivered** | [`eval_harness.py`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/benchmarks/eval_harness.py) | Pass@1 / Pass@3, Lean 4 kernel verification |
| **WP2** | Empirical Baseline Prover Report | **Completed** | [`BASELINE_EVALUATION_REPORT.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/benchmarks/BASELINE_EVALUATION_REPORT.md) | 900 Lean 4 kernel trials across 3 baseline provers |
| **WP3** | Discrete Carry Automata | **100% Verified** | [`CarryAutomaton.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CarryAutomaton.lean) | Exact telescoping identity strictly in $\mathbb{N}$ (0 sorry) |
| **WP3** | Geometric Cylinder Separation | **100% Verified** | [`CylinderCover.lean`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/ErdosTernary/ErdosTernary/WP3_Automata/CylinderCover.lean) | Disjointness & diameter bounds $\le 3^{-L}$ (0 sorry) |

---

## 3. Empirical Baseline Evaluation Highlights

The benchmark suite was evaluated across 900 Lean 4 kernel trials (100 challenges $\times$ 3 repeated trials $\times$ 3 baseline provers):

| Prover Architecture | Overall Pass@1 | Overall Pass@3 | Tier 1 (Witness Verification) | Tier 2 (Invariant Discovery) | Tier 3 (Symbolic Induction) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Random Search Prover** | **83.0%** | **83.0%** | 100.0% | 51.4% | 100.0% |
| **Heuristic Linear Solver** | **100.0%** | **100.0%** | 100.0% | 100.0% | 100.0% |
| **Reference Ground-Truth** | **100.0%** | **100.0%** | 100.0% | 100.0% | 100.0% |

**Key Takeaways:**
- **Verification Speed:** Lean 4 kernel reduction evaluates in **~0.04s** per challenge with zero external library overhead.
- **Invariant Discovery Gap:** High-dimensional state spaces ($n \ge 15$) defeat naive random search, while algebraic Perron-Frobenius relaxation achieves 100%, establishing an effective benchmark for frontier LLM reasoners.
- **Strict Quarantining:** The 30 held-out instances were evaluated with zero prompt tuning or parameter exploration.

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
- **Months 5–6 (WP3):** Completion of the formal Representation Theorem, transfer-matrix spectral bounds, and project synthesis report.

---

*Full comprehensive proposal available at:* [`GRANT_PROPOSAL.md`](https://github.com/ezzasdf/erdos-problem-engine/blob/main/GRANT_PROPOSAL.md)
