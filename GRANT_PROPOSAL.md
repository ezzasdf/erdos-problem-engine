# Grant Proposal: EMVE — Machine-Verifiable Mathematical Challenges & AI Reasoning Evaluation in Lean 4

**Project Title:** EMVE: Formal Infrastructure for Machine-Verifiable Discrete Problems and AI Mathematical Reasoning Evaluation  
**Applicant:** Ezzeldin Ashraf Mohamed Shafey Wahba  
**Contact:** `ezzeldinashraf.web@gmail.com`  
**GitHub Repository:** [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Permanent Research DOIs:** 
- Verification Engine & Software: [10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)
- Dynamical Systems / SFT Paper: [10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631)
- Number Theory / Repunit Dynamics Paper: [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)
**Funding Request:** **$45,000** (6-Month Full-Time Research Grant)  
**Target Grant Programs:** Manifund / ACX Grants, Protocol Labs Public Goods, Renaissance Philanthropy, Ethereum Foundation

---

## 1. Executive Summary & Central Mission

Frontier AI labs and automated reasoning systems face a critical bottleneck: **evaluating whether language models and automated provers can genuinely perform non-trivial discrete mathematical reasoning, or whether they simply memorize known proofs from internet training corpora.**

Existing benchmarks (e.g., GSM8k, MATH, MiniF2F) suffer from data contamination and binary pass/fail grading without fine-grained intermediate feedback. In contrast, discrete dynamical systems, carry cascades, and transfer-matrix spectra generate **infinite parametric families of hard, non-trivial problems** whose truth is certified by small, machine-verifiable certificates (e.g., integer Collatz-Wielandt vectors and quadratic-field Sturm sign chains).

**The central mission of EMVE (Erdős Mathematical Verification Engine):**
> *To build end-to-end formal infrastructure for transforming hard discrete mathematical problems into machine-verifiable challenges, and to use those challenges to evaluate and advance automated AI mathematical reasoning.*

This project connects three tightly integrated pillars:
1. **Rigorous Foundations:** Machine-checked Lean 4 theorems establishing 2-adic valuation bounds and multiplicative unit group structures.
2. **Computational Representations:** Concrete, formalized carry automata and transfer matrices connecting digit dynamics to spectral bounds.
3. **AI Evaluation Infrastructure:** A standardized, stratified benchmark suite of 100+ formal challenge instances testing whether modern AI reasoning systems can discover mathematical invariants and produce kernel-valid Lean proofs.

---

## 2. Demonstrated Track Record (What is Already Built)

The applicant has already designed, implemented, and verified the core engine independently:

* **Open-Source Software & Verification Engine:** EMVE is published on Zenodo ([DOI: 10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)) under PolyForm Strict 1.0.0. It features a portable JSON certificate schema (`emve-cert-v1`), a 23-multiplier verified catalog, and a standalone Python auditor verifying certificates in 0.001 seconds using pure integer arithmetic.
* **Mathlib-Aligned Lean 4 Formalization:** Developed a candidate module (`OrderOfThree.lean`) establishing 2-adic Lifting-The-Exponent (LTE) valuations and subgroup complement structures in $(\mathbb{Z}/2^n\mathbb{Z})^\times$, passing all 14 `#lint` checks against Mathlib master (`v4.37.0-rc1`) with **zero warnings, zero custom axioms, and zero `sorry`**.
* **Two Substantive Research Preprints:** Discovered a second infinite family of extremal Cantor multipliers ($M = 3^{2a} - 3^a + 1$) and proved the analytical dimension bridge, published with permanent DOIs ([10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631) and [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)).
* **CI & Reproducibility:** Automated test suite and Lake build pipeline verified on Linux and macOS environments.

---

## 3. Six-Month Work Packages & Measurable Deliverables

To ensure accountability, milestones are defined around **achievable research outputs and concrete artifacts** under the direct control of the applicant, rather than depending on external merge schedules.

```
       MONTHS 1–2                    MONTHS 3–4                    MONTHS 5–6
┌────────────────────────┐    ┌────────────────────────┐    ┌────────────────────────┐
│   Work Package 1:      │    │   Work Package 2:      │    │   Work Package 3:      │
│ Generalized 2-Adic LTE │───▶│ EMVE Formal Benchmark  │───▶│ Carry Automata & Path  │
│ & Mathlib PR Submissions│   │   & AI Eval Harness    │    │ Duality Formalization  │
└────────────────────────┘    └────────────────────────┘    └────────────────────────┘
            │                             │                             │
            ▼                             ▼                             ▼
   Verified Lean code            100+ validated tests         Tightly scoped library
   & submitted PRs               & multi-model report         & technical whitepaper
```

### Work Package 1 (Months 1–2): Generalized 2-Adic LTE & Mathlib Formalization
* **Objective:** Extend specific unit results to a general theorem covering all odd residue classes with maximal multiplicative order.
* **Technical Scope:**
  - Formalize general 2-adic Lifting-The-Exponent (LTE) valuation for $v_2(a^{2^k} - 1)$ for any odd integer $a$.
  - Prove that $\text{orderOf } a = 2^{n-2}$ in $(\mathbb{Z}/2^n\mathbb{Z})^\times$ uniformly for all $a \equiv 3 \text{ or } 5 \pmod 8$.
  - Formalize the complementary direct-product subgroup decomposition $(\mathbb{Z}/2^n\mathbb{Z})^\times \cong \langle a \rangle \times \langle -1 \rangle$ for $n \ge 3$.
* **Measurable Outcomes:**
  - Self-contained, fully verified Lean 4 library in repository.
  - Well-documented Pull Requests submitted to `leanprover-community/mathlib4` following community style guidelines.
  - Active engagement with maintainer feedback during review cycles.

### Work Package 2 (Months 3–4): The EMVE AI Reasoning Benchmark Suite
* **Objective:** Turn discrete certificate problems into a standardized, machine-verifiable evaluation benchmark for AI mathematical reasoning.
* **Technical Scope:**
  - **100+ Validated Lean 4 Challenges:** Generate 100+ formal problem statements across three stratified difficulty levels:
    - *Level 1 (Witness Verification):* Model is provided an integer candidate vector and must formalize the matrix-vector certificate inequality in Lean 4.
    - *Level 2 (Invariant Discovery):* Model is given a discrete transition matrix and must generate both the integer Collatz-Wielandt witness and its Lean formalization.
    - *Level 3 (Symbolic Induction):* Model must prove inductive carry bounds across parameterized families (e.g., arbitrary lag parameters $b > a$).
  - **Exact Machine-Verifiable Correctness:** Zero prompt ambiguity; correctness is determined strictly by compilation through the Lean 4 kernel (`lake build`, 0 `sorry`, 0 custom axioms).
  - **Reproducible Evaluation Harness:** Open-source Python/Lean pipeline running automated zero-shot and few-shot inference, proof compilation, error categorization, and pass@k metric tracking.
  - **Model Evaluation:** Benchmark accessible state-of-the-art reasoning systems, including:
    - API reasoning models: OpenAI o1-preview / o1-mini, Claude 3.5 Sonnet, Gemini 1.5 Pro.
    - Open-weights formal provers: DeepSeek-Prover-V1.5, Llama-3-70B-Instruct, NuminaMath.
* **Measurable Outcomes:**
  - Public GitHub repository containing the 100+ challenge instances, validation harnesses, and baseline results.
  - Empirical report analyzing failure modes of current LLMs (e.g., arithmetic hallucination vs. inductive breakdown).

### Work Package 3 (Months 5–6): Tightly Scoped Carry Automata & Path Duality
* **Objective:** Formalize a concrete, foundational computational representation of discrete carry machines in Lean 4.
* **Technical Scope:**
  - Formalize a concrete finite-state carry automaton for base-$b$ multiplier intersections.
  - Formally construct its explicit transition matrix and define the zero-reachable subgraph.
  - Prove the fundamental Representation Lemma connecting admissible automaton paths to ternary expansions in $C(1, M)$.
  - Formalize the Transfer Matrix Counting Theorem bounding path counts by spectral radius.
* **Measurable Outcomes:**
  - Clean Lean 4 module containing the carry automaton type, path-counting lemmas, and automated examples.
  - Comprehensive developer documentation and interactive web graph visualizer for discrete carry states.

---

## 4. Cross-Project Outputs & Transparency

Throughout the 6-month period, the project will maintain open-science transparency:
1. **Monthly Public Progress Reports:** Published on GitHub Discussions detailing PR progress, benchmark findings, and technical roadmaps.
2. **Continuous Verification:** Every formal theorem backed by GitHub Actions CI running `lake build` against pinned Mathlib releases.
3. **Comprehensive Final Technical Report:** Summarizing the formalized theorems, the AI benchmark leaderboard, and lessons for neural-symbolic automated theorem proving.

---

## 5. Budget Justification & Financial Breakdown

The requested grant of **$45,000** covers six months of dedicated full-time execution.

| Budget Category | Monthly Rate | 6-Month Total | Percentage |
| :--- | :--- | :--- | :--- |
| **Full-Time Researcher Stipend** | $6,500 / month | **$39,000** | 86.7% |
| **Compute & Parallel Benchmarking** | $500 / month | **$3,000** | 6.7% |
| **Documentation, Portal & Dissemination** | $500 / month | **$3,000** | 6.7% |
| **Total Requested Funding** | | **$45,000** | **100.0%** |

### Detailed Budget Justification:
* **Researcher Stipend ($39,000):** Calculated at $6,500/month, reflecting competitive compensation for an independent mathematical researcher and formal methods developer. This rate allows the applicant to work 100% full-time on EMVE without dividing attention across external freelance or consulting contracts.
* **Compute & Benchmarking ($3,000):** Covers cloud GPU/CPU instances (e.g., RunPod / Lambda Labs / AWS) required to host and run open-weights models (DeepSeek-Prover, Llama 3) across 100+ benchmark instances at multiple temperature samplings (pass@1, pass@10), alongside commercial API credits (OpenAI, Anthropic) and dedicated GitHub Actions runners for continuous Lean 4 compilation.
* **Documentation, Portal & Dissemination ($3,000):** Covers web hosting for the interactive benchmark leaderboard and carry-graph visualization portal, domain registration, artifact preservation storage on Zenodo/IPFS, and preparation of open-access publication collateral.

---

## 6. Project Timeline & Summary Matrix

| Period | Primary Work Package | Core Deliverable |
| :--- | :--- | :--- |
| **Month 1** | Generalized LTE 2-adic valuation | Lean proof of $v_2(a^{2^k}-1)$ for all odd $a$; submit PR 1 |
| **Month 2** | Subgroup complements mod $2^n$ | Lean proof of $\langle a \rangle \times \langle -1 \rangle \cong (\mathbb{Z}/2^n\mathbb{Z})^\times$; submit PR 2 |
| **Month 3** | Benchmark dataset creation | 100+ formal challenges across 3 difficulty levels created & validated |
| **Month 4** | Multi-model evaluation & harness | Automated eval harness released; benchmark o1, Claude, DeepSeek |
| **Month 5** | Formal carry automaton | Lean formalization of base-$b$ carry automaton and path representation |
| **Month 6** | Transfer matrix bounds & release | Formal path counting theorems; final whitepaper & public portal |

---

## 7. Why Fund EMVE?

1. **Strategic Relevance:** Bridging formal proof assistants with external mathematical computation and automated AI evaluation is one of the highest-impact areas in modern AI and formal mathematics.
2. **De-risked Execution:** The applicant has already proved the ability to deliver working, kernel-checked code, published preprints, and reproducible artifacts independently.
3. **High Return on Investment:** A modest $45,000 grant yields two submitted Mathlib formalizations, a public 100-challenge AI reasoning benchmark, and a foundational discrete automata library.

---

*Submitted by Ezzeldin Ashraf Mohamed Shafey Wahba — November 2026*
