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

Frontier AI labs and automated reasoning systems face a critical evaluation bottleneck: **determining whether language models and automated provers can genuinely perform non-trivial discrete mathematical reasoning, or whether they simply memorize known proofs from internet training corpora.**

Existing benchmark suites (e.g., GSM8k, MATH, MiniF2F) suffer from data contamination and binary pass/fail grading without fine-grained intermediate feedback. In contrast, discrete dynamical systems, carry cascades, and transfer-matrix spectra generate **infinite parametric families of hard, non-trivial problems** whose truth is certified by compact, machine-verifiable witnesses (such as integer Collatz-Wielandt vectors and quadratic-field Sturm sign chains).

**The central mission of EMVE (Erdős Mathematical Verification Engine):**
> *To build end-to-end formal infrastructure for transforming hard discrete mathematical problems into machine-verifiable challenges, and to use those challenges to evaluate and advance automated AI mathematical reasoning.*

This project connects three tightly integrated pillars:
1. **Rigorous Foundations:** Machine-checked Lean 4 theorems establishing generalized 2-adic valuation bounds and multiplicative unit group structures.
2. **Computational Representations:** Concrete, formalized carry automata and transfer matrices connecting digit dynamics to spectral bounds.
3. **AI Evaluation Infrastructure:** A standardized, stratified benchmark suite of 100+ formal challenge instances testing whether modern AI reasoning systems can discover mathematical invariants and produce kernel-valid Lean proofs.

---

## 2. Demonstrated Track Record & Licensing Architecture

The applicant has already designed, implemented, and verified the core engine independently:

* **Publicly Available Verification Engine:** The core EMVE engine is published on Zenodo ([DOI: 10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)) under the **PolyForm Strict License 1.0.0** (source-available, free for noncommercial research and educational use). It features a portable JSON certificate schema (`emve-cert-v1`), a 23-multiplier catalog, and a standalone Python auditor verifying certificates in 0.001 seconds using pure integer arithmetic.
* **Mathlib-Aligned Lean 4 Formalization:** Developed a candidate module (`OrderOfThree.lean`) establishing 2-adic Lifting-The-Exponent (LTE) valuations and subgroup complement structures in $(\mathbb{Z}/2^n\mathbb{Z})^\times$, passing all 14 `#lint` checks against Mathlib master (`v4.37.0-rc1`) with **zero warnings, zero custom axioms, and zero `sorry`**.
* **Two Substantive Research Preprints:** Discovered a second infinite family of extremal Cantor multipliers ($M = 3^{2a} - 3^a + 1$) and proved the analytical dimension bridge, published with permanent DOIs ([10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631) and [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)).

### Explicit Licensing Architecture for Grant Deliverables
To ensure complete transparency and maximize open public benefit:
* **Existing Engine:** The underlying EMVE repository and certificate generation core remain under **PolyForm Strict 1.0.0** (protecting commercial rights while permitting free academic and noncommercial verification).
* **Upstream Mathlib Contributions (WP1):** Licensed under **Apache-2.0**, fully conforming to Mathlib's contribution requirements.
* **Benchmark Dataset & Problem Specifications (WP2):** Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** for universal academic and industry benchmarking.
* **Evaluation Harness & Runner Scripts (WP2):** Released under the permissive **Apache-2.0 License** to encourage unencumbered community integration into automated training pipelines.
* **Carry Automata Formal Library (WP3):** Licensed under **Apache-2.0** for direct upstream Mathlib compatibility.

---

## 3. Six-Month Work Packages & Measurable Deliverables

Milestones are defined around **achievable research outputs and concrete artifacts** under the direct control of the applicant, rather than depending on external merge schedules.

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
* **Objective:** Formalize generalized 2-adic valuation identities and classify maximal-order unit generators mod $2^n$ with exact mathematical boundary conditions.
* **Technical Scope:**
  - **General 2-Adic LTE Identity:** Formalize that for any odd integer $a \notin \{-1, 1\}$ and any $k \ge 1$:
    $$v_2(a^{2^k} - 1) = v_2(a - 1) + v_2(a + 1) + k - 1$$
    explicitly isolating the trivial exclusions $a = \pm 1$ where the valuation is undefined or degenerate.
  - **Maximal-Order Classification:** Formally characterize the maximal multiplicative order in $(\mathbb{Z}/2^n\mathbb{Z})^\times$:
    - For $n \ge 4$, an odd integer $a$ attains maximal order $2^{n-2}$ if and only if $a \equiv 3 \text{ or } 5 \pmod 8$.
    - For $n = 3$, all odd non-identity elements ($3, 5, 7 \pmod 8$) achieve maximal order $2^{3-2} = 2$.
  - **Subgroup Complement Structure:** Formalize the direct-product decomposition $(\mathbb{Z}/2^n\mathbb{Z})^\times \cong \langle a \rangle \times \langle -1 \rangle$ for all $n \ge 3$ and any maximal generator $a \equiv 3 \pmod 8$.
* **Measurable Deliverables:**
  - Self-contained, fully verified Lean 4 library in repository under Apache-2.0.
  - Submission of well-documented, clean Pull Requests to `leanprover-community/mathlib4` adhering to Mathlib guidelines.
  - Active response and refinement during community review cycles.
  - Fully verified standalone formalization regardless of upstream merge timing.

### Work Package 2 (Months 3–4): The EMVE AI Reasoning Benchmark Suite
* **Objective:** Turn discrete certificate problems into a standardized, machine-verifiable evaluation benchmark for AI mathematical reasoning.
* **Technical Scope:**
  - **100+ Validated Lean 4 Challenges:** Generate 100+ formal problem statements across three stratified difficulty levels:
    - *Level 1 (Witness Verification):* The model is provided an integer candidate vector $v$ and must formalize the certificate inequality $M v \le \lambda v$ in Lean 4.
    - *Level 2 (Invariant Discovery):* The model is given a discrete transition matrix and must discover both the integer Collatz-Wielandt witness vector and its formal Lean proof.
    - *Level 3 (Symbolic Induction):* The model must prove parameterized carry bounds across variable lag families (e.g., induction over lag $b > a$).
  - **Exact Machine-Verifiable Correctness:** Zero prompt ambiguity; correctness is verified strictly by Lean 4 kernel compilation (`lake build`, 0 `sorry`, 0 custom axioms).
  - **Open-Source Evaluation Harness (Apache-2.0):** Python runner automating zero-shot and few-shot evaluation, proof compilation, error diagnostics, and pass@k tracking.
  - **Model Selection & Evaluation Policy:**
    - Benchmark at least **five accessible state-of-the-art reasoning systems** active at evaluation time.
    - Balanced evaluation matrix spanning leading commercial reasoning APIs and leading open-weights formal theorem proving models.
    - Standardized evaluation protocol: publish exact model version hashes, decoding parameters (temperature, max tokens), evaluation timestamps, and prompt templates.
    - Transparent reporting: explicitly document any inaccessible or altered models rather than unannounced substitutions.
* **Measurable Deliverables:**
  - Public GitHub repository containing the 100+ challenge dataset (CC BY 4.0) and automated evaluation harness (Apache-2.0).
  - Public benchmark report documenting baseline performance, pass rates across difficulty tiers, and qualitative failure modes (arithmetic hallucination vs. inductive breakdown).

### Work Package 3 (Months 5–6): Tightly Scoped Carry Automata & Path Duality
* **Objective:** Formalize a concrete, foundational computational representation of discrete carry machines in Lean 4.
* **Technical Scope:**
  - **General Base-$b$ Automaton Framework:** Formalize the finite-state carry automaton for multiplication by an integer $M$ in arbitrary base $b \ge 2$, with state space bounded by the maximum carry $u_{\max} = \lfloor \frac{(b-1) \sum t_i}{b-1} \rfloor = \sum t_i$, where $t$ is the base-$b$ digit expansion of $M$.
  - **Ternary Arithmetic Instantiation ($b = 3$):** Instantiate the general framework on base-$3$ Cantor multiplier sets $C(1, M) = \Sigma \cap M^{-1}\Sigma$, proving the formal Representation Lemma connecting automaton path existence to ternary Cantor expansions.
  - **Transfer Matrix Counting Theorem:** For a non-negative integer transition matrix $A$ on the zero-reachable component with spectral radius $\rho(A) = \lambda_0$, formalize the path-counting bound $N_0(L) \le C L^{r-1} \lambda_0^L$ (where $r$ is the maximum Jordan block dimension for eigenvalues of modulus $\lambda_0$), establishing the analytical Hausdorff dimension bound $\dimH C(1, M) \le \log_b \lambda_0$.
* **Measurable Deliverables:**
  - Clean Lean 4 module (Apache-2.0) containing the carry automaton type, path-counting theorems, and verified examples.
  - Interactive web visualization portal displaying state graphs and transition matrices for discrete carry systems.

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
* **Researcher Stipend ($39,000):** Calculated at $6,500/month, reflecting standard compensation for an independent mathematical researcher and formal methods developer. This rate allows the applicant to work 100% full-time on EMVE without dividing attention across external freelance or consulting contracts.
* **Compute & Benchmarking ($3,000):** Covers cloud GPU/CPU instances (e.g., RunPod / Lambda Labs / AWS) required to host and run open-weights models across 100+ benchmark instances at multiple temperature samplings (pass@1, pass@10), alongside commercial API credits and dedicated GitHub Actions runners for continuous Lean 4 compilation.
* **Documentation, Portal & Dissemination ($3,000):** Covers web hosting for the interactive benchmark leaderboard and carry-graph visualization portal, domain registration, artifact preservation storage on Zenodo/IPFS, and preparation of open-access publication collateral.

---

## 6. Project Timeline & Summary Matrix

| Period | Primary Work Package | Core Deliverable |
| :--- | :--- | :--- |
| **Month 1** | Generalized LTE 2-adic valuation | Lean proof of $v_2(a^{2^k}-1)$ for all odd $a \ne \pm 1$; submit PR 1 |
| **Month 2** | Subgroup complements mod $2^n$ | Lean proof of $\langle a \rangle \times \langle -1 \rangle \cong (\mathbb{Z}/2^n\mathbb{Z})^\times$; submit PR 2 |
| **Month 3** | Benchmark dataset creation | 100+ formal challenges across 3 difficulty levels created & validated |
| **Month 4** | Multi-model evaluation & harness | Open evaluation harness released (Apache-2.0); benchmark report |
| **Month 5** | Formal carry automaton | Lean formalization of base-$b$ carry automaton and path representation |
| **Month 6** | Transfer matrix bounds & release | Formal path counting theorems; final whitepaper & public portal |

---

## 7. Why Fund EMVE?

1. **Strategic Relevance:** Bridging formal proof assistants with external mathematical computation and automated AI evaluation is one of the highest-impact areas in modern AI and formal mathematics.
2. **De-risked Execution:** The applicant has already proved the ability to deliver working, kernel-checked code, published preprints, and reproducible artifacts independently.
3. **High Return on Investment:** A modest $45,000 grant yields two submitted Mathlib formalizations, a public 100-challenge AI reasoning benchmark, and a foundational discrete automata library.

---

*Submitted by Ezzeldin Ashraf Mohamed Shafey Wahba — November 2026*
