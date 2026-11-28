# Grant Proposal: Automated Formalization of Discrete Carry Automata & Transfer Matrix Spectra in Lean 4

**Project Title:** EMVE — Verified Carry-Automata Certificate Generation and Mathlib-Integrated Benchmark Engine  
**Applicant:** Ezzeldin Ashraf Mohamed Shafey Wahba  
**Contact:** `ezzeldinashraf.web@gmail.com`  
**GitHub Repository:** [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Permanent Research DOIs:** 
- Engine & Software: [10.5281/zenodo.24609575](https://doi.org/10.5281/zenodo.24609575)
- Dynamical Systems / SFT Paper: [10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631)
- Number Theory / Repunit Paper: [10.5281/zenodo.24609635](https://doi.org/10.5281/zenodo.24609635)
**Funding Request:** **$45,000** (6-Month Full-Time Grant)  
**Target Grant Programs:** Manifund / ACX Grants, Protocol Labs Public Goods, Renaissance Philanthropy, Ethereum Foundation

---

## 1. Executive Summary

Formal verification and neural automated reasoning systems (e.g., AlphaProof, LeanCopilot, frontier reasoning LLMs) face a fundamental architectural challenge: **how to verify complex discrete dynamical systems and arithmetic carry cascades without blowing up the interactive proof assistant's search space or bloating the trusted computing base (TCB).**

Over the past six months, working as an independent researcher, I designed and kernel-verified **EMVE (Erdős Mathematical Verification Engine)**. EMVE couples high-performance Python certificate generation with the Lean 4 interactive theorem prover. Instead of forcing Lean to search massive transfer graphs or execute floating-point eigenvalue solvers, EMVE generates exact, portable JSON certificates (using arbitrary-precision integer Collatz-Wielandt vectors and exact Sturm sign chains in $\mathbb{Q}(\sqrt{5})$) that Lean or an independent 0.001-second auditor can check purely through integer arithmetic.

This grant will support **6 months of dedicated full-time development** to:
1. Generalize EMVE into an open, upstreamed Mathlib formal framework for discrete carry automata and $p$-adic valuation certificates.
2. Publish an open, machine-checkable benchmark dataset of hard formalization problems designed specifically to stress-test frontier AI automated theorem proving systems.
3. Complete the end-to-end formalization of repunit dynamical systems and time-reversal transfer matrix duality in Lean 4.

---

## 2. Demonstrated Proof of Execution (What is Already Built)

Unlike early-stage proposals that pitch speculative architectures, the foundational engine is already built, published, and verified:

* **Published Software with DOI:** EMVE is published on Zenodo ([`10.5281/zenodo.24609575`](https://doi.org/10.5281/zenodo.24609575)), featuring a portable JSON certificate schema (`emve-cert-v1`), a 23-multiplier catalog, and an independent validator requiring no external libraries.
* **Mathlib-Aligned Lean 4 Codebase:** Successfully formalized the order of units and Lifting-The-Exponent (LTE) valuation mod $2^n$, passing all 14 `#lint` checks against the latest Mathlib master (`v4.37.0-rc1`) with **zero warnings, zero custom axioms, and zero `sorry`**.
* **Two Substantive Research Preprints:** Discovered a second infinite family of extremal Cantor multipliers ($M = 3^{2a} - 3^a + 1$) and proved the analytical dimension bridge, published with permanent DOIs ([`10.5281/zenodo.24595631`](https://doi.org/10.5281/zenodo.24595631) and [`10.5281/zenodo.24609635`](https://doi.org/10.5281/zenodo.24609635)).
* **Clean Reproducibility:** Verified via automated GitHub Actions CI and local automated testing under PolyForm Strict 1.0.0 and CC BY 4.0.

---

## 3. Scope of Work & 6-Month Deliverables

### Milestone 1 (Months 1–2): Generalization & Upstream Mathlib Integration
* Generalize the LTE 2-adic valuation theorems to arbitrary odd integers $a \equiv 3, 5 \pmod 8$, proving that $\text{orderOf } a = 2^{n-2}$ in $(\mathbb{Z}/2^n\mathbb{Z})^\times$ uniformly.
* Upstream the complementary subgroup decomposition $(\mathbb{Z}/2^n\mathbb{Z})^\times \cong \langle 3 \rangle \times \langle -1 \rangle$ directly into Mathlib's `Mathlib.RingTheory.ZMod.UnitsCyclic`.
* **Deliverable:** 2 merged/reviewed PRs in `leanprover-community/mathlib4`.

### Milestone 2 (Months 3–4): AI Automated Reasoning Benchmark Suite
* Construct a dataset of 100+ formal challenge instances pairing discrete matrix transition problems with exact integer certificates.
* Benchmark frontier reasoning models (GPT-4o, Claude 3.5 Sonnet, Gemini 1.5 Pro, AlphaProof/DeepSeek-Prover) on discovering integer Collatz-Wielandt witnesses and non-linear carry invariants.
* Release an automated eval harness: Python problem generator + Lean 4 evaluation script.
* **Deliverable:** Open-source benchmark repository on GitHub and an accompanying evaluation whitepaper.

### Milestone 3 (Months 5–6): Full Carry-Automata Dynamics & SFT Formalization
* Formalize the general carry-automaton algorithm for arbitrary base-$b$ multiplier intersections in Lean 4.
* Kernel-verify the time-reversal similarity identity ($P M P = M^T$) for general binary shifts of finite type (SFTs).
* Package the complete library with automated documentation and interactive web visualization of transfer graphs.
* **Deliverable:** End-to-end verified Lean 4 library with automated CI test coverage.

---

## 4. Budget & Use of Funds

Grant funding will provide full-time runway to execute this project without external consulting distractions.

| Category | Description | Amount |
| :--- | :--- | :--- |
| **Full-Time Researcher Stipend** | 6 months at $6,500/month (living expenses, dedicated research time) | **$39,000** |
| **Compute & CI Infrastructure** | Automated benchmarking, Lean 4 Lake continuous builds, cloud testing | **$3,000** |
| **Documentation & Dissemination** | Interactive docs, developer guides, public benchmark dashboard | **$3,000** |
| **Total Funding Request** | | **$45,000** |

*Note: Funding can be disbursed via traditional wire transfer, ACH, or cryptocurrency (USDC/USDT/ETH) depending on the grant program's preference.*

---

## 5. Why Back This Project?

1. **Immediate Execution Track Record:** The applicant has already proved the ability to deliver verified, compiling Lean 4 theorems and working Python engines independently without institutional hand-holding.
2. **High Leverage for the Formal Math Ecosystem:** Decoupling computational certificate generation from kernel proof checking is the recognized path forward for scaling automated theorem proving.
3. **Transparent & Open:** All code, data, certificates, and preprints are public, citable, and permanently archived on Zenodo and GitHub.

---

*Submitted by Ezzeldin Ashraf Mohamed Shafey Wahba — November 2026*
