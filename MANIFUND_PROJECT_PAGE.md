# Manifund Project Application: EMVE

**Project Title:** EMVE: Frontier AI Mathematical Reasoning Evaluation via Formal Verification  
**Applicant:** Ezzeldin Ashraf Mohamed Shafey Wahba (`@ezzasdf`)  
**Funding Ask:** $45,000 (6 months)  
**Category:** Formal Mathematics / AI Evaluation Infrastructure (Measuring Reasoning vs. Memorization)  
**Repository:** [github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Upstream DeepMind Contribution:** [google-deepmind/formal-conjectures PR #8370](https://github.com/google-deepmind/formal-conjectures/pull/8370)  

---

## 1. Project Pitch (The Five Plain-Language Paragraphs)

### Paragraph 1: The Problem — Math Benchmarks Suffer from Contamination and Superficial Heuristics
Today's frontier AI models score above 90% on standard math benchmarks like GSM8K and MATH. However, researchers increasingly recognize that much of this performance reflects training data contamination and surface pattern matching rather than robust mathematical reasoning. When models encounter non-trivial problems outside their training distribution, their reasoning chains frequently collapse into subtle, plausible-sounding hallucinations. To reliably measure whether AI systems can generalize mathematically, evaluations need to test held-out formalization tasks where ground truth is verified deterministically by an interactive proof assistant, rather than by human impression or fallible LLM judges.

### Paragraph 2: The Solution — Formal Proofs with Ground-Truth Compiler Verification
We are building the Erdős Multi-Model Verification Engine (EMVE): an open-source benchmark and evaluation harness that evaluates formal mathematical reasoning on carefully selected frontier problems and held-out formalization tasks. Centered on problems in discrete dynamical systems and number theory—specifically Erdős Conjecture 406 regarding powers of 2 in base 3—EMVE pairs structured mathematical subtasks with deterministic validation. Lean's trusted kernel provides deterministic verification of submitted proofs, while benchmark design and contamination controls help distinguish generalization from memorized solutions.

### Paragraph 3: Traction — Verified Foundations, Pilot Control Baselines, and Upstream Formalization
This project builds on working, publicly verifiable foundations. In Lean 4, we have formalized the core arithmetic carry automata and cylinder cover bounds with zero unproven gaps (`sorry`) and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). These serve as the verified foundational components for the full Hausdorff-dimension proof, whose carry-transfer bridge is the explicit objective of Work Package 3. We authored the formal specification of the strong Erdős 406 conjecture submitted to Google DeepMind’s official repository ([PR #8370](https://github.com/google-deepmind/formal-conjectures/pull/8370)). To validate our evaluation pipeline, we completed a [harness baseline validation](benchmarks/BASELINE_EVALUATION_REPORT.md) on November 29, 2026, across 100 formal challenges (70 train / 30 strictly held-out) over 900 automated test trials using three control baselines (Random Search, a Deterministic Two-Stage Pipeline, and an Oracle Reference Ceiling). The pilot also identified a useful difficulty boundary: standard tactic automation handles many computational and linear-arithmetic challenges, but struggles with selected structural-induction tasks requiring new lemma construction. WP2 will expand and harden these tasks before evaluating frontier models.

### Paragraph 4: The 6-Month Plan & What Funding Covers
We are asking for $45,000 to support six months of focused full-time development across three concrete, modular milestones:
- **Months 1–2 ($10,000): Upstream Mathematical Foundations.** Package and upstream core modular arithmetic decompositions to Lean’s Mathlib and migrate the engine to modern toolchains.
- **Months 3–4 ($15,000): AI Reasoning Evaluation Harness.** Harden the automated benchmark harness, run structured multi-turn reasoning evaluations across current frontier reasoning models at evaluation time, and publish a reproducible public benchmark report.
- **Months 5–6 ($20,000): Formal Verification Bridge.** Formalize the carry-transfer recurrence bounds and cylinder dimension bounds, completing the end-to-end verified verification pipeline.

### Paragraph 5: The Outcome — Independent, High-Signal AI Evaluation
As frontier models are deployed into high-stakes code generation, science, and planning, independent evaluation infrastructure is essential. The AI community cannot rely solely on internal corporate evaluations or leak-prone text benchmarks. By funding EMVE, Manifund donors support a transparent, compiler-verified evaluation harness that provides high-signal metrics on whether tomorrow's AI systems are genuinely learning to reason across mathematical abstractions.

---

## 2. Key Form Fields for Manifund Submission

| Form Field | Value / Response |
| :--- | :--- |
| **Project Title** | EMVE: Frontier AI Mathematical Reasoning Evaluation via Formal Verification |
| **Subtitle / One-liner** | A compiler-verified Lean 4 benchmark and evaluation harness distinguishing mathematical generalization from training memorization in frontier LLMs. |
| **Funding Target** | $45,000 |
| **Minimum Viable Funding** | $25,000 (Funds WP1 and WP2: Upstream infrastructure + AI Evaluation Harness & Report) |
| **Timeline** | 6 Months (3 two-month work packages) |
| **Applicant** | Ezzeldin Ashraf Mohamed Shafey Wahba |
| **GitHub** | [@ezzasdf](https://github.com/ezzasdf) |
| **Canonical Repository** | [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine) |
| **Email** | `ezzeldinashraf.web@gmail.com` |
| **License** | Open Source (Apache-2.0 for code/formalization, CC-BY-4.0 for docs/reports) |
| **Detailed Technical Appendix** | [GRANT_PROPOSAL.md](GRANT_PROPOSAL.md) and [GRANT_DOSSIER.md](GRANT_DOSSIER.md) in the GitHub repository |

---

## 3. Milestones & Deliverables

1. **Milestone 1 (Month 2 — $10k): Upstream Infrastructure & Packaging**
   - Package explicit group decomposition for $(\mathbb{Z}/2^n\mathbb{Z})^\times$ ($n \ge 2$) for Mathlib review.
   - Complete toolchain upgrade to current Mathlib-compatible Lean release.
   - *Public proof:* Upstream PR and passing CI builds.

2. **Milestone 2 (Month 4 — $15k): Multi-Model Reasoning Evaluation Suite**
   - Release automated evaluation harness querying frontier models on Lean 4 formalization subtasks.
   - Publish open benchmark dataset and comprehensive evaluation report distinguishing syntactic fluency from semantic reasoning.
   - *Public proof:* Open repository, reproducible harness script, and public baseline evaluation report ([benchmarks/BASELINE_EVALUATION_REPORT.md](benchmarks/BASELINE_EVALUATION_REPORT.md)).

3. **Milestone 3 (Month 6 — $20k): End-to-End Formal Verification Bridge**
   - Complete Lean 4 formalization of the carry-transfer bound and Hausdorff cylinder cover estimate.
   - Maintain 0 `sorry`, 0 custom axioms.
   - *Public proof:* Lean source files compiling with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 4. Why Fund This Work? (FAQ for Regrantors)

**Q: Why evaluate math reasoning using Lean 4 rather than standard informal math questions?**  
*A:* Standard informal math questions can be leaked into pretraining corpora, and grading open-ended math text requires human judges or LLM evaluators that can be easily fooled by confident-sounding nonsense. Lean 4 acts as a deterministic referee: an argument either typesets and proves the theorem according to mathematical logic, or it fails.

**Q: Why Erdős 406 specifically?**  
*A:* Erdős 406 asks whether powers of 2 in base 3 can avoid the digit 2. It sits at the intersection of discrete dynamical systems and number theory. It cannot be resolved by brute force lookup, yet its sub-problems (carry propagation, automaton transitions, cylinder bounds) break down into modular, gradable formalization tasks that expose exactly where LLM reasoning breaks down.

**Q: How will the community access the results?**  
*A:* The evaluation harness, benchmark challenges, and verification scripts are 100% open-source under Apache-2.0 on GitHub at [github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine). Model evaluation traces will be published openly as evaluations run. AI labs, independent researchers, and evaluators can clone the repo and reproduce or extend the benchmark against any model with a single command.
