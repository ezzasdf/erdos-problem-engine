# Manifund Project Application: EMVE

**Project Title:** EMVE: Un-memorizable Frontier AI Reasoning Evaluation via Formal Mathematics  
**Applicant:** Ezzeldin Ashraf Mohamed Shafey Wahba (`@ezzasdf`)  
**Funding Ask:** $45,000 (6 months)  
**Category:** Formal Mathematics / AI Evaluation Infrastructure (Measuring Reasoning vs. Memorization)  
**Repository:** [github.com/ezzasdf/erdos-ternary-expansion](https://github.com/ezzasdf/erdos-ternary-expansion)  
**Upstream DeepMind Contribution:** [google-deepmind/formal-conjectures PR #8370](https://github.com/google-deepmind/formal-conjectures/pull/8370)  

---

## 1. Project Pitch (The Five Plain-Language Paragraphs)

### Paragraph 1: The Problem — AI Benchmarks Are Saturated by Memorization
Today's frontier AI models score above 90% on standard math benchmarks like GSM8K and MATH. However, researchers increasingly recognize that much of this performance reflects training data contamination and rote pattern memorization rather than genuine logical reasoning. When models encounter problems outside their training distribution, their reasoning chains frequently collapse into plausible-sounding hallucinations. To reliably measure whether AI systems can actually reason, we need evaluation benchmarks built on open mathematical frontiers where answers cannot be memorized and ground truth is verified by code, not human impression or LLM judges.

### Paragraph 2: The Solution — Formal Proofs as Leak-Proof Reasoning Tests
We are building the Erdős Multi-Model Verification Engine (EMVE): an open-source benchmark and evaluation harness that tests frontier AI models against formal mathematical problems formulated in the Lean 4 proof assistant. By centering evaluations on open problems in discrete dynamical systems and number theory—specifically Erdős Conjecture 406 regarding powers of 2 in base 3—we create a testbed where memorization is impossible. A model's proposed proof steps are verified deterministically by the Lean 4 compiler: if an argument contains a logical gap or hallucinated lemma, the compiler rejects it instantly.

### Paragraph 3: Traction — Working Code, Zero Sorry, and Upstream DeepMind Formalization
This project is already well past the concept stage. We have formalized the foundational arithmetic carry automata and cylinder cover theorems in Lean 4 with zero unproven gaps (`sorry`) and only standard axioms. We authored the formal specification of the strong Erdős 406 conjecture accepted for review in Google DeepMind’s official repository ([PR #8370](https://github.com/google-deepmind/formal-conjectures/pull/8370)). Furthermore, we have run initial control evaluations across five frontier models (including Claude 3.5 Sonnet, GPT-4o, and DeepSeek), demonstrating how current models systematically fail on non-memorized arithmetic transitions despite fluent prose.

### Paragraph 4: The 6-Month Plan & What Funding Covers
We are asking for $45,000 to support six months of focused full-time development across three concrete, modular milestones:
- **Months 1–2 ($10,000): Upstream Mathematical Foundations.** Package and upstream core modular arithmetic decompositions to Lean’s Mathlib and migrate the engine to modern toolchains.
- **Months 3–4 ($15,000): AI Reasoning Evaluation Harness.** Harden the automated benchmark harness, run structured multi-turn reasoning evaluations across top frontier models, and publish a reproducible public benchmark report.
- **Months 5–6 ($20,000): Formal Verification Bridge.** Formalize the carry-transfer recurrence bounds and cylinder dimension bounds, completing the end-to-end verified verification pipeline.

### Paragraph 5: The Outcome — Independent, High-Signal AI Evaluation
As frontier models are deployed into high-stakes code generation, science, and planning, independent evaluation infrastructure is essential. The AI community cannot rely solely on internal corporate evaluations or leak-prone benchmarks. By funding EMVE, Manifund donors support a transparent, compiler-verified standard that accurately measures whether tomorrow's AI systems are truly learning to reason or simply reciting their training data.

---

## 2. Key Form Fields for Manifund Submission

| Form Field | Value / Response |
| :--- | :--- |
| **Project Title** | EMVE: Un-memorizable Frontier AI Reasoning Evaluation via Formal Mathematics |
| **Subtitle / One-liner** | A compiler-verified Lean 4 benchmark and evaluation harness measuring true reasoning vs. memorization in frontier LLMs. |
| **Funding Target** | $45,000 |
| **Minimum Viable Funding** | $25,000 (Funds WP1 and WP2: Upstream infrastructure + AI Evaluation Harness & Report) |
| **Timeline** | 6 Months (3 two-month work packages) |
| **Applicant** | Ezzeldin Ashraf Mohamed Shafey Wahba |
| **GitHub** | [@ezzasdf](https://github.com/ezzasdf) |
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
   - Release automated evaluation harness querying frontier models (Claude, OpenAI, DeepSeek, Google) on Lean 4 formalization subtasks.
   - Publish open benchmark dataset and comprehensive evaluation report distinguishing syntactic fluency from semantic reasoning.
   - *Public proof:* Open repository, reproducible harness script, and public baseline evaluation report.

3. **Milestone 3 (Month 6 — $20k): End-to-End Formal Verification Bridge**
   - Complete Lean 4 formalization of the carry-transfer bound and Hausdorff cylinder cover estimate.
   - Maintain 0 `sorry`, 0 custom axioms.
   - *Public proof:* Lean source files compiling with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 4. Why Fund This Work? (FAQ for Regrantors)

**Q: Why evaluate math reasoning using Lean 4 rather than standard math questions?**  
*A:* Standard math questions can be leaked into pretraining corpora, and grading open-ended math text requires human judges or LLM evaluators that can be easily fooled by confident-sounding nonsense. Lean 4 acts as an infallible, deterministic referee: an argument either typesets and proves the theorem according to mathematical logic, or it fails.

**Q: Why Erdős 406 specifically?**  
*A:* Erdős 406 asks whether powers of 2 in base 3 can avoid the digit 2. It sits at the intersection of discrete dynamical systems and number theory. It cannot be resolved by brute force lookup, yet its sub-problems (carry propagation, automaton transitions, cylinder bounds) break down into modular, gradable formalization tasks that expose exactly where LLM reasoning breaks down.

**Q: How will the community access the results?**  
*A:* All code, benchmark questions, evaluation scripts, and model traces are 100% open-source under Apache-2.0 on GitHub. AI labs, independent researchers, and evaluators can clone the repo and run the benchmark against any new model with a single command.
