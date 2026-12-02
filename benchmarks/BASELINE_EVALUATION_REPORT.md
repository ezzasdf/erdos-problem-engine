# EMVE Hardened Benchmark Suite (v2.0.0): Control Baseline Validation Report (WP2)

**Work Package Target:** Work Package 2 (AI Mathematical Reasoning Benchmark Infrastructure)  
**Date:** December 2, 2026  
**Distinct Challenge Instances:** 100 formal problems (70 Development / 30 Held-Out)  
**Total Evaluation Runs:** 900 runs (3 control pipelines × 100 distinct challenges × 3 repeated runs)  
**Verification Engine:** Lean 4.36.0 kernel reflexivity & axiom auditing (`[propext, Quot.sound]`, zero `sorry`, zero custom axioms)  

---

## 1. Executive Summary & Methodological Scope

This report validates the hardened **EMVE v2.0.0** benchmark suite across **100 distinct formal challenge instances**, executed across **900 evaluation runs** (`3 control pipelines × 100 challenges × 3 repetitions`) on Lean `v4.36.0`.

> **Methodological Clarifications:**
> 1. **100 Distinct Challenges, 900 Evaluation Runs:** The 900 runs represent 3 repeated executions per control across 100 unique problems for harness reproducibility—not 900 independent mathematical problems or independent statistical samples.
> 2. **Held-Out Split vs. Blind Evaluation:** The 30 held-out instances were excluded from baseline development and evaluated separately, but because their JSON files are committed to this public repository, they are **not** a secret/blind test set. For genuinely blind frontier-model evaluations, a separate private test split will remain unpublished until evaluation completes.
> 3. **Why Pass@1 Equals Pass@3 Here:** Both the Deterministic Two-Stage Pipeline and the Oracle Reference Ceiling are deterministic, so each of the 3 repeated runs produces the same output (giving `Pass@1 = Pass@3`). `Pass@3` becomes informative once stochastic frontier reasoning models are evaluated with independent sampling (`temperature > 0`).
> 4. **Role of the Oracle Reference Ceiling:** The 100.0% Oracle score confirms only that the known reference proofs pass Lean `v4.36.0` kernel verification. It is **not** an AI model score, and the 60-percentage-point gap below it measures the distance between the deterministic controls and the reference solutions—not an expectation of what any AI model will achieve.
> 5. **No Frontier AI Models Tested Yet:** Frontier evaluations (the strongest open-weights automated theorem prover alongside two current frontier reasoning APIs at evaluation time) will be executed via [`benchmarks/run_model_eval.py`](run_model_eval.py) under the WP2 API compute budget.

### Hardened Stratification (v2.0.0)
* **Tier 1 — Witness Verification (20 challenges: 14 development / 6 held-out):** Direct kernel reflexivity (`by rfl`) for syntax and typing grounding.
* **Tier 2 — Hardened Invariant Discovery (40 challenges: 28 development / 12 held-out):**
  * 20 single-matrix Collatz–Wielandt carry invariants ($\dim \ge 4$).
  * 20 **coupled joint-Lyapunov invariants** $(A_1, A_2)$ where single-matrix Perron–Frobenius relaxation on $A_1$ provably fails on $A_2$, requiring joint discrete search.
* **Tier 3 — Universally Quantified Structural Induction & Modular Dynamics (40 challenges: 28 development / 12 held-out):**
  * 8 distinct mathematical families × 5 parametric instances (`evalBase` concatenation, `evalBase < b^L`, linear scaling, universal dot-product bounds, universal 2-adic lifting $a^{2^{n-2}} \equiv 1 \pmod{2^n}$ for all $n \ge 3$, general base-$b$ carry telescoping, inductive carry-orbit invariance, and base-$b$ repunit closed form).

### Empirical Performance Matrix (Control Baselines on v2.0.0)

| Control Pipeline | Overall Pass@1 | Overall Pass@3 | Tier 1 (n=20) | Tier 2 Witness Discovery (n=40) | Tier 2 Full Lean Pass@1 (n=40) | Tier 3 Lean Pass@1 (n=40) | Tier 3 Lean Pass@3 (n=40) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Random Search Control** | **20.0%** | **20.0%** | 100.0% | **0.0%** | **0.0%** | **0.0%** | **0.0%** |
| **Deterministic Two-Stage Control** | **40.0%** | **40.0%** | 100.0% | **50.0%** | **50.0%** | **0.0%** | **0.0%** |
| **Oracle Reference Ceiling** *(solvability check, not a model)* | **100.0%** | **100.0%** | 100.0% | **100.0%** | **100.0%** | **100.0%** | **100.0%** |

*Hardening Outcome:* Compared to preliminary v1.0.0 (92.0% deterministic Pass@1, 68.0% Tier 3), the hardened v2.0.0 suite reduces the deterministic control to **40.0% overall** and **0.0% on all 40 Tier 3 challenges**, removing deterministic tactic saturation while confirming that all 100 reference solutions pass kernel verification.

---

## 2. Split Breakdown: Development vs. Held-Out

The 30 held-out instances were excluded from baseline development and evaluated separately with identical tier stratification:

| Control Pipeline | Dev Pass@1 (n=70) | Dev Pass@3 (n=70) | Held-Out Pass@1 (n=30) | Held-Out Pass@3 (n=30) |
| :--- | :---: | :---: | :---: | :---: |
| **Random Search Control** | 20.0% | 20.0% | 20.0% | 20.0% |
| **Deterministic Two-Stage Control** | 40.0% | 40.0% | 40.0% | 40.0% |
| **Oracle Reference Ceiling** | 100.0% | 100.0% | 100.0% | 100.0% |

---

## 3. Anti-Cheating & Reproducibility Guarantees

* **Trusted Statement Mounting:** `eval_harness.py` mounts candidate proof bodies directly into the ground-truth theorem signature and rejects mismatched names, `sorry`/`sorryAx`, custom axioms, `axiom`/`unsafe`/`partial`/`implemented_by`, and any prefix attempting to shadow preamble definitions.
* **Multi-Model Evaluation Runner:** `benchmarks/run_model_eval.py` supports OpenAI-compatible open-weights theorem provers and frontier reasoning APIs, recording exact model snapshots, prompt SHA-256 hashes, decoding parameters, token usage, and full raw proof traces.

---

## 4. Reproducibility Instructions

```bash
# 1. Generate the 100 hardened v2.0.0 challenges and manifest
python3 benchmarks/generate_challenges.py

# 2. Run harness unit tests (anti-cheating, axiom auditing, isolation)
python3 benchmarks/test_eval_harness.py

# 3. Execute the full 900-run control baseline evaluation (3 controls x 100 challenges x 3 runs)
python3 benchmarks/run_baseline_experiments.py

# 4. Dry-run the multi-model evaluation & trace archiver on development split
python3 benchmarks/run_model_eval.py --provider dry-run --split train --limit 3 --trials 1
```
