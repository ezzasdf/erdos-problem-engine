# EMVE Hardened Benchmark Suite (v2.0.0): Control Baseline Validation Report (WP2)

**Work Package Target:** Work Package 2 (AI Mathematical Reasoning Benchmark Infrastructure)  
**Date:** December 2, 2026  
**Total Challenges:** 100 formal problems (70 Train / 30 Strictly Held-Out)  
**Verification Engine:** Lean 4.36.0 kernel reflexivity & axiom auditing (`[propext, Quot.sound]`, zero `sorry`, zero custom axioms)  

---

## 1. Executive Summary & Elimination of Tactic Saturation

This report validates the hardened **EMVE v2.0.0** benchmark suite across **900 kernel-verified trials** (3 control baselines × 100 challenges × 3 repeated trials) on Lean `v4.36.0`.

> **Crucial Methodological Context:** This run validates the hardened benchmark infrastructure and control baselines. **No frontier AI reasoning models were tested in this run.** Frontier model evaluations (the strongest open-weights automated theorem prover alongside two current frontier reasoning APIs at evaluation time) will be executed via [`benchmarks/run_model_eval.py`](run_model_eval.py) under the WP2 API compute budget.

### Hardened Stratification (v2.0.0)
* **Tier 1 — Witness Verification (20 challenges: 14 train / 6 held-out):** Direct kernel reflexivity (`by rfl`) for syntax and typing grounding.
* **Tier 2 — Hardened Invariant Discovery (40 challenges: 28 train / 12 held-out):**
  * 20 single-matrix Collatz–Wielandt carry invariants ($\dim \ge 4$).
  * 20 **coupled joint-Lyapunov invariants** $(A_1, A_2)$ where single-matrix Perron–Frobenius relaxation on $A_1$ provably fails on $A_2$, requiring joint discrete search.
* **Tier 3 — Universally Quantified Structural Induction & Modular Dynamics (40 challenges: 28 train / 12 held-out):**
  * 8 distinct mathematical families × 5 parametric instances (`evalBase` concatenation, `evalBase < b^L`, linear scaling, universal dot-product bounds, universal 2-adic lifting $a^{2^{n-2}} \equiv 1 \pmod{2^n}$ for all $n \ge 3$, general base-$b$ carry telescoping, inductive carry-orbit invariance, and base-$b$ repunit closed form).

### Empirical Performance Matrix (v2.0.0 vs. v1.0.0)

| Control Architecture | Overall Pass@1 | Overall Pass@3 | Tier 1 (n=20) | Tier 2 Witness Discovery (n=40) | Tier 2 Full Lean Pass@1 (n=40) | Tier 3 Lean Pass@1 (n=40) | Tier 3 Lean Pass@3 (n=40) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Random Search Baseline** | **20.0%** | **20.0%** | 100.0% | **0.0%** | **0.0%** | **0.0%** | **0.0%** |
| **Deterministic Two-Stage Pipeline** | **40.0%** | **40.0%** | 100.0% | **50.0%** | **50.0%** | **0.0%** | **0.0%** |
| **Oracle Reference Ceiling** | **100.0%** | **100.0%** | 100.0% | **100.0%** | **100.0%** | **100.0%** | **100.0%** |

*Key Hardening Result:* Compared to preliminary v1.0.0 (92.0% deterministic Pass@1, 68.0% Tier 3), the hardened v2.0.0 suite reduces the deterministic baseline to **40.0% overall** and **0.0% on all 40 Tier 3 challenges** (both Pass@1 and Pass@3), creating **60 percentage points of clean separation headroom** below the 100.0% kernel-verified Oracle ceiling.

---

## 2. Split Breakdown: Train vs. Strictly Held-Out

The 30 held-out instances are strictly quarantined with identical difficulty stratification:

| Control Architecture | Train Pass@1 (n=70) | Train Pass@3 (n=70) | Held-Out Pass@1 (n=30) | Held-Out Pass@3 (n=30) |
| :--- | :---: | :---: | :---: | :---: |
| **Random Search Baseline** | 20.0% | 20.0% | 20.0% | 20.0% |
| **Deterministic Two-Stage Pipeline** | 40.0% | 40.0% | 40.0% | 40.0% |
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

# 3. Execute the full 900-trial control baseline evaluation
python3 benchmarks/run_baseline_experiments.py

# 4. Dry-run the multi-model evaluation & trace archiver on train split
python3 benchmarks/run_model_eval.py --provider dry-run --split train --limit 3 --trials 1
```
