# The Erdős Ternary Conjecture & Cantor Multiplier Intersections

[![CI](https://github.com/ezzasdf/erdos-problem-engine/actions/workflows/verify.yml/badge.svg)](https://github.com/ezzasdf/erdos-problem-engine/actions/workflows/verify.yml)
[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--04--000011-brightgreen.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000011&version=1)
[![Paper 1 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24595630.svg)](https://doi.org/10.5281/zenodo.24595630)
[![Paper 2 DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24609634.svg)](https://doi.org/10.5281/zenodo.24609634)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24609575.svg)](https://doi.org/10.5281/zenodo.24609575)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Mathlib 4](https://img.shields.io/badge/Mathlib-v4.36.0-green.svg)](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Docs: CC-BY-4.0](https://img.shields.io/badge/Docs-CC%20BY%204.0-lightgrey.svg)](LICENSE)

**Author:** Ezzeldin Ashraf Mohamed Shafey Wahba  
**Email:** [ezzeldinashraf.web@gmail.com](mailto:ezzeldinashraf.web@gmail.com)  
**Repository:** [https://github.com/ezzasdf/erdos-problem-engine](https://github.com/ezzasdf/erdos-problem-engine)  
**Latest Verified Release:** [`v2.1.0`](https://github.com/ezzasdf/erdos-problem-engine/releases/tag/v2.1.0)  
**Palomar Registry (Dual-Kernel Verified):** [`PALOMAR-2026-12-04-000011` (v1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000011&version=1) *(Lean 4 default + NanoDa kernels; zero blocking problems)*

---

## Upstream Contributions & Community PRs

1. **Google DeepMind `formal-conjectures` PR #8370 (Lead Credential):**  
   [google-deepmind/formal-conjectures#8370](https://github.com/google-deepmind/formal-conjectures/pull/8370) — *feat(ErdosProblems/406): add the strong (exact classification) form*  
   Formalizes Erdős's 1979 conjecture on powers of 2 omitting digit 2 in base 3, distinguishing the weaker finiteness conjecture (`erdos_406`) from the exact classification (`erdos_406.strong`), citing Lagarias §1, Idowu Problems 2.2–2.3, and Saye's verification up to $2 \cdot 3^{45}$. All CI checks passing.

2. **Mathlib Upstream Work (PR #46737):**  
   [leanprover-community/mathlib4#46737](https://github.com/leanprover-community/mathlib4/pull/46737) — *feat(RingTheory/ZMod/UnitsCyclic): explicit direct product decomposition of (ZMod (2^n))ˣ*  
   Ready for review (`isDraft: false`), 100% green CI, constructing the explicit direct product isomorphism $(\mathbb{Z}/2^n\mathbb{Z})^\times \simeq* \operatorname{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \operatorname{Multiplicative}(\mathbb{Z}/2^{n-2}\mathbb{Z})$ for $n \ge 2$ on top of Mathlib's complement foundations (`Mathlib.RingTheory.ZMod.UnitsCyclic`).

---

## Overview

This repository contains interactive Lean 4 formalizations, computational certificates, and AMS-LaTeX research papers investigating:
1. **The Erdős Ternary Digit Conjecture (1979):** Reducing the classical question of powers of 2 omitting digit 2 in base 3 (posed by Paul Erdős in *Mathematics Magazine*, 1979) to a machine-verified Diophantine target via base-4 repunit 3-adic dynamics, rooted tree isomorphisms, and obstruction analysis.
2. **The Extremal Hausdorff Dimension of Cantor Multiplier Intersections:** A classification of Hausdorff dimensions $\dim_H C(1, M) = \dim_H (\Sigma \cap M^{-1} \Sigma)$ for digitwise-safe multipliers, discovering a second infinite family of Golden Mean Shift extremizers attaining $\log_3 \phi \approx 0.438018$, with a formalized Time-Reversal Duality.
3. **Formal Verification Infrastructure for AI Reasoning (EMVE):** A stratified benchmark suite of 100 formal Lean 4 challenge instances designed to test invariant discovery and symbolic proof synthesis in automated mathematical reasoning systems.

---

## Research Papers (`paper/`)

Both papers are fully typeset in AMS-LaTeX (`amsart`) with exact BibTeX bibliographies (`paper/references.bib`):

- **Paper 1: Multiplier Intersections & Extremal Dimension**  
  *The Extremal Hausdorff Dimension of Cantor Multiplier Intersections and the Golden Mean Shift*  
  - Source: [`paper/cantor_multiplier_dimension.tex`](paper/cantor_multiplier_dimension.tex)  
  - PDF: [`paper/cantor_multiplier_dimension.pdf`](paper/cantor_multiplier_dimension.pdf)
- **Paper 2: The Erdős Conjecture Reduction & Obstructions**  
  *The Erdős Ternary Digit Conjecture: Rooted Repunit Trees, 3-Adic Dynamics, Archimedean Decoupling, and the Negative-Power Duality*  
  - Source: [`paper/erdos_ternary_repunit.tex`](paper/erdos_ternary_repunit.tex)  
  - PDF: [`paper/erdos_ternary_repunit.pdf`](paper/erdos_ternary_repunit.pdf)
- **Bibliography:** [`paper/references.bib`](paper/references.bib)

---

## Lean 4 Project Structure

The root Lean 4 package is located in the [`ErdosTernary/`](ErdosTernary/) directory:

```text
erdos-problem-engine/
├── README.md                      # Project documentation and build guide
├── paper/                         # AMS-LaTeX papers, bibliography, and compiled PDFs
├── benchmarks/                    # AI mathematical reasoning evaluation harness & dataset
├── ErdosTernary/                  # Root Lean 4 package directory
│   ├── lakefile.lean              # Lake package configuration
│   ├── lean-toolchain             # Pinned: leanprover/lean4:v4.36.0
│   ├── lake-manifest.json         # Pinned Mathlib tag v4.36.0 (fc4f59e5)
│   └── ErdosTernary/              # Lean source modules
│       ├── RepunitBase4.lean           # 4^s = 3 R_s(4) + 1 & digit shift
│       ├── RepunitLifting.lean         # Modular lifting & exact 2-of-3 branching
│       ├── RepunitTreeIso.lean         # Rooted Tree Isomorphism T_rep ≅ T_pow
│       ├── RepunitArchimedean.lean     # Archimedean–3-Adic Decoupling Theorem
│       ├── RepunitDiophantine.lean     # Equivalence: Erdős ⟺ jointSurvivors = ∅
│       ├── RepunitCarryPacket.lean     # Mod-8 non-recurrence of carry packets
│       ├── NegativePower.lean          # Negative-power theorem & mod-8 Gap Lemma
│       ├── RepunitCarryConnection.lean # Carry automaton ≅ SFT C(1, 4) isomorphism
│       ├── Bridge.lean                 # Trailing filter B_K & leading filter A_L
│       ├── BridgeCompute.lean          # Leading-digit deciders (K=5..9) & low-50 evaluators
│       ├── BridgeMiddle.lean           # Middle digit window [K, 50) certificates (K=10..12)
│       ├── BridgeMiddle16.lean         # Middle window certificates for higher scales
│       ├── BridgeCandidates.lean       # Filtered modular residue candidates
│       ├── BridgeK13.lean..BridgeK17.lean # Finite candidate verification (K=13..17)
│       ├── BridgeK18.lean              # Period u_18 = 258,280,326 certificate aggregator
│       ├── BridgeK18Part1.lean..Part3.lean # 162 chunk certificates for K=18
│       ├── BridgeCantorChunked.lean    # Chunked parallel range-checking framework
│       ├── BridgeCantorChunkedProofs.lean # Range-chunked certificates (K=15..17)
│       ├── BridgeUniform.lean          # First-period bridge verification (5 ≤ K ≤ 18)
│       ├── BridgeOstrowskiInvariant.lean # Re-export of verified iff theorem & asymptotic axiom
│       ├── CantorMultiplier.lean       # Safe multipliers & Golden Mean shift bound
│       ├── TimeReversal.lean           # Matrix similarity P M P = M^T
│       ├── PeriodicOrbit.lean          # Recurrent component primitivity & 2b-periodic orbit
│       ├── Lemma41Finite.lean          # 957 finite-window certificates for C(1, M)
│       ├── WP1_LTE/                    # 2-adic lifting & unit orders mod 2^n
│       └── WP3_Automata/               # Discrete carry automata & Mathlib Hausdorff dimension
│           ├── CarryAutomaton.lean     # Finite/infinite carry trajectories & fractional telescoping
│           ├── CylinderCover.lean      # Big-endian cylinder bases & analytical representation equality
│           ├── SpectralAndRepresentationBridges.lean # Convolution, walk lifting & Collatz–Wielandt bridges
│           ├── UnconditionalHausdorffBound.lean      # Universal trajectory, counting bridge & dimH cert theorem
│           ├── ExactGoldenMeanDimension.lean         # Exact dimH(C(1,4))=log_3 φ, sharp M=7, & M=19
│           └── ExactSevenDimension.lean              # Exact dimH(C(1,7))=log_3 φ (run-length ≥ 2 shift)
│   └── verify_wp3_axioms.lean          # Automated #print axioms check for Hausdorff dimension theorems
├── docs/
│   └── WP3_HAUSDORFF_DIMENSION_THEOREM.md # Mathematical write-up & reproduction guide
└── scripts/
    └── verify_wp3_certificates.py      # Zero-dependency stdlib verifier for M=4, 7, 19 certificates
```

---

## Verified Formalization & Benchmark Results (Lean `v4.36.0`)

### Fractional Carry Automata & Mathlib `MeasureTheory.dimH` Theorems
All theorems below depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms). See [`docs/WP3_HAUSDORFF_DIMENSION_THEOREM.md`](docs/WP3_HAUSDORFF_DIMENSION_THEOREM.md) for the complete mathematical write-up.

| Theorem | Result | Scope |
| :--- | :--- | :--- |
| [`unconditional_dimH_le_of_frac_int_cert`](ErdosTernary/ErdosTernary/WP3_Automata/UnconditionalHausdorffBound.lean) | $\operatorname{dimH}(C(1, M)) \le \operatorname{ENNReal.ofReal}(\log_3(d/c))$ | General ($2 \le M.\text{width}$, any integer fractional CW cert) |
| **[`multiplierFour_dimH_eq_goldenRatio`](ErdosTernary/ErdosTernary/WP3_Automata/ExactGoldenMeanDimension.lean)** | **$\operatorname{dimH}(C(1, 4)) = \operatorname{ENNReal.ofReal}(\log_3 \phi) \approx 0.438018$** | **Exact equality (upper + Parry-weight lower bound)** |
| **[`multiplierSeven_dimH_eq_goldenRatio`](ErdosTernary/ErdosTernary/WP3_Automata/ExactSevenDimension.lean)** | **$\operatorname{dimH}(C(1, 7)) = \operatorname{ENNReal.ofReal}(\log_3 \phi) \approx 0.438018$** | **Exact equality (real PF upper + run-length-$\ge$-2 lower bound)** |
| [`multiplierNineteen_dimH_le`](ErdosTernary/ErdosTernary/WP3_Automata/ExactGoldenMeanDimension.lean) | $\operatorname{dimH}(C(1, 19)) \le \operatorname{ENNReal.ofReal}(\log_3(25/17)) \approx 0.351045$ | Upper bound (width-3, 8-state integer cert) |

### EMVE Formal Verification Benchmark — Pilot Controls (`benchmarks/`)
- **Dataset v2.0.0:** 100 distinct Lean 4 challenges (70 dev / 30 public held-out; 20 Tier 1 / 40 Tier 2 [20 single + 20 joint Lyapunov pairs] / 40 Tier 3 universally quantified induction families).
- **Control Baseline Runs (900 runs = 3 controls × 100 challenges × 3 deterministic repetitions, Lean `v4.36.0`):** Random Search **20.0%**, Deterministic Two-Stage **40.0%** (Tier 3: **0.0%**), Oracle Reference-Proof Solvability Ceiling **100.0%** (not an AI model score). See [`benchmarks/BASELINE_EVALUATION_REPORT.md`](benchmarks/BASELINE_EVALUATION_REPORT.md).

---

## Reproducible Build & Verification Instructions

### 1. Prerequisites
Install `elan` (the official Lean toolchain manager):
```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
source ~/.elan/env
```

### 2. Fetch Mathlib Cache & Build
Navigate to the root Lean package directory:
```bash
cd ErdosTernary

# Download precompiled Mathlib olean cache for v4.36.0 (fc4f59e5)
lake exe cache get

# Compile all modules and verify all proofs
lake build

# Verify Hausdorff dimension #print axioms footprint ([propext, Classical.choice, Quot.sound] only)
lake env lean verify_wp3_axioms.lean
```

### 3. Independent Integer Certificate Audit (Python stdlib, ~0.1s)
```bash
python3 scripts/verify_wp3_certificates.py
```

---

## Trust Model & Axiom Audit

We maintain a strict distinction between foundational mathematical proofs and computational decision procedures:

### 1. Foundational Kernel Theorems (TCB = Lean 4 Kernel)
All core theoretical modules (`RepunitBase4.lean` through `RepunitCarryConnection.lean`, `WP1_LTE/TwoAdicLTE.lean`, and the entire `WP3_Automata/` suite: `CarryAutomaton.lean`, `CylinderCover.lean`, `SpectralAndRepresentationBridges.lean`, `UnconditionalHausdorffBound.lean`, `ExactGoldenMeanDimension.lean`, `ExactSevenDimension.lean`) depend exclusively on standard foundation axioms:
- `propext` (Propositional Extensionality)
- `Classical.choice` (Axiom of Choice)
- `Quot.sound` (Quotient Soundness)

There is **zero reliance** on `sorryAx` / `sorry` or unverified custom axioms in these modules.

### 2. Computational Certificates (TCB Extended to Lean Compiler/VM)
Finite combinatorial certificates (such as the First-Period Bridge certificates in `BridgeCompute.lean`, `BridgeMiddle.lean`, `BridgeK13.lean`–`BridgeK18.lean`, `BridgeCantorChunkedProofs.lean`, and `Lemma41Finite.lean`) use `native_decide` and `Lean.ofReduceBool`, extending the TCB to the Lean compiler to verify exhaustive search over candidate sets with period $u_K \le 258,280,326$ ($5 \le K \le 18$).

---

## Citation

If you use these formalizations, proofs, or results in your research, please cite:

```bibtex
@article{Wahba2026Erdos,
  author       = {Ezzeldin Ashraf Mohamed Shafey Wahba},
  title        = {The {E}rd{\H{o}}s Ternary Digit Conjecture: Rooted Repunit Trees, 3-Adic Dynamics, Archimedean Decoupling, and the Negative-Power Duality},
  journal      = {Preprint},
  year         = {2026},
  howpublished = {\url{https://github.com/ezzasdf/erdos-problem-engine}}
}

@article{Wahba2026Cantor,
  author       = {Ezzeldin Ashraf Mohamed Shafey Wahba},
  title        = {The Extremal Hausdorff Dimension of Cantor Multiplier Intersections and the Golden Mean Shift},
  journal      = {Preprint},
  year         = {2026},
  howpublished = {\url{https://github.com/ezzasdf/erdos-problem-engine}}
}
```

---

## License

- **Source Code & Formalizations:** [Apache License 2.0](LICENSE)
- **Papers & Documentation:** [Creative Commons Attribution 4.0 International (CC-BY-4.0)](LICENSE)
