# Work Package 3: Certificate-Driven Hausdorff Dimension Upper Bounds via Fractional Carry Automata

**Modules:**
- `ErdosTernary/ErdosTernary/WP3_Automata/UnconditionalHausdorffBound.lean` (universal `h_traj`, counting bridge, general `dimH` certificate theorem, rational bounds for $M = 4, 7$)
- `ErdosTernary/ErdosTernary/WP3_Automata/ExactGoldenMeanDimension.lean` (exact `dimH(C(1,4)) = log_3 φ`, sharp `dimH(C(1,7)) ≤ log_3 φ`, width-3 instantiation `dimH(C(1,19)) ≤ log_3(25/17)`)
- `ErdosTernary/ErdosTernary/WP3_Automata/ExactSevenDimension.lean` (matching lower bound and exact `dimH(C(1,7)) = log_3 φ` via the run-length-≥-2 Golden Mean subshift)

**Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)  
**Axiom Footprint:** `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms)

---

## 1. Main Theorems

For a positive integer multiplier $M = \sum_{k=0}^{W-1} m_k 3^k$ with base-3 digit list `M.digits` of width $W \ge 2$ (`m_k ∈ {0, 1, 2}`, `m_{W-1} ≠ 0`), let $C(1, M) = \text{CantorMultiplierSet } M \subseteq [0, 1]$ be the set of real points $x \in [0, 1]$ such that both $x$ and $M x$ lie in the standard middle-thirds Cantor set $\mathcal{C} = \{\sum_{j=0}^{\infty} (2 z_j) 3^{-(j+1)} : z_j \in \{0, 1\}\}$.

### General Certificate-to-Dimension Theorem (`unconditional_dimH_le_of_frac_int_cert`)

Given **only** an integer Collatz–Wielandt certificate $(v, c, d)$ with $0 < c < d$, $v(s) \ge 1$, and
$$c \sum_{s' \in V} A_M^{\text{frac}}(s, s') \, v(s') \le d \, v(s) \qquad \forall s \in V,$$
where $V = \text{allBoundedStates}(\text{carryBound } M, W)$ and $A_M^{\text{frac}}$ is the fractional transfer matrix (`fractionalTransferMatrix M.digits`), the Mathlib Hausdorff dimension (`MeasureTheory.dimH`) satisfies:
$$\operatorname{dimH}\!\big(C(1, M)\big) \le \operatorname{ENNReal.ofReal}\!\left(\frac{\log(d/c)}{\log 3}\right).$$

No external trajectory-existence hypothesis (`h_traj`) or covering-count assumption is required.

### Concrete Zero-Hypothesis Instantiations

| Theorem | Multiplier $M$ | Digits (Width) | Bounded States | Certificate / Method | Proved Mathlib `dimH` Result |
| :--- | :--- | :--- | :---: | :--- | :--- |
| `multiplierFour_dimH_le` | $M = 4$ | `[1, 1]` (2) | 4 | $c=3, d=5, v=[55, 34, 1, 2]$ | $\operatorname{dimH}(C(1, 4)) \le \log_3(5/3) \approx 0.4650$ |
| `multiplierSeven_dimH_le` | $M = 7$ | `[1, 2]` (2) | 4 | $c=3, d=5, v=[3, 2, 2, 3]$ | $\operatorname{dimH}(C(1, 7)) \le \log_3(5/3) \approx 0.4650$ |
| `multiplierNineteen_dimH_le` | $M = 19$ | `[1, 0, 2]` (3) | 8 | $c=17, d=25, v=[68,100,47,32,32,47,100,68]$ | $\operatorname{dimH}(C(1, 19)) \le \log_3(25/17) \approx 0.3510$ |
| `multiplierSeven_dimH_le_goldenRatio` | $M = 7$ | `[1, 2]` (2) | 4 | Exact real PF eigenvector $v=[\phi, 1, 1, \phi]$ | $\operatorname{dimH}(C(1, 7)) \le \log_3 \phi \approx 0.4380$ |
| **`multiplierFour_dimH_eq_goldenRatio`** | **$M = 4$** | **`[1, 1]` (2)** | **4** | **Upper: $v_\varepsilon = [\phi, 1, \varepsilon, 1]$; Lower: Parry weights on compact $G \subseteq C(1,4)$** | **$\operatorname{dimH}(C(1, 4)) = \log_3 \phi \approx 0.4380$ (EXACT)** |
| **`multiplierSeven_dimH_eq_goldenRatio`** | **$M = 7$** | **`[1, 2]` (2)** | **4** | **Upper: $v = [\phi, 1, 1, \phi]$; Lower: Parry weights on compact $G_7 \subseteq C(1,7)$** | **$\operatorname{dimH}(C(1, 7)) = \log_3 \phi \approx 0.4380$ (EXACT)** |

---

## 2. Three Important Scope Distinctions

1. **Exact dimension for $M = 4$ and $M = 7$; upper bound for $M = 19$.** `multiplierFour_dimH_eq_goldenRatio` and `multiplierSeven_dimH_eq_goldenRatio` both prove **exact equality** $\operatorname{dimH}(C(1, M)) = \operatorname{ENNReal.ofReal}(\log_3 \phi)$ by combining the sharp upper bounds with matching Parry-weight / middle-thirds separation lower bounds. For $M = 19$ ($\le \log_3(25/17)$), the theorem is an **upper bound only**; a matching lower bound remains separate work.
2. **General theorem vs. concrete examples.** `unconditional_dimH_le_of_frac_int_cert` applies to every multiplier $M$ with $2 \le M.\text{width}$, while the concrete zero-hypothesis corollaries instantiate $M = 4$, $M = 7$, and $M = 19$. Other multipliers require supplying and verifying their own finite integer certificates $(v, c, d)$.
3. **Kernel verification vs. CI verification.** Local kernel builds (`5469/5469` jobs) and `#print axioms` checks were run on `kali` under `leanprover/lean4:v4.36.0`. Independent GitHub Actions CI verification runs automatically via `.github/workflows/verify.yml` (`paper2-lean-package` and `python-audit`) on every pull request and push to `main`.

---

## 3. Proof Architecture

### 3.1 Fractional Carry Orientation (`ValidFractionalTransition`)

When multiplying a real ternary expansion $x = \sum_{j=0}^{\infty} 2 z_j 3^{-(j+1)}$ by $M = \sum_{k=0}^{W-1} m_k 3^k$ to obtain $y = M x = \sum_{j=0}^{\infty} 2 d_j 3^{-(j+1)}$, carries propagate from right to left (from lower-order fractional places into higher-order places). Letting $u_n = \sum_{k=0}^{W-1} m_k z_{n+k}$ be the lookahead convolution digit at position $n$, the exact recurrence is
$$u_n + c_{n+1} = d_n + 3 c_n, \qquad z_n, d_n \in \{0, 1\},$$
formalized as `ValidFractionalTransition` in `CarryAutomaton.lean`. (This is the time-reversed orientation of the integer-multiplication recurrence `ValidTransition`: $3 c_{n+1} + d_n = u_n + c_n$.)

### 3.2 Universal Trajectory Existence (`cantorMultiplierSet_to_fractionalTrajectory`)

Given any $x \in C(1, M)$:
1. Extract binary coding streams $z, d : \mathbb{N} \to \{0, 1\}$ with `RealCodingCorrespondence z x` and `RealCodingCorrespondence d (M * x)`.
2. Since $M x \in [0, 1]$ and the initial prefix correction satisfies $2 Q_0 \le M x$, we have $Q_0 = 0$.
3. Define the integer carry defect at depth $L$:
   $$\Delta_L = \operatorname{evalDigits3}(d|_L) - \operatorname{evalDigits3}(u|_L) \in \mathbb{Z}.$$
   By definition of `evalDigits3`, $\Delta_0 = 0$ and $\Delta_{L+1} = 3 \Delta_L + d_L - u_L$ (i.e., $u_L + \Delta_{L+1} = d_L + 3 \Delta_L$).
4. Combining the finite-prefix convolution identity (Bridge 1) with the real coding bounds gives a uniform bound $|\Delta_L| \le M + 1$ for all $L$.
5. **Integer Telescoping Invariant (`delta_telescoping_bounds`):** For any $L, k \in \mathbb{N}$,
   $$3^k \Delta_L - \frac{3^k - 1}{2} \cdot A \le \Delta_{L+k} \le 3^k \Delta_L + \frac{3^k - 1}{2},$$
   where $A = \sum_{k=0}^{W-1} m_k = \text{rawSumBound } M$. Choosing $3^k > M + 1$ forces
   $$0 \le \Delta_L \le \lfloor A / 2 \rfloor = \text{carryBound } M \qquad \forall L \in \mathbb{N}.$$
6. Setting $c_n = \Delta_n \in \mathbb{N}$ yields an infinite bounded `FractionalStreamTrajectory` starting at `mkStreamInitialState M.width z` with shifted inputs $z(n + W - 1)$.

### 3.3 Finite-Cover Counting Bridge

To connect pointwise cylinder membership to a globally bounded finite cover at every scale $L$:
1. `fractionalPathsBetween` enumerates all length-$L$ paths of `ValidFractionalTransition` steps in $V$, with exact cardinality equal to `matrixPow V (fractionalTransferMatrix M.digits) L s s'` (`fractionalPathsBetween_length`).
2. `allFractionalStreamWalks` aggregates all length-$L$ walks over all $2^{W-1}$ initial buffers, with exact length `totalFractionalStreamWalkCount` (`allFractionalStreamWalks_length`).
3. `fractionalAdmissiblePrefix_mem_proj_walks` shows that every fractional-stream-admissible length-$L$ binary prefix $w$ is the `projectStreamWalk L` image of at least one walk in `allFractionalStreamWalks`.
4. Defining the duplicate-free finite list `fractionalAdmissiblePrefixList M L` by filtering `allBinaryBuffers L`:
   - **Global Finite Cover (`cantorMultiplierSet_subset_iUnion_admissible`):**
     $$C(1, M) \subseteq \bigcup_{w \in \text{fractionalAdmissiblePrefixList } M\, L} \text{realCylinderInterval } w.$$
   - **Counting Bridge (`fractionalAdmissiblePrefixList_length_le_totalFractionalStreamWalkCount`):**
     By the finite surjection principle (`length_le_of_surjective_projection`),
     $$(\text{fractionalAdmissiblePrefixList } M\, L).\text{length} \le \text{totalFractionalStreamWalkCount}(L).$$

### 3.4 Connection to Mathlib's `MeasureTheory.dimH`

1. Each cylinder interval `realCylinderInterval w = Set.Icc (realCylinderBase w) (realCylinderBase w + 3^(-w.length))` has exact extended diameter `Metric.ediam (realCylinderInterval w) = ENNReal.ofReal (3^(-w.length))` (`ediam_realCylinderInterval`, via `Real.ediam_Icc`).
2. For any $s > \log_3(d/c)$, any mesh threshold $r > 0$, and any $\varepsilon > 0$, choosing $L = \max(L_1, L_2)$ simultaneously guarantees $3^{-L} \le r$ and $C ( (d/c) / 3^s )^L < \varepsilon$.
3. Applying `MeasureTheory.Measure.hausdorffMeasure_apply` to the countable cover indexed by `fractionalAdmissiblePrefixList M L` (padded with $\emptyset$) and invoking the counting bridge yields
   $$\mu_H^s\big(C(1, M)\big) = 0 \qquad \forall s > \log_3(d/c)$$
   (`hausdorffMeasure_cantorMultiplierSet_eq_zero`).
4. Applying Mathlib's `dimH_le` immediately yields `dimH (CantorMultiplierSet M) ≤ ENNReal.ofReal (dim_growth (d / c))`.

---

## 4. Independent Reproduction Instructions

### A. Verify the Integer Certificates (Python stdlib, ~0.1s)

```bash
python3 scripts/verify_wp3_certificates.py
```

### B. Clean Lean `v4.36.0` Build & `#print axioms` Verification

```bash
cd ErdosTernary
lake exe cache get
lake build ErdosTernary.WP3_Automata.UnconditionalHausdorffBound ErdosTernary.WP3_Automata.ExactGoldenMeanDimension ErdosTernary.WP3_Automata.ExactSevenDimension
lake env lean verify_wp3_axioms.lean
```

Expected `#print axioms` output for the flagship theorems:

```text
'WP3.CarryAutomata.multiplierFour_dimH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierSeven_dimH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierSeven_dimH_le_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierFour_dimH_le_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierFour_dimH_ge_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierFour_dimH_eq_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierSeven_dimH_ge_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierSeven_dimH_eq_goldenRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
'WP3.CarryAutomata.multiplierNineteen_dimH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
