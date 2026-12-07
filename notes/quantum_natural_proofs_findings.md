# Quantum Natural Proofs (`arXiv:2610.06826`), Archimedean Lipschitz Stabilizer-Magic Trap, Bruhat–Tits 2-Adic (`sde`) Evasion on $\mathrm{O}(3, \mathbb{Z}[1/\sqrt{2}])$, and Diagonal Phase-Oracle Razborov–Rudich Pullback

Companion Lean 4.36.0 formalizations:
- **Constructive Zero-Dependency Core**: `lean/PvPCore/QuantumNaturalProofs.lean` (`2,188` lines, `51` kernel-audited flagship theorems in `lean/PvPCore/AxiomAudit.lean`, `100%` `Classical.choice`-free: `[propext, Quot.sound]` / `[propext]` / `[]`, `0` `sorryAx`).
- **Dual-Layer `CslibFrontier` & `Mathlib` Bridge**: `lean-bridge/PvPBridge/NaturalProofsBridge.lean` (`372` lines, `14` kernel-audited flagship theorems in `lean-bridge/PvPBridge/BridgeAudit.lean`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms).

---

## 1. Unitary and State Natural Promise Properties (`arXiv:2610.06826`)

Classical Razborov–Rudich natural proofs (`Cslib.Circuits.Boolean.NaturalProof`) operate over exact discrete truth tables $T \in \{0, 1\}^{2^n}$. Extending the barrier to $n$-qubit quantum state preparation and unitary synthesis (`arXiv:2610.06826`, Christine Li & Natalie Parham, Oct 2026) confronts two genuine physical obstacles:
1. Continuous amplitudes and matrix entries in $\mathbb{C}^{2^n}$ or $\mathrm{U}(2^n)$ cannot be fed into a finite circuit without **finite-precision truncation** ($\mathrm{al}_T(\psi)$ in §2.1, $\mathrm{mat}_T(U)$ in §7.1), which introduces rounding perturbations of magnitude $\varepsilon \sim 2^{-\tau}$.
2. Quantum states carry an unobservable global phase $|\psi\rangle \sim e^{i\theta}|\psi\rangle$, and approximate compilation ($\varepsilon$-useful circuit families) requires the complexity witness to be **promise-disjoint and $\varepsilon$-ball robust** around the `NO` region.

Working constructively over any `LinearOrderedCommRing R` (with `absLe x B := -B ≤ x ∧ x ≤ B` from `PvPCore/MetaCAPP.lean`), Part 1 of `PvPCore/QuantumNaturalProofs.lean` formalizes the general promise barrier simultaneously for unitaries, pure states, and fixed-magic rungs:

### 1.1 Promise Constructivity, Ensemble Largeness, and $\varepsilon$-Usefulness

Given a space $X$ (unitaries, pure states, or density operators), a finite-precision truncation map $\mathrm{trunc} : X \to \mathrm{Desc}$, and a proximity relation $\mathrm{Close} : R \to X \to X \to \mathrm{Prop}$:
- **Empirical Acceptance (`acceptCount D E`)**: Over a keyed ensemble $E : \mathrm{KeyedFamily}\;M\;X$ (`Fin M → X`), $\mathrm{acceptCount}(D, E) := \sum_{i < M} \mathbf{1}[D(E_i) = \mathrm{true}]$, satisfying $\mathrm{acceptCount}(D, E) + \mathrm{acceptCount}(\neg D, E) = M$ (`acceptCount_add_neg`).
- **Promise Disjointness & Gauge Invariance (`DisjointPromise`, `IsGaugeInvariant`)**: $\forall x,\; P_{\mathrm{yes}}(x) \to P_{\mathrm{no}}(x) \to \mathrm{False}$ (derived automatically from reflexive constructivity in `disjoint_of_constructive_refl`), and $\forall \varphi\,x,\; P(x) \to P(\varphi \cdot x)$. For complex states $\psi \in \mathrm{CState}\;D\;R$, scaling by any unit-norm phase $u \in R[i]$ ($|u|^2 = 1$) preserves state normalization identically (`cNormSq_scaleStatePhase_of_unit`).
- **Truncated Constructivity with $\varepsilon$-Ball Robustness (`IsConstructiveOnTrunc`)**: A decider $D : \mathrm{Desc} \to \mathrm{Bool}$ depends **only** on $\mathrm{trunc}(U)$, accepts every $U \in P_{\mathrm{yes}}$ ($D(\mathrm{trunc}(U)) = \mathrm{true}$), and rejects the entire $\varepsilon$-neighborhood of $P_{\mathrm{no}}$:
  $$\forall U, V \in X,\quad \mathrm{Close}(\varepsilon, U, V) \;\wedge\; P_{\mathrm{no}}(V) \;\implies\; D(\mathrm{trunc}(U)) = \mathrm{false}.$$
  Any real-valued score $f : X \to R$ that is $(\delta_{\mathrm{trunc}}, \delta_{\mathrm{lip}})$-stable across truncation and `Close ε` automatically induces an `IsConstructiveOnTrunc` decider across any promise gap $> 2(\delta_{\mathrm{trunc}} + \delta_{\mathrm{lip}})$ (`isConstructiveOnTrunc_of_margin`).
- **Rational Largeness (`IsLargeOnEnsemble`, `HasYesWitnessesOnEnsemble`)**: Cleared of denominators, $\mathrm{acceptCount}(D \circ \mathrm{trunc}, E) \cdot \mathrm{denom} \ge \mathrm{num} \cdot M$ (derived from `M_yes` certified $P_{\mathrm{yes}}$ keys via `acceptCount_ge_of_yes_witnesses`).
- **$\varepsilon$-Usefulness (`IsUsefulAgainst`)**: Every circuit $C_k$ ($k \in \mathrm{Fin}\;K$) in the target class lies within $\varepsilon$ of some $V \in P_{\mathrm{no}}$ ($\forall k,\; \exists V,\; \mathrm{Close}(\varepsilon, C_k, V) \wedge P_{\mathrm{no}}(V)$).

### 1.2 Conditional Unitary, State (`PRAL`), and Magic-Hierarchy Barriers

1. **Proposition 7.1 (`unitary_natural_proofs_barrier`, `unitary_natural_proofs_barrier_of_large`)**:
   If $(P_{\mathrm{yes}}, P_{\mathrm{no}})$ admits an `IsConstructiveOnTrunc` decider $D$ that is $\varepsilon$-useful against $C : \mathrm{Fin}\;K \to X$ and accepts $M_{\mathrm{yes}}$ out of $M$ elements of the reference ensemble $E$, then:
   - $D \circ \mathrm{trunc}$ accepts **exact $0$** elements of $C$: $\mathrm{acceptCount}(D \circ \mathrm{trunc}, C) = 0$;
   - Cross-multiplied distinguishing advantage is **exact**:
     $$\bigl|K \cdot \mathrm{acceptCount}(D \circ \mathrm{trunc}, E) - M \cdot \mathrm{acceptCount}(D \circ \mathrm{trunc}, C)\bigr| \;=\; K \cdot M_{\mathrm{yes}};$$
   - Consequently, $C$ **cannot** have $\delta$-pseudorandom truncated descriptions (`IsTruncPRSecure`) against any distinguisher class containing $D$ whenever $M \cdot \delta < M_{\mathrm{yes}}$ (or $\mathrm{denom} \cdot \delta < \mathrm{num}$ under `IsLargeOnEnsemble` with $K, M > 0$).

2. **Theorem 2.1 (`state_pral_natural_proofs_barrier`) and Fixed-Magic-Rung Barrier (`magic_rung_natural_barrier`)**:
   Specializing $X = \mathrm{CState}\;D\;R$ with amplitude-list rounding $\mathrm{al}_T$ yields the Pseudorandom Amplitude List (`PRAL`) state barrier (Li–Parham Theorem 2.1). Specializing further to a keyed family $C : \mathrm{Fin}\;K \to \mathrm{Circuit}\;n$ whose circuits each use at most $t$ non-Clifford magic gates (`∀ k, magicCount (C k) ≤ t`, e.g., constant level $8d + 20$ of the Magic Hierarchy in Li–Parham Theorem 1.1 / Cor. 1.1.1) proves `magic_rung_natural_barrier`: if a constant-$t$ magic rung contains a $\delta$-secure `PRU` or `PRAL` family ($\mathrm{denom} \cdot \delta < \mathrm{num}$), **no** natural unitary/state property can be $\varepsilon$-useful even against $t$ $T$-gates!

3. **Proposition 7.2 Relaxed-Net Two-Step Decomposition (`relaxed_net_two_step_decomp`, `relaxed_net_two_step_lInf_bound`)**:
   To build pseudorandom matrix descriptions from classical functions via relaxed $\varepsilon$-nets, Li–Parham Proposition 7.2 synthesizes a target unitary $W$ as a product $V_1 V_2$ where $V_1$ approximates $N(W)$ within $\varepsilon_1$ and $V_2$ approximates $N(W)^\dagger W$ within $\varepsilon_2$. Using the exact telescoping identity
   $$V_1 V_2 - W \;=\; (V_1 - N_W)\,V_2 \;+\; N_W\,(V_2 - R_W) \;+\; (N_W R_W - W),$$
   `relaxed_net_two_step_lInf_bound` proves over any `LinearOrderedCommRing R` that entrywise $\ell_\infty$ bounds $|(V_2)_{i,j}| \le 1$ and $|(N_W)_{i,j}| \le 1$ imply
   $$\|V_1 V_2 - W\|_\infty \;\le\; D\,(\varepsilon_1 + \varepsilon_2) + \varepsilon_{\mathrm{rem}},$$
   with zero square roots or operator-norm spectral theory required.

---

## 2. Archimedean Lipschitz Stability Traps Degree-4 Stabilizer Magic (`ipr4Sum` / `deficitM4`)

Why do algebraic degree-4 stabilizer-magic and entanglement witnesses — such as the Rényi-2 stabilizer entropy proxy / inverse participation functional studied in `PvPCore/PositivMonotone.lean` — succumb to the unitary natural proofs barrier? Part 2 proves that low-degree polynomial moments of bounded matrix entries are **Archimedean-Lipschitz continuous** in $\ell_\infty$, forcing automatic $\varepsilon$-ball robustness under finite-precision matrix truncation.

### 2.1 Constructive `absLe` Calculus and Orthogonal Entry Bounds

Over any `LinearOrderedCommRing R`:
- **Product and Sum Bounds (`absLe_mul`, `finSum_absLe`, `ortho_entries_bounded_by_one`)**: $|x| \le A \wedge |y| \le B \implies |xy| \le AB$, and for any orthogonal matrix $U \in M_D(R)$ ($U^\top U = I_D$), the diagonal column-norm identity $\sum_k U_{k,i}^2 = 1$ with nonnegativity of squares forces $U_{i,j}^2 \le 1$ and hence $|U_{i,j}| \le 1$ (`absLe_one_of_sq_le_one`) for all $i, j$.
- **Degree-2 and Degree-4 Pointwise Lipschitz Bounds (`sq_diff_lipschitz_bound`, `pow4_diff_lipschitz_bound`)**:
  Factoring $x^2 - y^2 = (x + y)(x - y)$ and $x^4 - y^4 = (x^2 + y^2)(x + y)(x - y)$ on $|x| \le 1$, $|y| \le 1$, $|x - y| \le \varepsilon$ yields:
  $$|x^2 - y^2| \;\le\; 2\varepsilon, \qquad |x^4 - y^4| \;\le\; 4\varepsilon.$$

### 2.2 Matrix `ipr4Sum` Lipschitz Bound and Automatic Natural-Barrier Trap

Define the entrywise 4th-moment inverse participation sum (`ipr4Sum`, proven definitionally equal to `PositivMonotone.motifM4` in `ipr4Sum_eq_motifM4`):
$$\mathrm{ipr4Sum}(U) \;:=\; \sum_{i < D} \sum_{j < D} U_{i,j}^4, \qquad \mathrm{deficitM4}(U) \;=\; D - \mathrm{ipr4Sum}(U).$$
- **Global $4D^2\varepsilon$ Lipschitz Theorem (`ipr4Sum_lipschitz_on_bounded`, `ipr4Sum_lipschitz_on_orthogonal`)**:
  Whenever $|U_{i,j}| \le 1$, $|V_{i,j}| \le 1$, and $\|U - V\|_\infty \le \varepsilon$ (`lInfClose ε U V`), summing `pow4_diff_lipschitz_bound` across all $D^2$ entries proves:
  $$\bigl|\mathrm{ipr4Sum}(U) - \mathrm{ipr4Sum}(V)\bigr| \;\le\; 4\,D^2\,\varepsilon.$$
- **Threshold Constructivity & Barrier Capture (`ipr4_threshold_is_constructive_on_trunc`, `ipr4_threshold_trapped_by_natural_barrier`)**:
  Let $\mathrm{roundMat} : M_D(R) \to M_D(R)$ be any finite-precision entrywise rounder satisfying $\|\mathrm{roundMat}(U) - U\|_\infty \le \varepsilon_{\mathrm{trunc}}$ with bounded outputs $|\mathrm{roundMat}(U)_{i,j}| \le 1$. Consider the magic promise property separating low-`ipr4Sum` (high-magic / Haar-typical) unitaries $\mathrm{ipr4Sum}(U) \le \tau_{\mathrm{yes}}$ from high-`ipr4Sum` (low-magic) unitaries $\mathrm{ipr4Sum}(V) \ge \tau_{\mathrm{no}}$. Whenever the promise gap satisfies
  $$8\,D^2\,(\varepsilon_{\mathrm{trunc}} + \varepsilon_{\mathrm{net}}) \;<\; \tau_{\mathrm{no}} - \tau_{\mathrm{yes}},$$
  the midpoint decider $2\,\mathrm{ipr4Sum}(\mathrm{roundMat}(U)) \le \tau_{\mathrm{yes}} + \tau_{\mathrm{no}}$ is **provably `IsConstructiveOnTrunc`** across $\ell_\infty$ radius $\varepsilon_{\mathrm{net}}$, and `ipr4_threshold_trapped_by_natural_barrier` immediately forces $0$ acceptance on any $\varepsilon_{\mathrm{net}}$-useful circuit family $C$ and refutes $(\delta < \mathrm{num}/\mathrm{denom})$-`PRU` security!

---

## 3. How the Bruhat–Tits 2-Adic Fuel Gauge `sde` Evades Unitary Natural Proofs

In sharp contrast to Archimedean polynomial moments like `ipr4Sum` (and Pauli spectrum concentration $W_{>n/2}(U)$ in `arXiv:2610.06826` §7.2), the Giles–Selinger / Bruhat–Tits 2-adic smallest-denominator-exponent valuation $\mathrm{sde} : \mathbb{Z}[1/\sqrt{2}] \to \mathbb{N}$ (`PvPCore/Dyadic.lean`) measures **non-Archimedean $(\sqrt{2})$-adic tree depth** rather than Euclidean distance. Part 3 of `PvPCore/QuantumNaturalProofs.lean` establishes the exact dimensional dichotomy between $\mathrm{O}(2, \mathbb{Z}[1/\sqrt{2}])$ and $\mathrm{O}(3, \mathbb{Z}[1/\sqrt{2}])$ and proves **constructively and choice-freely** that `maxEntrySde` violates `IsConstructiveOnTrunc` at **every** finite bit precision $\tau$:

| Regime / Functional | Metric Nature | Behavior on Exact Dyadic Unitaries | Unitary Natural Proofs Status |
|:---|:---|:---|:---|
| `ipr4Sum` / `deficitM4` ($M_D(R)$) | Archimedean ($\ell_\infty$-Lipschitz $\le 4D^2\varepsilon$) | Stable across $2^{-\tau}$ rounding | **Trapped** (`ipr4_threshold_trapped_by_natural_barrier`) |
| `maxEntrySde` on $\mathrm{O}(2, \mathbb{Z}[1/\sqrt{2}])$ | 2-adic valuation, $m = 2$ | Finite dihedral octagon ($\mathrm{sde} \le 1$ everywhere) | Bounded (`dyadic_O2_sde_bounded_by_one`) |
| `maxEntrySde` on $\mathrm{O}(3, \mathbb{Z}[1/\sqrt{2}])$ | 2-adic valuation, $m \ge 3$ | Infinite dense subgroup: $\mathrm{sde}(M^k) = 2k \to \infty$, accumulates at $I_3$ in $\ell_\infty$ | **Evades** (`sde_evades_unitary_natural_proofs_on_O3`) |

### 3.1 $\mathrm{O}(2, \mathbb{Z}[1/\sqrt{2}])$ Finiteness vs. Exact Linear `sde` Growth on $\mathrm{SO}(3, \mathbb{Z}[1/\sqrt{2}])$

1. **Quotient Valuation & Ultrametric Subadditivity (`sdeQ`, `sdeQ_add_le_max`, `sdeQ_mul_le_add`, `maxEntrySde_matMul_le_add`)**:
   Lifting `Dyadic.sde` across `Dyadic.reduce` defines `sdeQ : DyadicQ → Nat`, satisfying $\mathrm{sdeQ}(x + y) \le \max(\mathrm{sdeQ}(x), \mathrm{sdeQ}(y))$ and $\mathrm{sdeQ}(xy) \le \mathrm{sdeQ}(x) + \mathrm{sdeQ}(y)$, whence $\mathrm{maxEntrySde}(AB) \le \mathrm{maxEntrySde}(A) + \mathrm{maxEntrySde}(B)$.
2. **$\mathrm{O}(2)$ Ceiling (`dyadic_O2_sde_bounded_by_one`)**:
   Applying `dyadic_unit_circle_finite_octagon` (`PositivMonotone.lean`) to each column of any $U \in \mathrm{O}(2, \mathtt{DyadicQ})$ restricts every entry to $\{0, \pm 1, \pm 1/\sqrt{2}\}$, forcing $\mathrm{maxEntrySde}(U) \le 1$.
3. **Explicit $\mathrm{SO}(3, \mathbb{Z}[1/\sqrt{2}])$ Generator `rot3Dyadic` and Chebyshev Trace Parity (`rot3Pow_sde_strict_growth`)**:
   Define $M = \mathrm{rot3Dyadic} := H_{01} \cdot H_{12} \in \mathrm{SO}(3, \mathtt{DyadicQ})$ ($\mathrm{maxEntrySde}(M) = 2$):
   $$M \;=\; \begin{pmatrix} \frac{1}{\sqrt{2}} & \frac{1}{2} & \frac{1}{2} \\[4pt] \frac{1}{\sqrt{2}} & -\frac{1}{2} & -\frac{1}{2} \\[4pt] 0 & \frac{1}{\sqrt{2}} & -\frac{1}{\sqrt{2}} \end{pmatrix}, \qquad M^\top M = I_3, \quad \det(M) = 1, \quad \mathrm{Tr}(M) = -\frac{1}{2}.$$
   - **Exact Cayley–Hamilton Identity (`rot3DyadicQ_cayley_hamilton`)**:
     $$2\,M^3 + M^2 - M - 2\,I_3 \;=\; 0.$$
     Since $M \in \mathrm{SO}(3)$ has eigenvalues $\{1, e^{\pm i\theta}\}$ with $\cos\theta = (\mathrm{Tr}(M) - 1)/2 = -3/4$, multiplying by $2 M^k$ and taking traces yields the three-term linear recurrence (`matTrace_rot3Pow_recurrence`):
     $$2\,\mathrm{Tr}(M^{k+3}) + \mathrm{Tr}(M^{k+2}) - \mathrm{Tr}(M^{k+1}) - 2\,\mathrm{Tr}(M^k) \;=\; 0.$$
   - **Exact Closed Form & Odd Numerator Invariant (`matTrace_rot3Pow_closed_form`, `chebRot3_odd_of_pos`)**:
     Defining the integer Chebyshev sequence $c_0 = 2$, $c_1 = -3$, $c_{k+2} = -3 c_{k+1} - 4 c_k$ (`chebRot3`), induction proves that $c_k \equiv 1 \pmod{2}$ for all $k \ge 1$ (since $-3 c_{k+1} - 4 c_k \equiv c_{k+1} \pmod 2$), and
     $$\mathrm{Tr}(M^k) \;=\; \frac{2^k + c_k}{2^k} \in \mathbb{Z}[1/2] \subset \mathbb{Z}[1/\sqrt{2}].$$
   - **Exact Valuation Law (`sdeQ_matTrace_rot3Pow`, `rot3Pow_sde_strict_growth`, `rot3Pow_injective`)**:
     For every $k \ge 1$, $2^k + c_k$ is an **odd** integer, so no factor of $2$ or $\sqrt{2}$ cancels against the denominator $2^k = (\sqrt{2})^{2k}$, giving $\mathrm{sdeQ}(\mathrm{Tr}(M^k)) = 2k$. Combining the lower bound $2k = \mathrm{sdeQ}(\mathrm{Tr}(M^k)) \le \mathrm{maxEntrySde}(M^k)$ with the submultiplicative upper bound $\mathrm{maxEntrySde}(M^k) \le k \cdot \mathrm{maxEntrySde}(M) = 2k$ pins down the **exact** equality for **all** $k \in \mathbb{N}$:
     $$\mathrm{maxEntrySde}(\mathrm{rot3Pow}\;k) \;=\; 2k,$$
     making `rot3Pow : ℕ → Mat 3 3 DyadicQ` injective (`rot3Pow_injective`) and witnessing unbounded `sde` on both $\mathrm{O}(3, \mathtt{DyadicQ})$ (`unbounded_sde_on_O3_dyadic`) and 2-qubit real Clifford+$T$ unitaries $\mathrm{O}(4, \mathtt{DyadicQ})$ via $1 \oplus M^k$ (`rot4Pow_orthogonal_and_sde`).

### 3.2 Computable $\tau$-Bit Dyadic Floor Rounder and Constructive Dirichlet Pigeonhole Evasion

1. **Computable Floor Rounder (`natSqrt`, `intFloorSqrt2`, `roundDyadic`)**:
   To avoid `Classical.choice` while rounding arbitrary elements $q = (a + b\sqrt{2})/(\sqrt{2})^k \in \mathtt{DyadicQ}$ to precision $2^{-\tau}$, we implement computable integer square-root `natSqrt` ($s^2 \le n < (s+1)^2$, `natSqrt_spec`) and exact signed floor `intFloorSqrt2 b = ⌊b\sqrt{2}⌋` (`intFloorSqrt2_spec`: $t \le b\sqrt{2} < t + 1$, verified via quadratic sign discrimination without real numbers). Scaling $2^\tau q$ and flooring produces `roundDyadic τ : DyadicQ → DyadicQ` satisfying:
   - **Precision Bracket (`roundDyadic_floor_bracket`, `absLe_sub_roundDyadic`)**: $\mathrm{roundDyadic}(\tau, q) \le q \le \mathrm{roundDyadic}(\tau, q) + 2^{-\tau}$, hence $|q - \mathrm{roundDyadic}(\tau, q)| \le 2^{-\tau}$;
   - **2-Adic Truncation Ceiling (`sdeQ_roundDyadic_le`, `sde_not_tau_invariant_on_O3`)**: $\mathrm{sdeQ}(\mathrm{roundDyadic}(\tau, q)) \le 2\tau$, so at $U = M^{\tau + 1} \in \mathrm{SO}(3, \mathtt{DyadicQ})$, $\mathrm{maxEntrySde}(U) = 2\tau + 2 > 2\tau \ge \mathrm{maxEntrySde}(\mathrm{roundMat}(\tau, U))$ — **no $\tau$-bit truncation can preserve `maxEntrySde` on $\mathrm{O}(3)$**!
   - **Finite Box Range on $[-1, 1]$ (`roundDyadicInt_bounds_of_absLe_one`)**: For $|q| \le 1$, the integer numerator $m = 2^\tau \mathrm{roundDyadic}(\tau, q)$ lies strictly in $\{-2^\tau, \dots, 2^\tau\}$, packing all $9$ entries of any $U \in \mathrm{O}(3, \mathtt{DyadicQ})$ into the finite type `Box3Code B := Fin 3 → Fin 3 → Fin B` of cardinality $B^9 = (2 \cdot 2^\tau + 2)^9$.

2. **Constructive Pigeonhole Accumulation at $I_3$ (`finPigeonholePair_spec`, `evasionWitnessO3_spec`, `sde_evades_unitary_natural_proofs_on_O3`)**:
   Given **any** precision $\tau \in \mathbb{N}$ and **any** target complexity threshold $S \in \mathbb{N}$, consider the sequence of $B^9 + 1$ exact orthogonal powers $U_m := M^{m \cdot \max(S, 1)}$ ($0 \le m \le B^9$) quantized at fine precision $\tau' = \tau + 3$ ($B = 2 \cdot 2^{\tau+3} + 2$). By our explicit `Classical.choice`-free finite pigeonhole search `finPigeonholePair`, there exist $i < j \le B^9$ with identical quantized codes $\mathrm{packOrtho3}(\tau + 3, U_i) = \mathrm{packOrtho3}(\tau + 3, U_j)$, giving $\|U_j - U_i\|_\infty \le 2 \cdot 2^{-(\tau+3)} = 2^{-(\tau+2)}$. Setting
   $$W_{\tau, S} \;:=\; U_i^\top U_j \;=\; M^{(j - i)\max(S, 1)} \;\in\; \mathrm{SO}(3, \mathtt{DyadicQ}) \quad (\text{`evasionWitnessO3 τ S`}),$$
   we obtain constructively:
   - **Exact Orthogonality**: $W_{\tau, S}^\top W_{\tau, S} = I_3$;
   - **Arbitrarily Small $\ell_\infty$ Distance to $I_3$**: $\|W_{\tau, S} - I_3\|_\infty = \|U_i^\top(U_j - U_i)\|_\infty \le 3 \cdot 2^{-(\tau+2)} < 2^{-\tau}$ (`lInfClose (pow2Inv τ) W I_3`), even though $\mathrm{maxEntrySde}(I_3) = 0$;
   - **Arbitrarily Large Bruhat–Tits 2-Adic Depth**: Since $j - i \ge 1$, $\mathrm{maxEntrySde}(W_{\tau, S}) = 2(j - i)\max(S, 1) \ge 2S$!

   Consequently, `sde_evades_unitary_natural_proofs_on_O3` proves that for **every** truncation map $\mathrm{trunc}$, **every** decider $D$, **every** precision $\tau$, and **every** high-`sde` threshold $S_{\mathrm{yes}} \ge S_{\mathrm{no}} + 1$, the high-`sde` unitary property $(P_{\mathrm{yes}}: \mathrm{sde} \ge 2 S_{\mathrm{yes}},\; P_{\mathrm{no}}: \mathrm{sde} \le 2 S_{\mathrm{no}})$ **cannot** satisfy `IsConstructiveOnTrunc` on $\mathrm{O}(3, \mathtt{DyadicQ})$: $I_3 \in P_{\mathrm{no}}$ forces $D(\mathrm{trunc}(W_{\tau, S_{\mathrm{yes}}})) = \mathrm{false}$, contradicting $W_{\tau, S_{\mathrm{yes}}} \in P_{\mathrm{yes}}$! Thus the 2-adic Bruhat–Tits `sde` gauge completely evades the unitary Razborov–Rudich natural proofs barrier.

---

## 4. Dual-Layer Diagonal Phase-Oracle Pullback (`PvPBridge/NaturalProofsBridge.lean`)

To weld `PvPCore.QuantumNaturalProofs` directly to `CslibFrontier`'s classical Razborov–Rudich natural proofs theorem (`Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural`), `PvPBridge/NaturalProofsBridge.lean` formalizes the diagonal phase-oracle subgroup $\{D_f \mid f : \{0, 1\}^n \to \mathrm{Bool}\} \subset \mathrm{O}(2^n, \mathbb{Z})$:

1. **Exact Subgroup Embedding & Stabilizer Flatness (`phaseEmbed_injective`, `phaseEmbed_orthogonal`, `phaseEmbed_mul_eq_xor`, `phaseEmbed_ipr4Sum_and_deficitM4`)**:
   Defining $D_f := \mathrm{diag}\bigl((-1)^{f(x)}\bigr) \in M_{2^n}(\mathbb{Z})$ via `Cslib.MCSP.truthTable n`:
   - `diagTruthTable (phaseEmbed f) = truthTable n f`, making `phaseEmbed` injective;
   - $D_f^2 = I_{2^n}$, $D_f^\top D_f = I_{2^n}$, and $D_f D_g = D_{f \oplus g}$ (isomorphism $(\mathbb{F}_2^{2^n}, \oplus) \hookrightarrow \mathrm{O}(2^n, \mathbb{Z})$);
   - Every diagonal phase oracle $D_f$ — **even when $f$ has exponential Boolean circuit complexity** — satisfies $\mathrm{ipr4Sum}(D_f) = 2^n$ and $\mathrm{deficitM4}(D_f) = 0$ (`phaseEmbed_ipr4Sum_and_deficitM4`), proving that purely entrywise degree-4 stabilizer-magic witnesses are completely blind to classical phase-oracle complexity, whereas natural unitary properties sensitive to $\{D_f\}$ encounter the classical Razborov–Rudich barrier!

2. **Concrete Finite-$n$ Bridge (`acceptCount_allPhaseOracles_eq_ncard`, `pvpcore_barrier_on_phase_oracles`)**:
   Enumerating all $2^{2^n}$ diagonal phase unitaries in `allPhaseOracles n` proves $\mathrm{PvPCore.acceptCount}(\mathrm{truthTableTest}\;C \circ \mathrm{diagTruthTable}, \mathrm{allPhaseOracles}\;n) = C.\mathrm{ncard}$ and instantiates `PvPCore.unitary_natural_proofs_barrier` to yield exact $K \cdot C.\mathrm{ncard}$ distinguishing advantage against any keyed Boolean family $F : \mathrm{Fin}\;K \to \mathrm{BooleanFunction}\;n$ disjoint from $C$.

3. **Asymptotic Pullback to `Cslib.Circuits.Boolean.NaturalProof` (`phasePullback_isLarge_iff`, `phasePullback_isUseful_of_promise`, `phasePullback_isNatural_PPoly_of_diag_recognizer`, `unitary_phase_pullback_natural_barrier`)**:
   Pulling back any $n$-indexed unitary promise property $(P_{\mathrm{yes}}, P_{\mathrm{no}})$ along `phaseEmbed` (`phasePullback P_yes n := {f | phaseEmbed f ∈ P_yes n}`) transfers:
   - Unitary largeness on $\mathrm{Set.range}(\mathrm{phaseEmbed})$ ($2^{2^n} \le 2^{cn} |P_{\mathrm{yes}}(n) \cap \{D_f\}|$) $\iff$ `NaturalProof.IsLarge (phasePullback P_yes)`;
   - Polynomial-size diagonal recognizer `D_mat n : BooleanFunction (2^n)` $\implies$ `NaturalProof.IsNatural PPoly (phasePullback P_yes)`;
   - Promise inclusion of $\mathrm{P/poly}$ phase unitaries in $P_{\mathrm{no}}$ $\implies$ `NaturalProof.IsUseful PPoly (phasePullback P_yes)`;
   - Contradicting `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural` (`False`) under any exponentially secure polynomial-size PRF family (`IsExponentiallySecure F`).

---

## 5. Audited Theorem Inventory

### 5.1 `PvPCore/QuantumNaturalProofs.lean` (`51` Theorems — `100%` `Classical.choice`-Free)

| Section | Theorem | Statement Summary | Axioms |
|:---|:---|:---|:---|
| **Part 1** | `acceptCount_le_card`, `acceptCount_eq_zero_of_forall_false`, `acceptCount_add_neg` | Exact empirical ensemble counting & complement conservation | `[propext]` / `[]` |
| | `isConstructiveOnTrunc_of_margin`, `disjoint_of_constructive_refl`, `acceptCount_ge_of_yes_witnesses` | Margin-to-robustness transfer, promise disjointness, & `YES`-witness density | `[propext]` / `[]` |
| | `unitary_natural_proofs_barrier`, `unitary_natural_proofs_barrier_of_large` | Li–Parham Prop. 7.1: `acceptCount C = 0`, exact $K \cdot M_{\mathrm{yes}}$ advantage, refutes `IsTruncPRSecure` | `[propext]` |
| | `cNormSq_scaleStatePhase_of_unit`, `state_pral_natural_proofs_barrier` | Global-phase invariance & Li–Parham Thm. 2.1 `PRAL` state barrier | `[propext, Quot.sound]` |
| | `magic_rung_natural_barrier` | Constant-$t$ non-Clifford magic-rung natural proofs barrier | `[propext]` |
| | `relaxed_net_two_step_decomp`, `relaxed_net_two_step_lInf_bound` | Li–Parham Prop. 7.2 telescoping decomposition & $\|V_1 V_2 - W\|_\infty \le D(\varepsilon_1 + \varepsilon_2) + \varepsilon_{\mathrm{rem}}$ | `[propext, Quot.sound]` |
| **Part 2** | `absLe_mul`, `absLe_one_of_sq_le_one`, `finSum_absLe`, `ortho_entries_bounded_by_one` | Constructive ordered-ring `absLe` calculus & $|U_{i,j}| \le 1$ on $\mathrm{O}(D, R)$ | `[]` / `[propext]` |
| | `lInfClose_triangle`, `lInfClose_mul_bounded_left`, `lInfClose_mul_bounded_right` | Entrywise $\ell_\infty$ metric & matrix-product perturbation bounds | `[]` |
| | `sq_diff_lipschitz_bound`, `pow4_diff_lipschitz_bound` | $|x^2 - y^2| \le 2\varepsilon$ and $|x^4 - y^4| \le 4\varepsilon$ on $[-1, 1]$ | `[propext, Quot.sound]` |
| | `ipr4Sum_lipschitz_on_bounded`, `ipr4Sum_lipschitz_on_orthogonal` | $|\mathrm{ipr4Sum}(U) - \mathrm{ipr4Sum}(V)| \le 4 D^2 \varepsilon$ | `[propext, Quot.sound]` |
| | `ipr4_threshold_is_constructive_on_trunc`, `ipr4_threshold_trapped_by_natural_barrier` | Gap $> 8 D^2(\varepsilon_{\mathrm{trunc}} + \varepsilon_{\mathrm{net}})$ traps `ipr4Sum` thresholds in Prop. 7.1 | `[propext, Quot.sound]` |
| **Part 3** | `sdeQ_add_le_max`, `sdeQ_mul_le_add`, `maxEntrySde_matMul_le_add` | Quotient-lifted 2-adic valuation ultrametric & matrix subadditivity | `[propext, Quot.sound]` |
| | `dyadic_O2_sde_bounded_by_one` | $\forall U \in \mathrm{O}(2, \mathtt{DyadicQ}),\; \mathrm{maxEntrySde}(U) \le 1$ | `[propext, Quot.sound]` |
| | `rot3DyadicQ_orthogonal`, `rot3Pow_orthogonal`, `rot3DyadicQ_cayley_hamilton` | Exact $\mathrm{SO}(3, \mathtt{DyadicQ})$ generator $M$ & $2M^3 + M^2 - M - 2I_3 = 0$ | `[propext, Quot.sound]` |
| | `matTrace_rot3Pow_recurrence`, `chebRot3_odd_of_pos`, `matTrace_rot3Pow_closed_form` | Chebyshev trace formula $\mathrm{Tr}(M^k) = (2^k + c_k)/2^k$ with odd $c_k$ | `[propext, Quot.sound]` |
| | `sdeQ_matTrace_rot3Pow`, `rot3Pow_sde_strict_growth`, `rot3Pow_injective` | Exact $\mathrm{maxEntrySde}(M^k) = 2k$ for all $k \in \mathbb{N}$ & injectivity | `[propext, Quot.sound]` |
| | `unbounded_sde_on_O3_dyadic`, `rot4Pow_orthogonal_and_sde`, `dyadic_identity_perturbation_unbounded_sde` | Unbounded `sde` on $\mathrm{O}(3)$, 2-qubit $\mathrm{O}(4)$, & $2^{-k}$ perturbations of $I_2$ | `[propext, Quot.sound]` |
| | `natSqrt_spec`, `intFloorSqrt2_spec`, `sdeQ_roundDyadic_le`, `sde_not_tau_invariant_on_O3` | Computable $\lfloor b\sqrt{2} \rfloor$, $\tau$-bit rounder, & failure of $\tau$-truncation invariance on $\mathrm{O}(3)$ | `[propext, Quot.sound]` |
| | `roundDyadic_floor_bracket`, `roundDyadicInt_bounds_of_absLe_one`, `finPigeonholePair_spec` | Precision $2^{-\tau}$ bracket, finite $[-1, 1]$ box range, & choice-free pigeonhole | `[propext, Quot.sound]` |
| | `evasionWitnessO3_spec`, `sde_evades_unitary_natural_proofs_on_O3` | $W_{\tau, S} \in \mathrm{SO}(3)$ within $2^{-\tau}$ of $I_3$ with $\mathrm{sde} \ge 2S$; refutes `IsConstructiveOnTrunc` | `[propext, Quot.sound]` |

### 5.2 `PvPBridge/NaturalProofsBridge.lean` (`14` Audited Bridge Theorems)

| Theorem | Statement Summary |
|:---|:---|
| `phaseEmbed_injective`, `phaseEmbed_orthogonal`, `phaseEmbed_mul_eq_xor` | Faithful homomorphism $(\{0,1\}^n \to \mathrm{Bool}, \oplus) \hookrightarrow \mathrm{O}(2^n, \mathbb{Z})$ |
| `pvp_finSum_eq_univ_sum`, `phaseEmbed_ipr4Sum_and_deficitM4` | $\mathrm{ipr4Sum}(D_f) = 2^n$ and $\mathrm{deficitM4}(D_f) = 0$ for every Boolean function $f$ |
| `acceptCount_allPhaseOracles_eq_ncard`, `pvpcore_barrier_on_phase_oracles` | `PvPCore.acceptCount` = `C.ncard` & concrete finite-$n$ Prop. 7.1 advantage $K \cdot C.\mathrm{ncard}$ |
| `phasePullback_disjoint`, `phasePullback_ncard_eq`, `phasePullback_isLarge_iff` | Exact cardinality & `NaturalProof.IsLarge` equivalence on $\mathrm{Set.range}(\mathrm{phaseEmbed})$ |
| `phasePullback_isUseful_PPoly_iff`, `phasePullback_isUseful_of_promise` | Promise transfer to `NaturalProof.IsUseful PPoly` |
| `phasePullback_isNatural_PPoly_of_diag_recognizer`, `unitary_phase_pullback_natural_barrier` | `P/poly` diagonal recognizer $\implies$ `IsNatural PPoly` $\implies$ `False` under exponentially secure PRFs |
