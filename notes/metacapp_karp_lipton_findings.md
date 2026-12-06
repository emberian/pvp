# `CAPP` vs. `PromiseGap` Oracles, the Midpoint 2-Design Variance Cliff, and Quantum Karp–Lipton Off-Promise Blindness

Companion Lean 4.36.0 formalization: `lean/PvPCore/MetaCAPP.lean` (`1,297` lines, `31` flagship declarations/theorems, zero external dependencies, all constructive / free of `Classical.choice`).

---

## 1. Constructive `CAPP` vs. `PromiseGap` Reduction Algebra

Classical meta-complexity and Karp–Lipton / Easy-Witness arguments (`Imp95`, `IW97`, `IKW02`, `Wil13`) rely on replacing random or quantum circuit evaluation with deterministic approximate counting (**`CAPP`**, the Circuit Approximate Probability Problem). Moving from classical Boolean circuits to quantum circuits (`PromiseBQP` Karp–Lipton or `BQP ⊆ MA` witness verification) exposes two distinct algebraic barriers:
1. **`CAPP` vs. `PromiseGap` dead zones**: A `PromiseBQP` decision oracle is constrained *only* when the acceptance probability lies in $[0, 1/3] \cup [2/3, 1]$, whereas gate-by-gate hybrid reductions and prefix search-to-decision visit intermediate subcircuits inside the off-promise dead zone $(1/3, 2/3)$.
2. **Single-cut vs. multi-cut 2-design variance**: Replacing intermediate quantum states by classical stabilizer / 2-design snapshots has $O(1)$ second moment across **one** midpoint cut ($r = 1$), but blows up exponentially as $\Theta(D^{r-1}) = \Theta(2^{(r-1)n})$ at **$r \ge 2$ cuts**.

To formalize both phenomena over exact rings ($\mathbb{Z}$, $\mathbb{Z}[1/\sqrt{2}]$, $\mathbb{Z}[\varphi]$, $\mathbb{Q}$, $\mathbb{R}$) with **zero `Classical.choice`** and **zero decidable-order assumptions**, `PvPCore/MetaCAPP.lean` introduces the constructive symmetric-deviation predicate over any `LinearOrderedCommRing R`:
$$\mathrm{absLe}(x, b) \;:=\; (-b \le x) \;\wedge\; (x \le b),$$
for which nonnegativity $0 \le b$, triangle inequalities, nonnegative scaling, and the division-free square bound $x^2 \le b^2$ via $b^2 - x^2 = (b - x)(x + b) \ge 0$ (`sq_le_sq_of_absLe`) hold constructively from `lt_trichotomy` alone.

### 1.1 `CAPPOracle` vs. `PromiseGapOracle` and Derandomization Primitives

Clearing denominators of $3$ so every definition applies directly in rings without $3^{-1}$ (notably $\mathbb{Z}[1/\sqrt{2}] = \mathtt{DyadicQ}$):
- **`InPromiseGap(p)`**: $3p \le 1 \;\vee\; 2 \le 3p$ (corresponding to $p \in [0, 1/3] \cup [2/3, 1]$).
- **`OffPromiseZone(p)`**: $1 < 3p < 2$ (corresponding to $p \in (1/3, 2/3)$, disjoint from `InPromiseGap` by `offPromise_not_inPromiseGap`).
- **`CAPPOracle Circuit μ ε`**: supplies `estimate : Circuit → R` with $\mathrm{absLe}(\mathrm{estimate}(C) - \mu(C), \varepsilon)$ for **all** $C : \mathtt{Circuit}$.
- **`PromiseGapOracle Circuit μ ε`**: requires $\mathrm{absLe}(\mathrm{estimate}(C) - \mu(C), \varepsilon)$ **only** when `InPromiseGap (μ C)` holds (`CAPPOracle.toPromiseGapOracle` restricts the former to the latter).

Four core `CAPP` reduction theorems hold over every `LinearOrderedCommRing R`:

1. **1-Call Promise-Gap Decision (`capp_derandomizes_promise_gap`, `capp_derandomizes_bpp`)**:
   Whenever $2\varepsilon < \beta - \alpha$, a single query to `CAPPOracle` strictly separates $\mu(C) \le \alpha$ ($2 E(C) < \alpha + \beta$) from $\beta \le \mu(C)$ ($\alpha + \beta < 2 E(C)$). Specializing to $(1/3, 2/3)$ with $6\varepsilon < 1$ ($\varepsilon < 1/6$):
   $$\mu(C) \ge \tfrac{2}{3} \implies 1 < 2 E(C), \qquad \mu(C) \le \tfrac{1}{3} \implies 2 E(C) < 1,$$
   so any promise predicate $L : \mathtt{Circuit} \to \mathtt{Bool}$ satisfies $L(C) = \mathtt{true} \iff 1 \le 2 E(C)$ in **1 deterministic call**.
2. **Tight $1\varepsilon$-Loss Greedy Search-to-Decision (`capp_search_to_decision_step`, `capp_search_to_decision_chain`)**:
   At any prefix circuit $C_{\mathrm{cur}}$ whose bit extensions $C_0, C_1$ satisfy the marginal averaging law $\mu(C_0) + \mu(C_1) = 2\mu(C_{\mathrm{cur}})$, choosing $C_0$ when $E(C_1) \le E(C_0)$ (and $C_1$ otherwise) loses **at most $1\varepsilon$** (not $2\varepsilon$!):
   $$2\mu(C_0) - 2(\mu(C_{\mathrm{cur}}) - \varepsilon) = \bigl(\varepsilon - (E(C_0) - \mu(C_0))\bigr) + \bigl((E(C_1) - \mu(C_1)) + \varepsilon\bigr) + \bigl(E(C_0) - E(C_1)\bigr) \ge 0.$$
   Across $K$ prefix bits, $p_K \ge p_0 - K\varepsilon$; at any deterministic leaf ($p_K \in \{0, 1\}$), $K\varepsilon < p_0$ forces $p_K = 1$.
3. **Cross-Multiplied Conditional Ratio Bound (`capp_conditional_step_cross_bound`)**:
   For $0 \le \mu(C_{\mathrm{next}}) \le \mu(C_{\mathrm{cur}})$, `CAPP` estimates satisfy
   $$\bigl|E(C_{\mathrm{next}})\mu(C_{\mathrm{cur}}) - \mu(C_{\mathrm{next}})E(C_{\mathrm{cur}})\bigr| \le 2\varepsilon\,\mu(C_{\mathrm{cur}}),$$
   yielding $|E(C_{\mathrm{next}})/E(C_{\mathrm{cur}}) - \mu(C_{\mathrm{next}})/\mu(C_{\mathrm{cur}})| \le 2\varepsilon / E(C_{\mathrm{cur}})$ over fields whenever $\mu(C_{\mathrm{cur}}) \ge \delta > \varepsilon$.
4. **Jerrum–Valiant–Vazirani Telescoping Prefix Product (`capp_prefix_conditional_sampling`)**:
   If true and estimated conditional bit probabilities $q_k, \hat{q}_k \in [0, 1]$ satisfy $|\hat{q}_k - q_k| \le \eta$ for all $0 \le k < K$, telescoping $\prod_{k<K}\hat{q}_k - \prod_{k<K} q_k$ bounds the joint sampling error by $K\eta$.

---

## 2. The Exact Midpoint 2-Design Cut Paradox ($r = 1$ vs. $r \ge 2$)

Suppose an $n$-qubit quantum circuit ($D = 2^n$) is partitioned into $k = r + 1$ slices by inserting $r$ independent projective 2-design resolutions of the identity $\frac{D}{M}\sum_{s=1}^M |\varphi_s\rangle\langle\varphi_s| = I_D$.

### 2.1 Complex Projective vs. Real Spherical 2-Designs Over Exact Rings

Working over the Gaussian ring extension `ComplexPair R` ($R[i] = R \times R$, constructively equipped with `CommRingOps` and unit-vector Cauchy–Schwarz $|\langle u \mid v \rangle|^2 \le 1$ via $0 \le \|v - \langle u\mid v\rangle u\|^2 = 1 - |\langle u\mid v\rangle|^2$ in `cInner_normSq_le_one_of_unit`), `MetaCAPP.lean` formalizes **both** symmetry classes:

- **Complex Projective 2-Design (`ComplexProj2Design M D R`)**: unit vectors $\varphi_s \in (R[i])^D$ satisfying
  $$\sum_{s=1}^M \varphi_s(i)\overline{\varphi_s(j)} = c_1 \delta_{i,j} \quad (c_1 D = M),$$
  $$\sum_{s=1}^M \varphi_s(i_1)\overline{\varphi_s(j_1)}\varphi_s(i_2)\overline{\varphi_s(j_2)} = c_2 \bigl(\delta_{i_1, j_1}\delta_{i_2, j_2} + \delta_{i_1, j_2}\delta_{i_2, j_1}\bigr) \quad \bigl(c_2 D(D+1) = M\bigr).$$
- **Real Spherical 2-Design (`RealSpherical2Design M D R`)**: unit vectors $\varphi_s \in R^D$ satisfying the 3-term orthogonal Haar invariant $I \otimes I + \mathrm{SWAP} + |\mathrm{Bell}\rangle\langle\mathrm{Bell}|$:
  $$\sum_{s=1}^M \varphi_s(i_1)\varphi_s(j_1)\varphi_s(i_2)\varphi_s(j_2) = c_2 \bigl(\delta_{i_1, j_1}\delta_{i_2, j_2} + \delta_{i_1, j_2}\delta_{i_2, j_1} + \delta_{i_1, i_2}\delta_{j_1, j_2}\bigr) \quad \bigl(c_2 D(D+2) = M\bigr).$$

Both structures are inhabited unconditionally over $\mathtt{DyadicQ} = \mathbb{Z}[1/\sqrt{2}]$ with zero axioms beyond `[propext, Quot.sound]`:
- **`pauli_plus_hadamard_1q_is_exact_2design`**: the 6 single-qubit stabilizer states $\{|0\rangle, |1\rangle, |+\rangle, |-\rangle, |+i\rangle, |-i\rangle\}$ ($M = 6, D = 2, c_1 = 3, c_2 = 1$).
- **`dyadic_octagon_1q_is_exact_real_2design`**: the 8-state dyadic octagon $\{\pm|0\rangle, \pm|1\rangle, \pm|+\rangle, \pm|-\rangle\}$ ($M = 8, D = 2, c_1 = 4, c_2 = 1$).
- **`real_octagon_has_nonzero_bell_term`**: on $(i_1, j_1, i_2, j_2) = (0, 1, 0, 1)$, the real octagon evaluates to $+1 \ne 0$, whereas adjoining $|+i\rangle, |-i\rangle$ contributes $(-i/2)^2 + (+i/2)^2 = -1/2$ to cancel the $(+\tfrac{1}{2})$ real Bell contribution of $|+\rangle, |-\rangle$ identically to $0$.

### 2.2 `r = 1` Cut (`k = 2` Slices): Dimension-Free $O(1)$ Second Moment

For any two states $\psi_1, \psi_2 \in (R[i])^D$ with overlap $\mu = \langle \psi_2 \mid \psi_1 \rangle$, the 1-cut estimator $X_1(s) = D\,\langle \psi_2 \mid \varphi_s \rangle \langle \varphi_s \mid \psi_1 \rangle$ satisfies:
1. **Exact Unbiasedness (`midpoint_1cut_unbiased`, `midpoint_1cut_real_unbiased`)**:
   $$\sum_{s=1}^M X_1(s) = M \cdot \langle \psi_2 \mid \psi_1 \rangle.$$
2. **Exact Cleared Second Moment & Dimension-Free Bound (`midpoint_1cut_second_moment_exact`, `midpoint_1cut_second_moment_lt_two`)**:
   $$(D + 1) \sum_{s=1}^M |X_1(s)|^2 = M \cdot D \cdot \bigl(\|\psi_1\|^2 \|\psi_2\|^2 + |\mu|^2\bigr).$$
   When $\|\psi_1\|^2 = \|\psi_2\|^2 = 1$ ($|\mu|^2 \le 1$), $(D+1)\sum_s |X_1(s)|^2 \le 2MD < 2M(D+1)$, so for **every** dimension $D = 2^n \ge 1$:
   $$\frac{1}{M}\sum_{s=1}^M |X_1(s)|^2 < 2, \qquad \mathrm{Var}(X_1) = \frac{D - |\mu|^2}{D + 1} < 1.$$
   For a real spherical 2-design (`midpoint_1cut_real_second_moment_exact`, `midpoint_1cut_real_second_moment_lt_three`), the third Bell contraction adds a second copy of $\mu^2$, giving $(D + 2)\sum_s X_{\mathrm{real}}(s)^2 = M D (\|\psi_1\|^2\|\psi_2\|^2 + 2\mu^2)$ and $\frac{1}{M}\sum_s X_{\mathrm{real}}(s)^2 < 3$ across all $D \ge 1$.

### 2.3 `r ≥ 2` Cuts (`k ≥ 3` Slices): Exponential $\Theta(D^{r-1})$ Variance Blowup

Insert a second independent 2-design cut across a middle unitary $U_{\mathrm{mid}} \in U(D)$:
$$X_2(s_1, s_2) := D^2 \, \langle \psi_3 \mid \varphi_{s_2} \rangle \, \langle \varphi_{s_2} \mid U_{\mathrm{mid}} \mid \varphi_{s_1} \rangle \, \langle \varphi_{s_1} \mid \psi_1 \rangle.$$
Crucially, for each fixed $s_1$, $X_2(s_1, s_2)$ is **identically** the 1-cut estimator between $\psi_3$ and the unnormalized vector $v_{s_1} := \bigl(D\langle\varphi_{s_1}\mid\psi_1\rangle\bigr)\,U_{\mathrm{mid}}\varphi_{s_1}$, whose squared norm is $\|v_{s_1}\|^2 = D^2 |\langle\varphi_{s_1}\mid\psi_1\rangle|^2$ (with $\sum_{s_1} \|v_{s_1}\|^2 = M D \|\psi_1\|^2$ by 1-design Parseval `one_design_overlap_norm_sum`) and whose inner product $\langle \psi_3 \mid v_{s_1} \rangle$ is again a 1-cut estimator between $U_{\mathrm{mid}}^\dagger \psi_3$ and $\psi_1$. Applying `midpoint_1cut_second_moment_exact` twice yields (`multi_cut_2_second_moment_exact`):
$$(D + 1)^2 \sum_{s_1=1}^M \sum_{s_2=1}^M |X_2(s_1, s_2)|^2 = M^2 D^2 \Bigl((D + 2)\|\psi_1\|^2\|\psi_3\|^2 + \bigl|\langle \psi_3 \mid U_{\mathrm{mid}} \mid \psi_1 \rangle\bigr|^2\Bigr).$$

Consequently (`multi_cut_variance_exponential_blowup`), for **any** unit vectors $\psi_1, \psi_3$ and **any** unitary $U_{\mathrm{mid}}$—**even when $U_{\mathrm{mid}} = I_D$ and $\mu = \langle \psi_3 \mid \psi_1 \rangle = 0$**:
$$(D + 1)^2 \sum_{s_1, s_2} |X_2(s_1, s_2)|^2 \;\ge\; M^2 D^3, \qquad 4 \sum_{s_1, s_2} |X_2(s_1, s_2)|^2 \;>\; D \cdot M^2 \quad \Bigl(\mathbb{E}[|X_2|^2] > \frac{D}{4} = 2^{n-2}\Bigr).$$
Inducting the same $v_{s_1}$ recurrence to $r$ independent cuts (`multi_cut_r_moment_closed_form`, `multi_cut_r_exponential_lower_bound`) yields the exact closed form for all $r \ge 0$ ($k = r + 1$ slices):
$$(D + 1)^r \, \mathbb{E}\!\bigl[|X_r|^2\bigr] \;=\; D^r \left(\sum_{j=0}^{r-1} (D + 1)^j + |\mu|^2\right) \;\ge\; D^r (D + 1)^{r-1} \implies \mathbb{E}\!\bigl[|X_r|^2\bigr] = \Theta(D^{r-1}) = \Theta(D^{k-2}).$$

| Cuts $r$ | Circuit Slices $k = r + 1$ | Exact Unit-Norm $\mathbb{E}[|X_r|^2]$ | Value at $\mu = 0$, $D = 2^n$ | Sample Complexity for $\pm\varepsilon$ Accuracy |
|---:|---:|:---|:---|:---|
| $0$ | $1$ (uncut) | $\|\mu\|^2$ | $0$ | $1$ |
| **$1$** | **$2$ (midpoint cut)** | $\dfrac{D}{D + 1}\bigl(1 + \|\mu\|^2\bigr) < 2$ | $\dfrac{2^n}{2^n + 1} < 1$ | **$O(1/\varepsilon^2)$ (independent of $n$!)** |
| **$2$** | **$3$ slices** | $\dfrac{D^2}{(D + 1)^2}\bigl(D + 2 + \|\mu\|^2\bigr)$ | $> \dfrac{2^n}{4} = \Theta(2^n)$ | **$\Omega(2^n / \varepsilon^2)$ (exponential cliff)** |
| $r$ | $r + 1$ slices | $\dfrac{D^r}{(D + 1)^r}\Bigl(\dfrac{(D + 1)^r - 1}{D} + \|\mu\|^2\Bigr)$ | $\Theta(2^{(r-1)n})$ | $\Omega(2^{(k-2)n} / \varepsilon^2)$ |

Because $r - 1 = 0$ **uniquely at $r = 1$**, a single 2-design midpoint cut halves circuit depth ($T \mapsto T/2$) at $O(1/\varepsilon^2)$ overhead, whereas recursively cutting depth down to $O(1)$ ($r = \omega(1)$) crosses the $D^{r-1}$ variance cliff immediately at $r = 2$.

---

## 3. Gate-by-Gate LFKN Hybrid Verification vs. Off-Promise Midpoint Blindness

### 3.1 `CAPP`-Certified Hybrid Trajectory Soundness

When a `CAPP` oracle *is* available (requiring no promise gap), gate-by-gate hybrid verification (`hybrid_gate_verification_soundness`, `capp_hybrid_rejects_cheating_prover`) is sound:
- For any $T$-step trajectory $v_0 = \mathrm{init}$, $v_{t+1} = \mathrm{step}_t(v_t)$ with 1-Lipschitz transitions $|\mathrm{step}_t(a) - \mathrm{step}_t(b)| \le |a - b|$, if a prover's purported sequence $w_0, \dots, w_T$ satisfies $w_0 = \mathrm{init}$ and $|w_{t+1} - \mathrm{step}_t(w_t)| \le \delta$ at every step $t < T$, then $|w_T - v_T| \le T\delta$.
- Applied to $T$ hybrid circuits $H_0, \dots, H_T$ bridging a NO circuit $\mu(H_0) \le 1/3$ to a claimed YES endpoint $\mu(H_T) \ge 2/3$, adjacent `CAPP` checks $|E(H_{t+1}) - E(H_t)| \le \delta_{\mathrm{step}}$ are impossible whenever $3(T\delta_{\mathrm{step}} + 2\varepsilon) < 1$.

### 3.2 Explicit $n = 2$ ($D = 4$) Hadamard Echo Counterexample (`promise_gap_blind_at_midpoint`)

Over $\mathtt{DyadicQ} = \mathbb{Z}[1/\sqrt{2}]$, consider the two 2-qubit ($D = 4$) circuits starting from $|00\rangle$ and measuring MSB qubit $0$ in $|0\rangle$:
$$C_{\mathrm{yes}} := (H \otimes H)(H \otimes H) = I_4 \quad (p_{\mathrm{final}} = 1), \qquad C_{\mathrm{no}} := (H \otimes H)(Z_0 \otimes I_2)(H \otimes H) = X_0 \otimes I_2 \quad (p_{\mathrm{final}} = 0).$$
1. **Identical Midpoint Superposition (`echo_circuits_exact`)**: After Layer 1 ($H \otimes H$), *both* circuits sit in the exact same midpoint state $|\psi_{\mathrm{mid}}\rangle = (H \otimes H)|00\rangle = |++\rangle = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})^\top$.
2. **Every Midpoint Probe Lands in the Off-Promise Dead Zone (`half_in_offPromiseZone`)**:
   - Midpoint qubit-0 marginal acceptance on $|\psi_{\mathrm{mid}}\rangle$: $(\tfrac{1}{2})^2 + (\tfrac{1}{2})^2 = \tfrac{1}{2} \in (1/3, 2/3)$.
   - Continuation of Layer 2 from **every** computational basis state $|x\rangle$ ($x \in \{0,1\}^2$) in *both* $C_{\mathrm{yes}}$ and $C_{\mathrm{no}}$: $\tfrac{1}{2} \in (1/3, 2/3)$.
   - Suppose a cheating prover claims on $C_{\mathrm{no}}$ that the midpoint state is $|w_{\mathrm{cheat}}\rangle = (Z_0 \otimes I_2)|++\rangle = |-+\rangle = (\tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}, -\tfrac{1}{2})^\top$. Layer 2 of $C_{\mathrm{no}}$ maps $|-+\rangle \mapsto |00\rangle$ (accepting with probability **$1$**!), while the Swap test between $|w_{\mathrm{cheat}}\rangle = |-+\rangle$ and $|\psi_{\mathrm{mid}}\rangle = |++\rangle$ accepts with probability
     $$p_{\mathrm{swap}}(|-+\rangle, |++\rangle) = \frac{1 + \langle -+ \mid ++ \rangle^2}{2} = \frac{1 + 0}{2} = \frac{1}{2} \in \Bigl(\frac{1}{3}, \frac{2}{3}\Bigr).$$
3. **Formal Indistinguishability Under `PromiseGapOracle` vs. 1-Call Separation Under `CAPPOracle` (`promise_gap_blind_at_midpoint`)**:
   - An explicit **zero-error ($\varepsilon = 0$)** `PromiseGapOracle` returning $1/2$ on all basis midpoint subcircuits and $1$ on `midSwapCheat` satisfies `accurate_on_promise` vacuously on $(1/3, 2/3)$ while giving identical outputs on $C_{\mathrm{yes}}$ vs. $C_{\mathrm{no}}$ and `midSwapValid` vs. `midSwapCheat`.
   - Conversely, *every* `CAPPOracle` with $4\varepsilon < 1$ ($\varepsilon < 1/4$) strictly separates `midSwapCheat` ($1/2$) from `midSwapValid` ($1$) in a single query.

---

## 4. Audited Lean 4 Theorem Ledger (`lean/PvPCore/MetaCAPP.lean`)

Every declaration below compiles constructively and depends at most on `[propext, Quot.sound]` (free of `Classical.choice`):

| Section | Lean Declaration | Statement Summary |
|:---|:---|:---|
| **Part 0** | `sq_le_sq_of_absLe` | Constructive $|x| \le b \implies x^2 \le b^2$ over `LinearOrderedCommRing R` |
| **Part 1** | `offPromise_not_inPromiseGap` | $(1/3, 2/3)$ dead zone is disjoint from $[0, 1/3] \cup [2/3, 1]$ (`0` axioms) |
| **Part 1** | `CAPPOracle.toPromiseGapOracle` | Restriction of `CAPPOracle` to `PromiseGapOracle` (`0` axioms) |
| **Part 1** | `capp_derandomizes_promise_gap` | 1-call decision across any $(\alpha, \beta)$ gap when $2\varepsilon < \beta - \alpha$ |
| **Part 1** | `capp_derandomizes_bpp` | 1-call `BPP`/`PromiseBQP` decision when $6\varepsilon < 1$ ($L(C) \iff 1 \le 2E(C)$) |
| **Part 1** | `capp_search_to_decision_step` | Greedy prefix branch choice loses $\le 1\varepsilon$ ($\mu(C_{\hat{b}}) \ge \mu(C_{\mathrm{cur}}) - \varepsilon$) |
| **Part 1** | `capp_search_to_decision_chain` | $K$-bit greedy witness search ($p_K \ge p_0 - K\varepsilon$, $p_K = 1$ when $K\varepsilon < p_0$) |
| **Part 1** | `capp_conditional_step_cross_bound` | Cross-multiplied conditional error $\|e_{\mathrm{next}} p_{\mathrm{cur}} - p_{\mathrm{next}} e_{\mathrm{cur}}\| \le 2\varepsilon p_{\mathrm{cur}}$ |
| **Part 1** | `capp_prefix_conditional_sampling` | $K$-step JVV telescoping conditional product error $\le K\eta$ |
| **Part 2** | `cInner_normSq_le_one_of_unit` | Constructive unit-vector Cauchy–Schwarz $\|\langle u \mid v \rangle\|^2 \le 1$ in `ComplexPair R` |
| **Part 2** | `real_inner_sq_le_one_of_unit` | Constructive real unit-vector Cauchy–Schwarz $\langle u, v \rangle^2 \le 1$ in $R^D$ |
| **Part 2** | `pauli_plus_hadamard_1q_is_exact_2design` | 6-state stabilizer witness $\{|0\rangle,|1\rangle,|\pm\rangle,|\pm i\rangle\}$ (`ComplexProj2Design 6 2 DyadicQ`) |
| **Part 2** | `dyadic_octagon_1q_is_exact_real_2design` | 8-state octagon witness $\{\pm|0\rangle,\pm|1\rangle,\pm|\pm\rangle\}$ (`RealSpherical2Design 8 2 DyadicQ`) |
| **Part 2** | `real_octagon_has_nonzero_bell_term` | Real Bell moment $= 1$ vs. complex stabilizer cancellation $= 0$ on $(0,1,0,1)$ |
| **Part 2** | `midpoint_1cut_unbiased` | $\sum_s X_1(s) = M \langle \psi_2 \mid \psi_1 \rangle$ from 1-design alone |
| **Part 2** | `one_design_overlap_norm_sum` | 1-design Parseval identity $D \sum_s \|\langle \varphi_s \mid \psi \rangle\|^2 = M \|\psi\|^2$ |
| **Part 2** | `midpoint_1cut_second_moment_exact` | $(D + 1)\sum_s \|X_1(s)\|^2 = M D (\|\psi_1\|^2\|\psi_2\|^2 + \|\mu\|^2)$ |
| **Part 2** | `midpoint_1cut_second_moment_lt_two` | $\sum_s \|X_1(s)\|^2 < 2M$ across **all** dimensions $D \ge 1$ |
| **Part 2** | `midpoint_1cut_real_unbiased` | Real spherical 1-design unbiasedness $\sum_s X_{\mathrm{real}}(s) = M\langle\psi_2,\psi_1\rangle$ |
| **Part 2** | `midpoint_1cut_real_second_moment_exact` | $(D + 2)\sum_s X_{\mathrm{real}}(s)^2 = M D (\|\psi_1\|^2\|\psi_2\|^2 + 2\langle\psi_2,\psi_1\rangle^2)$ |
| **Part 2** | `midpoint_1cut_real_second_moment_lt_three` | $\sum_s X_{\mathrm{real}}(s)^2 < 3M$ across all $D \ge 1$ |
| **Part 2** | `multi_cut_2_unbiased` | 2-cut unbiasedness $\sum_{s_1,s_2} X_2(s_1,s_2) = M^2 \langle \psi_3 \mid U_{\mathrm{mid}} \mid \psi_1 \rangle$ |
| **Part 2** | `multi_cut_2_second_moment_exact` | $(D+1)^2 \sum_{s_1,s_2} \|X_2\|^2 = M^2 D^2 ((D+2)\|\psi_1\|^2\|\psi_3\|^2 + \|\mu\|^2)$ |
| **Part 2** | `multi_cut_variance_exponential_blowup` | $(D+1)^2 \sum \|X_2\|^2 \ge M^2 D^3$ and $4\sum \|X_2\|^2 > D M^2$ even at $\mu = 0$ |
| **Part 2** | `multi_cut_r_moment_closed_form` | General $r$-cut closed form $D^r(\sum_{j<r}(D+1)^j + \|\mu\|^2)$ |
| **Part 2** | `multi_cut_r_exponential_lower_bound` | Universal $r$-cut $\Theta(D^{r-1}) = \Theta(D^{k-2})$ lower bound |
| **Part 3** | `hybrid_gate_verification_soundness` | 1-Lipschitz $T$-step local discrepancy $\le \delta \implies \|w_T - v_T\| \le T\delta$ |
| **Part 3** | `capp_hybrid_rejects_cheating_prover` | Adjacent `CAPP` hybrid checks refute cheated YES claims when $3(T\delta_{\mathrm{step}} + 2\varepsilon) < 1$ |
| **Part 3** | `echo_circuits_exact` | $C_{\mathrm{yes}} = I_4$ ($p=1$), $C_{\mathrm{no}} = X_0\otimes I_2$ ($p=0$), shared $\|++\rangle$, cheated $\|-+\rangle$ accepts |
| **Part 3** | `half_in_offPromiseZone` | $1/2 \in (1/3, 2/3)$ in `DyadicQ` |
| **Part 3** | `promise_gap_blind_at_midpoint` | Exact ($\varepsilon=0$) `PromiseGapOracle` midpoint blindness vs. 1-call `CAPPOracle` separation |
