# Native Zero-Dependency Rust Bit-Sliced Engine (`rust/`) — Findings & Benchmarks

**Crate:** `rust/` (`pvp-core-rs`, Rust 2024 edition, `rustc 1.98.0`, zero external dependencies)  
**Modules:** `rust/src/dvr_snf.rs`, `rust/src/cubic_f2.rs`, `rust/src/mq_yz.rs`, `rust/src/bent_impostor.rs`  
**Narrow Integration Suites:**
- `cd rust && cargo test --release --test test_dvr_snf`
- `cd rust && cargo test --release --test test_cubic_f2`
- `cd rust && cargo test --release --test test_mq_yz`
- `cd rust && cargo test --release --test test_bent_impostor`

---

## 1. Summary Timing Table (Apple Silicon, Single-Core `--release`)

| Module & Benchmark Workload | Scale | Wall Time | Throughput / Speedup Note |
| :--- | :--- | ---: | :--- |
| **Cold Crate Build (`cargo test --release --test ...`)** | 4 modules (`[dependencies]` empty) | **`1.16 s`** | Pure `std`, zero external crates |
| **`dvr_snf`: Hensel/Newton `mod 2^32` DVR SNF** | `2,000` causal pairs (`4,000` SNFs up to `m = 32`) | **`16.00 ms`** | `4.0 µs` / matrix, `0` monotonicity violations |
| **`cubic_f2`: Bit-Sliced Symplectic Dickson + Arf** | `v = 512` scrambled Clifford variables (`rank = 500`, `rad = 12`) | **`0.634 ms`** | `8 × u64` Darboux orthogonalization, zero overflow |
| **`cubic_f2`: 256-Way (`[u64; 4]`) Gray-Code Cubic Sum** | `n = 10`, **`v = 20`** (`1,048,576` cubic points) | **`0.075 ms`** | `13.9 × 10^9` cubic points / sec |
| **`cubic_f2`: 256-Way (`[u64; 4]`) Gray-Code Cubic Sum** | `n = 12`, **`v = 24`** (`16,777,216` cubic points) | **`1.50 ms`** | `11.1 × 10^9` cubic points / sec |
| **`mq_yz`: Common-Isotropic-Subspace Quadratic Break** | `n = 10, k = 7, m = 16` (**`N = 112 >= 100 = n^2`**) | **`0.543 ms`** | `10 / 10` deterministic solves, `P`-verified |
| **`mq_yz`: Common-Isotropic-Subspace + Coset Shift** | `n = 12, k = 8, m = 16` (**`N = 128`**) | **`0.836 ms`** | Solved on seed 1 (`iso_dim = 16`), `P`-verified |
| **`bent_impostor`: `m = 6` `u64`-Sliced 4-Tuple Walsh Scan** | `2N = 128`, **`10,668,000` 4-tuples**, `K = 64` (`1 × u64`) | **`5.42 ms`** | `1.97 × 10^9` 4-tuples / sec |
| **`bent_impostor`: `m = 6` `u64`-Sliced 4-Tuple Walsh Scan** | `2N = 128`, **`10,668,000` 4-tuples**, `K = 256` (`4 × u64`) | **`24.50 ms`** | `4.35 × 10^8` 4-tuples / sec (`1.11 × 10^{11}` bit-evals/s) |

---

## 2. Module-by-Module Mathematical & Empirical Findings

### 2.1 Bruhat-Tits `O(m^3)` DVR Smith Normal Form (`rust/src/dvr_snf.rs`)

For any dyadic matrix $U = 2^{-k}(A + B\sqrt{2}) = \pi^{-2k} M$ ($\pi = \sqrt{2}$) over the discrete valuation ring $\mathcal{O} = \mathbb{Z}[\sqrt{2}]_{(\sqrt{2})}$, invariant factors over $\mathcal{O}$ coincide with those over the $2$-adic completion $\mathbb{Z}_2[\sqrt{2}]$. Every pivot unit $u = a + b\sqrt{2}$ ($v_{\sqrt{2}}(u) = 0 \iff a$ odd) has odd norm $d = a^2 - 2b^2 \equiv 1 \pmod 2$, inverted in 4 quadratic Hensel/Newton steps modulo $2^{32}$ ($\pi^{64}$) or 5 steps modulo $2^{64}$ ($\pi^{128}$) with **zero denominator growth**:
- **Zero-Loss Elimination Precision**: Keeping matrix entries unshifted in $\mathbb{Z}_2[\sqrt{2}]/(2^K)$ and computing only the local multiplier $\mathrm{factor}_i = (M_{i,p}/\pi^v)(M_{p,p}/\pi^v)^{-1}$ cancels the $O(\pi^{2K - v})$ shift truncation against $\pi^v \mid M_{p,j}$, preserving full $\pi^{2K}$ exactness across arbitrary dimension $m$.
- **Exact Minor Agreement**: Verified bit-for-bit against brute-force $\binom{m}{r}^2$ `ZSqrt2` minor determinants on $H_2^{\oplus k}$ ($k = 1..3$), $U_3$ (invariant tuple `[-2, 0, +2]`, $\mathcal{V}_{\sqrt{2}}(U_3) = 2$), and $H_2^{\otimes n}$ ($n = 1..5$: $\mathcal{V}_{\sqrt{2}} = \mathbf{1, 2, 6, 12, 30}$).
- **Householder Camouflage (`U_17 -> V_16`)**: For $w = (4, 1, \dots, 1)^T \in \mathbb{Z}^{17}$ ($\|w\|^2 = 32$), $U_{17} = I_{17} - \frac{1}{16} w w^T$ has $U_{0,0} = 0$ and contracts under causal feedback $A = (-1)$ on wire 0 to $V_{16} = \mathrm{Ex}(U_{17}, (-1)) = I_{16} - \frac{1}{8} J_{16}$. Archimedean bistochastic Shannon entropy $H_{\mathrm{bs}}$ jumps upward (`12.5589 -> 18.8673`) and 4th-moment defect $M_4$ jumps upward (`4.5117 -> 6.5625`), whereas the non-Archimedean Bruhat-Tits monotone drops cleanly from $\mathcal{V}_{\sqrt{2}}(U_{17}) = \mathbf{8}$ (`[-8, 0×15, +8]`) to $\mathcal{V}_{\sqrt{2}}(V_{16}) = \mathbf{6}$ (`[-6, 0×14, +6]`).
- **Small Counterexamples Refuting Archimedean `H_bs` and `M_4`** (both total and normalized):
  1. **Exact Rational `m = 3 -> 2`** ($V = \frac{1}{5}\bigl[\begin{smallmatrix}4 & -3 \\ 3 & 4\end{smallmatrix}\bigr]$, $r = \frac{1}{25}[24, -7]^T$, $c = V r = \frac{1}{125}[117, 44]^T$, $W = V - c r^T$): $H_{\mathrm{bs}}$ increases `1.298952 -> 1.306836` (`0.432984 -> 0.653418` normalized) and $M_4$ increases `0.691848 -> 0.921600` (`0.230616 -> 0.460800` normalized).
  2. **Exact Dyadic `m = 4 -> 3` (`sde = 4 <= 7`)**: $H_{\mathrm{bs}}$ increases `2.021158 -> 2.195239` (`0.505290 -> 0.731746` normalized) and $M_4$ increases `1.125920 -> 1.348884` (`0.281480 -> 0.449628` normalized), while $\mathcal{V}_{\sqrt{2}}$ stays non-increasing (`7 -> 7`).
- **2,000 Random Multi-Wire Dyadic Circuits + Causal Contractions (`m <= 32`)**: Completed in `16.00 ms` with **0 violations** (`118` strict drops).

---

### 2.2 Cubic `F_2` Compiler, 512-Var Dickson+Arf, & `2^24` Gray-Code Sweeper (`rust/src/cubic_f2.rs`)

- **Exact Ket-Eliminated Sum-over-Paths**: Compiles `{CCX, CCZ, CNOT, CZ, H, X, Z}` circuits while keeping every wire state affine over $\mathbb{F}_2$ (expanding non-constant `CCX` via $H_t \cdot \mathrm{CCZ} \cdot H_t$ with adjacent-$H$ cancellation) and eliminates final $\langle 0^n |$ linear wire equations via bit-sliced RREF before evaluation. Verified against exact statevector simulation across 30 random universal and Clifford circuits at $n = 8$ (`< 1e-12`).
- **`O(v^3 / 64)` Symplectic Darboux + Arf Solver**: Evaluates a dense scrambled `512`-variable Clifford phase polynomial (`250` hyperbolic pairs + `12` radical dimensions) in **`0.634 ms`**.
- **256-Point (`[u64; 4]`) Bit-Sliced Gray-Code Sweeper**: Packs the low 8 variables $x_0..x_7$ into four `u64` truth-table registers (`256` points per step) and sweeps the remaining $v - 8$ variables via a branchless Gray code updating directional first-derivative registers `d1[a]`.
  * **Gold's Cubic `f(x_1, x_2) = Tr(x_1 x_2^3)`**: Compiled to `{H, CCZ, CZ, Z}` Forrelation circuits with exact `v = 20` (`n = 10, k = 5`, `1,048,576` points in **`0.080 ms`**) and `v = 24` (`n = 12, k = 6`, `16,777,216` points in **`1.50 ms`**), matching exact FWHT integer sums (`2,048` and `16,384`). *(Note: $\gcd(3, 2^5 - 1) = 1$ makes $x_2 \mapsto x_2^3$ an APN bijection at $k = 5$ whose inverse $u^{21}$ has degree 3 so $\tilde{f}$ has degree 4, whereas $\gcd(3, 2^6 - 1) = 3$ makes $x_2^3$ 3-to-1 on nonzero cubes at $k = 6$.)*
  * **Exact $\Phi = +1.0$ Cubic-Bent Feistel MM Pair**: Using a quadratic Feistel involution $\pi = \pi^{-1}$ with a degree-3 phase on invariant coordinates, both $f$ and its exact dual $g = \tilde{f}$ have degree 3, yielding exact integer exponential sums $2^{15} = 32,768$ ($\Phi = 1.000000$, `v = 20`, **`0.075 ms`**) at $n = 10$ and $2^{18} = 262,144$ ($\Phi = 1.000000$, `v = 24`, **`1.50 ms`**) at $n = 12$.
- **Involution-Free Vanishing Cubic Phase Sum**: Exhibits an explicit 6-variable balanced cubic (`cubic = [(0,1,2), (1,3,4), (2,4,5), (0,3,5)]`, weight `32 / 64`, $\sum_{x \in \mathbb{F}_2^6} (-1)^{P(x)} = 0$) certified across all `373,024` linear involutions $A \in GL(6, \mathbb{F}_2)$ ($A^2 = I$) and shifts $b \in \mathbb{F}_2^6$ to have **zero** affine flip-involutions $P(A x \oplus b) = P(x) \oplus 1$ (and zero constant directional derivatives). *(At $v = 5$, $\Lambda^3(\mathbb{F}_2^5) \cong \Lambda^2((\mathbb{F}_2^5)^*)$ forces every 5-variable cubic to restrict to quadratics on complementary hyperplanes, so $v = 6$ is the sharp onset of complete $\mathrm{AGL}(v, \mathbb{F}_2)$ flip-involution freedom.)*

---

### 2.3 Mask-Free `GF(2^m)` Reed-Solomon Yamakawa-Zhandry & Common-Isotropic Breaker (`rust/src/mq_yz.rs`)

- **Exact Dual GRS Berlekamp-Welch Decoder**: Constructs primal $[n, k]$ Reed-Solomon generator $G$, closed-form Lagrange dual multipliers $v_i = \prod_{j \ne i}(\alpha_i \oplus \alpha_j)^{-1}$ for $H$ ($H G^T = 0$), public polynomial-time YZ verifier `verify_codeword`, and monic Berlekamp-Welch decoding on $C^\perp$ correcting up to $\lfloor k / 2 \rfloor$ symbol errors.
- **`u64`-Packed Common-Isotropic-Subspace Linearizer (`O(n^2 N^2 / 64)`)**:
  * For degree-2 coordinate predicates $h_i : \mathbb{F}_{2^m} \to \mathbb{F}_2$ on $N = k m$ Boolean message bits, common isotropy $B^{(i)}|_W \equiv 0$ ($i = 0..n-1$) guarantees $\dim W \ge n$ whenever $N \ge n^2$.
  * At **`n = 10, k = 7, m = 16 -> N = 112 >= 100 = n^2`**, solves 10/10 random planted instances deterministically in **`0.543 ms` average** (`iso_dim >= 10`, all solutions certified by `verify_codeword`).
  * At **`n = 12, k = 8, m = 16 -> N = 128`**, affine coset shifts $u_0 \oplus W$ solve deterministically in **`0.836 ms`**.
  * **High-Degree `z^{2^m - 2}` Resistance**: Replacing quadratic predicates with degree-$(m - 1)$ Frobenius-inversion hashes $\mathrm{Tr}(\lambda_i (z \oplus s_i)^{2^m - 2})$ (`deg = 7` at $m = 8$; `deg = 15` at $m = 16, N = 112$) destroys subspace affinity (`truly_affine_on_subspace == false`) and yields **`0%` forged codewords**.

---

### 2.4 `m = 6` Cubic-Bent Walsh Discrepancy Scaling & `k`-Design Impostor Hierarchy (`rust/src/bent_impostor.rs`)

#### A. Exact & Empirical Cubic-Bent Walsh Discrepancies (`m = 2 -> 4 -> 6`)

For `GL(m, F_2)` + affine-masked Maiorana-McFarland bent pairs $(f, g_{\mathrm{YES}})$ on $m$ bits ($N = 2^m$, $2N$ truth-table coordinates), Parseval / Gowers $U^2$ flatness ($\|f_0\|_{U^2}^4 = 2^{-m}$ for **every** bent function of **any** algebraic degree) forces the exact non-degenerate second-derivative correlation $\alpha_m = \mathbb{E}_{u, v \text{ indep}, w}[(-1)^{D_u D_v f_0(w)}] = -\frac{1}{2^{m-1} - 1}$, yielding exact population discrepancies (verified to `1e-15` by exhaustive `u64`-bitplane scan over all `8` bent pairs at $m = 2$ and all `896` bent pairs at $m = 4$):

| $m$ | $N = 2^m$ | $2N$ Coords | $\binom{2N}{4}$ 4-Tuples | Exact $\Delta_1, \Delta_3$ | Exact $\Delta_2$ (Indep \| AntiDual) | Exact $\Delta_4$ (Indep \| AntiDual) | Empirical `u64` Scan Time (`K = 64` \| `K = 256`) |
|---:|---:|---:|---:|---:|---|---|---|
| **2** | 4 | 8 | `70` | `0` | **`1/2` (`0.5000`)** \| `1` (`1.0000`) | **`1` (`1.000000`)** \| `1` (`1.000000`) | — \| `0.18 ms` |
| **4** | 16 | 32 | `35,960` | `0` | **`1/4` (`0.2500`)** \| `1/2` (`0.5000`) | **`1/7` (`0.142857`)** \| `1/14` (`0.071429`) | — \| `0.45 ms` |
| **6** | 64 | **128** | **`10,668,000`** | `0` | **`1/8` (`0.1250`)** \| `1/4` (`0.2500`) | **`1/31` (`0.032258`)** \| `1/124` (`0.008065`) | **`5.42 ms`** \| **`24.50 ms`** |

- **Exact Asymptotic Scaling (`m = 2 -> 4 -> 6`)**:
  * $\Delta_2$ decays as $\Theta(2^{-m/2}) = \Theta(N^{-1/2})$ (`0.5 -> 0.25 -> 0.125` for independent NO; `1.0 -> 0.5 -> 0.25` for anti-dual NO).
  * $\Delta_4$ decays **quadratically faster** under independent NO as $\Delta_4^{\mathrm{indep}} = \frac{1}{2^{m-1} - 1} = \Theta(2^{-m}) = \Theta(N^{-1})$ (`1 -> 1/7 -> 1/31`, achieved on $(2, 2)$ resonant rectangles $\Delta x \cdot \Delta y = 0$), and as $\Delta_4^{\mathrm{anti}} = \frac{2}{2^{m/2}(2^{m-1}-1)} = \Theta(2^{-3m/2}) = \Theta(N^{-3/2})$ (`1 -> 1/14 -> 1/124`, achieved on $(3, 1)$ tuples since $G \mapsto -G$ cancels $(2, 2)$ identically).
  * At finite Monte Carlo sample size $K \in \{64, 256\}$, taking the raw maximum over all $10,668,000$ 4-tuples exhibits the expected sub-Gaussian extreme-value floor $\sim \sqrt{4 \ln\binom{128}{4} / K}$ (`1.375` at $K = 64$, dropping to `0.7188` at $K = 256$).

#### B. Exact `u128` / `Z[phi]` Frame Potentials for the `k`-Design Impostor Hierarchy

| Impostor Group $G \subset U(d)$ | Max Design $t$ | $F_1$ | $F_2$ | $F_3$ | $F_4$ | $F_5$ | $F_6$ | Snap Point vs. Haar $F_k(\mathrm{Haar}_{U(d)})$ |
|---|:---:|---:|---:|---:|---:|---:|---:|---|
| **Haar $U(d)$ ($d \ge 6$)** | $\infty$ | `1` | `2` | `6` | `24` | `120` | `720` | $k! = 1, 2, 6, 24, 120, 720$ |
| **Signed Permutations $B_8 \subset O(8)$** | **`1`** | **`1`** | **`4`** | `31` | `379` | `6,556` | `150,349` | Snaps at $k = 2$: **`4 > 2`** |
| **Metaplectic Qutrit $\mathrm{Cl}_m(3)$ ($r=6$)** | **`2`** | **`1`** | **`2`** | **`8`** | `80` | `2,240` | `183,680` | $\prod_{j=0}^{k-2}(3^j+1)$; snaps at $k = 3$: **`8 > 6`** |
| **Qubit Clifford $\mathrm{Cl}_n(2)$** | **`3`** | **`1`** | **`2`** | **`6`** | **`30`** | `270` | `4,590` | $\prod_{j=0}^{k-2}(2^j+1)$; snaps at $k = 4$: **`30 > 24`** |
| **Haar $SU(2)$ ($d = 2$, Catalan $C_k$)** | $\infty$ | `1` | `2` | `5` | `14` | `42` | `132` | $C_k = \frac{1}{k+1}\binom{2k}{k}$ (2-row Schur-Weyl) |
| **Binary Icosahedral $2I \subset SU(2)$ (raw)** | **`5`** | **`1`** | **`2`** | **`5`** | **`14`** | **`42`** | **`133`** | Matches $C_1..C_5$ identically; snaps at $k = 6$: **`133 > 132`** |
| **Binary Icosahedral $2I$ ($k! \cdot F_k / C_k$)** | **`5`** | **`1`** | **`2`** | **`6`** | **`24`** | **`120`** | **`7980/11`** | Matches $k!$ for $k = 1..5$; snaps at $k = 6$: **`725.4545 > 720`** |

*(Note on $2I \subset SU(2)$: In dimension $d = 2$, Young diagrams with $> 2$ rows vanish on $(\mathbb{C}^2)^{\otimes k}$, so the exact Haar frame potential on $U(2)/SU(2)$ is the Catalan number $C_k = 1, 2, 5, 14, 42, 132$ rather than $k!$. Summing $(|\mathrm{Tr}(q)|^2)^k \in \mathbb{Z}[\phi]$ across all 120 exact golden-field icosian unit quaternions gives exact integers $F_1..F_5(2I) = 1, 2, 5, 14, 42 = C_k$ — proving $2I$ is an exact unitary 5-design in $SU(2)$ — and $F_6(2I) = 133 = C_6 + 1$, corresponding to normalized symmetric-group index $6! \cdot \frac{133}{132} = \frac{7980}{11} > 720$.)*
