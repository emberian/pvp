# Dual-Layer Bridge: `PvPCore` ↔ `PaperLib`, `CslibFrontier`, & `Mathlib`

Companion Lean 4 package: `lean-bridge/` (`PvPBridge`, `9,290` lines across `15` Lean files = `14` modules + root `PvPBridge.lean`, Lean `v4.36.0`, `217` audited declarations in `BridgeAudit.lean`, `0` `sorryAx`, `0` `.megatheoremAx`, `0` `Lean.ofReduceBool`, `0` `PvPBridge` warnings across `10,003` build jobs).

---

## 1. Dual-Layer Architecture & Module-System Interop

`PvPCore` (`lean/`) provides a fast, zero-dependency constructive kernel (`~36s` cold build on a 32-core Linux x86_64 host) for exact algebraic arithmetic over $\mathbb{Z}[1/\sqrt{2}]$ (`Dyadic`, `DyadicQ`), $\mathbb{Z}[\varphi]$ (`ZPhi`), 2-wire catalytic commutator trees (`CatalyticMonogamy`), and exact space-collapse / $2I$ 5-design certificates (`ExactSpaceCollapse`).

`PvPBridge` (`lean-bridge/`) connects `PvPCore` directly to the upstream `PaperLib` (`google-deepmind/formal-papers` @ `v4.36.0`), `CslibFrontier`, `TauCeti`, and `Mathlib` ecosystem without adding any dependencies to `lean/`:

- **Zero-Warning Lean 4.36 `module` Boundary (`PvPBridge/MathlibExports.lean`, 21 lines)**:
  In Lean `v4.36.0`, `Mathlib` sets `experimental.module = true` in its package configuration, whereas `PvPCore`, `PaperLib`, and `CslibFrontier` compile with `experimental.module = false`. Importing `Mathlib.*` directly into a non-`module` file triggers Lake's module-boundary warning, while adding `module` at the top of a bridge file forbids importing non-`module` `PvPCore.*` targets. `PvPBridge/MathlibExports.lean` resolves this cleanly: it declares `module` and `public import`s the required `Mathlib` matrix, characteristic, golden-ratio, Chebyshev, and tactic modules, allowing downstream `PvPBridge` files (without `module`) to import `PvPCore.*`, `PaperLib.*`, `CslibFrontier.*`, and `PvPBridge.MathlibExports` simultaneously with **zero warnings**.
- **Shared Algebraic Bridge (`PvPBridge/RingBridge.lean`, 101 lines)**:
  Centralizes `commRingOfCommRingOps`, `commRingOpsOfCommRing`, `pvp_finSum_eq_univ_sum`, `pvp_natCast_eq_natCast`, and `instCharP2OfAddSelfZero`, eliminating duplicate `CommRing`, `finSum`, `natCast`, and `CharP _ 2` boilerplate across the bridge suite.
- **Lazy Artifact Cache Hydration & Build Timings (32-core Linux x86_64, Lean `v4.36.0`)**:
  - `PvPCore` (`../lean`) cold build: `36.18s`.
  - Prebuilt cache hydration (`fetch_lake_cache.sh --root .`): `4m20.16s` (`9,116` `Mathlib` artifacts unpacked; `33,901` `TauCeti` and `94,838` `PaperLib` artifacts registered lazily in Lake's cache without cold `Mathlib` compilation).

| File | Lines | Scope |
|---|---:|---|
| `lean-bridge/PvPBridge.lean` | 19 | Top-level umbrella module (`14` submodules) |
| `lean-bridge/PvPBridge/MathlibExports.lean` | 21 | `module` re-export shim for `Mathlib` matrices, `CharP`, `GoldenRatio`, `Chebyshev`, & tactics |
| `lean-bridge/PvPBridge/RingBridge.lean` | 101 | Shared `CommRingOps` ↔ `CommRing`, `finSum`, `natCast`, & `CharP _ 2` bridges |
| `lean-bridge/PvPBridge/DyadicCrtBQL.lean` | 579 | `ZSqrt2`/`DyadicQ` `CommRing`, $2\times 2$ matrix hom, bi-diagonal Cramer minors, Primorial CRT & `PromiseBQL` threshold |
| `lean-bridge/PvPBridge/CatalyticQuantumBridge.lean` | 321 | `BCKLS14` programs over `ZSqrt2`, total `ZSqrt2 → ℤ` register-splitting compiler, Hadamard $\pm 1$ eigenstates & `RealEncoding` |
| `lean-bridge/PvPBridge/BentDesignBridge.lean` | 437 | Universal bent directional-derivative Walsh laws (`∀ m : ℕ`), `ZPhi →+* ℝ` via `Real.goldenRatio`, and $2I$ character-histogram / design bridge |
| `lean-bridge/PvPBridge/KolmogorovEFIBridge.lean` | 506 | Poly-time Levin-$K^t$ conservation, Aaronson–Kuperberg `GapMKtP` pullback, & `DyadicQ` EFI matrix bridge |
| `lean-bridge/PvPBridge/NaturalProofsBridge.lean` | 350 | Diagonal phase-oracle pullback to `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural` |
| `lean-bridge/PvPBridge/QuantumMCSPBridge.lean` | 332 | Sparse quantum anticheckers (`#Y ≤ 16b`), `GapMCSP` magnification, & OPS19 majority sharpness |
| `lean-bridge/PvPBridge/QuantumWilliamsBridge.lean` | 787 | Real/Matrix Grover, `Cslib` `expLazyDiagonal` easy-witness & super-exhaustive budget, Tseitin 3-CNF, & `AGG+21` |
| `lean-bridge/PvPBridge/WhiteBoxForrelationBridge.lean` | 426 | `Cslib.Complexity` `PromiseProblem` & conditional `PromiseP` transfers for `WB-kForr` & `Gap-CubicPhase`, semantic folded `2`-Forrelation, & `MQCSP` evaluation |
| `lean-bridge/PvPBridge/HeavyTailQCLBridge.lean` | 540 | Mathlib `Polynomial.card_roots'` over `ℚ[X]`/`ℝ[X]`, complex Hilbert unitary EPR restoration, genuine `PaperLib` program lift, & symplectic density |
| `lean-bridge/PvPBridge/AdaptiveBQCLBridge.lean` | 3,566 | Complex SVD + Binomial–Chebyshev Szegedy walk $4^c$-canceling `DQC_{O(log n)}` bias gap & complex Shor–Jordan `DQC_k → DQC_1` trace bridge |
| `lean-bridge/PvPBridge/FrontierAssuranceBridge.lean` | 1,043 | `ExactRat ≃+*o ℚ`, `DyadicQ ↪+*o ℝ`, `ComplexPair ↪+* ℂ`, unified `FinChar2Field` (`GF(16)`/`GF(32)`), & `matDet = Matrix.det` |
| `lean-bridge/PvPBridge/BridgeAudit.lean` | 262 | Kernel `#print axioms` audit across `217` instances and theorems |
| **Total** | **9,290** | `0` errors, `0` `PvPBridge` warnings, `0` `sorryAx`, `0` `.megatheoremAx` |

---

## 2. Bridged Mathematical Results

### 2.1 `DyadicCrtBQL.lean`: Exact `ZSqrt2` Regular Representation, Bi-Diagonal Cramer Minors, & Primorial CRT (`PromiseBQL ⊆ PromiseCLP`)

1. **`CommRing` Instances & Faithful Embeddings (`PvPCore.ZSqrt2`, `PvPCore.DyadicQ`)**:
   - Defines `PvPCore.ZSqrt2` ($\mathbb{Z}[\sqrt{2}]$, elements $a + b\sqrt{2}$) with `PvPCore.ZSqrt2.instCommRing` and bridges `PvPCore.DyadicQ` ($\mathbb{Z}[1/\sqrt{2}]$ quotient) into Mathlib via `PvPCore.instCommRingDyadicQ`.
   - `zsqrt2ToDyadicQ : PvPCore.ZSqrt2 →+* PvPCore.DyadicQ` embeds $\mathbb{Z}[\sqrt{2}]$ injectively (`zsqrt2ToDyadicQ_injective`), with exact image characterized as the integral dyadics $\mathrm{sde} = 0$ (`range_zsqrt2ToDyadicQ_eq_isIntegral`).
   - `zsqrt2ToMat2 : PvPCore.ZSqrt2 →+* Matrix (Fin 2) (Fin 2) ℤ` realizes the faithful regular representation $a + b\sqrt{2} \mapsto \bigl(\begin{smallmatrix} a & 2b \\ b & a \end{smallmatrix}\bigr)$, satisfying `zsqrt2ToMat2_injective`, `det_zsqrt2ToMat2 : (zsqrt2ToMat2 z).det = z.norm` ($a^2 - 2b^2$), and `trace_zsqrt2ToMat2 : (zsqrt2ToMat2 z).trace = 2 * z.a`.
2. **$(T + 1)$-Step Block Lower Bi-Diagonal Cramer Minor Identity**:
   - For any commutative ring $R$, finite state index $\iota$, and gate sequence $M : \mathrm{Fin}\,T \to \mathrm{Matrix}\,\iota\,\iota\,R$, `bqlHistoryMat M` constructs the $(T+1)\times(T+1)$ block lower bi-diagonal Feynman-clock matrix $L$ with $I$ on diagonal $(t, t)$ and $-M_t$ on subdiagonal $(t+1, t)$, paired with the explicit lower-triangular path-product matrix `bqlHistoryInv M` having $(s, r)$-block $M_{s-1}\cdots M_r$ for $r \le s$.
   - Proves `bqlHistoryMat_mul_inv` ($L L^{-1} = 1$), `bqlHistoryInv_mul_mat` ($L^{-1} L = 1$), `det_bqlHistoryMat` ($\det L = 1$, via lexicographic reindexing of $L^{\mathsf{T}}$ to an upper-triangular matrix with unit diagonal), and `adjugate_bqlHistoryMat` ($\operatorname{adj}(L) = L^{-1}$).
   - Concludes `stepProd_eq_bqlHistoryMat_adjugate` and the flattened $(N-1)\times(N-1)$ signed submatrix determinant formula `stepProd_eq_signed_submatrix_det`:
     $$(M_{T-1}\cdots M_0)_{u, v} = (-1)^{j + i} \det\bigl(A_{\hat{\jmath}, \hat{\imath}}\bigr), \qquad N = (T + 1)(d + 1).$$
3. **Signed Primorial CRT Reconstruction & `PromiseBQL` Integer Gap**:
   - `signed_minor_primorial_crt_exact` connects signed bounded integer minors $|m| < B$ ($8B \le 2^K$) via the non-negative shift $S = m + B$ directly to `PaperLib.Nat.two_pow_le_prod_primesUpTo`, `PaperLib.Ring.crtQuotient_nat_exact`, and `PaperLib.Ring.crtReconstruct_mod_two_pow`, recovering both the exact Chiu–Davida–Litow quotient $K_{\mathrm{quot}}$ and $m$ exactly over primes $q_k \le \max(25000, 4K + 4)$.
   - `promiseBQL_acceptance_threshold_iff` proves that for $T$-pair integer-scaled circuits with amplitudes $\psi_x = v_x / 2^T$ ($v : \iota \to \mathbb{Z}$), $\sum_{x \in \mathrm{Acc}} \psi_x^2 = S_{\mathrm{acc}} / 4^T$ ($S_{\mathrm{acc}} = \sum_{x \in \mathrm{Acc}} v_x^2 \in \mathbb{Z}$) reduces the $[2/3, 1/3]$ `PromiseBQL` promise gap to the exact integer inequalities $2 \cdot 4^T \le 3 S_{\mathrm{acc}}$ vs. $3 S_{\mathrm{acc}} \le 4^T$.

### 2.2 `CatalyticQuantumBridge.lean`: `BCKLS14` Register Programs over `ZSqrt2` & Quantum Catalyst Eigenstates

1. **Transparent `BCKLS14` Register Programs over $\mathbb{Z}[\sqrt{2}]$**:
   - Instantiates `PaperLib.Computability.Complexity.Catalytic.Program` directly over `PvPCore.ZSqrt2` (inheriting `Program.exec_inv_left/right`), and constructs an explicit 8-instruction Ben-Or–Cleve bilinear commutator program `zsqrt2BilinearCommProg c` proved to transparently compute $c \cdot (x_0 x_1)$ over `ZSqrt2` (`zsqrt2BilinearCommProg_computes`).
2. **Total Quadratic-Extension Register-Splitting Compiler ($\mathbb{Z}[\sqrt{2}] \to \mathbb{Z}$ on $\rho \times \mathrm{Fin}\,2$)**:
   - `compileZSqrt2Program : Program ZSqrt2 ι ρ → Program ℤ (ι × Fin 2) (ρ × Fin 2)` compiles **all four** `PaperLib` transparent instruction constructors (`addConst`, `addReg`, `addInput`, and bilinear `addMul`, expanding $(a_j + b_j\sqrt{2})(a_k + b_k\sqrt{2}) = (a_j a_k + 2 b_j b_k) + (a_j b_k + b_j a_k)\sqrt{2}$ into `5` integer `addMul` steps) without restricting instruction forms.
   - `exec_compileZSqrt2Program` proves exact step-by-step commutativity with `splitZSqrt2Vec`, and `compileZSqrt2Program_preserves_catalytic_restoration` proves that for **every** arbitrary integer catalyst state $\sigma : \rho \times \mathrm{Fin}\,2 \to \mathbb{Z}$, $(o, 0)$ receives $\sigma(o, 0) + (f(x)).a$, $(o, 1)$ receives $\sigma(o, 1) + (f(x)).b$, and every auxiliary register $(r, b)$ ($r \ne o$) is restored identically to $\sigma(r, b)$.
3. **Hadamard Catalyst Spectral Pair, `RealEncoding`, & Direct Theorem Audits**:
   - Constructs the normalized orthogonal partner `antiCatalystQubit` ($H|\mathrm{cat}_\perp\rangle = -|\mathrm{cat}_\perp\rangle$) to `PaperLib.Computability.Quantum.catalystQubit` ($H|\mathrm{cat}\rangle = +|\mathrm{cat}\rangle$), proving unit norm (`norm_antiCatalystQubit`), $-1$-eigenvalue (`eval_hadamard_antiCatalystQubit`), and complex Hilbert-space orthogonality $\langle \mathrm{cat}, \mathrm{cat}_\perp \rangle_{\mathbb{C}} = 0$ (`catalystQubit_spectral_orthogonality`).
   - `hadamard_placedGate_realSimulates` proves single-qubit Hadamard self-simulation under `CslibFrontier`'s Bernstein–Vazirani/Aharonov `Circuit.RealSimulates`.
   - `BridgeAudit.lean` directly audits Kitaev's 4-wire controlled-Hadamard theorem (`PaperLib.Computability.Quantum.eval_controlledGateCodes`) alongside `PvPCore.CatalyticMonogamy`'s 2-wire `AND`/`OR` commutator trees (`chAndTree_correct`, `chAndTree_restores_catalyst`, `chOrTree_restores_catalyst`) and classical $S_4$ barrier (`no_s4_classical_2wire_catalytic_and`).

### 2.3 `BentDesignBridge.lean`: Universal Bent Hyperplane Law on `PaperLib.BooleanFunction` & `ZPhi` $2I$ Character-Histogram Bridge

1. **Universal Directional-Derivative Walsh Hyperplane & Wiener–Khinchin Laws (`∀ m : ℕ`)**:
   - Bridges `PvPCore.vecXor`, `PvPCore.finXor`, and `PvPCore.bitVecDot` (`PvPCore/F2.lean`) to `PaperLib`'s `BooleanFunction.boolFunEquivZMod2` and `BooleanFunction.firstDeriv` (`boolEquivZMod2_finXor`, `boolEquivZMod2_bitVecDot`, `bitVecDot_eq_true_iff_dotProduct_eq_one`, `boolFunEquivZMod2_vecXor`, `boolDirDeriv_toZMod2_eq_firstDeriv`).
   - `walshHadamardTransform_boolDirDeriv_eq_zero_of_bitVecDot`: for **every** $m : \mathbb{N}$, **every** $f : (\mathrm{Fin}\,m \to \mathrm{Bool}) \to \mathrm{Bool}$, and **every** $z, \omega$ with $\mathrm{bitVecDot}\,z\,\omega = \mathrm{true}$ ($z \cdot \omega = 1 \pmod 2$), $\mathcal{W}(D_z f)(\omega) = 0$.
   - `isBentFunction_iff_forall_ne_zero_walshHadamardTransform_boolDirDeriv_zero`: for **every** $m : \mathbb{N}$, `BooleanFunction.IsBentFunction f` holds if and only if $\mathcal{W}(D_z f)(0) = 0$ for all nonzero $z \ne 0$ (proved via `PaperLib`'s Plancherel identity `sum_walshHadamardInt_mul` and shift character sum `sum_zmod2SignInt_dotProduct`).
   - `bent_boolDirDeriv_walsh_vanishes_hyperplane_and_zero` combines both vanishings cleanly for any bent Boolean function.
2. **Faithful Golden-Ratio Embedding `zphiToReal : PvPCore.ZPhi →+* ℝ` & $2I$ Character-Histogram / Unitary Design Bridge**:
   - Registers `PvPCore.instCommRingZPhi : CommRing PvPCore.ZPhi` via `RingBridge.commRingOfCommRingOps` and constructs `zphiToReal : PvPCore.ZPhi →+* ℝ` sending $\langle a, b\rangle \mapsto a + b \cdot \mathrm{Real.goldenRatio}$ (using Mathlib's `Real.goldenRatio_sq`), proving injectivity (`zphiToReal_injective`) directly from `PvPCore.ZPhi.int_sq_eq_five_mul_sq`.
   - `twoICharHistogram_real_moments` embeds `PvPCore.twoICharHistogramZPhi_moments` into $\mathbb{R}$, certifying $\frac{1}{60}\mathrm{zphiToReal}(\mathrm{twoICharHistogramZPhi}\,k) = 1, 2, 5, 14, 42$ for $k = 1..5$ and $133 > 132$ at $k = 6$, while `BridgeAudit.lean` directly audits `Matrix.haarFramePotential_le_unitaryFramePotential` and `Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign`.
   - `unitaryEnsemble_is_5design_not_6design_of_twoICharHistogram` proves conditionally that any finite unitary ensemble $S \subseteq U(2)$ whose `Matrix.unitaryFramePotential k S` equals `zphiToReal (twoICharHistogramZPhi k) / 60` against Catalan Haar moments is an exact unitary $k$-design for $k = 1..5$ and strictly fails `Matrix.IsUnitaryDesign 6 S`.

---

## 3. Kernel Axiom Audit (`BridgeAudit.lean`)

Every declaration audited in `PvPBridge/BridgeAudit.lean` (`217` `#print axioms` checks across Modules 0–11) depends exclusively on subsets of Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, **zero** `.megatheoremAx` dependencies, and **zero** `PvPBridge` compiler warnings.
