# Dual-Layer Bridge: `PvPCore` ↔ `PaperLib`, `CslibFrontier`, & `Mathlib`

Companion Lean 4 package: `lean-bridge/` (`PvPBridge`, `1,589` lines across `6` Lean files, Lean `v4.36.0`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms, `0` warnings).

---

## 1. Dual-Layer Architecture & Module-System Interop

`PvPCore` (`lean/`) provides a fast, zero-dependency constructive kernel (`~36s` cold build on a 32-core Linux x86_64 host) for exact algebraic arithmetic over $\mathbb{Z}[1/\sqrt{2}]$ (`Dyadic`, `DyadicQ`), $\mathbb{Z}[\varphi]$ (`ZPhi`), 2-wire catalytic commutator trees (`CatalyticMonogamy`), and exact space-collapse / $2I$ 5-design certificates (`ExactSpaceCollapse`).

`PvPBridge` (`lean-bridge/`) connects `PvPCore` directly to the upstream `PaperLib` (`google-deepmind/formal-papers` @ `v4.36.0`), `CslibFrontier`, `TauCeti`, and `Mathlib` ecosystem without adding any dependencies to `lean/`:

- **Zero-Warning Lean 4.36 `module` Boundary (`PvPBridge/MathlibExports.lean`, 18 lines)**:
  In Lean `v4.36.0`, `Mathlib` sets `experimental.module = true` in its package configuration, whereas `PvPCore`, `PaperLib`, and `CslibFrontier` compile with `experimental.module = false`. Importing `Mathlib.*` directly into a non-`module` file triggers Lake's module-boundary warning, while adding `module` at the top of a bridge file forbids importing non-`module` `PvPCore.*` targets. `PvPBridge/MathlibExports.lean` resolves this cleanly: it declares `module` and `public import`s the required `Mathlib` matrix and tactic modules, allowing downstream `PvPBridge` files (without `module`) to import `PvPCore.*`, `PaperLib.*`, `CslibFrontier.*`, and `PvPBridge.MathlibExports` simultaneously with **zero warnings**.
- **Lazy Artifact Cache Hydration & Build Timings (32-core Linux x86_64, Lean `v4.36.0`)**:
  - `PvPCore` (`../lean`) cold build: `36.18s`.
  - Prebuilt cache hydration (`fetch_lake_cache.sh --root .`): `4m20.16s` (`9,116` `Mathlib` artifacts unpacked; `33,901` `TauCeti` and `94,838` `PaperLib` artifacts registered lazily in Lake's cache without cold `Mathlib` compilation).
  - Clean full-package `PvPBridge` build (all `6` `PvPBridge` modules from scratch against warm upstream `.olean`s): **`~15.4s`** (`MathlibExports` `0.95s`, `BentDesignBridge` `2.9s`, `CatalyticQuantumBridge` `3.3s`, `DyadicCrtBQL` `3.7s`, `BridgeAudit` `2.4s`, `PvPBridge` `2.4s`).

| File | Lines | Scope |
|---|---:|---|
| `lean-bridge/PvPBridge.lean` | 10 | Top-level umbrella module |
| `lean-bridge/PvPBridge/MathlibExports.lean` | 18 | `module` re-export shim for `Mathlib` matrices & tactics |
| `lean-bridge/PvPBridge/DyadicCrtBQL.lean` | 647 | `ZSqrt2`/`DyadicQ` `CommRing`, $2\times 2$ matrix hom, bi-diagonal Cramer minors, Primorial CRT & `PromiseBQL` threshold |
| `lean-bridge/PvPBridge/CatalyticQuantumBridge.lean` | 381 | `BCKLS14` programs over `ZSqrt2`, total `ZSqrt2 → ℤ` register-splitting compiler, Hadamard $\pm 1$ eigenstates & `RealEncoding` |
| `lean-bridge/PvPBridge/BentDesignBridge.lean` | 480 | Universal bent directional-derivative Walsh laws (`∀ m : ℕ`), `ZPhi →+* ℝ`, and $2I$ 5-design Catalan bridge |
| `lean-bridge/PvPBridge/BridgeAudit.lean` | 53 | Kernel `#print axioms` audit across `36` flagship instances and theorems |
| **Total** | **1,589** | `0` errors, `0` warnings, `0` `sorry` |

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
   - Instantiates `PaperLib.Computability.Catalytic.Program` directly over `PvPCore.ZSqrt2`, establishing syntactic invertibility (`zsqrt2_program_exec_inv_left`, `zsqrt2_program_exec_inv_right`), state-space permutation (`zsqrt2ProgramPerm`), and an explicit 8-instruction Ben-Or–Cleve bilinear commutator program `zsqrt2BilinearCommProg c` proved to transparently compute $c \cdot (x_0 x_1)$ over `ZSqrt2` (`zsqrt2BilinearCommProg_computes`).
2. **Total Quadratic-Extension Register-Splitting Compiler ($\mathbb{Z}[\sqrt{2}] \to \mathbb{Z}$ on $\rho \times \mathrm{Fin}\,2$)**:
   - `compileZSqrt2Program : Program ZSqrt2 ι ρ → Program ℤ (ι × Fin 2) (ρ × Fin 2)` compiles **all four** `PaperLib` transparent instruction constructors (`addConst`, `addReg`, `addInput`, and bilinear `addMul`, expanding $(a_j + b_j\sqrt{2})(a_k + b_k\sqrt{2}) = (a_j a_k + 2 b_j b_k) + (a_j b_k + b_j a_k)\sqrt{2}$ into `5` integer `addMul` steps) without restricting instruction forms.
   - `exec_compileZSqrt2Program` proves exact step-by-step commutativity with `splitZSqrt2Vec`, and `compileZSqrt2Program_preserves_catalytic_restoration` proves that for **every** arbitrary integer catalyst state $\sigma : \rho \times \mathrm{Fin}\,2 \to \mathbb{Z}$, $(o, 0)$ receives $\sigma(o, 0) + (f(x)).a$, $(o, 1)$ receives $\sigma(o, 1) + (f(x)).b$, and every auxiliary register $(r, b)$ ($r \ne o$) is restored identically to $\sigma(r, b)$.
3. **Hadamard Catalyst Spectral Pair, `RealEncoding`, & 2-Wire Commutator Contrast**:
   - Constructs the normalized orthogonal partner `antiCatalystQubit` ($H|\mathrm{cat}_\perp\rangle = -|\mathrm{cat}_\perp\rangle$) to `PaperLib.Computability.Quantum.catalystQubit` ($H|\mathrm{cat}\rangle = +|\mathrm{cat}\rangle$), proving unit norm (`norm_antiCatalystQubit`), $-1$-eigenvalue (`eval_hadamard_antiCatalystQubit`), and complex Hilbert-space orthogonality $\langle \mathrm{cat}, \mathrm{cat}_\perp \rangle_{\mathbb{C}} = 0$ (`catalystQubit_spectral_orthogonality`).
   - `hadamard_placedGate_realSimulates` proves single-qubit Hadamard self-simulation under `CslibFrontier`'s Bernstein–Vazirani/Aharonov `Circuit.RealSimulates`.
   - `kitaev_eigenstate_vs_pvpcore_commutator_catalysis` juxtaposes Kitaev's 4-wire eigenstate-specific controlled-Hadamard circuit (`eval_controlledGateCodes`) against `PvPCore.CatalyticMonogamy`'s 2-wire basis-universal `IsScalarCatalytic4` `AND`/`OR` commutator trees (`chAndTree_correct`, `chAndTree_restores_catalyst`, `chOrTree_restores_catalyst`) and classical 2-wire $S_4$ impossibility (`no_s4_classical_2wire_catalytic_and`).

### 2.3 `BentDesignBridge.lean`: Universal Bent Hyperplane Law on `PaperLib.BooleanFunction` & `ZPhi` $2I$ 5-Design Bridge

1. **Universal Directional-Derivative Walsh Hyperplane & Wiener–Khinchin Laws (`∀ m : ℕ`)**:
   - Bridges `PvPCore.xorVec`, `PvPCore.boolParity`, and `PvPCore.dotBool` to `PaperLib`'s `BooleanFunction.boolFunEquivZMod2` and `BooleanFunction.firstDeriv` (`dotBool_eq_true_iff_dotProduct_eq_one`, `boolDirDeriv_toZMod2_eq_firstDeriv`).
   - `walshHadamardTransform_boolDirDeriv_eq_zero_of_dotBool`: for **every** $m : \mathbb{N}$, **every** $f : (\mathrm{Fin}\,m \to \mathrm{Bool}) \to \mathrm{Bool}$, and **every** $z, \omega$ with $\mathrm{dotBool}\,z\,\omega = \mathrm{true}$ ($z \cdot \omega = 1 \pmod 2$), $\mathcal{W}(D_z f)(\omega) = 0$.
   - `isBentFunction_iff_forall_ne_zero_walshHadamardTransform_boolDirDeriv_zero`: for **every** $m : \mathbb{N}$, `BooleanFunction.IsBentFunction f` holds if and only if $\mathcal{W}(D_z f)(0) = 0$ for all nonzero $z \ne 0$ (proved via `PaperLib`'s Plancherel identity `sum_walshHadamardInt_mul` and shift character sum `sum_zmod2SignInt_dotProduct`).
   - `bent_boolDirDeriv_walsh_vanishes_hyperplane_and_zero` combines both vanishings cleanly for any bent Boolean function.
2. **Faithful Golden-Ratio Embedding `zphiToReal : PvPCore.ZPhi →+* ℝ` & $2I$ Unitary 5-Design Dichotomy**:
   - Registers `PvPCore.instCommRingZPhi : CommRing PvPCore.ZPhi` and constructs `zphiToReal : PvPCore.ZPhi →+* ℝ` sending $\langle a, b\rangle \mapsto a + b \cdot \frac{1 + \sqrt{5}}{2}$ (`goldenRatioReal_sq : φ^2 = φ + 1`), proving injectivity (`zphiToReal_injective`) directly from `PvPCore.ZPhi.int_sq_eq_five_mul_sq`.
   - `twoI_real_catalan_moments_and_design_bridge` embeds `PvPCore.twoI_exact_5design_and_k6_snap_zphi` into $\mathbb{R}$, certifying $\frac{1}{60}\mathrm{zphiToReal}(\mathrm{twoIFrameSumZPhi}\,k) = 1, 2, 5, 14, 42$ for $k = 1..5$ and $133 > 132$ at $k = 6$ alongside `Matrix.haarFramePotential_le_unitaryFramePotential` and `Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign`.
   - `twoI_ensemble_is_5design_not_6design` proves that any finite unitary ensemble $S \subseteq U(2)$ realizing those frame potentials against the Catalan Haar moments is an exact unitary $k$-design for $k = 1, 2, 3, 4, 5$ and strictly fails `Matrix.IsUnitaryDesign 6 S`.

---

## 3. Kernel Axiom Audit (`BridgeAudit.lean`)

Every declaration audited in `PvPBridge/BridgeAudit.lean` (`36` `#print axioms` checks) depends exclusively on subsets of Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorryAx`, **zero** `Lean.ofReduceBool`, and **zero** `.megatheoremAx` dependencies:

- **Constructive / Choice-Free (`[propext]` or `[propext, Quot.sound]`)**:
  `PvPCore.ZSqrt2.instCommRing`, `PvPCore.instCommRingDyadicQ`, `PvPCore.instCommRingZPhi`, `zsqrt2ToDyadicQ_injective`, `range_zsqrt2ToDyadicQ_eq_isIntegral`.
- **Standard Mathlib / Real & Complex Analysis (`[propext, Classical.choice, Quot.sound]`)**:
  All remaining `31` matrix-adjugate, primorial-CRT, catalytic-compilation, quantum-eigenstate, Boolean-bent, and unitary-design bridge theorems.
