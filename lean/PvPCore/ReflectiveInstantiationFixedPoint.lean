/-
  PvPCore/ReflectiveInstantiationFixedPoint.lean
  Exact constructive mechanization (100% Classical.choice-free, zero `sorryAx`,
  zero `Lean.ofReduceBool`) of:

  1. Exact Algebraic Weinberg-Witten (1980) Selection Rule over any commutative ring
     with `1/2` and `sqrt(2)` (instantiated concretely on `DyadicQ` and `ComplexPair DyadicQ`
     as well as the quadratic extension `wwr_ZSqrt2 R`):
     - Exact 45-degree Lorentz rotation `R_45` preserving Minkowski metric `eta = diag(1,-1,-1,-1)`,
       with `det(R_45) = 1`, fixing the opposite brick-wall null pair `p = (E,0,0,E)`,
       `p' = (E,0,0,-E)` whose sum `p + p'` is timelike (`eta(p+p', p+p') = 4 E^2`).
     - Part A (Conserved Vector Current `J^mu`): exact cubic vector annihilator
       `(R_45 - I)(R_45^2 - sqrt(2) R_45 + I) v = 0`, vanishing of `|h| >= 1` vector currents
       (`h = 1` at 90 deg, `h = 2` at 45 deg, `h = 3/2` over `ComplexPair`), contrasted with
       explicit nonzero conserved transverse `h = ±1/2` and `h = 0` witnesses.
     - Part B (Conserved Stress-Energy Tensor `T^{mu nu}`): exact 5th-degree rank-2 tensor
       annihilator `(L - I)(L^2 + I)(L^2 - sqrt(2) L + I)(M) = 0` for `L(M) = R_45 M R_45^T`;
       survival of explicit symmetric `eta`-traceless `(p, p')`-transverse spin-1 photon
       polarizations `M_+`, `M_x` (`L^2(M) = -M` and complex eigenstate `L(M_+ - i M_x) = i(M_+ - i M_x)`);
       and identical vanishing of spin-2 (`L(M) = -M`) and spin-3/2 stress-energy tensors across
       all 16 entries.

  2. Linearized Graviton Gauge Quotient & Transverse-Traceless (`TT`) Polarization Threshold `d >= 3`:
     - On `(d + 1)`-dimensional Minkowski space with null wavevector `k = (1, 0, ..., 0, 1)`,
       symmetric metric perturbations `h_{mu nu}`, pure linearized diffeomorphisms
       `(delta_xi)_{mu nu} = k_mu xi_nu + k_nu xi_mu`, de Donder harmonic condition
       `k^mu (h_{mu nu} - (1/2) eta_{mu nu} tr_eta(h)) = 0`, and radiation-gauge reduction
       via residual lightcone gauge `k . xi = 0`.
     - Universal exact gauge-quotient decomposition `h = embedTT(h_perp) + delta_xi` with
       unique traceless symmetric transverse block `h_perp` and unique gauge vector `xi`.
     - Zero propagating gravitons in `d = 1` (`1+1D`) and `d = 2` (`2+1D`): every harmonic
       perturbation is pure gauge `delta_xi`.
     - Exact two-polarization completeness and linear independence in `d = 3` (`3+1D`):
       `h = c_+ E_+ + c_x E_x + delta_xi` uniquely, with `c_+ E_+ + c_x E_x in im delta <=> c_+ = c_x = 0`.
     - General `d >= 2` explicit basis of `(d - 1) x (d - 1)` symmetric traceless matrices
       of exact cardinality `(d + 1)(d - 2) / 2 = d(d - 1)/2 - 1`, proved linearly independent
       and spanning over any `CommRingOps R`.

  3. Resolution of Open Problem U1 (Unscreenable Positive-Mass ADM Monopole vs.
     Arbitrary-Order Static Multipole Degeneracy via Hypercube Parity):
     - Positive baryon mass `m_B > 0` makes total ADM mass strictly unscreenable (`M_ADM > 0`)
       and enforces boundary ADM Gauss-flux distinguishability between distinct mass sectors.
     - Explicit 3D tetrahedral 4-baryon dual-rail qubit (`T_+` vs `T_-`): identical monopole
       `4 m_B`, identical zero dipole, identical zero traceless `3 x 3` gravitational quadrupole
       tensor `Q_{ij}(T_+) = Q_{ij}(T_-) = 0`, separating first at octupole `l = 3` (`±4 m_B`).
     - General `k`-cube parity multipole cancellation theorem: for ANY `k >= 1`, ANY affine-linear
       embedding `L : (Fin k -> R) -> (Fin 3 -> R)`, and ANY 3D multivariate polynomial observable
       `P(x_1, x_2, x_3)` of total degree `< k`, the `2^{k-1}` even-parity and `2^{k-1}` odd-parity
       positive-mass baryons yield identical expectation values, with sharpness at degree `k`.

  4. Holographic Dimension-Preserving Loop `(-1) + (+1) = 0`, Sub-Horizon Reflective
     Well-Foundedness, & Fivefold `d = 3` Uniqueness:
     - Dimensional-bookkeeping loop `emergentBulkDim (skinDim d) = d` paired with Part 2's
       graviton threshold `ttDim d > 0` (`wwr_holographic_dimension_fixed_point`).
     - Under 2D surface cooling cap `r_next^3 <= C * R^2` (`R > C >= 1`), `r_next < R` strictly
       (thermodynamic Breuer/Lawvere non-self-containment), any discrete reflective tower strictly
       descends and terminates in finitely many levels (halving above `8 C`), instantiated
       concretely on a 3D cubic lattice ball (`N_bulk(r) = r^3`, `Area(∂B_R) = 6 R^2`, explicit
       cooling constant `C = 6 * C_cool`, plus unconditional maximal-tower witness
       `wwr_maximalCubicTower_terminates`), while arbitrarily large 3D sub-volumes embed cleanly
       inside sufficiently larger radii.
     - Exact radial wave-equation / Liouville-Darboux algebra over any `CommRingOps R`:
       fraction-free outgoing spherical-wave transport-plus-tail decomposition
       (`wwr_outgoing_wave_transport_tail_decomp`), Liouville-Darboux centrifugal conjugation
       (`wwr_liouville_darboux_conjugation`), derivation-backed doubled-Euler eigenfunction laws
       (`WwrRadialDeriv`, `wwr_doubledEuler_second_deriv`, `wwr_halfInt_outgoing_wave_tail_exact`),
       even-dimension integer-Laurent transport obstruction (`wwr_laurent_transport_forces_odd_dim`,
       `wwr_even_dim_no_laurent_transport_free`), and the universal wake coefficient
       `(d - 1)(d - 3)` (`wwr_radialWaveResidual_eq`, `wwr_radialWaveResidual_zero_iff`),
       selecting `d = 3` uniquely on a non-degenerate angular sphere `S^{d - 1}` (`d >= 2`) in
       `wwr_sharpHuygensLightcone_iff_d3`.
     - Fivefold `d = 3` singleton theorem: propagating bulk gravitons (`ttDim d > 0`),
       UV-renormalizable Yang-Mills (`2 [g_YM] = 3 - d >= 0`, derived from the canonical mass
       dimensions of the `(d + 1)`-dimensional action `int d^{d+1}x Tr(F F)`), Ehrenfest stable
       inverse-flux orbits (`4 - d > 0`), the homological Poincare-Peierls window imported from
       `HomologicalCatalyticWindow` (unbounded Ising surface tension on `T_l^d` together with a
       syndrome-barrier-2 logical path for every cubical `(d, k)` toric code), and distortionless
       Liouville-Darboux sharp Huygens spherical-wave propagation on a non-degenerate sphere
       (`wwr_sharpHuygensLightcone`) hold simultaneously iff `d = 3`, with separation witnesses at
       `d = 1, 2, 4, 5`.
-/

import PvPCore.MetaCAPP
import PvPCore.BaryonicPhysicsBounds
import PvPCore.HomologicalCatalyticWindow
import PvPCore.FinProd

namespace PvPCore

open CommRingOps

/-! ### Part 0: Algebraic Primitives — `Fin` Eliminators, `wwr_ZSqrt2`, `DyadicQ` Realization, & Matrix Helpers -/

private theorem wwr_fin4_val_0 : (0 : Fin 4).val = 0 := rfl
private theorem wwr_fin4_val_1 : (1 : Fin 4).val = 1 := rfl
private theorem wwr_fin4_val_2 : (2 : Fin 4).val = 2 := rfl
private theorem wwr_fin4_val_3 : (3 : Fin 4).val = 3 := rfl
attribute [local simp] wwr_fin4_val_0 wwr_fin4_val_1 wwr_fin4_val_2 wwr_fin4_val_3

section WWRFoundations

/-- Constructive 2-way case split on `Fin 2`. -/
theorem wwr_fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1

/-- Constructive 3-way case split on `Fin 3`. -/
theorem wwr_fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Constructive 4-way case split on `Fin 4`. -/
theorem wwr_fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem wwr_finSum_2 {R : Type} [CommRingOps R] (f : Fin 2 → R) :
    finSum f = f 0 + f 1 := by
  simp only [finSum]
  change (0 + f 0) + f 1 = f 0 + f 1
  rw [zero_add]

theorem wwr_finSum_3 {R : Type} [CommRingOps R] (f : Fin 3 → R) :
    finSum f = f 0 + f 1 + f 2 := by
  simp only [finSum]
  change ((0 + f 0) + f 1) + f 2 = f 0 + f 1 + f 2
  rw [zero_add]

theorem wwr_finSum_4 {R : Type} [CommRingOps R] (f : Fin 4 → R) :
    finSum f = f 0 + f 1 + f 2 + f 3 := by
  simp only [finSum]
  change (((0 + f 0) + f 1) + f 2) + f 3 = f 0 + f 1 + f 2 + f 3
  rw [zero_add]

/-- Concrete `1/2` in `DyadicQ`. -/
def wwr_dyadicQ_inv2 : DyadicQ := DyadicQ.mk Dyadic.half

/-- Concrete `sqrt(2)` in `DyadicQ`. -/
def wwr_dyadicQ_sqrt2 : DyadicQ := DyadicQ.mk Dyadic.sqrt2

/-- Concrete `1/sqrt(2) = sqrt(2)/2` in `DyadicQ`. -/
def wwr_dyadicQ_invSqrt2 : DyadicQ := DyadicQ.mk Dyadic.invSqrt2

theorem wwr_dyadicQ_inv2_spec : wwr_dyadicQ_inv2 + wwr_dyadicQ_inv2 = 1 := by
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  decide

theorem wwr_dyadicQ_two_mul_inv2 : (1 + 1 : DyadicQ) * wwr_dyadicQ_inv2 = 1 := by
  rw [right_distrib, one_mul, wwr_dyadicQ_inv2_spec]

theorem wwr_dyadicQ_sqrt2_sq : wwr_dyadicQ_sqrt2 * wwr_dyadicQ_sqrt2 = 1 + 1 := by
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  decide

theorem wwr_dyadicQ_invSqrt2_eq :
    wwr_dyadicQ_sqrt2 * wwr_dyadicQ_inv2 = wwr_dyadicQ_invSqrt2 := by
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  decide

theorem wwr_dyadicQ_one_ne_zero : (1 : DyadicQ) ≠ 0 := by
  intro h
  have hq := (DyadicQ.mk_eq_mk_iff _ _).mp h
  exact absurd hq (by decide)

/-- The quadratic ring extension `R[sqrt(2)]`, representing `re + sq2 * sqrt(2)`. -/
structure wwr_ZSqrt2 (R : Type) where
  re : R
  sq2 : R
  deriving Repr, DecidableEq

@[ext] theorem wwr_ZSqrt2.ext {R : Type} {x y : wwr_ZSqrt2 R}
    (hre : x.re = y.re) (hsq : x.sq2 = y.sq2) : x = y := by
  cases x; cases y; cases hre; cases hsq; rfl

section ZSqrt2Ring

variable {R : Type} [CommRingOps R]

instance : Zero (wwr_ZSqrt2 R) := ⟨⟨0, 0⟩⟩
instance : One (wwr_ZSqrt2 R) := ⟨⟨1, 0⟩⟩
instance : Add (wwr_ZSqrt2 R) := ⟨fun x y => ⟨x.re + y.re, x.sq2 + y.sq2⟩⟩
instance : Neg (wwr_ZSqrt2 R) := ⟨fun x => ⟨-x.re, -x.sq2⟩⟩
instance : Sub (wwr_ZSqrt2 R) := ⟨fun x y => ⟨x.re - y.re, x.sq2 - y.sq2⟩⟩
instance : Mul (wwr_ZSqrt2 R) :=
  ⟨fun x y => ⟨x.re * y.re + (1 + 1) * x.sq2 * y.sq2, x.re * y.sq2 + x.sq2 * y.re⟩⟩

@[simp] theorem wwr_ZSqrt2_zero_re : (0 : wwr_ZSqrt2 R).re = 0 := rfl
@[simp] theorem wwr_ZSqrt2_zero_sq2 : (0 : wwr_ZSqrt2 R).sq2 = 0 := rfl
@[simp] theorem wwr_ZSqrt2_one_re : (1 : wwr_ZSqrt2 R).re = 1 := rfl
@[simp] theorem wwr_ZSqrt2_one_sq2 : (1 : wwr_ZSqrt2 R).sq2 = 0 := rfl
@[simp] theorem wwr_ZSqrt2_add_re (x y : wwr_ZSqrt2 R) : (x + y).re = x.re + y.re := rfl
@[simp] theorem wwr_ZSqrt2_add_sq2 (x y : wwr_ZSqrt2 R) : (x + y).sq2 = x.sq2 + y.sq2 := rfl
@[simp] theorem wwr_ZSqrt2_neg_re (x : wwr_ZSqrt2 R) : (-x).re = -x.re := rfl
@[simp] theorem wwr_ZSqrt2_neg_sq2 (x : wwr_ZSqrt2 R) : (-x).sq2 = -x.sq2 := rfl
@[simp] theorem wwr_ZSqrt2_sub_re (x y : wwr_ZSqrt2 R) : (x - y).re = x.re - y.re := rfl
@[simp] theorem wwr_ZSqrt2_sub_sq2 (x y : wwr_ZSqrt2 R) : (x - y).sq2 = x.sq2 - y.sq2 := rfl
@[simp] theorem wwr_ZSqrt2_mul_re (x y : wwr_ZSqrt2 R) :
    (x * y).re = x.re * y.re + (1 + 1) * x.sq2 * y.sq2 := rfl
@[simp] theorem wwr_ZSqrt2_mul_sq2 (x y : wwr_ZSqrt2 R) :
    (x * y).sq2 = x.re * y.sq2 + x.sq2 * y.re := rfl

instance wwr_ZSqrt2_instCommRingOps : CommRingOps (wwr_ZSqrt2 R) where
  add_comm _ _ := by ext_ring
  add_assoc _ _ _ := by ext_ring
  zero_add _ := by ext_ring
  add_neg _ := by ext_ring
  sub_eq_add_neg _ _ := by ext_ring
  mul_comm _ _ := by ext_ring
  mul_assoc _ _ _ := by ext_ring
  one_mul _ := by ext_ring
  left_distrib _ _ _ := by ext_ring

/-- Canonical `sqrt(2)` element inside `wwr_ZSqrt2 R`. -/
def wwr_ZSqrt2_s2 : wwr_ZSqrt2 R := ⟨0, 1⟩

/-- Canonical ring embedding `R -> wwr_ZSqrt2 R`. -/
def wwr_ZSqrt2_ofBase (r : R) : wwr_ZSqrt2 R := ⟨r, 0⟩

theorem wwr_ZSqrt2_s2_sq :
    (wwr_ZSqrt2_s2 (R := R)) * wwr_ZSqrt2_s2 = 1 + 1 := by
  ext <;> simp [wwr_ZSqrt2_s2] <;> poly_ring_r

theorem wwr_ZSqrt2_inv2_spec {inv2 : R} (h2 : inv2 + inv2 = 1) :
    wwr_ZSqrt2_ofBase inv2 + wwr_ZSqrt2_ofBase inv2 = (1 : wwr_ZSqrt2 R) := by
  ext
  · simpa [wwr_ZSqrt2_ofBase] using h2
  · simp [wwr_ZSqrt2_ofBase]; poly_ring_r

end ZSqrt2Ring

/-- Matrix-vector product `(A v)_i = sum_j A_{i j} v_j` over any `CommRingOps R`. -/
abbrev wwr_matVec := @rectMatVec

/-- Vector addition. -/
def wwr_vecAdd {n : Nat} {R : Type} [Add R] (u v : Fin n → R) : Fin n → R :=
  fun i => u i + v i

/-- Vector subtraction. -/
def wwr_vecSub {n : Nat} {R : Type} [Sub R] (u v : Fin n → R) : Fin n → R :=
  fun i => u i - v i

/-- Vector negation. -/
def wwr_vecNeg {n : Nat} {R : Type} [Neg R] (v : Fin n → R) : Fin n → R :=
  fun i => -(v i)

/-- Scalar-vector multiplication. -/
def wwr_vecScale {n : Nat} {R : Type} [Mul R] (c : R) (v : Fin n → R) : Fin n → R :=
  fun i => c * v i

/-- Zero vector. -/
def wwr_vecZero (n : Nat) {R : Type} [Zero R] : Fin n → R :=
  fun _ => 0

section MatrixVecAlgebra

variable {R : Type} [CommRingOps R]

theorem wwr_matVec_assoc {a b c : Nat} (A : Mat a b R) (B : Mat b c R) (v : Fin c → R) :
    wwr_matVec (matMul A B) v = wwr_matVec A (wwr_matVec B v) :=
  rectMatVec_matMul A B v

theorem wwr_matVec_id {n : Nat} (v : Fin n → R) :
    wwr_matVec (matId n) v = v :=
  rectMatVec_id v

theorem wwr_matVec_zero_mat {m n : Nat} (v : Fin n → R) :
    wwr_matVec (matZero m n) v = wwr_vecZero m :=
  rectMatVec_zero_left v

theorem wwr_matVec_add_left {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    wwr_matVec (matAdd A B) v = wwr_vecAdd (wwr_matVec A v) (wwr_matVec B v) :=
  rectMatVec_add_left A B v

theorem wwr_matVec_sub_left {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    wwr_matVec (matSub A B) v = wwr_vecSub (wwr_matVec A v) (wwr_matVec B v) := by
  funext i
  simp only [rectMatVec, matSub, wwr_vecSub]
  rw [← finSum_sub]
  exact finSum_congr (fun j => sub_mul _ _ _)

theorem wwr_matVec_scale_left {m n : Nat} (c : R) (A : Mat m n R) (v : Fin n → R) :
    wwr_matVec (matScale c A) v = wwr_vecScale c (wwr_matVec A v) := by
  funext i
  simp only [rectMatVec, matScale, wwr_vecScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc _ _ _)

theorem wwr_matVec_scale_right {m n : Nat} (c : R) (A : Mat m n R) (v : Fin n → R) :
    wwr_matVec A (wwr_vecScale c v) = wwr_vecScale c (wwr_matVec A v) :=
  rectMatVec_scale_right A c v

theorem wwr_matMul_neg_left {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  rw [← finSum_neg]
  exact finSum_congr (fun l => neg_mul _ _)

theorem wwr_matMul_neg_right {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg]
  rw [← finSum_neg]
  exact finSum_congr (fun l => mul_neg _ _)

theorem wwr_matScale_mul {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j; exact (mul_assoc a b (A i j)).symm

theorem wwr_matScale_one {m n : Nat} (A : Mat m n R) :
    matScale (1 : R) A = A := by
  funext i j; exact one_mul (A i j)

theorem wwr_matScale_zero {m n : Nat} (c : R) :
    matScale c (matZero m n) = matZero m n := by
  funext i j; exact mul_zero c

theorem wwr_matAdd_zero_right {m n : Nat} (A : Mat m n R) :
    matAdd A (matZero m n) = A := by
  funext i j; exact add_zero (A i j)

theorem wwr_matAdd_comm {m n : Nat} (A B : Mat m n R) :
    matAdd A B = matAdd B A := by
  funext i j; exact add_comm (A i j) (B i j)

theorem wwr_matScale_add {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matAdd A B) = matAdd (matScale c A) (matScale c B) := by
  funext i j; exact left_distrib c (A i j) (B i j)

theorem wwr_matScale_sub {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matSub A B) = matSub (matScale c A) (matScale c B) := by
  funext i j; exact mul_sub c (A i j) (B i j)

theorem wwr_matScale_neg {m n : Nat} (c : R) (A : Mat m n R) :
    matScale c (matNeg A) = matNeg (matScale c A) := by
  funext i j; exact mul_neg c (A i j)

/-- Explicit 3x3 determinant expansion via `matDet_two`. -/
theorem wwr_matDet_three (M : Mat 3 3 R) :
    matDet M =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  conv => lhs; unfold matDet
  rw [wwr_finSum_3, matDet_two, matDet_two, matDet_two]
  have ha0 : (altSign (0 : Fin 3).val : R) = 1 := rfl
  have ha1 : (altSign (1 : Fin 3).val : R) = -1 := rfl
  have ha2 : (altSign (2 : Fin 3).val : R) = 1 := rfl
  have e000 : eraseRowCol M 0 0 0 0 = M 1 1 := rfl
  have e001 : eraseRowCol M 0 0 0 1 = M 1 2 := rfl
  have e010 : eraseRowCol M 0 0 1 0 = M 2 1 := rfl
  have e011 : eraseRowCol M 0 0 1 1 = M 2 2 := rfl
  have e100 : eraseRowCol M 0 1 0 0 = M 1 0 := rfl
  have e101 : eraseRowCol M 0 1 0 1 = M 1 2 := rfl
  have e110 : eraseRowCol M 0 1 1 0 = M 2 0 := rfl
  have e111 : eraseRowCol M 0 1 1 1 = M 2 2 := rfl
  have e200 : eraseRowCol M 0 2 0 0 = M 1 0 := rfl
  have e201 : eraseRowCol M 0 2 0 1 = M 1 1 := rfl
  have e210 : eraseRowCol M 0 2 1 0 = M 2 0 := rfl
  have e211 : eraseRowCol M 0 2 1 1 = M 2 1 := rfl
  simp only [ha0, ha1, ha2, e000, e001, e010, e011, e100, e101, e110, e111, e200, e201, e210, e211]
  poly_ring_r

end MatrixVecAlgebra

end WWRFoundations

/-! ### Part 1: Exact Algebraic Weinberg-Witten (1980) Selection Rule (`h = 1` Survival vs. `h = 2` No-Go) -/

section WeinbergWitten

variable {R : Type} [CommRingOps R]

/-- `(d + 1)`-dimensional mostly-minus Minkowski metric `eta = diag(+1, -1, ..., -1)`. -/
def wwr_minkowskiEta (d : Nat) : Mat (d + 1) (d + 1) R :=
  fun i j => if i = j then (if i.val = 0 then 1 else -1) else 0

/-- 3+1D Minkowski metric `eta_4 = diag(1, -1, -1, -1)`. -/
abbrev wwr_eta4 : Mat 4 4 R := wwr_minkowskiEta 3

/-- Minkowski inner product `u^T eta v` on `(d + 1)`-dimensional spacetime. -/
def wwr_minkowskiDot {d : Nat} (u v : Fin (d + 1) → R) : R :=
  finSum (fun i : Fin (d + 1) => (if i.val = 0 then 1 else -1) * u i * v i)

/-- Exact 45-degree spatial rotation around the `z`-axis in `3+1D`:
    `diag(1, [[c, -c], [c, c]], 1)` where `c = sqrt(2) * inv2`. -/
def wwr_R45 (inv2 s2 : R) : Mat 4 4 R :=
  let c := s2 * inv2
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => c
    | 1, 2 => -c
    | 2, 1 => c
    | 2, 2 => c
    | 3, 3 => 1
    | _, _ => 0

/-- Exact 90-degree spatial rotation around the `z`-axis (`R_45^2`). -/
def wwr_R90 : Mat 4 4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 2 => -1
    | 2, 1 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Opposite brick-wall null 4-momentum `p(E) = (E, 0, 0, E)`. -/
def wwr_brickWallP (E : R) : Fin 4 → R :=
  fun i => match i.val with | 0 => E | 3 => E | _ => 0

/-- Opposite brick-wall null 4-momentum `p'(E) = (E, 0, 0, -E)`. -/
def wwr_brickWallP' (E : R) : Fin 4 → R :=
  fun i => match i.val with | 0 => E | 3 => -E | _ => 0

/-- Helper identities for `c = s2 * inv2` when `inv2 + inv2 = 1` and `s2 * s2 = 1 + 1`. -/
theorem wwr_halfSqrt2_identities {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    (s2 * inv2) * (s2 * inv2) = inv2 ∧
    (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) = 1 ∧
    s2 * (s2 * inv2) = 1 ∧
    (s2 * inv2) + (s2 * inv2) = s2 := by
  have h1 : (s2 * inv2) * (s2 * inv2) = inv2 := by
    calc (s2 * inv2) * (s2 * inv2)
        = (s2 * s2) * (inv2 * inv2) := by poly_ring_r
      _ = (1 + 1) * (inv2 * inv2) := by rw [hs2]
      _ = (inv2 + inv2) * inv2 := by poly_ring_r
      _ = 1 * inv2 := by rw [h2]
      _ = inv2 := one_mul inv2
  have h2sq : (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) = 1 := by
    rw [h1, h2]
  have h3 : s2 * (s2 * inv2) = 1 := by
    calc s2 * (s2 * inv2)
        = (s2 * s2) * inv2 := by poly_ring_r
      _ = (1 + 1) * inv2 := by rw [hs2]
      _ = inv2 + inv2 := by poly_ring_r
      _ = 1 := h2
  have h4 : (s2 * inv2) + (s2 * inv2) = s2 := by
    calc (s2 * inv2) + (s2 * inv2)
        = s2 * (inv2 + inv2) := by poly_ring_r
      _ = s2 * 1 := by rw [h2]
      _ = s2 := mul_one s2
  exact ⟨h1, h2sq, h3, h4⟩

/-- `R_45` is orthogonal: `R_45^T R_45 = I_4`. -/
theorem wwr_R45_orth_left {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matMul (transpose (wwr_R45 inv2 s2)) (wwr_R45 inv2 s2) = matId 4 := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, transpose, matId, wwr_R45, wwr_finSum_4] <;>
    first | poly_ring_r | (calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
                               _ = 1 := hc2)

/-- `R_45` is orthogonal on the right: `R_45 R_45^T = I_4`. -/
theorem wwr_R45_orth_right {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matMul (wwr_R45 inv2 s2) (transpose (wwr_R45 inv2 s2)) = matId 4 := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, transpose, matId, wwr_R45, wwr_finSum_4] <;>
    first | poly_ring_r | (calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
                               _ = 1 := hc2)

/-- **Lorentz Invariance (`wwr_R45_preserves_minkowski`)**:
    `R_45^T eta R_45 = eta` over any commutative ring with `inv2` and `sqrt(2)`. -/
theorem wwr_R45_preserves_minkowski {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matMul (matMul (transpose (wwr_R45 inv2 s2)) wwr_eta4) (wwr_R45 inv2 s2) = wwr_eta4 := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, transpose, wwr_minkowskiEta, wwr_R45, wwr_finSum_4] <;>
    first
    | poly_ring_r
    | (calc _ = -((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) := by poly_ring_r
            _ = -1 := by rw [hc2])

/-- **Proper Lorentz Rotation (`wwr_R45_det_one`)**: `det(R_45) = 1`. -/
theorem wwr_R45_det_one {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matDet (wwr_R45 inv2 s2) = 1 := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  conv => lhs; unfold matDet
  rw [wwr_finSum_4]
  have h00 : wwr_R45 inv2 s2 0 0 = 1 := rfl
  have h01 : wwr_R45 inv2 s2 0 1 = 0 := rfl
  have h02 : wwr_R45 inv2 s2 0 2 = 0 := rfl
  have h03 : wwr_R45 inv2 s2 0 3 = 0 := rfl
  have ha0 : (altSign (0 : Fin 4).val : R) = 1 := rfl
  rw [h00, h01, h02, h03, ha0, wwr_matDet_three]
  have m00 : eraseRowCol (wwr_R45 inv2 s2) 0 0 0 0 = s2 * inv2 := rfl
  have m01 : eraseRowCol (wwr_R45 inv2 s2) 0 0 0 1 = -(s2 * inv2) := rfl
  have m02 : eraseRowCol (wwr_R45 inv2 s2) 0 0 0 2 = 0 := rfl
  have m10 : eraseRowCol (wwr_R45 inv2 s2) 0 0 1 0 = s2 * inv2 := rfl
  have m11 : eraseRowCol (wwr_R45 inv2 s2) 0 0 1 1 = s2 * inv2 := rfl
  have m12 : eraseRowCol (wwr_R45 inv2 s2) 0 0 1 2 = 0 := rfl
  have m20 : eraseRowCol (wwr_R45 inv2 s2) 0 0 2 0 = 0 := rfl
  have m21 : eraseRowCol (wwr_R45 inv2 s2) 0 0 2 1 = 0 := rfl
  have m22 : eraseRowCol (wwr_R45 inv2 s2) 0 0 2 2 = 1 := rfl
  rw [m00, m01, m02, m10, m11, m12, m20, m21, m22]
  calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
       _ = 1 := hc2

/-- Exact square identity: `R_45^2 = R_90`. -/
theorem wwr_R45_sq_eq_R90 {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2) = wwr_R90 := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, wwr_R45, wwr_R90, wwr_finSum_4] <;>
    first
    | poly_ring_r
    | (calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
            _ = 1 := hc2)
    | (calc _ = -((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) := by poly_ring_r
            _ = -1 := by rw [hc2])

/-- **Brick-Wall Null Pair Kinematics (`wwr_R45_fixes_brickwall_null_pair`)**:
    For opposite massless 4-momenta `p = (E, 0, 0, E)` and `p' = (E, 0, 0, -E)`:
    1. `eta(p, p) = 0` and `eta(p', p') = 0` (both lightlike),
    2. `eta(p + p', p + p') = 4 E^2` (timelike momentum sum),
    3. `R_45 p = p` and `R_45 p' = p'` (both fixed by `z`-axis little-group rotations). -/
theorem wwr_R45_fixes_brickwall_null_pair (inv2 s2 E : R) :
    wwr_minkowskiDot (wwr_brickWallP E) (wwr_brickWallP E) = 0 ∧
    wwr_minkowskiDot (wwr_brickWallP' E) (wwr_brickWallP' E) = 0 ∧
    wwr_minkowskiDot (wwr_vecAdd (wwr_brickWallP E) (wwr_brickWallP' E))
                     (wwr_vecAdd (wwr_brickWallP E) (wwr_brickWallP' E)) = natCast 4 * (E * E) ∧
    wwr_matVec (wwr_R45 inv2 s2) (wwr_brickWallP E) = wwr_brickWallP E ∧
    wwr_matVec (wwr_R45 inv2 s2) (wwr_brickWallP' E) = wwr_brickWallP' E := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [wwr_minkowskiDot, wwr_finSum_4, wwr_brickWallP]; poly_ring_r
  · simp [wwr_minkowskiDot, wwr_finSum_4, wwr_brickWallP']; poly_ring_r
  · simp [wwr_minkowskiDot, wwr_finSum_4, wwr_vecAdd, wwr_brickWallP, wwr_brickWallP']
    poly_ring_r
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, wwr_finSum_4, wwr_R45, wwr_brickWallP]; poly_ring_r)
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, wwr_finSum_4, wwr_R45, wwr_brickWallP']; poly_ring_r)

/-! #### Weinberg-Witten Part A: Vector Annihilator, Spin-1 & Spin-2 Current Vanishing, & Spin-1/2 Survival -/

/-- Exact matrix minimal polynomial of `R_45`: `(R_45 - I)(R_45^2 - sqrt(2) R_45 + I) = 0`. -/
theorem wwr_R45_mat_annihilator {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    matMul (matSub (wwr_R45 inv2 s2) (matId 4))
           (matAdd (matSub (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2))
                           (matScale s2 (wwr_R45 inv2 s2)))
                   (matId 4)) = matZero 4 4 := by
  rw [wwr_R45_sq_eq_R90 h2 hs2]
  obtain ⟨_, _, hs2c, _⟩ := wwr_halfSqrt2_identities h2 hs2
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [matMul, matSub, matAdd, matScale, matId, matZero, wwr_R45, wwr_R90, wwr_finSum_4] <;>
    first
    | poly_ring_r
    | (rw [hs2c]; poly_ring_r)
    | (have hm : s2 * -(s2 * inv2) = -1 := by rw [mul_neg, hs2c]
       rw [hs2c, hm]; poly_ring_r)

/-- **Exact Vector Annihilator (`wwr_R45_vec_annihilator`)**:
    `(R_45 - I)(R_45^2 - sqrt(2) R_45 + I) v = 0` for every 4-vector `v : Fin 4 -> R`. -/
theorem wwr_R45_vec_annihilator {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) (v : Fin 4 → R) :
    wwr_matVec (matSub (wwr_R45 inv2 s2) (matId 4))
      (wwr_matVec (matAdd (matSub (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2))
                                  (matScale s2 (wwr_R45 inv2 s2)))
                          (matId 4)) v) = wwr_vecZero 4 := by
  rw [← wwr_matVec_assoc, wwr_R45_mat_annihilator h2 hs2, wwr_matVec_zero_mat]

/-- **Weinberg-Witten Part A for Helicity `h = 1` (`wwr_weinberg_witten_spin1_current_zero`)**:
    For a massless spin-1 particle in the brick-wall frame, 90-degree rotation `R_45^2` acts as
    `e^{2 i (1) (pi/2)} = -1`, so `R_45^2 J = -J`, forcing `J = 0` identically. -/
theorem wwr_weinberg_witten_spin1_current_zero {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1)
    (J : Fin 4 → R)
    (hRot : wwr_matVec (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2)) J = wwr_vecNeg J) :
    J = wwr_vecZero 4 := by
  rw [wwr_R45_sq_eq_R90 h2 hs2] at hRot
  have h0 : J 0 = -(J 0) := by
    have := congrFun hRot 0
    simp only [rectMatVec, wwr_finSum_4, wwr_R90, wwr_vecNeg] at this
    calc J 0 = 1 * J 0 + 0 * J 1 + 0 * J 2 + 0 * J 3 := by poly_ring_r
         _ = -(J 0) := this
  have h1 : -(J 2) = -(J 1) := by
    have := congrFun hRot 1
    simp only [rectMatVec, wwr_finSum_4, wwr_R90, wwr_vecNeg] at this
    calc -(J 2) = 0 * J 0 + 0 * J 1 + -1 * J 2 + 0 * J 3 := by poly_ring_r
         _ = -(J 1) := this
  have h2e : J 1 = -(J 2) := by
    have := congrFun hRot 2
    simp only [rectMatVec, wwr_finSum_4, wwr_R90, wwr_vecNeg] at this
    calc J 1 = 0 * J 0 + 1 * J 1 + 0 * J 2 + 0 * J 3 := by poly_ring_r
         _ = -(J 2) := this
  have h3 : J 3 = -(J 3) := by
    have := congrFun hRot 3
    simp only [rectMatVec, wwr_finSum_4, wwr_R90, wwr_vecNeg] at this
    calc J 3 = 0 * J 0 + 0 * J 1 + 0 * J 2 + 1 * J 3 := by poly_ring_r
         _ = -(J 3) := this
  have hcancel : ∀ x : R, x = -x → x = 0 := fun x hx => by
    calc x = (inv2 + inv2) * x := by rw [h2, one_mul]
         _ = inv2 * (x + x) := by poly_ring_r
         _ = inv2 * (x + -x) := by conv => lhs; arg 2; arg 2; rw [hx]
         _ = 0 := by poly_ring_r
  have hz0 : J 0 = 0 := hcancel (J 0) h0
  have hz3 : J 3 = 0 := hcancel (J 3) h3
  have hz1 : J 1 = 0 := hcancel (J 1) (h2e.trans h1)
  have hz2 : J 2 = 0 := by
    have := neg_inj h1
    rw [this, hz1]
  funext i; revert i
  exact wwr_fin4_cases hz0 hz1 hz2 hz3

/-- **Weinberg-Witten Part A for Helicity `h = 2` (`wwr_weinberg_witten_spin2_current_zero`)**:
    For `h = 2`, 45-degree rotation `R_45` acts as `e^{2 i (2)(pi/4)} = -1`, so `R_45 J = -J`.
    Plugging into `wwr_R45_vec_annihilator` gives `-2 (2 + sqrt(2)) J = 0`, forcing `J = 0`. -/
theorem wwr_weinberg_witten_spin2_current_zero {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1)
    (J : Fin 4 → R)
    (hRot : wwr_matVec (wwr_R45 inv2 s2) J = wwr_vecNeg J) :
    J = wwr_vecZero 4 := by
  have hSq : wwr_matVec (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2)) J = J := by
    rw [wwr_matVec_assoc, hRot]
    have hNeg : wwr_vecNeg J = wwr_vecScale (-1 : R) J := by
      funext i; simp only [wwr_vecNeg, wwr_vecScale]; poly_ring_r
    rw [hNeg, wwr_matVec_scale_right, hRot]
    funext i; simp only [wwr_vecScale, wwr_vecNeg]; poly_ring_r
  have hAnn := wwr_R45_vec_annihilator h2 hs2 J
  have hInner :
      wwr_matVec (matAdd (matSub (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2))
                                 (matScale s2 (wwr_R45 inv2 s2)))
                         (matId 4)) J =
      wwr_vecScale (1 + 1 + s2) J := by
    rw [wwr_matVec_add_left, wwr_matVec_sub_left, hSq, wwr_matVec_scale_left, hRot, wwr_matVec_id]
    funext i
    simp only [wwr_vecAdd, wwr_vecSub, wwr_vecScale, wwr_vecNeg]
    poly_ring_r
  rw [hInner, wwr_matVec_sub_left, wwr_matVec_scale_right, hRot, wwr_matVec_id] at hAnn
  funext i
  have hi := congrFun hAnn i
  simp only [wwr_vecSub, wwr_vecScale, wwr_vecNeg, wwr_vecZero] at hi
  have hFactor : -(1 + 1) * (1 + 1 + s2) * J i = 0 := by
    calc -(1 + 1) * (1 + 1 + s2) * J i
        = (1 + 1 + s2) * -(J i) - (1 + 1 + s2) * J i := by poly_ring_r
      _ = 0 := hi
  have hUnit : (-(1 + 1 - s2) * (inv2 * inv2)) * (-(1 + 1) * (1 + 1 + s2)) = 1 := by
    calc (-(1 + 1 - s2) * (inv2 * inv2)) * (-(1 + 1) * (1 + 1 + s2))
        = (1 + 1) * ((1 + 1) * (1 + 1) - s2 * s2) * (inv2 * inv2) := by poly_ring_r
      _ = (1 + 1) * ((1 + 1) * (1 + 1) - (1 + 1)) * (inv2 * inv2) := by rw [hs2]
      _ = (inv2 + inv2) * (inv2 + inv2) := by poly_ring_r
      _ = 1 * 1 := by rw [h2]
      _ = 1 := one_mul 1
  calc J i = 1 * J i := (one_mul _).symm
       _ = (-(1 + 1 - s2) * (inv2 * inv2)) * (-(1 + 1) * (1 + 1 + s2) * J i) := by
           rw [← mul_assoc, hUnit]
       _ = (-(1 + 1 - s2) * (inv2 * inv2)) * 0 := by rw [hFactor]
       _ = 0 := mul_zero _

/-- Explicit complex transverse helicity `h = +1/2` vector current witness `(0, 1, -i, 0)`
    over `ComplexPair R`. -/
def wwr_spinHalfCurrent : Fin 4 → ComplexPair R :=
  fun i => match i.val with
    | 1 => 1
    | 2 => ⟨0, -1⟩
    | _ => 0

/-- Exact 8th root of unity `e^{i pi / 4} = (sqrt(2)/2)(1 + i)` in `ComplexPair R`. -/
def wwr_omega8 (inv2 s2 : R) : ComplexPair R :=
  ⟨s2 * inv2, s2 * inv2⟩

/-- **Spin-1/2 Current Survival (`wwr_spin_half_current_permitted`)**:
    For `h = 1/2` (`2h = 1`), the explicit current `J_{1/2} = (0, 1, -i, 0)` over `ComplexPair R`
    is nonzero (whenever `1 != 0`), conserved/transverse to both brick-wall momenta `p(E)` and `p'(E)`,
    and transforms with the exact brick-wall helicity eigenvalue `R_45 J_{1/2} = e^{i pi/4} J_{1/2}`. -/
theorem wwr_spin_half_current_permitted {inv2 s2 : R}
    (h1ne0 : (1 : R) ≠ 0) (E : R) :
    wwr_spinHalfCurrent (R := R) ≠ wwr_vecZero 4 ∧
    wwr_matVec (wwr_R45 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2))
               (wwr_spinHalfCurrent (R := R)) =
      wwr_vecScale (wwr_omega8 inv2 s2) (wwr_spinHalfCurrent (R := R)) ∧
    wwr_minkowskiDot (wwr_brickWallP (ComplexPair.ofReal E)) (wwr_spinHalfCurrent (R := R)) = 0 ∧
    wwr_minkowskiDot (wwr_brickWallP' (ComplexPair.ofReal E)) (wwr_spinHalfCurrent (R := R)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg ComplexPair.re (congrFun h 1)
    exact h1ne0 h1
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, wwr_finSum_4, wwr_R45, wwr_spinHalfCurrent, wwr_vecScale, wwr_omega8]
       ext <;> simp <;> poly_ring_r)
  · simp [wwr_minkowskiDot, wwr_finSum_4, wwr_brickWallP, wwr_spinHalfCurrent]
    ext <;> simp <;> poly_ring_r
  · simp [wwr_minkowskiDot, wwr_finSum_4, wwr_brickWallP', wwr_spinHalfCurrent]
    ext <;> simp <;> poly_ring_r

/-! #### Weinberg-Witten Part B: Rank-2 Lorentz Action, 5th-Degree Annihilator, Spin-1 Survival vs. Spin-2 Vanishing -/

/-- Rank-2 Lorentz rotation action `L(M) = R_45 M R_45^T` on `4 x 4` stress-energy tensors. -/
def wwr_L (inv2 s2 : R) (M : Mat 4 4 R) : Mat 4 4 R :=
  matMul (matMul (wwr_R45 inv2 s2) M) (transpose (wwr_R45 inv2 s2))

/-- First operator factor `(L - I)(M)`. -/
def wwr_L_op1 (inv2 s2 : R) (M : Mat 4 4 R) : Mat 4 4 R :=
  matSub (wwr_L inv2 s2 M) M

/-- Second operator factor `(L^2 + I)(M)`. -/
def wwr_L_op2 (inv2 s2 : R) (M : Mat 4 4 R) : Mat 4 4 R :=
  matAdd (wwr_L inv2 s2 (wwr_L inv2 s2 M)) M

/-- Third operator factor `(L^2 - sqrt(2) L + I)(M)`. -/
def wwr_L_op3 (inv2 s2 : R) (M : Mat 4 4 R) : Mat 4 4 R :=
  matAdd (matSub (wwr_L inv2 s2 (wwr_L inv2 s2 M)) (matScale s2 (wwr_L inv2 s2 M))) M

/-- Linearity of `wwr_L` under addition, subtraction, negation, and scaling. -/
theorem wwr_L_add (inv2 s2 : R) (A B : Mat 4 4 R) :
    wwr_L inv2 s2 (matAdd A B) = matAdd (wwr_L inv2 s2 A) (wwr_L inv2 s2 B) := by
  unfold wwr_L
  rw [matMul_add_right, matMul_add_left]

theorem wwr_L_sub (inv2 s2 : R) (A B : Mat 4 4 R) :
    wwr_L inv2 s2 (matSub A B) = matSub (wwr_L inv2 s2 A) (wwr_L inv2 s2 B) := by
  unfold wwr_L
  rw [matMul_sub_right, matMul_sub_left]

theorem wwr_L_neg (inv2 s2 : R) (A : Mat 4 4 R) :
    wwr_L inv2 s2 (matNeg A) = matNeg (wwr_L inv2 s2 A) := by
  unfold wwr_L
  rw [wwr_matMul_neg_right, wwr_matMul_neg_left]

theorem wwr_L_scale (inv2 s2 c : R) (A : Mat 4 4 R) :
    wwr_L inv2 s2 (matScale c A) = matScale c (wwr_L inv2 s2 A) := by
  unfold wwr_L
  rw [matMul_scale_right, matMul_scale_left]

/-- Exact 90-degree square of the tensor action: `L^2(M) = R_90 M R_90^T`. -/
theorem wwr_L_sq_eq_R90 {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) (M : Mat 4 4 R) :
    wwr_L inv2 s2 (wwr_L inv2 s2 M) = matMul (matMul wwr_R90 M) (transpose wwr_R90) := by
  unfold wwr_L
  have hT : matMul (transpose (wwr_R45 inv2 s2)) (transpose (wwr_R45 inv2 s2)) =
      transpose wwr_R90 := by
    rw [← transpose_matMul, wwr_R45_sq_eq_R90 h2 hs2]
  calc matMul (matMul (wwr_R45 inv2 s2) (matMul (matMul (wwr_R45 inv2 s2) M)
         (transpose (wwr_R45 inv2 s2)))) (transpose (wwr_R45 inv2 s2))
      = matMul (matMul (matMul (wwr_R45 inv2 s2) (wwr_R45 inv2 s2)) M)
               (matMul (transpose (wwr_R45 inv2 s2)) (transpose (wwr_R45 inv2 s2))) := by
          simp only [matMul_assoc]
    _ = matMul (matMul wwr_R90 M) (transpose wwr_R90) := by
          rw [wwr_R45_sq_eq_R90 h2 hs2, hT]

/-- Block predicate: cross-entries between `{0, 3}` and `{1, 2}` vanish. -/
def wwr_isBlockDiag4 (A : Mat 4 4 R) : Prop :=
  A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 1 3 = 0 ∧
  A 2 0 = 0 ∧ A 2 3 = 0 ∧ A 3 1 = 0 ∧ A 3 2 = 0

/-- Step 1 of the 5th-degree annihilator: `(L^2 - sqrt(2) L + I)(M)` kills all 8 cross-block
    entries between `{0, 3}` and `{1, 2}` (the spin-1 vector-like subspace). -/
private theorem wwr_L_op3_kills_cross_blocks {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) (M : Mat 4 4 R) :
    wwr_isBlockDiag4 (wwr_L_op3 inv2 s2 M) := by
  obtain ⟨_, _, hs2c, _⟩ := wwr_halfSqrt2_identities h2 hs2
  unfold wwr_isBlockDiag4 wwr_L_op3
  rw [wwr_L_sq_eq_R90 h2 hs2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 0 1 + (s2 * (s2 * inv2) - 1) * M 0 2 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 0 2 + (1 - s2 * (s2 * inv2)) * M 0 1 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 1 0 + (s2 * (s2 * inv2) - 1) * M 2 0 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 1 3 + (s2 * (s2 * inv2) - 1) * M 2 3 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 2 0 + (1 - s2 * (s2 * inv2)) * M 1 0 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 2 3 + (1 - s2 * (s2 * inv2)) * M 1 3 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 3 1 + (s2 * (s2 * inv2) - 1) * M 3 2 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r
  · simp [matAdd, matSub, matScale, wwr_L, matMul, transpose, wwr_R45, wwr_R90, wwr_finSum_4]
    calc _ = (1 - s2 * (s2 * inv2)) * M 3 2 + (1 - s2 * (s2 * inv2)) * M 3 1 := by poly_ring_r
         _ = 0 := by rw [hs2c]; poly_ring_r

/-- Step 2 of the 5th-degree annihilator: on any cross-block-zero matrix `A`,
    `(L^2 + I)(A)` is invariant under `L` (reducing `{1, 2}` to the `SO(2)`-invariant span
    of `I_2` and `J_2`, and fixing `{0, 3}` identically). -/
private theorem wwr_L_fixes_op2_of_blockDiag {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) {A : Mat 4 4 R}
    (hA : wwr_isBlockDiag4 A) :
    wwr_L inv2 s2 (wwr_L_op2 inv2 s2 A) = wwr_L_op2 inv2 s2 A := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  rcases hA with ⟨h01, h02, h10, h13, h20, h23, h31, h32⟩
  unfold wwr_L_op2
  rw [wwr_L_sq_eq_R90 h2 hs2]
  let B : Mat 4 4 R := matAdd (matMul (matMul wwr_R90 A) (transpose wwr_R90)) A
  change wwr_L inv2 s2 B = B
  have hB01 : B 0 1 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h01, h02]; poly_ring_r
  have hB02 : B 0 2 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h01, h02]; poly_ring_r
  have hB10 : B 1 0 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h10, h20]; poly_ring_r
  have hB13 : B 1 3 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h13, h23]; poly_ring_r
  have hB20 : B 2 0 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h10, h20]; poly_ring_r
  have hB23 : B 2 3 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h13, h23]; poly_ring_r
  have hB31 : B 3 1 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h31, h32]; poly_ring_r
  have hB32 : B 3 2 = 0 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]
    rw [h31, h32]; poly_ring_r
  have hB11_eq_22 : B 1 1 = B 2 2 := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]; poly_ring_r
  have hB12_eq_neg21 : B 1 2 = -(B 2 1) := by
    simp [B, matAdd, matMul, transpose, wwr_R90, wwr_finSum_4]; poly_ring_r
  funext i j
  revert i j
  refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [wwr_L, matMul, transpose, wwr_R45, wwr_finSum_4]
  · poly_ring_r
  · rw [hB01, hB02]; poly_ring_r
  · rw [hB01, hB02]; poly_ring_r
  · poly_ring_r
  · rw [hB10, hB20]; poly_ring_r
  · rw [← hB11_eq_22, hB12_eq_neg21]
    calc _ = ((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) * B 1 1 := by poly_ring_r
         _ = 1 * B 1 1 := by rw [hc2]
         _ = B 1 1 := one_mul _
  · rw [← hB11_eq_22, hB12_eq_neg21]
    calc _ = -(((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) * B 2 1) := by poly_ring_r
         _ = -(1 * B 2 1) := by rw [hc2]
         _ = -(B 2 1) := by rw [one_mul]
  · rw [hB13, hB23]; poly_ring_r
  · rw [hB10, hB20]; poly_ring_r
  · rw [← hB11_eq_22, hB12_eq_neg21]
    calc _ = ((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) * B 2 1 := by poly_ring_r
         _ = 1 * B 2 1 := by rw [hc2]
         _ = B 2 1 := one_mul _
  · rw [← hB11_eq_22, hB12_eq_neg21]
    calc _ = ((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) * B 1 1 := by poly_ring_r
         _ = 1 * B 1 1 := by rw [hc2]
         _ = B 1 1 := one_mul _
  · rw [hB13, hB23]; poly_ring_r
  · poly_ring_r
  · rw [hB31, hB32]; poly_ring_r
  · rw [hB31, hB32]; poly_ring_r
  · poly_ring_r

/-- **Exact 5th-Degree Rank-2 Tensor Annihilator (`wwr_R45_tensor2_annihilator`)**:
    For EVERY `4 x 4` matrix `M` over any `CommRingOps R` with `inv2` and `sqrt(2)`:
      `(L - I)(L^2 + I)(L^2 - sqrt(2) L + I)(M) = 0`. -/
theorem wwr_R45_tensor2_annihilator {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) (M : Mat 4 4 R) :
    wwr_L_op1 inv2 s2 (wwr_L_op2 inv2 s2 (wwr_L_op3 inv2 s2 M)) = matZero 4 4 := by
  unfold wwr_L_op1
  rw [wwr_L_fixes_op2_of_blockDiag h2 hs2 (wwr_L_op3_kills_cross_blocks h2 hs2 M)]
  funext i j
  exact sub_self _

/-- Explicit `+` polarization matrix `M_+ = diag(0, 1, -1, 0)`. -/
def wwr_polPlus : Mat 4 4 R :=
  fun i j =>
    match i.val, j.val with
    | 1, 1 => 1
    | 2, 2 => -1
    | _, _ => 0

/-- Explicit `x` polarization matrix `M_x = e_{12} + e_{21}`. -/
def wwr_polCross : Mat 4 4 R :=
  fun i j =>
    match i.val, j.val with
    | 1, 2 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Minkowski `eta`-trace `tr(eta M) = sum_mu eta_{mu mu} M_{mu mu}` in `(d + 1)` dimensions. -/
def wwr_minkowskiTrace {d : Nat} (M : Mat (d + 1) (d + 1) R) : R :=
  finSum (fun i : Fin (d + 1) => (if i.val = 0 then 1 else -1) * M i i)

/-- **Spin-1 Emergent Photon Stress-Energy Survival (`wwr_emergent_spin1_stress_tensor_permitted`)**:
    For helicity `h = 1` (`2h = 2`), `e^{2 i (1) (pi/2)} = -1` gives `L^2(M) = -M`.
    The explicit polarization tensors `M_+ = diag(0, 1, -1, 0)` and `M_x = e_{12} + e_{21}` are:
    1. Nonzero (whenever `1 != 0`),
    2. Symmetric (`M^T = M`),
    3. `eta`-traceless (`tr(eta M) = 0`),
    4. Transverse to both brick-wall null momenta (`M eta p = 0`, `M eta p' = 0`),
    5. Exact `L^2(M_+) = -M_+` and `L^2(M_x) = -M_x` eigenstates (and `L(M_+) = M_x`, `L(M_x) = -M_+`). -/
theorem wwr_emergent_spin1_stress_tensor_permitted {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) (h1ne0 : (1 : R) ≠ 0) (E : R) :
    wwr_polPlus (R := R) ≠ matZero 4 4 ∧
    wwr_polCross (R := R) ≠ matZero 4 4 ∧
    transpose (wwr_polPlus (R := R)) = wwr_polPlus ∧
    transpose (wwr_polCross (R := R)) = wwr_polCross ∧
    wwr_minkowskiTrace (wwr_polPlus (R := R)) = 0 ∧
    wwr_minkowskiTrace (wwr_polCross (R := R)) = 0 ∧
    wwr_matVec (matMul wwr_polPlus wwr_eta4) (wwr_brickWallP E) = wwr_vecZero 4 ∧
    wwr_matVec (matMul wwr_polPlus wwr_eta4) (wwr_brickWallP' E) = wwr_vecZero 4 ∧
    wwr_matVec (matMul wwr_polCross wwr_eta4) (wwr_brickWallP E) = wwr_vecZero 4 ∧
    wwr_matVec (matMul wwr_polCross wwr_eta4) (wwr_brickWallP' E) = wwr_vecZero 4 ∧
    wwr_L inv2 s2 wwr_polPlus = wwr_polCross ∧
    wwr_L inv2 s2 wwr_polCross = matNeg wwr_polPlus ∧
    wwr_L inv2 s2 (wwr_L inv2 s2 wwr_polPlus) = matNeg wwr_polPlus ∧
    wwr_L inv2 s2 (wwr_L inv2 s2 wwr_polCross) = matNeg wwr_polCross := by
  obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2 hs2
  have hLp : wwr_L inv2 s2 wwr_polPlus = wwr_polCross := by
    funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [wwr_L, matMul, transpose, wwr_R45, wwr_polPlus, wwr_polCross, wwr_finSum_4] <;>
      first | poly_ring_r
            | (calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
                    _ = 1 := hc2)
  have hLc : wwr_L inv2 s2 wwr_polCross = matNeg wwr_polPlus := by
    funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [wwr_L, matMul, transpose, matNeg, wwr_R45, wwr_polPlus, wwr_polCross, wwr_finSum_4] <;>
      first | poly_ring_r
            | (calc _ = (s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2) := by poly_ring_r
                    _ = 1 := hc2
                    _ = -(-1) := by poly_ring_r)
            | (calc _ = -((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) := by poly_ring_r
                    _ = -1 := by rw [hc2])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hLp, hLc, ?_, ?_⟩
  · intro h; exact h1ne0 (congrFun (congrFun h 1) 1)
  · intro h; exact h1ne0 (congrFun (congrFun h 1) 2)
  · funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;> refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;> rfl
  · funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;> refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;> rfl
  · simp [wwr_minkowskiTrace, wwr_finSum_4, wwr_polPlus]; poly_ring_r
  · simp [wwr_minkowskiTrace, wwr_finSum_4, wwr_polCross]; poly_ring_r
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, matMul, wwr_polPlus, wwr_minkowskiEta, wwr_brickWallP, wwr_finSum_4,
             wwr_vecZero]; poly_ring_r)
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, matMul, wwr_polPlus, wwr_minkowskiEta, wwr_brickWallP', wwr_finSum_4,
             wwr_vecZero]; poly_ring_r)
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, matMul, wwr_polCross, wwr_minkowskiEta, wwr_brickWallP, wwr_finSum_4,
             wwr_vecZero]; poly_ring_r)
  · funext i; revert i
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [rectMatVec, matMul, wwr_polCross, wwr_minkowskiEta, wwr_brickWallP', wwr_finSum_4,
             wwr_vecZero]; poly_ring_r)
  · rw [hLp, hLc]
  · rw [hLc, wwr_L_neg, hLp]

/-- Complex circular helicity-1 stress-energy eigenstate `M_+ - i M_x` satisfies
    `L(M_+ - i M_x) = i (M_+ - i M_x)` exactly (`e^{2 i (1) (pi/4)} = i`). -/
theorem wwr_emergent_spin1_complex_eigenstate {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1) :
    let M : Mat 4 4 (ComplexPair R) :=
      matSub wwr_polPlus (matScale ⟨0, 1⟩ wwr_polCross)
    wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M = matScale ⟨0, 1⟩ M := by
  intro M
  have h2c : ComplexPair.ofReal inv2 + ComplexPair.ofReal inv2 = 1 := by
    rw [← ComplexPair.ofReal_add, h2, ComplexPair.ofReal_one]
  have hs2c : ComplexPair.ofReal s2 * ComplexPair.ofReal s2 = 1 + 1 := by
    rw [← ComplexPair.ofReal_mul, hs2, ComplexPair.ofReal_add, ComplexPair.ofReal_one]
  have hLp : wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) wwr_polPlus = wwr_polCross := by
    obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2c hs2c
    funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [wwr_L, matMul, transpose, wwr_R45, wwr_polPlus, wwr_polCross, wwr_finSum_4] <;>
      first | poly_ring_r
            | (calc _ = (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) +
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) := by poly_ring_r
                    _ = 1 := hc2)
  have hLc : wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) wwr_polCross = matNeg wwr_polPlus := by
    obtain ⟨_, hc2, _, _⟩ := wwr_halfSqrt2_identities h2c hs2c
    funext i j; revert i j
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [wwr_L, matMul, transpose, matNeg, wwr_R45, wwr_polPlus, wwr_polCross, wwr_finSum_4] <;>
      first | poly_ring_r
            | (calc _ = (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) +
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                        (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) := by poly_ring_r
                    _ = 1 := hc2
                    _ = -(-1) := by poly_ring_r)
            | (calc _ = -((ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                          (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) +
                          (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2) *
                          (ComplexPair.ofReal s2 * ComplexPair.ofReal inv2)) := by poly_ring_r
                    _ = -1 := by rw [hc2])
  change wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2)
    (matSub wwr_polPlus (matScale ⟨0, 1⟩ wwr_polCross)) = _
  rw [wwr_L_sub, wwr_L_scale, hLp, hLc]
  funext i j
  simp only [M, matSub, matScale, matNeg]
  ext <;>
    (simp only [ComplexPair.sub_re, ComplexPair.sub_im, ComplexPair.mul_re, ComplexPair.mul_im,
                ComplexPair.neg_re, ComplexPair.neg_im]; poly_ring_r)

/-- **Weinberg-Witten Part B — Spin-2 In-Bulk Graviton No-Go (`wwr_weinberg_witten_spin2_stress_tensor_zero`)**:
    For helicity `h = 2` (`2h = 4`), `e^{2 i (2)(pi/4)} = -1`, so Lorentz covariance gives
    `L(M) = R_45 M R_45^T = -M`. Substituting into `wwr_R45_tensor2_annihilator` yields
    `-4 (2 + sqrt(2)) M = 0`; multiplying by `-(2 - sqrt(2)) * inv2^3` forces `M = 0`
    identically across all 16 entries -/
theorem wwr_weinberg_witten_spin2_stress_tensor_zero {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1)
    (M : Mat 4 4 R)
    (hSpin2 : wwr_L inv2 s2 M = matNeg M) :
    M = matZero 4 4 := by
  have hL2 : wwr_L inv2 s2 (wwr_L inv2 s2 M) = M := by
    rw [hSpin2, wwr_L_neg, hSpin2]
    funext i j; exact neg_neg (M i j)
  have hOp3 : wwr_L_op3 inv2 s2 M = matScale (1 + 1 + s2) M := by
    unfold wwr_L_op3
    rw [hL2, hSpin2]
    funext i j
    simp only [matAdd, matSub, matScale, matNeg]
    poly_ring_r
  have hOp2 : wwr_L_op2 inv2 s2 (wwr_L_op3 inv2 s2 M) = matScale ((1 + 1) * (1 + 1 + s2)) M := by
    unfold wwr_L_op2
    rw [hOp3, wwr_L_scale, wwr_L_scale, hL2]
    funext i j
    simp only [matAdd, matScale]
    poly_ring_r
  have hOp1 : wwr_L_op1 inv2 s2 (wwr_L_op2 inv2 s2 (wwr_L_op3 inv2 s2 M)) =
      matScale (-(natCast 4) * (1 + 1 + s2)) M := by
    unfold wwr_L_op1
    rw [hOp2, wwr_L_scale, hSpin2]
    funext i j
    simp only [matSub, matScale, matNeg]
    poly_ring_r
  have hAnn := wwr_R45_tensor2_annihilator h2 hs2 M
  rw [hOp1] at hAnn
  have hUnit : (-(1 + 1 - s2) * (inv2 * inv2 * inv2)) * (-(natCast 4 : R) * (1 + 1 + s2)) = 1 := by
    calc (-(1 + 1 - s2) * (inv2 * inv2 * inv2)) * (-(natCast 4 : R) * (1 + 1 + s2))
        = natCast 4 * ((1 + 1) * (1 + 1) - s2 * s2) * (inv2 * inv2 * inv2) := by poly_ring_r
      _ = natCast 4 * ((1 + 1) * (1 + 1) - (1 + 1)) * (inv2 * inv2 * inv2) := by rw [hs2]
      _ = (inv2 + inv2) * (inv2 + inv2) * (inv2 + inv2) := by poly_ring_r
      _ = 1 * 1 * 1 := by rw [h2]
      _ = 1 := by poly_ring_r
  funext i j
  have hij : -(natCast 4 : R) * (1 + 1 + s2) * M i j = 0 := congrFun (congrFun hAnn i) j
  calc M i j = 1 * M i j := (one_mul _).symm
       _ = (-(1 + 1 - s2) * (inv2 * inv2 * inv2)) * (-(natCast 4 : R) * (1 + 1 + s2) * M i j) := by
           rw [← mul_assoc, hUnit]
       _ = (-(1 + 1 - s2) * (inv2 * inv2 * inv2)) * 0 := by rw [hij]
       _ = 0 := mul_zero _

/-- **Weinberg-Witten Part B — Spin-3/2 Gravitino Stress-Energy Vanishing
    (`wwr_weinberg_witten_spin3half_stress_tensor_zero`)**:
    For helicity `h = 3/2` (`2h = 3`), `e^{2 i (3/2)(pi/4)} = e^{3 i pi/4} = (-1 + i) sqrt(2)/2`.
    Plugging `L(M) = lambda M` into the 5th-degree annihilator forces `M = 0` identically. -/
theorem wwr_weinberg_witten_spin3half_stress_tensor_zero {inv2 s2 : R}
    (h2 : inv2 + inv2 = 1) (hs2 : s2 * s2 = 1 + 1)
    (M : Mat 4 4 (ComplexPair R))
    (hSpin32 : wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M =
               matScale ⟨-(s2 * inv2), s2 * inv2⟩ M) :
    M = matZero 4 4 := by
  have h2c : ComplexPair.ofReal inv2 + ComplexPair.ofReal inv2 = 1 := by
    rw [← ComplexPair.ofReal_add, h2, ComplexPair.ofReal_one]
  have hs2c : ComplexPair.ofReal s2 * ComplexPair.ofReal s2 = 1 + 1 := by
    rw [← ComplexPair.ofReal_mul, hs2, ComplexPair.ofReal_add, ComplexPair.ofReal_one]
  let lam : ComplexPair R := ⟨-(s2 * inv2), s2 * inv2⟩
  change wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M = matScale lam M at hSpin32
  have hL2 : wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2)
      (wwr_L (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M) = matScale (lam * lam) M := by
    rw [hSpin32, wwr_L_scale, hSpin32, wwr_matScale_mul]
  have hOp3 : wwr_L_op3 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M =
      matScale (lam * lam - ComplexPair.ofReal s2 * lam + 1) M := by
    unfold wwr_L_op3
    rw [hL2, hSpin32]
    funext i j; simp only [matAdd, matSub, matScale]; poly_ring_r
  have hOp2 : wwr_L_op2 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2)
      (wwr_L_op3 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M) =
      matScale ((lam * lam + 1) * (lam * lam - ComplexPair.ofReal s2 * lam + 1)) M := by
    unfold wwr_L_op2
    rw [hOp3, wwr_L_scale, wwr_L_scale, hL2]
    funext i j; simp only [matAdd, matScale]; poly_ring_r
  have hOp1 : wwr_L_op1 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2)
      (wwr_L_op2 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2)
        (wwr_L_op3 (ComplexPair.ofReal inv2) (ComplexPair.ofReal s2) M)) =
      matScale ((lam - 1) * ((lam * lam + 1) * (lam * lam - ComplexPair.ofReal s2 * lam + 1))) M := by
    unfold wwr_L_op1
    rw [hOp2, wwr_L_scale, hSpin32]
    funext i j; simp only [matSub, matScale]; poly_ring_r
  have hAnn := wwr_R45_tensor2_annihilator h2c hs2c M
  rw [hOp1] at hAnn
  obtain ⟨hc2, _, hs2c', _⟩ := wwr_halfSqrt2_identities h2 hs2
  -- Compute the scalar eigenvalue product explicitly:
  -- `lam^2 = -i`, `lam^2 + 1 = 1 - i`, `lam^2 - s2*lam + 1 = 2 - 2i`,
  -- `(1 - i)(2 - 2i) = -4i`, so `(lam - 1)(-4i) = 2*sqrt(2) + 4i + 2*sqrt(2)*i`.
  -- Its exact inverse is constructed from `conj` and `inv2` + `s2`
  have hLamSq : lam * lam = ⟨0, -1⟩ := by
    ext
    · simp only [lam, ComplexPair.mul_re]; poly_ring_r
    · simp only [lam, ComplexPair.mul_im]
      calc -(s2 * inv2) * (s2 * inv2) + (s2 * inv2) * -(s2 * inv2)
          = -((s2 * inv2) * (s2 * inv2) + (s2 * inv2) * (s2 * inv2)) := by poly_ring_r
        _ = -(inv2 + inv2) := by rw [hc2]
        _ = -1 := by rw [h2]
  have hS2Lam : ComplexPair.ofReal s2 * lam = ⟨-1, 1⟩ := by
    ext
    · simp only [lam, ComplexPair.mul_re, ComplexPair.ofReal_re, ComplexPair.ofReal_im]
      calc s2 * -(s2 * inv2) - 0 * (s2 * inv2)
          = -(s2 * (s2 * inv2)) := by poly_ring_r
        _ = -1 := by rw [hs2c']
    · simp only [lam, ComplexPair.mul_im, ComplexPair.ofReal_re, ComplexPair.ofReal_im]
      calc s2 * (s2 * inv2) + 0 * -(s2 * inv2)
          = s2 * (s2 * inv2) := by poly_ring_r
        _ = 1 := hs2c'
  have hScalar :
      (lam - 1) * ((lam * lam + 1) * (lam * lam - ComplexPair.ofReal s2 * lam + 1)) =
      ⟨natCast 2 * s2, natCast 4 + natCast 2 * s2⟩ := by
    rw [hLamSq, hS2Lam]
    have hProd : ((⟨0, -1⟩ : ComplexPair R) + 1) * (⟨0, -1⟩ - ⟨-1, 1⟩ + 1) = ⟨0, -(natCast 4)⟩ := by
      ext <;> simp only [ComplexPair.mul_re, ComplexPair.mul_im, ComplexPair.add_re,
                         ComplexPair.add_im, ComplexPair.sub_re, ComplexPair.sub_im,
                         ComplexPair.one_re, ComplexPair.one_im] <;> poly_ring_r
    rw [hProd]
    ext
    · simp only [lam, ComplexPair.mul_re, ComplexPair.sub_re, ComplexPair.sub_im,
                 ComplexPair.one_re, ComplexPair.one_im]
      calc (-(s2 * inv2) - 1) * 0 - (s2 * inv2 - 0) * -(natCast 4)
          = natCast 2 * (s2 * (inv2 + inv2)) := by poly_ring_r
        _ = natCast 2 * s2 := by rw [h2, mul_one]
    · simp only [lam, ComplexPair.mul_im, ComplexPair.sub_re, ComplexPair.sub_im,
                 ComplexPair.one_re, ComplexPair.one_im]
      calc (-(s2 * inv2) - 1) * -(natCast 4) + (s2 * inv2 - 0) * 0
          = natCast 4 + natCast 2 * (s2 * (inv2 + inv2)) := by poly_ring_r
        _ = natCast 4 + natCast 2 * s2 := by rw [h2, mul_one]
  -- NormSq of `(2 s2, 4 + 2 s2)` is `8 + (16 + 16 s2 + 8) = 32 + 16 s2 = 16 (2 + s2)`,
  -- whose exact inverse is `(2 - s2) * inv2^5`
  let invNorm : R := (1 + 1 - s2) * (inv2 * inv2 * inv2 * inv2 * inv2)
  let invScalar : ComplexPair R :=
    ⟨invNorm * (natCast 2 * s2), invNorm * -(natCast 4 + natCast 2 * s2)⟩
  have hInv :
      invScalar * ⟨natCast 2 * s2, natCast 4 + natCast 2 * s2⟩ = 1 := by
    ext
    · simp only [invScalar, ComplexPair.mul_re, ComplexPair.one_re]
      have hNS : (natCast 2 * s2) * (natCast 2 * s2) +
                 (natCast 4 + natCast 2 * s2) * (natCast 4 + natCast 2 * s2) =
                 natCast 16 * (1 + 1 + s2) := by
        calc _ = natCast 8 * (s2 * s2) + natCast 16 + natCast 16 * s2 := by poly_ring_r
             _ = natCast 8 * (1 + 1) + natCast 16 + natCast 16 * s2 := by rw [hs2]
             _ = natCast 16 * (1 + 1 + s2) := by poly_ring_r
      calc invNorm * (natCast 2 * s2) * (natCast 2 * s2) -
           invNorm * -(natCast 4 + natCast 2 * s2) * (natCast 4 + natCast 2 * s2)
          = invNorm * ((natCast 2 * s2) * (natCast 2 * s2) +
                       (natCast 4 + natCast 2 * s2) * (natCast 4 + natCast 2 * s2)) := by poly_ring_r
        _ = ((1 + 1 - s2) * (inv2 * inv2 * inv2 * inv2 * inv2)) *
            (natCast 16 * (1 + 1 + s2)) := by rw [hNS]
        _ = natCast 16 * ((1 + 1) * (1 + 1) - s2 * s2) * (inv2 * inv2 * inv2 * inv2 * inv2) := by poly_ring_r
        _ = natCast 16 * ((1 + 1) * (1 + 1) - (1 + 1)) * (inv2 * inv2 * inv2 * inv2 * inv2) := by rw [hs2]
        _ = (inv2 + inv2) * (inv2 + inv2) * (inv2 + inv2) * (inv2 + inv2) * (inv2 + inv2) := by poly_ring_r
        _ = 1 * 1 * 1 * 1 * 1 := by rw [h2]
        _ = 1 := by poly_ring_r
    · simp only [invScalar, ComplexPair.mul_im, ComplexPair.one_im]; poly_ring_r
  rw [hScalar] at hAnn
  funext i j
  have hij : (⟨natCast 2 * s2, natCast 4 + natCast 2 * s2⟩ : ComplexPair R) * M i j = 0 :=
    congrFun (congrFun hAnn i) j
  calc M i j = 1 * M i j := (one_mul _).symm
       _ = invScalar * (⟨natCast 2 * s2, natCast 4 + natCast 2 * s2⟩ * M i j) := by
           rw [← mul_assoc, hInv]
       _ = invScalar * 0 := by rw [hij]
       _ = 0 := mul_zero _

/-- Concrete `DyadicQ` & `ComplexPair DyadicQ` master instantiation of the Weinberg-Witten
    selection rule: spin-1 emergent photon survives (`M_+`, `M_x` nonzero, symmetric, `eta`-traceless,
    transverse, `L^2 = -I`), spin-1/2 conserved current survives, while spin-1 vector currents and
    spin-2 / spin-3/2 stress-energy tensors vanish identically. -/
theorem wwr_weinberg_witten_dyadicQ_master (E : DyadicQ) :
    (wwr_polPlus (R := DyadicQ) ≠ matZero 4 4 ∧
     wwr_L wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2
       (wwr_L wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2 wwr_polPlus) = matNeg wwr_polPlus) ∧
    (∀ M : Mat 4 4 DyadicQ,
      wwr_L wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2 M = matNeg M → M = matZero 4 4) ∧
    (∀ J : Fin 4 → DyadicQ,
      wwr_matVec (matMul (wwr_R45 wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2)
                         (wwr_R45 wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2)) J = wwr_vecNeg J →
      J = wwr_vecZero 4) ∧
    (wwr_spinHalfCurrent (R := DyadicQ) ≠ wwr_vecZero 4 ∧
     wwr_matVec (wwr_R45 (ComplexPair.ofReal wwr_dyadicQ_inv2)
                         (ComplexPair.ofReal wwr_dyadicQ_sqrt2))
                (wwr_spinHalfCurrent (R := DyadicQ)) =
       wwr_vecScale (wwr_omega8 wwr_dyadicQ_inv2 wwr_dyadicQ_sqrt2)
                    (wwr_spinHalfCurrent (R := DyadicQ))) := by
  have h1 := wwr_emergent_spin1_stress_tensor_permitted
    wwr_dyadicQ_inv2_spec wwr_dyadicQ_sqrt2_sq wwr_dyadicQ_one_ne_zero E
  have hHalf := wwr_spin_half_current_permitted
    (inv2 := wwr_dyadicQ_inv2) (s2 := wwr_dyadicQ_sqrt2) wwr_dyadicQ_one_ne_zero E
  exact ⟨⟨h1.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
         fun M hM => wwr_weinberg_witten_spin2_stress_tensor_zero
           wwr_dyadicQ_inv2_spec wwr_dyadicQ_sqrt2_sq M hM,
         fun J hJ => wwr_weinberg_witten_spin1_current_zero
           wwr_dyadicQ_inv2_spec wwr_dyadicQ_sqrt2_sq J hJ,
         ⟨hHalf.1, hHalf.2.1⟩⟩

end WeinbergWitten

/-! ### Part 2: Linearized Graviton Gauge Quotient & Transverse-Traceless (`TT`) Threshold `d >= 3` -/

section GravitonTTThreshold

variable {R : Type} [CommRingOps R]

/-- Contravariant null wavevector `k^mu = (1, 0, ..., 0, 1)` on `(d + 1)`-dimensional spacetime
    (`d >= 1` via `d = m + 1`, so indices live in `Fin (m + 2)` with `0` timelike and `last` along `x^d`). -/
def wwr_nullKUp (d : Nat) : Fin (d + 1) → R :=
  fun mu => if mu.val = 0 ∨ mu.val = d then 1 else 0

/-- Covariant null wavevector `k_mu = eta_{mu nu} k^nu = (1, 0, ..., 0, -1)` for `d >= 1`. -/
def wwr_nullKDown (d : Nat) : Fin (d + 1) → R :=
  fun mu => if mu.val = 0 then 1 else if mu.val = d then -1 else 0

/-- `k` is lightlike (`eta(k, k) = 0`) for every spatial dimension `d >= 1`. -/
theorem wwr_nullK_is_null {d : Nat} (hd : 1 ≤ d) :
    wwr_minkowskiDot (wwr_nullKUp d (R := R)) (wwr_nullKUp d (R := R)) = 0 := by
  unfold wwr_minkowskiDot wwr_nullKUp
  cases d with
  | zero => exact absurd hd (by decide)
  | succ m =>
      rw [finSum_succ]
      have h0a : (if (0 : Fin (m + 2)).val = 0 then (1 : R) else -1) = 1 := by
        split
        · rfl
        · rename_i h; exact absurd rfl h
      have h0b : (if (0 : Fin (m + 2)).val = 0 ∨ (0 : Fin (m + 2)).val = m + 1 then (1 : R) else 0) = 1 := by
        split
        · rfl
        · rename_i h; exact absurd (Or.inl rfl) h
      rw [h0a, h0b, one_mul, one_mul]
      have hLast :
          finSum (fun i : Fin (m + 1) =>
            (if i.succ.val = 0 then (1 : R) else -1) *
            (if i.succ.val = 0 ∨ i.succ.val = m + 1 then 1 else 0) *
            (if i.succ.val = 0 ∨ i.succ.val = m + 1 then 1 else 0)) = -1 := by
        rw [finSum_eq_single (Fin.last m)]
        · have hL1 : (if (Fin.last m).succ.val = 0 then (1 : R) else -1) = -1 := by
            split
            · rename_i h; exact absurd h (Nat.succ_ne_zero m)
            · rfl
          have hL2 : (if (Fin.last m).succ.val = 0 ∨ (Fin.last m).succ.val = m + 1 then (1 : R) else 0) = 1 := by
            split
            · rfl
            · rename_i h; exact absurd (Or.inr rfl) h
          rw [hL1, hL2, mul_one, mul_one]
        · intro i hi
          have hne : i.val ≠ m := fun hv => hi (Fin.ext (by simpa [Fin.val_last] using hv))
          have hne1 : i.succ.val ≠ m + 1 := by simp [Fin.val_succ]; omega
          have hne0 : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
          have hZero : (if i.succ.val = 0 ∨ i.succ.val = m + 1 then (1 : R) else 0) = 0 := by
            split
            · rename_i h; exact absurd h (fun hc => hc.elim hne0 hne1)
            · rfl
          rw [hZero, mul_zero]
      rw [hLast]
      exact add_neg 1

/-- Pure linearized diffeomorphism gauge perturbation `(delta_xi)_{mu nu} = k_mu xi_nu + k_nu xi_mu`. -/
def wwr_pureGauge {d : Nat} (xi : Fin (d + 1) → R) : Mat (d + 1) (d + 1) R :=
  fun mu nu => wwr_nullKDown d mu * xi nu + wwr_nullKDown d nu * xi mu

/-- Symmetric metric perturbation predicate `h_{mu nu} = h_{nu mu}`. -/
def wwr_isSymmetric {n : Nat} (h : Mat n n R) : Prop :=
  transpose h = h

/-- Contraction `k^mu h_{mu nu}` with contravariant null wavevector `k^mu = (1, 0, ..., 0, 1)`. -/
def wwr_kContract {d : Nat} (h : Mat (d + 1) (d + 1) R) (nu : Fin (d + 1)) : R :=
  finSum (fun mu : Fin (d + 1) => wwr_nullKUp d mu * h mu nu)

/-- Lightcone inner product `k . xi = k^mu xi_mu = xi_0 + xi_d`. -/
def wwr_kDotVec {d : Nat} (xi : Fin (d + 1) → R) : R :=
  finSum (fun mu : Fin (d + 1) => wwr_nullKUp d mu * xi mu)

/-- Harmonic de Donder condition `k^mu (h_{mu nu} - inv2 * eta_{mu nu} * tr_eta(h)) = 0`,
    equivalently `k^mu h_{mu nu} - inv2 * k_nu * tr_eta(h) = 0`. -/
def wwr_isHarmonic {d : Nat} (inv2 : R) (h : Mat (d + 1) (d + 1) R) : Prop :=
  ∀ nu : Fin (d + 1), wwr_kContract h nu - inv2 * wwr_nullKDown d nu * wwr_minkowskiTrace h = 0

/-- Transverse condition `k^mu h_{mu nu} = 0`. -/
def wwr_isTransverse {d : Nat} (h : Mat (d + 1) (d + 1) R) : Prop :=
  ∀ nu : Fin (d + 1), wwr_kContract h nu = 0

/-- `eta`-traceless condition `tr_eta(h) = 0`. -/
def wwr_isEtaTraceless {d : Nat} (h : Mat (d + 1) (d + 1) R) : Prop :=
  wwr_minkowskiTrace h = 0

/-- Radiation gauge condition `h_{0 nu} = 0` for all `nu`. -/
def wwr_isRadiationGauge {d : Nat} (h : Mat (d + 1) (d + 1) R) : Prop :=
  ∀ nu : Fin (d + 1), h 0 nu = 0

/-- Helper: `finSum` over `Fin (m + 2)` splits as `f 0 + sum_{a : Fin m} f (a.succ.castSucc) + f (Fin.last (m + 1))`. -/
theorem wwr_finSum_split_ends {m : Nat} (f : Fin (m + 2) → R) :
    finSum f = f 0 + finSum (fun a : Fin m => f a.succ.castSucc) + f (Fin.last (m + 1)) := by
  show finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) = _
  rw [finSum_succ]
  rfl

/-- Helper: `k^mu f_mu = f_0 + f_d` for any `d = m + 1 >= 1`. -/
theorem wwr_kSum_eq_ends {m : Nat} (f : Fin (m + 2) → R) :
    finSum (fun mu : Fin (m + 2) => wwr_nullKUp (m + 1) mu * f mu) =
      f 0 + f (Fin.last (m + 1)) := by
  rw [wwr_finSum_split_ends]
  have h0 : wwr_nullKUp (m + 1) (R := R) (0 : Fin (m + 2)) = 1 := by
    unfold wwr_nullKUp; split
    · rfl
    · rename_i h; exact absurd (Or.inl rfl) h
  have hLast : wwr_nullKUp (m + 1) (R := R) (Fin.last (m + 1)) = 1 := by
    unfold wwr_nullKUp; split
    · rfl
    · rename_i h; exact absurd (Or.inr (Fin.val_last (m + 1))) h
  have hMid : finSum (fun a : Fin m =>
      wwr_nullKUp (m + 1) a.succ.castSucc * f a.succ.castSucc) = 0 := by
    apply finSum_eq_zero
    intro a
    have hne0 : a.succ.castSucc.val ≠ 0 := Nat.succ_ne_zero a.val
    have hnel : a.succ.castSucc.val ≠ m + 1 := by
      have ha := a.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hz : wwr_nullKUp (m + 1) (R := R) a.succ.castSucc = 0 := by
      unfold wwr_nullKUp; split
      · rename_i h; exact absurd h (fun hc => hc.elim hne0 hnel)
      · rfl
    rw [hz, zero_mul]
  rw [h0, hLast, hMid, one_mul, one_mul, add_zero]

theorem wwr_kContract_eq_ends {m : Nat} (h : Mat (m + 2) (m + 2) R) (nu : Fin (m + 2)) :
    wwr_kContract h nu = h 0 nu + h (Fin.last (m + 1)) nu :=
  wwr_kSum_eq_ends (fun mu => h mu nu)

theorem wwr_kDotVec_eq_ends {m : Nat} (xi : Fin (m + 2) → R) :
    wwr_kDotVec xi = xi 0 + xi (Fin.last (m + 1)) :=
  wwr_kSum_eq_ends xi

/-- `tr_eta(h) = h_{00} - h_{dd} - sum_{a : Fin m} h_{a+1, a+1}` for `d = m + 1`. -/
theorem wwr_minkowskiTrace_split {m : Nat} (h : Mat (m + 2) (m + 2) R) :
    wwr_minkowskiTrace h =
      h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) -
      finSum (fun a : Fin m => h a.succ.castSucc a.succ.castSucc) := by
  unfold wwr_minkowskiTrace
  rw [wwr_finSum_split_ends]
  have h0 : ((if (0 : Fin (m + 2)).val = 0 then (1 : R) else -1) * h 0 0) = h 0 0 := by
    simp [one_mul]
  have hL : ((if (Fin.last (m + 1)).val = 0 then (1 : R) else -1) *
      h (Fin.last (m + 1)) (Fin.last (m + 1))) = -h (Fin.last (m + 1)) (Fin.last (m + 1)) := by
    simp [Fin.val_last, neg_mul, one_mul]
  have hMid :
      finSum (fun a : Fin m =>
        (if a.succ.castSucc.val = 0 then (1 : R) else -1) *
        h a.succ.castSucc a.succ.castSucc) =
      -finSum (fun a : Fin m => h a.succ.castSucc a.succ.castSucc) := by
    rw [← finSum_neg]
    apply finSum_congr
    intro a
    have hne : a.succ.castSucc.val ≠ 0 := by simp [Fin.val_castSucc, Fin.val_succ]
    simp only [hne, ↓reduceIte, neg_mul, one_mul]
  rw [h0, hL, hMid]
  poly_ring_r

/-- Every pure gauge perturbation `delta_xi` is symmetric. -/
theorem wwr_pureGauge_symm {d : Nat} (xi : Fin (d + 1) → R) :
    wwr_isSymmetric (wwr_pureGauge xi) := by
  funext mu nu
  simp only [transpose, wwr_pureGauge]
  exact add_comm _ _

/-- `tr_eta(delta_xi) = 2 (k . xi)` for every `d = m + 1 >= 1`. -/
theorem wwr_minkowskiTrace_pureGauge {m : Nat} (xi : Fin (m + 2) → R) :
    wwr_minkowskiTrace (wwr_pureGauge xi) = (1 + 1) * wwr_kDotVec xi := by
  rw [wwr_minkowskiTrace_split, wwr_kDotVec_eq_ends]
  have h0 : wwr_pureGauge xi 0 0 = xi 0 + xi 0 := by
    simp [wwr_pureGauge, wwr_nullKDown, one_mul]
  have hL : wwr_pureGauge xi (Fin.last (m + 1)) (Fin.last (m + 1)) =
      -(xi (Fin.last (m + 1))) + -(xi (Fin.last (m + 1))) := by
    simp [wwr_pureGauge, wwr_nullKDown, Fin.val_last, neg_mul, one_mul]
  have hMid : finSum (fun a : Fin m => wwr_pureGauge xi a.succ.castSucc a.succ.castSucc) = 0 := by
    apply finSum_eq_zero
    intro a
    have hlt : a.val ≠ m := Nat.ne_of_lt a.isLt
    simp [wwr_pureGauge, wwr_nullKDown, hlt, zero_mul, add_zero]
  rw [h0, hL, hMid]
  poly_ring_r

/-- `k^mu (delta_xi)_{mu nu} = k_nu (k . xi)`. -/
theorem wwr_kContract_pureGauge {m : Nat} (xi : Fin (m + 2) → R) (nu : Fin (m + 2)) :
    wwr_kContract (wwr_pureGauge xi) nu = wwr_nullKDown (m + 1) nu * wwr_kDotVec xi := by
  rw [wwr_kContract_eq_ends, wwr_kDotVec_eq_ends]
  simp only [wwr_pureGauge]
  have h0 : wwr_nullKDown (m + 1) (R := R) (0 : Fin (m + 2)) = 1 := by simp [wwr_nullKDown]
  have hL : wwr_nullKDown (m + 1) (R := R) (Fin.last (m + 1)) = -1 := by
    simp [wwr_nullKDown, Fin.val_last]
  rw [h0, hL]
  poly_ring_r

/-- Every pure gauge perturbation `delta_xi` automatically satisfies the harmonic de Donder
    condition `k^mu (h_{mu nu} - inv2 * eta_{mu nu} tr_eta(h)) = 0` -/
theorem wwr_pureGauge_isHarmonic {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    (xi : Fin (m + 2) → R) :
    wwr_isHarmonic inv2 (wwr_pureGauge xi) := by
  intro nu
  rw [wwr_kContract_pureGauge, wwr_minkowskiTrace_pureGauge]
  calc wwr_nullKDown (m + 1) nu * wwr_kDotVec xi -
       inv2 * wwr_nullKDown (m + 1) nu * ((1 + 1) * wwr_kDotVec xi)
      = wwr_nullKDown (m + 1) nu * wwr_kDotVec xi * (1 - (inv2 + inv2)) := by poly_ring_r
    _ = wwr_nullKDown (m + 1) nu * wwr_kDotVec xi * (1 - 1) := by rw [h2]
    _ = 0 := by poly_ring_r

/-- Residual lightcone gauge `k . xi = 0` preserves BOTH transversality and `eta`-tracelessness. -/
theorem wwr_pureGauge_transverse_traceless_iff {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    (xi : Fin (m + 2) → R) :
    (wwr_isTransverse (wwr_pureGauge xi) ∧ wwr_isEtaTraceless (wwr_pureGauge xi)) ↔
      wwr_kDotVec xi = 0 := by
  constructor
  · rintro ⟨_, htr⟩
    unfold wwr_isEtaTraceless at htr
    rw [wwr_minkowskiTrace_pureGauge] at htr
    calc wwr_kDotVec xi = (inv2 + inv2) * wwr_kDotVec xi := by rw [h2, one_mul]
         _ = inv2 * ((1 + 1) * wwr_kDotVec xi) := by poly_ring_r
         _ = inv2 * 0 := by rw [htr]
         _ = 0 := mul_zero _
  · intro hk
    refine ⟨fun nu => ?_, ?_⟩
    · rw [wwr_kContract_pureGauge, hk, mul_zero]
    · unfold wwr_isEtaTraceless
      rw [wwr_minkowskiTrace_pureGauge, hk, mul_zero]

/-- Embed an `m x m` transverse spatial matrix (`m = d - 1`) into `(m + 2) x (m + 2)` spacetime
    on indices `{1, ..., m}` (setting row/col `0` and row/col `m + 1` to zero). -/
def wwr_embedTT {m : Nat} (A : Mat m m R) : Mat (m + 2) (m + 2) R :=
  fun mu nu =>
    if hmu1 : 0 < mu.val then
      if hmu2 : mu.val < m + 1 then
        if hnu1 : 0 < nu.val then
          if hnu2 : nu.val < m + 1 then
            A ⟨mu.val - 1, by omega⟩ ⟨nu.val - 1, by omega⟩
          else 0
        else 0
      else 0
    else 0

/-- Extract the `m x m` transverse spatial block from an `(m + 2) x (m + 2)` metric perturbation. -/
def wwr_extractTransverse {m : Nat} (h : Mat (m + 2) (m + 2) R) : Mat m m R :=
  fun a b => h a.succ.castSucc b.succ.castSucc

/-- Canonical gauge vector `xi(h)` removing all non-transverse components of a harmonic perturbation:
    `xi_0 = inv2 * h_{00}`, `xi_d = -inv2 * h_{dd}`, `xi_a = h_{0a}` (`1 <= a <= d - 1`). -/
def wwr_harmonicGaugeVec {m : Nat} (inv2 : R) (h : Mat (m + 2) (m + 2) R) : Fin (m + 2) → R :=
  fun mu =>
    if mu.val = 0 then inv2 * h 0 0
    else if mu.val = m + 1 then -(inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1)))
    else h 0 mu

theorem wwr_embedTT_transverse_entry {m : Nat} (A : Mat m m R) (a b : Fin m) :
    wwr_embedTT A a.succ.castSucc b.succ.castSucc = A a b := by
  unfold wwr_embedTT
  have ha1 : 0 < a.succ.castSucc.val := by simp [Fin.val_castSucc, Fin.val_succ]
  have ha2 : a.succ.castSucc.val < m + 1 := by
    have := a.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hb1 : 0 < b.succ.castSucc.val := by simp [Fin.val_castSucc, Fin.val_succ]
  have hb2 : b.succ.castSucc.val < m + 1 := by
    have := b.isLt; simp only [Fin.val_castSucc, Fin.val_succ]; omega
  simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
  congr 1 <;> (ext; simp [Fin.val_castSucc, Fin.val_succ])

theorem wwr_embedTT_zero_row0 {m : Nat} (A : Mat m m R) (nu : Fin (m + 2)) :
    wwr_embedTT A 0 nu = 0 := by
  simp [wwr_embedTT]

theorem wwr_embedTT_zero_col0 {m : Nat} (A : Mat m m R) (mu : Fin (m + 2)) :
    wwr_embedTT A mu 0 = 0 := by
  unfold wwr_embedTT
  split
  · split
    · simp
    · rfl
  · rfl

theorem wwr_embedTT_zero_rowLast {m : Nat} (A : Mat m m R) (nu : Fin (m + 2)) :
    wwr_embedTT A (Fin.last (m + 1)) nu = 0 := by
  unfold wwr_embedTT
  split
  · simp
  · rfl

theorem wwr_embedTT_zero_colLast {m : Nat} (A : Mat m m R) (mu : Fin (m + 2)) :
    wwr_embedTT A mu (Fin.last (m + 1)) = 0 := by
  unfold wwr_embedTT
  split
  · split
    · split
      · simp
      · rfl
    · rfl
  · rfl

theorem wwr_embedTT_matZero {m : Nat} :
    wwr_embedTT (matZero m m : Mat m m R) = matZero (m + 2) (m + 2) := by
  funext mu nu
  unfold wwr_embedTT matZero
  split
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl
  · rfl

/-- Extracting the transverse block from `delta_xi` always yields `0` -/
theorem wwr_extractTransverse_pureGauge {m : Nat} (xi : Fin (m + 2) → R) :
    wwr_extractTransverse (wwr_pureGauge xi) = matZero m m := by
  funext a b
  unfold wwr_extractTransverse wwr_pureGauge
  have ha : a.val ≠ m := Nat.ne_of_lt a.isLt
  have hb : b.val ≠ m := Nat.ne_of_lt b.isLt
  simp [wwr_nullKDown, ha, hb, zero_mul, add_zero, matZero]

theorem wwr_extractTransverse_embedTT {m : Nat} (A : Mat m m R) :
    wwr_extractTransverse (wwr_embedTT A) = A := by
  funext a b
  exact wwr_embedTT_transverse_entry A a b

/-- Every symmetric traceless transverse matrix `A` embeds into a symmetric, transverse,
    `eta`-traceless, radiation-gauge, harmonic perturbation `embedTT A`. -/
theorem wwr_embedTT_isTT {m : Nat} (inv2 : R) {A : Mat m m R}
    (hSym : wwr_isSymmetric A) (hTr : matTrace A = 0) :
    wwr_isSymmetric (wwr_embedTT A) ∧
    wwr_isTransverse (wwr_embedTT A) ∧
    wwr_isEtaTraceless (wwr_embedTT A) ∧
    wwr_isRadiationGauge (wwr_embedTT A) ∧
    wwr_isHarmonic inv2 (wwr_embedTT A) := by
  have hS : wwr_isSymmetric (wwr_embedTT A) := by
    funext mu nu
    simp only [transpose, wwr_embedTT]
    by_cases h1 : 0 < mu.val <;> by_cases h2 : mu.val < m + 1 <;>
    by_cases h3 : 0 < nu.val <;> by_cases h4 : nu.val < m + 1 <;>
    simp only [h1, h2, h3, h4, ↓reduceDIte]
    exact congrFun (congrFun hSym _) _
  have hT : wwr_isTransverse (wwr_embedTT A) := fun nu => by
    rw [wwr_kContract_eq_ends, wwr_embedTT_zero_row0, wwr_embedTT_zero_rowLast, add_zero]
  have hE : wwr_isEtaTraceless (wwr_embedTT A) := by
    unfold wwr_isEtaTraceless
    rw [wwr_minkowskiTrace_split, wwr_embedTT_zero_row0, wwr_embedTT_zero_rowLast]
    have hMid : finSum (fun a : Fin m => wwr_embedTT A a.succ.castSucc a.succ.castSucc) = matTrace A :=
      finSum_congr (fun a => wwr_embedTT_transverse_entry A a a)
    rw [hMid, hTr]; poly_ring_r
  have hRad : wwr_isRadiationGauge (wwr_embedTT A) := fun nu => wwr_embedTT_zero_row0 A nu
  have hHarm : wwr_isHarmonic inv2 (wwr_embedTT A) := fun nu => by
    rw [hT nu, hE]; poly_ring_r
  exact ⟨hS, hT, hE, hRad, hHarm⟩

/-- **Universal Linearized Graviton Gauge-Quotient Decomposition (`wwr_harmonic_gauge_quotient_decomp`)**:
    In ANY spacetime dimension `d + 1 = m + 2` (`d = m + 1 >= 1`) over any `CommRingOps R`
    with `inv2`:
    1. Every symmetric harmonic perturbation `h` decomposes as `h = embedTT (extractTransverse h) + delta_xi`,
       where `extractTransverse h` is symmetric and **traceless** (`matTrace = 0`).
    2. **Uniqueness**: if `embedTT A + delta_xi1 = embedTT B + delta_xi2`, then `A = B` and `xi1 = xi2`
    3. **Pure-gauge test**: `embedTT A` is pure gauge iff `A = 0`.
    4. **Residual lightcone gauge**: if `h` is already transverse and `eta`-traceless, then the
       gauge vector `xi` putting `h` into radiation gauge satisfies `k . xi = 0` -/
theorem wwr_harmonic_gauge_quotient_decomp {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    {h : Mat (m + 2) (m + 2) R}
    (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    wwr_isSymmetric (wwr_extractTransverse h) ∧
    matTrace (wwr_extractTransverse h) = 0 ∧
    h = matAdd (wwr_embedTT (wwr_extractTransverse h))
               (wwr_pureGauge (wwr_harmonicGaugeVec inv2 h)) ∧
    (wwr_isTransverse h → wwr_kDotVec (wwr_harmonicGaugeVec inv2 h) = 0) := by
  have hSymEntry : ∀ mu nu : Fin (m + 2), h nu mu = h mu nu :=
    fun mu nu => congrFun (congrFun hSym mu) nu
  -- Extract the three harmonic de Donder consequences from `nu = 0`, `nu = last`, and `nu = a+1`.
  have hEq0 := hHarm 0
  have hEqL := hHarm (Fin.last (m + 1))
  rw [wwr_kContract_eq_ends, wwr_minkowskiTrace_split] at hEq0 hEqL
  have hk0 : wwr_nullKDown (m + 1) (R := R) (0 : Fin (m + 2)) = 1 := by simp [wwr_nullKDown]
  have hkL : wwr_nullKDown (m + 1) (R := R) (Fin.last (m + 1)) = -1 := by
    simp [wwr_nullKDown, Fin.val_last]
  rw [hk0] at hEq0
  rw [hkL] at hEqL
  let Tperp : R := finSum (fun a : Fin m => h a.succ.castSucc a.succ.castSucc)
  change h 0 0 + h (Fin.last (m + 1)) 0 -
    inv2 * 1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp) = 0 at hEq0
  change h 0 (Fin.last (m + 1)) + h (Fin.last (m + 1)) (Fin.last (m + 1)) -
    inv2 * -1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp) = 0 at hEqL
  -- Subtract `hEqL` from `hEq0`: `h_{L,0} = h_{0,L}`, so `inv2 * (h_{00} - h_{LL} - Tperp)` cancels?
  -- Wait: `hEq0` is `(h00 + hL0) - inv2*(h00 - hLL - Tperp) = 0`,
  --       `hEqL` is `(h0L + hLL) + inv2*(h00 - hLL - Tperp) = 0`.
  -- Their difference is `(h00 - hLL) - (inv2 + inv2)*(h00 - hLL - Tperp) = Tperp = 0`
  -- Their sum is `h00 + 2 h0L + hLL = 0`
  have hTperp : Tperp = 0 := by
    have hL0 : h (Fin.last (m + 1)) 0 = h 0 (Fin.last (m + 1)) := hSymEntry 0 (Fin.last (m + 1))
    calc Tperp
        = (inv2 + inv2) * Tperp := by rw [h2, one_mul]
      _ = ((h 0 0 + h (Fin.last (m + 1)) 0 -
            inv2 * 1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp)) -
           (h 0 (Fin.last (m + 1)) + h (Fin.last (m + 1)) (Fin.last (m + 1)) -
            inv2 * -1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp))) +
          ((inv2 + inv2) - 1) * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1))) := by
            rw [hL0]; poly_ring_r
      _ = (0 - 0) + (1 - 1) * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1))) := by
            rw [hEq0, hEqL, h2]
      _ = 0 := by poly_ring_r
  have h0L : h 0 (Fin.last (m + 1)) = -(inv2 * h 0 0 + inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) := by
    have hL0 : h (Fin.last (m + 1)) 0 = h 0 (Fin.last (m + 1)) := hSymEntry 0 (Fin.last (m + 1))
    have hSum : h 0 0 + (1 + 1) * h 0 (Fin.last (m + 1)) + h (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
      calc h 0 0 + (1 + 1) * h 0 (Fin.last (m + 1)) + h (Fin.last (m + 1)) (Fin.last (m + 1))
          = (h 0 0 + h (Fin.last (m + 1)) 0 -
             inv2 * 1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp)) +
            (h 0 (Fin.last (m + 1)) + h (Fin.last (m + 1)) (Fin.last (m + 1)) -
             inv2 * -1 * (h 0 0 - h (Fin.last (m + 1)) (Fin.last (m + 1)) - Tperp)) := by
              rw [hL0]; poly_ring_r
        _ = 0 + 0 := by rw [hEq0, hEqL]
        _ = 0 := add_zero 0
    calc h 0 (Fin.last (m + 1))
        = (inv2 + inv2) * h 0 (Fin.last (m + 1)) := by rw [h2, one_mul]
      _ = inv2 * (h 0 0 + (1 + 1) * h 0 (Fin.last (m + 1)) +
                  h (Fin.last (m + 1)) (Fin.last (m + 1))) -
          (inv2 * h 0 0 + inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) := by poly_ring_r
      _ = inv2 * 0 - (inv2 * h 0 0 + inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) := by
            rw [hSum]
      _ = -(inv2 * h 0 0 + inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) := by poly_ring_r
  have hMidHarm : ∀ nu : Fin (m + 2), 0 < nu.val → nu.val < m + 1 →
      h (Fin.last (m + 1)) nu = -(h 0 nu) := by
    intro nu h1 h2n
    have hEnu := hHarm nu
    rw [wwr_kContract_eq_ends] at hEnu
    have hknu : wwr_nullKDown (m + 1) (R := R) nu = 0 := by
      unfold wwr_nullKDown
      have hn0 : nu.val ≠ 0 := by omega
      have hnl : nu.val ≠ m + 1 := by omega
      simp [hn0, hnl]
    rw [hknu] at hEnu
    have hsum0 : h 0 nu + h (Fin.last (m + 1)) nu = 0 := by
      calc h 0 nu + h (Fin.last (m + 1)) nu
          = h 0 nu + h (Fin.last (m + 1)) nu - inv2 * 0 * wwr_minkowskiTrace h := by poly_ring_r
        _ = 0 := hEnu
    rw [add_comm] at hsum0
    exact eq_neg_of_add_eq_zero hsum0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Symmetry of extracted transverse block
    funext a b
    exact hSymEntry a.succ.castSucc b.succ.castSucc
  · -- Tracelessness of extracted transverse block
    exact hTperp
  · -- Entrywise equality `h = embedTT(extractTransverse h) + pureGauge(xi)`
    funext mu nu
    simp only [matAdd, wwr_pureGauge, wwr_harmonicGaugeVec]
    by_cases hmu0 : mu.val = 0
    · have hmu_eq : mu = 0 := Fin.ext hmu0
      subst hmu_eq
      rw [wwr_embedTT_zero_row0, zero_add]
      by_cases hnu0 : nu.val = 0
      · have hnu_eq : nu = 0 := Fin.ext hnu0
        subst hnu_eq
        simp only [wwr_nullKDown, Fin.val_zero, ↓reduceIte]
        calc h 0 0 = (inv2 + inv2) * h 0 0 := by rw [h2, one_mul]
             _ = 1 * (inv2 * h 0 0) + 1 * (inv2 * h 0 0) := by poly_ring_r
      · by_cases hnuL : nu.val = m + 1
        · have hnu_eq : nu = Fin.last (m + 1) := Fin.ext (by simpa [Fin.val_last] using hnuL)
          subst hnu_eq
          simp only [wwr_nullKDown, Fin.val_zero, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
          rw [h0L]; poly_ring_r
        · simp only [wwr_nullKDown, Fin.val_zero, hnu0, hnuL, ↓reduceIte]
          poly_ring_r
    · by_cases hmuL : mu.val = m + 1
      · have hmu_eq : mu = Fin.last (m + 1) := Fin.ext (by simpa [Fin.val_last] using hmuL)
        subst hmu_eq
        rw [wwr_embedTT_zero_rowLast, zero_add]
        by_cases hnu0 : nu.val = 0
        · have hnu_eq : nu = 0 := Fin.ext hnu0
          subst hnu_eq
          simp only [wwr_nullKDown, Fin.val_zero, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
          rw [hSymEntry 0 (Fin.last (m + 1)), h0L]; poly_ring_r
        · by_cases hnuL : nu.val = m + 1
          · have hnu_eq : nu = Fin.last (m + 1) := Fin.ext (by simpa [Fin.val_last] using hnuL)
            subst hnu_eq
            simp only [wwr_nullKDown, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
            calc h (Fin.last (m + 1)) (Fin.last (m + 1))
                = (inv2 + inv2) * h (Fin.last (m + 1)) (Fin.last (m + 1)) := by rw [h2, one_mul]
              _ = -1 * -(inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) +
                  -1 * -(inv2 * h (Fin.last (m + 1)) (Fin.last (m + 1))) := by poly_ring_r
          · simp only [wwr_nullKDown, Fin.val_last, Nat.succ_ne_zero, hnu0, hnuL, ↓reduceIte]
            have hlt1 : 0 < nu.val := by omega
            have hlt2 : nu.val < m + 1 := by have := nu.isLt; omega
            rw [hMidHarm nu hlt1 hlt2]; poly_ring_r
      · -- Interior row `0 < mu.val < m + 1`
        have hmu1 : 0 < mu.val := by omega
        have hmu2 : mu.val < m + 1 := by have := mu.isLt; omega
        by_cases hnu0 : nu.val = 0
        · have hnu_eq : nu = 0 := Fin.ext hnu0
          subst hnu_eq
          rw [wwr_embedTT_zero_col0, zero_add]
          simp only [wwr_nullKDown, hmu0, hmuL, Fin.val_zero, ↓reduceIte]
          rw [hSymEntry 0 mu]; poly_ring_r
        · by_cases hnuL : nu.val = m + 1
          · have hnu_eq : nu = Fin.last (m + 1) := Fin.ext (by simpa [Fin.val_last] using hnuL)
            subst hnu_eq
            rw [wwr_embedTT_zero_colLast, zero_add]
            simp only [wwr_nullKDown, hmu0, hmuL, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
            rw [hSymEntry (Fin.last (m + 1)) mu, hMidHarm mu hmu1 hmu2]; poly_ring_r
          · -- Interior `(mu, nu)` transverse block
            have hnu1 : 0 < nu.val := by omega
            have hnu2 : nu.val < m + 1 := by have := nu.isLt; omega
            simp only [wwr_nullKDown, hmu0, hmuL, hnu0, hnuL, ↓reduceIte, zero_mul, add_zero]
            unfold wwr_embedTT wwr_extractTransverse
            simp only [hmu1, hmu2, hnu1, hnu2, ↓reduceDIte]
            have hmu_cast : (⟨mu.val - 1, by omega⟩ : Fin m).succ.castSucc = mu := by
              ext; dsimp; omega
            have hnu_cast : (⟨nu.val - 1, by omega⟩ : Fin m).succ.castSucc = nu := by
              ext; dsimp; omega
            rw [hmu_cast, hnu_cast]
  · -- If `h` is transverse (`k^mu h_{mu nu} = 0`), then `k . xi = 0` (residual lightcone gauge)
    intro hTr
    rw [wwr_kDotVec_eq_ends]
    simp only [wwr_harmonicGaugeVec, Fin.val_zero, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
    have ht0 := hTr 0
    have htL := hTr (Fin.last (m + 1))
    rw [wwr_kContract_eq_ends] at ht0 htL
    have hL0 : h (Fin.last (m + 1)) 0 = h 0 (Fin.last (m + 1)) := hSymEntry 0 (Fin.last (m + 1))
    have h00_eq_LL : h 0 0 = h (Fin.last (m + 1)) (Fin.last (m + 1)) := by
      have h1 : h 0 0 = -(h 0 (Fin.last (m + 1))) := by
        rw [hL0] at ht0; exact eq_neg_of_add_eq_zero ht0
      have h2' : h (Fin.last (m + 1)) (Fin.last (m + 1)) = -(h 0 (Fin.last (m + 1))) := by
        rw [add_comm] at htL; exact eq_neg_of_add_eq_zero htL
      rw [h1, h2']
    rw [h00_eq_LL]; exact add_neg _

/-- Pure-gauge kernel uniqueness: `delta_xi = 0 -> xi = 0` (and `embedTT A = delta_xi -> A = 0 /\ xi = 0`). -/
theorem wwr_pureGauge_injective {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    {xi : Fin (m + 2) → R} (hzero : wwr_pureGauge xi = matZero (m + 2) (m + 2)) :
    xi = wwr_vecZero (m + 2) := by
  funext nu
  by_cases h0 : nu.val = 0
  · have heq : nu = 0 := Fin.ext h0; subst heq
    have h00 := congrFun (congrFun hzero 0) 0
    simp only [wwr_pureGauge, wwr_nullKDown, Fin.val_zero, ↓reduceIte, matZero] at h00
    calc xi 0 = (inv2 + inv2) * xi 0 := by rw [h2, one_mul]
         _ = inv2 * (1 * xi 0 + 1 * xi 0) := by poly_ring_r
         _ = inv2 * 0 := by rw [h00]
         _ = 0 := mul_zero _
  · by_cases hL : nu.val = m + 1
    · have heq : nu = Fin.last (m + 1) := Fin.ext (by simpa [Fin.val_last] using hL); subst heq
      have hLL := congrFun (congrFun hzero (Fin.last (m + 1))) (Fin.last (m + 1))
      simp only [wwr_pureGauge, wwr_nullKDown, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, matZero] at hLL
      calc xi (Fin.last (m + 1))
          = (inv2 + inv2) * xi (Fin.last (m + 1)) := by rw [h2, one_mul]
        _ = -(inv2 * (-1 * xi (Fin.last (m + 1)) + -1 * xi (Fin.last (m + 1)))) := by poly_ring_r
        _ = -(inv2 * 0) := by rw [hLL]
        _ = 0 := by poly_ring_r
    · have h0nu := congrFun (congrFun hzero 0) nu
      simp only [wwr_pureGauge, wwr_nullKDown, Fin.val_zero, h0, hL, ↓reduceIte, matZero] at h0nu
      calc xi nu = 1 * xi nu + 0 * xi 0 := by poly_ring_r
           _ = 0 := h0nu

/-- Uniqueness of the TT + pure-gauge decomposition:
    `embedTT A + delta_xi1 = embedTT B + delta_xi2 <-> A = B /\ xi1 = xi2`. -/
theorem wwr_tt_plus_pureGauge_unique {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    (A B : Mat m m R) (xi1 xi2 : Fin (m + 2) → R) :
    matAdd (wwr_embedTT A) (wwr_pureGauge xi1) = matAdd (wwr_embedTT B) (wwr_pureGauge xi2) ↔
      A = B ∧ xi1 = xi2 := by
  constructor
  · intro hEq
    have hAB : A = B := by
      have hEx := congrArg wwr_extractTransverse hEq
      have hL : wwr_extractTransverse (matAdd (wwr_embedTT A) (wwr_pureGauge xi1)) = A := by
        funext a b
        have hp : wwr_pureGauge xi1 a.succ.castSucc b.succ.castSucc = 0 :=
          congrFun (congrFun (wwr_extractTransverse_pureGauge xi1) a) b
        show wwr_embedTT A a.succ.castSucc b.succ.castSucc +
             wwr_pureGauge xi1 a.succ.castSucc b.succ.castSucc = A a b
        rw [wwr_embedTT_transverse_entry, hp, add_zero]
      have hR : wwr_extractTransverse (matAdd (wwr_embedTT B) (wwr_pureGauge xi2)) = B := by
        funext a b
        have hp : wwr_pureGauge xi2 a.succ.castSucc b.succ.castSucc = 0 :=
          congrFun (congrFun (wwr_extractTransverse_pureGauge xi2) a) b
        show wwr_embedTT B a.succ.castSucc b.succ.castSucc +
             wwr_pureGauge xi2 a.succ.castSucc b.succ.castSucc = B a b
        rw [wwr_embedTT_transverse_entry, hp, add_zero]
      rw [hL, hR] at hEx
      exact hEx
    subst hAB
    have hDiff : wwr_pureGauge (wwr_vecSub xi1 xi2) = matZero (m + 2) (m + 2) := by
      funext mu nu
      have hmn := congrFun (congrFun hEq mu) nu
      simp only [matAdd, wwr_pureGauge, wwr_vecSub, matZero] at hmn ⊢
      have hPg : wwr_nullKDown (m + 1) mu * xi1 nu + wwr_nullKDown (m + 1) nu * xi1 mu =
                 wwr_nullKDown (m + 1) mu * xi2 nu + wwr_nullKDown (m + 1) nu * xi2 mu :=
        add_left_cancel hmn
      calc wwr_nullKDown (m + 1) mu * (xi1 nu - xi2 nu) +
           wwr_nullKDown (m + 1) nu * (xi1 mu - xi2 mu)
          = (wwr_nullKDown (m + 1) mu * xi1 nu + wwr_nullKDown (m + 1) nu * xi1 mu) -
            (wwr_nullKDown (m + 1) mu * xi2 nu + wwr_nullKDown (m + 1) nu * xi2 mu) := by poly_ring_r
        _ = 0 := by rw [hPg, sub_self]
    have hxi0 := wwr_pureGauge_injective h2 hDiff
    refine ⟨rfl, ?_⟩
    funext nu
    exact (sub_eq_zero_iff (xi1 nu) (xi2 nu)).mp (congrFun hxi0 nu)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Exact pure-gauge obstruction: `embedTT A in im(delta) <-> A = 0`. -/
theorem wwr_embedTT_in_pureGauge_iff {m : Nat} (A : Mat m m R) :
    (∃ xi : Fin (m + 2) → R, wwr_embedTT A = wwr_pureGauge xi) ↔ A = matZero m m := by
  constructor
  · rintro ⟨xi, hEq⟩
    have hEx := congrArg wwr_extractTransverse hEq
    rw [wwr_extractTransverse_embedTT, wwr_extractTransverse_pureGauge] at hEx
    exact hEx
  · intro hA
    subst hA
    refine ⟨wwr_vecZero (m + 2), ?_⟩
    rw [wwr_embedTT_matZero]
    funext mu nu
    simp [wwr_pureGauge, wwr_vecZero, matZero, mul_zero, add_zero]

/-! #### Explicit Specialization to `d = 1` (`1+1D`), `d = 2` (`2+1D`), & `d = 3` (`3+1D`) -/

/-- **Zero Propagating Gravitons in `d = 1` (`1+1D`, `AdS_2`) (`wwr_d1_all_harmonic_pure_gauge`)**:
    EVERY symmetric `2 x 2` harmonic metric perturbation is pure linearized diffeomorphism gauge -/
theorem wwr_d1_all_harmonic_pure_gauge {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat 2 2 R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    ∃ xi : Fin 2 → R, h = wwr_pureGauge xi := by
  obtain ⟨_, _, hDec, _⟩ := wwr_harmonic_gauge_quotient_decomp (m := 0) h2 hSym hHarm
  refine ⟨wwr_harmonicGaugeVec inv2 h, ?_⟩
  conv => lhs; rw [hDec]
  funext mu nu
  have hz : wwr_embedTT (wwr_extractTransverse h) mu nu = 0 := by
    unfold wwr_embedTT
    split
    · rename_i h1
      have h2f : ¬ mu.val < 1 := by omega
      simp [h2f]
    · rfl
  simp only [matAdd, hz, zero_add]

/-- Alias matching the specification naming: zero physical gravitons in `1+1D`. -/
theorem wwr_no_propagating_gravitons_d1 {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat 2 2 R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    ∃ xi : Fin 2 → R, h = wwr_pureGauge xi :=
  wwr_d1_all_harmonic_pure_gauge h2 h hSym hHarm

/-- **Zero Propagating Gravitons in `d = 2` (`2+1D`, `AdS_3`) (`wwr_d2_all_harmonic_pure_gauge`)**:
    Even though `2+1D` has one transverse direction `x^1`, harmonic de Donder conservation forces
    the `1 x 1` transverse trace `h_{11} = 0`, killing the sole transverse entry identically.
    Hence EVERY symmetric `3 x 3` harmonic perturbation is pure gauge -/
theorem wwr_d2_all_harmonic_pure_gauge {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat 3 3 R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    ∃ xi : Fin 3 → R, h = wwr_pureGauge xi := by
  obtain ⟨_, hTr, hDec, _⟩ := wwr_harmonic_gauge_quotient_decomp (m := 1) h2 hSym hHarm
  have h11 : wwr_extractTransverse h = matZero 1 1 := by
    funext a b
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = 0 := Fin.ext (by omega)
    subst ha; subst hb
    have htr0 : wwr_extractTransverse h 0 0 = 0 := by
      simpa [matTrace, finSum, zero_add] using hTr
    exact htr0
  refine ⟨wwr_harmonicGaugeVec inv2 h, ?_⟩
  conv => lhs; rw [hDec]
  rw [h11, wwr_embedTT_matZero]
  funext mu nu
  simp only [matAdd, matZero, zero_add]

/-- Alias matching the specification naming: zero physical gravitons in `2+1D`. -/
theorem wwr_no_propagating_gravitons_d2 {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat 3 3 R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    ∃ xi : Fin 3 → R, h = wwr_pureGauge xi :=
  wwr_d2_all_harmonic_pure_gauge h2 h hSym hHarm

/-- **Exact Two Graviton Polarizations in `d = 3` (`3+1D`, `AdS_4`)
    (`wwr_d3_two_graviton_polarizations_exact`)**:
    In `3+1D` spacetime:
    1. Every symmetric harmonic `4 x 4` perturbation `h` decomposes into
       `h = c_+ E_+ + c_x E_x + delta_xi` (`E_+ = wwr_polPlus`, `E_x = wwr_polCross`),
       with `c_+ = h_{11}`, `c_x = h_{12}`, and unique `(c_+, c_x, xi)`.
    2. `c_+ E_+ + c_x E_x` is symmetric, transverse, `eta`-traceless, radiation-gauge, and harmonic.
    3. `c_+ E_+ + c_x E_x in im(delta)` **if and only if** `c_+ = 0 /\ c_x = 0` -/
theorem wwr_d3_two_graviton_polarizations_exact {inv2 : R} (h2 : inv2 + inv2 = 1) :
    (∀ h : Mat 4 4 R, wwr_isSymmetric h → wwr_isHarmonic inv2 h →
      ∃ (cPlus cCross : R) (xi : Fin 4 → R),
        h = matAdd (matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross))
                   (wwr_pureGauge xi)) ∧
    (∀ cPlus cCross : R,
      (∃ xi : Fin 4 → R,
        matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross) = wwr_pureGauge xi) ↔
      (cPlus = 0 ∧ cCross = 0)) ∧
    (∀ cPlus cCross : R,
      let P : Mat 4 4 R := matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross)
      wwr_isSymmetric P ∧ wwr_isTransverse P ∧ wwr_isEtaTraceless P ∧
      wwr_isRadiationGauge P ∧ wwr_isHarmonic inv2 P) := by
  -- Helper: linear combination `c_+ E_+ + c_x E_x` equals `embedTT [[c_+, c_x], [c_x, -c_+]]`.
  have hEmbedEq : ∀ (cPlus cCross : R),
      matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross) =
      wwr_embedTT (fun a b : Fin 2 =>
        match a.val, b.val with
        | 0, 0 => cPlus
        | 0, 1 => cCross
        | 1, 0 => cCross
        | _, _ => -cPlus) := by
    intro cPlus cCross
    funext mu nu; revert mu nu
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [matAdd, matScale, wwr_polPlus, wwr_polCross, wwr_embedTT]; poly_ring_r)
  refine ⟨?_, ?_, ?_⟩
  · intro h hSym hHarm
    obtain ⟨hTSym, hTTr, hDec, _⟩ := wwr_harmonic_gauge_quotient_decomp (m := 2) h2 hSym hHarm
    refine ⟨h 1 1, h 1 2, wwr_harmonicGaugeVec inv2 h, ?_⟩
    conv => lhs; rw [hDec]
    rw [hEmbedEq]
    congr 1
    congr 1
    funext a b; revert a b
    have h21 : h 2 1 = h 1 2 := congrFun (congrFun hTSym 0) 1
    have hTrSum : h 1 1 + h 2 2 = 0 := by
      simpa [matTrace, wwr_finSum_2, wwr_extractTransverse] using hTTr
    have h22 : h 2 2 = -(h 1 1) := by
      rw [add_comm] at hTrSum; exact eq_neg_of_add_eq_zero hTrSum
    refine wwr_fin2_cases ?_ ?_ <;> refine wwr_fin2_cases ?_ ?_
    · rfl
    · rfl
    · exact h21
    · exact h22
  · intro cPlus cCross
    rw [hEmbedEq, wwr_embedTT_in_pureGauge_iff]
    constructor
    · intro hZ
      exact ⟨congrFun (congrFun hZ 0) 0, congrFun (congrFun hZ 0) 1⟩
    · rintro ⟨rfl, rfl⟩
      funext a b; revert a b
      refine wwr_fin2_cases ?_ ?_ <;> refine wwr_fin2_cases ?_ ?_ <;>
        (simp [matZero, neg_zero])
  · intro cPlus cCross
    dsimp only
    rw [hEmbedEq]
    refine wwr_embedTT_isTT inv2 ?_ ?_
    · funext a b; revert a b
      refine wwr_fin2_cases ?_ ?_ <;> refine wwr_fin2_cases ?_ ?_ <;> rfl
    · simp only [matTrace, wwr_finSum_2]; exact add_neg cPlus

/-- Uniqueness corollary for `d = 3`: the coordinates `(c_+, c_x, xi)` of every harmonic `4 x 4`
    perturbation are uniquely determined. -/
theorem wwr_d3_two_graviton_polarizations_complete {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat 4 4 R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    (∃ (cPlus cCross : R) (xi : Fin 4 → R),
      h = matAdd (matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross))
                 (wwr_pureGauge xi)) ∧
    (∀ c1 d1 c2 d2 : R, ∀ xi1 xi2 : Fin 4 → R,
      matAdd (matAdd (matScale c1 wwr_polPlus) (matScale d1 wwr_polCross)) (wwr_pureGauge xi1) =
      matAdd (matAdd (matScale c2 wwr_polPlus) (matScale d2 wwr_polCross)) (wwr_pureGauge xi2) →
      c1 = c2 ∧ d1 = d2 ∧ xi1 = xi2) := by
  refine ⟨(wwr_d3_two_graviton_polarizations_exact h2).1 h hSym hHarm, ?_⟩
  intro c1 d1 c2 d2 xi1 xi2 hEq
  have hEmbedEq : ∀ (cPlus cCross : R),
      matAdd (matScale cPlus wwr_polPlus) (matScale cCross wwr_polCross) =
      wwr_embedTT (fun a b : Fin 2 =>
        match a.val, b.val with
        | 0, 0 => cPlus
        | 0, 1 => cCross
        | 1, 0 => cCross
        | _, _ => -cPlus) := by
    intro cPlus cCross
    funext mu nu; revert mu nu
    refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      refine wwr_fin4_cases ?_ ?_ ?_ ?_ <;>
      (simp [matAdd, matScale, wwr_polPlus, wwr_polCross, wwr_embedTT]; poly_ring_r)
  rw [hEmbedEq c1 d1, hEmbedEq c2 d2] at hEq
  obtain ⟨hMat, hXi⟩ := (wwr_tt_plus_pureGauge_unique h2 _ _ xi1 xi2).mp hEq
  exact ⟨congrFun (congrFun hMat 0) 0, congrFun (congrFun hMat 0) 1, hXi⟩

/-! #### General `d >= 2` Explicit TT Basis: Exact Cardinality `(d + 1)(d - 2)/2`, Completeness, & Linear Independence -/

/-- Number of physical graviton TT polarizations in `(d + 1)` spacetime dimensions (`d` spatial):
    `(d + 1)(d - 2) / 2` (equals `0` for `d = 0, 1, 2`; `2` for `d = 3`; `5` for `d = 4`; `9` for `d = 5`). -/
def wwr_ttDim (d : Nat) : Nat :=
  (d + 1) * (d - 2) / 2

/-- All strictly upper-triangular pairs `(i, j)` in `Fin m x Fin m` (`i.val < j.val`),
    constructed recursively without external libraries. -/
def wwr_upperPairs : (m : Nat) → List (Fin m × Fin m)
  | 0 => []
  | m + 1 =>
      (wwr_upperPairs m).map (fun p => (p.1.castSucc, p.2.castSucc)) ++
      (List.finRange m).map (fun i => (i.castSucc, Fin.last m))

theorem wwr_upperPairs_lt : ∀ {m : Nat} {p : Fin m × Fin m},
    p ∈ wwr_upperPairs m → p.1.val < p.2.val
  | 0, _, h => by simp [wwr_upperPairs] at h
  | m + 1, p, h => by
      simp only [wwr_upperPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨q, hq, rfl⟩ | ⟨i, _, rfl⟩
      · exact wwr_upperPairs_lt (m := m) hq
      · simp [Fin.val_castSucc, Fin.val_last, i.isLt]

theorem wwr_upperPairs_complete : ∀ {m : Nat} (i j : Fin m),
    i.val < j.val → (i, j) ∈ wwr_upperPairs m
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, j, hlt => by
      simp only [wwr_upperPairs, List.mem_append, List.mem_map]
      revert hlt
      refine Fin.lastCases ?_ ?_ j
      · intro hlt
        right
        have hi : i.val < m := by simpa [Fin.val_last] using hlt
        refine ⟨⟨i.val, hi⟩, List.mem_finRange _, ?_⟩
        ext <;> rfl
      · intro j' hlt
        left
        have hi : i.val < m := by
          have := j'.isLt
          have hlt' : i.val < j'.val := hlt
          omega
        refine ⟨(⟨i.val, hi⟩, j'), wwr_upperPairs_complete ⟨i.val, hi⟩ j' hlt, ?_⟩
        ext <;> rfl

private theorem wwr_nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {L : List α} (hL : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hL.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hL.1 (hf y x hfy ▸ hy)

theorem wwr_upperPairs_nodup : ∀ (m : Nat), (wwr_upperPairs m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
      unfold wwr_upperPairs
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact wwr_nodup_map (fun a b h => by
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact Prod.ext (Fin.castSucc_inj.mp h1) (Fin.castSucc_inj.mp h2))
          (wwr_upperPairs_nodup m)
      · exact wwr_nodup_map (fun a b h => by
          exact Fin.castSucc_inj.mp (congrArg Prod.fst h))
          (List.nodup_finRange m)
      · intro x hx y hy hxy
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨p, _, rfl⟩
        rcases hy with ⟨i, _, rfl⟩
        have h2 := congrArg Prod.snd hxy
        exact Fin.castSucc_ne_last p.2 h2

private theorem wwr_consec_mul_step (k : Nat) :
    (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
  calc (k + 2) * (k + 1)
      = ((k + 1) + 1) * (k + 1) := rfl
    _ = (k + 1) * (k + 1) + 1 * (k + 1) := Nat.add_mul (k + 1) 1 (k + 1)
    _ = (k + 1) * k + (k + 1) * 1 + (k + 1) := by rw [Nat.mul_add (k + 1) k 1, Nat.one_mul]
    _ = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_one]; omega

private theorem wwr_consec_mul_even (n : Nat) : (n + 1) * n % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [wwr_consec_mul_step k]; omega

theorem wwr_upperPairs_length : ∀ (m : Nat), (wwr_upperPairs m).length = m * (m - 1) / 2
  | 0 => rfl
  | m + 1 => by
      simp only [wwr_upperPairs, List.length_append, List.length_map, List.length_finRange,
                 wwr_upperPairs_length m]
      cases m with
      | zero => rfl
      | succ k =>
          have hEven : (k + 1) * k % 2 = 0 := wwr_consec_mul_even k
          have hSub1 : k + 1 - 1 = k := by omega
          have hSub2 : k + 1 + 1 - 1 = k + 1 := by omega
          rw [hSub1, hSub2]
          change (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2
          rw [wwr_consec_mul_step k]
          omega

/-- Traceless diagonal basis matrix `D_k = e_{k+1, k+1} - e_{0, 0}` on `Mat (m + 1) (m + 1) R`
    (for `m + 1 = d - 1 >= 1`, `k : Fin m`, so there are `m = d - 2` diagonal basis elements). -/
def wwr_ttDiagBasis {m : Nat} (k : Fin m) : Mat (m + 1) (m + 1) R :=
  fun r c =>
    if r = k.succ ∧ c = k.succ then 1
    else if r = 0 ∧ c = 0 then -1
    else 0

/-- Symmetric off-diagonal basis matrix `S_{i, j} = e_{i, j} + e_{j, i}` for `i.val < j.val`. -/
def wwr_ttOffDiagBasis {n : Nat} (p : Fin n × Fin n) : Mat n n R :=
  fun r c => if (r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1) then 1 else 0

/-- Linear combination of a list of matrices weighted by a coefficient function on indices. -/
def wwr_listSum {α : Type} (f : α → R) : List α → R
  | [] => 0
  | x :: xs => f x + wwr_listSum f xs

theorem wwr_listSum_zero {α : Type} {f : α → R} {L : List α} (h : ∀ x ∈ L, f x = 0) :
    wwr_listSum f L = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [wwr_listSum]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy)), zero_add]

theorem wwr_listSum_single {α : Type} [DecidableEq α] {f : α → R} {L : List α}
    (hNd : L.Nodup) {x0 : α} (hMem : x0 ∈ L) (hOther : ∀ x ∈ L, x ≠ x0 → f x = 0) :
    wwr_listSum f L = f x0 := by
  induction L with
  | nil => cases hMem
  | cons x xs ih =>
      rw [List.nodup_cons] at hNd
      rcases List.mem_cons.mp hMem with rfl | hIn
      · simp only [wwr_listSum]
        rw [wwr_listSum_zero (fun y hy => hOther y (List.mem_cons_of_mem x0 hy) (fun e => hNd.1 (e ▸ hy))),
            add_zero]
      · simp only [wwr_listSum]
        have hne : x ≠ x0 := fun e => hNd.1 (e ▸ hIn)
        rw [hOther x (List.mem_cons_self ..) hne, zero_add]
        exact ih hNd.2 hIn (fun y hy hne' => hOther y (List.mem_cons_of_mem x hy) hne')

/-- Every traceless diagonal basis element `D_k` is symmetric and traceless. -/
theorem wwr_ttDiagBasis_symm_traceless {m : Nat} (k : Fin m) :
    wwr_isSymmetric (wwr_ttDiagBasis k (R := R)) ∧ matTrace (wwr_ttDiagBasis k (R := R)) = 0 := by
  refine ⟨?_, ?_⟩
  · funext r c
    simp only [transpose, wwr_ttDiagBasis]
    by_cases h1 : r = k.succ ∧ c = k.succ
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : c = k.succ ∧ r = k.succ
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : r = 0 ∧ c = 0
        · rcases h3 with ⟨rfl, rfl⟩; simp
        · by_cases h4 : c = 0 ∧ r = 0
          · exact absurd ⟨h4.2, h4.1⟩ h3
          · simp [h3, h4]
  · unfold matTrace
    rw [finSum_succ]
    have h0 : wwr_ttDiagBasis k (R := R) 0 0 = -1 := by
      have hne : (0 : Fin (m + 1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero k)
      simp [wwr_ttDiagBasis, hne]
    have hRest : finSum (fun i : Fin m => wwr_ttDiagBasis k (R := R) i.succ i.succ) = 1 := by
      rw [finSum_eq_single k]
      · simp [wwr_ttDiagBasis]
      · intro i hi
        have hne : i.succ ≠ k.succ := fun e => hi (Fin.succ_inj.mp e)
        simp [wwr_ttDiagBasis, hne, Fin.succ_ne_zero]
    rw [h0, hRest, neg_add]

/-- Every off-diagonal basis element `S_{i, j}` (with `i < j`) is symmetric and traceless. -/
theorem wwr_ttOffDiagBasis_symm_traceless {n : Nat} {p : Fin n × Fin n} (hlt : p.1.val < p.2.val) :
    wwr_isSymmetric (wwr_ttOffDiagBasis p (R := R)) ∧ matTrace (wwr_ttOffDiagBasis p (R := R)) = 0 := by
  refine ⟨?_, ?_⟩
  · funext r c
    simp only [transpose, wwr_ttOffDiagBasis]
    have hiff : ((c = p.1 ∧ r = p.2) ∨ (c = p.2 ∧ r = p.1)) ↔
                ((r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1)) := by
      constructor <;> (rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp)
    by_cases h : (r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1)
    · simp [h, hiff.mpr h]
    · have h' : ¬ ((c = p.1 ∧ r = p.2) ∨ (c = p.2 ∧ r = p.1)) := fun hc => h (hiff.mp hc)
      simp [h, h']
  · unfold matTrace
    apply finSum_eq_zero
    intro i
    simp only [wwr_ttOffDiagBasis]
    have hne : ¬ ((i = p.1 ∧ i = p.2) ∨ (i = p.2 ∧ i = p.1)) := by
      rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩) <;>
        (have hv := congrArg Fin.val h2; omega)
    simp [hne]

/-- General linear combination of the explicit TT basis on `Mat (m + 1) (m + 1) R` (`m + 1 = d - 1`):
    `sum_{k : Fin m} cd(k) D_k + sum_{p in upperPairs (m + 1)} co(p) S_p`. -/
def wwr_ttLinComb {m : Nat} (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R) :
    Mat (m + 1) (m + 1) R :=
  fun r c =>
    finSum (fun k : Fin m => cd k * wwr_ttDiagBasis k r c) +
    wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p r c) (wwr_upperPairs (m + 1))

/-- **Exact Dimension Formula (`wwr_tt_dim_general_d`)**:
    For every `d >= 2` (so transverse dim `m + 1 = d - 1`), the explicit basis has exact size
    `m + (m + 1) * m / 2 = (d + 1) * (d - 2) / 2 = d * (d - 1) / 2 - 1`,
    with `wwr_ttDim 1 = 0`, `wwr_ttDim 2 = 0`, `wwr_ttDim 3 = 2`, and `wwr_ttDim d > 0 <-> d >= 3` -/
theorem wwr_tt_dim_general_d (d : Nat) (hd : 2 ≤ d) :
    (d - 2) + (wwr_upperPairs (d - 1)).length = wwr_ttDim d ∧
    wwr_ttDim d = d * (d - 1) / 2 - 1 ∧
    2 * wwr_ttDim d = (d + 1) * (d - 2) := by
  rw [wwr_upperPairs_length]
  unfold wwr_ttDim
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hEven1 : (k + 1) * k % 2 = 0 := wwr_consec_mul_even k
  have hRel1 : (k + 3) * k = (k + 1) * k + 2 * k := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hRel2 : (k + 2) * (k + 1) = (k + 3) * k + 2 := by
    have h1 : (k + 2) * (k + 1) = k * k + 3 * k + 2 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have h2 : (k + 3) * k = k * k + 3 * k := by rw [Nat.add_mul]
    omega
  have hEven2 : (k + 3) * k % 2 = 0 := by rw [hRel1]; omega
  have hEven3 : (k + 2) * (k + 1) % 2 = 0 := by rw [hRel2]; omega
  have hEq1 : k + (k + 1) * k / 2 = (k + 3) * k / 2 := by rw [hRel1]; omega
  have hEq2 : (k + 3) * k / 2 = (k + 2) * (k + 1) / 2 - 1 := by rw [hRel2]; omega
  have hEq3 : 2 * ((k + 3) * k / 2) = (k + 3) * k := by omega
  simpa using And.intro hEq1 (And.intro hEq2 hEq3)

/-- Exact threshold characterization: `wwr_ttDim d > 0 <-> d >= 3`. -/
theorem wwr_ttDim_pos_iff (d : Nat) : 0 < wwr_ttDim d ↔ 3 ≤ d := by
  unfold wwr_ttDim
  constructor
  · intro h
    by_cases h0 : d = 0
    · subst h0; simp at h
    · by_cases h1 : d = 1
      · subst h1; simp at h
      · by_cases h2 : d = 2
        · subst h2; simp at h
        · omega
  · intro hd
    have h1 : 4 ≤ d + 1 := by omega
    have h2 : 1 ≤ d - 2 := by omega
    have hmul : 4 ≤ (d + 1) * (d - 2) := by
      calc 4 = 4 * 1 := by omega
           _ ≤ (d + 1) * (d - 2) := Nat.mul_le_mul h1 h2
    omega

/-- **General-`d` TT Basis Completeness & Linear Independence (`wwr_tt_basis_complete_and_indep`)**:
    For EVERY `m : Nat` (spatial dim `d = m + 2 >= 2`, transverse dim `m + 1 >= 1`) over ANY
    `CommRingOps R`:
    1. **Spanning / Completeness**: EVERY symmetric traceless `(m + 1) x (m + 1)` matrix `A`
       equals `wwr_ttLinComb (fun k => A k.succ k.succ) (fun p => A p.1 p.2)`.
    2. **Linear Independence**: `wwr_ttLinComb cd co = 0` iff `cd k = 0` for all `k : Fin m`
       AND `co p = 0` for all `p in wwr_upperPairs (m + 1)`.
    3. **Closure**: every `wwr_ttLinComb cd co` is symmetric and traceless. -/
theorem wwr_tt_basis_complete_and_indep (m : Nat) :
    (∀ A : Mat (m + 1) (m + 1) R, wwr_isSymmetric A → matTrace A = 0 →
      A = wwr_ttLinComb (fun k : Fin m => A k.succ k.succ) (fun p => A p.1 p.2)) ∧
    (∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R),
      wwr_ttLinComb cd co = matZero (m + 1) (m + 1) ↔
        (∀ k : Fin m, cd k = 0) ∧ (∀ p ∈ wwr_upperPairs (m + 1), co p = 0)) ∧
    (∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R),
      wwr_isSymmetric (wwr_ttLinComb cd co) ∧ matTrace (wwr_ttLinComb cd co) = 0) := by
  -- Helper entry-evaluation formulas for `wwr_ttLinComb cd co`
  have hDiag0 : ∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R),
      wwr_ttLinComb cd co 0 0 = -finSum cd := by
    intro cd co
    unfold wwr_ttLinComb
    have hOff : wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p 0 0) (wwr_upperPairs (m + 1)) = 0 := by
      apply wwr_listSum_zero
      intro p hp
      have hlt := wwr_upperPairs_lt hp
      have hne : ¬ (((0 : Fin (m + 1)) = p.1 ∧ (0 : Fin (m + 1)) = p.2) ∨
                    ((0 : Fin (m + 1)) = p.2 ∧ (0 : Fin (m + 1)) = p.1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; omega)
      simp [wwr_ttOffDiagBasis, hne, mul_zero]
    rw [hOff, add_zero, ← finSum_neg]
    apply finSum_congr
    intro k
    have hne : (0 : Fin (m + 1)) ≠ k.succ := Ne.symm (Fin.succ_ne_zero k)
    simp [wwr_ttDiagBasis, hne, mul_neg, mul_one]
  have hDiagK : ∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R) (k : Fin m),
      wwr_ttLinComb cd co k.succ k.succ = cd k := by
    intro cd co k
    unfold wwr_ttLinComb
    have hOff : wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p k.succ k.succ)
        (wwr_upperPairs (m + 1)) = 0 := by
      apply wwr_listSum_zero
      intro p hp
      have hlt := wwr_upperPairs_lt hp
      have hne : ¬ ((k.succ = p.1 ∧ k.succ = p.2) ∨ (k.succ = p.2 ∧ k.succ = p.1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; omega)
      simp [wwr_ttOffDiagBasis, hne, mul_zero]
    rw [hOff, add_zero, finSum_eq_single k]
    · simp [wwr_ttDiagBasis, mul_one]
    · intro j hj
      have hne : k.succ ≠ j.succ := fun e => hj (Fin.succ_inj.mp e).symm
      simp [wwr_ttDiagBasis, hne, Fin.succ_ne_zero, mul_zero]
  have hOffLt : ∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R)
      (r c : Fin (m + 1)), r.val < c.val →
      wwr_ttLinComb cd co r c = co (r, c) := by
    intro cd co r c hlt
    unfold wwr_ttLinComb
    have hDiag : finSum (fun k : Fin m => cd k * wwr_ttDiagBasis k r c) = 0 := by
      apply finSum_eq_zero
      intro k
      have hne : r ≠ c := fun e => by have := congrArg Fin.val e; omega
      have h1 : ¬ (r = k.succ ∧ c = k.succ) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
      have h2 : ¬ (r = 0 ∧ c = 0) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
      simp [wwr_ttDiagBasis, h1, h2, mul_zero]
    rw [hDiag, zero_add]
    rw [wwr_listSum_single (wwr_upperPairs_nodup (m + 1)) (wwr_upperPairs_complete r c hlt)]
    · simp [wwr_ttOffDiagBasis, mul_one]
    · intro p hp hne
      have hplt := wwr_upperPairs_lt hp
      have hNotMatch : ¬ ((r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne rfl
        · omega
      simp [wwr_ttOffDiagBasis, hNotMatch, mul_zero]
  have hOffGt : ∀ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R)
      (r c : Fin (m + 1)), c.val < r.val →
      wwr_ttLinComb cd co r c = co (c, r) := by
    intro cd co r c hlt
    unfold wwr_ttLinComb
    have hDiag : finSum (fun k : Fin m => cd k * wwr_ttDiagBasis k r c) = 0 := by
      apply finSum_eq_zero
      intro k
      have hne : r ≠ c := fun e => by have := congrArg Fin.val e; omega
      have h1 : ¬ (r = k.succ ∧ c = k.succ) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
      have h2 : ¬ (r = 0 ∧ c = 0) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
      simp [wwr_ttDiagBasis, h1, h2, mul_zero]
    rw [hDiag, zero_add]
    rw [wwr_listSum_single (wwr_upperPairs_nodup (m + 1)) (wwr_upperPairs_complete c r hlt)]
    · simp [wwr_ttOffDiagBasis, mul_one]
    · intro p hp hne
      have hplt := wwr_upperPairs_lt hp
      have hNotMatch : ¬ ((r = p.1 ∧ c = p.2) ∨ (r = p.2 ∧ c = p.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · omega
        · exact hne rfl
      simp [wwr_ttOffDiagBasis, hNotMatch, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Completeness (spanning)
    intro A hSym hTr
    funext r c
    rcases Nat.lt_trichotomy r.val c.val with hlt | heq | hgt
    · rw [hOffLt _ _ r c hlt]
    · have hrc : r = c := Fin.ext heq
      subst hrc
      refine Fin.cases ?_ ?_ r
      · rw [hDiag0]
        unfold matTrace at hTr
        rw [finSum_succ] at hTr
        exact eq_neg_of_add_eq_zero hTr
      · intro k
        rw [hDiagK]
    · rw [hOffGt _ _ r c hgt]
      exact (congrFun (congrFun hSym r) c).symm
  · -- 2. Linear independence
    intro cd co
    constructor
    · intro hZ
      refine ⟨fun k => ?_, fun p hp => ?_⟩
      · have hk := congrFun (congrFun hZ k.succ) k.succ
        rw [hDiagK] at hk; exact hk
      · have hlt := wwr_upperPairs_lt hp
        have hpz := congrFun (congrFun hZ p.1) p.2
        rw [hOffLt _ _ p.1 p.2 hlt] at hpz; exact hpz
    · rintro ⟨hcd, hco⟩
      funext r c
      rcases Nat.lt_trichotomy r.val c.val with hlt | heq | hgt
      · rw [hOffLt _ _ r c hlt, hco (r, c) (wwr_upperPairs_complete r c hlt)]; rfl
      · have hrc : r = c := Fin.ext heq
        subst hrc
        refine Fin.cases ?_ ?_ r
        · rw [hDiag0, finSum_eq_zero hcd, neg_zero]; rfl
        · intro k
          rw [hDiagK, hcd k]; rfl
      · rw [hOffGt _ _ r c hgt, hco (c, r) (wwr_upperPairs_complete c r hgt)]; rfl
  · -- 3. Closure (symmetric & traceless)
    intro cd co
    refine ⟨?_, ?_⟩
    · funext r c
      rcases Nat.lt_trichotomy r.val c.val with hlt | heq | hgt
      · show wwr_ttLinComb cd co c r = wwr_ttLinComb cd co r c
        rw [hOffGt _ _ c r hlt, hOffLt _ _ r c hlt]
      · have hrc : r = c := Fin.ext heq; subst hrc; rfl
      · show wwr_ttLinComb cd co c r = wwr_ttLinComb cd co r c
        rw [hOffLt _ _ c r hgt, hOffGt _ _ r c hgt]
    · unfold matTrace
      rw [finSum_succ, hDiag0, finSum_congr (fun k => hDiagK cd co k), neg_add]

/-- **End-to-End General-`d` Harmonic Gauge-Quotient Basis Theorem**:
    For every `d = m + 2 >= 2`, every symmetric harmonic `(d + 1) x (d + 1)` metric perturbation `h`
    decomposes UNIQUELY as `embedTT (wwr_ttLinComb cd co) + delta_xi` (with exact basis size
    `wwr_ttDim d = (d + 1)(d - 2) / 2`) -/
theorem wwr_general_d_harmonic_basis_quotient {m : Nat} {inv2 : R} (h2 : inv2 + inv2 = 1)
    (h : Mat (m + 3) (m + 3) R) (hSym : wwr_isSymmetric h) (hHarm : wwr_isHarmonic inv2 h) :
    ∃ (cd : Fin m → R) (co : Fin (m + 1) × Fin (m + 1) → R) (xi : Fin (m + 3) → R),
      h = matAdd (wwr_embedTT (wwr_ttLinComb cd co)) (wwr_pureGauge xi) ∧
      (∀ cd' co' xi',
        h = matAdd (wwr_embedTT (wwr_ttLinComb cd' co')) (wwr_pureGauge xi') →
        cd = cd' ∧ (∀ p ∈ wwr_upperPairs (m + 1), co p = co' p) ∧ xi = xi') := by
  obtain ⟨hTSym, hTTr, hDec, _⟩ := wwr_harmonic_gauge_quotient_decomp (m := m + 1) h2 hSym hHarm
  obtain ⟨hSpan, hIndep, _⟩ := wwr_tt_basis_complete_and_indep (R := R) m
  let A := wwr_extractTransverse h
  let cd : Fin m → R := fun k => A k.succ k.succ
  let co : Fin (m + 1) × Fin (m + 1) → R := fun p => A p.1 p.2
  let xi := wwr_harmonicGaugeVec inv2 h
  have hA : A = wwr_ttLinComb cd co := hSpan A hTSym hTTr
  have hMain : h = matAdd (wwr_embedTT (wwr_ttLinComb cd co)) (wwr_pureGauge xi) := by
    rw [← hA]; exact hDec
  refine ⟨cd, co, xi, hMain, ?_⟩
  intro cd' co' xi' hAlt
  have hEq : matAdd (wwr_embedTT (wwr_ttLinComb cd co)) (wwr_pureGauge xi) =
             matAdd (wwr_embedTT (wwr_ttLinComb cd' co')) (wwr_pureGauge xi') :=
    hMain.symm.trans hAlt
  obtain ⟨hMat, hXi⟩ := (wwr_tt_plus_pureGauge_unique h2 _ _ xi xi').mp hEq
  have hDiffZero : wwr_ttLinComb (fun k => cd k - cd' k) (fun p => co p - co' p) =
      matZero (m + 1) (m + 1) := by
    funext r c
    have hrc := congrFun (congrFun hMat r) c
    unfold wwr_ttLinComb at hrc ⊢
    have h1 : finSum (fun k : Fin m => (cd k - cd' k) * wwr_ttDiagBasis k r c) =
        finSum (fun k : Fin m => cd k * wwr_ttDiagBasis k r c) -
        finSum (fun k : Fin m => cd' k * wwr_ttDiagBasis k r c) := by
      rw [← finSum_sub]
      exact finSum_congr (fun k => sub_mul _ _ _)
    have h2l : ∀ L : List (Fin (m + 1) × Fin (m + 1)),
        wwr_listSum (fun p => (co p - co' p) * wwr_ttOffDiagBasis p r c) L =
        wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p r c) L -
        wwr_listSum (fun p => co' p * wwr_ttOffDiagBasis p r c) L := by
      intro L
      induction L with
      | nil => simp [wwr_listSum, sub_self]
      | cons x xs ih =>
          simp only [wwr_listSum, ih]
          poly_ring_r
    rw [h1, h2l]
    calc (finSum (fun k => cd k * wwr_ttDiagBasis k r c) -
          finSum (fun k => cd' k * wwr_ttDiagBasis k r c)) +
         (wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p r c) (wwr_upperPairs (m + 1)) -
          wwr_listSum (fun p => co' p * wwr_ttOffDiagBasis p r c) (wwr_upperPairs (m + 1)))
        = (finSum (fun k => cd k * wwr_ttDiagBasis k r c) +
           wwr_listSum (fun p => co p * wwr_ttOffDiagBasis p r c) (wwr_upperPairs (m + 1))) -
          (finSum (fun k => cd' k * wwr_ttDiagBasis k r c) +
           wwr_listSum (fun p => co' p * wwr_ttOffDiagBasis p r c) (wwr_upperPairs (m + 1))) := by
            poly_ring_r
      _ = 0 := by rw [hrc, sub_self]
  obtain ⟨hcd0, hco0⟩ := (hIndep _ _).mp hDiffZero
  refine ⟨funext (fun k => (sub_eq_zero_iff _ _).mp (hcd0 k)),
          fun p hp => (sub_eq_zero_iff _ _).mp (hco0 p hp),
          hXi⟩

end GravitonTTThreshold

/-! ### Part 3: Resolving Open Problem `U1` — Positive-Mass ADM Unscreenability vs. Exact `k`-Cube Parity Multipole Cancellation -/

section U1MultipoleCancellation

/-! #### Part 3A: Unscreenable Positive-Mass ADM Monopole & Boundary Gauss-Flux Distinguishability -/

section ADMUnscreenability

open LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- Total ADM mass-energy `M_ADM = sum_p m_p` of an `n`-particle configuration. -/
def wwr_admMass {n : Nat} (masses : Fin n → R) : R :=
  finSum masses

/-- Linearized ADM boundary Gauss flux `Phi_ADM = kappa * M_ADM` (`kappa > 0`, e.g. `4 pi G`). -/
def wwr_admGaussFlux (kappa M : R) : R :=
  kappa * M

theorem wwr_finSum_le_finSum {n : Nat} {f g : Fin n → R}
    (h : ∀ i, le (f i) (g i)) : le (finSum f) (finSum g) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact Or.inl (lt_trans (add_lt_add_right h1 _) (add_lt_add_left h2 _))
        · rw [h2]; exact Or.inl (add_lt_add_right h1 _)
      · rw [h1]
        rcases h2 with h2 | h2
        · exact Or.inl (add_lt_add_left h2 _)
        · rw [h2]; exact le_refl _

theorem wwr_finSum_const {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = natCast n * c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ n ih =>
      simp only [finSum, ih, natCast_succ, right_distrib, one_mul]

theorem wwr_natCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : R) < natCast n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
      induction k with
      | zero => rw [natCast_one]; exact zero_lt_one
      | succ m ih =>
          rw [natCast_succ]
          exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

/-- **Unscreenable Positive-Mass ADM Monopole (`wwr_adm_positive_mass_unscreenable`)**:
    Over any `LinearOrderedCommRing R`:
    1. When `n >= 1` baryons each carry rest mass `m_p >= m_B > 0`, total ADM mass satisfies
       `M_ADM >= n * m_B > 0` and cannot vanish (no gravitational monopole screening,
       in contrast to signed QED charges `+q + (-q) = 0`).
    2. Boundary ADM Gauss flux `Phi_ADM = kappa * M_ADM` (`kappa > 0`) is strictly positive.
    3. Distinct ADM mass-energy eigenstates (`M_1 < M_2`, or `M_1 != M_2`) produce strictly
       distinct boundary ADM fluxes (`Phi_1 < Phi_2`, resp. `Phi_1 != Phi_2`). -/
theorem wwr_adm_positive_mass_unscreenable {n : Nat} (hn : 0 < n)
    {mB kappa : R} (hmB : 0 < mB) (hkap : 0 < kappa)
    {masses : Fin n → R} (hFloor : ∀ p : Fin n, le mB (masses p)) :
    le (natCast n * mB) (wwr_admMass masses) ∧
    0 < wwr_admMass masses ∧
    wwr_admMass masses ≠ 0 ∧
    0 < wwr_admGaussFlux kappa (wwr_admMass masses) ∧
    (∀ M1 M2 : R, M1 < M2 → wwr_admGaussFlux kappa M1 < wwr_admGaussFlux kappa M2) ∧
    (∀ M1 M2 : R, M1 ≠ M2 → wwr_admGaussFlux kappa M1 ≠ wwr_admGaussFlux kappa M2) ∧
    (∀ q : R, q + (-q) = 0) := by
  have hLower : le (natCast n * mB) (wwr_admMass masses) := by
    unfold wwr_admMass
    rw [← wwr_finSum_const mB]
    exact wwr_finSum_le_finSum hFloor
  have hNM : (0 : R) < natCast n * mB := mul_pos (wwr_natCast_pos_of_pos hn) hmB
  have hPos : 0 < wwr_admMass masses := lt_of_lt_of_le hNM hLower
  have hNe : wwr_admMass masses ≠ 0 := (ne_of_lt hPos).symm
  have hFluxPos : 0 < wwr_admGaussFlux kappa (wwr_admMass masses) := mul_pos hkap hPos
  have hStrictMono : ∀ M1 M2 : R, M1 < M2 → wwr_admGaussFlux kappa M1 < wwr_admGaussFlux kappa M2 := by
    intro M1 M2 hlt
    unfold wwr_admGaussFlux
    have hDiff : 0 < M2 - M1 := (sub_pos_iff M2 M1).mpr hlt
    have hMul : 0 < kappa * M2 - kappa * M1 := by
      rw [← mul_sub]; exact mul_pos hkap hDiff
    exact (sub_pos_iff _ _).mp hMul
  have hInj : ∀ M1 M2 : R, M1 ≠ M2 → wwr_admGaussFlux kappa M1 ≠ wwr_admGaussFlux kappa M2 := by
    intro M1 M2 hne
    rcases lt_trichotomy M1 M2 with hlt | heq | hgt
    · exact ne_of_lt (hStrictMono M1 M2 hlt)
    · exact absurd heq hne
    · exact (ne_of_lt (hStrictMono M2 M1 hgt)).symm
  exact ⟨hLower, hPos, hNe, hFluxPos, hStrictMono, hInj, fun q => add_neg q⟩

end ADMUnscreenability

/-! #### Part 3B: Explicit 3D Tetrahedral 4-Baryon Qubit (`k = 3`, Zero Quadrupole, Octupole Separation) -/

section TetrahedralQuadrupole

variable {R : Type} [CommRingOps R]

/-- Even-parity tetrahedral vertices `T_+ = {(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}` in `R^3`. -/
def wwr_tetraEven : Fin 4 → Fin 3 → R :=
  fun p i =>
    match p.val, i.val with
    | 0, 0 => 1  | 0, 1 => 1  | 0, 2 => 1
    | 1, 0 => 1  | 1, 1 => -1 | 1, 2 => -1
    | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => -1
    | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1
    | _, _ => 0

/-- Odd-parity dual tetrahedral vertices `T_- = {(-1,-1,-1), (-1,1,1), (1,-1,1), (1,1,-1)}` in `R^3`. -/
def wwr_tetraOdd : Fin 4 → Fin 3 → R :=
  fun p i => -(wwr_tetraEven p i)

/-- Monopole mass (`l = 0`) of `n` equal-mass baryons `m_B`. -/
def wwr_monopole (n : Nat) (mB : R) : R :=
  finSum (fun _ : Fin n => mB)

/-- Gravitational dipole vector (`l = 1`): `D_i = sum_p m_B * x_{p, i}`. -/
def wwr_dipole {n : Nat} (mB : R) (pos : Fin n → Fin 3 → R) : Fin 3 → R :=
  fun i => finSum (fun p : Fin n => mB * pos p i)

/-- Euclidean squared radius `|x|^2 = x_0^2 + x_1^2 + x_2^2` in 3D. -/
def wwr_normSq3 (x : Fin 3 → R) : R :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2

/-- Traceless gravitational quadrupole tensor (`l = 2`):
    `Q_{i j} = sum_p m_B * (3 x_{p, i} x_{p, j} - delta_{i j} |x_p|^2)`. -/
def wwr_quadrupole {n : Nat} (mB : R) (pos : Fin n → Fin 3 → R) : Mat 3 3 R :=
  fun i j =>
    finSum (fun p : Fin n =>
      mB * (natCast 3 * pos p i * pos p j - (if i = j then 1 else 0) * wwr_normSq3 (pos p)))

/-- Cubic gravitational octupole observable (`l = 3`): `O_{012} = sum_p m_B * x_{p,0} x_{p,1} x_{p,2}`. -/
def wwr_octupoleXYZ {n : Nat} (mB : R) (pos : Fin n → Fin 3 → R) : R :=
  finSum (fun p : Fin n => mB * (pos p 0 * pos p 1 * pos p 2))

/-- For EVERY 3D particle configuration, `wwr_quadrupole mB pos` is symmetric and traceless. -/
theorem wwr_quadrupole_symm_traceless {n : Nat} (mB : R) (pos : Fin n → Fin 3 → R) :
    wwr_isSymmetric (wwr_quadrupole mB pos) ∧ matTrace (wwr_quadrupole mB pos) = 0 := by
  refine ⟨?_, ?_⟩
  · funext i j
    simp only [transpose, wwr_quadrupole]
    apply finSum_congr
    intro p
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := fun e => h e.symm
      simp only [h, h', ↓reduceIte]; poly_ring_r
  · unfold matTrace wwr_quadrupole
    rw [wwr_finSum_3, ← finSum_add, ← finSum_add]
    apply finSum_eq_zero
    intro p
    simp only [↓reduceIte, wwr_normSq3]
    poly_ring_r

/-- **Explicit 3D Tetrahedral 4-Baryon Qubit (`k = 3`, `wwr_tetrahedral_dual_rail_quadrupole_zero`)**:
    Placing 4 positive-mass baryons (`m_B`) on `T_+` (even parity, `|0_L>`) vs. `T_-` (odd parity, `|1_L>`):
    1. Identical monopole mass `4 m_B` (`l = 0`),
    2. Identical zero dipole vector `(0, 0, 0)` (`l = 1`),
    3. Identical ZERO traceless `3 x 3` gravitational quadrupole tensor `Q_{ij}(T_+) = Q_{ij}(T_-) = 0`
       across ALL 9 components (`l = 2`),
    4. First separation at octupole (`l = 3`): `O_{012}(T_+) = +4 m_B`, `O_{012}(T_-) = -4 m_B`,
       difference `O_{012}(T_+) - O_{012}(T_-) = 8 m_B`. -/
theorem wwr_tetrahedral_dual_rail_quadrupole_zero (mB : R) :
    wwr_monopole 4 mB = natCast 4 * mB ∧
    wwr_dipole mB (wwr_tetraEven (R := R)) = wwr_vecZero 3 ∧
    wwr_dipole mB (wwr_tetraOdd (R := R)) = wwr_vecZero 3 ∧
    wwr_quadrupole mB (wwr_tetraEven (R := R)) = matZero 3 3 ∧
    wwr_quadrupole mB (wwr_tetraOdd (R := R)) = matZero 3 3 ∧
    wwr_octupoleXYZ mB (wwr_tetraEven (R := R)) = natCast 4 * mB ∧
    wwr_octupoleXYZ mB (wwr_tetraOdd (R := R)) = -(natCast 4 * mB) ∧
    wwr_octupoleXYZ mB (wwr_tetraEven (R := R)) - wwr_octupoleXYZ mB (wwr_tetraOdd (R := R)) =
      natCast 8 * mB := by
  have hMono : wwr_monopole 4 mB = natCast 4 * mB := by
    simp only [wwr_monopole, wwr_finSum_4]; poly_ring_r
  have hDipE : wwr_dipole mB (wwr_tetraEven (R := R)) = wwr_vecZero 3 := by
    funext i; revert i
    refine wwr_fin3_cases ?_ ?_ ?_ <;>
      (simp [wwr_dipole, wwr_finSum_4, wwr_tetraEven, wwr_vecZero]; poly_ring_r)
  have hDipO : wwr_dipole mB (wwr_tetraOdd (R := R)) = wwr_vecZero 3 := by
    funext i; revert i
    refine wwr_fin3_cases ?_ ?_ ?_ <;>
      (simp [wwr_dipole, wwr_finSum_4, wwr_tetraOdd, wwr_tetraEven, wwr_vecZero]; poly_ring_r)
  have hQuadE : wwr_quadrupole mB (wwr_tetraEven (R := R)) = matZero 3 3 := by
    funext i j; revert i j
    refine wwr_fin3_cases ?_ ?_ ?_ <;> refine wwr_fin3_cases ?_ ?_ ?_ <;>
      (simp [wwr_quadrupole, wwr_finSum_4, wwr_tetraEven, wwr_normSq3, matZero]; poly_ring_r)
  have hQuadO : wwr_quadrupole mB (wwr_tetraOdd (R := R)) = matZero 3 3 := by
    funext i j; revert i j
    refine wwr_fin3_cases ?_ ?_ ?_ <;> refine wwr_fin3_cases ?_ ?_ ?_ <;>
      (simp [wwr_quadrupole, wwr_finSum_4, wwr_tetraOdd, wwr_tetraEven, wwr_normSq3, matZero]; poly_ring_r)
  have hOctE : wwr_octupoleXYZ mB (wwr_tetraEven (R := R)) = natCast 4 * mB := by
    simp [wwr_octupoleXYZ, wwr_finSum_4, wwr_tetraEven]; poly_ring_r
  have hOctO : wwr_octupoleXYZ mB (wwr_tetraOdd (R := R)) = -(natCast 4 * mB) := by
    simp [wwr_octupoleXYZ, wwr_finSum_4, wwr_tetraOdd, wwr_tetraEven]; poly_ring_r
  refine ⟨hMono, hDipE, hDipO, hQuadE, hQuadO, hOctE, hOctO, ?_⟩
  rw [hOctE, hOctO]; poly_ring_r

end TetrahedralQuadrupole

/-! #### Part 3C: General `k`-Cube Parity Multipole Cancellation for ALL Polynomials of Degree `< k` -/

section GeneralHypercubeMultipoles

variable {R : Type} [CommRingOps R]

/-- Structural finite sum over the `k`-dimensional Boolean hypercube `{0, 1}^k`. -/
def wwr_cubeSum : {k : Nat} → ((Fin k → Bool) → R) → R
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      wwr_cubeSum (fun u => f (Fin.cases false u)) +
      wwr_cubeSum (fun u => f (Fin.cases true u))

theorem wwr_cubeSum_congr : ∀ {k : Nat} {f g : (Fin k → Bool) → R},
    (∀ b, f b = g b) → wwr_cubeSum f = wwr_cubeSum g
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h => by
      simp only [wwr_cubeSum]
      rw [wwr_cubeSum_congr (k := k) (fun u => h (Fin.cases false u)),
          wwr_cubeSum_congr (k := k) (fun u => h (Fin.cases true u))]

theorem wwr_cubeSum_zero : ∀ {k : Nat}, wwr_cubeSum (fun _ : Fin k → Bool => (0 : R)) = 0
  | 0 => rfl
  | k + 1 => by simp only [wwr_cubeSum, wwr_cubeSum_zero (k := k), add_zero]

theorem wwr_cubeSum_add : ∀ {k : Nat} (f g : (Fin k → Bool) → R),
    wwr_cubeSum (fun b => f b + g b) = wwr_cubeSum f + wwr_cubeSum g
  | 0, _, _ => rfl
  | k + 1, f, g => by
      simp only [wwr_cubeSum, wwr_cubeSum_add (k := k)]
      poly_ring_r

theorem wwr_cubeSum_neg : ∀ {k : Nat} (f : (Fin k → Bool) → R),
    wwr_cubeSum (fun b => -(f b)) = -(wwr_cubeSum f)
  | 0, _ => rfl
  | k + 1, f => by
      simp only [wwr_cubeSum, wwr_cubeSum_neg (k := k)]
      exact (neg_add_distrib _ _).symm

theorem wwr_cubeSum_sub {k : Nat} (f g : (Fin k → Bool) → R) :
    wwr_cubeSum (fun b => f b - g b) = wwr_cubeSum f - wwr_cubeSum g := by
  rw [wwr_cubeSum_congr (fun b => sub_eq_add_neg (f b) (g b)), wwr_cubeSum_add, wwr_cubeSum_neg,
      sub_eq_add_neg]

theorem wwr_cubeSum_mul_left : ∀ {k : Nat} (c : R) (f : (Fin k → Bool) → R),
    wwr_cubeSum (fun b => c * f b) = c * wwr_cubeSum f
  | 0, _, _ => rfl
  | k + 1, c, f => by
      simp only [wwr_cubeSum, wwr_cubeSum_mul_left (k := k)]
      exact (left_distrib _ _ _).symm

theorem wwr_cubeSum_const : ∀ {k : Nat} (c : R),
    wwr_cubeSum (fun _ : Fin k → Bool => c) = natCast (twoPow k) * c
  | 0, c => by simp only [wwr_cubeSum, twoPow, natCast_one, one_mul]
  | k + 1, c => by
      simp only [wwr_cubeSum, wwr_cubeSum_const (k := k), twoPow]
      rw [natCast_mul, natCast_two_eq_one_add_one]
      poly_ring_r

/-- Concrete bijection `Fin (twoPow k) -> (Fin k -> Bool)` enumerating all `2^k` vertices. -/
def wwr_bitsOfFin : (k : Nat) → Fin (twoPow k) → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, x =>
      if h : x.val < twoPow k then
        Fin.cases false (wwr_bitsOfFin k ⟨x.val, h⟩)
      else
        Fin.cases true (wwr_bitsOfFin k ⟨x.val - twoPow k, by
          have hx := x.isLt; simp only [twoPow] at hx; omega⟩)

private theorem wwr_finSum_cast {m n : Nat} (h : m = n) (g : Fin m → R) :
    finSum g = finSum (fun i : Fin n => g (Fin.cast h.symm i)) := by
  subst h; rfl

/-- Helper: splitting `finSum` over `Fin (n * 2)` into lower and upper halves of size `n`. -/
private theorem wwr_finSum_mul_two {n : Nat} (g : Fin (n * 2) → R) :
    finSum g =
      finSum (fun i : Fin n => g ⟨i.val, by have := i.isLt; omega⟩) +
      finSum (fun j : Fin n => g ⟨n + j.val, by have := j.isLt; omega⟩) := by
  rw [wwr_finSum_cast (Nat.mul_two n) g, finSum_split]
  congr 1

/-- Exact bridge: `wwr_cubeSum f = finSum (fun x : Fin (twoPow k) => f (wwr_bitsOfFin k x))`. -/
theorem wwr_cubeSum_eq_finSum : ∀ {k : Nat} (f : (Fin k → Bool) → R),
    wwr_cubeSum f = finSum (fun x : Fin (twoPow k) => f (wwr_bitsOfFin k x))
  | 0, f => by
      simp only [wwr_cubeSum, finSum, zero_add]
      rfl
  | k + 1, f => by
      simp only [wwr_cubeSum, wwr_cubeSum_eq_finSum (k := k)]
      change _ = finSum (fun x : Fin (twoPow k * 2) => f (wwr_bitsOfFin (k + 1) x))
      rw [wwr_finSum_mul_two]
      congr 1
      · apply finSum_congr
        intro i
        have hi : i.val < twoPow k := i.isLt
        simp only [wwr_bitsOfFin, hi, ↓reduceDIte]
      · apply finSum_congr
        intro j
        have hnot : ¬ (twoPow k + j.val < twoPow k) := by omega
        simp only [wwr_bitsOfFin, hnot, ↓reduceDIte]
        have hsub : (⟨twoPow k + j.val - twoPow k, by omega⟩ : Fin (twoPow k)) = j := by
          ext; dsimp; omega
        rw [hsub]

/-- Parity of a bitvector `b : Fin k -> Bool` (`false` = even, `true` = odd). -/
def wwr_bitParity : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, b => xor (b 0) (wwr_bitParity (fun i : Fin k => b i.succ))

/-- Signed parity weight `(-1)^{parity(b)} in {+1, -1}` in any `CommRingOps R`. -/
def wwr_paritySign {k : Nat} (b : Fin k → Bool) : R :=
  match wwr_bitParity b with
  | true => -1
  | false => 1

theorem wwr_paritySign_cons {k : Nat} (bit : Bool) (u : Fin k → Bool) :
    wwr_paritySign (R := R) (Fin.cases bit u) =
      (match bit with | true => (-1 : R) | false => 1) * wwr_paritySign u := by
  have hPar : wwr_bitParity (Fin.cases bit u) = xor bit (wwr_bitParity u) := rfl
  unfold wwr_paritySign
  rw [hPar]
  cases bit <;> cases wwr_bitParity u <;> simp <;> poly_ring_r

/-- Explicit `2^m` enumeration of ALL even-parity vertices of `{0, 1}^{m + 1}` (`k = m + 1 >= 1`). -/
def wwr_evenCubeVertex {m : Nat} (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cases (wwr_bitParity u) u

/-- Explicit `2^m` enumeration of ALL odd-parity vertices of `{0, 1}^{m + 1}` (`k = m + 1 >= 1`). -/
def wwr_oddCubeVertex {m : Nat} (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cases (!(wwr_bitParity u)) u

theorem wwr_evenCubeVertex_parity {m : Nat} (u : Fin m → Bool) :
    wwr_bitParity (wwr_evenCubeVertex u) = false := by
  simp only [wwr_bitParity, wwr_evenCubeVertex, Fin.cases_zero, Fin.cases_succ]
  cases wwr_bitParity u <;> rfl

theorem wwr_oddCubeVertex_parity {m : Nat} (u : Fin m → Bool) :
    wwr_bitParity (wwr_oddCubeVertex u) = true := by
  simp only [wwr_bitParity, wwr_oddCubeVertex, Fin.cases_zero, Fin.cases_succ]
  cases wwr_bitParity u <;> rfl

/-- Exact bridge: `sum_{even} g - sum_{odd} g = sum_{b in {0,1}^{m+1}} (-1)^{parity(b)} g(b)`. -/
theorem wwr_even_sub_odd_eq_paritySum {m : Nat} (g : (Fin (m + 1) → Bool) → R) :
    wwr_cubeSum (fun u : Fin m → Bool => g (wwr_evenCubeVertex u)) -
    wwr_cubeSum (fun u : Fin m → Bool => g (wwr_oddCubeVertex u)) =
    wwr_cubeSum (fun b : Fin (m + 1) → Bool => wwr_paritySign b * g b) := by
  rw [← wwr_cubeSum_sub]
  simp only [wwr_cubeSum]
  rw [← wwr_cubeSum_add]
  apply wwr_cubeSum_congr
  intro u
  rw [wwr_paritySign_cons false u, wwr_paritySign_cons true u]
  unfold wwr_evenCubeVertex wwr_oddCubeVertex wwr_paritySign
  cases wwr_bitParity u <;> simp <;> poly_ring_r

/-- Coordinate-flip involution `b -> b xor e_a` on `{0, 1}^k`. -/
def wwr_flipBit {k : Nat} (a : Fin k) (b : Fin k → Bool) : Fin k → Bool :=
  fun i => if i = a then !(b i) else b i

/-- **Omitted-Coordinate Involution Cancellation (`wwr_paritySum_eq_zero_of_indep`)**:
    Whenever `g : (Fin k -> Bool) -> R` is independent of some coordinate `a : Fin k`
    (`g (flip a b) = g b` for all `b`), its parity-signed hypercube sum vanishes identically -/
theorem wwr_paritySum_eq_zero_of_indep : ∀ {k : Nat} (a : Fin k) (g : (Fin k → Bool) → R),
    (∀ b : Fin k → Bool, g (wwr_flipBit a b) = g b) →
    wwr_cubeSum (fun b : Fin k → Bool => wwr_paritySign b * g b) = 0
  | 0, a, _, _ => Fin.elim0 a
  | k + 1, a, g, hIndep => by
      revert hIndep
      refine Fin.cases ?_ ?_ a
      · intro hIndep
        simp only [wwr_cubeSum]
        have hNegHalf :
            wwr_cubeSum (fun u : Fin k → Bool =>
              wwr_paritySign (Fin.cases true u) * g (Fin.cases true u)) =
            -(wwr_cubeSum (fun u : Fin k → Bool =>
              wwr_paritySign (Fin.cases false u) * g (Fin.cases false u))) := by
          rw [← wwr_cubeSum_neg]
          apply wwr_cubeSum_congr
          intro u
          have hEq : Fin.cases true u = wwr_flipBit 0 (Fin.cases false u) := by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp [wwr_flipBit]
            · intro j; simp [wwr_flipBit, Fin.succ_ne_zero]
          rw [hEq, hIndep (Fin.cases false u), ← hEq]
          rw [wwr_paritySign_cons true u, wwr_paritySign_cons false u]
          poly_ring_r
        rw [hNegHalf, add_neg]
      · intro j hIndep
        simp only [wwr_cubeSum]
        have hStep : ∀ (bit : Bool),
            wwr_cubeSum (fun u : Fin k → Bool =>
              wwr_paritySign (Fin.cases bit u) * g (Fin.cases bit u)) = 0 := by
          intro bit
          rw [wwr_cubeSum_congr (fun u => by rw [wwr_paritySign_cons bit u, mul_assoc]),
              wwr_cubeSum_mul_left]
          have hSub : ∀ u : Fin k → Bool,
              g (Fin.cases bit (wwr_flipBit j u)) = g (Fin.cases bit u) := by
            intro u
            have hFlip : Fin.cases bit (wwr_flipBit j u) = wwr_flipBit j.succ (Fin.cases bit u) := by
              funext i
              refine Fin.cases ?_ ?_ i
              · have hne : (0 : Fin (k + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
                simp [wwr_flipBit, hne]
              · intro r
                simp only [Fin.cases_succ, wwr_flipBit]
                by_cases h : r = j
                · subst h; simp
                · have h' : r.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e)
                  simp [h, h']
            rw [hFlip]
            exact hIndep (Fin.cases bit u)
          rw [wwr_paritySum_eq_zero_of_indep j (fun u => g (Fin.cases bit u)) hSub, mul_zero]
        rw [hStep false, hStep true, add_zero]

/-- Constructive list membership decision (zero `Classical.choice`). -/
private theorem wwr_listMem_dec {α : Type} [DecidableEq α] (x : α) :
    ∀ (L : List α), (x ∈ L) ∨ (x ∉ L)
  | [] => Or.inr (fun h => by cases h)
  | y :: ys =>
      if hxy : x = y then Or.inl (hxy ▸ List.mem_cons_self ..)
      else match wwr_listMem_dec x ys with
           | Or.inl h => Or.inl (List.mem_cons_of_mem y h)
           | Or.inr hn => Or.inr (fun h => by
               rcases List.mem_cons.mp h with rfl | h'
               · exact hxy rfl
               · exact hn h')

/-- Constructive single-occurrence list erasure (zero `Classical.choice`). -/
private def wwr_listErase {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: wwr_listErase x ys

private theorem wwr_mem_listErase_of_ne {α : Type} [DecidableEq α] {x y : α} {S : List α}
    (hne : y ≠ x) (hy : y ∈ S) : y ∈ wwr_listErase x S := by
  induction S with
  | nil => cases hy
  | cons z zs ih =>
      simp only [wwr_listErase]
      rcases List.mem_cons.mp hy with rfl | hyz
      · simp only [hne, ↓reduceIte]; exact List.mem_cons_self ..
      · by_cases hzx : z = x
        · simp only [hzx, ↓reduceIte]; exact hyz
        · simp only [hzx, ↓reduceIte]; exact List.mem_cons_of_mem z (ih hyz)

private theorem wwr_length_listErase_of_mem {α : Type} [DecidableEq α] {x : α} {S : List α}
    (hx : x ∈ S) : (wwr_listErase x S).length + 1 = S.length := by
  induction S with
  | nil => cases hx
  | cons z zs ih =>
      simp only [wwr_listErase]
      by_cases hzx : z = x
      · simp only [hzx, ↓reduceIte]; rfl
      · simp only [hzx, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hxz
        · exact absurd rfl hzx
        · simp only [List.length_cons]
          have := ih hxz; omega

/-- Constructive `Nodup` pigeonhole lemma (zero `Classical.choice`):
    if every element of a duplicate-free list `L` belongs to `S`, then `L.length <= S.length`. -/
private theorem wwr_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {L S : List α}, L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, S, hNd, hSub => by
      rw [List.nodup_cons] at hNd
      have hxS : x ∈ S := hSub x (List.mem_cons_self ..)
      have hSub' : ∀ y ∈ xs, y ∈ wwr_listErase x S := by
        intro y hy
        have hne : y ≠ x := fun e => hNd.1 (by subst e; exact hy)
        exact wwr_mem_listErase_of_ne hne (hSub y (List.mem_cons_of_mem x hy))
      have hRec := wwr_nodup_length_le_of_subset hNd.2 hSub'
      have hEraseLen : (wwr_listErase x S).length + 1 = S.length :=
        wwr_length_listErase_of_mem hxS
      simp only [List.length_cons]
      omega

/-- Constructive omitted-coordinate finder (zero `Classical.choice`):
    every list `S : List (Fin k)` of length `< k` omits at least one coordinate `a : Fin k`. -/
theorem wwr_exists_omitted_coord {k : Nat} (S : List (Fin k)) (hLen : S.length < k) :
    ∃ a : Fin k, a ∉ S := by
  have hSearch : ∀ (M : List (Fin k)), (∃ y ∈ M, y ∉ S) ∨ (∀ y ∈ M, y ∈ S) := by
    intro M
    induction M with
    | nil => right; intro y hy; cases hy
    | cons z zs ih =>
        rcases wwr_listMem_dec z S with hz | hnz
        · rcases ih with ⟨y, hyM, hyn⟩ | hall
          · exact Or.inl ⟨y, List.mem_cons_of_mem z hyM, hyn⟩
          · exact Or.inr (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hyz
              · exact hz
              · exact hall y hyz)
        · exact Or.inl ⟨z, List.mem_cons_self .., hnz⟩
  rcases hSearch (List.finRange k) with ⟨y, _, hyn⟩ | hall
  · exact ⟨y, hyn⟩
  · have hle := wwr_nodup_length_le_of_subset (List.nodup_finRange k) hall
    rw [List.length_finRange] at hle
    exact absurd hLen (Nat.not_lt.mpr hle)

/-- Boolean-to-ring embedding `false -> 0`, `true -> 1`. -/
def wwr_boolToRing (b : Bool) : R :=
  if b then 1 else 0

/-- Evaluation of a hypercube coordinate monomial `prod_{a in S} b_a` in `R`. -/
def wwr_evalCubeMono {k : Nat} (S : List (Fin k)) (b : Fin k → Bool) : R :=
  match S with
  | [] => 1
  | a :: rest => wwr_boolToRing (b a) * wwr_evalCubeMono rest b

theorem wwr_evalCubeMono_append {k : Nat} (S1 S2 : List (Fin k)) (b : Fin k → Bool) :
    wwr_evalCubeMono (R := R) (S1 ++ S2) b =
      wwr_evalCubeMono S1 b * wwr_evalCubeMono S2 b := by
  induction S1 with
  | nil => simp [wwr_evalCubeMono, one_mul]
  | cons a rest ih =>
      simp only [List.cons_append, wwr_evalCubeMono, ih, mul_assoc]

theorem wwr_evalCubeMono_flip_of_not_mem {k : Nat} {S : List (Fin k)} {a : Fin k}
    (hNot : a ∉ S) (b : Fin k → Bool) :
    wwr_evalCubeMono (R := R) S (wwr_flipBit a b) = wwr_evalCubeMono S b := by
  induction S with
  | nil => rfl
  | cons x rest ih =>
      have hx : x ≠ a := fun e => hNot (e ▸ List.mem_cons_self ..)
      have hr : a ∉ rest := fun h => hNot (List.mem_cons_of_mem x h)
      simp only [wwr_evalCubeMono, wwr_flipBit, hx, ↓reduceIte, ih hr]

/-- Every cube monomial of degree `< k` has zero parity-signed sum over `{0, 1}^k` -/
theorem wwr_paritySum_cubeMono_zero {k : Nat} (S : List (Fin k)) (hLen : S.length < k) :
    wwr_cubeSum (fun b : Fin k → Bool => wwr_paritySign b * wwr_evalCubeMono (R := R) S b) = 0 := by
  obtain ⟨a, hNot⟩ := wwr_exists_omitted_coord S hLen
  exact wwr_paritySum_eq_zero_of_indep a (fun b => wwr_evalCubeMono S b)
    (fun b => wwr_evalCubeMono_flip_of_not_mem hNot b)

/-- Multivariate polynomial AST over `n` variables (`n = 3` for 3D space) and any `CommRingOps R`. -/
inductive wwr_MPoly (n : Nat) (R : Type) where
  | const (c : R)
  | var (i : Fin n)
  | add (p q : wwr_MPoly n R)
  | neg (p : wwr_MPoly n R)
  | mul (p q : wwr_MPoly n R)

/-- Evaluate a multivariate polynomial at `x : Fin n -> R`. -/
def wwr_MPoly.eval {n : Nat} : wwr_MPoly n R → (Fin n → R) → R
  | .const c, _ => c
  | .var i, x => x i
  | .add p q, x => p.eval x + q.eval x
  | .neg p, x => -(p.eval x)
  | .mul p q, x => p.eval x * q.eval x

/-- Total degree bound of a multivariate polynomial. -/
def wwr_MPoly.deg {n : Nat} : wwr_MPoly n R → Nat
  | .const _ => 0
  | .var _ => 1
  | .add p q => max p.deg q.deg
  | .neg p => p.deg
  | .mul p q => p.deg + q.deg

/-- Arbitrary affine-linear map `L : (Fin k -> R) -> (Fin n -> R)`,
    `L(x)_j = c_j + sum_{a : Fin k} W_{j, a} x_a` (setting `c = 0` yields any linear map). -/
def wwr_affineEmbed {k n : Nat} (c : Fin n → R) (W : Mat n k R) (x : Fin k → R) : Fin n → R :=
  fun j => c j + finSum (fun a : Fin k => W j a * x a)

/-- Expand `P(L(b))` into a finite sum of weighted cube monomials `(coeff, S)` with `S.length <= P.deg`. -/
def wwr_expandMPoly {k n : Nat} (c : Fin n → R) (W : Mat n k R) :
    wwr_MPoly n R → List (R × List (Fin k))
  | .const r => [(r, [])]
  | .var j => (c j, []) :: (List.finRange k).map (fun a => (W j a, [a]))
  | .add p q => wwr_expandMPoly c W p ++ wwr_expandMPoly c W q
  | .neg p => (wwr_expandMPoly c W p).map (fun t => (-t.1, t.2))
  | .mul p q =>
      (wwr_expandMPoly c W p).flatMap (fun t1 =>
        (wwr_expandMPoly c W q).map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)))

private theorem wwr_listSum_append {α : Type} (f : α → R) (L1 L2 : List α) :
    wwr_listSum f (L1 ++ L2) = wwr_listSum f L1 + wwr_listSum f L2 := by
  induction L1 with
  | nil => simp [wwr_listSum, zero_add]
  | cons x xs ih => simp only [List.cons_append, wwr_listSum, ih, add_assoc]

private theorem wwr_listSum_map {α β : Type} (g : α → β) (f : β → R) (L : List α) :
    wwr_listSum f (L.map g) = wwr_listSum (fun x => f (g x)) L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, wwr_listSum, ih]

private theorem wwr_listSum_mul_left {α : Type} (c : R) (f : α → R) (L : List α) :
    wwr_listSum (fun x => c * f x) L = c * wwr_listSum f L := by
  induction L with
  | nil => exact (mul_zero c).symm
  | cons x xs ih => simp only [wwr_listSum, ih, left_distrib]

private theorem wwr_listSum_neg {α : Type} (f : α → R) (L : List α) :
    wwr_listSum (fun x => -(f x)) L = -(wwr_listSum f L) := by
  induction L with
  | nil => exact neg_zero.symm
  | cons x xs ih => simp only [wwr_listSum, ih, neg_add_distrib]

private theorem wwr_listSum_congr {α : Type} {f g : α → R} {L : List α}
    (h : ∀ x ∈ L, f x = g x) : wwr_listSum f L = wwr_listSum g L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      simp only [wwr_listSum]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem wwr_listSum_finRange : ∀ {k : Nat} (f : Fin k → R),
    wwr_listSum f (List.finRange k) = finSum f
  | 0, _ => rfl
  | k + 1, f => by
      rw [List.finRange_succ, wwr_listSum, wwr_listSum_map,
          wwr_listSum_finRange (k := k) (fun i => f i.succ), finSum_succ]

theorem wwr_expandMPoly_eval {k n : Nat} (c : Fin n → R) (W : Mat n k R)
    (P : wwr_MPoly n R) (b : Fin k → Bool) :
    P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (b a))) =
    wwr_listSum (fun t => t.1 * wwr_evalCubeMono t.2 b) (wwr_expandMPoly c W P) := by
  induction P with
  | const r =>
      simp [wwr_MPoly.eval, wwr_expandMPoly, wwr_listSum, wwr_evalCubeMono, mul_one, add_zero]
  | var j =>
      simp only [wwr_MPoly.eval, wwr_affineEmbed, wwr_expandMPoly, wwr_listSum, wwr_evalCubeMono,
                 mul_one, wwr_listSum_map]
      rw [wwr_listSum_finRange]
  | add p q ihp ihq =>
      simp only [wwr_MPoly.eval, wwr_expandMPoly, wwr_listSum_append, ihp, ihq]
  | neg p ihp =>
      simp only [wwr_MPoly.eval, wwr_expandMPoly, wwr_listSum_map, ihp, ← wwr_listSum_neg]
      induction (wwr_expandMPoly c W p) with
      | nil => rfl
      | cons t ts ih => simp only [wwr_listSum, neg_mul, ih]
  | mul p q ihp ihq =>
      simp only [wwr_MPoly.eval, wwr_expandMPoly, ihp, ihq]
      generalize wwr_expandMPoly c W p = Lp
      generalize wwr_expandMPoly c W q = Lq
      induction Lp with
      | nil => simp [wwr_listSum, zero_mul]
      | cons t1 ts1 ih =>
          simp only [List.flatMap_cons, wwr_listSum_append, wwr_listSum, wwr_listSum_map,
                     right_distrib, ih]
          congr 1
          rw [← wwr_listSum_mul_left]
          apply wwr_listSum_congr
          intro t2 _
          rw [wwr_evalCubeMono_append]; poly_ring_r

theorem wwr_expandMPoly_deg {k n : Nat} (c : Fin n → R) (W : Mat n k R) (P : wwr_MPoly n R) :
    ∀ t ∈ wwr_expandMPoly c W P, t.2.length ≤ P.deg := by
  induction P with
  | const r =>
      intro t ht
      simp only [wwr_expandMPoly, List.mem_singleton] at ht
      subst ht; exact Nat.le_refl 0
  | var j =>
      intro t ht
      simp only [wwr_expandMPoly, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨a, _, rfl⟩
      · exact Nat.zero_le 1
      · exact Nat.le_refl 1
  | add p q ihp ihq =>
      intro t ht
      simp only [wwr_expandMPoly, List.mem_append] at ht
      rcases ht with hp | hq
      · exact Nat.le_trans (ihp t hp) (Nat.le_max_left p.deg q.deg)
      · exact Nat.le_trans (ihq t hq) (Nat.le_max_right p.deg q.deg)
  | neg p ihp =>
      intro t ht
      simp only [wwr_expandMPoly, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩
      exact ihp s hs
  | mul p q ihp ihq =>
      intro t ht
      simp only [wwr_expandMPoly, List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨t1, ht1, t2, ht2, rfl⟩
      simp only [List.length_append, wwr_MPoly.deg]
      exact Nat.add_le_add (ihp t1 ht1) (ihq t2 ht2)

private theorem wwr_cubeSum_listSum {k : Nat} {α : Type}
    (L : List α) (f : α → (Fin k → Bool) → R) :
    wwr_cubeSum (fun b => wwr_listSum (fun x => f x b) L) =
    wwr_listSum (fun x => wwr_cubeSum (fun b => f x b)) L := by
  induction L with
  | nil => exact wwr_cubeSum_zero
  | cons x xs ih =>
      simp only [wwr_listSum, wwr_cubeSum_add, ih]

/-- **General Arbitrary-Order Hypercube Parity Multipole Cancellation (`wwr_hypercube_parity_cancels_all_multipoles_lt_k`)**:
    For ANY `k = m + 1 >= 1`, ANY baryon mass `m_B : R`, ANY affine-linear embedding
    `L(x)_j = c_j + sum_{a : Fin k} W_{j, a} x_a` into 3D space (in particular ANY linear map
    with `c = 0`), and ANY 3D multivariate polynomial observable `P(x_1, x_2, x_3)` of total
    degree `P.deg < k`:
    the `2^{k - 1}` even-parity baryons and `2^{k - 1}` odd-parity baryons produce IDENTICAL
    gravitational multipole moments across ALL orders `0, 1, 2, ..., k - 1`:
      `sum_{x : Fin (2^{k-1})} m_B * P(L(even(x))) = sum_{x : Fin (2^{k-1})} m_B * P(L(odd(x)))` -/
theorem wwr_hypercube_parity_cancels_all_multipoles_lt_k
    {m : Nat} (mB : R) (c : Fin 3 → R) (W : Mat 3 (m + 1) R)
    (P : wwr_MPoly 3 R) (hDeg : P.deg < m + 1) :
    finSum (fun x : Fin (twoPow m) =>
      mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (wwr_evenCubeVertex (wwr_bitsOfFin m x) a)))) =
    finSum (fun x : Fin (twoPow m) =>
      mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (wwr_oddCubeVertex (wwr_bitsOfFin m x) a)))) := by
  rw [← wwr_cubeSum_eq_finSum (f := fun u : Fin m → Bool =>
        mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (wwr_evenCubeVertex u a)))),
      ← wwr_cubeSum_eq_finSum (f := fun u : Fin m → Bool =>
        mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (wwr_oddCubeVertex u a))))]
  apply (sub_eq_zero_iff _ _).mp
  rw [wwr_even_sub_odd_eq_paritySum
        (g := fun b => mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (b a))))]
  have hFactor :
      wwr_cubeSum (fun b : Fin (m + 1) → Bool =>
        wwr_paritySign b * (mB * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (b a))))) =
      mB * wwr_cubeSum (fun b : Fin (m + 1) → Bool =>
        wwr_paritySign b * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (b a)))) := by
    rw [← wwr_cubeSum_mul_left]
    exact wwr_cubeSum_congr (fun b => mul_left_comm _ _ _)
  rw [hFactor]
  have hZero :
      wwr_cubeSum (fun b : Fin (m + 1) → Bool =>
        wwr_paritySign b * P.eval (wwr_affineEmbed c W (fun a => wwr_boolToRing (b a)))) = 0 := by
    rw [wwr_cubeSum_congr (fun b => by
          rw [wwr_expandMPoly_eval c W P b, ← wwr_listSum_mul_left])]
    rw [wwr_cubeSum_listSum]
    apply wwr_listSum_zero
    intro t ht
    have hLen : t.2.length < m + 1 := Nat.lt_of_le_of_lt (wwr_expandMPoly_deg c W P t ht) hDeg
    have hPull :
        wwr_cubeSum (fun b : Fin (m + 1) → Bool =>
          wwr_paritySign b * (t.1 * wwr_evalCubeMono t.2 b)) =
        t.1 * wwr_cubeSum (fun b : Fin (m + 1) → Bool =>
          wwr_paritySign b * wwr_evalCubeMono t.2 b) := by
      rw [← wwr_cubeSum_mul_left]
      exact wwr_cubeSum_congr (fun b => mul_left_comm _ _ _)
    rw [hPull, wwr_paritySum_cubeMono_zero t.2 hLen, mul_zero]
  rw [hZero, mul_zero]

/-- Specialized purely-linear embedding form (`c = 0`): for any linear map `L(x)_j = sum_a W_{j,a} x_a`
    into 3D space and any polynomial `P` of degree `< k`, even- and odd-parity `k`-cube baryons
    agree on every static multipole of order `< k`. -/
theorem wwr_hypercube_parity_cancels_linear_embed
    {m : Nat} (mB : R) (W : Mat 3 (m + 1) R)
    (P : wwr_MPoly 3 R) (hDeg : P.deg < m + 1) :
    finSum (fun x : Fin (twoPow m) =>
      mB * P.eval (fun j => finSum (fun a : Fin (m + 1) =>
        W j a * wwr_boolToRing (wwr_evenCubeVertex (wwr_bitsOfFin m x) a)))) =
    finSum (fun x : Fin (twoPow m) =>
      mB * P.eval (fun j => finSum (fun a : Fin (m + 1) =>
        W j a * wwr_boolToRing (wwr_oddCubeVertex (wwr_bitsOfFin m x) a)))) := by
  have h := wwr_hypercube_parity_cancels_all_multipoles_lt_k mB (wwr_vecZero 3) W P hDeg
  have hEq : ∀ b : Fin (m + 1) → Bool,
      wwr_affineEmbed (wwr_vecZero 3) W (fun a => wwr_boolToRing (b a)) =
      (fun j => finSum (fun a : Fin (m + 1) => W j a * wwr_boolToRing (b a))) := by
    intro b; funext j; simp only [wwr_affineEmbed, wwr_vecZero, zero_add]
  simpa only [hEq] using h

/-- **Degree-`k` Sharpness Witness (`wwr_hypercube_parity_sharp_at_deg_k`)**:
    The cancellation bound `deg < k` is exact: the degree-`k` multilinear monomial
    `prod_{a : Fin k} b_a` evaluates to `1` only at the all-ones vertex `(1, ..., 1)`, giving
    parity-signed sum `(-1)^k` (equal to `+1` for even `k`, `-1` for odd `k`). -/
theorem wwr_hypercube_parity_sharp_at_deg_k : ∀ (k : Nat),
    wwr_cubeSum (fun b : Fin k → Bool =>
      wwr_paritySign b * wwr_evalCubeMono (R := R) (List.finRange k) b) =
    if k % 2 = 0 then (1 : R) else -1
  | 0 => by simp [wwr_cubeSum, wwr_paritySign, wwr_bitParity, wwr_evalCubeMono, one_mul]
  | k + 1 => by
      simp only [wwr_cubeSum, List.finRange_succ, wwr_evalCubeMono, Fin.cases_zero,
                 wwr_boolToRing, ↓reduceIte, Bool.false_eq_true, zero_mul, mul_zero, one_mul]
      rw [wwr_cubeSum_zero, zero_add]
      have hEvalMap : ∀ (L : List (Fin k)) (u : Fin k → Bool),
          wwr_evalCubeMono (R := R) (L.map Fin.succ) (Fin.cases true u) =
          wwr_evalCubeMono L u := by
        intro L u
        induction L with
        | nil => rfl
        | cons a rest ih => simp only [List.map_cons, wwr_evalCubeMono, Fin.cases_succ, ih]
      have hSignTrue : ∀ u : Fin k → Bool,
          wwr_paritySign (R := R) (Fin.cases true u) = -(wwr_paritySign u) := by
        intro u
        rw [wwr_paritySign_cons true u]; poly_ring_r
      rw [wwr_cubeSum_congr (fun u => by rw [hEvalMap, hSignTrue, neg_mul]),
          wwr_cubeSum_neg, wwr_hypercube_parity_sharp_at_deg_k k]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk, hk1, neg_neg]

end GeneralHypercubeMultipoles

end U1MultipoleCancellation

/-! ### Part 4: Holographic Dimension-Preserving Loop `(-1) + (+1) = 0`, Sub-Horizon Reflective Well-Foundedness, & Fivefold `d = 3` Uniqueness -/

section ReflectiveFixedPoint

/-! #### Part 4A: Holographic Dimension-Preserving Loop `(-1) + (+1) = 0` -/

/-- Spatial dimension of the holographic boundary skin of a `(d + 1)`-D bulk (`d - 1`). -/
def wwr_skinDim (d : Nat) : Nat := d - 1

/-- Spatial dimension of the emergent holographic bulk instantiated by a `(dSkin + 1)`-D skin (`dSkin + 1`). -/
def wwr_emergentBulkDim (dSkin : Nat) : Nat := dSkin + 1

/-- **Holographic Dimension-Preserving Fixed Point (`wwr_holographic_dimension_fixed_point`)**:
    Scope note: mechanizes the algebraic/dimensional-bookkeeping deduction `(-1) + (+1) = 0`
    (`emergentBulkDim (skinDim d) = d`) composed with Part 2's linearized graviton polarization
    threshold (`wwr_ttDim_pos_iff`); dynamical AdS/CFT holographic reconstruction is externally
    supplied rather than derived inside Lean.
    1. Exact `(-1) + (+1) = 0` loop: for every `d >= 1`, `emergentBulkDim (skinDim d) = d`.
    2. Minimal gravitational fixed point: `d = 3` (`3+1D` bulk -> `2+1D` skin -> `3+1D` bulk) is the
       unique minimal spatial dimension where the holographic loop preserves dimension AND supports
       propagating spin-2 TT gravitons (`wwr_ttDim = 2 > 0`, whereas `d = 1, 2` have `0`). -/
theorem wwr_holographic_dimension_fixed_point :
    (∀ d : Nat, 1 ≤ d → wwr_emergentBulkDim (wwr_skinDim d) = d) ∧
    (wwr_skinDim 3 = 2 ∧ wwr_emergentBulkDim 2 = 3 ∧ wwr_ttDim 3 = 2) ∧
    (∀ d : Nat, 1 ≤ d → 0 < wwr_ttDim (wwr_emergentBulkDim (wwr_skinDim d)) → 3 ≤ d) := by
  refine ⟨fun d hd => by unfold wwr_emergentBulkDim wwr_skinDim; omega,
          ⟨rfl, rfl, rfl⟩,
          fun d hd hpos => ?_⟩
  have heq : wwr_emergentBulkDim (wwr_skinDim d) = d := by
    unfold wwr_emergentBulkDim wwr_skinDim; omega
  rw [heq, wwr_ttDim_pos_iff] at hpos
  exact hpos

/-! #### Part 4B: Sub-Horizon Strict Contraction, Breuer/Lawvere Non-Self-Containment, & Tower Termination -/

section SubHorizonOrderedRing

open LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

private theorem wwr_le_mul_of_nonneg {a b c d : R}
    (ha : le 0 a) (hc : le 0 c) (hab : le a b) (hcd : le c d) :
    le (a * c) (b * d) := by
  have hb : le 0 b := le_trans ha hab
  have h1 : le (a * c) (b * c) := by
    have hsub : le 0 (b - a) := by
      rcases hab with hlt | rfl
      · exact Or.inl ((sub_pos_iff b a).mpr hlt)
      · right; rw [sub_self]
    have hmul := mul_nonneg hsub hc
    rcases hmul with hlt | heq
    · left; apply (sub_pos_iff (b * c) (a * c)).mp; rwa [← sub_mul]
    · right; exact ((sub_eq_zero_iff (b * c) (a * c)).mp (by rw [← sub_mul]; exact heq.symm)).symm
  have h2 : le (b * c) (b * d) := by
    have hsub : le 0 (d - c) := by
      rcases hcd with hlt | rfl
      · exact Or.inl ((sub_pos_iff d c).mpr hlt)
      · right; rw [sub_self]
    have hmul := mul_nonneg hb hsub
    rcases hmul with hlt | heq
    · left; apply (sub_pos_iff (b * d) (b * c)).mp; rwa [← mul_sub]
    · right; exact ((sub_eq_zero_iff (b * d) (b * c)).mp (by rw [← mul_sub]; exact heq.symm)).symm
  exact le_trans h1 h2

private theorem wwr_cube_mono {a b : R} (ha : le 0 a) (hab : le a b) :
    le (ringPow a 3) (ringPow b 3) := by
  have h2 : le (a * a) (b * b) := wwr_le_mul_of_nonneg ha ha hab hab
  have h3 : le (a * a * a) (b * b * b) :=
    wwr_le_mul_of_nonneg (mul_nonneg ha ha) ha h2 hab
  simpa [ringPow, one_mul] using h3

/-- **Sub-Horizon Strict Contraction (`wwr_subhorizon_strictly_smaller`)**:
    Over ANY `LinearOrderedCommRing R`, under the 2D boundary cooling cap `r_next^3 <= C * R^2`
    (with `0 <= r_next` and `0 < C < R`), the hosted subsystem radius is STRICTLY smaller:
    `r_next < R` -/
theorem wwr_subhorizon_strictly_smaller {r_next R_out C : R}
    (_hr : le 0 r_next) (hC : 0 < C) (hCR : C < R_out)
    (hCap : le (ringPow r_next 3) (C * ringPow R_out 2)) :
    r_next < R_out := by
  have hRpos : 0 < R_out := lt_trans hC hCR
  have hR2pos : 0 < ringPow R_out 2 := by
    simp only [ringPow, one_mul]; exact mul_pos hRpos hRpos
  have hCR2 : C * ringPow R_out 2 < ringPow R_out 3 := by
    have hDiff : 0 < R_out - C := (sub_pos_iff R_out C).mpr hCR
    have hMul : 0 < (R_out - C) * ringPow R_out 2 := mul_pos hDiff hR2pos
    have hEq : (R_out - C) * ringPow R_out 2 = ringPow R_out 3 - C * ringPow R_out 2 := by
      simp only [ringPow, one_mul]; poly_ring_r
    rw [hEq] at hMul
    exact (sub_pos_iff _ _).mp hMul
  rcases lt_trichotomy r_next R_out with hlt | heq | hgt
  · exact hlt
  · subst heq
    exact absurd (lt_of_le_of_lt hCap hCR2) (lt_irrefl _)
  · have hCube : le (ringPow R_out 3) (ringPow r_next 3) :=
      wwr_cube_mono (Or.inl hRpos) (Or.inl hgt)
    exact absurd (lt_of_le_of_lt (le_trans hCube hCap) hCR2) (lt_irrefl _)

/-- **Thermodynamic Breuer / Lawvere Non-Self-Containment (`wwr_no_self_instantiation_at_same_radius`)**:
    No finite radius-`R` system above the cooling threshold (`0 < C < R`) can coherently host an
    equal-radius copy `r_next = R` under the 2D boundary cooling cap `r_next^3 <= C * R^2`. -/
theorem wwr_no_self_instantiation_at_same_radius {R_out C : R}
    (hC : 0 < C) (hCR : C < R_out) :
    ¬ le (ringPow R_out 3) (C * ringPow R_out 2) := by
  intro hCap
  have hlt := wwr_subhorizon_strictly_smaller (Or.inl (lt_trans hC hCR)) hC hCR hCap
  exact lt_irrefl R_out hlt

/-- **Sub-Holographic Volume Embedding (`wwr_subholographic_volume_embeds`)**:
    Every target 3D sub-volume `r^3` (`r >= 1`) embeds cleanly inside any outer universe of
    radius `R >= r^2` (with `C >= 1`), satisfying both `r^3 <= C * R^2` and (when `r > 1`) `r < R`. -/
theorem wwr_subholographic_volume_embeds {r R_out C : R}
    (hr1 : le 1 r) (hC1 : le 1 C) (hEmb : le (ringPow r 2) R_out) :
    le (ringPow r 3) (C * ringPow R_out 2) := by
  have hr0 : le 0 r := le_trans (Or.inl zero_lt_one) hr1
  have hC0 : le 0 C := le_trans (Or.inl zero_lt_one) hC1
  have hr2_nn : le 0 (ringPow r 2) := by
    simp only [ringPow, one_mul]; exact mul_nonneg hr0 hr0
  have hR_nn : le 0 R_out := le_trans hr2_nn hEmb
  have hr3_le_r4 : le (ringPow r 3) (ringPow r 2 * ringPow r 2) := by
    have h1 : le (ringPow r 3 * 1) (ringPow r 3 * r) :=
      wwr_le_mul_of_nonneg (by simp only [ringPow, one_mul]; exact mul_nonneg (mul_nonneg hr0 hr0) hr0)
        (Or.inl zero_lt_one) (le_refl _) hr1
    have hL : ringPow r 3 * 1 = ringPow r 3 := mul_one _
    have hR : ringPow r 3 * r = ringPow r 2 * ringPow r 2 := by
      simp only [ringPow, one_mul]; poly_ring_r
    rwa [hL, hR] at h1
  have hr4_le_R2 : le (ringPow r 2 * ringPow r 2) (ringPow R_out 2) := by
    have h := wwr_le_mul_of_nonneg hr2_nn hr2_nn hEmb hEmb
    simpa [ringPow, one_mul] using h
  have hR2_le_CR2 : le (ringPow R_out 2) (C * ringPow R_out 2) := by
    have hR2_nn : le 0 (ringPow R_out 2) := by
      simp only [ringPow, one_mul]; exact mul_nonneg hR_nn hR_nn
    have h := wwr_le_mul_of_nonneg (Or.inl zero_lt_one) hR2_nn hC1 (le_refl _)
    rwa [one_mul] at h
  exact le_trans (le_trans hr3_le_r4 hr4_le_R2) hR2_le_CR2

end SubHorizonOrderedRing

/-- Discrete `Nat` strict sub-horizon contraction: `C < R /\ r^3 <= C * R^2 -> r < R`. -/
theorem wwr_nat_subhorizon_strictly_smaller {r R_out C : Nat}
    (hCR : C < R_out) (hCap : r ^ 3 ≤ C * R_out ^ 2) : r < R_out := by
  by_cases hlt : r < R_out
  · exact hlt
  · have hge : R_out ≤ r := Nat.le_of_not_lt hlt
    have hR2 : 0 < R_out ^ 2 := Nat.pow_pos (by omega)
    have hStrict : C * R_out ^ 2 < R_out ^ 3 := by
      have h3 : R_out ^ 3 = R_out * R_out ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; rw [Nat.mul_comm]
      rw [h3]
      exact Nat.mul_lt_mul_of_pos_right hCR hR2
    have hCube : R_out ^ 3 ≤ r ^ 3 := by
      have h2 : R_out * R_out ≤ r * r := Nat.mul_le_mul hge hge
      have h3 : R_out * R_out * R_out ≤ r * r * r := Nat.mul_le_mul h2 hge
      simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h3
    omega

/-- Discrete geometric halving above `8 * C`:
    whenever `8 * C <= R` and `r^3 <= C * R^2`, the radius at least halves: `2 * r <= R` -/
theorem wwr_nat_subhorizon_halves_above_8C {r R_out C : Nat}
    (h8 : 8 * C ≤ R_out) (hCap : r ^ 3 ≤ C * R_out ^ 2) : 2 * r ≤ R_out := by
  have h2r3 : (2 * r) ^ 3 ≤ R_out ^ 3 := by
    have hL : (2 * r) ^ 3 = 8 * r ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h1 : 2 * r * (2 * r) = 4 * (r * r) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
      rw [h1, Nat.mul_assoc, Nat.mul_left_comm (r * r) 2 r, ← Nat.mul_assoc, Nat.mul_assoc]
    have hR : R_out ^ 3 = R_out * R_out ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; rw [Nat.mul_comm]
    rw [hL, hR]
    calc 8 * r ^ 3 ≤ 8 * (C * R_out ^ 2) := Nat.mul_le_mul_left 8 hCap
         _ = (8 * C) * R_out ^ 2 := (Nat.mul_assoc 8 C (R_out ^ 2)).symm
         _ ≤ R_out * R_out ^ 2 := Nat.mul_le_mul_right (R_out ^ 2) h8
  by_cases hle : 2 * r ≤ R_out
  · exact hle
  · have hgt : R_out < 2 * r := Nat.lt_of_not_ge hle
    have hStrict : R_out ^ 3 < (2 * r) ^ 3 := by
      have h2 : R_out * R_out < (2 * r) * (2 * r) :=
        Nat.mul_lt_mul_of_lt_of_le hgt (Nat.le_of_lt hgt) (by omega)
      have h3 : R_out * R_out * R_out < (2 * r) * (2 * r) * (2 * r) :=
        Nat.mul_lt_mul_of_lt_of_le h2 (Nat.le_of_lt hgt) (by omega)
      simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h3
    omega

/-- **Constructive Sub-Horizon Reflective Tower Termination (`wwr_subhorizon_reflective_tower_terminates`)**:
    Scope note: mechanizes the discrete volume-vs-surface termination deduction from the externally
    supplied 2D surface-cooling recurrence `hStep` (instantiated concretely on the 3D cubic
    lattice-ball thermodynamic model in `wwr_cubic_lattice_ball_tower_terminates` and
    `wwr_maximalCubicTower_terminates` below).
    For ANY cooling constant `C >= 1` and ANY nested reflective instantiation chain `R : Nat -> Nat`
    satisfying the 2D surface cooling cap `(R (k + 1))^3 <= C * (R k)^2` whenever `R k > C`,
    the chain strictly descends and terminates in finitely many levels `K <= R 0 - C` with `R K <= C` -/
theorem wwr_subhorizon_reflective_tower_terminates (C : Nat) (R : Nat → Nat)
    (hStep : ∀ k : Nat, C < R k → (R (k + 1)) ^ 3 ≤ C * (R k) ^ 2) :
    ∃ K : Nat, K ≤ R 0 - C ∧ R K ≤ C := by
  suffices hGen : ∀ (bound : Nat) (R : Nat → Nat),
      (∀ k : Nat, C < R k → (R (k + 1)) ^ 3 ≤ C * (R k) ^ 2) →
      R 0 - C ≤ bound →
      ∃ K : Nat, K ≤ R 0 - C ∧ R K ≤ C by
    exact hGen (R 0 - C) R hStep (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
      intro R _ hle
      exact ⟨0, Nat.zero_le _, by omega⟩
  | succ b ih =>
      intro R hS hle
      by_cases hStop : R 0 ≤ C
      · exact ⟨0, Nat.zero_le _, hStop⟩
      · have hgt : C < R 0 := Nat.lt_of_not_ge hStop
        have hDec : R 1 < R 0 := wwr_nat_subhorizon_strictly_smaller hgt (hS 0 hgt)
        have hShift : ∀ k : Nat, C < R (k + 1) → (R (k + 1 + 1)) ^ 3 ≤ C * (R (k + 1)) ^ 2 :=
          fun k hk => hS (k + 1) hk
        have hBound' : R 1 - C ≤ b := by omega
        obtain ⟨K', hK'le, hK'stop⟩ := ih (fun k => R (k + 1)) hShift hBound'
        simp only [Nat.zero_add] at hK'le
        exact ⟨K' + 1, by omega, hK'stop⟩

/-- Corollary: NO infinite strictly-above-threshold reflective instantiation tower can exist. -/
theorem wwr_no_infinite_subhorizon_tower (C : Nat) (R : Nat → Nat)
    (hInf : ∀ k : Nat, C < R k ∧ (R (k + 1)) ^ 3 ≤ C * (R k) ^ 2) : False := by
  obtain ⟨K, _, hle⟩ := wwr_subhorizon_reflective_tower_terminates C R (fun k _ => (hInf k).2)
  have hgt := (hInf K).1
  omega

/-! ##### Concrete 3D Cubic Lattice-Ball Thermodynamic Model -/

/-- Interior qubit demand `N_bulk(r) = r^3` of a discrete 3D cubic lattice ball `[0, r)^3`
    of integer side length `r`. -/
def wwr_cubicBallBulkQubits (r : Nat) : Nat :=
  r ^ 3

/-- Exact site-count agreement: `wwr_cubicBallBulkQubits r = r * r * r`. -/
theorem wwr_cubicBallBulkQubits_eq_volume (r : Nat) :
    wwr_cubicBallBulkQubits r = r * r * r := by
  unfold wwr_cubicBallBulkQubits
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- Discrete 2D boundary plaquette area `Area(∂B_R) = 6 * R^2` across the six `R x R` faces
    of a 3D cubic lattice ball of side length `R`. -/
def wwr_cubicBallBoundaryArea (R : Nat) : Nat :=
  6 * R ^ 2

/-- Total 2D boundary cooling capacity `C_cool * Area(∂B_R) = C_cool * (6 * R^2)` over a
    coherence window `1 / η`, where each boundary plaquette stabilizes at most `C_cool` bulk qubits. -/
def wwr_cubicBallCoolingCap (C_cool R : Nat) : Nat :=
  C_cool * wwr_cubicBallBoundaryArea R

/-- Translates the concrete 3D cubic lattice-ball surface-cooling inequality
    `N_bulk(r) <= C_cool * Area(∂B_R)` into `hStep` with explicit constant `C = 6 * C_cool`. -/
theorem wwr_cubic_lattice_ball_step_bound (C_cool r R : Nat)
    (hCool : wwr_cubicBallBulkQubits r ≤ wwr_cubicBallCoolingCap C_cool R) :
    r ^ 3 ≤ (6 * C_cool) * R ^ 2 := by
  unfold wwr_cubicBallBulkQubits wwr_cubicBallCoolingCap wwr_cubicBallBoundaryArea at hCool
  have hEq : C_cool * (6 * R ^ 2) = (6 * C_cool) * R ^ 2 := by
    rw [← Nat.mul_assoc, Nat.mul_comm C_cool 6]
  rwa [hEq] at hCool

/-- **Concrete 3D Cubic Lattice-Ball Tower Termination (`wwr_cubic_lattice_ball_tower_terminates`)**:
    Instantiates `wwr_subhorizon_reflective_tower_terminates` on a discrete 3D cubic lattice ball
    of integer side length `R k` with interior qubit demand `N_bulk(r) = r^3` and 2D boundary
    cooling capacity `C_cool * Area(∂B_R) = C_cool * (6 * R^2)` over a coherence window `1 / η`.
    Whenever every nested level above threshold obeys `N_bulk(R (k + 1)) <= C_cool * Area(∂B_{R k})`,
    `hStep` holds with explicit constant `C = 6 * C_cool`, guaranteeing termination in
    `K <= R 0 - 6 * C_cool` levels with `R K <= 6 * C_cool`. -/
theorem wwr_cubic_lattice_ball_tower_terminates (C_cool : Nat) (R : Nat → Nat)
    (hCool : ∀ k : Nat, 6 * C_cool < R k →
      wwr_cubicBallBulkQubits (R (k + 1)) ≤ wwr_cubicBallCoolingCap C_cool (R k)) :
    ∃ K : Nat, K ≤ R 0 - 6 * C_cool ∧ R K ≤ 6 * C_cool :=
  wwr_subhorizon_reflective_tower_terminates (6 * C_cool) R
    (fun k hk => wwr_cubic_lattice_ball_step_bound C_cool (R (k + 1)) (R k) (hCool k hk))

/-- Constructive downward scan computing the largest integer `r <= bound` with `r^3 <= cap`. -/
def wwr_maxCubeSideAux (cap : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => if (r + 1) ^ 3 ≤ cap then r + 1 else wwr_maxCubeSideAux cap r

theorem wwr_maxCubeSideAux_cube_le (cap : Nat) : ∀ bound : Nat,
    (wwr_maxCubeSideAux cap bound) ^ 3 ≤ cap
  | 0 => Nat.zero_le cap
  | r + 1 => by
      unfold wwr_maxCubeSideAux
      by_cases h : (r + 1) ^ 3 ≤ cap
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact wwr_maxCubeSideAux_cube_le cap r

/-- Maximal cooling-admissible inner 3D cubic lattice-ball side length hosted inside an outer
    cubic ball of side `R` with per-plaquette cooling capacity `C_cool`. -/
def wwr_maxHostedCubeSide (C_cool R : Nat) : Nat :=
  wwr_maxCubeSideAux (wwr_cubicBallCoolingCap C_cool R) R

/-- Concrete nested 3D cubic lattice-ball tower starting at side length `R0`, hosting the
    maximal cooling-admissible inner cubic lattice ball at each level. -/
def wwr_maximalCubicTower (C_cool R0 : Nat) : Nat → Nat
  | 0 => R0
  | k + 1 => wwr_maxHostedCubeSide C_cool (wwr_maximalCubicTower C_cool R0 k)

/-- **Unconditional Concrete 3D Cubic Lattice-Ball Witness (`wwr_maximalCubicTower_terminates`)**:
    For every per-plaquette cooling capacity `C_cool : Nat` and initial side length `R0 : Nat`,
    `wwr_maximalCubicTower C_cool R0` unconditionally satisfies the 3D cubic lattice-ball
    boundary-cooling inequality at every level `k` (discharging `hStep` with `C = 6 * C_cool`)
    and terminates in `K <= R0 - 6 * C_cool` levels with `R K <= 6 * C_cool`. -/
theorem wwr_maximalCubicTower_terminates (C_cool R0 : Nat) :
    (∀ k : Nat, wwr_cubicBallBulkQubits (wwr_maximalCubicTower C_cool R0 (k + 1)) ≤
      wwr_cubicBallCoolingCap C_cool (wwr_maximalCubicTower C_cool R0 k)) ∧
    (∃ K : Nat, K ≤ R0 - 6 * C_cool ∧ wwr_maximalCubicTower C_cool R0 K ≤ 6 * C_cool) := by
  have hStep : ∀ k : Nat,
      wwr_cubicBallBulkQubits (wwr_maximalCubicTower C_cool R0 (k + 1)) ≤
        wwr_cubicBallCoolingCap C_cool (wwr_maximalCubicTower C_cool R0 k) :=
    fun k => wwr_maxCubeSideAux_cube_le _ _
  exact ⟨hStep, wwr_cubic_lattice_ball_tower_terminates C_cool
    (wwr_maximalCubicTower C_cool R0) (fun k _ => hStep k)⟩

/-- Explicit numerical descent check at `C_cool = 1` (`C = 6`), `R0 = 100`:
    `100 -> 39 -> 20 -> 13 -> 10 -> 8 -> 7 -> 6`, reaching `R 7 = 6 <= 6` in 7 levels. -/
theorem wwr_maximalCubicTower_example_100 :
    wwr_maximalCubicTower 1 100 0 = 100 ∧
    wwr_maximalCubicTower 1 100 1 = 39 ∧
    wwr_maximalCubicTower 1 100 2 = 20 ∧
    wwr_maximalCubicTower 1 100 3 = 13 ∧
    wwr_maximalCubicTower 1 100 4 = 10 ∧
    wwr_maximalCubicTower 1 100 5 = 8 ∧
    wwr_maximalCubicTower 1 100 6 = 7 ∧
    wwr_maximalCubicTower 1 100 7 = 6 := by
  decide

/-! #### Part 4C: Fivefold `d = 3` Uniqueness Theorem (`wwr_fivefold_d3_singleton`) -/

/-- Criterion (1): Propagating bulk gravitons in `(d + 1)`-D spacetime (`dim TT(d + 1) > 0`,
    mechanized on actual symmetric harmonic matrices in Part 2). -/
def wwr_hasPropagatingGravitons (d : Nat) : Prop :=
  0 < wwr_ttDim d

/-- Canonical mass-dimension bookkeeping for `(d + 1)`-dimensional Yang-Mills theory with action
    `S = int d^{d+1}x Tr(F_{mu nu} F^{mu nu})`, `F = dA + g_YM [A, A]`, in units `hbar = c = 1`.

    Dimensions are recorded doubled (`deriv = 2 [d]`, `gauge = 2 [A]`, `coupling = 2 [g_YM]`) so
    that the half-integer gauge-field dimension `[A] = (d - 1) / 2` of even `d` stays in `Int`.
    The fields encode:
    - `deriv_eq`: `[d] = 1`,
    - `action_dimensionless`: `[d^{d+1}x] + [F^2] = 0`, i.e. `2 ([d] + [A]) = d + 1`,
    - `field_strength_homogeneous`: both terms of `F` carry one dimension,
      `[d] + [A] = [g_YM] + 2 [A]`. -/
structure WwrYMDoubledMassDims (d : Nat) where
  deriv : Int
  gauge : Int
  coupling : Int
  deriv_eq : deriv = 2
  action_dimensionless : deriv + gauge = (d : Int) + 1
  field_strength_homogeneous : deriv + gauge = coupling + 2 * gauge

/-- Every consistent assignment of canonical dimensions forces `2 [g_YM] = 3 - d`. -/
theorem wwr_ym_coupling_dim_eq {d : Nat} (D : WwrYMDoubledMassDims d) :
    D.coupling = (3 : Int) - (d : Int) := by
  have h1 := D.deriv_eq
  have h2 := D.action_dimensionless
  have h3 := D.field_strength_homogeneous
  omega

/-- The gauge-field dimension is forced as well: `2 [A] = d - 1`. -/
theorem wwr_ym_gauge_dim_eq {d : Nat} (D : WwrYMDoubledMassDims d) :
    D.gauge = (d : Int) - 1 := by
  have h1 := D.deriv_eq
  have h2 := D.action_dimensionless
  omega

/-- The canonical solution `(2 [d], 2 [A], 2 [g_YM]) = (2, d - 1, 3 - d)`. -/
def wwr_ymCanonicalDims (d : Nat) : WwrYMDoubledMassDims d where
  deriv := 2
  gauge := (d : Int) - 1
  coupling := (3 : Int) - (d : Int)
  deriv_eq := rfl
  action_dimensionless := by omega
  field_strength_homogeneous := by omega

/-- The dimension assignment is unique. -/
theorem wwr_ymDims_unique {d : Nat} (D : WwrYMDoubledMassDims d) : D = wwr_ymCanonicalDims d := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := D
  have hb : b = (d : Int) - 1 := by omega
  have hc : c = (3 : Int) - (d : Int) := by omega
  subst h1 hb hc
  rfl

/-- Criterion (2): UV-renormalizable (power-counting) Yang-Mills coupling, `[g_YM] >= 0`, imposed
    on the canonical dimensions derived from the action. -/
def wwr_ymRenormalizable (d : Nat) : Prop :=
  0 ≤ (wwr_ymCanonicalDims d).coupling

/-- Renormalizability holds for every consistent dimension assignment iff `3 - d >= 0`. -/
theorem wwr_ymRenormalizable_iff (d : Nat) :
    wwr_ymRenormalizable d ↔ (0 : Int) ≤ (3 : Int) - (d : Int) := Iff.rfl

theorem wwr_ymRenormalizable_iff_forall (d : Nat) :
    wwr_ymRenormalizable d ↔ ∀ D : WwrYMDoubledMassDims d, 0 ≤ D.coupling := by
  constructor
  · intro h D; rw [wwr_ymDims_unique D]; exact h
  · intro h; exact h _

/-- Ehrenfest (1917) radial effective-potential second-derivative stiffness factor
    `r_0^{d+1} V_eff''(r_0) / k = 3 - (d - 1) = 4 - d`. -/
def wwr_ehrenfestStiffness (d : Nat) : Int :=
  (4 : Int) - (d : Int)

/-- Exact algebraic derivation of the Ehrenfest radial stiffness identity over any `CommRingOps R`:
    at circular orbit equilibrium `L2_over_m * r_inv = k`, the radial second derivative
    `3 * L2_over_m * r_inv - (d - 1) * k` equals `(4 - d) * k`. -/
theorem wwr_ehrenfest_circular_orbit_stiffness {R : Type} [CommRingOps R]
    (d : Nat) (hd : 1 ≤ d) (L2_over_m r_inv k : R)
    (hEquil : L2_over_m * r_inv = k) :
    natCast 3 * (L2_over_m * r_inv) - natCast (d - 1) * k =
      intCast (wwr_ehrenfestStiffness d) * k := by
  rw [hEquil]
  unfold wwr_ehrenfestStiffness
  have hInt : (4 : Int) - (d : Int) = ((3 : Nat) : Int) - ((d - 1 : Nat) : Int) := by omega
  rw [hInt, intCast_sub, intCast_ofNat, intCast_ofNat]
  poly_ring_r

/-- Criterion (3): Stable inverse-flux bound orbits (`4 - d > 0`, i.e. `d <= 3`). -/
def wwr_stableKeplerOrbits (d : Nat) : Prop :=
  (0 : Int) < wwr_ehrenfestStiffness d

/-- Criterion (4): homological Poincare-Peierls catalytic window on the cubical torus `T_l^d`:
    classical Ising droplets have unbounded surface tension `2 d m^(d-1)`, and every cubical
    `(d, k)` toric code (`1 <= k <= d - 1`, `l >= 4`) has a single-cell logical path of syndrome
    barrier at most `2`. -/
def wwr_poincarePeierlsWindow (d : Nat) : Prop :=
  hpw_HasUnboundedIsingSurfaceTension d ∧ hpw_EveryCubicalToricCodeHasBarrierTwo d

/-- For `d >= 1` the homological window is exactly `d in {2, 3}`
    (`hpw_poincare_peierls_unique_window_2_3`). -/
theorem wwr_poincarePeierlsWindow_iff {d : Nat} (hd : 1 ≤ d) :
    wwr_poincarePeierlsWindow d ↔ (d = 2 ∨ d = 3) :=
  hpw_poincare_peierls_unique_window_2_3 hd

/-! ##### Radial D'Alembertian & Liouville-Darboux Sharp Huygens Theorem -/

section RadialWaveHuygens

variable {R : Type} [CommRingOps R]

/-- Exact `r`-cleared radial d'Alembertian `r * Box_d^{rad} u = r * (u_tt - u_rr) - (d - 1) * u_r`
    evaluated on a spherically symmetric 2-jet `(u_r, u_rr, u_tt)` at radius `r` in `d` spatial
    dimensions. -/
def wwr_radialWaveCleared (d : Nat) (r u_r u_rr u_tt : R) : R :=
  r * (u_tt - u_rr) - intCast ((d : Int) - 1) * u_r

/-- **Fraction-Free Outgoing Spherical-Wave Transport + Tail Decomposition
    (`wwr_outgoing_wave_transport_tail_decomp`)**:
    For any spatial dimension `d : Nat`, radius `r : R`, radial envelope 2-jet `(A, A_r, A_rr)`,
    and wave-profile 2-jet `(F_0, F_1, F_2)` representing `(F(t - r), F'(t - r), F''(t - r))`, the
    outgoing spherical wave `u(t, r) = A(r) F(t - r)` has derivatives
      `u_tt = A F_2`, `u_r = A_r F_0 - A F_1`, `u_rr = A_rr F_0 - 2 A_r F_1 + A F_2`.
    The leading `F_2` term cancels identically, yielding both the `r`-cleared and `4 r^2`-cleared
    transport-plus-tail identities over any `CommRingOps R`:
    1. `r * Box_d^{rad} u = (2 r A_r + (d - 1) A) F_1 - (r A_rr + (d - 1) A_r) F_0`,
    2. `4 r^2 * Box_d^{rad} u = 4 r (2 r A_r + (d - 1) A) F_1 - (4 r^2 A_rr + 2 (d - 1) (2 r A_r)) F_0`. -/
theorem wwr_outgoing_wave_transport_tail_decomp
    (d : Nat) (r A A_r A_rr F_0 F_1 F_2 : R) :
    let u_tt := A * F_2
    let u_r := A_r * F_0 - A * F_1
    let u_rr := A_rr * F_0 - natCast 2 * A_r * F_1 + A * F_2
    wwr_radialWaveCleared d r u_r u_rr u_tt =
      (natCast 2 * r * A_r + intCast ((d : Int) - 1) * A) * F_1 -
      (r * A_rr + intCast ((d : Int) - 1) * A_r) * F_0 ∧
    natCast 4 * r * wwr_radialWaveCleared d r u_r u_rr u_tt =
      natCast 4 * r * (natCast 2 * r * A_r + intCast ((d : Int) - 1) * A) * F_1 -
      (natCast 4 * (r * r) * A_rr + natCast 2 * intCast ((d : Int) - 1) * (natCast 2 * r * A_r)) * F_0 := by
  have h2 : (natCast 2 : R) = 1 + 1 := natCast_two_eq_one_add_one
  have h4 : (natCast 4 : R) = (1 + 1) * (1 + 1) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, natCast_mul, h2]
  dsimp only [wwr_radialWaveCleared]
  rw [h2, h4]
  exact ⟨by poly_ring_r, by poly_ring_r⟩

/-- **Fraction-Free Liouville-Darboux Radial Conjugation (`wwr_liouville_darboux_conjugation`)**:
    Under the radial rescaling `psi = S * u` with half-integer weight `S = r^{(d - 1)/2}`
    encoded fraction-free by `2 r S_r = (d - 1) S` and `4 r^2 S_rr = (d - 1)(d - 3) S`, the
    `4 r^2`-cleared 1D wave operator plus centrifugal tail potential `(d - 1)(d - 3) psi`
    equals `4 r S * (r * Box_d^{rad} u)` identically over any `CommRingOps R`. -/
theorem wwr_liouville_darboux_conjugation
    (d : Nat) (r S S_r S_rr u u_r u_rr u_tt : R)
    (hSr : natCast 2 * r * S_r = intCast ((d : Int) - 1) * S)
    (hSrr : natCast 4 * (r * r) * S_rr = intCast (((d : Int) - 1) * ((d : Int) - 3)) * S) :
    let psi := S * u
    let psi_tt := S * u_tt
    let psi_rr := S_rr * u + natCast 2 * S_r * u_r + S * u_rr
    natCast 4 * (r * r) * (psi_tt - psi_rr) +
      intCast (((d : Int) - 1) * ((d : Int) - 3)) * psi =
      natCast 4 * r * S * wwr_radialWaveCleared d r u_r u_rr u_tt := by
  intro psi psi_tt psi_rr
  have h2 : (natCast 2 : R) = 1 + 1 := natCast_two_eq_one_add_one
  have h4 : (natCast 4 : R) = (1 + 1) * (1 + 1) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, natCast_mul, h2]
  have hExpand :
      natCast 4 * (r * r) * (psi_tt - psi_rr) =
        natCast 4 * (r * r) * S * u_tt -
        (natCast 4 * (r * r) * S_rr) * u -
        natCast 4 * r * (natCast 2 * r * S_r) * u_r -
        natCast 4 * (r * r) * S * u_rr := by
    dsimp only [psi_tt, psi_rr]; rw [h2, h4]; poly_ring_r
  rw [hExpand, hSrr, hSr]
  dsimp only [psi, wwr_radialWaveCleared]
  rw [h4]; poly_ring_r

/-- Abstract radial derivation `D = d/dr` on a commutative ring `R` at radial coordinate `r`. -/
structure WwrRadialDeriv (R : Type) [CommRingOps R] (r : R) where
  D : R → R
  D_add : ∀ x y : R, D (x + y) = D x + D y
  D_mul : ∀ x y : R, D (x * y) = D x * y + x * D y
  D_r : D r = 1

theorem wwr_radialDeriv_zero {r : R} (dr : WwrRadialDeriv R r) : dr.D 0 = 0 := by
  have h := dr.D_add 0 0
  rw [add_zero] at h
  calc dr.D 0 = (dr.D 0 + dr.D 0) - dr.D 0 := by poly_ring_r
    _ = dr.D 0 - dr.D 0 := by rw [← h]
    _ = 0 := sub_self _

theorem wwr_radialDeriv_neg {r : R} (dr : WwrRadialDeriv R r) (x : R) :
    dr.D (-x) = -dr.D x := by
  have h := dr.D_add (-x) x
  rw [show -x + x = 0 by poly_ring_r, wwr_radialDeriv_zero] at h
  calc dr.D (-x) = (dr.D (-x) + dr.D x) - dr.D x := by poly_ring_r
    _ = 0 - dr.D x := by rw [← h]
    _ = -dr.D x := by poly_ring_r

theorem wwr_radialDeriv_one {r : R} (dr : WwrRadialDeriv R r) : dr.D 1 = 0 := by
  have h := dr.D_mul 1 1
  rw [mul_one, mul_one, one_mul] at h
  calc dr.D 1 = (dr.D 1 + dr.D 1) - dr.D 1 := by poly_ring_r
    _ = dr.D 1 - dr.D 1 := by rw [← h]
    _ = 0 := sub_self _

theorem wwr_radialDeriv_natCast {r : R} (dr : WwrRadialDeriv R r) :
    ∀ n : Nat, dr.D (natCast n) = 0
  | 0 => wwr_radialDeriv_zero dr
  | n + 1 => by
      rw [natCast_succ, dr.D_add, wwr_radialDeriv_natCast dr n, wwr_radialDeriv_one dr, add_zero]

theorem wwr_radialDeriv_intCast {r : R} (dr : WwrRadialDeriv R r) (z : Int) :
    dr.D (intCast z) = 0 := by
  cases z with
  | ofNat n => exact wwr_radialDeriv_natCast dr n
  | negSucc n =>
      have hNeg : (Int.negSucc n : Int) = -((n + 1 : Nat) : Int) := rfl
      rw [hNeg, intCast_neg, intCast_ofNat, wwr_radialDeriv_neg, wwr_radialDeriv_natCast]
      poly_ring_r

/-- Doubled radial Euler operator `E_2(f) = 2 r D(f)` (keeping half-integer exponents integral). -/
def wwr_doubledEuler {r : R} (dr : WwrRadialDeriv R r) (f : R) : R :=
  natCast 2 * r * dr.D f

theorem wwr_doubledEuler_mul {r : R} (dr : WwrRadialDeriv R r) (x y : R) :
    wwr_doubledEuler dr (x * y) = wwr_doubledEuler dr x * y + x * wwr_doubledEuler dr y := by
  unfold wwr_doubledEuler
  rw [dr.D_mul]
  poly_ring_r

/-- Exact operator identity `4 r^2 D^2(f) = E_2(E_2(f)) - 2 E_2(f)` derived from the Leibniz rule. -/
theorem wwr_doubledEuler_second_deriv {r : R} (dr : WwrRadialDeriv R r) (f : R) :
    natCast 4 * (r * r) * dr.D (dr.D f) =
      wwr_doubledEuler dr (wwr_doubledEuler dr f) - natCast 2 * wwr_doubledEuler dr f := by
  unfold wwr_doubledEuler
  have h2 : (natCast 2 : R) = 1 + 1 := natCast_two_eq_one_add_one
  have h4 : (natCast 4 : R) = (1 + 1) * (1 + 1) := by
    rw [show (4 : Nat) = 2 * 2 from rfl, natCast_mul, h2]
  have hD : dr.D (natCast 2 * r * dr.D f) =
      natCast 2 * dr.D f + natCast 2 * r * dr.D (dr.D f) := by
    rw [dr.D_mul, dr.D_mul, wwr_radialDeriv_natCast dr 2, dr.D_r, zero_mul, zero_add, mul_one]
  rw [hD, h2, h4]
  poly_ring_r

/-- Universal doubled-Euler eigenfunction law: `E_2(f) = lam * f` forces
    `4 r^2 D^2(f) = lam * (lam - 2) * f`. -/
theorem wwr_doubledEuler_eigen_second_deriv {r : R} (dr : WwrRadialDeriv R r)
    (lam : Int) (f : R) (heig : wwr_doubledEuler dr f = intCast lam * f) :
    natCast 4 * (r * r) * dr.D (dr.D f) = intCast (lam * (lam - 2)) * f := by
  rw [wwr_doubledEuler_second_deriv, heig]
  have hIter : wwr_doubledEuler dr (intCast lam * f) = intCast lam * (intCast lam * f) := by
    unfold wwr_doubledEuler at heig ⊢
    rw [dr.D_mul, wwr_radialDeriv_intCast, zero_mul, zero_add]
    calc natCast 2 * r * (intCast lam * dr.D f)
        = intCast lam * (natCast 2 * r * dr.D f) := by poly_ring_r
      _ = intCast lam * (intCast lam * f) := by rw [heig]
  rw [hIter, intCast_mul, intCast_sub lam 2, show (2 : Int) = ((2 : Nat) : Int) from rfl, intCast_ofNat]
  poly_ring_r

theorem wwr_doubledEuler_ringPow {r : R} (dr : WwrRadialDeriv R r)
    (x : R) (lam : Int) (hx : wwr_doubledEuler dr x = intCast lam * x) :
    ∀ n : Nat, wwr_doubledEuler dr (ringPow x n) = intCast ((n : Int) * lam) * ringPow x n
  | 0 => by
      simp only [ringPow_zero, Int.natCast_zero, intCast_zero, zero_mul]
      unfold wwr_doubledEuler
      rw [wwr_radialDeriv_one, mul_zero]
  | n + 1 => by
      rw [ringPow_succ, wwr_doubledEuler_mul, wwr_doubledEuler_ringPow dr x lam hx n, hx]
      have hCoef : ((n + 1 : Nat) : Int) * lam = (n : Int) * lam + lam := by
        rw [Int.natCast_add, Int.add_mul]
        show (n : Int) * lam + 1 * lam = (n : Int) * lam + lam
        rw [Int.one_mul]
      rw [hCoef, intCast_add]
      poly_ring_r

theorem wwr_doubledEuler_r_inv {r r_inv : R} (dr : WwrRadialDeriv R r) (hinv : r * r_inv = 1) :
    wwr_doubledEuler dr r_inv = intCast (-2) * r_inv := by
  have h1 : wwr_doubledEuler dr (r * r_inv) = 0 := by
    rw [hinv]; unfold wwr_doubledEuler; rw [wwr_radialDeriv_one, mul_zero]
  rw [wwr_doubledEuler_mul] at h1
  have hEr : wwr_doubledEuler dr r = natCast 2 * r := by
    unfold wwr_doubledEuler; rw [dr.D_r, mul_one]
  rw [hEr] at h1
  have hMul := congrArg (fun z => r_inv * z) h1
  rw [mul_zero] at hMul
  have h2 : (natCast 2 : R) = 1 + 1 := natCast_two_eq_one_add_one
  have hNeg2 : (intCast (-2) : R) = -(1 + 1) := by
    rw [show (-2 : Int) = -((2 : Nat) : Int) from rfl, intCast_neg, intCast_ofNat, h2]
  have hSimp : r_inv * (natCast 2 * r * r_inv + r * wwr_doubledEuler dr r_inv) =
      natCast 2 * r_inv + wwr_doubledEuler dr r_inv := by
    calc r_inv * (natCast 2 * r * r_inv + r * wwr_doubledEuler dr r_inv)
        = natCast 2 * (r * r_inv) * r_inv + (r * r_inv) * wwr_doubledEuler dr r_inv := by poly_ring_r
      _ = natCast 2 * 1 * r_inv + 1 * wwr_doubledEuler dr r_inv := by rw [hinv]
      _ = natCast 2 * r_inv + wwr_doubledEuler dr r_inv := by poly_ring_r
  rw [hSimp] at hMul
  rw [hNeg2]
  calc wwr_doubledEuler dr r_inv
      = (natCast 2 * r_inv + wwr_doubledEuler dr r_inv) - natCast 2 * r_inv := by poly_ring_r
    _ = 0 - natCast 2 * r_inv := by rw [hMul]
    _ = -(1 + 1) * r_inv := by rw [h2]; poly_ring_r

theorem wwr_doubledEuler_sqrt_r {r s : R} (dr : WwrRadialDeriv R r) (hs : s * s = r) :
    wwr_doubledEuler dr s = intCast 1 * s := by
  have hD : dr.D (s * s) = natCast 2 * s * dr.D s := by
    rw [dr.D_mul, natCast_two_eq_one_add_one]; poly_ring_r
  rw [hs, dr.D_r] at hD
  unfold wwr_doubledEuler
  have h1 : natCast 2 * r * dr.D s = natCast 2 * (s * s) * dr.D s := by rw [hs]
  rw [intCast_one, one_mul, h1]
  calc natCast 2 * (s * s) * dr.D s = s * (natCast 2 * s * dr.D s) := by poly_ring_r
    _ = s * 1 := by rw [← hD]
    _ = s := mul_one s

theorem wwr_doubledEuler_sqrt_r_inv {r s s_inv : R} (dr : WwrRadialDeriv R r)
    (hs : s * s = r) (hsinv : s * s_inv = 1) :
    wwr_doubledEuler dr s_inv = intCast (-1) * s_inv := by
  have h1 : wwr_doubledEuler dr (s * s_inv) = 0 := by
    rw [hsinv]; unfold wwr_doubledEuler; rw [wwr_radialDeriv_one, mul_zero]
  rw [wwr_doubledEuler_mul, wwr_doubledEuler_sqrt_r dr hs, intCast_one, one_mul, hsinv] at h1
  have hMul := congrArg (fun z => s_inv * z) h1
  rw [mul_zero] at hMul
  have hSimp : s_inv * (1 + s * wwr_doubledEuler dr s_inv) =
      s_inv + wwr_doubledEuler dr s_inv := by
    calc s_inv * (1 + s * wwr_doubledEuler dr s_inv)
        = s_inv + (s * s_inv) * wwr_doubledEuler dr s_inv := by poly_ring_r
      _ = s_inv + 1 * wwr_doubledEuler dr s_inv := by rw [hsinv]
      _ = s_inv + wwr_doubledEuler dr s_inv := by poly_ring_r
  rw [hSimp] at hMul
  have hNeg1 : (intCast (-1) : R) = -1 := by
    rw [show (-1 : Int) = -((1 : Nat) : Int) from rfl, intCast_neg, intCast_ofNat, natCast_one]
  rw [hNeg1]
  calc wwr_doubledEuler dr s_inv
      = (s_inv + wwr_doubledEuler dr s_inv) - s_inv := by poly_ring_r
    _ = 0 - s_inv := by rw [hMul]
    _ = (-1) * s_inv := by poly_ring_r

/-- Exact `4 r^2`-cleared radial wave residual on any power-law envelope `A` with doubled
    attenuation exponent `k : Int` (`2 r A_r = -k A`, `4 r^2 A_rr = k (k + 2) A`). -/
theorem wwr_powerLaw_outgoing_wave_residual
    (d : Nat) (k : Int) (r A A_r A_rr F_0 F_1 F_2 : R)
    (hAr : natCast 2 * r * A_r = intCast (-k) * A)
    (hArr : natCast 4 * (r * r) * A_rr = intCast (k * (k + 2)) * A) :
    let u_tt := A * F_2
    let u_r := A_r * F_0 - A * F_1
    let u_rr := A_rr * F_0 - natCast 2 * A_r * F_1 + A * F_2
    natCast 4 * r * wwr_radialWaveCleared d r u_r u_rr u_tt =
      natCast 4 * r * intCast (((d : Int) - 1) - k) * A * F_1 -
      intCast (k * (k + 4 - 2 * (d : Int))) * A * F_0 := by
  intro u_tt u_r u_rr
  have hDecomp := (wwr_outgoing_wave_transport_tail_decomp d r A A_r A_rr F_0 F_1 F_2).2
  change natCast 4 * r * wwr_radialWaveCleared d r u_r u_rr u_tt = _ at hDecomp
  rw [hDecomp, hAr, hArr]
  have hT : intCast (-k) * A + intCast ((d : Int) - 1) * A =
      intCast (((d : Int) - 1) - k) * A := by
    rw [intCast_sub ((d : Int) - 1) k, intCast_neg k]; poly_ring_r
  have hW : intCast (k * (k + 2)) * A + natCast 2 * intCast ((d : Int) - 1) * (intCast (-k) * A) =
      intCast (k * (k + 4 - 2 * (d : Int))) * A := by
    have hZ : k * (k + 4 - 2 * (d : Int)) = k * (k + 2) + 2 * ((d : Int) - 1) * (-k) := by
      change k * (k + ((1 + 1) + (1 + 1)) - (1 + 1) * (d : Int)) =
        k * (k + (1 + 1)) + (1 + 1) * ((d : Int) - 1) * (-k)
      poly_ring_r
    rw [hZ, intCast_add, intCast_mul (2 * ((d : Int) - 1)) (-k),
        intCast_mul 2 ((d : Int) - 1), show (intCast 2 : R) = natCast 2 from intCast_ofNat 2]
    poly_ring_r
  rw [hT, hW]
  poly_ring_r

/-- **Half-Integer Outgoing Spherical-Wave Tail Theorem (`wwr_halfInt_outgoing_wave_tail_exact`)**:
    In any ring with a radial derivation `dr : WwrRadialDeriv R r` and `s^2 = r`, `s * s_inv = 1`,
    the unique transport-eliminating envelope `A = s_inv^{d - 1} = r^{-(d - 1)/2}` (`1 <= d`)
    identically cancels both `F_2` and the transport term `F_1`, leaving the exact universal
    Liouville-Darboux wake residual `4 r^2 Box_d^{rad} u = (d - 1)(d - 3) A F_0`. -/
theorem wwr_halfInt_outgoing_wave_tail_exact
    {r s s_inv : R} (dr : WwrRadialDeriv R r) (hs : s * s = r) (hsinv : s * s_inv = 1)
    (d : Nat) (hd : 1 ≤ d) (F_0 F_1 F_2 : R) :
    let A := ringPow s_inv (d - 1)
    let A_r := dr.D A
    let A_rr := dr.D A_r
    let u_tt := A * F_2
    let u_r := A_r * F_0 - A * F_1
    let u_rr := A_rr * F_0 - natCast 2 * A_r * F_1 + A * F_2
    natCast 2 * r * A_r + intCast ((d : Int) - 1) * A = 0 ∧
    natCast 4 * r * wwr_radialWaveCleared d r u_r u_rr u_tt =
      intCast (((d : Int) - 1) * ((d : Int) - 3)) * A * F_0 := by
  intro A A_r A_rr u_tt u_r u_rr
  have hdInt : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
  have hAr : natCast 2 * r * A_r = intCast (-((d : Int) - 1)) * A := by
    have hPow := wwr_doubledEuler_ringPow dr s_inv (-1)
      (wwr_doubledEuler_sqrt_r_inv dr hs hsinv) (d - 1)
    have hCoef : ((d - 1 : Nat) : Int) * (-1) = -((d : Int) - 1) := by rw [hdInt]; omega
    rw [hCoef] at hPow
    exact hPow
  have hArr : natCast 4 * (r * r) * A_rr = intCast (((d : Int) - 1) * (((d : Int) - 1) + 2)) * A := by
    have hEig := wwr_doubledEuler_eigen_second_deriv dr (-((d : Int) - 1)) A hAr
    have hCoef : (-((d : Int) - 1)) * (-((d : Int) - 1) - 2) =
        ((d : Int) - 1) * (((d : Int) - 1) + 2) := by
      change (-((d : Int) - 1)) * (-((d : Int) - 1) - (1 + 1)) =
        ((d : Int) - 1) * (((d : Int) - 1) + (1 + 1))
      poly_ring_r
    rw [hCoef] at hEig
    exact hEig
  refine ⟨by rw [hAr, intCast_neg]; poly_ring_r, ?_⟩
  have hRes := wwr_powerLaw_outgoing_wave_residual d ((d : Int) - 1) r A A_r A_rr F_0 F_1 F_2 hAr hArr
  change natCast 4 * r * wwr_radialWaveCleared d r u_r u_rr u_tt = _ at hRes
  have hZero : ((d : Int) - 1) - ((d : Int) - 1) = 0 := Int.sub_self _
  have hTail : ((d : Int) - 1) * (((d : Int) - 1) + 4 - 2 * (d : Int)) =
      -(((d : Int) - 1) * ((d : Int) - 3)) := by
    change ((d : Int) - 1) * (((d : Int) - 1) + ((1 + 1) + (1 + 1)) - (1 + 1) * (d : Int)) =
      -(((d : Int) - 1) * ((d : Int) - (1 + 1 + 1)))
    poly_ring_r
  rw [hRes, hZero, hTail, intCast_zero, intCast_neg]
  poly_ring_r

/-- **Integer-Power Laurent Transport Equation (`wwr_laurent_transport_forces_odd_dim`)**:
    For an integer-power Laurent envelope `A(r) = r^{-m}` (`m : Nat`, doubled exponent `k = 2 m`),
    vanishing of the transport coefficient `(d - 1) - 2 m` forces `d = 2 m + 1` (odd). -/
theorem wwr_laurent_transport_forces_odd_dim (d m : Nat) :
    ((d : Int) - 1) - 2 * (m : Int) = 0 ↔ d = 2 * m + 1 := by
  constructor
  · intro h
    have hEq : (d : Int) = ((2 * m + 1 : Nat) : Int) := by
      calc (d : Int) = (((d : Int) - 1) - 2 * (m : Int)) + (2 * (m : Int) + 1) := by
            change (d : Int) = (((d : Int) - 1) - (1 + 1) * (m : Int)) + ((1 + 1) * (m : Int) + 1)
            poly_ring_r
        _ = 0 + (2 * (m : Int) + 1) := by rw [h]
        _ = 2 * (m : Int) + 1 := Int.zero_add _
        _ = ((2 * m + 1 : Nat) : Int) := by rw [Int.natCast_add, Int.natCast_mul]; rfl
    exact Int.ofNat.inj hEq
  · rintro rfl
    rw [Int.natCast_add, Int.natCast_mul]
    change ((((1 + 1) * (m : Int) + 1) - 1) - (1 + 1) * (m : Int)) = 0
    poly_ring_r

/-- Every even spatial dimension `d % 2 = 0` admits no single-power integer Laurent envelope
    `A(r) = r^{-m}` eliminating radial transport dispersion. -/
theorem wwr_even_dim_no_laurent_transport_free (d : Nat) (heven : d % 2 = 0) (m : Nat) :
    ((d : Int) - 1) - 2 * (m : Int) ≠ 0 := by
  intro h
  have hd : d = 2 * m + 1 := (wwr_laurent_transport_forces_odd_dim d m).mp h
  rw [hd] at heven
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  rw [hodd] at heven
  exact Nat.noConfusion heven

/-- Derivation-backed Laurent transport law on `A = r_inv^m = r^{-m}` (`r * r_inv = 1`):
    the transport coefficient equals `(d - 1 - 2 m) * r^{-m}`. -/
theorem wwr_laurent_monomial_transport_coeff
    {r r_inv : R} (dr : WwrRadialDeriv R r) (hinv : r * r_inv = 1) (d m : Nat) :
    let A := ringPow r_inv m
    natCast 2 * r * dr.D A + intCast ((d : Int) - 1) * A =
      intCast (((d : Int) - 1) - 2 * (m : Int)) * A := by
  intro A
  have hPow := wwr_doubledEuler_ringPow dr r_inv (-2) (wwr_doubledEuler_r_inv dr hinv) m
  have hCoef : (m : Int) * (-2) = -(2 * (m : Int)) := by
    change (m : Int) * (-(1 + 1)) = -((1 + 1) * (m : Int))
    poly_ring_r
  rw [hCoef] at hPow
  change natCast 2 * r * dr.D A = intCast (-(2 * (m : Int))) * A at hPow
  rw [hPow, intCast_sub ((d : Int) - 1) (2 * (m : Int)), intCast_neg (2 * (m : Int))]
  poly_ring_r

end RadialWaveHuygens

/-- Cleared radial wave-operator residual `4 r^2 * r^{(d-1)/2} * Box_d^{rad}(r^{-(d-1)/2} F(t - r))`
    evaluated at unit radius `r = 1` directly from the outgoing spherical-wave 2-jet
    `(4 u_tt, 2 u_r, 4 u_rr)` on an arbitrary wave-profile 2-jet `(F_0, F_1, F_2) : Int^3`. -/
def wwr_radialWaveResidual (d : Nat) (F_0 F_1 F_2 : Int) : Int :=
  let dm1 : Int := (d : Int) - 1
  let dp1 : Int := (d : Int) + 1
  let four_utt : Int := 4 * F_2
  let two_ur : Int := -dm1 * F_0 - 2 * F_1
  let four_urr : Int := dm1 * dp1 * F_0 + 4 * dm1 * F_1 + 4 * F_2
  four_utt - four_urr - 2 * dm1 * two_ur

/-- Exact Liouville-Darboux tail evaluation: the `F_2` and `F_1` terms cancel identically for
    every spatial dimension `d`, leaving the universal centrifugal wake `(d - 1)(d - 3) F_0`. -/
theorem wwr_radialWaveResidual_eq (d : Nat) (F_0 F_1 F_2 : Int) :
    wwr_radialWaveResidual d F_0 F_1 F_2 = ((d : Int) - 1) * ((d : Int) - 3) * F_0 := by
  unfold wwr_radialWaveResidual
  change ((1 + 1) + (1 + 1)) * F_2 -
    (((d : Int) - 1) * ((d : Int) + 1) * F_0 +
      ((1 + 1) + (1 + 1)) * ((d : Int) - 1) * F_1 +
      ((1 + 1) + (1 + 1)) * F_2) -
    (1 + 1) * ((d : Int) - 1) * (-((d : Int) - 1) * F_0 - (1 + 1) * F_1) =
    ((d : Int) - 1) * ((d : Int) - (1 + 1 + 1)) * F_0
  poly_ring_r

/-- **Universal Wake-Free Outgoing Spherical-Wave Classification (`wwr_radialWaveResidual_zero_iff`)**:
    An outgoing spherical wave `u(t, r) = r^{-(d - 1)/2} F(t - r)` annihilates the radial
    d'Alembertian for every profile 2-jet `(F_0, F_1, F_2) : Int^3` if and only if
    `d = 1` or `d = 3`. -/
theorem wwr_radialWaveResidual_zero_iff (d : Nat) :
    (∀ F_0 F_1 F_2 : Int, wwr_radialWaveResidual d F_0 F_1 F_2 = 0) ↔ (d = 1 ∨ d = 3) := by
  constructor
  · intro h
    have h1 := h 1 0 0
    rw [wwr_radialWaveResidual_eq, Int.mul_one] at h1
    rcases Int.mul_eq_zero.mp h1 with hd1 | hd3
    · left
      have hEq : (d : Int) = (1 : Nat) := by
        calc (d : Int) = ((d : Int) - 1) + 1 := (Int.sub_add_cancel _ _).symm
          _ = 0 + 1 := by rw [hd1]
          _ = 1 := Int.zero_add 1
      exact Int.ofNat.inj hEq
    · right
      have hEq : (d : Int) = (3 : Nat) := by
        calc (d : Int) = ((d : Int) - 3) + 3 := (Int.sub_add_cancel _ _).symm
          _ = 0 + 3 := by rw [hd3]
          _ = 3 := Int.zero_add 3
      exact Int.ofNat.inj hEq
  · rintro (rfl | rfl) F_0 F_1 F_2 <;> rw [wwr_radialWaveResidual_eq] <;> simp

/-- Non-degenerate angular sphere `S^{d - 1}`: connected transverse angular directions require
    `d >= 2` (at `d = 1`, `S^0 = {-1, +1}` is discrete with zero transverse modes). -/
def wwr_hasNonDegenerateSphere (d : Nat) : Prop :=
  2 ≤ d

/-- Criterion (5): Sharp distortionless Huygens spherical-wave lightcone on a non-degenerate
    angular sphere (`d >= 2`) — every outgoing spherical-wave profile 2-jet `(F_0, F_1, F_2)`
    propagates wake-free (`wwr_radialWaveResidual d F_0 F_1 F_2 = 0`). -/
def wwr_sharpHuygensLightcone (d : Nat) : Prop :=
  wwr_hasNonDegenerateSphere d ∧ ∀ F_0 F_1 F_2 : Int, wwr_radialWaveResidual d F_0 F_1 F_2 = 0

/-- **Liouville-Darboux `d = 3` Sharp Huygens Uniqueness (`wwr_sharpHuygensLightcone_iff_d3`)**:
    On a non-degenerate angular sphere (`d >= 2`), universal wake-free outgoing spherical-wave
    propagation holds if and only if `d = 3`. -/
theorem wwr_sharpHuygensLightcone_iff_d3 (d : Nat) :
    wwr_sharpHuygensLightcone d ↔ d = 3 := by
  unfold wwr_sharpHuygensLightcone wwr_hasNonDegenerateSphere
  rw [wwr_radialWaveResidual_zero_iff]
  constructor
  · rintro ⟨h2, rfl | rfl⟩
    · exact absurd h2 (by decide)
    · rfl
  · rintro rfl
    exact ⟨by decide, Or.inr rfl⟩

/-- Pairwise pinning: propagating bulk gravitons + UV-renormalizable Yang-Mills already force `d = 3`. -/
theorem wwr_graviton_plus_ym_forces_d3 (d : Nat) :
    (wwr_hasPropagatingGravitons d ∧ wwr_ymRenormalizable d) ↔ d = 3 := by
  rw [wwr_ymRenormalizable_iff]
  unfold wwr_hasPropagatingGravitons
  rw [wwr_ttDim_pos_iff]
  constructor
  · intro h; omega
  · rintro rfl; decide

/-- Pairwise pinning: propagating bulk gravitons + Ehrenfest stable orbits already force `d = 3`. -/
theorem wwr_graviton_plus_kepler_forces_d3 (d : Nat) :
    (wwr_hasPropagatingGravitons d ∧ wwr_stableKeplerOrbits d) ↔ d = 3 := by
  unfold wwr_hasPropagatingGravitons wwr_stableKeplerOrbits wwr_ehrenfestStiffness
  rw [wwr_ttDim_pos_iff]
  constructor
  · intro h; omega
  · rintro rfl; decide

/-- **Fivefold `d = 3` Singleton Theorem (`wwr_fivefold_d3_singleton`)**:
    For spatial dimension `d >= 1`, the conjunction of the five criteria
    1. propagating bulk gravitons (`wwr_ttDim d > 0`),
    2. UV-renormalizable Yang-Mills coupling (`2 [g_YM] = 3 - d >= 0`),
    3. Ehrenfest stable inverse-flux bound orbits (`4 - d > 0`),
    4. the homological Poincare-Peierls window on `T_l^d`, and
    5. distortionless Liouville-Darboux sharp Huygens spherical-wave lightcone on a non-degenerate
       angular sphere (`wwr_sharpHuygensLightcone`: `2 <= d` and universal vanishing of the radial
       d'Alembertian residual `wwr_radialWaveResidual d F_0 F_1 F_2 = 0`)
    holds if and only if `d = 3`. Criterion 4 enters through `hpw_poincare_peierls_unique_window_2_3`,
    and criterion 5 enters through `wwr_sharpHuygensLightcone_iff_d3`. -/
theorem wwr_fivefold_d3_singleton (d : Nat) :
    (1 ≤ d ∧
     wwr_hasPropagatingGravitons d ∧
     wwr_ymRenormalizable d ∧
     wwr_stableKeplerOrbits d ∧
     wwr_poincarePeierlsWindow d ∧
     wwr_sharpHuygensLightcone d) ↔ d = 3 := by
  rw [wwr_sharpHuygensLightcone_iff_d3, wwr_ymRenormalizable_iff]
  unfold wwr_hasPropagatingGravitons wwr_stableKeplerOrbits wwr_ehrenfestStiffness
  rw [wwr_ttDim_pos_iff]
  constructor
  · rintro ⟨_, _, _, _, _, hHuyg⟩
    exact hHuyg
  · rintro rfl
    exact ⟨by decide, by decide, by decide, by decide,
      (wwr_poincarePeierlsWindow_iff (by decide)).mpr (Or.inr rfl), rfl⟩

/-- Explicit separation witnesses for neighboring spatial dimensions `d = 1, 2, 4, 5`:
    - `d = 1`: YM, Kepler, and 1D wake-free travelling wave hold, while `ttDim 1 = 0` (no gravitons),
      Peierls fails, and `wwr_sharpHuygensLightcone 1` fails because `S^0` is degenerate (`d < 2`).
    - `d = 2`: YM, Kepler, & Peierls hold, while `ttDim 2 = 0` (no gravitons) and
      `wwr_sharpHuygensLightcone 2` fails with radial wake residual `-1`.
    - `d = 4`: `ttDim 4 = 5` (gravitons exist), while YM, Kepler, Peierls, &
      `wwr_sharpHuygensLightcone 4` all fail (radial wake residual `+3`).
    - `d = 5`: `ttDim 5 = 9` (gravitons) and integer-Laurent transport cancellation (`m = 2`) hold,
      while YM, Kepler, Peierls, and single-envelope `wwr_sharpHuygensLightcone 5` fail (radial
      wake residual `+8`).
    The Peierls entries are evaluated through `hpw_poincare_peierls_unique_window_2_3` and the
    Huygens entries through `wwr_sharpHuygensLightcone_iff_d3` / `wwr_radialWaveResidual`. -/
theorem wwr_d3_neighbor_separations :
    (wwr_ymRenormalizable 1 ∧ wwr_stableKeplerOrbits 1 ∧
      (∀ F_0 F_1 F_2 : Int, wwr_radialWaveResidual 1 F_0 F_1 F_2 = 0) ∧
      ¬ wwr_hasPropagatingGravitons 1 ∧ ¬ wwr_poincarePeierlsWindow 1 ∧
      ¬ wwr_sharpHuygensLightcone 1) ∧
    (wwr_ymRenormalizable 2 ∧ wwr_stableKeplerOrbits 2 ∧ wwr_poincarePeierlsWindow 2 ∧
      ¬ wwr_hasPropagatingGravitons 2 ∧ ¬ wwr_sharpHuygensLightcone 2 ∧
      wwr_radialWaveResidual 2 1 0 0 = -1) ∧
    (wwr_hasPropagatingGravitons 4 ∧ wwr_ttDim 4 = 5 ∧
      ¬ wwr_ymRenormalizable 4 ∧ ¬ wwr_stableKeplerOrbits 4 ∧
      ¬ wwr_poincarePeierlsWindow 4 ∧ ¬ wwr_sharpHuygensLightcone 4 ∧
      wwr_radialWaveResidual 4 1 0 0 = 3) ∧
    (wwr_hasPropagatingGravitons 5 ∧ wwr_ttDim 5 = 9 ∧
      ((5 : Int) - 1) - 2 * (2 : Int) = 0 ∧
      ¬ wwr_ymRenormalizable 5 ∧ ¬ wwr_stableKeplerOrbits 5 ∧
      ¬ wwr_poincarePeierlsWindow 5 ∧ ¬ wwr_sharpHuygensLightcone 5 ∧
      wwr_radialWaveResidual 5 1 0 0 = 8) := by
  rw [wwr_poincarePeierlsWindow_iff (by decide : 1 ≤ 1), wwr_poincarePeierlsWindow_iff (by decide : 1 ≤ 2),
    wwr_poincarePeierlsWindow_iff (by decide : 1 ≤ 4), wwr_poincarePeierlsWindow_iff (by decide : 1 ≤ 5),
    wwr_ymRenormalizable_iff, wwr_ymRenormalizable_iff, wwr_ymRenormalizable_iff, wwr_ymRenormalizable_iff,
    wwr_sharpHuygensLightcone_iff_d3, wwr_sharpHuygensLightcone_iff_d3,
    wwr_sharpHuygensLightcone_iff_d3, wwr_sharpHuygensLightcone_iff_d3,
    wwr_radialWaveResidual_zero_iff]
  unfold wwr_hasPropagatingGravitons wwr_stableKeplerOrbits
         wwr_ehrenfestStiffness wwr_ttDim wwr_radialWaveResidual
  decide

end ReflectiveFixedPoint

end PvPCore
