/-
  PvPCore/SymmetricMassGeneration.lean
  Constructive mechanization (100% Classical.choice-free, zero sorryAx, zero Lean.ofReduceBool)
  of microscopic quartic Symmetric Mass Generation (SMG):

  1. Exact Bott-periodicity representation Cl_{8,0}(Z) ≅ M_{16}(R) via 8 real symmetric
     16 x 16 Majorana matrices (gamma_0 = X2 ⊗ I_8, gamma_k = E2 ⊗ alpha_k for k = 1..7),
     fermion parity P_8 = gamma_0 ... gamma_7 = Z2 ⊗ I_8, and exact time-reversal forbiddance
     of all 28 quadratic mass bilinears i * gamma_a * gamma_b under T = K.

  2. Exact N_f in {2, 4, 6} Majorana obstruction theorems proving why fewer than 8 Majorana
     modes cannot open a unique BDI-symmetric, fermion-parity-preserving spectral gap:
     - N_f = 2 (2 x 2): T = K, P_2 = i gamma_0 gamma_1 is T-odd; every Hermitian T-even,
       parity-preserving matrix in M_2(C) is a scalar multiple c_0 * I_2 (2-fold degenerate).
     - N_f = 4 (4 x 4): T = (X2 ⊗ E2) K satisfies T^2 = -I_4 (Kramers doublet) while
       Gamma_4 = gamma_0 gamma_1 gamma_2 gamma_3 = -(Z2 ⊗ Z2) is T-even; every Hermitian
       T-even, parity-preserving matrix in M_4(C) is strictly diagonal diag(a, b, b, a),
       and every H = c_0 * I_4 + c_4 * Gamma_4 has degenerate +1 and -1 parity eigenspaces.
     - N_f = 6 (8 x 8): gamma_k = i alpha_k (k = 0..5) with T = alpha_6 K (T^2 = -I_8),
       J_6 = alpha_0 ... alpha_5 = -alpha_6 (J_6^T = -J_6, J_6^2 = -I_8), and P_6 = -i J_6
       (T P_6 T^{-1} = -P_6); every Hermitian T-even, P_6-preserving matrix in M_8(C) is
       purely real symmetric and commutes with J_6, enforcing exact 2-fold Kramers/parity
       degeneracy over every LinearOrderedCommRing R (both real v ↦ J_6 v and complex
       psi ↦ U_6 conj(psi)).

  3. Fidkowski-Kitaev N_f = 8 [8,4,4] extended-Hamming Spin(7) quartic SMG Hamiltonian
     H_FK = -sum_{e : Fin 14} C_e:
     - Exact symmetry, fermion-parity conservation, pure quarticity, and exact integer
       rank-1 projector identity H_FK = I_16 + P_8 - 2 * (Omega Omega^T).
     - Exact ground state Omega (H_FK Omega = -14 * Omega, ||Omega||^2 = 8, P_8 Omega = Omega),
       idempotent gap-projector identity M_gap = 8 H_FK + 14 (Omega Omega^T) with
       M_gap^T = M_gap and M_gap^2 = 16 M_gap, and polymorphic variational spectral gap
       (Delta E = 14 overall, Delta E_even = 16 in the even-parity sector) with strict
       1D ground-state uniqueness over any LinearOrderedCommRing R.
     - Exact vanishing of all 8 single-Majorana expectations <Omega, gamma_a Omega> = 0 and
       all 28 Hermitian quadratic mass condensates <Omega | i gamma_a gamma_b | Omega> = 0.

  4. Two-octet (16-Majorana / 16-chiral-component) tensor-sum SMG Hamiltonian
     H_16 = H_FK ⊗ I_16 + I_16 ⊗ H_FK on Fin (16 * 16) with ground state Omega_16 = Omega ⊗ Omega,
     universal variational spectral gap Delta E = 14 above E_0 = -28, strict 1D uniqueness,
     exact vanishing of all intra-block and inter-block bilinear condensates, and direct
     synchronization with SM15 vs. SM16 = SM15 + nu_R^c anomaly cancellation from
     PvPCore.BaryogenesisTsirelsonFirewall.
-/

import PvPCore.BaryogenesisTsirelsonFirewall

namespace PvPCore

/-! ### Part 0: Ring-Cast, Complex-Pair, Ordered-Ring, and Signed-Permutation Helpers -/

section SmgHelpers

open CommRingOps ComplexPair

variable {R : Type} [CommRingOps R]

/-- Entrywise integer-to-ring cast for matrices. -/
def smg_castMat {m n : Nat} (A : Mat m n Int) : Mat m n R :=
  fun i j => intCast (A i j)

/-- Entrywise integer-to-ring cast for vectors. -/
def smg_castVec {n : Nat} (v : Fin n → Int) : Fin n → R :=
  fun i => intCast (v i)

/-- Entrywise real-to-complex lift for matrices. -/
def smg_ofRealMat {m n : Nat} (A : Mat m n R) : Mat m n (ComplexPair R) :=
  fun i j => ofReal (A i j)

/-- Entrywise real-to-complex lift for vectors. -/
def smg_ofRealVec {n : Nat} (v : Fin n → R) : Fin n → ComplexPair R :=
  fun i => ofReal (v i)

/-- Imaginary unit `i = (0, 1)` in `ComplexPair R`. -/
def smg_iUnit : ComplexPair R := ⟨0, 1⟩

/-- Entrywise complex conjugation on matrices (`K` action). -/
def smg_conjMat {m n : Nat} (A : Mat m n (ComplexPair R)) : Mat m n (ComplexPair R) :=
  fun i j => conj (A i j)

/-- Entrywise complex conjugation on vectors (`K` action). -/
def smg_conjVec {n : Nat} (v : Fin n → ComplexPair R) : Fin n → ComplexPair R :=
  fun i => conj (v i)

/-- Parity sign `false ↦ +1`, `true ↦ -1` over any `CommRingOps R`. -/
def smg_sign (b : Bool) : R :=
  if b then -1 else 1

@[simp] theorem smg_sign_false : (smg_sign false : R) = 1 := rfl
@[simp] theorem smg_sign_true : (smg_sign true : R) = -1 := rfl

theorem smg_sign_xor (a b : Bool) : (smg_sign (xor a b) : R) = smg_sign a * smg_sign b := by
  cases a <;> cases b <;>
    simp only [Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false,
      xor, smg_sign_false, smg_sign_true] <;> poly_ring_r

theorem smg_sign_not (b : Bool) : (smg_sign (!b) : R) = -(smg_sign b) := by
  cases b <;> simp only [Bool.not_true, Bool.not_false, smg_sign_false, smg_sign_true] <;> poly_ring_r

theorem smg_sign_intCast (b : Bool) : (intCast (smg_sign b : Int) : R) = smg_sign b := by
  cases b
  · exact intCast_one
  · show intCast (-1) = (-1 : R)
    rw [intCast_neg, intCast_one]

theorem smg_intCast_finSum {n : Nat} (f : Fin n → Int) :
    (intCast (finSum f) : R) = finSum (fun i => intCast (f i)) := by
  induction n with
  | zero => exact intCast_zero
  | succ n ih =>
      simp only [finSum]
      rw [intCast_add, ih]

theorem smg_castMat_zero (m n : Nat) :
    (smg_castMat (matZero m n) : Mat m n R) = matZero m n :=
  funext (fun _ => funext (fun _ => intCast_zero))

theorem smg_castMat_id (n : Nat) :
    (smg_castMat (matId n) : Mat n n R) = matId n := by
  funext i j
  simp only [smg_castMat, matId]
  by_cases h : i = j
  · simp [h, intCast_one]
  · simp [h, intCast_zero]

theorem smg_castMat_add {m n : Nat} (A B : Mat m n Int) :
    (smg_castMat (matAdd A B) : Mat m n R) = matAdd (smg_castMat A) (smg_castMat B) :=
  funext (fun i => funext (fun j => intCast_add (A i j) (B i j)))

theorem smg_castMat_sub {m n : Nat} (A B : Mat m n Int) :
    (smg_castMat (matSub A B) : Mat m n R) = matSub (smg_castMat A) (smg_castMat B) :=
  funext (fun i => funext (fun j => intCast_sub (A i j) (B i j)))

theorem smg_castMat_neg {m n : Nat} (A : Mat m n Int) :
    (smg_castMat (matNeg A) : Mat m n R) = matNeg (smg_castMat A) :=
  funext (fun i => funext (fun j => intCast_neg (A i j)))

theorem smg_castMat_scale {m n : Nat} (c : Int) (A : Mat m n Int) :
    (smg_castMat (matScale c A) : Mat m n R) = matScale (intCast c) (smg_castMat A) :=
  funext (fun i => funext (fun j => intCast_mul c (A i j)))

theorem smg_castMat_transpose {m n : Nat} (A : Mat m n Int) :
    (smg_castMat (transpose A) : Mat n m R) = transpose (smg_castMat A) := rfl

theorem smg_castMat_mul {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) :
    (smg_castMat (matMul A B) : Mat m n R) = matMul (smg_castMat A) (smg_castMat B) := by
  funext i j
  simp only [smg_castMat, matMul]
  rw [smg_intCast_finSum]
  exact finSum_congr (fun l => intCast_mul (A i l) (B l j))

theorem smg_castMat_kron {mS nS mC nC : Nat} (A : Mat mS nS Int) (B : Mat mC nC Int) :
    (smg_castMat (matKron A B) : Mat (mS * mC) (nS * nC) R) =
      matKron (smg_castMat A) (smg_castMat B) := by
  funext r c
  simp only [smg_castMat, matKron]
  exact intCast_mul _ _

theorem smg_castMat_projKet {n : Nat} (v : Fin n → Int) :
    (smg_castMat (projKet v) : Mat n n R) = projKet (smg_castVec v) := by
  funext i j
  simp only [smg_castMat, projKet, outerKet, smg_castVec]
  exact intCast_mul (v i) (v j)

theorem smg_castVec_matVec {m n : Nat} (A : Mat m n Int) (v : Fin n → Int) :
    (smg_castVec (btf_matVec A v) : Fin m → R) = btf_matVec (smg_castMat A) (smg_castVec v) := by
  funext i
  simp only [smg_castVec, btf_matVec, smg_castMat]
  rw [smg_intCast_finSum]
  exact finSum_congr (fun j => intCast_mul (A i j) (v j))

theorem smg_castVec_inner {n : Nat} (u v : Fin n → Int) :
    (intCast (btf_vecInner u v) : R) = btf_vecInner (smg_castVec u) (smg_castVec v) := by
  simp only [btf_vecInner, smg_castVec]
  rw [smg_intCast_finSum]
  exact finSum_congr (fun i => intCast_mul (u i) (v i))

theorem smg_castVec_normSq {n : Nat} (v : Fin n → Int) :
    (intCast (btf_vecNormSq v) : R) = btf_vecNormSq (smg_castVec v) :=
  smg_castVec_inner v v

theorem smg_ofRealMat_mul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    smg_ofRealMat (matMul A B) = matMul (smg_ofRealMat A) (smg_ofRealMat B) := by
  funext i j
  simp only [smg_ofRealMat, matMul]
  rw [ofReal_finSum]
  exact finSum_congr (fun l => ofReal_mul (A i l) (B l j))

theorem smg_ofRealMat_id (n : Nat) :
    (smg_ofRealMat (matId n (R := R))) = matId n := by
  funext i j
  simp only [smg_ofRealMat, matId]
  by_cases h : i = j <;> simp [h, ofReal_one, ofReal_zero]

theorem smg_ofRealMat_neg {m n : Nat} (A : Mat m n R) :
    smg_ofRealMat (matNeg A) = matNeg (smg_ofRealMat A) := by
  funext i j
  ext <;> simp [smg_ofRealMat, matNeg, ofReal] <;> poly_ring_r

theorem smg_cAdjoint_ofRealMat {m n : Nat} (A : Mat m n R) :
    cAdjoint (smg_ofRealMat A) = smg_ofRealMat (transpose A) := by
  funext i j
  simp only [cAdjoint, smg_ofRealMat, transpose, conj_ofReal]

theorem smg_conjMat_ofRealMat {m n : Nat} (A : Mat m n R) :
    smg_conjMat (smg_ofRealMat A) = smg_ofRealMat A := by
  funext i j
  simp only [smg_conjMat, smg_ofRealMat, conj_ofReal]

theorem smg_cMatVec_ofReal {n : Nat} (A : Mat n n R) (v : Fin n → R) :
    cMatVec (smg_ofRealMat A) (smg_ofRealVec v) = smg_ofRealVec (btf_matVec A v) := by
  funext i
  simp only [cMatVec, smg_ofRealMat, smg_ofRealVec, btf_matVec]
  rw [ofReal_finSum]
  exact finSum_congr (fun j => (ofReal_mul (A i j) (v j)).symm)

theorem smg_cInner_ofReal {n : Nat} (u v : Fin n → R) :
    cInner (smg_ofRealVec u) (smg_ofRealVec v) = ofReal (btf_vecInner u v) := by
  simp only [cInner, smg_ofRealVec, btf_vecInner]
  rw [ofReal_finSum]
  exact finSum_congr (fun i => by rw [conj_ofReal, ← ofReal_mul])

theorem smg_cMatVec_scale {n : Nat} (α : ComplexPair R)
    (A : Mat n n (ComplexPair R)) (v : Fin n → ComplexPair R) :
    cMatVec (matScale α A) v = fun i => α * cMatVec A v i := by
  funext i
  simp only [cMatVec, matScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc α (A i j) (v j))

theorem smg_cMatVec_mul {n : Nat} (A B : Mat n n (ComplexPair R)) (v : Fin n → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i
  simp only [cMatVec, matMul]
  calc finSum (fun j => finSum (fun l => A i l * B l j) * v j)
      = finSum (fun j => finSum (fun l => A i l * (B l j * v j))) :=
          finSum_congr (fun j => by
            rw [← finSum_mul_right]
            exact finSum_congr (fun l => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun j => A i l * (B l j * v j))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun j => B l j * v j)) :=
          finSum_congr (fun l => finSum_mul_left _ _)

theorem smg_cMatVec_id {n : Nat} (v : Fin n → ComplexPair R) :
    cMatVec (matId n) v = v := by
  funext i
  simp only [cMatVec, matId]
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

theorem smg_cMatVec_conj {n : Nat} (A : Mat n n (ComplexPair R)) (v : Fin n → ComplexPair R) :
    cMatVec (smg_conjMat A) (smg_conjVec v) = smg_conjVec (cMatVec A v) := by
  funext i
  simp only [cMatVec, smg_conjMat, smg_conjVec]
  rw [conj_finSum]
  exact finSum_congr (fun j => (conj_mul (A i j) (v j)).symm)

theorem smg_cNormSq_conjVec {n : Nat} (v : Fin n → ComplexPair R) :
    cNormSq (smg_conjVec v) = cNormSq v := by
  unfold cNormSq smg_conjVec normSq
  exact finSum_congr (fun i => by simp only [conj_re, conj_im]; poly_ring_r)

theorem smg_cAdjoint_i_realSkew {n : Nat} (B : Mat n n R) (hSkew : transpose B = matNeg B) :
    cAdjoint (matScale smg_iUnit (smg_ofRealMat B)) = matScale smg_iUnit (smg_ofRealMat B) := by
  funext i j
  have hij : B j i = -(B i j) := congrFun (congrFun hSkew i) j
  ext <;> simp [cAdjoint, matScale, smg_iUnit, smg_ofRealMat, ofReal, hij] <;> poly_ring_r

theorem smg_conjMat_i_real {m n : Nat} (B : Mat m n R) :
    smg_conjMat (matScale smg_iUnit (smg_ofRealMat B)) =
      matNeg (matScale smg_iUnit (smg_ofRealMat B)) := by
  funext i j
  ext <;> simp [smg_conjMat, matNeg, matScale, smg_iUnit, smg_ofRealMat, ofReal] <;> poly_ring_r

theorem smg_quadForm_skew_two_mul_zero {n : Nat} (B : Mat n n R) (hSkew : transpose B = matNeg B)
    (v : Fin n → R) :
    natCast 2 * btf_quadForm B v = 0 := by
  have hflip : btf_quadForm B v = -btf_quadForm B v := by
    unfold btf_quadForm
    calc btf_vecInner v (btf_matVec B v)
        = btf_vecInner (btf_matVec (transpose B) v) v := btf_vecInner_matVec_transpose B v v
      _ = btf_vecInner v (btf_matVec (matNeg B) v) := by rw [hSkew, btf_vecInner_comm]
      _ = -(btf_vecInner v (btf_matVec B v)) := by
          unfold btf_vecInner btf_matVec matNeg
          rw [← finSum_neg]
          refine finSum_congr (fun i => ?_)
          rw [← mul_neg, ← finSum_neg]
          congr 1
          exact finSum_congr (fun j => neg_mul _ _)
  rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
  conv => lhs; rhs; rw [hflip]
  exact add_neg _

theorem smg_matVec_projKet {n : Nat} (u v : Fin n → R) :
    btf_matVec (projKet u) v = fun i => btf_vecInner u v * u i := by
  funext i
  unfold btf_matVec projKet outerKet btf_vecInner
  calc finSum (fun j => u i * u j * v j)
      = finSum (fun j => u i * (u j * v j)) := finSum_congr (fun j => mul_assoc _ _ _)
    _ = u i * finSum (fun j => u j * v j) := finSum_mul_left _ _
    _ = finSum (fun j => u j * v j) * u i := mul_comm _ _

theorem smg_quadForm_projKet {n : Nat} (u v : Fin n → R) :
    btf_quadForm (projKet u) v = btf_vecInner u v * btf_vecInner u v := by
  unfold btf_quadForm
  rw [smg_matVec_projKet, btf_vecInner_scale_right, btf_vecInner_comm]

theorem smg_matMul_projKet_projKet {n : Nat} (u : Fin n → R) :
    matMul (projKet u) (projKet u) = matScale (btf_vecNormSq u) (projKet u) := by
  funext i j
  unfold matMul matScale projKet outerKet btf_vecNormSq btf_vecInner
  calc finSum (fun l => u i * u l * (u l * u j))
      = finSum (fun l => (u l * u l) * (u i * u j)) := finSum_congr (fun l => by poly_ring_r)
    _ = finSum (fun l => u l * u l) * (u i * u j) := finSum_mul_right _ _

theorem smg_matMul_projKet_left {n : Nat} (A : Mat n n R) (u : Fin n → R) :
    matMul A (projKet u) = outerKet (btf_matVec A u) u := by
  funext i j
  unfold matMul projKet outerKet btf_matVec
  calc finSum (fun l => A i l * (u l * u j))
      = finSum (fun l => (A i l * u l) * u j) := finSum_congr (fun l => (mul_assoc _ _ _).symm)
    _ = finSum (fun l => A i l * u l) * u j := finSum_mul_right _ _

theorem smg_matMul_projKet_right {n : Nat} (A : Mat n n R) (u : Fin n → R) :
    matMul (projKet u) A = outerKet u (btf_matVec (transpose A) u) := by
  funext i j
  unfold matMul projKet outerKet btf_matVec transpose
  calc finSum (fun l => u i * u l * A l j)
      = finSum (fun l => u i * (A l j * u l)) := finSum_congr (fun l => by poly_ring_r)
    _ = u i * finSum (fun l => A l j * u l) := finSum_mul_left _ _

theorem smg_matMul_neg_left {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun l => neg_mul _ _)

theorem smg_matMul_neg_right {m k n : Nat} (A : Mat m k R) (B : Mat k n R) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j
  simp only [matMul, matNeg, ← finSum_neg]
  exact finSum_congr (fun l => mul_neg _ _)

theorem smg_matKron_add_left {mS nS mC nC : Nat}
    (A B : Mat mS nS R) (C : Mat mC nC R) :
    matKron (matAdd A B) C = matAdd (matKron A C) (matKron B C) := by
  funext r c
  simp only [matKron, matAdd]
  exact right_distrib _ _ _

theorem smg_matKron_add_right {mS nS mC nC : Nat}
    (A : Mat mS nS R) (B C : Mat mC nC R) :
    matKron A (matAdd B C) = matAdd (matKron A B) (matKron A C) := by
  funext r c
  simp only [matKron, matAdd]
  exact left_distrib _ _ _

theorem smg_matKron_sub_left {mS nS mC nC : Nat}
    (A B : Mat mS nS R) (C : Mat mC nC R) :
    matKron (matSub A B) C = matSub (matKron A C) (matKron B C) := by
  funext r c
  simp only [matKron, matSub]
  exact sub_mul _ _ _

theorem smg_matKron_sub_right {mS nS mC nC : Nat}
    (A : Mat mS nS R) (B C : Mat mC nC R) :
    matKron A (matSub B C) = matSub (matKron A B) (matKron A C) := by
  funext r c
  simp only [matKron, matSub]
  exact mul_sub _ _ _

theorem smg_matKron_scale_left {mS nS mC nC : Nat}
    (c : R) (A : Mat mS nS R) (B : Mat mC nC R) :
    matKron (matScale c A) B = matScale c (matKron A B) := by
  funext r col
  simp only [matKron, matScale]
  exact mul_assoc _ _ _

theorem smg_matKron_scale_right {mS nS mC nC : Nat}
    (c : R) (A : Mat mS nS R) (B : Mat mC nC R) :
    matKron A (matScale c B) = matScale c (matKron A B) := by
  funext r col
  simp only [matKron, matScale]
  exact (mul_left_comm _ _ _).symm

theorem smg_matKron_zero_left {mS nS mC nC : Nat} (B : Mat mC nC R) :
    matKron (matZero mS nS) B = matZero (mS * mC) (nS * nC) := by
  funext r col
  simp only [matKron, matZero]
  exact zero_mul _

theorem smg_matKron_zero_right {mS nS mC nC : Nat} (A : Mat mS nS R) :
    matKron A (matZero mC nC) = matZero (mS * mC) (nS * nC) := by
  funext r col
  simp only [matKron, matZero]
  exact mul_zero _

theorem smg_btf_matVec_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS R) (B : Mat mC nC R) (u : Fin nS → R) (v : Fin nC → R) :
    btf_matVec (matKron A B) (vecKron u v) = vecKron (btf_matVec A u) (btf_matVec B v) := by
  apply vec_prod_ext
  intro i t1
  simp only [btf_matVec, vecKron_encodePair]
  rw [finSum_prod_encodePair]
  simp only [matKron_encodePair, vecKron_encodePair]
  calc finSum (fun j => finSum (fun t2 => (A i j * B t1 t2) * (u j * v t2)))
      = finSum (fun j => (A i j * u j) * finSum (fun t2 => B t1 t2 * v t2)) :=
          finSum_congr (fun j => by rw [← finSum_mul_left]; exact finSum_congr (fun t2 => by poly_ring_r))
    _ = finSum (fun j => A i j * u j) * finSum (fun t2 => B t1 t2 * v t2) := finSum_mul_right _ _

theorem smg_btf_vecInner_vecKron {dS dC : Nat}
    (u1 u2 : Fin dS → R) (v1 v2 : Fin dC → R) :
    btf_vecInner (vecKron u1 v1) (vecKron u2 v2) = btf_vecInner u1 u2 * btf_vecInner v1 v2 :=
  ketDot_vecKron u1 u2 v1 v2

theorem smg_btf_quadForm_matKron {dS dC : Nat}
    (A : Mat dS dS R) (B : Mat dC dC R) (u : Fin dS → R) (v : Fin dC → R) :
    btf_quadForm (matKron A B) (vecKron u v) = btf_quadForm A u * btf_quadForm B v := by
  unfold btf_quadForm
  rw [smg_btf_matVec_matKron, smg_btf_vecInner_vecKron]

/-! #### Signed-Permutation Matrices (O(n) Kernel Multiplication) -/

/-- A signed permutation on `Fin n`, representing the monomial matrix
    `M_{i, j} = (if j = perm i then (-1)^{neg i} else 0)`. -/
structure SmgSignedPerm (n : Nat) where
  perm : Fin n → Fin n
  neg  : Fin n → Bool

/-- Matrix realization of a signed permutation over any `CommRingOps R`. -/
def SmgSignedPerm.toMat {n : Nat} (P : SmgSignedPerm n) : Mat n n R :=
  fun i j => if j = P.perm i then smg_sign (P.neg i) else 0

/-- Composition of signed permutations matching matrix multiplication. -/
def SmgSignedPerm.mul {n : Nat} (A B : SmgSignedPerm n) : SmgSignedPerm n where
  perm := fun i => B.perm (A.perm i)
  neg  := fun i => xor (A.neg i) (B.neg (A.perm i))

/-- Negation of a signed permutation. -/
def SmgSignedPerm.negate {n : Nat} (A : SmgSignedPerm n) : SmgSignedPerm n where
  perm := A.perm
  neg  := fun i => !(A.neg i)

/-- Identity signed permutation. -/
def SmgSignedPerm.id (n : Nat) : SmgSignedPerm n where
  perm := fun i => i
  neg  := fun _ => false

theorem SmgSignedPerm.toMat_id (n : Nat) :
    (SmgSignedPerm.id n).toMat (R := R) = matId n := by
  funext i j
  simp only [SmgSignedPerm.toMat, SmgSignedPerm.id, matId, smg_sign_false]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h']

theorem SmgSignedPerm.toMat_negate {n : Nat} (A : SmgSignedPerm n) :
    A.negate.toMat (R := R) = matNeg (A.toMat (R := R)) := by
  funext i j
  simp only [SmgSignedPerm.toMat, SmgSignedPerm.negate, matNeg]
  by_cases h : j = A.perm i
  · simp [h, smg_sign_not]
  · simp [h, neg_zero]

theorem SmgSignedPerm.toMat_mul {n : Nat} (A B : SmgSignedPerm n) :
    matMul (A.toMat (R := R)) (B.toMat (R := R)) = (A.mul B).toMat (R := R) := by
  funext i j
  simp only [matMul, SmgSignedPerm.toMat, SmgSignedPerm.mul]
  rw [finSum_eq_single (A.perm i) (fun l hne => by simp [hne, zero_mul])]
  simp only [↓reduceIte]
  by_cases h : j = B.perm (A.perm i)
  · simp [h, smg_sign_xor]
  · simp [h, mul_zero]

theorem SmgSignedPerm.toMat_eq_of_pointwise {n : Nat} {A B : SmgSignedPerm n}
    (h : ∀ i : Fin n, A.perm i = B.perm i ∧ A.neg i = B.neg i) :
    A.toMat (R := R) = B.toMat (R := R) := by
  funext i j
  simp only [SmgSignedPerm.toMat, (h i).1, (h i).2]

theorem SmgSignedPerm.toMat_add_zero_of_opposite {n : Nat} {A B : SmgSignedPerm n}
    (h : ∀ i : Fin n, A.perm i = B.perm i ∧ A.neg i = !(B.neg i)) :
    matAdd (A.toMat (R := R)) (B.toMat (R := R)) = matZero n n := by
  funext i j
  simp only [matAdd, matZero, SmgSignedPerm.toMat, (h i).1, (h i).2]
  by_cases hj : j = B.perm i
  · simp only [hj, ↓reduceIte, smg_sign_not, neg_add]
  · simp only [hj, ↓reduceIte, add_zero]

theorem SmgSignedPerm.transpose_eq_self_of_invol {n : Nat} {A : SmgSignedPerm n}
    (hInv : ∀ i : Fin n, A.perm (A.perm i) = i ∧ A.neg (A.perm i) = A.neg i) :
    transpose (A.toMat (R := R)) = A.toMat (R := R) := by
  funext i j
  simp only [transpose, SmgSignedPerm.toMat]
  split <;> split
  · rename_i h1 _
    rw [h1, (hInv j).2]
  · rename_i h1 h2
    exact absurd (by rw [h1, (hInv j).1]) h2
  · rename_i h1 h2
    exact absurd (by rw [h2, (hInv i).1]) h1
  · rfl

theorem SmgSignedPerm.transpose_eq_neg_of_invol {n : Nat} {A : SmgSignedPerm n}
    (hInv : ∀ i : Fin n, A.perm (A.perm i) = i ∧ A.neg (A.perm i) = !(A.neg i)) :
    transpose (A.toMat (R := R)) = matNeg (A.toMat (R := R)) := by
  funext i j
  simp only [transpose, matNeg, SmgSignedPerm.toMat]
  split <;> split
  · rename_i h1 _
    have hs : A.neg j = !(A.neg i) := by
      have h3 := (hInv j).2
      rw [← h1] at h3
      cases hni : A.neg i <;> cases hnj : A.neg j <;> simp_all
    rw [hs, smg_sign_not]
  · rename_i h1 h2
    exact absurd (by rw [h1, (hInv j).1]) h2
  · rename_i h1 h2
    exact absurd (by rw [h2, (hInv i).1]) h1
  · exact neg_zero.symm

theorem SmgSignedPerm.matVec_eq {n : Nat} (A : SmgSignedPerm n) (v : Fin n → R) :
    btf_matVec (A.toMat (R := R)) v = fun i => smg_sign (A.neg i) * v (A.perm i) := by
  funext i
  simp only [btf_matVec, SmgSignedPerm.toMat]
  rw [finSum_eq_single (A.perm i) (fun j hne => by simp [hne, zero_mul])]
  simp

end SmgHelpers

section SmgOrderedHelpers

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem smg_eq_zero_of_natCast_mul_eq_zero {k : Nat} (hk : 0 < k) {x : R}
    (h : natCast k * x = 0) : x = 0 := by
  rcases mul_eq_zero h with h0 | hx
  · exact absurd h0 (ne_of_lt (natCast_pos_bp hk)).symm
  · exact hx

theorem smg_quadForm_skew_zero {n : Nat} (B : Mat n n R) (hSkew : transpose B = matNeg B)
    (v : Fin n → R) : btf_quadForm B v = 0 :=
  smg_eq_zero_of_natCast_mul_eq_zero (by decide) (smg_quadForm_skew_two_mul_zero B hSkew v)

theorem smg_finSum_nonneg_eq_zero {n : Nat} {f : Fin n → R}
    (hnn : ∀ i, le 0 (f i)) (h0 : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
      simp only [finSum] at h0
      have h1 : le 0 (finSum (fun i : Fin n => f i.castSucc)) :=
        finSum_nonneg (fun i => hnn i.castSucc)
      have h2 : le 0 (f (Fin.last n)) := hnn (Fin.last n)
      have hsum_zero : finSum (fun i : Fin n => f i.castSucc) = 0 ∧ f (Fin.last n) = 0 := by
        rcases h1 with h1p | h1z
        · have hp : (0 : R) < finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
            rw [add_comm]
            exact add_pos_of_nonneg_of_pos h2 h1p
          rw [h0] at hp
          exact absurd hp (lt_irrefl 0)
        · rw [← h1z, zero_add] at h0
          exact ⟨h1z.symm, h0⟩
      intro i
      refine Fin.lastCases hsum_zero.2 (fun j => ih (fun k => hnn k.castSucc) hsum_zero.1 j) i

theorem smg_vecNormSq_eq_zero_iff {n : Nat} (u : Fin n → R) :
    btf_vecNormSq u = 0 ↔ ∀ i : Fin n, u i = 0 := by
  constructor
  · intro h0 i
    have hsq : u i * u i = 0 :=
      smg_finSum_nonneg_eq_zero (fun k => mul_self_nonneg (u k)) h0 i
    exact (mul_eq_zero hsq).elim id id
  · intro h
    exact finSum_eq_zero (fun i => by rw [h i, mul_zero])

theorem smg_quadForm_nonneg_of_symm_scaled_idemp {n : Nat} {c : Nat} (hc : 0 < c)
    (A : Mat n n R) (hSym : transpose A = A) (hSq : matMul A A = matScale (natCast c) A)
    (v : Fin n → R) : le 0 (btf_quadForm A v) := by
  have hScaled : natCast c * btf_quadForm A v = btf_vecNormSq (btf_matVec A v) := by
    calc natCast c * btf_quadForm A v
        = btf_quadForm (matScale (natCast c) A) v := (btf_quadForm_scale _ A v).symm
      _ = btf_quadForm (matMul A A) v := by rw [hSq]
      _ = btf_quadForm (matMul (transpose A) A) v := by rw [hSym]
      _ = btf_vecNormSq (btf_matVec A v) := btf_quadForm_transpose_mul A v
  apply le_of_mul_le_mul_pos_left_bp (natCast_pos_bp hc)
  rw [mul_zero, hScaled]
  exact btf_vecNormSq_nonneg _

theorem smg_le_antisymm {a b : R} (h1 : le a b) (h2 : le b a) : a = b := by
  rcases h1 with hlt | heq
  · rcases h2 with hgt | heq'
    · exact absurd (lt_trans hlt hgt) (lt_irrefl a)
    · exact heq'.symm
  · exact heq

end SmgOrderedHelpers

/-! ### Part 1: Exact Bott-Periodicity `Cl_{8,0}(Z) ≅ M_{16}(R)` Real Symmetric 8-Majorana Algebra -/

section SmgClifford8

open CommRingOps ComplexPair

/-- `2 x 2` integer identity matrix `I_2`. -/
def smg_I2 : Mat 2 2 Int := matId 2

/-- `2 x 2` integer Pauli `X_2 = [[0, 1], [1, 0]]` (real symmetric). -/
def smg_X2 : Mat 2 2 Int :=
  fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

/-- `2 x 2` integer Pauli `Z_2 = [[1, 0], [0, -1]]` (real symmetric). -/
def smg_Z2 : Mat 2 2 Int :=
  fun i j => match i.val, j.val with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- `2 x 2` integer real skew-symmetric matrix `E_2 = [[0, 1], [-1, 0]]` (`E_2^2 = -I_2`). -/
def smg_E2 : Mat 2 2 Int :=
  fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

/-- 3-fold Kronecker product `(A ⊗ B) ⊗ C` as an `8 x 8` integer matrix. -/
def smg_kron3 (A B C : Mat 2 2 Int) : Mat 8 8 Int :=
  matKron (matKron A B) C

/-- Seven pairwise anticommuting `8 x 8` real skew-symmetric integer matrices (`Cl_{0,7}(Z)`),
    generating the real Bott representation of `Cl_{8,0}(Z) ≅ M_{16}(R)`. -/
def smg_alpha (k : Fin 7) : Mat 8 8 Int :=
  match k.val with
  | 0 => smg_kron3 smg_I2 smg_I2 smg_E2
  | 1 => smg_kron3 smg_I2 smg_E2 smg_X2
  | 2 => smg_kron3 smg_X2 smg_E2 smg_Z2
  | 3 => smg_kron3 smg_Z2 smg_E2 smg_Z2
  | 4 => smg_kron3 smg_E2 smg_I2 smg_Z2
  | 5 => smg_kron3 smg_E2 smg_X2 smg_X2
  | _ => smg_kron3 smg_E2 smg_Z2 smg_X2

/-- Eight real symmetric `16 x 16` Majorana matrices `gamma_0 = X_2 ⊗ I_8` and
    `gamma_k = E_2 ⊗ alpha_k` (`k = 1..7`) generating `Cl_{8,0}(Z)`. -/
def smg_gamma (a : Fin 8) : Mat 16 16 Int :=
  match a.val with
  | 0 => matKron smg_X2 (matId 8)
  | 1 => matKron smg_E2 (smg_alpha ⟨0, by decide⟩)
  | 2 => matKron smg_E2 (smg_alpha ⟨1, by decide⟩)
  | 3 => matKron smg_E2 (smg_alpha ⟨2, by decide⟩)
  | 4 => matKron smg_E2 (smg_alpha ⟨3, by decide⟩)
  | 5 => matKron smg_E2 (smg_alpha ⟨4, by decide⟩)
  | 6 => matKron smg_E2 (smg_alpha ⟨5, by decide⟩)
  | _ => matKron smg_E2 (smg_alpha ⟨6, by decide⟩)

private def smg_alphaXor (k : Fin 7) : Nat :=
  match k.val with
  | 0 => 1 | 1 => 3 | 2 => 6 | 3 => 2 | 4 => 4 | 5 => 7 | _ => 5

private def smg_alphaSignMask (k : Fin 7) : Nat :=
  match k.val with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 7 | 4 => 5 | 5 => 4 | _ => 6

private theorem smg_alphaXor_lt (k : Fin 7) (i : Fin 8) : Nat.xor i.val (smg_alphaXor k) < 8 := by
  revert k i; decide

/-- Exact signed-permutation descriptor for `smg_alpha k` (`k : Fin 7`). -/
private def smg_alphaPerm (k : Fin 7) : SmgSignedPerm 8 where
  perm := fun i => ⟨Nat.xor i.val (smg_alphaXor k), smg_alphaXor_lt k i⟩
  neg := fun i =>
    let m := i.val &&& smg_alphaSignMask k
    xor (xor ((m &&& 1) != 0) ((m &&& 2) != 0)) ((m &&& 4) != 0)

/-- Exact signed-permutation descriptor for `smg_gamma a` (`a : Fin 8`). -/
private def smg_gammaPerm (a : Fin 8) : SmgSignedPerm 16 :=
  match a.val with
  | 0 =>
      { perm := fun i => ⟨if i.val < 8 then i.val + 8 else i.val - 8, by
          have hi := i.isLt; split <;> omega⟩
        neg := fun _ => false }
  | k + 1 =>
      if hk : k < 7 then
        let ap := smg_alphaPerm ⟨k, hk⟩
        { perm := fun i =>
            if hi : i.val < 8 then
              ⟨(ap.perm ⟨i.val, hi⟩).val + 8, by have := (ap.perm ⟨i.val, hi⟩).isLt; omega⟩
            else
              ⟨(ap.perm ⟨i.val - 8, by omega⟩).val, by have := (ap.perm ⟨i.val - 8, by omega⟩).isLt; omega⟩
          neg := fun i =>
            if hi : i.val < 8 then ap.neg ⟨i.val, hi⟩
            else !(ap.neg ⟨i.val - 8, by omega⟩) }
      else SmgSignedPerm.id 16

private theorem smg_alpha_eq_signedPerm (k : Fin 7) :
    smg_alpha k = (smg_alphaPerm k).toMat := by
  funext i j
  have h : ∀ (k : Fin 7) (i j : Fin 8), smg_alpha k i j = (smg_alphaPerm k).toMat (R := Int) i j := by
    decide
  exact h k i j

private theorem smg_gamma_eq_signedPerm (a : Fin 8) :
    smg_gamma a = (smg_gammaPerm a).toMat := by
  funext i j
  have h : ∀ (a : Fin 8) (i j : Fin 16), smg_gamma a i j = (smg_gammaPerm a).toMat (R := Int) i j := by
    decide
  exact h a i j

/-- All 7 `smg_alpha` matrices are real skew-symmetric, square to `-I_8`, and pairwise anticommute. -/
theorem smg_alpha_clifford_relations :
    (∀ k : Fin 7, transpose (smg_alpha k) = matNeg (smg_alpha k)) ∧
    (∀ k : Fin 7, matMul (smg_alpha k) (smg_alpha k) = matNeg (matId 8)) ∧
    (∀ j k : Fin 7, j ≠ k →
      matAdd (matMul (smg_alpha j) (smg_alpha k)) (matMul (smg_alpha k) (smg_alpha j)) =
        matZero 8 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [smg_alpha_eq_signedPerm k]
    apply SmgSignedPerm.transpose_eq_neg_of_invol
    have h : ∀ (k : Fin 7) (i : Fin 8),
        (smg_alphaPerm k).perm ((smg_alphaPerm k).perm i) = i ∧
        (smg_alphaPerm k).neg ((smg_alphaPerm k).perm i) = !((smg_alphaPerm k).neg i) := by
      decide
    exact h k
  · intro k
    rw [smg_alpha_eq_signedPerm k, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_id 8,
        ← SmgSignedPerm.toMat_negate]
    apply SmgSignedPerm.toMat_eq_of_pointwise
    have h : ∀ (k : Fin 7) (i : Fin 8),
        ((smg_alphaPerm k).mul (smg_alphaPerm k)).perm i = (SmgSignedPerm.id 8).negate.perm i ∧
        ((smg_alphaPerm k).mul (smg_alphaPerm k)).neg i = (SmgSignedPerm.id 8).negate.neg i := by
      decide
    exact h k
  · intro j k hne
    rw [smg_alpha_eq_signedPerm j, smg_alpha_eq_signedPerm k,
        SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
    apply SmgSignedPerm.toMat_add_zero_of_opposite
    have h : ∀ (j k : Fin 7), j ≠ k → ∀ (i : Fin 8),
        ((smg_alphaPerm j).mul (smg_alphaPerm k)).perm i =
          ((smg_alphaPerm k).mul (smg_alphaPerm j)).perm i ∧
        ((smg_alphaPerm j).mul (smg_alphaPerm k)).neg i =
          !(((smg_alphaPerm k).mul (smg_alphaPerm j)).neg i) := by
      decide
    exact h j k hne

/-- **Exact Real BDI Clifford Relations (`smg_gamma_clifford_relations`)**:
    All 8 integer `16 x 16` Majorana matrices `smg_gamma` are real symmetric (`T`-even under `T = K`),
    involutive (`gamma_a^2 = I_16`), and pairwise anticommuting (`gamma_a gamma_b + gamma_b gamma_a = 0`). -/
theorem smg_gamma_clifford_relations :
    (∀ a : Fin 8, transpose (smg_gamma a) = smg_gamma a) ∧
    (∀ a : Fin 8, matMul (smg_gamma a) (smg_gamma a) = matId 16) ∧
    (∀ a b : Fin 8, a ≠ b →
      matAdd (matMul (smg_gamma a) (smg_gamma b)) (matMul (smg_gamma b) (smg_gamma a)) =
        matZero 16 16) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [smg_gamma_eq_signedPerm a]
    apply SmgSignedPerm.transpose_eq_self_of_invol
    have h : ∀ (a : Fin 8) (i : Fin 16),
        (smg_gammaPerm a).perm ((smg_gammaPerm a).perm i) = i ∧
        (smg_gammaPerm a).neg ((smg_gammaPerm a).perm i) = (smg_gammaPerm a).neg i := by
      decide
    exact h a
  · intro a
    rw [smg_gamma_eq_signedPerm a, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_id 16]
    apply SmgSignedPerm.toMat_eq_of_pointwise
    have h : ∀ (a : Fin 8) (i : Fin 16),
        ((smg_gammaPerm a).mul (smg_gammaPerm a)).perm i = (SmgSignedPerm.id 16).perm i ∧
        ((smg_gammaPerm a).mul (smg_gammaPerm a)).neg i = (SmgSignedPerm.id 16).neg i := by
      decide
    exact h a
  · intro a b hne
    rw [smg_gamma_eq_signedPerm a, smg_gamma_eq_signedPerm b,
        SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
    apply SmgSignedPerm.toMat_add_zero_of_opposite
    have h : ∀ (a b : Fin 8), a ≠ b → ∀ (i : Fin 16),
        ((smg_gammaPerm a).mul (smg_gammaPerm b)).perm i =
          ((smg_gammaPerm b).mul (smg_gammaPerm a)).perm i ∧
        ((smg_gammaPerm a).mul (smg_gammaPerm b)).neg i =
          !(((smg_gammaPerm b).mul (smg_gammaPerm a)).neg i) := by
      decide
    exact h a b hne

/-- Polymorphic lift of `smg_gamma_clifford_relations` to any `CommRingOps R`. -/
theorem smg_gamma_clifford_relations_ring {R : Type} [CommRingOps R] :
    let g : Fin 8 → Mat 16 16 R := fun a => smg_castMat (smg_gamma a)
    (∀ a : Fin 8, transpose (g a) = g a) ∧
    (∀ a : Fin 8, matMul (g a) (g a) = matId 16) ∧
    (∀ a b : Fin 8, a ≠ b →
      matAdd (matMul (g a) (g b)) (matMul (g b) (g a)) = matZero 16 16) := by
  intro g
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [← smg_castMat_transpose, smg_gamma_clifford_relations.1 a]
  · intro a
    rw [← smg_castMat_mul, smg_gamma_clifford_relations.2.1 a, smg_castMat_id]
  · intro a b hne
    rw [← smg_castMat_mul, ← smg_castMat_mul, ← smg_castMat_add,
        smg_gamma_clifford_relations.2.2 a b hne, smg_castMat_zero]

/-- Product of `k` Majorana matrices via exact matrix multiplication. -/
def smg_gammaProd (idxs : List (Fin 8)) : Mat 16 16 Int :=
  idxs.foldl (fun acc a => matMul acc (smg_gamma a)) (matId 16)

private def smg_gammaPermProd (idxs : List (Fin 8)) : SmgSignedPerm 16 :=
  idxs.foldl (fun acc a => acc.mul (smg_gammaPerm a)) (SmgSignedPerm.id 16)

private theorem smg_gammaProd_eq_signedPerm (idxs : List (Fin 8)) :
    smg_gammaProd idxs = (smg_gammaPermProd idxs).toMat := by
  unfold smg_gammaProd smg_gammaPermProd
  have hgen : ∀ (xs : List (Fin 8)) (P : SmgSignedPerm 16),
      xs.foldl (fun acc a => matMul acc (smg_gamma a)) (P.toMat (R := Int)) =
        (xs.foldl (fun acc a => acc.mul (smg_gammaPerm a)) P).toMat := by
    intro xs
    induction xs with
    | nil => intro P; rfl
    | cons a xs ih =>
        intro P
        simp only [List.foldl]
        rw [smg_gamma_eq_signedPerm a, SmgSignedPerm.toMat_mul]
        exact ih (P.mul (smg_gammaPerm a))
  rw [← SmgSignedPerm.toMat_id 16]
  exact hgen idxs (SmgSignedPerm.id 16)

/-- Fermion parity operator `P_8 = gamma_0 gamma_1 gamma_2 gamma_3 gamma_4 gamma_5 gamma_6 gamma_7`. -/
def smg_fermionParity : Mat 16 16 Int :=
  smg_gammaProd [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
                 ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

private def smg_parityPerm : SmgSignedPerm 16 :=
  { perm := fun i => i
    neg := fun i => !(i.val < 8) }

private theorem smg_fermionParity_eq_signedPerm :
    smg_fermionParity = smg_parityPerm.toMat := by
  unfold smg_fermionParity
  rw [smg_gammaProd_eq_signedPerm]
  apply SmgSignedPerm.toMat_eq_of_pointwise
  decide

private theorem smg_Z_kron_I8_eq_signedPerm :
    matKron smg_Z2 (matId 8) = smg_parityPerm.toMat := by
  funext i j
  have h : ∀ i j : Fin 16, matKron smg_Z2 (matId 8) i j = smg_parityPerm.toMat (R := Int) i j := by
    decide
  exact h i j

/-- **Fermion Parity Decomposition (`smg_fermionParity_eq_Z_kron_I8`)**:
    `P_8 = gamma_0 ... gamma_7` equals `Z_2 ⊗ I_8`, is real symmetric, squares to `I_16`,
    and anticommutes with every Majorana generator `gamma_a`. -/
theorem smg_fermionParity_eq_Z_kron_I8 :
    smg_fermionParity = matKron smg_Z2 (matId 8) ∧
    transpose smg_fermionParity = smg_fermionParity ∧
    matMul smg_fermionParity smg_fermionParity = matId 16 ∧
    (∀ a : Fin 8,
      matAdd (matMul smg_fermionParity (smg_gamma a)) (matMul (smg_gamma a) smg_fermionParity) =
        matZero 16 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smg_fermionParity_eq_signedPerm, smg_Z_kron_I8_eq_signedPerm]
  · rw [smg_fermionParity_eq_signedPerm]
    apply SmgSignedPerm.transpose_eq_self_of_invol
    decide
  · rw [smg_fermionParity_eq_signedPerm, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_id 16]
    apply SmgSignedPerm.toMat_eq_of_pointwise
    decide
  · intro a
    rw [smg_fermionParity_eq_signedPerm, smg_gamma_eq_signedPerm a,
        SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
    apply SmgSignedPerm.toMat_add_zero_of_opposite
    have h : ∀ (a : Fin 8) (i : Fin 16),
        (smg_parityPerm.mul (smg_gammaPerm a)).perm i =
          ((smg_gammaPerm a).mul smg_parityPerm).perm i ∧
        (smg_parityPerm.mul (smg_gammaPerm a)).neg i =
          !(((smg_gammaPerm a).mul smg_parityPerm).neg i) := by
      decide
    exact h a

/-- Real bilinear product `B_{ab} = gamma_a * gamma_b`. -/
def smg_bilinear (a b : Fin 8) : Mat 16 16 Int :=
  matMul (smg_gamma a) (smg_gamma b)

/-- Ordered list of all 28 unordered pairs `(a, b)` with `0 <= a < b < 8`. -/
def smg_pairs28 : Fin 28 → Fin 8 × Fin 8 := fun idx =>
  match idx.val with
  | 0  => (⟨0, by decide⟩, ⟨1, by decide⟩) | 1  => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2  => (⟨0, by decide⟩, ⟨3, by decide⟩) | 3  => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 4  => (⟨0, by decide⟩, ⟨5, by decide⟩) | 5  => (⟨0, by decide⟩, ⟨6, by decide⟩)
  | 6  => (⟨0, by decide⟩, ⟨7, by decide⟩) | 7  => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 8  => (⟨1, by decide⟩, ⟨3, by decide⟩) | 9  => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨5, by decide⟩) | 11 => (⟨1, by decide⟩, ⟨6, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨7, by decide⟩) | 13 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 14 => (⟨2, by decide⟩, ⟨4, by decide⟩) | 15 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | 16 => (⟨2, by decide⟩, ⟨6, by decide⟩) | 17 => (⟨2, by decide⟩, ⟨7, by decide⟩)
  | 18 => (⟨3, by decide⟩, ⟨4, by decide⟩) | 19 => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | 20 => (⟨3, by decide⟩, ⟨6, by decide⟩) | 21 => (⟨3, by decide⟩, ⟨7, by decide⟩)
  | 22 => (⟨4, by decide⟩, ⟨5, by decide⟩) | 23 => (⟨4, by decide⟩, ⟨6, by decide⟩)
  | 24 => (⟨4, by decide⟩, ⟨7, by decide⟩) | 25 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 26 => (⟨5, by decide⟩, ⟨7, by decide⟩) | _  => (⟨6, by decide⟩, ⟨7, by decide⟩)

private theorem smg_bilinear_frob_ortho (p q : Fin 28) :
    matTrace (matMul (transpose (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2))
                     (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2)) =
      if p = q then 16 else 0 := by
  have hB : ∀ a b : Fin 8, smg_bilinear a b = ((smg_gammaPerm a).mul (smg_gammaPerm b)).toMat := by
    intro a b
    unfold smg_bilinear
    rw [smg_gamma_eq_signedPerm a, smg_gamma_eq_signedPerm b, SmgSignedPerm.toMat_mul]
  have hSkew : ∀ r : Fin 28,
      transpose (smg_bilinear (smg_pairs28 r).1 (smg_pairs28 r).2) =
        matNeg (smg_bilinear (smg_pairs28 r).1 (smg_pairs28 r).2) := by
    intro r
    have hne : (smg_pairs28 r).1 ≠ (smg_pairs28 r).2 := by
      have h : ∀ x : Fin 28, (smg_pairs28 x).1 ≠ (smg_pairs28 x).2 := by decide
      exact h r
    unfold smg_bilinear
    rw [transpose_matMul, smg_gamma_clifford_relations.1, smg_gamma_clifford_relations.1]
    have hanti := smg_gamma_clifford_relations.2.2 _ _ hne
    funext i j
    have hij := congrFun (congrFun hanti i) j
    simp only [matAdd, matZero] at hij
    simp only [matNeg]
    omega
  rw [hSkew p, smg_matMul_neg_left, hB, hB, SmgSignedPerm.toMat_mul]
  unfold matTrace matNeg
  have hcheck : ∀ p q : Fin 28,
      finSum (fun i : Fin 16 =>
        -((((smg_gammaPerm (smg_pairs28 p).1).mul (smg_gammaPerm (smg_pairs28 p).2)).mul
           ((smg_gammaPerm (smg_pairs28 q).1).mul (smg_gammaPerm (smg_pairs28 q).2))).toMat (R := Int) i i)) =
        if p = q then 16 else 0 := by
    decide
  exact hcheck p q

/-- **Symmetry Forbiddance of All 28 Quadratic Mass Bilinears (`smg_quadratic_mass_forbidden`)**:
    1. Every quadratic product `B_{ab} = gamma_a * gamma_b` (`a ≠ b`) is real skew-symmetric.
    2. Over any `LinearOrderedCommRing R`, every Hermitian quadratic mass operator
       `M_{ab} = i * B_{ab}` is Hermitian (`M_{ab}† = M_{ab}`) and `T`-odd under `T = K`
       (`conj M_{ab} = -M_{ab}`), with identically vanishing real expectation `<v, B_{ab} v> = 0`
       and complex expectation `<v | M_{ab} | v> = 0` for every real state `v : Fin 16 → R`.
    3. Every `T`-even (`conj H = H`) quadratic Hamiltonian
       `H = c_0 * I_16 + sum_{p : Fin 28} c_p * M_p` has `c_p = 0` for all `p : Fin 28`,
       forcing `H = c_0 * I_16` (identically degenerate, zero spectral gap). -/
theorem smg_quadratic_mass_forbidden {R : Type} [LinearOrderedCommRing R] :
    (∀ a b : Fin 8, a ≠ b → transpose (smg_bilinear a b) = matNeg (smg_bilinear a b)) ∧
    (∀ a b : Fin 8, a ≠ b →
      let B : Mat 16 16 R := smg_castMat (smg_bilinear a b)
      let M : Mat 16 16 (ComplexPair R) := matScale smg_iUnit (smg_ofRealMat B)
      cAdjoint M = M ∧
      smg_conjMat M = matNeg M ∧
      ∀ v : Fin 16 → R,
        btf_quadForm B v = 0 ∧
        cInner (smg_ofRealVec v) (cMatVec M (smg_ofRealVec v)) = 0) ∧
    (∀ (c0 : R) (c : Fin 28 → R),
      let H : Mat 16 16 (ComplexPair R) :=
        matAdd (matScale (ofReal c0) (matId 16))
          (matFinSum (fun p : Fin 28 =>
            matScale (ofReal (c p) * smg_iUnit)
              (smg_ofRealMat (smg_castMat (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2)))))
      smg_conjMat H = H →
      (∀ p : Fin 28, c p = 0) ∧ H = matScale (ofReal c0) (matId 16)) := by
  have hSkewInt : ∀ a b : Fin 8, a ≠ b → transpose (smg_bilinear a b) = matNeg (smg_bilinear a b) := by
    intro a b hne
    unfold smg_bilinear
    rw [transpose_matMul, smg_gamma_clifford_relations.1, smg_gamma_clifford_relations.1]
    have hanti := smg_gamma_clifford_relations.2.2 a b hne
    funext i j
    have hij := congrFun (congrFun hanti i) j
    simp only [matAdd, matZero] at hij
    simp only [matNeg]
    omega
  refine ⟨hSkewInt, ?_, ?_⟩
  · intro a b hne B M
    have hSkewR : transpose B = matNeg B := by
      show transpose (smg_castMat (smg_bilinear a b)) = matNeg (smg_castMat (smg_bilinear a b))
      rw [← smg_castMat_transpose, hSkewInt a b hne, smg_castMat_neg]
    refine ⟨smg_cAdjoint_i_realSkew B hSkewR, smg_conjMat_i_real B, fun v => ?_⟩
    have hq0 : btf_quadForm B v = 0 := smg_quadForm_skew_zero B hSkewR v
    refine ⟨hq0, ?_⟩
    change cInner (smg_ofRealVec v)
      (cMatVec (matScale smg_iUnit (smg_ofRealMat B)) (smg_ofRealVec v)) = 0
    rw [smg_cMatVec_scale, cInner_scale_right, smg_cMatVec_ofReal, smg_cInner_ofReal]
    change smg_iUnit * ofReal (btf_quadForm B v) = 0
    rw [hq0, ofReal_zero, mul_zero]
  · intro c0 c H hTeven
    have him0 : ∀ i j : Fin 16,
        finSum (fun p : Fin 28 =>
          c p * (smg_castMat (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2) : Mat 16 16 R) i j) = 0 := by
      intro i j
      have hij := congrArg ComplexPair.im (congrFun (congrFun hTeven i) j)
      have hH_im : (H i j).im =
          finSum (fun p : Fin 28 =>
            c p * (smg_castMat (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2) : Mat 16 16 R) i j) := by
        have hfinIm : ∀ {n : Nat} (f : Fin n → ComplexPair R),
            (finSum f).im = finSum (fun k => (f k).im) := by
          intro n f
          induction n with
          | zero => rfl
          | succ n ih => simp only [finSum, add_im, ih]
        simp only [H, matAdd, matScale, matId, matFinSum, add_im, hfinIm]
        have hIdIm : (ofReal c0 * (if i = j then (1 : ComplexPair R) else 0)).im = 0 := by
          by_cases h : i = j <;> simp [h, ofReal, mul_im] <;> poly_ring_r
        rw [hIdIm, zero_add]
        refine finSum_congr (fun p => ?_)
        simp only [smg_iUnit, smg_ofRealMat, ofReal, mul_re, mul_im]
        poly_ring_r
      simp only [smg_conjMat, conj_im] at hij
      rw [hH_im] at hij
      apply smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide)
      rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
      conv => lhs; lhs; rw [← hij]
      exact neg_add _
    have hc0 : ∀ p : Fin 28, c p = 0 := by
      intro p
      let Ap : Mat 16 16 R := transpose (smg_castMat (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2))
      have hTr0 : finSum (fun i : Fin 16 => finSum (fun j : Fin 16 =>
          Ap i j * finSum (fun q : Fin 28 =>
            c q * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i))) = 0 := by
        exact finSum_eq_zero (fun i => finSum_eq_zero (fun j => by rw [him0 j i, mul_zero]))
      have hTrEq : finSum (fun i : Fin 16 => finSum (fun j : Fin 16 =>
          Ap i j * finSum (fun q : Fin 28 =>
            c q * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i))) =
          natCast 16 * c p := by
        calc finSum (fun i : Fin 16 => finSum (fun j : Fin 16 =>
              Ap i j * finSum (fun q : Fin 28 =>
                c q * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i)))
            = finSum (fun i : Fin 16 => finSum (fun j : Fin 16 => finSum (fun q : Fin 28 =>
                c q * (Ap i j * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i)))) :=
              finSum_congr (fun i => finSum_congr (fun j => by
                rw [← finSum_mul_left]
                exact finSum_congr (fun q => by poly_ring_r)))
          _ = finSum (fun i : Fin 16 => finSum (fun q : Fin 28 => finSum (fun j : Fin 16 =>
                c q * (Ap i j * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i)))) :=
              finSum_congr (fun i => finSum_comm _)
          _ = finSum (fun q : Fin 28 => finSum (fun i : Fin 16 => finSum (fun j : Fin 16 =>
                c q * (Ap i j * (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2) : Mat 16 16 R) j i)))) :=
              finSum_comm _
          _ = finSum (fun q : Fin 28 => c q *
                matTrace (matMul Ap (smg_castMat (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2)))) :=
              finSum_congr (fun q => by
                unfold matTrace matMul
                rw [← finSum_mul_left]
                exact finSum_congr (fun i => finSum_mul_left _ _))
          _ = finSum (fun q : Fin 28 => c q * (if p = q then (natCast 16 : R) else 0)) :=
              finSum_congr (fun q => by
                congr 1
                have hInt := smg_bilinear_frob_ortho p q
                have hCast : (intCast (matTrace (matMul
                    (transpose (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2))
                    (smg_bilinear (smg_pairs28 q).1 (smg_pairs28 q).2))) : R) =
                    if p = q then natCast 16 else 0 := by
                  rw [hInt]
                  by_cases hpq : p = q
                  · simp only [hpq, ↓reduceIte]; rfl
                  · simp only [hpq, ↓reduceIte]; exact intCast_zero
                rw [← hCast]
                unfold matTrace
                rw [smg_intCast_finSum]
                refine finSum_congr (fun i => ?_)
                show matMul Ap (smg_castMat _) i i = _
                simp only [Ap, ← smg_castMat_transpose, ← smg_castMat_mul, smg_castMat])
          _ = c p * natCast 16 := by
              rw [finSum_eq_single p (fun q hne => by simp [Ne.symm hne, mul_zero])]
              simp
          _ = natCast 16 * c p := mul_comm _ _
      rw [hTrEq] at hTr0
      exact smg_eq_zero_of_natCast_mul_eq_zero (by decide) hTr0
    refine ⟨hc0, ?_⟩
    funext i j
    simp only [H, matAdd, matFinSum]
    have hz : finSum (fun p : Fin 28 =>
        matScale (ofReal (c p) * smg_iUnit)
          (smg_ofRealMat (smg_castMat (smg_bilinear (smg_pairs28 p).1 (smg_pairs28 p).2))) i j) = 0 :=
      finSum_eq_zero (fun p => by simp only [matScale, hc0 p, ofReal_zero, zero_mul])
    rw [hz, add_zero]

end SmgClifford8

/-! ### Part 2: Exact `N_f ∈ {2, 4, 6}` Majorana Obstruction Theorems -/

section SmgObstructions

open CommRingOps ComplexPair LinearOrderedCommRing

/-! #### Part 2A: `N_f = 2` (`2 x 2` Real BDI Majoranas) -/

/-- Two real symmetric `2 x 2` Majoranas `gamma_0 = X_2`, `gamma_1 = Z_2`. -/
def smg_nf2_gamma (a : Fin 2) : Mat 2 2 Int :=
  match a.val with | 0 => smg_X2 | _ => smg_Z2

/-- Hermitian fermion-parity operator `P_2 = i * gamma_0 * gamma_1 = Y_2` on `N_f = 2`. -/
def smg_nf2_parity {R : Type} [CommRingOps R] : Mat 2 2 (ComplexPair R) :=
  matScale smg_iUnit (smg_ofRealMat (smg_castMat (matMul smg_X2 smg_Z2)))

/-- **`N_f = 2` Exact Triviality & Degeneracy Obstruction (`smg_nf2_clifford_and_teven_trivial`)**:
    On 2 Majorana modes (`2 x 2`), `P_2 = i gamma_0 gamma_1` is Hermitian and `T`-odd under `T = K`.
    Over any `LinearOrderedCommRing R`, every Hermitian, `T`-even, `P_2`-preserving matrix
    `H : Mat 2 2 (ComplexPair R)` equals `c_0 * I_2` (2-fold degenerate, zero spectral gap). -/
theorem smg_nf2_clifford_and_teven_trivial {R : Type} [LinearOrderedCommRing R] :
    (∀ a : Fin 2, transpose (smg_nf2_gamma a) = smg_nf2_gamma a ∧
      matMul (smg_nf2_gamma a) (smg_nf2_gamma a) = matId 2) ∧
    matAdd (matMul (smg_nf2_gamma ⟨0, by decide⟩) (smg_nf2_gamma ⟨1, by decide⟩))
           (matMul (smg_nf2_gamma ⟨1, by decide⟩) (smg_nf2_gamma ⟨0, by decide⟩)) = matZero 2 2 ∧
    cAdjoint (smg_nf2_parity (R := R)) = smg_nf2_parity ∧
    smg_conjMat (smg_nf2_parity (R := R)) = matNeg smg_nf2_parity ∧
    (∀ H : Mat 2 2 (ComplexPair R),
      cAdjoint H = H →
      smg_conjMat H = H →
      matMul H smg_nf2_parity = matMul smg_nf2_parity H →
      ∃ c0 : R, H = matScale (ofReal c0) (matId 2) ∧
        cMatVec H (smg_ofRealVec (stdKet ⟨0, by decide⟩)) =
          (fun i => ofReal c0 * smg_ofRealVec (stdKet ⟨0, by decide⟩) i) ∧
        cMatVec H (smg_ofRealVec (stdKet ⟨1, by decide⟩)) =
          (fun i => ofReal c0 * smg_ofRealVec (stdKet ⟨1, by decide⟩) i)) := by
  have hSkew2 : transpose (matMul smg_X2 smg_Z2) = matNeg (matMul smg_X2 smg_Z2) := by
    funext i j; revert i j; decide
  have hSkew2R : transpose (smg_castMat (matMul smg_X2 smg_Z2) : Mat 2 2 R) =
      matNeg (smg_castMat (matMul smg_X2 smg_Z2)) := by
    rw [← smg_castMat_transpose, hSkew2, smg_castMat_neg]
  refine ⟨?_, ?_, smg_cAdjoint_i_realSkew _ hSkew2R, smg_conjMat_i_real _, ?_⟩
  · intro a
    refine ⟨?_, ?_⟩
    · funext i j; revert a i j; decide
    · funext i j; revert a i j; decide
  · funext i j; revert i j; decide
  · intro H hHerm hTeven hP
    have hIm0 : ∀ i j : Fin 2, (H i j).im = 0 := by
      intro i j
      have hc := congrArg ComplexPair.im (congrFun (congrFun hTeven i) j)
      simp only [smg_conjMat, conj_im] at hc
      apply smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide)
      rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
      conv => lhs; lhs; rw [← hc]
      exact neg_add _
    have hSymRe : ∀ i j : Fin 2, (H j i).re = (H i j).re := by
      intro i j
      have hh := congrArg ComplexPair.re (congrFun (congrFun hHerm i) j)
      simpa only [cAdjoint, conj_re] using hh
    have hXZ : ∀ i j : Fin 2, (smg_castMat (matMul smg_X2 smg_Z2) : Mat 2 2 R) i j =
        match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
      have hi : ∀ i j : Fin 2, matMul smg_X2 smg_Z2 i j =
          match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := by decide
      simp only [smg_castMat, hi ⟨iv, hiv⟩ ⟨jv, hjv⟩]
      match iv, hiv, jv, hjv with
      | 0, _, 0, _ => exact intCast_zero
      | 0, _, 1, _ => show intCast (-1) = (-1 : R); rw [intCast_neg, intCast_one]
      | 1, _, 0, _ => exact intCast_one
      | 1, _, 1, _ => exact intCast_zero
    have h00 := congrArg ComplexPair.im (congrFun (congrFun hP ⟨0, by decide⟩) ⟨0, by decide⟩)
    have h01 := congrArg ComplexPair.im (congrFun (congrFun hP ⟨0, by decide⟩) ⟨1, by decide⟩)
    have hfin2 : ∀ f : Fin 2 → ComplexPair R, finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
      intro f; change (0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩ = _; rw [zero_add]
    simp only [matMul, hfin2, smg_nf2_parity, matScale, smg_ofRealMat, smg_iUnit, hXZ,
      add_im, mul_re, mul_im, ofReal_re, ofReal_im, hIm0] at h00 h01
    have hOff : (H ⟨0, by decide⟩ ⟨1, by decide⟩).re = 0 := by
      apply smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide)
      have hsym01 := hSymRe ⟨0, by decide⟩ ⟨1, by decide⟩
      have h00' : (H ⟨0, by decide⟩ ⟨1, by decide⟩).re = -(H ⟨1, by decide⟩ ⟨0, by decide⟩).re := by
        have hL : (H ⟨0, by decide⟩ ⟨0, by decide⟩).re * (0 * 0 + 1 * 0) + 0 * (0 * 0 - 1 * 0) +
            ((H ⟨0, by decide⟩ ⟨1, by decide⟩).re * (0 * 0 + 1 * 1) + 0 * (0 * 1 - 1 * 0)) =
            (H ⟨0, by decide⟩ ⟨1, by decide⟩).re := by poly_ring_r
        have hR : (0 * 0 - 1 * 0) * 0 + (0 * 0 + 1 * 0) * (H ⟨0, by decide⟩ ⟨0, by decide⟩).re +
            ((0 * -1 - 1 * 0) * 0 + (0 * 0 + 1 * -1) * (H ⟨1, by decide⟩ ⟨0, by decide⟩).re) =
            -(H ⟨1, by decide⟩ ⟨0, by decide⟩).re := by poly_ring_r
        rw [hL, hR] at h00
        exact h00
      rw [hsym01] at h00'
      rw [natCast_two_eq_one_add_one]
      calc (1 + 1) * (H ⟨0, by decide⟩ ⟨1, by decide⟩).re
          = (H ⟨0, by decide⟩ ⟨1, by decide⟩).re + (H ⟨0, by decide⟩ ⟨1, by decide⟩).re := by poly_ring_r
        _ = (H ⟨0, by decide⟩ ⟨1, by decide⟩).re + -(H ⟨0, by decide⟩ ⟨1, by decide⟩).re := by
            conv => lhs; rhs; rw [h00']
        _ = 0 := add_neg _
    have hDiag : (H ⟨0, by decide⟩ ⟨0, by decide⟩).re = (H ⟨1, by decide⟩ ⟨1, by decide⟩).re := by
      have hL : (H ⟨0, by decide⟩ ⟨0, by decide⟩).re * (0 * 0 + 1 * -1) + 0 * (0 * -1 - 1 * 0) +
          ((H ⟨0, by decide⟩ ⟨1, by decide⟩).re * (0 * 0 + 1 * 0) + 0 * (0 * 0 - 1 * 0)) =
          -((H ⟨0, by decide⟩ ⟨0, by decide⟩).re) := by poly_ring_r
      have hR : (0 * 0 - 1 * 0) * 0 + (0 * 0 + 1 * 0) * (H ⟨0, by decide⟩ ⟨1, by decide⟩).re +
          ((0 * -1 - 1 * 0) * 0 + (0 * 0 + 1 * -1) * (H ⟨1, by decide⟩ ⟨1, by decide⟩).re) =
          -((H ⟨1, by decide⟩ ⟨1, by decide⟩).re) := by poly_ring_r
      rw [hL, hR] at h01
      exact neg_inj h01
    let c0 : R := (H ⟨0, by decide⟩ ⟨0, by decide⟩).re
    have hHeq : H = matScale (ofReal c0) (matId 2) := by
      funext ⟨rv, hrv⟩ ⟨cv, hcv⟩
      ext
      · match rv, hrv, cv, hcv with
        | 0, _, 0, _ => simp only [c0, matScale, matId, ↓reduceIte, ofReal, mul_re, one_re, one_im]; poly_ring_r
        | 0, _, 1, _ =>
            have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
            simp only [matScale, matId, hne, ↓reduceIte, mul_zero, zero_re, hOff]
        | 1, _, 0, _ =>
            have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
            simp only [matScale, matId, hne, ↓reduceIte, mul_zero, zero_re,
              hSymRe ⟨0, by decide⟩ ⟨1, by decide⟩, hOff]
        | 1, _, 1, _ =>
            simp only [c0, matScale, matId, ↓reduceIte, ofReal, mul_re, one_re, one_im, ← hDiag]
            poly_ring_r
      · rw [hIm0 ⟨rv, hrv⟩ ⟨cv, hcv⟩]
        by_cases h : (⟨rv, hrv⟩ : Fin 2) = ⟨cv, hcv⟩ <;> simp [matScale, matId, ofReal, h] <;> poly_ring_r
    refine ⟨c0, hHeq, ?_, ?_⟩
    · conv => lhs; rw [hHeq]
      rw [smg_cMatVec_scale, smg_cMatVec_id]
    · conv => lhs; rw [hHeq]
      rw [smg_cMatVec_scale, smg_cMatVec_id]

/-! #### Part 2B: `N_f = 4` (`4 x 4` Majoranas with Kramers `T^2 = -I_4` and `Gamma_4 = -(Z_2 ⊗ Z_2)`) -/

/-- Complex Pauli `Y_2 = [[0, -i], [i, 0]]` over `ComplexPair Int`. -/
def smg_Y2C : Mat 2 2 (ComplexPair Int) :=
  fun i j => match i.val, j.val with
    | 0, 1 => ⟨0, -1⟩
    | 1, 0 => ⟨0, 1⟩
    | _, _ => 0

/-- Four Hermitian `4 x 4` Majorana operators on the 2-qubit Fock space (`Cl_4(C)`):
    `X ⊗ I`, `Y ⊗ I`, `Z ⊗ X`, `Z ⊗ Y`. -/
def smg_nf4_gamma (a : Fin 4) : Mat 4 4 (ComplexPair Int) :=
  match a.val with
  | 0 => matKron (smg_ofRealMat smg_X2) (matId 2)
  | 1 => matKron smg_Y2C (matId 2)
  | 2 => matKron (smg_ofRealMat smg_Z2) (smg_ofRealMat smg_X2)
  | _ => matKron (smg_ofRealMat smg_Z2) smg_Y2C

/-- Real skew-symmetric unitary part `U_4 = X_2 ⊗ E_2` of `N_f = 4` BDI time-reversal `T = U_4 K`,
    satisfying `U_4^2 = -I_4` (`T^2 = -1` Kramers doublet) and `U_4 conj(gamma_a) U_4^T = gamma_a`. -/
def smg_nf4_U_T : Mat 4 4 Int :=
  matKron smg_X2 smg_E2

/-- Exact 4-Majorana fermion-parity product `Gamma_4 = gamma_0 gamma_1 gamma_2 gamma_3 = -(Z_2 ⊗ Z_2)`. -/
def smg_nf4_Gamma4 : Mat 4 4 Int :=
  matNeg (matKron smg_Z2 smg_Z2)

/-- **`N_f = 4` Clifford, Kramers `T^2 = -I_4`, and Full `M_4(C)` Classification Theorem
    (`smg_nf4_clifford_kramers_and_classification`)**:
    1. `gamma_0, ..., gamma_3` form an exact Hermitian `Cl_4(C)` algebra with
       `gamma_0 gamma_1 gamma_2 gamma_3 = Gamma_4 = -(Z_2 ⊗ Z_2)`, `Gamma_4^2 = I_4`, `Tr(Gamma_4) = 0`.
    2. `T = U_4 K` satisfies `U_4^T = -U_4`, `U_4^2 = -I_4`, fixes every `gamma_a` and `Gamma_4`,
       and reverses all 6 quadratic mass bilinears `i gamma_a gamma_b` (`a ≠ b`).
    3. Over any `LinearOrderedCommRing R`, every Hermitian, `T`-even, `Gamma_4`-preserving matrix
       `H : Mat 4 4 (ComplexPair R)` is strictly diagonal `diag(a, b, b, a)` with `a, b : R`
       (satisfying `2 H = (a + b) I_4 + (b - a) Gamma_4`), and every eigenvector `psi` with real
       eigenvalue `E` has an orthogonal equal-norm Kramers partner `phi = U_4 conj(psi)` with
       the same eigenvalue `E`. -/
theorem smg_nf4_clifford_kramers_and_classification {R : Type} [LinearOrderedCommRing R] :
    (∀ a : Fin 4, cAdjoint (smg_nf4_gamma a) = smg_nf4_gamma a ∧
      matMul (smg_nf4_gamma a) (smg_nf4_gamma a) = matId 4) ∧
    (∀ a b : Fin 4, a ≠ b →
      matAdd (matMul (smg_nf4_gamma a) (smg_nf4_gamma b))
             (matMul (smg_nf4_gamma b) (smg_nf4_gamma a)) = matZero 4 4) ∧
    matMul (matMul (matMul (smg_nf4_gamma ⟨0, by decide⟩) (smg_nf4_gamma ⟨1, by decide⟩))
                   (smg_nf4_gamma ⟨2, by decide⟩))
           (smg_nf4_gamma ⟨3, by decide⟩) = smg_ofRealMat smg_nf4_Gamma4 ∧
    matMul smg_nf4_Gamma4 smg_nf4_Gamma4 = matId 4 ∧
    matTrace smg_nf4_Gamma4 = 0 ∧
    transpose smg_nf4_U_T = matNeg smg_nf4_U_T ∧
    matMul smg_nf4_U_T smg_nf4_U_T = matNeg (matId 4) ∧
    (∀ a : Fin 4,
      matMul (smg_ofRealMat smg_nf4_U_T)
        (matMul (smg_conjMat (smg_nf4_gamma a)) (smg_ofRealMat (transpose smg_nf4_U_T))) =
          smg_nf4_gamma a) ∧
    (∀ a b : Fin 4, a ≠ b →
      let M := matScale smg_iUnit (matMul (smg_nf4_gamma a) (smg_nf4_gamma b))
      matMul (smg_ofRealMat smg_nf4_U_T)
        (matMul (smg_conjMat M) (smg_ofRealMat (transpose smg_nf4_U_T))) = matNeg M) ∧
    (∀ H : Mat 4 4 (ComplexPair R),
      let U4 : Mat 4 4 (ComplexPair R) := smg_ofRealMat (smg_castMat smg_nf4_U_T)
      let G4 : Mat 4 4 (ComplexPair R) := smg_ofRealMat (smg_castMat smg_nf4_Gamma4)
      cAdjoint H = H →
      matMul U4 (matMul (smg_conjMat H) (smg_ofRealMat (transpose (smg_castMat smg_nf4_U_T)))) = H →
      matMul H G4 = matMul G4 H →
      ∃ a b : R,
        matScale (ofReal (natCast 2)) H =
          matAdd (matScale (ofReal (a + b)) (matId 4)) (matScale (ofReal (b - a)) G4) ∧
        ∀ (psi : Fin 4 → ComplexPair R) (E : R),
          cMatVec H psi = (fun i => ofReal E * psi i) →
          let phi := cMatVec U4 (smg_conjVec psi)
          cInner psi phi = 0 ∧ cNormSq phi = cNormSq psi ∧
          cMatVec H phi = (fun i => ofReal E * phi i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; refine ⟨?_, ?_⟩
    · funext i j; revert a i j; decide
    · funext i j; revert a i j; decide
  · intro a b hne; funext i j; revert a b hne i j; decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · intro a; funext i j; revert a i j; decide
  · intro a b hne; funext i j; revert a b hne i j; decide
  · intro H U4 G4 hHerm hTeven hPar
    have hG4diag : ∀ i j : Fin 4, G4 i j =
        if i = j then ofReal (if i.val = 1 ∨ i.val = 2 then 1 else -1) else 0 := by
      intro i j
      have hint : ∀ i j : Fin 4, smg_nf4_Gamma4 i j =
          if i = j then (if i.val = 1 ∨ i.val = 2 then 1 else -1) else 0 := by decide
      simp only [G4, smg_ofRealMat, smg_castMat, hint i j]
      by_cases h : i = j
      · simp only [h, ↓reduceIte]
        by_cases hm : j.val = 1 ∨ j.val = 2
        · simp [hm, intCast_one]
        · simp [hm, intCast_neg, intCast_one]
      · simp [h, intCast_zero, ofReal_zero]
    have hU4val : ∀ i j : Fin 4, U4 i j =
        match i.val, j.val with
        | 0, 3 => 1 | 1, 2 => -1 | 2, 1 => 1 | 3, 0 => -1 | _, _ => 0 := by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
      have hint : ∀ i j : Fin 4, smg_nf4_U_T i j =
          match i.val, j.val with
          | 0, 3 => 1 | 1, 2 => -1 | 2, 1 => 1 | 3, 0 => -1 | _, _ => 0 := by decide
      simp only [U4, smg_ofRealMat, smg_castMat, hint ⟨iv, hiv⟩ ⟨jv, hjv⟩]
      match iv, hiv, jv, hjv with
      | 0, _, 3, _ => show ofReal (intCast 1) = (1 : ComplexPair R); rw [intCast_one, ofReal_one]
      | 1, _, 2, _ => show ofReal (intCast (-1)) = (-1 : ComplexPair R); rw [intCast_neg, intCast_one]; ext <;> simp [ofReal] <;> poly_ring_r
      | 2, _, 1, _ => show ofReal (intCast 1) = (1 : ComplexPair R); rw [intCast_one, ofReal_one]
      | 3, _, 0, _ => show ofReal (intCast (-1)) = (-1 : ComplexPair R); rw [intCast_neg, intCast_one]; ext <;> simp [ofReal] <;> poly_ring_r
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ =>
          show ofReal (intCast 0) = (0 : ComplexPair R); rw [intCast_zero, ofReal_zero]
    have hCZero2 : ∀ z : ComplexPair R, ofReal (natCast 2) * z = 0 → z = 0 := by
      intro z hz
      ext
      · have hr := congrArg ComplexPair.re hz
        simp only [ofReal, mul_re, zero_re] at hr
        rw [zero_mul, sub_zero] at hr
        exact smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide) hr
      · have hi := congrArg ComplexPair.im hz
        simp only [ofReal, mul_im, zero_im] at hi
        rw [zero_mul, add_zero] at hi
        exact smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide) hi
    have hParZero : ∀ i j : Fin 4,
        (i.val = 1 ∨ i.val = 2) ≠ (j.val = 1 ∨ j.val = 2) → H i j = 0 := by
      intro i j hne
      have hij := congrFun (congrFun hPar i) j
      simp only [matMul] at hij
      have hL : finSum (fun l : Fin 4 => H i l * G4 l j) =
          H i j * ofReal (if j.val = 1 ∨ j.val = 2 then 1 else -1) := by
        rw [finSum_eq_single j (fun l hl => by simp [hG4diag l j, hl, mul_zero])]
        simp [hG4diag j j]
      have hR : finSum (fun l : Fin 4 => G4 i l * H l j) =
          ofReal (if i.val = 1 ∨ i.val = 2 then 1 else -1) * H i j := by
        rw [finSum_eq_single i (fun l hl => by simp [hG4diag i l, Ne.symm hl, zero_mul])]
        simp [hG4diag i i]
      rw [hL, hR] at hij
      apply hCZero2
      by_cases hi : i.val = 1 ∨ i.val = 2
      · have hj : ¬(j.val = 1 ∨ j.val = 2) := fun h => hne (propext ⟨fun _ => h, fun _ => hi⟩)
        simp only [hi, hj, ↓reduceIte] at hij
        ext
        · have hr := congrArg ComplexPair.re hij
          simp only [ofReal, mul_re, zero_re] at hr ⊢
          rw [natCast_two_eq_one_add_one]
          calc (1 + 1) * (H i j).re - 0 * (H i j).im
              = (1 * (H i j).re - 0 * (H i j).im) - ((H i j).re * -1 - (H i j).im * 0) := by poly_ring_r
            _ = 0 := by rw [← hr]; poly_ring_r
        · have him := congrArg ComplexPair.im hij
          simp only [ofReal, mul_im, zero_im] at him ⊢
          rw [natCast_two_eq_one_add_one]
          calc (1 + 1) * (H i j).im + 0 * (H i j).re
              = (1 * (H i j).im + 0 * (H i j).re) - ((H i j).re * 0 + (H i j).im * -1) := by poly_ring_r
            _ = 0 := by rw [← him]; poly_ring_r
      · have hj : j.val = 1 ∨ j.val = 2 := by
          rcases j with ⟨jv, hjv⟩
          match jv, hjv with
          | 1, _ => exact Or.inl rfl
          | 2, _ => exact Or.inr rfl
          | 0, _ => exact absurd (propext ⟨fun h => absurd h hi, fun h => by rcases h with h | h <;> cases h⟩) hne
          | 3, _ => exact absurd (propext ⟨fun h => absurd h hi, fun h => by rcases h with h | h <;> cases h⟩) hne
        simp only [hi, hj, ↓reduceIte] at hij
        ext
        · have hr := congrArg ComplexPair.re hij
          simp only [ofReal, mul_re, zero_re] at hr ⊢
          rw [natCast_two_eq_one_add_one]
          calc (1 + 1) * (H i j).re - 0 * (H i j).im
              = ((H i j).re * 1 - (H i j).im * 0) - (-1 * (H i j).re - 0 * (H i j).im) := by poly_ring_r
            _ = 0 := by rw [hr]; poly_ring_r
        · have him := congrArg ComplexPair.im hij
          simp only [ofReal, mul_im, zero_im] at him ⊢
          rw [natCast_two_eq_one_add_one]
          calc (1 + 1) * (H i j).im + 0 * (H i j).re
              = ((H i j).re * 0 + (H i j).im * 1) - (-1 * (H i j).im + 0 * (H i j).re) := by poly_ring_r
            _ = 0 := by rw [him]; poly_ring_r
    have hHermEnt : ∀ i j : Fin 4, conj (H j i) = H i j := fun i j => congrFun (congrFun hHerm i) j
    have hfin4 : ∀ f : Fin 4 → ComplexPair R,
        finSum f = ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ := by
      intro f; change (((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩ = _
      rw [zero_add]
    have hU4T : ∀ i j : Fin 4,
        smg_ofRealMat (transpose (smg_castMat smg_nf4_U_T : Mat 4 4 R)) i j =
          match i.val, j.val with
          | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0 := by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩
      show U4 ⟨jv, hjv⟩ ⟨iv, hiv⟩ = _
      rw [hU4val ⟨jv, hjv⟩ ⟨iv, hiv⟩]
      match iv, hiv, jv, hjv with
      | 0, _, 3, _ | 1, _, 2, _ | 2, _, 1, _ | 3, _, 0, _
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 3, _
      | 2, _, 0, _ | 2, _, 2, _ | 2, _, 3, _
      | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl
    have hT00 : conj (H ⟨3, by decide⟩ ⟨3, by decide⟩) = H ⟨0, by decide⟩ ⟨0, by decide⟩ := by
      have h := congrFun (congrFun hTeven ⟨0, by decide⟩) ⟨0, by decide⟩
      simp only [matMul, hfin4, hU4val, hU4T, smg_conjMat] at h
      calc conj (H ⟨3, by decide⟩ ⟨3, by decide⟩)
          = ((0 * (((conj (H ⟨0, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨0, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨0, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨0, by decide⟩ ⟨3, by decide⟩) * 1) +
              0 * (((conj (H ⟨1, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨1, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨1, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨1, by decide⟩ ⟨3, by decide⟩) * 1)) +
              0 * (((conj (H ⟨2, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨2, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨2, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨2, by decide⟩ ⟨3, by decide⟩) * 1)) +
              1 * (((conj (H ⟨3, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨3, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨3, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨3, by decide⟩ ⟨3, by decide⟩) * 1) := by poly_ring_r
        _ = H ⟨0, by decide⟩ ⟨0, by decide⟩ := h
    have hT03 : -(conj (H ⟨3, by decide⟩ ⟨0, by decide⟩)) = H ⟨0, by decide⟩ ⟨3, by decide⟩ := by
      have h := congrFun (congrFun hTeven ⟨0, by decide⟩) ⟨3, by decide⟩
      simp only [matMul, hfin4, hU4val, hU4T, smg_conjMat] at h
      calc -(conj (H ⟨3, by decide⟩ ⟨0, by decide⟩))
          = ((0 * (((conj (H ⟨0, by decide⟩ ⟨0, by decide⟩) * -1 + conj (H ⟨0, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨0, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨0, by decide⟩ ⟨3, by decide⟩) * 0) +
              0 * (((conj (H ⟨1, by decide⟩ ⟨0, by decide⟩) * -1 + conj (H ⟨1, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨1, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨1, by decide⟩ ⟨3, by decide⟩) * 0)) +
              0 * (((conj (H ⟨2, by decide⟩ ⟨0, by decide⟩) * -1 + conj (H ⟨2, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨2, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨2, by decide⟩ ⟨3, by decide⟩) * 0)) +
              1 * (((conj (H ⟨3, by decide⟩ ⟨0, by decide⟩) * -1 + conj (H ⟨3, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨3, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨3, by decide⟩ ⟨3, by decide⟩) * 0) := by poly_ring_r
        _ = H ⟨0, by decide⟩ ⟨3, by decide⟩ := h
    have hT11 : conj (H ⟨2, by decide⟩ ⟨2, by decide⟩) = H ⟨1, by decide⟩ ⟨1, by decide⟩ := by
      have h := congrFun (congrFun hTeven ⟨1, by decide⟩) ⟨1, by decide⟩
      simp only [matMul, hfin4, hU4val, hU4T, smg_conjMat] at h
      calc conj (H ⟨2, by decide⟩ ⟨2, by decide⟩)
          = ((0 * (((conj (H ⟨0, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨0, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨0, by decide⟩ ⟨2, by decide⟩) * -1) + conj (H ⟨0, by decide⟩ ⟨3, by decide⟩) * 0) +
              0 * (((conj (H ⟨1, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨1, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨1, by decide⟩ ⟨2, by decide⟩) * -1) + conj (H ⟨1, by decide⟩ ⟨3, by decide⟩) * 0)) +
              -1 * (((conj (H ⟨2, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨2, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨2, by decide⟩ ⟨2, by decide⟩) * -1) + conj (H ⟨2, by decide⟩ ⟨3, by decide⟩) * 0)) +
              0 * (((conj (H ⟨3, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨3, by decide⟩ ⟨1, by decide⟩) * 0) +
                conj (H ⟨3, by decide⟩ ⟨2, by decide⟩) * -1) + conj (H ⟨3, by decide⟩ ⟨3, by decide⟩) * 0) := by poly_ring_r
        _ = H ⟨1, by decide⟩ ⟨1, by decide⟩ := h
    have hT12 : -(conj (H ⟨2, by decide⟩ ⟨1, by decide⟩)) = H ⟨1, by decide⟩ ⟨2, by decide⟩ := by
      have h := congrFun (congrFun hTeven ⟨1, by decide⟩) ⟨2, by decide⟩
      simp only [matMul, hfin4, hU4val, hU4T, smg_conjMat] at h
      calc -(conj (H ⟨2, by decide⟩ ⟨1, by decide⟩))
          = ((0 * (((conj (H ⟨0, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨0, by decide⟩ ⟨1, by decide⟩) * 1) +
                conj (H ⟨0, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨0, by decide⟩ ⟨3, by decide⟩) * 0) +
              0 * (((conj (H ⟨1, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨1, by decide⟩ ⟨1, by decide⟩) * 1) +
                conj (H ⟨1, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨1, by decide⟩ ⟨3, by decide⟩) * 0)) +
              -1 * (((conj (H ⟨2, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨2, by decide⟩ ⟨1, by decide⟩) * 1) +
                conj (H ⟨2, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨2, by decide⟩ ⟨3, by decide⟩) * 0)) +
              0 * (((conj (H ⟨3, by decide⟩ ⟨0, by decide⟩) * 0 + conj (H ⟨3, by decide⟩ ⟨1, by decide⟩) * 1) +
                conj (H ⟨3, by decide⟩ ⟨2, by decide⟩) * 0) + conj (H ⟨3, by decide⟩ ⟨3, by decide⟩) * 0) := by poly_ring_r
        _ = H ⟨1, by decide⟩ ⟨2, by decide⟩ := h
    have h03_0 : H ⟨0, by decide⟩ ⟨3, by decide⟩ = 0 := by
      rw [hHermEnt ⟨0, by decide⟩ ⟨3, by decide⟩] at hT03
      apply hCZero2
      ext
      · have hr := congrArg ComplexPair.re hT03
        simp only [ofReal, mul_re, neg_re, zero_re] at hr ⊢
        rw [natCast_two_eq_one_add_one]
        calc (1 + 1) * (H ⟨0, by decide⟩ ⟨3, by decide⟩).re - 0 * (H ⟨0, by decide⟩ ⟨3, by decide⟩).im
            = (H ⟨0, by decide⟩ ⟨3, by decide⟩).re + (H ⟨0, by decide⟩ ⟨3, by decide⟩).re := by poly_ring_r
          _ = (H ⟨0, by decide⟩ ⟨3, by decide⟩).re + -(H ⟨0, by decide⟩ ⟨3, by decide⟩).re := by
              conv => lhs; rhs; rw [← hr]
          _ = 0 := add_neg _
      · have hi := congrArg ComplexPair.im hT03
        simp only [ofReal, mul_im, neg_im, zero_im] at hi ⊢
        rw [natCast_two_eq_one_add_one]
        calc (1 + 1) * (H ⟨0, by decide⟩ ⟨3, by decide⟩).im + 0 * (H ⟨0, by decide⟩ ⟨3, by decide⟩).re
            = (H ⟨0, by decide⟩ ⟨3, by decide⟩).im + (H ⟨0, by decide⟩ ⟨3, by decide⟩).im := by poly_ring_r
          _ = (H ⟨0, by decide⟩ ⟨3, by decide⟩).im + -(H ⟨0, by decide⟩ ⟨3, by decide⟩).im := by
              conv => lhs; rhs; rw [← hi]
          _ = 0 := add_neg _
    have h30_0 : H ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := by
      rw [← hHermEnt ⟨3, by decide⟩ ⟨0, by decide⟩, h03_0]; ext <;> simp <;> poly_ring_r
    have h12_0 : H ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 := by
      rw [hHermEnt ⟨1, by decide⟩ ⟨2, by decide⟩] at hT12
      apply hCZero2
      ext
      · have hr := congrArg ComplexPair.re hT12
        simp only [ofReal, mul_re, neg_re, zero_re] at hr ⊢
        rw [natCast_two_eq_one_add_one]
        calc (1 + 1) * (H ⟨1, by decide⟩ ⟨2, by decide⟩).re - 0 * (H ⟨1, by decide⟩ ⟨2, by decide⟩).im
            = (H ⟨1, by decide⟩ ⟨2, by decide⟩).re + (H ⟨1, by decide⟩ ⟨2, by decide⟩).re := by poly_ring_r
          _ = (H ⟨1, by decide⟩ ⟨2, by decide⟩).re + -(H ⟨1, by decide⟩ ⟨2, by decide⟩).re := by
              conv => lhs; rhs; rw [← hr]
          _ = 0 := add_neg _
      · have hi := congrArg ComplexPair.im hT12
        simp only [ofReal, mul_im, neg_im, zero_im] at hi ⊢
        rw [natCast_two_eq_one_add_one]
        calc (1 + 1) * (H ⟨1, by decide⟩ ⟨2, by decide⟩).im + 0 * (H ⟨1, by decide⟩ ⟨2, by decide⟩).re
            = (H ⟨1, by decide⟩ ⟨2, by decide⟩).im + (H ⟨1, by decide⟩ ⟨2, by decide⟩).im := by poly_ring_r
          _ = (H ⟨1, by decide⟩ ⟨2, by decide⟩).im + -(H ⟨1, by decide⟩ ⟨2, by decide⟩).im := by
              conv => lhs; rhs; rw [← hi]
          _ = 0 := add_neg _
    have h21_0 : H ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 := by
      rw [← hHermEnt ⟨2, by decide⟩ ⟨1, by decide⟩, h12_0]; ext <;> simp <;> poly_ring_r
    have hDiagReal : ∀ k : Fin 4, H k k = ofReal (H k k).re := by
      intro k
      have hk := congrArg ComplexPair.im (hHermEnt k k)
      simp only [conj_im] at hk
      have him : (H k k).im = 0 := by
        apply smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide)
        rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
        conv => lhs; lhs; rw [← hk]
        exact neg_add _
      ext
      · rfl
      · exact him
    let a0 : R := (H ⟨0, by decide⟩ ⟨0, by decide⟩).re
    let b0 : R := (H ⟨1, by decide⟩ ⟨1, by decide⟩).re
    have hH00 : H ⟨0, by decide⟩ ⟨0, by decide⟩ = ofReal a0 := hDiagReal ⟨0, by decide⟩
    have hH11 : H ⟨1, by decide⟩ ⟨1, by decide⟩ = ofReal b0 := hDiagReal ⟨1, by decide⟩
    have hH33 : H ⟨3, by decide⟩ ⟨3, by decide⟩ = ofReal a0 := by
      rw [hHermEnt ⟨3, by decide⟩ ⟨3, by decide⟩] at hT00
      rw [hT00]; exact hH00
    have hH22 : H ⟨2, by decide⟩ ⟨2, by decide⟩ = ofReal b0 := by
      rw [hHermEnt ⟨2, by decide⟩ ⟨2, by decide⟩] at hT11
      rw [hT11]; exact hH11
    refine ⟨a0, b0, ?_, ?_⟩
    · funext ⟨iv, hiv⟩ ⟨jv, hjv⟩
      by_cases hpar : (iv = 1 ∨ iv = 2) = (jv = 1 ∨ jv = 2)
      · match iv, hiv, jv, hjv with
        | 0, _, 0, _ =>
            simp only [matScale, matAdd, matId, ↓reduceIte, hG4diag, hH00]
            ext <;> simp [ofReal, natCast_two_eq_one_add_one] <;> poly_ring_r
        | 1, _, 1, _ =>
            simp only [matScale, matAdd, matId, ↓reduceIte, hG4diag, hH11]
            ext <;> simp [ofReal, natCast_two_eq_one_add_one] <;> poly_ring_r
        | 2, _, 2, _ =>
            simp only [matScale, matAdd, matId, ↓reduceIte, hG4diag, hH22]
            ext <;> simp [ofReal, natCast_two_eq_one_add_one] <;> poly_ring_r
        | 3, _, 3, _ =>
            simp only [matScale, matAdd, matId, ↓reduceIte, hG4diag, hH33]
            ext <;> simp [ofReal, natCast_two_eq_one_add_one] <;> poly_ring_r
        | 0, _, 3, _ =>
            have hne : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
            simp only [matScale, matAdd, matId, hG4diag, hne, ↓reduceIte, h03_0, mul_zero, add_zero]
        | 3, _, 0, _ =>
            have hne : (⟨3, by decide⟩ : Fin 4) ≠ ⟨0, by decide⟩ := by decide
            simp only [matScale, matAdd, matId, hG4diag, hne, ↓reduceIte, h30_0, mul_zero, add_zero]
        | 1, _, 2, _ =>
            have hne : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
            simp only [matScale, matAdd, matId, hG4diag, hne, ↓reduceIte, h12_0, mul_zero, add_zero]
        | 2, _, 1, _ =>
            have hne : (⟨2, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
            simp only [matScale, matAdd, matId, hG4diag, hne, ↓reduceIte, h21_0, mul_zero, add_zero]
        | 0, _, 1, _ | 0, _, 2, _ | 1, _, 0, _ | 1, _, 3, _
        | 2, _, 0, _ | 2, _, 3, _ | 3, _, 1, _ | 3, _, 2, _ =>
            exact absurd hpar (by decide)
      · have hz : H ⟨iv, hiv⟩ ⟨jv, hjv⟩ = 0 := hParZero ⟨iv, hiv⟩ ⟨jv, hjv⟩ hpar
        have hne : (⟨iv, hiv⟩ : Fin 4) ≠ ⟨jv, hjv⟩ := fun heq => hpar (by cases heq; rfl)
        simp only [matScale, matAdd, matId, hG4diag, hne, ↓reduceIte, hz, mul_zero, add_zero]
    · intro psi E hEig phi
      have hU4Skew : transpose U4 = matNeg U4 := by
        funext ⟨iv, hiv⟩ ⟨jv, hjv⟩
        show U4 ⟨jv, hjv⟩ ⟨iv, hiv⟩ = -(U4 ⟨iv, hiv⟩ ⟨jv, hjv⟩)
        rw [hU4val ⟨jv, hjv⟩ ⟨iv, hiv⟩, hU4val ⟨iv, hiv⟩ ⟨jv, hjv⟩]
        match iv, hiv, jv, hjv with
        | 0, _, 3, _ | 1, _, 2, _ | 2, _, 1, _ | 3, _, 0, _
        | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
        | 1, _, 0, _ | 1, _, 1, _ | 1, _, 3, _
        | 2, _, 0, _ | 2, _, 2, _ | 2, _, 3, _
        | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => ext <;> simp <;> poly_ring_r
      have hU4Unitary : IsUnitaryMat U4 := by
        have hadj : cAdjoint U4 = smg_ofRealMat (transpose (smg_castMat smg_nf4_U_T : Mat 4 4 R)) :=
          smg_cAdjoint_ofRealMat _
        have hsq : matMul (smg_castMat smg_nf4_U_T : Mat 4 4 R) (smg_castMat smg_nf4_U_T) =
            matNeg (matId 4) := by
          rw [← smg_castMat_mul, show matMul smg_nf4_U_T smg_nf4_U_T = matNeg (matId 4) from by
            funext i j; revert i j; decide, smg_castMat_neg, smg_castMat_id]
        have hsk : transpose (smg_castMat smg_nf4_U_T : Mat 4 4 R) =
            matNeg (smg_castMat smg_nf4_U_T) := by
          rw [← smg_castMat_transpose, show transpose smg_nf4_U_T = matNeg smg_nf4_U_T from by
            funext i j; revert i j; decide, smg_castMat_neg]
        unfold IsUnitaryMat
        rw [hadj, hsk]
        constructor
        · rw [← smg_ofRealMat_mul, smg_matMul_neg_left, hsq]
          funext i j; simp only [smg_ofRealMat, matNeg, matId]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte, neg_neg, ofReal_one]
          · simp only [h, ↓reduceIte, neg_zero, ofReal_zero]
        · rw [← smg_ofRealMat_mul, smg_matMul_neg_right, hsq]
          funext i j; simp only [smg_ofRealMat, matNeg, matId]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte, neg_neg, ofReal_one]
          · simp only [h, ↓reduceIte, neg_zero, ofReal_zero]
      refine ⟨?_, ?_, ?_⟩
      · apply hCZero2
        have hflip : cInner psi phi = -(cInner psi phi) := by
          unfold cInner phi cMatVec
          calc finSum (fun i => conj (psi i) * finSum (fun j => U4 i j * conj (psi j)))
              = finSum (fun i => finSum (fun j => conj (psi i) * (U4 i j * conj (psi j)))) :=
                  finSum_congr (fun i => (finSum_mul_left _ _).symm)
            _ = finSum (fun j => finSum (fun i => conj (psi i) * (U4 i j * conj (psi j)))) :=
                  finSum_comm _
            _ = finSum (fun j => finSum (fun i => -(conj (psi j) * (U4 j i * conj (psi i))))) := by
                  refine finSum_congr (fun j => finSum_congr (fun i => ?_))
                  have hji : U4 i j = -(U4 j i) := congrFun (congrFun hU4Skew j) i
                  rw [hji]; poly_ring_r
            _ = -(finSum (fun j => conj (psi j) * finSum (fun i => U4 j i * conj (psi i)))) := by
                  rw [← finSum_neg]
                  refine finSum_congr (fun j => ?_)
                  rw [← finSum_mul_left, ← finSum_neg]
        rw [natCast_two_eq_one_add_one]
        calc ofReal (1 + 1) * cInner psi phi
            = cInner psi phi + cInner psi phi := by
                rw [ofReal_add, ofReal_one, right_distrib, one_mul]
          _ = cInner psi phi + -(cInner psi phi) := by conv => lhs; rhs; rw [hflip]
          _ = 0 := add_neg _
      · show cNormSq (cMatVec U4 (smg_conjVec psi)) = cNormSq psi
        rw [cNormSq_cMatVec_of_unitary hU4Unitary, smg_cNormSq_conjVec]
      · have hHU : matMul H U4 = matMul U4 (smg_conjMat H) := by
          have hadj : cAdjoint U4 = smg_ofRealMat (transpose (smg_castMat smg_nf4_U_T : Mat 4 4 R)) :=
            smg_cAdjoint_ofRealMat _
          calc matMul H U4
              = matMul (matMul U4 (matMul (smg_conjMat H) (cAdjoint U4))) U4 := by
                  rw [hadj, hTeven]
            _ = matMul U4 (matMul (smg_conjMat H) (matMul (cAdjoint U4) U4)) := by
                  rw [matMul_assoc, matMul_assoc]
            _ = matMul U4 (smg_conjMat H) := by rw [hU4Unitary.1, matMul_id_right]
        calc cMatVec H phi
            = cMatVec (matMul H U4) (smg_conjVec psi) := (smg_cMatVec_mul H U4 _).symm
          _ = cMatVec (matMul U4 (smg_conjMat H)) (smg_conjVec psi) := by rw [hHU]
          _ = cMatVec U4 (smg_conjVec (cMatVec H psi)) := by
                rw [smg_cMatVec_mul, smg_cMatVec_conj]
          _ = cMatVec U4 (smg_conjVec (fun i => ofReal E * psi i)) := by rw [hEig]
          _ = cMatVec U4 (fun i => ofReal E * smg_conjVec psi i) := by
                congr 1; funext i; simp only [smg_conjVec, conj_mul, conj_ofReal]
          _ = (fun i => ofReal E * phi i) := by
                funext i
                simp only [phi, cMatVec]
                rw [← finSum_mul_left]
                exact finSum_congr (fun j => by poly_ring_r)

/-- **`N_f = 4` Exact Degeneracy of Every `T`-Even, Parity-Even Hamiltonian
    (`smg_nf4_every_teven_even_hamiltonian_degenerate`)**:
    Over any `CommRingOps R`, for every Hamiltonian `H = c_0 * I_4 + c_4 * Gamma_4`, both the
    `+1` parity sector (spanned by orthogonal equal-norm eigenvectors `e_1, e_2` with eigenvalue
    `c_0 + c_4`) and the `-1` parity sector (spanned by orthogonal equal-norm eigenvectors
    `e_0, e_3` with eigenvalue `c_0 - c_4`) are strictly 2-fold degenerate. -/
theorem smg_nf4_every_teven_even_hamiltonian_degenerate {R : Type} [CommRingOps R] (c0 c4 : R) :
    let G4 : Mat 4 4 R := smg_castMat smg_nf4_Gamma4
    let H : Mat 4 4 R := matAdd (matScale c0 (matId 4)) (matScale c4 G4)
    let up : Fin 4 → R := stdKet ⟨1, by decide⟩
    let vp : Fin 4 → R := stdKet ⟨2, by decide⟩
    let um : Fin 4 → R := stdKet ⟨0, by decide⟩
    let vm : Fin 4 → R := stdKet ⟨3, by decide⟩
    btf_vecInner up vp = 0 ∧ btf_vecNormSq up = 1 ∧ btf_vecNormSq vp = 1 ∧
    btf_matVec G4 up = up ∧ btf_matVec G4 vp = vp ∧
    btf_matVec H up = (fun i => (c0 + c4) * up i) ∧
    btf_matVec H vp = (fun i => (c0 + c4) * vp i) ∧
    btf_vecInner um vm = 0 ∧ btf_vecNormSq um = 1 ∧ btf_vecNormSq vm = 1 ∧
    btf_matVec G4 um = (fun i => -(um i)) ∧ btf_matVec G4 vm = (fun i => -(vm i)) ∧
    btf_matVec H um = (fun i => (c0 - c4) * um i) ∧
    btf_matVec H vm = (fun i => (c0 - c4) * vm i) := by
  intro G4 H up vp um vm
  have hG4_std : ∀ k : Fin 4,
      btf_matVec G4 (stdKet k) =
        fun i => (if k.val = 1 ∨ k.val = 2 then (1 : R) else -1) * stdKet k i := by
    intro k
    funext i
    unfold btf_matVec stdKet
    rw [finSum_eq_single k (fun j hne => by simp [hne, mul_zero])]
    simp only [↓reduceIte, mul_one]
    have hint : ∀ i k : Fin 4, smg_nf4_Gamma4 i k =
        if i = k then (if k.val = 1 ∨ k.val = 2 then 1 else -1) else 0 := by decide
    simp only [G4, smg_castMat, hint i k]
    by_cases h : i = k
    · simp only [h, ↓reduceIte, mul_one]
      by_cases hm : k.val = 1 ∨ k.val = 2
      · simp [hm, intCast_one]
      · simp [hm, intCast_neg, intCast_one]
    · simp [h, intCast_zero, mul_zero]
  have hdot : ∀ a b : Fin 4, btf_vecInner (stdKet a : Fin 4 → R) (stdKet b) = if a = b then 1 else 0 := by
    intro a b
    unfold btf_vecInner stdKet
    rw [finSum_eq_single a (fun i hne => by simp [hne, zero_mul])]
    by_cases h : a = b <;> simp [h, one_mul, mul_zero]
  have hGu : btf_matVec G4 up = up := by
    funext i; rw [hG4_std ⟨1, by decide⟩]; simp [up, one_mul]
  have hGv : btf_matVec G4 vp = vp := by
    funext i; rw [hG4_std ⟨2, by decide⟩]; simp [vp, one_mul]
  have hGum : btf_matVec G4 um = fun i => -(um i) := by
    funext i; rw [hG4_std ⟨0, by decide⟩]; simp [um]; poly_ring_r
  have hGvm : btf_matVec G4 vm = fun i => -(vm i) := by
    funext i; rw [hG4_std ⟨3, by decide⟩]; simp [vm]; poly_ring_r
  refine ⟨?_, ?_, ?_, hGu, hGv, ?_, ?_, ?_, ?_, ?_, hGum, hGvm, ?_, ?_⟩
  · simpa [up, vp] using hdot ⟨1, by decide⟩ ⟨2, by decide⟩
  · simpa [btf_vecNormSq, up] using hdot ⟨1, by decide⟩ ⟨1, by decide⟩
  · simpa [btf_vecNormSq, vp] using hdot ⟨2, by decide⟩ ⟨2, by decide⟩
  · funext i; simp only [H, btf_matVec_add, btf_matVec_scale, btf_matVec_id, hGu]; poly_ring_r
  · funext i; simp only [H, btf_matVec_add, btf_matVec_scale, btf_matVec_id, hGv]; poly_ring_r
  · simpa [um, vm] using hdot ⟨0, by decide⟩ ⟨3, by decide⟩
  · simpa [btf_vecNormSq, um] using hdot ⟨0, by decide⟩ ⟨0, by decide⟩
  · simpa [btf_vecNormSq, vm] using hdot ⟨3, by decide⟩ ⟨3, by decide⟩
  · funext i; simp only [H, btf_matVec_add, btf_matVec_scale, btf_matVec_id, hGum]; poly_ring_r
  · funext i; simp only [H, btf_matVec_add, btf_matVec_scale, btf_matVec_id, hGvm]; poly_ring_r

/-! #### Part 2C: `N_f = 6` (`8 x 8` Majoranas with Emergent Complex Structure `J_6^2 = -I_8`) -/

/-- Six Hermitian `8 x 8` Majorana operators `gamma_k^{(6)} = i * alpha_k` (`k = 0..5`)
    on the 3-qubit Fock space (`Cl_6(C)`). -/
def smg_nf6_gamma (k : Fin 6) : Mat 8 8 (ComplexPair Int) :=
  matScale smg_iUnit (smg_ofRealMat (smg_alpha ⟨k.val, by omega⟩))

/-- Emergent real skew-symmetric complex structure `J_6 = alpha_0 alpha_1 alpha_2 alpha_3 alpha_4 alpha_5`
    on `N_f = 6` Majoranas (`J_6 = -alpha_6`, `J_6^T = -J_6`, `J_6^2 = -I_8`). -/
def smg_nf6_J6 : Mat 8 8 Int :=
  matMul (matMul (matMul (matMul (matMul
    (smg_alpha ⟨0, by decide⟩) (smg_alpha ⟨1, by decide⟩))
    (smg_alpha ⟨2, by decide⟩)) (smg_alpha ⟨3, by decide⟩))
    (smg_alpha ⟨4, by decide⟩)) (smg_alpha ⟨5, by decide⟩)

/-- Real skew-symmetric unitary part `U_6 = alpha_6 = -J_6` of `N_f = 6` BDI time-reversal
    `T = U_6 K` (`T^2 = -I_8`, `T gamma_k T^{-1} = +gamma_k`). -/
def smg_nf6_U_T : Mat 8 8 Int := smg_alpha ⟨6, by decide⟩

/-- Fermion parity operator `P_6 = -i * J_6 = i * alpha_6` on `N_f = 6` (`T P_6 T^{-1} = -P_6`). -/
def smg_nf6_parity {R : Type} [CommRingOps R] : Mat 8 8 (ComplexPair R) :=
  matScale (-(smg_iUnit)) (smg_ofRealMat (smg_castMat smg_nf6_J6))

/-- Ordered list of all 15 4-tuples `0 <= a < b < c < d < 6` for `N_f = 6` quartics. -/
def smg_nf6_quads15 : Fin 15 → Fin 6 × Fin 6 × Fin 6 × Fin 6 := fun idx =>
  match idx.val with
  | 0  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
  | 1  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩)
  | 2  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩)
  | 3  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)
  | 4  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | 5  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 6  => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)
  | 7  => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | 8  => (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 9  => (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)
  | 11 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | 13 => (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)
  | _  => (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩)

/-- All 15 `N_f = 6` real symmetric quartic Majorana interactions
    `gamma_a^{(6)} gamma_b^{(6)} gamma_c^{(6)} gamma_d^{(6)} = alpha_a alpha_b alpha_c alpha_d`. -/
def smg_nf6_quartics (q : Fin 15) : Mat 8 8 Int :=
  let (a, b, c, d) := smg_nf6_quads15 q
  matMul (matMul (matMul
    (smg_alpha ⟨a.val, by omega⟩) (smg_alpha ⟨b.val, by omega⟩))
    (smg_alpha ⟨c.val, by omega⟩)) (smg_alpha ⟨d.val, by omega⟩)

/-- General `16`-parameter `T`-even, parity-even `N_f = 6` quartic Hamiltonian
    `H(c_0, c) = c_0 * I_8 + sum_{q : Fin 15} c_q * Q_q` over any `CommRingOps R`. -/
def smg_nf6_quarticHamiltonian {R : Type} [CommRingOps R] (c0 : R) (c : Fin 15 → R) : Mat 8 8 R :=
  matAdd (matScale c0 (matId 8))
    (matFinSum (fun q : Fin 15 => matScale (c q) (smg_castMat (smg_nf6_quartics q))))

private theorem smg_nf6_J6_eq_neg_alpha6 :
    smg_nf6_J6 = matNeg (smg_alpha ⟨6, by decide⟩) := by
  unfold smg_nf6_J6
  simp only [smg_alpha_eq_signedPerm, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_negate]
  apply SmgSignedPerm.toMat_eq_of_pointwise
  decide

/-- **`N_f = 6` Clifford, Emergent Complex Structure `J_6^2 = -I_8`, and Full `M_8(C)` Reduction
    (`smg_nf6_clifford_and_J6_properties`)**:
    1. `gamma_0^{(6)}, ..., gamma_5^{(6)}` form a Hermitian `Cl_6(C)` algebra on `8 x 8`.
    2. `J_6 = alpha_0 ... alpha_5 = -alpha_6` satisfies `J_6^T = -J_6`, `J_6^2 = -I_8`, and
       commutes with `I_8` and all 15 real symmetric quartics `smg_nf6_quartics q`.
    3. `T = U_6 K` (`U_6 = alpha_6 = -J_6`, `T^2 = -I_8`) fixes all 6 `gamma_k^{(6)}` and
       reverses fermion parity `P_6 = -i J_6`.
    4. Over any `LinearOrderedCommRing R`, every Hermitian, `T`-even, `P_6`-preserving `8 x 8`
       complex matrix `H : Mat 8 8 (ComplexPair R)` is automatically purely real symmetric
       (`H = ofRealMat H_real`, `H_real^T = H_real`) and commutes with `J_6` (`H_real J_6 = J_6 H_real`). -/
theorem smg_nf6_clifford_and_J6_properties {R : Type} [LinearOrderedCommRing R] :
    (∀ k : Fin 6, cAdjoint (smg_nf6_gamma k) = smg_nf6_gamma k ∧
      matMul (smg_nf6_gamma k) (smg_nf6_gamma k) = matId 8) ∧
    (∀ j k : Fin 6, j ≠ k →
      matAdd (matMul (smg_nf6_gamma j) (smg_nf6_gamma k))
             (matMul (smg_nf6_gamma k) (smg_nf6_gamma j)) = matZero 8 8) ∧
    smg_nf6_J6 = matNeg smg_nf6_U_T ∧
    transpose smg_nf6_J6 = matNeg smg_nf6_J6 ∧
    matMul smg_nf6_J6 smg_nf6_J6 = matNeg (matId 8) ∧
    (∀ q : Fin 15,
      transpose (smg_nf6_quartics q) = smg_nf6_quartics q ∧
      matMul (smg_nf6_quartics q) (smg_nf6_quartics q) = matId 8 ∧
      matMul (smg_nf6_quartics q) smg_nf6_J6 = matMul smg_nf6_J6 (smg_nf6_quartics q)) ∧
    (∀ k : Fin 6,
      matMul (smg_ofRealMat smg_nf6_U_T)
        (matMul (smg_conjMat (smg_nf6_gamma k)) (smg_ofRealMat (transpose smg_nf6_U_T))) =
          smg_nf6_gamma k) ∧
    matMul (smg_ofRealMat smg_nf6_U_T)
      (matMul (smg_conjMat (smg_nf6_parity (R := Int))) (smg_ofRealMat (transpose smg_nf6_U_T))) =
        matNeg (smg_nf6_parity (R := Int)) ∧
    (∀ H : Mat 8 8 (ComplexPair R),
      let U6 : Mat 8 8 (ComplexPair R) := smg_ofRealMat (smg_castMat smg_nf6_U_T)
      let J6R : Mat 8 8 R := smg_castMat smg_nf6_J6
      cAdjoint H = H →
      matMul U6 (matMul (smg_conjMat H) (smg_ofRealMat (transpose (smg_castMat smg_nf6_U_T)))) = H →
      matMul H (smg_nf6_parity (R := R)) = matMul (smg_nf6_parity (R := R)) H →
      let Hre : Mat 8 8 R := fun i j => (H i j).re
      H = smg_ofRealMat Hre ∧ transpose Hre = Hre ∧ matMul Hre J6R = matMul J6R Hre) := by
  have hJ6skew : transpose smg_nf6_J6 = matNeg smg_nf6_J6 := by
    rw [smg_nf6_J6_eq_neg_alpha6]
    funext i j
    have hs := congrFun (congrFun (smg_alpha_clifford_relations.1 ⟨6, by decide⟩) i) j
    simp only [transpose, matNeg] at hs ⊢
    rw [hs]
  have hJ6sq : matMul smg_nf6_J6 smg_nf6_J6 = matNeg (matId 8) := by
    rw [smg_nf6_J6_eq_neg_alpha6, smg_matMul_neg_left, smg_matMul_neg_right,
        smg_alpha_clifford_relations.2.1 ⟨6, by decide⟩]
    funext i j; simp only [matNeg]; omega
  refine ⟨?_, ?_, smg_nf6_J6_eq_neg_alpha6, hJ6skew, hJ6sq, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨smg_cAdjoint_i_realSkew _ (smg_alpha_clifford_relations.1 ⟨k.val, by omega⟩), ?_⟩
    unfold smg_nf6_gamma
    rw [matMul_scale_left, matMul_scale_right, ← smg_ofRealMat_mul,
        smg_alpha_clifford_relations.2.1 ⟨k.val, by omega⟩, smg_ofRealMat_neg, smg_ofRealMat_id]
    funext i j
    by_cases h : i = j
    · subst h; ext <;> simp [matScale, matNeg, matId, smg_iUnit] <;> poly_ring_r
    · ext <;> simp [matScale, matNeg, matId, smg_iUnit, h] <;> poly_ring_r
  · intro j k hne
    have hne7 : (⟨j.val, by omega⟩ : Fin 7) ≠ ⟨k.val, by omega⟩ := fun h =>
      hne (Fin.ext (congrArg (Fin.val : Fin 7 → Nat) h))
    unfold smg_nf6_gamma
    rw [matMul_scale_left, matMul_scale_right, matMul_scale_left, matMul_scale_right,
        ← smg_ofRealMat_mul, ← smg_ofRealMat_mul]
    have hanti := smg_alpha_clifford_relations.2.2 _ _ hne7
    funext r c
    have hrc := congrFun (congrFun hanti r) c
    simp only [matAdd, matZero] at hrc ⊢
    simp only [matScale, smg_ofRealMat, smg_iUnit]
    ext
    · simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, zero_re]
      calc (0 * (0 * matMul (smg_alpha ⟨j.val, by omega⟩) (smg_alpha ⟨k.val, by omega⟩) r c - 1 * 0) -
              1 * (0 * 0 + 1 * matMul (smg_alpha ⟨j.val, by omega⟩) (smg_alpha ⟨k.val, by omega⟩) r c)) +
           (0 * (0 * matMul (smg_alpha ⟨k.val, by omega⟩) (smg_alpha ⟨j.val, by omega⟩) r c - 1 * 0) -
              1 * (0 * 0 + 1 * matMul (smg_alpha ⟨k.val, by omega⟩) (smg_alpha ⟨j.val, by omega⟩) r c))
          = -(matMul (smg_alpha ⟨j.val, by omega⟩) (smg_alpha ⟨k.val, by omega⟩) r c +
              matMul (smg_alpha ⟨k.val, by omega⟩) (smg_alpha ⟨j.val, by omega⟩) r c) := by poly_ring_r
        _ = 0 := by rw [hrc]; rfl
    · simp only [add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_im]; poly_ring_r
  · intro q
    have hqPerm : smg_nf6_quartics q =
        let (a, b, c, d) := smg_nf6_quads15 q
        ((((smg_alphaPerm ⟨a.val, by omega⟩).mul (smg_alphaPerm ⟨b.val, by omega⟩)).mul
           (smg_alphaPerm ⟨c.val, by omega⟩)).mul (smg_alphaPerm ⟨d.val, by omega⟩)).toMat := by
      unfold smg_nf6_quartics
      simp only [smg_alpha_eq_signedPerm, SmgSignedPerm.toMat_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hqPerm]
      apply SmgSignedPerm.transpose_eq_self_of_invol
      have h : ∀ (q : Fin 15) (i : Fin 8),
          let (a, b, c, d) := smg_nf6_quads15 q
          let P := (((smg_alphaPerm ⟨a.val, by omega⟩).mul (smg_alphaPerm ⟨b.val, by omega⟩)).mul
                     (smg_alphaPerm ⟨c.val, by omega⟩)).mul (smg_alphaPerm ⟨d.val, by omega⟩)
          P.perm (P.perm i) = i ∧ P.neg (P.perm i) = P.neg i := by decide
      exact h q
    · rw [hqPerm, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_id 8]
      apply SmgSignedPerm.toMat_eq_of_pointwise
      have h : ∀ (q : Fin 15) (i : Fin 8),
          let (a, b, c, d) := smg_nf6_quads15 q
          let P := (((smg_alphaPerm ⟨a.val, by omega⟩).mul (smg_alphaPerm ⟨b.val, by omega⟩)).mul
                     (smg_alphaPerm ⟨c.val, by omega⟩)).mul (smg_alphaPerm ⟨d.val, by omega⟩)
          (P.mul P).perm i = (SmgSignedPerm.id 8).perm i ∧
          (P.mul P).neg i = (SmgSignedPerm.id 8).neg i := by decide
      exact h q
    · rw [hqPerm, smg_nf6_J6_eq_neg_alpha6, smg_alpha_eq_signedPerm ⟨6, by decide⟩,
          ← SmgSignedPerm.toMat_negate, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
      apply SmgSignedPerm.toMat_eq_of_pointwise
      have h : ∀ (q : Fin 15) (i : Fin 8),
          let (a, b, c, d) := smg_nf6_quads15 q
          let P := (((smg_alphaPerm ⟨a.val, by omega⟩).mul (smg_alphaPerm ⟨b.val, by omega⟩)).mul
                     (smg_alphaPerm ⟨c.val, by omega⟩)).mul (smg_alphaPerm ⟨d.val, by omega⟩)
          let J := (smg_alphaPerm ⟨6, by decide⟩).negate
          (P.mul J).perm i = (J.mul P).perm i ∧ (P.mul J).neg i = (J.mul P).neg i := by decide
      exact h q
  · intro k
    have hne7 : (⟨6, by decide⟩ : Fin 7) ≠ ⟨k.val, by omega⟩ := by
      have hk := k.isLt
      intro h; have hv := congrArg (Fin.val : Fin 7 → Nat) h; dsimp at hv; omega
    have hanti := smg_alpha_clifford_relations.2.2 ⟨6, by decide⟩ ⟨k.val, by omega⟩ hne7
    have h6sq := smg_alpha_clifford_relations.2.1 ⟨6, by decide⟩
    have h6sk := smg_alpha_clifford_relations.1 ⟨6, by decide⟩
    have hconj : matMul smg_nf6_U_T (matMul (smg_alpha ⟨k.val, by omega⟩) (transpose smg_nf6_U_T)) =
        matNeg (smg_alpha ⟨k.val, by omega⟩) := by
      unfold smg_nf6_U_T
      rw [h6sk, smg_matMul_neg_right, smg_matMul_neg_right, ← matMul_assoc]
      have hswap : matMul (smg_alpha ⟨6, by decide⟩) (smg_alpha ⟨k.val, by omega⟩) =
          matNeg (matMul (smg_alpha ⟨k.val, by omega⟩) (smg_alpha ⟨6, by decide⟩)) := by
        funext i j
        have hij := congrFun (congrFun hanti i) j
        simp only [matAdd, matZero, matNeg] at hij ⊢; omega
      rw [hswap, smg_matMul_neg_left, matMul_assoc, h6sq, smg_matMul_neg_right, matMul_id_right]
      funext i j; simp only [matNeg]; omega
    unfold smg_nf6_gamma
    rw [smg_conjMat_i_real, smg_matMul_neg_left, smg_matMul_neg_right,
        matMul_scale_left, matMul_scale_right, ← smg_ofRealMat_mul, ← smg_ofRealMat_mul,
        hconj, smg_ofRealMat_neg]
    funext i j; ext <;> simp [matNeg, matScale, smg_iUnit, smg_ofRealMat, ofReal] <;> poly_ring_r
  · have h6sq := smg_alpha_clifford_relations.2.1 ⟨6, by decide⟩
    have h6sk := smg_alpha_clifford_relations.1 ⟨6, by decide⟩
    have hP6eq : smg_nf6_parity (R := Int) = matScale smg_iUnit (smg_ofRealMat smg_nf6_U_T) := by
      unfold smg_nf6_parity
      rw [smg_nf6_J6_eq_neg_alpha6, smg_castMat_neg]
      funext i j
      simp only [matScale, smg_iUnit, smg_ofRealMat, matNeg, smg_castMat, intCast_int, smg_nf6_U_T]
      ext <;> simp [ofReal] <;> poly_ring_r
    rw [hP6eq, smg_conjMat_i_real, smg_matMul_neg_left, smg_matMul_neg_right,
        matMul_scale_left, matMul_scale_right, ← smg_ofRealMat_mul, ← smg_ofRealMat_mul]
    have hUUU : matMul smg_nf6_U_T (matMul smg_nf6_U_T (transpose smg_nf6_U_T)) = smg_nf6_U_T := by
      unfold smg_nf6_U_T
      rw [h6sk, smg_matMul_neg_right, h6sq, smg_matMul_neg_right, smg_matMul_neg_right, matMul_id_right]
      funext i j; simp only [matNeg]; omega
    rw [hUUU]
  · intro H U6 J6R hHerm hTeven hP6 Hre
    have hU6skR : transpose (smg_castMat smg_nf6_U_T : Mat 8 8 R) = matNeg (smg_castMat smg_nf6_U_T) := by
      rw [← smg_castMat_transpose]
      dsimp only [smg_nf6_U_T]
      rw [smg_alpha_clifford_relations.1 ⟨6, by decide⟩, smg_castMat_neg]
    have hU6sqR : matMul (smg_castMat smg_nf6_U_T : Mat 8 8 R) (smg_castMat smg_nf6_U_T) = matNeg (matId 8) := by
      rw [← smg_castMat_mul]
      dsimp only [smg_nf6_U_T]
      rw [smg_alpha_clifford_relations.2.1 ⟨6, by decide⟩, smg_castMat_neg, smg_castMat_id]
    have hJ6eq : J6R = matNeg (smg_castMat smg_nf6_U_T) := by
      show smg_castMat smg_nf6_J6 = _
      rw [smg_nf6_J6_eq_neg_alpha6, smg_castMat_neg]; rfl
    have hP6eq : smg_nf6_parity (R := R) = matScale smg_iUnit U6 := by
      unfold smg_nf6_parity
      change matScale (-smg_iUnit) (smg_ofRealMat J6R) = _
      rw [hJ6eq, smg_ofRealMat_neg]
      funext i j; ext <;> simp [matScale, matNeg, smg_iUnit, smg_ofRealMat, U6, ofReal] <;> poly_ring_r
    have hHU6 : matMul H U6 = matMul U6 H := by
      rw [hP6eq, matMul_scale_right, matMul_scale_left] at hP6
      have hmulI := congrArg (matScale (-smg_iUnit)) hP6
      have hsimp : ∀ A : Mat 8 8 (ComplexPair R),
          matScale (-smg_iUnit) (matScale smg_iUnit A) = A := by
        intro A; funext i j; ext <;> simp [matScale, smg_iUnit] <;> poly_ring_r
      rwa [hsimp, hsimp] at hmulI
    have hU6sqC : matMul U6 U6 = matNeg (matId 8) := by
      show matMul (smg_ofRealMat _) (smg_ofRealMat _) = _
      rw [← smg_ofRealMat_mul, hU6sqR, smg_ofRealMat_neg, smg_ofRealMat_id]
    have hU6T_C : smg_ofRealMat (transpose (smg_castMat smg_nf6_U_T : Mat 8 8 R)) = matNeg U6 := by
      rw [hU6skR, smg_ofRealMat_neg]
    have hConjEq : smg_conjMat H = H := by
      have h1 := hTeven
      rw [hU6T_C, smg_matMul_neg_right, smg_matMul_neg_right] at h1
      have h2 := congrArg (fun X => matMul U6 (matMul X U6)) h1
      have hL : matMul U6 (matMul (matNeg (matMul U6 (matMul (smg_conjMat H) U6))) U6) =
          matNeg (smg_conjMat H) := by
        rw [smg_matMul_neg_left, smg_matMul_neg_right, ← matMul_assoc, ← matMul_assoc,
            hU6sqC, smg_matMul_neg_left, matMul_id_left, smg_matMul_neg_left, matMul_assoc, hU6sqC,
            smg_matMul_neg_right, matMul_id_right]
        funext i j; simp only [matNeg, neg_neg]
      have hR : matMul U6 (matMul H U6) = matNeg H := by
        rw [hHU6, ← matMul_assoc, hU6sqC, smg_matMul_neg_left, matMul_id_left]
      rw [hL, hR] at h2
      funext i j
      exact neg_inj (congrFun (congrFun h2 i) j)
    have hIm0 : ∀ i j : Fin 8, (H i j).im = 0 := by
      intro i j
      have hc := congrArg ComplexPair.im (congrFun (congrFun hConjEq i) j)
      simp only [smg_conjMat, conj_im] at hc
      apply smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide)
      rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
      conv => lhs; lhs; rw [← hc]
      exact neg_add _
    have hReal : H = smg_ofRealMat Hre := by
      funext i j; ext
      · rfl
      · exact hIm0 i j
    have hSym : transpose Hre = Hre := by
      funext i j
      have hh := congrArg ComplexPair.re (congrFun (congrFun hHerm i) j)
      simpa only [cAdjoint, conj_re, transpose, Hre] using hh
    have hComm : matMul Hre J6R = matMul J6R Hre := by
      rw [hReal] at hHU6
      have hHU6R : matMul Hre (smg_castMat smg_nf6_U_T) = matMul (smg_castMat smg_nf6_U_T) Hre := by
        funext i j
        have hij := congrFun (congrFun hHU6 i) j
        rw [← smg_ofRealMat_mul, ← smg_ofRealMat_mul] at hij
        exact ofReal_injective hij
      rw [hJ6eq, smg_matMul_neg_right, smg_matMul_neg_left, hHU6R]
    exact ⟨hReal, hSym, hComm⟩

/-- Every `N_f = 6` quartic Hamiltonian `c_0 * I_8 + sum c_q * Q_q` commutes with `J_6` over any
    `CommRingOps R`. -/
theorem smg_nf6_quarticHamiltonian_comm_J6 {R : Type} [CommRingOps R] (c0 : R) (c : Fin 15 → R) :
    matMul (smg_nf6_quarticHamiltonian c0 c) (smg_castMat smg_nf6_J6) =
      matMul (smg_castMat smg_nf6_J6) (smg_nf6_quarticHamiltonian c0 c) := by
  have hQcomm : ∀ q : Fin 15,
      matMul (smg_castMat (smg_nf6_quartics q) : Mat 8 8 R) (smg_castMat smg_nf6_J6) =
        matMul (smg_castMat smg_nf6_J6) (smg_castMat (smg_nf6_quartics q)) := by
    intro q
    rw [← smg_castMat_mul, ← smg_castMat_mul,
        (smg_nf6_clifford_and_J6_properties (R := Int)).2.2.2.2.2.1 q |>.2.2]
  have hSumLeft : ∀ {k : Nat} (F : Fin k → Mat 8 8 R) (B : Mat 8 8 R),
      matMul (matFinSum F) B = matFinSum (fun q => matMul (F q) B) := by
    intro k F B; funext i j; simp only [matMul, matFinSum]
    calc finSum (fun l => finSum (fun q => F q i l) * B l j)
        = finSum (fun l => finSum (fun q => F q i l * B l j)) :=
            finSum_congr (fun l => (finSum_mul_right _ _).symm)
      _ = finSum (fun q => finSum (fun l => F q i l * B l j)) := finSum_comm _
  have hSumRight : ∀ {k : Nat} (A : Mat 8 8 R) (F : Fin k → Mat 8 8 R),
      matMul A (matFinSum F) = matFinSum (fun q => matMul A (F q)) := by
    intro k A F; funext i j; simp only [matMul, matFinSum]
    calc finSum (fun l => A i l * finSum (fun q => F q l j))
        = finSum (fun l => finSum (fun q => A i l * F q l j)) :=
            finSum_congr (fun l => (finSum_mul_left _ _).symm)
      _ = finSum (fun q => finSum (fun l => A i l * F q l j)) := finSum_comm _
  unfold smg_nf6_quarticHamiltonian
  rw [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
      matMul_id_left, matMul_id_right, hSumLeft, hSumRight]
  congr 1
  funext i j; simp only [matFinSum]
  refine finSum_congr (fun q => ?_)
  rw [matMul_scale_left, matMul_scale_right, hQcomm q]

/-- Ring-general version of `smg_nf6_kramers_double_degeneracy` over any `CommRingOps R`. -/
theorem smg_nf6_kramers_double_degeneracy_ring {R : Type} [CommRingOps R]
    (H : Mat 8 8 R) (hComm : matMul H (smg_castMat smg_nf6_J6) = matMul (smg_castMat smg_nf6_J6) H)
    (v : Fin 8 → R) (E : R) (hEig : btf_matVec H v = fun i => E * v i) :
    let J6R : Mat 8 8 R := smg_castMat smg_nf6_J6
    let w : Fin 8 → R := btf_matVec J6R v
    natCast 2 * btf_vecInner v w = 0 ∧
    btf_vecNormSq w = btf_vecNormSq v ∧
    btf_matVec H w = fun i => E * w i := by
  intro J6R w
  have hSkew : transpose J6R = matNeg J6R := by
    show transpose (smg_castMat smg_nf6_J6) = matNeg (smg_castMat smg_nf6_J6)
    rw [← smg_castMat_transpose, (smg_nf6_clifford_and_J6_properties (R := Int)).2.2.2.1, smg_castMat_neg]
  have hSq : matMul J6R J6R = matNeg (matId 8) := by
    show matMul (smg_castMat smg_nf6_J6) (smg_castMat smg_nf6_J6) = matNeg (matId 8)
    rw [← smg_castMat_mul, (smg_nf6_clifford_and_J6_properties (R := Int)).2.2.2.2.1,
        smg_castMat_neg, smg_castMat_id]
  have hOrth : matMul (transpose J6R) J6R = matId 8 := by
    rw [hSkew, smg_matMul_neg_left, hSq]
    funext i j; simp only [matNeg, neg_neg]
  refine ⟨smg_quadForm_skew_two_mul_zero J6R hSkew v, ?_, ?_⟩
  · calc btf_vecNormSq w
        = btf_quadForm (matMul (transpose J6R) J6R) v := (btf_quadForm_transpose_mul J6R v).symm
      _ = btf_quadForm (matId 8) v := by rw [hOrth]
      _ = btf_vecNormSq v := btf_quadForm_id v
  · calc btf_matVec H w
        = btf_matVec (matMul H J6R) v := (btf_matVec_mul H J6R v).symm
      _ = btf_matVec (matMul J6R H) v := by rw [hComm]
      _ = btf_matVec J6R (btf_matVec H v) := btf_matVec_mul J6R H v
      _ = btf_matVec J6R (fun i => E * v i) := by rw [hEig]
      _ = fun i => E * w i := by
          funext i; simp only [w, btf_matVec]
          rw [← finSum_mul_left]
          exact finSum_congr (fun j => by poly_ring_r)

/-- **`N_f = 6` Kramers Double-Degeneracy Obstruction (`smg_nf6_kramers_double_degeneracy`)**:
    Over any `LinearOrderedCommRing R`, for every matrix `H : Mat 8 8 R` commuting with `J_6`
    (in particular every `T`-even, parity-even `N_f = 6` quartic Hamiltonian
    `c_0 * I_8 + sum_{q : Fin 15} c_q * Q_q`), every eigenvector `v` with eigenvalue `E` has an
    orthogonal equal-norm partner `w = J_6 v` satisfying `<v, w> = 0`, `||w||^2 = ||v||^2`,
    and `H w = E * w`. Hence every eigenspace is at least 2-fold degenerate. -/
theorem smg_nf6_kramers_double_degeneracy {R : Type} [LinearOrderedCommRing R]
    (H : Mat 8 8 R) (hComm : matMul H (smg_castMat smg_nf6_J6) = matMul (smg_castMat smg_nf6_J6) H)
    (v : Fin 8 → R) (E : R) (hEig : btf_matVec H v = fun i => E * v i) :
    let w : Fin 8 → R := btf_matVec (smg_castMat smg_nf6_J6) v
    btf_vecInner v w = 0 ∧
    btf_vecNormSq w = btf_vecNormSq v ∧
    btf_matVec H w = fun i => E * w i := by
  have h := smg_nf6_kramers_double_degeneracy_ring H hComm v E hEig
  exact ⟨smg_eq_zero_of_natCast_mul_eq_zero (k := 2) (by decide) h.1, h.2.1, h.2.2⟩

/-- Explicit corollary applying `smg_nf6_kramers_double_degeneracy` to every `16`-parameter
    `N_f = 6` quartic Hamiltonian `smg_nf6_quarticHamiltonian c0 c`. -/
theorem smg_nf6_quartic_hamiltonian_double_degeneracy {R : Type} [LinearOrderedCommRing R]
    (c0 : R) (c : Fin 15 → R) (v : Fin 8 → R) (E : R)
    (hEig : btf_matVec (smg_nf6_quarticHamiltonian c0 c) v = fun i => E * v i) :
    let w : Fin 8 → R := btf_matVec (smg_castMat smg_nf6_J6) v
    btf_vecInner v w = 0 ∧
    btf_vecNormSq w = btf_vecNormSq v ∧
    btf_matVec (smg_nf6_quarticHamiltonian c0 c) w = fun i => E * w i :=
  smg_nf6_kramers_double_degeneracy _ (smg_nf6_quarticHamiltonian_comm_J6 c0 c) v E hEig

/-- **`N_f = 6` Opposite-Fermion-Parity Degeneracy (`smg_nf6_complex_kramers_parity_doublet`)**:
    Over `ComplexPair R` for any `LinearOrderedCommRing R`, every real eigenvector `v` of any
    `J_6`-commuting Hamiltonian `H : Mat 8 8 R` (`H v = E * v`) lifts to a pair of orthogonal,
    equal-norm, opposite-fermion-parity eigenstates `psi_+ = v - i (J_6 v)` (`P_6 psi_+ = +psi_+`)
    and `psi_- = v + i (J_6 v)` (`P_6 psi_- = -psi_-`) with the same energy `E`. -/
theorem smg_nf6_complex_kramers_parity_doublet {R : Type} [LinearOrderedCommRing R]
    (H : Mat 8 8 R) (hComm : matMul H (smg_castMat smg_nf6_J6) = matMul (smg_castMat smg_nf6_J6) H)
    (v : Fin 8 → R) (E : R) (hEig : btf_matVec H v = fun i => E * v i) :
    let w : Fin 8 → R := btf_matVec (smg_castMat smg_nf6_J6) v
    let psiPlus : Fin 8 → ComplexPair R := fun i => ⟨v i, -(w i)⟩
    let psiMinus : Fin 8 → ComplexPair R := fun i => ⟨v i, w i⟩
    cInner psiPlus psiMinus = 0 ∧
    cNormSq psiPlus = natCast 2 * btf_vecNormSq v ∧
    cNormSq psiMinus = natCast 2 * btf_vecNormSq v ∧
    cMatVec (smg_nf6_parity (R := R)) psiPlus = psiPlus ∧
    cMatVec (smg_nf6_parity (R := R)) psiMinus = (fun i => -(psiMinus i)) ∧
    cMatVec (smg_ofRealMat H) psiPlus = (fun i => ofReal E * psiPlus i) ∧
    cMatVec (smg_ofRealMat H) psiMinus = (fun i => ofReal E * psiMinus i) := by
  intro w psiPlus psiMinus
  have hK := smg_nf6_kramers_double_degeneracy H hComm v E hEig
  have hJ6sqR : matMul (smg_castMat smg_nf6_J6 : Mat 8 8 R) (smg_castMat smg_nf6_J6) = matNeg (matId 8) := by
    rw [← smg_castMat_mul, (smg_nf6_clifford_and_J6_properties (R := Int)).2.2.2.2.1,
        smg_castMat_neg, smg_castMat_id]
  have hJw : btf_matVec (smg_castMat smg_nf6_J6 : Mat 8 8 R) w = fun i => -(v i) := by
    calc btf_matVec (smg_castMat smg_nf6_J6 : Mat 8 8 R) w
        = btf_matVec (matMul (smg_castMat smg_nf6_J6) (smg_castMat smg_nf6_J6)) v :=
            (btf_matVec_mul _ _ v).symm
      _ = btf_matVec (matNeg (matId 8)) v := by rw [hJ6sqR]
      _ = fun i => -(v i) := by
            funext i
            have hneg : btf_matVec (matNeg (matId 8 (R := R))) v i = -(btf_matVec (matId 8) v i) := by
              unfold btf_matVec matNeg
              rw [← finSum_neg]
              exact finSum_congr (fun j => neg_mul _ _)
            rw [hneg, btf_matVec_id]
  have hReIm : ∀ (A : Mat 8 8 R) (x y : Fin 8 → R) (i : Fin 8),
      cMatVec (smg_ofRealMat A) (fun j => ⟨x j, y j⟩) i =
        ⟨btf_matVec A x i, btf_matVec A y i⟩ := by
    intro A x y i
    have hfinRe : ∀ {n : Nat} (f : Fin n → ComplexPair R), (finSum f).re = finSum (fun k => (f k).re) := by
      intro n f; induction n with | zero => rfl | succ n ih => simp only [finSum, add_re, ih]
    have hfinIm : ∀ {n : Nat} (f : Fin n → ComplexPair R), (finSum f).im = finSum (fun k => (f k).im) := by
      intro n f; induction n with | zero => rfl | succ n ih => simp only [finSum, add_im, ih]
    ext
    · simp only [cMatVec, hfinRe, smg_ofRealMat, ofReal, mul_re, btf_matVec]
      exact finSum_congr (fun j => by poly_ring_r)
    · simp only [cMatVec, hfinIm, smg_ofRealMat, ofReal, mul_im, btf_matVec]
      exact finSum_congr (fun j => by poly_ring_r)
  have hfinRe : ∀ {n : Nat} (f : Fin n → ComplexPair R), (finSum f).re = finSum (fun k => (f k).re) := by
    intro n f; induction n with | zero => rfl | succ n ih => simp only [finSum, add_re, ih]
  have hfinIm : ∀ {n : Nat} (f : Fin n → ComplexPair R), (finSum f).im = finSum (fun k => (f k).im) := by
    intro n f; induction n with | zero => rfl | succ n ih => simp only [finSum, add_im, ih]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext
    · simp only [cInner, hfinRe, psiPlus, psiMinus, conj, mul_re, zero_re]
      calc finSum (fun i : Fin 8 => v i * v i - -(-w i) * w i)
          = finSum (fun i : Fin 8 => v i * v i - w i * w i) :=
              finSum_congr (fun i => by poly_ring_r)
        _ = btf_vecNormSq v - btf_vecNormSq w := finSum_sub _ _
        _ = 0 := by rw [hK.2.1, sub_self]
    · simp only [cInner, hfinIm, psiPlus, psiMinus, conj, mul_im, zero_im]
      calc finSum (fun i : Fin 8 => v i * w i + -(-w i) * v i)
          = finSum (fun i : Fin 8 => natCast 2 * (v i * w i)) :=
              finSum_congr (fun i => by rw [natCast_two_eq_one_add_one]; poly_ring_r)
        _ = natCast 2 * btf_vecInner v w := finSum_mul_left _ _
        _ = 0 := by rw [hK.1, mul_zero]
  · unfold cNormSq psiPlus normSq
    calc finSum (fun i : Fin 8 => v i * v i + -(w i) * -(w i))
        = finSum (fun i : Fin 8 => v i * v i + w i * w i) :=
            finSum_congr (fun i => by poly_ring_r)
      _ = btf_vecNormSq v + btf_vecNormSq w := finSum_add _ _
      _ = natCast 2 * btf_vecNormSq v := by rw [hK.2.1, natCast_two_eq_one_add_one]; poly_ring_r
  · unfold cNormSq psiMinus normSq
    calc finSum (fun i : Fin 8 => v i * v i + w i * w i)
        = btf_vecNormSq v + btf_vecNormSq w := finSum_add _ _
      _ = natCast 2 * btf_vecNormSq v := by rw [hK.2.1, natCast_two_eq_one_add_one]; poly_ring_r
  · funext i
    unfold smg_nf6_parity
    rw [smg_cMatVec_scale]
    dsimp only [psiPlus]
    rw [hReIm]
    have hNegW : btf_matVec (smg_castMat smg_nf6_J6 : Mat 8 8 R) (fun j => -(w j)) i = v i := by
      have h1 : btf_matVec (smg_castMat smg_nf6_J6 : Mat 8 8 R) (fun j => -(w j)) i =
          -(btf_matVec (smg_castMat smg_nf6_J6 : Mat 8 8 R) w i) := by
        unfold btf_matVec; rw [← finSum_neg]; exact finSum_congr (fun j => mul_neg _ _)
      rw [h1, hJw]; exact neg_neg _
    rw [hNegW]
    ext <;> simp [smg_iUnit, w] <;> poly_ring_r
  · funext i
    unfold smg_nf6_parity
    rw [smg_cMatVec_scale]
    dsimp only [psiMinus]
    rw [hReIm, hJw]
    ext <;> simp [smg_iUnit, w] <;> poly_ring_r
  · funext i
    dsimp only [psiPlus]
    rw [hReIm]
    have hNegHw : btf_matVec H (fun j => -(w j)) i = -(E * w i) := by
      have h1 : btf_matVec H (fun j => -(w j)) i = -(btf_matVec H w i) := by
        unfold btf_matVec; rw [← finSum_neg]; exact finSum_congr (fun j => mul_neg _ _)
      rw [h1, hK.2.2]
    rw [hEig, hNegHw]
    ext <;> simp [ofReal] <;> poly_ring_r
  · funext i
    dsimp only [psiMinus]
    rw [hReIm, hEig, hK.2.2]
    ext <;> simp [ofReal] <;> poly_ring_r

end SmgObstructions

/-! ### Part 3: Fidkowski–Kitaev `N_f = 8` `[8,4,4]` Extended-Hamming `Spin(7)` Quartic SMG -/

section SmgFidkowskiKitaev

open CommRingOps ComplexPair LinearOrderedCommRing

/-- First `[8,4,4]` extended-Hamming stabilizer generator `S_1 = gamma_0 gamma_1 gamma_2 gamma_3`. -/
def smg_S1 : Mat 16 16 Int :=
  smg_gammaProd [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

/-- Second `[8,4,4]` extended-Hamming stabilizer generator `S_2 = gamma_0 gamma_1 gamma_4 gamma_5`. -/
def smg_S2 : Mat 16 16 Int :=
  smg_gammaProd [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

/-- Third `[8,4,4]` extended-Hamming stabilizer generator `S_3 = gamma_0 gamma_2 gamma_4 gamma_6`. -/
def smg_S3 : Mat 16 16 Int :=
  smg_gammaProd [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]

/-- Exact 4-Majorana product `gamma_a gamma_b gamma_c gamma_d`. -/
def smg_quartic4 (a b c d : Fin 8) : Mat 16 16 Int :=
  smg_gammaProd [a, b, c, d]

/-- The 14 weight-4 Majorana quartic operators of the `[8,4,4]` extended Hamming / Fano-plane code,
    generated by the 7 non-empty products of `{S_1, S_2, S_3}` and their fermion-parity duals `P_8 *`. -/
def smg_fkQuartics (e : Fin 14) : Mat 16 16 Int :=
  match e.val with
  | 0  => smg_S1
  | 1  => matMul smg_fermionParity smg_S1
  | 2  => smg_S2
  | 3  => matMul smg_fermionParity smg_S2
  | 4  => matMul smg_S1 smg_S2
  | 5  => matMul smg_fermionParity (matMul smg_S1 smg_S2)
  | 6  => smg_S3
  | 7  => matMul smg_fermionParity smg_S3
  | 8  => matMul smg_S1 smg_S3
  | 9  => matMul smg_fermionParity (matMul smg_S1 smg_S3)
  | 10 => matMul smg_S2 smg_S3
  | 11 => matMul smg_fermionParity (matMul smg_S2 smg_S3)
  | 12 => matMul (matMul smg_S1 smg_S2) smg_S3
  | _  => matMul smg_fermionParity (matMul (matMul smg_S1 smg_S2) smg_S3)

private def smg_S1Perm : SmgSignedPerm 16 :=
  smg_gammaPermProd [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

private def smg_S2Perm : SmgSignedPerm 16 :=
  smg_gammaPermProd [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

private def smg_S3Perm : SmgSignedPerm 16 :=
  smg_gammaPermProd [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]

private def smg_fkQuarticPerm (e : Fin 14) : SmgSignedPerm 16 :=
  match e.val with
  | 0  => smg_S1Perm
  | 1  => smg_parityPerm.mul smg_S1Perm
  | 2  => smg_S2Perm
  | 3  => smg_parityPerm.mul smg_S2Perm
  | 4  => smg_S1Perm.mul smg_S2Perm
  | 5  => smg_parityPerm.mul (smg_S1Perm.mul smg_S2Perm)
  | 6  => smg_S3Perm
  | 7  => smg_parityPerm.mul smg_S3Perm
  | 8  => smg_S1Perm.mul smg_S3Perm
  | 9  => smg_parityPerm.mul (smg_S1Perm.mul smg_S3Perm)
  | 10 => smg_S2Perm.mul smg_S3Perm
  | 11 => smg_parityPerm.mul (smg_S2Perm.mul smg_S3Perm)
  | 12 => (smg_S1Perm.mul smg_S2Perm).mul smg_S3Perm
  | _  => smg_parityPerm.mul ((smg_S1Perm.mul smg_S2Perm).mul smg_S3Perm)

private def smg_fkQuarticXor (e : Fin 14) : Nat :=
  match e.val with
  | 0 | 1 => 4
  | 2 | 3 => 7
  | 4 | 5 => 3
  | 6 | 7 => 6
  | 8 | 9 => 2
  | 10 | 11 => 1
  | _ => 5

private def smg_fkQuarticSignBits (e : Fin 14) : Nat :=
  match e.val with
  | 0  => 255   | 1  => 65535
  | 2  => 39270 | 3  => 26214
  | 4  => 39321 | 5  => 26265
  | 6  => 21930 | 7  => 43690
  | 8  => 21845 | 9  => 43605
  | 10 => 13107 | 11 => 52275
  | 12 => 13260 | _  => 52428

private theorem smg_fkQuarticXor_lt (e : Fin 14) (i : Fin 16) :
    Nat.xor i.val (smg_fkQuarticXor e) < 16 := by
  revert e i; decide

private def smg_fkQuarticFast (e : Fin 14) : SmgSignedPerm 16 where
  perm := fun i => ⟨Nat.xor i.val (smg_fkQuarticXor e), smg_fkQuarticXor_lt e i⟩
  neg := fun i => (((smg_fkQuarticSignBits e) >>> i.val) &&& 1) != 0

private theorem smg_fkQuarticPerm_eq_fast (e : Fin 14) (i : Fin 16) :
    (smg_fkQuarticPerm e).perm i = (smg_fkQuarticFast e).perm i ∧
    (smg_fkQuarticPerm e).neg i = (smg_fkQuarticFast e).neg i := by
  revert e i; decide

private theorem smg_fkQuartics_eq_signedPerm (e : Fin 14) :
    smg_fkQuartics e = (smg_fkQuarticFast e).toMat := by
  have hraw : smg_fkQuartics e = (smg_fkQuarticPerm e).toMat := by
    have hS1 : smg_S1 = smg_S1Perm.toMat := smg_gammaProd_eq_signedPerm _
    have hS2 : smg_S2 = smg_S2Perm.toMat := smg_gammaProd_eq_signedPerm _
    have hS3 : smg_S3 = smg_S3Perm.toMat := smg_gammaProd_eq_signedPerm _
    have hP8 : smg_fermionParity = smg_parityPerm.toMat := smg_fermionParity_eq_signedPerm
    rcases e with ⟨ev, hev⟩
    match ev, hev with
    | 0, _  => exact hS1
    | 1, _  => show matMul smg_fermionParity smg_S1 = _; rw [hP8, hS1, SmgSignedPerm.toMat_mul]; rfl
    | 2, _  => exact hS2
    | 3, _  => show matMul smg_fermionParity smg_S2 = _; rw [hP8, hS2, SmgSignedPerm.toMat_mul]; rfl
    | 4, _  => show matMul smg_S1 smg_S2 = _; rw [hS1, hS2, SmgSignedPerm.toMat_mul]; rfl
    | 5, _  => show matMul smg_fermionParity (matMul smg_S1 smg_S2) = _
               rw [hP8, hS1, hS2, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]; rfl
    | 6, _  => exact hS3
    | 7, _  => show matMul smg_fermionParity smg_S3 = _; rw [hP8, hS3, SmgSignedPerm.toMat_mul]; rfl
    | 8, _  => show matMul smg_S1 smg_S3 = _; rw [hS1, hS3, SmgSignedPerm.toMat_mul]; rfl
    | 9, _  => show matMul smg_fermionParity (matMul smg_S1 smg_S3) = _
               rw [hP8, hS1, hS3, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]; rfl
    | 10, _ => show matMul smg_S2 smg_S3 = _; rw [hS2, hS3, SmgSignedPerm.toMat_mul]; rfl
    | 11, _ => show matMul smg_fermionParity (matMul smg_S2 smg_S3) = _
               rw [hP8, hS2, hS3, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]; rfl
    | 12, _ => show matMul (matMul smg_S1 smg_S2) smg_S3 = _
               rw [hS1, hS2, hS3, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]; rfl
    | 13, _ => show matMul smg_fermionParity (matMul (matMul smg_S1 smg_S2) smg_S3) = _
               rw [hP8, hS1, hS2, hS3, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]; rfl
  rw [hraw]
  exact SmgSignedPerm.toMat_eq_of_pointwise (smg_fkQuarticPerm_eq_fast e)

/-- Explicit `[8,4,4]` weight-4 codeword `(a, b, c, d)` and sign `isNeg` for each of the
    14 Fidkowski–Kitaev quartic terms. -/
def smg_fkCodewords : Fin 14 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) × Bool := fun e =>
  match e.val with
  | 0  => ((⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), false)
  | 1  => ((⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩), false)
  | 2  => ((⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩), false)
  | 3  => ((⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩), false)
  | 4  => ((⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩), true)
  | 5  => ((⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩), true)
  | 6  => ((⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩), false)
  | 7  => ((⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩), false)
  | 8  => ((⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩), false)
  | 9  => ((⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩), false)
  | 10 => ((⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩), false)
  | 11 => ((⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩), false)
  | 12 => ((⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩), true)
  | _  => ((⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩), true)

/-- Fidkowski–Kitaev `Spin(7)` quartic SMG Hamiltonian `H_FK = -sum_{e : Fin 14} C_e`. -/
def smg_fidkowskiKitaevH : Mat 16 16 Int :=
  matNeg (matFinSum smg_fkQuartics)

/-- Explicit integer ground-state vector
    `Omega = [1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]` (`||Omega||^2 = 8`). -/
def smg_fkGroundState : Fin 16 → Int := fun i =>
  match i.val with
  | 0 => 1  | 1 => -1 | 2 => -1 | 3 => -1
  | 4 => -1 | 5 => 1  | 6 => 1  | 7 => 1
  | _ => 0

/-- Exact integer gap-projector matrix `M_gap = 8 * H_FK + 14 * (Omega Omega^T)`. -/
def smg_fkGapMatrix : Mat 16 16 Int :=
  matAdd (matScale 8 smg_fidkowskiKitaevH) (matScale 14 (projKet smg_fkGroundState))

/-- **Exact Symmetry, Parity Conservation, and Pure Quarticity (`smg_fkH_symmetric_and_parity_preserving`)**:
    1. `H_FK` is real symmetric (`T`-even under `T = K`) and commutes with fermion parity `P_8`.
    2. Each of the 14 terms `C_e` is real symmetric, involutive (`C_e^2 = I_16`), commutes with
       `P_8` and with every other `C_{e'}`, and equals `± gamma_a gamma_b gamma_c gamma_d` for
       4 strictly ascending distinct Majorana indices `a < b < c < d`. -/
theorem smg_fkH_symmetric_and_parity_preserving :
    transpose smg_fidkowskiKitaevH = smg_fidkowskiKitaevH ∧
    matMul smg_fidkowskiKitaevH smg_fermionParity =
      matMul smg_fermionParity smg_fidkowskiKitaevH ∧
    (∀ e : Fin 14,
      transpose (smg_fkQuartics e) = smg_fkQuartics e ∧
      matMul (smg_fkQuartics e) (smg_fkQuartics e) = matId 16 ∧
      matMul (smg_fkQuartics e) smg_fermionParity =
        matMul smg_fermionParity (smg_fkQuartics e) ∧
      ∀ e' : Fin 14, matMul (smg_fkQuartics e) (smg_fkQuartics e') =
        matMul (smg_fkQuartics e') (smg_fkQuartics e)) ∧
    (∀ e : Fin 14,
      let ((a, b, c, d), isNeg) := smg_fkCodewords e
      a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
      smg_fkQuartics e = if isNeg then matNeg (smg_quartic4 a b c d) else smg_quartic4 a b c d) := by
  have hQuarticProps : ∀ e : Fin 14,
      transpose (smg_fkQuartics e) = smg_fkQuartics e ∧
      matMul (smg_fkQuartics e) (smg_fkQuartics e) = matId 16 ∧
      matMul (smg_fkQuartics e) smg_fermionParity =
        matMul smg_fermionParity (smg_fkQuartics e) ∧
      ∀ e' : Fin 14, matMul (smg_fkQuartics e) (smg_fkQuartics e') =
        matMul (smg_fkQuartics e') (smg_fkQuartics e) := by
    intro e
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [smg_fkQuartics_eq_signedPerm e]
      apply SmgSignedPerm.transpose_eq_self_of_invol
      have h : ∀ (e : Fin 14) (i : Fin 16),
          (smg_fkQuarticFast e).perm ((smg_fkQuarticFast e).perm i) = i ∧
          (smg_fkQuarticFast e).neg ((smg_fkQuarticFast e).perm i) = (smg_fkQuarticFast e).neg i := by
        decide
      exact h e
    · rw [smg_fkQuartics_eq_signedPerm e, SmgSignedPerm.toMat_mul, ← SmgSignedPerm.toMat_id 16]
      apply SmgSignedPerm.toMat_eq_of_pointwise
      have h : ∀ (e : Fin 14) (i : Fin 16),
          ((smg_fkQuarticFast e).mul (smg_fkQuarticFast e)).perm i = (SmgSignedPerm.id 16).perm i ∧
          ((smg_fkQuarticFast e).mul (smg_fkQuarticFast e)).neg i = (SmgSignedPerm.id 16).neg i := by
        decide
      exact h e
    · rw [smg_fkQuartics_eq_signedPerm e, smg_fermionParity_eq_signedPerm,
          SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
      apply SmgSignedPerm.toMat_eq_of_pointwise
      have h : ∀ (e : Fin 14) (i : Fin 16),
          ((smg_fkQuarticFast e).mul smg_parityPerm).perm i =
            (smg_parityPerm.mul (smg_fkQuarticFast e)).perm i ∧
          ((smg_fkQuarticFast e).mul smg_parityPerm).neg i =
            (smg_parityPerm.mul (smg_fkQuarticFast e)).neg i := by
        decide
      exact h e
    · intro e'
      rw [smg_fkQuartics_eq_signedPerm e, smg_fkQuartics_eq_signedPerm e',
          SmgSignedPerm.toMat_mul, SmgSignedPerm.toMat_mul]
      apply SmgSignedPerm.toMat_eq_of_pointwise
      have h : ∀ (e e' : Fin 14) (i : Fin 16),
          ((smg_fkQuarticFast e).mul (smg_fkQuarticFast e')).perm i =
            ((smg_fkQuarticFast e').mul (smg_fkQuarticFast e)).perm i ∧
          ((smg_fkQuarticFast e).mul (smg_fkQuarticFast e')).neg i =
            ((smg_fkQuarticFast e').mul (smg_fkQuarticFast e)).neg i := by
        decide
      exact h e e'
  refine ⟨?_, ?_, hQuarticProps, ?_⟩
  · funext i j
    simp only [transpose, smg_fidkowskiKitaevH, matNeg, matFinSum]
    exact congrArg Neg.neg (finSum_congr (fun e => congrFun (congrFun (hQuarticProps e).1 i) j))
  · unfold smg_fidkowskiKitaevH
    rw [smg_matMul_neg_left, smg_matMul_neg_right]
    apply congrArg matNeg
    funext i j
    simp only [matMul, matFinSum]
    calc finSum (fun l => finSum (fun e => smg_fkQuartics e i l) * smg_fermionParity l j)
        = finSum (fun l => finSum (fun e => smg_fkQuartics e i l * smg_fermionParity l j)) :=
            finSum_congr (fun l => (finSum_mul_right _ _).symm)
      _ = finSum (fun e => finSum (fun l => smg_fkQuartics e i l * smg_fermionParity l j)) :=
            finSum_comm _
      _ = finSum (fun e => finSum (fun l => smg_fermionParity i l * smg_fkQuartics e l j)) :=
            finSum_congr (fun e => congrFun (congrFun (hQuarticProps e).2.2.1 i) j)
      _ = finSum (fun l => finSum (fun e => smg_fermionParity i l * smg_fkQuartics e l j)) :=
            finSum_comm _
      _ = finSum (fun l => smg_fermionParity i l * finSum (fun e => smg_fkQuartics e l j)) :=
            finSum_congr (fun l => finSum_mul_left _ _)
  · intro e
    have hOrd : ∀ x : Fin 14,
        (smg_fkCodewords x).1.1.val < (smg_fkCodewords x).1.2.1.val ∧
        (smg_fkCodewords x).1.2.1.val < (smg_fkCodewords x).1.2.2.1.val ∧
        (smg_fkCodewords x).1.2.2.1.val < (smg_fkCodewords x).1.2.2.2.val := by decide
    refine ⟨(hOrd e).1, (hOrd e).2.1, (hOrd e).2.2, ?_⟩
    rw [smg_fkQuartics_eq_signedPerm e]
    unfold smg_quartic4
    rw [smg_gammaProd_eq_signedPerm]
    have hEq : ∀ (x : Fin 14) (i : Fin 16),
        let ((a, b, c, d), isNeg) := smg_fkCodewords x
        let Q := if isNeg then (smg_gammaPermProd [a, b, c, d]).negate else smg_gammaPermProd [a, b, c, d]
        (smg_fkQuarticFast x).perm i = Q.perm i ∧ (smg_fkQuarticFast x).neg i = Q.neg i := by
      decide
    let cw := smg_fkCodewords e
    change (smg_fkQuarticFast e).toMat (R := Int) =
      if cw.2 then matNeg ((smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).toMat (R := Int))
      else (smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).toMat (R := Int)
    have hMove : (if cw.2 then matNeg ((smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).toMat (R := Int))
                  else (smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).toMat (R := Int)) =
                 (if cw.2 then (smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).negate
                  else smg_gammaPermProd [cw.1.1, cw.1.2.1, cw.1.2.2.1, cw.1.2.2.2]).toMat (R := Int) := by
      cases cw.2
      · rfl
      · exact (SmgSignedPerm.toMat_negate _).symm
    rw [hMove]
    exact SmgSignedPerm.toMat_eq_of_pointwise (hEq e)

/-- **Exact Integer Rank-1 Projector Identity (`smg_fkH_exact_rank1_projector_form`)**:
    `H_FK = I_16 + P_8 - 2 * (Omega Omega^T)` identically in `Mat 16 16 Int`. -/
theorem smg_fkH_exact_rank1_projector_form :
    smg_fidkowskiKitaevH =
      matSub (matAdd (matId 16) smg_fermionParity) (matScale 2 (projKet smg_fkGroundState)) := by
  have hLHS : smg_fidkowskiKitaevH = matNeg (matFinSum (fun e => (smg_fkQuarticFast e).toMat (R := Int))) := by
    unfold smg_fidkowskiKitaevH matFinSum matNeg
    funext i j
    exact congrArg Neg.neg (finSum_congr (fun e => congrFun (congrFun (smg_fkQuartics_eq_signedPerm e) i) j))
  rw [hLHS, smg_fermionParity_eq_signedPerm]
  funext i j
  have hcheck : ∀ i j : Fin 16,
      matNeg (matFinSum (fun e => (smg_fkQuarticFast e).toMat (R := Int))) i j =
        matSub (matAdd (matId 16) (smg_parityPerm.toMat (R := Int)))
               (matScale 2 (projKet smg_fkGroundState)) i j := by
    decide
  exact hcheck i j

/-- **Exact Ground-State Eigenvalue `-14` and Stabilizer Certification (`smg_fkH_exact_ground_state`)**:
    `H_FK Omega = (-14) * Omega`, `||Omega||^2 = 8`, `P_8 Omega = Omega`, and every single one of
    the 14 `[8,4,4]` quartic stabilizers fixes `Omega` (`C_e Omega = Omega`). -/
theorem smg_fkH_exact_ground_state :
    btf_matVec smg_fidkowskiKitaevH smg_fkGroundState =
      (fun i => (-14 : Int) * smg_fkGroundState i) ∧
    btf_vecNormSq smg_fkGroundState = 8 ∧
    btf_matVec smg_fermionParity smg_fkGroundState = smg_fkGroundState ∧
    (∀ e : Fin 14, btf_matVec (smg_fkQuartics e) smg_fkGroundState = smg_fkGroundState) := by
  have hNorm : btf_vecNormSq smg_fkGroundState = 8 := by decide
  have hPar : btf_matVec smg_fermionParity smg_fkGroundState = smg_fkGroundState := by
    rw [smg_fermionParity_eq_signedPerm, SmgSignedPerm.matVec_eq]
    funext i; revert i; decide
  have hStab : ∀ e : Fin 14, btf_matVec (smg_fkQuartics e) smg_fkGroundState = smg_fkGroundState := by
    intro e
    rw [smg_fkQuartics_eq_signedPerm e, SmgSignedPerm.matVec_eq]
    funext i; revert e i; decide
  refine ⟨?_, hNorm, hPar, hStab⟩
  rw [smg_fkH_exact_rank1_projector_form]
  funext i
  rw [btf_matVec_sub, btf_matVec_add, btf_matVec_id, hPar, btf_matVec_scale, smg_matVec_projKet]
  change (smg_fkGroundState i + smg_fkGroundState i) -
      2 * (btf_vecNormSq smg_fkGroundState * smg_fkGroundState i) = (-14 : Int) * smg_fkGroundState i
  rw [hNorm]
  poly_ring_r

/-- **Exact Polynomial Idempotent Gap Identity (`smg_fkH_idempotent_gap_identity`)**:
    For `M_gap = 8 * H_FK + 14 * (Omega Omega^T)`:
    1. `M_gap = 8 * (I_16 + P_8) - 2 * (Omega Omega^T)`.
    2. `M_gap^T = M_gap` and `M_gap^2 = 16 * M_gap` identically over `Int` (and lifted to any
       `CommRingOps R`). -/
theorem smg_fkH_idempotent_gap_identity :
    smg_fkGapMatrix =
      matSub (matScale 8 (matAdd (matId 16) smg_fermionParity))
             (matScale 2 (projKet smg_fkGroundState)) ∧
    transpose smg_fkGapMatrix = smg_fkGapMatrix ∧
    matMul smg_fkGapMatrix smg_fkGapMatrix = matScale 16 smg_fkGapMatrix := by
  have hForm : smg_fkGapMatrix =
      matSub (matScale 8 (matAdd (matId 16) smg_fermionParity))
             (matScale 2 (projKet smg_fkGroundState)) := by
    unfold smg_fkGapMatrix
    rw [smg_fkH_exact_rank1_projector_form]
    funext i j
    simp only [matAdd, matSub, matScale]
    generalize (matId 16 : Mat 16 16 Int) i j = iv
    generalize smg_fermionParity i j = pv
    generalize projKet smg_fkGroundState i j = ov
    poly_ring_r
  have hSym : transpose smg_fkGapMatrix = smg_fkGapMatrix := by
    rw [hForm]
    funext i j
    have hP := congrFun (congrFun smg_fermionParity_eq_Z_kron_I8.2.1 i) j
    have hI := congrFun (congrFun (transpose_matId (n := 16) (R := Int)) i) j
    simp only [transpose, matSub, matScale, matAdd, projKet, outerKet] at hP hI ⊢
    rw [hI, hP]
    generalize (matId 16 : Mat 16 16 Int) i j = iv
    generalize smg_fermionParity i j = pv
    generalize smg_fkGroundState i = oi
    generalize smg_fkGroundState j = oj
    poly_ring_r
  refine ⟨hForm, hSym, ?_⟩
  let Pplus : Mat 16 16 Int := matAdd (matId 16) smg_fermionParity
  have hPplusSym : transpose Pplus = Pplus := by
    funext i j
    have hP := congrFun (congrFun smg_fermionParity_eq_Z_kron_I8.2.1 i) j
    have hI := congrFun (congrFun (transpose_matId (n := 16) (R := Int)) i) j
    simp only [Pplus, transpose, matAdd] at hP hI ⊢
    rw [hI, hP]
  have hPplusSq : matMul Pplus Pplus = matScale 2 Pplus := by
    simp only [Pplus, matMul_add_left, matMul_add_right, matMul_id_left, matMul_id_right,
      smg_fermionParity_eq_Z_kron_I8.2.2.1]
    funext i j; simp only [matAdd, matScale]
    generalize (matId 16 : Mat 16 16 Int) i j = iv
    generalize smg_fermionParity i j = pv
    poly_ring_r
  have hPplusOm : btf_matVec Pplus smg_fkGroundState = fun i => 2 * smg_fkGroundState i := by
    funext i
    simp only [Pplus, btf_matVec_add, btf_matVec_id, smg_fkH_exact_ground_state.2.2.1]
    poly_ring_r
  have hPplusProj : matMul Pplus (projKet smg_fkGroundState) = matScale 2 (projKet smg_fkGroundState) := by
    rw [smg_matMul_projKet_left, hPplusOm]
    funext i j; simp only [outerKet, projKet, matScale]; poly_ring_r
  have hProjPplus : matMul (projKet smg_fkGroundState) Pplus = matScale 2 (projKet smg_fkGroundState) := by
    rw [smg_matMul_projKet_right, hPplusSym, hPplusOm]
    funext i j; simp only [outerKet, projKet, matScale]; poly_ring_r
  have hProjSq : matMul (projKet smg_fkGroundState) (projKet smg_fkGroundState) =
      matScale 8 (projKet smg_fkGroundState) := by
    rw [smg_matMul_projKet_projKet, smg_fkH_exact_ground_state.2.1]
  rw [hForm]
  change matMul (matSub (matScale 8 Pplus) (matScale 2 (projKet smg_fkGroundState)))
                (matSub (matScale 8 Pplus) (matScale 2 (projKet smg_fkGroundState))) =
         matScale 16 (matSub (matScale 8 Pplus) (matScale 2 (projKet smg_fkGroundState)))
  rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matMul_scale_left, matMul_scale_right, hPplusSq,
      matMul_scale_left, matMul_scale_right, hPplusProj,
      matMul_scale_left, matMul_scale_right, hProjPplus,
      matMul_scale_left, matMul_scale_right, hProjSq]
  funext i j
  simp only [matSub, matScale]
  generalize Pplus i j = ppv
  generalize projKet smg_fkGroundState i j = ov
  poly_ring_r

/-- **Universal Variational Spectral Gap and Strict 1D Ground-State Uniqueness
    (`smg_fkH_unique_gapped_ground_state`)**:
    Over any `LinearOrderedCommRing R`, with `H_R = smg_castMat smg_fidkowskiKitaevH`,
    `Omega_R = smg_castVec smg_fkGroundState`, `M_R = smg_castMat smg_fkGapMatrix`, and
    `P_R = smg_castMat smg_fermionParity`, for every vector `psi : Fin 16 → R`:
    1. `16 * (8 * <psi, H_R psi> + 14 * <Omega_R, psi>^2) = ||M_R psi||^2 >= 0`.
    2. `8 * <psi, (H_R + 14 I_16) psi> >= 14 * (8 * ||psi||^2 - <Omega_R, psi>^2)`.
    3. Whenever `<Omega_R, psi> = 0`, `<psi, H_R psi> >= 0` (strict gap `Delta E = 14` above `-14`).
    4. Whenever `P_R psi = psi` and `<Omega_R, psi> = 0`, `<psi, H_R psi> = 2 * ||psi||^2`
       (exact even-parity spectral gap `Delta E_even = 16`).
    5. Strict 1D non-degeneracy: if `H_R psi = (-14) * psi`, then `8 * psi = <Omega_R, psi> * Omega_R`. -/
theorem smg_fkH_unique_gapped_ground_state {R : Type} [LinearOrderedCommRing R] (psi : Fin 16 → R) :
    let HR : Mat 16 16 R := smg_castMat smg_fidkowskiKitaevH
    let OmR : Fin 16 → R := smg_castVec smg_fkGroundState
    let MR : Mat 16 16 R := smg_castMat smg_fkGapMatrix
    let PR : Mat 16 16 R := smg_castMat smg_fermionParity
    (natCast 16 * (natCast 8 * btf_quadForm HR psi +
        natCast 14 * (btf_vecInner OmR psi * btf_vecInner OmR psi)) =
      btf_vecNormSq (btf_matVec MR psi) ∧
     le 0 (natCast 8 * btf_quadForm HR psi +
        natCast 14 * (btf_vecInner OmR psi * btf_vecInner OmR psi))) ∧
    le (natCast 14 * (natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi))
       (natCast 8 * btf_quadForm (matAdd HR (matScale (natCast 14) (matId 16))) psi) ∧
    (btf_vecInner OmR psi = 0 → le 0 (btf_quadForm HR psi)) ∧
    (btf_matVec PR psi = psi → btf_vecInner OmR psi = 0 →
      btf_quadForm HR psi = natCast 2 * btf_vecNormSq psi) ∧
    (btf_matVec HR psi = (fun i => -(natCast 14) * psi i) →
      ∀ i : Fin 16, natCast 8 * psi i = btf_vecInner OmR psi * OmR i) := by
  intro HR OmR MR PR
  have hMR_def : MR = matAdd (matScale (natCast 8) HR) (matScale (natCast 14) (projKet OmR)) := by
    show smg_castMat smg_fkGapMatrix = _
    unfold smg_fkGapMatrix
    rw [smg_castMat_add, smg_castMat_scale, smg_castMat_scale, smg_castMat_projKet]
    rfl
  have hMR_sym : transpose MR = MR := by
    show transpose (smg_castMat smg_fkGapMatrix) = smg_castMat smg_fkGapMatrix
    rw [← smg_castMat_transpose, smg_fkH_idempotent_gap_identity.2.1]
  have hMR_sq : matMul MR MR = matScale (natCast 16) MR := by
    show matMul (smg_castMat smg_fkGapMatrix) (smg_castMat smg_fkGapMatrix) = _
    rw [← smg_castMat_mul, smg_fkH_idempotent_gap_identity.2.2, smg_castMat_scale]
    rfl
  have hMR_quad : btf_quadForm MR psi =
      natCast 8 * btf_quadForm HR psi +
        natCast 14 * (btf_vecInner OmR psi * btf_vecInner OmR psi) := by
    rw [hMR_def, btf_quadForm_add, btf_quadForm_scale, btf_quadForm_scale, smg_quadForm_projKet]
  have hMR_sos : natCast 16 * btf_quadForm MR psi = btf_vecNormSq (btf_matVec MR psi) := by
    calc natCast 16 * btf_quadForm MR psi
        = btf_quadForm (matScale (natCast 16) MR) psi := (btf_quadForm_scale _ MR psi).symm
      _ = btf_quadForm (matMul MR MR) psi := by rw [hMR_sq]
      _ = btf_quadForm (matMul (transpose MR) MR) psi := by rw [hMR_sym]
      _ = btf_vecNormSq (btf_matVec MR psi) := btf_quadForm_transpose_mul MR psi
  have hMR_nn : le 0 (btf_quadForm MR psi) :=
    smg_quadForm_nonneg_of_symm_scaled_idemp (c := 16) (by decide) MR hMR_sym hMR_sq psi
  have hGapEq : natCast 8 * btf_quadForm (matAdd HR (matScale (natCast 14) (matId 16))) psi =
      btf_quadForm MR psi +
        natCast 14 * (natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi) := by
    rw [btf_quadForm_add, btf_quadForm_scale, btf_quadForm_id, hMR_quad]
    poly_ring_r
  have hGapLe : le (natCast 14 * (natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi))
      (natCast 8 * btf_quadForm (matAdd HR (matScale (natCast 14) (matId 16))) psi) := by
    rw [hGapEq, le_iff_sub_nonneg_bp]
    have hsub : btf_quadForm MR psi +
        natCast 14 * (natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi) -
        natCast 14 * (natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi) =
        btf_quadForm MR psi := by poly_ring_r
    rw [hsub]
    exact hMR_nn
  refine ⟨⟨hMR_quad ▸ hMR_sos, hMR_quad ▸ hMR_nn⟩, hGapLe, ?_, ?_, ?_⟩
  · intro hOrth
    have hnn := hMR_quad ▸ hMR_nn
    rw [hOrth, mul_zero, mul_zero, add_zero] at hnn
    apply le_of_mul_le_mul_pos_left_bp (natCast_pos_bp (n := 8) (by decide))
    rwa [mul_zero]
  · intro hPar hOrth
    have hHRform : HR = matSub (matAdd (matId 16) PR) (matScale (natCast 2) (projKet OmR)) := by
      show smg_castMat smg_fidkowskiKitaevH = _
      rw [smg_fkH_exact_rank1_projector_form, smg_castMat_sub, smg_castMat_add,
          smg_castMat_id, smg_castMat_scale, smg_castMat_projKet]
      rfl
    rw [hHRform, btf_quadForm_sub, btf_quadForm_add, btf_quadForm_id, btf_quadForm_scale,
        smg_quadForm_projKet, hOrth]
    unfold btf_quadForm
    rw [hPar]
    change (btf_vecNormSq psi + btf_vecNormSq psi) - natCast 2 * (0 * 0) = natCast 2 * btf_vecNormSq psi
    rw [natCast_two_eq_one_add_one]
    poly_ring_r
  · intro hEig
    let QR : Mat 16 16 R := matSub (matScale (natCast 8) (matId 16)) (projKet OmR)
    have hOmNorm : btf_vecNormSq OmR = natCast 8 := by
      rw [← smg_castVec_normSq, smg_fkH_exact_ground_state.2.1]; rfl
    have hQR_sym : transpose QR = QR := by
      funext i j
      have hI := congrFun (congrFun (transpose_matId (n := 16) (R := R)) i) j
      simp only [QR, transpose, matSub, matScale, projKet, outerKet] at hI ⊢
      rw [hI]; poly_ring_r
    have hQR_sq : matMul QR QR = matScale (natCast 8) QR := by
      simp only [QR, matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
        matMul_id_left, matMul_id_right, smg_matMul_projKet_projKet, hOmNorm]
      funext i j; simp only [matSub, matScale]; poly_ring_r
    have hQR_quad : btf_quadForm QR psi =
        natCast 8 * btf_vecNormSq psi - btf_vecInner OmR psi * btf_vecInner OmR psi := by
      rw [btf_quadForm_sub, btf_quadForm_scale, btf_quadForm_id, smg_quadForm_projKet]
    have hQR_sos : natCast 8 * btf_quadForm QR psi = btf_vecNormSq (btf_matVec QR psi) := by
      calc natCast 8 * btf_quadForm QR psi
          = btf_quadForm (matScale (natCast 8) QR) psi := (btf_quadForm_scale _ QR psi).symm
        _ = btf_quadForm (matMul QR QR) psi := by rw [hQR_sq]
        _ = btf_quadForm (matMul (transpose QR) QR) psi := by rw [hQR_sym]
        _ = btf_vecNormSq (btf_matVec QR psi) := btf_quadForm_transpose_mul QR psi
    have hShiftZero : btf_quadForm (matAdd HR (matScale (natCast 14) (matId 16))) psi = 0 := by
      unfold btf_quadForm
      rw [btf_matVec_add, btf_matVec_scale, btf_matVec_id, hEig]
      have hz : (fun i : Fin 16 => -(natCast 14) * psi i + natCast 14 * psi i) = fun _ => 0 := by
        funext i; poly_ring_r
      rw [hz]
      exact finSum_eq_zero (fun i => mul_zero _)
    have hLe0 : le (natCast 14 * btf_quadForm QR psi) 0 := by
      rw [hQR_quad]
      have h := hGapLe
      rw [hShiftZero, mul_zero] at h
      exact h
    have hGe0 : le 0 (natCast 14 * btf_quadForm QR psi) :=
      mul_nonneg (natCast_nonneg_bp 14)
        (smg_quadForm_nonneg_of_symm_scaled_idemp (c := 8) (by decide) QR hQR_sym hQR_sq psi)
    have h14Q0 : natCast 14 * btf_quadForm QR psi = 0 := smg_le_antisymm hLe0 hGe0
    have hQ0 : btf_quadForm QR psi = 0 :=
      smg_eq_zero_of_natCast_mul_eq_zero (k := 14) (by decide) h14Q0
    have hNorm0 : btf_vecNormSq (btf_matVec QR psi) = 0 := by
      rw [← hQR_sos, hQ0, mul_zero]
    have hAll0 := (smg_vecNormSq_eq_zero_iff (btf_matVec QR psi)).mp hNorm0
    intro i
    have hi := hAll0 i
    simp only [QR, btf_matVec_sub, btf_matVec_scale, btf_matVec_id, smg_matVec_projKet] at hi
    exact (sub_eq_zero_iff _ _).mp hi

/-- **Zero Single-Majorana Expectations (`smg_fkGroundState_zero_single_majorana`)**:
    Over any `CommRingOps R`, `<Omega, gamma_a Omega> = 0` for all `a : Fin 8`. -/
theorem smg_fkGroundState_zero_single_majorana {R : Type} [CommRingOps R] (a : Fin 8) :
    btf_vecInner (smg_castVec smg_fkGroundState : Fin 16 → R)
      (btf_matVec (smg_castMat (smg_gamma a)) (smg_castVec smg_fkGroundState)) = 0 := by
  rw [← smg_castVec_matVec, ← smg_castVec_inner]
  have hInt : ∀ a : Fin 8,
      btf_vecInner smg_fkGroundState (btf_matVec (smg_gamma a) smg_fkGroundState) = 0 := by
    intro a
    rw [smg_gamma_eq_signedPerm a]
    revert a
    decide
  rw [hInt a, intCast_zero]

/-- **Zero Quadratic Bilinear Mass Condensates (`smg_fkGroundState_zero_bilinear_condensates`)**:
    Over any `CommRingOps R`, in the gapped ground state `Omega = smg_fkGroundState`,
    every single one of the 28 Hermitian quadratic mass expectations `<Omega | i gamma_a gamma_b | Omega>`
    (and real expectations `<Omega, gamma_a gamma_b Omega>`) vanishes identically. -/
theorem smg_fkGroundState_zero_bilinear_condensates {R : Type} [CommRingOps R]
    (a b : Fin 8) (hne : a ≠ b) :
    let OmR : Fin 16 → R := smg_castVec smg_fkGroundState
    let OmC : Fin 16 → ComplexPair R := smg_ofRealVec OmR
    let BabR : Mat 16 16 R := smg_castMat (matMul (smg_gamma a) (smg_gamma b))
    btf_vecInner OmR (btf_matVec BabR OmR) = 0 ∧
    cInner OmC (cMatVec (matScale smg_iUnit (smg_ofRealMat BabR)) OmC) = 0 := by
  intro OmR OmC BabR
  have hInt : ∀ a b : Fin 8, a ≠ b →
      btf_vecInner smg_fkGroundState
        (btf_matVec (matMul (smg_gamma a) (smg_gamma b)) smg_fkGroundState) = 0 := by
    intro a b hne
    rw [smg_gamma_eq_signedPerm a, smg_gamma_eq_signedPerm b, SmgSignedPerm.toMat_mul]
    revert a b hne
    decide
  have hReal : btf_vecInner OmR (btf_matVec BabR OmR) = 0 := by
    show btf_vecInner (smg_castVec smg_fkGroundState)
      (btf_matVec (smg_castMat (matMul (smg_gamma a) (smg_gamma b))) (smg_castVec smg_fkGroundState)) = 0
    rw [← smg_castVec_matVec, ← smg_castVec_inner, hInt a b hne, intCast_zero]
  refine ⟨hReal, ?_⟩
  change cInner (smg_ofRealVec OmR)
    (cMatVec (matScale smg_iUnit (smg_ofRealMat BabR)) (smg_ofRealVec OmR)) = 0
  rw [smg_cMatVec_scale, cInner_scale_right, smg_cMatVec_ofReal, smg_cInner_ofReal,
      hReal, ofReal_zero, mul_zero]

end SmgFidkowskiKitaev

/-! ### Part 4: Two-Octet (`16`-Majorana / `16`-Weyl) Mirror Gapping Welded to `SM16` -/

section SmgTwoOctetAndSM16

open CommRingOps ComplexPair LinearOrderedCommRing

/-- Two-octet tensor-sum SMG Hamiltonian `H_16 = H_FK ⊗ I_16 + I_16 ⊗ H_FK` on `Fin (16 * 16)`. -/
def smg_H16 {R : Type} [CommRingOps R] : Mat (16 * 16) (16 * 16) R :=
  matAdd (matKron (smg_castMat smg_fidkowskiKitaevH) (matId 16))
         (matKron (matId 16) (smg_castMat smg_fidkowskiKitaevH))

/-- Product ground state `Omega_16 = Omega ⊗ Omega` on `Fin (16 * 16)` (`||Omega_16||^2 = 64`). -/
def smg_Omega16 {R : Type} [CommRingOps R] : Fin (16 * 16) → R :=
  vecKron (smg_castVec smg_fkGroundState) (smg_castVec smg_fkGroundState)

/-- First-octet Majorana operator `a_j = gamma_j ⊗ I_16` on `Fin (16 * 16)`. -/
def smg_majorana16_A {R : Type} [CommRingOps R] (a : Fin 8) : Mat (16 * 16) (16 * 16) R :=
  matKron (smg_castMat (smg_gamma a)) (matId 16)

/-- Second-octet graded Majorana operator `b_k = P_8 ⊗ gamma_k` on `Fin (16 * 16)`. -/
def smg_majorana16_B {R : Type} [CommRingOps R] (b : Fin 8) : Mat (16 * 16) (16 * 16) R :=
  matKron (smg_castMat smg_fermionParity) (smg_castMat (smg_gamma b))

/-- Exact `Cl_{16,0}` Clifford algebra relations for the 16 graded Majorana operators
    `smg_majorana16_A`, `smg_majorana16_B` on `Fin (16 * 16)` over any `CommRingOps R`. -/
theorem smg_majorana16_clifford_relations {R : Type} [CommRingOps R] :
    (∀ a : Fin 8, transpose (smg_majorana16_A (R := R) a) = smg_majorana16_A a ∧
      matMul (smg_majorana16_A (R := R) a) (smg_majorana16_A a) = matId (16 * 16)) ∧
    (∀ b : Fin 8, transpose (smg_majorana16_B (R := R) b) = smg_majorana16_B b ∧
      matMul (smg_majorana16_B (R := R) b) (smg_majorana16_B b) = matId (16 * 16)) ∧
    (∀ a b : Fin 8,
      matAdd (matMul (smg_majorana16_A (R := R) a) (smg_majorana16_B b))
             (matMul (smg_majorana16_B (R := R) b) (smg_majorana16_A a)) =
        matZero (16 * 16) (16 * 16)) := by
  have hP8sym : transpose (smg_castMat smg_fermionParity : Mat 16 16 R) = smg_castMat smg_fermionParity := by
    rw [← smg_castMat_transpose, smg_fermionParity_eq_Z_kron_I8.2.1]
  have hP8sq : matMul (smg_castMat smg_fermionParity : Mat 16 16 R) (smg_castMat smg_fermionParity) = matId 16 := by
    rw [← smg_castMat_mul, smg_fermionParity_eq_Z_kron_I8.2.2.1, smg_castMat_id]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_⟩
    · unfold smg_majorana16_A
      rw [transpose_matKron, transpose_matId, (smg_gamma_clifford_relations_ring (R := R)).1 a]
    · unfold smg_majorana16_A
      rw [matKron_mul, matMul_id_left, (smg_gamma_clifford_relations_ring (R := R)).2.1 a, matKron_id]
  · intro b
    refine ⟨?_, ?_⟩
    · unfold smg_majorana16_B
      rw [transpose_matKron, hP8sym, (smg_gamma_clifford_relations_ring (R := R)).1 b]
    · unfold smg_majorana16_B
      rw [matKron_mul, hP8sq, (smg_gamma_clifford_relations_ring (R := R)).2.1 b, matKron_id]
  · intro a b
    unfold smg_majorana16_A smg_majorana16_B
    rw [matKron_mul, matKron_mul, matMul_id_left, matMul_id_right, ← smg_matKron_add_left,
        ← smg_castMat_mul, ← smg_castMat_mul, ← smg_castMat_add]
    have hanti : matAdd (matMul (smg_gamma a) smg_fermionParity)
                        (matMul smg_fermionParity (smg_gamma a)) = matZero 16 16 := by
      rw [btf_matAdd_comm]
      exact smg_fermionParity_eq_Z_kron_I8.2.2.2 a
    rw [hanti, smg_castMat_zero, smg_matKron_zero_left]

/-- **Two-Octet (`16`-Majorana / `16`-Weyl) Mirror Gapping & `SM16` Synchronization Theorem
    (`smg_chiral_16mode_mirror_gapping_and_sm16_weld`)**:
    Over any `LinearOrderedCommRing R`:
    1. Exact ground state: `H_16 Omega_16 = (-28) * Omega_16` and `||Omega_16||^2 = 64`.
    2. Exact variational spectral gap `Delta E = 14 > 0` above `E_0 = -28` and strict 1D uniqueness:
       for every `Psi : Fin (16 * 16) → R`:
       - `14 * (64 * ||Psi||^2 - <Omega_16, Psi>^2) <= 64 * <Psi, (H_16 + 28 I) Psi>`,
       - `<Omega_16, Psi> = 0 -> 14 * ||Psi||^2 <= <Psi, (H_16 + 28 I) Psi>`,
       - `H_16 Psi = (-28) * Psi -> 64 * Psi = <Omega_16, Psi> * Omega_16`.
    3. Exact vanishing of all intra-block (`A-A`, `B-B`) and inter-block (`A-B`, both ungraded
       `gamma_a ⊗ gamma_b` and graded `a_a * b_b`) bilinear mass condensates on `Omega_16`
       (both real quadratic forms and Hermitian `i * bilinear` expectations over `ComplexPair R`).
    4. Synchronized perturbative + non-perturbative `16`-Weyl `SM16` threshold:
       `SM15` has `15` Weyl fermions (`U(1)_{B-L}^3 = -27 ≠ 0`, `15 % 16 ≠ 0`, `15 % 8 ≠ 0`),
       whereas extending `SM15` by `btf_smNeutralSinglet q` yields `16` Weyl fermions (`16 % 16 = 0`)
       and simultaneously cancels `Grav^2(B-L) = 0`, `U(1)_{B-L}^3 = 0`, and `N_Weyl % 16 = 0`
       iff `q = 3` (`SM16 = SM15 + nu_R^c`). -/
theorem smg_chiral_16mode_mirror_gapping_and_sm16_weld {R : Type} [LinearOrderedCommRing R] :
    (btf_matVec (smg_H16 (R := R)) smg_Omega16 = (fun idx => -(natCast 28) * smg_Omega16 idx) ∧
     btf_vecNormSq (smg_Omega16 (R := R)) = natCast 64) ∧
    (∀ Psi : Fin (16 * 16) → R,
      le (natCast 14 * (natCast 64 * btf_vecNormSq Psi -
            btf_vecInner (smg_Omega16 (R := R)) Psi * btf_vecInner smg_Omega16 Psi))
         (natCast 64 * btf_quadForm (matAdd smg_H16 (matScale (natCast 28) (matId (16 * 16)))) Psi) ∧
      (btf_vecInner (smg_Omega16 (R := R)) Psi = 0 →
        le (natCast 14 * btf_vecNormSq Psi)
           (btf_quadForm (matAdd smg_H16 (matScale (natCast 28) (matId (16 * 16)))) Psi)) ∧
      (btf_matVec (smg_H16 (R := R)) Psi = (fun idx => -(natCast 28) * Psi idx) →
        ∀ idx : Fin (16 * 16), natCast 64 * Psi idx = btf_vecInner smg_Omega16 Psi * smg_Omega16 idx)) ∧
    ((∀ a b : Fin 8,
        let B_ungr : Mat (16 * 16) (16 * 16) R :=
          matMul (matKron (smg_castMat (smg_gamma a)) (matId 16))
                 (matKron (matId 16) (smg_castMat (smg_gamma b)))
        let B_grad : Mat (16 * 16) (16 * 16) R :=
          matMul (smg_majorana16_A a) (smg_majorana16_B b)
        btf_quadForm B_ungr smg_Omega16 = 0 ∧
        btf_quadForm B_grad smg_Omega16 = 0 ∧
        cInner (smg_ofRealVec (smg_Omega16 (R := R)))
          (cMatVec (matScale smg_iUnit (smg_ofRealMat B_grad)) (smg_ofRealVec smg_Omega16)) = 0) ∧
     (∀ a b : Fin 8, a ≠ b →
        let BA : Mat (16 * 16) (16 * 16) R :=
          matMul (smg_majorana16_A a) (smg_majorana16_A b)
        let BB : Mat (16 * 16) (16 * 16) R :=
          matMul (smg_majorana16_B a) (smg_majorana16_B b)
        btf_quadForm BA smg_Omega16 = 0 ∧
        btf_quadForm BB smg_Omega16 = 0 ∧
        cInner (smg_ofRealVec (smg_Omega16 (R := R)))
          (cMatVec (matScale smg_iUnit (smg_ofRealMat BA)) (smg_ofRealVec smg_Omega16)) = 0 ∧
        cInner (smg_ofRealVec (smg_Omega16 (R := R)))
          (cMatVec (matScale smg_iUnit (smg_ofRealMat BB)) (smg_ofRealVec smg_Omega16)) = 0)) ∧
    (btf_weylCount btf_sm15Reps = 15 ∧
     btf_cubicAnomaly btf_sm15Reps (fun m => m.bl3) = -27 ∧
     btf_weylCount btf_sm15Reps % 16 ≠ 0 ∧
     btf_weylCount btf_sm15Reps % 8 ≠ 0 ∧
     btf_weylCount btf_sm16Reps = 16 ∧
     btf_weylCount btf_sm16Reps % 16 = 0 ∧
     ∀ q : Int,
       let ext := btf_sm15Reps ++ [btf_smNeutralSinglet q]
       btf_weylCount ext = 16 ∧
       ((btf_gravAnomaly ext (fun m => m.bl3) = 0 ∧
         btf_cubicAnomaly ext (fun m => m.bl3) = 0 ∧
         btf_weylCount ext % 16 = 0) ↔ q = 3)) := by
  let HR : Mat 16 16 R := smg_castMat smg_fidkowskiKitaevH
  let OmR : Fin 16 → R := smg_castVec smg_fkGroundState
  let MR : Mat 16 16 R := smg_castMat smg_fkGapMatrix
  let PR : Mat 16 16 R := smg_castMat smg_fermionParity
  let QR : Mat 16 16 R := matSub (matScale (natCast 8) (matId 16)) (projKet OmR)
  have hOmNorm : btf_vecNormSq OmR = natCast 8 := by
    rw [← smg_castVec_normSq, smg_fkH_exact_ground_state.2.1]; rfl
  have hHR_Om : btf_matVec HR OmR = fun i => -(natCast 14) * OmR i := by
    show btf_matVec (smg_castMat smg_fidkowskiKitaevH) (smg_castVec smg_fkGroundState) = _
    rw [← smg_castVec_matVec, smg_fkH_exact_ground_state.1]
    funext i
    simp only [smg_castVec, intCast_mul, intCast_neg]
    rfl
  have hPR_Om : btf_matVec PR OmR = OmR := by
    show btf_matVec (smg_castMat smg_fermionParity) (smg_castVec smg_fkGroundState) = _
    rw [← smg_castVec_matVec, smg_fkH_exact_ground_state.2.2.1]
  have hMR_def : MR = matAdd (matScale (natCast 8) HR) (matScale (natCast 14) (projKet OmR)) := by
    show smg_castMat smg_fkGapMatrix = _
    unfold smg_fkGapMatrix
    rw [smg_castMat_add, smg_castMat_scale, smg_castMat_scale, smg_castMat_projKet]; rfl
  have hMR_sym : transpose MR = MR := by
    show transpose (smg_castMat smg_fkGapMatrix) = smg_castMat smg_fkGapMatrix
    rw [← smg_castMat_transpose, smg_fkH_idempotent_gap_identity.2.1]
  have hMR_sq : matMul MR MR = matScale (natCast 16) MR := by
    show matMul (smg_castMat smg_fkGapMatrix) (smg_castMat smg_fkGapMatrix) = _
    rw [← smg_castMat_mul, smg_fkH_idempotent_gap_identity.2.2, smg_castMat_scale]; rfl
  have hQR_sym : transpose QR = QR := by
    funext i j
    have hI := congrFun (congrFun (transpose_matId (n := 16) (R := R)) i) j
    simp only [QR, transpose, matSub, matScale, projKet, outerKet] at hI ⊢
    rw [hI]; poly_ring_r
  have hQR_sq : matMul QR QR = matScale (natCast 8) QR := by
    simp only [QR, matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
      matMul_id_left, matMul_id_right, smg_matMul_projKet_projKet, hOmNorm]
    funext i j; simp only [matSub, matScale]
    generalize (matId 16 (R := R)) i j = iv; generalize projKet OmR i j = pv; poly_ring_r
  have h8Shift : matScale (natCast 8) (matAdd HR (matScale (natCast 14) (matId 16))) =
      matAdd MR (matScale (natCast 14) QR) := by
    rw [hMR_def]
    funext i j; simp only [QR, matAdd, matSub, matScale]
    generalize HR i j = hv; generalize (matId 16 (R := R)) i j = iv; generalize projKet OmR i j = pv; poly_ring_r
  -- Exact two-octet sum-of-squares matrix identity on Fin (16 * 16):
  -- 64 * (H_16 + 28 * I) = 8*(M_gap ⊗ I) + 8*(I ⊗ M_gap) + 14*(Q ⊗ Q) + 14*(64 I - Omega_16 Omega_16^T)
  let R16 : Mat (16 * 16) (16 * 16) R :=
    matSub (matScale (natCast 64) (matId (16 * 16))) (projKet (smg_Omega16 (R := R)))
  have h64Id : matScale (natCast 64) (matAdd (smg_H16 (R := R)) (matScale (natCast 28) (matId (16 * 16)))) =
      matAdd (matAdd (matScale (natCast 8) (matKron MR (matId 16)))
                     (matScale (natCast 8) (matKron (matId 16) MR)))
             (matAdd (matScale (natCast 14) (matKron QR QR))
                     (matScale (natCast 14) R16)) := by
    have hIdSplit : matId (16 * 16) (R := R) = matKron (matId 16) (matId 16) := (matKron_id 16 16).symm
    have h8I : matScale (natCast 8) (matId 16 (R := R)) = matAdd QR (projKet OmR) := by
      funext i j; simp only [QR, matAdd, matSub, matScale]; poly_ring_r
    have hProj16 : projKet (smg_Omega16 (R := R)) = matKron (projKet OmR) (projKet OmR) :=
      (matKron_projKet OmR OmR).symm
    have hLHS : matScale (natCast 64) (matAdd (smg_H16 (R := R)) (matScale (natCast 28) (matId (16 * 16)))) =
        matAdd (matKron (matScale (natCast 8) (matAdd HR (matScale (natCast 14) (matId 16))))
                        (matScale (natCast 8) (matId 16)))
               (matKron (matScale (natCast 8) (matId 16))
                        (matScale (natCast 8) (matAdd HR (matScale (natCast 14) (matId 16))))) := by
      rw [smg_matKron_scale_left, smg_matKron_scale_right, smg_matKron_scale_left, smg_matKron_scale_right,
          smg_matKron_add_left, smg_matKron_add_right, smg_matKron_scale_left, smg_matKron_scale_right,
          matKron_id]
      unfold smg_H16
      funext r c; simp only [matAdd, matScale]; poly_ring_r
    rw [hLHS, h8Shift]
    have hA : matKron (matAdd MR (matScale (natCast 14) QR)) (matScale (natCast 8) (matId 16)) =
        matAdd (matScale (natCast 8) (matKron MR (matId 16)))
               (matScale (natCast 14) (matKron QR (matAdd QR (projKet OmR)))) := by
      rw [smg_matKron_add_left, smg_matKron_scale_right, smg_matKron_scale_left, h8I]
    have hB : matKron (matScale (natCast 8) (matId 16)) (matAdd MR (matScale (natCast 14) QR)) =
        matAdd (matScale (natCast 8) (matKron (matId 16) MR))
               (matScale (natCast 14) (matKron (matAdd QR (projKet OmR)) QR)) := by
      rw [smg_matKron_add_right, smg_matKron_scale_left, smg_matKron_scale_right, h8I]
    have hR16eq : R16 = matAdd (matAdd (matKron QR QR) (matKron QR (projKet OmR)))
                               (matKron (projKet OmR) QR) := by
      have h64 : matScale (natCast 64) (matId (16 * 16) (R := R)) =
          matKron (matAdd QR (projKet OmR)) (matAdd QR (projKet OmR)) := by
        rw [← h8I, smg_matKron_scale_left, smg_matKron_scale_right, matKron_id]
        funext r c; simp only [matScale]; poly_ring_r
      simp only [R16, h64, hProj16, smg_matKron_add_left, smg_matKron_add_right]
      funext r c; simp only [matAdd, matSub]; poly_ring_r
    rw [hA, hB, hR16eq, smg_matKron_add_right, smg_matKron_add_left]
    funext r c; simp only [matAdd, matScale]; poly_ring_r
  -- Verify symmetry and scaled idempotence of the four SOS summands
  have hMI_sym : transpose (matKron MR (matId 16)) = matKron MR (matId 16) := by
    rw [transpose_matKron, hMR_sym, transpose_matId]
  have hMI_sq : matMul (matKron MR (matId 16)) (matKron MR (matId 16)) =
      matScale (natCast 16) (matKron MR (matId 16)) := by
    rw [matKron_mul, hMR_sq, matMul_id_left, smg_matKron_scale_left]
  have hIM_sym : transpose (matKron (matId 16) MR) = matKron (matId 16) MR := by
    rw [transpose_matKron, transpose_matId, hMR_sym]
  have hIM_sq : matMul (matKron (matId 16) MR) (matKron (matId 16) MR) =
      matScale (natCast 16) (matKron (matId 16) MR) := by
    rw [matKron_mul, matMul_id_left, hMR_sq, smg_matKron_scale_right]
  have hQQ_sym : transpose (matKron QR QR) = matKron QR QR := by
    rw [transpose_matKron, hQR_sym]
  have hQQ_sq : matMul (matKron QR QR) (matKron QR QR) = matScale (natCast 64) (matKron QR QR) := by
    rw [matKron_mul, hQR_sq, smg_matKron_scale_left, smg_matKron_scale_right]
    funext r c; simp only [matScale]; poly_ring_r
  have hOm16Norm : btf_vecNormSq (smg_Omega16 (R := R)) = natCast 64 := by
    unfold btf_vecNormSq smg_Omega16
    rw [smg_btf_vecInner_vecKron]
    change btf_vecNormSq OmR * btf_vecNormSq OmR = natCast 64
    rw [hOmNorm]; poly_ring_r
  have hR16_sym : transpose R16 = R16 := by
    funext r c
    have hI := congrFun (congrFun (transpose_matId (n := 16 * 16) (R := R)) r) c
    simp only [R16, transpose, matSub, matScale, projKet, outerKet] at hI ⊢
    rw [hI]; poly_ring_r
  have hR16_sq : matMul R16 R16 = matScale (natCast 64) R16 := by
    simp only [R16, matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
      matMul_id_left, matMul_id_right, smg_matMul_projKet_projKet, hOm16Norm]
    funext r c; simp only [matSub, matScale]
    generalize (matId (16 * 16) (R := R)) r c = iv; generalize projKet (smg_Omega16 (R := R)) r c = pv; poly_ring_r
  refine ⟨⟨?_, hOm16Norm⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Part 1: H_16 Omega_16 = (-28) * Omega_16
    unfold smg_H16 smg_Omega16
    rw [btf_matVec_add, smg_btf_matVec_matKron, smg_btf_matVec_matKron, btf_matVec_id]
    change (fun idx => vecKron (btf_matVec HR OmR) OmR idx + vecKron OmR (btf_matVec HR OmR) idx) =
      (fun idx => -(natCast 28) * vecKron OmR OmR idx)
    rw [hHR_Om]
    funext idx
    simp only [vecKron]
    poly_ring_r
  · -- Part 2: Universal variational gap & strict 1D uniqueness
    intro Psi
    have h64Quad : natCast 64 *
        btf_quadForm (matAdd (smg_H16 (R := R)) (matScale (natCast 28) (matId (16 * 16)))) Psi =
        (natCast 8 * btf_quadForm (matKron MR (matId 16)) Psi +
         natCast 8 * btf_quadForm (matKron (matId 16) MR) Psi) +
        (natCast 14 * btf_quadForm (matKron QR QR) Psi +
         natCast 14 * btf_quadForm R16 Psi) := by
      rw [← btf_quadForm_scale, h64Id, btf_quadForm_add, btf_quadForm_add, btf_quadForm_add,
          btf_quadForm_scale, btf_quadForm_scale, btf_quadForm_scale, btf_quadForm_scale]
    have hExtraNN : le 0
        ((natCast 8 * btf_quadForm (matKron MR (matId 16)) Psi +
          natCast 8 * btf_quadForm (matKron (matId 16) MR) Psi) +
         natCast 14 * btf_quadForm (matKron QR QR) Psi) :=
      add_nonneg
        (add_nonneg
          (mul_nonneg (natCast_nonneg_bp 8)
            (smg_quadForm_nonneg_of_symm_scaled_idemp (c := 16) (by decide) _ hMI_sym hMI_sq Psi))
          (mul_nonneg (natCast_nonneg_bp 8)
            (smg_quadForm_nonneg_of_symm_scaled_idemp (c := 16) (by decide) _ hIM_sym hIM_sq Psi)))
        (mul_nonneg (natCast_nonneg_bp 14)
          (smg_quadForm_nonneg_of_symm_scaled_idemp (c := 64) (by decide) _ hQQ_sym hQQ_sq Psi))
    have hR16Quad : btf_quadForm R16 Psi =
        natCast 64 * btf_vecNormSq Psi -
          btf_vecInner (smg_Omega16 (R := R)) Psi * btf_vecInner smg_Omega16 Psi := by
      rw [btf_quadForm_sub, btf_quadForm_scale, btf_quadForm_id, smg_quadForm_projKet]
    have hGapMain : le (natCast 14 * (natCast 64 * btf_vecNormSq Psi -
            btf_vecInner (smg_Omega16 (R := R)) Psi * btf_vecInner smg_Omega16 Psi))
          (natCast 64 * btf_quadForm (matAdd (smg_H16 (R := R)) (matScale (natCast 28) (matId (16 * 16)))) Psi) := by
      rw [← hR16Quad, h64Quad, le_iff_sub_nonneg_bp]
      have hsub : ((natCast 8 * btf_quadForm (matKron MR (matId 16)) Psi +
                    natCast 8 * btf_quadForm (matKron (matId 16) MR) Psi) +
                   (natCast 14 * btf_quadForm (matKron QR QR) Psi +
                    natCast 14 * btf_quadForm R16 Psi)) -
                  natCast 14 * btf_quadForm R16 Psi =
                  (natCast 8 * btf_quadForm (matKron MR (matId 16)) Psi +
                   natCast 8 * btf_quadForm (matKron (matId 16) MR) Psi) +
                  natCast 14 * btf_quadForm (matKron QR QR) Psi := by poly_ring_r
      rw [hsub]
      exact hExtraNN
    refine ⟨hGapMain, ?_, ?_⟩
    · intro hOrth
      have h1 := hGapMain
      rw [hOrth, mul_zero, sub_zero] at h1
      have h2 : natCast 14 * (natCast 64 * btf_vecNormSq Psi) =
          natCast 64 * (natCast 14 * btf_vecNormSq Psi) := by poly_ring_r
      rw [h2] at h1
      exact le_of_mul_le_mul_pos_left_bp (natCast_pos_bp (n := 64) (by decide)) h1
    · intro hEig
      have hShift0 : btf_quadForm (matAdd (smg_H16 (R := R)) (matScale (natCast 28) (matId (16 * 16)))) Psi = 0 := by
        unfold btf_quadForm
        rw [btf_matVec_add, btf_matVec_scale, btf_matVec_id, hEig]
        have hz : (fun idx : Fin (16 * 16) => -(natCast 28) * Psi idx + natCast 28 * Psi idx) = fun _ => 0 := by
          funext idx; poly_ring_r
        rw [hz]
        exact finSum_eq_zero (fun _ => mul_zero _)
      have hLe0 : le (natCast 14 * btf_quadForm R16 Psi) 0 := by
        rw [hR16Quad]
        have h := hGapMain
        rw [hShift0, mul_zero] at h
        exact h
      have hGe0 : le 0 (natCast 14 * btf_quadForm R16 Psi) :=
        mul_nonneg (natCast_nonneg_bp 14)
          (smg_quadForm_nonneg_of_symm_scaled_idemp (c := 64) (by decide) R16 hR16_sym hR16_sq Psi)
      have hR16z : btf_quadForm R16 Psi = 0 :=
        smg_eq_zero_of_natCast_mul_eq_zero (k := 14) (by decide) (smg_le_antisymm hLe0 hGe0)
      have hNorm0 : btf_vecNormSq (btf_matVec R16 Psi) = 0 := by
        have hSos : natCast 64 * btf_quadForm R16 Psi = btf_vecNormSq (btf_matVec R16 Psi) := by
          calc natCast 64 * btf_quadForm R16 Psi
              = btf_quadForm (matScale (natCast 64) R16) Psi := (btf_quadForm_scale _ R16 Psi).symm
            _ = btf_quadForm (matMul R16 R16) Psi := by rw [hR16_sq]
            _ = btf_quadForm (matMul (transpose R16) R16) Psi := by rw [hR16_sym]
            _ = btf_vecNormSq (btf_matVec R16 Psi) := btf_quadForm_transpose_mul R16 Psi
        rw [← hSos, hR16z, mul_zero]
      have hAll0 := (smg_vecNormSq_eq_zero_iff (btf_matVec R16 Psi)).mp hNorm0
      intro idx
      have hi := hAll0 idx
      simp only [R16, btf_matVec_sub, btf_matVec_scale, btf_matVec_id, smg_matVec_projKet] at hi
      exact (sub_eq_zero_iff _ _).mp hi
  · -- Part 3A: Inter-block condensates vanish on Omega_16
    intro a b B_ungr B_grad
    have hUngrEq : B_ungr = matKron (smg_castMat (smg_gamma a)) (smg_castMat (smg_gamma b)) := by
      simp only [B_ungr, matKron_mul, matMul_id_left, matMul_id_right]
    have hGradEq : B_grad =
        matKron (matMul (smg_castMat (smg_gamma a)) PR) (smg_castMat (smg_gamma b)) := by
      simp only [B_grad, smg_majorana16_A, smg_majorana16_B, matKron_mul, matMul_id_left, PR]
    have hSingleA : btf_quadForm (smg_castMat (smg_gamma a) : Mat 16 16 R) OmR = 0 :=
      smg_fkGroundState_zero_single_majorana a
    have hSingleB : btf_quadForm (smg_castMat (smg_gamma b) : Mat 16 16 R) OmR = 0 :=
      smg_fkGroundState_zero_single_majorana b
    have hU0 : btf_quadForm B_ungr (smg_Omega16 (R := R)) = 0 := by
      rw [hUngrEq]
      unfold smg_Omega16
      rw [smg_btf_quadForm_matKron]
      change btf_quadForm (smg_castMat (smg_gamma a)) OmR *
             btf_quadForm (smg_castMat (smg_gamma b)) OmR = 0
      rw [hSingleA, zero_mul]
    have hG0 : btf_quadForm B_grad (smg_Omega16 (R := R)) = 0 := by
      rw [hGradEq]
      unfold smg_Omega16
      rw [smg_btf_quadForm_matKron]
      change btf_quadForm (matMul (smg_castMat (smg_gamma a)) PR) OmR *
             btf_quadForm (smg_castMat (smg_gamma b)) OmR = 0
      rw [hSingleB, mul_zero]
    refine ⟨hU0, hG0, ?_⟩
    rw [smg_cMatVec_scale, cInner_scale_right, smg_cMatVec_ofReal, smg_cInner_ofReal]
    change smg_iUnit * ofReal (btf_quadForm B_grad smg_Omega16) = 0
    rw [hG0, ofReal_zero, mul_zero]
  · -- Part 3B: Intra-block condensates vanish on Omega_16
    intro a b hne BA BB
    have hP8sq : matMul PR PR = matId 16 := by
      show matMul (smg_castMat smg_fermionParity) (smg_castMat smg_fermionParity) = matId 16
      rw [← smg_castMat_mul, smg_fermionParity_eq_Z_kron_I8.2.2.1, smg_castMat_id]
    have hBAeq : BA = matKron (smg_castMat (matMul (smg_gamma a) (smg_gamma b))) (matId 16) := by
      simp only [BA, smg_majorana16_A, matKron_mul, matMul_id_left, smg_castMat_mul]
    have hBBeq : BB = matKron (matId 16) (smg_castMat (matMul (smg_gamma a) (smg_gamma b))) := by
      simp only [BB, smg_majorana16_B, matKron_mul, smg_castMat_mul]
      change matKron (matMul PR PR) _ = _
      rw [hP8sq]
    have hBil0 : btf_quadForm (smg_castMat (matMul (smg_gamma a) (smg_gamma b)) : Mat 16 16 R) OmR = 0 :=
      (smg_fkGroundState_zero_bilinear_condensates (R := R) a b hne).1
    have hBA0 : btf_quadForm BA (smg_Omega16 (R := R)) = 0 := by
      rw [hBAeq]; unfold smg_Omega16; rw [smg_btf_quadForm_matKron]
      change btf_quadForm (smg_castMat (matMul (smg_gamma a) (smg_gamma b))) OmR *
             btf_quadForm (matId 16) OmR = 0
      rw [hBil0, zero_mul]
    have hBB0 : btf_quadForm BB (smg_Omega16 (R := R)) = 0 := by
      rw [hBBeq]; unfold smg_Omega16; rw [smg_btf_quadForm_matKron]
      change btf_quadForm (matId 16) OmR *
             btf_quadForm (smg_castMat (matMul (smg_gamma a) (smg_gamma b))) OmR = 0
      rw [hBil0, mul_zero]
    refine ⟨hBA0, hBB0, ?_, ?_⟩
    · rw [smg_cMatVec_scale, cInner_scale_right, smg_cMatVec_ofReal, smg_cInner_ofReal]
      change smg_iUnit * ofReal (btf_quadForm BA smg_Omega16) = 0
      rw [hBA0, ofReal_zero, mul_zero]
    · rw [smg_cMatVec_scale, cInner_scale_right, smg_cMatVec_ofReal, smg_cInner_ofReal]
      change smg_iUnit * ofReal (btf_quadForm BB smg_Omega16) = 0
      rw [hBB0, ofReal_zero, mul_zero]
  · -- Part 4: Synchronized SM15 vs. SM16 = SM15 + nu_R^c anomaly & mod-16 Weyl threshold weld
    have h15 : btf_weylCount btf_sm15Reps = 15 := btf_sm15_all_hypercharge_anomalies_vanish.1
    have h16 : btf_weylCount btf_sm16Reps = 16 := btf_sm16_nuR_cancels_all_anomalies.1
    refine ⟨h15, btf_sm15_bl_grav_and_cubic_anomalous.2.2.1,
            by rw [h15]; decide, by rw [h15]; decide, h16, by rw [h16]; decide, ?_⟩
    intro q ext
    have hWeylExt : btf_weylCount ext = 16 := by
      unfold ext btf_weylCount
      rw [btf_repSum_append]
      change btf_weylCount btf_sm15Reps +
        btf_repSum [btf_smNeutralSinglet q] (fun m => m.mult) = 16
      rw [h15]
      simp [btf_repSum, btf_smNeutralSinglet, BtfWeylMultiplet.mult]
    have hUniq := btf_unique_singlet_completing_sm16 q
    refine ⟨hWeylExt, ?_⟩
    constructor
    · rintro ⟨hGrav, _, _⟩
      exact hUniq.2.2.1.mp hGrav
    · intro hq
      exact ⟨hUniq.2.2.1.mpr hq, hUniq.2.2.2.1.mpr hq, by rw [hWeylExt]; decide⟩

end SmgTwoOctetAndSM16

end PvPCore
