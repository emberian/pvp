/-
  PvPCore/ComplexPair.lean
  Constructive Gaussian/complex quadratic extension `R[i]` represented as pairs `(re, im)`
  over any `CommRingOps R`, together with Hermitian inner products, matrix adjoints,
  unitary matrices, Frobenius norms, and constructive Cauchy-Schwarz over any
  `LinearOrderedCommRing R`.
-/

import PvPCore.FinProd

namespace PvPCore

/-- Exact Gaussian / complex extension `R[i]` represented as pairs `(re, im)` over `R`. -/
structure ComplexPair (R : Type) where
  re : R
  im : R
  deriving Repr

namespace ComplexPair

@[ext] theorem ext {R : Type} {z w : ComplexPair R} (hre : z.re = w.re) (him : z.im = w.im) :
    z = w := by
  cases z; cases w; cases hre; cases him; rfl

instance {R : Type} [DecidableEq R] : DecidableEq (ComplexPair R) := fun z w =>
  if hr : z.re = w.re then
    if hi : z.im = w.im then isTrue (ext hr hi) else isFalse (fun e => hi (congrArg im e))
  else isFalse (fun e => hr (congrArg re e))

section Ring

open CommRingOps

variable {R : Type} [CommRingOps R]

instance : Zero (ComplexPair R) := ⟨⟨0, 0⟩⟩
instance : One (ComplexPair R) := ⟨⟨1, 0⟩⟩
instance : Add (ComplexPair R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (ComplexPair R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (ComplexPair R) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (ComplexPair R) :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : ComplexPair R).re = 0 := rfl
@[simp] theorem zero_im : (0 : ComplexPair R).im = 0 := rfl
@[simp] theorem one_re : (1 : ComplexPair R).re = 1 := rfl
@[simp] theorem one_im : (1 : ComplexPair R).im = 0 := rfl
@[simp] theorem add_re (z w : ComplexPair R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ComplexPair R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : ComplexPair R) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : ComplexPair R) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : ComplexPair R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : ComplexPair R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : ComplexPair R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : ComplexPair R) : (z * w).im = z.re * w.im + z.im * w.re := rfl

instance : CommRingOps (ComplexPair R) where
  add_comm _ _ := by ext_ring
  add_assoc _ _ _ := by ext_ring
  zero_add _ := by ext_ring
  add_neg _ := by ext_ring
  sub_eq_add_neg _ _ := by ext_ring
  mul_comm _ _ := by ext_ring
  mul_assoc _ _ _ := by ext_ring
  one_mul _ := by ext_ring
  left_distrib _ _ _ := by ext_ring

def conj (z : ComplexPair R) : ComplexPair R := ⟨z.re, -z.im⟩
def normSq (z : ComplexPair R) : R := z.re * z.re + z.im * z.im
def ofReal (r : R) : ComplexPair R := ⟨r, 0⟩

@[simp] theorem conj_re (z : ComplexPair R) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : ComplexPair R) : (conj z).im = -z.im := rfl
@[simp] theorem ofReal_re (r : R) : (ofReal r).re = r := rfl
@[simp] theorem ofReal_im (r : R) : (ofReal r).im = 0 := rfl

theorem ofReal_injective {a b : R} (h : ofReal a = ofReal b) : a = b := congrArg ComplexPair.re h
theorem ofReal_zero : ofReal (0 : R) = 0 := rfl
theorem ofReal_one : ofReal (1 : R) = 1 := rfl
theorem ofReal_add (a b : R) : ofReal (a + b) = ofReal a + ofReal b := by ext_ring
theorem ofReal_sub (a b : R) : ofReal (a - b) = ofReal a - ofReal b := by ext_ring
theorem ofReal_mul (a b : R) : ofReal (a * b) = ofReal a * ofReal b := by ext_ring

theorem ofReal_natCast (n : Nat) : ofReal (natCast n : R) = (natCast n : ComplexPair R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show ofReal (natCast n + 1) = (natCast n : ComplexPair R) + 1
      rw [ofReal_add, ih]; rfl

theorem ofReal_finSum : ∀ {n : Nat} (f : Fin n → R),
    ofReal (finSum f) = finSum (fun i => ofReal (f i))
  | 0, _ => rfl
  | _ + 1, _ => by simp only [finSum]; rw [ofReal_add, ofReal_finSum]

theorem conj_zero : conj (0 : ComplexPair R) = 0 := by ext_ring
theorem conj_one : conj (1 : ComplexPair R) = 1 := by ext_ring
theorem conj_conj (z : ComplexPair R) : conj (conj z) = z := by ext_ring
theorem conj_ofReal (r : R) : conj (ofReal r) = ofReal r := by ext_ring
theorem conj_add (z w : ComplexPair R) : conj (z + w) = conj z + conj w := by ext_ring
theorem conj_sub (z w : ComplexPair R) : conj (z - w) = conj z - conj w := by ext_ring
theorem conj_mul (z w : ComplexPair R) : conj (z * w) = conj z * conj w := by ext_ring

theorem conj_finSum : ∀ {n : Nat} (f : Fin n → ComplexPair R),
    conj (finSum f) = finSum (fun i => conj (f i))
  | 0, _ => by ext <;> simp [finSum] <;> poly_ring_r
  | _ + 1, _ => by simp only [finSum]; rw [conj_add, conj_finSum]

theorem re_finSum : ∀ {n : Nat} (f : Fin n → ComplexPair R),
    (finSum f).re = finSum (fun i : Fin n => (f i).re)
  | 0, _ => rfl
  | _ + 1, _ => by simp only [finSum, add_re, re_finSum]

theorem mul_conj (z : ComplexPair R) : z * conj z = ofReal (normSq z) := by
  ext <;> simp [normSq] <;> poly_ring_r

theorem conj_mul_self (z : ComplexPair R) : conj z * z = ofReal (normSq z) := by
  rw [mul_comm, mul_conj]

theorem normSq_mul (z w : ComplexPair R) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]; poly_ring_r

theorem normSq_ofReal (r : R) : normSq (ofReal r) = r * r := by
  simp only [normSq, ofReal_re, ofReal_im]; poly_ring_r

end Ring

end ComplexPair

/-! ### Hermitian Inner Products, Matrix Adjoints, & Unitary Matrices -/

section HermitianAlgebra

open CommRingOps ComplexPair

/-- Imaginary unit `i = (0, 1) ∈ ComplexPair R`. -/
def cImag {R : Type} [CommRingOps R] : ComplexPair R := ⟨0, 1⟩

@[simp] theorem cImag_re {R : Type} [CommRingOps R] : (cImag : ComplexPair R).re = 0 := rfl
@[simp] theorem cImag_im {R : Type} [CommRingOps R] : (cImag : ComplexPair R).im = 1 := rfl

/-- Complex sign `(-1)^b ∈ ComplexPair R`. -/
def cSign {R : Type} [CommRingOps R] (b : Bool) : ComplexPair R := if b then -1 else 1

/-- Complex Frobenius norm squared `‖A‖_F² = ∑_{i, j} |A_{i,j}|²`. -/
def cFrobNormSq {R : Type} [CommRingOps R] {m n : Nat} (A : Mat m n (ComplexPair R)) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin n => ComplexPair.normSq (A i j)))

/-- Sesquilinear Hermitian inner product `⟨u | v⟩ = ∑_i conj(u_i) * v_i`. -/
def cInner {R : Type} [CommRingOps R] {D : Nat} (u v : Fin D → ComplexPair R) : ComplexPair R :=
  finSum (fun i => conj (u i) * v i)

/-- Squared Hermitian norm `‖u‖² = ∑_i |u_i|²`. -/
def cNormSq {R : Type} [CommRingOps R] {D : Nat} (u : Fin D → ComplexPair R) : R :=
  finSum (fun i => normSq (u i))

/-- Square complex matrix-vector product `(U v)_i = ∑_j U_{i,j} v_j`. -/
def cMatVec {R : Type} [CommRingOps R] {D : Nat}
    (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) : Fin D → ComplexPair R :=
  fun i => finSum (fun j => U i j * v j)

/-- Hermitian conjugate transpose `U†`. -/
def cAdjoint {R : Type} [CommRingOps R] {m n : Nat}
    (U : Mat m n (ComplexPair R)) : Mat n m (ComplexPair R) :=
  fun i j => conj (U j i)

/-- Sesquilinear quadratic form `⟨u | U | v⟩`. -/
def cQuadForm {R : Type} [CommRingOps R] {D : Nat}
    (u : Fin D → ComplexPair R) (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    ComplexPair R :=
  cInner u (cMatVec U v)

/-- Unitarity predicate `U† U = I ∧ U U† = I`. -/
def IsUnitaryMat {R : Type} [CommRingOps R] {D : Nat} (U : Mat D D (ComplexPair R)) : Prop :=
  matMul (cAdjoint U) U = matId D ∧ matMul U (cAdjoint U) = matId D

section BasicHermitianProps

variable {R : Type} [CommRingOps R]

theorem cImag_sq : (cImag : ComplexPair R) * cImag = -1 := by ext_ring

theorem conj_cImag : conj (cImag : ComplexPair R) = -cImag := by ext_ring

theorem normSq_cImag : normSq (cImag : ComplexPair R) = 1 := by
  simp only [normSq, cImag_re, cImag_im]; poly_ring_r

@[simp] theorem cSign_false : (cSign false : ComplexPair R) = 1 := rfl
@[simp] theorem cSign_true : (cSign true : ComplexPair R) = -1 := rfl

theorem cSign_xor (a b : Bool) : (cSign (Bool.xor a b) : ComplexPair R) = cSign a * cSign b := by
  cases a <;> cases b <;> simp [cSign] <;> poly_ring_r

theorem cSign_sq (b : Bool) : (cSign b : ComplexPair R) * cSign b = 1 := by
  rw [← cSign_xor, Bool.xor_self]; rfl

theorem cSign_conj (b : Bool) : conj (cSign b : ComplexPair R) = cSign b := by
  cases b <;> simp only [cSign, ↓reduceIte, Bool.false_eq_true] <;> ext_ring

theorem cSign_normSq (b : Bool) : normSq (cSign b : ComplexPair R) = 1 := by
  cases b <;>
    simp only [cSign, normSq, ↓reduceIte, Bool.false_eq_true, neg_re, neg_im, one_re, one_im] <;>
    poly_ring_r

theorem cAdjoint_cAdjoint {m n : Nat} (A : Mat m n (ComplexPair R)) :
    cAdjoint (cAdjoint A) = A :=
  funext (fun i => funext (fun j => conj_conj (A i j)))

theorem cAdjoint_matId (D : Nat) :
    cAdjoint (matId D : Mat D D (ComplexPair R)) = matId D := by
  funext i j; simp only [cAdjoint, matId]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact conj_one
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]; exact conj_zero

theorem cAdjoint_matAdd {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matAdd A B) = matAdd (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_add (A j i) (B j i)))

theorem cAdjoint_matSub {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matSub A B) = matSub (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_sub (A j i) (B j i)))

theorem cAdjoint_matScale {m n : Nat} (α : ComplexPair R) (A : Mat m n (ComplexPair R)) :
    cAdjoint (matScale α A) = matScale (conj α) (cAdjoint A) :=
  funext (fun i => funext (fun j => conj_mul α (A j i)))

theorem cAdjoint_matMul {m k n : Nat}
    (A : Mat m k (ComplexPair R)) (B : Mat k n (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j; simp only [cAdjoint, matMul]
  rw [conj_finSum]
  exact finSum_congr (fun l => by rw [conj_mul, mul_comm])

theorem cAdjoint_rectMatKron {mA nA mB nB : Nat}
    (A : Mat mA nA (ComplexPair R)) (B : Mat mB nB (ComplexPair R)) :
    cAdjoint (rectMatKron A B) = rectMatKron (cAdjoint A) (cAdjoint B) := by
  apply mat_prod_ext; intro i r j s
  simp only [cAdjoint, rectMatKron_encode, conj_mul]

theorem isUnitaryMat_id (D : Nat) : IsUnitaryMat (matId D : Mat D D (ComplexPair R)) := by
  unfold IsUnitaryMat; rw [cAdjoint_matId]; exact ⟨matMul_id_left _, matMul_id_left _⟩

theorem isUnitaryMat_cAdjoint {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) : IsUnitaryMat (cAdjoint U) := by
  unfold IsUnitaryMat; rw [cAdjoint_cAdjoint]; exact ⟨hU.2, hU.1⟩

theorem isUnitaryMat_mul {D : Nat} {A B : Mat D D (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc (cAdjoint A) A B, hA.1, matMul_id_left, hB.1]
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A), hB.2,
      matMul_id_left, hA.2]

theorem isUnitaryMat_rectMatKron {m n : Nat}
    {A : Mat m m (ComplexPair R)} {B : Mat n n (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (rectMatKron A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_rectMatKron, rectMatKron_mul, hA.1, hB.1, rectMatKron_id]
  · rw [cAdjoint_rectMatKron, rectMatKron_mul, hA.2, hB.2, rectMatKron_id]

theorem cInner_zero_left {D : Nat} (v : Fin D → ComplexPair R) :
    cInner (fun _ => 0) v = 0 :=
  finSum_eq_zero (fun _ => by rw [conj_zero, zero_mul])

theorem cInner_zero_right {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u (fun _ => 0) = 0 :=
  finSum_eq_zero (fun _ => mul_zero _)

theorem cInner_add_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i + v i) w = cInner u w + cInner v w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun _ => by rw [conj_add, right_distrib])

theorem cInner_add_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i + w i) = cInner u v + cInner u w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun _ => left_distrib _ _ _)

theorem cInner_sub_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i - v i) w = cInner u w - cInner v w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun _ => by rw [conj_sub, sub_mul])

theorem cInner_sub_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i - w i) = cInner u v - cInner u w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun _ => mul_sub _ _ _)

theorem conj_cInner {D : Nat} (u v : Fin D → ComplexPair R) : conj (cInner u v) = cInner v u := by
  unfold cInner; rw [conj_finSum]
  exact finSum_congr (fun _ => by rw [conj_mul, conj_conj, mul_comm])

theorem cInner_self_eq_ofReal_cNormSq {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u u = ofReal (cNormSq u) := by
  unfold cInner cNormSq; rw [ofReal_finSum]; exact finSum_congr (fun i => conj_mul_self (u i))

theorem cInner_scale_left {D : Nat} (α : ComplexPair R) (u v : Fin D → ComplexPair R) :
    cInner (fun i => α * u i) v = conj α * cInner u v := by
  unfold cInner; rw [← finSum_mul_left]
  exact finSum_congr (fun _ => by rw [conj_mul]; poly_ring_r)

theorem cInner_scale_right {D : Nat} (u v : Fin D → ComplexPair R) (α : ComplexPair R) :
    cInner u (fun i => α * v i) = α * cInner u v := by
  unfold cInner; rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)

theorem cNormSq_scale {D : Nat} (α : ComplexPair R) (v : Fin D → ComplexPair R) :
    cNormSq (fun i => α * v i) = normSq α * cNormSq v := by
  unfold cNormSq; rw [← finSum_mul_left]; exact finSum_congr (fun i => normSq_mul α (v i))

theorem cMatVec_zero {D : Nat} (A : Mat D D (ComplexPair R)) :
    cMatVec A (fun _ : Fin D => (0 : ComplexPair R)) = fun _ => 0 := by
  funext i; unfold cMatVec; exact finSum_eq_zero (fun _ => mul_zero _)

theorem cMatVec_id {D : Nat} (v : Fin D → ComplexPair R) :
    cMatVec (matId D : Mat D D (ComplexPair R)) v = v := by
  funext i; unfold cMatVec matId
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

theorem cMatVec_add {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i + v i) = fun i => cMatVec A u i + cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_add]
  exact finSum_congr (fun _ => left_distrib _ _ _)

theorem cMatVec_sub {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i - v i) = fun i => cMatVec A u i - cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_sub]
  exact finSum_congr (fun _ => mul_sub _ _ _)

theorem cMatVec_scale {D : Nat} (A : Mat D D (ComplexPair R))
    (α : ComplexPair R) (v : Fin D → ComplexPair R) :
    cMatVec A (fun i => α * v i) = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_mul_left]
  exact finSum_congr (fun _ => mul_left_comm _ _ _)

theorem cMatVec_add_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matAdd A B) v = fun i => cMatVec A v i + cMatVec B v i := by
  funext i; unfold cMatVec matAdd; rw [← finSum_add]
  exact finSum_congr (fun _ => right_distrib _ _ _)

theorem cMatVec_sub_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matSub A B) v = fun i => cMatVec A v i - cMatVec B v i := by
  funext i; unfold cMatVec matSub; rw [← finSum_sub]
  exact finSum_congr (fun _ => sub_mul _ _ _)

theorem cMatVec_scale_mat {D : Nat} (α : ComplexPair R) (A : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matScale α A) v = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec matScale; rw [← finSum_mul_left]
  exact finSum_congr (fun _ => mul_assoc _ _ _)

theorem cMatVec_matMul {D : Nat} (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i; unfold cMatVec matMul
  calc finSum (fun k => finSum (fun l => A i l * B l k) * v k)
      = finSum (fun k => finSum (fun l => A i l * (B l k * v k))) :=
        finSum_congr (fun _ => by rw [← finSum_mul_right]; exact finSum_congr (fun _ => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * v k))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * v k)) :=
        finSum_congr (fun _ => finSum_mul_left _ _)

theorem cMatVec_stdKet {D : Nat} (A : Mat D D (ComplexPair R)) (j : Fin D) :
    cMatVec A (basisVec j) = fun i => A i j := by
  funext i; unfold cMatVec basisVec
  rw [finSum_eq_single j (fun l hl => by simp [hl, mul_zero])]
  simp [mul_one]

theorem cQuadForm_eq_adjoint_left {D : Nat} (u : Fin D → ComplexPair R)
    (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cQuadForm u U v = cInner (cMatVec (cAdjoint U) u) v := by
  unfold cQuadForm cInner cMatVec cAdjoint
  calc finSum (fun i => conj (u i) * finSum (fun j => U i j * v j))
      = finSum (fun i => finSum (fun j => conj (u i) * (U i j * v j))) :=
          finSum_congr (fun _ => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun i => conj (u i) * (U i j * v j))) := finSum_comm _
    _ = finSum (fun j => conj (finSum (fun i => conj (U i j) * u i)) * v j) := by
          refine finSum_congr (fun _ => ?_); rw [conj_finSum, ← finSum_mul_right]
          exact finSum_congr (fun _ => by rw [conj_mul, conj_conj]; poly_ring_r)

theorem cInner_cMatVec_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (u v : Fin D → ComplexPair R) :
    cInner (cMatVec U u) (cMatVec U v) = cInner u v := by
  calc cInner (cMatVec U u) (cMatVec U v)
      = cInner (cMatVec (cAdjoint U) (cMatVec U u)) v := cQuadForm_eq_adjoint_left _ U v
    _ = cInner u v := by rw [← cMatVec_matMul, hU.1, cMatVec_id]

theorem cNormSq_cMatVec_of_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (v : Fin D → ComplexPair R) : cNormSq (cMatVec U v) = cNormSq v := by
  apply ofReal_injective; rw [← cInner_self_eq_ofReal_cNormSq, ← cInner_self_eq_ofReal_cNormSq]
  exact cInner_cMatVec_unitary hU v v

theorem cNormSq_cMatVec_adjoint_of_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (u : Fin D → ComplexPair R) :
    cNormSq (cMatVec (cAdjoint U) u) = cNormSq u :=
  cNormSq_cMatVec_of_unitary (isUnitaryMat_cAdjoint hU) u

end BasicHermitianProps

section OrderedHermitianProps

open LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem normSq_nonneg (z : ComplexPair R) : le 0 (normSq z) :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem normSq_eq_zero_iff (z : ComplexPair R) : normSq z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun h => by rw [h]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]⟩
  rcases lt_trichotomy z.re 0 with hre | hre | hre
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im) (mul_self_pos (ne_of_lt hre))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)
  · rcases lt_trichotomy z.im 0 with him | him | him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re) (mul_self_pos (ne_of_lt him))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
    · exact ComplexPair.ext hre him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re)
        (mul_self_pos (fun e => ne_of_lt him e.symm))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im)
      (mul_self_pos (fun e => ne_of_lt hre e.symm))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)

theorem ComplexPair.mul_eq_zero {z w : ComplexPair R} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have hn : normSq (z * w) = 0 := (normSq_eq_zero_iff _).mpr h
  rw [normSq_mul] at hn
  rcases LinearOrderedCommRing.mul_eq_zero hn with hz | hw
  · exact Or.inl ((normSq_eq_zero_iff z).mp hz)
  · exact Or.inr ((normSq_eq_zero_iff w).mp hw)

theorem cNormSq_nonneg {D : Nat} (u : Fin D → ComplexPair R) : le 0 (cNormSq u) :=
  finSum_nonneg (fun i => normSq_nonneg (u i))

theorem cNormSq_eq_zero_iff {D : Nat} (u : Fin D → ComplexPair R) :
    cNormSq u = 0 ↔ ∀ i : Fin D, u i = 0 := by
  unfold cNormSq
  induction D with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ D ih =>
      simp only [finSum]
      have h1 : le 0 (finSum (fun i : Fin D => normSq (u i.castSucc))) :=
        finSum_nonneg (fun i => normSq_nonneg _)
      have h2 : le 0 (normSq (u (Fin.last D))) := normSq_nonneg _
      refine ⟨fun hz i => ?_, fun hall => ?_⟩
      · have hlast0 : normSq (u (Fin.last D)) = 0 := by
          rcases h2 with hpos | heq
          · exact absurd (hz ▸ add_pos_of_nonneg_of_pos h1 hpos) (lt_irrefl 0)
          · exact heq.symm
        have hinit0 : finSum (fun j : Fin D => normSq (u j.castSucc)) = 0 := by
          rw [hlast0, add_zero] at hz; exact hz
        refine Fin.lastCases ((normSq_eq_zero_iff _).mp hlast0) ?_ i
        intro j; exact (ih (fun k => u k.castSucc)).mp hinit0 j
      · rw [(ih (fun k => u k.castSucc)).mpr (fun k => hall k.castSucc),
            (normSq_eq_zero_iff _).mpr (hall (Fin.last D)), add_zero]

/-- General division-free Cauchy-Schwarz inequality `|⟨u | v⟩|² ≤ ‖u‖² · ‖v‖²` over any
    `LinearOrderedCommRing R` (`100%` Choice-free). -/
theorem cInner_normSq_le_mul_cNormSq {D : Nat} (u v : Fin D → ComplexPair R) :
    le (normSq (cInner u v)) (cNormSq u * cNormSq v) := by
  rcases cNormSq_nonneg u with hu_pos | hu_zero
  · let α := cNormSq u
    let μ := cInner u v
    let w : Fin D → ComplexPair R := fun i => ofReal α * v i - μ * u i
    have hw_nn : le 0 (cNormSq w) := cNormSq_nonneg w
    have hw_eq : cNormSq w = α * (α * cNormSq v - normSq μ) := by
      apply ofReal_injective; rw [← cInner_self_eq_ofReal_cNormSq]
      have hpt : ∀ i : Fin D, conj (w i) * w i =
          ((ofReal α * ofReal α) * (conj (v i) * v i) -
            (ofReal α * μ) * (conj (v i) * u i) -
            (ofReal α * conj μ) * (conj (u i) * v i)) +
            (conj μ * μ) * (conj (u i) * u i) := fun i => by
        dsimp [w]; rw [conj_sub, conj_mul, conj_mul, conj_ofReal]; poly_ring_r
      unfold cInner
      rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_sub,
          finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_mul_left]
      change ((ofReal α * ofReal α) * cInner v v -
              (ofReal α * μ) * cInner v u -
              (ofReal α * conj μ) * cInner u v) +
             (conj μ * μ) * cInner u u = ofReal (α * (α * cNormSq v - normSq μ))
      rw [← conj_cInner u v, cInner_self_eq_ofReal_cNormSq v, cInner_self_eq_ofReal_cNormSq u,
          mul_assoc (ofReal α) μ (conj (cInner u v)),
          mul_assoc (ofReal α) (conj μ) (cInner u v)]
      dsimp [μ]
      rw [mul_conj, conj_mul_self, ofReal_mul, ofReal_sub, ofReal_mul]
      dsimp [α]; poly_ring_r
    rw [hw_eq] at hw_nn
    have h0 : le (α * 0) (α * (α * cNormSq v - normSq μ)) := by rwa [mul_zero]
    exact (le_iff_sub_nonneg _ _).mpr (le_of_mul_le_mul_left_pos hu_pos h0)
  · have hu0 : ∀ i : Fin D, u i = 0 := (cNormSq_eq_zero_iff u).mp hu_zero.symm
    have hinner0 : cInner u v = 0 := by
      unfold cInner
      exact finSum_eq_zero (fun i => by rw [hu0 i, conj_zero, zero_mul])
    rw [hinner0, ← hu_zero, zero_mul]
    simp only [normSq, zero_re, zero_im, mul_zero, add_zero]
    exact le_refl 0

/-- Constructive unit-vector Cauchy-Schwarz (`|⟨u | v⟩|² ≤ 1` when `‖u‖² = 1` and `‖v‖² = 1`). -/
theorem cInner_normSq_le_one_of_unit {D : Nat} {u v : Fin D → ComplexPair R}
    (hu : cNormSq u = 1) (hv : cNormSq v = 1) : le (normSq (cInner u v)) 1 := by
  have h := cInner_normSq_le_mul_cNormSq u v
  rw [hu, hv, one_mul] at h
  exact h

end OrderedHermitianProps

end HermitianAlgebra

end PvPCore
