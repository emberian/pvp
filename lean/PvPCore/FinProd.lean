/-
  PvPCore/FinProd.lean
  Canonical `Classical.choice`-free finite permutations (`Perm`), rectangular
  matrix-vector multiplication, bilinear dot product, row-major
  `Fin m × Fin n ≃ Fin (m * n)` product indexing, and rectangular Kronecker
  product over any `CommRingOps R`.
-/

import PvPCore.Tactics

namespace PvPCore

open CommRingOps

/-! ### Finite Permutations (`Perm`) -/

/-- A constructive bijection on `Fin N` with explicit two-sided inverse. -/
structure Perm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x : Fin N, invFun (toFun x) = x
  right_inv : ∀ y : Fin N, toFun (invFun y) = y

namespace Perm

def id (N : Nat) : Perm N where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def symm {N : Nat} (P : Perm N) : Perm N where
  toFun := P.invFun
  invFun := P.toFun
  left_inv := P.right_inv
  right_inv := P.left_inv

def comp {N : Nat} (P Q : Perm N) : Perm N where
  toFun := fun x => P.toFun (Q.toFun x)
  invFun := fun y => Q.invFun (P.invFun y)
  left_inv := fun x => by rw [P.left_inv, Q.left_inv]
  right_inv := fun y => by rw [Q.right_inv, P.right_inv]

theorem injective {N : Nat} (P : Perm N) {x y : Fin N} (h : P.toFun x = P.toFun y) : x = y := by
  have := congrArg P.invFun h
  rwa [P.left_inv, P.left_inv] at this

theorem toFun_eq_iff {N : Nat} (P : Perm N) (x y : Fin N) :
    P.toFun x = y ↔ x = P.invFun y := by
  constructor
  · intro h; subst h; exact (P.left_inv x).symm
  · intro h; subst h; exact P.right_inv y

end Perm

/-! ### Canonical Rectangular `rectMatVec` and `ringVecDot` -/

section LinearAlgebra

variable {R : Type} [CommRingOps R]

/-- Canonical rectangular matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j`. -/
def rectMatVec {m n : Nat} (A : Mat m n R) (v : Fin n → R) : Fin m → R :=
  fun i => finSum (fun j : Fin n => A i j * v j)

/-- Canonical bilinear dot product `⟨u, v⟩ = ∑_i u_i v_i`. -/
def ringVecDot {n : Nat} (u v : Fin n → R) : R :=
  finSum (fun i : Fin n => u i * v i)

/-- Squared Euclidean norm `‖u‖^2 = ⟨u, u⟩ = ∑_i u_i^2`. -/
def ringVecNormSq {n : Nat} (u : Fin n → R) : R :=
  ringVecDot u u

@[simp] theorem rectMatVec_zero_right {m n : Nat} (A : Mat m n R) :
    rectMatVec A (fun _ => (0 : R)) = (fun _ => (0 : R)) := by
  funext i
  exact finSum_eq_zero (fun j => mul_zero (A i j))

@[simp] theorem rectMatVec_zero_left {m n : Nat} (v : Fin n → R) :
    rectMatVec (matZero m n : Mat m n R) v = (fun _ => (0 : R)) := by
  funext i
  exact finSum_eq_zero (fun j => zero_mul (v j))

theorem rectMatVec_add_right {m n : Nat} (A : Mat m n R) (u v : Fin n → R) :
    rectMatVec A (fun j => u j + v j) = (fun i => rectMatVec A u i + rectMatVec A v i) := by
  funext i
  unfold rectMatVec
  rw [← finSum_add]
  exact finSum_congr (fun j => left_distrib (A i j) (u j) (v j))

theorem rectMatVec_vecAdd {m n : Nat} (A : Mat m n R) (u v : Fin n → R) :
    rectMatVec A (vecAdd u v) = vecAdd (rectMatVec A u) (rectMatVec A v) :=
  rectMatVec_add_right A u v

theorem rectMatVec_add_left {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    rectMatVec (matAdd A B) v = (fun i => rectMatVec A v i + rectMatVec B v i) := by
  funext i
  unfold rectMatVec matAdd
  rw [← finSum_add]
  exact finSum_congr (fun j => right_distrib (A i j) (B i j) (v j))

theorem rectMatVec_scale_right {m n : Nat} (A : Mat m n R) (c : R) (v : Fin n → R) :
    rectMatVec A (fun j => c * v j) = (fun i => c * rectMatVec A v i) := by
  funext i
  unfold rectMatVec
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by dsimp only; poly_ring_r)

@[simp] theorem rectMatVec_id {n : Nat} (v : Fin n → R) :
    rectMatVec (matId n : Mat n n R) v = v := by
  funext i
  exact finSum_matId_mul i v

theorem rectMatVec_matMul {a b c : Nat} (A : Mat a b R) (B : Mat b c R) (v : Fin c → R) :
    rectMatVec (matMul A B) v = rectMatVec A (rectMatVec B v) := by
  funext i
  unfold rectMatVec matMul
  have hL : (fun k : Fin c => finSum (fun j : Fin b => A i j * B j k) * v k) =
      (fun k : Fin c => finSum (fun j : Fin b => A i j * (B j k * v k))) := by
    funext k
    rw [← finSum_mul_right]
    exact finSum_congr (fun j => mul_assoc (A i j) (B j k) (v k))
  rw [hL, finSum_comm]
  exact finSum_congr (fun j => finSum_mul_left (A i j) (fun k => B j k * v k))

theorem ringVecDot_comm {n : Nat} (u v : Fin n → R) : ringVecDot u v = ringVecDot v u := by
  unfold ringVecDot
  exact finSum_congr (fun i => mul_comm (u i) (v i))

@[simp] theorem ringVecDot_zero_left {n : Nat} (v : Fin n → R) :
    ringVecDot (fun _ => (0 : R)) v = 0 :=
  finSum_eq_zero (fun i => zero_mul (v i))

@[simp] theorem ringVecDot_zero_right {n : Nat} (u : Fin n → R) :
    ringVecDot u (fun _ => (0 : R)) = 0 :=
  finSum_eq_zero (fun i => mul_zero (u i))

theorem ringVecDot_add_left {n : Nat} (u v w : Fin n → R) :
    ringVecDot (fun i => u i + v i) w = ringVecDot u w + ringVecDot v w := by
  unfold ringVecDot
  rw [← finSum_add]
  exact finSum_congr (fun i => right_distrib (u i) (v i) (w i))

theorem ringVecDot_add_right {n : Nat} (u v w : Fin n → R) :
    ringVecDot u (fun i => v i + w i) = ringVecDot u v + ringVecDot u w := by
  unfold ringVecDot
  rw [← finSum_add]
  exact finSum_congr (fun i => left_distrib (u i) (v i) (w i))

theorem ringVecDot_rectMatVec_transpose {m n : Nat} (A : Mat m n R)
    (u : Fin m → R) (v : Fin n → R) :
    ringVecDot u (rectMatVec A v) = ringVecDot (rectMatVec (transpose A) u) v := by
  unfold ringVecDot rectMatVec transpose
  have hL : (fun i : Fin m => u i * finSum (fun j : Fin n => A i j * v j)) =
      (fun i : Fin m => finSum (fun j : Fin n => (A i j * u i) * v j)) := by
    funext i
    rw [← finSum_mul_left]
    exact finSum_congr (fun j => by poly_ring_r)
  rw [hL, finSum_comm]
  exact finSum_congr (fun j => finSum_mul_right (fun i => A i j * u i) (v j))

end LinearAlgebra

/-! ### Canonical Row-Major Product Indexing (`Fin m × Fin n ≃ Fin (m * n)`) & Kronecker Product -/

theorem finProd_pos_right {m n : Nat} (idx : Fin (m * n)) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd idx.isLt (Nat.not_lt_zero _)
  · exact hpos

/-- Row-major pair encoding `(i, j) ↦ i * n + j` into `Fin (m * n)`. -/
def finPairEncode {m n : Nat} (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.val * n + p.2.val, by
    have h1 : p.1.val + 1 ≤ m := p.1.isLt
    have h2 : p.2.val < n := p.2.isLt
    have hmul : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Row-major pair decoding `idx ↦ (idx / n, idx % n)` for `n > 0`. -/
def finPairDecode {m n : Nat} (hn : 0 < n) (idx : Fin (m * n)) : Fin m × Fin n :=
  (⟨idx.val / n, (Nat.div_lt_iff_lt_mul hn).mpr idx.isLt⟩,
   ⟨idx.val % n, Nat.mod_lt idx.val hn⟩)

/-- Total row-major pair splitting `Fin (m * n) → Fin m × Fin n` (extracting `0 < n` from `idx`). -/
def finPairSplit {m n : Nat} (idx : Fin (m * n)) : Fin m × Fin n :=
  finPairDecode (finProd_pos_right idx) idx

theorem finPairDecode_encode {m n : Nat} (hn : 0 < n) (p : Fin m × Fin n) :
    finPairDecode hn (finPairEncode p) = p := by
  rcases p with ⟨⟨b, hb⟩, ⟨t, ht⟩⟩
  unfold finPairDecode finPairEncode
  ext
  · dsimp only
    rw [Nat.mul_comm b n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm b n, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem finPairEncode_decode {m n : Nat} (hn : 0 < n) (idx : Fin (m * n)) :
    finPairEncode (finPairDecode hn idx) = idx := by
  unfold finPairEncode finPairDecode
  ext
  dsimp only
  rw [Nat.mul_comm (idx.val / n) n]
  exact Nat.div_add_mod idx.val n

@[simp] theorem finPairSplit_encode {m n : Nat} (p : Fin m × Fin n) :
    finPairSplit (finPairEncode p) = p :=
  finPairDecode_encode (finProd_pos_right (finPairEncode p)) p

@[simp] theorem finPairEncode_split {m n : Nat} (idx : Fin (m * n)) :
    finPairEncode (finPairSplit idx) = idx :=
  finPairEncode_decode (finProd_pos_right idx) idx

theorem finPairEncode_injective {m n : Nat} {p q : Fin m × Fin n}
    (h : finPairEncode p = finPairEncode q) : p = q := by
  have h' := congrArg finPairSplit h
  rwa [finPairSplit_encode, finPairSplit_encode] at h'

theorem finPairEncode_eq_iff {m n : Nat} {i i' : Fin m} {j j' : Fin n} :
    finPairEncode (i, j) = finPairEncode (i', j') ↔ i = i' ∧ j = j' :=
  ⟨fun h => Prod.mk.inj (finPairEncode_injective h), fun ⟨hi, hj⟩ => by rw [hi, hj]⟩

theorem vec_prod_ext {m n : Nat} {α : Type} {u v : Fin (m * n) → α}
    (h : ∀ (i : Fin m) (j : Fin n), u (finPairEncode (i, j)) = v (finPairEncode (i, j))) :
    u = v := by
  funext idx
  rw [← finPairEncode_split idx]
  exact h (finPairSplit idx).1 (finPairSplit idx).2

theorem mat_prod_ext {mA nA mB nB : Nat} {α : Type} {M N : Mat (mA * mB) (nA * nB) α}
    (h : ∀ (i : Fin mA) (r : Fin mB) (j : Fin nA) (s : Fin nB),
      M (finPairEncode (i, r)) (finPairEncode (j, s)) =
      N (finPairEncode (i, r)) (finPairEncode (j, s))) : M = N := by
  funext row col
  rw [← finPairEncode_split row, ← finPairEncode_split col]
  exact h (finPairSplit row).1 (finPairSplit row).2 (finPairSplit col).1 (finPairSplit col).2

theorem finSum_nat_prod_finPairEncode {m n : Nat} (f : Fin (m * n) → Nat) :
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (finPairEncode (i, j)))) := by
  induction m with
  | zero => rw [← finSum_nat_cast_eq (Nat.zero_mul n).symm f]; rfl
  | succ m ih =>
      rw [← finSum_nat_cast_eq (Nat.succ_mul m n).symm f, finSum_nat_split, ih]
      simp only [finSum]
      congr 1

section Kronecker

variable {R : Type} [CommRingOps R]

/-- Product Fubini decomposition along `finPairEncode` for arbitrary `m, n : Nat`. -/
theorem finSum_prod_finPairEncode {m n : Nat} (f : Fin (m * n) → R) :
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (finPairEncode (i, j)))) := by
  induction m with
  | zero => rw [← finSum_cast_eq (Nat.zero_mul n).symm f]; rfl
  | succ m ih =>
      rw [← finSum_cast_eq (Nat.succ_mul m n).symm f, finSum_split, ih]
      simp only [finSum]
      congr 1

/-- Canonical rectangular Kronecker product `A ⊗ B` of matrices. -/
def rectMatKron {mA nA mB nB : Nat} (A : Mat mA nA R) (B : Mat mB nB R) :
    Mat (mA * mB) (nA * nB) R :=
  fun row col => A (finPairSplit row).1 (finPairSplit col).1 * B (finPairSplit row).2 (finPairSplit col).2

theorem rectMatKron_zero_left {mA nA mB nB : Nat} (B : Mat mB nB R) :
    rectMatKron (matZero mA nA) B = matZero (mA * mB) (nA * nB) := by
  funext row col
  simp only [rectMatKron, matZero]
  exact zero_mul _

/-- Canonical vector tensor product `u ⊗ v`. -/
def rectVecKron {m n : Nat} (u : Fin m → R) (v : Fin n → R) : Fin (m * n) → R :=
  fun idx => u (finPairSplit idx).1 * v (finPairSplit idx).2

@[simp] theorem rectMatKron_encode {mA nA mB nB : Nat} (A : Mat mA nA R) (B : Mat mB nB R)
    (i : Fin mA) (r : Fin mB) (j : Fin nA) (s : Fin nB) :
    rectMatKron A B (finPairEncode (i, r)) (finPairEncode (j, s)) = A i j * B r s := by
  simp [rectMatKron]

@[simp] theorem rectVecKron_encode {m n : Nat} (u : Fin m → R) (v : Fin n → R)
    (i : Fin m) (j : Fin n) :
    rectVecKron u v (finPairEncode (i, j)) = u i * v j := by
  simp [rectVecKron]

theorem rectMatKron_mul {aA bA cA aB bB cB : Nat}
    (A : Mat aA bA R) (B : Mat aB bB R) (C : Mat bA cA R) (D : Mat bB cB R) :
    matMul (rectMatKron A B) (rectMatKron C D) = rectMatKron (matMul A C) (matMul B D) := by
  funext row col
  rw [← finPairEncode_split row, ← finPairEncode_split col]
  rcases finPairSplit row with ⟨i, r⟩
  rcases finPairSplit col with ⟨k, t⟩
  unfold matMul
  rw [finSum_prod_finPairEncode, rectMatKron_encode]
  rw [← finSum_mul_right]
  refine finSum_congr (fun j => ?_)
  rw [← finSum_mul_left]
  refine finSum_congr (fun s => ?_)
  simp only [rectMatKron_encode]
  poly_ring_r

theorem rectMatKron_id (m n : Nat) :
    rectMatKron (matId m : Mat m m R) (matId n : Mat n n R) = matId (m * n) := by
  funext row col
  rw [← finPairEncode_split row, ← finPairEncode_split col]
  rcases finPairSplit row with ⟨i, r⟩
  rcases finPairSplit col with ⟨j, s⟩
  rw [rectMatKron_encode]
  unfold matId
  by_cases hij : i = j
  · subst hij
    by_cases hrs : r = s
    · subst hrs; simp [mul_one]
    · have hne : finPairEncode (i, r) ≠ finPairEncode (i, s) := fun h =>
        hrs (congrArg Prod.snd (finPairEncode_injective h))
      simp [hrs, hne, mul_zero]
  · have hne : finPairEncode (i, r) ≠ finPairEncode (j, s) := fun h =>
      hij (congrArg Prod.fst (finPairEncode_injective h))
    simp [hij, hne, zero_mul]

theorem rectMatKron_transpose {mA nA mB nB : Nat} (A : Mat mA nA R) (B : Mat mB nB R) :
    transpose (rectMatKron A B) = rectMatKron (transpose A) (transpose B) := by
  funext row col
  rfl

theorem rectMatVec_kron {mA nA mB nB : Nat} (A : Mat mA nA R) (B : Mat mB nB R)
    (u : Fin nA → R) (v : Fin nB → R) :
    rectMatVec (rectMatKron A B) (rectVecKron u v) = rectVecKron (rectMatVec A u) (rectMatVec B v) := by
  funext row
  rw [← finPairEncode_split row]
  rcases finPairSplit row with ⟨i, r⟩
  unfold rectMatVec
  rw [finSum_prod_finPairEncode, rectVecKron_encode]
  rw [← finSum_mul_right]
  refine finSum_congr (fun j => ?_)
  rw [← finSum_mul_left]
  refine finSum_congr (fun s => ?_)
  simp only [rectMatKron_encode, rectVecKron_encode]
  poly_ring_r

/-- Rank-1 outer product `|u⟩⟨v|`. -/
def outerKet {m n : Nat} (u : Fin m → R) (v : Fin n → R) : Mat m n R :=
  fun i j => u i * v j

/-- Rank-1 projector `|ψ⟩⟨ψ|`. -/
def projKet {n : Nat} (ψ : Fin n → R) : Mat n n R :=
  outerKet ψ ψ

theorem rectMatKron_scale_left {mA nA mB nB : Nat} (c : R) (A : Mat mA nA R) (B : Mat mB nB R) :
    rectMatKron (matScale c A) B = matScale c (rectMatKron A B) := by
  funext r col
  simp only [rectMatKron, matScale]
  exact mul_assoc _ _ _

theorem rectMatKron_scale_right {mA nA mB nB : Nat} (c : R) (A : Mat mA nA R) (B : Mat mB nB R) :
    rectMatKron A (matScale c B) = matScale c (rectMatKron A B) := by
  funext r col
  simp only [rectMatKron, matScale]
  exact (mul_left_comm _ _ _).symm

theorem matTrace_rectMatKron {m n : Nat} (A : Mat m m R) (B : Mat n n R) :
    matTrace (rectMatKron A B) = matTrace A * matTrace B := by
  unfold matTrace
  rw [finSum_prod_finPairEncode]
  simp only [rectMatKron_encode]
  rw [finSum_congr (fun i => finSum_mul_left (A i i) (fun j => B j j)), finSum_mul_right]

theorem rectMatKron_outerKet {mA nA mB nB : Nat}
    (u1 : Fin mA → R) (u2 : Fin nA → R) (v1 : Fin mB → R) (v2 : Fin nB → R) :
    rectMatKron (outerKet u1 u2) (outerKet v1 v2) =
      outerKet (rectVecKron u1 v1) (rectVecKron u2 v2) := by
  apply mat_prod_ext; intro i r j s
  simp only [rectMatKron_encode, outerKet, rectVecKron_encode]
  poly_ring_r

theorem rectMatKron_projKet {m n : Nat} (u : Fin m → R) (v : Fin n → R) :
    rectMatKron (projKet u) (projKet v) = projKet (rectVecKron u v) :=
  rectMatKron_outerKet u u v v

theorem ringVecDot_rectVecKron {m n : Nat} (u1 u2 : Fin m → R) (v1 v2 : Fin n → R) :
    ringVecDot (rectVecKron u1 v1) (rectVecKron u2 v2) = ringVecDot u1 u2 * ringVecDot v1 v2 := by
  unfold ringVecDot
  rw [finSum_prod_finPairEncode]
  simp only [rectVecKron_encode]
  calc finSum (fun i => finSum (fun j => (u1 i * v1 j) * (u2 i * v2 j)))
      = finSum (fun i => (u1 i * u2 i) * finSum (fun j => v1 j * v2 j)) :=
        finSum_congr (fun i => by rw [← finSum_mul_left]; exact finSum_congr (fun j => by poly_ring_r))
    _ = finSum (fun i => u1 i * u2 i) * finSum (fun j => v1 j * v2 j) := finSum_mul_right _ _

end Kronecker

end PvPCore
