/-
  PvPCore/FinProd.lean
  Canonical `Classical.choice`-free rectangular matrix-vector multiplication,
  bilinear dot product, row-major `Fin m × Fin n ≃ Fin (m * n)` product indexing,
  and rectangular Kronecker product over any `CommRingOps R`.
-/

import PvPCore.Tactics

namespace PvPCore

open CommRingOps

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

end Kronecker

end PvPCore
