/-
  PvPCore/KrylovSquier.lean
  Zero-sorry pure Lean 4 formalization of:
  1. HHL / Feynman-Kitaev Clock Krylov Collapse & Complete `m ≤ 2T` Hankel Moment Blindness:
     - Lightcone propagation support, `p`-independence, parity invariance, and unit wavefront
       for integer-scaled 1D clock hopping matrices `clockMat T p`.
     - Complete `m ≤ 2T` return-moment blindness (`hhl_hankel_blind_le_two_T`),
       odd-moment vanishing (`hhl_hankel_odd_zero_le_two_T`), and exact first-split
       identity `((clockMat T p)^(2T + 1))_{0,0} = p` (`hhl_hankel_first_split_two_T_succ`).
     - Exact 2-projector Krylov invariance (`two_projector_krylov_invariant`) and closure
       of the `≤ 2(T + 1)`-dimensional subspace `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Π e0)` under the
       full `(T + 1) * N` Feynman-Kitaev / HHL operator (including input penalty `I - Π_0`).
  2. Squier Multiway 2-Complex Cohomology `H^2(D, Z_2)` & Scalar-Curvature Connection No-Go:
     - Finite cellular `F_2`-chain complexes (`ChainComplex2`), Squier 2-spheres (`ker ∂_2`),
       2-coboundaries (`δ^1 φ`), and exact cohomological obstruction (`coboundary_holonomy_trivial`,
       `squier_sphere_frustrates_coboundary`).
     - Explicit globally confluent `Idemp {aa -> a}` multiway 2-complex witness on `"aaaa"`
       certifying frustration of both `(-1, +1)` and `(+1, -1)` curvature (`idemp_a4_frustrated_witness`)
       contrasted with flatness of the simplicial gauge `(-1, -1)` (`idemp_a4_simplicial_flat`).
     - Higher-rank scalar-curvature connection No-Go over both `Mat d d Int` and orthogonal
       `Mat d d Dyadic` (`scalar_curvature_loop_no_invertible_connection`,
       `frustrated_sphere_no_invertible_connection`,
       `frustrated_sphere_no_orthogonal_dyadic_connection`).
-/

import PvPCore.Dyadic

namespace PvPCore

/-! ### Part 0: Finite Sums, Matrix Powers, and Vector Algebra over `Int` -/

/-- Matrix power specialized to `Int` matrices (definitionally `matPow`). -/
abbrev matPowInt {n : Nat} (A : Mat n n Int) (k : Nat) : Mat n n Int :=
  matPow A k

private theorem ks_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem finSum_int_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_int_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_int_eq_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_int_congr h]
  exact finSum_int_zero

theorem finSum_int_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_int_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_int_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      omega

theorem finSum_int_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_int_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_int_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp [finSum, finSum_int_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j)]
      rw [← finSum_int_add]

theorem finSum_int_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
          apply finSum_int_eq_zero
          intro i
          have hne := ks_castSucc_ne_last i
          simp [hne]
        rw [hzero]
        simp
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (ks_castSucc_ne_last j).symm
        simp only [hne, ↓reduceIte, Int.add_zero]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else 0) =
            (fun i : Fin n => if i = j then v else 0) := by
          funext i
          simp [Fin.castSucc_inj]
        rw [hcongr]
        exact ih j

theorem finSum_int_single_right {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  have h : (fun i : Fin n => if k = i then v else 0) =
      (fun i : Fin n => if i = k then v else 0) := by
    funext i
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik]
  rw [h]
  exact finSum_int_single k v

theorem finSum_int_eq_single {n : Nat} (k : Fin n) {f : Fin n → Int}
    (hzero : ∀ i : Fin n, i ≠ k → f i = 0) :
    finSum f = f k := by
  have h : ∀ i : Fin n, f i = if i = k then f k else 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, hzero i hik]
  rw [finSum_int_congr h]
  exact finSum_int_single k (f k)

theorem finSum_int_split {m n : Nat} (f : Fin (m + n) → Int) :
    finSum f =
      finSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero =>
      simp [finSum]
  | succ n ih =>
      change finSum (fun k : Fin (m + n) => f k.castSucc) + f (Fin.last (m + n)) =
        finSum (fun i : Fin m => f (Fin.castAdd (n + 1) i)) +
        (finSum (fun j : Fin n => f (Fin.natAdd m j.castSucc)) + f (Fin.natAdd m (Fin.last n)))
      have h1 := ih (fun k : Fin (m + n) => f k.castSucc)
      have hcast : ∀ i : Fin m, (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i := by
        intro i; ext; simp
      have hnat : ∀ j : Fin n, (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := by
        intro j; ext; simp
      have hlast : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := by
        ext; simp
      have hc : (fun i : Fin m => f (Fin.castAdd n i).castSucc) =
          (fun i : Fin m => f (Fin.castAdd (n + 1) i)) := funext (fun i => by rw [hcast i])
      have hn : (fun j : Fin n => f (Fin.natAdd m j).castSucc) =
          (fun j : Fin n => f (Fin.natAdd m j.castSucc)) := funext (fun j => by rw [hnat j])
      rw [h1, hc, hn, hlast]
      omega

private theorem finSum_int_cast {a b : Nat} (hab : a = b) (fa : Fin a → Int) (fb : Fin b → Int)
    (heq : ∀ k : Fin a, fa k = fb ⟨k.val, hab ▸ k.isLt⟩) : finSum fa = finSum fb := by
  subst hab
  exact finSum_int_congr heq

private def finProdIdx {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem finSum_int_prod {m n : Nat} (f : Fin (m * n) → Int) :
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (finProdIdx i j))) := by
  induction m with
  | zero =>
      exact finSum_int_cast (Nat.zero_mul n) f (fun k => Fin.elim0 k) (fun k => by
        have hk : k.val < 0 * n := k.isLt
        omega)
  | succ m ih =>
      have hsplit : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
      let g : Fin (m * n + n) → Int := fun k => f ⟨k.val, by omega⟩
      have hfg : finSum f = finSum g :=
        finSum_int_cast hsplit f g (fun _ => rfl)
      rw [hfg, finSum_int_split]
      simp only [finSum]
      congr 1
      rw [ih (fun k : Fin (m * n) => g (Fin.castAdd n k))]
      rfl

-- Matrix algebra lemmas over `Int`

theorem matMul_assoc_int {a b c d : Nat}
    (A : Mat a b Int) (B : Mat b c Int) (C : Mat c d Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun l : Fin c => finSum (fun k : Fin b => A i k * B k l) * C l j)
      = finSum (fun l : Fin c => finSum (fun k : Fin b => (A i k * B k l) * C l j)) := by
          apply finSum_int_congr; intro l
          rw [← finSum_int_mul_right]
    _ = finSum (fun k : Fin b => finSum (fun l : Fin c => (A i k * B k l) * C l j)) :=
          finSum_int_comm _
    _ = finSum (fun k : Fin b => finSum (fun l : Fin c => A i k * (B k l * C l j))) := by
          apply finSum_int_congr; intro k
          apply finSum_int_congr; intro l
          exact Int.mul_assoc _ _ _
    _ = finSum (fun k : Fin b => A i k * finSum (fun l : Fin c => B k l * C l j)) := by
          apply finSum_int_congr; intro k
          rw [finSum_int_mul_left]

theorem matMul_id_left_int {m n : Nat} (A : Mat m n Int) :
    matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun l : Fin m => (if i = l then (1 : Int) else 0) * A l j) =
      (fun l : Fin m => if i = l then A i j else 0) := by
    funext l
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil]
  rw [h]
  exact finSum_int_single_right i (A i j)

theorem matMul_id_right_int {m n : Nat} (A : Mat m n Int) :
    matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun l : Fin n => A i l * (if l = j then (1 : Int) else 0)) =
      (fun l : Fin n => if l = j then A i j else 0) := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]
  rw [h]
  exact finSum_int_single j (A i j)

theorem matMul_zero_left_int {m k n : Nat} (B : Mat k n Int) :
    matMul (matZero m k) B = matZero m n := by
  funext i j
  simp only [matMul, matZero, Int.zero_mul]
  exact finSum_int_zero

theorem matMul_zero_right_int {m k n : Nat} (A : Mat m k Int) :
    matMul A (matZero k n) = matZero m n := by
  funext i j
  simp only [matMul, matZero, Int.mul_zero]
  exact finSum_int_zero

theorem matMul_scale_left_int {m k n : Nat} (c : Int) (A : Mat m k Int) (B : Mat k n Int) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_int_mul_left]
  apply finSum_int_congr
  intro l
  exact Int.mul_assoc c (A i l) (B l j)

theorem matMul_scale_right_int {m k n : Nat} (c : Int) (A : Mat m k Int) (B : Mat k n Int) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_int_mul_left]
  apply finSum_int_congr
  intro l
  grind

theorem matScale_scale_int {m n : Nat} (a b : Int) (A : Mat m n Int) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j
  simp only [matScale]
  exact (Int.mul_assoc a b (A i j)).symm

theorem matScale_one_int {m n : Nat} (A : Mat m n Int) :
    matScale (1 : Int) A = A := by
  funext i j
  simp [matScale]

theorem transpose_matMul_int {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) :
    transpose (matMul A B) = matMul (transpose B) (transpose A) := by
  funext i j
  simp only [transpose, matMul]
  apply finSum_int_congr
  intro l
  exact Int.mul_comm _ _

theorem matPow_succ_left_int {n : Nat} (A : Mat n n Int) (k : Nat) :
    matPowInt A (k + 1) = matMul A (matPowInt A k) := by
  induction k with
  | zero =>
      simp only [matPowInt, matPow]
      rw [matMul_id_left_int, matMul_id_right_int]
  | succ k ih =>
      change matMul (matPowInt A (k + 1)) A = matMul A (matMul (matPowInt A k) A)
      rw [ih, matMul_assoc_int]

theorem matPow_add_int {n : Nat} (A : Mat n n Int) (a b : Nat) :
    matPowInt A (a + b) = matMul (matPowInt A a) (matPowInt A b) := by
  induction b with
  | zero =>
      simp only [Nat.add_zero, matPowInt, matPow]
      exact (matMul_id_right_int _).symm
  | succ b ih =>
      calc matPowInt A (a + (b + 1))
          = matMul (matPowInt A (a + b)) A := rfl
        _ = matMul (matMul (matPowInt A a) (matPowInt A b)) A := by rw [ih]
        _ = matMul (matPowInt A a) (matMul (matPowInt A b) A) := matMul_assoc_int _ _ _
        _ = matMul (matPowInt A a) (matPowInt A (b + 1)) := rfl

theorem transpose_matPow_int {n : Nat} (A : Mat n n Int) (k : Nat) :
    transpose (matPowInt A k) = matPowInt (transpose A) k := by
  induction k with
  | zero =>
      exact transpose_matId
  | succ k ih =>
      calc transpose (matPowInt A (k + 1))
          = transpose (matMul (matPowInt A k) A) := rfl
        _ = matMul (transpose A) (transpose (matPowInt A k)) := transpose_matMul_int _ _
        _ = matMul (transpose A) (matPowInt (transpose A) k) := by rw [ih]
        _ = matPowInt (transpose A) (k + 1) := (matPow_succ_left_int (transpose A) k).symm

theorem matPow_add_entry_symm {n : Nat} (A : Mat n n Int) (hSymm : transpose A = A)
    (a b : Nat) (i j : Fin n) :
    matPowInt A (a + b) i j =
      finSum (fun l : Fin n => matPowInt A a l i * matPowInt A b l j) := by
  rw [matPow_add_int]
  simp only [matMul]
  have hSymmA : transpose (matPowInt A a) = matPowInt A a := by
    rw [transpose_matPow_int, hSymm]
  apply finSum_int_congr
  intro l
  have hl : matPowInt A a i l = matPowInt A a l i := by
    have := congrFun (congrFun hSymmA l) i
    simpa [transpose] using this
  rw [hl]

theorem matPow_conj_int {n : Nat} (W Winv A : Mat n n Int)
    (hWW : matMul W Winv = matId n) (hWinvW : matMul Winv W = matId n) (k : Nat) :
    matPowInt (matMul (matMul W A) Winv) k = matMul (matMul W (matPowInt A k)) Winv := by
  induction k with
  | zero =>
      simp only [matPowInt, matPow]
      rw [matMul_id_right_int, hWW]
  | succ k ih =>
      calc matPowInt (matMul (matMul W A) Winv) (k + 1)
          = matMul (matPowInt (matMul (matMul W A) Winv) k) (matMul (matMul W A) Winv) := rfl
        _ = matMul (matMul (matMul W (matPowInt A k)) Winv) (matMul (matMul W A) Winv) := by rw [ih]
        _ = matMul (matMul W (matPowInt A k)) (matMul Winv (matMul (matMul W A) Winv)) :=
              matMul_assoc_int _ _ _
        _ = matMul (matMul W (matPowInt A k)) (matMul (matMul (matMul Winv W) A) Winv) := by
              rw [← matMul_assoc_int Winv (matMul W A) Winv, ← matMul_assoc_int Winv W A]
        _ = matMul (matMul W (matPowInt A k)) (matMul A Winv) := by
              rw [hWinvW, matMul_id_left_int]
        _ = matMul (matMul W (matMul (matPowInt A k) A)) Winv := by
              rw [← matMul_assoc_int (matMul W (matPowInt A k)) A Winv, matMul_assoc_int W (matPowInt A k) A]
        _ = matMul (matMul W (matPowInt A (k + 1))) Winv := rfl

-- Vector operations over `Int`

def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int :=
  fun i => u i + v i

def vecSub {n : Nat} (u v : Fin n → Int) : Fin n → Int :=
  fun i => u i - v i

def vecScale {n : Nat} (c : Int) (v : Fin n → Int) : Fin n → Int :=
  fun i => c * v i

def vecDot {n : Nat} (u v : Fin n → Int) : Int :=
  finSum (fun i : Fin n => u i * v i)

def matVecMul {m n : Nat} (A : Mat m n Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => finSum (fun j : Fin n => A i j * v j)

def basisVec {n : Nat} (k : Fin n) : Fin n → Int :=
  fun i => if i = k then 1 else 0

def e0 {N : Nat} (hN : 0 < N) : Fin N → Int :=
  basisVec ⟨0, hN⟩

def rankOneE0 {N : Nat} (hN : 0 < N) : Mat N N Int :=
  fun i j => if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then 1 else 0

theorem matVecMul_add {m n : Nat} (A : Mat m n Int) (u v : Fin n → Int) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecAdd, Int.mul_add]
  exact finSum_int_add _ _

theorem matVecMul_sub {m n : Nat} (A : Mat m n Int) (u v : Fin n → Int) :
    matVecMul A (vecSub u v) = vecSub (matVecMul A u) (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecSub, Int.mul_sub]
  exact finSum_int_sub _ _

theorem matVecMul_scale {m n : Nat} (A : Mat m n Int) (c : Int) (v : Fin n → Int) :
    matVecMul A (vecScale c v) = vecScale c (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecScale]
  rw [← finSum_int_mul_left]
  apply finSum_int_congr
  intro j
  grind

theorem matVecMul_mul {a b c : Nat} (A : Mat a b Int) (B : Mat b c Int) (v : Fin c → Int) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i
  simp only [matVecMul, matMul]
  calc finSum (fun k : Fin c => finSum (fun j : Fin b => A i j * B j k) * v k)
      = finSum (fun k : Fin c => finSum (fun j : Fin b => (A i j * B j k) * v k)) := by
          apply finSum_int_congr; intro k
          rw [← finSum_int_mul_right]
    _ = finSum (fun j : Fin b => finSum (fun k : Fin c => (A i j * B j k) * v k)) :=
          finSum_int_comm _
    _ = finSum (fun j : Fin b => finSum (fun k : Fin c => A i j * (B j k * v k))) := by
          apply finSum_int_congr; intro j
          apply finSum_int_congr; intro k
          exact Int.mul_assoc _ _ _
    _ = finSum (fun j : Fin b => A i j * finSum (fun k : Fin c => B j k * v k)) := by
          apply finSum_int_congr; intro j
          rw [finSum_int_mul_left]

theorem matVecMul_id {n : Nat} (v : Fin n → Int) :
    matVecMul (matId n) v = v := by
  funext i
  simp only [matVecMul, matId]
  have h : (fun j : Fin n => (if i = j then (1 : Int) else 0) * v j) =
      (fun j : Fin n => if i = j then v i else 0) := by
    funext j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [h]
  exact finSum_int_single_right i (v i)

theorem matVecMul_matScale {m n : Nat} (s : Int) (A : Mat m n Int) (v : Fin n → Int) :
    matVecMul (matScale s A) v = vecScale s (matVecMul A v) := by
  funext i
  simp only [matVecMul, matScale, vecScale]
  rw [← finSum_int_mul_left]
  apply finSum_int_congr
  intro j
  exact Int.mul_assoc s (A i j) (v j)

theorem matVecMul_matAdd {m n : Nat} (A B : Mat m n Int) (v : Fin n → Int) :
    matVecMul (matAdd A B) v = vecAdd (matVecMul A v) (matVecMul B v) := by
  funext i
  simp only [matVecMul, matAdd, vecAdd, Int.add_mul]
  exact finSum_int_add _ _

theorem matVecMul_matSub {m n : Nat} (A B : Mat m n Int) (v : Fin n → Int) :
    matVecMul (matSub A B) v = vecSub (matVecMul A v) (matVecMul B v) := by
  funext i
  simp only [matVecMul, matSub, vecSub, Int.sub_mul]
  exact finSum_int_sub _ _

/-! ### Part 1: Suite 1A — HHL / Feynman-Kitaev Clock Lightcone & Complete `m ≤ 2T` Hankel Blindness -/

/-- Integer-scaled `(T + 1) × (T + 1)` 1D clock hopping matrix `P_{T+1} + p · E_{T, T}`
    modeling the effective circuit acceptance sector on `Fin (T + 1)`. -/
def clockMat (T : Nat) (p : Int) : Mat (T + 1) (T + 1) Int :=
  fun i j =>
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else if i.val = T ∧ j.val = T then p
    else 0

private theorem clockMat_of_ne_T {T : Nat} {p : Int} {i j : Fin (T + 1)}
    (h : i.val ≠ T ∨ j.val ≠ T) :
    clockMat T p i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  unfold clockMat
  split
  · rfl
  · split
    · omega
    · rfl

theorem clockMat_symm (T : Nat) (p : Int) : transpose (clockMat T p) = clockMat T p := by
  funext i j
  simp only [transpose, clockMat]
  by_cases h1 : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · have h1' : i.val + 1 = j.val ∨ j.val + 1 = i.val := h1.symm
    simp only [h1, h1', ↓reduceIte]
  · have h1' : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := fun h => h1 h.symm
    by_cases h2 : j.val = T ∧ i.val = T
    · simp only [h2.1, h2.2]
    · have h2' : ¬(i.val = T ∧ j.val = T) := fun h => h2 ⟨h.2, h.1⟩
      simp only [h1, h1', h2, h2', ↓reduceIte]

/-- Lightcone support: for `k ≤ T`, column `0` of `(clockMat T p)^k` vanishes strictly
    outside `{i | i.val ≤ k}`. -/
theorem clockMat_col0_support (T : Nat) (p : Int) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1), k < i.val →
      matPowInt (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i hi
      simp only [matPowInt, matPow, matId]
      split
      · rename_i heq
        subst heq
        dsimp only at hi
        omega
      · rfl
  | succ k ih =>
      intro hkT i hi
      rw [matPow_succ_left_int]
      simp only [matMul]
      apply finSum_int_eq_zero
      intro j
      by_cases hjk : k < j.val
      · rw [ih (by omega) j hjk, Int.mul_zero]
      · have hjle : j.val ≤ k := Nat.le_of_not_gt hjk
        have hM : clockMat T p i j = 0 := by
          rw [clockMat_of_ne_T (Or.inr (by omega))]
          split
          · omega
          · rfl
        rw [hM, Int.zero_mul]

/-- Circuit-blind lightcone column: for `k ≤ T`, column `0` of `(clockMat T p)^k` is
    identically independent of the endpoint acceptance weight `p`. -/
theorem clockMat_col0_indep (T : Nat) (p : Int) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1),
      matPowInt (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ =
      matPowInt (clockMat T 0) k i ⟨0, Nat.zero_lt_succ T⟩ := by
  intro k
  induction k with
  | zero =>
      intro _ i
      rfl
  | succ k ih =>
      intro hkT i
      rw [matPow_succ_left_int, matPow_succ_left_int]
      simp only [matMul]
      apply finSum_int_congr
      intro j
      rw [ih (by omega) j]
      by_cases hjT : j.val = T
      · have hgt : k < j.val := by omega
        rw [clockMat_col0_support T 0 k (by omega) j hgt]
        simp
      · rw [clockMat_of_ne_T (Or.inr hjT), clockMat_of_ne_T (Or.inr hjT)]

/-- Bipartite parity invariance up to step `T`: for `k ≤ T`, column `0` of `(clockMat T p)^k`
    is supported strictly on clock sites with `i.val ≡ k (mod 2)`. -/
theorem clockMat_col0_parity (T : Nat) (p : Int) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1), (k + i.val) % 2 = 1 →
      matPowInt (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i hpar
      simp only [matPowInt, matPow, matId]
      split
      · rename_i heq
        subst heq
        dsimp only at hpar
        omega
      · rfl
  | succ k ih =>
      intro hkT i hpar
      rw [matPow_succ_left_int]
      simp only [matMul]
      apply finSum_int_eq_zero
      intro j
      by_cases hjT : j.val = T
      · have hgt : k < j.val := by omega
        rw [clockMat_col0_support T p k (by omega) j hgt, Int.mul_zero]
      · rw [clockMat_of_ne_T (Or.inr hjT)]
        split
        · rename_i hadj
          have hjpar : (k + j.val) % 2 = 1 := by omega
          rw [ih (by omega) j hjpar, Int.mul_zero]
        · exact Int.zero_mul _

/-- Exact lightcone wavefront: for all `k ≤ T`, the leading front entry at site `k`
    equals `1` (independent of `p`). -/
theorem clockMat_col0_front (T : Nat) (p : Int) :
    ∀ k : Nat, (hk : k ≤ T) →
      matPowInt (clockMat T p) k ⟨k, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.zero_lt_succ T⟩ = 1 := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [matPowInt, matPow, matId]
  | succ k ih =>
      intro hkT
      rw [matPow_succ_left_int]
      simp only [matMul]
      let jk : Fin (T + 1) := ⟨k, by omega⟩
      have hsingle : ∀ j : Fin (T + 1), j ≠ jk →
          clockMat T p ⟨k + 1, Nat.lt_succ_of_le hkT⟩ j *
            matPowInt (clockMat T p) k j ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
        intro j hne
        have hjne : j.val ≠ k := fun h => hne (Fin.ext h)
        by_cases hgt : k < j.val
        · rw [clockMat_col0_support T p k (by omega) j hgt, Int.mul_zero]
        · have hjlt : j.val < k := by omega
          rw [clockMat_of_ne_T (Or.inr (by omega))]
          split
          · rename_i hadj
            dsimp only at hadj
            omega
          · exact Int.zero_mul _
      rw [finSum_int_eq_single jk hsingle]
      have hM : clockMat T p ⟨k + 1, Nat.lt_succ_of_le hkT⟩ jk = 1 := by
        rw [clockMat_of_ne_T (Or.inr (by dsimp [jk]; omega))]
        have hadj : (k + 1) + 1 = jk.val ∨ jk.val + 1 = k + 1 := Or.inr rfl
        simp only [hadj, ↓reduceIte]
      rw [hM, ih (by omega)]
      rfl

theorem clockMat_last_zero_lt (T : Nat) (p : Int) (k : Nat) (hk : k < T) :
    matPowInt (clockMat T p) k ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 0 :=
  clockMat_col0_support T p k (Nat.le_of_lt hk) ⟨T, Nat.lt_succ_self T⟩ hk

theorem clockMat_last_eq_one (T : Nat) (p : Int) :
    matPowInt (clockMat T p) T ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 1 :=
  clockMat_col0_front T p T (Nat.le_refl T)

/-- Combined lightcone propagation summary for `clockMat T p`. -/
theorem clockMat_lightcone_propagation (T : Nat) (p : Int) :
    (∀ k ≤ T, ∀ i : Fin (T + 1),
      matPowInt (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ =
      matPowInt (clockMat T 0) k i ⟨0, Nat.zero_lt_succ T⟩) ∧
    (∀ k ≤ T, ∀ i : Fin (T + 1), k < i.val →
      matPowInt (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0) ∧
    (∀ k < T, matPowInt (clockMat T p) k ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 0) ∧
    matPowInt (clockMat T p) T ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 1 :=
  ⟨clockMat_col0_indep T p,
   clockMat_col0_support T p,
   clockMat_last_zero_lt T p,
   clockMat_last_eq_one T p⟩

/-- **Theorem (`hhl_hankel_blind_le_two_T`)**:
    For all `T : Nat` (in particular all `T ≥ 1`), all `p1 p2 : Int`, and all `m ≤ 2 * T`,
    the `m`-th Hankel return moment `((clockMat T p)^m)_{0, 0}` is 100% blind to `p`. -/
theorem hhl_hankel_blind_le_two_T (T : Nat) (p1 p2 : Int) (m : Nat) (hm : m ≤ 2 * T) :
    matPowInt (clockMat T p1) m ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ =
    matPowInt (clockMat T p2) m ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ := by
  let a : Nat := min m T
  let b : Nat := m - a
  have ha : a ≤ T := Nat.min_le_right m T
  have hb : b ≤ T := by omega
  have hab : a + b = m := by omega
  rw [← hab]
  rw [matPow_add_entry_symm (clockMat T p1) (clockMat_symm T p1) a b,
      matPow_add_entry_symm (clockMat T p2) (clockMat_symm T p2) a b]
  apply finSum_int_congr
  intro i
  rw [clockMat_col0_indep T p1 a ha i, ← clockMat_col0_indep T p2 a ha i,
      clockMat_col0_indep T p1 b hb i, ← clockMat_col0_indep T p2 b hb i]

/-- **Theorem (`hhl_hankel_odd_zero_le_two_T`)**:
    For all `T : Nat`, all `p : Int`, and all `r < T` (every odd `2*r + 1 ≤ 2*T`),
    the odd Hankel return moment vanishes identically. -/
theorem hhl_hankel_odd_zero_le_two_T (T : Nat) (p : Int) (r : Nat) (hr : r < T) :
    matPowInt (clockMat T p) (2 * r + 1) ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  have hsplit : 2 * r + 1 = r + (r + 1) := by omega
  rw [hsplit]
  rw [matPow_add_entry_symm (clockMat T p) (clockMat_symm T p) r (r + 1)]
  apply finSum_int_eq_zero
  intro i
  by_cases hpar : (r + i.val) % 2 = 1
  · rw [clockMat_col0_parity T p r (Nat.le_of_lt hr) i hpar, Int.zero_mul]
  · have hpar' : ((r + 1) + i.val) % 2 = 1 := by omega
    rw [clockMat_col0_parity T p (r + 1) hr i hpar', Int.mul_zero]

/-- **Theorem (`hhl_hankel_first_split_two_T_succ`)**:
    For all `T : Nat` (in particular all `T ≥ 1`) and all `p : Int`,
    the exact `(2T + 1)`-th return walk moment recovers the circuit signal `p`
    for the very first time: `((clockMat T p)^(2T + 1))_{0, 0} = p`. -/
theorem hhl_hankel_first_split_two_T_succ (T : Nat) (p : Int) :
    matPowInt (clockMat T p) (2 * T + 1) ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ = p := by
  let M := clockMat T p
  let z0 : Fin (T + 1) := ⟨0, Nat.zero_lt_succ T⟩
  let zT : Fin (T + 1) := ⟨T, Nat.lt_succ_self T⟩
  have hsplit : 2 * T + 1 = T + (T + 1) := by omega
  have hpow : matPowInt M (2 * T + 1) = matMul (matPowInt M T) (matMul M (matPowInt M T)) := by
    rw [hsplit, matPow_add_int, matPow_succ_left_int]
  rw [hpow]
  simp only [matMul]
  have hSymmT : ∀ i : Fin (T + 1), matPowInt M T z0 i = matPowInt M T i z0 := by
    intro i
    have htr : transpose (matPowInt M T) = matPowInt M T := by
      rw [transpose_matPow_int, clockMat_symm]
    have := congrFun (congrFun htr i) z0
    simpa [transpose] using this
  have hOuter : ∀ i : Fin (T + 1), i ≠ zT →
      matPowInt M T z0 i * finSum (fun j : Fin (T + 1) => M i j * matPowInt M T j z0) = 0 := by
    intro i hne
    rw [hSymmT i]
    have hiT : i.val ≠ T := fun h => hne (Fin.ext h)
    by_cases hpar : (T + i.val) % 2 = 1
    · rw [clockMat_col0_parity T p T (Nat.le_refl T) i hpar, Int.zero_mul]
    · have hinner : finSum (fun j : Fin (T + 1) => M i j * matPowInt M T j z0) = 0 := by
        apply finSum_int_eq_zero
        intro j
        change clockMat T p i j * matPowInt (clockMat T p) T j z0 = 0
        rw [clockMat_of_ne_T (Or.inl hiT)]
        split
        · rename_i hadj
          have hjpar : (T + j.val) % 2 = 1 := by omega
          rw [clockMat_col0_parity T p T (Nat.le_refl T) j hjpar, Int.mul_zero]
        · exact Int.zero_mul _
      rw [hinner, Int.mul_zero]
  rw [finSum_int_eq_single zT hOuter]
  rw [hSymmT zT]
  have hInnerT : ∀ j : Fin (T + 1), j ≠ zT → M zT j * matPowInt M T j z0 = 0 := by
    intro j hne
    have hjT : j.val ≠ T := fun h => hne (Fin.ext h)
    change clockMat T p zT j * matPowInt (clockMat T p) T j z0 = 0
    rw [clockMat_of_ne_T (Or.inr hjT)]
    split
    · rename_i hadj
      have hjpar : (T + j.val) % 2 = 1 := by
        dsimp [zT] at hadj
        omega
      rw [clockMat_col0_parity T p T (Nat.le_refl T) j hjpar, Int.mul_zero]
    · exact Int.zero_mul _
  rw [finSum_int_eq_single zT hInnerT]
  have hMT : M zT zT = p := by
    change clockMat T p zT zT = p
    unfold clockMat
    simp [zT]
  have hfront : matPowInt M T zT z0 = 1 := clockMat_last_eq_one T p
  rw [hMT, hfront]
  omega

/-! ### Part 2: Suite 1B — 2-Projector Krylov Invariance & Full `(T + 1) * N` Feynman-Kitaev Closure -/

/-- The 2-vector integer span `{ a • e0 + b • (Pi e0) | a, b : Int }` inside `Fin N → Int`. -/
def InTwoProjSpan {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) (v : Fin N → Int) : Prop :=
  ∃ a b : Int, v = vecAdd (vecScale a (e0 hN)) (vecScale b (matVecMul Pi (e0 hN)))

theorem inTwoProjSpan_e0 {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) :
    InTwoProjSpan hN Pi (e0 hN) := by
  refine ⟨1, 0, ?_⟩
  funext i
  simp [vecAdd, vecScale]

theorem inTwoProjSpan_zero {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) :
    InTwoProjSpan hN Pi (fun _ => 0) := by
  refine ⟨0, 0, ?_⟩
  funext i
  simp [vecAdd, vecScale]

theorem inTwoProjSpan_add {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) {u v : Fin N → Int}
    (hu : InTwoProjSpan hN Pi u) (hv : InTwoProjSpan hN Pi v) :
    InTwoProjSpan hN Pi (vecAdd u v) := by
  rcases hu with ⟨a1, b1, rfl⟩
  rcases hv with ⟨a2, b2, rfl⟩
  refine ⟨a1 + a2, b1 + b2, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  grind

theorem inTwoProjSpan_scale {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) (c : Int)
    {v : Fin N → Int} (hv : InTwoProjSpan hN Pi v) :
    InTwoProjSpan hN Pi (vecScale c v) := by
  rcases hv with ⟨a, b, rfl⟩
  refine ⟨c * a, c * b, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  grind

theorem inTwoProjSpan_finSum {N m : Nat} (hN : 0 < N) (Pi : Mat N N Int)
    (vs : Fin m → Fin N → Int) (hvs : ∀ k : Fin m, InTwoProjSpan hN Pi (vs k)) :
    InTwoProjSpan hN Pi (fun x => finSum (fun k : Fin m => vs k x)) := by
  induction m with
  | zero =>
      exact inTwoProjSpan_zero hN Pi
  | succ m ih =>
      have hprev := ih (fun k => vs k.castSucc) (fun k => hvs k.castSucc)
      have hlast := hvs (Fin.last m)
      exact inTwoProjSpan_add hN Pi hprev hlast

/-- For a symmetric scaled projector `Pi` (`Pi^T = Pi`, `Pi^2 = s • Pi`),
    the squared norm of `Pi e0` equals `s * Pi_{0, 0}`. -/
theorem scaled_projector_e0_norm_sq {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) (s : Int)
    (hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi) :
    vecDot (matVecMul Pi (e0 hN)) (matVecMul Pi (e0 hN)) = s * Pi ⟨0, hN⟩ ⟨0, hN⟩ := by
  let z0 : Fin N := ⟨0, hN⟩
  have hcol : ∀ i : Fin N, matVecMul Pi (e0 hN) i = Pi i z0 := by
    intro i
    simp only [matVecMul, e0, basisVec]
    have h : (fun j : Fin N => Pi i j * (if j = z0 then (1 : Int) else 0)) =
        (fun j : Fin N => if j = z0 then Pi i z0 else 0) := by
      funext j
      by_cases hj : j = z0
      · subst hj; simp
      · simp [hj]
    rw [h]
    exact finSum_int_single z0 (Pi i z0)
  have hrow : ∀ i : Fin N, Pi i z0 = Pi z0 i := by
    intro i
    have := congrFun (congrFun hSymm z0) i
    simpa [transpose] using this
  unfold vecDot
  have hdot : finSum (fun i : Fin N => matVecMul Pi (e0 hN) i * matVecMul Pi (e0 hN) i) =
      matMul Pi Pi z0 z0 := by
    simp only [matMul]
    apply finSum_int_congr
    intro i
    rw [hcol i]
    conv => lhs; arg 1; rw [hrow i]
  rw [hdot, hProj]
  rfl

/-- **Theorem (`two_projector_krylov_invariant`)**:
    For arbitrary dimension `N > 0` (e.g. `N = 2^n`) and any symmetric scaled projector
    `Pi : Mat N N Int` satisfying `Pi * Pi = s • Pi`, the 2-vector span
    `InTwoProjSpan hN Pi = { a • e0 + b • (Pi e0) | a, b : Int }` contains `e0`, is closed
    under linear combinations, and is strictly invariant under `Pi`, under the rank-1 input
    projector `Pi0 := rankOneE0 hN`, and under the input penalty `I - Pi0`. -/
theorem two_projector_krylov_invariant {N : Nat} (hN : 0 < N) (Pi : Mat N N Int) (s : Int)
    (_hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi) :
    InTwoProjSpan hN Pi (e0 hN) ∧
    (∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul Pi v)) ∧
    (∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul (rankOneE0 hN) v)) ∧
    (∀ v, InTwoProjSpan hN Pi v →
      InTwoProjSpan hN Pi (matVecMul (matSub (matId N) (rankOneE0 hN)) v)) := by
  let z0 : Fin N := ⟨0, hN⟩
  have hPi_inv : ∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul Pi v) := by
    intro v hv
    rcases hv with ⟨a, b, rfl⟩
    refine ⟨0, a + b * s, ?_⟩
    rw [matVecMul_add, matVecMul_scale, matVecMul_scale, ← matVecMul_mul, hProj, matVecMul_matScale]
    funext i
    simp only [vecAdd, vecScale]
    grind
  have hPi0_vec : ∀ w : Fin N → Int, matVecMul (rankOneE0 hN) w = vecScale (w z0) (e0 hN) := by
    intro w
    funext i
    simp only [matVecMul, rankOneE0, vecScale, e0, basisVec]
    by_cases hi : i = ⟨0, hN⟩
    · subst hi
      simp only [true_and, ↓reduceIte, Int.mul_one]
      have h : (fun j : Fin N => (if j = ⟨0, hN⟩ then (1 : Int) else 0) * w j) =
          (fun j : Fin N => if j = ⟨0, hN⟩ then w ⟨0, hN⟩ else 0) := by
        funext j
        by_cases hj : j = ⟨0, hN⟩
        · subst hj; simp
        · simp only [hj, ↓reduceIte, Int.zero_mul]
      rw [h]
      exact finSum_int_single ⟨0, hN⟩ (w ⟨0, hN⟩)
    · simp only [hi, false_and, ↓reduceIte, Int.zero_mul, Int.mul_zero]
      exact finSum_int_zero
  have hPi0_inv : ∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul (rankOneE0 hN) v) := by
    intro v _
    rw [hPi0_vec v]
    exact inTwoProjSpan_scale hN Pi (v z0) (inTwoProjSpan_e0 hN Pi)
  have hPen_inv : ∀ v, InTwoProjSpan hN Pi v →
      InTwoProjSpan hN Pi (matVecMul (matSub (matId N) (rankOneE0 hN)) v) := by
    intro v hv
    rw [matVecMul_matSub, matVecMul_id, hPi0_vec v]
    rcases hv with ⟨a, b, rfl⟩
    refine ⟨a - vecAdd (vecScale a (e0 hN)) (vecScale b (matVecMul Pi (e0 hN))) z0, b, ?_⟩
    funext i
    simp only [vecSub, vecAdd, vecScale]
    grind
  exact ⟨inTwoProjSpan_e0 hN Pi, hPi_inv, hPi0_inv, hPen_inv⟩

/-- Clock-data `2(T + 1)`-dimensional Krylov subspace `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`
    represented slice-by-slice on `Fin (T + 1) → Fin N → Int`. -/
def InTwoProjClockSpan (T : Nat) {N : Nat} (hN : 0 < N) (Pi : Mat N N Int)
    (ψ : Fin (T + 1) → Fin N → Int) : Prop :=
  ∀ t : Fin (T + 1), InTwoProjSpan hN Pi (ψ t)

/-- Full Feynman-Kitaev / HHL clock-data operator
    `M_clock ⊗ I_N + β_in · (|0⟩⟨0| ⊗ (I_N - Π_0)) + γ · (|T⟩⟨T| ⊗ Π)`
    acting on `Fin (T + 1) → Fin N → Int`. -/
def applyFKClockOp {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ : Int) (Pi : Mat N N Int)
    (ψ : Fin (T + 1) → Fin N → Int) : Fin (T + 1) → Fin N → Int :=
  fun t x =>
    finSum (fun t' : Fin (T + 1) => M_clock t t' * ψ t' x)
    + (if t = ⟨0, Nat.zero_lt_succ T⟩ then
         β_in * matVecMul (matSub (matId N) (rankOneE0 hN)) (ψ t) x
       else 0)
    + (if t = Fin.last T then
         γ * matVecMul Pi (ψ t) x
       else 0)

theorem fk_clock_krylov_invariant {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ s : Int) (Pi : Mat N N Int)
    (hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi)
    (ψ : Fin (T + 1) → Fin N → Int) (hψ : InTwoProjClockSpan T hN Pi ψ) :
    InTwoProjClockSpan T hN Pi (applyFKClockOp hN M_clock β_in γ Pi ψ) := by
  have ⟨_, hPi_inv, _, hPen_inv⟩ := two_projector_krylov_invariant hN Pi s hSymm hProj
  intro t
  have hHop : InTwoProjSpan hN Pi
      (fun x => finSum (fun t' : Fin (T + 1) => M_clock t t' * ψ t' x)) := by
    exact inTwoProjSpan_finSum hN Pi
      (fun t' => vecScale (M_clock t t') (ψ t'))
      (fun t' => inTwoProjSpan_scale hN Pi (M_clock t t') (hψ t'))
  have hIn : InTwoProjSpan hN Pi
      (fun x => if t = ⟨0, Nat.zero_lt_succ T⟩ then
          β_in * matVecMul (matSub (matId N) (rankOneE0 hN)) (ψ t) x else 0) := by
    by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
    · simp only [ht, ↓reduceIte]
      exact inTwoProjSpan_scale hN Pi β_in (hPen_inv (ψ ⟨0, Nat.zero_lt_succ T⟩) (hψ _))
    · simp only [ht, ↓reduceIte]
      exact inTwoProjSpan_zero hN Pi
  have hOut : InTwoProjSpan hN Pi
      (fun x => if t = Fin.last T then γ * matVecMul Pi (ψ t) x else 0) := by
    by_cases ht : t = Fin.last T
    · simp only [ht, ↓reduceIte]
      exact inTwoProjSpan_scale hN Pi γ (hPi_inv (ψ (Fin.last T)) (hψ _))
    · simp only [ht, ↓reduceIte]
      exact inTwoProjSpan_zero hN Pi
  exact inTwoProjSpan_add hN Pi (inTwoProjSpan_add hN Pi hHop hIn) hOut

private theorem div_lt_of_lt_mul_comm {k m n : Nat} (h : k < m * n) : k / n < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ h)

/-- Kronecker product `A ⊗ B` as a flattened `(m * n) × (m * n)` integer matrix. -/
def kronMat {m n : Nat} (hn : 0 < n) (A : Mat m m Int) (B : Mat n n Int) :
    Mat (m * n) (m * n) Int :=
  fun i j =>
    let ti : Fin m := ⟨i.val / n, div_lt_of_lt_mul_comm i.isLt⟩
    let xi : Fin n := ⟨i.val % n, Nat.mod_lt i.val hn⟩
    let tj : Fin m := ⟨j.val / n, div_lt_of_lt_mul_comm j.isLt⟩
    let xj : Fin n := ⟨j.val % n, Nat.mod_lt j.val hn⟩
    A ti tj * B xi xj

/-- Explicit `((T + 1) * N) × ((T + 1) * N)` Feynman-Kitaev / HHL clock matrix
    `M_clock ⊗ I_N + β_in · (E_{0,0} ⊗ (I_N - Π_0)) + γ · (E_{T,T} ⊗ Π)`. -/
def fkClockMat (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ : Int) (Pi : Mat N N Int) :
    Mat ((T + 1) * N) ((T + 1) * N) Int :=
  let e00 : Mat (T + 1) (T + 1) Int :=
    fun t1 t2 => if t1 = ⟨0, Nat.zero_lt_succ T⟩ ∧ t2 = ⟨0, Nat.zero_lt_succ T⟩ then 1 else 0
  let eTT : Mat (T + 1) (T + 1) Int :=
    fun t1 t2 => if t1 = Fin.last T ∧ t2 = Fin.last T then 1 else 0
  matAdd
    (matAdd
      (kronMat hN M_clock (matId N))
      (matScale β_in (kronMat hN e00 (matSub (matId N) (rankOneE0 hN)))))
    (matScale γ (kronMat hN eTT Pi))

/-- Flattened initial vector `|0⟩ ⊗ e0` in `Fin ((T + 1) * N) → Int`. -/
def flatE0 (T : Nat) {N : Nat} (hN : 0 < N) : Fin ((T + 1) * N) → Int :=
  basisVec ⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩

/-- Membership of a flattened vector `v : Fin ((T + 1) * N) → Int` in the
    `≤ 2(T + 1)`-dimensional subspace `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`. -/
def InFlatTwoProjClockSpan (T : Nat) {N : Nat} (hN : 0 < N) (Pi : Mat N N Int)
    (v : Fin ((T + 1) * N) → Int) : Prop :=
  InTwoProjClockSpan T hN Pi (fun t x => v (finProdIdx t x))

private theorem finProdIdx_div_mod {m n : Nat} (hn : 0 < n) (t : Fin m) (x : Fin n) :
    (finProdIdx t x).val / n = t.val ∧ (finProdIdx t x).val % n = x.val := by
  dsimp [finProdIdx]
  constructor
  · rw [Nat.mul_comm t.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  · rw [Nat.mul_comm t.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

private theorem matVecMul_kronMat_unflat {m n : Nat} (hn : 0 < n)
    (A : Mat m m Int) (B : Mat n n Int) (v : Fin (m * n) → Int) (t : Fin m) (x : Fin n) :
    matVecMul (kronMat hn A B) v (finProdIdx t x) =
      finSum (fun t' : Fin m => A t t' * matVecMul B (fun x' => v (finProdIdx t' x')) x) := by
  simp only [matVecMul]
  rw [finSum_int_prod]
  apply finSum_int_congr
  intro t'
  rw [← finSum_int_mul_left]
  apply finSum_int_congr
  intro x'
  have htx := finProdIdx_div_mod hn t x
  have htx' := finProdIdx_div_mod hn t' x'
  dsimp [kronMat]
  have h1 : (⟨(finProdIdx t x).val / n, div_lt_of_lt_mul_comm (finProdIdx t x).isLt⟩ : Fin m) = t :=
    Fin.ext htx.1
  have h2 : (⟨(finProdIdx t x).val % n, Nat.mod_lt _ hn⟩ : Fin n) = x :=
    Fin.ext htx.2
  have h3 : (⟨(finProdIdx t' x').val / n, div_lt_of_lt_mul_comm (finProdIdx t' x').isLt⟩ : Fin m) = t' :=
    Fin.ext htx'.1
  have h4 : (⟨(finProdIdx t' x').val % n, Nat.mod_lt _ hn⟩ : Fin n) = x' :=
    Fin.ext htx'.2
  rw [h1, h2, h3, h4]
  exact Int.mul_assoc _ _ _

theorem matVecMul_fkClockMat_eq_apply {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ : Int) (Pi : Mat N N Int)
    (v : Fin ((T + 1) * N) → Int) (t : Fin (T + 1)) (x : Fin N) :
    matVecMul (fkClockMat T hN M_clock β_in γ Pi) v (finProdIdx t x) =
      applyFKClockOp hN M_clock β_in γ Pi (fun t' x' => v (finProdIdx t' x')) t x := by
  unfold fkClockMat
  rw [matVecMul_matAdd, matVecMul_matAdd, matVecMul_matScale, matVecMul_matScale]
  simp only [vecAdd, vecScale]
  rw [matVecMul_kronMat_unflat hN, matVecMul_kronMat_unflat hN, matVecMul_kronMat_unflat hN]
  unfold applyFKClockOp
  congr 1
  · congr 1
    · apply finSum_int_congr
      intro t'
      rw [matVecMul_id]
    · by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
      · subst ht
        simp only [true_and, ↓reduceIte]
        have h : finSum (fun t' : Fin (T + 1) =>
            (if t' = ⟨0, Nat.zero_lt_succ T⟩ then (1 : Int) else 0) *
              matVecMul (matSub (matId N) (rankOneE0 hN)) (fun x' => v (finProdIdx t' x')) x) =
            matVecMul (matSub (matId N) (rankOneE0 hN)) (fun x' => v (finProdIdx ⟨0, Nat.zero_lt_succ T⟩ x')) x := by
          have hcongr : ∀ t' : Fin (T + 1),
              (if t' = ⟨0, Nat.zero_lt_succ T⟩ then (1 : Int) else 0) *
                matVecMul (matSub (matId N) (rankOneE0 hN)) (fun x' => v (finProdIdx t' x')) x =
              if t' = ⟨0, Nat.zero_lt_succ T⟩ then
                matVecMul (matSub (matId N) (rankOneE0 hN)) (fun x' => v (finProdIdx ⟨0, Nat.zero_lt_succ T⟩ x')) x
              else 0 := by
            intro t'
            by_cases ht' : t' = ⟨0, Nat.zero_lt_succ T⟩
            · subst ht'; simp only [↓reduceIte, Int.one_mul]
            · simp only [ht', ↓reduceIte, Int.zero_mul]
          rw [finSum_int_congr hcongr]
          exact finSum_int_single ⟨0, Nat.zero_lt_succ T⟩ _
        rw [h]
      · simp only [ht, false_and, ↓reduceIte, Int.zero_mul]
        rw [finSum_int_zero, Int.mul_zero]
  · by_cases ht : t = Fin.last T
    · subst ht
      simp only [true_and, ↓reduceIte]
      have h : finSum (fun t' : Fin (T + 1) =>
          (if t' = Fin.last T then (1 : Int) else 0) *
            matVecMul Pi (fun x' => v (finProdIdx t' x')) x) =
          matVecMul Pi (fun x' => v (finProdIdx (Fin.last T) x')) x := by
        have hcongr : ∀ t' : Fin (T + 1),
            (if t' = Fin.last T then (1 : Int) else 0) *
              matVecMul Pi (fun x' => v (finProdIdx t' x')) x =
            if t' = Fin.last T then
              matVecMul Pi (fun x' => v (finProdIdx (Fin.last T) x')) x
            else 0 := by
          intro t'
          by_cases ht' : t' = Fin.last T
          · subst ht'; simp only [↓reduceIte, Int.one_mul]
          · simp only [ht', ↓reduceIte, Int.zero_mul]
        rw [finSum_int_congr hcongr]
        exact finSum_int_single (Fin.last T) _
      rw [h]
    · simp only [ht, false_and, ↓reduceIte, Int.zero_mul]
      rw [finSum_int_zero, Int.mul_zero]

/-- **Theorem (`fk_clock_mat_pow_in_span`)**:
    For every `T, N` (`N > 0`), every clock matrix `M_clock`, every input penalty `β_in` and
    readout weight `γ`, every symmetric scaled projector `Pi` (`Pi^2 = s • Pi`), and EVERY
    power `k : Nat`, the `k`-th Krylov vector `A_FK^k (|0⟩ ⊗ e0)` lies inside the
    `≤ 2(T + 1)`-dimensional subspace `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`. -/
theorem fk_clock_mat_pow_in_span (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ s : Int) (Pi : Mat N N Int)
    (hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi) :
    ∀ k : Nat,
      InFlatTwoProjClockSpan T hN Pi
        (matVecMul (matPowInt (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN)) := by
  intro k
  induction k with
  | zero =>
      simp only [matPowInt, matPow]
      rw [matVecMul_id]
      intro t
      dsimp only
      by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
      · subst ht
        have heq : (fun x : Fin N => flatE0 T hN (finProdIdx ⟨0, Nat.zero_lt_succ T⟩ x)) = e0 hN := by
          funext x
          simp only [flatE0, e0, basisVec]
          by_cases hx : x = ⟨0, hN⟩
          · subst hx
            have hidx : finProdIdx (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) ⟨0, hN⟩ =
                ⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩ := by
              ext; simp [finProdIdx]
            simp only [hidx, ↓reduceIte]
          · have hne : finProdIdx (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) x ≠
                ⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩ := by
              intro h
              have hv := congrArg Fin.val h
              simp [finProdIdx] at hv
              exact hx (Fin.ext hv)
            simp only [hx, hne, ↓reduceIte]
        rw [heq]
        exact inTwoProjSpan_e0 hN Pi
      · have hzero : (fun x : Fin N => flatE0 T hN (finProdIdx t x)) = fun _ => 0 := by
          funext x
          simp only [flatE0, basisVec]
          have htpos : 0 < t.val := by
            have hne : t.val ≠ 0 := fun h => ht (Fin.ext h)
            omega
          have hpos : 0 < t.val * N + x.val := by
            have : 1 * N ≤ t.val * N := Nat.mul_le_mul_right N htpos
            omega
          have hne : finProdIdx t x ≠ ⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩ := by
            intro h
            have hv := congrArg Fin.val h
            simp only [finProdIdx] at hv
            omega
          simp only [hne, ↓reduceIte]
        rw [hzero]
        exact inTwoProjSpan_zero hN Pi
  | succ k ih =>
      rw [matPow_succ_left_int, matVecMul_mul]
      have hstep := fk_clock_krylov_invariant hN M_clock β_in γ s Pi hSymm hProj _ ih
      intro t
      dsimp only
      have heq : (fun x => matVecMul (fkClockMat T hN M_clock β_in γ Pi)
            (matVecMul (matPowInt (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN))
            (finProdIdx t x)) =
          applyFKClockOp hN M_clock β_in γ Pi
            (fun t' x' => matVecMul (matPowInt (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN)
              (finProdIdx t' x')) t := by
        funext x
        exact matVecMul_fkClockMat_eq_apply hN M_clock β_in γ Pi _ t x
      rw [heq]
      exact hstep t

/-- Conjugating by any invertible clock-controlled history operator `W` preserving `|0⟩ ⊗ e0`
    keeps every Krylov iterate of `A_phys = W · A_FK · W^{-1}` inside the `W`-image of the
    `≤ 2(T + 1)`-dimensional subspace `InFlatTwoProjClockSpan`. -/
theorem fk_history_conjugated_krylov_invariant (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) Int) (β_in γ s : Int) (Pi : Mat N N Int)
    (hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi)
    (W Winv : Mat ((T + 1) * N) ((T + 1) * N) Int)
    (hWW : matMul W Winv = matId ((T + 1) * N))
    (hWinvW : matMul Winv W = matId ((T + 1) * N))
    (hWinv0 : matVecMul Winv (flatE0 T hN) = flatE0 T hN) (k : Nat) :
    ∃ u : Fin ((T + 1) * N) → Int,
      InFlatTwoProjClockSpan T hN Pi u ∧
      matVecMul (matPowInt (matMul (matMul W (fkClockMat T hN M_clock β_in γ Pi)) Winv) k) (flatE0 T hN) =
        matVecMul W u := by
  refine ⟨matVecMul (matPowInt (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN),
    fk_clock_mat_pow_in_span T hN M_clock β_in γ s Pi hSymm hProj k, ?_⟩
  rw [matPow_conj_int W Winv _ hWW hWinvW k, matVecMul_mul, matVecMul_mul, hWinv0]

/-! ### Part 3: Suite 2A — Cellular `F_2`-Chain Complexes & Squier 2-Sphere Cohomology `H^2(D, Z_2)` -/

/-- Structural `F_2` sum (`xor`) over `Fin n`. -/
def xorSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem xorSum_false {n : Nat} : xorSum (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorSum, ih]

theorem xorSum_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    xorSum f = xorSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [xorSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem xorSum_xor {n : Nat} (f g : Fin n → Bool) :
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [xorSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      cases xorSum (fun i : Fin n => f i.castSucc) <;>
      cases xorSum (fun i : Fin n => g i.castSucc) <;>
      cases f (Fin.last n) <;>
      cases g (Fin.last n) <;> rfl

theorem xorSum_and_left {n : Nat} (c : Bool) (f : Fin n → Bool) :
    xorSum (fun i => c && f i) = (c && xorSum f) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
      simp only [xorSum]
      rw [ih (fun i => f i.castSucc)]
      cases c <;> cases xorSum (fun i : Fin n => f i.castSucc) <;> cases f (Fin.last n) <;> rfl

theorem xorSum_and_right {n : Nat} (f : Fin n → Bool) (c : Bool) :
    xorSum (fun i => f i && c) = (xorSum f && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
      simp only [xorSum]
      rw [ih (fun i => f i.castSucc)]
      cases c <;> cases xorSum (fun i : Fin n => f i.castSucc) <;> cases f (Fin.last n) <;> rfl

theorem xorSum_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorSum (fun i : Fin m => xorSum (fun j : Fin n => f i j)) =
    xorSum (fun j : Fin n => xorSum (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
      simp [xorSum, xorSum_false]
  | succ m ih =>
      simp only [xorSum]
      rw [ih (fun i j => f i.castSucc j)]
      rw [← xorSum_xor]

/-- Finite cellular `F_2`-chain complex `C_2 --d2--> C_1 --d1--> C_0` with `d1 ∘ d2 = 0`. -/
structure ChainComplex2 (n0 n1 n2 : Nat) where
  d1 : Fin n1 → Fin n0 → Bool   -- boundary of 1-cells
  d2 : Fin n2 → Fin n1 → Bool   -- boundary of 2-cells (confluence diamonds)
  d1_d2_zero : ∀ (f : Fin n2) (v : Fin n0), xorSum (fun e => d2 f e && d1 e v) = false

/-- A Squier 2-sphere is a 2-cycle `S ∈ ker ∂_2`. -/
def IsSquierSphere {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (S : Fin n2 → Bool) : Prop :=
  ∀ e : Fin n1, xorSum (fun f => S f && C.d2 f e) = false

instance {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (S : Fin n2 → Bool) :
    Decidable (IsSquierSphere C S) := by
  unfold IsSquierSphere
  infer_instance

/-- A 2-cochain `eps` (`false = +1`, `true = -1`) is flat (a coboundary `eps = δ^1 phi`)
    when realizable by an edge-phase gauge `phi : Fin n1 → Bool`. -/
def IsCoboundary {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (eps : Fin n2 → Bool) : Prop :=
  ∃ phi : Fin n1 → Bool, ∀ f : Fin n2, xorSum (fun e => C.d2 f e && phi e) = eps f

/-- Holonomy of a 2-cochain `eps` evaluated over a 2-chain `S`: `∑_{f ∈ S} eps(f) (mod 2)`. -/
def sphereHolonomy {n2 : Nat} (S eps : Fin n2 → Bool) : Bool :=
  xorSum (fun f => S f && eps f)

/-- **Theorem (`coboundary_holonomy_trivial`)**:
    Every coboundary `eps = δ^1 phi` has trivial holonomy (`false`, i.e. `+1`)
    around every Squier 2-sphere `S ∈ ker ∂_2`. -/
theorem coboundary_holonomy_trivial {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2)
    (S eps : Fin n2 → Bool)
    (hCob : IsCoboundary C eps) (hSph : IsSquierSphere C S) :
    sphereHolonomy S eps = false := by
  rcases hCob with ⟨phi, hphi⟩
  unfold sphereHolonomy
  calc xorSum (fun f => S f && eps f)
      = xorSum (fun f => S f && xorSum (fun e => C.d2 f e && phi e)) := by
          apply xorSum_congr; intro f; rw [hphi f]
    _ = xorSum (fun f => xorSum (fun e => S f && (C.d2 f e && phi e))) := by
          apply xorSum_congr; intro f; rw [xorSum_and_left]
    _ = xorSum (fun e => xorSum (fun f => S f && (C.d2 f e && phi e))) :=
          xorSum_comm _
    _ = xorSum (fun e => xorSum (fun f => (S f && C.d2 f e) && phi e)) := by
          apply xorSum_congr; intro e
          apply xorSum_congr; intro f
          exact (Bool.and_assoc _ _ _).symm
    _ = xorSum (fun e => xorSum (fun f => S f && C.d2 f e) && phi e) := by
          apply xorSum_congr; intro e; rw [xorSum_and_right]
    _ = xorSum (fun e => false && phi e) := by
          apply xorSum_congr; intro e; rw [hSph e]
    _ = xorSum (fun _ => false) := by
          apply xorSum_congr; intro e; rfl
    _ = false := xorSum_false

/-- **Theorem (`squier_sphere_frustrates_coboundary`)**:
    Contrapositive exact cohomological obstruction: any Squier 2-sphere with odd `-1`
    holonomy (`sphereHolonomy S eps = true`) proves `[eps] ≠ 0 ∈ H^2(D, Z_2)`. -/
theorem squier_sphere_frustrates_coboundary {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2)
    (S eps : Fin n2 → Bool)
    (hSph : IsSquierSphere C S) (hHol : sphereHolonomy S eps = true) :
    ¬ IsCoboundary C eps := by
  intro hCob
  have hFalse := coboundary_holonomy_trivial C S eps hCob hSph
  rw [hHol] at hFalse
  exact Bool.noConfusion hFalse

/-! ### Part 4: Suite 2B — Explicit `Idemp {aa -> a}` on `"aaaa"` Frustrated Squier 2-Sphere Witness -/

/-- Vertices of `Idemp("aaaa")`: `0 = "aaaa"`, `1 = "aaa"`, `2 = "aa"`, `3 = "a"`.
    Edges (`Fin 6`):
    - `0`: `("aaaa", pos=0, "aaa")` (`0 -> 1`)
    - `1`: `("aaaa", pos=1, "aaa")` (`0 -> 1`)
    - `2`: `("aaaa", pos=2, "aaa")` (`0 -> 1`)
    - `3`: `("aaa",  pos=0, "aa")`  (`1 -> 2`)
    - `4`: `("aaa",  pos=1, "aa")`  (`1 -> 2`)
    - `5`: `("aa",   pos=0, "a")`   (`2 -> 3`) -/
def idempA4_d1 : Fin 6 → Fin 4 → Bool := fun e v =>
  match e.val, v.val with
  | 0, 0 | 0, 1 => true
  | 1, 0 | 1, 1 => true
  | 2, 0 | 2, 1 => true
  | 3, 1 | 3, 2 => true
  | 4, 1 | 4, 2 => true
  | 5, 2 | 5, 3 => true
  | _, _ => false

/-- 2-cells of `Idemp("aaaa")` (`Fin 4`):
    - `0`: critical-pair digon `e0 ⇔ e1` on `"aaaa"` (offset 0)
    - `1`: critical-pair digon `e1 ⇔ e2` on `"aaaa"` (offset 1)
    - `2`: critical-pair digon `e3 ⇔ e4` on `"aaa"`  (offset 0)
    - `3`: Peiffer disjoint-redex square `(e0, e4) ⇔ (e2, e3)` on `"aaaa"` (pos 0 & 2) -/
def idempA4_d2 : Fin 4 → Fin 6 → Bool := fun f e =>
  match f.val, e.val with
  | 0, 0 | 0, 1 => true
  | 1, 1 | 1, 2 => true
  | 2, 3 | 2, 4 => true
  | 3, 0 | 3, 2 | 3, 3 | 3, 4 => true
  | _, _ => false

/-- Verified cellular `F_2`-chain complex for the globally confluent `Idemp {aa -> a}`
    multiway slice starting at `"aaaa"`. -/
def idempA4Complex : ChainComplex2 4 6 4 where
  d1 := idempA4_d1
  d2 := idempA4_d2
  d1_d2_zero := by decide

/-- The fundamental 4-face Squier 2-sphere `S = f0 + f1 + f2 + f3` of `Idemp("aaaa")`. -/
def idempA4Sphere : Fin 4 → Bool := fun _ => true

/-- Uniform 2-cochain `(epsCrit, epsPeif)` assigning `epsCrit` to the 3 critical digons
    and `epsPeif` to the Peiffer square. -/
def idempA4UniformEps (epsCrit epsPeif : Bool) : Fin 4 → Bool := fun f =>
  match f.val with
  | 3 => epsPeif
  | _ => epsCrit

/-- `eps = (-1, +1)`: critical digons `-1` (`true`), Peiffer square `+1` (`false`). -/
def idempA4EpsCritNeg : Fin 4 → Bool := idempA4UniformEps true false

/-- `eps = (+1, -1)`: critical digons `+1` (`false`), Peiffer square `-1` (`true`). -/
def idempA4EpsPeifNeg : Fin 4 → Bool := idempA4UniformEps false true

/-- `eps = (-1, -1)`: all 4 faces `-1` (`true`), realized by the simplicial face-map gauge. -/
def idempA4EpsBothNeg : Fin 4 → Bool := idempA4UniformEps true true

/-- Simplicial face-map edge gauge `phi(a^k, pos) = (-1)^pos` realizing `(-1, -1)`. -/
def idempA4SimplicialPhi : Fin 6 → Bool := fun e =>
  match e.val with
  | 1 | 4 => true
  | _ => false

theorem idemp_a4_is_sphere : IsSquierSphere idempA4Complex idempA4Sphere := by
  decide

/-- **Theorem (`idemp_a4_frustrated_witness`)**:
    In the globally confluent `Idemp {aa -> a}` multiway 2-complex on `"aaaa"`,
    `S = fun _ => true` is a Squier 2-sphere (`S ∈ ker ∂_2`) whose holonomy is `-1` (`true`)
    for BOTH `eps = (-1, +1)` and `eps = (+1, -1)`, obstructing any edge-phase gauge `phi`. -/
theorem idemp_a4_frustrated_witness :
    IsSquierSphere idempA4Complex idempA4Sphere ∧
    sphereHolonomy idempA4Sphere idempA4EpsCritNeg = true ∧
    ¬ IsCoboundary idempA4Complex idempA4EpsCritNeg ∧
    sphereHolonomy idempA4Sphere idempA4EpsPeifNeg = true ∧
    ¬ IsCoboundary idempA4Complex idempA4EpsPeifNeg := by
  have hSph : IsSquierSphere idempA4Complex idempA4Sphere := idemp_a4_is_sphere
  have hHol1 : sphereHolonomy idempA4Sphere idempA4EpsCritNeg = true := by decide
  have hHol2 : sphereHolonomy idempA4Sphere idempA4EpsPeifNeg = true := by decide
  exact ⟨hSph,
    hHol1, squier_sphere_frustrates_coboundary idempA4Complex idempA4Sphere idempA4EpsCritNeg hSph hHol1,
    hHol2, squier_sphere_frustrates_coboundary idempA4Complex idempA4Sphere idempA4EpsPeifNeg hSph hHol2⟩

/-- Complement: `eps = (-1, -1)` has trivial holonomy on `Idemp("aaaa")` and IS realized
    by the simplicial face-map edge gauge `phi(a^k, i) = (-1)^i`. -/
theorem idemp_a4_simplicial_flat :
    sphereHolonomy idempA4Sphere idempA4EpsBothNeg = false ∧
    IsCoboundary idempA4Complex idempA4EpsBothNeg := by
  refine ⟨by decide, ⟨idempA4SimplicialPhi, by decide⟩⟩

/-! ### Part 5: Suite 2C — Scalar-Curvature Unitary / Invertible Connection No-Go -/

/-- Sign map `{false ↦ +1, true ↦ -1}` from `(Bool, xor)` to `(Int, *)`. -/
def signInt (b : Bool) : Int :=
  if b then -1 else 1

theorem signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

theorem signInt_sq (b : Bool) : signInt b * signInt b = 1 := by
  cases b <;> rfl

theorem signInt_true : signInt true = -1 := rfl
theorem signInt_false : signInt false = 1 := rfl

/-- Composing `L` scalar diamond flip identities `P_{k+1} = ± P_k` multiplies `P_0` by the
    product of signs (`signInt (xorSum sgn)`). -/
theorem scalar_loop_prod {d L : Nat} (P : Fin (L + 1) → Mat d d Int) (sgn : Fin L → Bool)
    (hstep : ∀ k : Fin L, P k.succ = matScale (signInt (sgn k)) (P k.castSucc)) :
    P (Fin.last L) = matScale (signInt (xorSum sgn)) (P ⟨0, Nat.zero_lt_succ L⟩) := by
  induction L with
  | zero =>
      simp only [xorSum, signInt_false, matScale_one_int]
      rfl
  | succ L ih =>
      have hprev := ih (fun k : Fin (L + 1) => P k.castSucc) (fun k : Fin L => sgn k.castSucc)
        (fun k => hstep k.castSucc)
      have hlast := hstep (Fin.last L)
      have hsuccLast : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
      rw [hsuccLast] at hlast
      rw [hlast]
      change matScale (signInt (sgn (Fin.last L))) (P (Fin.last L).castSucc) = _
      rw [hprev, matScale_scale_int]
      have h0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)).castSucc =
          ⟨0, Nat.zero_lt_succ (L + 1)⟩ := rfl
      rw [h0]
      simp only [xorSum, signInt_xor, Int.mul_comm]

theorem mat_eq_neg_zero {d : Nat} {M : Mat d d Int} (h : M = matScale (-1 : Int) M) :
    M = matZero d d := by
  funext i j
  have hij := congrFun (congrFun h i) j
  simp only [matScale, matZero] at hij ⊢
  omega

/-- **Theorem (`scalar_curvature_loop_no_invertible_connection`)**:
    Around ANY closed `L`-step loop of scalar diamond flips with odd `-1` holonomy
    (`xorSum sgn = true`), the initial path matrix `P 0` is forced to vanish (`P 0 = 0`),
    forbidding both invertibility (`M_inv * P 0 = I_d` for any `d ≥ 1`) and preservation
    of any nonzero vector (`matVecMul (P 0) v ≠ 0`). -/
theorem scalar_curvature_loop_no_invertible_connection {d L : Nat}
    (P : Fin (L + 1) → Mat d d Int) (sgn : Fin L → Bool)
    (hstep : ∀ k : Fin L, P k.succ = matScale (signInt (sgn k)) (P k.castSucc))
    (hclose : P (Fin.last L) = P ⟨0, Nat.zero_lt_succ L⟩)
    (hodd : xorSum sgn = true) :
    P ⟨0, Nat.zero_lt_succ L⟩ = matZero d d ∧
    (1 ≤ d → ¬ ∃ M_inv : Mat d d Int, matMul M_inv (P ⟨0, Nat.zero_lt_succ L⟩) = matId d) ∧
    (∀ v : Fin d → Int, matVecMul (P ⟨0, Nat.zero_lt_succ L⟩) v = fun _ => 0) := by
  have hprod := scalar_loop_prod P sgn hstep
  rw [hclose, hodd, signInt_true] at hprod
  have hzero : P ⟨0, Nat.zero_lt_succ L⟩ = matZero d d := mat_eq_neg_zero hprod
  refine ⟨hzero, ?_, ?_⟩
  · intro hd hinv
    rcases hinv with ⟨M_inv, hM⟩
    rw [hzero, matMul_zero_right_int] at hM
    have h00 := congrFun (congrFun hM ⟨0, hd⟩) ⟨0, hd⟩
    simp [matZero, matId] at h00
  · intro v
    rw [hzero]
    funext i
    simp only [matVecMul, matZero, Int.zero_mul]
    exact finSum_int_zero

/-- Scalar diamond-curvature relations on an edge connection `rho : Fin 6 → Mat d d Int`
    for all 4 confluence diamonds of `Idemp("aaaa")`:
    - `f0`: `rho(e0) = s_crit · rho(e1)`
    - `f1`: `rho(e1) = s_crit · rho(e2)`
    - `f2`: `rho(e3) = s_crit · rho(e4)`
    - `f3`: `rho(e0) * rho(e4) = s_peif · (rho(e2) * rho(e3))` -/
structure SatisfiesIdempA4DiamondsInt {d : Nat} (epsCrit epsPeif : Bool)
    (rho : Fin 6 → Mat d d Int) : Prop where
  f0 : rho 0 = matScale (signInt epsCrit) (rho 1)
  f1 : rho 1 = matScale (signInt epsCrit) (rho 2)
  f2 : rho 3 = matScale (signInt epsCrit) (rho 4)
  f3 : matMul (rho 0) (rho 4) = matScale (signInt epsPeif) (matMul (rho 2) (rho 3))

/-- Path product `rho(p0)` for the maximal reduction path `p0 = e0 · e4 · e5 : aaaa -> aaa -> aa -> a`. -/
def idempA4Path0Int {d : Nat} (rho : Fin 6 → Mat d d Int) : Mat d d Int :=
  matMul (matMul (rho 0) (rho 4)) (rho 5)

/-- Explicit 4-diamond flip sequence around the Squier 2-sphere of `Idemp("aaaa")`
    from `p0 = e0 · e4 · e5` back to `p0`:
    `e0·e4·e5 —[f0]→ e1·e4·e5 —[f1]→ e2·e4·e5 —[f2]→ e2·e3·e5 —[f3]→ e0·e4·e5`. -/
def idempA4SphereLoopInt {d : Nat} (rho : Fin 6 → Mat d d Int) : Fin 5 → Mat d d Int
  | ⟨0, _⟩ => matMul (matMul (rho 0) (rho 4)) (rho 5)
  | ⟨1, _⟩ => matMul (matMul (rho 1) (rho 4)) (rho 5)
  | ⟨2, _⟩ => matMul (matMul (rho 2) (rho 4)) (rho 5)
  | ⟨3, _⟩ => matMul (matMul (rho 2) (rho 3)) (rho 5)
  | ⟨4, _⟩ => matMul (matMul (rho 0) (rho 4)) (rho 5)

/-- **Theorem (`frustrated_sphere_no_invertible_connection`)**:
    For ANY dimension `d ≥ 1` and ANY frustrated uniform orientation `(epsCrit, epsPeif)`
    with `xor epsCrit epsPeif = true` (covering BOTH `(-1, +1)` and `(+1, -1)`):
    1. Composing the 4 scalar diamond relations around the Squier 2-sphere of `Idemp("aaaa")`
       forces `rho(p0) = -rho(p0)`, hence `rho(p0) = 0`.
    2. Consequently, NO matrix connection `rho : Fin 6 → Mat d d Int` whose edges are
       invertible (or whose path `p0` has a left inverse `M_inv * rho(p0) = I_d`) can realize
       the frustrated curvature, and NO connection can map any vector `v` to a nonzero vector. -/
theorem frustrated_sphere_no_invertible_connection {d : Nat} (hd : 1 ≤ d)
    (epsCrit epsPeif : Bool) (hfrust : xor epsCrit epsPeif = true)
    (rho : Fin 6 → Mat d d Int) (hD : SatisfiesIdempA4DiamondsInt epsCrit epsPeif rho) :
    idempA4Path0Int rho = matZero d d ∧
    (¬ ∃ M_inv : Mat d d Int, matMul M_inv (idempA4Path0Int rho) = matId d) ∧
    (¬ ∃ inv : Fin 6 → Mat d d Int, ∀ e : Fin 6, matMul (inv e) (rho e) = matId d) ∧
    (∀ v : Fin d → Int, matVecMul (idempA4Path0Int rho) v = fun _ => 0) := by
  let sgn : Fin 4 → Bool := idempA4UniformEps epsCrit epsPeif
  have hodd : xorSum sgn = true := by
    cases epsCrit <;> cases epsPeif <;> first | contradiction | decide
  have hstep : ∀ k : Fin 4,
      idempA4SphereLoopInt rho k.succ =
        matScale (signInt (sgn k)) (idempA4SphereLoopInt rho k.castSucc) := by
    intro k
    have hinv_c : ∀ A : Mat d d Int,
        matScale (signInt epsCrit) (matScale (signInt epsCrit) A) = A := by
      intro A
      rw [matScale_scale_int, signInt_sq, matScale_one_int]
    match k with
    | ⟨0, _⟩ =>
      change matMul (matMul (rho 1) (rho 4)) (rho 5) =
        matScale (signInt epsCrit) (matMul (matMul (rho 0) (rho 4)) (rho 5))
      rw [hD.f0, matMul_scale_left_int, matMul_scale_left_int, hinv_c]
    | ⟨1, _⟩ =>
      change matMul (matMul (rho 2) (rho 4)) (rho 5) =
        matScale (signInt epsCrit) (matMul (matMul (rho 1) (rho 4)) (rho 5))
      rw [hD.f1, matMul_scale_left_int, matMul_scale_left_int, hinv_c]
    | ⟨2, _⟩ =>
      change matMul (matMul (rho 2) (rho 3)) (rho 5) =
        matScale (signInt epsCrit) (matMul (matMul (rho 2) (rho 4)) (rho 5))
      rw [hD.f2, matMul_scale_right_int, matMul_scale_left_int]
    | ⟨3, _⟩ =>
      change matMul (matMul (rho 0) (rho 4)) (rho 5) =
        matScale (signInt epsPeif) (matMul (matMul (rho 2) (rho 3)) (rho 5))
      rw [hD.f3, matMul_scale_left_int]
  have ⟨hzero, hnoInv, hvec0⟩ :=
    scalar_curvature_loop_no_invertible_connection
      (idempA4SphereLoopInt rho) sgn hstep rfl hodd
  have hnoEdgeInv : ¬ ∃ inv : Fin 6 → Mat d d Int, ∀ e : Fin 6, matMul (inv e) (rho e) = matId d := by
    intro ⟨inv, hinv⟩
    apply hnoInv hd
    refine ⟨matMul (inv 5) (matMul (inv 4) (inv 0)), ?_⟩
    change matMul (matMul (inv 5) (matMul (inv 4) (inv 0))) (matMul (matMul (rho 0) (rho 4)) (rho 5)) = matId d
    calc matMul (matMul (inv 5) (matMul (inv 4) (inv 0))) (matMul (matMul (rho 0) (rho 4)) (rho 5))
        = matMul (inv 5) (matMul (matMul (inv 4) (inv 0)) (matMul (matMul (rho 0) (rho 4)) (rho 5))) :=
            matMul_assoc_int _ _ _
      _ = matMul (inv 5) (matMul (matMul (matMul (inv 4) (inv 0)) (matMul (rho 0) (rho 4))) (rho 5)) := by
            rw [← matMul_assoc_int (matMul (inv 4) (inv 0)) (matMul (rho 0) (rho 4)) (rho 5)]
      _ = matMul (inv 5) (matMul (matMul (inv 4) (matMul (matMul (inv 0) (rho 0)) (rho 4))) (rho 5)) := by
            rw [matMul_assoc_int (inv 4) (inv 0) (matMul (rho 0) (rho 4)),
                ← matMul_assoc_int (inv 0) (rho 0) (rho 4)]
      _ = matMul (inv 5) (matMul (matMul (inv 4) (rho 4)) (rho 5)) := by
            rw [hinv 0, matMul_id_left_int]
      _ = matMul (inv 5) (rho 5) := by
            rw [hinv 4, matMul_id_left_int]
      _ = matId d := hinv 5
  exact ⟨hzero, hnoInv hd, hnoEdgeInv, hvec0⟩

/-! ### Part 6: Exact `Dyadic` (`Z[1/sqrt(2)]`) Orthogonal Connection No-Go Corollary -/

/-- Sign map `{false ↦ +1, true ↦ -1}` into the exact Giles-Selinger ring `Dyadic`. -/
def signDyadic (b : Bool) : Dyadic :=
  if b then Dyadic.ofInt (-1) else Dyadic.one

private theorem dyadic_eq_neg_zero {x : Dyadic} (h : x ≈ Dyadic.neg x) : x ≈ Dyadic.zero := by
  have ha := h.1
  have hb := h.2
  dsimp [Dyadic.neg] at ha hb
  have hpos : Dyadic.pow2Int x.k ≠ 0 := Dyadic.pow2Int_ne_zero x.k
  have ha0 : (x.a + x.a) * Dyadic.pow2Int x.k = 0 := by
    rw [Int.add_mul]
    have : (-x.a) * Dyadic.pow2Int x.k = -(x.a * Dyadic.pow2Int x.k) := Int.neg_mul _ _
    omega
  have hb0 : (x.b + x.b) * Dyadic.pow2Int x.k = 0 := by
    rw [Int.add_mul]
    have : (-x.b) * Dyadic.pow2Int x.k = -(x.b * Dyadic.pow2Int x.k) := Int.neg_mul _ _
    omega
  have hxa : x.a = 0 := by
    cases Int.mul_eq_zero.mp ha0 with
    | inl h2 => omega
    | inr hp => exact absurd hp hpos
  have hxb : x.b = 0 := by
    cases Int.mul_eq_zero.mp hb0 with
    | inl h2 => omega
    | inr hp => exact absurd hp hpos
  constructor <;> simp [Dyadic.zero, hxa, hxb]

private theorem finSum_dyadic_mul_left {n : Nat} (c : Dyadic) (f : Fin n → Dyadic) :
    finSum (fun i : Fin n => Dyadic.mul c (f i)) ≈ Dyadic.mul c (finSum f) := by
  induction n with
  | zero => exact Dyadic.equiv_symm (Dyadic.mul_zero c)
  | succ n ih =>
      simp only [finSum]
      refine Dyadic.equiv_trans (Dyadic.add_congr (ih (fun i => f i.castSucc)) (Dyadic.equiv_refl _)) ?_
      exact Dyadic.equiv_symm (Dyadic.left_distrib c _ _)

private theorem finSum_dyadic_mul_right {n : Nat} (f : Fin n → Dyadic) (c : Dyadic) :
    finSum (fun i : Fin n => Dyadic.mul (f i) c) ≈ Dyadic.mul (finSum f) c := by
  induction n with
  | zero => exact Dyadic.equiv_symm (Dyadic.zero_mul c)
  | succ n ih =>
      simp only [finSum]
      refine Dyadic.equiv_trans (Dyadic.add_congr (ih (fun i => f i.castSucc)) (Dyadic.equiv_refl _)) ?_
      exact Dyadic.equiv_symm (Dyadic.right_distrib _ _ c)

private theorem finSum_dyadic_add {n : Nat} (f g : Fin n → Dyadic) :
    finSum (fun i : Fin n => Dyadic.add (f i) (g i)) ≈ Dyadic.add (finSum f) (finSum g) := by
  induction n with
  | zero => exact Dyadic.equiv_symm (Dyadic.add_zero Dyadic.zero)
  | succ n ih =>
      simp only [finSum]
      let sf := finSum (fun i : Fin n => f i.castSucc)
      let sg := finSum (fun i : Fin n => g i.castSucc)
      let fl := f (Fin.last n)
      let gl := g (Fin.last n)
      have h1 : Dyadic.add (finSum (fun i : Fin n => Dyadic.add (f i.castSucc) (g i.castSucc)))
          (Dyadic.add fl gl) ≈ Dyadic.add (Dyadic.add sf sg) (Dyadic.add fl gl) :=
        Dyadic.add_congr (ih (fun i => f i.castSucc) (fun i => g i.castSucc))
          (Dyadic.equiv_refl (Dyadic.add fl gl))
      have hA := Dyadic.add_assoc sf sg (Dyadic.add fl gl)
      have hB : Dyadic.add sg (Dyadic.add fl gl) ≈ Dyadic.add fl (Dyadic.add sg gl) :=
        Dyadic.equiv_trans (Dyadic.equiv_symm (Dyadic.add_assoc sg fl gl))
          (Dyadic.equiv_trans (Dyadic.add_congr (Dyadic.add_comm sg fl) (Dyadic.equiv_refl gl))
            (Dyadic.add_assoc fl sg gl))
      exact Dyadic.equiv_trans h1
        (Dyadic.equiv_trans hA
          (Dyadic.equiv_trans (Dyadic.add_congr (Dyadic.equiv_refl sf) hB)
            (Dyadic.equiv_symm (Dyadic.add_assoc sf fl (Dyadic.add sg gl)))))

private theorem finSum_dyadic_comm {m n : Nat} (f : Fin m → Fin n → Dyadic) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) ≈
    finSum (fun j : Fin n => finSum (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
      simp only [finSum]
      exact Dyadic.equiv_symm finSum_dyadic_zero
  | succ m ih =>
      simp only [finSum]
      refine Dyadic.equiv_trans (Dyadic.add_congr (ih (fun i j => f i.castSucc j)) (Dyadic.equiv_refl _)) ?_
      exact Dyadic.equiv_symm (finSum_dyadic_add _ _)

private theorem matMul_congr_dyadic {m k n : Nat} {A1 A2 : Mat m k Dyadic} {B1 B2 : Mat k n Dyadic}
    (hA : MatEquiv A1 A2) (hB : MatEquiv B1 B2) :
    MatEquiv (matMul A1 B1) (matMul A2 B2) := by
  intro i j
  apply finSum_dyadic_congr
  intro l
  exact Dyadic.mul_congr (hA i l) (hB l j)

private theorem matMul_assoc_dyadic {a b c d : Nat}
    (A : Mat a b Dyadic) (B : Mat b c Dyadic) (C : Mat c d Dyadic) :
    MatEquiv (matMul (matMul A B) C) (matMul A (matMul B C)) := by
  intro i j
  simp only [matMul]
  have h1 : finSum (fun l : Fin c => Dyadic.mul (finSum (fun k : Fin b => Dyadic.mul (A i k) (B k l))) (C l j)) ≈
      finSum (fun l : Fin c => finSum (fun k : Fin b => Dyadic.mul (Dyadic.mul (A i k) (B k l)) (C l j))) := by
    apply finSum_dyadic_congr; intro l
    exact Dyadic.equiv_symm (finSum_dyadic_mul_right _ _)
  have h2 := finSum_dyadic_comm (fun l : Fin c => fun k : Fin b => Dyadic.mul (Dyadic.mul (A i k) (B k l)) (C l j))
  have h3 : finSum (fun k : Fin b => finSum (fun l : Fin c => Dyadic.mul (Dyadic.mul (A i k) (B k l)) (C l j))) ≈
      finSum (fun k : Fin b => finSum (fun l : Fin c => Dyadic.mul (A i k) (Dyadic.mul (B k l) (C l j)))) := by
    apply finSum_dyadic_congr; intro k
    apply finSum_dyadic_congr; intro l
    exact Dyadic.mul_assoc _ _ _
  have h4 : finSum (fun k : Fin b => finSum (fun l : Fin c => Dyadic.mul (A i k) (Dyadic.mul (B k l) (C l j)))) ≈
      finSum (fun k : Fin b => Dyadic.mul (A i k) (finSum (fun l : Fin c => Dyadic.mul (B k l) (C l j)))) := by
    apply finSum_dyadic_congr; intro k
    exact finSum_dyadic_mul_left _ _
  exact Dyadic.equiv_trans h1 (Dyadic.equiv_trans h2 (Dyadic.equiv_trans h3 h4))

private theorem matMul_id_left_dyadic {m n : Nat} (A : Mat m n Dyadic) :
    MatEquiv (matMul (matId m) A) A := by
  intro i j
  simp only [matMul, matId]
  have h1 : finSum (fun l : Fin m => Dyadic.mul (if i = l then (1 : Dyadic) else 0) (A l j)) ≈
      finSum (fun l : Fin m => if l = i then A i j else Dyadic.zero) := by
    apply finSum_dyadic_congr
    intro l
    by_cases hli : l = i
    · subst hli; simp; exact Dyadic.one_mul (A l j)
    · have hil : i ≠ l := fun h => hli h.symm
      simp [hli, hil]
      exact Dyadic.zero_mul (A l j)
  exact Dyadic.equiv_trans h1 (finSum_dyadic_single i (A i j))

private theorem matMul_zero_right_dyadic {m k n : Nat} (A : Mat m k Dyadic) :
    MatEquiv (matMul A (matZero k n)) (matZero m n) := by
  intro i j
  simp only [matMul, matZero]
  have h1 : finSum (fun l : Fin k => Dyadic.mul (A i l) Dyadic.zero) ≈
      finSum (fun _ : Fin k => Dyadic.zero) := by
    apply finSum_dyadic_congr; intro l; exact Dyadic.mul_zero (A i l)
  exact Dyadic.equiv_trans h1 finSum_dyadic_zero

private theorem matMul_scale_right_dyadic {m k n : Nat} (c : Dyadic)
    (A : Mat m k Dyadic) (B : Mat k n Dyadic) :
    MatEquiv (matMul A (matScale c B)) (matScale c (matMul A B)) := by
  intro i j
  simp only [matMul, matScale]
  have h1 : finSum (fun l : Fin k => Dyadic.mul (A i l) (Dyadic.mul c (B l j))) ≈
      finSum (fun l : Fin k => Dyadic.mul c (Dyadic.mul (A i l) (B l j))) := by
    apply finSum_dyadic_congr; intro l
    refine Dyadic.equiv_trans (Dyadic.equiv_symm (Dyadic.mul_assoc _ _ _)) ?_
    refine Dyadic.equiv_trans (Dyadic.mul_congr (Dyadic.mul_comm _ _) (Dyadic.equiv_refl _)) ?_
    exact Dyadic.mul_assoc _ _ _
  exact Dyadic.equiv_trans h1 (finSum_dyadic_mul_left c _)

/-- Scalar diamond-curvature relations modulo `MatEquiv` on a `Dyadic` matrix connection. -/
structure SatisfiesIdempA4DiamondsDyadic {d : Nat} (epsCrit epsPeif : Bool)
    (U : Fin 6 → Mat d d Dyadic) : Prop where
  f0 : MatEquiv (U 0) (matScale (signDyadic epsCrit) (U 1))
  f1 : MatEquiv (U 1) (matScale (signDyadic epsCrit) (U 2))
  f2 : MatEquiv (U 3) (matScale (signDyadic epsCrit) (U 4))
  f3 : MatEquiv (matMul (U 0) (U 4)) (matScale (signDyadic epsPeif) (matMul (U 2) (U 3)))

/-- **Theorem (`frustrated_sphere_no_orthogonal_dyadic_connection`)**:
    Over the exact quantum gate ring `Z[1/sqrt(2)]` (`Dyadic`), for ANY dimension `d ≥ 1`
    and ANY frustrated curvature `xor epsCrit epsPeif = true` on `Idemp("aaaa")`,
    NO orthogonal edge connection `U : Fin 6 → Mat d d Dyadic` (`U_e^T U_e ≈ I_d`)
    can satisfy the 4 scalar diamond-curvature relations modulo `MatEquiv`. -/
theorem frustrated_sphere_no_orthogonal_dyadic_connection {d : Nat} (hd : 1 ≤ d)
    (epsCrit epsPeif : Bool) (hfrust : xor epsCrit epsPeif = true)
    (U : Fin 6 → Mat d d Dyadic)
    (hOrth : ∀ e : Fin 6, MatEquiv (matMul (transpose (U e)) (U e)) (matId d))
    (hD : SatisfiesIdempA4DiamondsDyadic epsCrit epsPeif U) :
    False := by
  have hsc_sq : Dyadic.mul (signDyadic epsCrit) (signDyadic epsCrit) ≈ Dyadic.one := by
    cases epsCrit <;> decide
  have hsc_sp : Dyadic.mul (signDyadic epsPeif) (signDyadic epsCrit) ≈ Dyadic.ofInt (-1) := by
    cases epsCrit <;> cases epsPeif <;> first | contradiction | decide
  have hU02 : MatEquiv (U 0) (U 2) := by
    intro i j
    have h1 := hD.f0 i j
    have h2 := Dyadic.mul_congr (Dyadic.equiv_refl (signDyadic epsCrit)) (hD.f1 i j)
    have h3 := Dyadic.equiv_symm (Dyadic.mul_assoc (signDyadic epsCrit) (signDyadic epsCrit) (U 2 i j))
    have h4 := Dyadic.mul_congr hsc_sq (Dyadic.equiv_refl (U 2 i j))
    have h5 := Dyadic.one_mul (U 2 i j)
    exact Dyadic.equiv_trans h1 (Dyadic.equiv_trans h2 (Dyadic.equiv_trans h3 (Dyadic.equiv_trans h4 h5)))
  let M := matMul (U 0) (U 4)
  have hMneg : ∀ i j, M i j ≈ Dyadic.neg (M i j) := by
    intro i j
    have h1 : M i j ≈ Dyadic.mul (signDyadic epsPeif) (matMul (U 2) (U 3) i j) := hD.f3 i j
    have h2 : matMul (U 2) (U 3) i j ≈ matMul (U 0) (matScale (signDyadic epsCrit) (U 4)) i j :=
      matMul_congr_dyadic (MatEquiv.symm hU02) hD.f2 i j
    have h3 : matMul (U 0) (matScale (signDyadic epsCrit) (U 4)) i j ≈
        Dyadic.mul (signDyadic epsCrit) (M i j) :=
      matMul_scale_right_dyadic (signDyadic epsCrit) (U 0) (U 4) i j
    have h4 : M i j ≈ Dyadic.mul (signDyadic epsPeif) (Dyadic.mul (signDyadic epsCrit) (M i j)) :=
      Dyadic.equiv_trans h1 (Dyadic.mul_congr (Dyadic.equiv_refl _) (Dyadic.equiv_trans h2 h3))
    have h5 : Dyadic.mul (signDyadic epsPeif) (Dyadic.mul (signDyadic epsCrit) (M i j)) ≈
        Dyadic.mul (Dyadic.ofInt (-1)) (M i j) :=
      Dyadic.equiv_trans (Dyadic.equiv_symm (Dyadic.mul_assoc _ _ _))
        (Dyadic.mul_congr hsc_sp (Dyadic.equiv_refl _))
    have h6 : Dyadic.mul (Dyadic.ofInt (-1)) (M i j) ≈ Dyadic.neg (M i j) := by
      constructor <;> dsimp [Dyadic.mul, Dyadic.ofInt, Dyadic.neg, Dyadic.pow2Int] <;> grind
    exact Dyadic.equiv_trans h4 (Dyadic.equiv_trans h5 h6)
  have hMzero : MatEquiv M (matZero d d) := fun i j => dyadic_eq_neg_zero (hMneg i j)
  let Minv := matMul (transpose (U 4)) (transpose (U 0))
  have hId : MatEquiv (matMul Minv M) (matId d) := by
    have h1 := matMul_assoc_dyadic (transpose (U 4)) (transpose (U 0)) M
    have h2 : MatEquiv (matMul (transpose (U 0)) M) (U 4) := by
      refine MatEquiv.trans (MatEquiv.symm (matMul_assoc_dyadic (transpose (U 0)) (U 0) (U 4))) ?_
      refine MatEquiv.trans (matMul_congr_dyadic (hOrth 0) (MatEquiv.refl (U 4))) ?_
      exact matMul_id_left_dyadic (U 4)
    have h3 : MatEquiv (matMul (transpose (U 4)) (matMul (transpose (U 0)) M))
        (matMul (transpose (U 4)) (U 4)) :=
      matMul_congr_dyadic (MatEquiv.refl (transpose (U 4))) h2
    exact MatEquiv.trans h1 (MatEquiv.trans h3 (hOrth 4))
  have hZero : MatEquiv (matMul Minv M) (matZero d d) :=
    MatEquiv.trans (matMul_congr_dyadic (MatEquiv.refl Minv) hMzero) (matMul_zero_right_dyadic Minv)
  have h01 : Dyadic.zero ≈ Dyadic.one := by
    have hz := hZero ⟨0, hd⟩ ⟨0, hd⟩
    have hi := hId ⟨0, hd⟩ ⟨0, hd⟩
    simp only [matZero, matId, ↓reduceIte] at hz hi
    exact Dyadic.equiv_trans (Dyadic.equiv_symm hz) hi
  have hne : ¬ (Dyadic.zero ≈ Dyadic.one) := by decide
  exact hne h01

end PvPCore

/-! ### Axiom Audit -/

-- Suite 1A: HHL Clock Lightcone & Complete `m ≤ 2T` Hankel Moment Blindness
#print axioms PvPCore.clockMat_lightcone_propagation
#print axioms PvPCore.hhl_hankel_blind_le_two_T
#print axioms PvPCore.hhl_hankel_odd_zero_le_two_T
#print axioms PvPCore.hhl_hankel_first_split_two_T_succ

-- Suite 1B: 2-Projector Krylov Invariance & Full `(T + 1) * N` Feynman-Kitaev Closure
#print axioms PvPCore.scaled_projector_e0_norm_sq
#print axioms PvPCore.two_projector_krylov_invariant
#print axioms PvPCore.fk_clock_krylov_invariant
#print axioms PvPCore.fk_clock_mat_pow_in_span
#print axioms PvPCore.fk_history_conjugated_krylov_invariant

-- Suite 2: Squier Multiway 2-Complex Cohomology `H^2(D, Z_2)` & Scalar-Curvature No-Go
#print axioms PvPCore.coboundary_holonomy_trivial
#print axioms PvPCore.squier_sphere_frustrates_coboundary
#print axioms PvPCore.idemp_a4_is_sphere
#print axioms PvPCore.idemp_a4_frustrated_witness
#print axioms PvPCore.idemp_a4_simplicial_flat
#print axioms PvPCore.scalar_curvature_loop_no_invertible_connection
#print axioms PvPCore.frustrated_sphere_no_invertible_connection
#print axioms PvPCore.frustrated_sphere_no_orthogonal_dyadic_connection
