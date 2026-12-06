/-
  PvPCore/KrylovSquier.lean
  1. Feynman-Kitaev clock walks and Krylov invariance over any commutative ring `R`
     (`CommRingOps R`):
     - `clockMat T p`: the path graph on `Fin (T + 1)` with a single scalar weight `p` on the
       last site. Lightcone support, parity and unit wavefront of `clockMat T p ^ k`; its return
       moments `(clockMat T p ^ m)_{0,0}` do not depend on `p` for `m ≤ 2T`, vanish for odd
       `m < 2T`, and equal `p` at `m = 2T + 1`. The clock matrix contains no gates.
     - Two-vector Krylov invariance for a symmetric scaled projector `Pi`, and closure of
       `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)` under the clock-data operator `fkClockMat`
       (`M_clock ⊗ I + β (E_00 ⊗ (I - Π_0)) + γ (E_TT ⊗ Pi)`).
     - Gates enter only through conjugation by the history operator
       `W = Σ_t |t⟩⟨t| ⊗ U_t ⋯ U_1` and its inverse. Instances: circuits of orthogonal
       `Z[1/sqrt 2]` gates (`DyadicQ`, e.g. Hadamard), and a Fibonacci-anyon braid gate over
       `Zeta10`.
  2. Squier complexes over `F_2`:
     - 2-complexes (`ChainComplex2`): a 2-cochain with odd pairing against a 2-cycle is not a
       coboundary of the 2-skeleton (no edge gauge realizes it).
     - 3-complexes (`ChainComplex3`) with `∂₃`, 2-boundaries and 2-cocycles.
     - `Idemp {aa -> a}` on `"aaaa"`: in the 2-skeleton the 4-face sphere obstructs the gauges
       `(-1, +1)` and `(+1, -1)`; in Squier's 3-complex the critical-triple 3-cell has boundary
       exactly that sphere, those cochains are not cocycles, and `H₂ = H² = 0`.
     - Two tetrahedra glued along a face, one of them solid: `H₂ ≠ 0` and `H² ≠ 0`.
     - Scalar relations around the sphere force the path product `P` to satisfy `P = -P`.
-/

import PvPCore.GoldenTL

namespace PvPCore

open CommRingOps

/-! ### Part 0: Product Reindexing, Conjugated Powers, and Vectors over a Commutative Ring -/

private theorem div_lt_of_lt_mul_comm {k m n : Nat} (h : k < m * n) : k / n < m :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (fun hn => by subst hn; rw [Nat.mul_zero] at h; exact Nat.not_lt_zero _ h))).mpr h

/-- Row-major index of `(i, j)` in `Fin (m * n)`. -/
def finProdIdx {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Block (row) coordinate `i / n` of a flattened index. -/
def finDivIdx {m n : Nat} (i : Fin (m * n)) : Fin m :=
  ⟨i.val / n, div_lt_of_lt_mul_comm i.isLt⟩

/-- Inner coordinate `i % n` of a flattened index. -/
def finModIdx {m n : Nat} (hn : 0 < n) (i : Fin (m * n)) : Fin n :=
  ⟨i.val % n, Nat.mod_lt _ hn⟩

theorem finDivIdx_prod {m n : Nat} (hn : 0 < n) (t : Fin m) (x : Fin n) :
    finDivIdx (finProdIdx t x) = t := by
  apply Fin.ext
  simp only [finDivIdx, finProdIdx]
  rw [Nat.mul_comm t.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt x.isLt, Nat.add_zero]

theorem finModIdx_prod {m n : Nat} (hn : 0 < n) (t : Fin m) (x : Fin n) :
    finModIdx hn (finProdIdx t x) = x := by
  apply Fin.ext
  simp only [finModIdx, finProdIdx]
  rw [Nat.mul_comm t.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

theorem finProdIdx_div_mod {m n : Nat} (hn : 0 < n) (i : Fin (m * n)) :
    finProdIdx (finDivIdx i) (finModIdx hn i) = i := by
  apply Fin.ext
  simp only [finProdIdx, finDivIdx, finModIdx]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i.val n

theorem finProdIdx_eq_iff {m n : Nat} (hn : 0 < n) (t t' : Fin m) (x x' : Fin n) :
    finProdIdx t x = finProdIdx t' x' ↔ t = t' ∧ x = x' := by
  constructor
  · intro h
    exact ⟨by rw [← finDivIdx_prod hn t x, h, finDivIdx_prod hn],
      by rw [← finModIdx_prod hn t x, h, finModIdx_prod hn]⟩
  · intro ⟨ht, hx⟩
    rw [ht, hx]

/-- Every flattened index is `finProdIdx t x` for some block `t` and inner index `x`. -/
theorem finProdIdx_surj {m n : Nat} (hn : 0 < n) (i : Fin (m * n)) :
    ∃ t x, finProdIdx t x = i :=
  ⟨_, _, finProdIdx_div_mod hn i⟩

section Generic

variable {R : Type} [CommRingOps R]

/-- Transport of a finite sum along an equality of lengths. -/
theorem finSum_cast {a b : Nat} (hab : a = b) (fa : Fin a → R) (fb : Fin b → R)
    (heq : ∀ k : Fin a, fa k = fb ⟨k.val, hab ▸ k.isLt⟩) : finSum fa = finSum fb := by
  subst hab
  exact finSum_congr heq

/-- A sum over `Fin (m * n)` is the iterated sum over blocks and inner indices. -/
theorem finSum_prod {m n : Nat} (f : Fin (m * n) → R) :
    finSum f = finSum (fun i : Fin m => finSum (fun j : Fin n => f (finProdIdx i j))) := by
  induction m with
  | zero =>
      exact finSum_cast (Nat.zero_mul n) f (fun k => Fin.elim0 k) (fun k => by
        have hk : k.val < 0 * n := k.isLt
        omega)
  | succ m ih =>
      have hsplit : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
      let g : Fin (m * n + n) → R := fun k => f ⟨k.val, by omega⟩
      have hfg : finSum f = finSum g :=
        finSum_cast hsplit f g (fun _ => rfl)
      rw [hfg, finSum_split]
      simp only [finSum]
      congr 1
      rw [ih (fun k : Fin (m * n) => g (Fin.castAdd n k))]
      rfl

theorem matScale_scale {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale a (matScale b A) = matScale (a * b) A := by
  funext i j
  exact (mul_assoc a b (A i j)).symm

theorem matScale_one {m n : Nat} (A : Mat m n R) : matScale (1 : R) A = A := by
  funext i j
  exact one_mul (A i j)

/-- For a symmetric matrix, `(A^(a+b))_{ij} = Σ_l (A^a)_{li} (A^b)_{lj}`. -/
theorem matPow_add_entry_symm {n : Nat} (A : Mat n n R) (hSymm : transpose A = A)
    (a b : Nat) (i j : Fin n) :
    matPow A (a + b) i j = finSum (fun l : Fin n => matPow A a l i * matPow A b l j) := by
  rw [matPow_add]
  have hSymmA : transpose (matPow A a) = matPow A a := by
    rw [transpose_matPow, hSymm]
  apply finSum_congr
  intro l
  have hl : matPow A a i l = matPow A a l i := congrFun (congrFun hSymmA l) i
  rw [hl]

/-- Powers of a conjugate: `(W A W⁻¹)^k = W A^k W⁻¹` for a two-sided inverse `W⁻¹`. -/
theorem matPow_conj {n : Nat} (W Winv A : Mat n n R)
    (hWW : matMul W Winv = matId n) (hWinvW : matMul Winv W = matId n) (k : Nat) :
    matPow (matMul (matMul W A) Winv) k = matMul (matMul W (matPow A k)) Winv := by
  induction k with
  | zero =>
      show matId n = matMul (matMul W (matId n)) Winv
      rw [matMul_id_right, hWW]
  | succ k ih =>
      show matMul (matPow (matMul (matMul W A) Winv) k) (matMul (matMul W A) Winv) =
        matMul (matMul W (matMul (matPow A k) A)) Winv
      rw [ih, matMul_assoc, ← matMul_assoc Winv, ← matMul_assoc Winv, hWinvW, matMul_id_left,
        ← matMul_assoc, matMul_assoc W]

-- Vectors over `R`

def vecAdd {n : Nat} (u v : Fin n → R) : Fin n → R :=
  fun i => u i + v i

def vecSub {n : Nat} (u v : Fin n → R) : Fin n → R :=
  fun i => u i - v i

def vecScale {n : Nat} (c : R) (v : Fin n → R) : Fin n → R :=
  fun i => c * v i

def vecDot {n : Nat} (u v : Fin n → R) : R :=
  finSum (fun i : Fin n => u i * v i)

def matVecMul {m n : Nat} (A : Mat m n R) (v : Fin n → R) : Fin m → R :=
  fun i => finSum (fun j : Fin n => A i j * v j)

def basisVec {n : Nat} (k : Fin n) : Fin n → R :=
  fun i => if i = k then 1 else 0

def e0 {N : Nat} (hN : 0 < N) : Fin N → R :=
  basisVec ⟨0, hN⟩

def rankOneE0 {N : Nat} (hN : 0 < N) : Mat N N R :=
  fun i j => if i = ⟨0, hN⟩ ∧ j = ⟨0, hN⟩ then 1 else 0

theorem matVecMul_add {m n : Nat} (A : Mat m n R) (u v : Fin n → R) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecAdd, left_distrib]
  exact finSum_add _ _

theorem matVecMul_scale {m n : Nat} (A : Mat m n R) (c : R) (v : Fin n → R) :
    matVecMul A (vecScale c v) = vecScale c (matVecMul A v) := by
  funext i
  simp only [matVecMul, vecScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_left_comm _ _ _)

theorem matVecMul_zero {m n : Nat} (A : Mat m n R) :
    matVecMul A (fun _ => 0) = fun _ => 0 := by
  funext i
  exact finSum_eq_zero (fun j => mul_zero _)

theorem matVecMul_mul {a b c : Nat} (A : Mat a b R) (B : Mat b c R) (v : Fin c → R) :
    matVecMul (matMul A B) v = matVecMul A (matVecMul B v) := by
  funext i
  simp only [matVecMul, matMul]
  calc finSum (fun k : Fin c => finSum (fun j : Fin b => A i j * B j k) * v k)
      = finSum (fun k : Fin c => finSum (fun j : Fin b => A i j * (B j k * v k))) :=
        finSum_congr (fun k => by
          rw [← finSum_mul_right]; exact finSum_congr (fun j => mul_assoc _ _ _))
    _ = finSum (fun j : Fin b => finSum (fun k : Fin c => A i j * (B j k * v k))) :=
        finSum_comm _
    _ = finSum (fun j : Fin b => A i j * finSum (fun k : Fin c => B j k * v k)) :=
        finSum_congr (fun j => finSum_mul_left _ _)

theorem matVecMul_id {n : Nat} (v : Fin n → R) : matVecMul (matId n) v = v := by
  funext i
  simp only [matVecMul, matId]
  rw [finSum_eq_single i (fun j hj => by simp [Ne.symm hj, zero_mul])]
  simp [one_mul]

theorem matVecMul_matScale {m n : Nat} (s : R) (A : Mat m n R) (v : Fin n → R) :
    matVecMul (matScale s A) v = vecScale s (matVecMul A v) := by
  funext i
  simp only [matVecMul, matScale, vecScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc _ _ _)

theorem matVecMul_matAdd {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    matVecMul (matAdd A B) v = vecAdd (matVecMul A v) (matVecMul B v) := by
  funext i
  simp only [matVecMul, matAdd, vecAdd, right_distrib]
  exact finSum_add _ _

theorem matVecMul_matSub {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    matVecMul (matSub A B) v = vecSub (matVecMul A v) (matVecMul B v) := by
  funext i
  simp only [matVecMul, matSub, vecSub, sub_mul]
  exact finSum_sub _ _

/-! ### Part 1: The Clock Walk `clockMat T p`: Lightcone and Return Moments -/

/-- `(T + 1) × (T + 1)` path-graph adjacency matrix with the scalar `p` added at `(T, T)`.
    It has no gate data; `p` is a single ring element. -/
def clockMat (T : Nat) (p : R) : Mat (T + 1) (T + 1) R :=
  fun i j =>
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else if i.val = T ∧ j.val = T then p
    else 0

private theorem clockMat_of_ne_T {T : Nat} {p : R} {i j : Fin (T + 1)}
    (h : i.val ≠ T ∨ j.val ≠ T) :
    clockMat T p i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
  unfold clockMat
  split
  · rfl
  · split
    · omega
    · rfl

theorem clockMat_symm (T : Nat) (p : R) : transpose (clockMat T p) = clockMat T p := by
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
theorem clockMat_col0_support (T : Nat) (p : R) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1), k < i.val →
      matPow (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i hi
      simp only [matPow, matId]
      split
      · rename_i heq
        subst heq
        dsimp only at hi
        omega
      · rfl
  | succ k ih =>
      intro hkT i hi
      rw [matPow_succ_left]
      simp only [matMul]
      apply finSum_eq_zero
      intro j
      by_cases hjk : k < j.val
      · rw [ih (by omega) j hjk, mul_zero]
      · have hjle : j.val ≤ k := Nat.le_of_not_gt hjk
        have hM : clockMat T p i j = 0 := by
          rw [clockMat_of_ne_T (Or.inr (by omega))]
          split
          · omega
          · rfl
        rw [hM, zero_mul]

/-- For `k ≤ T`, column `0` of `(clockMat T p)^k` does not depend on `p`. -/
theorem clockMat_col0_indep (T : Nat) (p : R) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1),
      matPow (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ =
      matPow (clockMat T 0) k i ⟨0, Nat.zero_lt_succ T⟩ := by
  intro k
  induction k with
  | zero =>
      intro _ i
      rfl
  | succ k ih =>
      intro hkT i
      rw [matPow_succ_left, matPow_succ_left]
      simp only [matMul]
      apply finSum_congr
      intro j
      rw [ih (by omega) j]
      by_cases hjT : j.val = T
      · have hgt : k < j.val := by omega
        rw [clockMat_col0_support T 0 k (by omega) j hgt, mul_zero, mul_zero]
      · rw [clockMat_of_ne_T (Or.inr hjT), clockMat_of_ne_T (Or.inr hjT)]

/-- Bipartite parity: for `k ≤ T`, column `0` of `(clockMat T p)^k` is supported on sites
    with `i.val ≡ k (mod 2)`. -/
theorem clockMat_col0_parity (T : Nat) (p : R) :
    ∀ k : Nat, k ≤ T → ∀ i : Fin (T + 1), (k + i.val) % 2 = 1 →
      matPow (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  intro k
  induction k with
  | zero =>
      intro _ i hpar
      simp only [matPow, matId]
      split
      · rename_i heq
        subst heq
        dsimp only at hpar
        omega
      · rfl
  | succ k ih =>
      intro hkT i hpar
      rw [matPow_succ_left]
      simp only [matMul]
      apply finSum_eq_zero
      intro j
      by_cases hjT : j.val = T
      · have hgt : k < j.val := by omega
        rw [clockMat_col0_support T p k (by omega) j hgt, mul_zero]
      · rw [clockMat_of_ne_T (Or.inr hjT)]
        split
        · have hjpar : (k + j.val) % 2 = 1 := by omega
          rw [ih (by omega) j hjpar, mul_zero]
        · exact zero_mul _

/-- Unit wavefront: for `k ≤ T`, `((clockMat T p)^k)_{k,0} = 1`. -/
theorem clockMat_col0_front (T : Nat) (p : R) :
    ∀ k : Nat, (hk : k ≤ T) →
      matPow (clockMat T p) k ⟨k, Nat.lt_succ_of_le hk⟩ ⟨0, Nat.zero_lt_succ T⟩ = 1 := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [matPow, matId]
  | succ k ih =>
      intro hkT
      rw [matPow_succ_left]
      simp only [matMul]
      let jk : Fin (T + 1) := ⟨k, by omega⟩
      have hsingle : ∀ j : Fin (T + 1), j ≠ jk →
          clockMat T p ⟨k + 1, Nat.lt_succ_of_le hkT⟩ j *
            matPow (clockMat T p) k j ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
        intro j hne
        have hjne : j.val ≠ k := fun h => hne (Fin.ext h)
        by_cases hgt : k < j.val
        · rw [clockMat_col0_support T p k (by omega) j hgt, mul_zero]
        · have hjlt : j.val < k := by omega
          rw [clockMat_of_ne_T (Or.inr (by omega))]
          split
          · rename_i hadj
            dsimp only at hadj
            omega
          · exact zero_mul _
      rw [finSum_eq_single jk hsingle]
      have hM : clockMat T p ⟨k + 1, Nat.lt_succ_of_le hkT⟩ jk = 1 := by
        rw [clockMat_of_ne_T (Or.inr (by dsimp [jk]; omega))]
        have hadj : (k + 1) + 1 = jk.val ∨ jk.val + 1 = k + 1 := Or.inr rfl
        simp only [hadj, ↓reduceIte]
      rw [hM, ih (by omega), one_mul]

/-- Lightcone summary: for `k ≤ T` column `0` of `(clockMat T p)^k` is `p`-independent and
    supported on `{i ≤ k}`; the last site is reached first at step `T`, with amplitude `1`. -/
theorem clockMat_lightcone_propagation (T : Nat) (p : R) :
    (∀ k ≤ T, ∀ i : Fin (T + 1),
      matPow (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ =
      matPow (clockMat T 0) k i ⟨0, Nat.zero_lt_succ T⟩) ∧
    (∀ k ≤ T, ∀ i : Fin (T + 1), k < i.val →
      matPow (clockMat T p) k i ⟨0, Nat.zero_lt_succ T⟩ = 0) ∧
    (∀ k < T, matPow (clockMat T p) k ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 0) ∧
    matPow (clockMat T p) T ⟨T, Nat.lt_succ_self T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 1 :=
  ⟨clockMat_col0_indep T p,
   clockMat_col0_support T p,
   fun k hk => clockMat_col0_support T p k (Nat.le_of_lt hk) ⟨T, Nat.lt_succ_self T⟩ hk,
   clockMat_col0_front T p T (Nat.le_refl T)⟩

/-- For `m ≤ 2T` the return moment `((clockMat T p)^m)_{0,0}` is the same for every `p`. -/
theorem clockMat_return_blind_le_two_T (T : Nat) (p1 p2 : R) (m : Nat) (hm : m ≤ 2 * T) :
    matPow (clockMat T p1) m ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ =
    matPow (clockMat T p2) m ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ := by
  let a : Nat := min m T
  let b : Nat := m - a
  have ha : a ≤ T := Nat.min_le_right m T
  have hb : b ≤ T := by omega
  have hab : a + b = m := by omega
  rw [← hab]
  rw [matPow_add_entry_symm (clockMat T p1) (clockMat_symm T p1) a b,
      matPow_add_entry_symm (clockMat T p2) (clockMat_symm T p2) a b]
  apply finSum_congr
  intro i
  rw [clockMat_col0_indep T p1 a ha i, ← clockMat_col0_indep T p2 a ha i,
      clockMat_col0_indep T p1 b hb i, ← clockMat_col0_indep T p2 b hb i]

/-- Odd return moments `((clockMat T p)^(2r+1))_{0,0}` vanish for `r < T`. -/
theorem clockMat_return_odd_zero (T : Nat) (p : R) (r : Nat) (hr : r < T) :
    matPow (clockMat T p) (2 * r + 1) ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ = 0 := by
  have hsplit : 2 * r + 1 = r + (r + 1) := by omega
  rw [hsplit]
  rw [matPow_add_entry_symm (clockMat T p) (clockMat_symm T p) r (r + 1)]
  apply finSum_eq_zero
  intro i
  by_cases hpar : (r + i.val) % 2 = 1
  · rw [clockMat_col0_parity T p r (Nat.le_of_lt hr) i hpar, zero_mul]
  · have hpar' : ((r + 1) + i.val) % 2 = 1 := by omega
    rw [clockMat_col0_parity T p (r + 1) hr i hpar', mul_zero]

/-- The return moment at `m = 2T + 1` is `p`: `((clockMat T p)^(2T+1))_{0,0} = p`. -/
theorem clockMat_return_first_split (T : Nat) (p : R) :
    matPow (clockMat T p) (2 * T + 1) ⟨0, Nat.zero_lt_succ T⟩ ⟨0, Nat.zero_lt_succ T⟩ = p := by
  let M := clockMat T p
  let z0 : Fin (T + 1) := ⟨0, Nat.zero_lt_succ T⟩
  let zT : Fin (T + 1) := ⟨T, Nat.lt_succ_self T⟩
  have hsplit : 2 * T + 1 = T + (T + 1) := by omega
  have hpow : matPow M (2 * T + 1) = matMul (matPow M T) (matMul M (matPow M T)) := by
    rw [hsplit, matPow_add, matPow_succ_left]
  rw [hpow]
  simp only [matMul]
  have hSymmT : ∀ i : Fin (T + 1), matPow M T z0 i = matPow M T i z0 := by
    intro i
    have htr : transpose (matPow M T) = matPow M T := by
      rw [transpose_matPow, clockMat_symm]
    exact congrFun (congrFun htr i) z0
  have hOuter : ∀ i : Fin (T + 1), i ≠ zT →
      matPow M T z0 i * finSum (fun j : Fin (T + 1) => M i j * matPow M T j z0) = 0 := by
    intro i hne
    rw [hSymmT i]
    have hiT : i.val ≠ T := fun h => hne (Fin.ext h)
    by_cases hpar : (T + i.val) % 2 = 1
    · rw [clockMat_col0_parity T p T (Nat.le_refl T) i hpar, zero_mul]
    · have hinner : finSum (fun j : Fin (T + 1) => M i j * matPow M T j z0) = 0 := by
        apply finSum_eq_zero
        intro j
        change clockMat T p i j * matPow (clockMat T p) T j z0 = 0
        rw [clockMat_of_ne_T (Or.inl hiT)]
        split
        · have hjpar : (T + j.val) % 2 = 1 := by omega
          rw [clockMat_col0_parity T p T (Nat.le_refl T) j hjpar, mul_zero]
        · exact zero_mul _
      rw [hinner, mul_zero]
  rw [finSum_eq_single zT hOuter]
  rw [hSymmT zT]
  have hInnerT : ∀ j : Fin (T + 1), j ≠ zT → M zT j * matPow M T j z0 = 0 := by
    intro j hne
    have hjT : j.val ≠ T := fun h => hne (Fin.ext h)
    change clockMat T p zT j * matPow (clockMat T p) T j z0 = 0
    rw [clockMat_of_ne_T (Or.inr hjT)]
    split
    · rename_i hadj
      have hjpar : (T + j.val) % 2 = 1 := by
        dsimp [zT] at hadj
        omega
      rw [clockMat_col0_parity T p T (Nat.le_refl T) j hjpar, mul_zero]
    · exact zero_mul _
  rw [finSum_eq_single zT hInnerT]
  have hMT : M zT zT = p := by
    change clockMat T p zT zT = p
    unfold clockMat
    simp [zT]
  have hfront : matPow M T zT z0 = 1 := clockMat_col0_front T p T (Nat.le_refl T)
  rw [hMT, hfront, one_mul, mul_one]

/-! ### Part 2: Two-Projector Krylov Invariance and the Feynman-Kitaev Clock-Data Operator -/

/-- The span `{ a • e0 + b • (Pi e0) | a, b : R }` inside `Fin N → R`. -/
def InTwoProjSpan {N : Nat} (hN : 0 < N) (Pi : Mat N N R) (v : Fin N → R) : Prop :=
  ∃ a b : R, v = vecAdd (vecScale a (e0 hN)) (vecScale b (matVecMul Pi (e0 hN)))

theorem inTwoProjSpan_e0 {N : Nat} (hN : 0 < N) (Pi : Mat N N R) :
    InTwoProjSpan hN Pi (e0 hN) := by
  refine ⟨1, 0, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  poly_ring_r

theorem inTwoProjSpan_zero {N : Nat} (hN : 0 < N) (Pi : Mat N N R) :
    InTwoProjSpan hN Pi (fun _ => 0) := by
  refine ⟨0, 0, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  poly_ring_r

theorem inTwoProjSpan_add {N : Nat} (hN : 0 < N) (Pi : Mat N N R) {u v : Fin N → R}
    (hu : InTwoProjSpan hN Pi u) (hv : InTwoProjSpan hN Pi v) :
    InTwoProjSpan hN Pi (vecAdd u v) := by
  rcases hu with ⟨a1, b1, rfl⟩
  rcases hv with ⟨a2, b2, rfl⟩
  refine ⟨a1 + a2, b1 + b2, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  poly_ring_r

theorem inTwoProjSpan_scale {N : Nat} (hN : 0 < N) (Pi : Mat N N R) (c : R)
    {v : Fin N → R} (hv : InTwoProjSpan hN Pi v) :
    InTwoProjSpan hN Pi (vecScale c v) := by
  rcases hv with ⟨a, b, rfl⟩
  refine ⟨c * a, c * b, ?_⟩
  funext i
  simp only [vecAdd, vecScale]
  poly_ring_r

theorem inTwoProjSpan_finSum {N m : Nat} (hN : 0 < N) (Pi : Mat N N R)
    (vs : Fin m → Fin N → R) (hvs : ∀ k : Fin m, InTwoProjSpan hN Pi (vs k)) :
    InTwoProjSpan hN Pi (fun x => finSum (fun k : Fin m => vs k x)) := by
  induction m with
  | zero =>
      exact inTwoProjSpan_zero hN Pi
  | succ m ih =>
      have hprev := ih (fun k => vs k.castSucc) (fun k => hvs k.castSucc)
      have hlast := hvs (Fin.last m)
      exact inTwoProjSpan_add hN Pi hprev hlast

/-- For a symmetric scaled projector `Pi` (`Pi^T = Pi`, `Pi^2 = s • Pi`),
    `⟨Pi e0, Pi e0⟩ = s * Pi_{0,0}`. -/
theorem scaled_projector_e0_norm_sq {N : Nat} (hN : 0 < N) (Pi : Mat N N R) (s : R)
    (hSymm : transpose Pi = Pi) (hProj : matMul Pi Pi = matScale s Pi) :
    vecDot (matVecMul Pi (e0 hN)) (matVecMul Pi (e0 hN)) = s * Pi ⟨0, hN⟩ ⟨0, hN⟩ := by
  have hcol : ∀ i : Fin N, matVecMul Pi (e0 hN) i = Pi i ⟨0, hN⟩ := by
    intro i
    simp only [matVecMul, e0, basisVec]
    rw [finSum_eq_single ⟨0, hN⟩ (fun j hj => by simp [hj, mul_zero])]
    simp [mul_one]
  have hrow : ∀ i : Fin N, Pi i ⟨0, hN⟩ = Pi ⟨0, hN⟩ i := fun i =>
    congrFun (congrFun hSymm ⟨0, hN⟩) i
  unfold vecDot
  have hdot : finSum (fun i : Fin N => matVecMul Pi (e0 hN) i * matVecMul Pi (e0 hN) i) =
      matMul Pi Pi ⟨0, hN⟩ ⟨0, hN⟩ := by
    simp only [matMul]
    apply finSum_congr
    intro i
    rw [hcol i]
    conv => lhs; arg 1; rw [hrow i]
  rw [hdot, hProj]
  rfl

/-- For a scaled projector `Pi` (`Pi * Pi = s • Pi`) on `Fin N → R`, the span
    `{ a • e0 + b • (Pi e0) }` contains `e0` and is invariant under `Pi`, under the rank-one
    input projector `Pi0 = |e0⟩⟨e0|`, and under the input penalty `I - Pi0`. -/
theorem two_projector_krylov_invariant {N : Nat} (hN : 0 < N) (Pi : Mat N N R) (s : R)
    (hProj : matMul Pi Pi = matScale s Pi) :
    InTwoProjSpan hN Pi (e0 hN) ∧
    (∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul Pi v)) ∧
    (∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul (rankOneE0 hN) v)) ∧
    (∀ v, InTwoProjSpan hN Pi v →
      InTwoProjSpan hN Pi (matVecMul (matSub (matId N) (rankOneE0 hN)) v)) := by
  have hPi_inv : ∀ v, InTwoProjSpan hN Pi v → InTwoProjSpan hN Pi (matVecMul Pi v) := by
    intro v hv
    rcases hv with ⟨a, b, rfl⟩
    refine ⟨0, a + b * s, ?_⟩
    rw [matVecMul_add, matVecMul_scale, matVecMul_scale, ← matVecMul_mul, hProj, matVecMul_matScale]
    funext i
    simp only [vecAdd, vecScale]
    poly_ring_r
  have hPi0_vec : ∀ w : Fin N → R,
      matVecMul (rankOneE0 hN) w = vecScale (w ⟨0, hN⟩) (e0 hN) := by
    intro w
    funext i
    simp only [matVecMul, rankOneE0, vecScale, e0, basisVec]
    by_cases hi : i = ⟨0, hN⟩
    · rw [finSum_eq_single ⟨0, hN⟩ (fun j hj => by simp [hj, zero_mul])]
      simp [hi, one_mul, mul_one]
    · rw [finSum_eq_zero (fun j => by simp [hi, zero_mul])]
      simp [hi, mul_zero]
  have hPi0_inv : ∀ v, InTwoProjSpan hN Pi v →
      InTwoProjSpan hN Pi (matVecMul (rankOneE0 hN) v) := by
    intro v _
    rw [hPi0_vec v]
    exact inTwoProjSpan_scale hN Pi (v ⟨0, hN⟩) (inTwoProjSpan_e0 hN Pi)
  have hPen_inv : ∀ v, InTwoProjSpan hN Pi v →
      InTwoProjSpan hN Pi (matVecMul (matSub (matId N) (rankOneE0 hN)) v) := by
    intro v hv
    rw [matVecMul_matSub, matVecMul_id, hPi0_vec v]
    rcases hv with ⟨a, b, rfl⟩
    refine ⟨a - vecAdd (vecScale a (e0 hN)) (vecScale b (matVecMul Pi (e0 hN))) ⟨0, hN⟩, b, ?_⟩
    funext i
    simp only [vecSub, vecAdd, vecScale]
    poly_ring_r
  exact ⟨inTwoProjSpan_e0 hN Pi, hPi_inv, hPi0_inv, hPen_inv⟩

/-- Slice-wise membership of `ψ : Fin (T + 1) → Fin N → R` in
    `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)` (dimension at most `2(T + 1)`). -/
def InTwoProjClockSpan (T : Nat) {N : Nat} (hN : 0 < N) (Pi : Mat N N R)
    (ψ : Fin (T + 1) → Fin N → R) : Prop :=
  ∀ t : Fin (T + 1), InTwoProjSpan hN Pi (ψ t)

/-- The clock-data operator `M_clock ⊗ I_N + β_in (|0⟩⟨0| ⊗ (I_N - Π_0)) + γ (|T⟩⟨T| ⊗ Pi)`
    acting slice-wise on `Fin (T + 1) → Fin N → R`. -/
def applyFKClockOp {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ : R) (Pi : Mat N N R)
    (ψ : Fin (T + 1) → Fin N → R) : Fin (T + 1) → Fin N → R :=
  fun t x =>
    finSum (fun t' : Fin (T + 1) => M_clock t t' * ψ t' x)
    + (if t = ⟨0, Nat.zero_lt_succ T⟩ then
         β_in * matVecMul (matSub (matId N) (rankOneE0 hN)) (ψ t) x
       else 0)
    + (if t = Fin.last T then
         γ * matVecMul Pi (ψ t) x
       else 0)

/-- The clock-data operator preserves the slice-wise two-projector span, for every clock
    matrix `M_clock` and weights `β_in, γ`. -/
theorem fk_clock_krylov_invariant {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ s : R) (Pi : Mat N N R)
    (hProj : matMul Pi Pi = matScale s Pi)
    (ψ : Fin (T + 1) → Fin N → R) (hψ : InTwoProjClockSpan T hN Pi ψ) :
    InTwoProjClockSpan T hN Pi (applyFKClockOp hN M_clock β_in γ Pi ψ) := by
  have ⟨_, hPi_inv, _, hPen_inv⟩ := two_projector_krylov_invariant hN Pi s hProj
  intro t
  have hHop : InTwoProjSpan hN Pi
      (fun x => finSum (fun t' : Fin (T + 1) => M_clock t t' * ψ t' x)) :=
    inTwoProjSpan_finSum hN Pi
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

/-- Kronecker product `A ⊗ B` as a flattened `(m * n) × (m * n)` matrix. -/
def kronMat {m n : Nat} (hn : 0 < n) (A : Mat m m R) (B : Mat n n R) :
    Mat (m * n) (m * n) R :=
  fun i j => A (finDivIdx i) (finDivIdx j) * B (finModIdx hn i) (finModIdx hn j)

/-- The flattened `((T + 1) * N) × ((T + 1) * N)` clock-data matrix
    `M_clock ⊗ I_N + β_in · (E_{0,0} ⊗ (I_N - Π_0)) + γ · (E_{T,T} ⊗ Pi)`. -/
def fkClockMat (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ : R) (Pi : Mat N N R) :
    Mat ((T + 1) * N) ((T + 1) * N) R :=
  let e00 : Mat (T + 1) (T + 1) R :=
    fun t1 t2 => if t1 = ⟨0, Nat.zero_lt_succ T⟩ ∧ t2 = ⟨0, Nat.zero_lt_succ T⟩ then 1 else 0
  let eTT : Mat (T + 1) (T + 1) R :=
    fun t1 t2 => if t1 = Fin.last T ∧ t2 = Fin.last T then 1 else 0
  matAdd
    (matAdd
      (kronMat hN M_clock (matId N))
      (matScale β_in (kronMat hN e00 (matSub (matId N) (rankOneE0 hN)))))
    (matScale γ (kronMat hN eTT Pi))

/-- Flattened initial vector `|0⟩ ⊗ e0`. -/
def flatE0 (T : Nat) {N : Nat} (hN : 0 < N) : Fin ((T + 1) * N) → R :=
  basisVec ⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩

/-- Membership of a flattened vector in `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`. -/
def InFlatTwoProjClockSpan (T : Nat) {N : Nat} (hN : 0 < N) (Pi : Mat N N R)
    (v : Fin ((T + 1) * N) → R) : Prop :=
  InTwoProjClockSpan T hN Pi (fun t x => v (finProdIdx t x))

/-- The clock slices of `|0⟩ ⊗ e0`: `e0` at `t = 0`, zero elsewhere. -/
theorem flatE0_slice (T : Nat) {N : Nat} (hN : 0 < N) (t : Fin (T + 1)) :
    (fun x : Fin N => (flatE0 T hN : Fin ((T + 1) * N) → R) (finProdIdx t x)) =
      if t = ⟨0, Nat.zero_lt_succ T⟩ then e0 hN else fun _ => 0 := by
  funext x
  have h0 : (⟨0, Nat.mul_pos (Nat.zero_lt_succ T) hN⟩ : Fin ((T + 1) * N)) =
      finProdIdx (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)) (⟨0, hN⟩ : Fin N) := by
    apply Fin.ext; simp [finProdIdx]
  by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
  · subst ht
    rw [ite_eq_left rfl]
    simp only [flatE0, basisVec, e0]
    by_cases hx : x = ⟨0, hN⟩
    · subst hx
      rw [ite_eq_left h0.symm, ite_eq_left rfl]
    · rw [ite_eq_right hx, ite_eq_right]
      intro h
      exact hx ((finProdIdx_eq_iff hN _ _ _ _).mp (h.trans h0)).2
  · rw [ite_eq_right ht]
    simp only [flatE0, basisVec]
    rw [ite_eq_right]
    intro h
    exact ht ((finProdIdx_eq_iff hN _ _ _ _).mp (h.trans h0)).1

theorem matVecMul_kronMat_slice {m n : Nat} (hn : 0 < n)
    (A : Mat m m R) (B : Mat n n R) (v : Fin (m * n) → R) (t : Fin m) (x : Fin n) :
    matVecMul (kronMat hn A B) v (finProdIdx t x) =
      finSum (fun t' : Fin m => A t t' * matVecMul B (fun x' => v (finProdIdx t' x')) x) := by
  simp only [matVecMul]
  rw [finSum_prod]
  apply finSum_congr
  intro t'
  rw [← finSum_mul_left]
  apply finSum_congr
  intro x'
  simp only [kronMat, finDivIdx_prod hn, finModIdx_prod hn]
  exact mul_assoc _ _ _

private theorem finSum_indicator_mul {m : Nat} (t0 : Fin m) (g : Fin m → R) :
    finSum (fun t' : Fin m => (if t' = t0 then (1 : R) else 0) * g t') = g t0 := by
  rw [finSum_eq_single t0 (fun t' ht' => by simp [ht', zero_mul])]
  simp [one_mul]

theorem matVecMul_fkClockMat_eq_apply {T N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ : R) (Pi : Mat N N R)
    (v : Fin ((T + 1) * N) → R) (t : Fin (T + 1)) (x : Fin N) :
    matVecMul (fkClockMat T hN M_clock β_in γ Pi) v (finProdIdx t x) =
      applyFKClockOp hN M_clock β_in γ Pi (fun t' x' => v (finProdIdx t' x')) t x := by
  unfold fkClockMat
  rw [matVecMul_matAdd, matVecMul_matAdd, matVecMul_matScale, matVecMul_matScale]
  simp only [vecAdd, vecScale]
  rw [matVecMul_kronMat_slice hN, matVecMul_kronMat_slice hN, matVecMul_kronMat_slice hN]
  unfold applyFKClockOp
  congr 1
  · congr 1
    · exact finSum_congr (fun t' => by rw [matVecMul_id])
    · by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
      · subst ht
        simp only [true_and, ↓reduceIte]
        rw [finSum_indicator_mul]
      · simp only [ht, false_and, ↓reduceIte]
        rw [finSum_eq_zero (fun t' => zero_mul _), mul_zero]
  · by_cases ht : t = Fin.last T
    · subst ht
      simp only [true_and, ↓reduceIte]
      rw [finSum_indicator_mul]
    · simp only [ht, false_and, ↓reduceIte]
      rw [finSum_eq_zero (fun t' => zero_mul _), mul_zero]

/-- Every Krylov vector `A_FK^k (|0⟩ ⊗ e0)` of the clock-data matrix lies in
    `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`, for every clock matrix `M_clock`, weights `β_in, γ`,
    and scaled projector `Pi` (`Pi^2 = s • Pi`). No circuit appears in `A_FK`. -/
theorem fk_clock_mat_pow_in_span (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ s : R) (Pi : Mat N N R)
    (hProj : matMul Pi Pi = matScale s Pi) :
    ∀ k : Nat,
      InFlatTwoProjClockSpan T hN Pi
        (matVecMul (matPow (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN)) := by
  intro k
  induction k with
  | zero =>
      show InFlatTwoProjClockSpan T hN Pi (matVecMul (matId _) (flatE0 T hN))
      rw [matVecMul_id]
      intro t
      show InTwoProjSpan hN Pi (fun x => flatE0 T hN (finProdIdx t x))
      rw [flatE0_slice]
      by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
      · rw [ite_eq_left ht]; exact inTwoProjSpan_e0 hN Pi
      · rw [ite_eq_right ht]; exact inTwoProjSpan_zero hN Pi
  | succ k ih =>
      rw [matPow_succ_left, matVecMul_mul]
      have hstep := fk_clock_krylov_invariant hN M_clock β_in γ s Pi hProj _ ih
      intro t
      have heq : (fun x => matVecMul (fkClockMat T hN M_clock β_in γ Pi)
            (matVecMul (matPow (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN))
            (finProdIdx t x)) =
          applyFKClockOp hN M_clock β_in γ Pi
            (fun t' x' => matVecMul (matPow (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN)
              (finProdIdx t' x')) t := by
        funext x
        exact matVecMul_fkClockMat_eq_apply hN M_clock β_in γ Pi _ t x
      show InTwoProjSpan hN Pi (fun x => matVecMul (fkClockMat T hN M_clock β_in γ Pi)
            (matVecMul (matPow (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN))
            (finProdIdx t x))
      rw [heq]
      exact hstep t

/-- For any `W` with two-sided inverse `Winv` fixing `|0⟩ ⊗ e0`, every Krylov vector of
    `A_phys = W · A_FK · Winv` started at `|0⟩ ⊗ e0` is `W u` for some `u` in
    `span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`. -/
theorem fk_history_conjugated_krylov_invariant (T : Nat) {N : Nat} (hN : 0 < N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ s : R) (Pi : Mat N N R)
    (hProj : matMul Pi Pi = matScale s Pi)
    (W Winv : Mat ((T + 1) * N) ((T + 1) * N) R)
    (hWW : matMul W Winv = matId ((T + 1) * N))
    (hWinvW : matMul Winv W = matId ((T + 1) * N))
    (hWinv0 : matVecMul Winv (flatE0 T hN) = flatE0 T hN) (k : Nat) :
    ∃ u : Fin ((T + 1) * N) → R,
      InFlatTwoProjClockSpan T hN Pi u ∧
      matVecMul (matPow (matMul (matMul W (fkClockMat T hN M_clock β_in γ Pi)) Winv) k)
        (flatE0 T hN) = matVecMul W u := by
  refine ⟨matVecMul (matPow (fkClockMat T hN M_clock β_in γ Pi) k) (flatE0 T hN),
    fk_clock_mat_pow_in_span T hN M_clock β_in γ s Pi hProj k, ?_⟩
  rw [matPow_conj W Winv _ hWW hWinvW k, matVecMul_mul, matVecMul_mul, hWinv0]

/-! ### Part 3: Circuits Through the History Operator `W = Σ_t |t⟩⟨t| ⊗ U_t ⋯ U_1` -/

/-- Block-diagonal matrix `Σ_t |t⟩⟨t| ⊗ V t` on the flattened clock-data space. -/
def blockDiag {m n : Nat} (hn : 0 < n) (V : Fin m → Mat n n R) : Mat (m * n) (m * n) R :=
  fun i j =>
    if finDivIdx i = finDivIdx j then V (finDivIdx i) (finModIdx hn i) (finModIdx hn j) else 0

theorem blockDiag_entry {m n : Nat} (hn : 0 < n) (V : Fin m → Mat n n R)
    (t t' : Fin m) (x x' : Fin n) :
    blockDiag hn V (finProdIdx t x) (finProdIdx t' x') = if t = t' then V t x x' else 0 := by
  simp only [blockDiag, finDivIdx_prod hn, finModIdx_prod hn]

theorem matVecMul_blockDiag_slice {m n : Nat} (hn : 0 < n) (V : Fin m → Mat n n R)
    (v : Fin (m * n) → R) (t : Fin m) (x : Fin n) :
    matVecMul (blockDiag hn V) v (finProdIdx t x) =
      matVecMul (V t) (fun x' => v (finProdIdx t x')) x := by
  simp only [matVecMul]
  rw [finSum_prod, finSum_eq_single t]
  · exact finSum_congr (fun x' => by rw [blockDiag_entry, ite_eq_left rfl])
  · intro t' ht'
    exact finSum_eq_zero (fun x' => by rw [blockDiag_entry, ite_eq_right (Ne.symm ht'), zero_mul])

theorem matMul_blockDiag {m n : Nat} (hn : 0 < n) (V V' : Fin m → Mat n n R) :
    matMul (blockDiag hn V) (blockDiag hn V') = blockDiag hn (fun t => matMul (V t) (V' t)) := by
  funext i j
  obtain ⟨t, x, rfl⟩ := finProdIdx_surj hn i
  obtain ⟨t', x', rfl⟩ := finProdIdx_surj hn j
  simp only [matMul]
  rw [finSum_prod, finSum_eq_single t]
  · rw [blockDiag_entry]
    by_cases htt : t = t'
    · subst htt
      rw [ite_eq_left rfl]
      exact finSum_congr (fun y => by rw [blockDiag_entry, blockDiag_entry, ite_eq_left rfl, ite_eq_left rfl])
    · rw [ite_eq_right htt]
      exact finSum_eq_zero (fun y => by
        rw [blockDiag_entry, blockDiag_entry, ite_eq_right htt, mul_zero])
  · intro s hs
    exact finSum_eq_zero (fun y => by rw [blockDiag_entry, ite_eq_right (Ne.symm hs), zero_mul])

theorem blockDiag_matId {m n : Nat} (hn : 0 < n) :
    blockDiag hn (fun _ : Fin m => matId n) = (matId (m * n) : Mat (m * n) (m * n) R) := by
  funext i j
  obtain ⟨t, x, rfl⟩ := finProdIdx_surj hn i
  obtain ⟨t', x', rfl⟩ := finProdIdx_surj hn j
  rw [blockDiag_entry]
  simp only [matId, finProdIdx_eq_iff hn]
  by_cases htt : t = t' <;> by_cases hxx : x = x' <;> simp [htt, hxx]

/-- Prefix product `U_{k-1} ⋯ U_0` of a gate sequence (gates beyond `T` are ignored). -/
def gatePrefix {T N : Nat} (U : Fin T → Mat N N R) : Nat → Mat N N R
  | 0 => matId N
  | k + 1 => if h : k < T then matMul (U ⟨k, h⟩) (gatePrefix U k) else gatePrefix U k

/-- Inverse prefix product `Uinv_0 ⋯ Uinv_{k-1}`. -/
def gatePrefixInv {T N : Nat} (Uinv : Fin T → Mat N N R) : Nat → Mat N N R
  | 0 => matId N
  | k + 1 => if h : k < T then matMul (gatePrefixInv Uinv k) (Uinv ⟨k, h⟩) else gatePrefixInv Uinv k

theorem gatePrefix_mul_inv {T N : Nat} (U Uinv : Fin T → Mat N N R)
    (hUU : ∀ g, matMul (U g) (Uinv g) = matId N) (k : Nat) :
    matMul (gatePrefix U k) (gatePrefixInv Uinv k) = matId N := by
  induction k with
  | zero => exact matMul_id_left _
  | succ k ih =>
      by_cases h : k < T
      · simp only [gatePrefix, gatePrefixInv, h, ↓reduceDIte]
        rw [matMul_assoc, ← matMul_assoc (gatePrefix U k), ih, matMul_id_left, hUU]
      · simp only [gatePrefix, gatePrefixInv, h, ↓reduceDIte]
        exact ih

theorem gatePrefixInv_mul {T N : Nat} (U Uinv : Fin T → Mat N N R)
    (hUinvU : ∀ g, matMul (Uinv g) (U g) = matId N) (k : Nat) :
    matMul (gatePrefixInv Uinv k) (gatePrefix U k) = matId N := by
  induction k with
  | zero => exact matMul_id_left _
  | succ k ih =>
      by_cases h : k < T
      · simp only [gatePrefix, gatePrefixInv, h, ↓reduceDIte]
        rw [matMul_assoc, ← matMul_assoc (Uinv ⟨k, h⟩), hUinvU, matMul_id_left, ih]
      · simp only [gatePrefix, gatePrefixInv, h, ↓reduceDIte]
        exact ih

/-- Feynman-Kitaev history operator `W = Σ_t |t⟩⟨t| ⊗ U_t ⋯ U_1` of the circuit `U`. -/
def historyOp (T : Nat) {N : Nat} (hN : 0 < N) (U : Fin T → Mat N N R) :
    Mat ((T + 1) * N) ((T + 1) * N) R :=
  blockDiag hN (fun t : Fin (T + 1) => gatePrefix U t.val)

/-- `W⁻¹ = Σ_t |t⟩⟨t| ⊗ Uinv_1 ⋯ Uinv_t`. -/
def historyOpInv (T : Nat) {N : Nat} (hN : 0 < N) (Uinv : Fin T → Mat N N R) :
    Mat ((T + 1) * N) ((T + 1) * N) R :=
  blockDiag hN (fun t : Fin (T + 1) => gatePrefixInv Uinv t.val)

/-- For every circuit `U_1, …, U_T` of gates with two-sided inverses over any commutative ring,
    the Krylov vectors `(W A_FK W⁻¹)^k (|0⟩ ⊗ e0)` of the history-conjugated clock-data matrix are
    `W u` with `u ∈ span_t (|t⟩ ⊗ e0, |t⟩ ⊗ Pi e0)`. The clock-data matrix `A_FK` contains no
    gates; the circuit enters only through `W` and `W⁻¹`. -/
theorem fk_circuit_krylov_invariant (T : Nat) {N : Nat} (hN : 0 < N)
    (U Uinv : Fin T → Mat N N R)
    (hUU : ∀ g, matMul (U g) (Uinv g) = matId N) (hUinvU : ∀ g, matMul (Uinv g) (U g) = matId N)
    (M_clock : Mat (T + 1) (T + 1) R) (β_in γ s : R) (Pi : Mat N N R)
    (hProj : matMul Pi Pi = matScale s Pi) (k : Nat) :
    ∃ u : Fin ((T + 1) * N) → R,
      InFlatTwoProjClockSpan T hN Pi u ∧
      matVecMul (matPow (matMul (matMul (historyOp T hN U) (fkClockMat T hN M_clock β_in γ Pi))
        (historyOpInv T hN Uinv)) k) (flatE0 T hN) = matVecMul (historyOp T hN U) u := by
  have hWW : matMul (historyOp T hN U) (historyOpInv T hN Uinv) = matId ((T + 1) * N) := by
    unfold historyOp historyOpInv
    rw [matMul_blockDiag]
    rw [show (fun t : Fin (T + 1) => matMul (gatePrefix U t.val) (gatePrefixInv Uinv t.val)) =
      fun _ => matId N from funext (fun t => gatePrefix_mul_inv U Uinv hUU t.val)]
    exact blockDiag_matId hN
  have hWinvW : matMul (historyOpInv T hN Uinv) (historyOp T hN U) = matId ((T + 1) * N) := by
    unfold historyOp historyOpInv
    rw [matMul_blockDiag]
    rw [show (fun t : Fin (T + 1) => matMul (gatePrefixInv Uinv t.val) (gatePrefix U t.val)) =
      fun _ => matId N from funext (fun t => gatePrefixInv_mul U Uinv hUinvU t.val)]
    exact blockDiag_matId hN
  have hWinv0 : matVecMul (historyOpInv T hN Uinv) (flatE0 T hN) = flatE0 T hN := by
    funext i
    obtain ⟨t, x, rfl⟩ := finProdIdx_surj hN i
    unfold historyOpInv
    rw [matVecMul_blockDiag_slice, flatE0_slice]
    show _ = (fun x : Fin N => (flatE0 T hN : Fin ((T + 1) * N) → R) (finProdIdx t x)) x
    rw [flatE0_slice]
    by_cases ht : t = ⟨0, Nat.zero_lt_succ T⟩
    · subst ht
      rw [ite_eq_left rfl]
      show matVecMul (matId N) (e0 hN) x = e0 hN x
      rw [matVecMul_id]
    · rw [ite_eq_right ht, matVecMul_zero]
  exact fk_history_conjugated_krylov_invariant T hN M_clock β_in γ s Pi hProj
    (historyOp T hN U) (historyOpInv T hN Uinv) hWW hWinvW hWinv0 k

end Generic

/-! #### Instances: orthogonal `Z[1/sqrt 2]` circuits (Hadamard) and a Fibonacci braid gate -/

/-- Circuits of orthogonal `Dyadic` gates (`Uᵀ U ≈ U Uᵀ ≈ I`), such as `hadamard2`, `cnot4`,
    `toffoli8`, read in `DyadicQ = Z[1/sqrt 2]`: the Krylov vectors of the history-conjugated
    clock-data matrix are `W u` with `u` in the two-projector clock span. -/
theorem fk_orthogonal_dyadic_circuit_krylov_invariant (T : Nat) {N : Nat} (hN : 0 < N)
    (U : Fin T → Mat N N Dyadic)
    (hOrthL : ∀ g, MatEquiv (matMul (transpose (U g)) (U g)) (matId N))
    (hOrthR : ∀ g, MatEquiv (matMul (U g) (transpose (U g))) (matId N))
    (M_clock : Mat (T + 1) (T + 1) DyadicQ) (β_in γ s : DyadicQ) (Pi : Mat N N DyadicQ)
    (hProj : matMul Pi Pi = matScale s Pi) (k : Nat) :
    ∃ u : Fin ((T + 1) * N) → DyadicQ,
      InFlatTwoProjClockSpan T hN Pi u ∧
      matVecMul (matPow (matMul (matMul (historyOp T hN (fun g => DyadicQ.matMk (U g)))
          (fkClockMat T hN M_clock β_in γ Pi))
          (historyOpInv T hN (fun g => DyadicQ.matMk (transpose (U g))))) k) (flatE0 T hN) =
        matVecMul (historyOp T hN (fun g => DyadicQ.matMk (U g))) u := by
  refine fk_circuit_krylov_invariant T hN _ _ (fun g => ?_) (fun g => ?_) M_clock β_in γ s Pi hProj k
  · rw [← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matId, DyadicQ.matMk_eq_iff]
    exact hOrthR g
  · rw [← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matId, DyadicQ.matMk_eq_iff]
    exact hOrthL g

/-- One-qubit projector `|1⟩⟨1|` over `R`. -/
def proj1 {R : Type} [CommRingOps R] : Mat 2 2 R :=
  fun i j => if i.val = 1 ∧ j.val = 1 then 1 else 0

theorem proj1_sq {R : Type} [CommRingOps R] : matMul (proj1 : Mat 2 2 R) proj1 = matScale 1 proj1 := by
  rw [matScale_one]
  funext i j
  simp only [matMul, finSum, proj1]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => simp [mul_zero, zero_add]
  | ⟨0, _⟩, ⟨1, _⟩ => simp [mul_zero, zero_mul, zero_add]
  | ⟨1, _⟩, ⟨0, _⟩ => simp [mul_zero, zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ => simp [mul_zero, zero_add, mul_one]

/-- The all-Hadamard circuit `H, H, …, H` of any length `T` on one qubit over `Z[1/sqrt 2]`, with
    readout projector `|1⟩⟨1|`: for every clock matrix, input penalty, readout weight and power `k`,
    the Krylov vector of `W A_FK W⁻¹` at `|0⟩ ⊗ |0⟩` is `W u` with `u` in the two-projector
    clock span. All hypotheses of `fk_circuit_krylov_invariant` are discharged. -/
theorem fk_hadamard_circuit_krylov_invariant (T : Nat)
    (M_clock : Mat (T + 1) (T + 1) DyadicQ) (β_in γ : DyadicQ) (k : Nat) :
    ∃ u : Fin ((T + 1) * 2) → DyadicQ,
      InFlatTwoProjClockSpan T Nat.zero_lt_two proj1 u ∧
      matVecMul (matPow (matMul (matMul
          (historyOp T Nat.zero_lt_two (fun _ => DyadicQ.matMk hadamard2))
          (fkClockMat T Nat.zero_lt_two M_clock β_in γ proj1))
          (historyOpInv T Nat.zero_lt_two (fun _ => DyadicQ.matMk (transpose hadamard2)))) k)
        (flatE0 T Nat.zero_lt_two) =
      matVecMul (historyOp T Nat.zero_lt_two (fun _ => DyadicQ.matMk hadamard2)) u :=
  fk_orthogonal_dyadic_circuit_krylov_invariant T Nat.zero_lt_two (fun _ => hadamard2)
    (fun _ => hadamard2_orthogonal)
    (fun _ => by rw [hadamard2_symm]; exact hadamard2_sq)
    M_clock β_in γ 1 proj1 proj1_sq k

/-- Temperley-Lieb generator `e = u wᵀ` over `Z[zeta_10]` with `u = (1, 0)`, `w = (phi, 1)`,
    so `e^2 = phi e`. -/
def fibTL : Mat 2 2 Zeta10 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Zeta10.phi
  | 0, 1 => Zeta10.one
  | _, _ => Zeta10.zero

/-- Kauffman braid gate `sigma = A · I + A⁻¹ · e` with `A = zeta_10^3`. -/
def fibBraid : Mat 2 2 Zeta10 :=
  matAdd (matScale Zeta10.kauffmanA (matId 2)) (matScale Zeta10.kauffmanAInv fibTL)

/-- `sigma⁻¹ = A⁻¹ · I + A · e`. -/
def fibBraidInv : Mat 2 2 Zeta10 :=
  matAdd (matScale Zeta10.kauffmanAInv (matId 2)) (matScale Zeta10.kauffmanA fibTL)

theorem fibTL_sq : matMul fibTL fibTL = matScale Zeta10.phi fibTL := by
  funext i j
  revert i j
  decide

theorem fibBraid_mul_inv : matMul fibBraid fibBraidInv = matId 2 := by
  funext i j
  revert i j
  decide

theorem fibBraidInv_mul : matMul fibBraidInv fibBraid = matId 2 := by
  funext i j
  revert i j
  decide

/-- The circuit `sigma, sigma, …, sigma` of any length `T` of the Kauffman braid gate over
    `Z[zeta_10]`, with readout projector `|1⟩⟨1|`: every Krylov vector of
    `W A_FK W⁻¹` at `|0⟩ ⊗ |0⟩` is `W u` with `u` in the two-projector clock span. -/
theorem fk_fibonacci_braid_krylov_invariant (T : Nat)
    (M_clock : Mat (T + 1) (T + 1) Zeta10) (β_in γ : Zeta10) (k : Nat) :
    ∃ u : Fin ((T + 1) * 2) → Zeta10,
      InFlatTwoProjClockSpan T Nat.zero_lt_two proj1 u ∧
      matVecMul (matPow (matMul (matMul
          (historyOp T Nat.zero_lt_two (fun _ => fibBraid))
          (fkClockMat T Nat.zero_lt_two M_clock β_in γ proj1))
          (historyOpInv T Nat.zero_lt_two (fun _ => fibBraidInv))) k)
        (flatE0 T Nat.zero_lt_two) =
      matVecMul (historyOp T Nat.zero_lt_two (fun _ => fibBraid)) u :=
  fk_circuit_krylov_invariant T Nat.zero_lt_two _ _ (fun _ => fibBraid_mul_inv)
    (fun _ => fibBraidInv_mul) M_clock β_in γ 1 proj1 proj1_sq k

/-! ### Part 4: Cellular `F_2`-Chain Complexes -/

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
  rw [funext h]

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

/-- Exchange of summation: `Σ_i a_i (Σ_j M_ij b_j) = Σ_j (Σ_i a_i M_ij) b_j` over `F_2`. -/
theorem xorSum_pair_swap {m n : Nat} (a : Fin m → Bool) (b : Fin n → Bool)
    (M : Fin m → Fin n → Bool) :
    xorSum (fun i => a i && xorSum (fun j => M i j && b j)) =
    xorSum (fun j => xorSum (fun i => a i && M i j) && b j) := by
  calc xorSum (fun i => a i && xorSum (fun j => M i j && b j))
      = xorSum (fun i => xorSum (fun j => a i && (M i j && b j))) :=
        xorSum_congr (fun i => (xorSum_and_left _ _).symm)
    _ = xorSum (fun j => xorSum (fun i => a i && (M i j && b j))) := xorSum_comm _
    _ = xorSum (fun j => xorSum (fun i => a i && M i j) && b j) :=
        xorSum_congr (fun j => by
          rw [← xorSum_and_right]
          exact xorSum_congr (fun i => (Bool.and_assoc _ _ _).symm))

/-- Finite cellular `F_2`-chain complex `C_2 --d2--> C_1 --d1--> C_0` with `d1 ∘ d2 = 0`
    (`d_k c e = true` when the cell `e` lies in the boundary of `c`). -/
structure ChainComplex2 (n0 n1 n2 : Nat) where
  d1 : Fin n1 → Fin n0 → Bool
  d2 : Fin n2 → Fin n1 → Bool
  d1_d2_zero : ∀ (f : Fin n2) (v : Fin n0), xorSum (fun e => d2 f e && d1 e v) = false

/-- A 2-cycle (`∂₂ S = 0`); in a Squier complex, a Squier sphere. -/
def IsSquierSphere {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (S : Fin n2 → Bool) : Prop :=
  ∀ e : Fin n1, xorSum (fun f => S f && C.d2 f e) = false

instance {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (S : Fin n2 → Bool) :
    Decidable (IsSquierSphere C S) := by
  unfold IsSquierSphere
  infer_instance

/-- A 2-cochain `eps` (`false = +1`, `true = -1`) is a coboundary `eps = δ¹ phi`: some edge
    gauge `phi : Fin n1 → Bool` realizes it. -/
def IsCoboundary {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2) (eps : Fin n2 → Bool) : Prop :=
  ∃ phi : Fin n1 → Bool, ∀ f : Fin n2, xorSum (fun e => C.d2 f e && phi e) = eps f

/-- Pairing `⟨S, eps⟩ = Σ_{f ∈ S} eps(f) (mod 2)` of a 2-chain with a 2-cochain. -/
def sphereHolonomy {n2 : Nat} (S eps : Fin n2 → Bool) : Bool :=
  xorSum (fun f => S f && eps f)

/-- A coboundary pairs to `false` (`+1`) with every 2-cycle. -/
theorem coboundary_holonomy_trivial {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2)
    (S eps : Fin n2 → Bool)
    (hCob : IsCoboundary C eps) (hSph : IsSquierSphere C S) :
    sphereHolonomy S eps = false := by
  rcases hCob with ⟨phi, hphi⟩
  unfold sphereHolonomy
  calc xorSum (fun f => S f && eps f)
      = xorSum (fun f => S f && xorSum (fun e => C.d2 f e && phi e)) :=
        xorSum_congr (fun f => by rw [hphi f])
    _ = xorSum (fun e => xorSum (fun f => S f && C.d2 f e) && phi e) := xorSum_pair_swap _ _ _
    _ = xorSum (fun _ : Fin n1 => false) :=
        xorSum_congr (fun e => by rw [hSph e]; rfl)
    _ = false := xorSum_false

/-- A 2-cochain pairing to `true` (`-1`) with some 2-cycle is not a coboundary: no edge gauge
    realizes it. This is non-exactness in `C² / δ¹ C¹`; it is a nonzero class in `H²` of a larger
    complex only if `eps` is also a cocycle there (compare `idemp_a4_frustrated_not_cocycle`). -/
theorem squier_sphere_frustrates_coboundary {n0 n1 n2 : Nat} (C : ChainComplex2 n0 n1 n2)
    (S eps : Fin n2 → Bool)
    (hSph : IsSquierSphere C S) (hHol : sphereHolonomy S eps = true) :
    ¬ IsCoboundary C eps := by
  intro hCob
  have hFalse := coboundary_holonomy_trivial C S eps hCob hSph
  rw [hHol] at hFalse
  exact Bool.noConfusion hFalse

/-- Finite cellular `F_2`-chain complex `C_3 --d3--> C_2 --d2--> C_1 --d1--> C_0`. -/
structure ChainComplex3 (n0 n1 n2 n3 : Nat) extends ChainComplex2 n0 n1 n2 where
  d3 : Fin n3 → Fin n2 → Bool
  d2_d3_zero : ∀ (c : Fin n3) (e : Fin n1), xorSum (fun f => d3 c f && d2 f e) = false

/-- `S` is a 2-boundary: `S = ∂₃ c` for some 3-chain `c`. -/
def IsBoundary2 {n0 n1 n2 n3 : Nat} (C : ChainComplex3 n0 n1 n2 n3) (S : Fin n2 → Bool) : Prop :=
  ∃ c : Fin n3 → Bool, ∀ f : Fin n2, xorSum (fun g => c g && C.d3 g f) = S f

/-- `eps` is a 2-cocycle: `δ² eps = 0`, i.e. `eps` sums to `false` on the boundary of every
    3-cell. -/
def IsCocycle2 {n0 n1 n2 n3 : Nat} (C : ChainComplex3 n0 n1 n2 n3) (eps : Fin n2 → Bool) : Prop :=
  ∀ c : Fin n3, xorSum (fun f => C.d3 c f && eps f) = false

instance {n0 n1 n2 n3 : Nat} (C : ChainComplex3 n0 n1 n2 n3) (eps : Fin n2 → Bool) :
    Decidable (IsCocycle2 C eps) := by
  unfold IsCocycle2
  infer_instance

/-- A 2-boundary pairs to `false` with every 2-cocycle. -/
theorem boundary_holonomy_trivial {n0 n1 n2 n3 : Nat} (C : ChainComplex3 n0 n1 n2 n3)
    (S eps : Fin n2 → Bool) (hB : IsBoundary2 C S) (hC : IsCocycle2 C eps) :
    sphereHolonomy S eps = false := by
  rcases hB with ⟨c, hc⟩
  unfold sphereHolonomy
  calc xorSum (fun f => S f && eps f)
      = xorSum (fun f => xorSum (fun g => c g && C.d3 g f) && eps f) :=
        xorSum_congr (fun f => by rw [hc f])
    _ = xorSum (fun g => c g && xorSum (fun f => C.d3 g f && eps f)) :=
        (xorSum_pair_swap _ _ _).symm
    _ = xorSum (fun _ : Fin n3 => false) :=
        xorSum_congr (fun g => by rw [hC g]; cases c g <;> rfl)
    _ = false := xorSum_false

/-- A 2-chain pairing to `true` with some 2-cocycle is not a 2-boundary. -/
theorem not_boundary_of_cocycle_pairing {n0 n1 n2 n3 : Nat} (C : ChainComplex3 n0 n1 n2 n3)
    (S eps : Fin n2 → Bool) (hC : IsCocycle2 C eps) (hHol : sphereHolonomy S eps = true) :
    ¬ IsBoundary2 C S := by
  intro hB
  have hFalse := boundary_holonomy_trivial C S eps hB hC
  rw [hHol] at hFalse
  exact Bool.noConfusion hFalse

/-- Bit vector `(a, b, c, d)` as a function on `Fin 4`. -/
def boolVec4 (a b c d : Bool) : Fin 4 → Bool := fun f =>
  match f.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem boolVec4_eta (S : Fin 4 → Bool) : S = boolVec4 (S 0) (S 1) (S 2) (S 3) := by
  funext f
  match f with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-! ### Part 5: Squier Complex of `Idemp {aa -> a}` on `"aaaa"` -/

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
    - `3`: Peiffer square `(e0, e4) ⇔ (e2, e3)` on `"aaaa"` (disjoint redexes at 0 and 2) -/
def idempA4_d2 : Fin 4 → Fin 6 → Bool := fun f e =>
  match f.val, e.val with
  | 0, 0 | 0, 1 => true
  | 1, 1 | 1, 2 => true
  | 2, 3 | 2, 4 => true
  | 3, 0 | 3, 2 | 3, 3 | 3, 4 => true
  | _, _ => false

/-- The 2-skeleton of Squier's complex of `Idemp {aa -> a}` restricted to `"aaaa"` and its
    descendants. -/
def idempA4Complex : ChainComplex2 4 6 4 where
  d1 := idempA4_d1
  d2 := idempA4_d2
  d1_d2_zero := by decide

/-- The 4-face 2-cycle `S = f0 + f1 + f2 + f3`. -/
def idempA4Sphere : Fin 4 → Bool := fun _ => true

/-- Uniform 2-cochain assigning `epsCrit` to the 3 critical digons and `epsPeif` to the
    Peiffer square. -/
def idempA4UniformEps (epsCrit epsPeif : Bool) : Fin 4 → Bool := fun f =>
  match f.val with
  | 3 => epsPeif
  | _ => epsCrit

/-- `eps = (-1, +1)`: critical digons `-1` (`true`), Peiffer square `+1` (`false`). -/
def idempA4EpsCritNeg : Fin 4 → Bool := idempA4UniformEps true false

/-- `eps = (+1, -1)`: critical digons `+1` (`false`), Peiffer square `-1` (`true`). -/
def idempA4EpsPeifNeg : Fin 4 → Bool := idempA4UniformEps false true

/-- `eps = (-1, -1)`: all 4 faces `-1` (`true`). -/
def idempA4EpsBothNeg : Fin 4 → Bool := idempA4UniformEps true true

/-- Simplicial face-map edge gauge `phi(a^k, pos) = (-1)^pos`. -/
def idempA4SimplicialPhi : Fin 6 → Bool := fun e =>
  match e.val with
  | 1 | 4 => true
  | _ => false

theorem idemp_a4_is_sphere : IsSquierSphere idempA4Complex idempA4Sphere := by
  decide

/-- In the 2-skeleton `idempA4Complex`, `S = f0 + f1 + f2 + f3` is a 2-cycle pairing to `-1`
    with both `eps = (-1, +1)` and `eps = (+1, -1)`, so no edge gauge realizes either
    (non-exactness in `C² / δ¹ C¹`; the 2-skeleton has no 3-cells). In Squier's full complex
    neither cochain is a cocycle (`idemp_a4_frustrated_not_cocycle`). -/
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

/-- `eps = (-1, -1)` pairs trivially with `S` and is realized by the simplicial gauge
    `phi(a^k, i) = (-1)^i`. -/
theorem idemp_a4_simplicial_flat :
    sphereHolonomy idempA4Sphere idempA4EpsBothNeg = false ∧
    IsCoboundary idempA4Complex idempA4EpsBothNeg := by
  refine ⟨by decide, ⟨idempA4SimplicialPhi, by decide⟩⟩

/-- Squier's 3-complex for `Idemp("aaaa")`: the 2-skeleton plus one 3-cell `c0` for the critical
    triple on `"aaaa"` (redexes at positions 0, 1, 2), whose boundary is all four 2-cells. -/
def idempA4Complex3 : ChainComplex3 4 6 4 1 where
  toChainComplex2 := idempA4Complex
  d3 := fun _ _ => true
  d2_d3_zero := by decide

/-- `∂₃ c0 = idempA4Sphere`, so the 2-cycle `S` is a boundary and its class in `H₂` vanishes. -/
theorem idemp_a4_sphere_is_boundary :
    (∀ f : Fin 4, xorSum (fun g : Fin 1 => idempA4Complex3.d3 g f) = idempA4Sphere f) ∧
    IsBoundary2 idempA4Complex3 idempA4Sphere :=
  ⟨by decide, ⟨fun _ => true, by decide⟩⟩

/-- In Squier's 3-complex, `eps = (-1, +1)` and `eps = (+1, -1)` are not 2-cocycles
    (`δ² eps (c0) = -1`), so they define no class in `H²`; `eps = (-1, -1)` is a cocycle. -/
theorem idemp_a4_frustrated_not_cocycle :
    ¬ IsCocycle2 idempA4Complex3 idempA4EpsCritNeg ∧
    ¬ IsCocycle2 idempA4Complex3 idempA4EpsPeifNeg ∧
    IsCocycle2 idempA4Complex3 idempA4EpsBothNeg := by
  decide

/-- `H₂ = 0` for Squier's 3-complex of `Idemp("aaaa")`: every 2-cycle is a boundary. -/
theorem idemp_a4_cycles_are_boundaries (S : Fin 4 → Bool)
    (hS : IsSquierSphere idempA4Complex3.toChainComplex2 S) :
    IsBoundary2 idempA4Complex3 S := by
  have key : ∀ a b c d : Bool, IsSquierSphere idempA4Complex3.toChainComplex2 (boolVec4 a b c d) →
      ∀ f : Fin 4, xorSum (fun g : Fin 1 => a && idempA4Complex3.d3 g f) = boolVec4 a b c d f := by
    decide
  rw [boolVec4_eta S] at hS ⊢
  exact ⟨fun _ => S 0, key _ _ _ _ hS⟩

/-- `H² = 0` for Squier's 3-complex of `Idemp("aaaa")`: every 2-cocycle is a coboundary, with the
    explicit gauge `phi = (eps0, 0, eps1, eps2, 0, 0)`. -/
theorem idemp_a4_cocycles_are_coboundaries (eps : Fin 4 → Bool)
    (hC : IsCocycle2 idempA4Complex3 eps) :
    IsCoboundary idempA4Complex3.toChainComplex2 eps := by
  let gauge : Bool → Bool → Bool → Fin 6 → Bool := fun a b c e =>
    match e.val with
    | 0 => a
    | 2 => b
    | 3 => c
    | _ => false
  have key : ∀ a b c d : Bool, IsCocycle2 idempA4Complex3 (boolVec4 a b c d) →
      ∀ f : Fin 4, xorSum (fun e => idempA4Complex3.d2 f e && gauge a b c e) =
        boolVec4 a b c d f := by
    decide
  rw [boolVec4_eta eps] at hC ⊢
  exact ⟨gauge (eps 0) (eps 1) (eps 2), key _ _ _ _ hC⟩

/-! ### Part 6: A 3-Complex with `H₂ ≠ 0` and `H² ≠ 0` -/

/-- Two tetrahedra `0123` and `0124` glued along the triangle `012`.
    Edges (`Fin 9`): `01, 02, 12, 03, 13, 23, 04, 14, 24`. -/
def twoTetra_d1 : Fin 9 → Fin 5 → Bool := fun e v =>
  match e.val, v.val with
  | 0, 0 | 0, 1 => true
  | 1, 0 | 1, 2 => true
  | 2, 1 | 2, 2 => true
  | 3, 0 | 3, 3 => true
  | 4, 1 | 4, 3 => true
  | 5, 2 | 5, 3 => true
  | 6, 0 | 6, 4 => true
  | 7, 1 | 7, 4 => true
  | 8, 2 | 8, 4 => true
  | _, _ => false

/-- Triangles (`Fin 7`): `012, 013, 023, 123, 014, 024, 124`. -/
def twoTetra_d2 : Fin 7 → Fin 9 → Bool := fun f e =>
  match f.val, e.val with
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 0 | 1, 3 | 1, 4 => true
  | 2, 1 | 2, 3 | 2, 5 => true
  | 3, 2 | 3, 4 | 3, 5 => true
  | 4, 0 | 4, 6 | 4, 7 => true
  | 5, 1 | 5, 6 | 5, 8 => true
  | 6, 2 | 6, 7 | 6, 8 => true
  | _, _ => false

/-- The 3-complex with the tetrahedron `0123` solid (one 3-cell) and `0124` hollow. -/
def twoTetraComplex : ChainComplex3 5 9 7 1 where
  d1 := twoTetra_d1
  d2 := twoTetra_d2
  d1_d2_zero := by decide
  d3 := fun _ f => f.val < 4
  d2_d3_zero := by decide

/-- Boundary of the hollow tetrahedron: `012 + 014 + 024 + 124`. -/
def twoTetraHollow : Fin 7 → Bool := fun f => f.val = 0 || 4 ≤ f.val

/-- Boundary of the solid tetrahedron: `012 + 013 + 023 + 123`. -/
def twoTetraSolid : Fin 7 → Bool := fun f => f.val < 4

/-- Indicator 2-cochain of the triangle `014`. -/
def twoTetraEps : Fin 7 → Bool := fun f => f.val = 4

/-- `H₂ ≠ 0` and `H² ≠ 0` for `twoTetraComplex`: the hollow sphere is a 2-cycle that is not a
    boundary, and the indicator of `014` is a 2-cocycle that is not a coboundary. The solid
    sphere is a boundary, so `∂₃` is not vacuous. -/
theorem twoTetra_H2_nonzero :
    IsSquierSphere twoTetraComplex.toChainComplex2 twoTetraHollow ∧
    ¬ IsBoundary2 twoTetraComplex twoTetraHollow ∧
    IsCocycle2 twoTetraComplex twoTetraEps ∧
    ¬ IsCoboundary twoTetraComplex.toChainComplex2 twoTetraEps ∧
    IsBoundary2 twoTetraComplex twoTetraSolid := by
  have hSph : IsSquierSphere twoTetraComplex.toChainComplex2 twoTetraHollow := by decide
  have hCoc : IsCocycle2 twoTetraComplex twoTetraEps := by decide
  have hHol : sphereHolonomy twoTetraHollow twoTetraEps = true := by decide
  exact ⟨hSph, not_boundary_of_cocycle_pairing twoTetraComplex _ _ hCoc hHol, hCoc,
    squier_sphere_frustrates_coboundary twoTetraComplex.toChainComplex2 _ _ hSph hHol,
    ⟨fun _ => true, by decide⟩⟩

/-! ### Part 7: Scalar Relations Around the `Idemp("aaaa")` Sphere Force `P = -P` -/

section Connection

variable {R : Type} [CommRingOps R]

/-- Sign map `{false ↦ 1, true ↦ -1}` from `(Bool, xor)` to `(R, *)`. -/
def signR (b : Bool) : R := if b then -1 else 1

theorem signR_xor (a b : Bool) : (signR (xor a b) : R) = signR a * signR b := by
  cases a <;> cases b
  · show (1 : R) = 1 * 1; rw [one_mul]
  · show (-1 : R) = 1 * -1; rw [one_mul]
  · show (-1 : R) = -1 * 1; rw [mul_one]
  · show (1 : R) = -1 * -1; rw [neg_mul_neg, one_mul]

theorem signR_sq (b : Bool) : (signR b : R) * signR b = 1 := by
  rw [← signR_xor, Bool.xor_self]
  rfl

/-- Composing `L` scalar relations `P_{k+1} = ±P_k` multiplies `P_0` by the product of the
    signs. -/
theorem scalar_loop_prod {d L : Nat} (P : Fin (L + 1) → Mat d d R) (sgn : Fin L → Bool)
    (hstep : ∀ k : Fin L, P k.succ = matScale (signR (sgn k)) (P k.castSucc)) :
    P (Fin.last L) = matScale (signR (xorSum sgn)) (P ⟨0, Nat.zero_lt_succ L⟩) := by
  induction L with
  | zero =>
      show P 0 = matScale (1 : R) (P 0)
      rw [matScale_one]
  | succ L ih =>
      have hprev := ih (fun k : Fin (L + 1) => P k.castSucc) (fun k : Fin L => sgn k.castSucc)
        (fun k => hstep k.castSucc)
      have hlast := hstep (Fin.last L)
      have hsuccLast : (Fin.last L).succ = Fin.last (L + 1) := by ext; simp
      rw [hsuccLast] at hlast
      rw [hlast]
      change matScale (signR (sgn (Fin.last L))) (P (Fin.last L).castSucc) = _
      rw [hprev, matScale_scale]
      show matScale (signR (sgn (Fin.last L)) * signR (xorSum (fun k : Fin L => sgn k.castSucc)))
          (P ⟨0, Nat.zero_lt_succ (L + 1)⟩) =
        matScale (signR (xor (xorSum (fun k : Fin L => sgn k.castSucc)) (sgn (Fin.last L))))
          (P ⟨0, Nat.zero_lt_succ (L + 1)⟩)
      rw [signR_xor, mul_comm]

/-- If `L` scalar relations `P_{k+1} = ±P_k` close up (`P_L = P_0`) with an odd number of
    `-1` signs, then `P_0 = -P_0`; when `R` has no 2-torsion this forces `P_0 = 0`, so `P_0`
    has no left inverse (for `d ≥ 1`, `0 ≠ 1`) and kills every vector. The content is the
    sign count; everything else is in the hypotheses. -/
theorem scalar_curvature_loop_no_invertible_connection {d L : Nat}
    (htwo : ∀ x : R, x = -x → x = 0) (h01 : (0 : R) ≠ 1)
    (P : Fin (L + 1) → Mat d d R) (sgn : Fin L → Bool)
    (hstep : ∀ k : Fin L, P k.succ = matScale (signR (sgn k)) (P k.castSucc))
    (hclose : P (Fin.last L) = P ⟨0, Nat.zero_lt_succ L⟩)
    (hodd : xorSum sgn = true) :
    P ⟨0, Nat.zero_lt_succ L⟩ = matZero d d ∧
    (1 ≤ d → ¬ ∃ M_inv : Mat d d R, matMul M_inv (P ⟨0, Nat.zero_lt_succ L⟩) = matId d) ∧
    (∀ v : Fin d → R, matVecMul (P ⟨0, Nat.zero_lt_succ L⟩) v = fun _ => 0) := by
  have hprod := scalar_loop_prod P sgn hstep
  rw [hclose, hodd] at hprod
  have hzero : P ⟨0, Nat.zero_lt_succ L⟩ = matZero d d := by
    funext i j
    apply htwo
    have hij : P ⟨0, Nat.zero_lt_succ L⟩ i j = signR true * P ⟨0, Nat.zero_lt_succ L⟩ i j :=
      congrFun (congrFun hprod i) j
    calc P ⟨0, Nat.zero_lt_succ L⟩ i j = signR true * P ⟨0, Nat.zero_lt_succ L⟩ i j := hij
      _ = -1 * P ⟨0, Nat.zero_lt_succ L⟩ i j := rfl
      _ = -(P ⟨0, Nat.zero_lt_succ L⟩ i j) := by rw [neg_mul, one_mul]
  refine ⟨hzero, ?_, ?_⟩
  · intro hd hinv
    rcases hinv with ⟨M_inv, hM⟩
    rw [hzero, matMul_zero_right] at hM
    have h00 := congrFun (congrFun hM ⟨0, hd⟩) ⟨0, hd⟩
    simp only [matZero, matId, ↓reduceIte] at h00
    exact h01 h00
  · intro v
    rw [hzero]
    funext i
    exact finSum_eq_zero (fun j => zero_mul _)

/-- The four scalar relations on an edge assignment `rho : Fin 6 → Mat d d R` for the 2-cells of
    `Idemp("aaaa")`:
    - `f0`: `rho(e0) = s_crit · rho(e1)`
    - `f1`: `rho(e1) = s_crit · rho(e2)`
    - `f2`: `rho(e3) = s_crit · rho(e4)`
    - `f3`: `rho(e0) * rho(e4) = s_peif · (rho(e2) * rho(e3))` -/
structure SatisfiesIdempA4Diamonds {d : Nat} (epsCrit epsPeif : Bool)
    (rho : Fin 6 → Mat d d R) : Prop where
  f0 : rho 0 = matScale (signR epsCrit) (rho 1)
  f1 : rho 1 = matScale (signR epsCrit) (rho 2)
  f2 : rho 3 = matScale (signR epsCrit) (rho 4)
  f3 : matMul (rho 0) (rho 4) = matScale (signR epsPeif) (matMul (rho 2) (rho 3))

/-- Path product `rho(p0)` along `p0 = e0 · e4 · e5 : aaaa -> aaa -> aa -> a`. -/
def idempA4Path0 {d : Nat} (rho : Fin 6 → Mat d d R) : Mat d d R :=
  matMul (matMul (rho 0) (rho 4)) (rho 5)

/-- The loop of path products around the sphere:
    `e0·e4·e5 —[f0]→ e1·e4·e5 —[f1]→ e2·e4·e5 —[f2]→ e2·e3·e5 —[f3]→ e0·e4·e5`. -/
def idempA4SphereLoop {d : Nat} (rho : Fin 6 → Mat d d R) : Fin 5 → Mat d d R
  | ⟨0, _⟩ => matMul (matMul (rho 0) (rho 4)) (rho 5)
  | ⟨1, _⟩ => matMul (matMul (rho 1) (rho 4)) (rho 5)
  | ⟨2, _⟩ => matMul (matMul (rho 2) (rho 4)) (rho 5)
  | ⟨3, _⟩ => matMul (matMul (rho 2) (rho 3)) (rho 5)
  | ⟨4, _⟩ => matMul (matMul (rho 0) (rho 4)) (rho 5)

/-- If an edge assignment satisfies the four scalar relations with `xor epsCrit epsPeif = true`,
    then going around the sphere gives `rho(p0) = -rho(p0)`; over a ring without 2-torsion,
    `rho(p0) = 0`, so neither `rho(p0)` nor the three edge matrices along `p0` are all left
    invertible (`d ≥ 1`, `0 ≠ 1`). -/
theorem frustrated_sphere_no_invertible_connection {d : Nat} (hd : 1 ≤ d)
    (htwo : ∀ x : R, x = -x → x = 0) (h01 : (0 : R) ≠ 1)
    (epsCrit epsPeif : Bool) (hfrust : xor epsCrit epsPeif = true)
    (rho : Fin 6 → Mat d d R) (hD : SatisfiesIdempA4Diamonds epsCrit epsPeif rho) :
    idempA4Path0 rho = matZero d d ∧
    (¬ ∃ M_inv : Mat d d R, matMul M_inv (idempA4Path0 rho) = matId d) ∧
    (¬ ∃ inv : Fin 6 → Mat d d R, ∀ e : Fin 6, matMul (inv e) (rho e) = matId d) ∧
    (∀ v : Fin d → R, matVecMul (idempA4Path0 rho) v = fun _ => 0) := by
  let sgn : Fin 4 → Bool := idempA4UniformEps epsCrit epsPeif
  have hodd : xorSum sgn = true := by
    cases epsCrit <;> cases epsPeif <;> first | contradiction | decide
  have hinv_c : ∀ A : Mat d d R,
      matScale (signR epsCrit) (matScale (signR epsCrit) A) = A := by
    intro A
    rw [matScale_scale, signR_sq, matScale_one]
  have hstep : ∀ k : Fin 4,
      idempA4SphereLoop rho k.succ =
        matScale (signR (sgn k)) (idempA4SphereLoop rho k.castSucc) := by
    intro k
    match k with
    | ⟨0, _⟩ =>
      change matMul (matMul (rho 1) (rho 4)) (rho 5) =
        matScale (signR epsCrit) (matMul (matMul (rho 0) (rho 4)) (rho 5))
      rw [hD.f0, matMul_scale_left, matMul_scale_left, hinv_c]
    | ⟨1, _⟩ =>
      change matMul (matMul (rho 2) (rho 4)) (rho 5) =
        matScale (signR epsCrit) (matMul (matMul (rho 1) (rho 4)) (rho 5))
      rw [hD.f1, matMul_scale_left, matMul_scale_left, hinv_c]
    | ⟨2, _⟩ =>
      change matMul (matMul (rho 2) (rho 3)) (rho 5) =
        matScale (signR epsCrit) (matMul (matMul (rho 2) (rho 4)) (rho 5))
      rw [hD.f2, matMul_scale_right, matMul_scale_left]
    | ⟨3, _⟩ =>
      change matMul (matMul (rho 0) (rho 4)) (rho 5) =
        matScale (signR epsPeif) (matMul (matMul (rho 2) (rho 3)) (rho 5))
      rw [hD.f3, matMul_scale_left]
  have ⟨hzero, hnoInv, hvec0⟩ :=
    scalar_curvature_loop_no_invertible_connection htwo h01
      (idempA4SphereLoop rho) sgn hstep rfl hodd
  have hnoEdgeInv :
      ¬ ∃ inv : Fin 6 → Mat d d R, ∀ e : Fin 6, matMul (inv e) (rho e) = matId d := by
    intro ⟨inv, hinv⟩
    apply hnoInv hd
    refine ⟨matMul (inv 5) (matMul (inv 4) (inv 0)), ?_⟩
    change matMul (matMul (inv 5) (matMul (inv 4) (inv 0)))
      (matMul (matMul (rho 0) (rho 4)) (rho 5)) = matId d
    rw [matMul_assoc, matMul_assoc, ← matMul_assoc (inv 0), ← matMul_assoc (inv 0), hinv 0,
      matMul_id_left, ← matMul_assoc (inv 4), hinv 4, matMul_id_left, hinv 5]
  exact ⟨hzero, hnoInv hd, hnoEdgeInv, hvec0⟩

end Connection

/-- `DyadicQ = Z[1/sqrt 2]` has no 2-torsion: `x = -x` forces `x = 0`. -/
theorem DyadicQ.eq_zero_of_eq_neg (x : DyadicQ) (h : x = -x) : x = 0 := by
  induction x using DyadicQ.ind with
  | h y =>
    have hy : y ≈ Dyadic.neg y := (DyadicQ.mk_eq_mk_iff _ _).mp h
    apply Quotient.sound
    have ha := hy.1
    have hb := hy.2
    dsimp [Dyadic.neg] at ha hb
    have hpos : Dyadic.pow2Int y.k ≠ 0 := Dyadic.pow2Int_ne_zero y.k
    have hxa : y.a = 0 := by
      have : (y.a + y.a) * Dyadic.pow2Int y.k = 0 := by
        rw [Int.add_mul]
        have := Int.neg_mul y.a (Dyadic.pow2Int y.k)
        omega
      rcases Int.mul_eq_zero.mp this with h2 | hp
      · omega
      · exact absurd hp hpos
    have hxb : y.b = 0 := by
      have : (y.b + y.b) * Dyadic.pow2Int y.k = 0 := by
        rw [Int.add_mul]
        have := Int.neg_mul y.b (Dyadic.pow2Int y.k)
        omega
      rcases Int.mul_eq_zero.mp this with h2 | hp
      · omega
      · exact absurd hp hpos
    constructor <;> simp [Dyadic.zero, hxa, hxb]

/-- Sign map `{false ↦ +1, true ↦ -1}` into `Dyadic`. -/
def signDyadic (b : Bool) : Dyadic :=
  if b then Dyadic.ofInt (-1) else Dyadic.one

/-- The scalar relations of `Idemp("aaaa")` modulo `MatEquiv` on a `Dyadic` edge assignment. -/
structure SatisfiesIdempA4DiamondsDyadic {d : Nat} (epsCrit epsPeif : Bool)
    (U : Fin 6 → Mat d d Dyadic) : Prop where
  f0 : MatEquiv (U 0) (matScale (signDyadic epsCrit) (U 1))
  f1 : MatEquiv (U 1) (matScale (signDyadic epsCrit) (U 2))
  f2 : MatEquiv (U 3) (matScale (signDyadic epsCrit) (U 4))
  f3 : MatEquiv (matMul (U 0) (U 4)) (matScale (signDyadic epsPeif) (matMul (U 2) (U 3)))

/-- No assignment of orthogonal `Z[1/sqrt 2]` matrices (`U_eᵀ U_e ≈ I_d`, `d ≥ 1`) to the edges of
    `Idemp("aaaa")` satisfies the four scalar relations with `xor epsCrit epsPeif = true`
    (the relations force `U_0 U_4 U_5 ≈ -(U_0 U_4 U_5)`, hence `≈ 0`). -/
theorem frustrated_sphere_no_orthogonal_dyadic_connection {d : Nat} (hd : 1 ≤ d)
    (epsCrit epsPeif : Bool) (hfrust : xor epsCrit epsPeif = true)
    (U : Fin 6 → Mat d d Dyadic)
    (hOrth : ∀ e : Fin 6, MatEquiv (matMul (transpose (U e)) (U e)) (matId d))
    (hD : SatisfiesIdempA4DiamondsDyadic epsCrit epsPeif U) :
    False := by
  have hsign : ∀ b : Bool, DyadicQ.mk (signDyadic b) = signR b := by
    intro b; cases b <;> decide
  have hscale : ∀ (b : Bool) (A : Mat d d Dyadic),
      DyadicQ.matMk (matScale (signDyadic b) A) = matScale (signR b) (DyadicQ.matMk A) := by
    intro b A
    funext i j
    show DyadicQ.mk (Dyadic.mul (signDyadic b) (A i j)) = _
    rw [DyadicQ.mk_mul, hsign]
    rfl
  let rho : Fin 6 → Mat d d DyadicQ := fun e => DyadicQ.matMk (U e)
  have hD' : SatisfiesIdempA4Diamonds epsCrit epsPeif rho := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hscale]; exact (DyadicQ.matMk_eq_iff _ _).mpr hD.f0
    · rw [← hscale]; exact (DyadicQ.matMk_eq_iff _ _).mpr hD.f1
    · rw [← hscale]; exact (DyadicQ.matMk_eq_iff _ _).mpr hD.f2
    · show matMul (DyadicQ.matMk (U 0)) (DyadicQ.matMk (U 4)) =
        matScale (signR epsPeif) (matMul (DyadicQ.matMk (U 2)) (DyadicQ.matMk (U 3)))
      rw [← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matMul, ← hscale]
      exact (DyadicQ.matMk_eq_iff _ _).mpr hD.f3
  have hinv : ∀ e : Fin 6, matMul (transpose (rho e)) (rho e) = matId d := by
    intro e
    show matMul (transpose (DyadicQ.matMk (U e))) (DyadicQ.matMk (U e)) = matId d
    rw [← DyadicQ.matMk_transpose, ← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matId,
      DyadicQ.matMk_eq_iff]
    exact hOrth e
  have h01 : (0 : DyadicQ) ≠ 1 := by decide
  exact (frustrated_sphere_no_invertible_connection hd DyadicQ.eq_zero_of_eq_neg h01
    epsCrit epsPeif hfrust rho hD').2.2.1 ⟨fun e => transpose (rho e), hinv⟩

end PvPCore
