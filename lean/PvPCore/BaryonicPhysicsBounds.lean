/-
  PvPCore/BaryonicPhysicsBounds.lean
  Baryonic physical complexity bounds in 3+1D spacetime:
    1. Realistic local 1-qubit depolarizing Pauli contraction, exact catalytic-dimension
       `D_C`-cancellation (`4 (Pr_acc(T) - 1/2)^2 <= (2^s - 1)(1 - eta)^{2T}`), pure-to-mixed
       convexity pullback, closed-box noisy BQCL depth collapse `O((s + 1)/eta)`, and
       open-box thermodynamic pumping / 3+1D boundary-cooling area law.
    2. The 3-Rung Global vs. Local Gauss-Law Catalytic Rigidity Hierarchy:
       - Rung 1 (Global Z_2): exact product catalysis flips parity `+1 -> -1`.
       - Rung 2 (Global U(1)): exact marginal catalysis locks `<Q_R>` yet jumps `<Q_R^2>: 0 -> 1`.
       - Rung 3 (Local Graph Gauss's Law, both U(1) and Z_2): discrete divergence theorem on
         arbitrary finite graphs `LatticeGraph V E`, exact all-moments & distribution lock under
         arbitrary gauge-invariant / Wilson-line unitaries, quantitative L_1 / TV data-processing
         bounds, concrete 2-link Wilson-line disturbance witness, and the neutral-dipole /
         closed-plaquette Wilson-loop escape hatch.
    3. Algebraic / dimensional-scaling deductions from externally supplied physical and GR horizon
       bounds: 3+1D baryonic rest mass (`m_B > 0`), 2D surface Landauer cooling, Schwarzschild hoop
       horizon exponent staircase (`Omega(n^{1/3} T) < Omega(n^{1/2} T) < Omega(n T)`), and
       finite de Sitter cosmological qubit ceiling (`2 G m_B n < c^2 R_dS`).
       Note on scope: Parts 1 and 2 mechanize operator-algebraic Pauli contraction and discrete
       lattice Gauss-law theorems from first principles, whereas Part 3 (and Theorem 1.7) mechanize
       ordered-ring algebraic deductions conditioned on externally supplied thermodynamic,
       lightcone, Schwarzschild, and de Sitter horizon inequalities.

  100% Classical.choice-free, zero `sorryAx`, polymorphic over `CommRingOps R`,
  `LinearOrderedCommRing R`, and concrete `DyadicQ` / `Int` realizations.
-/

import PvPCore.WAYCatalytic
import PvPCore.MetaCAPP

namespace PvPCore

/-! ### Part 0: Structural Powers, Ordered-Ring Helpers, Matrix Casts, & Lagrange Cauchy-Schwarz -/

/-- Structural power `2^m` with `twoPow (m + 1) = twoPow m * 2` definitionally at reducible transparency. -/
@[reducible] def twoPow : Nat → Nat
  | 0 => 1
  | m + 1 => twoPow m * 2

/-- Structural power `4^m` with `fourPow (m + 1) = fourPow m * 4` definitionally at reducible transparency. -/
@[reducible] def fourPow : Nat → Nat
  | 0 => 1
  | m + 1 => fourPow m * 4

theorem twoPow_eq (m : Nat) : twoPow m = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [twoPow, Nat.pow_succ, ih]

theorem fourPow_eq (m : Nat) : fourPow m = 4 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fourPow, Nat.pow_succ, ih]

theorem twoPow_pos (m : Nat) : 0 < twoPow m := by rw [twoPow_eq]; exact Nat.pow_pos (by decide)
theorem fourPow_pos (m : Nat) : 0 < fourPow m := by rw [fourPow_eq]; exact Nat.pow_pos (by decide)
theorem twoPow_add (s c : Nat) : twoPow (s + c) = twoPow s * twoPow c := by
  simp [twoPow_eq, Nat.pow_add]

instance (m : Nat) : NeZero (twoPow m) := ⟨Nat.ne_of_gt (twoPow_pos m)⟩
instance (m : Nat) : NeZero (fourPow m) := ⟨Nat.ne_of_gt (fourPow_pos m)⟩

/-- Dimension cast on square matrices along an equality `h : m = n`. -/
def matCast {R : Type} {m n : Nat} (h : m = n) (A : Mat m m R) : Mat n n R :=
  fun i j => A (Fin.cast h.symm i) (Fin.cast h.symm j)

theorem matCast_refl {R : Type} {n : Nat} (A : Mat n n R) : matCast rfl A = A := rfl
theorem matCast_transpose {R : Type} {m n : Nat} (h : m = n) (A : Mat m m R) :
    transpose (matCast h A) = matCast h (transpose A) := by subst h; rfl

section RingPowAndHelpers

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Structural natural-number power `x^n` over any `CommRingOps R`. -/
def ringPow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => ringPow x n * x

@[simp] theorem ringPow_zero (x : R) : ringPow x 0 = 1 := rfl
theorem ringPow_succ (x : R) (n : Nat) : ringPow x (n + 1) = ringPow x n * x := rfl
@[simp] theorem ringPow_one (x : R) : ringPow x 1 = x := one_mul x

theorem ringPow_one_base (n : Nat) : ringPow (1 : R) n = 1 := by
  induction n with | zero => rfl | succ n ih => rw [ringPow_succ, ih, one_mul]

theorem ringPow_add (x : R) (m n : Nat) : ringPow x (m + n) = ringPow x m * ringPow x n := by
  induction n with
  | zero => rw [Nat.add_zero, ringPow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, ringPow_succ, ringPow_succ, ih, mul_assoc]

theorem ringPow_mul (x : R) (m n : Nat) : ringPow x (m * n) = ringPow (ringPow x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, ringPow_zero, ringPow_zero]
  | succ n ih => rw [Nat.mul_succ, ringPow_add, ih, ringPow_succ]

theorem ringPow_mul_distrib (x y : R) (n : Nat) :
    ringPow (x * y) n = ringPow x n * ringPow y n := by
  induction n with
  | zero => rw [ringPow_zero, ringPow_zero, ringPow_zero, one_mul]
  | succ n ih => rw [ringPow_succ, ringPow_succ, ringPow_succ, ih]; poly_ring_r

theorem natCast_pow_eq_ringPow (a n : Nat) : (natCast (a ^ n) : R) = ringPow (natCast a) n := by
  induction n with
  | zero => exact natCast_one
  | succ n ih => rw [Nat.pow_succ, natCast_mul, ih, ringPow_succ]

theorem natCast_two_eq_one_add_one : (natCast 2 : R) = 1 + 1 := by
  show ((0 : R) + 1) + 1 = 1 + 1; rw [zero_add]

theorem natCast_two_mul_inv2 {inv2 : R} (h2 : inv2 + inv2 = 1) : natCast 2 * inv2 = 1 := by
  rw [natCast_two_eq_one_add_one, right_distrib, one_mul, h2]

theorem twoPow_mul_inv2Pow {inv2 : R} (h2 : inv2 + inv2 = 1) (m : Nat) :
    (natCast (twoPow m) : R) * ringPow inv2 m = 1 := by
  rw [twoPow_eq, natCast_pow_eq_ringPow, ← ringPow_mul_distrib, natCast_two_mul_inv2 h2, ringPow_one_base]

theorem natCast_four_mul_inv2_sq {inv2 : R} (h2 : inv2 + inv2 = 1) :
    (natCast 4 : R) * (inv2 * inv2) = 1 := by
  have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
  rw [h4]
  calc (natCast 2 * natCast 2) * (inv2 * inv2)
      = (natCast 2 * inv2) * (natCast 2 * inv2) := by poly_ring_r
    _ = 1 * 1 := by rw [natCast_two_mul_inv2 h2]
    _ = 1 := one_mul 1

theorem matCast_matId {m n : Nat} (h : m = n) :
    matCast h (matId m (R := R)) = matId n := by subst h; rfl
theorem matCast_matAdd {m n : Nat} (h : m = n) (A B : Mat m m R) :
    matCast h (matAdd A B) = matAdd (matCast h A) (matCast h B) := by subst h; rfl
theorem matCast_matSub {m n : Nat} (h : m = n) (A B : Mat m m R) :
    matCast h (matSub A B) = matSub (matCast h A) (matCast h B) := by subst h; rfl
theorem matCast_matScale {m n : Nat} (h : m = n) (c : R) (A : Mat m m R) :
    matCast h (matScale c A) = matScale c (matCast h A) := by subst h; rfl
theorem matCast_matMul {m n : Nat} (h : m = n) (A B : Mat m m R) :
    matCast h (matMul A B) = matMul (matCast h A) (matCast h B) := by subst h; rfl
theorem matTrace_matCast {m n : Nat} (h : m = n) (A : Mat m m R) :
    matTrace (matCast h A) = matTrace A := by subst h; rfl
theorem frobNormSq_matCast {m n : Nat} (h : m = n) (A : Mat m m R) :
    frobNormSq (matCast h A) = frobNormSq A := by subst h; rfl
theorem matCast_matFinSum {m n k : Nat} (h : m = n) (F : Fin k → Mat m m R) :
    matCast h (matFinSum F) = matFinSum (fun l => matCast h (F l)) := by subst h; rfl

theorem matScale_one_bp {m n : Nat} (A : Mat m n R) : matScale (1 : R) A = A :=
  funext (fun i => funext (fun j => one_mul (A i j)))
theorem matScale_mul_bp {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale a (matScale b A) = matScale (a * b) A :=
  funext (fun i => funext (fun j => (mul_assoc a b (A i j)).symm))
theorem matTrace_add_bp {n : Nat} (A B : Mat n n R) :
    matTrace (matAdd A B) = matTrace A + matTrace B := finSum_add (fun i => A i i) (fun i => B i i)
theorem matTrace_sub_bp {n : Nat} (A B : Mat n n R) :
    matTrace (matSub A B) = matTrace A - matTrace B := finSum_sub (fun i => A i i) (fun i => B i i)
theorem matTrace_scale_bp {n : Nat} (c : R) (A : Mat n n R) :
    matTrace (matScale c A) = c * matTrace A := finSum_mul_left c (fun i => A i i)
theorem matTrace_matId_bp (n : Nat) : matTrace (matId n (R := R)) = natCast n := by
  unfold matTrace matId; simp only [↓reduceIte]; exact finSum_one n
theorem matTrace_transpose_bp {n : Nat} (A : Mat n n R) : matTrace (transpose A) = matTrace A := rfl
theorem matTrace_matFinSum_bp {n k : Nat} (F : Fin k → Mat n n R) :
    matTrace (matFinSum F) = finSum (fun l => matTrace (F l)) := finSum_comm _

theorem matMul_matFinSum_right {m k n l : Nat} (A : Mat m k R) (F : Fin l → Mat k n R) :
    matMul A (matFinSum F) = matFinSum (fun t => matMul A (F t)) := by
  funext i j; unfold matMul matFinSum
  calc finSum (fun r => A i r * finSum (fun t => F t r j))
      = finSum (fun r => finSum (fun t => A i r * F t r j)) :=
        finSum_congr (fun r => (finSum_mul_left _ _).symm)
    _ = finSum (fun t => finSum (fun r => A i r * F t r j)) := finSum_comm _

theorem matKron_matFinSum_right {mS nS mC nC l : Nat} (A : Mat mS nS R) (F : Fin l → Mat mC nC R) :
    matKron A (matFinSum F) = matFinSum (fun t => matKron A (F t)) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [matKron_encodePair, matFinSum]; rw [← finSum_mul_left]

theorem matKron_scale_right {mS nS mC nC : Nat} (c : R) (A : Mat mS nS R) (B : Mat mC nC R) :
    matKron A (matScale c B) = matScale c (matKron A B) := by
  apply mat_prod_ext; intro i t1 j t2; simp only [matKron_encodePair, matScale]; poly_ring_r

theorem matKron_scale_left {mS nS mC nC : Nat} (c : R) (A : Mat mS nS R) (B : Mat mC nC R) :
    matKron (matScale c A) B = matScale c (matKron A B) := by
  apply mat_prod_ext; intro i t1 j t2; simp only [matKron_encodePair, matScale]; poly_ring_r

theorem matId_eq_sum_projKet (n : Nat) :
    matId n (R := R) = matFinSum (fun k : Fin n => projKet (stdKet k)) := by
  funext i j; unfold matId matFinSum projKet outerKet stdKet
  by_cases hij : i = j
  · subst hij
    rw [finSum_eq_single i (fun k hne => by simp [Ne.symm hne, zero_mul])]; simp [one_mul]
  · simp only [hij, ↓reduceIte]
    exact (finSum_eq_zero (fun k => by
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij, mul_zero]
      · simp [hik, zero_mul])).symm

theorem matTrace_transpose_mul_eq_entrySum {m n : Nat} (A B : Mat m n R) :
    matTrace (matMul (transpose A) B) = finSum (fun i => finSum (fun j => A i j * B i j)) := by
  unfold matTrace matMul transpose; exact finSum_comm _

theorem frobNormSq_eq_trace_transpose_mul {m n : Nat} (A : Mat m n R) :
    frobNormSq A = matTrace (matMul (transpose A) A) :=
  (matTrace_transpose_mul_eq_entrySum A A).symm

theorem frobNormSq_matScale {m n : Nat} (c : R) (A : Mat m n R) :
    frobNormSq (matScale c A) = (c * c) * frobNormSq A := by
  unfold frobNormSq matScale; rw [← finSum_mul_left]
  refine finSum_congr (fun i => ?_); rw [← finSum_mul_left]
  exact finSum_congr (fun j => by poly_ring_r)

theorem frobNormSq_matId (n : Nat) : frobNormSq (matId n (R := R)) = natCast n := by
  rw [frobNormSq_eq_trace_transpose_mul, transpose_matId, matMul_id_left, matTrace_matId_bp]

theorem frobNormSq_matKron {mS nS mC nC : Nat} (A : Mat mS nS R) (B : Mat mC nC R) :
    frobNormSq (matKron A B) = frobNormSq A * frobNormSq B := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul,
      frobNormSq_eq_trace_transpose_mul, transpose_matKron, matKron_mul, matTrace_matKron]

/-- Orthogonal invariance of the Frobenius norm squared: `‖U A U^T‖_F^2 = ‖A‖_F^2`. -/
theorem frobNormSq_conj_orthogonal {n : Nat} (U A : Mat n n R)
    (hUTU : matMul (transpose U) U = matId n) :
    frobNormSq (matMul (matMul U A) (transpose U)) = frobNormSq A := by
  rw [frobNormSq_eq_trace_transpose_mul, frobNormSq_eq_trace_transpose_mul,
      transpose_matMul, transpose_matMul, transpose_transpose]
  calc matTrace (matMul (matMul U (matMul (transpose A) (transpose U))) (matMul (matMul U A) (transpose U)))
      = matTrace (matMul U (matMul (transpose A) (matMul (matMul (transpose U) U) (matMul A (transpose U))))) := by
        simp only [matMul_assoc]
    _ = matTrace (matMul U (matMul (transpose A) (matMul A (transpose U)))) := by rw [hUTU, matMul_id_left]
    _ = matTrace (matMul (matMul U (matMul (transpose A) A)) (transpose U)) := by simp only [matMul_assoc]
    _ = matTrace (matMul (transpose U) (matMul U (matMul (transpose A) A))) := matTrace_mul_comm _ (transpose U)
    _ = matTrace (matMul (matMul (transpose U) U) (matMul (transpose A) A)) := by rw [matMul_assoc]
    _ = matTrace (matMul (transpose A) A) := by rw [hUTU, matMul_id_left]

/-- Exact Frobenius expansion `‖A - c I‖_F^2 = ‖A‖_F^2 - 2 c Tr(A) + c^2 n` over any `CommRingOps R`. -/
theorem frobNormSq_sub_scalar_id {n : Nat} (A : Mat n n R) (c : R) :
    frobNormSq (matSub A (matScale c (matId n))) =
      frobNormSq A - natCast 2 * c * matTrace A + (c * c) * natCast n := by
  rw [frobNormSq_eq_trace_transpose_mul]
  have hT : transpose (matSub A (matScale c (matId n))) =
      matSub (transpose A) (matScale c (matId n)) := by
    funext i j; simp only [transpose, matSub, matScale]
    have hId : (matId n (R := R)) j i = matId n i j :=
      congrFun (congrFun (transpose_matId (n := n) (R := R)) i) j
    rw [hId]
  rw [hT, matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matTrace_sub_bp, matTrace_sub_bp, matTrace_sub_bp,
      matMul_scale_right, matMul_scale_left, matMul_scale_left, matMul_scale_right,
      matMul_id_right, matMul_id_left, matMul_id_left,
      matTrace_scale_bp, matTrace_scale_bp, matTrace_scale_bp, matTrace_scale_bp,
      matTrace_transpose_bp, matTrace_matId_bp, ← frobNormSq_eq_trace_transpose_mul,
      natCast_two_eq_one_add_one]
  poly_ring_r

/-- Lagrange's exact polynomial identity (cleared of factor `1/2`) over any `CommRingOps R`. -/
theorem lagrange_identity {n : Nat} (a b : Fin n → R) :
    finSum (fun i : Fin n => finSum (fun j : Fin n =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      natCast 2 * (finSum (fun i => a i * a i) * finSum (fun j => b j * b j) -
        finSum (fun i => a i * b i) * finSum (fun j => a j * b j)) := by
  have hExpand : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        natCast 2 * ((a i * b i) * (a j * b j)) := by
    intro i j; rw [natCast_two_eq_one_add_one]; poly_ring_r
  rw [finSum_congr (fun i => finSum_congr (fun j => hExpand i j)),
      finSum_congr (fun i => finSum_sub _ _), finSum_sub,
      finSum_congr (fun i => finSum_add _ _), finSum_add]
  have h1 : finSum (fun i => finSum (fun j => (a i * a i) * (b j * b j))) =
      finSum (fun i => a i * a i) * finSum (fun j => b j * b j) := by
    rw [finSum_congr (fun i => finSum_mul_left (a i * a i) (fun j => b j * b j)), finSum_mul_right]
  have h2 : finSum (fun i => finSum (fun j => (a j * a j) * (b i * b i))) =
      finSum (fun j => a j * a j) * finSum (fun i => b i * b i) := by
    rw [finSum_comm, finSum_congr (fun j => finSum_mul_left (a j * a j) (fun i => b i * b i)), finSum_mul_right]
  have h3 : finSum (fun i => finSum (fun j => natCast 2 * ((a i * b i) * (a j * b j)))) =
      natCast 2 * (finSum (fun i => a i * b i) * finSum (fun j => a j * b j)) := by
    rw [finSum_congr (fun i => finSum_mul_left (natCast 2) _), finSum_mul_left,
        finSum_congr (fun i => finSum_mul_left (a i * b i) (fun j => a j * b j)), finSum_mul_right]
  rw [h1, h2, h3, natCast_two_eq_one_add_one]; poly_ring_r

end RingPowAndHelpers

section OrderedRingAndCauchySchwarz

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem le_iff_sub_nonneg_bp {a b : R} : le a b ↔ le 0 (b - a) := by
  constructor
  · rintro (hlt | rfl)
    · exact Or.inl ((sub_pos_iff b a).mpr hlt)
    · exact Or.inr (sub_self a).symm
  · rintro (hpos | h0)
    · exact Or.inl ((sub_pos_iff b a).mp hpos)
    · exact Or.inr ((sub_eq_zero_iff b a).mp h0.symm).symm

theorem add_le_add_bp {a b c d : R} (h1 : le a b) (h2 : le c d) : le (a + c) (b + d) := by
  rw [le_iff_sub_nonneg_bp] at h1 h2 ⊢
  rw [show (b + d) - (a + c) = (b - a) + (d - c) by poly_ring_r]; exact add_nonneg h1 h2

theorem mul_le_mul_of_nonneg_left_bp {a b c : R} (hc : le 0 c) (hab : le a b) :
    le (c * a) (c * b) := by
  rw [le_iff_sub_nonneg_bp] at hab ⊢; rw [← mul_sub]; exact mul_nonneg hc hab

theorem mul_le_mul_of_nonneg_right_bp {a b c : R} (hab : le a b) (hc : le 0 c) :
    le (a * c) (b * c) := by
  rw [le_iff_sub_nonneg_bp] at hab ⊢; rw [← sub_mul]; exact mul_nonneg hab hc

theorem mul_lt_mul_of_pos_left_bp {a b c : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  rw [← sub_pos_iff, ← mul_sub]; exact mul_pos hc ((sub_pos_iff b a).mpr hab)

theorem mul_lt_mul_of_pos_right_bp {a b c : R} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [← sub_pos_iff, ← sub_mul]; exact mul_pos ((sub_pos_iff b a).mpr hab) hc

theorem le_of_mul_le_mul_pos_left_bp {a b c : R} (hc : 0 < c) (h : le (c * a) (c * b)) : le a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact Or.inl hlt
  · exact le_refl a
  · exact absurd (lt_of_le_of_lt h (mul_lt_mul_of_pos_left_bp hc hgt)) (lt_irrefl _)

theorem lt_of_mul_lt_mul_pos_left_bp {a b c : R} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (lt_irrefl _)
  · exact absurd (lt_trans h (mul_lt_mul_of_pos_left_bp hc hgt)) (lt_irrefl _)

theorem finSum_le_bp {n : Nat} {f g : Fin n → R} (h : ∀ i, le (f i) (g i)) :
    le (finSum f) (finSum g) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_le_add_bp (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem natCast_nonneg_bp (n : Nat) : le (0 : R) (natCast n) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih (Or.inl zero_lt_one)

theorem natCast_pos_bp {n : Nat} (hn : 0 < n) : (0 : R) < natCast n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => exact add_pos_of_nonneg_of_pos (natCast_nonneg_bp m) zero_lt_one

theorem natCast_le_natCast_bp {m n : Nat} (h : m ≤ n) : le (natCast m : R) (natCast n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add, le_iff_sub_nonneg_bp, add_comm (natCast m), add_sub_cancel]
  exact natCast_nonneg_bp k

theorem natCast_lt_natCast_bp {m n : Nat} (h : m < n) : (natCast m : R) < natCast n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have h' : n = m + (k + 1) := by omega
  rw [h', natCast_add, ← sub_pos_iff, add_comm (natCast m), add_sub_cancel]
  exact natCast_pos_bp (Nat.succ_pos k)

theorem zero_lt_two_bp : (0 : R) < natCast 2 := natCast_pos_bp (by decide)

theorem nonneg_of_two_mul_nonneg {x : R} (h : le 0 (natCast 2 * x)) : le 0 x :=
  le_of_mul_le_mul_pos_left_bp zero_lt_two_bp (by rwa [mul_zero])

theorem inv2_pos {inv2 : R} (h2 : inv2 + inv2 = 1) : (0 : R) < inv2 := by
  have h1 : (natCast 2 : R) * 0 < natCast 2 * inv2 := by
    rw [mul_zero, natCast_two_mul_inv2 h2]; exact zero_lt_one
  exact lt_of_mul_lt_mul_pos_left_bp zero_lt_two_bp h1

theorem ringPow_nonneg {x : R} (hx : le 0 x) (n : Nat) : le 0 (ringPow x n) := by
  induction n with | zero => exact Or.inl zero_lt_one | succ n ih => exact mul_nonneg ih hx

theorem ringPow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < ringPow x n := by
  induction n with | zero => exact zero_lt_one | succ n ih => exact mul_pos ih hx

theorem ringPow_le_one {x : R} (hx0 : le 0 x) (hx1 : le x 1) (n : Nat) : le (ringPow x n) 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hstep := mul_le_mul_of_nonneg_right_bp ih hx0
    rw [one_mul] at hstep; exact le_trans hstep hx1

theorem ringPow_antitone {x : R} (hx0 : le 0 x) (hx1 : le x 1) {j k : Nat} (hjk : j ≤ k) :
    le (ringPow x k) (ringPow x j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [ringPow_add]
  have h1 := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg hx0 j) (ringPow_le_one hx0 hx1 d)
  rwa [mul_one] at h1

theorem ringPow_mono_nonneg {x y : R} (hx0 : le 0 x) (hxy : le x y) (n : Nat) :
    le (ringPow x n) (ringPow y n) := by
  have hy0 : le 0 y := le_trans hx0 hxy
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    exact le_trans (mul_le_mul_of_nonneg_right_bp ih hx0)
      (mul_le_mul_of_nonneg_left_bp (ringPow_nonneg hy0 n) hxy)

theorem ringPow_lt_pow_of_lt {x y : R} (hx0 : le 0 x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    ringPow x n < ringPow y n := by
  have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right_bp (ringPow_mono_nonneg hx0 (Or.inl hxy) m) hx0)
      (mul_lt_mul_of_pos_left_bp (ringPow_pos hy0 m) hxy)

/-- Constructive Bernoulli decay inequality: for `η ≤ 1`, `(1 - η)^n * (1 + n η) ≤ 1`. -/
theorem bernoulli_decay_bound {η : R} (hη1 : le η 1) (n : Nat) :
    le (ringPow (1 - η) n * (1 + natCast n * η)) 1 := by
  have h1m : le 0 (1 - η) := le_iff_sub_nonneg_bp.mp hη1
  induction n with
  | zero => rw [ringPow_zero, natCast_zero, zero_mul, add_zero, one_mul]; exact le_refl 1
  | succ n ih =>
    have hstep : le ((1 - η) * (1 + natCast (n + 1) * η)) (1 + natCast n * η) := by
      rw [le_iff_sub_nonneg_bp, natCast_succ,
          show (1 + natCast n * η) - (1 - η) * (1 + (natCast n + 1) * η) =
            (natCast n + 1) * (η * η) by poly_ring_r]
      exact mul_nonneg (add_nonneg (natCast_nonneg_bp n) (Or.inl zero_lt_one)) (mul_self_nonneg η)
    have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m n) hstep
    rw [← mul_assoc] at hmul; exact le_trans hmul ih

/-- Constructive Cauchy-Schwarz inequality over any `LinearOrderedCommRing R` (via Lagrange's identity). -/
theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → R) :
    le (finSum (fun i => a i * b i) * finSum (fun i => a i * b i))
       (finSum (fun i => a i * a i) * finSum (fun i => b i * b i)) := by
  rw [le_iff_sub_nonneg_bp]; apply nonneg_of_two_mul_nonneg; rw [← lagrange_identity a b]
  exact finSum_nonneg (fun i => finSum_nonneg (fun j => mul_self_nonneg _))

/-- Matrix Frobenius Cauchy-Schwarz: `(Tr(A^T B))^2 ≤ ‖A‖_F^2 * ‖B‖_F^2`. -/
theorem matTrace_transpose_mul_sq_le_frob {m n : Nat} (A B : Mat m n R) :
    le (matTrace (matMul (transpose A) B) * matTrace (matMul (transpose A) B))
       (frobNormSq A * frobNormSq B) := by
  let a : Fin (m * n) → R := fun idx => A (splitIdx idx).1 (splitIdx idx).2
  let b : Fin (m * n) → R := fun idx => B (splitIdx idx).1 (splitIdx idx).2
  have hAB : matTrace (matMul (transpose A) B) = finSum (fun idx => a idx * b idx) := by
    rw [matTrace_transpose_mul_eq_entrySum, finSum_prod_encodePair]
    exact finSum_congr (fun i => finSum_congr (fun j => by simp [a, b]))
  have hAA : frobNormSq A = finSum (fun idx => a idx * a idx) := by
    unfold frobNormSq; rw [finSum_prod_encodePair]
    exact finSum_congr (fun i => finSum_congr (fun j => by simp [a]))
  have hBB : frobNormSq B = finSum (fun idx => b idx * b idx) := by
    unfold frobNormSq; rw [finSum_prod_encodePair]
    exact finSum_congr (fun i => finSum_congr (fun j => by simp [b]))
  rw [hAB, hAA, hBB]; exact finSum_cauchy_schwarz a b

/-- Symmetric Matrix Frobenius Cauchy-Schwarz: if `A^T = A`, `(Tr(A B))^2 ≤ ‖A‖_F^2 * ‖B‖_F^2`. -/
theorem matTrace_mul_sq_le_frob_of_symm {n : Nat} (A B : Mat n n R) (hA : transpose A = A) :
    le (matTrace (matMul A B) * matTrace (matMul A B)) (frobNormSq A * frobNormSq B) := by
  have h := matTrace_transpose_mul_sq_le_frob A B; rwa [hA] at h

end OrderedRingAndCauchySchwarz

/-! ### Part 1: Local 1-Qubit Depolarizing Pauli Contraction, Exact `D_C`-Cancellation, & Open-Pump Ceiling -/

/-- Extract the `(a, b)` block of size `d × d` from a `(d * 2) × (d * 2)` matrix. -/
def matBlock2 {R : Type} {d : Nat} (A : Mat (d * 2) (d * 2) R) (a b : Fin 2) : Mat d d R :=
  fun i j => A (encodePair (i, a)) (encodePair (j, b))

/-- Assemble four `d × d` blocks into a `(d * 2) × (d * 2)` matrix. -/
def matOfBlocks2 {R : Type} {d : Nat} (B : Fin 2 → Fin 2 → Mat d d R) : Mat (d * 2) (d * 2) R :=
  fun r c => B (splitIdx r).2 (splitIdx c).2 (splitIdx r).1 (splitIdx c).1

@[simp] theorem matBlock2_matOfBlocks2 {R : Type} {d : Nat} (B : Fin 2 → Fin 2 → Mat d d R) (a b : Fin 2) :
    matBlock2 (matOfBlocks2 B) a b = B a b := by funext i j; simp [matBlock2, matOfBlocks2]

section LocalDepolarizingPauli

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Real antisymmetric Pauli `iY = [[0, 1], [-1, 0]]`, satisfying `iY^T * iY = I_2` and
    `iY * A * iY^T = Y * A * Y^†` identically for every `2 × 2` matrix `A`. -/
def pauliYTilde2R : Mat 2 2 R :=
  fun i j => match i.val, j.val with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

/-- Complete real-orthogonal single-qubit Pauli basis `{I, X, iY, Z}` indexed by `Fin 4`. -/
def pauli1 (a : Fin 4) : Mat 2 2 R :=
  match a.val with | 0 => matId 2 | 1 => pauliX2R | 2 => pauliYTilde2R | _ => pauliZ2R

/-- Exact single-qubit depolarizing channel `E_η(σ) = (1 - η) σ + (η / 2) Tr(σ) I_2`. -/
def depol1 (inv2 η : R) (A : Mat 2 2 R) : Mat 2 2 R :=
  matAdd (matScale (1 - η) A) (matScale (η * inv2 * matTrace A) (matId 2))

private theorem finSum2_eq (f : Fin 2 → R) : finSum f = f 0 + f 1 := by
  change (0 + f 0) + f 1 = f 0 + f 1; rw [zero_add]

private theorem finSum4_eq (f : Fin 4 → R) : finSum f = ((f 0 + f 1) + f 2) + f 3 := by
  change (((0 + f 0) + f 1) + f 2) + f 3 = _; rw [zero_add]

/-- Exact Kraus equivalence: `4 E_η(A) = (4 - 3η) A + η (X A X^T + (iY) A (iY)^T + Z A Z^T)`. -/
theorem depol1_eq_kraus_sum (inv2 η : R) (h2 : inv2 + inv2 = 1) (A : Mat 2 2 R) :
    matScale (natCast 4) (depol1 inv2 η A) =
      matAdd (matScale (natCast 4 - natCast 3 * η) A)
        (matScale η (matAdd (matAdd (matMul (matMul pauliX2R A) (transpose pauliX2R))
                                    (matMul (matMul pauliYTilde2R A) (transpose pauliYTilde2R)))
                            (matMul (matMul pauliZ2R A) (transpose pauliZ2R)))) := by
  have h4i : (natCast 4 : R) * inv2 = natCast 2 := by
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    rw [h4, mul_assoc, natCast_two_mul_inv2 h2, mul_one]
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    simp only [depol1, matAdd, matScale, matMul, transpose, matTrace, matId,
      pauliX2R, pauliYTilde2R, pauliZ2R, finSum2_eq]
  · change natCast 4 * ((1 - η) * A 0 0 + η * inv2 * (A 0 0 + A 1 1) * 1) =
      (natCast 4 - natCast 3 * η) * A 0 0 +
      η * (((((0 * A 0 0 + 1 * A 1 0) * 0 + (0 * A 0 1 + 1 * A 1 1) * 1) +
             ((0 * A 0 0 + 1 * A 1 0) * 0 + (0 * A 0 1 + 1 * A 1 1) * 1)) +
            ((1 * A 0 0 + 0 * A 1 0) * 1 + (1 * A 0 1 + 0 * A 1 1) * 0)))
    rw [left_distrib, show natCast 4 * (η * inv2 * (A 0 0 + A 1 1) * 1) =
        (natCast 4 * inv2) * η * (A 0 0 + A 1 1) by poly_ring_r, h4i]
    change (((0 + 1) + 1) + 1 + 1) * ((1 - η) * A 0 0) + ((0 + 1) + 1) * η * (A 0 0 + A 1 1) =
      ((((0 + 1) + 1) + 1 + 1) - (((0 + 1) + 1) + 1) * η) * A 0 0 + _
    poly_ring_r
  · change natCast 4 * ((1 - η) * A 0 1 + η * inv2 * (A 0 0 + A 1 1) * 0) =
      (natCast 4 - natCast 3 * η) * A 0 1 +
      η * (((((0 * A 0 0 + 1 * A 1 0) * 1 + (0 * A 0 1 + 1 * A 1 1) * 0) +
             ((0 * A 0 0 + 1 * A 1 0) * (-1) + (0 * A 0 1 + 1 * A 1 1) * 0)) +
            ((1 * A 0 0 + 0 * A 1 0) * 0 + (1 * A 0 1 + 0 * A 1 1) * (-1))))
    change (((0 + 1) + 1) + 1 + 1) * _ = ((((0 + 1) + 1) + 1 + 1) - (((0 + 1) + 1) + 1) * η) * _ + _
    poly_ring_r
  · change natCast 4 * ((1 - η) * A 1 0 + η * inv2 * (A 0 0 + A 1 1) * 0) =
      (natCast 4 - natCast 3 * η) * A 1 0 +
      η * (((((1 * A 0 0 + 0 * A 1 0) * 0 + (1 * A 0 1 + 0 * A 1 1) * 1) +
             (((-1) * A 0 0 + 0 * A 1 0) * 0 + ((-1) * A 0 1 + 0 * A 1 1) * 1)) +
            ((0 * A 0 0 + (-1) * A 1 0) * 1 + (0 * A 0 1 + (-1) * A 1 1) * 0)))
    change (((0 + 1) + 1) + 1 + 1) * _ = ((((0 + 1) + 1) + 1 + 1) - (((0 + 1) + 1) + 1) * η) * _ + _
    poly_ring_r
  · change natCast 4 * ((1 - η) * A 1 1 + η * inv2 * (A 0 0 + A 1 1) * 1) =
      (natCast 4 - natCast 3 * η) * A 1 1 +
      η * (((((1 * A 0 0 + 0 * A 1 0) * 1 + (1 * A 0 1 + 0 * A 1 1) * 0) +
             (((-1) * A 0 0 + 0 * A 1 0) * (-1) + ((-1) * A 0 1 + 0 * A 1 1) * 0)) +
            ((0 * A 0 0 + (-1) * A 1 0) * 0 + (0 * A 0 1 + (-1) * A 1 1) * (-1))))
    rw [left_distrib, show natCast 4 * (η * inv2 * (A 0 0 + A 1 1) * 1) =
        (natCast 4 * inv2) * η * (A 0 0 + A 1 1) by poly_ring_r, h4i]
    change (((0 + 1) + 1) + 1 + 1) * ((1 - η) * A 1 1) + ((0 + 1) + 1) * η * (A 0 0 + A 1 1) =
      ((((0 + 1) + 1) + 1 + 1) - (((0 + 1) + 1) + 1) * η) * A 1 1 + _
    poly_ring_r

theorem pauli1_orthogonality (a b : Fin 4) :
    matTrace (matMul (transpose (pauli1 (R := R) a)) (pauli1 b)) =
      if a = b then natCast 2 else 0 := by
  rw [matTrace_transpose_mul_eq_entrySum]
  simp only [finSum2_eq]
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.mk.injEq, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
      show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide,
      show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (2 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ↓reduceIte, pauli1, matId, pauliX2R, pauliYTilde2R, pauliZ2R] <;>
    (try rw [natCast_two_eq_one_add_one]; try change ((1 * 1 + 0 * 0) + (0 * 0 + 1 * 1) = _);
     try change ((1 * 0 + 0 * 1) + (0 * 1 + 1 * 0) = _);
     try change ((1 * 0 + 0 * 1) + (0 * (-1) + 1 * 0) = _);
     try change ((1 * 1 + 0 * 0) + (0 * 0 + 1 * (-1)) = _);
     try change ((0 * 1 + 1 * 0) + (1 * 0 + 0 * 1) = _);
     try change ((0 * 0 + 1 * 1) + (1 * 1 + 0 * 0) = _);
     try change ((0 * 0 + 1 * 1) + (1 * (-1) + 0 * 0) = _);
     try change ((0 * 1 + 1 * 0) + (1 * 0 + 0 * (-1)) = _);
     try change ((0 * 1 + 1 * 0) + ((-1) * 0 + 0 * 1) = _);
     try change ((0 * 0 + 1 * 1) + ((-1) * 1 + 0 * 0) = _);
     try change ((0 * 0 + 1 * 1) + ((-1) * (-1) + 0 * 0) = _);
     try change ((0 * 1 + 1 * 0) + ((-1) * 0 + 0 * (-1)) = _);
     try change ((1 * 1 + 0 * 0) + (0 * 0 + (-1) * 1) = _);
     try change ((1 * 0 + 0 * 1) + (0 * 1 + (-1) * 0) = _);
     try change ((1 * 0 + 0 * 1) + (0 * (-1) + (-1) * 0) = _);
     try change ((1 * 1 + 0 * 0) + (0 * 0 + (-1) * (-1)) = _);
     poly_ring_r)

theorem depol1_pauli1 (inv2 η : R) (h2 : inv2 + inv2 = 1) (a : Fin 4) :
    depol1 inv2 η (pauli1 a) = matScale (if a = 0 then 1 else 1 - η) (pauli1 a) := by
  have h2i : natCast 2 * inv2 = 1 := natCast_two_mul_inv2 h2
  rcases a with ⟨av, ha⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [show (⟨0, ha⟩ : Fin 4) = 0 from rfl, ↓reduceIte]
    funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [depol1, matAdd, matScale, matTrace, finSum2_eq, pauli1, matId]
    · change (1 - η) * 1 + η * inv2 * (1 + 1) * 1 = 1 * 1
      calc (1 - η) * 1 + η * inv2 * (1 + 1) * 1
          = (1 - η) + η * (natCast 2 * inv2) := by rw [natCast_two_eq_one_add_one]; poly_ring_r
        _ = (1 - η) + η * 1 := by rw [h2i]
        _ = 1 * 1 := by poly_ring_r
    · change (1 - η) * 0 + η * inv2 * (1 + 1) * 0 = 1 * 0; poly_ring_r
    · change (1 - η) * 0 + η * inv2 * (1 + 1) * 0 = 1 * 0; poly_ring_r
    · change (1 - η) * 1 + η * inv2 * (1 + 1) * 1 = 1 * 1
      calc (1 - η) * 1 + η * inv2 * (1 + 1) * 1
          = (1 - η) + η * (natCast 2 * inv2) := by rw [natCast_two_eq_one_add_one]; poly_ring_r
        _ = (1 - η) + η * 1 := by rw [h2i]
        _ = 1 * 1 := by poly_ring_r
  · have hne : (⟨1, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, finSum2_eq, pauli1, pauliX2R, matId];
       change (1 - η) * _ + η * inv2 * (0 + 0) * _ = (1 - η) * _; poly_ring_r)
  · have hne : (⟨2, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (2 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, finSum2_eq, pauli1, pauliYTilde2R, matId];
       change (1 - η) * _ + η * inv2 * (0 + 0) * _ = (1 - η) * _; poly_ring_r)
  · have hne : (⟨3, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (3 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, finSum2_eq, pauli1, pauliZ2R, matId];
       change (1 - η) * _ + η * inv2 * (1 + (-1)) * _ = (1 - η) * _; poly_ring_r)

/-- `m`-qubit Pauli string matrix `P_p ∈ {I, X, iY, Z}^{⊗ m}` indexed by `p : Fin (fourPow m)`. -/
def pauliStrMat : (m : Nat) → Fin (fourPow m) → Mat (twoPow m) (twoPow m) R
  | 0, _ => matId 1
  | m + 1, p => matKron (pauliStrMat m (splitIdx p).1) (pauli1 (splitIdx p).2)

/-- Hamming weight `w(P)` of an `m`-qubit Pauli string `P` (number of non-identity tensor factors). -/
def pauliStrWeight : (m : Nat) → Fin (fourPow m) → Nat
  | 0, _ => 0
  | m + 1, p => pauliStrWeight m (splitIdx p).1 + (if (splitIdx p).2 = 0 then 0 else 1)

theorem splitIdx_zero_fourPow (m : Nat) :
    splitIdx (0 : Fin (fourPow (m + 1))) = ((0 : Fin (fourPow m)), (0 : Fin 4)) := by
  have hEnc : encodePair ((0 : Fin (fourPow m)), (0 : Fin 4)) = (0 : Fin (fourPow (m + 1))) := by
    apply Fin.ext; change 0 * 4 + 0 = 0; omega
  rw [← hEnc, splitIdx_encodePair]

theorem pauliStrMat_zero (m : Nat) : pauliStrMat (R := R) m 0 = matId (twoPow m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold pauliStrMat; rw [splitIdx_zero_fourPow, ih]; exact matKron_id (twoPow m) 2

theorem pauliStrWeight_zero (m : Nat) : pauliStrWeight m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold pauliStrWeight; rw [splitIdx_zero_fourPow, ih]; simp

theorem pauliStrWeight_pos_of_ne_zero :
    ∀ (m : Nat) (p : Fin (fourPow m)), p ≠ 0 → 1 ≤ pauliStrWeight m p
  | 0, p, hp => by
    exfalso; apply hp; apply Fin.ext
    have hlt : p.val < 1 := p.isLt; have h0 : (0 : Fin (fourPow 0)).val = 0 := rfl; omega
  | m + 1, p, hp => by
    unfold pauliStrWeight
    by_cases ha : (splitIdx p).2 = 0
    · have hp1 : (splitIdx p).1 ≠ 0 := by
        intro h1; apply hp
        rw [← encodePair_splitIdx p, ← encodePair_splitIdx (0 : Fin (fourPow (m + 1))),
            splitIdx_zero_fourPow]
        exact congrArg encodePair (Prod.ext h1 ha)
      have ih := pauliStrWeight_pos_of_ne_zero m (splitIdx p).1 hp1
      omega
    · simp only [ha, ↓reduceIte]; omega

/-- Exact `m`-qubit Pauli Frobenius orthogonality: `Tr(P^T Q) = 2^m δ_{P, Q}`. -/
theorem pauliStrMat_orthogonality (m : Nat) (p q : Fin (fourPow m)) :
    matTrace (matMul (transpose (pauliStrMat (R := R) m p)) (pauliStrMat m q)) =
      if p = q then natCast (twoPow m) else 0 := by
  induction m with
  | zero =>
    have hpq : p = q := by
      apply Fin.ext; have hp1 : p.val < 1 := p.isLt; have hq1 : q.val < 1 := q.isLt; omega
    subst hpq
    simp only [pauliStrMat, ↓reduceIte]
    rw [transpose_matId, matMul_id_left, matTrace_matId_bp]
  | succ m ih =>
    unfold pauliStrMat
    rw [transpose_matKron, matKron_mul, matTrace_matKron, ih, pauli1_orthogonality]
    by_cases hp1 : (splitIdx p).1 = (splitIdx q).1
    · by_cases hp2 : (splitIdx p).2 = (splitIdx q).2
      · have hpq : p = q := by
          rw [← encodePair_splitIdx p, ← encodePair_splitIdx q]
          exact congrArg encodePair (Prod.ext hp1 hp2)
        simp only [hpq, ↓reduceIte, twoPow, natCast_mul]
      · have hpq : p ≠ q := fun h => hp2 (congrArg (fun x => (splitIdx x).2) h)
        simp [hp1, hp2, hpq, mul_zero]
    · have hpq : p ≠ q := fun h => hp1 (congrArg (fun x => (splitIdx x).1) h)
      simp [hp1, hpq, zero_mul]

theorem matBlock2_matKron {d : Nat} (X : Mat d d R) (Y : Mat 2 2 R) (a b : Fin 2) :
    matBlock2 (matKron X Y) a b = matScale (Y a b) X := by
  funext i j; simp [matBlock2, matKron_encodePair, matScale, mul_comm]

/-- Exact `m`-qubit tensor-product local 1-qubit depolarizing channel `E_η^{⊗ m}`. -/
def localDepol (inv2 η : R) : (m : Nat) → Mat (twoPow m) (twoPow m) R → Mat (twoPow m) (twoPow m) R
  | 0, A => A
  | m + 1, A =>
    let B : Fin 2 → Fin 2 → Mat (twoPow m) (twoPow m) R :=
      fun a b => localDepol inv2 η m (matBlock2 A a b)
    let avg := matScale (η * inv2) (matAdd (B 0 0) (B 1 1))
    matOfBlocks2 (fun a b =>
      if a = b then matAdd (matScale (1 - η) (B a a)) avg
      else matScale (1 - η) (B a b))

theorem localDepol_add (inv2 η : R) :
    ∀ (m : Nat) (A B : Mat (twoPow m) (twoPow m) R),
      localDepol inv2 η m (matAdd A B) = matAdd (localDepol inv2 η m A) (localDepol inv2 η m B)
  | 0, _, _ => rfl
  | m + 1, A, B => by
    apply mat_prod_ext; intro i a j b
    simp only [localDepol, matOfBlocks2, splitIdx_encodePair, matAdd]
    have hBlk : ∀ u v : Fin 2, localDepol inv2 η m (matBlock2 (matAdd A B) u v) =
        matAdd (localDepol inv2 η m (matBlock2 A u v)) (localDepol inv2 η m (matBlock2 B u v)) :=
      fun u v => localDepol_add inv2 η m (matBlock2 A u v) (matBlock2 B u v)
    simp only [hBlk]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, matAdd, matScale]; poly_ring_r
    · simp only [hab, ↓reduceIte, matAdd, matScale]; poly_ring_r

theorem localDepol_scale (inv2 η : R) :
    ∀ (m : Nat) (c : R) (A : Mat (twoPow m) (twoPow m) R),
      localDepol inv2 η m (matScale c A) = matScale c (localDepol inv2 η m A)
  | 0, _, _ => rfl
  | m + 1, c, A => by
    apply mat_prod_ext; intro i a j b
    simp only [localDepol, matOfBlocks2, splitIdx_encodePair, matScale]
    have hBlk : ∀ u v : Fin 2, localDepol inv2 η m (matBlock2 (matScale c A) u v) =
        matScale c (localDepol inv2 η m (matBlock2 A u v)) :=
      fun u v => localDepol_scale inv2 η m c (matBlock2 A u v)
    simp only [hBlk]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, matAdd, matScale]; poly_ring_r
    · simp only [hab, ↓reduceIte, matScale]; poly_ring_r

theorem localDepol_sub (inv2 η : R) (m : Nat) (A B : Mat (twoPow m) (twoPow m) R) :
    localDepol inv2 η m (matSub A B) = matSub (localDepol inv2 η m A) (localDepol inv2 η m B) := by
  have hsub : ∀ {n : Nat} (X Y : Mat n n R), matSub X Y = matAdd X (matScale (-1) Y) := by
    intro n X Y; funext i j; simp only [matSub, matAdd, matScale]; poly_ring_r
  rw [hsub A B, localDepol_add, localDepol_scale, ← hsub]

theorem localDepol_matKron (inv2 η : R) (m : Nat)
    (X : Mat (twoPow m) (twoPow m) R) (Y : Mat 2 2 R) :
    localDepol inv2 η (m + 1) (matKron X Y) = matKron (localDepol inv2 η m X) (depol1 inv2 η Y) := by
  apply mat_prod_ext; intro i a j b
  simp only [localDepol, matOfBlocks2, splitIdx_encodePair, matBlock2_matKron,
    localDepol_scale, matKron_encodePair, depol1, matAdd, matScale, matId, matTrace, finSum2_eq]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, matAdd, matScale]; poly_ring_r
  · simp only [hab, ↓reduceIte, matScale]; poly_ring_r

/-- **Exact Pauli-String Eigenoperator Theorem (`localDepol_pauliStrMat`)**:
    Under `m`-qubit local 1-qubit depolarizing noise `E_η^{⊗ m}`, every Pauli string `P`
    is an exact eigenoperator with eigenvalue `(1 - η)^{w(P)}`. -/
theorem localDepol_pauliStrMat (inv2 η : R) (h2 : inv2 + inv2 = 1) :
    ∀ (m : Nat) (p : Fin (fourPow m)),
      localDepol inv2 η m (pauliStrMat m p) =
        matScale (ringPow (1 - η) (pauliStrWeight m p)) (pauliStrMat m p)
  | 0, p => by simp only [localDepol, pauliStrWeight, ringPow_zero, matScale_one_bp]
  | m + 1, p => by
    unfold pauliStrMat pauliStrWeight
    rw [localDepol_matKron, localDepol_pauliStrMat inv2 η h2 m (splitIdx p).1,
        depol1_pauli1 inv2 η h2 (splitIdx p).2, matKron_scale_left, matKron_scale_right,
        matScale_mul_bp]
    by_cases ha : (splitIdx p).2 = 0
    · simp only [ha, ↓reduceIte, Nat.add_zero, mul_one]
    · simp only [ha, ↓reduceIte, ringPow_succ]

theorem localDepol_matId (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat) :
    localDepol inv2 η m (matId (twoPow m)) = matId (twoPow m) := by
  rw [← pauliStrMat_zero m, localDepol_pauliStrMat inv2 η h2 m 0, pauliStrWeight_zero,
      ringPow_zero, matScale_one_bp]

theorem matTrace_localDepol (inv2 η : R) (h2 : inv2 + inv2 = 1) :
    ∀ (m : Nat) (A : Mat (twoPow m) (twoPow m) R),
      matTrace (localDepol inv2 η m A) = matTrace A
  | 0, _ => rfl
  | m + 1, A => by
    have hTrBlock : ∀ (M : Mat (twoPow m * 2) (twoPow m * 2) R),
        matTrace M = matTrace (matBlock2 M 0 0) + matTrace (matBlock2 M 1 1) := by
      intro M; unfold matTrace matBlock2; rw [finSum_prod_encodePair, finSum_comm, finSum2_eq]
    rw [hTrBlock, hTrBlock A]
    simp only [localDepol, matBlock2_matOfBlocks2, ↓reduceIte,
      matTrace_add_bp, matTrace_scale_bp, matTrace_localDepol inv2 η h2 m]
    have h2i : natCast 2 * inv2 = 1 := natCast_two_mul_inv2 h2
    calc ((1 - η) * matTrace (matBlock2 A 0 0) + η * inv2 * (matTrace (matBlock2 A 0 0) + matTrace (matBlock2 A 1 1))) +
         ((1 - η) * matTrace (matBlock2 A 1 1) + η * inv2 * (matTrace (matBlock2 A 0 0) + matTrace (matBlock2 A 1 1)))
        = (1 - η) * (matTrace (matBlock2 A 0 0) + matTrace (matBlock2 A 1 1)) +
          η * (natCast 2 * inv2) * (matTrace (matBlock2 A 0 0) + matTrace (matBlock2 A 1 1)) := by
            rw [natCast_two_eq_one_add_one]; poly_ring_r
      _ = matTrace (matBlock2 A 0 0) + matTrace (matBlock2 A 1 1) := by rw [h2i]; poly_ring_r

/-- Frobenius self-adjointness of `localDepol`: `Tr(E(A)^T B) = Tr(A^T E(B))`. -/
theorem localDepol_selfAdjoint (inv2 η : R) :
    ∀ (m : Nat) (A B : Mat (twoPow m) (twoPow m) R),
      matTrace (matMul (transpose (localDepol inv2 η m A)) B) =
        matTrace (matMul (transpose A) (localDepol inv2 η m B))
  | 0, _, _ => rfl
  | m + 1, A, B => by
    have hInnerSplit : ∀ (X Y : Mat (twoPow m * 2) (twoPow m * 2) R),
        matTrace (matMul (transpose X) Y) =
          (matTrace (matMul (transpose (matBlock2 X 0 0)) (matBlock2 Y 0 0)) +
           matTrace (matMul (transpose (matBlock2 X 0 1)) (matBlock2 Y 0 1))) +
          (matTrace (matMul (transpose (matBlock2 X 1 0)) (matBlock2 Y 1 0)) +
           matTrace (matMul (transpose (matBlock2 X 1 1)) (matBlock2 Y 1 1))) := by
      intro X Y
      rw [matTrace_transpose_mul_eq_entrySum, finSum_prod_encodePair,
          finSum_congr (fun i => finSum_congr (fun a => finSum_prod_encodePair _)),
          finSum_comm (f := fun i a => _)]
      have hSwap : ∀ a : Fin 2,
          finSum (fun i : Fin (twoPow m) => finSum (fun j : Fin (twoPow m) =>
            finSum (fun b : Fin 2 => X (encodePair (i, a)) (encodePair (j, b)) * Y (encodePair (i, a)) (encodePair (j, b))))) =
          finSum (fun b : Fin 2 => matTrace (matMul (transpose (matBlock2 X a b)) (matBlock2 Y a b))) := by
        intro a; rw [finSum_congr (fun i => finSum_comm _), finSum_comm]
        refine finSum_congr (fun b => ?_); rw [matTrace_transpose_mul_eq_entrySum]; rfl
      rw [finSum_congr hSwap, finSum2_eq, finSum2_eq, finSum2_eq]
    rw [hInnerSplit, hInnerSplit]
    simp only [localDepol, matBlock2_matOfBlocks2, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hTadd : ∀ (X Y Z : Mat (twoPow m) (twoPow m) R),
        matTrace (matMul (transpose (matAdd X Y)) Z) =
          matTrace (matMul (transpose X) Z) + matTrace (matMul (transpose Y) Z) := by
      intro X Y Z; rw [matTrace_transpose_mul_eq_entrySum, matTrace_transpose_mul_eq_entrySum,
        matTrace_transpose_mul_eq_entrySum, ← finSum_add]
      refine finSum_congr (fun i => ?_); rw [← finSum_add]; exact finSum_congr (fun j => right_distrib _ _ _)
    have hTscale : ∀ (c : R) (X Z : Mat (twoPow m) (twoPow m) R),
        matTrace (matMul (transpose (matScale c X)) Z) = c * matTrace (matMul (transpose X) Z) := by
      intro c X Z; rw [matTrace_transpose_mul_eq_entrySum, matTrace_transpose_mul_eq_entrySum, ← finSum_mul_left]
      refine finSum_congr (fun i => ?_); rw [← finSum_mul_left]; exact finSum_congr (fun j => mul_assoc _ _ _)
    have hRadd : ∀ (X Y Z : Mat (twoPow m) (twoPow m) R),
        matTrace (matMul (transpose X) (matAdd Y Z)) =
          matTrace (matMul (transpose X) Y) + matTrace (matMul (transpose X) Z) := by
      intro X Y Z; rw [matMul_add_right, matTrace_add_bp]
    have hRscale : ∀ (c : R) (X Z : Mat (twoPow m) (twoPow m) R),
        matTrace (matMul (transpose X) (matScale c Z)) = c * matTrace (matMul (transpose X) Z) := by
      intro c X Z; rw [matMul_scale_right, matTrace_scale_bp]
    simp only [hTadd, hTscale, hRadd, hRscale, localDepol_selfAdjoint inv2 η m]
    poly_ring_r

/-- Normalized Pauli expansion coefficient `α_P(A) = 2^{-m} Tr(P^T A)`. -/
def pauliCoeff (inv2 : R) (m : Nat) (A : Mat (twoPow m) (twoPow m) R) (p : Fin (fourPow m)) : R :=
  ringPow inv2 m * matTrace (matMul (transpose (pauliStrMat m p)) A)

theorem pauliCoeff_zero (inv2 : R) (m : Nat) (A : Mat (twoPow m) (twoPow m) R) :
    pauliCoeff inv2 m A 0 = ringPow inv2 m * matTrace A := by
  unfold pauliCoeff; rw [pauliStrMat_zero, transpose_matId, matMul_id_left]

/-- Under `E_η^{⊗ m}`, every Pauli coefficient scales by `(1 - η)^{w(P)}`. -/
theorem pauliCoeff_localDepol (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (A : Mat (twoPow m) (twoPow m) R) (p : Fin (fourPow m)) :
    pauliCoeff inv2 m (localDepol inv2 η m A) p =
      ringPow (1 - η) (pauliStrWeight m p) * pauliCoeff inv2 m A p := by
  unfold pauliCoeff
  rw [← localDepol_selfAdjoint, localDepol_pauliStrMat inv2 η h2 m p]
  have hTscale : transpose (matScale (ringPow (1 - η) (pauliStrWeight m p)) (pauliStrMat (R := R) m p)) =
      matScale (ringPow (1 - η) (pauliStrWeight m p)) (transpose (pauliStrMat m p)) := rfl
  rw [hTscale, matMul_scale_left, matTrace_scale_bp]; poly_ring_r

/-- Exact `m`-qubit Pauli Parseval Identity: `‖A‖_F^2 = 2^m ∑_{P ∈ {I,X,iY,Z}^m} α_P(A)^2`. -/
theorem pauli_parseval_frobNormSq (inv2 : R) (h2 : inv2 + inv2 = 1) :
    ∀ (m : Nat) (A : Mat (twoPow m) (twoPow m) R),
      frobNormSq A = natCast (twoPow m) *
        finSum (fun p : Fin (fourPow m) => pauliCoeff inv2 m A p * pauliCoeff inv2 m A p)
  | 0, A => by
    have hcoeff : pauliCoeff inv2 0 A 0 = A 0 0 := by
      unfold pauliCoeff; rw [ringPow_zero, one_mul, pauliStrMat_zero, transpose_matId, matMul_id_left]
      change 0 + A 0 0 = A 0 0; rw [zero_add]
    have hsum : finSum (fun p : Fin (fourPow 0) => pauliCoeff inv2 0 A p * pauliCoeff inv2 0 A p) =
        A 0 0 * A 0 0 := by
      change 0 + pauliCoeff inv2 0 A 0 * pauliCoeff inv2 0 A 0 = A 0 0 * A 0 0
      rw [zero_add, hcoeff]
    have hfrob : frobNormSq A = A 0 0 * A 0 0 := by
      change 0 + (0 + A 0 0 * A 0 0) = A 0 0 * A 0 0; simp only [zero_add]
    rw [hsum, hfrob, show (natCast (twoPow 0) : R) = 1 from natCast_one, one_mul]
  | m + 1, A => by
    let A00 := matBlock2 A 0 0; let A01 := matBlock2 A 0 1
    let A10 := matBlock2 A 1 0; let A11 := matBlock2 A 1 1
    let BI := matScale inv2 (matAdd A00 A11); let BX := matScale inv2 (matAdd A01 A10)
    let BY := matScale inv2 (matSub A01 A10); let BZ := matScale inv2 (matSub A00 A11)
    have hInnerBlock : ∀ (P : Mat (twoPow m) (twoPow m) R) (a : Fin 4),
        matTrace (matMul (transpose (matKron P (pauli1 a))) A) =
          match a.val with
          | 0 => matTrace (matMul (transpose P) (matAdd A00 A11))
          | 1 => matTrace (matMul (transpose P) (matAdd A01 A10))
          | 2 => matTrace (matMul (transpose P) (matSub A01 A10))
          | _ => matTrace (matMul (transpose P) (matSub A00 A11)) := by
      intro P a
      rw [matTrace_transpose_mul_eq_entrySum, finSum_prod_encodePair,
          finSum_congr (fun i => finSum_congr (fun u => finSum_prod_encodePair _)),
          finSum_comm (f := fun i u => _)]
      have hSwap : ∀ u : Fin 2,
          finSum (fun i : Fin (twoPow m) => finSum (fun j : Fin (twoPow m) =>
            finSum (fun v : Fin 2 =>
              matKron P (pauli1 a) (encodePair (i, u)) (encodePair (j, v)) *
                A (encodePair (i, u)) (encodePair (j, v))))) =
          finSum (fun v : Fin 2 => pauli1 a u v * matTrace (matMul (transpose P) (matBlock2 A u v))) := by
        intro u; rw [finSum_congr (fun i => finSum_comm _), finSum_comm]
        refine finSum_congr (fun v => ?_)
        rw [matTrace_transpose_mul_eq_entrySum, ← finSum_mul_left]
        refine finSum_congr (fun i => ?_); rw [← finSum_mul_left]
        exact finSum_congr (fun j => by simp only [matKron_encodePair, matBlock2]; poly_ring_r)
      rw [finSum_congr hSwap, finSum2_eq, finSum2_eq, finSum2_eq]
      rcases a with ⟨av, ha⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl
      · simp only [pauli1, matId, matMul_add_right, matTrace_add_bp]
        change (1 * _ + 0 * _) + (0 * _ + 1 * _) = _; poly_ring_r
      · simp only [pauli1, pauliX2R, matMul_add_right, matTrace_add_bp]
        change (0 * _ + 1 * _) + (1 * _ + 0 * _) = _; poly_ring_r
      · simp only [pauli1, pauliYTilde2R, matMul_sub_right, matTrace_sub_bp]
        change (0 * _ + 1 * _) + ((-1) * _ + 0 * _) = _; poly_ring_r
      · simp only [pauli1, pauliZ2R, matMul_sub_right, matTrace_sub_bp]
        change (1 * _ + 0 * _) + (0 * _ + (-1) * _) = _; poly_ring_r
    have hCoeffBlock : ∀ (p' : Fin (fourPow m)) (a : Fin 4),
        pauliCoeff inv2 (m + 1) A (encodePair (p', a)) =
          match a.val with
          | 0 => pauliCoeff inv2 m BI p' | 1 => pauliCoeff inv2 m BX p'
          | 2 => pauliCoeff inv2 m BY p' | _ => pauliCoeff inv2 m BZ p' := by
      intro p' a
      change ringPow inv2 (m + 1) * matTrace (matMul (transpose (matKron (pauliStrMat m (splitIdx (encodePair (p', a))).1)
          (pauli1 (splitIdx (encodePair (p', a))).2))) A) = _
      rw [splitIdx_encodePair, hInnerBlock, ringPow_succ]
      rcases a with ⟨av, ha⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (simp only []; unfold pauliCoeff; dsimp only [BI, BX, BY, BZ];
         rw [matMul_scale_right, matTrace_scale_bp, mul_assoc])
    have hSumSplit :
        finSum (fun p : Fin (fourPow (m + 1)) => pauliCoeff inv2 (m + 1) A p * pauliCoeff inv2 (m + 1) A p) =
          finSum (fun p' : Fin (fourPow m) => pauliCoeff inv2 m BI p' * pauliCoeff inv2 m BI p') +
          finSum (fun p' : Fin (fourPow m) => pauliCoeff inv2 m BX p' * pauliCoeff inv2 m BX p') +
          finSum (fun p' : Fin (fourPow m) => pauliCoeff inv2 m BY p' * pauliCoeff inv2 m BY p') +
          finSum (fun p' : Fin (fourPow m) => pauliCoeff inv2 m BZ p' * pauliCoeff inv2 m BZ p') := by
      rw [finSum_prod_encodePair,
          finSum_congr (fun p' => finSum_congr (fun a => by rw [hCoeffBlock p' a])),
          finSum_congr (fun p' => finSum4_eq _), finSum_add, finSum_add, finSum_add]
      rfl
    have hFrobSplit :
        frobNormSq A = natCast 2 * (frobNormSq BI + frobNormSq BX + frobNormSq BY + frobNormSq BZ) := by
      have hFrobA : frobNormSq A =
          frobNormSq A00 + frobNormSq A01 + frobNormSq A10 + frobNormSq A11 := by
        conv => lhs; unfold frobNormSq
        rw [finSum_prod_encodePair, finSum_congr (fun i => finSum_congr (fun u => finSum_prod_encodePair _)),
            finSum_comm (f := fun i u => _)]
        have hSw : ∀ u : Fin 2,
            finSum (fun i : Fin (twoPow m) => finSum (fun j : Fin (twoPow m) =>
              finSum (fun v : Fin 2 => A (encodePair (i, u)) (encodePair (j, v)) * A (encodePair (i, u)) (encodePair (j, v))))) =
            finSum (fun v : Fin 2 => frobNormSq (matBlock2 A u v)) := by
          intro u; rw [finSum_congr (fun i => finSum_comm _), finSum_comm]; rfl
        rw [finSum_congr hSw, finSum2_eq, finSum2_eq, finSum2_eq]
        change (frobNormSq A00 + frobNormSq A01) + (frobNormSq A10 + frobNormSq A11) = _
        poly_ring_r
      rw [hFrobA]; unfold frobNormSq
      rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
          ← finSum_mul_left]
      refine finSum_congr (fun i => ?_)
      rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
          ← finSum_mul_left]
      refine finSum_congr (fun j => ?_)
      dsimp only [BI, BX, BY, BZ, matScale, matAdd, matSub]
      have h4i : (natCast 4 : R) * (inv2 * inv2) = 1 := natCast_four_mul_inv2_sq h2
      let hS := A00 i j * A00 i j + A01 i j * A01 i j + A10 i j * A10 i j + A11 i j * A11 i j
      have hLHS_id :
          ((A00 i j * A00 i j + A01 i j * A01 i j) + A10 i j * A10 i j) + A11 i j * A11 i j =
            (natCast 4 * (inv2 * inv2)) * hS := by rw [h4i, one_mul]
      rw [hLHS_id]
      have h4split : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      rw [h4split]
      have h2rhs : (natCast 2 : R) * hS =
          (A00 i j + A11 i j) * (A00 i j + A11 i j) + (A01 i j + A10 i j) * (A01 i j + A10 i j) +
          (A01 i j - A10 i j) * (A01 i j - A10 i j) + (A00 i j - A11 i j) * (A00 i j - A11 i j) := by
        dsimp only [hS]; rw [natCast_two_eq_one_add_one]; poly_ring_r
      calc (natCast 2 * natCast 2) * (inv2 * inv2) * hS
          = natCast 2 * (inv2 * inv2) * (natCast 2 * hS) := by poly_ring_r
        _ = natCast 2 * (inv2 * inv2) *
            ((A00 i j + A11 i j) * (A00 i j + A11 i j) + (A01 i j + A10 i j) * (A01 i j + A10 i j) +
             (A01 i j - A10 i j) * (A01 i j - A10 i j) + (A00 i j - A11 i j) * (A00 i j - A11 i j)) := by rw [h2rhs]
        _ = _ := by poly_ring_r
    rw [hSumSplit, hFrobSplit, twoPow, natCast_mul,
        pauli_parseval_frobNormSq inv2 h2 m BI, pauli_parseval_frobNormSq inv2 h2 m BX,
        pauli_parseval_frobNormSq inv2 h2 m BY, pauli_parseval_frobNormSq inv2 h2 m BZ]
    poly_ring_r

/-- Exact Pauli-weight Frobenius formula for `localDepol`:
    `‖E_η^{⊗ m}(A)‖_F^2 = 2^m ∑_P (1 - η)^{2 w(P)} α_P(A)^2`. -/
theorem frobNormSq_localDepol_pauli_sum (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (A : Mat (twoPow m) (twoPow m) R) :
    frobNormSq (localDepol inv2 η m A) =
      natCast (twoPow m) * finSum (fun p : Fin (fourPow m) =>
        ringPow (1 - η) (2 * pauliStrWeight m p) * (pauliCoeff inv2 m A p * pauliCoeff inv2 m A p)) := by
  rw [pauli_parseval_frobNormSq inv2 h2 m (localDepol inv2 η m A)]
  congr 1; refine finSum_congr (fun p => ?_)
  rw [pauliCoeff_localDepol inv2 η h2 m A p,
      show 2 * pauliStrWeight m p = pauliStrWeight m p + pauliStrWeight m p by omega, ringPow_add]
  poly_ring_r

end LocalDepolarizingPauli

section LocalDepolContractionAndNoisyBQCL

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- **Theorem 1.1 — Local 1-Qubit Depolarizing Pauli Frobenius Contraction
    (`local_depol_pauli_frobenius_contraction`)**:
    Over any `LinearOrderedCommRing R` with `2 * inv2 = 1`, for any traceless `2^m × 2^m`
    matrix `A` (`Tr(A) = 0`) and depolarizing rate `0 ≤ 1 - η ≤ 1`, every non-identity Pauli
    component `P ≠ I^{⊗ m}` has Hamming weight `w(P) ≥ 1`, hence `(1 - η)^{2 w(P)} ≤ (1 - η)^2`,
    yielding `‖E_η^{⊗ m}(A)‖_F^2 ≤ (1 - η)^2 ‖A‖_F^2`. -/
theorem local_depol_pauli_frobenius_contraction (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (m : Nat) (A : Mat (twoPow m) (twoPow m) R)
    (hTr : matTrace A = 0) :
    le (frobNormSq (localDepol inv2 η m A)) (((1 - η) * (1 - η)) * frobNormSq A) := by
  rw [frobNormSq_localDepol_pauli_sum inv2 η h2 m A, pauli_parseval_frobNormSq inv2 h2 m A]
  rw [mul_left_comm ((1 - η) * (1 - η)) (natCast (twoPow m)), ← finSum_mul_left ((1 - η) * (1 - η))]
  refine mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (R := R) (twoPow m)) (finSum_le_bp (fun p => ?_))
  by_cases hp : p = 0
  · subst hp
    have hc0 : pauliCoeff inv2 m A 0 = 0 := by rw [pauliCoeff_zero, hTr, mul_zero]
    rw [hc0, mul_zero, mul_zero, mul_zero]; exact le_refl 0
  · have hw : 2 ≤ 2 * pauliStrWeight m p := by
      have h1 := pauliStrWeight_pos_of_ne_zero m p hp; omega
    have hpow : le (ringPow (1 - η) (2 * pauliStrWeight m p)) ((1 - η) * (1 - η)) := by
      rw [← show ringPow (1 - η) 2 = (1 - η) * (1 - η) by rw [ringPow_succ, ringPow_one]]
      exact ringPow_antitone h1m0 h1m1 hw
    exact mul_le_mul_of_nonneg_right_bp hpow (mul_self_nonneg (pauliCoeff inv2 m A p))

/-- `T`-round closed-box noisy quantum circuit state: arbitrary joint orthogonal gates `U_t`
    interleaved with local 1-qubit depolarizing noise `E_η^{⊗ m}`. -/
def noisyCircuitState (inv2 η : R) (m : Nat) (U : Nat → Mat (twoPow m) (twoPow m) R)
    (ρ0 : Mat (twoPow m) (twoPow m) R) : Nat → Mat (twoPow m) (twoPow m) R
  | 0 => ρ0
  | t + 1 =>
    let prev := noisyCircuitState inv2 η m U ρ0 t
    localDepol inv2 η m (matMul (matMul (U t) prev) (transpose (U t)))

theorem noisyCircuitState_add (inv2 η : R) (m : Nat) (U : Nat → Mat (twoPow m) (twoPow m) R)
    (A B : Mat (twoPow m) (twoPow m) R) :
    ∀ T : Nat, noisyCircuitState inv2 η m U (matAdd A B) T =
      matAdd (noisyCircuitState inv2 η m U A T) (noisyCircuitState inv2 η m U B T)
  | 0 => rfl
  | t + 1 => by
    simp only [noisyCircuitState, noisyCircuitState_add inv2 η m U A B t,
      matMul_add_right, matMul_add_left, localDepol_add]

theorem noisyCircuitState_scale (inv2 η : R) (m : Nat) (U : Nat → Mat (twoPow m) (twoPow m) R)
    (c : R) (A : Mat (twoPow m) (twoPow m) R) :
    ∀ T : Nat, noisyCircuitState inv2 η m U (matScale c A) T =
      matScale c (noisyCircuitState inv2 η m U A T)
  | 0 => rfl
  | t + 1 => by
    simp only [noisyCircuitState, noisyCircuitState_scale inv2 η m U c A t,
      matMul_scale_right, matMul_scale_left, localDepol_scale]

theorem noisyCircuitState_sub (inv2 η : R) (m : Nat) (U : Nat → Mat (twoPow m) (twoPow m) R)
    (A B : Mat (twoPow m) (twoPow m) R) (T : Nat) :
    noisyCircuitState inv2 η m U (matSub A B) T =
      matSub (noisyCircuitState inv2 η m U A T) (noisyCircuitState inv2 η m U B T) := by
  have hsub : ∀ (X Y : Mat (twoPow m) (twoPow m) R), matSub X Y = matAdd X (matScale (-1) Y) := by
    intro X Y; funext i j; simp only [matSub, matAdd, matScale]; poly_ring_r
  rw [hsub A B, noisyCircuitState_add, noisyCircuitState_scale, ← hsub]

theorem noisyCircuitState_matFinSum (inv2 η : R) (m : Nat) (U : Nat → Mat (twoPow m) (twoPow m) R)
    (T : Nat) :
    ∀ {k : Nat} (F : Fin k → Mat (twoPow m) (twoPow m) R),
      noisyCircuitState inv2 η m U (matFinSum F) T =
        matFinSum (fun l => noisyCircuitState inv2 η m U (F l) T)
  | 0, F => by
    have hz : matFinSum F = matScale (0 : R) (matZero (twoPow m) (twoPow m)) := by
      funext i j; simp [matFinSum, finSum, matScale, matZero, zero_mul]
    rw [hz, noisyCircuitState_scale]; funext i j; simp [matScale, matFinSum, finSum, zero_mul]
  | k + 1, F => by
    have hsplit : matFinSum F = matAdd (matFinSum (fun l : Fin k => F l.castSucc)) (F (Fin.last k)) := rfl
    rw [hsplit, noisyCircuitState_add, noisyCircuitState_matFinSum inv2 η m U T (fun l : Fin k => F l.castSucc)]; rfl

theorem matTrace_noisyCircuitState (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) R)
    (hU : ∀ t, matMul (transpose (U t)) (U t) = matId (twoPow m))
    (ρ0 : Mat (twoPow m) (twoPow m) R) :
    ∀ T : Nat, matTrace (noisyCircuitState inv2 η m U ρ0 T) = matTrace ρ0
  | 0 => rfl
  | t + 1 => by
    simp only [noisyCircuitState]
    rw [matTrace_localDepol inv2 η h2 m, matTrace_mul_comm, ← matMul_assoc, hU t, matMul_id_left,
        matTrace_noisyCircuitState inv2 η h2 m U hU ρ0 t]

theorem noisyCircuitState_maxMixed (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) R)
    (hUUT : ∀ t, matMul (U t) (transpose (U t)) = matId (twoPow m)) :
    ∀ T : Nat,
      noisyCircuitState inv2 η m U (matScale (ringPow inv2 m) (matId (twoPow m))) T =
        matScale (ringPow inv2 m) (matId (twoPow m))
  | 0 => rfl
  | t + 1 => by
    simp only [noisyCircuitState]
    rw [noisyCircuitState_maxMixed inv2 η h2 m U hUUT t,
        matMul_scale_right, matMul_id_right, matMul_scale_left, hUUT t,
        localDepol_scale, localDepol_matId inv2 η h2 m]

/-- `T`-round Frobenius contraction of any traceless deviation `Δ_0`: `‖Δ_T‖_F^2 ≤ (1 - η)^{2T} ‖Δ_0‖_F^2`. -/
theorem noisyCircuitState_traceless_frob_bound (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) R)
    (hUTU : ∀ t, matMul (transpose (U t)) (U t) = matId (twoPow m))
    (Δ0 : Mat (twoPow m) (twoPow m) R) (hTr0 : matTrace Δ0 = 0) :
    ∀ T : Nat,
      le (frobNormSq (noisyCircuitState inv2 η m U Δ0 T))
         (ringPow (1 - η) (2 * T) * frobNormSq Δ0)
  | 0 => by simp only [noisyCircuitState, Nat.mul_zero, ringPow_zero, one_mul]; exact le_refl _
  | t + 1 => by
    simp only [noisyCircuitState]
    let Δt := noisyCircuitState inv2 η m U Δ0 t
    have hTrConj : matTrace (matMul (matMul (U t) Δt) (transpose (U t))) = 0 := by
      rw [matTrace_mul_comm, ← matMul_assoc, hUTU t, matMul_id_left,
          matTrace_noisyCircuitState inv2 η h2 m U hUTU Δ0 t, hTr0]
    have hStep := local_depol_pauli_frobenius_contraction inv2 η h2 h1m0 h1m1 m
      (matMul (matMul (U t) Δt) (transpose (U t))) hTrConj
    rw [frobNormSq_conj_orthogonal (U t) Δt (hUTU t)] at hStep
    have ih := noisyCircuitState_traceless_frob_bound inv2 η h2 h1m0 h1m1 m U hUTU Δ0 hTr0 t
    have hMul := mul_le_mul_of_nonneg_left_bp (mul_self_nonneg (1 - η)) ih
    have hPowEq : ((1 - η) * (1 - η)) * (ringPow (1 - η) (2 * t) * frobNormSq Δ0) =
        ringPow (1 - η) (2 * (t + 1)) * frobNormSq Δ0 := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, ringPow_add, ringPow_succ, ringPow_one]; poly_ring_r
    rw [hPowEq] at hMul; exact le_trans hStep hMul

/-- **Theorem 1.2 — Exact Catalytic-Dimension `D_C`-Cancellation Under Local 1-Qubit Depolarizing Noise
    (`closed_box_noisy_bqcl_dc_cancellation`)**:
    On `m = s + c` qubits (`D_S = 2^s` work qubits, `D_C = 2^c` catalytic qubits), starting from
    `ρ_0 = ρ_S ⊗ (I_{2^c} / 2^c)` with `Tr(ρ_S) = 1` and `‖ρ_S‖_F^2 ≤ 1`, after `T` rounds of
    arbitrary joint orthogonal gates `U_t` interleaved with `E_η^{⊗ (s+c)}` (`0 ≤ 1 - η ≤ 1`),
    and any balanced symmetric projector `P_acc`:
      `4 * (Pr_acc(T) - 1/2)^2 ≤ (2^s - 1) * (1 - η)^{2T}`
    — **`D_C = 2^c` cancels identically.** -/
theorem closed_box_noisy_bqcl_dc_cancellation (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (s c T : Nat)
    (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) R)
    (hUTU : ∀ t, matMul (transpose (U t)) (U t) = matId (twoPow (s + c)))
    (hUUT : ∀ t, matMul (U t) (transpose (U t)) = matId (twoPow (s + c)))
    (ρS : Mat (twoPow s) (twoPow s) R) (hTrS : matTrace ρS = 1) (hPurS : le (frobNormSq ρS) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) R)
    (hPSymm : transpose P_acc = P_acc)
    (hPIdem : matMul P_acc P_acc = P_acc)
    (hPBal : matTrace P_acc = natCast (twoPow (s + c)) * inv2) :
    let ρ0 : Mat (twoPow (s + c)) (twoPow (s + c)) R :=
      matCast (twoPow_add s c).symm (matKron ρS (matScale (ringPow inv2 c) (matId (twoPow c))))
    let ρT := noisyCircuitState inv2 η (s + c) U ρ0 T
    let prAcc := matTrace (matMul P_acc ρT)
    le (natCast 4 * ((prAcc - inv2) * (prAcc - inv2)))
       ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
  intro ρ0 ρT prAcc
  rw [← twoPow_eq s]
  let D := twoPow (s + c)
  let ρmm : Mat D D R := matScale (ringPow inv2 (s + c)) (matId D)
  let Δ0 : Mat D D R := matSub ρ0 ρmm
  let ΔT : Mat D D R := noisyCircuitState inv2 η (s + c) U Δ0 T
  let M : Mat D D R := matSub P_acc (matScale inv2 (matId D))
  have h2D : (natCast D : R) * ringPow inv2 (s + c) = 1 := twoPow_mul_inv2Pow h2 (s + c)
  have h2C : (natCast (twoPow c) : R) * ringPow inv2 c = 1 := twoPow_mul_inv2Pow h2 c
  have hTrρ0 : matTrace ρ0 = 1 := by
    dsimp only [ρ0]; rw [matTrace_matCast, matTrace_matKron, hTrS, one_mul, matTrace_scale_bp,
      matTrace_matId_bp, mul_comm, h2C]
  have hTrρmm : matTrace ρmm = 1 := by
    dsimp only [ρmm]; rw [matTrace_scale_bp, matTrace_matId_bp, mul_comm, h2D]
  have hTrΔ0 : matTrace Δ0 = 0 := by dsimp only [Δ0]; rw [matTrace_sub_bp, hTrρ0, hTrρmm, sub_self]
  have hΔT_eq : ΔT = matSub ρT ρmm := by
    dsimp only [ΔT, Δ0, ρT]
    rw [noisyCircuitState_sub, noisyCircuitState_maxMixed inv2 η h2 (s + c) U hUUT T]
  have hTrΔT : matTrace ΔT = 0 := by
    rw [matTrace_noisyCircuitState inv2 η h2 (s + c) U hUTU Δ0 T, hTrΔ0]
  have hBiasEq : matTrace (matMul M ΔT) = prAcc - inv2 := by
    dsimp only [M]
    rw [matMul_sub_left, matTrace_sub_bp, matMul_scale_left, matMul_id_left,
        matTrace_scale_bp, hTrΔT, mul_zero, sub_zero, hΔT_eq, matMul_sub_right, matTrace_sub_bp]
    dsimp only [ρmm, prAcc]; rw [matMul_scale_right, matMul_id_right, matTrace_scale_bp, hPBal]
    rw [show ringPow inv2 (s + c) * (natCast D * inv2) =
        (natCast D * ringPow inv2 (s + c)) * inv2 by poly_ring_r, h2D, one_mul]
  have hMSymm : transpose M = M := by
    funext i j; dsimp only [M, transpose, matSub, matScale]
    have hPij : P_acc j i = P_acc i j := congrFun (congrFun hPSymm i) j
    have hId : (matId D (R := R)) j i = matId D i j :=
      congrFun (congrFun (transpose_matId (n := D) (R := R)) i) j
    rw [hPij, hId]
  have hFrobM : frobNormSq M = (inv2 * inv2) * natCast D := by
    have hFrobP : frobNormSq P_acc = natCast D * inv2 := by
      rw [frobNormSq_eq_trace_transpose_mul, hPSymm, hPIdem, hPBal]
    dsimp only [M]; rw [frobNormSq_sub_scalar_id, hFrobP, hPBal, natCast_two_mul_inv2 h2]
    poly_ring_r
  have hFrobρ0 : le (frobNormSq ρ0) (ringPow inv2 c) := by
    dsimp only [ρ0]
    rw [frobNormSq_matCast, frobNormSq_matKron, frobNormSq_matScale, frobNormSq_matId,
        show ringPow inv2 c * ringPow inv2 c * natCast (twoPow c) =
          (natCast (twoPow c) * ringPow inv2 c) * ringPow inv2 c by poly_ring_r, h2C, one_mul]
    have hmul := mul_le_mul_of_nonneg_right_bp hPurS (ringPow_nonneg (Or.inl (inv2_pos h2)) c)
    rwa [one_mul] at hmul
  have hFrobΔ0 : le (frobNormSq Δ0) ((natCast (twoPow s) - 1) * ringPow inv2 (s + c)) := by
    dsimp only [Δ0, ρmm]; rw [frobNormSq_sub_scalar_id, hTrρ0]
    have hSq : ringPow inv2 (s + c) * ringPow inv2 (s + c) * natCast D = ringPow inv2 (s + c) := by
      rw [show ringPow inv2 (s + c) * ringPow inv2 (s + c) * natCast D =
          (natCast D * ringPow inv2 (s + c)) * ringPow inv2 (s + c) by poly_ring_r, h2D, one_mul]
    rw [hSq, natCast_two_eq_one_add_one,
        show frobNormSq ρ0 - (1 + 1) * ringPow inv2 (s + c) * 1 + ringPow inv2 (s + c) =
          frobNormSq ρ0 - ringPow inv2 (s + c) by poly_ring_r,
        ringPow_add, sub_mul, one_mul,
        show (natCast (twoPow s) : R) * (ringPow inv2 s * ringPow inv2 c) =
          ((natCast (twoPow s) : R) * ringPow inv2 s) * ringPow inv2 c by poly_ring_r,
        twoPow_mul_inv2Pow h2 s, one_mul, le_iff_sub_nonneg_bp,
        show (ringPow inv2 c - ringPow inv2 s * ringPow inv2 c) -
            (frobNormSq ρ0 - ringPow inv2 s * ringPow inv2 c) =
          ringPow inv2 c - frobNormSq ρ0 by poly_ring_r]
    exact le_iff_sub_nonneg_bp.mp hFrobρ0
  have hCS := matTrace_mul_sq_le_frob_of_symm M ΔT hMSymm
  rw [hBiasEq, hFrobM] at hCS
  have hFrobΔT := le_trans (noisyCircuitState_traceless_frob_bound inv2 η h2 h1m0 h1m1 (s + c) U hUTU Δ0 hTrΔ0 T)
    (mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m0 (2 * T)) hFrobΔ0)
  have hMul4 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 4)
    (le_trans hCS (mul_le_mul_of_nonneg_left_bp (mul_nonneg (mul_self_nonneg inv2) (natCast_nonneg_bp D)) hFrobΔT))
  have hCancelAll :
      natCast 4 * ((inv2 * inv2) * natCast D *
        (ringPow (1 - η) (2 * T) * ((natCast (twoPow s) - 1) * ringPow inv2 (s + c)))) =
      (natCast (twoPow s) - 1) * ringPow (1 - η) (2 * T) := by
    calc natCast 4 * ((inv2 * inv2) * natCast D *
            (ringPow (1 - η) (2 * T) * ((natCast (twoPow s) - 1) * ringPow inv2 (s + c))))
        = (natCast 4 * (inv2 * inv2)) * (natCast D * ringPow inv2 (s + c)) *
          ((natCast (twoPow s) - 1) * ringPow (1 - η) (2 * T)) := by poly_ring_r
      _ = (natCast (twoPow s) - 1) * ringPow (1 - η) (2 * T) := by
          rw [natCast_four_mul_inv2_sq h2, h2D, one_mul, one_mul]
  rwa [hCancelAll] at hMul4

/-- Concrete balanced measurement projector: measuring the output qubit in `|0⟩` (`I_{2^k} ⊗ |0⟩⟨0|`). -/
def qubit0AcceptProj (k : Nat) : Mat (twoPow (k + 1)) (twoPow (k + 1)) R :=
  matKron (matId (twoPow k)) (projKet (stdKet (0 : Fin 2)))

theorem qubit0AcceptProj_balanced (inv2 : R) (h2 : inv2 + inv2 = 1) (k : Nat) :
    transpose (qubit0AcceptProj (R := R) k) = qubit0AcceptProj k ∧
    matMul (qubit0AcceptProj (R := R) k) (qubit0AcceptProj k) = qubit0AcceptProj k ∧
    matTrace (qubit0AcceptProj (R := R) k) = natCast (twoPow (k + 1)) * inv2 := by
  have hP0Symm : transpose (projKet (stdKet (0 : Fin 2) : Fin 2 → R)) = projKet (stdKet (0 : Fin 2)) := by
    funext i j; simp [transpose, projKet, outerKet, mul_comm]
  have hP0Idem : matMul (projKet (stdKet (0 : Fin 2) : Fin 2 → R)) (projKet (stdKet (0 : Fin 2))) =
      projKet (stdKet (0 : Fin 2)) := by
    funext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [matMul, projKet, outerKet, stdKet, finSum2_eq]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change (1 * 1) * (1 * 1) + (1 * 0) * (0 * 1) = 1 * 1; poly_ring_r
    · change (1 * 1) * (1 * 0) + (1 * 0) * (0 * 0) = 1 * 0; poly_ring_r
    · change (0 * 1) * (1 * 1) + (0 * 0) * (0 * 1) = 0 * 1; poly_ring_r
    · change (0 * 1) * (1 * 0) + (0 * 0) * (0 * 0) = 0 * 0; poly_ring_r
  have hP0Tr : matTrace (projKet (stdKet (0 : Fin 2) : Fin 2 → R)) = 1 := by
    change (0 + 1 * 1) + 0 * 0 = 1; poly_ring_r
  refine ⟨?_, ?_, ?_⟩
  · unfold qubit0AcceptProj; rw [transpose_matKron, transpose_matId, hP0Symm]
  · unfold qubit0AcceptProj; rw [matKron_mul, matMul_id_left, hP0Idem]
  · unfold qubit0AcceptProj
    rw [matTrace_matKron, matTrace_matId_bp, hP0Tr, mul_one, twoPow, natCast_mul,
        mul_assoc, natCast_two_mul_inv2 h2, mul_one]

/-- **Theorem 1.3 — Pure-to-Mixed Convexity Pullback (`universal_pure_catalyst_implies_maximally_mixed`)**:
    Any noisy quantum catalytic circuit achieving acceptance probability `≥ p_lo` (resp. `≤ p_hi`)
    on every pure basis catalyst `|τ⟩⟨τ|` (`τ : Fin (2^c)`) achieves the exact same bound on
    the uniform maximally mixed catalyst `I_{2^c} / 2^c`. -/
theorem universal_pure_catalyst_implies_maximally_mixed (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (s c T : Nat) (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) R)
    (ρS : Mat (twoPow s) (twoPow s) R) (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) R) :
    let hDim : twoPow s * twoPow c = twoPow (s + c) := (twoPow_add s c).symm
    let prPure : Fin (twoPow c) → R := fun τ =>
      matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
        (matCast hDim (matKron ρS (projKet (stdKet τ)))) T))
    let prMix : R :=
      matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
        (matCast hDim (matKron ρS (matScale (ringPow inv2 c) (matId (twoPow c))))) T))
    prMix = ringPow inv2 c * finSum prPure ∧
    (∀ p_lo : R, (∀ τ : Fin (twoPow c), le p_lo (prPure τ)) → le p_lo prMix) ∧
    (∀ p_hi : R, (∀ τ : Fin (twoPow c), le (prPure τ) p_hi) → le prMix p_hi) := by
  intro hDim prPure prMix
  have hAvg : prMix = ringPow inv2 c * finSum prPure := by
    dsimp only [prMix, prPure]
    rw [matId_eq_sum_projKet (twoPow c), matKron_scale_right, matKron_matFinSum_right,
        matCast_matScale, matCast_matFinSum, noisyCircuitState_scale, noisyCircuitState_matFinSum,
        matMul_scale_right, matMul_matFinSum_right, matTrace_scale_bp, matTrace_matFinSum_bp]
  have h2C : (natCast (twoPow c) : R) * ringPow inv2 c = 1 := twoPow_mul_inv2Pow h2 c
  have hInvPos : le 0 (ringPow inv2 c) := ringPow_nonneg (Or.inl (inv2_pos h2)) c
  refine ⟨hAvg, fun p_lo hlo => ?_, fun p_hi hhi => ?_⟩
  · rw [hAvg]
    have hsum : le (natCast (twoPow c) * p_lo) (finSum prPure) := by
      rw [← finSum_const (twoPow c) p_lo]; exact finSum_le_bp hlo
    have hmul := mul_le_mul_of_nonneg_left_bp hInvPos hsum
    rwa [show ringPow inv2 c * (natCast (twoPow c) * p_lo) =
        (natCast (twoPow c) * ringPow inv2 c) * p_lo by poly_ring_r, h2C, one_mul] at hmul
  · rw [hAvg]
    have hsum : le (finSum prPure) (natCast (twoPow c) * p_hi) := by
      rw [← finSum_const (twoPow c) p_hi]; exact finSum_le_bp hhi
    have hmul := mul_le_mul_of_nonneg_left_bp hInvPos hsum
    rwa [show ringPow inv2 c * (natCast (twoPow c) * p_hi) =
        (natCast (twoPow c) * ringPow inv2 c) * p_hi by poly_ring_r, h2C, one_mul] at hmul

/-- **Theorem 1.4 — Unconditional Closed-Box Noisy `BQCL` Depth Collapse
    (`closed_box_noisy_bqcl_depth_collapse`)**:
    Any closed-box noisy quantum catalytic circuit achieving `Pr_acc ≥ 2/3` (`3 * Pr_acc ≥ 2`)
    OR `Pr_acc ≤ 1/3` (`3 * Pr_acc ≤ 1`) on every pure basis catalyst `|τ⟩⟨τ|` satisfies:
      1. `1 ≤ 9 * (2^s - 1) * (1 - η)^{2T}` (independent of `c`).
      2. For every half-life block `B : Nat` with `1 ≤ 2 B η`, **`T < B * (s + 4)`** (`T = O((s + 1)/η)`). -/
theorem closed_box_noisy_bqcl_depth_collapse (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (hη0 : le 0 η) (hη1 : le η 1) (s c T : Nat)
    (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) R)
    (hUTU : ∀ t, matMul (transpose (U t)) (U t) = matId (twoPow (s + c)))
    (hUUT : ∀ t, matMul (U t) (transpose (U t)) = matId (twoPow (s + c)))
    (ρS : Mat (twoPow s) (twoPow s) R) (hTrS : matTrace ρS = 1) (hPurS : le (frobNormSq ρS) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) R)
    (hPSymm : transpose P_acc = P_acc) (hPIdem : matMul P_acc P_acc = P_acc)
    (hPBal : matTrace P_acc = natCast (twoPow (s + c)) * inv2)
    (hBoundedErr :
      (∀ τ : Fin (twoPow c), le (natCast 2) (natCast 3 *
        matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
          (matCast (twoPow_add s c).symm (matKron ρS (projKet (stdKet τ)))) T)))) ∨
      (∀ τ : Fin (twoPow c), le (natCast 3 *
        matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
          (matCast (twoPow_add s c).symm (matKron ρS (projKet (stdKet τ)))) T))) 1)) :
    le 1 (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) ∧
    (∀ B : Nat, le 1 (natCast B * (natCast 2 * η)) → T < B * (s + 4)) := by
  have h1m0 : le 0 (1 - η) := le_iff_sub_nonneg_bp.mp hη1
  have h1m1 : le (1 - η) 1 := by
    rw [le_iff_sub_nonneg_bp, show 1 - (1 - η) = η by poly_ring_r]; exact hη0
  let hDim : twoPow s * twoPow c = twoPow (s + c) := (twoPow_add s c).symm
  let prMix : R := matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
    (matCast hDim (matKron ρS (matScale (ringPow inv2 c) (matId (twoPow c))))) T))
  have h2i : natCast 2 * inv2 = 1 := natCast_two_mul_inv2 h2
  have hPull := universal_pure_catalyst_implies_maximally_mixed inv2 η h2 s c T U ρS P_acc
  have hGapSq : le 1 (natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2)))) := by
    have hKey : natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2))) =
        (natCast 2 * (natCast 3 * prMix) - natCast 3) * (natCast 2 * (natCast 3 * prMix) - natCast 3) := by
      have h6 : (natCast 2 : R) * (natCast 3 * inv2) = natCast 3 := by
        rw [show (natCast 2 : R) * (natCast 3 * inv2) = (natCast 2 * inv2) * natCast 3 by poly_ring_r, h2i, one_mul]
      have h36 : (natCast 9 : R) * natCast 4 = (natCast 2 * natCast 3) * (natCast 2 * natCast 3) := by
        rw [← natCast_mul, ← natCast_mul, ← natCast_mul]
      calc natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2)))
          = (natCast 9 * natCast 4) * ((prMix - inv2) * (prMix - inv2)) := by poly_ring_r
        _ = (natCast 2 * (natCast 3 * prMix) - natCast 2 * (natCast 3 * inv2)) *
            (natCast 2 * (natCast 3 * prMix) - natCast 2 * (natCast 3 * inv2)) := by rw [h36]; poly_ring_r
        _ = _ := by rw [h6]
    rw [hKey]
    have hSqGe1 : ∀ x : R, le 1 x → le 1 (x * x) := fun x hx => by
      have h := le_trans (mul_le_mul_of_nonneg_left_bp (Or.inl zero_lt_one) hx)
        (mul_le_mul_of_nonneg_right_bp hx (le_trans (Or.inl zero_lt_one) hx))
      rwa [one_mul] at h
    rcases hBoundedErr with hYes | hNo
    · have hMixYes : le (natCast 2) (natCast 3 * prMix) := by
        dsimp only [prMix]; rw [hPull.1]
        have hsum : le (natCast (twoPow c) * natCast 2) (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
            matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
              (matCast hDim (matKron ρS (projKet (stdKet τ)))) T)))) := by
          rw [← finSum_const (twoPow c) (natCast 2), ← finSum_mul_left]; exact finSum_le_bp hYes
        have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
        rw [show ringPow inv2 c * (natCast (twoPow c) * natCast 2) =
            (natCast (twoPow c) * ringPow inv2 c) * natCast 2 by poly_ring_r,
            twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
        exact hmul
      apply hSqGe1
      have h4 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) hMixYes
      rw [← natCast_mul, le_iff_sub_nonneg_bp] at h4
      rw [le_iff_sub_nonneg_bp, show (natCast 2 * (natCast 3 * prMix) - natCast 3) - 1 =
          natCast 2 * (natCast 3 * prMix) - natCast 4 by
            change _ - (((0 + 1) + 1) + 1) - 1 = _ - ((((0 + 1) + 1) + 1) + 1); poly_ring_r]
      exact h4
    · have hMixNo : le (natCast 3 * prMix) 1 := by
        dsimp only [prMix]; rw [hPull.1]
        have hsum : le (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
            matTrace (matMul P_acc (noisyCircuitState inv2 η (s + c) U
              (matCast hDim (matKron ρS (projKet (stdKet τ)))) T)))) (natCast (twoPow c) * 1) := by
          rw [← finSum_const (twoPow c) 1, ← finSum_mul_left]; exact finSum_le_bp hNo
        have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
        rw [show ringPow inv2 c * (natCast (twoPow c) * 1) =
            (natCast (twoPow c) * ringPow inv2 c) * 1 by poly_ring_r,
            twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
        exact hmul
      rw [show (natCast 2 * (natCast 3 * prMix) - natCast 3) * (natCast 2 * (natCast 3 * prMix) - natCast 3) =
          (natCast 3 - natCast 2 * (natCast 3 * prMix)) * (natCast 3 - natCast 2 * (natCast 3 * prMix)) by poly_ring_r]
      apply hSqGe1
      have h2le := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) hMixNo
      rw [mul_one, le_iff_sub_nonneg_bp] at h2le
      rw [le_iff_sub_nonneg_bp, show (natCast 3 - natCast 2 * (natCast 3 * prMix)) - 1 =
          natCast 2 - natCast 2 * (natCast 3 * prMix) by
            change (((0 + 1) + 1) + 1) - _ - 1 = ((0 + 1) + 1) - _; poly_ring_r]
      exact h2le
  have hGeom : le 1 (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
    have hMul9 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (R := R) 9)
      (closed_box_noisy_bqcl_dc_cancellation inv2 η h2 h1m0 h1m1 s c T U hUTU hUUT
        ρS hTrS hPurS P_acc hPSymm hPIdem hPBal)
    rw [← mul_assoc (natCast 9 : R) (natCast (2 ^ s) - 1)] at hMul9
    exact le_trans hGapSq hMul9
  refine ⟨hGeom, fun B hB => ?_⟩
  rcases Nat.lt_or_ge T (B * (s + 4)) with hlt | hge
  · exact hlt
  · exfalso
    have hHalf : le (natCast 2 * ringPow (1 - η) (2 * B)) 1 := by
      have h2le : le (natCast 2) (1 + natCast (2 * B) * η) := by
        rw [natCast_two_eq_one_add_one, natCast_mul,
            show natCast 2 * natCast B * η = natCast B * (natCast 2 * η) by poly_ring_r]
        exact add_le_add_bp (le_refl 1) hB
      have hStep := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m0 (2 * B)) h2le
      rw [mul_comm (ringPow (1 - η) (2 * B)) (natCast 2)] at hStep
      exact le_trans hStep (bernoulli_decay_bound hη1 (2 * B))
    have hPowK : le (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * (B * (s + 4)))) 1 := by
      have h := ringPow_le_one (mul_nonneg (natCast_nonneg_bp 2) (ringPow_nonneg h1m0 (2 * B))) hHalf (s + 4)
      rwa [ringPow_mul_distrib, ← natCast_pow_eq_ringPow, ← ringPow_mul, Nat.mul_assoc] at h
    have hPowT : le (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * T)) 1 :=
      le_trans (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp _)
        (ringPow_antitone h1m0 h1m1 (Nat.mul_le_mul_left 2 hge))) hPowK
    have h9lt16 : (natCast 9 * (natCast (2 ^ s) - 1) : R) < natCast (2 ^ (s + 4)) := by
      have hltNat : 9 * (2 ^ s) < 2 ^ (s + 4) := by
        rw [Nat.pow_add]; have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
      have hltR : (natCast (9 * 2 ^ s) : R) < natCast (2 ^ (s + 4)) := natCast_lt_natCast_bp hltNat
      rw [natCast_mul] at hltR
      have hSubLt : (natCast 9 * (natCast (2 ^ s) - 1) : R) < natCast 9 * natCast (2 ^ s) := by
        rw [← sub_pos_iff, show (natCast 9 * natCast (2 ^ s) - natCast 9 * (natCast (2 ^ s) - 1) : R) =
            natCast 9 by poly_ring_r]; exact natCast_pos_bp (by decide)
      exact lt_trans hSubLt hltR
    have hSnn : le 0 (natCast 9 * (natCast (2 ^ s) - 1) : R) := by
      have h1le : le (1 : R) (natCast (2 ^ s)) := by
        rw [← natCast_one]; exact natCast_le_natCast_bp (Nat.pow_pos (by decide))
      exact mul_nonneg (natCast_nonneg_bp 9) (le_iff_sub_nonneg_bp.mp h1le)
    have hFinal : le (natCast (2 ^ (s + 4)) : R) (natCast 9 * (natCast (2 ^ s) - 1)) := by
      have hMul := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ (s + 4))) hGeom
      rw [mul_one, show natCast (2 ^ (s + 4)) * (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) =
          (natCast 9 * (natCast (2 ^ s) - 1)) * (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * T)) by poly_ring_r] at hMul
      have hStep := mul_le_mul_of_nonneg_left_bp hSnn hPowT
      rw [mul_one] at hStep; exact le_trans hMul hStep
    exact lt_irrefl _ (lt_of_lt_of_le h9lt16 hFinal)

/-! #### Part 1B: Open-Box Thermodynamic Pumping Geometric Series & 3+1D Boundary-Cooling Area Law -/

/-- **Theorem 1.5 — Open-Box Affine Contraction Recurrence (`open_pump_steady_state_bound`)**:
    If `0 ≤ α < 1` and `N_{t+1} ≤ α * N_t + r`, then for every `t : Nat`:
      `(1 - α) * N_t ≤ (1 - α) * α^t * N_0 + r * (1 - α^t)`. -/
theorem open_pump_steady_state_bound {α r : R} (hα0 : le 0 α) (hα1 : α < 1)
    (N : Nat → R) (hStep : ∀ t : Nat, le (N (t + 1)) (α * N t + r)) :
    ∀ t : Nat,
      le ((1 - α) * N t) ((1 - α) * ringPow α t * N 0 + r * (1 - ringPow α t))
  | 0 => by rw [ringPow_zero, mul_one, sub_self, mul_zero, add_zero]; exact le_refl _
  | t + 1 => by
    have h1 := mul_le_mul_of_nonneg_left_bp (Or.inl ((sub_pos_iff 1 α).mpr hα1)) (hStep t)
    have h3 := add_le_add_bp
      (mul_le_mul_of_nonneg_left_bp hα0 (open_pump_steady_state_bound hα0 hα1 N hStep t))
      (le_refl ((1 - α) * r))
    rw [show (1 - α) * (α * N t + r) = α * ((1 - α) * N t) + (1 - α) * r by poly_ring_r] at h1
    rw [show α * ((1 - α) * ringPow α t * N 0 + r * (1 - ringPow α t)) + (1 - α) * r =
        (1 - α) * ringPow α (t + 1) * N 0 + r * (1 - ringPow α (t + 1)) by rw [ringPow_succ]; poly_ring_r] at h3
    exact le_trans h1 h3

/-- **Theorem 1.6 — Open-Pump Qubit Negentropy Ceiling (`open_pump_negentropy_ceiling`)**:
    For qubits under local depolarizing rate `0 < η ≤ 1` (`α = (1 - η)^2`, `1 - α = η (2 - η)`),
    injecting `r` clean qubits per step gives:
      1. `η (2 - η) N_t ≤ η (2 - η) (1 - η)^{2t} N_0 + r (1 - (1 - η)^{2t})`.
      2. If `η (2 - η) N_0 ≤ r` (e.g. `N_0 = 0`), then `η (2 - η) N_t ≤ r` for all `t`. -/
theorem open_pump_negentropy_ceiling {η r : R} (hη0 : 0 < η) (hη1 : le η 1)
    (N : Nat → R) (hStep : ∀ t : Nat, le (N (t + 1)) (((1 - η) * (1 - η)) * N t + r)) :
    (∀ t : Nat,
      le (η * (natCast 2 - η) * N t)
         (η * (natCast 2 - η) * ringPow (1 - η) (2 * t) * N 0 +
          r * (1 - ringPow (1 - η) (2 * t)))) ∧
    (le (η * (natCast 2 - η) * N 0) r → ∀ t : Nat, le (η * (natCast 2 - η) * N t) r) := by
  let α := (1 - η) * (1 - η)
  have h1m0 : le 0 (1 - η) := le_iff_sub_nonneg_bp.mp hη1
  have h1mα_eq : 1 - α = η * (natCast 2 - η) := by
    dsimp only [α]; rw [natCast_two_eq_one_add_one]; poly_ring_r
  have h2mη_pos : 0 < natCast 2 - η := lt_of_lt_of_le zero_lt_one (by
    rw [le_iff_sub_nonneg_bp, natCast_two_eq_one_add_one,
        show (1 + 1 - η) - 1 = 1 - η by poly_ring_r]; exact h1m0)
  have hα1 : α < 1 := by rw [← sub_pos_iff, h1mα_eq]; exact mul_pos hη0 h2mη_pos
  have hPowEq : ∀ t : Nat, ringPow α t = ringPow (1 - η) (2 * t) := fun t => by
    have h2 : α = ringPow (1 - η) 2 := by dsimp only [α]; rw [ringPow_succ, ringPow_one]
    rw [h2, ← ringPow_mul]
  have hMain : ∀ t : Nat,
      le (η * (natCast 2 - η) * N t)
         (η * (natCast 2 - η) * ringPow (1 - η) (2 * t) * N 0 +
          r * (1 - ringPow (1 - η) (2 * t))) := fun t => by
    have h := open_pump_steady_state_bound (mul_self_nonneg (1 - η)) hα1 N hStep t
    rwa [h1mα_eq, hPowEq t] at h
  refine ⟨hMain, fun hInit t => ?_⟩
  have h1 : le (η * (natCast 2 - η) * ringPow (1 - η) (2 * t) * N 0)
               (r * ringPow (1 - η) (2 * t)) := by
    rw [show η * (natCast 2 - η) * ringPow (1 - η) (2 * t) * N 0 =
        (η * (natCast 2 - η) * N 0) * ringPow (1 - η) (2 * t) by poly_ring_r]
    exact mul_le_mul_of_nonneg_right_bp hInit (ringPow_nonneg h1m0 (2 * t))
  have h2 := add_le_add_bp h1 (le_refl (r * (1 - ringPow (1 - η) (2 * t))))
  rw [show r * ringPow (1 - η) (2 * t) + r * (1 - ringPow (1 - η) (2 * t)) = r by poly_ring_r] at h2
  exact le_trans (hMain t) h2

/-- Episodic reset ceiling: injecting `s` clean qubits every `T_run ≥ 1` noisy steps. -/
theorem open_pump_episodic_ceiling {α s : R} (hα0 : le 0 α) (hα1 : α < 1) {T_run : Nat}
    (hTrun : 0 < T_run) (N : Nat → R)
    (hStep : ∀ k : Nat, le (N (k + 1)) (ringPow α T_run * N k + s)) (k : Nat) :
    le ((1 - ringPow α T_run) * N k)
       ((1 - ringPow α T_run) * ringPow α (T_run * k) * N 0 +
        s * (1 - ringPow α (T_run * k))) := by
  have hβ1 : ringPow α T_run < 1 := by
    rw [← ringPow_one_base T_run]; exact ringPow_lt_pow_of_lt hα0 hα1 hTrun
  have h := open_pump_steady_state_bound (ringPow_nonneg hα0 T_run) hβ1 N hStep k
  rwa [← ringPow_mul] at h

/-- **Theorem 1.7 — 3+1D Boundary-Cooling Area Law vs. Bulk Volume Law
    (`boundary_cooling_area_law_sub_volume`)**:
    Scope note: ordered-ring dimensional-scaling deduction from externally supplied surface-cooling
    (`hAreaRate`) and steady-state (`hSteady`) hypotheses.
    If `r ≤ C_surf * R_ball^2`, `η (2 - η) N_steady ≤ r`, and `C_surf < c_bulk * η * R_ball`,
    then `N_steady < c_bulk * R_ball^3` (area-law cooling is strictly sub-volumetric for large `R`). -/
theorem boundary_cooling_area_law_sub_volume
    {η C_surf c_bulk R_ball r N_steady : R}
    (hη0 : 0 < η) (hη1 : le η 1) (hR0 : 0 < R_ball)
    (hAreaRate : le r (C_surf * (R_ball * R_ball)))
    (hSteady : le (η * (natCast 2 - η) * N_steady) r)
    (hNonnegN : le 0 N_steady) (hLargeR : C_surf < c_bulk * η * R_ball) :
    N_steady < c_bulk * (R_ball * R_ball * R_ball) := by
  have h1le2mη : le 1 (natCast 2 - η) := by
    rw [le_iff_sub_nonneg_bp, natCast_two_eq_one_add_one,
        show (1 + 1 - η) - 1 = 1 - η by poly_ring_r]; exact le_iff_sub_nonneg_bp.mp hη1
  have hηN_le : le (η * N_steady) (η * (natCast 2 - η) * N_steady) := by
    have h1 := mul_le_mul_of_nonneg_left_bp (Or.inl hη0) h1le2mη
    rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right_bp h1 hNonnegN
  have hStrict : C_surf * (R_ball * R_ball) < η * (c_bulk * (R_ball * R_ball * R_ball)) := by
    have h := mul_lt_mul_of_pos_right_bp hLargeR (mul_pos hR0 hR0)
    rwa [show (c_bulk * η * R_ball) * (R_ball * R_ball) =
        η * (c_bulk * (R_ball * R_ball * R_ball)) by poly_ring_r] at h
  exact lt_of_mul_lt_mul_pos_left_bp hη0 (lt_of_le_of_lt (le_trans (le_trans hηN_le hSteady) hAreaRate) hStrict)

end LocalDepolContractionAndNoisyBQCL

/-! #### Part 1C: Complex Unitary (`ComplexPair R` + `cAdjoint`) & Arbitrary-Trace Unbalanced-Projector Noisy `BQCL` Collapse -/

/-- Complex Frobenius norm squared `‖A‖_F^2 = ∑_{i, j} |A_{i, j}|^2` over `ComplexPair R`. -/
def bpCFrobNormSq {m n : Nat} {R : Type} [CommRingOps R] (A : Mat m n (ComplexPair R)) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin n => ComplexPair.normSq (A i j)))

/-- Hermitian single-qubit Pauli `Y = [[0, -i], [i, 0]]` over `ComplexPair R`. -/
def bpCPauliY2 {R : Type} [CommRingOps R] : Mat 2 2 (ComplexPair R) :=
  fun i j => match i.val, j.val with
    | 0, 1 => ⟨0, -1⟩
    | 1, 0 => ⟨0, 1⟩
    | _, _ => 0

/-- Complete Hermitian single-qubit complex Pauli basis `{I, X, Y, Z}` over `ComplexPair R`. -/
def cPauli1 {R : Type} [CommRingOps R] (a : Fin 4) : Mat 2 2 (ComplexPair R) :=
  match a.val with
  | 0 => matId 2
  | 1 => pauliX2R
  | 2 => bpCPauliY2
  | _ => pauliZ2R

/-- `m`-qubit Hermitian complex Pauli string `P_p ∈ {I, X, Y, Z}^{⊗ m}` indexed by `p : Fin (fourPow m)`. -/
def cPauliStrMat {R : Type} [CommRingOps R] :
    (m : Nat) → Fin (fourPow m) → Mat (twoPow m) (twoPow m) (ComplexPair R)
  | 0, _ => matId 1
  | m + 1, p => matKron (cPauliStrMat m (splitIdx p).1) (cPauli1 (splitIdx p).2)

/-- `T`-round closed-box complex-unitary noisy quantum circuit state: arbitrary joint complex
    unitary gates `U_t` (`U_t ( · ) U_t†`) interleaved with local 1-qubit depolarizing noise `E_η^{⊗ m}`. -/
def bpCNoisyCircuitState {R : Type} [CommRingOps R] (inv2 η : R) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (ρ0 : Mat (twoPow m) (twoPow m) (ComplexPair R)) :
    Nat → Mat (twoPow m) (twoPow m) (ComplexPair R)
  | 0 => ρ0
  | t + 1 =>
    let prev := bpCNoisyCircuitState inv2 η m U ρ0 t
    localDepol (ComplexPair.ofReal inv2) (ComplexPair.ofReal η) m
      (matMul (matMul (U t) prev) (cAdjoint (U t)))

section ComplexPauliAlgebra

open CommRingOps ComplexPair

variable {R : Type} [CommRingOps R]

private theorem bp_finSum2_cp (f : Fin 2 → ComplexPair R) : finSum f = f 0 + f 1 := by
  change (0 + f 0) + f 1 = f 0 + f 1; rw [zero_add]

private theorem bp_finSum2_r (f : Fin 2 → R) : finSum f = f 0 + f 1 := by
  change (0 + f 0) + f 1 = f 0 + f 1; rw [zero_add]

private theorem bp_finSum4_r (f : Fin 4 → R) : finSum f = ((f 0 + f 1) + f 2) + f 3 := by
  change (((0 + f 0) + f 1) + f 2) + f 3 = _; rw [zero_add]

private theorem bp_ofReal_natCast : ∀ n : Nat,
    (natCast n : ComplexPair R) = ofReal (natCast n)
  | 0 => rfl
  | n + 1 => by rw [natCast_succ, natCast_succ, ofReal_add, bp_ofReal_natCast n, ofReal_one]

private theorem bp_ofReal_ringPow (x : R) : ∀ n : Nat,
    ringPow (ofReal x) n = ofReal (ringPow x n)
  | 0 => rfl
  | n + 1 => by rw [ringPow_succ, ringPow_succ, bp_ofReal_ringPow x n, ofReal_mul]

private theorem bp_re_finSum : ∀ {n : Nat} (f : Fin n → ComplexPair R),
    (finSum f).re = finSum (fun i : Fin n => (f i).re)
  | 0, _ => rfl
  | _ + 1, _ => by simp only [finSum, add_re, bp_re_finSum]

private theorem bp_cAdjoint_matId (n : Nat) :
    cAdjoint (matId n : Mat n n (ComplexPair R)) = matId n := by
  funext i j; simp only [cAdjoint, matId]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; ext <;> simp <;> poly_ring_r
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]; ext <;> simp <;> poly_ring_r

private theorem bp_cAdjoint_matMul {m k n : Nat}
    (A : Mat m k (ComplexPair R)) (B : Mat k n (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j; simp only [cAdjoint, matMul]
  rw [conj_finSum]; exact finSum_congr (fun l => by rw [conj_mul, mul_comm])

private theorem bp_cAdjoint_matSub {m n : Nat}
    (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matSub A B) = matSub (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_sub (A j i) (B j i)))

private theorem bp_cAdjoint_matScale {m n : Nat}
    (α : ComplexPair R) (A : Mat m n (ComplexPair R)) :
    cAdjoint (matScale α A) = matScale (conj α) (cAdjoint A) :=
  funext (fun i => funext (fun j => conj_mul α (A j i)))

private theorem bp_cAdjoint_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS (ComplexPair R)) (B : Mat mC nC (ComplexPair R)) :
    cAdjoint (matKron A B) = matKron (cAdjoint A) (cAdjoint B) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [cAdjoint, matKron_encodePair, conj_mul]

theorem bp_matTrace_cAdjoint_mul {m n : Nat}
    (A B : Mat m n (ComplexPair R)) :
    matTrace (matMul (cAdjoint A) B) =
      finSum (fun i : Fin m => finSum (fun j : Fin n => conj (A i j) * B i j)) := by
  unfold matTrace matMul cAdjoint; exact finSum_comm _

theorem bp_matTrace_cAdjoint_mul_self {m n : Nat}
    (A : Mat m n (ComplexPair R)) :
    matTrace (matMul (cAdjoint A) A) = ofReal (bpCFrobNormSq A) := by
  rw [bp_matTrace_cAdjoint_mul]; unfold bpCFrobNormSq
  rw [ofReal_finSum]
  exact finSum_congr (fun i => by
    rw [ofReal_finSum]; exact finSum_congr (fun j => conj_mul_self (A i j)))

theorem bp_re_matTrace_cAdjoint_mul {m n : Nat}
    (A B : Mat m n (ComplexPair R)) :
    (matTrace (matMul (cAdjoint A) B)).re =
      finSum (fun i : Fin m => finSum (fun j : Fin n =>
        (A i j).re * (B i j).re + (A i j).im * (B i j).im)) := by
  rw [bp_matTrace_cAdjoint_mul, bp_re_finSum]
  refine finSum_congr (fun i => ?_)
  rw [bp_re_finSum]
  exact finSum_congr (fun j => by simp only [mul_re, conj_re, conj_im]; poly_ring_r)

/-- Complex unitary conjugation preserves the Frobenius norm squared: `‖U A U†‖_F^2 = ‖A‖_F^2`. -/
theorem bpCFrobNormSq_conj_unitary {n : Nat}
    (U A : Mat n n (ComplexPair R)) (hU : IsUnitaryMat U) :
    bpCFrobNormSq (matMul (matMul U A) (cAdjoint U)) = bpCFrobNormSq A := by
  apply ofReal_injective
  rw [← bp_matTrace_cAdjoint_mul_self, ← bp_matTrace_cAdjoint_mul_self]
  have hAdjU : cAdjoint (cAdjoint U) = U :=
    funext (fun i => funext (fun j => conj_conj (U i j)))
  rw [bp_cAdjoint_matMul, bp_cAdjoint_matMul, hAdjU]
  calc matTrace (matMul (matMul U (matMul (cAdjoint A) (cAdjoint U))) (matMul (matMul U A) (cAdjoint U)))
      = matTrace (matMul U (matMul (cAdjoint A) (matMul (matMul (cAdjoint U) U) (matMul A (cAdjoint U))))) := by
        simp only [matMul_assoc]
    _ = matTrace (matMul U (matMul (cAdjoint A) (matMul A (cAdjoint U)))) := by
        rw [hU.1, matMul_id_left]
    _ = matTrace (matMul (matMul U (matMul (cAdjoint A) A)) (cAdjoint U)) := by
        simp only [matMul_assoc]
    _ = matTrace (matMul (cAdjoint U) (matMul U (matMul (cAdjoint A) A))) :=
        matTrace_mul_comm _ (cAdjoint U)
    _ = matTrace (matMul (matMul (cAdjoint U) U) (matMul (cAdjoint A) A)) := by
        rw [matMul_assoc]
    _ = matTrace (matMul (cAdjoint A) A) := by
        rw [hU.1, matMul_id_left]

theorem bpCFrobNormSq_matCast {m n : Nat} (h : m = n) (A : Mat m m (ComplexPair R)) :
    bpCFrobNormSq (matCast h A) = bpCFrobNormSq A := by subst h; rfl

theorem bpCFrobNormSq_matId (n : Nat) :
    bpCFrobNormSq (matId n : Mat n n (ComplexPair R)) = natCast n := by
  apply ofReal_injective
  rw [← bp_matTrace_cAdjoint_mul_self, bp_cAdjoint_matId, matMul_id_left,
      matTrace_matId_bp, bp_ofReal_natCast]

theorem bpCFrobNormSq_matScale_ofReal {m n : Nat} (c : R) (A : Mat m n (ComplexPair R)) :
    bpCFrobNormSq (matScale (ofReal c) A) = (c * c) * bpCFrobNormSq A := by
  apply ofReal_injective
  rw [← bp_matTrace_cAdjoint_mul_self, bp_cAdjoint_matScale, conj_ofReal,
      matMul_scale_left, matMul_scale_right, matTrace_scale_bp, matTrace_scale_bp,
      bp_matTrace_cAdjoint_mul_self, ← ofReal_mul, ← ofReal_mul, mul_assoc]

theorem bpCFrobNormSq_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS (ComplexPair R)) (B : Mat mC nC (ComplexPair R)) :
    bpCFrobNormSq (matKron A B) = bpCFrobNormSq A * bpCFrobNormSq B := by
  apply ofReal_injective
  rw [← bp_matTrace_cAdjoint_mul_self, bp_cAdjoint_matKron, matKron_mul,
      matTrace_matKron, bp_matTrace_cAdjoint_mul_self, bp_matTrace_cAdjoint_mul_self, ← ofReal_mul]

/-- Exact complex Frobenius expansion `‖A - α I‖_F^2 = ‖A‖_F^2 - 2 α Re(Tr(A)) + α^2 n`. -/
theorem bpCFrobNormSq_sub_scalar_id {n : Nat} (A : Mat n n (ComplexPair R)) (α : R) :
    bpCFrobNormSq (matSub A (matScale (ofReal α) (matId n))) =
      bpCFrobNormSq A - natCast 2 * α * (matTrace A).re + (α * α) * natCast n := by
  have hId := bp_matTrace_cAdjoint_mul_self (matSub A (matScale (ofReal α) (matId n)))
  rw [bp_cAdjoint_matSub, bp_cAdjoint_matScale, conj_ofReal, bp_cAdjoint_matId,
      matMul_sub_left, matMul_sub_right, matMul_sub_right,
      matTrace_sub_bp, matTrace_sub_bp, matTrace_sub_bp,
      matMul_scale_right, matMul_scale_left, matMul_scale_left, matMul_scale_right,
      matMul_id_right, matMul_id_left, matMul_id_left,
      matTrace_scale_bp, matTrace_scale_bp, matTrace_scale_bp, matTrace_scale_bp,
      bp_matTrace_cAdjoint_mul_self, matTrace_matId_bp, bp_ofReal_natCast] at hId
  have hRe := congrArg ComplexPair.re hId
  have hTrAdj : (matTrace (cAdjoint A)).re = (matTrace A).re := by
    unfold matTrace cAdjoint
    rw [bp_re_finSum, bp_re_finSum]
    exact finSum_congr (fun i => rfl)
  simp only [ofReal_re, ofReal_im, sub_re, mul_re, hTrAdj] at hRe
  rw [← hRe, natCast_two_eq_one_add_one]
  poly_ring_r

theorem cPauli1_hermitian (a : Fin 4) :
    cAdjoint (cPauli1 (R := R) a) = cPauli1 a := by
  rcases a with ⟨av, ha⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (funext ⟨i, hi⟩ ⟨j, hj⟩;
     rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
     rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
     (ext <;> simp [cAdjoint, cPauli1, matId, pauliX2R, bpCPauliY2, pauliZ2R] <;> poly_ring_r))

theorem cPauliStrMat_zero (m : Nat) :
    cPauliStrMat (R := R) m 0 = matId (twoPow m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold cPauliStrMat; rw [splitIdx_zero_fourPow, ih]; exact matKron_id (twoPow m) 2

theorem cPauliStrMat_hermitian :
    ∀ (m : Nat) (p : Fin (fourPow m)),
      cAdjoint (cPauliStrMat (R := R) m p) = cPauliStrMat m p
  | 0, _ => bp_cAdjoint_matId 1
  | m + 1, p => by
    unfold cPauliStrMat
    rw [bp_cAdjoint_matKron, cPauliStrMat_hermitian m (splitIdx p).1, cPauli1_hermitian]

theorem cPauli1_orthogonality (a b : Fin 4) :
    matTrace (matMul (cAdjoint (cPauli1 (R := R) a)) (cPauli1 b)) =
      if a = b then natCast 2 else 0 := by
  rw [cPauli1_hermitian]
  unfold matTrace matMul
  simp only [bp_finSum2_cp]
  rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 ∨ bv = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.mk.injEq, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
      show (0 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide,
      show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
      show (2 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, cPauli1, matId, pauliX2R, bpCPauliY2, pauliZ2R,
      Fin.val_zero, Fin.val_one] <;>
    ((try rw [natCast_two_eq_one_add_one]); (ext <;> simp <;> poly_ring_r))

/-- Hermitian `m`-qubit complex Pauli trace orthogonality: `Tr(P_p† P_q) = 2^m δ_{p, q}`. -/
theorem cPauliStrMat_orthogonality (m : Nat) (p q : Fin (fourPow m)) :
    matTrace (matMul (cAdjoint (cPauliStrMat (R := R) m p)) (cPauliStrMat m q)) =
      if p = q then natCast (twoPow m) else 0 := by
  induction m with
  | zero =>
    have hpq : p = q := by
      apply Fin.ext; have hp1 : p.val < 1 := p.isLt; have hq1 : q.val < 1 := q.isLt; omega
    subst hpq; simp only [cPauliStrMat, ↓reduceIte]
    rw [bp_cAdjoint_matId, matMul_id_left, matTrace_matId_bp]
  | succ m ih =>
    unfold cPauliStrMat
    rw [bp_cAdjoint_matKron, matKron_mul, matTrace_matKron, ih, cPauli1_orthogonality]
    by_cases hp1 : (splitIdx p).1 = (splitIdx q).1
    · by_cases hp2 : (splitIdx p).2 = (splitIdx q).2
      · have hpq : p = q := by
          rw [← encodePair_splitIdx p, ← encodePair_splitIdx q]
          exact congrArg encodePair (Prod.ext hp1 hp2)
        simp only [hpq, ↓reduceIte, twoPow, natCast_mul]
      · have hpq : p ≠ q := fun h => hp2 (congrArg (fun x => (splitIdx x).2) h)
        simp [hp1, hp2, hpq, mul_zero]
    · have hpq : p ≠ q := fun h => hp1 (congrArg (fun x => (splitIdx x).1) h)
      simp [hp1, hpq, zero_mul]

/-- Denominator-free `m`-qubit complex Pauli Parseval identity over any `CommRingOps R`:
    `2^m * ‖A‖_F^2 = ∑_{P ∈ {I,X,Y,Z}^m} |Tr(P A)|^2`. -/
theorem bp_complex_pauli_parseval :
    ∀ (m : Nat) (A : Mat (twoPow m) (twoPow m) (ComplexPair R)),
      natCast (twoPow m) * bpCFrobNormSq A =
        finSum (fun p : Fin (fourPow m) => normSq (matTrace (matMul (cPauliStrMat m p) A)))
  | 0, A => by
    have htr : matTrace (matMul (cPauliStrMat 0 0) A) = A 0 0 := by
      change matTrace (matMul (matId 1) A) = A 0 0
      rw [matMul_id_left]; change 0 + A 0 0 = A 0 0; rw [zero_add]
    have hsum : finSum (fun p : Fin (fourPow 0) => normSq (matTrace (matMul (cPauliStrMat 0 p) A))) =
        normSq (A 0 0) := by
      change 0 + normSq (matTrace (matMul (cPauliStrMat 0 0) A)) = normSq (A 0 0)
      rw [zero_add, htr]
    have hfrob : bpCFrobNormSq A = normSq (A 0 0) := by
      change 0 + (0 + normSq (A 0 0)) = normSq (A 0 0); simp only [zero_add]
    rw [hsum, hfrob, show (natCast (twoPow 0) : R) = 1 from natCast_one, one_mul]
  | m + 1, A => by
    let A00 := matBlock2 A 0 0; let A01 := matBlock2 A 0 1
    let A10 := matBlock2 A 1 0; let A11 := matBlock2 A 1 1
    let DI := matAdd A00 A11; let DX := matAdd A01 A10
    let DY := matSub A01 A10; let DZ := matSub A00 A11
    have hInnerBlock : ∀ (P : Mat (twoPow m) (twoPow m) (ComplexPair R)) (a : Fin 4),
        matTrace (matMul (matKron P (cPauli1 a)) A) =
          match a.val with
          | 0 => matTrace (matMul P DI)
          | 1 => matTrace (matMul P DX)
          | 2 => (⟨0, 1⟩ : ComplexPair R) * matTrace (matMul P DY)
          | _ => matTrace (matMul P DZ) := by
      intro P a
      conv => lhs; unfold matTrace matMul
      rw [finSum_prod_encodePair,
          finSum_congr (fun i => finSum_congr (fun u => finSum_prod_encodePair _)),
          finSum_comm (f := fun i u => _)]
      have hSwap : ∀ u : Fin 2,
          finSum (fun i : Fin (twoPow m) => finSum (fun j : Fin (twoPow m) =>
            finSum (fun v : Fin 2 =>
              matKron P (cPauli1 a) (encodePair (i, u)) (encodePair (j, v)) *
                A (encodePair (j, v)) (encodePair (i, u))))) =
          finSum (fun v : Fin 2 => cPauli1 a u v * matTrace (matMul P (matBlock2 A v u))) := by
        intro u; rw [finSum_congr (fun i => finSum_comm _), finSum_comm]
        refine finSum_congr (fun v => ?_)
        unfold matTrace matMul; rw [← finSum_mul_left]
        refine finSum_congr (fun i => ?_); rw [← finSum_mul_left]
        exact finSum_congr (fun j => by simp only [matKron_encodePair, matBlock2]; poly_ring_r)
      rw [finSum_congr hSwap, bp_finSum2_cp, bp_finSum2_cp, bp_finSum2_cp]
      rcases a with ⟨av, ha⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl
      · simp only []; dsimp only [DI]; rw [matMul_add_right, matTrace_add_bp]
        change (1 * matTrace (matMul P A00) + 0 * matTrace (matMul P A10)) +
          (0 * matTrace (matMul P A01) + 1 * matTrace (matMul P A11)) = _
        poly_ring_r
      · simp only []; dsimp only [DX]; rw [matMul_add_right, matTrace_add_bp]
        change (0 * matTrace (matMul P A00) + 1 * matTrace (matMul P A10)) +
          (1 * matTrace (matMul P A01) + 0 * matTrace (matMul P A11)) = _
        poly_ring_r
      · simp only []; dsimp only [DY]; rw [matMul_sub_right, matTrace_sub_bp]
        change ((0 : ComplexPair R) * matTrace (matMul P A00) + (⟨0, -1⟩ : ComplexPair R) * matTrace (matMul P A10)) +
          ((⟨0, 1⟩ : ComplexPair R) * matTrace (matMul P A01) + (0 : ComplexPair R) * matTrace (matMul P A11)) = _
        ext <;> simp <;> poly_ring_r
      · simp only []; dsimp only [DZ]; rw [matMul_sub_right, matTrace_sub_bp]
        change (1 * matTrace (matMul P A00) + 0 * matTrace (matMul P A10)) +
          (0 * matTrace (matMul P A01) + (-1) * matTrace (matMul P A11)) = _
        poly_ring_r
    have hNormBlock : ∀ (p' : Fin (fourPow m)) (a : Fin 4),
        normSq (matTrace (matMul (cPauliStrMat (m + 1) (encodePair (p', a))) A)) =
          match a.val with
          | 0 => normSq (matTrace (matMul (cPauliStrMat m p') DI))
          | 1 => normSq (matTrace (matMul (cPauliStrMat m p') DX))
          | 2 => normSq (matTrace (matMul (cPauliStrMat m p') DY))
          | _ => normSq (matTrace (matMul (cPauliStrMat m p') DZ)) := by
      intro p' a
      change normSq (matTrace (matMul (matKron (cPauliStrMat m (splitIdx (encodePair (p', a))).1)
          (cPauli1 (splitIdx (encodePair (p', a))).2)) A)) = _
      rw [splitIdx_encodePair, hInnerBlock]
      rcases a with ⟨av, ha⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · simp only []
        rw [normSq_mul]
        have hi : normSq (⟨0, 1⟩ : ComplexPair R) = 1 := by simp only [normSq]; poly_ring_r
        rw [hi, one_mul]
      · rfl
    have hSumSplit :
        finSum (fun p : Fin (fourPow (m + 1)) => normSq (matTrace (matMul (cPauliStrMat (m + 1) p) A))) =
          ((finSum (fun p' : Fin (fourPow m) => normSq (matTrace (matMul (cPauliStrMat m p') DI))) +
            finSum (fun p' : Fin (fourPow m) => normSq (matTrace (matMul (cPauliStrMat m p') DX)))) +
           finSum (fun p' : Fin (fourPow m) => normSq (matTrace (matMul (cPauliStrMat m p') DY)))) +
          finSum (fun p' : Fin (fourPow m) => normSq (matTrace (matMul (cPauliStrMat m p') DZ))) := by
      rw [finSum_prod_encodePair,
          finSum_congr (fun p' => finSum_congr (fun a => hNormBlock p' a)),
          finSum_congr (fun p' => bp_finSum4_r _), finSum_add, finSum_add, finSum_add]
      rfl
    have hFrobSplit :
        natCast 2 * bpCFrobNormSq A =
          ((bpCFrobNormSq DI + bpCFrobNormSq DX) + bpCFrobNormSq DY) + bpCFrobNormSq DZ := by
      have hFrobA : bpCFrobNormSq A =
          (bpCFrobNormSq A00 + bpCFrobNormSq A01) + (bpCFrobNormSq A10 + bpCFrobNormSq A11) := by
        conv => lhs; unfold bpCFrobNormSq
        rw [finSum_prod_encodePair,
            finSum_congr (fun i => finSum_congr (fun u => finSum_prod_encodePair _)),
            finSum_comm (f := fun i u => _)]
        have hSw : ∀ u : Fin 2,
            finSum (fun i : Fin (twoPow m) => finSum (fun j : Fin (twoPow m) =>
              finSum (fun v : Fin 2 => normSq (A (encodePair (i, u)) (encodePair (j, v)))))) =
            finSum (fun v : Fin 2 => bpCFrobNormSq (matBlock2 A u v)) := by
          intro u; rw [finSum_congr (fun i => finSum_comm _), finSum_comm]; rfl
        rw [finSum_congr hSw, bp_finSum2_r, bp_finSum2_r, bp_finSum2_r]
      rw [hFrobA]; unfold bpCFrobNormSq
      rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
          ← finSum_mul_left]
      refine finSum_congr (fun i => ?_)
      rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
          ← finSum_mul_left]
      refine finSum_congr (fun j => ?_)
      dsimp only [DI, DX, DY, DZ, matAdd, matSub]
      simp only [normSq, add_re, add_im, sub_re, sub_im]
      rw [natCast_two_eq_one_add_one]; poly_ring_r
    rw [hSumSplit, ← bp_complex_pauli_parseval m DI, ← bp_complex_pauli_parseval m DX,
        ← bp_complex_pauli_parseval m DY, ← bp_complex_pauli_parseval m DZ]
    calc natCast (twoPow (m + 1)) * bpCFrobNormSq A
        = natCast (twoPow m) * (natCast 2 * bpCFrobNormSq A) := by
          change natCast (twoPow m * 2) * bpCFrobNormSq A = _
          rw [natCast_mul, mul_assoc]
      _ = _ := by rw [hFrobSplit]; poly_ring_r

private theorem depol1_cPauli1 (inv2 η : R) (h2 : inv2 + inv2 = 1) (a : Fin 4) :
    depol1 (ofReal inv2) (ofReal η) (cPauli1 a) =
      matScale (if a = 0 then 1 else ofReal (1 - η)) (cPauli1 a) := by
  have h2c : (ofReal inv2 : ComplexPair R) + ofReal inv2 = 1 := by
    rw [← ofReal_add, h2, ofReal_one]
  have h2i : (natCast 2 : ComplexPair R) * ofReal inv2 = 1 := natCast_two_mul_inv2 h2c
  have h1mc : (1 : ComplexPair R) - ofReal η = ofReal (1 - η) := by
    rw [← ofReal_one, ← ofReal_sub]
  rcases a with ⟨av, ha⟩
  rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [show (⟨0, ha⟩ : Fin 4) = 0 from rfl, ↓reduceIte]
    funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      simp only [depol1, matAdd, matScale, matTrace, bp_finSum2_cp, cPauli1, matId]
    · change (1 - ofReal η) * 1 + ofReal η * ofReal inv2 * (1 + 1) * 1 = 1 * 1
      calc (1 - ofReal η) * 1 + ofReal η * ofReal inv2 * (1 + 1) * 1
          = (1 - ofReal η) + ofReal η * (natCast 2 * ofReal inv2) := by
            rw [natCast_two_eq_one_add_one]; poly_ring_r
        _ = 1 * 1 := by rw [h2i]; poly_ring_r
    · change (1 - ofReal η) * 0 + ofReal η * ofReal inv2 * (1 + 1) * 0 = 1 * 0; poly_ring_r
    · change (1 - ofReal η) * 0 + ofReal η * ofReal inv2 * (1 + 1) * 0 = 1 * 0; poly_ring_r
    · change (1 - ofReal η) * 1 + ofReal η * ofReal inv2 * (1 + 1) * 1 = 1 * 1
      calc (1 - ofReal η) * 1 + ofReal η * ofReal inv2 * (1 + 1) * 1
          = (1 - ofReal η) + ofReal η * (natCast 2 * ofReal inv2) := by
            rw [natCast_two_eq_one_add_one]; poly_ring_r
        _ = 1 * 1 := by rw [h2i]; poly_ring_r
  · have hne : (⟨1, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte, ← h1mc]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, bp_finSum2_cp, cPauli1, pauliX2R, matId];
       change (1 - ofReal η) * _ + ofReal η * ofReal inv2 * (0 + 0) * _ = (1 - ofReal η) * _;
       poly_ring_r)
  · have hne : (⟨2, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (2 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte, ← h1mc]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, bp_finSum2_cp, cPauli1, bpCPauliY2, matId];
       change (1 - ofReal η) * _ + ofReal η * ofReal inv2 * (0 + 0) * _ = (1 - ofReal η) * _;
       poly_ring_r)
  · have hne : (⟨3, ha⟩ : Fin 4) ≠ 0 := Fin.ne_of_val_ne (show (3 : Nat) ≠ 0 by decide)
    simp only [hne, ↓reduceIte, ← h1mc]; funext ⟨i, hi⟩ ⟨j, hj⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      (simp only [depol1, matAdd, matScale, matTrace, bp_finSum2_cp, cPauli1, pauliZ2R, matId];
       change (1 - ofReal η) * _ + ofReal η * ofReal inv2 * (1 + (-1)) * _ = (1 - ofReal η) * _;
       poly_ring_r)

/-- **Complex Pauli Eigenoperator Contraction (`localDepol_cPauliStrMat`)**:
    Under `E_η^{⊗ m}`, every Hermitian complex Pauli string `P_p` scales by `(1 - η)^{w(P_p)}`. -/
theorem localDepol_cPauliStrMat (inv2 η : R) (h2 : inv2 + inv2 = 1) :
    ∀ (m : Nat) (p : Fin (fourPow m)),
      localDepol (ofReal inv2) (ofReal η) m (cPauliStrMat m p) =
        matScale (ofReal (ringPow (1 - η) (pauliStrWeight m p))) (cPauliStrMat m p)
  | 0, _ => by simp only [localDepol, pauliStrWeight, ringPow_zero, ofReal_one, matScale_one_bp]
  | m + 1, p => by
    unfold cPauliStrMat pauliStrWeight
    rw [localDepol_matKron, localDepol_cPauliStrMat inv2 η h2 m (splitIdx p).1,
        depol1_cPauli1 inv2 η h2 (splitIdx p).2, matKron_scale_left, matKron_scale_right,
        matScale_mul_bp]
    by_cases ha : (splitIdx p).2 = 0
    · simp only [ha, ↓reduceIte, Nat.add_zero, mul_one]
    · simp only [ha, ↓reduceIte, ringPow_succ, ofReal_mul]

private def bpCPauli1Sign (a : Fin 4) : ComplexPair R :=
  if a.val = 2 then -1 else 1

private def bpCPauliStrSign : (m : Nat) → Fin (fourPow m) → ComplexPair R
  | 0, _ => 1
  | m + 1, p => bpCPauliStrSign m (splitIdx p).1 * bpCPauli1Sign (splitIdx p).2

private theorem bpCPauliStrSign_sq :
    ∀ (m : Nat) (p : Fin (fourPow m)),
      bpCPauliStrSign (R := R) m p * bpCPauliStrSign m p = 1
  | 0, _ => one_mul 1
  | m + 1, p => by
    unfold bpCPauliStrSign
    have h1 : bpCPauli1Sign (R := R) (splitIdx p).2 * bpCPauli1Sign (splitIdx p).2 = 1 := by
      unfold bpCPauli1Sign
      by_cases h : ((splitIdx p).2).val = 2 <;> simp only [h, ↓reduceIte] <;> poly_ring_r
    have ih : (bpCPauliStrSign m (splitIdx p).1 : ComplexPair R) * bpCPauliStrSign m (splitIdx p).1 = 1 :=
      bpCPauliStrSign_sq m (splitIdx p).1
    have hAssoc :
        ((bpCPauliStrSign m (splitIdx p).1 : ComplexPair R) * bpCPauli1Sign (splitIdx p).2) *
          (bpCPauliStrSign m (splitIdx p).1 * bpCPauli1Sign (splitIdx p).2) =
        (bpCPauliStrSign m (splitIdx p).1 * bpCPauliStrSign m (splitIdx p).1) *
          (bpCPauli1Sign (splitIdx p).2 * bpCPauli1Sign (splitIdx p).2) := by
      poly_ring_r
    rw [hAssoc, ih, h1, one_mul]

private theorem transpose_cPauliStrMat :
    ∀ (m : Nat) (p : Fin (fourPow m)),
      transpose (cPauliStrMat (R := R) m p) = matScale (bpCPauliStrSign m p) (cPauliStrMat m p)
  | 0, _ => by
    change transpose (matId 1) = matScale 1 (matId 1)
    rw [transpose_matId, matScale_one_bp]
  | m + 1, p => by
    unfold cPauliStrMat bpCPauliStrSign
    have h1 : transpose (cPauli1 (R := R) (splitIdx p).2) =
        matScale (bpCPauli1Sign (splitIdx p).2) (cPauli1 (splitIdx p).2) := by
      rcases h : (splitIdx p).2 with ⟨av, ha⟩
      rcases (show av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (funext ⟨i, hi⟩ ⟨j, hj⟩;
         rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
         (ext <;> simp [transpose, bpCPauli1Sign, matScale, cPauli1, matId, pauliX2R, bpCPauliY2, pauliZ2R] <;>
          poly_ring_r))
    rw [transpose_matKron, transpose_cPauliStrMat m (splitIdx p).1, h1,
        matKron_scale_left, matKron_scale_right, matScale_mul_bp]

theorem matTrace_cPauliStrMat_localDepol (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (m : Nat) (A : Mat (twoPow m) (twoPow m) (ComplexPair R)) (p : Fin (fourPow m)) :
    matTrace (matMul (cPauliStrMat m p) (localDepol (ofReal inv2) (ofReal η) m A)) =
      ofReal (ringPow (1 - η) (pauliStrWeight m p)) * matTrace (matMul (cPauliStrMat m p) A) := by
  let s := bpCPauliStrSign (R := R) m p
  have hsq : s * s = 1 := bpCPauliStrSign_sq m p
  have hT : transpose (cPauliStrMat (R := R) m p) = matScale s (cPauliStrMat m p) :=
    transpose_cPauliStrMat m p
  have hL : s * matTrace (matMul (cPauliStrMat m p) (localDepol (ofReal inv2) (ofReal η) m A)) =
      matTrace (matMul (transpose (cPauliStrMat m p)) (localDepol (ofReal inv2) (ofReal η) m A)) := by
    rw [hT, matMul_scale_left, matTrace_scale_bp]
  have hR : matTrace (matMul (transpose (localDepol (ofReal inv2) (ofReal η) m (cPauliStrMat m p))) A) =
      ofReal (ringPow (1 - η) (pauliStrWeight m p)) * (s * matTrace (matMul (cPauliStrMat m p) A)) := by
    rw [localDepol_cPauliStrMat inv2 η h2 m p]
    have hTs : transpose (matScale (ofReal (ringPow (1 - η) (pauliStrWeight m p))) (cPauliStrMat m p)) =
        matScale (ofReal (ringPow (1 - η) (pauliStrWeight m p))) (transpose (cPauliStrMat m p)) := rfl
    rw [hTs, hT, matMul_scale_left, matMul_scale_left, matTrace_scale_bp, matTrace_scale_bp]
  calc matTrace (matMul (cPauliStrMat m p) (localDepol (ofReal inv2) (ofReal η) m A))
      = (s * s) * matTrace (matMul (cPauliStrMat m p) (localDepol (ofReal inv2) (ofReal η) m A)) := by
        rw [hsq, one_mul]
    _ = s * (s * matTrace (matMul (cPauliStrMat m p) (localDepol (ofReal inv2) (ofReal η) m A))) := by
        poly_ring_r
    _ = s * (ofReal (ringPow (1 - η) (pauliStrWeight m p)) * (s * matTrace (matMul (cPauliStrMat m p) A))) := by
        rw [hL, ← localDepol_selfAdjoint, hR]
    _ = ofReal (ringPow (1 - η) (pauliStrWeight m p)) * (s * s) * matTrace (matMul (cPauliStrMat m p) A) := by
        poly_ring_r
    _ = _ := by rw [hsq, mul_one]

theorem bpCNoisyCircuitState_add (inv2 η : R) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (A B : Mat (twoPow m) (twoPow m) (ComplexPair R)) :
    ∀ T : Nat, bpCNoisyCircuitState inv2 η m U (matAdd A B) T =
      matAdd (bpCNoisyCircuitState inv2 η m U A T) (bpCNoisyCircuitState inv2 η m U B T)
  | 0 => rfl
  | t + 1 => by
    simp only [bpCNoisyCircuitState, bpCNoisyCircuitState_add inv2 η m U A B t,
      matMul_add_right, matMul_add_left, localDepol_add]

theorem bpCNoisyCircuitState_scale (inv2 η : R) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (c : ComplexPair R) (A : Mat (twoPow m) (twoPow m) (ComplexPair R)) :
    ∀ T : Nat, bpCNoisyCircuitState inv2 η m U (matScale c A) T =
      matScale c (bpCNoisyCircuitState inv2 η m U A T)
  | 0 => rfl
  | t + 1 => by
    simp only [bpCNoisyCircuitState, bpCNoisyCircuitState_scale inv2 η m U c A t,
      matMul_scale_right, matMul_scale_left, localDepol_scale]

theorem bpCNoisyCircuitState_sub (inv2 η : R) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (A B : Mat (twoPow m) (twoPow m) (ComplexPair R)) (T : Nat) :
    bpCNoisyCircuitState inv2 η m U (matSub A B) T =
      matSub (bpCNoisyCircuitState inv2 η m U A T) (bpCNoisyCircuitState inv2 η m U B T) := by
  have hsub : ∀ (X Y : Mat (twoPow m) (twoPow m) (ComplexPair R)),
      matSub X Y = matAdd X (matScale (-1) Y) := by
    intro X Y; funext i j; simp only [matSub, matAdd, matScale]; poly_ring_r
  rw [hsub A B, bpCNoisyCircuitState_add, bpCNoisyCircuitState_scale, ← hsub]

theorem bpCNoisyCircuitState_matFinSum (inv2 η : R) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R)) (T : Nat) :
    ∀ {k : Nat} (F : Fin k → Mat (twoPow m) (twoPow m) (ComplexPair R)),
      bpCNoisyCircuitState inv2 η m U (matFinSum F) T =
        matFinSum (fun l => bpCNoisyCircuitState inv2 η m U (F l) T)
  | 0, F => by
    have hz : matFinSum F = matScale (0 : ComplexPair R) (matZero (twoPow m) (twoPow m)) := by
      funext i j; simp [matFinSum, finSum, matScale, matZero, zero_mul]
    rw [hz, bpCNoisyCircuitState_scale]; funext i j; simp [matScale, matFinSum, finSum, zero_mul]
  | k + 1, F => by
    have hsplit : matFinSum F = matAdd (matFinSum (fun l : Fin k => F l.castSucc)) (F (Fin.last k)) := rfl
    rw [hsplit, bpCNoisyCircuitState_add,
        bpCNoisyCircuitState_matFinSum inv2 η m U T (fun l : Fin k => F l.castSucc)]; rfl

theorem matTrace_bpCNoisyCircuitState (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t))
    (ρ0 : Mat (twoPow m) (twoPow m) (ComplexPair R)) :
    ∀ T : Nat, matTrace (bpCNoisyCircuitState inv2 η m U ρ0 T) = matTrace ρ0
  | 0 => rfl
  | t + 1 => by
    have h2c : (ofReal inv2 : ComplexPair R) + ofReal inv2 = 1 := by
      rw [← ofReal_add, h2, ofReal_one]
    simp only [bpCNoisyCircuitState]
    rw [matTrace_localDepol (ofReal inv2) (ofReal η) h2c m,
        matTrace_mul_comm, ← matMul_assoc, (hU t).1, matMul_id_left,
        matTrace_bpCNoisyCircuitState inv2 η h2 m U hU ρ0 t]

theorem bpCNoisyCircuitState_maxMixed (inv2 η : R) (h2 : inv2 + inv2 = 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t)) :
    ∀ T : Nat,
      bpCNoisyCircuitState inv2 η m U
        (matScale (ofReal (ringPow inv2 m)) (matId (twoPow m))) T =
        matScale (ofReal (ringPow inv2 m)) (matId (twoPow m))
  | 0 => rfl
  | t + 1 => by
    have h2c : (ofReal inv2 : ComplexPair R) + ofReal inv2 = 1 := by
      rw [← ofReal_add, h2, ofReal_one]
    simp only [bpCNoisyCircuitState]
    rw [bpCNoisyCircuitState_maxMixed inv2 η h2 m U hU t,
        matMul_scale_right, matMul_id_right, matMul_scale_left, (hU t).2,
        localDepol_scale, localDepol_matId (ofReal inv2) (ofReal η) h2c m]

end ComplexPauliAlgebra

section ComplexNoisyBQCLCollapse

open CommRingOps LinearOrderedCommRing ComplexPair

variable {R : Type} [LinearOrderedCommRing R]

/-- Hermitian complex matrix Cauchy-Schwarz inequality:
    if `cAdjoint M = M`, then `(Re Tr(M B))^2 ≤ ‖M‖_F^2 * ‖B‖_F^2`. -/
theorem bp_complex_hermitian_trace_mul_sq_le_frob {n : Nat}
    (M B : Mat n n (ComplexPair R)) (hM : cAdjoint M = M) :
    le (((matTrace (matMul M B)).re) * ((matTrace (matMul M B)).re))
       (bpCFrobNormSq M * bpCFrobNormSq B) := by
  let a : Fin ((n * n) * 2) → R := fun idx =>
    let ij := splitIdx (splitIdx idx).1
    if (splitIdx idx).2 = 0 then (M ij.1 ij.2).re else (M ij.1 ij.2).im
  let b : Fin ((n * n) * 2) → R := fun idx =>
    let ij := splitIdx (splitIdx idx).1
    if (splitIdx idx).2 = 0 then (B ij.1 ij.2).re else (B ij.1 ij.2).im
  have hFin2 : ∀ f : Fin 2 → R, finSum f = f 0 + f 1 := fun f => by
    change (0 + f 0) + f 1 = f 0 + f 1; rw [zero_add]
  have hAB : (matTrace (matMul M B)).re = finSum (fun idx => a idx * b idx) := by
    conv => lhs; rw [← hM]
    rw [bp_re_matTrace_cAdjoint_mul, finSum_prod_encodePair]
    rw [finSum_congr (fun pq => hFin2 _)]
    rw [finSum_prod_encodePair]
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    dsimp only [a, b]
    simp only [splitIdx_encodePair, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have hAA : bpCFrobNormSq M = finSum (fun idx => a idx * a idx) := by
    unfold bpCFrobNormSq
    rw [finSum_prod_encodePair, finSum_congr (fun pq => hFin2 _), finSum_prod_encodePair]
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    dsimp only [a, normSq]
    simp only [splitIdx_encodePair, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have hBB : bpCFrobNormSq B = finSum (fun idx => b idx * b idx) := by
    unfold bpCFrobNormSq
    rw [finSum_prod_encodePair, finSum_congr (fun pq => hFin2 _), finSum_prod_encodePair]
    refine finSum_congr (fun i => finSum_congr (fun j => ?_))
    dsimp only [b, normSq]
    simp only [splitIdx_encodePair, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rw [hAB, hAA, hBB]
  exact finSum_cauchy_schwarz a b

/-- Local 1-qubit depolarizing Frobenius contraction on traceless complex matrices:
    for `Tr(A) = 0` and `0 ≤ 1 - η ≤ 1`, `‖E_η^{⊗ m}(A)‖_F^2 ≤ (1 - η)^2 ‖A‖_F^2`. -/
theorem bp_complex_localDepol_frobenius_contraction (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (m : Nat)
    (A : Mat (twoPow m) (twoPow m) (ComplexPair R)) (hTr : matTrace A = 0) :
    le (bpCFrobNormSq (localDepol (ofReal inv2) (ofReal η) m A))
       (((1 - η) * (1 - η)) * bpCFrobNormSq A) := by
  apply le_of_mul_le_mul_pos_left_bp (natCast_pos_bp (twoPow_pos m))
  rw [bp_complex_pauli_parseval m (localDepol (ofReal inv2) (ofReal η) m A),
      mul_left_comm (natCast (twoPow m)) ((1 - η) * (1 - η)),
      bp_complex_pauli_parseval m A, ← finSum_mul_left ((1 - η) * (1 - η))]
  refine finSum_le_bp (fun p => ?_)
  rw [matTrace_cPauliStrMat_localDepol inv2 η h2 m A p, normSq_mul, normSq_ofReal]
  by_cases hp : p = 0
  · subst hp
    rw [cPauliStrMat_zero, matMul_id_left, hTr]
    have hn0 : normSq (0 : ComplexPair R) = 0 := by simp only [normSq, zero_re, zero_im]; poly_ring_r
    rw [hn0, mul_zero, mul_zero]; exact le_refl 0
  · have hw : 2 ≤ 2 * pauliStrWeight m p := by
      have h1 := pauliStrWeight_pos_of_ne_zero m p hp; omega
    have hpowEq : ringPow (1 - η) (pauliStrWeight m p) * ringPow (1 - η) (pauliStrWeight m p) =
        ringPow (1 - η) (2 * pauliStrWeight m p) := by
      rw [show 2 * pauliStrWeight m p = pauliStrWeight m p + pauliStrWeight m p by omega, ringPow_add]
    rw [hpowEq]
    have hpow : le (ringPow (1 - η) (2 * pauliStrWeight m p)) ((1 - η) * (1 - η)) := by
      rw [← show ringPow (1 - η) 2 = (1 - η) * (1 - η) by rw [ringPow_succ, ringPow_one]]
      exact ringPow_antitone h1m0 h1m1 hw
    have hNormNN : le 0 (normSq (matTrace (matMul (cPauliStrMat m p) A))) :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact mul_le_mul_of_nonneg_right_bp hpow hNormNN

/-- `T`-round complex-unitary Frobenius contraction on any traceless deviation `Δ_0`:
    `‖Δ_T‖_F^2 ≤ (1 - η)^{2T} ‖Δ_0‖_F^2`. -/
theorem bpCNoisyCircuitState_traceless_frob_bound (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (m : Nat)
    (U : Nat → Mat (twoPow m) (twoPow m) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t))
    (Δ0 : Mat (twoPow m) (twoPow m) (ComplexPair R)) (hTr0 : matTrace Δ0 = 0) :
    ∀ T : Nat,
      le (bpCFrobNormSq (bpCNoisyCircuitState inv2 η m U Δ0 T))
         (ringPow (1 - η) (2 * T) * bpCFrobNormSq Δ0)
  | 0 => by simp only [bpCNoisyCircuitState, Nat.mul_zero, ringPow_zero, one_mul]; exact le_refl _
  | t + 1 => by
    simp only [bpCNoisyCircuitState]
    let Δt := bpCNoisyCircuitState inv2 η m U Δ0 t
    have hTrConj : matTrace (matMul (matMul (U t) Δt) (cAdjoint (U t))) = 0 := by
      rw [matTrace_mul_comm, ← matMul_assoc, (hU t).1, matMul_id_left,
          matTrace_bpCNoisyCircuitState inv2 η h2 m U hU Δ0 t, hTr0]
    have hStep := bp_complex_localDepol_frobenius_contraction inv2 η h2 h1m0 h1m1 m
      (matMul (matMul (U t) Δt) (cAdjoint (U t))) hTrConj
    rw [bpCFrobNormSq_conj_unitary (U t) Δt (hU t)] at hStep
    have ih := bpCNoisyCircuitState_traceless_frob_bound inv2 η h2 h1m0 h1m1 m U hU Δ0 hTr0 t
    have hMul := mul_le_mul_of_nonneg_left_bp (mul_self_nonneg (1 - η)) ih
    have hPowEq : ((1 - η) * (1 - η)) * (ringPow (1 - η) (2 * t) * bpCFrobNormSq Δ0) =
        ringPow (1 - η) (2 * (t + 1)) * bpCFrobNormSq Δ0 := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, ringPow_add, ringPow_succ, ringPow_one]; poly_ring_r
    rw [hPowEq] at hMul; exact le_trans hStep hMul

/-- **Universal Arbitrary-Trace Complex `D_C`-Cancellation
    (`complex_unbalanced_noisy_bqcl_dc_cancellation`)**:
    For ANY Hermitian idempotent projector `P_acc` (`cAdjoint P_acc = P_acc`, `P_acc^2 = P_acc`) of
    arbitrary trace `r = Re(Tr(P_acc))`, and ANY complex unitary circuit `U_t`, starting from
    `ρ_0 = ρ_S ⊗ (I_{2^c} / 2^c)` (`Tr(ρ_S) = 1`, `‖ρ_S‖_F^2 ≤ 1`), the output acceptance
    probability `prAcc = Re(Tr(P_acc ρ_T))` contracts toward the input-independent baseline
    `μ = r / 2^{s+c} = r * inv2^{s+c}` with catalytic dimension `D_C = 2^c` cancelling identically:
      `4 * (prAcc - μ)^2 ≤ (2^s - 1) * (1 - η)^{2T}`. -/
theorem complex_unbalanced_noisy_bqcl_dc_cancellation (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (s c T : Nat)
    (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t))
    (ρS : Mat (twoPow s) (twoPow s) (ComplexPair R))
    (hTrS : matTrace ρS = 1) (hPurS : le (bpCFrobNormSq ρS) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hPHerm : cAdjoint P_acc = P_acc)
    (hPIdem : matMul P_acc P_acc = P_acc) :
    let ρ0 : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R) :=
      matCast (twoPow_add s c).symm
        (matKron ρS (matScale (ofReal (ringPow inv2 c)) (matId (twoPow c))))
    let ρT := bpCNoisyCircuitState inv2 η (s + c) U ρ0 T
    let prAcc := (matTrace (matMul P_acc ρT)).re
    let μ := (matTrace P_acc).re * ringPow inv2 (s + c)
    le (natCast 4 * ((prAcc - μ) * (prAcc - μ)))
       ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
  intro ρ0 ρT prAcc μ
  rw [← twoPow_eq s]
  let D := twoPow (s + c)
  let invD := ringPow inv2 (s + c)
  let ρmm : Mat D D (ComplexPair R) := matScale (ofReal invD) (matId D)
  let Δ0 : Mat D D (ComplexPair R) := matSub ρ0 ρmm
  let ΔT : Mat D D (ComplexPair R) := bpCNoisyCircuitState inv2 η (s + c) U Δ0 T
  let P0 : Mat D D (ComplexPair R) := matSub P_acc (matScale (ofReal μ) (matId D))
  have h2D : (natCast D : R) * invD = 1 := twoPow_mul_inv2Pow h2 (s + c)
  have h2C : (natCast (twoPow c) : R) * ringPow inv2 c = 1 := twoPow_mul_inv2Pow h2 c
  have hTrρ0 : matTrace ρ0 = 1 := by
    dsimp only [ρ0]
    rw [matTrace_matCast, matTrace_matKron, hTrS, one_mul, matTrace_scale_bp,
        matTrace_matId_bp, bp_ofReal_natCast, ← ofReal_mul, mul_comm, h2C, ofReal_one]
  have hTrρmm : matTrace ρmm = 1 := by
    dsimp only [ρmm]
    rw [matTrace_scale_bp, matTrace_matId_bp, bp_ofReal_natCast, ← ofReal_mul,
        mul_comm, h2D, ofReal_one]
  have hTrΔ0 : matTrace Δ0 = 0 := by
    dsimp only [Δ0]; rw [matTrace_sub_bp, hTrρ0, hTrρmm, sub_self]
  have hΔT_eq : ΔT = matSub ρT ρmm := by
    dsimp only [ΔT, Δ0, ρT]
    rw [bpCNoisyCircuitState_sub, bpCNoisyCircuitState_maxMixed inv2 η h2 (s + c) U hU T]
  have hTrΔT : matTrace ΔT = 0 := by
    rw [matTrace_bpCNoisyCircuitState inv2 η h2 (s + c) U hU Δ0 T, hTrΔ0]
  have hBiasEq : (matTrace (matMul P0 ΔT)).re = prAcc - μ := by
    dsimp only [P0]
    rw [matMul_sub_left, matTrace_sub_bp, matMul_scale_left, matMul_id_left,
        matTrace_scale_bp, hTrΔT, mul_zero, sub_zero, hΔT_eq, matMul_sub_right, matTrace_sub_bp]
    dsimp only [ρmm, prAcc, μ, invD]
    rw [matMul_scale_right, matMul_id_right, matTrace_scale_bp]
    simp only [sub_re, mul_re, ofReal_re, ofReal_im]
    poly_ring_r
  have hP0Herm : cAdjoint P0 = P0 := by
    dsimp only [P0]
    rw [bp_cAdjoint_matSub, hPHerm, bp_cAdjoint_matScale, conj_ofReal, bp_cAdjoint_matId]
  have hFrobP : bpCFrobNormSq P_acc = (matTrace P_acc).re := by
    have h := congrArg ComplexPair.re (bp_matTrace_cAdjoint_mul_self P_acc)
    rw [hPHerm, hPIdem] at h
    exact h.symm
  -- Arbitrary-trace variance bound: `4 * ‖P_0‖_F^2 = 4 r (D - r) / D ≤ D` via `(2r - D)^2 ≥ 0`.
  have h4FrobP0_le_D : le (natCast 4 * bpCFrobNormSq P0) (natCast D) := by
    let r := (matTrace P_acc).re
    have hEqP0 : natCast 4 * bpCFrobNormSq P0 =
        (natCast 4 * r * (natCast D - r)) * invD := by
      dsimp only [P0, μ, invD]
      rw [bpCFrobNormSq_sub_scalar_id, hFrobP]
      change natCast 4 * (r - natCast 2 * (r * invD) * r + ((r * invD) * (r * invD)) * natCast D) =
        (natCast 4 * r * (natCast D - r)) * invD
      have hrD : r = r * (natCast D * invD) := by rw [h2D, mul_one]
      have hSqD : ((r * invD) * (r * invD)) * natCast D = (r * r * invD) * (natCast D * invD) := by
        poly_ring_r
      rw [hSqD, h2D, mul_one]
      conv => lhs; arg 2; arg 1; arg 1; rw [hrD]
      rw [natCast_two_eq_one_add_one]; poly_ring_r
    have hQuadLe : le (natCast 4 * r * (natCast D - r)) (natCast D * natCast D) := by
      rw [le_iff_sub_nonneg_bp]
      have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      have hSq : natCast D * natCast D - natCast 4 * r * (natCast D - r) =
          (natCast 2 * r - natCast D) * (natCast 2 * r - natCast D) := by
        rw [h4, natCast_two_eq_one_add_one]; poly_ring_r
      rw [hSq]; exact mul_self_nonneg _
    rw [hEqP0]
    have hInvD_nn : le 0 invD := ringPow_nonneg (Or.inl (inv2_pos h2)) (s + c)
    have hMul := mul_le_mul_of_nonneg_right_bp hQuadLe hInvD_nn
    rwa [mul_assoc (natCast D) (natCast D) invD, h2D, mul_one] at hMul
  have hFrobρ0 : le (bpCFrobNormSq ρ0) (ringPow inv2 c) := by
    dsimp only [ρ0]
    rw [bpCFrobNormSq_matCast, bpCFrobNormSq_matKron, bpCFrobNormSq_matScale_ofReal,
        bpCFrobNormSq_matId,
        show ringPow inv2 c * ringPow inv2 c * natCast (twoPow c) =
          (natCast (twoPow c) * ringPow inv2 c) * ringPow inv2 c by poly_ring_r, h2C, one_mul]
    have hmul := mul_le_mul_of_nonneg_right_bp hPurS (ringPow_nonneg (Or.inl (inv2_pos h2)) c)
    rwa [one_mul] at hmul
  have hFrobΔ0 : le (bpCFrobNormSq Δ0) ((natCast (twoPow s) - 1) * invD) := by
    dsimp only [Δ0, ρmm, invD]
    rw [bpCFrobNormSq_sub_scalar_id, hTrρ0, one_re]
    have hSq : ringPow inv2 (s + c) * ringPow inv2 (s + c) * natCast D = ringPow inv2 (s + c) := by
      rw [show ringPow inv2 (s + c) * ringPow inv2 (s + c) * natCast D =
          (natCast D * ringPow inv2 (s + c)) * ringPow inv2 (s + c) by poly_ring_r, h2D, one_mul]
    rw [hSq, natCast_two_eq_one_add_one,
        show bpCFrobNormSq ρ0 - (1 + 1) * ringPow inv2 (s + c) * 1 + ringPow inv2 (s + c) =
          bpCFrobNormSq ρ0 - ringPow inv2 (s + c) by poly_ring_r,
        ringPow_add, sub_mul, one_mul,
        show (natCast (twoPow s) : R) * (ringPow inv2 s * ringPow inv2 c) =
          ((natCast (twoPow s) : R) * ringPow inv2 s) * ringPow inv2 c by poly_ring_r,
        twoPow_mul_inv2Pow h2 s, one_mul, le_iff_sub_nonneg_bp,
        show (ringPow inv2 c - ringPow inv2 s * ringPow inv2 c) -
            (bpCFrobNormSq ρ0 - ringPow inv2 s * ringPow inv2 c) =
          ringPow inv2 c - bpCFrobNormSq ρ0 by poly_ring_r]
    exact le_iff_sub_nonneg_bp.mp hFrobρ0
  have hCS := bp_complex_hermitian_trace_mul_sq_le_frob P0 ΔT hP0Herm
  rw [hBiasEq] at hCS
  have hFrobΔT_nn : le 0 (bpCFrobNormSq ΔT) :=
    finSum_nonneg (fun _ => finSum_nonneg (fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))
  have hFrobΔT := le_trans
    (bpCNoisyCircuitState_traceless_frob_bound inv2 η h2 h1m0 h1m1 (s + c) U hU Δ0 hTrΔ0 T)
    (mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m0 (2 * T)) hFrobΔ0)
  have hMul4 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 4) hCS
  rw [← mul_assoc (natCast 4) (bpCFrobNormSq P0) (bpCFrobNormSq ΔT)] at hMul4
  have hStep1 := le_trans hMul4 (mul_le_mul_of_nonneg_right_bp h4FrobP0_le_D hFrobΔT_nn)
  have hStep2 := le_trans hStep1 (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp D) hFrobΔT)
  have hCancel :
      natCast D * (ringPow (1 - η) (2 * T) * ((natCast (twoPow s) - 1) * invD)) =
      (natCast (twoPow s) - 1) * ringPow (1 - η) (2 * T) := by
    calc natCast D * (ringPow (1 - η) (2 * T) * ((natCast (twoPow s) - 1) * invD))
        = (natCast D * invD) * ((natCast (twoPow s) - 1) * ringPow (1 - η) (2 * T)) := by
          poly_ring_r
      _ = _ := by rw [h2D, one_mul]
  rwa [hCancel] at hStep2

/-- Balanced-projector specialization (`Re(Tr(P_acc)) = 2^{s+c} * inv2`, so `μ = inv2`):
    `4 * (prAcc - 1/2)^2 ≤ (2^s - 1) * (1 - η)^{2T}` for complex unitary circuits. -/
theorem complex_closed_box_noisy_bqcl_dc_cancellation (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (h1m0 : le 0 (1 - η)) (h1m1 : le (1 - η) 1) (s c T : Nat)
    (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t))
    (ρS : Mat (twoPow s) (twoPow s) (ComplexPair R))
    (hTrS : matTrace ρS = 1) (hPurS : le (bpCFrobNormSq ρS) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hPHerm : cAdjoint P_acc = P_acc)
    (hPIdem : matMul P_acc P_acc = P_acc)
    (hPBal : (matTrace P_acc).re = natCast (twoPow (s + c)) * inv2) :
    let ρ0 : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R) :=
      matCast (twoPow_add s c).symm
        (matKron ρS (matScale (ofReal (ringPow inv2 c)) (matId (twoPow c))))
    let ρT := bpCNoisyCircuitState inv2 η (s + c) U ρ0 T
    let prAcc := (matTrace (matMul P_acc ρT)).re
    le (natCast 4 * ((prAcc - inv2) * (prAcc - inv2)))
       ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
  have hGen := complex_unbalanced_noisy_bqcl_dc_cancellation inv2 η h2 h1m0 h1m1 s c T
    U hU ρS hTrS hPurS P_acc hPHerm hPIdem
  dsimp only at hGen ⊢
  have hμ : (matTrace P_acc).re * ringPow inv2 (s + c) = inv2 := by
    rw [hPBal, show (natCast (twoPow (s + c)) * inv2) * ringPow inv2 (s + c) =
        (natCast (twoPow (s + c)) * ringPow inv2 (s + c)) * inv2 by poly_ring_r,
        twoPow_mul_inv2Pow h2 (s + c), one_mul]
  rwa [hμ] at hGen

/-- Complex pure-to-mixed catalyst convexity pullback: uniform bounds over all pure basis catalysts
    `|τ⟩⟨τ|` transfer identically to the maximally mixed catalyst `I_{2^c} / 2^c`. -/
theorem complex_universal_pure_catalyst_implies_maximally_mixed (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (s c T : Nat) (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (ρS : Mat (twoPow s) (twoPow s) (ComplexPair R))
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R)) :
    let hDim : twoPow s * twoPow c = twoPow (s + c) := (twoPow_add s c).symm
    let prPure : Fin (twoPow c) → R := fun τ =>
      (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
        (matCast hDim (matKron ρS (projKet (stdKet τ)))) T))).re
    let prMix : R :=
      (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
        (matCast hDim (matKron ρS (matScale (ofReal (ringPow inv2 c)) (matId (twoPow c))))) T))).re
    prMix = ringPow inv2 c * finSum prPure ∧
    (∀ p_lo : R, (∀ τ : Fin (twoPow c), le p_lo (prPure τ)) → le p_lo prMix) ∧
    (∀ p_hi : R, (∀ τ : Fin (twoPow c), le (prPure τ) p_hi) → le prMix p_hi) := by
  intro hDim prPure prMix
  have hAvg : prMix = ringPow inv2 c * finSum prPure := by
    dsimp only [prMix, prPure]
    rw [matId_eq_sum_projKet (twoPow c), matKron_scale_right, matKron_matFinSum_right,
        matCast_matScale, matCast_matFinSum, bpCNoisyCircuitState_scale,
        bpCNoisyCircuitState_matFinSum, matMul_scale_right, matMul_matFinSum_right,
        matTrace_scale_bp, matTrace_matFinSum_bp]
    simp only [mul_re, ofReal_re, ofReal_im, bp_re_finSum]; poly_ring_r
  have h2C : (natCast (twoPow c) : R) * ringPow inv2 c = 1 := twoPow_mul_inv2Pow h2 c
  have hInvPos : le 0 (ringPow inv2 c) := ringPow_nonneg (Or.inl (inv2_pos h2)) c
  refine ⟨hAvg, fun p_lo hlo => ?_, fun p_hi hhi => ?_⟩
  · rw [hAvg]
    have hsum : le (natCast (twoPow c) * p_lo) (finSum prPure) := by
      rw [← finSum_const (twoPow c) p_lo]; exact finSum_le_bp hlo
    have hmul := mul_le_mul_of_nonneg_left_bp hInvPos hsum
    rwa [show ringPow inv2 c * (natCast (twoPow c) * p_lo) =
        (natCast (twoPow c) * ringPow inv2 c) * p_lo by poly_ring_r, h2C, one_mul] at hmul
  · rw [hAvg]
    have hsum : le (finSum prPure) (natCast (twoPow c) * p_hi) := by
      rw [← finSum_const (twoPow c) p_hi]; exact finSum_le_bp hhi
    have hmul := mul_le_mul_of_nonneg_left_bp hInvPos hsum
    rwa [show ringPow inv2 c * (natCast (twoPow c) * p_hi) =
        (natCast (twoPow c) * ringPow inv2 c) * p_hi by poly_ring_r, h2C, one_mul] at hmul

/-- **Full Complex-Unitary Closed-Box Noisy `BQCL` Depth Collapse
    (`complex_closed_box_noisy_bqcl_depth_collapse`)**:
    Any closed-box complex-unitary (`IsUnitaryMat (U t)`) noisy quantum catalytic circuit achieving
    `3 * Pr_acc ≥ 2` OR `3 * Pr_acc ≤ 1` on every pure basis catalyst `|τ⟩⟨τ|` under a balanced
    Hermitian projector `P_acc` satisfies:
      1. `1 ≤ 9 * (2^s - 1) * (1 - η)^{2T}` (independent of `c`).
      2. For every half-life block `B : Nat` with `1 ≤ 2 B η`, `T < B * (s + 4)` (`T = O((s + 1)/η)`). -/
theorem complex_closed_box_noisy_bqcl_depth_collapse (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (hη0 : le 0 η) (hη1 : le η 1) (s c T : Nat)
    (U : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hU : ∀ t, IsUnitaryMat (U t))
    (ρS : Mat (twoPow s) (twoPow s) (ComplexPair R))
    (hTrS : matTrace ρS = 1) (hPurS : le (bpCFrobNormSq ρS) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hPHerm : cAdjoint P_acc = P_acc)
    (hPIdem : matMul P_acc P_acc = P_acc)
    (hPBal : (matTrace P_acc).re = natCast (twoPow (s + c)) * inv2)
    (hBoundedErr :
      (∀ τ : Fin (twoPow c), le (natCast 2) (natCast 3 *
        (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
          (matCast (twoPow_add s c).symm (matKron ρS (projKet (stdKet τ)))) T))).re)) ∨
      (∀ τ : Fin (twoPow c), le (natCast 3 *
        (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
          (matCast (twoPow_add s c).symm (matKron ρS (projKet (stdKet τ)))) T))).re) 1)) :
    le 1 (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) ∧
    (∀ B : Nat, le 1 (natCast B * (natCast 2 * η)) → T < B * (s + 4)) := by
  have h1m0 : le 0 (1 - η) := le_iff_sub_nonneg_bp.mp hη1
  have h1m1 : le (1 - η) 1 := by
    rw [le_iff_sub_nonneg_bp, show 1 - (1 - η) = η by poly_ring_r]; exact hη0
  let hDim : twoPow s * twoPow c = twoPow (s + c) := (twoPow_add s c).symm
  let prMix : R := (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
    (matCast hDim (matKron ρS (matScale (ofReal (ringPow inv2 c)) (matId (twoPow c))))) T))).re
  have h2i : natCast 2 * inv2 = 1 := natCast_two_mul_inv2 h2
  have hPull := complex_universal_pure_catalyst_implies_maximally_mixed inv2 η h2 s c T U ρS P_acc
  have hGapSq : le 1 (natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2)))) := by
    have hKey : natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2))) =
        (natCast 2 * (natCast 3 * prMix) - natCast 3) * (natCast 2 * (natCast 3 * prMix) - natCast 3) := by
      have h6 : (natCast 2 : R) * (natCast 3 * inv2) = natCast 3 := by
        rw [show (natCast 2 : R) * (natCast 3 * inv2) = (natCast 2 * inv2) * natCast 3 by poly_ring_r, h2i, one_mul]
      have h36 : (natCast 9 : R) * natCast 4 = (natCast 2 * natCast 3) * (natCast 2 * natCast 3) := by
        rw [← natCast_mul, ← natCast_mul, ← natCast_mul]
      calc natCast 9 * (natCast 4 * ((prMix - inv2) * (prMix - inv2)))
          = (natCast 9 * natCast 4) * ((prMix - inv2) * (prMix - inv2)) := by poly_ring_r
        _ = (natCast 2 * (natCast 3 * prMix) - natCast 2 * (natCast 3 * inv2)) *
            (natCast 2 * (natCast 3 * prMix) - natCast 2 * (natCast 3 * inv2)) := by rw [h36]; poly_ring_r
        _ = _ := by rw [h6]
    rw [hKey]
    have hSqGe1 : ∀ x : R, le 1 x → le 1 (x * x) := fun x hx => by
      have h := le_trans (mul_le_mul_of_nonneg_left_bp (Or.inl zero_lt_one) hx)
        (mul_le_mul_of_nonneg_right_bp hx (le_trans (Or.inl zero_lt_one) hx))
      rwa [one_mul] at h
    rcases hBoundedErr with hYes | hNo
    · have hMixYes : le (natCast 2) (natCast 3 * prMix) := by
        dsimp only [prMix]; rw [hPull.1]
        have hsum : le (natCast (twoPow c) * natCast 2) (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
            (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
              (matCast hDim (matKron ρS (projKet (stdKet τ)))) T))).re)) := by
          rw [← finSum_const (twoPow c) (natCast 2), ← finSum_mul_left]; exact finSum_le_bp hYes
        have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
        rw [show ringPow inv2 c * (natCast (twoPow c) * natCast 2) =
            (natCast (twoPow c) * ringPow inv2 c) * natCast 2 by poly_ring_r,
            twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
        exact hmul
      apply hSqGe1
      have h4 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) hMixYes
      rw [← natCast_mul, le_iff_sub_nonneg_bp] at h4
      rw [le_iff_sub_nonneg_bp, show (natCast 2 * (natCast 3 * prMix) - natCast 3) - 1 =
          natCast 2 * (natCast 3 * prMix) - natCast 4 by
            change _ - (((0 + 1) + 1) + 1) - 1 = _ - ((((0 + 1) + 1) + 1) + 1); poly_ring_r]
      exact h4
    · have hMixNo : le (natCast 3 * prMix) 1 := by
        dsimp only [prMix]; rw [hPull.1]
        have hsum : le (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
            (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U
              (matCast hDim (matKron ρS (projKet (stdKet τ)))) T))).re)) (natCast (twoPow c) * 1) := by
          rw [← finSum_const (twoPow c) 1, ← finSum_mul_left]; exact finSum_le_bp hNo
        have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
        rw [show ringPow inv2 c * (natCast (twoPow c) * 1) =
            (natCast (twoPow c) * ringPow inv2 c) * 1 by poly_ring_r,
            twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
        exact hmul
      rw [show (natCast 2 * (natCast 3 * prMix) - natCast 3) * (natCast 2 * (natCast 3 * prMix) - natCast 3) =
          (natCast 3 - natCast 2 * (natCast 3 * prMix)) * (natCast 3 - natCast 2 * (natCast 3 * prMix)) by poly_ring_r]
      apply hSqGe1
      have h2le := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) hMixNo
      rw [mul_one, le_iff_sub_nonneg_bp] at h2le
      rw [le_iff_sub_nonneg_bp, show (natCast 3 - natCast 2 * (natCast 3 * prMix)) - 1 =
          natCast 2 - natCast 2 * (natCast 3 * prMix) by
            change (((0 + 1) + 1) + 1) - _ - 1 = ((0 + 1) + 1) - _; poly_ring_r]
      exact h2le
  have hGeom : le 1 (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
    have hMul9 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (R := R) 9)
      (complex_closed_box_noisy_bqcl_dc_cancellation inv2 η h2 h1m0 h1m1 s c T U hU
        ρS hTrS hPurS P_acc hPHerm hPIdem hPBal)
    rw [← mul_assoc (natCast 9 : R) (natCast (2 ^ s) - 1)] at hMul9
    exact le_trans hGapSq hMul9
  refine ⟨hGeom, fun B hB => ?_⟩
  rcases Nat.lt_or_ge T (B * (s + 4)) with hlt | hge
  · exact hlt
  · exfalso
    have hHalf : le (natCast 2 * ringPow (1 - η) (2 * B)) 1 := by
      have h2le : le (natCast 2) (1 + natCast (2 * B) * η) := by
        rw [natCast_two_eq_one_add_one, natCast_mul,
            show natCast 2 * natCast B * η = natCast B * (natCast 2 * η) by poly_ring_r]
        exact add_le_add_bp (le_refl 1) hB
      have hStep := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m0 (2 * B)) h2le
      rw [mul_comm (ringPow (1 - η) (2 * B)) (natCast 2)] at hStep
      exact le_trans hStep (bernoulli_decay_bound hη1 (2 * B))
    have hPowK : le (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * (B * (s + 4)))) 1 := by
      have h := ringPow_le_one (mul_nonneg (natCast_nonneg_bp 2) (ringPow_nonneg h1m0 (2 * B))) hHalf (s + 4)
      rwa [ringPow_mul_distrib, ← natCast_pow_eq_ringPow, ← ringPow_mul, Nat.mul_assoc] at h
    have hPowT : le (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * T)) 1 :=
      le_trans (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp _)
        (ringPow_antitone h1m0 h1m1 (Nat.mul_le_mul_left 2 hge))) hPowK
    have h9lt16 : (natCast 9 * (natCast (2 ^ s) - 1) : R) < natCast (2 ^ (s + 4)) := by
      have hltNat : 9 * (2 ^ s) < 2 ^ (s + 4) := by
        rw [Nat.pow_add]; have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
      have hltR : (natCast (9 * 2 ^ s) : R) < natCast (2 ^ (s + 4)) := natCast_lt_natCast_bp hltNat
      rw [natCast_mul] at hltR
      have hSubLt : (natCast 9 * (natCast (2 ^ s) - 1) : R) < natCast 9 * natCast (2 ^ s) := by
        rw [← sub_pos_iff, show (natCast 9 * natCast (2 ^ s) - natCast 9 * (natCast (2 ^ s) - 1) : R) =
            natCast 9 by poly_ring_r]; exact natCast_pos_bp (by decide)
      exact lt_trans hSubLt hltR
    have hSnn : le 0 (natCast 9 * (natCast (2 ^ s) - 1) : R) := by
      have h1le : le (1 : R) (natCast (2 ^ s)) := by
        rw [← natCast_one]; exact natCast_le_natCast_bp (Nat.pow_pos (by decide))
      exact mul_nonneg (natCast_nonneg_bp 9) (le_iff_sub_nonneg_bp.mp h1le)
    have hFinal : le (natCast (2 ^ (s + 4)) : R) (natCast 9 * (natCast (2 ^ s) - 1)) := by
      have hMul := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ (s + 4))) hGeom
      rw [mul_one, show natCast (2 ^ (s + 4)) * (natCast 9 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) =
          (natCast 9 * (natCast (2 ^ s) - 1)) * (natCast (2 ^ (s + 4)) * ringPow (1 - η) (2 * T)) by poly_ring_r] at hMul
      have hStep := mul_le_mul_of_nonneg_left_bp hSnn hPowT
      rw [mul_one] at hStep; exact le_trans hMul hStep
    exact lt_irrefl _ (lt_of_lt_of_le h9lt16 hFinal)

/-- **Arbitrary-Trace Unbalanced-Projector Complex Noisy `BQCL` Distinguishability Collapse
    (`complex_unbalanced_noisy_bqcl_distinguishability_collapse`)**:
    Eliminates the half-trace balanced-projector assumption `Tr(P_acc) = D/2` completely.
    For ANY Hermitian projector `P_acc` (`cAdjoint P_acc = P_acc`, `P_acc^2 = P_acc`) of arbitrary
    trace (even rank-1 `|0...0⟩⟨0...0|` or rank-`D - 1`), and ANY two complex unitary circuit
    families `(ρS_yes, U_yes)` and `(ρS_no, U_no)` (encoding a YES instance and a NO instance) such
    that on every pure basis catalyst `|τ⟩⟨τ|`, `3 * Pr_acc(YES, τ) ≥ 2` and `3 * Pr_acc(NO, τ) ≤ 1`:
      1. Both `Pr_mix(YES)` and `Pr_mix(NO)` contract toward the same input-independent baseline
         `μ = Re(Tr(P_acc)) * inv2^{s+c}`:
         `4 * (Pr_mix(YES) - μ)^2 ≤ (2^s - 1) * (1 - η)^{2T}` and
         `4 * (Pr_mix(NO)  - μ)^2 ≤ (2^s - 1) * (1 - η)^{2T}`.
      2. Consequently `1 ≤ 18 * (2^s - 1) * (1 - η)^{2T}` (independent of `c` and independent of
         `Tr(P_acc)`), forcing `T < B * (s + 5)` whenever `1 ≤ 2 B η`. -/
theorem complex_unbalanced_noisy_bqcl_distinguishability_collapse
    (inv2 η : R) (h2 : inv2 + inv2 = 1)
    (hη0 : le 0 η) (hη1 : le η 1) (s c T : Nat)
    (U_yes U_no : Nat → Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hU_yes : ∀ t, IsUnitaryMat (U_yes t))
    (hU_no : ∀ t, IsUnitaryMat (U_no t))
    (ρS_yes ρS_no : Mat (twoPow s) (twoPow s) (ComplexPair R))
    (hTrS_yes : matTrace ρS_yes = 1) (hPurS_yes : le (bpCFrobNormSq ρS_yes) 1)
    (hTrS_no : matTrace ρS_no = 1) (hPurS_no : le (bpCFrobNormSq ρS_no) 1)
    (P_acc : Mat (twoPow (s + c)) (twoPow (s + c)) (ComplexPair R))
    (hPHerm : cAdjoint P_acc = P_acc)
    (hPIdem : matMul P_acc P_acc = P_acc)
    (hYesPure : ∀ τ : Fin (twoPow c), le (natCast 2) (natCast 3 *
      (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_yes
        (matCast (twoPow_add s c).symm (matKron ρS_yes (projKet (stdKet τ)))) T))).re))
    (hNoPure : ∀ τ : Fin (twoPow c), le (natCast 3 *
      (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_no
        (matCast (twoPow_add s c).symm (matKron ρS_no (projKet (stdKet τ)))) T))).re) 1) :
    let hDim : twoPow s * twoPow c = twoPow (s + c) := (twoPow_add s c).symm
    let σCat := matScale (ofReal (ringPow inv2 c)) (matId (twoPow c))
    let prMixYes : R := (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_yes
      (matCast hDim (matKron ρS_yes σCat)) T))).re
    let prMixNo : R := (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_no
      (matCast hDim (matKron ρS_no σCat)) T))).re
    let μ : R := (matTrace P_acc).re * ringPow inv2 (s + c)
    le (natCast 4 * ((prMixYes - μ) * (prMixYes - μ)))
       ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) ∧
    le (natCast 4 * ((prMixNo - μ) * (prMixNo - μ)))
       ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) ∧
    le 1 (natCast 18 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) ∧
    (∀ B : Nat, le 1 (natCast B * (natCast 2 * η)) → T < B * (s + 5)) := by
  intro hDim σCat prMixYes prMixNo μ
  have h1m0 : le 0 (1 - η) := le_iff_sub_nonneg_bp.mp hη1
  have h1m1 : le (1 - η) 1 := by
    rw [le_iff_sub_nonneg_bp, show 1 - (1 - η) = η by poly_ring_r]; exact hη0
  have hBoundYes := complex_unbalanced_noisy_bqcl_dc_cancellation inv2 η h2 h1m0 h1m1 s c T
    U_yes hU_yes ρS_yes hTrS_yes hPurS_yes P_acc hPHerm hPIdem
  have hBoundNo := complex_unbalanced_noisy_bqcl_dc_cancellation inv2 η h2 h1m0 h1m1 s c T
    U_no hU_no ρS_no hTrS_no hPurS_no P_acc hPHerm hPIdem
  have hPullYes := complex_universal_pure_catalyst_implies_maximally_mixed
    inv2 η h2 s c T U_yes ρS_yes P_acc
  have hPullNo := complex_universal_pure_catalyst_implies_maximally_mixed
    inv2 η h2 s c T U_no ρS_no P_acc
  have hMixYes : le (natCast 2) (natCast 3 * prMixYes) := by
    dsimp only [prMixYes, σCat]; rw [hPullYes.1]
    have hsum : le (natCast (twoPow c) * natCast 2) (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
        (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_yes
          (matCast hDim (matKron ρS_yes (projKet (stdKet τ)))) T))).re)) := by
      rw [← finSum_const (twoPow c) (natCast 2), ← finSum_mul_left]; exact finSum_le_bp hYesPure
    have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
    rw [show ringPow inv2 c * (natCast (twoPow c) * natCast 2) =
        (natCast (twoPow c) * ringPow inv2 c) * natCast 2 by poly_ring_r,
        twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
    exact hmul
  have hMixNo : le (natCast 3 * prMixNo) 1 := by
    dsimp only [prMixNo, σCat]; rw [hPullNo.1]
    have hsum : le (natCast 3 * finSum (fun τ : Fin (twoPow c) =>
        (matTrace (matMul P_acc (bpCNoisyCircuitState inv2 η (s + c) U_no
          (matCast hDim (matKron ρS_no (projKet (stdKet τ)))) T))).re)) (natCast (twoPow c) * 1) := by
      rw [← finSum_const (twoPow c) 1, ← finSum_mul_left]; exact finSum_le_bp hNoPure
    have hmul := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl (inv2_pos h2)) c) hsum
    rw [show ringPow inv2 c * (natCast (twoPow c) * 1) =
        (natCast (twoPow c) * ringPow inv2 c) * 1 by poly_ring_r,
        twoPow_mul_inv2Pow h2 c, one_mul, mul_left_comm] at hmul
    exact hmul
  have hGap1 : le 1 (natCast 3 * (prMixYes - prMixNo)) := by
    rw [le_iff_sub_nonneg_bp] at hMixYes hMixNo ⊢
    have hSum := add_nonneg hMixYes hMixNo
    rwa [show (natCast 3 * prMixYes - natCast 2) + (1 - natCast 3 * prMixNo) =
        natCast 3 * (prMixYes - prMixNo) - 1 by
          change (_ - ((0 + 1) + 1)) + (1 - _) = _; poly_ring_r] at hSum
  have hGapSq : le 1 (natCast 9 * ((prMixYes - prMixNo) * (prMixYes - prMixNo))) := by
    have h1 := le_trans (mul_le_mul_of_nonneg_left_bp (Or.inl zero_lt_one) hGap1)
      (mul_le_mul_of_nonneg_right_bp hGap1 (le_trans (Or.inl zero_lt_one) hGap1))
    rw [one_mul] at h1
    have h9 : (natCast 3 * (prMixYes - prMixNo)) * (natCast 3 * (prMixYes - prMixNo)) =
        natCast 9 * ((prMixYes - prMixNo) * (prMixYes - prMixNo)) := by
      have h33 : (natCast 3 : R) * natCast 3 = natCast 9 := by rw [← natCast_mul]
      calc (natCast 3 * (prMixYes - prMixNo)) * (natCast 3 * (prMixYes - prMixNo))
          = (natCast 3 * natCast 3) * ((prMixYes - prMixNo) * (prMixYes - prMixNo)) := by poly_ring_r
        _ = _ := by rw [h33]
    rwa [h9] at h1
  -- Parallelogram bound `4 * (a - b)^2 ≤ 2 * (4 * (a - μ)^2 + 4 * (b - μ)^2)`
  -- (equivalently `(a - b)^2 ≤ 2*(a - μ)^2 + 2*(b - μ)^2`, cleared by factor 2).
  have hPara : le (natCast 2 * ((prMixYes - prMixNo) * (prMixYes - prMixNo)))
      (natCast 4 * ((prMixYes - μ) * (prMixYes - μ)) +
       natCast 4 * ((prMixNo - μ) * (prMixNo - μ))) := by
    rw [le_iff_sub_nonneg_bp]
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    have hId :
        (natCast 4 * ((prMixYes - μ) * (prMixYes - μ)) +
         natCast 4 * ((prMixNo - μ) * (prMixNo - μ))) -
        natCast 2 * ((prMixYes - prMixNo) * (prMixYes - prMixNo)) =
        natCast 2 * (((prMixYes - μ) + (prMixNo - μ)) * ((prMixYes - μ) + (prMixNo - μ))) := by
      rw [h4, natCast_two_eq_one_add_one]; poly_ring_r
    rw [hId]
    exact mul_nonneg (natCast_nonneg_bp 2) (mul_self_nonneg _)
  have h1le2s : le (1 : R) (natCast (2 ^ s)) := by
    rw [← natCast_one]; exact natCast_le_natCast_bp (Nat.pow_pos (by decide))
  have hX_nn : le 0 ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) :=
    mul_nonneg (le_iff_sub_nonneg_bp.mp h1le2s) (ringPow_nonneg h1m0 (2 * T))
  have hGeom18 : le 1 (natCast 18 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) := by
    have hSumBounds := add_le_add_bp hBoundYes hBoundNo
    have h2Diff := le_trans hPara hSumBounds
    have hMul9 := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 9) h2Diff
    have h2Gap := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 2) hGapSq
    rw [mul_one, show natCast 2 * (natCast 9 * ((prMixYes - prMixNo) * (prMixYes - prMixNo))) =
        natCast 9 * (natCast 2 * ((prMixYes - prMixNo) * (prMixYes - prMixNo))) by poly_ring_r] at h2Gap
    have hComb := le_trans h2Gap hMul9
    have hRhs :
        natCast 9 * (((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) +
                     ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T))) =
        natCast 18 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T) := by
      have h18 : (natCast 9 : R) * natCast 2 = natCast 18 := by rw [← natCast_mul]
      calc natCast 9 * (((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) +
                        ((natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)))
          = (natCast 9 * natCast 2) * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T) := by
            rw [natCast_two_eq_one_add_one]; poly_ring_r
        _ = _ := by rw [h18]
    rw [hRhs] at hComb
    have h1le2 : le (1 : R) (natCast 2) := by
      rw [← natCast_one]; exact natCast_le_natCast_bp (by decide)
    exact le_trans h1le2 hComb
  refine ⟨hBoundYes, hBoundNo, hGeom18, fun B hB => ?_⟩
  rcases Nat.lt_or_ge T (B * (s + 5)) with hlt | hge
  · exact hlt
  · exfalso
    have hHalf : le (natCast 2 * ringPow (1 - η) (2 * B)) 1 := by
      have h2le : le (natCast 2) (1 + natCast (2 * B) * η) := by
        rw [natCast_two_eq_one_add_one, natCast_mul,
            show natCast 2 * natCast B * η = natCast B * (natCast 2 * η) by poly_ring_r]
        exact add_le_add_bp (le_refl 1) hB
      have hStep := mul_le_mul_of_nonneg_left_bp (ringPow_nonneg h1m0 (2 * B)) h2le
      rw [mul_comm (ringPow (1 - η) (2 * B)) (natCast 2)] at hStep
      exact le_trans hStep (bernoulli_decay_bound hη1 (2 * B))
    have hPowK : le (natCast (2 ^ (s + 5)) * ringPow (1 - η) (2 * (B * (s + 5)))) 1 := by
      have h := ringPow_le_one (mul_nonneg (natCast_nonneg_bp 2) (ringPow_nonneg h1m0 (2 * B))) hHalf (s + 5)
      rwa [ringPow_mul_distrib, ← natCast_pow_eq_ringPow, ← ringPow_mul, Nat.mul_assoc] at h
    have hPowT : le (natCast (2 ^ (s + 5)) * ringPow (1 - η) (2 * T)) 1 :=
      le_trans (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp _)
        (ringPow_antitone h1m0 h1m1 (Nat.mul_le_mul_left 2 hge))) hPowK
    have h18lt32 : (natCast 18 * (natCast (2 ^ s) - 1) : R) < natCast (2 ^ (s + 5)) := by
      have hltNat : 18 * (2 ^ s) < 2 ^ (s + 5) := by
        rw [Nat.pow_add]; have hpos : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
      have hltR : (natCast (18 * 2 ^ s) : R) < natCast (2 ^ (s + 5)) := natCast_lt_natCast_bp hltNat
      rw [natCast_mul] at hltR
      have hSubLt : (natCast 18 * (natCast (2 ^ s) - 1) : R) < natCast 18 * natCast (2 ^ s) := by
        rw [← sub_pos_iff, show (natCast 18 * natCast (2 ^ s) - natCast 18 * (natCast (2 ^ s) - 1) : R) =
            natCast 18 by poly_ring_r]; exact natCast_pos_bp (by decide)
      exact lt_trans hSubLt hltR
    have hSnn : le 0 (natCast 18 * (natCast (2 ^ s) - 1) : R) :=
      mul_nonneg (natCast_nonneg_bp 18) (le_iff_sub_nonneg_bp.mp h1le2s)
    have hFinal : le (natCast (2 ^ (s + 5)) : R) (natCast 18 * (natCast (2 ^ s) - 1)) := by
      have hMul := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ (s + 5))) hGeom18
      rw [mul_one, show natCast (2 ^ (s + 5)) * (natCast 18 * (natCast (2 ^ s) - 1) * ringPow (1 - η) (2 * T)) =
          (natCast 18 * (natCast (2 ^ s) - 1)) * (natCast (2 ^ (s + 5)) * ringPow (1 - η) (2 * T)) by poly_ring_r] at hMul
      have hStep := mul_le_mul_of_nonneg_left_bp hSnn hPowT
      rw [mul_one] at hStep; exact le_trans hMul hStep
    exact lt_irrefl _ (lt_of_lt_of_le h18lt32 hFinal)

end ComplexNoisyBQCLCollapse

/-! ### Part 2: The 3-Rung Global vs. Local Gauss-Law Catalytic Rigidity Hierarchy -/

section Rung1AndRung2GlobalSymmetries

open CommRingOps

variable {R : Type} [CommRingOps R]

private theorem pauliX2R_symm_bp : transpose (pauliX2R (R := R)) = pauliX2R := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl

private theorem pauliX2R_sq_bp : matMul (pauliX2R (R := R)) pauliX2R = matId 2 := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [matMul, pauliX2R, matId, finSum2_eq]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change 0 * 0 + 1 * 1 = 1; poly_ring_r
  · change 0 * 1 + 1 * 0 = 0; poly_ring_r
  · change 1 * 0 + 0 * 1 = 0; poly_ring_r
  · change 1 * 1 + 0 * 0 = 1; poly_ring_r

private theorem pauliXZ_anticomm_bp :
    matMul (pauliX2R (R := R)) pauliZ2R = matNeg (matMul pauliZ2R pauliX2R) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [matMul, matNeg, pauliX2R, pauliZ2R, finSum2_eq]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · change 0 * 1 + 1 * 0 = -(1 * 0 + 0 * 1); poly_ring_r
  · change 0 * 0 + 1 * (-1) = -(1 * 1 + 0 * 0); poly_ring_r
  · change 1 * 1 + 0 * 0 = -(0 * 0 + (-1) * 1); poly_ring_r
  · change 1 * 0 + 0 * (-1) = -(0 * 1 + (-1) * 0); poly_ring_r

/-- **Theorem 2.1 (Rung 1 — Global `Z_2` Symmetry: UNLOCKED)**:
    Under global multiplicative `Z_2` symmetry `[W, Z_R ⊗ Z_C] = 0`, the orthogonal unitary
    `W = X_R ⊗ X_C` with catalyst `σ_C = (1/2) I_2` achieves **exact product catalysis**
    (`W (|0⟩⟨0| ⊗ σ_C) W^T = |1⟩⟨1| ⊗ σ_C`), flipping `⟨Z_R⟩` from `+1` to `-1` with zero error
    and zero entanglement. -/
theorem rung1_global_z2_product_catalysis_flips_parity (inv2 : R) (h2 : inv2 + inv2 = 1) :
    let W : Mat (2 * 2) (2 * 2) R := matKron pauliX2R pauliX2R
    let Ztot : Mat (2 * 2) (2 * 2) R := matKron pauliZ2R pauliZ2R
    let ρR0 : Mat 2 2 R := projKet (stdKet (0 : Fin 2))
    let ρR1 : Mat 2 2 R := projKet (stdKet (1 : Fin 2))
    let σC : Mat 2 2 R := matScale inv2 (matId 2)
    matMul (transpose W) W = matId (2 * 2) ∧
    matMul W (transpose W) = matId (2 * 2) ∧
    matMul W Ztot = matMul Ztot W ∧
    matTrace ρR0 = 1 ∧ matTrace σC = 1 ∧
    matMul (matMul W (matKron ρR0 σC)) (transpose W) = matKron ρR1 σC ∧
    matTrace (matMul pauliZ2R ρR0) = 1 ∧
    matTrace (matMul pauliZ2R ρR1) = -1 := by
  intro W Ztot ρR0 ρR1 σC
  have hWT : transpose W = W := by dsimp only [W]; rw [transpose_matKron, pauliX2R_symm_bp]
  have hWsq : matMul W W = matId (2 * 2) := by
    dsimp only [W]; rw [matKron_mul, pauliX2R_sq_bp, matKron_id]
  have hComm : matMul W Ztot = matMul Ztot W := by
    dsimp only [W, Ztot]; rw [matKron_mul, matKron_mul, pauliXZ_anticomm_bp]
    apply mat_prod_ext; intro i a j b; simp only [matKron_encodePair, matNeg]; poly_ring_r
  have hXρ0 : matMul (matMul (pauliX2R (R := R)) ρR0) pauliX2R = ρR1 := by
    funext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [matMul, pauliX2R, ρR0, ρR1, projKet, outerKet, stdKet, finSum2_eq]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change (0 * (1 * 1) + 1 * (0 * 1)) * 0 + (0 * (1 * 0) + 1 * (0 * 0)) * 1 = 0 * 0; poly_ring_r
    · change (0 * (1 * 1) + 1 * (0 * 1)) * 1 + (0 * (1 * 0) + 1 * (0 * 0)) * 0 = 0 * 1; poly_ring_r
    · change (1 * (1 * 1) + 0 * (0 * 1)) * 0 + (1 * (1 * 0) + 0 * (0 * 0)) * 1 = 1 * 0; poly_ring_r
    · change (1 * (1 * 1) + 0 * (0 * 1)) * 1 + (1 * (1 * 0) + 0 * (0 * 0)) * 0 = 1 * 1; poly_ring_r
  have hXσC : matMul (matMul (pauliX2R (R := R)) σC) pauliX2R = σC := by
    dsimp only [σC]
    rw [matMul_scale_right, matMul_id_right, matMul_scale_left, pauliX2R_sq_bp]
  refine ⟨by rw [hWT]; exact hWsq, by rw [hWT]; exact hWsq, hComm, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 + 1 * 1) + 0 * 0 = 1; poly_ring_r
  · dsimp only [σC]; rw [matTrace_scale_bp, matTrace_matId_bp, mul_comm, natCast_two_mul_inv2 h2]
  · rw [hWT]; dsimp only [W]; rw [matKron_mul, matKron_mul, hXρ0, hXσC]
  · change (0 + ((0 + 1 * (1 * 1)) + 0 * (0 * 1))) + ((0 + 0 * (1 * 0)) + (-1) * (0 * 0)) = 1; poly_ring_r
  · change (0 + ((0 + 1 * (0 * 0)) + 0 * (1 * 0))) + ((0 + 0 * (0 * 1)) + (-1) * (1 * 1)) = -1; poly_ring_r

/-- Rung 2 system charge `Q_R = diag(-1, 0, +1)` on 3 levels. -/
def rung2QR : Fin 3 → R := fun i => match i.val with | 0 => -1 | 1 => 0 | _ => 1

/-- Rung 2 catalyst charge `Q_C = diag(0, +1)` on 2 levels. -/
def rung2QC : Fin 2 → R := fun i => match i.val with | 0 => 0 | _ => 1

/-- Charge-conserving involution on `Fin 3 × Fin 2` (`encodePair` index in `Fin 6`):
    swaps `(0, 1) ↔ (1, 0)` (total charge `0`) and `(1, 1) ↔ (2, 0)` (total charge `+1`),
    fixing `(0, 0)` (`-1`) and `(2, 1)` (`+2`). -/
def rung2SwapFn (k : Fin (3 * 2)) : Fin (3 * 2) :=
  match k.val with
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => k

theorem rung2SwapFn_invol (k : Fin (3 * 2)) : rung2SwapFn (rung2SwapFn k) = k := by
  rcases k with ⟨kv, hkv⟩
  rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Explicit `6 × 6` charge-conserving permutation unitary `W_{U(1)}`. -/
def rung2W : Mat (3 * 2) (3 * 2) R :=
  fun r c => if rung2SwapFn c = r then 1 else 0

private theorem finSum3_eq (f : Fin 3 → R) : finSum f = (f 0 + f 1) + f 2 := by
  change ((0 + f 0) + f 1) + f 2 = _; rw [zero_add]

/-- **Theorem 2.2 (Rung 2 — Global `U(1)` Symmetry: FIRST-MOMENT LOCK only, SECOND MOMENT UNLOCKED)**:
    With `Q_R = diag(-1, 0, +1)`, `Q_C = diag(0, +1)`, `ρ_R = |q_R = 0⟩⟨q_R = 0|`, and
    `σ_C = (1/2) I_2`, the symmetric orthogonal charge-conserving unitary `W = rung2W` satisfies:
      1. `W^T W = W W^T = I_6` and `[W, Q_R ⊗ I_2 + I_3 ⊗ Q_C] = 0`.
      2. **Exact marginal restoration**: `Tr_R(W (ρ_R ⊗ σ_C) W^T) = σ_C`.
      3. **First moment locked**: `⟨Q_R⟩ = 0 → 0` (confirming Åberg's Theorem 2A).
      4. **Second moment UNLOCKED**: `⟨Q_R^2⟩` jumps strictly from **`0` to `1`**.
      5. **Genuine marginal entanglement/correlation**: `ρ'_(0,0) = 0 ≠ inv2^2 = (Tr_C(ρ') ⊗ σ_C)_(0,0)`. -/
theorem rung2_global_u1_marginal_catalysis_unlocks_second_moment (inv2 : R) (h2 : inv2 + inv2 = 1) :
    let QR : Mat 3 3 R := diagMat rung2QR
    let QC : Mat 2 2 R := diagMat rung2QC
    let Qtot : Mat (3 * 2) (3 * 2) R := additiveCharge QR QC
    let W : Mat (3 * 2) (3 * 2) R := rung2W
    let ρR : Mat 3 3 R := projKet (stdKet (1 : Fin 3))
    let σC : Mat 2 2 R := matScale inv2 (matId 2)
    let ρ' : Mat (3 * 2) (3 * 2) R := matMul (matMul W (matKron ρR σC)) (transpose W)
    let ρ'R : Mat 3 3 R := partialTraceCat ρ'
    let σ'C : Mat 2 2 R := partialTraceSys ρ'
    transpose W = W ∧
    matMul (transpose W) W = matId (3 * 2) ∧
    matMul W (transpose W) = matId (3 * 2) ∧
    matMul W Qtot = matMul Qtot W ∧
    σ'C = σC ∧
    matTrace (matMul QR ρR) = 0 ∧
    matTrace (matMul QR ρ'R) = 0 ∧
    matTrace (matMul (matMul QR QR) ρR) = 0 ∧
    matTrace (matMul (matMul QR QR) ρ'R) = 1 ∧
    ρ' (encodePair (0, 0)) (encodePair (0, 0)) = 0 ∧
    matKron ρ'R σC (encodePair (0, 0)) (encodePair (0, 0)) = inv2 * inv2 := by
  intro QR QC Qtot W ρR σC ρ' ρ'R σ'C
  have hWT : transpose W = W := by
    funext r c; simp only [W, transpose, rung2W]
    by_cases h : rung2SwapFn r = c
    · have h' : rung2SwapFn c = r := by rw [← h, rung2SwapFn_invol]
      simp [h, h']
    · have h' : rung2SwapFn c ≠ r := fun heq => h (by rw [← heq, rung2SwapFn_invol])
      simp [h, h']
  have hWsq : matMul W W = matId (3 * 2) := by
    funext r c; simp only [matMul, W, rung2W, matId]
    rw [finSum_eq_single (rung2SwapFn c) (fun k hne => by
      have : rung2SwapFn c ≠ k := fun heq => hne heq.symm
      simp [this, mul_zero])]
    simp only [↓reduceIte, rung2SwapFn_invol, mul_one]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Ne.symm hrc]
  have hQtotDiag : ∀ a b : Fin (3 * 2), Qtot a b =
      if a = b then rung2QR (splitIdx a).1 + rung2QC (splitIdx a).2 else 0 := by
    intro a b
    rw [← encodePair_splitIdx a, ← encodePair_splitIdx b]
    rcases splitIdx a with ⟨ra, ca⟩; rcases splitIdx b with ⟨rb, cb⟩
    simp only [Qtot, additiveCharge, matAdd, matKron_encodePair, QR, QC, diagMat, matId, splitIdx_encodePair]
    by_cases hr : ra = rb
    · subst hr; by_cases hc : ca = cb
      · subst hc; simp [mul_one, one_mul]
      · simp [hc, show encodePair (ra, ca) ≠ encodePair (ra, cb) from
          fun h => hc (congrArg Prod.snd (encodePair_inj h)), mul_zero, add_zero]
    · simp [hr, show encodePair (ra, ca) ≠ encodePair (rb, cb) from
        fun h => hr (congrArg Prod.fst (encodePair_inj h)), zero_mul, add_zero]
  have hSwapCharge : ∀ k : Fin (3 * 2),
      rung2QR (R := R) (splitIdx (rung2SwapFn k)).1 + rung2QC (splitIdx (rung2SwapFn k)).2 =
        rung2QR (splitIdx k).1 + rung2QC (splitIdx k).2 := by
    intro k; rw [← encodePair_splitIdx k]
    rcases splitIdx k with ⟨⟨rv, hrv⟩, ⟨cv, hcv⟩⟩
    rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show cv = 0 ∨ cv = 1 by omega) with rfl | rfl
    · rfl
    · rw [show rung2SwapFn (encodePair (⟨0, hrv⟩, ⟨1, hcv⟩)) = encodePair ((1 : Fin 3), (0 : Fin 2)) from rfl,
          splitIdx_encodePair, splitIdx_encodePair]
      change (0 : R) + 0 = (-1 : R) + 1; poly_ring_r
    · rw [show rung2SwapFn (encodePair (⟨1, hrv⟩, ⟨0, hcv⟩)) = encodePair ((0 : Fin 3), (1 : Fin 2)) from rfl,
          splitIdx_encodePair, splitIdx_encodePair]
      change (-1 : R) + 1 = (0 : R) + 0; poly_ring_r
    · rw [show rung2SwapFn (encodePair (⟨1, hrv⟩, ⟨1, hcv⟩)) = encodePair ((2 : Fin 3), (0 : Fin 2)) from rfl,
          splitIdx_encodePair, splitIdx_encodePair]
      change (1 : R) + 0 = (0 : R) + 1; poly_ring_r
    · rw [show rung2SwapFn (encodePair (⟨2, hrv⟩, ⟨0, hcv⟩)) = encodePair ((1 : Fin 3), (1 : Fin 2)) from rfl,
          splitIdx_encodePair, splitIdx_encodePair]
      change (0 : R) + 1 = (1 : R) + 0; poly_ring_r
    · rfl
  have hComm : matMul W Qtot = matMul Qtot W := by
    funext r c; simp only [matMul]
    rw [finSum_eq_single c (fun k hne => by rw [hQtotDiag]; simp [hne, mul_zero])]
    rw [finSum_eq_single r (fun k hne => by rw [hQtotDiag]; simp [Ne.symm hne, zero_mul])]
    rw [hQtotDiag c c, hQtotDiag r r]; simp only [↓reduceIte, W, rung2W]
    by_cases h : rung2SwapFn c = r
    · subst h; rw [hSwapCharge c]; simp [one_mul, mul_one]
    · simp [h, zero_mul, mul_zero]
  have hρ'Entry : ∀ r c : Fin (3 * 2),
      ρ' r c = if r = c ∧ (r.val = 1 ∨ r.val = 4) then inv2 else 0 := by
    have hKronVal : ∀ a b : Fin (3 * 2),
        matKron ρR σC a b = if a = b ∧ (a.val = 2 ∨ a.val = 3) then inv2 else 0 := by
      intro a b
      rw [← encodePair_splitIdx a, ← encodePair_splitIdx b, matKron_encodePair]
      rcases splitIdx a with ⟨ra, ca⟩; rcases splitIdx b with ⟨rb, cb⟩
      simp only [ρR, σC, projKet, outerKet, stdKet, matScale, matId]
      by_cases hra : ra = 1
      · subst hra; by_cases hrb : rb = 1
        · subst hrb; by_cases hca : ca = cb
          · subst hca
            have h23 : (encodePair ((1 : Fin 3), ca)).val = 2 ∨ (encodePair ((1 : Fin 3), ca)).val = 3 := by
              change 1 * 2 + ca.val = 2 ∨ 1 * 2 + ca.val = 3; have := ca.isLt; omega
            simp only [↓reduceIte, h23, and_self]; poly_ring_r
          · have hne : encodePair ((1 : Fin 3), ca) ≠ encodePair ((1 : Fin 3), cb) :=
              fun h => hca (congrArg Prod.snd (encodePair_inj h))
            simp only [hca, hne, ↓reduceIte, false_and]; poly_ring_r
        · have hne : encodePair ((1 : Fin 3), ca) ≠ encodePair (rb, cb) :=
            fun h => hrb (congrArg Prod.fst (encodePair_inj h)).symm
          simp only [hrb, hne, ↓reduceIte, false_and]; poly_ring_r
      · have hnot23 : ¬ ((encodePair (ra, ca)).val = 2 ∨ (encodePair (ra, ca)).val = 3) := by
          change ¬ (ra.val * 2 + ca.val = 2 ∨ ra.val * 2 + ca.val = 3)
          have hrv : ra.val ≠ 1 := fun h => hra (Fin.ext h)
          have := ca.isLt; omega
        simp only [hra, hnot23, ↓reduceIte, and_false]; poly_ring_r
    intro r c; dsimp only [ρ']; rw [hWT]; simp only [matMul, W, rung2W]
    rw [finSum_eq_single (rung2SwapFn c) (fun k hne => by
      have hne' : rung2SwapFn c ≠ k := fun h => hne h.symm
      simp [hne', mul_zero])]
    rw [finSum_eq_single (rung2SwapFn r) (fun k hne => by
      have : rung2SwapFn k ≠ r := fun h => hne (by rw [← h, rung2SwapFn_invol])
      simp [this, zero_mul])]
    simp only [rung2SwapFn_invol, ↓reduceIte, one_mul, mul_one, hKronVal]
    rcases r with ⟨rv, hrv⟩; rcases c with ⟨cv, hcv⟩
    rcases (show rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases (show cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 ∨ cv = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hRestore : σ'C = σC := by
    funext ⟨a, ha⟩ ⟨b, hb⟩; dsimp only [σ'C, partialTraceSys]
    rw [finSum3_eq]
    simp only [hρ'Entry, σC, matScale, matId]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · change (0 + 0) + inv2 = inv2 * 1; poly_ring_r
    · change (0 + 0) + 0 = inv2 * 0; poly_ring_r
    · change (0 + 0) + 0 = inv2 * 0; poly_ring_r
    · change (inv2 + 0) + 0 = inv2 * 1; poly_ring_r
  have hρ'REntry : ∀ i j : Fin 3, ρ'R i j = if i = j ∧ (i.val = 0 ∨ i.val = 2) then inv2 else 0 := by
    intro ⟨iv, hi⟩ ⟨jv, hj⟩; dsimp only [ρ'R, partialTraceCat]; rw [finSum2_eq]
    simp only [hρ'Entry]
    rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 by omega) with rfl | rfl | rfl
    · change 0 + inv2 = inv2; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change 0 + 0 = 0; poly_ring_r
    · change inv2 + 0 = inv2; poly_ring_r
  have hDiagTr : ∀ (d : Fin 3 → R) (M : Mat 3 3 R),
      matTrace (matMul (diagMat d) M) = d 0 * M 0 0 + d 1 * M 1 1 + d 2 * M 2 2 := by
    intro d M; unfold matTrace matMul diagMat; rw [finSum3_eq]
    have h0 : finSum (fun l : Fin 3 => (if (0 : Fin 3) = l then d 0 else 0) * M l 0) = d 0 * M 0 0 := by
      rw [finSum_eq_single (0 : Fin 3) (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp
    have h1 : finSum (fun l : Fin 3 => (if (1 : Fin 3) = l then d 1 else 0) * M l 1) = d 1 * M 1 1 := by
      rw [finSum_eq_single (1 : Fin 3) (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp
    have h2' : finSum (fun l : Fin 3 => (if (2 : Fin 3) = l then d 2 else 0) * M l 2) = d 2 * M 2 2 := by
      rw [finSum_eq_single (2 : Fin 3) (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp
    rw [h0, h1, h2']
  have hQRsq : matMul QR QR = diagMat (fun i => rung2QR i * rung2QR i) := by
    funext i j; simp only [QR, matMul, diagMat]
    rw [finSum_eq_single i (fun l hne => by simp [Ne.symm hne, zero_mul])]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, mul_zero]
  refine ⟨hWT, by rw [hWT]; exact hWsq, by rw [hWT]; exact hWsq, hComm, hRestore, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [QR]; rw [hDiagTr]
    change ((-1) * (0 * 0) + 0 * (1 * 1)) + 1 * (0 * 0) = 0; poly_ring_r
  · dsimp only [QR]; rw [hDiagTr, hρ'REntry, hρ'REntry, hρ'REntry]
    change ((-1) * inv2 + 0 * 0) + 1 * inv2 = 0; poly_ring_r
  · rw [hQRsq, hDiagTr]
    change (((-1) * (-1)) * (0 * 0) + (0 * 0) * (1 * 1)) + (1 * 1) * (0 * 0) = 0; poly_ring_r
  · rw [hQRsq, hDiagTr, hρ'REntry, hρ'REntry, hρ'REntry]
    change (((-1) * (-1)) * inv2 + (0 * 0) * 0) + (1 * 1) * inv2 = 1
    calc (((-1) * (-1)) * inv2 + (0 * 0) * 0) + (1 * 1) * inv2 = inv2 + inv2 := by poly_ring_r
      _ = 1 := h2
  · rw [hρ'Entry]; rfl
  · rw [matKron_encodePair, hρ'REntry]
    change (if (0 : Fin 3) = 0 ∧ (0 = 0 ∨ 0 = 2) then inv2 else 0) * (inv2 * 1) = inv2 * inv2
    simp only [↓reduceIte, true_or, and_self]; poly_ring_r

end Rung1AndRung2GlobalSymmetries

/-! #### Part 2B: Arbitrary Finite Graph Discrete Divergence Theorems (`U(1)` and `Z_2` Gauss's Law) -/

/-- An arbitrary finite oriented graph `G = (V, E)` with `V` vertices and `E` directed links. -/
structure LatticeGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

/-- Oriented `U(1)` vertex-edge incidence `I(v, e) ∈ {-1, 0, +1}`: outgoing (`+1`) minus incoming (`-1`).
    Self-loops (`src e = dst e = v`) automatically contribute `1 - 1 = 0`. -/
def edgeIncidence {V E : Nat} (G : LatticeGraph V E) (v : Fin V) (e : Fin E) : Int :=
  (if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0)

/-- Discrete `U(1)` electric divergence `(∇_v · E) = ∑_e I(v, e) E_e` at vertex `v`. -/
def u1Div {V E : Nat} (G : LatticeGraph V E) (flux : Fin E → Int) (v : Fin V) : Int :=
  finSum (fun e : Fin E => edgeIncidence G v e * flux e)

/-- Local `U(1)` Gauss's law at vertex `v`: `∇_v · E = q_v`. -/
def u1GaussAt {V E : Nat} (G : LatticeGraph V E) (q : Fin V → Int) (flux : Fin E → Int) (v : Fin V) : Prop :=
  u1Div G flux v = q v

/-- Total `U(1)` charge inside region `R = {v | inR v = true}`: `Q_R = ∑_{v ∈ R} q_v`. -/
def u1RegionCharge {V : Nat} (inR : Fin V → Bool) (q : Fin V → Int) : Int :=
  finSum (fun v : Fin V => if inR v then q v else 0)

/-- Oriented boundary crossing sign of edge `e` across `∂R`:
    `+1` if `e` exits `R`, `-1` if `e` enters `R`, `0` if both endpoints lie on the same side. -/
def boundarySign {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool) (e : Fin E) : Int :=
  (if inR (G.src e) then 1 else 0) - (if inR (G.dst e) then 1 else 0)

theorem boundarySign_eq_zero_of_same_side {V E : Nat} (G : LatticeGraph V E)
    (inR : Fin V → Bool) (e : Fin E) (hsame : inR (G.src e) = inR (G.dst e)) :
    boundarySign G inR e = 0 := by
  unfold boundarySign; rw [hsame]; omega

/-- Total oriented `U(1)` electric flux exiting `∂R`: `Φ_{∂R} = ∑_{e ∈ ∂R} sign_{∂R}(e) E_e`. -/
def u1BoundaryFlux {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool) (flux : Fin E → Int) : Int :=
  finSum (fun e : Fin E => boundarySign G inR e * flux e)

/-- **Discrete `U(1)` Divergence Theorem (`gauss_law_region_sum_eq_boundary_flux`)**:
    On any finite graph `G : LatticeGraph V E`, any region `inR : Fin V → Bool`, any integer
    charges `q : Fin V → Int`, and any link fluxes `flux : Fin E → Int`, if local Gauss's law
    `∇_v · E = q_v` holds at every vertex `v ∈ R`, then **interior links cancel identically**:
      `Q_R = ∑_{v ∈ R} q_v = ∑_{e ∈ ∂R} sign_{∂R}(e) E_e = Φ_{∂R}`. -/
theorem gauss_law_region_sum_eq_boundary_flux {V E : Nat} (G : LatticeGraph V E)
    (inR : Fin V → Bool) (q : Fin V → Int) (flux : Fin E → Int)
    (hGauss : ∀ v : Fin V, inR v = true → u1GaussAt G q flux v) :
    u1RegionCharge inR q = u1BoundaryFlux G inR flux := by
  unfold u1RegionCharge u1BoundaryFlux
  have hSubst : ∀ v : Fin V,
      (if inR v then q v else 0) =
        finSum (fun e : Fin E => (if inR v then edgeIncidence G v e else 0) * flux e) := by
    intro v
    cases hR : inR v
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      exact (finSum_zero (R := Int)).symm
    · simp only [↓reduceIte]; exact (hGauss v hR).symm
  rw [finSum_congr hSubst, finSum_comm]
  refine finSum_congr (fun e => ?_)
  rw [finSum_mul_right]
  congr 1
  have hSplit : ∀ v : Fin V,
      (if inR v then edgeIncidence G v e else 0) =
        (if G.src e = v then (if inR v then 1 else 0) else 0) -
        (if G.dst e = v then (if inR v then 1 else 0) else 0) := by
    intro v; unfold edgeIncidence
    cases hR : inR v <;> by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v <;> simp [hs, hd]
  rw [finSum_congr hSplit, finSum_sub]
  have hSrc : finSum (fun v : Fin V => if G.src e = v then (if inR v then (1 : Int) else 0) else 0) =
      if inR (G.src e) then 1 else 0 := by
    rw [finSum_eq_single (G.src e) (fun v hne => by simp [Ne.symm hne])]; simp
  have hDst : finSum (fun v : Fin V => if G.dst e = v then (if inR v then (1 : Int) else 0) else 0) =
      if inR (G.dst e) then 1 else 0 := by
    rw [finSum_eq_single (G.dst e) (fun v hne => by simp [Ne.symm hne])]; simp
  rw [hSrc, hDst]; rfl

/-- Closed-manifold `U(1)` global neutrality: if Gauss's law holds at every vertex, `∑_v q_v = 0`
    and `Q_R = -Q_{R̄}` identically. -/
theorem u1_closed_graph_total_charge_zero {V E : Nat} (G : LatticeGraph V E)
    (q : Fin V → Int) (flux : Fin E → Int) (hGauss : ∀ v : Fin V, u1GaussAt G q flux v) :
    finSum q = 0 ∧
    ∀ inR : Fin V → Bool, u1RegionCharge inR q = - u1RegionCharge (fun v => !inR v) q := by
  have hTot : finSum q = 0 := by
    have h1 := gauss_law_region_sum_eq_boundary_flux G (fun _ => true) q flux (fun v _ => hGauss v)
    have hL : u1RegionCharge (fun _ => true) q = finSum q :=
      finSum_congr (fun v => by simp)
    have hR : u1BoundaryFlux G (fun _ => true) flux = 0 :=
      finSum_eq_zero (fun e => by rw [boundarySign_eq_zero_of_same_side G _ e rfl]; omega)
    rwa [hL, hR] at h1
  refine ⟨hTot, fun inR => ?_⟩
  have hPart : u1RegionCharge inR q + u1RegionCharge (fun v => !inR v) q = finSum q := by
    unfold u1RegionCharge; rw [← finSum_add]
    refine finSum_congr (fun v => ?_)
    cases h : inR v <;> simp [h]
  omega

/-- Structural `Bool` XOR fold over `Fin n`, representing `Z_2` parity sums. -/
def finBoolXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finBoolXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finBoolXor_false {n : Nat} : finBoolXor (fun _ : Fin n => false) = false := by
  induction n with | zero => rfl | succ n ih => simp only [finBoolXor, ih, Bool.xor_false]

theorem finBoolXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finBoolXor f = finBoolXor g := congrArg finBoolXor (funext h)

theorem finBoolXor_eq_false {n : Nat} {f : Fin n → Bool} (h : ∀ i, f i = false) :
    finBoolXor f = false := by
  rw [finBoolXor_congr h, finBoolXor_false]

theorem finBoolXor_xor {n : Nat} (f g : Fin n → Bool) :
    finBoolXor (fun i => xor (f i) (g i)) = xor (finBoolXor f) (finBoolXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finBoolXor, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases finBoolXor (fun i : Fin n => f i.castSucc) <;>
      cases finBoolXor (fun i : Fin n => g i.castSucc) <;>
      cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

theorem finBoolXor_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finBoolXor (fun i => finBoolXor (fun j => f i j)) =
      finBoolXor (fun j => finBoolXor (fun i => f i j)) := by
  induction m with
  | zero => exact finBoolXor_false.symm
  | succ m ih =>
    simp only [finBoolXor, ih (fun i j => f i.castSucc j)]
    exact (finBoolXor_xor _ _).symm

theorem finBoolXor_single {n : Nat} (k : Fin n) (v : Bool) :
    finBoolXor (fun i : Fin n => if i = k then v else false) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finBoolXor]
    refine Fin.lastCases ?_ ?_ k
    · rw [finBoolXor_eq_false (fun i => by simp [Fin.castSucc_ne_last i])]; simp
    · intro j; simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Bool.xor_false]
      rw [finBoolXor_congr (g := fun i : Fin n => if i = j then v else false)
        (fun i => by simp only [Fin.castSucc_inj])]
      exact ih j

theorem finBoolXor_eq_single {n : Nat} (k : Fin n) {f : Fin n → Bool} (h : ∀ i, i ≠ k → f i = false) :
    finBoolXor f = f k := by
  rw [finBoolXor_congr (g := fun i => if i = k then f k else false)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact finBoolXor_single k (f k)

/-- Local `Z_2` star operator parity `∏_{e ∋ v} X_e` in additive `Bool` form. -/
def z2StarParity {V E : Nat} (G : LatticeGraph V E) (link : Fin E → Bool) (v : Fin V) : Bool :=
  finBoolXor (fun e : Fin E => xor (decide (G.src e = v)) (decide (G.dst e = v)) && link e)

/-- Local `Z_2` Gauss's law at vertex `v`: `(∏_{e ∋ v} X_e) Z_v = +1` (i.e. star parity = `q_v`). -/
def z2GaussAt {V E : Nat} (G : LatticeGraph V E) (q : Fin V → Bool) (link : Fin E → Bool) (v : Fin V) : Prop :=
  z2StarParity G link v = q v

/-- Region `Z_2` charge parity `P_R = ⊕_{v ∈ R} q_v` (multiplicative `∏_{v ∈ R} Z_v`). -/
def z2RegionParity {V : Nat} (inR : Fin V → Bool) (q : Fin V → Bool) : Bool :=
  finBoolXor (fun v : Fin V => inR v && q v)

/-- Boundary `Z_2` electric flux `Φ_{∂R}^{(2)} = ⊕_{e ∈ ∂R} l_e` (supported strictly on `∂R`). -/
def z2BoundaryFlux {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool) (link : Fin E → Bool) : Bool :=
  finBoolXor (fun e : Fin E => xor (inR (G.src e)) (inR (G.dst e)) && link e)

/-- **Discrete `Z_2` Divergence Theorem (`gauss_law_region_parity_eq_boundary_flux`)**:
    On any finite graph `G : LatticeGraph V E` and any region `inR : Fin V → Bool`, if local
    `Z_2` Gauss's law holds at every `v ∈ R`, then interior links cancel mod 2:
      `P_R = ⊕_{v ∈ R} q_v = ⊕_{e ∈ ∂R} l_e = Φ_{∂R}^{(2)}`. -/
theorem gauss_law_region_parity_eq_boundary_flux {V E : Nat} (G : LatticeGraph V E)
    (inR : Fin V → Bool) (q : Fin V → Bool) (link : Fin E → Bool)
    (hGauss : ∀ v : Fin V, inR v = true → z2GaussAt G q link v) :
    z2RegionParity inR q = z2BoundaryFlux G inR link := by
  unfold z2RegionParity z2BoundaryFlux
  have hSubst : ∀ v : Fin V,
      (inR v && q v) =
        finBoolXor (fun e : Fin E => inR v && (xor (decide (G.src e = v)) (decide (G.dst e = v)) && link e)) := by
    intro v
    cases hR : inR v
    · simp only [Bool.false_and]; exact finBoolXor_false.symm
    · simp only [Bool.true_and]; exact (hGauss v hR).symm
  rw [finBoolXor_congr hSubst, finBoolXor_comm]
  refine finBoolXor_congr (fun e => ?_)
  have hSplit : ∀ v : Fin V,
      (inR v && (xor (decide (G.src e = v)) (decide (G.dst e = v)) && link e)) =
        xor (if v = G.src e then inR v && link e else false)
            (if v = G.dst e then inR v && link e else false) := by
    intro v; by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v
    · subst hs; simp only [hd, ↓reduceIte, decide_true, Bool.xor_self, Bool.false_and, Bool.and_false]
    · subst hs; simp only [hd, show G.src e ≠ G.dst e from fun h => hd h.symm, ↓reduceIte,
        decide_true, decide_false, Bool.xor_false, Bool.true_and]
    · subst hd; simp only [hs, show G.dst e ≠ G.src e from fun h => hs h.symm, ↓reduceIte,
        decide_true, decide_false, Bool.false_xor, Bool.true_and]
    · simp only [hs, hd, show v ≠ G.src e from fun h => hs h.symm,
        show v ≠ G.dst e from fun h => hd h.symm, ↓reduceIte,
        decide_false, Bool.xor_false, Bool.false_and, Bool.and_false]
  rw [finBoolXor_congr hSplit, finBoolXor_xor]
  have hSrc : finBoolXor (fun v : Fin V => if v = G.src e then inR v && link e else false) =
      (inR (G.src e) && link e) := by
    rw [finBoolXor_eq_single (G.src e) (fun v hne => by simp [hne])]; simp
  have hDst : finBoolXor (fun v : Fin V => if v = G.dst e then inR v && link e else false) =
      (inR (G.dst e) && link e) := by
    rw [finBoolXor_eq_single (G.dst e) (fun v hne => by simp [hne])]; simp
  rw [hSrc, hDst]
  cases inR (G.src e) <;> cases inR (G.dst e) <;> cases link e <;> rfl

/-- Closed-manifold `Z_2` global neutrality: `⊕_v q_v = false` and `P_R = P_{R̄}`. -/
theorem z2_closed_graph_total_parity_false {V E : Nat} (G : LatticeGraph V E)
    (q : Fin V → Bool) (link : Fin E → Bool) (hGauss : ∀ v : Fin V, z2GaussAt G q link v) :
    finBoolXor q = false := by
  have h1 := gauss_law_region_parity_eq_boundary_flux G (fun _ => true) q link (fun v _ => hGauss v)
  have hL : z2RegionParity (fun _ => true) q = finBoolXor q := finBoolXor_congr (fun v => by simp)
  have hR : z2BoundaryFlux G (fun _ => true) link = false :=
    finBoolXor_eq_false (fun e => by simp)
  rwa [hL, hR] at h1

/-! #### Part 2C: Rung 3 — Physical Subspace `H_phys`, Exact All-Moments Lock, & Quantitative TV/$L_1$ Chain -/

/-- A physical gauge-invariant subspace `H_phys = H_{R,int} ⊗ H_ext` on a finite lattice graph
    `G : LatticeGraph V E` partitioned into interior `R` and exterior `R̄`:
    - Every physical basis state `(i, x)` obeys local `U(1)` Gauss's law at every vertex `v ∈ R`.
    - Every boundary electric flux `E_e` (`e ∈ ∂R`) belongs to the exterior/boundary electric center
      `Z(A_R) ⊆ A_{R̄}`, hence depends solely on the exterior index `x : Fin dExt`. -/
structure U1GaugeSubspace (V E dInt dExt : Nat) where
  graph : LatticeGraph V E
  inR : Fin V → Bool
  qCfg : Fin dInt → Fin dExt → (Fin V → Int)
  fluxCfg : Fin dInt → Fin dExt → (Fin E → Int)
  bdryFlux : Fin dExt → (Fin E → Int)
  gaussLaw : ∀ (i : Fin dInt) (x : Fin dExt) (v : Fin V),
    inR v = true → u1GaussAt graph (qCfg i x) (fluxCfg i x) v
  bdryOnlyExt : ∀ (i : Fin dInt) (x : Fin dExt) (e : Fin E),
    boundarySign graph inR e ≠ 0 → fluxCfg i x e = bdryFlux x e

/-- Interior charge eigenvalue `Q_R(i, x) = ∑_{v ∈ R} q_v(i, x)` on `H_phys`. -/
def U1GaugeSubspace.qRVal {V E dInt dExt : Nat} (S : U1GaugeSubspace V E dInt dExt)
    (idx : Fin (dInt * dExt)) : Int :=
  u1RegionCharge S.inR (S.qCfg (splitIdx idx).1 (splitIdx idx).2)

/-- Exterior boundary electric flux eigenvalue `Φ_{∂R}(x) = ∑_{e ∈ ∂R} sign_{∂R}(e) E_e(x)`. -/
def U1GaugeSubspace.phiBdryVal {V E dInt dExt : Nat} (S : U1GaugeSubspace V E dInt dExt)
    (x : Fin dExt) : Int :=
  u1BoundaryFlux S.graph S.inR (S.bdryFlux x)

/-- On `H_phys`, local Gauss's law forces `Q_R(i, x) = Φ_{∂R}(x)` independently of interior index `i`. -/
theorem U1GaugeSubspace.qRVal_eq_phiBdryVal {V E dInt dExt : Nat}
    (S : U1GaugeSubspace V E dInt dExt) (i : Fin dInt) (x : Fin dExt) :
    S.qRVal (encodePair (i, x)) = S.phiBdryVal x := by
  unfold U1GaugeSubspace.qRVal U1GaugeSubspace.phiBdryVal
  rw [splitIdx_encodePair, gauss_law_region_sum_eq_boundary_flux S.graph S.inR _ _ (S.gaussLaw i x)]
  unfold u1BoundaryFlux
  refine finSum_congr (fun e => ?_)
  by_cases hb : boundarySign S.graph S.inR e = 0
  · rw [hb]; omega
  · rw [S.bdryOnlyExt i x e hb]

section Rung3AllMomentsLock

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Arbitrary function `f(Q_R)` of the interior region charge as a diagonal operator on `H_phys`. -/
def chargeFnOp {V E dInt dExt : Nat} (S : U1GaugeSubspace V E dInt dExt) (f : Int → R) :
    Mat (dInt * dExt) (dInt * dExt) R :=
  diagMat (fun idx => f (S.qRVal idx))

/-- **Operator Factorization into the Exterior Electric Center (`u1_gauss_charge_op_factors_to_boundary`)**:
    For every function `f : Int → R` (every moment `q ↦ q^k`, every spectral projector `1[q = q_0]`),
    `f(Q_R) = I_{dInt} ⊗ f(Φ_{∂R})` identically on `H_phys`. -/
theorem u1_gauss_charge_op_factors_to_boundary {V E dInt dExt : Nat}
    (S : U1GaugeSubspace V E dInt dExt) (f : Int → R) :
    chargeFnOp S f = matKron (matId dInt) (diagMat (fun x : Fin dExt => f (S.phiBdryVal x))) := by
  apply mat_prod_ext; intro i x j y
  simp only [chargeFnOp, diagMat, matKron_encodePair, matId]
  by_cases hi : i = j
  · subst hi; by_cases hx : x = y
    · subst hx; simp [S.qRVal_eq_phiBdryVal i x, one_mul]
    · simp [hx, show encodePair (i, x) ≠ encodePair (i, y) from
        fun h => hx (congrArg Prod.snd (encodePair_inj h)), mul_zero]
  · simp [hi, show encodePair (i, x) ≠ encodePair (j, y) from
      fun h => hi (congrArg Prod.fst (encodePair_inj h)), zero_mul]

/-- Exact expectation identity on `H_phys`:
    `⟨f(Q_R)⟩_ρ = Tr(f(Φ_{∂R}) · Tr_{R,int}(ρ)) = ∑_x f(Φ_{∂R}(x)) · σ_{x,x}`. -/
theorem u1_gauss_expectation_eq_boundary_marginal {V E dInt dExt : Nat}
    (S : U1GaugeSubspace V E dInt dExt) (f : Int → R)
    (ρ : Mat (dInt * dExt) (dInt * dExt) R) :
    matTrace (matMul (chargeFnOp S f) ρ) =
      finSum (fun x : Fin dExt => f (S.phiBdryVal x) * partialTraceSys ρ x x) := by
  rw [u1_gauss_charge_op_factors_to_boundary, trace_matKron_id_left]
  unfold matTrace matMul diagMat
  refine finSum_congr (fun x => ?_)
  rw [finSum_eq_single x (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp

/-- **Theorem 2.3 (Rung 3 — Local Gauss's Law: EXACT ALL-MOMENTS & FULL-DISTRIBUTION LOCK)
    (`rung3_local_gauss_marginal_catalysis_locks_all_moments`)**:
    On any physical gauge-invariant subspace `S : U1GaugeSubspace V E dInt dExt`, for any
    arbitrary gauge-invariant unitary `W : Mat (dInt * dExt) (dInt * dExt) R` (including
    arbitrary charge-transporting Wilson lines `c_u^† U_e c_v` crossing `∂R`) and any state `ρ`:
    if the exterior/boundary marginal diagonals are restored (`∀ x, σ'_{x,x} = σ_{x,x}`, in
    particular whenever full marginal catalysis `Tr_{R,int}(W ρ W^T) = Tr_{R,int}(ρ)` holds), then:
      1. **Every observable `f(Q_R)`** has identical expectation: `⟨f(Q_R)⟩_{ρ'} = ⟨f(Q_R)⟩_ρ`.
      2. **Every integer moment `k : Nat`** is frozen identically: `⟨Q_R^k⟩_{ρ'} = ⟨Q_R^k⟩_ρ`
         (completely shutting down Rung 2's `⟨Q_R^2⟩: 0 → 1` jump).
      3. **Every charge eigenvalue probability** `p(Q_R = q_0)` is frozen identically. -/
theorem rung3_local_gauss_marginal_catalysis_locks_all_moments {V E dInt dExt : Nat}
    (S : U1GaugeSubspace V E dInt dExt)
    (W ρ : Mat (dInt * dExt) (dInt * dExt) R)
    (hRestoreDiag : ∀ x : Fin dExt,
      partialTraceSys (matMul (matMul W ρ) (transpose W)) x x = partialTraceSys ρ x x) :
    let ρ' := matMul (matMul W ρ) (transpose W)
    (∀ f : Int → R, matTrace (matMul (chargeFnOp S f) ρ') = matTrace (matMul (chargeFnOp S f) ρ)) ∧
    (∀ k : Nat,
      matTrace (matMul (chargeFnOp S (fun q => ringPow (intCast q) k)) ρ') =
      matTrace (matMul (chargeFnOp S (fun q => ringPow (intCast q) k)) ρ)) ∧
    (∀ q0 : Int,
      matTrace (matMul (chargeFnOp S (fun q => if q = q0 then 1 else 0)) ρ') =
      matTrace (matMul (chargeFnOp S (fun q => if q = q0 then 1 else 0)) ρ)) := by
  intro ρ'
  have hAll : ∀ f : Int → R,
      matTrace (matMul (chargeFnOp S f) ρ') = matTrace (matMul (chargeFnOp S f) ρ) := fun f => by
    rw [u1_gauss_expectation_eq_boundary_marginal, u1_gauss_expectation_eq_boundary_marginal]
    exact finSum_congr (fun x => by rw [hRestoreDiag x])
  exact ⟨hAll, fun k => hAll (fun q => ringPow (intCast q) k),
    fun q0 => hAll (fun q => if q = q0 then 1 else 0)⟩

/-- Local `Z_2` gauge-invariant subspace on `G : LatticeGraph V E`. -/
structure Z2GaugeSubspace (V E dInt dExt : Nat) where
  graph : LatticeGraph V E
  inR : Fin V → Bool
  qCfg : Fin dInt → Fin dExt → (Fin V → Bool)
  linkCfg : Fin dInt → Fin dExt → (Fin E → Bool)
  bdryLink : Fin dExt → (Fin E → Bool)
  gaussLaw : ∀ (i : Fin dInt) (x : Fin dExt) (v : Fin V),
    inR v = true → z2GaussAt graph (qCfg i x) (linkCfg i x) v
  bdryOnlyExt : ∀ (i : Fin dInt) (x : Fin dExt) (e : Fin E),
    xor (inR (graph.src e)) (inR (graph.dst e)) = true → linkCfg i x e = bdryLink x e

/-- Multiplicative `Z_2` parity operator `P_R = ∏_{v ∈ R} Z_v` on `H_phys` (`±1`-valued). -/
def z2ParityOp {V E dInt dExt : Nat} (S : Z2GaugeSubspace V E dInt dExt) :
    Mat (dInt * dExt) (dInt * dExt) R :=
  diagMat (fun idx => if z2RegionParity S.inR (S.qCfg (splitIdx idx).1 (splitIdx idx).2) then -1 else 1)

/-- **Local `Z_2` Gauss-Law Parity Lock (`rung3_local_z2_gauss_locks_parity`)**:
    Under local `Z_2` Gauss's law, `P_R = I_{dInt} ⊗ diag(±1 of Φ_{∂R}^{(2)})`, so restoring the
    exterior/boundary marginal freezes `⟨P_R⟩` identically (shutting down Rung 1's parity flip). -/
theorem rung3_local_z2_gauss_locks_parity {V E dInt dExt : Nat}
    (S : Z2GaugeSubspace V E dInt dExt)
    (W ρ : Mat (dInt * dExt) (dInt * dExt) R)
    (hRestoreDiag : ∀ x : Fin dExt,
      partialTraceSys (matMul (matMul W ρ) (transpose W)) x x = partialTraceSys ρ x x) :
    let ρ' := matMul (matMul W ρ) (transpose W)
    matTrace (matMul (z2ParityOp S) ρ') = matTrace (matMul (z2ParityOp S) ρ) := by
  intro ρ'
  have hFactor : z2ParityOp (R := R) S =
      matKron (matId dInt) (diagMat (fun x : Fin dExt =>
        if z2BoundaryFlux S.graph S.inR (S.bdryLink x) then (-1 : R) else 1)) := by
    apply mat_prod_ext; intro i x j y
    simp only [z2ParityOp, diagMat, matKron_encodePair, matId]
    by_cases hi : i = j
    · subst hi; by_cases hx : x = y
      · subst hx
        have hEq : z2RegionParity S.inR (S.qCfg i x) = z2BoundaryFlux S.graph S.inR (S.bdryLink x) := by
          rw [gauss_law_region_parity_eq_boundary_flux S.graph S.inR _ _ (S.gaussLaw i x)]
          unfold z2BoundaryFlux; refine finBoolXor_congr (fun e => ?_)
          cases hb : xor (S.inR (S.graph.src e)) (S.inR (S.graph.dst e))
          · simp
          · simp [S.bdryOnlyExt i x e hb]
        simp [hEq, one_mul]
      · simp [hx, show encodePair (i, x) ≠ encodePair (i, y) from
          fun h => hx (congrArg Prod.snd (encodePair_inj h)), mul_zero]
    · simp [hi, show encodePair (i, x) ≠ encodePair (j, y) from
        fun h => hi (congrArg Prod.fst (encodePair_inj h)), zero_mul]
  rw [hFactor, trace_matKron_id_left, trace_matKron_id_left]
  unfold matTrace matMul diagMat
  refine finSum_congr (fun x => ?_)
  rw [finSum_eq_single x (fun l hne => by simp [Ne.symm hne, zero_mul]),
      finSum_eq_single x (fun l hne => by simp [Ne.symm hne, zero_mul])]
  dsimp only [ρ']; simp only [↓reduceIte, hRestoreDiag x]

end Rung3AllMomentsLock

section Rung3QuantitativeTVBound

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]

/-- **Theorem 2.4 — Quantitative `L_1` / Total-Variation Data-Processing Chain
    (`rung3_local_gauss_tv_data_processing_bound`)**:
    For any gauge-invariant unitary `W` (including arbitrary Wilson lines crossing `∂R`), any state
    `ρ` with `ρ' := W ρ W^T`, any boundary-flux sector decomposition `sector : Fin dExt → Fin dFlux`
    through which `Φ_{∂R}` factors, and any injective finite charge-spectrum list `qVals : Fin K → Int`:
      1. `L_1(p'(Q_R), p(Q_R)) ≤ L_1(p'(E_{∂R}), p(E_{∂R}))` (charge TV ≤ boundary-flux TV).
      2. `L_1(p'(E_{∂R}), p(E_{∂R})) ≤ ∑_x |σ'_{x,x} - σ_{x,x}|` (boundary-flux TV ≤ exterior diagonal `L_1`).
      3. For any bounded observable `|f(Φ_{∂R}(x))| ≤ M`:
         `|⟨f(Q_R)⟩_{ρ'} - ⟨f(Q_R)⟩_ρ| ≤ M * ∑_x |σ'_{x,x} - σ_{x,x}|`. -/
theorem rung3_local_gauss_tv_data_processing_bound {V E dInt dExt dFlux K : Nat}
    (S : U1GaugeSubspace V E dInt dExt)
    (sector : Fin dExt → Fin dFlux) (phiOfSector : Fin dFlux → Int)
    (hFactor : ∀ x : Fin dExt, S.phiBdryVal x = phiOfSector (sector x))
    (qVals : Fin K → Int) (hInj : ∀ a b : Fin K, qVals a = qVals b → a = b)
    (W ρ : Mat (dInt * dExt) (dInt * dExt) R) :
    let ρ' := matMul (matMul W ρ) (transpose W)
    let σ := partialTraceSys ρ
    let σ' := partialTraceSys ρ'
    let pCharge : Mat (dInt * dExt) (dInt * dExt) R → Fin K → R :=
      fun τ k => matTrace (matMul (chargeFnOp S (fun q => if q = qVals k then 1 else 0)) τ)
    let pFlux : Mat (dInt * dExt) (dInt * dExt) R → Fin dFlux → R :=
      fun τ f => finSum (fun x : Fin dExt => if sector x = f then partialTraceSys τ x x else 0)
    let l1Charge := finSum (fun k : Fin K => absR (pCharge ρ' k - pCharge ρ k))
    let l1Flux := finSum (fun f : Fin dFlux => absR (pFlux ρ' f - pFlux ρ f))
    let l1Ext := finSum (fun x : Fin dExt => absR (σ' x x - σ x x))
    le l1Charge l1Flux ∧
    le l1Flux l1Ext ∧
    (∀ (f : Int → R) (M : R), (∀ x : Fin dExt, le (absR (f (S.phiBdryVal x))) M) →
      le (absR (matTrace (matMul (chargeFnOp S f) ρ') - matTrace (matMul (chargeFnOp S f) ρ)))
         (M * l1Ext)) := by
  intro ρ' σ σ' pCharge pFlux l1Charge l1Flux l1Ext
  have hAbsZero : absR (0 : R) = 0 := absR_of_nonneg (le_refl 0)
  -- Step 1: `pCharge τ k = ∑_{f : phiOfSector f = qVals k} pFlux τ f`
  have hpChargeDecomp : ∀ (τ : Mat (dInt * dExt) (dInt * dExt) R) (k : Fin K),
      pCharge τ k = finSum (fun f : Fin dFlux =>
        if phiOfSector f = qVals k then pFlux τ f else 0) := by
    intro τ k; dsimp only [pCharge, pFlux]
    rw [u1_gauss_expectation_eq_boundary_marginal]
    have hInner : ∀ f : Fin dFlux,
        (if phiOfSector f = qVals k then finSum (fun x : Fin dExt =>
            if sector x = f then partialTraceSys τ x x else 0) else 0) =
        finSum (fun x : Fin dExt =>
          if sector x = f then (if phiOfSector f = qVals k then partialTraceSys τ x x else 0) else 0) := by
      intro f; by_cases hf : phiOfSector f = qVals k
      · simp only [hf, ↓reduceIte]
      · simp only [hf, ↓reduceIte]; exact (finSum_eq_zero (fun x => by by_cases hx : sector x = f <;> simp [hx])).symm
    rw [finSum_congr hInner, finSum_comm]
    refine finSum_congr (fun x => ?_)
    rw [finSum_eq_single (sector x) (fun f hne => by simp [Ne.symm hne]), hFactor x]
    by_cases hq : phiOfSector (sector x) = qVals k <;> simp [hq, one_mul, zero_mul]
  -- Step 2: `l1Charge ≤ l1Flux` via triangle inequality + Fubini
  have hStep1 : le l1Charge l1Flux := by
    dsimp only [l1Charge, l1Flux]
    have hTri : ∀ k : Fin K,
        le (absR (pCharge ρ' k - pCharge ρ k))
           (finSum (fun f : Fin dFlux =>
             if phiOfSector f = qVals k then absR (pFlux ρ' f - pFlux ρ f) else 0)) := by
      intro k; rw [hpChargeDecomp ρ' k, hpChargeDecomp ρ k, ← finSum_sub]
      refine le_trans (finSum_absR_le _) (finSum_le_bp (fun f => ?_))
      by_cases hf : phiOfSector f = qVals k
      · simp only [hf, ↓reduceIte]; exact le_refl _
      · simp only [hf, ↓reduceIte, sub_self, hAbsZero]; exact le_refl 0
    refine le_trans (finSum_le_bp hTri) ?_
    rw [finSum_comm]
    refine finSum_le_bp (fun f => ?_)
    -- At most one `k : Fin K` satisfies `phiOfSector f = qVals k` (by `hInj`).
    have hAtMostOne : ∀ (n : Nat) (g : Fin n → Int) (v : R), le 0 v →
        (∀ a b : Fin n, g a = g b → a = b) →
        le (finSum (fun k : Fin n => if phiOfSector f = g k then v else 0)) v := by
      intro n
      induction n with
      | zero => intro _ v hv _; exact hv
      | succ n ih =>
        intro g v hv hginj
        simp only [finSum]
        by_cases hlast : phiOfSector f = g (Fin.last n)
        · have hRest : finSum (fun i : Fin n => if phiOfSector f = g i.castSucc then v else 0) = 0 :=
            finSum_eq_zero (fun i => by
              have hne : phiOfSector f ≠ g i.castSucc := fun heq =>
                Fin.castSucc_ne_last i (hginj i.castSucc (Fin.last n) (heq.symm.trans hlast))
              simp [hne])
          rw [hRest, zero_add]; simp only [hlast, ↓reduceIte]; exact le_refl v
        · simp only [hlast, ↓reduceIte, add_zero]
          exact ih (fun i => g i.castSucc) v hv (fun a b hab => Fin.castSucc_inj.mp (hginj a.castSucc b.castSucc hab))
    exact hAtMostOne K qVals (absR (pFlux ρ' f - pFlux ρ f)) (absR_nonneg _) hInj
  -- Step 3: `l1Flux ≤ l1Ext` via triangle inequality + Fubini
  have hStep2 : le l1Flux l1Ext := by
    dsimp only [l1Flux, l1Ext, pFlux]
    have hTri : ∀ f : Fin dFlux,
        le (absR (finSum (fun x : Fin dExt => if sector x = f then σ' x x else 0) -
                  finSum (fun x : Fin dExt => if sector x = f then σ x x else 0)))
           (finSum (fun x : Fin dExt => if sector x = f then absR (σ' x x - σ x x) else 0)) := by
      intro f; rw [← finSum_sub]
      refine le_trans (finSum_absR_le _) (finSum_le_bp (fun x => ?_))
      by_cases hx : sector x = f
      · simp only [hx, ↓reduceIte]; exact le_refl _
      · simp only [hx, ↓reduceIte, sub_self, hAbsZero]; exact le_refl 0
    refine le_trans (finSum_le_bp hTri) ?_
    rw [finSum_comm]
    refine finSum_le_bp (fun x => ?_)
    rw [finSum_eq_single (sector x) (fun f hne => by simp [Ne.symm hne])]
    simp only [↓reduceIte]; exact le_refl _
  -- Step 4: Bounded observable shift `|⟨f(Q_R)⟩_{ρ'} - ⟨f(Q_R)⟩_ρ| ≤ M * l1Ext`
  refine ⟨hStep1, hStep2, fun f M hM => ?_⟩
  rw [u1_gauss_expectation_eq_boundary_marginal, u1_gauss_expectation_eq_boundary_marginal, ← finSum_sub]
  have hRew : finSum (fun x : Fin dExt => f (S.phiBdryVal x) * σ' x x - f (S.phiBdryVal x) * σ x x) =
      finSum (fun x : Fin dExt => f (S.phiBdryVal x) * (σ' x x - σ x x)) :=
    finSum_congr (fun x => (mul_sub _ _ _).symm)
  rw [hRew]
  refine le_trans (finSum_absR_le _) ?_
  dsimp only [l1Ext]; rw [← finSum_mul_left]
  exact finSum_le_bp (fun x => by
    rw [absR_mul]; exact mul_le_mul_of_nonneg_right_bp (hM x) (absR_nonneg _))

end Rung3QuantitativeTVBound

/-! #### Part 2D: Neutral Dipole & Closed Plaquette Wilson-Loop Escape Routes (General Graph + Concrete Witness) -/

/-- **General Interior Neutral-Dipole Escape (`interior_dipole_preserves_gauss_and_boundary`)**:
    On any finite graph `G : LatticeGraph V E` and any interior edge `e0` (`src e0, dst e0 ∈ R`),
    shifting charge `q(src e0) += δ, q(dst e0) -= δ` together with interior link flux `E(e0) += δ`
    preserves local Gauss's law at every vertex, preserves `Q_R`, and leaves every boundary flux
    `E_e` (`e ∈ ∂R`) strictly untouched. -/
theorem interior_dipole_preserves_gauss_and_boundary {V E : Nat} (G : LatticeGraph V E)
    (inR : Fin V → Bool) (q : Fin V → Int) (flux : Fin E → Int)
    (e0 : Fin E) (hSrcR : inR (G.src e0) = true) (hDstR : inR (G.dst e0) = true) (δ : Int)
    (hGauss : ∀ v : Fin V, u1GaussAt G q flux v) :
    let q' : Fin V → Int := fun v => q v + edgeIncidence G v e0 * δ
    let flux' : Fin E → Int := fun e => flux e + if e = e0 then δ else 0
    (∀ v : Fin V, u1GaussAt G q' flux' v) ∧
    u1RegionCharge inR q' = u1RegionCharge inR q ∧
    (∀ e : Fin E, boundarySign G inR e ≠ 0 → flux' e = flux e) := by
  intro q' flux'
  have hGauss' : ∀ v : Fin V, u1GaussAt G q' flux' v := fun v => by
    unfold u1GaussAt u1Div; dsimp only [q', flux']
    have hv : finSum (fun e : Fin E => edgeIncidence G v e * flux e) = q v := hGauss v
    rw [finSum_congr (fun e => Int.mul_add (edgeIncidence G v e) (flux e) _), finSum_add, hv]
    congr 1
    rw [finSum_eq_single e0 (fun e hne => by simp [hne])]
    simp
  have hBdry : ∀ e : Fin E, boundarySign G inR e ≠ 0 → flux' e = flux e := fun e hb => by
    have hne : e ≠ e0 := by
      intro heq; apply hb; rw [heq]
      exact boundarySign_eq_zero_of_same_side G inR e0 (hSrcR.trans hDstR.symm)
    simp [flux', hne]
  refine ⟨hGauss', ?_, hBdry⟩
  rw [gauss_law_region_sum_eq_boundary_flux G inR q' flux' (fun v _ => hGauss' v),
      gauss_law_region_sum_eq_boundary_flux G inR q flux (fun v _ => hGauss v)]
  unfold u1BoundaryFlux; refine finSum_congr (fun e => ?_)
  by_cases hb : boundarySign G inR e = 0
  · rw [hb]; omega
  · rw [hBdry e hb]

/-- **General Closed 4-Plaquette Wilson-Loop Escape (`closed_plaquette_wilson_loop_preserves_gauss_and_boundary`)**:
    On any finite graph `G : LatticeGraph V E`, shifting electric flux by `+δ` around any oriented
    closed 4-cycle `(e0, e1, e2, e3)` lying inside `R` preserves local Gauss's law at every vertex
    with zero change to any vertex charge `q` and zero change to any boundary flux. -/
theorem closed_plaquette_wilson_loop_preserves_gauss_and_boundary {V E : Nat} (G : LatticeGraph V E)
    (inR : Fin V → Bool) (q : Fin V → Int) (flux : Fin E → Int)
    (e0 e1 e2 e3 : Fin E)
    (h01 : G.dst e0 = G.src e1) (h12 : G.dst e1 = G.src e2)
    (h23 : G.dst e2 = G.src e3) (h30 : G.dst e3 = G.src e0)
    (hR0 : inR (G.src e0) = true) (hR1 : inR (G.src e1) = true)
    (hR2 : inR (G.src e2) = true) (hR3 : inR (G.src e3) = true) (δ : Int)
    (hGauss : ∀ v : Fin V, u1GaussAt G q flux v) :
    let dFlux : Fin E → Int := fun e =>
      (if e = e0 then δ else 0) + (if e = e1 then δ else 0) +
      (if e = e2 then δ else 0) + (if e = e3 then δ else 0)
    let flux' : Fin E → Int := fun e => flux e + dFlux e
    (∀ v : Fin V, u1GaussAt G q flux' v) ∧
    (∀ e : Fin E, boundarySign G inR e ≠ 0 → flux' e = flux e) := by
  intro dFlux flux'
  have hDivLoop : ∀ v : Fin V, u1Div G dFlux v = 0 := fun v => by
    unfold u1Div; dsimp only [dFlux]
    have hIte : ∀ (p : Prop) [Decidable p] (a b : Int),
        a * (if p then b else 0) = if p then a * b else 0 := fun p _ a b => by
      split <;> simp
    have hExp : ∀ e : Fin E,
        edgeIncidence G v e * ((if e = e0 then δ else 0) + (if e = e1 then δ else 0) +
          (if e = e2 then δ else 0) + (if e = e3 then δ else 0)) =
        (((if e = e0 then edgeIncidence G v e * δ else 0) +
          (if e = e1 then edgeIncidence G v e * δ else 0)) +
          (if e = e2 then edgeIncidence G v e * δ else 0)) +
          (if e = e3 then edgeIncidence G v e * δ else 0) := by
      intro e; rw [Int.mul_add, Int.mul_add, Int.mul_add, hIte, hIte, hIte, hIte]
    rw [finSum_congr hExp, finSum_add, finSum_add, finSum_add,
        finSum_eq_single e0 (fun e hne => by simp [hne]),
        finSum_eq_single e1 (fun e hne => by simp [hne]),
        finSum_eq_single e2 (fun e hne => by simp [hne]),
        finSum_eq_single e3 (fun e hne => by simp [hne])]
    simp only [↓reduceIte, edgeIncidence, h01, h12, h23, h30]
    by_cases s0 : G.src e0 = v <;> by_cases s1 : G.src e1 = v <;>
      by_cases s2 : G.src e2 = v <;> by_cases s3 : G.src e3 = v <;>
      simp [s0, s1, s2, s3] <;> omega
  refine ⟨fun v => ?_, fun e hb => ?_⟩
  · unfold u1GaussAt u1Div; dsimp only [flux']
    have hv : finSum (fun e : Fin E => edgeIncidence G v e * flux e) = q v := hGauss v
    have hdl : finSum (fun e : Fin E => edgeIncidence G v e * dFlux e) = 0 := hDivLoop v
    rw [finSum_congr (fun e => Int.mul_add (edgeIncidence G v e) (flux e) (dFlux e)),
        finSum_add, hv, hdl]; omega
  · have hNotIn : ∀ ei : Fin E, inR (G.src ei) = true → inR (G.dst ei) = true → e ≠ ei := by
      intro ei hs hd heq; subst heq; exact hb (boundarySign_eq_zero_of_same_side G inR e (hs.trans hd.symm))
    have hn0 := hNotIn e0 hR0 (h01 ▸ hR1)
    have hn1 := hNotIn e1 hR1 (h12 ▸ hR2)
    have hn2 := hNotIn e2 hR2 (h23 ▸ hR3)
    have hn3 := hNotIn e3 hR3 (h30 ▸ hR0)
    simp [flux', dFlux, hn0, hn1, hn2, hn3]

/-- Concrete 5-vertex, 5-edge lattice graph: an interior 4-site plaquette `(0,1,2,3) ⊆ R`
    coupled via boundary link `e4 : 0 → 4` to an exterior catalytic vertex `4 ∈ R̄`. -/
def plaquetteBoundaryGraph : LatticeGraph 5 5 where
  src := fun e => match e.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  dst := fun e => match e.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 4

def plaquetteInR : Fin 5 → Bool := fun v => decide (v.val < 4)

/-- **Theorem 2.5 — Concrete Neutral Dipole & Closed Plaquette Wilson-Loop Escape Witness
    (`neutral_dipole_and_wilson_loop_preserve_gauss_and_boundary`)**:
    On `plaquetteBoundaryGraph`, starting from a vacuum/charged physical configuration with
    boundary flux `E_4 = q_ext`:
      1. Creating an interior neutral dipole across `e0 : 0 → 1` preserves Gauss's law at all 5
         vertices, preserves `Q_R = q_ext`, and leaves `E_4` untouched.
      2. Circulating a closed plaquette Wilson loop `+1` around `(e0, e1, e2, e3)` preserves
         Gauss's law at all 5 vertices with zero charge change and leaves `E_4` untouched.
      3. Applying the dual-rail logical Hadamard `uDualH4Q ⊗ I_2` inside `H_{R,int}` leaves every
         exterior/boundary marginal `σ_ext` `100%` invariant while rotating `|0_L⟩ ↦ |+_L⟩`. -/
theorem neutral_dipole_and_wilson_loop_preserve_gauss_and_boundary (q_ext : Int) :
    let q0 : Fin 5 → Int := fun v => match v.val with | 0 => q_ext | 4 => -q_ext | _ => 0
    let flux0 : Fin 5 → Int := fun e => if e.val = 4 then q_ext else 0
    let qDip : Fin 5 → Int := fun v => q0 v + edgeIncidence plaquetteBoundaryGraph v 0 * 1
    let fluxDip : Fin 5 → Int := fun e => flux0 e + if e = (0 : Fin 5) then 1 else 0
    let fluxLoop : Fin 5 → Int := fun e => flux0 e + (if e.val < 4 then 1 else 0)
    (∀ v : Fin 5, u1GaussAt plaquetteBoundaryGraph q0 flux0 v) ∧
    (∀ v : Fin 5, u1GaussAt plaquetteBoundaryGraph qDip fluxDip v) ∧
    u1RegionCharge plaquetteInR qDip = q_ext ∧
    fluxDip 4 = q_ext ∧
    (∀ v : Fin 5, u1GaussAt plaquetteBoundaryGraph q0 fluxLoop v) ∧
    fluxLoop 4 = q_ext ∧
    (∀ σExt : Mat 2 2 DyadicQ,
      let W_int := matKron uDualH4Q (matId 2)
      partialTraceSys (matMul (matMul W_int (matKron (projKet dualKet0L) σExt)) (transpose W_int)) = σExt) := by
  intro q0 flux0 qDip fluxDip fluxLoop
  have hG0 : ∀ v : Fin 5, u1GaussAt plaquetteBoundaryGraph q0 flux0 v := by
    intro ⟨vv, hv⟩
    unfold u1GaussAt u1Div
    rw [finSum_eq_single (4 : Fin 5) (fun ⟨ev, hev⟩ hne => by
      have he4 : ev ≠ 4 := fun h => hne (Fin.ext h)
      simp [flux0, he4])]
    rcases (show vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · change ((1 : Int) - 0) * q_ext = q_ext; omega
    · change ((0 : Int) - 0) * q_ext = 0; omega
    · change ((0 : Int) - 0) * q_ext = 0; omega
    · change ((0 : Int) - 0) * q_ext = 0; omega
    · change ((0 : Int) - 1) * q_ext = -q_ext; omega
  have hDip := interior_dipole_preserves_gauss_and_boundary plaquetteBoundaryGraph plaquetteInR
    q0 flux0 0 rfl rfl 1 hG0
  have hLoop := closed_plaquette_wilson_loop_preserves_gauss_and_boundary plaquetteBoundaryGraph
    plaquetteInR q0 flux0 0 1 2 3 rfl rfl rfl rfl rfl rfl rfl rfl 1 hG0
  have hLoopEq : fluxLoop = fun e : Fin 5 => flux0 e +
      ((if e = (0 : Fin 5) then (1 : Int) else 0) + (if e = (1 : Fin 5) then 1 else 0) +
       (if e = (2 : Fin 5) then 1 else 0) + (if e = (3 : Fin 5) then 1 else 0)) := by
    funext ⟨ev, hev⟩
    rcases (show ev = 0 ∨ ev = 1 ∨ ev = 2 ∨ ev = 3 ∨ ev = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · change flux0 0 + 1 = flux0 0 + (((1 + 0) + 0) + 0); omega
    · change flux0 1 + 1 = flux0 1 + (((0 + 1) + 0) + 0); omega
    · change flux0 2 + 1 = flux0 2 + (((0 + 0) + 1) + 0); omega
    · change flux0 3 + 1 = flux0 3 + (((0 + 0) + 0) + 1); omega
    · change flux0 4 + 0 = flux0 4 + (((0 + 0) + 0) + 0); omega
  have hQR0 : u1RegionCharge plaquetteInR q0 = q_ext := by
    unfold u1RegionCharge
    rw [finSum_eq_single (0 : Fin 5) (fun ⟨vv, hv⟩ hne => by
      have hv0 : vv ≠ 0 := fun h => hne (Fin.ext h)
      rcases (show vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 by omega) with rfl | rfl | rfl | rfl <;>
        rfl)]
    rfl
  refine ⟨hG0, hDip.1, hDip.2.1.trans hQR0, ?_,
    by rw [hLoopEq]; exact hLoop.1, ?_, fun σExt => ?_⟩
  · change (if (4 : Fin 5).val = 4 then q_ext else 0) + (if (4 : Fin 5) = 0 then 1 else 0) = q_ext
    have h4 : (4 : Fin 5).val = 4 := rfl
    have h40 : (4 : Fin 5) ≠ 0 := by decide
    simp [h4, h40]
  · change (if (4 : Fin 5).val = 4 then q_ext else 0) + (if (4 : Fin 5).val < 4 then 1 else 0) = q_ext
    have h4 : (4 : Fin 5).val = 4 := rfl
    simp [h4]
  intro W_int
  have hDual := dual_rail_dfs_exact_hadamard
  have hW_conj : matMul (matMul W_int (matKron (projKet dualKet0L) σExt)) (transpose W_int) =
      matKron (projKet dualKetPlusL) σExt := by
    dsimp only [W_int]
    rw [transpose_matKron, transpose_matId, matKron_mul, matKron_mul,
        matMul_id_left, matMul_id_right, conj_projKet, hDual.2.2.2.2.1]
  rw [hW_conj, partialTraceSys_matKron]
  have hTrPlus : matTrace (projKet dualKetPlusL) = 1 := by decide
  rw [hTrPlus, matScale_one_bp]

/-- Concrete 2-vertex, 2-link lattice graph (`v0 ∈ R`, `v1 ∈ R̄`, boundary links `e0, e1 : v0 → v1`)
    matching the 2-link ring/plaquette boundary cut of Investigation 2. -/
def twoLinkCutGraph : LatticeGraph 2 2 where
  src := fun _ => 0
  dst := fun _ => 1

def twoLinkInR : Fin 2 → Bool := fun v => decide (v.val = 0)

/-- Concrete `U(1)` gauge-invariant subspace on `twoLinkCutGraph` with 4 boundary flux states
    `(E_0, E_1) ∈ {0, 1}^2` (encoded by `x : Fin 4`), `dInt = 1`. -/
def twoLinkU1Subspace : U1GaugeSubspace 2 2 1 4 where
  graph := twoLinkCutGraph
  inR := twoLinkInR
  qCfg := fun _ x v =>
    let e0 : Int := if x.val / 2 = 1 then 1 else 0
    let e1 : Int := if x.val % 2 = 1 then 1 else 0
    if v.val = 0 then e0 + e1 else -(e0 + e1)
  fluxCfg := fun _ x e =>
    if e.val = 0 then (if x.val / 2 = 1 then 1 else 0)
    else (if x.val % 2 = 1 then 1 else 0)
  bdryFlux := fun x e =>
    if e.val = 0 then (if x.val / 2 = 1 then 1 else 0)
    else (if x.val % 2 = 1 then 1 else 0)
  gaussLaw := fun _ x v hR => by unfold u1GaussAt; revert x v hR; decide
  bdryOnlyExt := fun _ _ _ _ => rfl

/-- Explicit Wilson-line charge-transport unitary on `twoLinkU1Subspace` (swaps flux state `0 = (0,0)`
    with `2 = (1,0)`, transporting `+1` charge from `v1` to `v0` across link `e0` while shifting
    `E_0 : 0 ↔ 1` to preserve local Gauss's law everywhere). -/
def wilsonLineSwapMat {R : Type} [CommRingOps R] : Mat (1 * 4) (1 * 4) R :=
  fun r c =>
    let tgt : Fin 4 := match c.val with | 0 => 2 | 2 => 0 | _ => c
    if tgt = r then 1 else 0

/-- **Concrete Wilson-Line Boundary-Disturbance Witness (`wilson_line_disturbs_boundary_flux`)**:
    Applying `wilsonLineSwapMat` to the vacuum state `|E=(0,0)⟩⟨E=(0,0)|` in `twoLinkU1Subspace`
    preserves local Gauss's law everywhere, shifts `⟨Q_R⟩` from `0` to `1`, and forces exterior
    boundary-flux `L_1` disturbance `= 2 > 0` (witnessing Rung 3's rigidity against Wilson lines). -/
theorem wilson_line_disturbs_boundary_flux :
    let W : Mat (1 * 4) (1 * 4) DyadicQ := wilsonLineSwapMat
    let ρ : Mat (1 * 4) (1 * 4) DyadicQ := projKet (stdKet (0 : Fin (1 * 4)))
    let ρ' := matMul (matMul W ρ) (transpose W)
    matMul (transpose W) W = matId (1 * 4) ∧
    matTrace (matMul (chargeFnOp twoLinkU1Subspace (fun q => CommRingOps.intCast q)) ρ) = 0 ∧
    matTrace (matMul (chargeFnOp twoLinkU1Subspace (fun q => CommRingOps.intCast q)) ρ') = 1 ∧
    finSum (fun x : Fin 4 => absR (partialTraceSys ρ' x x - partialTraceSys ρ x x)) =
      CommRingOps.natCast 2 := by
  intro W ρ ρ'
  refine ⟨?_, by decide, by decide, by decide⟩
  funext i j; revert i j; decide

/-- Concrete `DyadicQ` witness for Rung 1 (Global `Z_2` unlocked) and Rung 2 (Global `U(1)`
    first-moment locked, second-moment unlocked) with `inv2 = DyadicQ.mk Dyadic.half`. -/
theorem rung1_and_rung2_dyadicQ_witnesses :
    (let inv2 := DyadicQ.mk Dyadic.half
     let W : Mat (2 * 2) (2 * 2) DyadicQ := matKron pauliX2R pauliX2R
     let ρR0 : Mat 2 2 DyadicQ := projKet (stdKet (0 : Fin 2))
     let ρR1 : Mat 2 2 DyadicQ := projKet (stdKet (1 : Fin 2))
     let σC : Mat 2 2 DyadicQ := matScale inv2 (matId 2)
     matMul (matMul W (matKron ρR0 σC)) (transpose W) = matKron ρR1 σC ∧
     matTrace (matMul pauliZ2R ρR0) = 1 ∧ matTrace (matMul pauliZ2R ρR1) = -1) ∧
    (let inv2 := DyadicQ.mk Dyadic.half
     let QR : Mat 3 3 DyadicQ := diagMat rung2QR
     let W : Mat (3 * 2) (3 * 2) DyadicQ := rung2W
     let ρR : Mat 3 3 DyadicQ := projKet (stdKet (1 : Fin 3))
     let σC : Mat 2 2 DyadicQ := matScale inv2 (matId 2)
     let ρ' := matMul (matMul W (matKron ρR σC)) (transpose W)
     partialTraceSys ρ' = σC ∧
     matTrace (matMul QR (partialTraceCat ρ')) = 0 ∧
     matTrace (matMul (matMul QR QR) (partialTraceCat ρ')) = 1) := by
  have h2 : DyadicQ.mk Dyadic.half + DyadicQ.mk Dyadic.half = 1 := by decide
  have h1 := rung1_global_z2_product_catalysis_flips_parity (DyadicQ.mk Dyadic.half) h2
  have h2u := rung2_global_u1_marginal_catalysis_unlocks_second_moment (DyadicQ.mk Dyadic.half) h2
  exact ⟨⟨h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩,
    ⟨h2u.2.2.2.2.1, h2u.2.2.2.2.2.2.1, h2u.2.2.2.2.2.2.2.2.1⟩⟩

/-! #### Part 2E: Arbitrary-Graph Kogut–Susskind CHR Electric-Center Decomposition & `dInt = 8` Plaquette Witness -/

/-- Base-`M` digit decoder mapping `idx : Fin (M ^ n)` to an `n`-digit tuple `Fin n → Fin M`. -/
def bpDecodeBase (M : Nat) : (n : Nat) → Fin (M ^ n) → Fin n → Fin M
  | 0, _, k => Fin.elim0 k
  | n + 1, idx, k =>
    let p := splitIdx (Fin.cast (Nat.pow_succ M n) idx)
    if h : k.val < n then bpDecodeBase M n p.1 ⟨k.val, h⟩ else p.2

/-- Base-`M` digit encoder mapping an `n`-digit tuple `f : Fin n → Fin M` to `Fin (M ^ n)`. -/
def bpEncodeBase (M : Nat) : (n : Nat) → (1 ≤ M) → (Fin n → Fin M) → Fin (M ^ n)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, hM, f =>
    Fin.cast (Nat.pow_succ M n).symm
      (encodePair (bpEncodeBase M n hM (fun j : Fin n => f j.castSucc), f (Fin.last n)))

theorem bpDecodeBase_encodeBase (M n : Nat) (hM : 1 ≤ M) (f : Fin n → Fin M) :
    bpDecodeBase M n (bpEncodeBase M n hM f) = f := by
  induction n with
  | zero => funext k; exact Fin.elim0 k
  | succ n ih =>
    funext k
    dsimp only [bpDecodeBase, bpEncodeBase]
    have hcast : Fin.cast (Nat.pow_succ M n) (Fin.cast (Nat.pow_succ M n).symm
        (encodePair (bpEncodeBase M n hM (fun j : Fin n => f j.castSucc), f (Fin.last n)))) =
        encodePair (bpEncodeBase M n hM (fun j : Fin n => f j.castSucc), f (Fin.last n)) := by
      apply Fin.ext; rfl
    rw [hcast, splitIdx_encodePair]
    by_cases hk : k.val < n
    · simp only [hk, ↓reduceDIte, ih]
      exact congrArg f (Fin.ext rfl)
    · simp only [hk, ↓reduceDIte]
      have hkn : k.val = n :=
        Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.not_lt.mp hk)
      exact congrArg f (Fin.ext hkn.symm)

theorem bpEncodeBase_decodeBase (M n : Nat) (hM : 1 ≤ M) (idx : Fin (M ^ n)) :
    bpEncodeBase M n hM (bpDecodeBase M n idx) = idx := by
  induction n with
  | zero =>
    apply Fin.ext
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ idx.isLt)).symm
  | succ n ih =>
    dsimp only [bpEncodeBase, bpDecodeBase]
    let cIdx : Fin (M ^ n * M) := Fin.cast (Nat.pow_succ M n) idx
    have hcast :
        (fun j : Fin n =>
          if h : j.castSucc.val < n then
            bpDecodeBase M n (splitIdx cIdx).1 ⟨j.castSucc.val, h⟩
          else (splitIdx cIdx).2) =
        bpDecodeBase M n (splitIdx cIdx).1 := by
      funext j
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
    have hlast :
        (if h : (Fin.last n).val < n then
          bpDecodeBase M n (splitIdx cIdx).1 ⟨(Fin.last n).val, h⟩
        else (splitIdx cIdx).2) =
        (splitIdx cIdx).2 := by
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    change Fin.cast (Nat.pow_succ M n).symm
      (encodePair (bpEncodeBase M n hM (fun j : Fin n =>
        if h : j.castSucc.val < n then
          bpDecodeBase M n (splitIdx cIdx).1 ⟨j.castSucc.val, h⟩
        else (splitIdx cIdx).2),
        if h : (Fin.last n).val < n then
          bpDecodeBase M n (splitIdx cIdx).1 ⟨(Fin.last n).val, h⟩
        else (splitIdx cIdx).2)) = idx
    rw [hcast, ih, hlast]
    have hpair : ((splitIdx cIdx).1, (splitIdx cIdx).2) = splitIdx cIdx := rfl
    rw [hpair, encodePair_splitIdx]
    apply Fin.ext; rfl

/-- Synonym for discrete `U(1)` net electric flux `∇_v · E` at vertex `v`. -/
abbrev u1NetFlux {V E : Nat} (G : LatticeGraph V E) (flux : Fin E → Int) (v : Fin V) : Int :=
  u1Div G flux v

/-- Strictly interior links of region `R`: both endpoints lie inside `R`. -/
def isStrictIntLink {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool) (e : Fin E) : Bool :=
  inR (G.src e) && inR (G.dst e)

theorem isStrictIntLink_eq_false_of_boundarySign_ne_zero {V E : Nat}
    (G : LatticeGraph V E) (inR : Fin V → Bool) (e : Fin E)
    (hb : boundarySign G inR e ≠ 0) :
    isStrictIntLink G inR e = false := by
  unfold isStrictIntLink
  cases hs : inR (G.src e) <;> cases hd : inR (G.dst e)
  · rfl
  · rfl
  · rfl
  · exfalso; apply hb; unfold boundarySign; simp [hs, hd]

/-- Constructive partition of `Fin E` into `nInt` strictly interior links
    (`isStrictIntLink G inR e = true`) and `nOut` boundary/exterior links
    (`isStrictIntLink G inR e = false`), witnessing `(Fin nInt → α) × (Fin nOut → α) ≃ (Fin E → α)`. -/
structure LinkPartition {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool) where
  nInt : Nat
  nOut : Nat
  toIntIdx : (e : Fin E) → isStrictIntLink G inR e = true → Fin nInt
  toOutIdx : (e : Fin E) → isStrictIntLink G inR e = false → Fin nOut
  fromIntIdx : Fin nInt → Fin E
  fromOutIdx : Fin nOut → Fin E
  fromInt_strict : ∀ k : Fin nInt, isStrictIntLink G inR (fromIntIdx k) = true
  fromOut_notStrict : ∀ k : Fin nOut, isStrictIntLink G inR (fromOutIdx k) = false
  leftInvInt : ∀ (e : Fin E) (h : isStrictIntLink G inR e = true), fromIntIdx (toIntIdx e h) = e
  rightInvInt : ∀ k : Fin nInt, toIntIdx (fromIntIdx k) (fromInt_strict k) = k
  leftInvOut : ∀ (e : Fin E) (h : isStrictIntLink G inR e = false), fromOutIdx (toOutIdx e h) = e
  rightInvOut : ∀ k : Fin nOut, toOutIdx (fromOutIdx k) (fromOut_notStrict k) = k

/-- Reassemble interior and boundary/exterior link assignments into a full link configuration `Fin E → α`. -/
def LinkPartition.mergeLinks {V E : Nat} {G : LatticeGraph V E} {inR : Fin V → Bool}
    (P : LinkPartition G inR) {α : Type} (fInt : Fin P.nInt → α) (fOut : Fin P.nOut → α)
    (e : Fin E) : α :=
  if h : isStrictIntLink G inR e = true then fInt (P.toIntIdx e h)
  else fOut (P.toOutIdx e (Bool.eq_false_iff.mpr h))

/-- Split a full link configuration `Fin E → α` into interior and boundary/exterior link assignments. -/
def LinkPartition.splitLinks {V E : Nat} {G : LatticeGraph V E} {inR : Fin V → Bool}
    (P : LinkPartition G inR) {α : Type} (f : Fin E → α) :
    (Fin P.nInt → α) × (Fin P.nOut → α) :=
  (fun k => f (P.fromIntIdx k), fun k => f (P.fromOutIdx k))

theorem LinkPartition.mergeLinks_splitLinks {V E : Nat} {G : LatticeGraph V E} {inR : Fin V → Bool}
    (P : LinkPartition G inR) {α : Type} (f : Fin E → α) :
    P.mergeLinks (P.splitLinks f).1 (P.splitLinks f).2 = f := by
  funext e
  unfold LinkPartition.mergeLinks LinkPartition.splitLinks
  by_cases h : isStrictIntLink G inR e = true
  · simp [h, P.leftInvInt e h]
  · have hf : isStrictIntLink G inR e = false := Bool.eq_false_iff.mpr h
    simp [h, P.leftInvOut e hf]

theorem LinkPartition.splitLinks_mergeLinks {V E : Nat} {G : LatticeGraph V E} {inR : Fin V → Bool}
    (P : LinkPartition G inR) {α : Type} (fInt : Fin P.nInt → α) (fOut : Fin P.nOut → α) :
    P.splitLinks (P.mergeLinks fInt fOut) = (fInt, fOut) := by
  apply Prod.ext
  · funext k
    unfold LinkPartition.splitLinks LinkPartition.mergeLinks
    simp [P.fromInt_strict k, P.rightInvInt k]
  · funext k
    unfold LinkPartition.splitLinks LinkPartition.mergeLinks
    have hf := P.fromOut_notStrict k
    have hnot : ¬ (isStrictIntLink G inR (P.fromOutIdx k) = true) := by rw [hf]; decide
    simp [hnot, P.rightInvOut k]

/-- **Arbitrary-Graph Truncated Kogut–Susskind `U(1)` Subspace (`kogutSusskindU1Subspace`)**:
    On any finite graph `G : LatticeGraph V E`, region `inR : Fin V → Bool`, link partition `P`,
    and truncation cutoff `M : Nat` (`E_e ∈ [0, M)`), constructs `U1GaugeSubspace V E (M^nInt) (M^nOut)`
    realizing the Casini–Huerta–Rosabal electric-center tensor factorization. -/
def kogutSusskindU1Subspace {V E : Nat} (G : LatticeGraph V E) (inR : Fin V → Bool)
    (P : LinkPartition G inR) (M : Nat) :
    U1GaugeSubspace V E (M ^ P.nInt) (M ^ P.nOut) :=
  let fluxFn : Fin (M ^ P.nInt) → Fin (M ^ P.nOut) → Fin E → Int :=
    fun i x => P.mergeLinks
      (fun k => Int.ofNat (bpDecodeBase M P.nInt i k).val)
      (fun k => Int.ofNat (bpDecodeBase M P.nOut x k).val)
  let bdryFn : Fin (M ^ P.nOut) → Fin E → Int :=
    fun x e =>
      if h : isStrictIntLink G inR e = false then
        Int.ofNat (bpDecodeBase M P.nOut x (P.toOutIdx e h)).val
      else 0
  { graph := G
    inR := inR
    qCfg := fun i x v => u1NetFlux G (fluxFn i x) v
    fluxCfg := fluxFn
    bdryFlux := bdryFn
    gaussLaw := fun _ _ _ _ => rfl
    bdryOnlyExt := fun i x e hb => by
      have hf : isStrictIntLink G inR e = false :=
        isStrictIntLink_eq_false_of_boundarySign_ne_zero G inR e hb
      have hnot : ¬ (isStrictIntLink G inR e = true) := by rw [hf]; decide
      dsimp only [fluxFn, bdryFn, LinkPartition.mergeLinks]
      simp [hnot] }

/-- **Casini–Huerta–Rosabal Electric-Center Completeness (`kogutSusskind_chr_completeness`)**:
    For every finite graph `G : LatticeGraph V E`, region `inR : Fin V → Bool`, link partition `P`,
    and cutoff `1 ≤ M`, every physical configuration `(q, flux)` obeying local `U(1)` Gauss's law
    inside `R` and link truncation `0 ≤ flux e < M` corresponds to a unique basis pair
    `(i, x) : Fin (M ^ P.nInt) × Fin (M ^ P.nOut)` of `kogutSusskindU1Subspace G inR P M` matching
    all link fluxes `flux` and all interior vertex charges `q v` (`v ∈ R`). -/
theorem kogutSusskind_chr_completeness {V E : Nat}
    (G : LatticeGraph V E) (inR : Fin V → Bool) (P : LinkPartition G inR)
    (M : Nat) (hM : 1 ≤ M) (q : Fin V → Int) (flux : Fin E → Int)
    (hGauss : ∀ v : Fin V, inR v = true → u1GaussAt G q flux v)
    (hTrunc : ∀ e : Fin E, 0 ≤ flux e ∧ flux e < Int.ofNat M) :
    let S := kogutSusskindU1Subspace G inR P M
    ∃ p : Fin (M ^ P.nInt) × Fin (M ^ P.nOut),
      (∀ e : Fin E, flux e = S.fluxCfg p.1 p.2 e) ∧
      (∀ v : Fin V, inR v = true → q v = S.qCfg p.1 p.2 v) ∧
      (∀ p' : Fin (M ^ P.nInt) × Fin (M ^ P.nOut),
        (∀ e : Fin E, flux e = S.fluxCfg p'.1 p'.2 e) → p' = p) := by
  intro S
  let toNatClamp : Int → Nat := fun z => match z with | Int.ofNat m => m | Int.negSucc _ => 0
  have hClampLt : ∀ e : Fin E, toNatClamp (flux e) < M := fun e => by
    have ⟨h0, hlt⟩ := hTrunc e
    cases hf : flux e with
    | ofNat m =>
      rw [hf] at hlt
      exact Int.ofNat_lt.mp hlt
    | negSucc m =>
      rw [hf] at h0
      exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero m))
  let fluxFin : Fin E → Fin M := fun e => ⟨toNatClamp (flux e), hClampLt e⟩
  have hFluxFinVal : ∀ e : Fin E, Int.ofNat (fluxFin e).val = flux e := fun e => by
    have h0 := (hTrunc e).1
    dsimp only [fluxFin, toNatClamp]
    cases hf : flux e with
    | ofNat m => rfl
    | negSucc m => rw [hf] at h0; exact absurd h0 (Int.not_le.mpr (Int.negSucc_lt_zero m))
  let sp := P.splitLinks fluxFin
  let i0 : Fin (M ^ P.nInt) := bpEncodeBase M P.nInt hM sp.1
  let x0 : Fin (M ^ P.nOut) := bpEncodeBase M P.nOut hM sp.2
  have hFluxMatch : ∀ e : Fin E, flux e = S.fluxCfg i0 x0 e := fun e => by
    dsimp only [S, kogutSusskindU1Subspace, i0, x0]
    rw [bpDecodeBase_encodeBase, bpDecodeBase_encodeBase]
    have hm : P.mergeLinks
        (fun k => Int.ofNat (sp.1 k).val)
        (fun k => Int.ofNat (sp.2 k).val) e =
        Int.ofNat (P.mergeLinks sp.1 sp.2 e).val := by
      unfold LinkPartition.mergeLinks
      by_cases h : isStrictIntLink G inR e = true <;> simp [h]
    rw [hm, P.mergeLinks_splitLinks fluxFin, hFluxFinVal e]
  have hChargeMatch : ∀ v : Fin V, inR v = true → q v = S.qCfg i0 x0 v := fun v hv => by
    have hfeq : flux = S.fluxCfg i0 x0 := funext hFluxMatch
    rw [← hGauss v hv, hfeq]; rfl
  refine ⟨(i0, x0), hFluxMatch, hChargeMatch, fun ⟨i', x'⟩ hEq => ?_⟩
  apply Prod.ext
  · have hDecEq : bpDecodeBase M P.nInt i' = sp.1 := by
      funext k
      apply Fin.ext
      have he := (hEq (P.fromIntIdx k)).symm.trans (hFluxMatch (P.fromIntIdx k))
      dsimp only [S, kogutSusskindU1Subspace, LinkPartition.mergeLinks, i0, x0] at he
      rw [bpDecodeBase_encodeBase, bpDecodeBase_encodeBase] at he
      simp only [P.fromInt_strict k, ↓reduceDIte, P.rightInvInt k] at he
      exact Int.ofNat.inj he
    calc i' = bpEncodeBase M P.nInt hM (bpDecodeBase M P.nInt i') :=
          (bpEncodeBase_decodeBase M P.nInt hM i').symm
      _ = i0 := by rw [hDecEq]
  · have hDecEq : bpDecodeBase M P.nOut x' = sp.2 := by
      funext k
      apply Fin.ext
      have he := (hEq (P.fromOutIdx k)).symm.trans (hFluxMatch (P.fromOutIdx k))
      have hf := P.fromOut_notStrict k
      have hnot : ¬ (isStrictIntLink G inR (P.fromOutIdx k) = true) := by rw [hf]; decide
      dsimp only [S, kogutSusskindU1Subspace, LinkPartition.mergeLinks, i0, x0] at he
      rw [bpDecodeBase_encodeBase, bpDecodeBase_encodeBase] at he
      simp only [hnot, P.rightInvOut k] at he
      exact Int.ofNat.inj he
    calc x' = bpEncodeBase M P.nOut hM (bpDecodeBase M P.nOut x') :=
          (bpEncodeBase_decodeBase M P.nOut hM x').symm
      _ = x0 := by rw [hDecEq]

/-- Concrete 4-vertex, 5-link lattice graph with interior 3-cycle plaquette
    `e0 : 0 → 1, e1 : 1 → 2, e2 : 2 → 0` inside `V_int = {0, 1, 2}` and two boundary links
    `e3 : 0 → 3, e4 : 2 → 3` exiting to exterior vertex `3`. -/
def plaquetteCutGraph : LatticeGraph 4 5 where
  src := fun e => match e.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | _ => 2
  dst := fun e => match e.val with | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3

def plaquetteCutInR : Fin 4 → Bool := fun v => decide (v.val < 3)

/-- Explicit link partition of `plaquetteCutGraph` into `nInt = 3` strictly interior plaquette links
    `{e0, e1, e2}` and `nOut = 2` boundary links `{e3, e4}`. -/
def plaquetteCutLinkPartition : LinkPartition plaquetteCutGraph plaquetteCutInR where
  nInt := 3
  nOut := 2
  toIntIdx := fun e h => ⟨e.val, by revert e h; decide⟩
  toOutIdx := fun e h => ⟨e.val - 3, by revert e h; decide⟩
  fromIntIdx := fun k => ⟨k.val, by omega⟩
  fromOutIdx := fun k => ⟨k.val + 3, by omega⟩
  fromInt_strict := by decide
  fromOut_notStrict := by decide
  leftInvInt := by decide
  rightInvInt := by decide
  leftInvOut := by decide
  rightInvOut := by decide

/-- Concrete Kogut–Susskind `U(1)` subspace on `plaquetteCutGraph` at `M = 2`,
    with non-trivial interior dimension `dInt = 2^3 = 8 > 1` and exterior dimension `dExt = 2^2 = 4`. -/
def plaquetteU1Subspace : U1GaugeSubspace 4 5 8 4 :=
  kogutSusskindU1Subspace plaquetteCutGraph plaquetteCutInR plaquetteCutLinkPartition 2

/-- Interior `8 × 8` magnetic-circulation swap toggling closed plaquette loop `(0,0,0) ↔ (1,1,1)`
    (`i = 0 ↔ i = 7` in `Fin 8`) while leaving all other interior configurations fixed. -/
def plaquetteLoopSwap8 {R : Type} [CommRingOps R] : Mat 8 8 R :=
  fun r c =>
    let tgt : Fin 8 := if c = 0 then 7 else if c = 7 then 0 else c
    if tgt = r then 1 else 0

/-- Joint unitary `W_plaq = W_int8 ⊗ I_4` acting solely on the `dInt = 8` interior factor. -/
def plaquetteMagneticSwapMat {R : Type} [CommRingOps R] : Mat (8 * 4) (8 * 4) R :=
  matKron plaquetteLoopSwap8 (matId 4)

/-- Oriented magnetic circulation sum `E_0 + E_1 + E_2` around the interior 3-cycle `(e0, e1, e2)`. -/
def plaquetteCirculationVal (i : Fin 8) (x : Fin 4) : Int :=
  plaquetteU1Subspace.fluxCfg i x 0 +
  plaquetteU1Subspace.fluxCfg i x 1 +
  plaquetteU1Subspace.fluxCfg i x 2

/-- Diagonal interior plaquette circulation observable on `plaquetteU1Subspace`. -/
def plaquetteCirculationOp {R : Type} [CommRingOps R] : Mat (8 * 4) (8 * 4) R :=
  diagMat (fun idx => CommRingOps.intCast (plaquetteCirculationVal (splitIdx idx).1 (splitIdx idx).2))

/-- Any orthogonal unitary `U ⊗ I_{dC}` acting purely on the interior factor leaves the full
    exterior/boundary marginal `partialTraceSys` invariant on every joint operator `ρ`. -/
theorem partialTraceSys_conj_kron_id_right {R : Type} [CommRingOps R] {dS dC : Nat}
    (U : Mat dS dS R) (hU : matMul (transpose U) U = matId dS)
    (ρ : Mat (dS * dC) (dS * dC) R) :
    partialTraceSys (matMul (matMul (matKron U (matId dC)) ρ)
      (transpose (matKron U (matId dC)))) = partialTraceSys ρ := by
  open CommRingOps in
  funext x y
  unfold partialTraceSys
  rw [transpose_matKron, transpose_matId]
  have hEntry : ∀ i : Fin dS,
      matMul (matMul (matKron U (matId dC)) ρ) (matKron (transpose U) (matId dC))
        (encodePair (i, x)) (encodePair (i, y)) =
      finSum (fun a : Fin dS => finSum (fun b : Fin dS =>
        (U i a * U i b) * ρ (encodePair (a, x)) (encodePair (b, y)))) := by
    intro i
    simp only [matMul]
    rw [finSum_prod_encodePair]
    have hOuter : ∀ b : Fin dS,
        finSum (fun z : Fin dC =>
          finSum (fun l : Fin (dS * dC) =>
            matKron U (matId dC) (encodePair (i, x)) l * ρ l (encodePair (b, z))) *
          matKron (transpose U) (matId dC) (encodePair (b, z)) (encodePair (i, y))) =
        finSum (fun a : Fin dS => (U i a * U i b) * ρ (encodePair (a, x)) (encodePair (b, y))) := by
      intro b
      rw [finSum_eq_single y (fun z hne => by
        simp [matKron_encodePair, matId, hne, mul_zero])]
      simp only [matKron_encodePair, matId, transpose, ↓reduceIte, mul_one]
      rw [finSum_prod_encodePair, ← finSum_mul_right]
      refine finSum_congr (fun a => ?_)
      rw [finSum_eq_single x (fun w hne => by
        simp [matKron_encodePair, matId, Ne.symm hne, mul_zero, zero_mul])]
      simp only [matKron_encodePair, matId, ↓reduceIte, mul_one]; poly_ring_r
    rw [finSum_congr hOuter, finSum_comm]
  rw [finSum_congr hEntry, finSum_comm]
  refine finSum_congr (fun a => ?_)
  rw [finSum_comm]
  have hInner : ∀ b : Fin dS,
      finSum (fun i : Fin dS => (U i a * U i b) * ρ (encodePair (a, x)) (encodePair (b, y))) =
        matMul (transpose U) U a b * ρ (encodePair (a, x)) (encodePair (b, y)) := by
    intro b; rw [finSum_mul_right]; rfl
  rw [finSum_congr hInner, hU]
  rw [finSum_eq_single a (fun b hne => by simp [matId, Ne.symm hne, zero_mul])]
  simp [matId, one_mul]

/-- **Non-Trivial Interior Plaquette Magnetic-Loop Escape (`plaquette_magnetic_loop_escapes_rung3_lock`)**:
    On `plaquetteU1Subspace` (`dInt = 8 > 1, dExt = 4`), `W_plaq = plaquetteLoopSwap8 ⊗ I_4`:
      1. Is symmetric and orthogonal (`W_plaq^T = W_plaq`, `W_plaq^T W_plaq = I_{32}`).
      2. Preserves every individual vertex charge `q_0, q_1, q_2, q_3` across `(0,0,0) ↔ (1,1,1)`
         for every exterior flux state `x : Fin 4` (with `q_0 = q_1 = q_2 = 0` at `x = 0`), and
         commutes with every local vertex-charge operator `diagMat(q_v)`.
      3. Preserves the full exterior/boundary marginal `Tr_{R,int}(W_plaq ρ W_plaq^T) = Tr_{R,int}(ρ)`
         on every joint state `ρ` and satisfies `rung3_local_gauss_marginal_catalysis_locks_all_moments`.
      4. Strictly shifts the interior plaquette magnetic circulation `⟨E_0 + E_1 + E_2⟩` from `0` to `3`. -/
theorem plaquette_magnetic_loop_escapes_rung3_lock {R : Type} [LinearOrderedCommRing R] :
    let W_plaq : Mat (8 * 4) (8 * 4) R := plaquetteMagneticSwapMat
    transpose W_plaq = W_plaq ∧
    matMul (transpose W_plaq) W_plaq = matId (8 * 4) ∧
    (∀ (x : Fin 4) (v : Fin 4), plaquetteU1Subspace.qCfg 7 x v = plaquetteU1Subspace.qCfg 0 x v) ∧
    (plaquetteU1Subspace.qCfg 0 0 0 = 0 ∧ plaquetteU1Subspace.qCfg 0 0 1 = 0 ∧
     plaquetteU1Subspace.qCfg 0 0 2 = 0 ∧ plaquetteU1Subspace.qCfg 7 0 0 = 0 ∧
     plaquetteU1Subspace.qCfg 7 0 1 = 0 ∧ plaquetteU1Subspace.qCfg 7 0 2 = 0) ∧
    (∀ ρ : Mat (8 * 4) (8 * 4) R,
      let ρ' := matMul (matMul W_plaq ρ) (transpose W_plaq)
      partialTraceSys ρ' = partialTraceSys ρ ∧
      (∀ f : Int → R, matTrace (matMul (chargeFnOp plaquetteU1Subspace f) ρ') =
        matTrace (matMul (chargeFnOp plaquetteU1Subspace f) ρ))) ∧
    (∀ x : Fin 4,
      let ρ0 : Mat (8 * 4) (8 * 4) R := projKet (stdKet (encodePair ((0 : Fin 8), x)))
      let ρ1 := matMul (matMul W_plaq ρ0) (transpose W_plaq)
      matTrace (matMul plaquetteCirculationOp ρ0) = 0 ∧
      matTrace (matMul plaquetteCirculationOp ρ1) = CommRingOps.natCast 3 ∧
      matTrace (matMul plaquetteCirculationOp ρ1) ≠ matTrace (matMul plaquetteCirculationOp ρ0)) := by
  open CommRingOps LinearOrderedCommRing in
  intro W_plaq
  have hSwapSymm : transpose (plaquetteLoopSwap8 (R := R)) = plaquetteLoopSwap8 := by
    funext ⟨r, hr⟩ ⟨c, hc⟩
    unfold transpose plaquetteLoopSwap8
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hSwapVec : ∀ k : Fin 8,
      matVec (plaquetteLoopSwap8 (R := R)) (stdKet k) =
        stdKet (if k = 0 then 7 else if k = 7 then 0 else k) := by
    intro k; funext r
    unfold matVec rectMatVec plaquetteLoopSwap8 stdKet
    rw [finSum_eq_single k (fun c hne => by simp [hne, mul_zero])]
    simp only [↓reduceIte, mul_one]
    let tgt : Fin 8 := if k = 0 then 7 else if k = 7 then 0 else k
    change (if tgt = r then (1 : R) else 0) = if r = tgt then 1 else 0
    by_cases h : r = tgt
    · subst h; simp
    · have h' : tgt ≠ r := fun e => h e.symm
      simp [h, h']
  have hSwapOrth : matMul (transpose (plaquetteLoopSwap8 (R := R))) plaquetteLoopSwap8 = matId 8 := by
    rw [hSwapSymm]
    funext r c
    unfold matMul plaquetteLoopSwap8 matId
    let tgt : Fin 8 := if c = 0 then 7 else if c = 7 then 0 else c
    rw [finSum_eq_single tgt (fun l hne => by
      have hne' : tgt ≠ l := fun e => hne e.symm
      simp [tgt, hne', mul_zero])]
    have hInv : (if tgt = 0 then (7 : Fin 8) else if tgt = 7 then 0 else tgt) = c := by
      dsimp only [tgt]; revert c; decide
    have hTgtSelf : (if c = 0 then (7 : Fin 8) else if c = 7 then 0 else c) = tgt := rfl
    change (if (if tgt = 0 then (7 : Fin 8) else if tgt = 7 then 0 else tgt) = r then (1 : R) else 0) *
      (if (if c = 0 then (7 : Fin 8) else if c = 7 then 0 else c) = tgt then 1 else 0) =
      if r = c then 1 else 0
    rw [hInv, hTgtSelf]
    simp only [↓reduceIte, mul_one]
    by_cases hcr : c = r
    · subst hcr; simp
    · have hrc : r ≠ c := fun e => hcr e.symm
      simp [hcr, hrc]
  have hWSymm : transpose W_plaq = W_plaq := by
    dsimp only [W_plaq, plaquetteMagneticSwapMat]
    rw [transpose_matKron, hSwapSymm, transpose_matId]
  have hWOrth : matMul (transpose W_plaq) W_plaq = matId (8 * 4) := by
    dsimp only [W_plaq, plaquetteMagneticSwapMat]
    rw [transpose_matKron, matKron_mul, hSwapOrth, transpose_matId, matMul_id_left, matKron_id]
  have hQEq : ∀ (x : Fin 4) (v : Fin 4),
      plaquetteU1Subspace.qCfg 7 x v = plaquetteU1Subspace.qCfg 0 x v := by decide
  have hQVac :
      plaquetteU1Subspace.qCfg 0 0 0 = 0 ∧ plaquetteU1Subspace.qCfg 0 0 1 = 0 ∧
      plaquetteU1Subspace.qCfg 0 0 2 = 0 ∧ plaquetteU1Subspace.qCfg 7 0 0 = 0 ∧
      plaquetteU1Subspace.qCfg 7 0 1 = 0 ∧ plaquetteU1Subspace.qCfg 7 0 2 = 0 := by decide
  have hC0All : ∀ y : Fin 4, plaquetteCirculationVal 0 y = 0 := by decide
  have hC7All : ∀ y : Fin 4, plaquetteCirculationVal 7 y = 3 := by decide
  refine ⟨hWSymm, hWOrth, hQEq, hQVac, fun ρ => ?_, fun x => ?_⟩
  · have hPT : partialTraceSys (matMul (matMul W_plaq ρ) (transpose W_plaq)) = partialTraceSys ρ :=
      partialTraceSys_conj_kron_id_right plaquetteLoopSwap8 hSwapOrth ρ
    refine ⟨hPT, ?_⟩
    exact (rung3_local_gauss_marginal_catalysis_locks_all_moments plaquetteU1Subspace W_plaq ρ
      (fun y => by rw [hPT])).1
  · intro ρ0 ρ1
    have hStdKron : ∀ (i : Fin 8) (y : Fin 4),
        (stdKet (encodePair (i, y)) : Fin (8 * 4) → R) = vecKron (stdKet i) (stdKet y) := by
      intro i y; apply vec_prod_ext; intro a b
      simp only [stdKet, vecKron_encodePair]
      by_cases ha : a = i
      · subst ha; by_cases hb : b = y
        · subst hb; simp [one_mul]
        · simp [hb, show encodePair (a, b) ≠ encodePair (a, y) from
            fun h => hb (congrArg Prod.snd (encodePair_inj h)), mul_zero]
      · simp [ha, show encodePair (a, b) ≠ encodePair (i, y) from
          fun h => ha (congrArg Prod.fst (encodePair_inj h)), zero_mul]
    have hρ1Eq : ρ1 = projKet (stdKet (encodePair ((7 : Fin 8), x))) := by
      dsimp only [ρ1, ρ0, W_plaq, plaquetteMagneticSwapMat]
      rw [conj_projKet, hStdKron 0 x, matVec_matKron, hSwapVec 0]
      have hIdVec : matVec (matId 4 (R := R)) (stdKet x) = stdKet x := rectMatVec_id (stdKet x)
      rw [hIdVec]; simp only [↓reduceIte, ← hStdKron 7 x]
    have hDiagProj : ∀ (d : Fin (8 * 4) → R) (idx : Fin (8 * 4)),
        matTrace (matMul (diagMat d) (projKet (stdKet idx))) = d idx := by
      intro d idx
      unfold matTrace matMul diagMat projKet outerKet stdKet
      rw [finSum_eq_single idx (fun r hne =>
        finSum_eq_zero (fun l => by
          by_cases hrl : r = l
          · subst hrl; simp [hne, mul_zero]
          · simp [hrl, zero_mul]))]
      rw [finSum_eq_single idx (fun l hne => by simp [Ne.symm hne, zero_mul])]
      simp [mul_one]
    have hTr0 : matTrace (matMul plaquetteCirculationOp ρ0) = 0 := by
      dsimp only [plaquetteCirculationOp, ρ0]
      rw [hDiagProj, splitIdx_encodePair, hC0All x]; rfl
    have hTr1 : matTrace (matMul plaquetteCirculationOp ρ1) = natCast 3 := by
      rw [hρ1Eq]; dsimp only [plaquetteCirculationOp]
      rw [hDiagProj, splitIdx_encodePair, hC7All x]; rfl
    refine ⟨hTr0, hTr1, ?_⟩
    rw [hTr0, hTr1]
    exact (ne_of_lt (natCast_pos_bp (R := R) (by decide : 0 < 3))).symm

/-! ### Part 3: 3+1D Baryonic Rest Mass (`m_B > 0`), Surface Landauer Cooling, & Schwarzschild Horizon Staircase

Scope note: Theorems 3.1 through 3.5 and `no_unbounded_baryonic_qubits_in_desitter` mechanize
exact ordered-ring algebraic and dimensional-scaling deductions from externally supplied physical
and general-relativistic horizon inequalities (volume packing, 2D Landauer cooling flux, lightcone
causality `R_ball * T ≤ c * T_phys`, Schwarzschild hoop bound `2 G M < c^2 R_ball`, and de Sitter
horizon bound `R_ball ≤ R_dS`, `Λ R_dS^2 = 3`). General relativity and spacetime geometry themselves
are supplied as hypotheses rather than derived inside Lean. -/

section RelativisticBaryonicBounds

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- **Theorem 3.1 — 3D Spatial Packing Lightcone Cubic Tax (`lightcone_packing_cubic_tax`)**:
    Algebraic scaling deduction from externally supplied 3D packing (`hPack`) and relativistic
    lightcone causality (`hCausal`) bounds.
    If `n` qubits fit in a spatial ball of radius `R_ball ≥ 0` with volume packing density
    `n ≤ κ_3 * R_ball^3` (`κ_3 ≥ 0`) and each of `T ≥ 0` sequential global rounds respects
    `R_ball * T ≤ c * T_phys` (`c ≥ 0, T_phys ≥ 0`), then physical wall-clock time obeys the
    cleared cubic bound (`T_phys = Ω(n^{1/3} T)`):
      `n * T^3 ≤ κ_3 * c^3 * T_phys^3`. -/
theorem lightcone_packing_cubic_tax {n T R_ball c κ_3 T_phys : R}
    (hR : le 0 R_ball) (hT : le 0 T) (hκ : le 0 κ_3)
    (hPack : le n (κ_3 * ringPow R_ball 3))
    (hCausal : le (R_ball * T) (c * T_phys)) :
    le (n * ringPow T 3) (κ_3 * ringPow c 3 * ringPow T_phys 3) := by
  have hRT_nn : le 0 (R_ball * T) := mul_nonneg hR hT
  have hCube : le (ringPow (R_ball * T) 3) (ringPow (c * T_phys) 3) :=
    ringPow_mono_nonneg hRT_nn hCausal 3
  rw [ringPow_mul_distrib, ringPow_mul_distrib] at hCube
  have h1 : le (n * ringPow T 3) ((κ_3 * ringPow R_ball 3) * ringPow T 3) :=
    mul_le_mul_of_nonneg_right_bp hPack (ringPow_nonneg hT 3)
  have h2 : le (κ_3 * (ringPow R_ball 3 * ringPow T 3)) (κ_3 * (ringPow c 3 * ringPow T_phys 3)) :=
    mul_le_mul_of_nonneg_left_bp hκ hCube
  rw [mul_assoc κ_3 (ringPow R_ball 3) (ringPow T 3)] at h1
  rw [← mul_assoc κ_3 (ringPow c 3) (ringPow T_phys 3)] at h2
  exact le_trans h1 h2

/-- **Theorem 3.2 — 2D Surface Landauer Cooling Quadratic Tax (`landauer_surface_cooling_quadratic_tax`)**:
    Algebraic scaling deduction from externally supplied 2D Landauer surface-cooling (`hCool`) and
    lightcone causality (`hCausal`) bounds.
    If sustaining `n` active noisy qubits with per-qubit Landauer entropy generation `ε_L` requires
    exhausting entropy through the 2D boundary surface of a ball of radius `R_ball ≥ 0`
    (`ε_L * n ≤ φ_max * R_ball^2`, `φ_max ≥ 0`) while obeying `R_ball * T ≤ c * T_phys`, then
    physical time obeys the cleared quadratic bound (`T_phys = Ω(√n · T)`):
      `ε_L * n * T^2 ≤ φ_max * c^2 * T_phys^2`. -/
theorem landauer_surface_cooling_quadratic_tax {n T R_ball c φ_max ε_L T_phys : R}
    (hR : le 0 R_ball) (hT : le 0 T) (hφ : le 0 φ_max)
    (hCool : le (ε_L * n) (φ_max * ringPow R_ball 2))
    (hCausal : le (R_ball * T) (c * T_phys)) :
    le (ε_L * n * ringPow T 2) (φ_max * ringPow c 2 * ringPow T_phys 2) := by
  have hSq : le (ringPow (R_ball * T) 2) (ringPow (c * T_phys) 2) :=
    ringPow_mono_nonneg (mul_nonneg hR hT) hCausal 2
  rw [ringPow_mul_distrib, ringPow_mul_distrib] at hSq
  have h1 : le (ε_L * n * ringPow T 2) (φ_max * (ringPow R_ball 2 * ringPow T 2)) := by
    have := mul_le_mul_of_nonneg_right_bp hCool (ringPow_nonneg hT 2)
    rwa [mul_assoc φ_max (ringPow R_ball 2) (ringPow T 2)] at this
  have h2 : le (φ_max * (ringPow R_ball 2 * ringPow T 2)) (φ_max * ringPow c 2 * ringPow T_phys 2) := by
    have := mul_le_mul_of_nonneg_left_bp hφ hSq
    rwa [← mul_assoc φ_max (ringPow c 2) (ringPow T_phys 2)] at this
  exact le_trans h1 h2

/-- **Theorem 3.3 — Schwarzschild / Thorne Hoop Horizon Linear Tax (`schwarzschild_hoop_linear_tax`)**:
    Algebraic scaling deduction from externally supplied baryonic mass (`hMass`), Schwarzschild
    no-collapse (`hNoBH`), and lightcone causality (`hCausal`) bounds.
    When each physical qubit carrier has nonzero baryonic rest mass `m_B > 0` (`M ≥ m_B * n`),
    avoiding gravitational collapse requires `2 G M < c^2 R_ball` (`G > 0, c > 0`). Combined with
    `R_ball * T ≤ c * T_phys` (`T > 0`):
      1. **`2 * G * m_B * n * T < c^3 * T_phys`** (`T_phys = Ω(n · T)` linear tax).
      2. **Strict dominance over 2D Landauer surface cooling above threshold**: whenever `0 < n`,
         `0 < φ_max`, `0 ≤ ε_L`, and `ε_L * c^4 < 4 * φ_max * G^2 * m_B^2 * n`, the Schwarzschild
         tax strictly forces `ε_L * n * T^2 < φ_max * c^2 * T_phys^2`. -/
theorem schwarzschild_hoop_linear_tax {n T R_ball c G m_B M T_phys : R}
    (hc : 0 < c) (hG : 0 < G) (hT : 0 < T)
    (hMass : le (m_B * n) M)
    (hNoBH : natCast 2 * G * M < ringPow c 2 * R_ball)
    (hCausal : le (R_ball * T) (c * T_phys)) :
    natCast 2 * G * m_B * n * T < ringPow c 3 * T_phys ∧
    (∀ (φ_max ε_L : R), 0 < φ_max → 0 < m_B → 0 < n →
      ε_L * ringPow c 4 < natCast 4 * φ_max * ringPow G 2 * ringPow m_B 2 * n →
      ε_L * n * ringPow T 2 < φ_max * ringPow c 2 * ringPow T_phys 2) := by
  have h2G_pos : 0 < natCast 2 * G := mul_pos zero_lt_two_bp hG
  have hMass2 : le (natCast 2 * G * (m_B * n)) (natCast 2 * G * M) :=
    mul_le_mul_of_nonneg_left_bp (Or.inl h2G_pos) hMass
  have hHoriz : natCast 2 * G * m_B * n < ringPow c 2 * R_ball := by
    have := lt_of_le_of_lt hMass2 hNoBH
    rwa [← mul_assoc (natCast 2 * G) m_B n] at this
  have hMulT : natCast 2 * G * m_B * n * T < ringPow c 2 * (R_ball * T) := by
    have := mul_lt_mul_of_pos_right_bp hHoriz hT
    rwa [mul_assoc (ringPow c 2) R_ball T] at this
  have hC2_nn : le 0 (ringPow c 2) := ringPow_nonneg (Or.inl hc) 2
  have hCaus2 : le (ringPow c 2 * (R_ball * T)) (ringPow c 3 * T_phys) := by
    have := mul_le_mul_of_nonneg_left_bp hC2_nn hCausal
    rwa [← mul_assoc (ringPow c 2) c T_phys, ← ringPow_succ c 2] at this
  have hLin : natCast 2 * G * m_B * n * T < ringPow c 3 * T_phys :=
    lt_of_lt_of_le hMulT hCaus2
  refine ⟨hLin, fun φ_max ε_L hφ hmB hn hThresh => ?_⟩
  have hLHS_pos : 0 < natCast 2 * G * m_B * n * T :=
    mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two_bp hG) hmB) hn) hT
  have hSq : ringPow (natCast 2 * G * m_B * n * T) 2 < ringPow (ringPow c 3 * T_phys) 2 :=
    ringPow_lt_pow_of_lt (Or.inl hLHS_pos) hLin (by decide)
  have hExpandL : φ_max * ringPow (natCast 2 * G * m_B * n * T) 2 =
      (natCast 4 * φ_max * ringPow G 2 * ringPow m_B 2 * n) * (n * ringPow T 2) := by
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    rw [h4, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one,
        ringPow_succ, ringPow_one]; poly_ring_r
  have hExpandR : φ_max * ringPow (ringPow c 3 * T_phys) 2 =
      ringPow c 4 * (φ_max * ringPow c 2 * ringPow T_phys 2) := by
    rw [ringPow_mul_distrib, ← ringPow_mul]
    have h6 : ringPow c (3 * 2) = ringPow c 4 * ringPow c 2 := by rw [← ringPow_add]
    rw [h6]; poly_ring_r
  have hNT2_pos : 0 < n * ringPow T 2 := mul_pos hn (ringPow_pos hT 2)
  have hStep1 : ringPow c 4 * (ε_L * n * ringPow T 2) <
      (natCast 4 * φ_max * ringPow G 2 * ringPow m_B 2 * n) * (n * ringPow T 2) := by
    have := mul_lt_mul_of_pos_right_bp hThresh hNT2_pos
    rwa [show (ε_L * ringPow c 4) * (n * ringPow T 2) =
        ringPow c 4 * (ε_L * n * ringPow T 2) by poly_ring_r] at this
  have hStep2 : φ_max * ringPow (natCast 2 * G * m_B * n * T) 2 <
      φ_max * ringPow (ringPow c 3 * T_phys) 2 := mul_lt_mul_of_pos_left_bp hφ hSq
  rw [hExpandL, hExpandR] at hStep2
  exact lt_of_mul_lt_mul_pos_left_bp (ringPow_pos hc 4) (lt_trans hStep1 hStep2)

/-- **Theorem 3.4 — Complete 3-Tier Exponent Staircase Dominance (`baryonic_exponent_staircase_dominance`)**:
    Ordered-ring dimensional-scaling comparison of the three externally supplied cleared physical
    lower-bound scales (`Ω(n^{1/3} T)` 3D lightcone packing < `Ω(n^{1/2} T)` 2D Landauer cooling
    < `Ω(n T)` Schwarzschild hoop) over any `LinearOrderedCommRing R`:
      1. Above `φ_max^3 < ε_L^3 * κ_3^2 * n`: Landauer `Ω(n^{1/2} T)` strictly dominates Packing `Ω(n^{1/3} T)`.
      2. Above `ε_L * c^4 < 4 * φ_max * G^2 * m_B^2 * n`: Schwarzschild `Ω(n T)` strictly dominates Landauer `Ω(n^{1/2} T)`.
      3. Above `c^6 < 8 * G^3 * m_B^3 * κ_3 * n^2`: Schwarzschild `Ω(n T)` strictly dominates Packing `Ω(n^{1/3} T)`. -/
theorem baryonic_exponent_staircase_dominance {n T c κ_3 φ_max ε_L G m_B : R}
    (hn : 0 < n) (hT : 0 < T) :
    (ringPow φ_max 3 < ringPow ε_L 3 * ringPow κ_3 2 * n →
      ringPow φ_max 3 * ringPow (n * ringPow T 3) 2 <
        ringPow κ_3 2 * ringPow (ε_L * n * ringPow T 2) 3) ∧
    (ε_L * ringPow c 4 < natCast 4 * φ_max * ringPow G 2 * ringPow m_B 2 * n →
      ringPow c 4 * (ε_L * n * ringPow T 2) <
        φ_max * ringPow (natCast 2 * G * m_B * n * T) 2) ∧
    (ringPow c 6 < natCast 8 * ringPow G 3 * ringPow m_B 3 * κ_3 * ringPow n 2 →
      ringPow c 6 * (n * ringPow T 3) <
        κ_3 * ringPow (natCast 2 * G * m_B * n * T) 3) := by
  refine ⟨fun h12 => ?_, fun h23 => ?_, fun h13 => ?_⟩
  · have hPos : 0 < ringPow n 2 * ringPow T 6 := mul_pos (ringPow_pos hn 2) (ringPow_pos hT 6)
    have hMul := mul_lt_mul_of_pos_right_bp h12 hPos
    have hL : ringPow φ_max 3 * (ringPow n 2 * ringPow T 6) =
        ringPow φ_max 3 * ringPow (n * ringPow T 3) 2 := by
      rw [ringPow_mul_distrib, ← ringPow_mul]
    have hR : (ringPow ε_L 3 * ringPow κ_3 2 * n) * (ringPow n 2 * ringPow T 6) =
        ringPow κ_3 2 * ringPow (ε_L * n * ringPow T 2) 3 := by
      rw [ringPow_mul_distrib, ringPow_mul_distrib, ← ringPow_mul]
      have hn3 : n * ringPow n 2 = ringPow n 3 := by rw [mul_comm]; rfl
      calc (ringPow ε_L 3 * ringPow κ_3 2 * n) * (ringPow n 2 * ringPow T 6)
          = ringPow κ_3 2 * (ringPow ε_L 3 * (n * ringPow n 2) * ringPow T 6) := by poly_ring_r
        _ = ringPow κ_3 2 * (ringPow ε_L 3 * ringPow n 3 * ringPow T (2 * 3)) := by rw [hn3]
    rwa [hL, hR] at hMul
  · have hPos : 0 < n * ringPow T 2 := mul_pos hn (ringPow_pos hT 2)
    have hMul := mul_lt_mul_of_pos_right_bp h23 hPos
    have hL : (ε_L * ringPow c 4) * (n * ringPow T 2) = ringPow c 4 * (ε_L * n * ringPow T 2) := by
      poly_ring_r
    have hR : (natCast 4 * φ_max * ringPow G 2 * ringPow m_B 2 * n) * (n * ringPow T 2) =
        φ_max * ringPow (natCast 2 * G * m_B * n * T) 2 := by
      have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      rw [h4, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one,
          ringPow_succ, ringPow_one]; poly_ring_r
    rwa [hL, hR] at hMul
  · have hPos : 0 < n * ringPow T 3 := mul_pos hn (ringPow_pos hT 3)
    have hMul := mul_lt_mul_of_pos_right_bp h13 hPos
    have hR : (natCast 8 * ringPow G 3 * ringPow m_B 3 * κ_3 * ringPow n 2) * (n * ringPow T 3) =
        κ_3 * ringPow (natCast 2 * G * m_B * n * T) 3 := by
      have h8 : (natCast 8 : R) = ringPow (natCast 2) 3 := by
        rw [← natCast_pow_eq_ringPow]
      have hn3 : ringPow n 2 * n = ringPow n 3 := rfl
      rw [h8, ringPow_mul_distrib, ringPow_mul_distrib, ringPow_mul_distrib, ringPow_mul_distrib]
      calc (ringPow (natCast 2) 3 * ringPow G 3 * ringPow m_B 3 * κ_3 * ringPow n 2) * (n * ringPow T 3)
          = κ_3 * (ringPow (natCast 2) 3 * ringPow G 3 * ringPow m_B 3 * (ringPow n 2 * n) * ringPow T 3) := by poly_ring_r
        _ = _ := by rw [hn3]
    rwa [hR] at hMul

/-- **Theorem 3.5 — Finite de Sitter Cosmological Horizon Qubit Ceiling (`desitter_finite_qubit_ceiling`)**:
    Algebraic deduction from externally supplied baryonic mass (`hMass`), Schwarzschild no-collapse
    (`hNoBH`), and de Sitter horizon (`hHorizon`, `Λ R_dS^2 = 3`) bounds.
    Any causally connected baryonic computer (`m_B > 0`, `M ≥ m_B * n`) fitting within the
    cosmological horizon (`R_ball ≤ R_dS`) without collapsing inside its own Schwarzschild radius
    (`2 G M < c^2 R_ball`) is strictly capped in total qubit count `n`:
      1. **`2 * G * m_B * n < c^2 * R_dS`** (finite qubit ceiling — no `n → ∞` limit).
      2. **Cosmological-constant `Λ > 0` form**: when `Λ * R_dS^2 = 3` and `0 ≤ 2 G m_B n`,
         **`4 * Λ * G^2 * m_B^2 * n^2 < 3 * c^4`**.
      3. **Asymptotic refutation**: if `c^2 * R_dS ≤ 2 * G * m_B * n`, no radius `R_ball` exists. -/
theorem desitter_finite_qubit_ceiling {n R_ball R_dS c G m_B M : R}
    (hc : 0 < c) (hG : 0 < G)
    (hMass : le (m_B * n) M)
    (hNoBH : natCast 2 * G * M < ringPow c 2 * R_ball)
    (hHorizon : le R_ball R_dS) :
    natCast 2 * G * m_B * n < ringPow c 2 * R_dS ∧
    (∀ Λ : R, 0 < Λ → le 0 (m_B * n) → Λ * ringPow R_dS 2 = natCast 3 →
      natCast 4 * Λ * ringPow G 2 * ringPow m_B 2 * ringPow n 2 < natCast 3 * ringPow c 4) := by
  have h2G_pos : 0 < natCast 2 * G := mul_pos zero_lt_two_bp hG
  have hMass2 : le (natCast 2 * G * (m_B * n)) (natCast 2 * G * M) :=
    mul_le_mul_of_nonneg_left_bp (Or.inl h2G_pos) hMass
  have hBall : natCast 2 * G * m_B * n < ringPow c 2 * R_ball := by
    have := lt_of_le_of_lt hMass2 hNoBH
    rwa [← mul_assoc (natCast 2 * G) m_B n] at this
  have hCeil : natCast 2 * G * m_B * n < ringPow c 2 * R_dS :=
    lt_of_lt_of_le hBall (mul_le_mul_of_nonneg_left_bp (ringPow_nonneg (Or.inl hc) 2) hHorizon)
  refine ⟨hCeil, fun Λ hΛ hmn hLambdaEq => ?_⟩
  have hLHS_nn : le 0 (natCast 2 * G * m_B * n) := by
    rw [mul_assoc (natCast 2 * G) m_B n]
    exact mul_nonneg (Or.inl h2G_pos) hmn
  have hSq : ringPow (natCast 2 * G * m_B * n) 2 < ringPow (ringPow c 2 * R_dS) 2 :=
    ringPow_lt_pow_of_lt hLHS_nn hCeil (by decide)
  have hMulΛ := mul_lt_mul_of_pos_left_bp hΛ hSq
  have hL : Λ * ringPow (natCast 2 * G * m_B * n) 2 =
      natCast 4 * Λ * ringPow G 2 * ringPow m_B 2 * ringPow n 2 := by
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    rw [h4, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one, ringPow_succ, ringPow_one,
        ringPow_succ, ringPow_one]; poly_ring_r
  have hR : Λ * ringPow (ringPow c 2 * R_dS) 2 = natCast 3 * ringPow c 4 := by
    rw [ringPow_mul_distrib, ← ringPow_mul]
    calc Λ * (ringPow c (2 * 2) * ringPow R_dS 2)
        = (Λ * ringPow R_dS 2) * ringPow c 4 := by poly_ring_r
      _ = natCast 3 * ringPow c 4 := by rw [hLambdaEq]
  rwa [hL, hR] at hMulΛ

/-- Contrapositive algebraic refutation from the externally supplied Schwarzschild and de Sitter
    horizon bounds of `desitter_finite_qubit_ceiling`: no radius `R_ball` can enclose a baryonic
    computer with `c^2 R_dS ≤ 2 G m_B n` inside the de Sitter horizon without collapse. -/
theorem no_unbounded_baryonic_qubits_in_desitter {n R_ball R_dS c G m_B M : R}
    (hc : 0 < c) (hG : 0 < G) (hMass : le (m_B * n) M)
    (hNoBH : natCast 2 * G * M < ringPow c 2 * R_ball)
    (hHorizon : le R_ball R_dS)
    (hExceed : le (ringPow c 2 * R_dS) (natCast 2 * G * m_B * n)) : False :=
  lt_irrefl _ (lt_of_lt_of_le (desitter_finite_qubit_ceiling hc hG hMass hNoBH hHorizon).1 hExceed)

end RelativisticBaryonicBounds

end PvPCore


