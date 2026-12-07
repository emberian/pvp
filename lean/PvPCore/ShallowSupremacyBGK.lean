/-
  PvPCore/ShallowSupremacyBGK.lean
  Unconditional, unrelativized, oracle-free quantum-over-classical shallow circuit
  separation (`QNC^0` vs. `NC^0` / `RNC^0`), formalizing Bravyi–Gosset–König
  (*Science* 2018, "Quantum advantage with shallow circuits") from first principles.

  100% `Classical.choice`-free, `sorryAx`-free, and `Lean.ofReduceBool`-free over
  `CommRingOps R`, `LinearOrderedCommRing R`, `DyadicQ = Z[1/sqrt(2)]`, and
  `ComplexPair DyadicQ = Z[1/sqrt(2), i]`.

  Architecture:
  - Part 1: Exact 3-Partite GHZ / Mermin Non-Local Parity Game over `ComplexPair DyadicQ`
            (`100%` exact constant-depth Clifford success vs. `≤ 3/4` classical local bound
            for both deterministic and shared-randomness strategies).
  - Part 2: General `n`-Qubit Hidden Linear Function (`HLF`) Problem & Exact `100%`
            `H^{⊗n} U_q H^{⊗n} |0^n⟩` Quantum Solver for ALL `n`, ALL symmetric `A`, ALL `b`.
  - Part 3: 2D `L × L` Grid Geometry & Explicit Depth-6 Nearest-Neighbor `QNC^0` Factorization
            (1 single-qubit `S/Z·H` layer + 4 disjoint 2D edge-colored `CZ` matchings + 1 `H` layer).
  - Part 4: 3-Quadrant Subdivided-Star Embedding of GHZ into `2D-HLF` on `(4m + 1) × (4m + 1)`.
  - Part 5: Concrete Fan-In-2 Depth-`d` Classical `NC^0` Circuits, Constructive Light-Cone
            Counting (`≤ 24 K m^5 + 3 K m^4` bad triples out of `m^6`), & Unconditional
            Worst-Case, Shared-Randomness (`≤ 3/4`), and Average-Case (`< 7/8`) Separations.
-/

import PvPCore.Syntax
import PvPCore.MetaCAPP
import PvPCore.WAYCatalytic
import PvPCore.QuantumKolmogorovEFI

namespace PvPCore

open CommRingOps LinearOrderedCommRing ComplexPair

/-! ### Part 0: Constructive Natural-Number Sums, Complex Unitary Algebra, & `DyadicQ` Helpers -/

section Helpers

/-- Structural finite sum in `Nat` over `Fin n`. -/
def finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finNatSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Local deprecation-free `ite`/`dite` reduction lemmas. -/
private theorem ite_pos {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem ite_neg {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

private theorem dite_pos {c : Prop} [Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  split
  · rfl
  · exact absurd h ‹_›

/-- Constructive (Choice-free, `BEq`-free) list membership predicate over any `[DecidableEq α]`. -/
def listHas {α : Type} [DecidableEq α] (L : List α) (a : α) : Bool :=
  L.any (fun x => decide (x = a))

theorem listHas_cons {α : Type} [DecidableEq α] (a b : α) (tl : List α) :
    listHas (a :: tl) b = (decide (a = b) || listHas tl b) := rfl

theorem listHas_eq_true_of_mem {α : Type} [DecidableEq α] {L : List α} {a : α}
    (h : a ∈ L) : listHas L a = true := by
  induction L with
  | nil => cases h
  | cons x tl ih =>
      simp only [listHas_cons, List.mem_cons] at h ⊢
      rcases h with rfl | htl
      · simp
      · rw [ih htl, Bool.or_true]

theorem not_mem_of_listHas_false {α : Type} [DecidableEq α] {L : List α} {a : α}
    (h : listHas L a = false) : a ∉ L := by
  intro hmem
  have := listHas_eq_true_of_mem hmem
  rw [h] at this; cases this

/-- Indicator cast `Bool → Nat`. -/
def bNat (b : Bool) : Nat := if b then 1 else 0

theorem bNat_le_one (b : Bool) : bNat b ≤ 1 := by cases b <;> decide

theorem finNatSum_zero {n : Nat} : finNatSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finNatSum]; rw [ih]

theorem finNatSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finNatSum f = finNatSum g := by
  have : f = g := funext h; rw [this]

theorem finNatSum_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    finNatSum f = 0 := by
  rw [finNatSum_congr h, finNatSum_zero]

theorem finNatSum_add {n : Nat} (f g : Fin n → Nat) :
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finNatSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finNatSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finNatSum (fun i => c * f i) = c * finNatSum f := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
      simp only [finNatSum]
      rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem finNatSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finNatSum (fun i => f i * c) = finNatSum f * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
      simp only [finNatSum]
      rw [ih (fun i => f i.castSucc), Nat.add_mul]

theorem finNatSum_const {n : Nat} (c : Nat) :
    finNatSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
      simp only [finNatSum]
      rw [ih, Nat.succ_mul]

theorem finNatSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finNatSum f ≤ finNatSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finNatSum]
      exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finNatSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finNatSum (fun i => finNatSum (fun j => f i j)) =
      finNatSum (fun j => finNatSum (fun i => f i j)) := by
  induction m with
  | zero => exact finNatSum_zero.symm
  | succ m ih =>
      simp only [finNatSum]
      rw [ih (fun i j => f i.castSucc j)]
      exact (finNatSum_add _ _).symm

theorem finNatSum_single {n : Nat} (k : Fin n) (v : Nat) :
    finNatSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finNatSum]
      refine Fin.lastCases ?_ ?_ k
      · rw [finNatSum_eq_zero (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Nat.add_zero]
        rw [finNatSum_congr (g := fun i : Fin n => if i = j then v else 0)
          (fun i => by simp only [Fin.castSucc_inj])]
        exact ih j

theorem finNatSum_eq_single {n : Nat} (k : Fin n) {f : Fin n → Nat}
    (h : ∀ i, i ≠ k → f i = 0) : finNatSum f = f k := by
  rw [finNatSum_congr (g := fun i => if i = k then f k else 0)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact finNatSum_single k (f k)

theorem finNatSum_mod_congr {n k : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i % k = g i % k) :
    finNatSum f % k = finNatSum g % k := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finNatSum]
      rw [Nat.add_mod, ih (fun i => h i.castSucc), h (Fin.last n), ← Nat.add_mod]

theorem finNatSum_split {m n : Nat} (f : Fin (m + n) → Nat) :
    finNatSum f = finNatSum (fun i : Fin m => f (Fin.castAdd n i)) +
      finNatSum (fun j : Fin n => f (Fin.natAdd m j)) := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
      show finNatSum (fun i : Fin (m + n) => f i.castSucc) + f (Fin.last (m + n)) = _
      rw [ih (fun i => f i.castSucc)]
      simp only [finNatSum]
      rw [Nat.add_assoc]
      rfl

theorem finNatSum_cast {m n : Nat} (h : m = n) (f : Fin n → Nat) :
    finNatSum (fun i : Fin m => f (Fin.cast h i)) = finNatSum f := by
  subst h; rfl

theorem finNatSum_prod_encodePair {dS dC : Nat} (f : Fin (dS * dC) → Nat) :
    finNatSum f = finNatSum (fun i : Fin dS => finNatSum (fun j : Fin dC => f (encodePair (i, j)))) := by
  induction dS with
  | zero => rw [← finNatSum_cast (Nat.zero_mul dC).symm f]; rfl
  | succ dS ih =>
      rw [← finNatSum_cast (Nat.succ_mul dS dC).symm f, finNatSum_split, ih]
      simp only [finNatSum]; congr 1

theorem finNatSum_eq_sum_lt_eq_gt {n : Nat} (f : Fin n → Fin n → Nat) :
    finNatSum (fun i => finNatSum (fun j => f i j)) =
      finNatSum (fun i => f i i) +
      finNatSum (fun i => finNatSum (fun j => if i.val < j.val then f i j else 0)) +
      finNatSum (fun i => finNatSum (fun j => if j.val < i.val then f i j else 0)) := by
  have hpt : ∀ i j : Fin n, f i j =
      (if i = j then f i j else 0) +
      (if i.val < j.val then f i j else 0) +
      (if j.val < i.val then f i j else 0) := by
    intro i j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun e => by subst e; omega
      have hgt : ¬ j.val < i.val := by omega
      simp [hne, hlt, hgt]
    · by_cases hgt : j.val < i.val
      · have hne : i ≠ j := fun e => by subst e; omega
        simp [hne, hlt, hgt]
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]
  rw [finNatSum_congr (fun i => finNatSum_congr (fun j => hpt i j))]
  simp only [finNatSum_add]
  have hdiag : finNatSum (fun i : Fin n => finNatSum (fun j : Fin n => if i = j then f i j else 0)) =
      finNatSum (fun i => f i i) := by
    refine finNatSum_congr (fun i => ?_)
    rw [finNatSum_congr (g := fun j => if j = i then f i i else 0) (fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h])]
    exact finNatSum_single i (f i i)
  rw [hdiag]

/-- Structural XOR fold over `Fin n`. -/
def bgkFinXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => Bool.xor (bgkFinXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem bgkFinXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    bgkFinXor f = bgkFinXor g := by
  have : f = g := funext h; rw [this]

theorem bgkFinXor_false {n : Nat} : bgkFinXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bgkFinXor, ih, Bool.xor_false]

theorem bgkFinXor_xor {n : Nat} (f g : Fin n → Bool) :
    bgkFinXor (fun i => Bool.xor (f i) (g i)) = Bool.xor (bgkFinXor f) (bgkFinXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bgkFinXor, ih]
      cases bgkFinXor (fun i : Fin n => f i.castSucc) <;>
      cases bgkFinXor (fun i : Fin n => g i.castSucc) <;>
      cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

theorem bgkFinXor_and_left {n : Nat} (c : Bool) (f : Fin n → Bool) :
    bgkFinXor (fun i => c && f i) = (c && bgkFinXor f) := by
  cases c with
  | false =>
      simp only [Bool.false_and]
      exact bgkFinXor_false
  | true =>
      simp only [Bool.true_and]

theorem bgkFinXor_eq_finNatSum_mod2 {n : Nat} (f : Fin n → Bool) :
    bNat (bgkFinXor f) = finNatSum (fun i => bNat (f i)) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bgkFinXor, finNatSum]
      have h1 := ih (fun i => f i.castSucc)
      generalize finNatSum (fun i : Fin n => bNat (f i.castSucc)) = S at h1 ⊢
      cases hfx : bgkFinXor (fun i : Fin n => f i.castSucc) <;>
      cases hfl : f (Fin.last n) <;> rw [hfx] at h1 <;>
      simp only [bNat, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega

theorem bgkFinXor_single {n : Nat} (k : Fin n) (v : Bool) :
    bgkFinXor (fun i : Fin n => if i = k then v else false) = v := by
  have h := bgkFinXor_eq_finNatSum_mod2 (fun i : Fin n => if i = k then v else false)
  have hs : finNatSum (fun i : Fin n => bNat (if i = k then v else false)) = bNat v := by
    rw [finNatSum_congr (g := fun i => if i = k then bNat v else 0)
      (fun i => by by_cases hi : i = k <;> simp [hi, bNat])]
    exact finNatSum_single k (bNat v)
  rw [hs] at h
  cases hx : bgkFinXor (fun i : Fin n => if i = k then v else false) <;>
  cases v <;> rw [hx] at h <;> simp [bNat] at h ⊢

theorem bgkFinXor_eq_single {n : Nat} (k : Fin n) {f : Fin n → Bool}
    (h : ∀ i, i ≠ k → f i = false) : bgkFinXor f = f k := by
  rw [bgkFinXor_congr (g := fun i => if i = k then f k else false)
    (fun i => by by_cases hi : i = k <;> simp [hi, h i])]
  exact bgkFinXor_single k (f k)

/-- Exact binary inner product `u · v ∈ F_2`. -/
def f2Dot {n : Nat} (u v : Fin n → Bool) : Bool := bgkFinXor (fun i => u i && v i)

/-- Bitwise XOR of two `n`-bit vectors. -/
def bitVecXor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool := fun i => Bool.xor (u i) (v i)

theorem bitVecXor_self {n : Nat} (u : Fin n → Bool) : bitVecXor u u = fun _ => false := by
  funext i; simp [bitVecXor]

theorem bitVecXor_involutive {n : Nat} (u v : Fin n → Bool) : bitVecXor (bitVecXor u v) v = u := by
  funext i; unfold bitVecXor; cases u i <;> cases v i <;> rfl

theorem f2Dot_comm {n : Nat} (u v : Fin n → Bool) : f2Dot u v = f2Dot v u :=
  bgkFinXor_congr (fun i => Bool.and_comm (u i) (v i))

theorem f2Dot_xor_right {n : Nat} (u v w : Fin n → Bool) :
    f2Dot u (bitVecXor v w) = Bool.xor (f2Dot u v) (f2Dot u w) := by
  unfold f2Dot bitVecXor
  rw [← bgkFinXor_xor]
  exact bgkFinXor_congr (fun i => by cases u i <;> cases v i <;> cases w i <;> rfl)

theorem f2Dot_xor_left {n : Nat} (u v w : Fin n → Bool) :
    f2Dot (bitVecXor u v) w = Bool.xor (f2Dot u w) (f2Dot v w) := by
  rw [f2Dot_comm, f2Dot_xor_right, f2Dot_comm w u, f2Dot_comm w v]

/-- Complex standard basis ket `|k⟩ ∈ CState D R`. -/
def cStdKet {D : Nat} {R : Type} [CommRingOps R] (k : Fin D) : CState D R :=
  fun i => if i = k then 1 else 0

/-- Imaginary unit `i = (0, 1) ∈ ComplexPair R`. -/
def cImag {R : Type} [CommRingOps R] : ComplexPair R := ⟨0, 1⟩

theorem cImag_sq {R : Type} [CommRingOps R] : (cImag : ComplexPair R) * cImag = -1 := by
  ext <;> simp [cImag] <;> poly_ring_r

theorem conj_cImag {R : Type} [CommRingOps R] : conj (cImag : ComplexPair R) = -cImag := by
  ext <;> simp [cImag] <;> poly_ring_r

theorem normSq_cImag {R : Type} [CommRingOps R] : normSq (cImag : ComplexPair R) = 1 := by
  simp only [normSq, cImag]; poly_ring_r

/-- Complex adjoint distributes over matrix multiplication: `(A B)† = B† A†`. -/
theorem cAdjoint_matMul {a b c : Nat} {R : Type} [CommRingOps R]
    (A : Mat a b (ComplexPair R)) (B : Mat b c (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j; simp only [cAdjoint, matMul]
  rw [conj_finSum]
  exact finSum_congr (fun k => by rw [conj_mul, mul_comm])

/-- Product of two unitary matrices is unitary. -/
theorem isUnitaryMat_matMul {D : Nat} {R : Type} [CommRingOps R]
    {A B : Mat D D (ComplexPair R)} (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) :
    IsUnitaryMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc (cAdjoint A) A B, hA.1, matMul_id_left, hB.1]
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A), hB.2,
      matMul_id_left, hA.2]

/-- Complex adjoint distributes over Kronecker product: `(A ⊗ B)† = A† ⊗ B†`. -/
theorem cAdjoint_matKron {mS nS mC nC : Nat} {R : Type} [CommRingOps R]
    (A : Mat mS nS (ComplexPair R)) (B : Mat mC nC (ComplexPair R)) :
    cAdjoint (matKron A B) = matKron (cAdjoint A) (cAdjoint B) := by
  apply mat_prod_ext; intro i τ1 j τ2
  simp only [cAdjoint, matKron_encodePair, conj_mul]

/-- Kronecker product of two unitary matrices is unitary. -/
theorem isUnitaryMat_matKron {dS dC : Nat} {R : Type} [CommRingOps R]
    {A : Mat dS dS (ComplexPair R)} {B : Mat dC dC (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) :
    IsUnitaryMat (matKron A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matKron, matKron_mul, hA.1, hB.1, matKron_id]
  · rw [cAdjoint_matKron, matKron_mul, hA.2, hB.2, matKron_id]

/-- Associativity of `cMatVec` with `matMul`. -/
theorem cMatVec_matMul {D : Nat} {R : Type} [CommRingOps R]
    (A B : Mat D D (ComplexPair R)) (v : CState D R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i; unfold cMatVec matMul
  calc finSum (fun j => finSum (fun k => A i k * B k j) * v j)
      = finSum (fun j => finSum (fun k => A i k * (B k j * v j))) :=
        finSum_congr (fun j => by rw [← finSum_mul_right]; exact finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * v j))) := finSum_comm _
    _ = finSum (fun k => A i k * finSum (fun j => B k j * v j)) :=
        finSum_congr (fun k => finSum_mul_left _ _)

/-- Action of a matrix on a standard basis ket extracts column `k`. -/
theorem cMatVec_cStdKet {D : Nat} {R : Type} [CommRingOps R]
    (A : Mat D D (ComplexPair R)) (k : Fin D) :
    cMatVec A (cStdKet k) = fun i => A i k := by
  funext i; unfold cMatVec cStdKet
  rw [finSum_eq_single k (fun j hne => by simp [hne, mul_zero])]; simp [mul_one]

/-- Every standard basis ket has unit norm squared. -/
theorem cNormSq_cStdKet {D : Nat} {R : Type} [CommRingOps R] (k : Fin D) :
    cNormSq (cStdKet k : CState D R) = 1 := by
  unfold cNormSq cStdKet
  rw [finSum_eq_single k (fun i hne => by simp [hne, normSq, zero_mul, add_zero])]
  simp only [↓reduceIte, normSq, one_re, one_im]; poly_ring_r

/-- Complex sign cancellation: if `z = -z` in `ComplexPair R` over any ordered ring `R`, then `z = 0`. -/
theorem complexPair_eq_zero_of_eq_neg {R : Type} [LinearOrderedCommRing R]
    (z : ComplexPair R) (h : z = -z) : z = 0 := by
  have hre : z.re + z.re = 0 := by
    have h1 : z.re = -z.re := congrArg ComplexPair.re h
    calc z.re + z.re = z.re + -z.re := by conv => lhs; rhs; rw [h1]
      _ = 0 := add_neg z.re
  have him : z.im + z.im = 0 := by
    have h1 : z.im = -z.im := congrArg ComplexPair.im h
    calc z.im + z.im = z.im + -z.im := by conv => lhs; rhs; rw [h1]
      _ = 0 := add_neg z.im
  ext
  · exact eq_zero_of_add_self_eq_zero hre
  · exact eq_zero_of_add_self_eq_zero him

/-- `natCast` distributes over `finNatSum`. -/
theorem natCast_finNatSum {n : Nat} {R : Type} [CommRingOps R] (f : Fin n → Nat) :
    (natCast (finNatSum f) : R) = finSum (fun i => (natCast (f i) : R)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finNatSum, finSum, natCast_add, ih]

/-- Order monotonicity of `natCast` in any `LinearOrderedCommRing R`. -/
theorem natCast_le_natCast {R : Type} [LinearOrderedCommRing R] {a b : Nat} (h : a ≤ b) :
    le (natCast a : R) (natCast b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add, le_iff_sub_nonneg]
  rw [show (natCast a + natCast k : R) - natCast a = natCast k by poly_ring_r]
  exact natCast_nonneg k

/-- Monotonicity of `finSum` over any `LinearOrderedCommRing R`. -/
theorem finSum_le_finSum {n : Nat} {R : Type} [LinearOrderedCommRing R]
    {f g : Fin n → R} (h : ∀ i, le (f i) (g i)) : le (finSum f) (finSum g) := by
  rw [le_iff_sub_nonneg, ← finSum_sub]
  exact finSum_nonneg (fun i => sub_nonneg_of_le (h i))

end Helpers

/-! ### Part 1: Exact 3-Partite GHZ / Mermin Non-Local Parity Game (`100%` Quantum vs. `≤ 3/4` Classical) -/

section GHZGame

/-- Promise on 3-bit GHZ inputs: even parity `x0 ⊕ x1 ⊕ x2 = false` (`4` valid inputs). -/
def ValidGHZInput (x0 x1 x2 : Bool) : Prop :=
  Bool.xor (Bool.xor x0 x1) x2 = false

/-- Winning condition for the 3-partite GHZ / Mermin parity game:
    `z0 ⊕ z1 ⊕ z2 = x0 ∨ x1 ∨ x2` (`0` on `(0,0,0)` and `1` on `(0,1,1), (1,0,1), (1,1,0)`). -/
def WinsGHZ (x0 x1 x2 z0 z1 z2 : Bool) : Prop :=
  Bool.xor (Bool.xor z0 z1) z2 = (x0 || x1 || x2)

/-- Decidable Boolean version of `WinsGHZ`. -/
def winsGHZBool (x0 x1 x2 z0 z1 z2 : Bool) : Bool :=
  Bool.xor (Bool.xor z0 z1) z2 == (x0 || x1 || x2)

theorem winsGHZBool_eq_true_iff (x0 x1 x2 z0 z1 z2 : Bool) :
    winsGHZBool x0 x1 x2 z0 z1 z2 = true ↔ WinsGHZ x0 x1 x2 z0 z1 z2 := by
  unfold winsGHZBool WinsGHZ; simp

/-- Pack 3 bits `(b0, b1, b2)` into big-endian `Fin 8` index `4*b0 + 2*b1 + b2`. -/
def ghzIdx (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨4 * bNat b0 + 2 * bNat b1 + bNat b2, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

/-- Unpack big-endian 3 bits from `Fin 8`. -/
def ghzBit0 (idx : Fin 8) : Bool := decide (4 ≤ idx.val)
def ghzBit1 (idx : Fin 8) : Bool := decide ((idx.val / 2) % 2 = 1)
def ghzBit2 (idx : Fin 8) : Bool := decide (idx.val % 2 = 1)

theorem ghzBits_ghzIdx (b0 b1 b2 : Bool) :
    ghzBit0 (ghzIdx b0 b1 b2) = b0 ∧ ghzBit1 (ghzIdx b0 b1 b2) = b1 ∧
      ghzBit2 (ghzIdx b0 b1 b2) = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

theorem ghzIdx_ghzBits (idx : Fin 8) :
    ghzIdx (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) = idx := by
  revert idx; decide

/-- 1-qubit Hadamard gate over `ComplexPair DyadicQ`. -/
def cHad2 : Mat 2 2 (ComplexPair DyadicQ) := fun i j =>
  let s : ComplexPair DyadicQ := ofReal DyadicQ.invSqrt2
  if i.val = 1 ∧ j.val = 1 then -s else s

/-- 1-qubit `S† = diag(1, -i)` gate over `ComplexPair DyadicQ`. -/
def cSdag2 : Mat 2 2 (ComplexPair DyadicQ) := fun i j =>
  if i = j then (if i.val = 0 then 1 else -cImag) else 0

/-- Input-controlled local GHZ measurement unitary: `U(false) = H`, `U(true) = H · S†`. -/
def cLocalGHZGate (x : Bool) : Mat 2 2 (ComplexPair DyadicQ) :=
  if x then matMul cHad2 cSdag2 else cHad2

theorem cHad2_unitary : IsUnitaryMat cHad2 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem cSdag2_unitary : IsUnitaryMat cSdag2 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem cLocalGHZGate_unitary (x : Bool) : IsUnitaryMat (cLocalGHZGate x) := by
  cases x
  · exact cHad2_unitary
  · exact isUnitaryMat_matMul cHad2_unitary cSdag2_unitary

/-- 3-qubit `H_0 = H ⊗ I_4` over `ComplexPair DyadicQ` (`2 * 4 = 8`). -/
def ghzH0 : Mat 8 8 (ComplexPair DyadicQ) :=
  matKron cHad2 (matId 4)

/-- 3-qubit `CNOT_{0 → 1}` permutation unitary over `ComplexPair DyadicQ`. -/
def ghzCnot01 : Mat 8 8 (ComplexPair DyadicQ) := fun i j =>
  if i = ghzIdx (ghzBit0 j) (Bool.xor (ghzBit1 j) (ghzBit0 j)) (ghzBit2 j) then 1 else 0

/-- 3-qubit `CNOT_{0 → 2}` permutation unitary over `ComplexPair DyadicQ`. -/
def ghzCnot02 : Mat 8 8 (ComplexPair DyadicQ) := fun i j =>
  if i = ghzIdx (ghzBit0 j) (ghzBit1 j) (Bool.xor (ghzBit2 j) (ghzBit0 j)) then 1 else 0

theorem ghzH0_unitary : IsUnitaryMat ghzH0 :=
  isUnitaryMat_matKron cHad2_unitary (isUnitaryMat_id 4)

theorem ghzCnot01_unitary : IsUnitaryMat ghzCnot01 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

theorem ghzCnot02_unitary : IsUnitaryMat ghzCnot02 := by
  refine ⟨?_, ?_⟩ <;> (funext i j; revert i j; decide)

/-- Depth-3 GHZ preparation state `CNOT_{0→2} · CNOT_{0→1} · H_0 |000⟩ = (|000⟩ + |111⟩) / √2`. -/
def ghzPrepState : CState 8 DyadicQ :=
  cMatVec ghzCnot02 (cMatVec ghzCnot01 (cMatVec ghzH0 (cStdKet (0 : Fin 8))))

theorem ghzPrepState_closed_form (idx : Fin 8) :
    ghzPrepState idx =
      if idx.val = 0 ∨ idx.val = 7 then ofReal DyadicQ.invSqrt2 else 0 := by
  revert idx; decide

theorem ghzPrepState_unit : cNormSq ghzPrepState = 1 := by
  unfold ghzPrepState
  rw [cNormSq_cMatVec_of_unitary ghzCnot02_unitary,
      cNormSq_cMatVec_of_unitary ghzCnot01_unitary,
      cNormSq_cMatVec_of_unitary ghzH0_unitary,
      cNormSq_cStdKet]

/-- Local depth-1 input-controlled measurement layer `U(x0) ⊗ (U(x1) ⊗ U(x2))` on `Fin 8`. -/
def ghzMeasureLayer (x0 x1 x2 : Bool) : Mat 8 8 (ComplexPair DyadicQ) :=
  matKron (cLocalGHZGate x0) (matKron (cLocalGHZGate x1) (cLocalGHZGate x2))

theorem ghzMeasureLayer_unitary (x0 x1 x2 : Bool) :
    IsUnitaryMat (ghzMeasureLayer x0 x1 x2) :=
  isUnitaryMat_matKron (cLocalGHZGate_unitary x0)
    (isUnitaryMat_matKron (cLocalGHZGate_unitary x1) (cLocalGHZGate_unitary x2))

/-- Final 3-qubit output state of the constant-depth Clifford GHZ circuit on input `(x0, x1, x2)`. -/
def ghzOutState (x0 x1 x2 : Bool) : CState 8 DyadicQ :=
  cMatVec (ghzMeasureLayer x0 x1 x2) ghzPrepState

theorem ghzOutState_unit (x0 x1 x2 : Bool) : cNormSq (ghzOutState x0 x1 x2) = 1 := by
  unfold ghzOutState
  rw [cNormSq_cMatVec_of_unitary (ghzMeasureLayer_unitary x0 x1 x2), ghzPrepState_unit]

/-- **Part 1 Flagship Quantum Theorem (`ghz_quantum_circuit_wins_every_valid_input_with_certainty`)**:
    For every valid GHZ input `(x0, x1, x2)` (`x0 ⊕ x1 ⊕ x2 = false`), the constant-depth
    Clifford circuit `[H_0, CNOT_{0→1}, CNOT_{0→2}, U(x0) ⊗ U(x1) ⊗ U(x2)]` assigns
    amplitude **identically `0`** to every losing outcome `(z0, z1, z2)`, and total Born
    probability **identically `1`** to winning outcomes! -/
theorem ghz_quantum_circuit_wins_every_valid_input_with_certainty
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    (∀ z0 z1 z2 : Bool, ¬ WinsGHZ x0 x1 x2 z0 z1 z2 →
      ghzOutState x0 x1 x2 (ghzIdx z0 z1 z2) = 0) ∧
    finSum (fun idx : Fin 8 =>
      if winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) then
        normSq (ghzOutState x0 x1 x2 idx)
      else (0 : DyadicQ)) = 1 := by
  have hzero : ∀ z0 z1 z2 : Bool, ¬ WinsGHZ x0 x1 x2 z0 z1 z2 →
      ghzOutState x0 x1 x2 (ghzIdx z0 z1 z2) = 0 := by
    intro z0 z1 z2 hnot
    unfold ValidGHZInput at hvalid
    unfold WinsGHZ at hnot
    cases x0 <;> cases x1 <;> cases x2 <;> cases z0 <;> cases z1 <;> cases z2 <;>
      first | exact absurd hvalid (by decide) | (exfalso; apply hnot; decide) | decide
  refine ⟨hzero, ?_⟩
  have hsum : finSum (fun idx : Fin 8 =>
      if winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) then
        normSq (ghzOutState x0 x1 x2 idx)
      else (0 : DyadicQ)) = cNormSq (ghzOutState x0 x1 x2) := by
    unfold cNormSq
    refine finSum_congr (fun idx => ?_)
    cases hw : winsGHZBool x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) with
    | true => rfl
    | false =>
        have hnot : ¬ WinsGHZ x0 x1 x2 (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) := by
          intro h; have := (winsGHZBool_eq_true_iff _ _ _ _ _ _).mpr h; rw [hw] at this; cases this
        have hamp := hzero (ghzBit0 idx) (ghzBit1 idx) (ghzBit2 idx) hnot
        rw [ghzIdx_ghzBits] at hamp
        rw [hamp]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]; rfl
  rw [hsum, ghzOutState_unit]

/-- **Part 1 Classical Local Impossibility (`no_local_classical_strategy_wins_all_ghz`)**:
    No triple of local deterministic functions `f0, f1, f2 : Bool → Bool` can win the GHZ
    parity game on all 4 valid inputs: XORing the 4 winning equations yields `0 = 1`. -/
theorem no_local_classical_strategy_wins_all_ghz (f0 f1 f2 : Bool → Bool) :
    ¬ (∀ x0 x1 x2 : Bool, ValidGHZInput x0 x1 x2 →
      WinsGHZ x0 x1 x2 (f0 x0) (f1 x1) (f2 x2)) := by
  intro hall
  have h000 := hall false false false rfl
  have h011 := hall false true true rfl
  have h101 := hall true false true rfl
  have h110 := hall true true false rfl
  unfold WinsGHZ at h000 h011 h101 h110
  cases h00 : f0 false <;> cases h01 : f0 true <;>
  cases h10 : f1 false <;> cases h11 : f1 true <;>
  cases h20 : f2 false <;> cases h21 : f2 true <;>
  simp_all

/-- Canonical enumeration of the 4 valid GHZ input triples `(x0, x1, x2)`. -/
def ghzValidTriple : Fin 4 → Bool × Bool × Bool
  | ⟨0, _⟩ => (false, false, false)
  | ⟨1, _⟩ => (false, true, true)
  | ⟨2, _⟩ => (true, false, true)
  | ⟨3, _⟩ => (true, true, false)

theorem ghzValidTriple_valid (k : Fin 4) :
    ValidGHZInput (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2 := by
  unfold ValidGHZInput; revert k; decide

/-- Number of the 4 valid GHZ inputs won by a local deterministic strategy `(f0, f1, f2)`. -/
def localGHZWinCount (f0 f1 f2 : Bool → Bool) : Nat :=
  finNatSum (fun k : Fin 4 =>
    let t := ghzValidTriple k
    bNat (winsGHZBool t.1 t.2.1 t.2.2 (f0 t.1) (f1 t.2.1) (f2 t.2.2)))

/-- Every local deterministic strategy wins at most `3` of the `4` valid GHZ inputs. -/
theorem local_deterministic_strategy_wins_at_most_three (f0 f1 f2 : Bool → Bool) :
    localGHZWinCount f0 f1 f2 ≤ 3 := by
  unfold localGHZWinCount
  cases h00 : f0 false <;> cases h01 : f0 true <;>
  cases h10 : f1 false <;> cases h11 : f1 true <;>
  cases h20 : f2 false <;> cases h21 : f2 true <;>
  simp [finNatSum, ghzValidTriple, winsGHZBool, bNat, h00, h01, h10, h11, h20, h21]

/-- **Shared-Randomness Classical Local Bound (`local_probabilistic_strategy_max_three_quarters`)**:
    Over ANY `LinearOrderedCommRing R`, any finite probability distribution (nonnegative weights
    `w : Fin S → R`) over local deterministic strategies achieves total weighted wins across the
    4 uniform valid GHZ inputs at most `3 * ∑ w_s` (i.e. success probability `≤ 3/4 < 1`). -/
theorem local_probabilistic_strategy_max_three_quarters {R : Type} [LinearOrderedCommRing R]
    {S : Nat} (w : Fin S → R) (hw : ∀ s : Fin S, le 0 (w s))
    (f0 f1 f2 : Fin S → Bool → Bool) :
    le (finSum (fun s : Fin S => w s * natCast (localGHZWinCount (f0 s) (f1 s) (f2 s))))
      (natCast 3 * finSum w) := by
  rw [← finSum_mul_left]
  refine finSum_le_finSum (fun s => ?_)
  rw [mul_comm (natCast 3) (w s)]
  exact mul_le_mul_of_nonneg_left_ord (hw s)
    (natCast_le_natCast (local_deterministic_strategy_wins_at_most_three (f0 s) (f1 s) (f2 s)))

end GHZGame

/-! ### Part 2: General `n`-Qubit Hidden Linear Function (`HLF`) & Exact `100%` Quantum Solver -/

section GeneralHLF

/-- An `n`-qubit Hidden Linear Function (`HLF`) instance `(A, b)` where `A ∈ F_2^{n × n}`
    is symmetric (`A i j = A j i`) and `b ∈ F_2^n`. -/
structure HLFInstance (n : Nat) where
  A : Fin n → Fin n → Bool
  symm : ∀ i j : Fin n, A i j = A j i
  b : Fin n → Bool

/-- Kernel predicate `y ∈ ker_{F_2}(A)` (`∀ i, A_i · y = 0 (mod 2)`). -/
def InHLFKernel {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Prop :=
  ∀ i : Fin n, f2Dot (inst.A i) y = false

/-- Decidable Boolean check for `InHLFKernel` (100% Choice-free via `decide`). -/
def inHLFKernelBool {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Bool :=
  decide (finNatSum (fun i : Fin n => bNat (f2Dot (inst.A i) y)) = 0)

theorem inHLFKernelBool_eq_true_iff {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) :
    inHLFKernelBool inst y = true ↔ InHLFKernel inst y := by
  unfold inHLFKernelBool InHLFKernel
  simp only [decide_eq_true_eq]
  constructor
  · intro hsum i
    have hle : bNat (f2Dot (inst.A i) y) ≤ finNatSum (fun j => bNat (f2Dot (inst.A j) y)) := by
      have h1 : bNat (f2Dot (inst.A i) y) =
          finNatSum (fun j => if j = i then bNat (f2Dot (inst.A i) y) else 0) :=
        (finNatSum_single i _).symm
      rw [h1]
      exact finNatSum_le (fun j => by by_cases hji : j = i <;> simp [hji])
    rw [hsum] at hle
    cases hf : f2Dot (inst.A i) y
    · rfl
    · rw [hf] at hle; simp [bNat] at hle
  · intro hall
    exact finNatSum_eq_zero (fun i => by rw [hall i]; rfl)

/-- Mod-4 binary quadratic form `q(x) = (∑_i A_{ii} x_i + 2 ∑_{i < j} A_{ij} x_i x_j + 2 ∑_i b_i x_i) mod 4`. -/
def hlfQuadRaw {n : Nat} (inst : HLFInstance n) (x : Fin n → Bool) : Nat :=
  finNatSum (fun i : Fin n => bNat (inst.A i i && x i)) +
  2 * finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
    if i.val < j.val then bNat (inst.A i j && x i && x j) else 0)) +
  2 * finNatSum (fun i : Fin n => bNat (inst.b i && x i))

def hlfQuadMod4 {n : Nat} (inst : HLFInstance n) (x : Fin n → Bool) : Nat :=
  hlfQuadRaw inst x % 4

/-- Bilinear cross-sum `∑_{i, j} A_{ij} x_i y_j` in `Nat`. -/
def hlfBilinSum {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) : Nat :=
  finNatSum (fun i : Fin n => finNatSum (fun j : Fin n => bNat (inst.A i j && x i && y j)))

/-- Symmetry identity for `hlfBilinSum`:
    `∑_{i, j} A_{ij} x_i y_j = ∑_i A_{ii} x_i y_i + ∑_{i < j} A_{ij} (x_i y_j + y_i x_j)`. -/
theorem hlfBilinSum_eq_diag_add_upper {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) :
    hlfBilinSum inst x y =
      finNatSum (fun i => bNat (inst.A i i && x i && y i)) +
      finNatSum (fun i => finNatSum (fun j =>
        if i.val < j.val then
          bNat (inst.A i j && x i && y j) + bNat (inst.A i j && y i && x j)
        else 0)) := by
  unfold hlfBilinSum
  rw [finNatSum_eq_sum_lt_eq_gt (fun i j => bNat (inst.A i j && x i && y j))]
  have hswap :
      finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
        if j.val < i.val then bNat (inst.A i j && x i && y j) else 0)) =
      finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && y i && x j) else 0)) := by
    rw [finNatSum_comm]
    refine finNatSum_congr (fun i => finNatSum_congr (fun j => ?_))
    by_cases h : i.val < j.val
    · simp only [h, ↓reduceIte, inst.symm j i]
      cases inst.A i j <;> cases x j <;> cases y i <;> rfl
    · simp [h]
  rw [hswap, Nat.add_assoc]
  congr 1
  rw [← finNatSum_add]
  refine finNatSum_congr (fun i => ?_)
  rw [← finNatSum_add]
  refine finNatSum_congr (fun j => ?_)
  by_cases h : i.val < j.val <;> simp [h]

/-- Exact mod-4 quadratic polarization identity for ALL `n`, ALL symmetric `A`, ALL `b`, ALL `x, y`:
    `q(x ⊕ y) ≡ q(x) + q(y) + 2 · (∑_{i, j} A_{ij} x_i y_j) (mod 4)`. -/
theorem hlfQuadMod4_xor {n : Nat} (inst : HLFInstance n) (x y : Fin n → Bool) :
    hlfQuadMod4 inst (bitVecXor x y) =
      (hlfQuadMod4 inst x + hlfQuadMod4 inst y + 2 * hlfBilinSum inst x y) % 4 := by
  have hdiag :
      finNatSum (fun i : Fin n => bNat (inst.A i i && Bool.xor (x i) (y i))) % 4 =
      (finNatSum (fun i : Fin n => bNat (inst.A i i && x i)) +
       finNatSum (fun i : Fin n => bNat (inst.A i i && y i)) +
       2 * finNatSum (fun i : Fin n => bNat (inst.A i i && x i && y i))) % 4 := by
    rw [← finNatSum_mul_left, ← finNatSum_add, ← finNatSum_add]
    refine finNatSum_mod_congr (fun i => ?_)
    cases inst.A i i <;> cases x i <;> cases y i <;> decide
  have hlin :
      (2 * finNatSum (fun i : Fin n => bNat (inst.b i && Bool.xor (x i) (y i)))) % 4 =
      (2 * finNatSum (fun i : Fin n => bNat (inst.b i && x i)) +
       2 * finNatSum (fun i : Fin n => bNat (inst.b i && y i))) % 4 := by
    rw [← finNatSum_mul_left, ← finNatSum_mul_left, ← finNatSum_mul_left, ← finNatSum_add]
    refine finNatSum_mod_congr (fun i => ?_)
    cases inst.b i <;> cases x i <;> cases y i <;> decide
  have hedge :
      (2 * finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && Bool.xor (x i) (y i) && Bool.xor (x j) (y j))
        else 0))) % 4 =
      (2 * finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
          if i.val < j.val then bNat (inst.A i j && x i && x j) else 0)) +
       2 * finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
          if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) +
       2 * finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
          if i.val < j.val then
            bNat (inst.A i j && x i && y j) + bNat (inst.A i j && y i && x j)
          else 0))) % 4 := by
    simp only [← finNatSum_mul_left, ← finNatSum_add]
    refine finNatSum_mod_congr (fun i => finNatSum_mod_congr (fun j => ?_))
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      cases inst.A i j <;> cases x i <;> cases y i <;> cases x j <;> cases y j <;> decide
    · simp only [hlt, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  unfold hlfQuadMod4 hlfQuadRaw bitVecXor
  rw [hlfBilinSum_eq_diag_add_upper, Nat.mul_add]
  omega

/-- When `y ∈ ker_{F_2}(A)`, `hlfBilinSum inst x y` is EVEN for EVERY `x : Fin n → Bool`! -/
theorem hlfBilinSum_even_of_kernel {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfBilinSum inst x y % 2 = 0 := by
  unfold hlfBilinSum
  have hrow : ∀ i : Fin n,
      finNatSum (fun j : Fin n => bNat (inst.A i j && x i && y j)) % 2 = 0 % 2 := by
    intro i
    have hker := hy i
    have hmod := bgkFinXor_eq_finNatSum_mod2 (fun j : Fin n => inst.A i j && y j)
    change bNat (f2Dot (inst.A i) y) = _ at hmod
    rw [hker] at hmod
    have hmod0 : finNatSum (fun j : Fin n => bNat (inst.A i j && y j)) % 2 = 0 := hmod.symm
    cases hxi : x i with
    | false =>
        rw [finNatSum_eq_zero (fun j => by cases inst.A i j <;> cases y j <;> rfl)]
    | true =>
        have hcongr : finNatSum (fun j : Fin n => bNat (inst.A i j && true && y j)) =
            finNatSum (fun j : Fin n => bNat (inst.A i j && y j)) :=
          finNatSum_congr (fun j => by cases inst.A i j <;> cases y j <;> rfl)
        rw [hcongr, hmod0]
  rw [finNatSum_mod_congr (g := fun _ => 0) hrow, finNatSum_zero]

/-- On `ker_{F_2}(A)`, `q(x ⊕ y) ≡ q(x) + q(y) (mod 4)` for EVERY `x : Fin n → Bool`! -/
theorem hlfQuadMod4_xor_kernel {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfQuadMod4 inst (bitVecXor x y) = (hlfQuadMod4 inst x + hlfQuadMod4 inst y) % 4 := by
  rw [hlfQuadMod4_xor]
  have hev := hlfBilinSum_even_of_kernel inst x y hy
  omega

/-- On `ker_{F_2}(A)`, `q(y)` is ALWAYS EVEN (`0` or `2` mod `4`)! -/
theorem hlfQuadMod4_even_on_kernel {n : Nat} (inst : HLFInstance n)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) :
    hlfQuadMod4 inst y % 2 = 0 := by
  have hev := hlfBilinSum_even_of_kernel inst y y hy
  rw [hlfBilinSum_eq_diag_add_upper] at hev
  have hdiag_eq :
      finNatSum (fun i : Fin n => bNat (inst.A i i && y i && y i)) =
      finNatSum (fun i : Fin n => bNat (inst.A i i && y i)) :=
    finNatSum_congr (fun i => by cases inst.A i i <;> cases y i <;> rfl)
  have hup_even :
      finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
        if i.val < j.val then
          bNat (inst.A i j && y i && y j) + bNat (inst.A i j && y i && y j)
        else 0)) % 2 = 0 := by
    have hpt : ∀ i : Fin n,
        finNatSum (fun j : Fin n =>
          if i.val < j.val then
            bNat (inst.A i j && y i && y j) + bNat (inst.A i j && y i && y j)
          else 0) % 2 = 0 % 2 := by
      intro i
      rw [finNatSum_mod_congr (g := fun _ => 0) (fun j => by by_cases h : i.val < j.val <;> simp [h]; omega)]
      rw [finNatSum_zero]
    rw [finNatSum_mod_congr (g := fun _ => 0) hpt, finNatSum_zero]
  rw [hdiag_eq] at hev
  unfold hlfQuadMod4 hlfQuadRaw
  omega

/-- The hidden linear functional `ℓ(y) = (q(y) / 2) mod 2` on `ker_{F_2}(A)`. -/
def hlfHiddenLinear {n : Nat} (inst : HLFInstance n) (y : Fin n → Bool) : Bool :=
  decide ((hlfQuadMod4 inst y / 2) % 2 = 1)

/-- `hlfHiddenLinear` is genuinely `F_2`-linear on `ker_{F_2}(A)`. -/
theorem hlfHiddenLinear_xor {n : Nat} (inst : HLFInstance n)
    (x y : Fin n → Bool) (hx : InHLFKernel inst x) (hy : InHLFKernel inst y) :
    hlfHiddenLinear inst (bitVecXor x y) =
      Bool.xor (hlfHiddenLinear inst x) (hlfHiddenLinear inst y) := by
  have hadd := hlfQuadMod4_xor_kernel inst x y hy
  have hxe := hlfQuadMod4_even_on_kernel inst x hx
  have hye := hlfQuadMod4_even_on_kernel inst y hy
  have hxb : hlfQuadMod4 inst x < 4 := Nat.mod_lt _ (by decide)
  have hyb : hlfQuadMod4 inst y < 4 := Nat.mod_lt _ (by decide)
  have hxc : hlfQuadMod4 inst x = 0 ∨ hlfQuadMod4 inst x = 2 := by omega
  have hyc : hlfQuadMod4 inst y = 0 ∨ hlfQuadMod4 inst y = 2 := by omega
  unfold hlfHiddenLinear
  rw [hadd]
  rcases hxc with h1 | h1 <;> rcases hyc with h2 | h2 <;> rw [h1, h2] <;> rfl

/-- The Hidden Linear Function (`HLF`) output relation:
    `z ∈ {0, 1}^n` solves `(A, b)` iff `z · y = ℓ(y)` for every `y ∈ ker_{F_2}(A)`. -/
def SolvesHLF {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) : Prop :=
  ∀ y : Fin n → Bool, InHLFKernel inst y → f2Dot z y = hlfHiddenLinear inst y

/-- Constructive (Choice-free) Boolean checker for `SolvesHLF inst z`. -/
def solvesHLFBool {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) : Bool :=
  decide (finNatSum (fun idx : Fin (2 ^ n) =>
    let y := basisBits idx
    if inHLFKernelBool inst y && Bool.xor (f2Dot z y) (hlfHiddenLinear inst y) then 1 else 0) = 0)

theorem solvesHLFBool_eq_true_iff {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) :
    solvesHLFBool inst z = true ↔ SolvesHLF inst z := by
  unfold solvesHLFBool SolvesHLF
  simp only [decide_eq_true_eq]
  constructor
  · intro hsum y hy
    let idx := basisIndex y
    have hle :
        (if inHLFKernelBool inst (basisBits idx) &&
            Bool.xor (f2Dot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0) ≤
        finNatSum (fun k : Fin (2 ^ n) =>
          if inHLFKernelBool inst (basisBits k) &&
            Bool.xor (f2Dot z (basisBits k)) (hlfHiddenLinear inst (basisBits k)) then 1 else 0) := by
      have h1 := (finNatSum_single idx
        (if inHLFKernelBool inst (basisBits idx) &&
          Bool.xor (f2Dot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0)).symm
      rw [h1]
      exact finNatSum_le (fun k => by by_cases hk : k = idx <;> simp [hk])
    rw [hsum] at hle
    have hyb : basisBits idx = y := basisBits_basisIndex y
    rw [hyb, (inHLFKernelBool_eq_true_iff inst y).mpr hy] at hle
    cases hd : f2Dot z y <;> cases hl : hlfHiddenLinear inst y <;> rw [hd, hl] at hle <;> simp at hle ⊢
  · intro hall
    refine finNatSum_eq_zero (fun idx => ?_)
    cases hk : inHLFKernelBool inst (basisBits idx) with
    | false => rfl
    | true =>
        have hy := (inHLFKernelBool_eq_true_iff inst (basisBits idx)).mp hk
        rw [hall (basisBits idx) hy]; simp

/-- Exact fourth roots of unity `i^k` (`k mod 4`) in `ComplexPair DyadicQ`. -/
def iPow4 (k : Nat) : ComplexPair DyadicQ :=
  match k % 4 with
  | 0 => 1
  | 1 => cImag
  | 2 => -1
  | _ => -cImag

theorem iPow4_mod4 (k : Nat) : iPow4 (k % 4) = iPow4 k := by
  unfold iPow4; rw [Nat.mod_mod]

theorem iPow4_add (a b : Nat) : iPow4 (a + b) = iPow4 a * iPow4 b := by
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Nat.add_mod a b 4
  unfold iPow4
  rw [hab]
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with ha' | ha' | ha' | ha' <;>
  rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hb' | hb' | hb' | hb' <;>
  simp only [ha', hb'] <;> decide

theorem iPow4_conj_mul_self (k : Nat) : conj (iPow4 k) * iPow4 k = 1 := by
  have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
  unfold iPow4
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
  simp only [h] <;> decide

theorem iPow4_even_eq_sign (k : Nat) (hev : k % 2 = 0) :
    iPow4 k = if (k / 2) % 2 = 1 then -1 else 1 := by
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  have hcases : k % 4 = 0 ∨ k % 4 = 2 := by omega
  have hdiv : (k / 2) % 2 = (k % 4) / 2 := by omega
  unfold iPow4
  rw [hdiv]
  rcases hcases with h | h <;> simp [h]

/-- Complex sign `(-1)^b ∈ ComplexPair DyadicQ`. -/
def cSign (b : Bool) : ComplexPair DyadicQ := if b then -1 else 1

theorem cSign_xor (a b : Bool) : cSign (Bool.xor a b) = cSign a * cSign b := by
  cases a <;> cases b <;> decide

theorem cSign_conj (b : Bool) : conj (cSign b) = cSign b := by
  cases b <;> decide

private theorem finSum_cast_complex {m n : Nat} (h : m = n) (f : Fin n → ComplexPair DyadicQ) :
    finSum (fun i : Fin m => f (Fin.cast h i)) = finSum f := by subst h; rfl

private theorem bgkFinXor_succ_left :
    ∀ {m : Nat} (g : Fin (m + 1) → Bool),
      bgkFinXor g = Bool.xor (g 0) (bgkFinXor (fun i : Fin m => g i.succ))
  | 0, g => by
      show Bool.xor false (g 0) = Bool.xor (g 0) false
      cases g 0 <;> rfl
  | m + 1, g => by
      have h1 : bgkFinXor g = Bool.xor (bgkFinXor (fun i : Fin (m + 1) => g i.castSucc)) (g (Fin.last (m + 1))) := rfl
      rw [h1, bgkFinXor_succ_left (fun i : Fin (m + 1) => g i.castSucc)]
      show Bool.xor (Bool.xor (g 0) (bgkFinXor (fun i : Fin m => g i.succ.castSucc))) (g (Fin.last (m + 1))) =
        Bool.xor (g 0) (Bool.xor (bgkFinXor (fun i : Fin m => g i.castSucc.succ)) (g (Fin.last m).succ))
      have hEq1 : (fun i : Fin m => g i.succ.castSucc) = (fun i : Fin m => g i.castSucc.succ) := by
        funext i; congr 1
      have hEq2 : Fin.last (m + 1) = (Fin.last m).succ := rfl
      rw [hEq1, hEq2]
      cases g 0 <;> cases bgkFinXor (fun i : Fin m => g i.castSucc.succ) <;>
      cases g (Fin.last m).succ <;> rfl

/-- Exact Walsh character sum over `Fin (2^n)`:
    `∑_{x ∈ F_2^n} (-1)^{x · u} = if u = 0 then 2^n else 0`. -/
theorem walsh_char_sum_complex :
    ∀ {n : Nat} (u : Fin n → Bool),
      finSum (fun idx : Fin (2 ^ n) => cSign (f2Dot (basisBits idx) u)) =
        if (∀ i : Fin n, u i = false) then ofReal (natCast (2 ^ n)) else 0
  | 0, u => by
      have hu : ∀ i : Fin 0, u i = false := fun i => Fin.elim0 i
      split
      · simp only [Nat.pow_zero, natCast_one, ofReal_one]
        show (0 : ComplexPair DyadicQ) + cSign (f2Dot _ u) = 1
        rw [zero_add]; rfl
      · rename_i hn; exact absurd hu hn
  | n + 1, u => by
      let uTail : Fin n → Bool := fun i => u i.succ
      have hsplit :
          finSum (fun idx : Fin (2 ^ (n + 1)) => cSign (f2Dot (basisBits idx) u)) =
          finSum (fun j : Fin (2 ^ n) =>
            cSign (f2Dot (basisBits j) uTail) +
            cSign (u 0) * cSign (f2Dot (basisBits j) uTail)) := by
        have hcast : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        rw [← finSum_cast_complex hcast, finSum_split, ← finSum_add]
        refine finSum_congr (fun j => ?_)
        have hlo : (Fin.cast hcast (Fin.castAdd (2 ^ n) j)).val < 2 ^ n := j.isLt
        have hhi : ¬ (Fin.cast hcast (Fin.natAdd (2 ^ n) j)).val < 2 ^ n := by
          change ¬ (2 ^ n + j.val < 2 ^ n); omega
        have hb0 : basisBits (Fin.cast hcast (Fin.castAdd (2 ^ n) j)) =
            Fin.cases false (basisBits j) := by
          conv => lhs; unfold basisBits
          simp only [hlo, ↓reduceDIte]; rfl
        have hb1 : basisBits (Fin.cast hcast (Fin.natAdd (2 ^ n) j)) =
            Fin.cases true (basisBits j) := by
          conv => lhs; unfold basisBits
          simp only [hhi, ↓reduceDIte]
          have hsub : (⟨(Fin.cast hcast (Fin.natAdd (2 ^ n) j)).val - 2 ^ n,
              by change 2 ^ n + j.val - 2 ^ n < 2 ^ n; have := j.isLt; omega⟩ : Fin (2 ^ n)) = j := by
            ext; change 2 ^ n + j.val - 2 ^ n = j.val; omega
          rw [hsub]
        have hdot : ∀ (b : Bool) (v : Fin n → Bool),
            f2Dot (Fin.cases b v) u = Bool.xor (b && u 0) (f2Dot v uTail) := by
          intro b v; unfold f2Dot
          exact bgkFinXor_succ_left (fun i => (Fin.cases b v : Fin (n + 1) → Bool) i && u i)
        rw [hb0, hb1, hdot false, hdot true]
        simp only [Bool.false_and, Bool.false_xor, Bool.true_and, cSign_xor]
      rw [hsplit]
      cases hu0 : u 0 with
      | true =>
          have hnot : ¬ (∀ i : Fin (n + 1), u i = false) := fun h => by
            have := h 0; rw [hu0] at this; cases this
          split
          · rename_i h; exact absurd h hnot
          · refine finSum_eq_zero (fun j => ?_)
            change cSign (f2Dot (basisBits j) uTail) + (-1) * cSign (f2Dot (basisBits j) uTail) = 0
            poly_ring_r
      | false =>
          have hfactor :
              finSum (fun j : Fin (2 ^ n) =>
                cSign (f2Dot (basisBits j) uTail) +
                cSign false * cSign (f2Dot (basisBits j) uTail)) =
              (1 + 1 : ComplexPair DyadicQ) *
                finSum (fun j : Fin (2 ^ n) => cSign (f2Dot (basisBits j) uTail)) := by
            rw [← finSum_mul_left]
            exact finSum_congr (fun j => by change _ + 1 * _ = _; poly_ring_r)
          rw [hfactor, walsh_char_sum_complex uTail]
          by_cases ht : ∀ i : Fin n, uTail i = false
          · have hall : ∀ i : Fin (n + 1), u i = false := Fin.cases hu0 ht
            split
            · rw [Nat.pow_succ, natCast_mul, ofReal_mul,
                  show (natCast 2 : DyadicQ) = 1 + 1 by decide, ofReal_add, ofReal_one]
              poly_ring_r
            · rename_i hn; exact absurd ht hn
          · have hnot : ¬ (∀ i : Fin (n + 1), u i = false) := fun h => ht (fun i => h i.succ)
            split
            · rename_i h; exact absurd h ht
            · exact mul_zero _

/-- Normalized `n`-qubit Hadamard layer `H^{⊗n} = (1/√2)^n · [(-1)^{x·y}]` over `ComplexPair DyadicQ`. -/
def hadLayerN (n : Nat) : Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j => ofReal (DyadicQ.invSqrt2 ^ n) * cSign (f2Dot (basisBits i) (basisBits j))

/-- `H^{⊗n}` is Hermitian (`(H^{⊗n})† = H^{⊗n}`). -/
theorem cAdjoint_hadLayerN (n : Nat) : cAdjoint (hadLayerN n) = hadLayerN n := by
  funext i j; simp only [cAdjoint, hadLayerN, conj_mul, conj_ofReal, cSign_conj, f2Dot_comm]

/-- `H^{⊗n}` is unitary for EVERY `n : Nat`! -/
theorem hadLayerN_unitary (n : Nat) : IsUnitaryMat (hadLayerN n) := by
  have hsq : matMul (hadLayerN n) (hadLayerN n) = matId (2 ^ n) := by
    funext i j; simp only [matMul, hadLayerN, matId]
    have hpull :
        finSum (fun l : Fin (2 ^ n) =>
          (ofReal (DyadicQ.invSqrt2 ^ n) * cSign (f2Dot (basisBits i) (basisBits l))) *
          (ofReal (DyadicQ.invSqrt2 ^ n) * cSign (f2Dot (basisBits l) (basisBits j)))) =
        ofReal ((DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
        finSum (fun l : Fin (2 ^ n) =>
          cSign (f2Dot (basisBits l) (bitVecXor (basisBits i) (basisBits j)))) := by
      rw [← finSum_mul_left]
      refine finSum_congr (fun l => ?_)
      rw [f2Dot_xor_right, cSign_xor, f2Dot_comm (basisBits i) (basisBits l), ofReal_mul]
      poly_ring_r
    rw [hpull, walsh_char_sum_complex]
    by_cases hij : i = j
    · subst hij
      have hz : ∀ k : Fin n, bitVecXor (basisBits i) (basisBits i) k = false := by
        intro k; simp [bitVecXor]
      split
      · rw [show (if i = i then (1 : ComplexPair DyadicQ) else 0) = 1 by simp, ← ofReal_mul]
        have hscale : (DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n) * (natCast (2 ^ n) : DyadicQ) = 1 := by
          have hsq2 : (DyadicQ.sqrt2 ^ n) * (DyadicQ.sqrt2 ^ n) = natCast (2 ^ n) := by
            rw [DyadicQ.sqrt2_pow_sq]; rfl
          have h1 := DyadicQ.sqrt2_pow_mul_invSqrt2_pow n
          rw [← hsq2]
          calc (DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n) * ((DyadicQ.sqrt2 ^ n) * (DyadicQ.sqrt2 ^ n))
              = ((DyadicQ.sqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
                ((DyadicQ.sqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) := by poly_ring_r
            _ = 1 * 1 := by rw [h1]
            _ = 1 := one_mul 1
        rw [hscale, ofReal_one]
      · rename_i hn; exact absurd hz hn
    · have hnz : ¬ (∀ k : Fin n, bitVecXor (basisBits i) (basisBits j) k = false) := by
        intro hall
        apply hij; apply basisBits_injective; funext k
        have hk := hall k; unfold bitVecXor at hk
        cases hi : basisBits i k <;> cases hj : basisBits j k <;> simp [hi, hj] at hk ⊢
      split
      · rename_i h; exact absurd h hnz
      · exact mul_zero _
  exact ⟨by rw [cAdjoint_hadLayerN]; exact hsq, by rw [cAdjoint_hadLayerN]; exact hsq⟩

/-- Any diagonal matrix with fourth-root-of-unity entries `iPow4 (e i)` is unitary. -/
private theorem isUnitaryMat_diag_iPow4 {D : Nat} (e : Fin D → Nat) :
    IsUnitaryMat (fun i j : Fin D => if i = j then iPow4 (e i) else 0) := by
  have hc0 : conj (0 : ComplexPair DyadicQ) = 0 := by ext <;> simp [neg_zero]
  refine ⟨?_, ?_⟩
  · funext i j; simp only [matMul, cAdjoint, matId]
    rw [finSum_eq_single j (fun k hkj => by simp [hkj, mul_zero])]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, iPow4_conj_mul_self]
    · simp only [hij, Ne.symm hij, ↓reduceIte, hc0, zero_mul]
  · funext i j; simp only [matMul, cAdjoint, matId]
    rw [finSum_eq_single i (fun k hki => by simp [Ne.symm hki, zero_mul])]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [mul_comm, iPow4_conj_mul_self]
    · simp only [hij, Ne.symm hij, ↓reduceIte, hc0, mul_zero]

/-- Diagonal quadratic Clifford operator `U_q = diag(i^{q(x)})` over `ComplexPair DyadicQ`. -/
def diagPhaseOp {n : Nat} (inst : HLFInstance n) : Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j => if i = j then iPow4 (hlfQuadMod4 inst (basisBits i)) else 0

theorem diagPhaseOp_unitary {n : Nat} (inst : HLFInstance n) :
    IsUnitaryMat (diagPhaseOp inst) :=
  isUnitaryMat_diag_iPow4 (fun i => hlfQuadMod4 inst (basisBits i))

/-- Output state `|ψ_{A, b}⟩ = H^{⊗n} U_q H^{⊗n} |0^n⟩` of the `n`-qubit HLF quantum circuit. -/
def hlfQuantumState {n : Nat} (inst : HLFInstance n) : CState (2 ^ n) DyadicQ :=
  cMatVec (hadLayerN n) (cMatVec (diagPhaseOp inst) (cMatVec (hadLayerN n) (cStdKet (zeroBasis n))))

theorem hlfQuantumState_unit {n : Nat} (inst : HLFInstance n) :
    cNormSq (hlfQuantumState inst) = 1 := by
  unfold hlfQuantumState
  rw [cNormSq_cMatVec_of_unitary (hadLayerN_unitary n),
      cNormSq_cMatVec_of_unitary (diagPhaseOp_unitary inst),
      cNormSq_cMatVec_of_unitary (hadLayerN_unitary n),
      cNormSq_cStdKet]

/-- Closed-form amplitude formula:
    `⟨z | H^{⊗n} U_q H^{⊗n} |0^n⟩ = (1/2)^n ∑_{x ∈ F_2^n} (-1)^{z · x} i^{q(x)}`. -/
theorem hlfQuantumState_amp_eq {n : Nat} (inst : HLFInstance n) (z : Fin n → Bool) :
    hlfQuantumState inst (basisIndex z) =
      ofReal ((DyadicQ.invSqrt2 ^ n) * (DyadicQ.invSqrt2 ^ n)) *
      finSum (fun idx : Fin (2 ^ n) =>
        cSign (f2Dot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx))) := by
  unfold hlfQuantumState
  rw [cMatVec_cStdKet]
  have h1 : ∀ k : Fin (2 ^ n),
      cMatVec (diagPhaseOp inst) (fun l => hadLayerN n l (zeroBasis n)) k =
      ofReal (DyadicQ.invSqrt2 ^ n) * iPow4 (hlfQuadMod4 inst (basisBits k)) := by
    intro k; unfold cMatVec diagPhaseOp
    rw [finSum_eq_single k (fun l hlk => by simp [Ne.symm hlk, zero_mul])]
    simp only [↓reduceIte, hadLayerN, basisBits_zeroBasis]
    have hdot0 : f2Dot (basisBits k) (fun _ => false) = false := by
      unfold f2Dot
      rw [bgkFinXor_congr (g := fun _ => false) (fun i => Bool.and_false _), bgkFinXor_false]
    rw [hdot0]; change _ * (_ * 1) = _; poly_ring_r
  change finSum (fun k => hadLayerN n (basisIndex z) k *
    cMatVec (diagPhaseOp inst) (fun l => hadLayerN n l (zeroBasis n)) k) = _
  rw [finSum_congr (fun k => by rw [h1 k]), ← finSum_mul_left]
  refine finSum_congr (fun k => ?_)
  simp only [hadLayerN, basisBits_basisIndex, ofReal_mul]
  poly_ring_r

/-- Basis-index XOR involution `x ↦ x ⊕ y` as an explicit permutation `Perm (2 ^ n)`. -/
def xorBasisPerm {n : Nat} (y : Fin n → Bool) : Perm (2 ^ n) where
  toFun := fun idx => basisIndex (bitVecXor (basisBits idx) y)
  invFun := fun idx => basisIndex (bitVecXor (basisBits idx) y)
  left_inv := fun idx => by rw [basisBits_basisIndex, bitVecXor_involutive, basisIndex_basisBits]
  right_inv := fun idx => by rw [basisBits_basisIndex, bitVecXor_involutive, basisIndex_basisBits]

/-- **Fundamental HLF Quantum Phase-Symmetry Theorem (`hlf_quantum_symmetry_identity`)**:
    For ANY `n`, ANY symmetric `A`, ANY `b`, ANY `y ∈ ker_{F_2}(A)`, and ANY output `z`,
    reindexing `x ↦ x ⊕ y` gives `ψ(z) = (-1)^{z · y ⊕ ℓ(y)} · ψ(z)`! -/
theorem hlf_quantum_symmetry_identity {n : Nat} (inst : HLFInstance n)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) (z : Fin n → Bool) :
    hlfQuantumState inst (basisIndex z) =
      cSign (Bool.xor (f2Dot z y) (hlfHiddenLinear inst y)) *
        hlfQuantumState inst (basisIndex z) := by
  rw [hlfQuantumState_amp_eq]
  have hperm := finSum_perm (xorBasisPerm y)
    (fun idx : Fin (2 ^ n) =>
      cSign (f2Dot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx)))
  conv => lhs; rw [← hperm]
  have hterm : ∀ idx : Fin (2 ^ n),
      cSign (f2Dot z (basisBits ((xorBasisPerm y).toFun idx))) *
        iPow4 (hlfQuadMod4 inst (basisBits ((xorBasisPerm y).toFun idx))) =
      cSign (Bool.xor (f2Dot z y) (hlfHiddenLinear inst y)) *
        (cSign (f2Dot z (basisBits idx)) * iPow4 (hlfQuadMod4 inst (basisBits idx))) := by
    intro idx
    simp only [xorBasisPerm, basisBits_basisIndex]
    rw [f2Dot_xor_right, cSign_xor, hlfQuadMod4_xor_kernel inst (basisBits idx) y hy,
        iPow4_mod4, iPow4_add, iPow4_even_eq_sign _ (hlfQuadMod4_even_on_kernel inst y hy)]
    have hhl : (if (hlfQuadMod4 inst y / 2) % 2 = 1 then (-1 : ComplexPair DyadicQ) else 1) =
        cSign (hlfHiddenLinear inst y) := by
      unfold hlfHiddenLinear cSign
      by_cases h : (hlfQuadMod4 inst y / 2) % 2 = 1 <;> simp [h]
    rw [hhl, cSign_xor]
    poly_ring_r
  rw [finSum_congr hterm, finSum_mul_left]
  poly_ring_r

/-- Every invalid output `z` (`¬ SolvesHLF inst z`) has **exact zero** quantum amplitude! -/
theorem hlf_quantum_zero_on_invalid_output {n : Nat} (inst : HLFInstance n)
    (z : Fin n → Bool) (hbad : ¬ SolvesHLF inst z) :
    hlfQuantumState inst (basisIndex z) = 0 := by
  have hfb : solvesHLFBool inst z = false := by
    cases h : solvesHLFBool inst z
    · rfl
    · exact absurd ((solvesHLFBool_eq_true_iff inst z).mp h) hbad
  -- Extract a constructive kernel witness `y` violating `z · y = ℓ(y)` without `Classical.choice`!
  have hex : ∃ y : Fin n → Bool, InHLFKernel inst y ∧ f2Dot z y ≠ hlfHiddenLinear inst y := by
    have hnz : finNatSum (fun idx : Fin (2 ^ n) =>
        if inHLFKernelBool inst (basisBits idx) &&
            Bool.xor (f2Dot z (basisBits idx)) (hlfHiddenLinear inst (basisBits idx)) then 1 else 0) ≠ 0 := by
      unfold solvesHLFBool at hfb; simp only [decide_eq_false_iff_not] at hfb; exact hfb
    have hfind : ∀ {m : Nat} (g : Fin m → Nat), finNatSum g ≠ 0 → ∃ k : Fin m, g k ≠ 0 := by
      intro m g
      induction m with
      | zero => intro h; exact absurd rfl h
      | succ m ih =>
          intro h; simp only [finNatSum] at h
          by_cases hlast : g (Fin.last m) = 0
          · have hpre : finNatSum (fun i : Fin m => g i.castSucc) ≠ 0 := by omega
            obtain ⟨k, hk⟩ := ih (fun i : Fin m => g i.castSucc) hpre
            exact ⟨k.castSucc, hk⟩
          · exact ⟨Fin.last m, hlast⟩
    obtain ⟨idx, hidx⟩ := hfind _ hnz
    refine ⟨basisBits idx, ?_, ?_⟩
    · cases hk : inHLFKernelBool inst (basisBits idx)
      · simp [hk] at hidx
      · exact (inHLFKernelBool_eq_true_iff inst _).mp hk
    · intro heq; rw [heq] at hidx; simp at hidx
  obtain ⟨y, hy, hneq⟩ := hex
  have hsym := hlf_quantum_symmetry_identity inst y hy z
  have hxor : Bool.xor (f2Dot z y) (hlfHiddenLinear inst y) = true := by
    cases hd : f2Dot z y <;> cases hl : hlfHiddenLinear inst y
    · exact absurd (hd.trans hl.symm) hneq
    · rfl
    · rfl
    · exact absurd (hd.trans hl.symm) hneq
  rw [hxor] at hsym
  have hneg : hlfQuantumState inst (basisIndex z) = -hlfQuantumState inst (basisIndex z) := by
    simpa [cSign, neg_mul, one_mul] using hsym
  exact complexPair_eq_zero_of_eq_neg _ hneg

/-- **Part 2 Flagship Theorem (`hlf_quantum_wins_with_certainty`)**:
    For EVERY `n : Nat` and EVERY `HLFInstance n`, the `n`-qubit Clifford circuit
    `H^{⊗n} U_q H^{⊗n} |0^n⟩` outputs a valid HLF solution with **exact probability `1`** (`100%`)! -/
theorem hlf_quantum_wins_with_certainty {n : Nat} (inst : HLFInstance n) :
    finSum (fun idx : Fin (2 ^ n) =>
      if solvesHLFBool inst (basisBits idx) then normSq (hlfQuantumState inst idx) else (0 : DyadicQ)) = 1 := by
  have heq :
      finSum (fun idx : Fin (2 ^ n) =>
        if solvesHLFBool inst (basisBits idx) then normSq (hlfQuantumState inst idx) else (0 : DyadicQ)) =
      cNormSq (hlfQuantumState inst) := by
    unfold cNormSq
    refine finSum_congr (fun idx => ?_)
    cases hs : solvesHLFBool inst (basisBits idx) with
    | true => rfl
    | false =>
        have hbad : ¬ SolvesHLF inst (basisBits idx) := fun h => by
          have := (solvesHLFBool_eq_true_iff inst (basisBits idx)).mpr h
          rw [hs] at this; cases this
        have hamp := hlf_quantum_zero_on_invalid_output inst (basisBits idx) hbad
        rw [basisIndex_basisBits] at hamp
        rw [hamp]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]; rfl
  rw [heq, hlfQuantumState_unit]

end GeneralHLF

/-! ### Part 3: 2D `L × L` Grid Geometry & Explicit Depth-6 Nearest-Neighbor `QNC^0` Factorization -/

section Grid2DQNC0

/-- A site `(row, col)` on the 2D `L × L` grid. -/
abbrev Grid2DSite (L : Nat) := Fin L × Fin L

/-- 2D nearest-neighbor adjacency on the `L × L` grid (Manhattan distance `1`). -/
def IsGridNeighbor {L : Nat} (p q : Grid2DSite L) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

theorem isGridNeighbor_symm {L : Nat} {p q : Grid2DSite L} (h : IsGridNeighbor p q) :
    IsGridNeighbor q p := by
  rcases h with ⟨hr, h1 | h2⟩ | ⟨hc, h1 | h2⟩
  · exact Or.inl ⟨hr.symm, Or.inr h1⟩
  · exact Or.inl ⟨hr.symm, Or.inl h2⟩
  · exact Or.inr ⟨hc.symm, Or.inr h1⟩
  · exact Or.inr ⟨hc.symm, Or.inl h2⟩

theorem isGridNeighbor_ne {L : Nat} {p q : Grid2DSite L} (h : IsGridNeighbor p q) : p ≠ q := by
  intro heq; subst heq
  rcases h with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩ <;> omega

instance instDecidableIsGridNeighbor {L : Nat} (p q : Grid2DSite L) :
    Decidable (IsGridNeighbor p q) := by
  unfold IsGridNeighbor; infer_instance

/-- An `HLFInstance (L * L)` is 2D-grid-supported if every off-diagonal nonzero entry `A_{ij}`
    connects two nearest-neighbor grid sites on the `L × L` grid. -/
def IsGridSupported (L : Nat) (inst : HLFInstance (L * L)) : Prop :=
  ∀ i j : Fin (L * L), i ≠ j → inst.A i j = true → IsGridNeighbor (splitIdx i) (splitIdx j)

/-- Explicit 4-edge-coloring of the 2D `L × L` grid:
    - Color `0`: horizontal even edges `(r, 2k) — (r, 2k+1)`
    - Color `1`: horizontal odd edges  `(r, 2k+1) — (r, 2k+2)`
    - Color `2`: vertical even edges   `(2k, c) — (2k+1, c)`
    - Color `3`: vertical odd edges    `(2k+1, c) — (2k+2, c)`. -/
def gridColorPartner {L : Nat} (color : Fin 4) (p : Grid2DSite L) : Option (Grid2DSite L) :=
  match color.val with
  | 0 =>
      if p.2.val % 2 = 0 then
        if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
      else
        if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | 1 =>
      if p.2.val % 2 = 1 then
        if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
      else
        if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none
  | 2 =>
      if p.1.val % 2 = 0 then
        if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
      else
        if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | _ =>
      if p.1.val % 2 = 1 then
        if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
      else
        if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none

/-- Each color class `gridColorPartner color` is a strict 2D nearest-neighbor **matching**
    (symmetric partial involution with zero shared qubits across edges in the same layer!). -/
theorem gridColorPartner_matching {L : Nat} (color : Fin 4) (p q : Grid2DSite L)
    (h : gridColorPartner color p = some q) :
    gridColorPartner color q = some p ∧ IsGridNeighbor p q := by
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  rcases hc with h0 | h1 | h2 | h3
  · unfold gridColorPartner at h ⊢; rw [h0] at h ⊢
    by_cases hp : p.2.val % 2 = 0
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hlt; cases h
        have hq : ¬ (p.2.val + 1) % 2 = 0 := by omega
        have hpos : 0 < p.2.val + 1 := by omega
        simp only [hq, ↓reduceIte, hpos, Nat.add_sub_cancel]
        exact ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · cases h
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hpos; cases h
        have hq : (p.2.val - 1) % 2 = 0 := by omega
        have hlt : p.2.val - 1 + 1 < L := by have := p.2.isLt; omega
        simp only [hq, ↓reduceIte, hlt, ↓reduceDIte]
        refine ⟨?_, Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        congr 1; apply Prod.ext; · rfl
        · apply Fin.ext; dsimp only; omega
      · cases h
  · unfold gridColorPartner at h ⊢; rw [h1] at h ⊢
    by_cases hp : p.2.val % 2 = 1
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hlt; cases h
        have hq : ¬ (p.2.val + 1) % 2 = 1 := by omega
        have hpos : 0 < p.2.val + 1 := by omega
        simp only [hq, ↓reduceIte, hpos, ↓reduceDIte, Nat.add_sub_cancel]
        exact ⟨trivial, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · cases h
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hpos; cases h
        have hq : (p.2.val - 1) % 2 = 1 := by omega
        have hlt : p.2.val - 1 + 1 < L := by have := p.2.isLt; omega
        simp only [hq, ↓reduceIte, hlt, ↓reduceDIte]
        refine ⟨?_, Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        congr 1; apply Prod.ext; · rfl
        · apply Fin.ext; dsimp only; omega
      · cases h
  · unfold gridColorPartner at h ⊢; rw [h2] at h ⊢
    by_cases hp : p.1.val % 2 = 0
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hlt; cases h
        have hq : ¬ (p.1.val + 1) % 2 = 0 := by omega
        have hpos : 0 < p.1.val + 1 := by omega
        simp only [hq, ↓reduceIte, hpos, ↓reduceDIte, Nat.add_sub_cancel]
        exact ⟨trivial, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · cases h
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hpos; cases h
        have hq : (p.1.val - 1) % 2 = 0 := by omega
        have hlt : p.1.val - 1 + 1 < L := by have := p.1.isLt; omega
        simp only [hq, ↓reduceIte, hlt, ↓reduceDIte]
        refine ⟨?_, Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
      · cases h
  · unfold gridColorPartner at h ⊢; rw [h3] at h ⊢
    by_cases hp : p.1.val % 2 = 1
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hlt; cases h
        have hq : ¬ (p.1.val + 1) % 2 = 1 := by omega
        have hpos : 0 < p.1.val + 1 := by omega
        simp only [hq, ↓reduceIte, hpos, ↓reduceDIte, Nat.add_sub_cancel]
        exact ⟨trivial, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · cases h
    · simp only [hp, ↓reduceIte] at h
      split at h
      · rename_i hpos; cases h
        have hq : (p.1.val - 1) % 2 = 1 := by omega
        have hlt : p.1.val - 1 + 1 < L := by have := p.1.isLt; omega
        simp only [hq, ↓reduceIte, hlt, ↓reduceDIte]
        refine ⟨?_, Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩⟩
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
      · cases h

/-- Directed (`i < j`) edge-color predicate on `Fin (L * L)`. -/
def isGridColorEdge {L : Nat} (color : Fin 4) (i j : Fin (L * L)) : Bool :=
  let p := splitIdx i
  let q := splitIdx j
  match color.val with
  | 0 => decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ p.2.val % 2 = 0)
  | 1 => decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val ∧ p.2.val % 2 = 1)
  | 2 => decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ p.1.val % 2 = 0)
  | _ => decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ p.1.val % 2 = 1)

theorem encodePair_lt_of_gridColorEdge {L : Nat} (color : Fin 4) {i j : Fin (L * L)}
    (h : isGridColorEdge color i j = true) : i.val < j.val := by
  have hi : i = encodePair (splitIdx i) := (encodePair_splitIdx i).symm
  have hj : j = encodePair (splitIdx j) := (encodePair_splitIdx j).symm
  have hval : i.val = (splitIdx i).1.val * L + (splitIdx i).2.val ∧
      j.val = (splitIdx j).1.val * L + (splitIdx j).2.val :=
    ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩
  have hL : 0 < L := pos_right_of_fin_mul i
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  unfold isGridColorEdge at h
  rcases hc with hc | hc | hc | hc
  · rw [hc] at h; simp only [decide_eq_true_eq] at h; rw [h.1] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h; rw [h.1] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h
    rw [h.1, ← h.2.1] at hval; rw [Nat.add_mul, Nat.one_mul] at hval; omega
  · rw [hc] at h; simp only [decide_eq_true_eq] at h
    rw [h.1, ← h.2.1] at hval; rw [Nat.add_mul, Nat.one_mul] at hval; omega

/-- Every oriented grid edge `i < j` with `IsGridNeighbor (splitIdx i) (splitIdx j)` belongs
    to **exactly one** of the 4 parallel matching colors! -/
theorem gridColorEdge_partition {L : Nat} {i j : Fin (L * L)}
    (hlt : i.val < j.val) (hn : IsGridNeighbor (splitIdx i) (splitIdx j)) :
    bNat (isGridColorEdge ⟨0, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨1, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨2, by decide⟩ i j) +
    bNat (isGridColorEdge ⟨3, by decide⟩ i j) = 1 := by
  have hi : i.val = (splitIdx i).1.val * L + (splitIdx i).2.val :=
    congrArg Fin.val (encodePair_splitIdx i).symm
  have hj : j.val = (splitIdx j).1.val * L + (splitIdx j).2.val :=
    congrArg Fin.val (encodePair_splitIdx j).symm
  have hL : 0 < L := pos_right_of_fin_mul i
  unfold isGridColorEdge
  rcases hn with ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩
  · have hp : (splitIdx i).2.val % 2 = 0 ∨ (splitIdx i).2.val % 2 = 1 := by omega
    have hneq_c : (splitIdx i).2 ≠ (splitIdx j).2 := fun e => by rw [e] at hc1; omega
    rcases hp with h | h
    · have h0 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 0) = true :=
        decide_eq_true ⟨hr, hc1, h⟩
      have h1 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => by omega)
      have h2 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      have h3 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      dsimp only; rw [h0, h1, h2, h3]; rfl
    · have h0 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => by omega)
      have h1 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 1) = true :=
        decide_eq_true ⟨hr, hc1, h⟩
      have h2 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      have h3 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_c t.1)
      dsimp only; rw [h0, h1, h2, h3]; rfl
  · rw [hr] at hi; omega
  · have hp : (splitIdx i).1.val % 2 = 0 ∨ (splitIdx i).1.val % 2 = 1 := by omega
    have hneq_r : (splitIdx i).1 ≠ (splitIdx j).1 := fun e => by rw [e] at hr1; omega
    rcases hp with h | h
    · have h0 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h1 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h2 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 0) = true :=
        decide_eq_true ⟨hc, hr1, h⟩
      have h3 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 1) = false :=
        decide_eq_false (fun t => by omega)
      dsimp only; rw [h0, h1, h2, h3]; rfl
    · have h0 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 0) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h1 : decide ((splitIdx i).1 = (splitIdx j).1 ∧ (splitIdx i).2.val + 1 = (splitIdx j).2.val ∧ (splitIdx i).2.val % 2 = 1) = false :=
        decide_eq_false (fun t => hneq_r t.1)
      have h2 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 0) = false :=
        decide_eq_false (fun t => by omega)
      have h3 : decide ((splitIdx i).2 = (splitIdx j).2 ∧ (splitIdx i).1.val + 1 = (splitIdx j).1.val ∧ (splitIdx i).1.val % 2 = 1) = true :=
        decide_eq_true ⟨hc, hr1, h⟩
      dsimp only; rw [h0, h1, h2, h3]; rfl
  · rw [hc] at hi
    have : (splitIdx i).1.val * L ≥ ((splitIdx j).1.val + 1) * L := by
      rw [← hr2]; exact Nat.le_refl _
    rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- Every oriented edge in color `c` matches `gridColorPartner c`. -/
theorem isGridColorEdge_implies_partner {L : Nat} (color : Fin 4) {i j : Fin (L * L)}
    (h : isGridColorEdge color i j = true) :
    gridColorPartner color (splitIdx i) = some (splitIdx j) := by
  have hc : color.val = 0 ∨ color.val = 1 ∨ color.val = 2 ∨ color.val = 3 := by
    have := color.isLt; omega
  unfold isGridColorEdge at h
  unfold gridColorPartner
  rcases hc with hc | hc | hc | hc
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (splitIdx i).2.val + 1 < L := by rw [h.2.1]; exact (splitIdx j).2.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact h.1
    · exact Fin.ext h.2.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (splitIdx i).2.val + 1 < L := by rw [h.2.1]; exact (splitIdx j).2.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact h.1
    · exact Fin.ext h.2.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (splitIdx i).1.val + 1 < L := by rw [h.2.1]; exact (splitIdx j).1.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact Fin.ext h.2.1
    · exact h.1
  · rw [hc] at h ⊢; simp only [decide_eq_true_eq] at h
    have hlt : (splitIdx i).1.val + 1 < L := by rw [h.2.1]; exact (splitIdx j).1.isLt
    simp only [h.2.2, ↓reduceIte, hlt, ↓reduceDIte]; congr 1; apply Prod.ext
    · exact Fin.ext h.2.1
    · exact h.1

/-- Depth-1 single-qubit diagonal Clifford layer `⊗_v S_v^{A_{vv}} Z_v^{b_v}`. -/
def diagSingleQubitLayer {n : Nat} (inst : HLFInstance n) :
    Mat (2 ^ n) (2 ^ n) (ComplexPair DyadicQ) :=
  fun i j =>
    if i = j then
      let x := basisBits i
      iPow4 (finNatSum (fun v : Fin n => bNat (inst.A v v && x v)) +
        2 * finNatSum (fun v : Fin n => bNat (inst.b v && x v)))
    else 0

/-- Depth-1 parallel 2D nearest-neighbor `CZ` layer for edge-matching color `c ∈ {0, 1, 2, 3}`:
    executes disjoint `CZ_{p, q}^{A_{p, q}}` gates across all matched pairs of color `c`. -/
def gridColorCZLayer (L : Nat) (inst : HLFInstance (L * L)) (color : Fin 4) :
    Mat (2 ^ (L * L)) (2 ^ (L * L)) (ComplexPair DyadicQ) :=
  fun i j =>
    if i = j then
      let x := basisBits i
      iPow4 (2 * finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
        if isGridColorEdge color u v then bNat (inst.A u v && x u && x v) else 0)))
    else 0

theorem diagSingleQubitLayer_unitary {n : Nat} (inst : HLFInstance n) :
    IsUnitaryMat (diagSingleQubitLayer inst) :=
  isUnitaryMat_diag_iPow4 (fun i =>
    finNatSum (fun v : Fin n => bNat (inst.A v v && basisBits i v)) +
    2 * finNatSum (fun v : Fin n => bNat (inst.b v && basisBits i v)))

theorem gridColorCZLayer_unitary (L : Nat) (inst : HLFInstance (L * L)) (color : Fin 4) :
    IsUnitaryMat (gridColorCZLayer L inst color) :=
  isUnitaryMat_diag_iPow4 (fun i =>
    2 * finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
      if isGridColorEdge color u v then bNat (inst.A u v && basisBits i u && basisBits i v) else 0)))

/-- Explicit **depth-6** 2D nearest-neighbor Clifford `QNC^0` circuit unitary on `L × L` qubits:
    - Layer 1: Single-qubit `⊗_v (S^{A_{vv}} Z^{b_v} H)_v` (`diagSingleQubitLayer · hadLayerN`)
    - Layer 2: Horizontal-even nearest-neighbor `CZ` matching (`color = 0`)
    - Layer 3: Horizontal-odd nearest-neighbor `CZ` matching  (`color = 1`)
    - Layer 4: Vertical-even nearest-neighbor `CZ` matching   (`color = 2`)
    - Layer 5: Vertical-odd nearest-neighbor `CZ` matching    (`color = 3`)
    - Layer 6: Single-qubit `H^{⊗ L²}` measurement basis rotation (`hadLayerN`). -/
def depth6QNC0Mat (L : Nat) (inst : HLFInstance (L * L)) :
    Mat (2 ^ (L * L)) (2 ^ (L * L)) (ComplexPair DyadicQ) :=
  let layer1 := matMul (diagSingleQubitLayer inst) (hadLayerN (L * L))
  let layer2 := matMul (gridColorCZLayer L inst ⟨0, by decide⟩) layer1
  let layer3 := matMul (gridColorCZLayer L inst ⟨1, by decide⟩) layer2
  let layer4 := matMul (gridColorCZLayer L inst ⟨2, by decide⟩) layer3
  let layer5 := matMul (gridColorCZLayer L inst ⟨3, by decide⟩) layer4
  matMul (hadLayerN (L * L)) layer5

theorem depth6QNC0Mat_unitary (L : Nat) (inst : HLFInstance (L * L)) :
    IsUnitaryMat (depth6QNC0Mat L inst) :=
  isUnitaryMat_matMul (hadLayerN_unitary _)
    (isUnitaryMat_matMul (gridColorCZLayer_unitary _ _ _)
      (isUnitaryMat_matMul (gridColorCZLayer_unitary _ _ _)
        (isUnitaryMat_matMul (gridColorCZLayer_unitary _ _ _)
          (isUnitaryMat_matMul (gridColorCZLayer_unitary _ _ _)
            (isUnitaryMat_matMul (diagSingleQubitLayer_unitary _) (hadLayerN_unitary _))))))

/-- Helper: product of two diagonal `iPow4` matrices adds their exponents. -/
private theorem matMul_diag_iPow4 {D : Nat} (e1 e2 : Fin D → Nat) :
    matMul (fun i j => if i = j then iPow4 (e1 i) else 0)
           (fun i j => if i = j then iPow4 (e2 i) else 0) =
    (fun i j => if i = j then iPow4 (e1 i + e2 i) else 0) := by
  funext i j; simp only [matMul]
  rw [finSum_eq_single i (fun k hki => by simp [Ne.symm hki, zero_mul])]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, iPow4_add]
  · simp only [hij, ↓reduceIte, mul_zero]

/-- **Depth-6 2D Nearest-Neighbor Factorization Theorem (`grid_hlf_factors_depth6_qnc0`)**:
    For EVERY `L : Nat` and EVERY 2D-grid-supported `HLFInstance (L * L)`, the depth-6
    2D nearest-neighbor Clifford circuit `depth6QNC0Mat L inst` applied to `|0^{L²}⟩`
    produces the exact state `hlfQuantumState inst`! -/
theorem grid_hlf_factors_depth6_qnc0 (L : Nat) (inst : HLFInstance (L * L))
    (hgrid : IsGridSupported L inst) :
    cMatVec (depth6QNC0Mat L inst) (cStdKet (zeroBasis (L * L))) = hlfQuantumState inst := by
  have hdiag :
      matMul (gridColorCZLayer L inst ⟨3, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
            (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)))) =
      diagPhaseOp inst := by
    let eS : Fin (2 ^ (L * L)) → Nat := fun i =>
      finNatSum (fun v : Fin (L * L) => bNat (inst.A v v && basisBits i v)) +
      2 * finNatSum (fun v : Fin (L * L) => bNat (inst.b v && basisBits i v))
    let eC : Fin 4 → Fin (2 ^ (L * L)) → Nat := fun c i =>
      2 * finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
        if isGridColorEdge c u v then bNat (inst.A u v && basisBits i u && basisBits i v) else 0))
    have h01 : matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst) =
        (fun i j => if i = j then iPow4 (eC ⟨0, by decide⟩ i + eS i) else 0) :=
      matMul_diag_iPow4 (eC ⟨0, by decide⟩) eS
    have h02 : matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)) =
        (fun i j => if i = j then iPow4 (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i)) else 0) := by
      rw [h01]; exact matMul_diag_iPow4 (eC ⟨1, by decide⟩) _
    have h03 : matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst))) =
        (fun i j => if i = j then
          iPow4 (eC ⟨2, by decide⟩ i + (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i))) else 0) := by
      rw [h02]; exact matMul_diag_iPow4 (eC ⟨2, by decide⟩) _
    have h04 : matMul (gridColorCZLayer L inst ⟨3, by decide⟩)
        (matMul (gridColorCZLayer L inst ⟨2, by decide⟩)
          (matMul (gridColorCZLayer L inst ⟨1, by decide⟩)
            (matMul (gridColorCZLayer L inst ⟨0, by decide⟩) (diagSingleQubitLayer inst)))) =
        (fun i j => if i = j then
          iPow4 (eC ⟨3, by decide⟩ i + (eC ⟨2, by decide⟩ i +
            (eC ⟨1, by decide⟩ i + (eC ⟨0, by decide⟩ i + eS i)))) else 0) := by
      rw [h03]; exact matMul_diag_iPow4 (eC ⟨3, by decide⟩) _
    rw [h04]
    funext i j; simp only [diagPhaseOp]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      unfold hlfQuadMod4
      rw [iPow4_mod4]
      congr 1
      let x := basisBits i
      have hedge_eq :
          finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨3, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨2, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨1, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) +
          finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
            if isGridColorEdge ⟨0, by decide⟩ u v then bNat (inst.A u v && x u && x v) else 0)) =
          finNatSum (fun u : Fin (L * L) => finNatSum (fun v : Fin (L * L) =>
            if u.val < v.val then bNat (inst.A u v && x u && x v) else 0)) := by
        simp only [← finNatSum_add]
        refine finNatSum_congr (fun u => finNatSum_congr (fun v => ?_))
        cases hA : inst.A u v with
        | false =>
            simp only [Bool.false_and, bNat, Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero]
        | true =>
            by_cases hlt : u.val < v.val
            · have hne : u ≠ v := fun e => by subst e; omega
              have hpart := gridColorEdge_partition hlt (hgrid u v hne hA)
              simp only [hlt, ↓reduceIte]
              cases c0 : isGridColorEdge ⟨0, by decide⟩ u v <;>
              cases c1 : isGridColorEdge ⟨1, by decide⟩ u v <;>
              cases c2 : isGridColorEdge ⟨2, by decide⟩ u v <;>
              cases c3 : isGridColorEdge ⟨3, by decide⟩ u v <;>
              rw [c0, c1, c2, c3] at hpart <;>
              simp only [bNat, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add] at hpart ⊢ <;>
              omega
            · have hc0 : isGridColorEdge ⟨0, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨0, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc1 : isGridColorEdge ⟨1, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨1, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc2 : isGridColorEdge ⟨2, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨2, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              have hc3 : isGridColorEdge ⟨3, by decide⟩ u v = false := by
                cases h : isGridColorEdge ⟨3, by decide⟩ u v
                · rfl
                · exact absurd (encodePair_lt_of_gridColorEdge _ h) hlt
              rw [hc0, hc1, hc2, hc3]
              simp only [hlt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      dsimp only [eC, eS]
      dsimp only [x] at hedge_eq
      unfold hlfQuadRaw
      omega
    · simp [hij]
  have hmat : depth6QNC0Mat L inst =
      matMul (hadLayerN (L * L)) (matMul (diagPhaseOp inst) (hadLayerN (L * L))) := by
    unfold depth6QNC0Mat; dsimp only
    rw [← matMul_assoc (gridColorCZLayer L inst ⟨0, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨1, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨2, by decide⟩),
        ← matMul_assoc (gridColorCZLayer L inst ⟨3, by decide⟩),
        hdiag]
  rw [hmat, cMatVec_matMul, cMatVec_matMul]
  rfl

/-- **Depth-6 2D Nearest-Neighbor `QNC^0` Exact Solver (`depth6_qnc0_solves_2d_hlf_with_certainty`)**:
    For EVERY `L : Nat` and EVERY 2D-grid-supported `HLFInstance (L * L)`, the explicit
    depth-6 2D nearest-neighbor Clifford circuit succeeds with **exact probability `1`**! -/
theorem depth6_qnc0_solves_2d_hlf_with_certainty (L : Nat) (inst : HLFInstance (L * L))
    (hgrid : IsGridSupported L inst) :
    finSum (fun idx : Fin (2 ^ (L * L)) =>
      if solvesHLFBool inst (basisBits idx) then
        normSq (cMatVec (depth6QNC0Mat L inst) (cStdKet (zeroBasis (L * L))) idx)
      else (0 : DyadicQ)) = 1 := by
  rw [grid_hlf_factors_depth6_qnc0 L inst hgrid]
  exact hlf_quantum_wins_with_certainty inst

end Grid2DQNC0

/-! ### Part 4: 3-Quadrant Subdivided-Star Embedding of GHZ into `2D-HLF` on `(4m + 1) × (4m + 1)` -/

section Star3Embedding

/-- Grid side length `L = 4m + 1` for the 3-quadrant subdivided-star family. -/
def starL (m : Nat) : Nat := 4 * m + 1

/-- Index space `Fin m × Fin m` for each of the three disjoint `m × m` leaf boxes `Q_0, Q_1, Q_2`. -/
abbrev QBox (m : Nat) := Fin m × Fin m

/-- Center vertex `(2m, 2m)` of the 3-quadrant subdivided star on `(4m + 1) × (4m + 1)`. -/
def starCenter (m : Nat) : Grid2DSite (starL m) :=
  (⟨2 * m, by unfold starL; omega⟩, ⟨2 * m, by unfold starL; omega⟩)

/-- Top-left leaf box `Q_0`: `(2 a_0, 2 b_0)`. -/
def leaf0 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

/-- Top-right leaf box `Q_1`: `(2 a_1, 2m + 2 + 2 b_1)`. -/
def leaf1 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * m + 2 + 2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

/-- Bottom-right leaf box `Q_2`: `(2m + 2 + 2 a_2, 2m + 2 + 2 b_2)`. -/
def leaf2 (m : Nat) (q : QBox m) : Grid2DSite (starL m) :=
  (⟨2 * m + 2 + 2 * q.1.val, by have := q.1.isLt; unfold starL; omega⟩,
   ⟨2 * m + 2 + 2 * q.2.val, by have := q.2.isLt; unfold starL; omega⟩)

theorem leaf0_inj (m : Nat) {p q : QBox m} (h : leaf0 m p = leaf0 m q) : p = q := by
  have h1 : 2 * p.1.val = 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * p.2.val = 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf1_inj (m : Nat) {p q : QBox m} (h : leaf1 m p = leaf1 m q) : p = q := by
  have h1 : 2 * p.1.val = 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * m + 2 + 2 * p.2.val = 2 * m + 2 + 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf2_inj (m : Nat) {p q : QBox m} (h : leaf2 m p = leaf2 m q) : p = q := by
  have h1 : 2 * m + 2 + 2 * p.1.val = 2 * m + 2 + 2 * q.1.val := congrArg (fun s => s.1.val) h
  have h2 : 2 * m + 2 + 2 * p.2.val = 2 * m + 2 + 2 * q.2.val := congrArg (fun s => s.2.val) h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem leaf_pairwise_ne (m : Nat) (q0 q1 q2 : QBox m) :
    leaf0 m q0 ≠ leaf1 m q1 ∧ leaf0 m q0 ≠ leaf2 m q2 ∧ leaf1 m q1 ≠ leaf2 m q2 ∧
    leaf0 m q0 ≠ starCenter m ∧ leaf1 m q1 ≠ starCenter m ∧ leaf2 m q2 ≠ starCenter m := by
  have ha0 := q0.1.isLt; have hb0 := q0.2.isLt
  have ha1 := q1.1.isLt; have hb1 := q1.2.isLt
  have ha2 := q2.1.isLt; have hb2 := q2.2.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg (fun s => s.2.val) h; dsimp [leaf0, leaf1] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf0, leaf2] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf1, leaf2] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf0, starCenter] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf1, starCenter] at this; omega
  · intro h; have := congrArg (fun s => s.1.val) h; dsimp [leaf2, starCenter] at this; omega

/-- Closed-form membership predicates for the 3 vertex-disjoint L-shaped arms (excluding center). -/
def inArm0 (m : Nat) (q0 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.1.val = 2 * m ∧ 2 * q0.2.val ≤ p.2.val ∧ p.2.val < 2 * m) ∨
          (p.2.val = 2 * q0.2.val ∧ 2 * q0.1.val ≤ p.1.val ∧ p.1.val < 2 * m))

def inArm1 (m : Nat) (q1 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.1.val = 2 * m ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q1.2.val) ∨
          (p.2.val = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ p.1.val ∧ p.1.val < 2 * m))

def inArm2 (m : Nat) (q2 : QBox m) (p : Grid2DSite (starL m)) : Bool :=
  decide ((p.2.val = 2 * m ∧ 2 * m < p.1.val ∧ p.1.val ≤ 2 * m + 2 + 2 * q2.1.val) ∨
          (p.1.val = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q2.2.val))

theorem star3_arms_disjoint (m : Nat) (q0 q1 q2 : QBox m) (p : Grid2DSite (starL m)) :
    (p = starCenter m → inArm0 m q0 p = false ∧ inArm1 m q1 p = false ∧ inArm2 m q2 p = false) ∧
    (inArm0 m q0 p = true → inArm1 m q1 p = false ∧ inArm2 m q2 p = false) ∧
    (inArm1 m q1 p = true → inArm2 m q2 p = false) := by
  have hb0 := q0.2.isLt; have hb1 := q1.2.isLt; have ha2 := q2.1.isLt
  unfold inArm0 inArm1 inArm2 starCenter
  refine ⟨?_, ?_, ?_⟩
  · intro hp; subst hp; simp
  · intro h0; simp only [decide_eq_true_eq] at h0
    simp only [decide_eq_false_iff_not]; constructor <;> omega
  · intro h1; simp only [decide_eq_true_eq] at h1
    simp only [decide_eq_false_iff_not]; omega

/-- Horizontal unit grid edge `(r, c) — (r, c + 1)` active in the 3-quadrant star. -/
def star3HorizEdge (m : Nat) (q0 q1 q2 : QBox m) (r c : Nat) : Bool :=
  decide ((r = 2 * m ∧ 2 * q0.2.val ≤ c ∧ c < 2 * m) ∨
          (r = 2 * m ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q1.2.val) ∨
          (r = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m ≤ c ∧ c < 2 * m + 2 + 2 * q2.2.val))

/-- Vertical unit grid edge `(r, c) — (r + 1, c)` active in the 3-quadrant star. -/
def star3VertEdge (m : Nat) (q0 q1 q2 : QBox m) (r c : Nat) : Bool :=
  decide ((c = 2 * q0.2.val ∧ 2 * q0.1.val ≤ r ∧ r < 2 * m) ∨
          (c = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ r ∧ r < 2 * m) ∨
          (c = 2 * m ∧ 2 * m ≤ r ∧ r < 2 * m + 2 + 2 * q2.1.val))

/-- Symmetric 2D nearest-neighbor edge predicate of the 3-quadrant subdivided star. -/
def star3Edge (m : Nat) (q0 q1 q2 : QBox m) (p q : Grid2DSite (starL m)) : Bool :=
  (decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) && star3HorizEdge m q0 q1 q2 p.1.val p.2.val) ||
  (decide (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) && star3HorizEdge m q0 q1 q2 q.1.val q.2.val) ||
  (decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) && star3VertEdge m q0 q1 q2 p.1.val p.2.val) ||
  (decide (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) && star3VertEdge m q0 q1 q2 q.1.val q.2.val)

theorem star3Edge_symm (m : Nat) (q0 q1 q2 : QBox m) (p q : Grid2DSite (starL m)) :
    star3Edge m q0 q1 q2 p q = star3Edge m q0 q1 q2 q p := by
  unfold star3Edge
  have h1 : decide (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) = decide (q.1 = p.1 ∧ p.2.val + 1 = q.2.val) := by
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h, Ne.symm h]
  have h2 : decide (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) = decide (q.1 = p.1 ∧ q.2.val + 1 = p.2.val) := by
    by_cases h : p.1 = q.1
    · simp [h]
    · simp [h, Ne.symm h]
  have h3 : decide (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) = decide (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) := by
    by_cases h : p.2 = q.2
    · simp [h]
    · simp [h, Ne.symm h]
  have h4 : decide (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) = decide (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) := by
    by_cases h : p.2 = q.2
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1, h2, h3, h4]
  generalize (decide (q.1 = p.1 ∧ p.2.val + 1 = q.2.val) && star3HorizEdge m q0 q1 q2 p.1.val p.2.val) = a
  generalize (decide (q.1 = p.1 ∧ q.2.val + 1 = p.2.val) && star3HorizEdge m q0 q1 q2 q.1.val q.2.val) = b
  generalize (decide (q.2 = p.2 ∧ p.1.val + 1 = q.1.val) && star3VertEdge m q0 q1 q2 p.1.val p.2.val) = c
  generalize (decide (q.2 = p.2 ∧ q.1.val + 1 = p.1.val) && star3VertEdge m q0 q1 q2 q.1.val q.2.val) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem star3Edge_isGridNeighbor (m : Nat) (q0 q1 q2 : QBox m) {p q : Grid2DSite (starL m)}
    (h : star3Edge m q0 q1 q2 p q = true) : IsGridNeighbor p q := by
  unfold star3Edge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩)
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr h2⟩
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr h2⟩

/-- Diagonal bits of the 3-quadrant star HLF instance: `x_0` at `leaf0`, `x_1` at `leaf1`,
    `x_2` at `leaf2`, and `false` elsewhere. -/
def star3Diag (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) (p : Grid2DSite (starL m)) : Bool :=
  if p = leaf0 m q0 then x0
  else if p = leaf1 m q1 then x1
  else if p = leaf2 m q2 then x2
  else false

/-- Explicit 2D-grid-supported `HLFInstance ((4m + 1) * (4m + 1))` embedding the 3-partite GHZ game! -/
def star3HLF (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    HLFInstance (starL m * starL m) where
  A := fun i j =>
    if i = j then star3Diag m q0 q1 q2 x0 x1 x2 (splitIdx i)
    else star3Edge m q0 q1 q2 (splitIdx i) (splitIdx j)
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]; exact star3Edge_symm m q0 q1 q2 _ _
  b := fun _ => false

theorem star3HLF_gridSupported (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    IsGridSupported (starL m) (star3HLF m q0 q1 q2 x0 x1 x2) := by
  intro i j hne hA
  unfold star3HLF at hA
  simp only [hne, ↓reduceIte] at hA
  exact star3Edge_isGridNeighbor m q0 q1 q2 hA

/-- Explicit kernel vector `y*(x0, x1, x2)` supported on the 3-quadrant subdivided star:
    `1` at center and all even-parity arm vertices, `x_k` at odd-parity vertices of arm `k`. -/
def star3KernelSite (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool)
    (p : Grid2DSite (starL m)) : Bool :=
  let isOdd : Bool := decide ((p.1.val + p.2.val) % 2 = 1)
  if p = starCenter m then true
  else if inArm0 m q0 p then (if isOdd then x0 else true)
  else if inArm1 m q1 p then (if isOdd then x1 else true)
  else if inArm2 m q2 p then (if isOdd then x2 else true)
  else false

def star3Kernel (m : Nat) (q0 q1 q2 : QBox m) (x0 x1 x2 : Bool) :
    Fin (starL m * starL m) → Bool :=
  fun i => star3KernelSite m q0 q1 q2 x0 x1 x2 (splitIdx i)

/-- Helper: collapsing a grid-wide `bgkFinXor` supported within the 5-point von Neumann stencil
    `{p, left, right, up, down}` to the XOR of those at most 5 sites! -/
private theorem bgkFinXor_stencil5 {L : Nat} (p : Grid2DSite L) (f : Grid2DSite L → Bool)
    (hsupp : ∀ q : Grid2DSite L, q ≠ p → ¬ IsGridNeighbor p q → f q = false) :
    bgkFinXor (fun j : Fin (L * L) => f (splitIdx j)) =
      Bool.xor (f p)
        (Bool.xor
          (Bool.xor (if h : 0 < p.2.val then f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false)
                    (if h : p.2.val + 1 < L then f (p.1, ⟨p.2.val + 1, h⟩) else false))
          (Bool.xor (if h : 0 < p.1.val then f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false)
                    (if h : p.1.val + 1 < L then f (⟨p.1.val + 1, h⟩, p.2) else false))) := by
  let g0 : Fin (L * L) → Bool := fun j => if j = encodePair p then f p else false
  let gL : Fin (L * L) → Bool := fun j =>
    if h : 0 < p.2.val then
      if j = encodePair (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) then
        f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
      else false
    else false
  let gR : Fin (L * L) → Bool := fun j =>
    if h : p.2.val + 1 < L then
      if j = encodePair (p.1, ⟨p.2.val + 1, h⟩) then f (p.1, ⟨p.2.val + 1, h⟩) else false
    else false
  let gU : Fin (L * L) → Bool := fun j =>
    if h : 0 < p.1.val then
      if j = encodePair (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) then
        f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
      else false
    else false
  let gD : Fin (L * L) → Bool := fun j =>
    if h : p.1.val + 1 < L then
      if j = encodePair (⟨p.1.val + 1, h⟩, p.2) then f (⟨p.1.val + 1, h⟩, p.2) else false
    else false
  have hpt : ∀ j : Fin (L * L),
      f (splitIdx j) = Bool.xor (g0 j) (Bool.xor (Bool.xor (gL j) (gR j)) (Bool.xor (gU j) (gD j))) := by
    intro j
    let q := splitIdx j
    have hj : j = encodePair q := (encodePair_splitIdx j).symm
    have hEqIff : ∀ r : Grid2DSite L, (j = encodePair r) ↔ q = r := fun r => by
      rw [hj]; exact ⟨encodePair_inj, fun e => congrArg encodePair e⟩
    by_cases hqp : q = p
    · have h0 : g0 j = f p := by dsimp [g0]; rw [ite_pos ((hEqIff p).mpr hqp)]
      have hL : gL j = false := by
        dsimp [gL]; split
        · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqp] at this; have := congrArg (fun s => s.2.val) this; dsimp at this; omega)]
        · rfl
      have hR : gR j = false := by
        dsimp [gR]; split
        · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqp] at this; have := congrArg (fun s => s.2.val) this; dsimp at this; omega)]
        · rfl
      have hU : gU j = false := by
        dsimp [gU]; split
        · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqp] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
        · rfl
      have hD : gD j = false := by
        dsimp [gD]; split
        · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqp] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
        · rfl
      rw [show splitIdx j = p from hqp, h0, hL, hR, hU, hD]; simp
    · have h0 : g0 j = false := by dsimp [g0]; rw [ite_neg (fun he => hqp ((hEqIff p).mp he))]
      by_cases hnb : IsGridNeighbor p q
      · rcases hnb with ⟨hr, hright | hleft⟩ | ⟨hc, hdown | hup⟩
        · have hRlt : p.2.val + 1 < L := by rw [hright]; exact q.2.isLt
          have hqeq : q = (p.1, ⟨p.2.val + 1, hRlt⟩) := Prod.ext hr.symm (Fin.ext hright.symm)
          have hR : gR j = f q := by dsimp [gR]; simp only [hRlt, ↓reduceDIte]; rw [ite_pos ((hEqIff _).mpr hqeq), hqeq]
          have hL : gL j = false := by
            dsimp [gL]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.2.val) this; dsimp at this; omega)]
            · rfl
          have hU : gU j = false := by
            dsimp [gU]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hD : gD j = false := by
            dsimp [gD]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          rw [h0, hL, hR, hU, hD]; simp [q]
        · have hLpos : 0 < p.2.val := by omega
          have hqeq : q = (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) := Prod.ext hr.symm (Fin.ext (by dsimp only; omega))
          have hL : gL j = f q := by dsimp [gL]; simp only [hLpos, ↓reduceDIte]; rw [ite_pos ((hEqIff _).mpr hqeq), hqeq]
          have hR : gR j = false := by
            dsimp [gR]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.2.val) this; dsimp at this; omega)]
            · rfl
          have hU : gU j = false := by
            dsimp [gU]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hD : gD j = false := by
            dsimp [gD]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          rw [h0, hL, hR, hU, hD]; simp [q]
        · have hDlt : p.1.val + 1 < L := by rw [hdown]; exact q.1.isLt
          have hqeq : q = (⟨p.1.val + 1, hDlt⟩, p.2) := Prod.ext (Fin.ext hdown.symm) hc.symm
          have hD : gD j = f q := by dsimp [gD]; simp only [hDlt, ↓reduceDIte]; rw [ite_pos ((hEqIff _).mpr hqeq), hqeq]
          have hL : gL j = false := by
            dsimp [gL]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hR : gR j = false := by
            dsimp [gR]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hU : gU j = false := by
            dsimp [gU]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          rw [h0, hL, hR, hU, hD]; simp [q]
        · have hUpos : 0 < p.1.val := by omega
          have hqeq : q = (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) := Prod.ext (Fin.ext (by dsimp only; omega)) hc.symm
          have hU : gU j = f q := by dsimp [gU]; simp only [hUpos, ↓reduceDIte]; rw [ite_pos ((hEqIff _).mpr hqeq), hqeq]
          have hL : gL j = false := by
            dsimp [gL]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hR : gR j = false := by
            dsimp [gR]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          have hD : gD j = false := by
            dsimp [gD]; split
            · rw [ite_neg (fun he => by have := (hEqIff _).mp he; rw [hqeq] at this; have := congrArg (fun s => s.1.val) this; dsimp at this; omega)]
            · rfl
          rw [h0, hL, hR, hU, hD]; simp [q]
      · have hL : gL j = false := by
          dsimp [gL]; split
          · rename_i hpos; rw [ite_neg (fun he => hnb (by
              have := (hEqIff _).mp he; rw [this]; exact Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩))]
          · rfl
        have hR : gR j = false := by
          dsimp [gR]; split
          · rename_i hlt; rw [ite_neg (fun he => hnb (by
              have := (hEqIff _).mp he; rw [this]; exact Or.inl ⟨rfl, Or.inl rfl⟩))]
          · rfl
        have hU : gU j = false := by
          dsimp [gU]; split
          · rename_i hpos; rw [ite_neg (fun he => hnb (by
              have := (hEqIff _).mp he; rw [this]; exact Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩))]
          · rfl
        have hD : gD j = false := by
          dsimp [gD]; split
          · rename_i hlt; rw [ite_neg (fun he => hnb (by
              have := (hEqIff _).mp he; rw [this]; exact Or.inr ⟨rfl, Or.inl rfl⟩))]
          · rfl
        rw [h0, hL, hR, hU, hD, hsupp q hqp hnb]; rfl
  rw [bgkFinXor_congr hpt, bgkFinXor_xor, bgkFinXor_xor, bgkFinXor_xor, bgkFinXor_xor]
  have hf0 : bgkFinXor g0 = f p := bgkFinXor_single _ _
  have hfL : bgkFinXor gL = if h : 0 < p.2.val then f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false := by
    dsimp [gL]; split
    · exact bgkFinXor_single _ _
    · exact bgkFinXor_false
  have hfR : bgkFinXor gR = if h : p.2.val + 1 < L then f (p.1, ⟨p.2.val + 1, h⟩) else false := by
    dsimp [gR]; split
    · exact bgkFinXor_single _ _
    · exact bgkFinXor_false
  have hfU : bgkFinXor gU = if h : 0 < p.1.val then f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false := by
    dsimp [gU]; split
    · exact bgkFinXor_single _ _
    · exact bgkFinXor_false
  have hfD : bgkFinXor gD = if h : p.1.val + 1 < L then f (⟨p.1.val + 1, h⟩, p.2) else false := by
    dsimp [gD]; split
    · exact bgkFinXor_single _ _
    · exact bgkFinXor_false
  rw [hf0, hfL, hfR, hfU, hfD]

/-- **Kernel Membership Theorem (`star3Kernel_in_kernel`)**:
    For EVERY `m : Nat`, EVERY `(q0, q1, q2) ∈ (QBox m)³`, and EVERY valid GHZ input
    `(x0, x1, x2)` (`x0 ⊕ x1 ⊕ x2 = false`), `star3Kernel m q0 q1 q2 x0 x1 x2 ∈ ker_{F_2}(A)`! -/
theorem star3Kernel_in_kernel (m : Nat) (q0 q1 q2 : QBox m)
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    InHLFKernel (star3HLF m q0 q1 q2 x0 x1 x2) (star3Kernel m q0 q1 q2 x0 x1 x2) := by
  intro i
  let p := splitIdx i
  have hi : i = encodePair p := (encodePair_splitIdx i).symm
  let f : Grid2DSite (starL m) → Bool := fun q =>
    (if p = q then star3Diag m q0 q1 q2 x0 x1 x2 p else star3Edge m q0 q1 q2 p q) &&
    star3KernelSite m q0 q1 q2 x0 x1 x2 q
  have hf_eq : f2Dot ((star3HLF m q0 q1 q2 x0 x1 x2).A i) (star3Kernel m q0 q1 q2 x0 x1 x2) =
      bgkFinXor (fun j => f (splitIdx j)) := by
    unfold f2Dot star3HLF star3Kernel; dsimp only
    refine bgkFinXor_congr (fun j => ?_)
    have hiff : (i = j) ↔ p = splitIdx j := ⟨fun e => by subst e; rfl, fun e => by rw [hi, e, encodePair_splitIdx]⟩
    dsimp only [f]
    by_cases h : i = j
    · simp only [h, hiff.mp h, ↓reduceIte]
    · simp only [h, mt hiff.mpr h, ↓reduceIte]; rfl
  rw [hf_eq, bgkFinXor_stencil5 p f (fun q hqp hnb => by
    dsimp only [f]
    have hneq : p ≠ q := Ne.symm hqp
    simp only [hneq, ↓reduceIte]
    cases he : star3Edge m q0 q1 q2 p q with
    | false => rfl
    | true => exact absurd (star3Edge_isGridNeighbor m q0 q1 q2 he) hnb)]
  -- Evaluate the 5 stencil terms directly using closed-form edge & arm predicates!
  have ha0 := q0.1.isLt; have hb0 := q0.2.isLt
  have ha1 := q1.1.isLt; have hb1 := q1.2.isLt
  have ha2 := q2.1.isLt; have hb2 := q2.2.isLt
  have hpr := p.1.isLt; have hpc := p.2.isLt
  unfold starL at hpr hpc
  -- Simplify each of the 4 neighbor edge checks:
  have hf_left :
      (if h : 0 < p.2.val then f (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) =
      if h : 0 < p.2.val then
        star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
      else false := by
    split
    · rename_i hpos; dsimp only [f]
      have hne : p ≠ (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) := fun e => by
        have := congrArg (fun s => s.2.val) e; dsimp at this; omega
      rw [ite_neg hne]
      have hedge : star3Edge m q0 q1 q2 p (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) =
          star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) := by
        unfold star3Edge
        have hcne : p.2 ≠ ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        simp [-Nat.add_eq_left, hcne, show p.2.val - 1 + 1 = p.2.val by omega, show ¬ (p.2.val + 1 = p.2.val - 1) by omega]
      rw [hedge]
    · rfl
  have hf_right :
      (if h : p.2.val + 1 < starL m then f (p.1, ⟨p.2.val + 1, h⟩) else false) =
      if h : p.2.val + 1 < starL m then
        star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩)
      else false := by
    split
    · rename_i hlt; dsimp only [f]
      have hne : p ≠ (p.1, ⟨p.2.val + 1, hlt⟩) := fun e => by
        have := congrArg (fun s => s.2.val) e; dsimp at this; omega
      rw [ite_neg hne]
      have hedge : star3Edge m q0 q1 q2 p (p.1, ⟨p.2.val + 1, hlt⟩) =
          star3HorizEdge m q0 q1 q2 p.1.val p.2.val := by
        unfold star3Edge
        have hcne : p.2 ≠ ⟨p.2.val + 1, hlt⟩ := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        simp [-Nat.add_eq_left, hcne, show ¬ (p.2.val + 1 + 1 = p.2.val) by omega]
      rw [hedge]
    · rfl
  have hf_up :
      (if h : 0 < p.1.val then f (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) =
      if h : 0 < p.1.val then
        star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
      else false := by
    split
    · rename_i hpos; dsimp only [f]
      have hne : p ≠ (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) := fun e => by
        have := congrArg (fun s => s.1.val) e; dsimp at this; omega
      rw [ite_neg hne]
      have hedge : star3Edge m q0 q1 q2 p (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) =
          star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val := by
        unfold star3Edge
        have hrne : p.1 ≠ ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        simp [-Nat.add_eq_left, hrne, show p.1.val - 1 + 1 = p.1.val by omega, show ¬ (p.1.val + 1 = p.1.val - 1) by omega]
      rw [hedge]
    · rfl
  have hf_down :
      (if h : p.1.val + 1 < starL m then f (⟨p.1.val + 1, h⟩, p.2) else false) =
      if h : p.1.val + 1 < starL m then
        star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
        star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2)
      else false := by
    split
    · rename_i hlt; dsimp only [f]
      have hne : p ≠ (⟨p.1.val + 1, hlt⟩, p.2) := fun e => by
        have := congrArg (fun s => s.1.val) e; dsimp at this; omega
      rw [ite_neg hne]
      have hedge : star3Edge m q0 q1 q2 p (⟨p.1.val + 1, hlt⟩, p.2) =
          star3VertEdge m q0 q1 q2 p.1.val p.2.val := by
        unfold star3Edge
        have hrne : p.1 ≠ ⟨p.1.val + 1, hlt⟩ := fun e => by
          have := congrArg Fin.val e; dsimp at this; omega
        simp [-Nat.add_eq_left, hrne, show ¬ (p.1.val + 1 + 1 = p.1.val) by omega]
      rw [hedge]
    · rfl
  rw [hf_left, hf_right, hf_up, hf_down]
  have hf_self : f p = (star3Diag m q0 q1 q2 x0 x1 x2 p && star3KernelSite m q0 q1 q2 x0 x1 x2 p) := by
    dsimp only [f]; simp only [↓reduceIte]
  rw [hf_self]
  -- Helper: evaluate `star3KernelSite` cleanly on any neighbor of an active edge!
  have hK_arm0 : ∀ q : Grid2DSite (starL m), inArm0 m q0 q = true →
      star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x0 else true := by
    intro q h0
    have hnc : q ≠ starCenter m := fun e => by
      have := (star3_arms_disjoint m q0 q1 q2 q).1 e; rw [h0] at this; cases this.1
    unfold star3KernelSite; simp only [hnc, ↓reduceIte, h0, decide_eq_true_eq]
  have hK_arm1 : ∀ q : Grid2DSite (starL m), inArm1 m q1 q = true →
      star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x1 else true := by
    intro q h1
    have hnc : q ≠ starCenter m := fun e => by
      have := (star3_arms_disjoint m q0 q1 q2 q).1 e; rw [h1] at this; cases this.2.1
    have hn0 : inArm0 m q0 q = false := by
      cases h0 : inArm0 m q0 q
      · rfl
      · have := (star3_arms_disjoint m q0 q1 q2 q).2.1 h0; rw [h1] at this; cases this.1
    unfold star3KernelSite; simp only [hnc, ↓reduceIte, hn0, h1, Bool.false_eq_true, decide_eq_true_eq]
  have hK_arm2 : ∀ q : Grid2DSite (starL m), inArm2 m q2 q = true →
      star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x2 else true := by
    intro q h2
    have hnc : q ≠ starCenter m := fun e => by
      have := (star3_arms_disjoint m q0 q1 q2 q).1 e; rw [h2] at this; cases this.2.2
    have hn0 : inArm0 m q0 q = false := by
      cases h0 : inArm0 m q0 q
      · rfl
      · have := (star3_arms_disjoint m q0 q1 q2 q).2.1 h0; rw [h2] at this; cases this.2
    have hn1 : inArm1 m q1 q = false := by
      cases h1 : inArm1 m q1 q
      · rfl
      · have := (star3_arms_disjoint m q0 q1 q2 q).2.2 h1; rw [h2] at this; cases this
    unfold star3KernelSite; simp only [hnc, ↓reduceIte, hn0, hn1, h2, Bool.false_eq_true, decide_eq_true_eq]
  -- Helper: evaluate `star3KernelSite` when `(r, c)` equals `starCenter m`
  have hK_center : star3KernelSite m q0 q1 q2 x0 x1 x2 (starCenter m) = true := by
    unfold star3KernelSite; simp
  -- Every neighbor of `p` has parity opposite to `p`! Let `par := (p.1.val + p.2.val) % 2`.
  -- Split into the 10 disjoint geometric regions of `(p.1.val, p.2.val)`!
  by_cases hC : p = starCenter m
  · -- Case 1: Center `(2m, 2m)`
    have hrc : p.1.val = 2 * m ∧ p.2.val = 2 * m := ⟨congrArg (fun s => s.1.val) hC, congrArg (fun s => s.2.val) hC⟩
    have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = false := by
      have hne := leaf_pairwise_ne m q0 q1 q2
      unfold star3Diag; rw [hC]
      simp [hne.2.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
    have hLpos : 0 < p.2.val := by omega
    have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
    have hUpos : 0 < p.1.val := by omega
    have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
    rw [hdiag, dite_pos hLpos, dite_pos hRlt, dite_pos hUpos, dite_pos hDlt]
    have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
      unfold star3HorizEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
    have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
      unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
    have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false := by
      unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
      unfold star3VertEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
    have hkL := hK_arm0 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
      unfold inArm0; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
    have hkR := hK_arm1 (p.1, ⟨p.2.val + 1, hRlt⟩) (by
      unfold inArm1; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
    have hkD := hK_arm2 (⟨p.1.val + 1, hDlt⟩, p.2) (by
      unfold inArm2; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
    rw [heL, heR, heU, heD, hkL, hkR, hkD]
    have hoL : (p.1.val + (p.2.val - 1)) % 2 = 1 := by omega
    have hoR : (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
    have hoD : ((p.1.val + 1) + p.2.val) % 2 = 1 := by omega
    dsimp only; rw [ite_pos hoL, ite_pos hoR, ite_pos hoD]
    unfold ValidGHZInput at hvalid
    cases x0 <;> cases x1 <;> cases x2 <;>
      first | exact absurd hvalid (by decide) | rfl
  · -- Not center: check if `p` is one of the 3 leaves, or in one of the 3 arms, or outside the star!
    by_cases hA0 : inArm0 m q0 p = true
    · -- Case 2: Arm 0 (`p ≠ starCenter m`)
      have hA0' := hA0; unfold inArm0 at hA0'; simp only [decide_eq_true_eq] at hA0'
      -- Evaluate diag at `p`: only `leaf0` can have nonzero diag inside Arm 0
      have hne1 : p ≠ leaf1 m q1 := fun e => by
        rw [e] at hA0'; dsimp [leaf1] at hA0'; rcases hA0' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      have hne2 : p ≠ leaf2 m q2 := fun e => by
        rw [e] at hA0'; dsimp [leaf2] at hA0'; rcases hA0' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = if p = leaf0 m q0 then x0 else false := by
        unfold star3Diag; simp [hne1, hne2]
      rw [hdiag, hK_arm0 p hA0]
      -- Subcase by position on Arm 0: leaf0, vertical interior, corner `(2m, 2*q0.2)`, or horizontal interior!
      by_cases hL0 : p = leaf0 m q0
      · clear hA0'
        have hrc : p.1.val = 2 * q0.1.val ∧ p.2.val = 2 * q0.2.val :=
          ⟨congrArg (fun s => s.1.val) hL0, congrArg (fun s => s.2.val) hL0⟩
        have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
        have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
          split
          · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
              unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
          · rfl
        have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
          split
          · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
              unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
          · rfl
        have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
            star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
          split
          · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
              unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
          · rfl
        rw [ite_pos hL0, heL, heR, heU, dite_pos hDlt]
        have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
          unfold star3VertEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
        have hkD := hK_arm0 (⟨p.1.val + 1, hDlt⟩, p.2) (by
          unfold inArm0; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
        rw [heD, hkD]
        have hev : ¬ (p.1.val + p.2.val) % 2 = 1 := by omega
        have hod : ((p.1.val + 1) + p.2.val) % 2 = 1 := by omega
        dsimp only; rw [ite_neg hev, ite_pos hod]
        cases x0 <;> rfl
      · rw [ite_neg hL0, Bool.false_and, Bool.false_xor]
        -- Remaining points on Arm 0: every such point has EXACTLY TWO active neighbors in Arm 0 ∪ {center},
        -- both with the SAME parity `(1 - (p.1 + p.2) % 2)` and therefore the SAME `star3KernelSite` value!
        have hK_a0c : ∀ q : Grid2DSite (starL m), (q = starCenter m ∨ inArm0 m q0 q = true) →
            star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x0 else true := by
          intro q hq
          rcases hq with rfl | ha
          · rw [hK_center]; simp [starCenter]
          · exact hK_arm0 q ha
        by_cases hcor : p.1.val = 2 * m ∧ p.2.val = 2 * q0.2.val
        · -- Corner `(2m, 2*q0.2)`: right and up are active, left and down are false
          clear hA0'
          rcases hcor with ⟨hcor1, hcor2⟩
          have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
          have hUpos : 0 < p.1.val := by omega
          have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
            split
            · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
            · rfl
          have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
            split
            · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
            · rfl
          rw [heL, heD, dite_pos hRlt, dite_pos hUpos]
          have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
            unfold star3HorizEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
          have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
            unfold star3VertEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
          have hkR := hK_a0c (p.1, ⟨p.2.val + 1, hRlt⟩) (by
            by_cases h2 : p.2.val + 1 = 2 * m
            · left; apply Prod.ext <;> apply Fin.ext <;> dsimp [starCenter] <;> omega
            · right; unfold inArm0; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
          have hkU := hK_a0c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
            right; unfold inArm0; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
          rw [heR, heU, hkR, hkU]
          have hoR : (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
          have hoU : ((p.1.val - 1) + p.2.val) % 2 = 1 := by omega
          dsimp only; rw [ite_pos hoR, ite_pos hoU]; cases x0 <;> rfl
        · -- Either horizontal interior (`p.1 = 2m, 2*q0.2 < p.2 < 2m`) or vertical interior (`p.2 = 2*q0.2, 2*q0.1 < p.1 < 2m`)
          rcases hA0' with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
          · -- Horizontal interior: left and right active, up and down false
            have hgt : 2 * q0.2.val < p.2.val := Nat.lt_of_le_of_ne hc1 (fun he => hcor ⟨hr, he.symm⟩)
            clear hcor
            have hLpos : 0 < p.2.val := by omega
            have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
            have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
              split
              · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                  unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
              split
              · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            rw [heU, heD, dite_pos hLpos, dite_pos hRlt]
            have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
              unfold star3HorizEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
            have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
              unfold star3HorizEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
            have hkL := hK_a0c (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
              right; unfold inArm0; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
            have hkR := hK_a0c (p.1, ⟨p.2.val + 1, hRlt⟩) (by
              by_cases h2 : p.2.val + 1 = 2 * m
              · left; apply Prod.ext <;> apply Fin.ext <;> dsimp [starCenter] <;> omega
              · right; unfold inArm0; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
            rw [heL, heR, hkL, hkR]; dsimp only
            have hpar : (p.1.val + (p.2.val - 1)) % 2 = (p.1.val + (p.2.val + 1)) % 2 := by omega
            rw [hpar]; simp
          · -- Vertical interior: up and down active, left and right false
            clear hcor
            have hgt : 2 * q0.1.val < p.1.val :=
              Nat.lt_of_le_of_ne hr1 (fun he => hL0 (Prod.ext (Fin.ext he.symm) (Fin.ext hc)))
            have hUpos : 0 < p.1.val := by omega
            have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
            have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
              split
              · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                  unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
              split
              · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            rw [heL, heR, dite_pos hUpos, dite_pos hDlt]
            have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
              unfold star3VertEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
            have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
              unfold star3VertEdge; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩
            have hkU := hK_a0c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
              right; unfold inArm0; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
            have hkD := hK_a0c (⟨p.1.val + 1, hDlt⟩, p.2) (by
              right; unfold inArm0; simp only [decide_eq_true_eq]
              by_cases h2 : p.1.val + 1 = 2 * m
              · left; exact ⟨by omega, by omega, by omega⟩
              · right; exact ⟨by omega, by omega, by omega⟩)
            rw [heU, heD, hkU, hkD]; dsimp only
            have hpar : ((p.1.val - 1) + p.2.val) % 2 = ((p.1.val + 1) + p.2.val) % 2 := by omega
            rw [hpar]; simp
    · by_cases hA1 : inArm1 m q1 p = true
      · -- Case 3: Arm 1 (`p ≠ starCenter m`)
        have hA1' := hA1; unfold inArm1 at hA1'; simp only [decide_eq_true_eq] at hA1'
        have hne0 : p ≠ leaf0 m q0 := fun e => by rw [e] at hA1'; dsimp [leaf0] at hA1'; rcases hA1' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        have hne2 : p ≠ leaf2 m q2 := fun e => by rw [e] at hA1'; dsimp [leaf2] at hA1'; rcases hA1' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
        have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = if p = leaf1 m q1 then x1 else false := by
          unfold star3Diag; simp [hne0, hne2]
        rw [hdiag, hK_arm1 p hA1]
        by_cases hL1 : p = leaf1 m q1
        · clear hA1'
          have hrc : p.1.val = 2 * q1.1.val ∧ p.2.val = 2 * m + 2 + 2 * q1.2.val :=
            ⟨congrArg (fun s => s.1.val) hL1, congrArg (fun s => s.2.val) hL1⟩
          have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
          have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
            split
            · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
            · rfl
          have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
            split
            · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
            · rfl
          have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
            split
            · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
            · rfl
          rw [ite_pos hL1, heL, heR, heU, dite_pos hDlt]
          have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
            unfold star3VertEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
          have hkD := hK_arm1 (⟨p.1.val + 1, hDlt⟩, p.2) (by
            unfold inArm1; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
          rw [heD, hkD]
          have hev : ¬ (p.1.val + p.2.val) % 2 = 1 := by omega
          have hod : ((p.1.val + 1) + p.2.val) % 2 = 1 := by omega
          dsimp only; rw [ite_neg hev, ite_pos hod]
          cases x1 <;> rfl
        · rw [ite_neg hL1, Bool.false_and, Bool.false_xor]
          have hK_a1c : ∀ q : Grid2DSite (starL m), (q = starCenter m ∨ inArm1 m q1 q = true) →
              star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x1 else true := by
            intro q hq
            rcases hq with rfl | ha
            · rw [hK_center]; simp [starCenter]
            · exact hK_arm1 q ha
          by_cases hcor : p.1.val = 2 * m ∧ p.2.val = 2 * m + 2 + 2 * q1.2.val
          · -- Corner `(2m, 2m+2+2*q1.2)`: left and up active, right and down false
            clear hA1'
            rcases hcor with ⟨hcor1, hcor2⟩
            have hLpos : 0 < p.2.val := by omega
            have hUpos : 0 < p.1.val := by omega
            have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
              split
              · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
              split
              · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            rw [heR, heD, dite_pos hLpos, dite_pos hUpos]
            have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
              unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
            have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
              unfold star3VertEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
            have hkL := hK_a1c (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
              right; unfold inArm1; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
            have hkU := hK_a1c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
              right; unfold inArm1; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
            rw [heL, heU, hkL, hkU]
            have hoL : (p.1.val + (p.2.val - 1)) % 2 = 1 := by omega
            have hoU : ((p.1.val - 1) + p.2.val) % 2 = 1 := by omega
            dsimp only; rw [ite_pos hoL, ite_pos hoU]; cases x1 <;> rfl
          · rcases hA1' with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
            · have hlt : p.2.val < 2 * m + 2 + 2 * q1.2.val := Nat.lt_of_le_of_ne hc2 (fun he => hcor ⟨hr, he⟩)
              clear hcor
              have hLpos : 0 < p.2.val := by omega
              have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
              have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
                split
                · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                    unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
                split
                · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                    unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              rw [heU, heD, dite_pos hLpos, dite_pos hRlt]
              have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
                unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
              have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
                unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
              have hkL := hK_a1c (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
                by_cases h2 : p.2.val - 1 = 2 * m
                · left; apply Prod.ext <;> apply Fin.ext <;> dsimp [starCenter] <;> omega
                · right; unfold inArm1; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
              have hkR := hK_a1c (p.1, ⟨p.2.val + 1, hRlt⟩) (by
                right; unfold inArm1; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
              rw [heL, heR, hkL, hkR]; dsimp only
              have hpar : (p.1.val + (p.2.val - 1)) % 2 = (p.1.val + (p.2.val + 1)) % 2 := by omega
              rw [hpar]; simp
            · clear hcor
              have hgt : 2 * q1.1.val < p.1.val :=
                Nat.lt_of_le_of_ne hr1 (fun he => hL1 (Prod.ext (Fin.ext he.symm) (Fin.ext hc)))
              have hUpos : 0 < p.1.val := by omega
              have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
              have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
                split
                · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                    unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
                split
                · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                    unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              rw [heL, heR, dite_pos hUpos, dite_pos hDlt]
              have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
                unfold star3VertEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
              have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
                unfold star3VertEdge; simp only [decide_eq_true_eq]; right; left; exact ⟨by omega, by omega, by omega⟩
              have hkU := hK_a1c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
                right; unfold inArm1; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
              have hkD := hK_a1c (⟨p.1.val + 1, hDlt⟩, p.2) (by
                right; unfold inArm1; simp only [decide_eq_true_eq]
                by_cases h2 : p.1.val + 1 = 2 * m
                · left; exact ⟨by omega, by omega, by omega⟩
                · right; exact ⟨by omega, by omega, by omega⟩)
              rw [heU, heD, hkU, hkD]; dsimp only
              have hpar : ((p.1.val - 1) + p.2.val) % 2 = ((p.1.val + 1) + p.2.val) % 2 := by omega
              rw [hpar]; simp
      · by_cases hA2 : inArm2 m q2 p = true
        · -- Case 4: Arm 2 (`p ≠ starCenter m`)
          have hA2' := hA2; unfold inArm2 at hA2'; simp only [decide_eq_true_eq] at hA2'
          have hne0 : p ≠ leaf0 m q0 := fun e => by rw [e] at hA2'; dsimp [leaf0] at hA2'; rcases hA2' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
          have hne1 : p ≠ leaf1 m q1 := fun e => by rw [e] at hA2'; dsimp [leaf1] at hA2'; rcases hA2' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
          have hdiag : star3Diag m q0 q1 q2 x0 x1 x2 p = if p = leaf2 m q2 then x2 else false := by
            unfold star3Diag; simp [hne0, hne1]
          rw [hdiag, hK_arm2 p hA2]
          by_cases hL2 : p = leaf2 m q2
          · clear hA2'
            have hrc : p.1.val = 2 * m + 2 + 2 * q2.1.val ∧ p.2.val = 2 * m + 2 + 2 * q2.2.val :=
              ⟨congrArg (fun s => s.1.val) hL2, congrArg (fun s => s.2.val) hL2⟩
            have hLpos : 0 < p.2.val := by omega
            have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
              split
              · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
              split
              · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                  unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
              split
              · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                  unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
              · rfl
            rw [ite_pos hL2, heR, heU, heD, dite_pos hLpos]
            have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
              unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
            have hkL := hK_arm2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
              unfold inArm2; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
            rw [heL, hkL]
            have hev : ¬ (p.1.val + p.2.val) % 2 = 1 := by omega
            have hod : (p.1.val + (p.2.val - 1)) % 2 = 1 := by omega
            dsimp only; rw [ite_neg hev, ite_pos hod]
            cases x2 <;> rfl
          · rw [ite_neg hL2, Bool.false_and, Bool.false_xor]
            have hK_a2c : ∀ q : Grid2DSite (starL m), (q = starCenter m ∨ inArm2 m q2 q = true) →
                star3KernelSite m q0 q1 q2 x0 x1 x2 q = if (q.1.val + q.2.val) % 2 = 1 then x2 else true := by
              intro q hq
              rcases hq with rfl | ha
              · rw [hK_center]; simp [starCenter]
              · exact hK_arm2 q ha
            by_cases hcor : p.1.val = 2 * m + 2 + 2 * q2.1.val ∧ p.2.val = 2 * m
            · -- Corner `(2m+2+2*q2.1, 2m)`: up and right active, left and down false
              clear hA2'
              rcases hcor with ⟨hcor1, hcor2⟩
              have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
              have hUpos : 0 < p.1.val := by omega
              have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
                split
                · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                    unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                  star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
                split
                · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                    unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                · rfl
              rw [heL, heD, dite_pos hRlt, dite_pos hUpos]
              have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
                unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
              have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
                unfold star3VertEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
              have hkR := hK_a2c (p.1, ⟨p.2.val + 1, hRlt⟩) (by
                right; unfold inArm2; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
              have hkU := hK_a2c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
                right; unfold inArm2; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
              rw [heR, heU, hkR, hkU]
              have hoR : (p.1.val + (p.2.val + 1)) % 2 = 1 := by omega
              have hoU : ((p.1.val - 1) + p.2.val) % 2 = 1 := by omega
              dsimp only; rw [ite_pos hoR, ite_pos hoU]; cases x2 <;> rfl
            · rcases hA2' with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩
              · have hlt : p.1.val < 2 * m + 2 + 2 * q2.1.val := Nat.lt_of_le_of_ne hr2 (fun he => hcor ⟨he, hc⟩)
                clear hcor
                have hUpos : 0 < p.1.val := by omega
                have hDlt : p.1.val + 1 < starL m := by unfold starL; omega
                have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
                    star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
                  split
                  · rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                      unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                  · rfl
                have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
                    star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
                  split
                  · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                      unfold star3HorizEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                  · rfl
                rw [heL, heR, dite_pos hUpos, dite_pos hDlt]
                have heU : star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = true := by
                  unfold star3VertEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
                have heD : star3VertEdge m q0 q1 q2 p.1.val p.2.val = true := by
                  unfold star3VertEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
                have hkU := hK_a2c (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) (by
                  by_cases h2 : p.1.val - 1 = 2 * m
                  · left; apply Prod.ext <;> apply Fin.ext <;> dsimp [starCenter] <;> omega
                  · right; unfold inArm2; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
                have hkD := hK_a2c (⟨p.1.val + 1, hDlt⟩, p.2) (by
                  right; unfold inArm2; simp only [decide_eq_true_eq]; left; exact ⟨by omega, by omega, by omega⟩)
                rw [heU, heD, hkU, hkD]; dsimp only
                have hpar : ((p.1.val - 1) + p.2.val) % 2 = ((p.1.val + 1) + p.2.val) % 2 := by omega
                rw [hpar]; simp
              · clear hcor
                have hlt : p.2.val < 2 * m + 2 + 2 * q2.2.val :=
                  Nat.lt_of_le_of_ne hc2 (fun he => hL2 (Prod.ext (Fin.ext hr) (Fin.ext he)))
                have hLpos : 0 < p.2.val := by omega
                have hRlt : p.2.val + 1 < starL m := by unfold starL; omega
                have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
                    star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
                  split
                  · rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                      unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                  · rfl
                have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
                    star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
                  split
                  · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                      unfold star3VertEdge; apply decide_eq_false; intro h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega]; rfl
                  · rfl
                rw [heU, heD, dite_pos hLpos, dite_pos hRlt]
                have heL : star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = true := by
                  unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
                have heR : star3HorizEdge m q0 q1 q2 p.1.val p.2.val = true := by
                  unfold star3HorizEdge; simp only [decide_eq_true_eq]; right; right; exact ⟨by omega, by omega, by omega⟩
                have hkL := hK_a2c (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) (by
                  right; unfold inArm2; simp only [decide_eq_true_eq]
                  by_cases h2 : p.2.val - 1 = 2 * m
                  · left; exact ⟨by omega, by omega, by omega⟩
                  · right; exact ⟨by omega, by omega, by omega⟩)
                have hkR := hK_a2c (p.1, ⟨p.2.val + 1, hRlt⟩) (by
                  right; unfold inArm2; simp only [decide_eq_true_eq]; right; exact ⟨by omega, by omega, by omega⟩)
                rw [heL, heR, hkL, hkR]; dsimp only
                have hpar : (p.1.val + (p.2.val - 1)) % 2 = (p.1.val + (p.2.val + 1)) % 2 := by omega
                rw [hpar]; simp
        · -- Case 5: Strictly outside the 3-quadrant star: all 5 terms vanish!
          have hnC : ¬ (p.1.val = 2 * m ∧ p.2.val = 2 * m) := fun ⟨h1, h2⟩ =>
            hC (Prod.ext (Fin.ext h1) (Fin.ext h2))
          have hn0 : ¬ ((p.1.val = 2 * m ∧ 2 * q0.2.val ≤ p.2.val ∧ p.2.val < 2 * m) ∨
              (p.2.val = 2 * q0.2.val ∧ 2 * q0.1.val ≤ p.1.val ∧ p.1.val < 2 * m)) := by
            intro h; apply hA0; unfold inArm0; exact decide_eq_true h
          have hn1 : ¬ ((p.1.val = 2 * m ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q1.2.val) ∨
              (p.2.val = 2 * m + 2 + 2 * q1.2.val ∧ 2 * q1.1.val ≤ p.1.val ∧ p.1.val < 2 * m)) := by
            intro h; apply hA1; unfold inArm1; exact decide_eq_true h
          have hn2 : ¬ ((p.2.val = 2 * m ∧ 2 * m < p.1.val ∧ p.1.val ≤ 2 * m + 2 + 2 * q2.1.val) ∨
              (p.1.val = 2 * m + 2 + 2 * q2.1.val ∧ 2 * m < p.2.val ∧ p.2.val ≤ 2 * m + 2 + 2 * q2.2.val)) := by
            intro h; apply hA2; unfold inArm2; exact decide_eq_true h
          have hK0 : star3KernelSite m q0 q1 q2 x0 x1 x2 p = false := by
            unfold star3KernelSite
            simp only [hC, ↓reduceIte]
            rw [show inArm0 m q0 p = false by cases h : inArm0 m q0 p; rfl; exact absurd h hA0]
            rw [show inArm1 m q1 p = false by cases h : inArm1 m q1 p; rfl; exact absurd h hA1]
            rw [show inArm2 m q2 p = false by cases h : inArm2 m q2 p; rfl; exact absurd h hA2]
            rfl
          have heL : (if h : 0 < p.2.val then star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩) else false) = false := by
            split
            · rename_i hpos
              rw [show star3HorizEdge m q0 q1 q2 p.1.val (p.2.val - 1) = false by
                unfold star3HorizEdge; apply decide_eq_false
                intro h; rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · by_cases heq : p.2.val = 2 * m
                  · exact hnC ⟨h1, heq⟩
                  · exact hn0 (Or.inl ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                · exact hn1 (Or.inl ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                · exact hn2 (Or.inr ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)]; rfl
            · rfl
          have heR : (if h : p.2.val + 1 < starL m then star3HorizEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (p.1, ⟨p.2.val + 1, h⟩) else false) = false := by
            split
            · rw [show star3HorizEdge m q0 q1 q2 p.1.val p.2.val = false by
                unfold star3HorizEdge; apply decide_eq_false
                intro h; rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · exact hn0 (Or.inl ⟨h1, h2, h3⟩)
                · by_cases heq : p.2.val = 2 * m
                  · exact hnC ⟨h1, heq⟩
                  · exact hn1 (Or.inl ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                · by_cases heq : p.2.val = 2 * m
                  · exact hn2 (Or.inl ⟨heq, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                  · exact hn2 (Or.inr ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)]; rfl
            · rfl
          have heU : (if h : 0 < p.1.val then star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2) else false) = false := by
            split
            · rename_i hpos
              rw [show star3VertEdge m q0 q1 q2 (p.1.val - 1) p.2.val = false by
                unfold star3VertEdge; apply decide_eq_false
                intro h; rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · by_cases heq : p.1.val = 2 * m
                  · exact hn0 (Or.inl ⟨heq, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                  · exact hn0 (Or.inr ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                · by_cases heq : p.1.val = 2 * m
                  · exact hn1 (Or.inl ⟨heq, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                  · exact hn1 (Or.inr ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)
                · exact hn2 (Or.inl ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)]; rfl
            · rfl
          have heD : (if h : p.1.val + 1 < starL m then star3VertEdge m q0 q1 q2 p.1.val p.2.val &&
              star3KernelSite m q0 q1 q2 x0 x1 x2 (⟨p.1.val + 1, h⟩, p.2) else false) = false := by
            split
            · rw [show star3VertEdge m q0 q1 q2 p.1.val p.2.val = false by
                unfold star3VertEdge; apply decide_eq_false
                intro h; rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
                · exact hn0 (Or.inr ⟨h1, h2, h3⟩)
                · exact hn1 (Or.inr ⟨h1, h2, h3⟩)
                · by_cases heq : p.1.val = 2 * m
                  · exact hnC ⟨heq, h1⟩
                  · exact hn2 (Or.inl ⟨h1, by clear hnC hn0 hn1 hn2; omega, by clear hnC hn0 hn1 hn2; omega⟩)]; rfl
            · rfl
          rw [hK0, Bool.and_false, heL, heR, heU, heD]; rfl

/-- **Bipartite Kernel Handshaking Lemma (`bipartite_kernel_upperEdge_even`)**:
    For ANY bipartite `HLFInstance n` (with 2-coloring `col : Fin n → Bool`) whose diagonal
    vanishes on the `col = true` side, EVERY kernel vector `y ∈ ker_{F_2}(A)` has an EVEN
    upper-triangular edge sum `∑_{i < j} A_{ij} y_i y_j ≡ 0 (mod 2)`! -/
theorem bipartite_kernel_upperEdge_even {n : Nat} (inst : HLFInstance n)
    (col : Fin n → Bool)
    (hbip : ∀ i j : Fin n, i ≠ j → inst.A i j = true → col i ≠ col j)
    (hdiag0 : ∀ w : Fin n, col w = true → inst.A w w = false)
    (y : Fin n → Bool) (hy : InHLFKernel inst y) :
    finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
      if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) % 2 = 0 := by
  -- Express `∑_{i < j} A_{ij} y_i y_j` by orienting each edge from its `col = true` endpoint!
  have horient :
      finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
        if i.val < j.val then bNat (inst.A i j && y i && y j) else 0)) =
      finNatSum (fun w : Fin n =>
        if col w then
          finNatSum (fun u : Fin n => bNat (inst.A w u && y w && y u))
        else 0) := by
    have hsplit : ∀ i j : Fin n,
        (if i.val < j.val then bNat (inst.A i j && y i && y j) else 0) =
        (if i.val < j.val && col i then bNat (inst.A i j && y i && y j) else 0) +
        (if i.val < j.val && col j then bNat (inst.A i j && y i && y j) else 0) := by
      intro i j
      by_cases hlt : i.val < j.val
      · have hne : i ≠ j := fun e => by subst e; omega
        cases hA : inst.A i j with
        | false => simp [hlt, bNat]
        | true =>
            have hcn := hbip i j hne hA
            cases hci : col i <;> cases hcj : col j <;> simp_all
      · simp [hlt]
    rw [finNatSum_congr (fun i => finNatSum_congr (fun j => hsplit i j))]
    simp only [finNatSum_add]
    have hswap :
        finNatSum (fun i : Fin n => finNatSum (fun j : Fin n =>
          if i.val < j.val && col j then bNat (inst.A i j && y i && y j) else 0)) =
        finNatSum (fun w : Fin n => finNatSum (fun u : Fin n =>
          if u.val < w.val && col w then bNat (inst.A w u && y w && y u) else 0)) := by
      rw [finNatSum_comm]
      refine finNatSum_congr (fun w => finNatSum_congr (fun u => ?_))
      rw [inst.symm u w]
      cases inst.A w u <;> cases y u <;> cases y w <;> simp
    rw [hswap, ← finNatSum_add]
    refine finNatSum_congr (fun w => ?_)
    rw [← finNatSum_add]
    cases hcw : col w with
    | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact finNatSum_eq_zero (fun _ => rfl)
    | true =>
        simp only [Bool.and_true, ↓reduceIte]
        refine finNatSum_congr (fun u => ?_)
        by_cases hwu : w = u
        · subst hwu; simp [hdiag0 w hcw, bNat]
        · have hlt_or : w.val < u.val ∨ u.val < w.val := by
            have : w.val ≠ u.val := fun e => hwu (Fin.ext e); omega
          rcases hlt_or with h1 | h2
          · have h2' : ¬ u.val < w.val := by omega
            simp [h1, h2']
          · have h1' : ¬ w.val < u.val := by omega
            simp [h1', h2]
  rw [horient]
  have hrow : ∀ w : Fin n,
      (if col w then finNatSum (fun u : Fin n => bNat (inst.A w u && y w && y u)) else 0) % 2 = 0 % 2 := by
    intro w
    cases hcw : col w with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hker := hy w
        have hmod := bgkFinXor_eq_finNatSum_mod2 (fun u : Fin n => inst.A w u && y u)
        change bNat (f2Dot (inst.A w) y) = _ at hmod
        rw [hker] at hmod
        have hmod0 : finNatSum (fun u : Fin n => bNat (inst.A w u && y u)) % 2 = 0 := hmod.symm
        cases hyw : y w with
        | false =>
            rw [finNatSum_eq_zero (fun u => by cases inst.A w u <;> cases y u <;> rfl)]
        | true =>
            have hcongr : finNatSum (fun u : Fin n => bNat (inst.A w u && true && y u)) =
                finNatSum (fun u : Fin n => bNat (inst.A w u && y u)) :=
              finNatSum_congr (fun u => by cases inst.A w u <;> cases y u <;> rfl)
            rw [hcongr, hmod0]
  rw [finNatSum_mod_congr (g := fun _ => 0) hrow, finNatSum_zero]

/-- **Hidden Linear Value Theorem (`star3Kernel_hiddenLinear`)**:
    For EVERY `m : Nat`, EVERY `(q0, q1, q2) ∈ (QBox m)³`, and EVERY valid GHZ input
    `(x0, x1, x2)`, the hidden linear functional evaluated on `star3Kernel` equals
    the exact GHZ target bit `x0 || x1 || x2`! -/
theorem star3Kernel_hiddenLinear (m : Nat) (q0 q1 q2 : QBox m)
    (x0 x1 x2 : Bool) (hvalid : ValidGHZInput x0 x1 x2) :
    hlfHiddenLinear (star3HLF m q0 q1 q2 x0 x1 x2) (star3Kernel m q0 q1 q2 x0 x1 x2) =
      (x0 || x1 || x2) := by
  let inst := star3HLF m q0 q1 q2 x0 x1 x2
  let y := star3Kernel m q0 q1 q2 x0 x1 x2
  have hker : InHLFKernel inst y := star3Kernel_in_kernel m q0 q1 q2 x0 x1 x2 hvalid
  let col : Fin (starL m * starL m) → Bool := fun i =>
    decide (((splitIdx i).1.val + (splitIdx i).2.val) % 2 = 1)
  have hbip : ∀ i j : Fin (starL m * starL m), i ≠ j → inst.A i j = true → col i ≠ col j := by
    intro i j hne hA
    have hnb := star3HLF_gridSupported m q0 q1 q2 x0 x1 x2 i j hne hA
    dsimp only [col]
    intro heq
    have hiff : ((splitIdx i).1.val + (splitIdx i).2.val) % 2 = 1 ↔
        ((splitIdx j).1.val + (splitIdx j).2.val) % 2 = 1 := by
      have := congrArg (fun b => b = true) heq
      simp only [decide_eq_true_eq] at this
      exact Iff.of_eq this
    rcases hnb with ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩
    · rw [hr] at hiff; by_cases hp : ((splitIdx j).1.val + (splitIdx i).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((splitIdx j).1.val + (splitIdx j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hr] at hiff; by_cases hp : ((splitIdx j).1.val + (splitIdx i).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((splitIdx j).1.val + (splitIdx j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hc] at hiff; by_cases hp : ((splitIdx i).1.val + (splitIdx j).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((splitIdx j).1.val + (splitIdx j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
    · rw [hc] at hiff; by_cases hp : ((splitIdx i).1.val + (splitIdx j).2.val) % 2 = 1
      · have := hiff.mp hp; omega
      · have : ((splitIdx j).1.val + (splitIdx j).2.val) % 2 = 1 := by omega
        exact hp (hiff.mpr this)
  have hdiag0 : ∀ w : Fin (starL m * starL m), col w = true → inst.A w w = false := by
    intro w hcw
    dsimp only [col] at hcw; simp only [decide_eq_true_eq] at hcw
    dsimp only [inst, star3HLF]; simp only [↓reduceIte]; unfold star3Diag
    have h0 : splitIdx w ≠ leaf0 m q0 := fun e => by rw [e] at hcw; dsimp [leaf0] at hcw; omega
    have h1 : splitIdx w ≠ leaf1 m q1 := fun e => by rw [e] at hcw; dsimp [leaf1] at hcw; omega
    have h2 : splitIdx w ≠ leaf2 m q2 := fun e => by rw [e] at hcw; dsimp [leaf2] at hcw; omega
    simp [h0, h1, h2]
  have hedge_even := bipartite_kernel_upperEdge_even inst col hbip hdiag0 y hker
  -- Compute diagonal sum `∑_i A_{ii} y_i = bNat x0 + bNat x1 + bNat x2`!
  have hdiag_sum : finNatSum (fun i => bNat (inst.A i i && y i)) = bNat x0 + bNat x1 + bNat x2 := by
    let e0 := encodePair (leaf0 m q0)
    let e1 := encodePair (leaf1 m q1)
    let e2 := encodePair (leaf2 m q2)
    have hne := leaf_pairwise_ne m q0 q1 q2
    have hne01 : e0 ≠ e1 := fun h => hne.1 (encodePair_inj h)
    have hne02 : e0 ≠ e2 := fun h => hne.2.1 (encodePair_inj h)
    have hne12 : e1 ≠ e2 := fun h => hne.2.2.1 (encodePair_inj h)
    have hy0 : y e0 = true := by
      dsimp only [y, star3Kernel, e0]; rw [splitIdx_encodePair]
      unfold star3KernelSite; simp only [hne.2.2.2.1, ↓reduceIte]
      have ha : inArm0 m q0 (leaf0 m q0) = true := by
        unfold inArm0 leaf0; simp only [decide_eq_true_eq]; right; have := q0.1.isLt
        exact ⟨trivial, Nat.le_refl _, by omega⟩
      rw [ha]; simp [leaf0]
    have hy1 : y e1 = true := by
      dsimp only [y, star3Kernel, e1]; rw [splitIdx_encodePair]
      unfold star3KernelSite; simp only [hne.2.2.2.2.1, ↓reduceIte]
      have ha : inArm1 m q1 (leaf1 m q1) = true := by
        unfold inArm1 leaf1; simp only [decide_eq_true_eq]; right; have := q1.1.isLt
        exact ⟨trivial, Nat.le_refl _, by omega⟩
      have hn0 : inArm0 m q0 (leaf1 m q1) = false := by
        unfold inArm0 leaf1; apply decide_eq_false; intro h; dsimp only at h; have := q0.2.isLt; have := q1.1.isLt
        rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [hn0, ha]; simp [leaf1]
    have hy2 : y e2 = true := by
      dsimp only [y, star3Kernel, e2]; rw [splitIdx_encodePair]
      unfold star3KernelSite; simp only [hne.2.2.2.2.2, ↓reduceIte]
      have ha : inArm2 m q2 (leaf2 m q2) = true := by
        unfold inArm2 leaf2; simp only [decide_eq_true_eq]; right
        exact ⟨trivial, by omega, Nat.le_refl _⟩
      have hn0 : inArm0 m q0 (leaf2 m q2) = false := by
        unfold inArm0 leaf2; apply decide_eq_false; intro h; dsimp only at h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      have hn1 : inArm1 m q1 (leaf2 m q2) = false := by
        unfold inArm1 leaf2; apply decide_eq_false; intro h; dsimp only at h; rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rw [hn0, hn1, ha]; simp [leaf2, show ¬ ((2 * m + 2 + 2 * q2.1.val) + (2 * m + 2 + 2 * q2.2.val)) % 2 = 1 by omega]
    have hdecomp : ∀ i : Fin (starL m * starL m),
        bNat (inst.A i i && y i) =
        (if i = e0 then bNat x0 else 0) + (if i = e1 then bNat x1 else 0) +
        (if i = e2 then bNat x2 else 0) := by
      intro i
      by_cases h0 : i = e0
      · subst h0; simp only [↓reduceIte, hne01, hne02, Nat.add_zero]
        dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy0, Bool.and_true]
        dsimp only [e0]; rw [splitIdx_encodePair]; unfold star3Diag; simp
      · by_cases h1 : i = e1
        · subst h1; simp only [h0, ↓reduceIte, hne12, Nat.zero_add, Nat.add_zero]
          dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy1, Bool.and_true]
          dsimp only [e1]; rw [splitIdx_encodePair]; unfold star3Diag; simp [hne.1.symm]
        · by_cases h2 : i = e2
          · subst h2; simp only [h0, h1, ↓reduceIte, Nat.zero_add]
            dsimp only [inst, star3HLF]; simp only [↓reduceIte]; rw [hy2, Bool.and_true]
            dsimp only [e2]; rw [splitIdx_encodePair]; unfold star3Diag; simp [hne.2.1.symm, hne.2.2.1.symm]
          · simp only [h0, h1, h2, ↓reduceIte, Nat.add_zero]
            have hp0 : splitIdx i ≠ leaf0 m q0 := fun e => h0 (by rw [← encodePair_splitIdx i, e])
            have hp1 : splitIdx i ≠ leaf1 m q1 := fun e => h1 (by rw [← encodePair_splitIdx i, e])
            have hp2 : splitIdx i ≠ leaf2 m q2 := fun e => h2 (by rw [← encodePair_splitIdx i, e])
            dsimp only [inst, star3HLF]; simp only [↓reduceIte]; unfold star3Diag
            simp [hp0, hp1, hp2, bNat]
    rw [finNatSum_congr hdecomp, finNatSum_add, finNatSum_add,
        finNatSum_single, finNatSum_single, finNatSum_single]
  have hlin0 : finNatSum (fun i => bNat (inst.b i && y i)) = 0 :=
    finNatSum_eq_zero (fun _ => rfl)
  have hq : hlfQuadMod4 inst y = (bNat x0 + bNat x1 + bNat x2) % 4 := by
    unfold hlfQuadMod4 hlfQuadRaw
    rw [hdiag_sum, hlin0]
    omega
  unfold hlfHiddenLinear
  rw [hq]
  unfold ValidGHZInput at hvalid
  cases x0 <;> cases x1 <;> cases x2 <;> simp [bNat] at hvalid ⊢

/-- Explicit integer range list `[lo, lo + 1, ..., lo + len - 1]`. -/
def natRangeFrom (lo : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => lo :: natRangeFrom (lo + 1) len

theorem natRangeFrom_length (lo len : Nat) : (natRangeFrom lo len).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih => simp [natRangeFrom, ih]

theorem mem_natRangeFrom (lo len x : Nat) :
    x ∈ natRangeFrom lo len ↔ lo ≤ x ∧ x < lo + len := by
  induction len generalizing lo with
  | zero =>
      constructor
      · intro h; cases h
      · intro ⟨h1, h2⟩; exact absurd h2 (by omega)
  | succ len ih =>
      simp only [natRangeFrom, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | ⟨h1, h2⟩
        · exact ⟨Nat.le_refl _, by omega⟩
        · exact ⟨by omega, by omega⟩
      · intro ⟨h1, h2⟩
        by_cases heq : x = lo
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, by omega⟩

/-- Explicit bounded-length lists enumerating the 3 arms (each of length `≤ 4 * m`). -/
def arm0List (m : Nat) (q0 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * q0.2.val) (2 * m - 2 * q0.2.val)).map (fun c =>
    if h : c < starL m then (⟨2 * m, by unfold starL; omega⟩, ⟨c, h⟩) else starCenter m) ++
  (natRangeFrom (2 * q0.1.val) (2 * m - 2 * q0.1.val)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * q0.2.val, by have := q0.2.isLt; unfold starL; omega⟩) else starCenter m)

def arm1List (m : Nat) (q1 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * m + 1) (2 * q1.2.val + 2)).map (fun c =>
    if h : c < starL m then (⟨2 * m, by unfold starL; omega⟩, ⟨c, h⟩) else starCenter m) ++
  (natRangeFrom (2 * q1.1.val) (2 * m - 2 * q1.1.val)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * m + 2 + 2 * q1.2.val, by have := q1.2.isLt; unfold starL; omega⟩) else starCenter m)

def arm2List (m : Nat) (q2 : QBox m) : List (Grid2DSite (starL m)) :=
  (natRangeFrom (2 * m + 1) (2 * q2.1.val + 2)).map (fun r =>
    if h : r < starL m then (⟨r, h⟩, ⟨2 * m, by unfold starL; omega⟩) else starCenter m) ++
  (natRangeFrom (2 * m + 1) (2 * q2.2.val + 2)).map (fun c =>
    if h : c < starL m then (⟨2 * m + 2 + 2 * q2.1.val, by have := q2.1.isLt; unfold starL; omega⟩, ⟨c, h⟩) else starCenter m)

theorem arm0List_length_le (m : Nat) (q0 : QBox m) : (arm0List m q0).length ≤ 4 * m := by
  unfold arm0List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem arm1List_length_le (m : Nat) (q1 : QBox m) : (arm1List m q1).length ≤ 4 * m := by
  have := q1.2.isLt
  unfold arm1List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem arm2List_length_le (m : Nat) (q2 : QBox m) : (arm2List m q2).length ≤ 4 * m := by
  have := q2.1.isLt; have := q2.2.isLt
  unfold arm2List; simp only [List.length_append, List.length_map, natRangeFrom_length]; omega

theorem mem_arm0List_of_inArm0 (m : Nat) (q0 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm0 m q0 p = true) : p ∈ arm0List m q0 := by
  unfold inArm0 at h; simp only [decide_eq_true_eq] at h
  unfold arm0List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
  · left; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨hc1, by omega⟩, ?_⟩
    rw [dite_pos p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl
  · right; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨hr1, by omega⟩, ?_⟩
    rw [dite_pos p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)

theorem mem_arm1List_of_inArm1 (m : Nat) (q1 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm1 m q1 p = true) : p ∈ arm1List m q1 := by
  unfold inArm1 at h; simp only [decide_eq_true_eq] at h
  unfold arm1List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hr, hc1, hc2⟩ | ⟨hc, hr1, hr2⟩
  · left; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_pos p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl
  · right; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨hr1, by omega⟩, ?_⟩
    rw [dite_pos p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)

theorem mem_arm2List_of_inArm2 (m : Nat) (q2 : QBox m) {p : Grid2DSite (starL m)}
    (h : inArm2 m q2 p = true) : p ∈ arm2List m q2 := by
  unfold inArm2 at h; simp only [decide_eq_true_eq] at h
  unfold arm2List; simp only [List.mem_append, List.mem_map]
  rcases h with ⟨hc, hr1, hr2⟩ | ⟨hr, hc1, hc2⟩
  · left; refine ⟨p.1.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_pos p.1.isLt]; exact Prod.ext rfl (Fin.ext hc.symm)
  · right; refine ⟨p.2.val, (mem_natRangeFrom _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
    rw [dite_pos p.2.isLt]; exact Prod.ext (Fin.ext hr.symm) rfl

end Star3Embedding

/-! ### Part 5: Concrete `NC^0` Circuits, Constructive Light-Cone Counting, & Unconditional Separation -/

section NC0LowerBound

/-- Concrete fan-in-2 Boolean circuit gate expression of depth `≤ d` over arbitrary input
    variables `In` (allowing arbitrary non-geometric wiring and arbitrary 1- or 2-bit gates!). -/
inductive BoolGateExpr (In : Type) : Nat → Type where
  | const {d : Nat} : Bool → BoolGateExpr In d
  | input {d : Nat} : In → BoolGateExpr In d
  | unary {d : Nat} : (Bool → Bool) → BoolGateExpr In d → BoolGateExpr In (d + 1)
  | binary {d : Nat} : (Bool → Bool → Bool) → BoolGateExpr In d → BoolGateExpr In d → BoolGateExpr In (d + 1)

def BoolGateExpr.eval {In : Type} {d : Nat} (assign : In → Bool) : BoolGateExpr In d → Bool
  | .const b => b
  | .input v => assign v
  | .unary op e => op (e.eval assign)
  | .binary op e1 e2 => op (e1.eval assign) (e2.eval assign)

def BoolGateExpr.support {In : Type} {d : Nat} : BoolGateExpr In d → List In
  | .const _ => []
  | .input v => [v]
  | .unary _ e => e.support
  | .binary _ e1 e2 => e1.support ++ e2.support

/-- Every fan-in-2 Boolean circuit gate of depth `≤ d` depends on at most `2^d` input variables! -/
theorem BoolGateExpr.support_length_le {In : Type} :
    ∀ {d : Nat} (e : BoolGateExpr In d), e.support.length ≤ 2 ^ d
  | d, .const _ => Nat.zero_le _
  | d, .input _ => by
      change 1 ≤ 2 ^ d
      exact Nat.one_le_two_pow
  | d + 1, .unary _ e =>
      Nat.le_trans (support_length_le e) (by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_add_right _ _)
  | d + 1, .binary _ e1 e2 => by
      simp only [support, List.length_append]
      have h1 := support_length_le e1
      have h2 := support_length_le e2
      rw [Nat.pow_succ, Nat.mul_two]; omega

theorem BoolGateExpr.eval_eq_of_support_agree {In : Type} {a1 a2 : In → Bool} :
    ∀ {d : Nat} (e : BoolGateExpr In d),
      (∀ v, v ∈ e.support → a1 v = a2 v) → e.eval a1 = e.eval a2
  | _, .const _, _ => rfl
  | _, .input v, h => h v (by simp [support])
  | _, .unary op e, h => congrArg op (eval_eq_of_support_agree e h)
  | _, .binary op e1 e2, h => by
      have h1 := eval_eq_of_support_agree e1 (fun v hv => h v (by simp [support, hv]))
      have h2 := eval_eq_of_support_agree e2 (fun v hv => h v (by simp [support, hv]))
      rw [eval, eval, h1, h2]

/-- Input wire alphabet for a 2D `L × L` Hidden Linear Function instance `(A, b)`. -/
inductive Grid2DVar (L : Nat) where
  | diag (p : Grid2DSite L)
  | edge (p q : Grid2DSite L)
  | lin (p : Grid2DSite L)

def evalGrid2DVar {L : Nat} (inst : HLFInstance (L * L)) : Grid2DVar L → Bool
  | .diag p => inst.A (encodePair p) (encodePair p)
  | .edge p q => if p = q then false else inst.A (encodePair p) (encodePair q)
  | .lin p => inst.b (encodePair p)

/-- Concrete fan-in-2 depth-`d` `NC^0` classical circuit computing `L²` output bits from `2D-HLF`. -/
abbrev NC0Grid2DCircuit (L d : Nat) := Fin (L * L) → BoolGateExpr (Grid2DVar L) d

def NC0Grid2DCircuit.eval {L d : Nat} (F : NC0Grid2DCircuit L d)
    (inst : HLFInstance (L * L)) : Fin (L * L) → Bool :=
  fun w => (F w).eval (evalGrid2DVar inst)

/-- Abstract bounded-light-cone `2D-HLF` classical circuit with diagonal light-cone size `≤ K`. -/
structure BoundedLightCone2D (L K : Nat) where
  eval : HLFInstance (L * L) → (Fin (L * L) → Bool)
  cone : Grid2DSite L → List (Grid2DSite L)
  cone_le : ∀ w : Grid2DSite L, (cone w).length ≤ K
  depends_only_on_cone : ∀ (inst1 inst2 : HLFInstance (L * L)) (w : Grid2DSite L),
    (∀ i j, i ≠ j → inst1.A i j = inst2.A i j) →
    (∀ i, inst1.b i = inst2.b i) →
    (∀ u, u ∈ cone w → inst1.A (encodePair u) (encodePair u) = inst2.A (encodePair u) (encodePair u)) →
    eval inst1 (encodePair w) = eval inst2 (encodePair w)

def extractDiagSites {L : Nat} : List (Grid2DVar L) → List (Grid2DSite L)
  | [] => []
  | .diag p :: tl => p :: extractDiagSites tl
  | .edge _ _ :: tl => extractDiagSites tl
  | .lin _ :: tl => extractDiagSites tl

theorem extractDiagSites_length_le {L : Nat} (vs : List (Grid2DVar L)) :
    (extractDiagSites vs).length ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v tl ih => cases v <;> simp [extractDiagSites] <;> omega

theorem mem_extractDiagSites_of_mem {L : Nat} (vs : List (Grid2DVar L)) (p : Grid2DSite L)
    (h : Grid2DVar.diag p ∈ vs) : p ∈ extractDiagSites vs := by
  induction vs with
  | nil => cases h
  | cons v tl ih =>
      simp only [List.mem_cons] at h
      cases v with
      | diag q =>
          rcases h with heq | htl
          · cases heq; simp [extractDiagSites]
          · simp [extractDiagSites, ih htl]
      | edge _ _ =>
          rcases h with heq | htl
          · cases heq
          · exact ih htl
      | lin _ =>
          rcases h with heq | htl
          · cases heq
          · exact ih htl

/-- Every concrete depth-`d` fan-in-2 classical circuit `NC0Grid2DCircuit L d` is a
    `BoundedLightCone2D L (2 ^ d)` circuit! -/
def NC0Grid2DCircuit.toBoundedLightCone {L d : Nat} (F : NC0Grid2DCircuit L d) :
    BoundedLightCone2D L (2 ^ d) where
  eval := F.eval
  cone := fun w => extractDiagSites (F (encodePair w)).support
  cone_le := fun w =>
    Nat.le_trans (extractDiagSites_length_le _) (BoolGateExpr.support_length_le _)
  depends_only_on_cone := fun inst1 inst2 w hoff hlin hdiag => by
    unfold NC0Grid2DCircuit.eval
    refine BoolGateExpr.eval_eq_of_support_agree (F (encodePair w)) (fun v hv => ?_)
    cases v with
    | diag u =>
        exact hdiag u (mem_extractDiagSites_of_mem _ u hv)
    | edge p q =>
        unfold evalGrid2DVar
        by_cases hpq : p = q
        · simp [hpq]
        · simp only [hpq, ↓reduceIte]
          exact hoff _ _ (fun he => hpq (encodePair_inj he))
    | lin p =>
        exact hlin (encodePair p)

/-- **Clean (Non-Interacting) Triple Predicate (`isCleanTriple`)**:
    A leaf triple `(q0, q1, q2) ∈ (QBox m)³` is clean for `C` iff:
    - `C.cone (starCenter m)` avoids all three leaves `leaf0 q0, leaf1 q1, leaf2 q2`, AND
    - For every vertex `w` on Arm `k` (`k ∈ {0, 1, 2}`), `C.cone w` avoids both foreign leaves `leaf_j q_j` (`j ≠ k`)! -/
def isBadTriple {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Bool :=
  listHas (C.cone (starCenter m)) (leaf0 m q0) ||
  listHas (C.cone (starCenter m)) (leaf1 m q1) ||
  listHas (C.cone (starCenter m)) (leaf2 m q2) ||
  (arm0List m q0).any (fun w => listHas (C.cone w) (leaf1 m q1)) ||
  (arm0List m q0).any (fun w => listHas (C.cone w) (leaf2 m q2)) ||
  (arm1List m q1).any (fun w => listHas (C.cone w) (leaf0 m q0)) ||
  (arm1List m q1).any (fun w => listHas (C.cone w) (leaf2 m q2)) ||
  (arm2List m q2).any (fun w => listHas (C.cone w) (leaf0 m q0)) ||
  (arm2List m q2).any (fun w => listHas (C.cone w) (leaf1 m q1))

def isCleanTriple {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Bool :=
  !(isBadTriple C q0 q1 q2)

/-- **Clean-Triple Locality Reduction (`clean_triple_local_ghz_decomp`)**:
    On ANY clean triple `(q0, q1, q2)`, the `F_2` parity `C.eval(star3HLF ...) · star3Kernel`
    splits into a purely local 3-party classical GHZ strategy `f0(x0) ⊕ f1(x1) ⊕ f2(x2)`! -/
theorem clean_triple_local_ghz_decomp {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    ∃ (f0 f1 f2 : Bool → Bool),
      ∀ (x0 x1 x2 : Bool),
        f2Dot (C.eval (star3HLF m q0 q1 q2 x0 x1 x2)) (star3Kernel m q0 q1 q2 x0 x1 x2) =
          Bool.xor (Bool.xor (f0 x0) (f1 x1)) (f2 x2) := by
  unfold isCleanTriple isBadTriple at hclean
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hclean
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, ha01⟩, ha02⟩, ha10⟩, ha12⟩, ha20⟩, ha21⟩ := hclean
  -- Helper: `star3HLF` off-diagonal edges and `b` are independent of `(x0, x1, x2)`!
  have hoff : ∀ x0 x1 x2 y0 y1 y2 i j, i ≠ j →
      (star3HLF m q0 q1 q2 x0 x1 x2).A i j = (star3HLF m q0 q1 q2 y0 y1 y2).A i j := by
    intro x0 x1 x2 y0 y1 y2 i j hne; simp [star3HLF, hne]
  have hlin : ∀ x0 x1 x2 y0 y1 y2 i,
      (star3HLF m q0 q1 q2 x0 x1 x2).b i = (star3HLF m q0 q1 q2 y0 y1 y2).b i := fun _ _ _ _ _ _ _ => rfl
  -- Center bit is independent of ALL of `(x0, x1, x2)`!
  have hCenter_const : ∀ x0 x1 x2,
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (encodePair (starCenter m)) =
      C.eval (star3HLF m q0 q1 q2 false false false) (encodePair (starCenter m)) := by
    intro x0 x1 x2
    refine C.depends_only_on_cone _ _ (starCenter m) (hoff _ _ _ _ _ _ ) (hlin _ _ _ _ _ _) (fun u hu => ?_)
    have hn0 : u ≠ leaf0 m q0 := fun e => not_mem_of_listHas_false hc0 (e ▸ hu)
    have hn1 : u ≠ leaf1 m q1 := fun e => not_mem_of_listHas_false hc1 (e ▸ hu)
    have hn2 : u ≠ leaf2 m q2 := fun e => not_mem_of_listHas_false hc2 (e ▸ hu)
    simp [star3HLF, star3Diag, hn0, hn1, hn2]
  -- Each Arm `k` bit depends ONLY on `x_k`!
  have hArm0_local : ∀ w x0 x1 x2, inArm0 m q0 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (encodePair w) =
      C.eval (star3HLF m q0 q1 q2 x0 false false) (encodePair w) := by
    intro w x0 x1 x2 hw
    have hwmem := mem_arm0List_of_inArm0 m q0 hw
    have hw1 : listHas (C.cone w) (leaf1 m q1) = false := by
      cases h : listHas (C.cone w) (leaf1 m q1)
      · rfl
      · have htrue : (arm0List m q0).any (fun u => listHas (C.cone u) (leaf1 m q1)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha01] at htrue; cases htrue
    have hw2 : listHas (C.cone w) (leaf2 m q2) = false := by
      cases h : listHas (C.cone w) (leaf2 m q2)
      · rfl
      · have htrue : (arm0List m q0).any (fun u => listHas (C.cone u) (leaf2 m q2)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha02] at htrue; cases htrue
    refine C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => ?_)
    have hn1 : u ≠ leaf1 m q1 := fun e => not_mem_of_listHas_false hw1 (e ▸ hu)
    have hn2 : u ≠ leaf2 m q2 := fun e => not_mem_of_listHas_false hw2 (e ▸ hu)
    simp [star3HLF, star3Diag, hn1, hn2]
  have hArm1_local : ∀ w x0 x1 x2, inArm1 m q1 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (encodePair w) =
      C.eval (star3HLF m q0 q1 q2 false x1 false) (encodePair w) := by
    intro w x0 x1 x2 hw
    have hwmem := mem_arm1List_of_inArm1 m q1 hw
    have hw0 : listHas (C.cone w) (leaf0 m q0) = false := by
      cases h : listHas (C.cone w) (leaf0 m q0)
      · rfl
      · have htrue : (arm1List m q1).any (fun u => listHas (C.cone u) (leaf0 m q0)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha10] at htrue; cases htrue
    have hw2 : listHas (C.cone w) (leaf2 m q2) = false := by
      cases h : listHas (C.cone w) (leaf2 m q2)
      · rfl
      · have htrue : (arm1List m q1).any (fun u => listHas (C.cone u) (leaf2 m q2)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha12] at htrue; cases htrue
    refine C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => ?_)
    have hn0 : u ≠ leaf0 m q0 := fun e => not_mem_of_listHas_false hw0 (e ▸ hu)
    have hn2 : u ≠ leaf2 m q2 := fun e => not_mem_of_listHas_false hw2 (e ▸ hu)
    simp [star3HLF, star3Diag, hn0, hn2]
  have hArm2_local : ∀ w x0 x1 x2, inArm2 m q2 w = true →
      C.eval (star3HLF m q0 q1 q2 x0 x1 x2) (encodePair w) =
      C.eval (star3HLF m q0 q1 q2 false false x2) (encodePair w) := by
    intro w x0 x1 x2 hw
    have hwmem := mem_arm2List_of_inArm2 m q2 hw
    have hw0 : listHas (C.cone w) (leaf0 m q0) = false := by
      cases h : listHas (C.cone w) (leaf0 m q0)
      · rfl
      · have htrue : (arm2List m q2).any (fun u => listHas (C.cone u) (leaf0 m q0)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha20] at htrue; cases htrue
    have hw1 : listHas (C.cone w) (leaf1 m q1) = false := by
      cases h : listHas (C.cone w) (leaf1 m q1)
      · rfl
      · have htrue : (arm2List m q2).any (fun u => listHas (C.cone u) (leaf1 m q1)) = true :=
          List.any_eq_true.mpr ⟨w, hwmem, h⟩
        rw [ha21] at htrue; cases htrue
    refine C.depends_only_on_cone _ _ w (hoff _ _ _ _ _ _) (hlin _ _ _ _ _ _) (fun u hu => ?_)
    have hn0 : u ≠ leaf0 m q0 := fun e => not_mem_of_listHas_false hw0 (e ▸ hu)
    have hn1 : u ≠ leaf1 m q1 := fun e => not_mem_of_listHas_false hw1 (e ▸ hu)
    simp [star3HLF, star3Diag, hn0, hn1]
  -- Define the three purely local Boolean strategies `(f0, f1, f2)`!
  let f0 : Bool → Bool := fun x0 =>
    bgkFinXor (fun i : Fin (starL m * starL m) =>
      let w := splitIdx i
      let z := C.eval (star3HLF m q0 q1 q2 x0 false false) i
      if w = starCenter m then C.eval (star3HLF m q0 q1 q2 false false false) i
      else if inArm0 m q0 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x0 else true)
      else false)
  let f1 : Bool → Bool := fun x1 =>
    bgkFinXor (fun i : Fin (starL m * starL m) =>
      let w := splitIdx i
      let z := C.eval (star3HLF m q0 q1 q2 false x1 false) i
      if inArm1 m q1 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x1 else true)
      else false)
  let f2 : Bool → Bool := fun x2 =>
    bgkFinXor (fun i : Fin (starL m * starL m) =>
      let w := splitIdx i
      let z := C.eval (star3HLF m q0 q1 q2 false false x2) i
      if inArm2 m q2 w then
        z && (if decide ((w.1.val + w.2.val) % 2 = 1) then x2 else true)
      else false)
  refine ⟨f0, f1, f2, fun x0 x1 x2 => ?_⟩
  dsimp only [f0, f1, f2, f2Dot]
  rw [← bgkFinXor_xor, ← bgkFinXor_xor]
  refine bgkFinXor_congr (fun i => ?_)
  have hi : i = encodePair (splitIdx i) := (encodePair_splitIdx i).symm
  generalize splitIdx i = w at hi ⊢
  have hdisj := star3_arms_disjoint m q0 q1 q2 w
  unfold star3Kernel star3KernelSite; dsimp only
  rw [hi, splitIdx_encodePair]
  by_cases hC : w = starCenter m
  · have ⟨_, hn1, hn2⟩ := hdisj.1 hC
    subst hC
    simp only [hn1, hn2, ↓reduceIte, Bool.and_true, Bool.xor_false, Bool.false_eq_true]
    rw [hCenter_const]
  · simp only [hC, ↓reduceIte]
    cases ha0 : inArm0 m q0 w with
    | true =>
        have ⟨hn1, hn2⟩ := hdisj.2.1 ha0
        simp only [hn1, hn2, ↓reduceIte, Bool.xor_false, Bool.false_eq_true]
        rw [hArm0_local w x0 x1 x2 ha0]
    | false =>
        cases ha1 : inArm1 m q1 w with
        | true =>
            have hn2 := hdisj.2.2 ha1
            simp only [hn2, ↓reduceIte, Bool.false_xor, Bool.xor_false, Bool.false_eq_true]
            rw [hArm1_local w x0 x1 x2 ha1]
        | false =>
            cases ha2 : inArm2 m q2 w with
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
                rw [hArm2_local w x0 x1 x2 ha2]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor]

/-- Number of the 4 valid GHZ inputs on which `C` solves `star3HLF m q0 q1 q2`. -/
def star3WinCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) (q0 q1 q2 : QBox m) : Nat :=
  finNatSum (fun k : Fin 4 =>
    let t := ghzValidTriple k
    bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
      (C.eval (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2))))

/-- On EVERY clean triple `(q0, q1, q2)`, `C` solves AT MOST `3` of the `4` valid GHZ instances! -/
theorem clean_triple_wins_at_most_three {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    star3WinCount C q0 q1 q2 ≤ 3 := by
  obtain ⟨f0, f1, f2, hloc⟩ := clean_triple_local_ghz_decomp C q0 q1 q2 hclean
  have hle : star3WinCount C q0 q1 q2 ≤ localGHZWinCount f0 f1 f2 := by
    unfold star3WinCount localGHZWinCount
    refine finNatSum_le (fun k => ?_)
    dsimp only
    let t := ghzValidTriple k
    have hval := ghzValidTriple_valid k
    cases hs : solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
        (C.eval (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)) with
    | false => exact Nat.zero_le _
    | true =>
        have hsol := (solvesHLFBool_eq_true_iff _ _).mp hs
        have hker := star3Kernel_in_kernel m q0 q1 q2 t.1 t.2.1 t.2.2 hval
        have hdot := hsol _ hker
        rw [hloc t.1 t.2.1 t.2.2, star3Kernel_hiddenLinear m q0 q1 q2 t.1 t.2.1 t.2.2 hval] at hdot
        have hw : winsGHZBool t.1 t.2.1 t.2.2 (f0 t.1) (f1 t.2.1) (f2 t.2.2) = true :=
          (winsGHZBool_eq_true_iff _ _ _ _ _ _).mpr hdot
        dsimp only [t] at hw ⊢
        rw [hw]; exact Nat.le_refl 1
  exact Nat.le_trans hle (local_deterministic_strategy_wins_at_most_three f0 f1 f2)

/-- On EVERY clean triple, there exists a valid GHZ input on which `C` fails `2D-HLF`! -/
theorem clean_triple_refutes_deterministic {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (q0 q1 q2 : QBox m) (hclean : isCleanTriple C q0 q1 q2 = true) :
    ∃ (x0 x1 x2 : Bool), ValidGHZInput x0 x1 x2 ∧
      ¬ SolvesHLF (star3HLF m q0 q1 q2 x0 x1 x2) (C.eval (star3HLF m q0 q1 q2 x0 x1 x2)) := by
  have hle := clean_triple_wins_at_most_three C q0 q1 q2 hclean
  have hnotall : ¬ (∀ k : Fin 4,
      solvesHLFBool (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)
        (C.eval (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)) = true) := by
    intro hall
    have h4 : star3WinCount C q0 q1 q2 = 4 := by
      unfold star3WinCount
      rw [finNatSum_congr (g := fun _ => 1) (fun k => by dsimp only; rw [hall k]; rfl), finNatSum_const]
    omega
  -- Constructively inspect all 4 valid triples `0, 1, 2, 3` (zero `Classical.choice`!)
  let check := fun k : Fin 4 =>
    solvesHLFBool (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2)
      (C.eval (star3HLF m q0 q1 q2 (ghzValidTriple k).1 (ghzValidTriple k).2.1 (ghzValidTriple k).2.2))
  cases h0 : check ⟨0, by decide⟩
  · exact ⟨false, false, false, rfl, fun h => by
      have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨0, by decide⟩ = true from this] at h0; cases h0⟩
  · cases h1 : check ⟨1, by decide⟩
    · exact ⟨false, true, true, rfl, fun h => by
        have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨1, by decide⟩ = true from this] at h1; cases h1⟩
    · cases h2 : check ⟨2, by decide⟩
      · exact ⟨true, false, true, rfl, fun h => by
          have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨2, by decide⟩ = true from this] at h2; cases h2⟩
      · cases h3 : check ⟨3, by decide⟩
        · exact ⟨true, true, false, rfl, fun h => by
            have := (solvesHLFBool_eq_true_iff _ _).mpr h; rw [show check ⟨3, by decide⟩ = true from this] at h3; cases h3⟩
        · exfalso; apply hnotall; intro k
          have hk : k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ ∨ k = ⟨2, by decide⟩ ∨ k = ⟨3, by decide⟩ := by
            rcases k with ⟨v, hv⟩; rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
          rcases hk with rfl | rfl | rfl | rfl <;> assumption

/-! #### Constructive Pigeonhole & Bad-Triple Counting (`≤ 24 K m^5 + 3 K m^4` out of `m^6`) -/

/-- Constructive injective-hit bound: an injective map `f : Fin M → α` hits a fixed value `a`
    at most once! -/
private theorem countFinEq_le_one {M : Nat} {α : Type} [DecidableEq α]
    (f : Fin M → α) (hf : ∀ i j, f i = f j → i = j) (a : α) :
    finNatSum (fun i : Fin M => bNat (decide (f i = a))) ≤ 1 := by
  induction M with
  | zero => exact Nat.zero_le 1
  | succ M ih =>
      simp only [finNatSum]
      by_cases hlast : f (Fin.last M) = a
      · have hpre : finNatSum (fun i : Fin M => bNat (decide (f i.castSucc = a))) = 0 := by
          refine finNatSum_eq_zero (fun i => ?_)
          have hne : f i.castSucc ≠ a := fun he =>
            Fin.castSucc_ne_last i (hf i.castSucc (Fin.last M) (he.trans hlast.symm))
          simp [hne, bNat]
        rw [hpre, hlast]; simp [bNat]
      · have h1 := ih (fun i => f i.castSucc) (fun i j h => Fin.castSucc_inj.mp (hf _ _ h))
        simp only [hlast, decide_false, bNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact h1

/-- Constructive list-hit bound: an injective map `f : Fin M → α` lands inside `L : List α`
    for at most `L.length` indices! -/
theorem countFinHitList_le {M : Nat} {α : Type} [DecidableEq α]
    (f : Fin M → α) (hf : ∀ i j, f i = f j → i = j) (L : List α) :
    finNatSum (fun i : Fin M => bNat (listHas L (f i))) ≤ L.length := by
  induction L with
  | nil =>
      have h0 : finNatSum (fun i : Fin M => bNat (listHas ([] : List α) (f i))) = 0 :=
        finNatSum_eq_zero (fun _ => rfl)
      rw [h0]; exact Nat.le_refl 0
  | cons a tl ih =>
      have hstep : ∀ i : Fin M,
          bNat (listHas (a :: tl) (f i)) ≤ bNat (decide (f i = a)) + bNat (listHas tl (f i)) := by
        intro i
        rw [listHas_cons]
        by_cases h : f i = a
        · have heq : a = f i := h.symm
          rw [decide_eq_true heq, decide_eq_true h, Bool.true_or]
          cases listHas tl (f i) <;> decide
        · have hne : a ≠ f i := Ne.symm h
          rw [decide_eq_false hne, decide_eq_false h, Bool.false_or]
          cases listHas tl (f i) <;> decide
      have hsum := finNatSum_le hstep
      rw [finNatSum_add] at hsum
      have h1 := countFinEq_le_one f hf a
      simp only [List.length_cons]
      omega

/-- Constructive union-over-arm bound: scanning an arm list `arm` of length `≤ 4m` where each
    site `w` has `|(C.cone w)| ≤ K` hits an injective leaf map at most `4 * m * K` times! -/
private theorem countFinHitArm_le {m K : Nat} (C : BoundedLightCone2D (starL m) K)
    (leaf : QBox m → Grid2DSite (starL m))
    (hleaf : ∀ p q, leaf p = leaf q → p = q)
    (arm : List (Grid2DSite (starL m))) :
    finNatSum (fun j : Fin (m * m) => bNat (arm.any (fun w => listHas (C.cone w) (leaf (splitIdx j))))) ≤
      arm.length * K := by
  induction arm with
  | nil =>
      have h0 : finNatSum (fun j : Fin (m * m) =>
          bNat (([] : List (Grid2DSite (starL m))).any (fun w => listHas (C.cone w) (leaf (splitIdx j))))) = 0 :=
        finNatSum_eq_zero (fun _ => rfl)
      rw [h0]; exact Nat.zero_le _
  | cons w tl ih =>
      have hstep : ∀ j : Fin (m * m),
          bNat ((w :: tl).any (fun u => listHas (C.cone u) (leaf (splitIdx j)))) ≤
          bNat (listHas (C.cone w) (leaf (splitIdx j))) +
          bNat (tl.any (fun u => listHas (C.cone u) (leaf (splitIdx j)))) := by
        intro j; simp only [List.any_cons]
        cases listHas (C.cone w) (leaf (splitIdx j)) <;>
        cases tl.any (fun u => listHas (C.cone u) (leaf (splitIdx j))) <;> decide
      have hsum := finNatSum_le hstep
      rw [finNatSum_add] at hsum
      have hinj : ∀ i j : Fin (m * m), leaf (splitIdx i) = leaf (splitIdx j) → i = j := by
        intro i j h; have hs := hleaf _ _ h
        rw [← encodePair_splitIdx i, ← encodePair_splitIdx j, hs]
      have hw : finNatSum (fun j : Fin (m * m) => bNat (listHas (C.cone w) (leaf (splitIdx j)))) ≤ K :=
        Nat.le_trans (countFinHitList_le (fun j => leaf (splitIdx j)) hinj (C.cone w)) (C.cone_le w)
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Total number of bad triples `(q0, q1, q2) ∈ (QBox m)³` (`m^6` total triples). -/
def badTripleCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finNatSum (fun i0 : Fin (m * m) =>
    finNatSum (fun i1 : Fin (m * m) =>
      finNatSum (fun i2 : Fin (m * m) =>
        bNat (isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)))))

/-- Total number of clean triples `(q0, q1, q2) ∈ (QBox m)³`. -/
def cleanTripleCount {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finNatSum (fun i0 : Fin (m * m) =>
    finNatSum (fun i1 : Fin (m * m) =>
      finNatSum (fun i2 : Fin (m * m) =>
        bNat (isCleanTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)))))

theorem clean_add_bad_eq_m6 {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    cleanTripleCount C + badTripleCount C = m ^ 6 := by
  unfold cleanTripleCount badTripleCount isCleanTriple
  simp only [← finNatSum_add]
  have h1 : ∀ i0 i1 i2 : Fin (m * m),
      bNat (!(isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2))) +
      bNat (isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)) = 1 := by
    intro i0 i1 i2; cases isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2) <;> rfl
  simp only [h1, finNatSum_const, Nat.mul_one]
  have hpow : m * m * (m * m * (m * m)) = m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  exact hpow

/-- **Constructive Bad-Triple Counting Theorem (`badTripleCount_le`)**:
    For EVERY `m : Nat`, EVERY cone bound `K : Nat`, and EVERY `C : BoundedLightCone2D (starL m) K`:
    `badTripleCount C ≤ 24 * K * m ^ 5 + 3 * K * m ^ 4`! -/
theorem badTripleCount_le {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    badTripleCount C ≤ 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
  have bOr_le : ∀ a b : Bool, bNat (a || b) ≤ bNat a + bNat b := by
    intro a b; cases a <;> cases b <;> decide
  have hpt : ∀ i0 i1 i2 : Fin (m * m),
      bNat (isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)) ≤
      bNat (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0))) +
      bNat (listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1))) +
      bNat (listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2))) +
      bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1)))) +
      bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2)))) +
      bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0)))) +
      bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2)))) +
      bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0)))) +
      bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1)))) := by
    intro i0 i1 i2; unfold isBadTriple
    have h1 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))) ||
        (arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))) ||
        (arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))) ||
        (arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))
        ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))
    have h2 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))) ||
        (arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))) ||
        (arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))
        ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))
    have h3 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))) ||
        (arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))
        ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))
    have h4 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))
        ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))
    have h5 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)) ||
        (arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))
        ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))
    have h6 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)) ||
        listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)))
        ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))
    have h7 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)) ||
        listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)))
        (listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)))
    have h8 := bOr_le (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)))
        (listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)))
    omega
  have hsum := finNatSum_le (fun i0 => finNatSum_le (fun i1 => finNatSum_le (fun i2 => hpt i0 i1 i2)))
  simp only [finNatSum_add] at hsum
  -- Bound each of the 9 triple sums cleanly!
  have hinj0 : ∀ i j : Fin (m * m), leaf0 m (splitIdx i) = leaf0 m (splitIdx j) → i = j := fun i j h => by
    have := leaf0_inj m h; rw [← encodePair_splitIdx i, ← encodePair_splitIdx j, this]
  have hinj1 : ∀ i j : Fin (m * m), leaf1 m (splitIdx i) = leaf1 m (splitIdx j) → i = j := fun i j h => by
    have := leaf1_inj m h; rw [← encodePair_splitIdx i, ← encodePair_splitIdx j, this]
  have hinj2 : ∀ i j : Fin (m * m), leaf2 m (splitIdx i) = leaf2 m (splitIdx j) → i = j := fun i j h => by
    have := leaf2_inj m h; rw [← encodePair_splitIdx i, ← encodePair_splitIdx j, this]
  have hM4 : m * m * (m * m) = m ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hM5 : m * m * (m * m * (4 * m * K)) = 4 * K * m ^ 5 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hKM4 : m * m * (m * m * K) = K * m ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hC0 : finNatSum (fun i0 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) => finNatSum (fun _ : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)))))) ≤ K * m ^ 4 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    have h1 := Nat.le_trans (countFinHitList_le _ hinj0 (C.cone (starCenter m))) (C.cone_le (starCenter m))
    calc m * m * (m * m * finNatSum (fun i0 => bNat (listHas (C.cone (starCenter m)) (leaf0 m (splitIdx i0)))))
        ≤ m * m * (m * m * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = K * m ^ 4 := hKM4
  have hC1 : finNatSum (fun _ : Fin (m * m) => finNatSum (fun i1 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)))))) ≤ K * m ^ 4 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    have h1 := Nat.le_trans (countFinHitList_le _ hinj1 (C.cone (starCenter m))) (C.cone_le (starCenter m))
    calc m * m * (m * m * finNatSum (fun i1 => bNat (listHas (C.cone (starCenter m)) (leaf1 m (splitIdx i1)))))
        ≤ m * m * (m * m * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = K * m ^ 4 := hKM4
  have hC2 : finNatSum (fun _ : Fin (m * m) => finNatSum (fun _ : Fin (m * m) => finNatSum (fun i2 : Fin (m * m) =>
      bNat (listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)))))) ≤ K * m ^ 4 := by
    simp only [finNatSum_const]
    have h1 := Nat.le_trans (countFinHitList_le _ hinj2 (C.cone (starCenter m))) (C.cone_le (starCenter m))
    calc m * m * (m * m * finNatSum (fun i2 => bNat (listHas (C.cone (starCenter m)) (leaf2 m (splitIdx i2)))))
        ≤ m * m * (m * m * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ = K * m ^ 4 := hKM4
  have hA01 : finNatSum (fun i0 : Fin (m * m) => finNatSum (fun i1 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) =>
      bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    calc m * m * finNatSum (fun i0 => finNatSum (fun i1 =>
            bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i0 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf1 m) (fun _ _ h => leaf1_inj m h) (arm0List m (splitIdx i0)))
            (Nat.mul_le_mul_right K (arm0List_length_le m (splitIdx i0)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hA02 : finNatSum (fun i0 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) => finNatSum (fun i2 : Fin (m * m) =>
      bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    calc m * m * finNatSum (fun i0 => finNatSum (fun i2 =>
            bNat ((arm0List m (splitIdx i0)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i0 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf2 m) (fun _ _ h => leaf2_inj m h) (arm0List m (splitIdx i0)))
            (Nat.mul_le_mul_right K (arm0List_length_le m (splitIdx i0)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hA10 : finNatSum (fun i0 : Fin (m * m) => finNatSum (fun i1 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) =>
      bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    rw [finNatSum_comm]
    calc m * m * finNatSum (fun i1 => finNatSum (fun i0 =>
            bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i1 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf0 m) (fun _ _ h => leaf0_inj m h) (arm1List m (splitIdx i1)))
            (Nat.mul_le_mul_right K (arm1List_length_le m (splitIdx i1)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hA12 : finNatSum (fun _ : Fin (m * m) => finNatSum (fun i1 : Fin (m * m) => finNatSum (fun i2 : Fin (m * m) =>
      bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const]
    calc m * m * finNatSum (fun i1 => finNatSum (fun i2 =>
            bNat ((arm1List m (splitIdx i1)).any (fun w => listHas (C.cone w) (leaf2 m (splitIdx i2))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i1 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf2 m) (fun _ _ h => leaf2_inj m h) (arm1List m (splitIdx i1)))
            (Nat.mul_le_mul_right K (arm1List_length_le m (splitIdx i1)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hA20 : finNatSum (fun i0 : Fin (m * m) => finNatSum (fun _ : Fin (m * m) => finNatSum (fun i2 : Fin (m * m) =>
      bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const, finNatSum_mul_left]
    rw [finNatSum_comm]
    calc m * m * finNatSum (fun i2 => finNatSum (fun i0 =>
            bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf0 m (splitIdx i0))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i2 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf0 m) (fun _ _ h => leaf0_inj m h) (arm2List m (splitIdx i2)))
            (Nat.mul_le_mul_right K (arm2List_length_le m (splitIdx i2)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hA21 : finNatSum (fun _ : Fin (m * m) => finNatSum (fun i1 : Fin (m * m) => finNatSum (fun i2 : Fin (m * m) =>
      bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))))) ≤ 4 * K * m ^ 5 := by
    simp only [finNatSum_const]
    rw [finNatSum_comm]
    calc m * m * finNatSum (fun i2 => finNatSum (fun i1 =>
            bNat ((arm2List m (splitIdx i2)).any (fun w => listHas (C.cone w) (leaf1 m (splitIdx i1))))))
        ≤ m * m * finNatSum (fun _ : Fin (m * m) => 4 * m * K) := by
          refine Nat.mul_le_mul_left _ (finNatSum_le (fun i2 => ?_))
          exact Nat.le_trans (countFinHitArm_le C (leaf1 m) (fun _ _ h => leaf1_inj m h) (arm2List m (splitIdx i2)))
            (Nat.mul_le_mul_right K (arm2List_length_le m (splitIdx i2)))
      _ = m * m * (m * m * (4 * m * K)) := by rw [finNatSum_const]
      _ = 4 * K * m ^ 5 := hM5
  have hfinal : badTripleCount C ≤
      K * m ^ 4 + K * m ^ 4 + K * m ^ 4 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 := by
    unfold badTripleCount; omega
  have h3 : K * m ^ 4 + K * m ^ 4 + K * m ^ 4 = 3 * K * m ^ 4 := by
    rw [show 3 * K * m ^ 4 = (1 + 1 + 1) * (K * m ^ 4) by rw [Nat.mul_assoc]]
    simp only [Nat.add_mul, Nat.one_mul]
  have h24 : 4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 +
      4 * K * m ^ 5 + 4 * K * m ^ 5 + 4 * K * m ^ 5 = 24 * K * m ^ 5 := by
    rw [show 24 * K * m ^ 5 = (4 + 4 + 4 + 4 + 4 + 4) * (K * m ^ 5) by rw [Nat.mul_assoc]]
    simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Constructive search lemma: if `finNatSum g > 0`, extract an index `k` with `g k > 0`. -/
private theorem exists_pos_of_finNatSum_pos :
    ∀ {N : Nat} (g : Fin N → Nat), 0 < finNatSum g → ∃ k : Fin N, 0 < g k
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | N + 1, g, h => by
      simp only [finNatSum] at h
      by_cases hlast : 0 < g (Fin.last N)
      · exact ⟨Fin.last N, hlast⟩
      · have hpre : 0 < finNatSum (fun i : Fin N => g i.castSucc) := by omega
        obtain ⟨k, hk⟩ := exists_pos_of_finNatSum_pos (fun i => g i.castSucc) hpre
        exact ⟨k.castSucc, hk⟩

/-- Threshold arithmetic: `m ≥ 25 * K + 1` guarantees `24 * K * m^5 + 3 * K * m^4 < m^6`. -/
theorem star3_threshold_lt (m K : Nat) (hm : 25 * K + 1 ≤ m) :
    24 * K * m ^ 5 + 3 * K * m ^ 4 < m ^ 6 := by
  have hm_pos : 0 < m := by omega
  have hm4_pos : 0 < m ^ 4 := Nat.pow_pos hm_pos
  have h1 : 24 * K * m + 3 * K < m * m := by
    have hmul : (24 * K + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 : (24 * K * m + 3 * K) * m ^ 4 < (m * m) * m ^ 4 :=
    Nat.mul_lt_mul_of_pos_right h1 hm4_pos
  have hL : (24 * K * m + 3 * K) * m ^ 4 = 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
    rw [Nat.add_mul]
    have h5 : m * m ^ 4 = m ^ 5 := by simp [Nat.pow_succ]; ac_rfl
    congr 1; rw [Nat.mul_assoc, h5]
  have hR : (m * m) * m ^ 4 = m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  omega

/-- **Constructive Clean-Triple Existence Theorem (`exists_clean_triple_of_large_grid`)**:
    Whenever `24 * K * m^5 + 3 * K * m^4 < m^6` (in particular for ALL `m ≥ 25 * K + 1`),
    there constructively EXISTS a clean leaf triple `(q0, q1, q2) ∈ (QBox m)³`! -/
theorem exists_clean_triple_of_large_grid {m K : Nat}
    (C : BoundedLightCone2D (starL m) K) (hbound : 24 * K * m ^ 5 + 3 * K * m ^ 4 < m ^ 6) :
    ∃ (q0 q1 q2 : QBox m), isCleanTriple C q0 q1 q2 = true := by
  have hclean_pos : 0 < cleanTripleCount C := by
    have hsum := clean_add_bad_eq_m6 C
    have hbad := badTripleCount_le C
    omega
  obtain ⟨i0, hi0⟩ := exists_pos_of_finNatSum_pos _ hclean_pos
  obtain ⟨i1, hi1⟩ := exists_pos_of_finNatSum_pos _ hi0
  obtain ⟨i2, hi2⟩ := exists_pos_of_finNatSum_pos _ hi1
  refine ⟨splitIdx i0, splitIdx i1, splitIdx i2, ?_⟩
  cases hc : isCleanTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)
  · rw [hc] at hi2; simp [bNat] at hi2
  · rfl

/-- **Flagship Theorem 1 — Unconditional `QNC^0` vs. `NC^0` Separation (`nc0_cannot_solve_2d_hlf`)**:
    For EVERY classical depth `d : Nat`, EVERY grid parameter `m ≥ 25 * 2^d + 1`
    (`L = 4m + 1`), and EVERY arbitrary (non-geometric) fan-in-2 depth-`d` classical Boolean
    circuit `F : NC0Grid2DCircuit (4 * m + 1) d`:
    1. There EXISTS a 2D-grid-supported `2D-HLF` instance `inst` on `(4m + 1) × (4m + 1)` on which
       `F` outputs an INVALID solution (`¬ SolvesHLF inst (F.eval inst)`), AND
    2. On EVERY 2D-grid-supported `2D-HLF` instance (including `inst`), the explicit depth-6
       2D nearest-neighbor Clifford `QNC^0` circuit `depth6QNC0Mat` succeeds with exact
       probability **`1`** (`100%`)! -/
theorem nc0_cannot_solve_2d_hlf (d m : Nat) (hm : 25 * 2 ^ d + 1 ≤ m)
    (F : NC0Grid2DCircuit (starL m) d) :
    (∃ inst : HLFInstance (starL m * starL m),
      IsGridSupported (starL m) inst ∧ ¬ SolvesHLF inst (F.eval inst)) ∧
    (∀ inst : HLFInstance (starL m * starL m), IsGridSupported (starL m) inst →
      finSum (fun idx : Fin (2 ^ (starL m * starL m)) =>
        if solvesHLFBool inst (basisBits idx) then
          normSq (cMatVec (depth6QNC0Mat (starL m) inst) (cStdKet (zeroBasis (starL m * starL m))) idx)
        else (0 : DyadicQ)) = 1) := by
  refine ⟨?_, fun inst hgrid => depth6_qnc0_solves_2d_hlf_with_certainty (starL m) inst hgrid⟩
  let C := F.toBoundedLightCone
  obtain ⟨q0, q1, q2, hclean⟩ := exists_clean_triple_of_large_grid C (star3_threshold_lt m (2 ^ d) hm)
  obtain ⟨x0, x1, x2, hval, hfail⟩ := clean_triple_refutes_deterministic C q0 q1 q2 hclean
  exact ⟨star3HLF m q0 q1 q2 x0 x1 x2, star3HLF_gridSupported m q0 q1 q2 x0 x1 x2, hfail⟩

/-- **Flagship Theorem 2 — Randomized Shared-Randomness Fixed-Cone `RNC^0` `≤ 3/4` Bound
    (`rnc0_fixed_cone_max_three_quarters`)**:
    Consider ANY randomized depth-`d` `NC^0` circuit family `F_r` (`r : Fin M`, arbitrary
    randomness space `M`) whose output light cones on the diagonal inputs are fixed (`cone w`
    of size `≤ K` independent of `r` — e.g. any single depth-`d` circuit taking `(inst, r)`
    as inputs!). Whenever `m ≥ 25 * K + 1`, there EXISTS a fixed 3-quadrant star `(q0, q1, q2)`
    such that across all `4 * M` pairs `(valid GHZ input, random tape r)`, `F` wins AT MOST
    `3 * M` trials (`≤ 3/4` success probability)! -/
theorem rnc0_fixed_cone_max_three_quarters {m K M : Nat} (hm : 25 * K + 1 ≤ m)
    (cone : Grid2DSite (starL m) → List (Grid2DSite (starL m)))
    (hcone_le : ∀ w, (cone w).length ≤ K)
    (evalR : Fin M → HLFInstance (starL m * starL m) → (Fin (starL m * starL m) → Bool))
    (hdep : ∀ (r : Fin M) (inst1 inst2 : HLFInstance (starL m * starL m)) (w : Grid2DSite (starL m)),
      (∀ i j, i ≠ j → inst1.A i j = inst2.A i j) →
      (∀ i, inst1.b i = inst2.b i) →
      (∀ u, u ∈ cone w → inst1.A (encodePair u) (encodePair u) = inst2.A (encodePair u) (encodePair u)) →
      evalR r inst1 (encodePair w) = evalR r inst2 (encodePair w)) :
    ∃ (q0 q1 q2 : QBox m),
      finNatSum (fun r : Fin M =>
        finNatSum (fun k : Fin 4 =>
          let t := ghzValidTriple k
          bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
            (evalR r (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2))))) ≤ 3 * M := by
  -- Use a dummy `BoundedLightCone2D` with the shared `cone` to locate ONE clean triple `(q0, q1, q2)`!
  let C0 : BoundedLightCone2D (starL m) K :=
    ⟨fun _ _ => false, cone, hcone_le, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨q0, q1, q2, hclean⟩ := exists_clean_triple_of_large_grid C0 (star3_threshold_lt m K hm)
  refine ⟨q0, q1, q2, ?_⟩
  have hperR : ∀ r : Fin M,
      finNatSum (fun k : Fin 4 =>
        let t := ghzValidTriple k
        bNat (solvesHLFBool (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)
          (evalR r (star3HLF m q0 q1 q2 t.1 t.2.1 t.2.2)))) ≤ 3 := by
    intro r
    let Cr : BoundedLightCone2D (starL m) K := ⟨evalR r, cone, hcone_le, hdep r⟩
    exact clean_triple_wins_at_most_three Cr q0 q1 q2 hclean
  calc finNatSum (fun r : Fin M => _)
      ≤ finNatSum (fun _ : Fin M => 3) := finNatSum_le hperR
    _ = M * 3 := finNatSum_const 3
    _ = 3 * M := Nat.mul_comm M 3

/-- Total wins of a `BoundedLightCone2D` circuit across all `4 * m^6` uniform star `2D-HLF` instances. -/
def star3TotalWins {m K : Nat} (C : BoundedLightCone2D (starL m) K) : Nat :=
  finNatSum (fun i0 : Fin (m * m) =>
    finNatSum (fun i1 : Fin (m * m) =>
      finNatSum (fun i2 : Fin (m * m) =>
        star3WinCount C (splitIdx i0) (splitIdx i1) (splitIdx i2))))

/-- **Flagship Theorem 3 — Average-Case `NC^0` Ceiling on Uniform Star `2D-HLF`
    (`nc0_average_case_2d_hlf_bound`)**:
    Over the explicit uniform distribution of `4 * m^6` 2D-grid-supported `2D-HLF` instances,
    EVERY bounded-light-cone circuit `C : BoundedLightCone2D (starL m) K` wins AT MOST
    `3 * m^6 + 24 * K * m^5 + 3 * K * m^4` out of `4 * m^6` instances (success rate
    `≤ 3/4 + 6 K / m + 3 K / (4 m^2)`)! -/
theorem nc0_average_case_2d_hlf_bound {m K : Nat} (C : BoundedLightCone2D (starL m) K) :
    star3TotalWins C ≤ 3 * m ^ 6 + 24 * K * m ^ 5 + 3 * K * m ^ 4 := by
  have hpt : ∀ i0 i1 i2 : Fin (m * m),
      star3WinCount C (splitIdx i0) (splitIdx i1) (splitIdx i2) ≤
      3 + bNat (isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2)) := by
    intro i0 i1 i2
    cases hb : isBadTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2) with
    | false =>
        have hclean : isCleanTriple C (splitIdx i0) (splitIdx i1) (splitIdx i2) = true := by
          unfold isCleanTriple; rw [hb]; rfl
        have hle := clean_triple_wins_at_most_three C _ _ _ hclean
        simp only [bNat, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hle
    | true =>
        have h4 : star3WinCount C (splitIdx i0) (splitIdx i1) (splitIdx i2) ≤ 4 := by
          unfold star3WinCount
          calc finNatSum _ ≤ finNatSum (fun _ : Fin 4 => 1) := finNatSum_le (fun _ => bNat_le_one _)
            _ = 4 := by rw [finNatSum_const]
        simp only [bNat, ↓reduceIte]; omega
  have hsum := finNatSum_le (fun i0 => finNatSum_le (fun i1 => finNatSum_le (fun i2 => hpt i0 i1 i2)))
  simp only [finNatSum_add, finNatSum_const] at hsum
  have h3m6 : m * m * (m * m * (m * m * 3)) = 3 * m ^ 6 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hbad := badTripleCount_le C
  unfold star3TotalWins badTripleCount at *
  omega

/-- **Flagship Theorem 4 — Arbitrary-Mixture `RNC^0` Average-Case Supremacy
    (`rnc0_mixture_average_case_2d_hlf_bound`)**:
    Over ANY `LinearOrderedCommRing R`, for ANY finite probability distribution (nonnegative
    weights `w : Fin S → R`) over **completely arbitrary** depth-`d` `NC^0` circuit architectures
    `F : Fin S → NC0Grid2DCircuit (4 * m + 1) d` (even with DIFFERENT light cones per random
    seed!), the weighted average win count over the `4 * m^6` uniform 2D-grid-supported star
    instances satisfies:
    1. `∑_s w_s · wins(F_s) ≤ (3 m^6 + 24 · 2^d m^5 + 3 · 2^d m^4) · ∑_s w_s`, AND
    2. Whenever `m ≥ 50 * 2^d + 1`, `8 * ∑_s w_s · wins(F_s) ≤ 7 * (4 m^6) * ∑_s w_s`
       (success probability strictly **`≤ 7/8 < 1`**, approaching `3/4` as `m → ∞`!),
    while the SINGLE depth-6 2D nearest-neighbor `QNC^0` circuit achieves **exact `100%`**
    on EVERY instance in the distribution! -/
theorem rnc0_mixture_average_case_2d_hlf_bound {R : Type} [LinearOrderedCommRing R]
    {d m S : Nat} (w : Fin S → R) (hw : ∀ s : Fin S, le 0 (w s))
    (F : Fin S → NC0Grid2DCircuit (starL m) d) :
    le (finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
      (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w) ∧
    (50 * 2 ^ d + 1 ≤ m →
      le (natCast 8 * finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
        (natCast (7 * (4 * m ^ 6)) * finSum w)) := by
  have hmain :
      le (finSum (fun s : Fin S => w s * natCast (star3TotalWins (F s).toBoundedLightCone)))
        (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w) := by
    rw [← finSum_mul_left]
    refine finSum_le_finSum (fun s => ?_)
    rw [mul_comm (natCast _) (w s)]
    exact mul_le_mul_of_nonneg_left_ord (hw s)
      (natCast_le_natCast (nc0_average_case_2d_hlf_bound (F s).toBoundedLightCone))
  refine ⟨hmain, fun hm => ?_⟩
  have hnat : 8 * (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) ≤ 7 * (4 * m ^ 6) := by
    have h2 : 24 * (2 * 2 ^ d) * m ^ 5 + 3 * (2 * 2 ^ d) * m ^ 4 < m ^ 6 :=
      star3_threshold_lt m (2 * 2 ^ d) (by omega)
    have heq : 24 * (2 * 2 ^ d) * m ^ 5 + 3 * (2 * 2 ^ d) * m ^ 4 =
        2 * (24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) := by
      have ha : 24 * (2 * 2 ^ d) * m ^ 5 = 2 * (24 * 2 ^ d * m ^ 5) := by ac_rfl
      have hb : 3 * (2 * 2 ^ d) * m ^ 4 = 2 * (3 * 2 ^ d * m ^ 4) := by ac_rfl
      rw [ha, hb, ← Nat.mul_add]
    omega
  have h1 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 8) hmain
  have h2 : le (natCast 8 * (natCast (3 * m ^ 6 + 24 * 2 ^ d * m ^ 5 + 3 * 2 ^ d * m ^ 4) * finSum w))
      (natCast (7 * (4 * m ^ 6)) * finSum w) := by
    rw [← mul_assoc, ← natCast_mul]
    exact mul_le_mul_of_nonneg_right_ord (natCast_le_natCast hnat) (finSum_nonneg hw)
  exact le_trans h1 h2

end NC0LowerBound

end PvPCore
