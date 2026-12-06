/-
  PvPCore/SensitivityBounds.lean
  Hypercube calculus behind the bounded-error clean-space sensitivity trade-offs
  (Shao's DQC_s sensitivity bound, arXiv:2611.26231, applied to `s` clean + `c` catalytic qubits).

  1. Boolean cube sums, coordinate flips and the unnormalized Walsh-Fourier transform over
     `BoolCubeFn N := (Fin N → Bool) → Int`, with the exact derivative identities:
     the plain edge difference kills every Walsh coefficient whose mask misses `i` and doubles
     (with sign `-2`) the others; the sign-twisted difference moves level 2 to level 1,
     `walshCoeff (twistDeriv f i) {j} = -2 * walshCoeff f {i, j}`.
  2. The exact ordered-pair double count and Shao's Proposition 5.3 level-2 step: a level-1
     bound on each twisted derivative bounds the level-2 Walsh weight.
  3. The `OR_N` combinatorial step: a per-edge bound `|p(x ⊕ e_i) - p(x)| ≤ 4 T 2^s / N`
     (the edge form of the tracial Hölder estimate `|∂_i p| ≤ 2 T 2^s / N`) forces `N ≤ 12 T 2^s`.
  4. The coordinate projectors `P_i = |i⟩⟨i|_m ⊗ I` on `2^(s+c)` dimensions have trace
     `2^(s+c-m)`, so the `2^c` catalyst dimension cancels against `ρ₀ = |0^s⟩⟨0^s| ⊗ I / 2^c`.
-/

import PvPCore.Dyadic

namespace PvPCore

open CommRingOps

/-! ### Boolean cube sums -/

/-- Integer-valued function on the Boolean cube `{0,1}^N`. -/
abbrev BoolCubeFn (N : Nat) := (Fin N → Bool) → Int

/-- Extend a point of `{0,1}^N` by a last coordinate `b`. -/
def bsnoc {N : Nat} (x : Fin N → Bool) (b : Bool) : Fin (N + 1) → Bool :=
  fun k => if h : k.val < N then x ⟨k.val, h⟩ else b

/-- Sum over all `2^N` points of the cube, splitting on the last coordinate. -/
def cubeSum {R : Type} [Zero R] [Add R] : {N : Nat} → ((Fin N → Bool) → R) → R
  | 0, f => f (fun k => k.elim0)
  | _ + 1, f => cubeSum (fun x => f (bsnoc x false)) + cubeSum (fun x => f (bsnoc x true))

/-- `x ⊕ e_i`: flip coordinate `i`. -/
def flipBit {N : Nat} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  fun k => if k = i then !x k else x k

/-- The indicator mask of `{i}` (equivalently the cube point `e_i`). -/
def singleMask {N : Nat} (i : Fin N) : Fin N → Bool := fun k => decide (k = i)

/-- The indicator mask of `{i, j}`. -/
def pairMask {N : Nat} (i j : Fin N) : Fin N → Bool := fun k => decide (k = i) || decide (k = j)

theorem bsnoc_castSucc {N : Nat} (x : Fin N → Bool) (b : Bool) (j : Fin N) :
    bsnoc x b j.castSucc = x j := by
  simp [bsnoc, Fin.val_castSucc, j.isLt]

theorem bsnoc_last {N : Nat} (x : Fin N → Bool) (b : Bool) : bsnoc x b (Fin.last N) = b := by
  simp [bsnoc]

theorem bsnoc_eta {N : Nat} (x : Fin (N + 1) → Bool) :
    bsnoc (fun j : Fin N => x j.castSucc) (x (Fin.last N)) = x := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact bsnoc_last _ _
  · exact bsnoc_castSucc _ _ j

theorem flipBit_flipBit {N : Nat} (x : Fin N → Bool) (i : Fin N) :
    flipBit (flipBit x i) i = x := by
  funext k
  by_cases h : k = i <;> simp [flipBit, h]

theorem flipBit_bsnoc_last {N : Nat} (y : Fin N → Bool) (b : Bool) :
    flipBit (bsnoc y b) (Fin.last N) = bsnoc y (!b) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [flipBit, bsnoc_last]
  · simp [flipBit, bsnoc_castSucc, Fin.castSucc_ne_last j]

theorem flipBit_bsnoc_castSucc {N : Nat} (y : Fin N → Bool) (b : Bool) (j : Fin N) :
    flipBit (bsnoc y b) j.castSucc = bsnoc (flipBit y j) b := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [flipBit, bsnoc_last, (Fin.castSucc_ne_last j).symm]
  · by_cases h : l = j
    · subst h; simp [flipBit, bsnoc_castSucc]
    · simp [flipBit, bsnoc_castSucc, h, Fin.castSucc_inj]

section CubeSum

variable {R : Type} [CommRingOps R]

theorem cubeSum_add {N : Nat} (f g : (Fin N → Bool) → R) :
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, add_add_add_comm]

theorem cubeSum_neg {N : Nat} (f : (Fin N → Bool) → R) :
    cubeSum (fun x => -f x) = -cubeSum f := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, neg_add_distrib]

theorem cubeSum_sub {N : Nat} (f g : (Fin N → Bool) → R) :
    cubeSum (fun x => f x - g x) = cubeSum f - cubeSum g := by
  have h : (fun x => f x - g x) = (fun x => f x + -g x) := funext fun x => sub_eq_add_neg _ _
  rw [h, cubeSum_add, cubeSum_neg, sub_eq_add_neg]

theorem cubeSum_mul_left {N : Nat} (c : R) (f : (Fin N → Bool) → R) :
    cubeSum (fun x => c * f x) = c * cubeSum f := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [cubeSum]
      rw [ih, ih, left_distrib]

/-- The cube sum is invariant under the involution `x ↦ x ⊕ e_i`. -/
theorem cubeSum_flip {N : Nat} (g : (Fin N → Bool) → R) (i : Fin N) :
    cubeSum (fun x => g (flipBit x i)) = cubeSum g := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
      simp only [cubeSum]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [flipBit_bsnoc_last, Bool.not_false, Bool.not_true]
        exact add_comm _ _
      · simp only [flipBit_bsnoc_castSucc]
        rw [ih (fun y => g (bsnoc y false)) j, ih (fun y => g (bsnoc y true)) j]

end CubeSum

/-! ### Walsh characters -/

/-- `|S ∧ x|`: the number of coordinates set in both `S` and `x`. -/
def andCount {N : Nat} (S x : Fin N → Bool) : Nat :=
  finSum (fun k => if S k && x k then 1 else 0)

/-- Walsh character `χ_S(x) = (-1)^{|S ∧ x|}`. -/
def walshChar {N : Nat} (S x : Fin N → Bool) : Int := (-1) ^ andCount S x

/-- `(-1)^b` for a bit `b`. -/
def bsign (b : Bool) : Int := if b then -1 else 1

/-- Unnormalized Walsh-Fourier coefficient `Σ_x χ_S(x) f(x)` (equal to `2^N f̂(S)`). -/
def walshCoeff {N : Nat} (f : BoolCubeFn N) (S : Fin N → Bool) : Int :=
  cubeSum (fun x => walshChar S x * f x)

/-- Edge difference `f(x ⊕ e_i) - f(x)`. -/
def discDeriv {N : Nat} (f : BoolCubeFn N) (i : Fin N) : BoolCubeFn N :=
  fun x => f (flipBit x i) - f x

/-- Sign-twisted edge difference `(-1)^{x_i} (f(x ⊕ e_i) - f(x))`, which equals `-2 ∂_i f(x)` for
    the Boolean derivative `∂_i f(x) = (f(x^{i←0}) - f(x^{i←1})) / 2`. -/
def twistDeriv {N : Nat} (f : BoolCubeFn N) (i : Fin N) : BoolCubeFn N :=
  fun x => bsign (x i) * discDeriv f i x

/-- Pull out the `i`-th term of a natural-number `finSum`. -/
theorem finSum_nat_extract {n : Nat} (g : Fin n → Nat) (i : Fin n) :
    finSum g = g i + finSum (fun k => if k = i then 0 else g k) := by
  rw [← finSum_nat_single i (g i), ← finSum_nat_add]
  apply finSum_nat_congr
  intro k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem andCount_flip {N : Nat} (S x : Fin N → Bool) (i : Fin N) :
    andCount S (flipBit x i) + (if S i && x i then 1 else 0) =
      andCount S x + (if S i && !x i then 1 else 0) := by
  unfold andCount
  rw [finSum_nat_extract _ i, finSum_nat_extract (fun k => if S k && x k then 1 else 0) i]
  have hrest : finSum (fun k => if k = i then 0 else if (S k && flipBit x i k) then 1 else 0) =
      finSum (fun k => if k = i then 0 else if (S k && x k) then 1 else 0) :=
    finSum_nat_congr (fun k => by by_cases h : k = i <;> simp [h, flipBit])
  rw [hrest]
  simp only [flipBit, ↓reduceIte]
  omega

theorem neg_one_pow_add_two_mul (a d : Nat) : (-1 : Int) ^ (a + 2 * d) = (-1) ^ a := by
  rw [Int.pow_add, Int.pow_mul, show (-1 : Int) ^ 2 = 1 from rfl, Int.one_pow, Int.mul_one]

theorem walshChar_flip {N : Nat} (S x : Fin N → Bool) (i : Fin N) :
    walshChar S (flipBit x i) = bsign (S i) * walshChar S x := by
  have h := andCount_flip S x i
  unfold walshChar bsign
  cases hS : S i <;> cases hx : x i <;> simp only [hS, hx] at h ⊢ <;> simp at h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h, Int.pow_succ]; simp [Int.mul_comm]
  · rw [← h, Int.pow_succ]; simp [Int.mul_comm]

/-- `|S ∧ x| + |T ∧ x| = |(S ⊕ T) ∧ x| + 2 |S ∧ T ∧ x|`. -/
theorem andCount_add {N : Nat} (S T x : Fin N → Bool) :
    andCount S x + andCount T x =
      andCount (fun k => xor (S k) (T k)) x + 2 * andCount (fun k => S k && T k) x := by
  unfold andCount
  rw [← finSum_nat_add, ← finSum_nat_mul_left, ← finSum_nat_add]
  apply finSum_nat_congr
  intro k
  have key : ∀ a b c : Bool, ((if a && c then 1 else 0) + (if b && c then 1 else 0) : Nat) =
      (if xor a b && c then 1 else 0) + 2 * (if a && b && c then 1 else 0) := by decide
  exact key (S k) (T k) (x k)

/-- Characters multiply by symmetric difference of masks. -/
theorem walshChar_mul {N : Nat} (S T x : Fin N → Bool) :
    walshChar S x * walshChar T x = walshChar (fun k => xor (S k) (T k)) x := by
  unfold walshChar
  rw [← Int.pow_add, andCount_add, neg_one_pow_add_two_mul]

theorem walshChar_singleMask {N : Nat} (i : Fin N) (x : Fin N → Bool) :
    walshChar (singleMask i) x = bsign (x i) := by
  have hc : andCount (singleMask i) x = if x i then 1 else 0 := by
    unfold andCount
    rw [← finSum_nat_single i (if x i then 1 else 0)]
    apply finSum_nat_congr
    intro k
    by_cases h : k = i
    · subst h; simp [singleMask]
    · simp [singleMask, h]
  unfold walshChar bsign
  rw [hc]
  cases x i <;> rfl

theorem xor_singleMask {N : Nat} {i j : Fin N} (hij : i ≠ j) :
    (fun k => xor (singleMask j k) (singleMask i k)) = pairMask i j := by
  funext k
  by_cases hi : k = i
  · subst hi; simp [singleMask, pairMask, hij]
  · by_cases hj : k = j
    · subst hj; simp [singleMask, pairMask, hi]
    · simp [singleMask, pairMask, hi, hj]

theorem pairMask_comm {N : Nat} (i j : Fin N) : pairMask i j = pairMask j i := by
  funext k
  simp [pairMask, Bool.or_comm]

/-! ### Exact derivative identities -/

/-- The plain edge difference multiplies `walshCoeff f S` by `(-1)^{S_i} - 1`. -/
theorem walshCoeff_discDeriv {N : Nat} (f : BoolCubeFn N) (i : Fin N) (S : Fin N → Bool) :
    walshCoeff (discDeriv f i) S = (bsign (S i) - 1) * walshCoeff f S := by
  unfold walshCoeff discDeriv
  have hshift : cubeSum (fun x => walshChar S x * f (flipBit x i)) =
      bsign (S i) * cubeSum (fun x => walshChar S x * f x) := by
    have h := cubeSum_flip (fun y => walshChar S (flipBit y i) * f y) i
    simp only [flipBit_flipBit] at h
    rw [h, ← cubeSum_mul_left]
    congr 1
    funext y
    rw [walshChar_flip, CommRingOps.mul_assoc]
  have hsplit : (fun x => walshChar S x * (f (flipBit x i) - f x)) =
      (fun x => walshChar S x * f (flipBit x i) - walshChar S x * f x) :=
    funext fun x => CommRingOps.mul_sub _ _ _
  rw [hsplit, cubeSum_sub, hshift, CommRingOps.sub_mul, CommRingOps.one_mul]

/-- On a mask containing `i`, the edge difference contributes `-2 * walshCoeff f S`. -/
theorem walshCoeff_discDeriv_of_mem {N : Nat} (f : BoolCubeFn N) {i : Fin N}
    {S : Fin N → Bool} (hS : S i = true) :
    walshCoeff (discDeriv f i) S = -2 * walshCoeff f S := by
  rw [walshCoeff_discDeriv, hS]; rfl

/-- On a mask missing `i`, the edge difference has zero Walsh coefficient; in particular
    `walshCoeff (discDeriv f i) (singleMask j) = 0` for `j ≠ i`. -/
theorem walshCoeff_discDeriv_of_not_mem {N : Nat} (f : BoolCubeFn N) {i : Fin N}
    {S : Fin N → Bool} (hS : S i = false) :
    walshCoeff (discDeriv f i) S = 0 := by
  rw [walshCoeff_discDeriv, hS]; exact CommRingOps.zero_mul _

/-- Level-2 to level-1: the twisted derivative in direction `i` carries the pair coefficient
    `{i, j}` onto the singleton `{j}`, with factor `-2`. -/
theorem walsh_level2_derivative_identity {N : Nat} (f : BoolCubeFn N) {i j : Fin N}
    (hij : i ≠ j) :
    walshCoeff (twistDeriv f i) (singleMask j) = -2 * walshCoeff f (pairMask i j) := by
  have h : walshCoeff (twistDeriv f i) (singleMask j) = walshCoeff (discDeriv f i) (pairMask i j) := by
    unfold walshCoeff twistDeriv
    congr 1
    funext x
    rw [← walshChar_singleMask i x, ← CommRingOps.mul_assoc, walshChar_mul, xor_singleMask hij]
  rw [h, walshCoeff_discDeriv_of_mem]
  simp [pairMask]

/-! ### Double counting and the level-2 bound -/

/-- Off-diagonal double sum of a symmetric array is twice its strict upper triangle. -/
theorem finSum_nat_offDiag_symm {n : Nat} (a : Fin n → Fin n → Nat)
    (hsym : ∀ i j, a i j = a j i) :
    finSum (fun i => finSum (fun j => if j = i then 0 else a i j)) =
      2 * finSum (fun i => finSum (fun j => if i < j then a i j else 0)) := by
  have hpt : ∀ i j : Fin n, (if j = i then 0 else a i j) =
      (if i < j then a i j else 0) + (if j < i then a j i else 0) := by
    intro i j
    rw [hsym i j]
    by_cases h1 : j = i
    · subst h1; simp [Fin.lt_irrefl]
    · by_cases h2 : i < j
      · have : ¬ j < i := fun h => Fin.lt_asymm h h2
        simp [h1, h2, this, hsym]
      · have : j < i := by
          have := Fin.val_ne_of_ne h1
          simp only [Fin.lt_def] at h2 ⊢; omega
        simp [h1, h2, this, hsym]
  rw [finSum_nat_congr (fun i => finSum_nat_congr (hpt i))]
  rw [finSum_nat_congr (fun i => finSum_nat_add _ _), finSum_nat_add]
  rw [finSum_nat_comm (fun i j => if j < i then a j i else 0)]
  omega

/-- Exact double count: each unordered pair `{i, j}` appears twice among ordered pairs, and
    each appearance carries the factor `|-2| = 2` from `walsh_level2_derivative_identity`. -/
theorem walsh_level2_derivative_double_count {N : Nat} (f : BoolCubeFn N) :
    finSum (fun i : Fin N => finSum (fun j : Fin N =>
        if j = i then 0 else (walshCoeff (twistDeriv f i) (singleMask j)).natAbs)) =
      4 * finSum (fun i : Fin N => finSum (fun j : Fin N =>
        if i < j then (walshCoeff f (pairMask i j)).natAbs else 0)) := by
  have hpt : ∀ i j : Fin N,
      (if j = i then 0 else (walshCoeff (twistDeriv f i) (singleMask j)).natAbs) =
        (if j = i then 0 else 2 * (walshCoeff f (pairMask i j)).natAbs) := by
    intro i j
    by_cases h : j = i
    · simp [h]
    · simp only [h, ↓reduceIte]
      rw [walsh_level2_derivative_identity f (Ne.symm h), Int.natAbs_mul]
      rfl
  rw [finSum_nat_congr (fun i => finSum_nat_congr (hpt i))]
  rw [finSum_nat_offDiag_symm (fun i j => 2 * (walshCoeff f (pairMask i j)).natAbs)
    (fun i j => by rw [pairMask_comm])]
  have hin : ∀ i : Fin N, finSum (fun j : Fin N =>
      if i < j then 2 * (walshCoeff f (pairMask i j)).natAbs else 0) =
        2 * finSum (fun j : Fin N => if i < j then (walshCoeff f (pairMask i j)).natAbs else 0) := by
    intro i
    rw [← finSum_nat_mul_left]
    apply finSum_nat_congr
    intro j
    by_cases h : i < j <;> simp [h]
  rw [finSum_nat_congr hin, finSum_nat_mul_left]
  omega

/-- Level-2 step of Shao's Proposition 5.3. The hypothesis `hB` is a level-1 bound on each
    twisted derivative, `Σ_{j ≠ i} |walshCoeff (twistDeriv f i) {j}| ≤ B i`; in the quantum
    application it is supplied by Bernstein's inequality (degree of `∂_i p`) composed with the
    tracial Hölder sup-norm bound on `∂_i p`. The conclusion is the level-2 Walsh weight bound
    `4 · Σ_{i<j} |walshCoeff f {i, j}| ≤ Σ_i B i`, proved from the exact identities above. -/
theorem shao_prop53_level2_bound {N : Nat} (f : BoolCubeFn N) (B : Fin N → Nat)
    (hB : ∀ i : Fin N, finSum (fun j : Fin N =>
        if j = i then 0 else (walshCoeff (twistDeriv f i) (singleMask j)).natAbs) ≤ B i) :
    4 * finSum (fun i : Fin N => finSum (fun j : Fin N =>
        if i < j then (walshCoeff f (pairMask i j)).natAbs else 0)) ≤ finSum B := by
  rw [← walsh_level2_derivative_double_count]
  exact finSum_nat_le hB

/-! ### The `OR_N` trade-off -/

theorem flipBit_zero {N : Nat} (i : Fin N) : flipBit (fun _ => false) i = singleMask i := by
  funext k
  by_cases h : k = i <;> simp [flipBit, singleMask, h]

/-- Bounded-error `OR_N` space-time trade-off, `N ≤ 12 · T · 2^s`.
    `f = D · p` is the scaled acceptance polynomial on the cube: `p(0) ≤ 1/3` (`h0`) and
    `p(e_i) ≥ 2/3` (`h1`). The edge bound `hedge`, `|p(x ⊕ e_i) - p(x)| ≤ 4 T 2^s / N`, is what the
    `s`-clean-qubit tracial Hölder estimate `|∂_i p| ≤ 2 T 2^s / N` supplies (an edge has length 2
    in `±1` coordinates). This theorem is the combinatorial step from that estimate to `OR_N`. -/
theorem boolean_or_sensitivity_tradeoff {N T s : Nat} {D : Int} (f : BoolCubeFn N)
    (hN : 0 < N) (hD : 0 < D)
    (h0 : 3 * f (fun _ => false) ≤ D)
    (h1 : ∀ i : Fin N, 2 * D ≤ 3 * f (singleMask i))
    (hedge : ∀ (x : Fin N → Bool) (i : Fin N),
      (N : Int) * ((f (flipBit x i) - f x).natAbs : Int) ≤ 4 * T * 2 ^ s * D) :
    N ≤ 12 * T * 2 ^ s := by
  let i0 : Fin N := ⟨0, hN⟩
  have he := hedge (fun _ => false) i0
  rw [flipBit_zero] at he
  have hgap : D ≤ 3 * ((f (singleMask i0) - f (fun _ => false)).natAbs : Int) := by
    have := Int.le_natAbs (a := f (singleMask i0) - f (fun _ => false))
    have := h1 i0
    omega
  have hNn : (0 : Int) ≤ N := Int.natCast_nonneg N
  have hmul : (N : Int) * D ≤ ((12 * T * 2 ^ s : Nat) : Int) * D := by
    calc (N : Int) * D
        ≤ (N : Int) * (3 * ((f (singleMask i0) - f (fun _ => false)).natAbs : Int)) :=
          Int.mul_le_mul_of_nonneg_left hgap hNn
      _ = 3 * ((N : Int) * ((f (singleMask i0) - f (fun _ => false)).natAbs : Int)) := by
          poly_ring_r
      _ ≤ 3 * (4 * T * 2 ^ s * D) := Int.mul_le_mul_of_nonneg_left he (by decide)
      _ = ((12 * T * 2 ^ s : Nat) : Int) * D := by push_cast; poly_ring_r
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right hmul hD)

/-! ### Catalytic oracle projectors -/

/-- Diagonal coordinate projector `P_i = |i⟩⟨i|_m ⊗ I_{2^(n-m)}` on `2^n` dimensions: basis
    state `k` is kept exactly when its top `m` bits equal `i`. -/
def coordProj (n m : Nat) (i : Fin (2 ^ m)) : Mat (2 ^ n) (2 ^ n) Int :=
  fun k l => if k = l ∧ k.val / 2 ^ (n - m) = i.val then 1 else 0

/-- Number of `k < n` in the window `[lo, hi)`. -/
theorem finSum_window (n lo hi : Nat) (hlh : lo ≤ hi) :
    finSum (fun k : Fin n => if lo ≤ k.val ∧ k.val < hi then (1 : Int) else 0) =
      (min hi n : Nat) - (min lo n : Nat) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases h1 : lo ≤ n
      · by_cases h2 : n < hi
        · simp only [h1, h2, and_self, ↓reduceIte]; omega
        · simp only [h2, and_false, ↓reduceIte]; omega
      · simp only [h1, false_and, ↓reduceIte]; omega

theorem coordProj_trace {n m : Nat} (hm : m ≤ n) (i : Fin (2 ^ m)) :
    matTrace (coordProj n m i) = 2 ^ (n - m) := by
  have hb : 0 < 2 ^ (n - m) := Nat.two_pow_pos _
  have hdim : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hm]
  unfold matTrace coordProj
  have hcongr : ∀ k : Fin (2 ^ n),
      (if k = k ∧ k.val / 2 ^ (n - m) = i.val then (1 : Int) else 0) =
        (if i.val * 2 ^ (n - m) ≤ k.val ∧ k.val < i.val * 2 ^ (n - m) + 2 ^ (n - m)
          then 1 else 0) := by
    intro k
    have hiff : k.val / 2 ^ (n - m) = i.val ↔
        i.val * 2 ^ (n - m) ≤ k.val ∧ k.val < i.val * 2 ^ (n - m) + 2 ^ (n - m) := by
      constructor
      · intro h
        refine ⟨(Nat.le_div_iff_mul_le hb).mp (Nat.le_of_eq h.symm), ?_⟩
        have := (Nat.div_lt_iff_lt_mul hb).mp (show k.val / 2 ^ (n - m) < i.val + 1 by omega)
        rwa [Nat.succ_mul] at this
      · intro ⟨h1, h2⟩
        have hlo := (Nat.le_div_iff_mul_le hb).mpr h1
        have hhi := (Nat.div_lt_iff_lt_mul hb).mpr
          (show k.val < (i.val + 1) * 2 ^ (n - m) by rw [Nat.succ_mul]; exact h2)
        omega
    simp only [true_and, hiff]
  rw [finSum_congr hcongr, finSum_window _ _ _ (Nat.le_add_right _ _)]
  have hi : i.val * 2 ^ (n - m) + 2 ^ (n - m) ≤ 2 ^ n := by
    rw [hdim, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  rw [Nat.min_eq_left hi, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) hi),
    Int.natCast_add, Int.add_comm, Int.add_sub_cancel, Int.natCast_pow]
  rfl

/-- Each `P_i` is idempotent. -/
theorem coordProj_idem {n m : Nat} (i : Fin (2 ^ m)) :
    matMul (coordProj n m i) (coordProj n m i) = coordProj n m i := by
  funext k l
  unfold matMul
  rw [finSum_eq_single k (fun j hj => by simp [coordProj, Ne.symm hj])]
  by_cases h : k = l ∧ k.val / 2 ^ (n - m) = i.val
  · obtain ⟨rfl, h2⟩ := h; simp [coordProj, h2]
  · simp only [coordProj, true_and]
    by_cases h2 : k.val / 2 ^ (n - m) = i.val
    · have : k ≠ l := fun e => h ⟨e, h2⟩
      simp [h2, this]
    · simp [h2]

/-- The `P_i` resolve the identity: `Σ_i P_i = I`. -/
theorem coordProj_sum {n m : Nat} (hm : m ≤ n) (k l : Fin (2 ^ n)) :
    finSum (fun i : Fin (2 ^ m) => coordProj n m i k l) = matId (2 ^ n) k l := by
  have hb : 0 < 2 ^ (n - m) := Nat.two_pow_pos _
  have hdim : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hm]
  have hlt : k.val / 2 ^ (n - m) < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul hb, ← hdim]; exact k.isLt
  by_cases h : k = l
  · subst h
    rw [finSum_eq_single ⟨k.val / 2 ^ (n - m), hlt⟩ (fun j hj => by
      simp only [coordProj, true_and]
      have : k.val / 2 ^ (n - m) ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [this])]
    simp [coordProj, matId]
  · simp [coordProj, matId, h, finSum_zero]
/-- The catalyst dimension cancels: `2^m · Tr(P_i) = 2^s · 2^c` for every address `i` of
    `m ≤ s + c` bits, so `Tr(P_i ρ₀)`-type terms with `‖ρ₀‖_op = 2^{-c}` carry no `2^c` factor. -/
theorem catalytic_oracle_trace_cancel {s c m : Nat} (hm : m ≤ s + c) (i : Fin (2 ^ m)) :
    2 ^ m * matTrace (coordProj (s + c) m i) = 2 ^ s * 2 ^ c := by
  rw [coordProj_trace hm, ← Int.pow_add, ← Int.pow_add, Nat.add_sub_cancel' hm]

end PvPCore
