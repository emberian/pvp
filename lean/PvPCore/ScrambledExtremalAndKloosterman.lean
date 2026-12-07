/-
  PvPCore/ScrambledExtremalAndKloosterman.lean
  Coordinate-Free Secret-GL(2m, F_2) White-Box Extremal Forrelation Recovery,
  Automatic Parseval Coset-Balance, GL(n, F_2) Covariance of Derivative Subspaces
  and Extended Derivation Algebras, and Certified F_{2^c} Inversion / Kloosterman
  Non-Clifford Stabilizer-Retention Separation.

  All theorems are constructive, Classical.choice-free, and avoid Lean.ofReduceBool.

  Main results:
  1. General Affine-Scrambled + Affine-Modulated Bent Dual Transformation
     (`sek_affine_scrambled_bent_dual`):
     For F(z) = f(A z + b) + <c, z> + d with invertible A over F_2, the Walsh dual
     transforms contragrediently as
     F_dual(w) = f_dual(A^{-T}(w + c)) + <b, A^{-T}(w + c)> + d.
  2. Automatic Parseval Coset-Balance and Coordinate-Free Single-Query Extremal Break
     (`sek_bent_affine_on_m_plane_forces_other_cosets_balanced`,
      `sek_secret_flat_m_plane_single_query_break`):
     If a bent function F on 2m bits is affine on any secret affine m-plane
     z_0 + E(u, 0) (for any invertible E in GL(2m, F_2)), Parseval summation over the
     dual coset y* + W^perp automatically forces every non-zero coset v ≠ 0 to be
     balanced with respect to l, recovering the global sign bit sigma in one query
     G(y*) without any external coset-balance hypothesis.
  3. Coordinate-Free GL(n, F_2) Covariance (`sek_gl_derivative_degree_invariance`,
     `sek_gl_second_derivative_kernel_covariance`, `sek_gl_extDerivAlgebra_covariance`,
     `sek_scalar_symmetry_shift_equation`):
     Exact covariance of iterated derivatives (k >= 2 annihilates affine masks),
     linear-derivative subspaces V_{k+1}, cubic bilinear slice kernels, and top-degree
     extended derivation algebras under affine scrambling and modulation.
  4. F_{2^c} Inversion Involution and Certified c = 4 Kloosterman Non-Clifford Separation
     (`sek_field_inv_involutive`, `sek_gf2c_pow_inv_bijection`,
      `sek_kloosterman16_pure_weil_bound`, `sek_kloosterman_c4_beats_stabilizer_retention`,
      `sek_kloosterman_c4_basis_family_three_quarters`):
     General field-inversion involution, concrete F_8 and F_{16} bijections, exact
     orthogonality and Weil entry bound |16 W_alpha(u, v)| <= 8 off the spike, and
     certified integer Sylvester bounds proving that bent-modulated Kloosterman achieves
     operator norm squared <= 105/128 < 1 across all 140 affine 2-planes in F_2^4
     (and the 4-element basis family {W_1, W_2, W_4, W_8} achieves <= 3/4), strictly
     separating non-Clifford Kloosterman scrambling from Clifford/Hadamard retention 1.
-/

import PvPCore.Width3ExtremalForrelation

namespace PvPCore

open CommRingOps

/-! ### Section 1: F_2 Matrix Transposes, Cube-Sum Bijections, and Non-Negative Sum Helpers -/

/-- Matrix transpose over `F_2`. -/
def sek_matTranspose {r c : Nat} (A : Fin r → Fin c → Bool) : Fin c → Fin r → Bool :=
  fun j i => A i j

/-- Adjoint identity `<A x, y> = <x, A^T y>` over `F_2`. -/
theorem sek_bitVecDot_matVecF2 {r c : Nat} (A : Fin r → Fin c → Bool)
    (x : Fin c → Bool) (y : Fin r → Bool) :
    bitVecDot (matVecF2 A x) y = bitVecDot x (matVecF2 (sek_matTranspose A) y) := by
  unfold bitVecDot matVecF2 sek_matTranspose
  have hl : (fun i : Fin r => finXor (fun j : Fin c => A i j && x j) && y i) =
      (fun i : Fin r => finXor (fun j : Fin c => A i j && x j && y i)) := by
    funext i; exact and_finXor_left _ _
  have hr : (fun j : Fin c => x j && finXor (fun i : Fin r => A i j && y i)) =
      (fun j : Fin c => finXor (fun i : Fin r => A i j && x j && y i)) := by
    funext j
    rw [and_finXor_right]
    apply finXor_congr; intro i
    cases A i j <;> cases x j <;> cases y i <;> rfl
  rw [hl, hr, finXor_comm]

/-- Left and right inverses of an `n x n` matrix over `F_2` transpose to mutually inverse
    matrices `(A^T, A_inv^T)`. -/
theorem sek_matVecF2_comp_transpose {n : Nat}
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z) :
    (∀ w, matVecF2 (sek_matTranspose A) (matVecF2 (sek_matTranspose Ainv) w) = w) ∧
    (∀ w, matVecF2 (sek_matTranspose Ainv) (matVecF2 (sek_matTranspose A) w) = w) := by
  constructor
  · intro w
    funext i
    rw [← bitVecDot_singleMask_left i (matVecF2 (sek_matTranspose A) (matVecF2 (sek_matTranspose Ainv) w)),
        ← bitVecDot_singleMask_left i w]
    rw [← sek_bitVecDot_matVecF2, ← sek_bitVecDot_matVecF2, hLeft]
  · intro w
    funext i
    rw [← bitVecDot_singleMask_left i (matVecF2 (sek_matTranspose Ainv) (matVecF2 (sek_matTranspose A) w)),
        ← bitVecDot_singleMask_left i w]
    rw [← sek_bitVecDot_matVecF2, ← sek_bitVecDot_matVecF2, hRight]

/-- Constructive bijection invariance of `cubeSum` over any `CommRingOps R`, using only
    Kronecker-delta double summation (no `Classical.choice`). -/
theorem sek_cubeSum_bijection {R : Type} [CommRingOps R] {N : Nat}
    (φ φInv : (Fin N → Bool) → (Fin N → Bool))
    (hL : ∀ x, φInv (φ x) = x) (hR : ∀ y, φ (φInv y) = y)
    (g : (Fin N → Bool) → R) :
    cubeSum (fun x => g (φ x)) = cubeSum g := by
  have h1 : cubeSum (fun x => g (φ x)) =
      cubeSum (fun x => cubeSum (fun y => if y = φ x then g y else 0)) := by
    apply w3ef_cubeSum_congr; intro x
    have hpt : (fun y : Fin N → Bool => if y = φ x then g y else 0) =
        (fun y : Fin N → Bool => if y = φ x then g (φ x) else 0) := by
      funext y
      by_cases hy : y = φ x
      · subst hy; rfl
      · simp only [hy, ↓reduceIte]
    rw [hpt, w3ef_cubeSum_single]
  rw [h1, w3ef_cubeSum_comm]
  apply w3ef_cubeSum_congr; intro y
  have h2 : (fun x : Fin N → Bool => if y = φ x then g y else 0) =
      (fun x : Fin N → Bool => if x = φInv y then g y else 0) := by
    funext x
    by_cases hxy : x = φInv y
    · subst hxy
      simp only [hR y, ↓reduceIte]
    · have hne : y ≠ φ x := by
        intro heq; apply hxy
        rw [heq, hL x]
      simp only [hxy, hne, ↓reduceIte]
  rw [h2, w3ef_cubeSum_single]

/-- Non-negativity of an integer square `x * x`. -/
theorem sek_int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

/-- An integer square vanishes iff the integer vanishes. -/
theorem sek_int_mul_self_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

/-- Translation invariance of `cubeSum` under `x ↦ x ⊕ b`. -/
theorem sek_cubeSum_translate {R : Type} [CommRingOps R] {N : Nat}
    (b : Fin N → Bool) (g : (Fin N → Bool) → R) :
    cubeSum (fun x => g (vecXor x b)) = cubeSum g :=
  sek_cubeSum_bijection (fun x => vecXor x b) (fun x => vecXor x b)
    (fun x => vecXor_cancel_right x b) (fun y => vecXor_cancel_right y b) g

/-- Left scalar multiplication distributes out of `cubeSum`. -/
theorem sek_cubeSum_mul_left {R : Type} [CommRingOps R] {N : Nat}
    (c : R) (f : (Fin N → Bool) → R) :
    cubeSum (fun x => c * f x) = c * cubeSum f := by
  have hc : (fun x => c * f x) = (fun x => f x * c) := by
    funext x; exact mul_comm c (f x)
  rw [hc, w3ef_cubeSum_mul_right, mul_comm]

/-- Non-negativity of `cubeSum` for pointwise non-negative integer functions. -/
theorem sek_cubeSum_nonneg {N : Nat} {f : (Fin N → Bool) → Int}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ cubeSum f := by
  have h0 : cubeSum (fun _ : Fin N → Bool => (0 : Int)) = 0 := w3ef_cubeSum_zero
  rw [← h0]
  exact w3ef_cubeSum_le_cubeSum h

/-- If a pointwise non-negative integer `cubeSum` vanishes, every summand vanishes. -/
theorem sek_eq_zero_of_cubeSum_nonneg_eq_zero :
    {N : Nat} → {f : (Fin N → Bool) → Int} →
    (∀ x, 0 ≤ f x) → cubeSum f = 0 → ∀ x, f x = 0
  | 0, _, _, hsum, x => by
      have hx : x = (fun i => i.elim0) := funext (fun i => i.elim0)
      rw [hx]; exact hsum
  | n + 1, f, hnn, hsum, x => by
      simp only [cubeSum] at hsum
      have hnnF : 0 ≤ cubeSum (fun y : Fin n → Bool => f (bsnoc y false)) :=
        sek_cubeSum_nonneg (fun y => hnn (bsnoc y false))
      have hnnT : 0 ≤ cubeSum (fun y : Fin n → Bool => f (bsnoc y true)) :=
        sek_cubeSum_nonneg (fun y => hnn (bsnoc y true))
      have hF : cubeSum (fun y : Fin n → Bool => f (bsnoc y false)) = 0 := by omega
      have hT : cubeSum (fun y : Fin n → Bool => f (bsnoc y true)) = 0 := by omega
      rw [← bsnoc_eta x]
      cases x (Fin.last n) with
      | false =>
          exact sek_eq_zero_of_cubeSum_nonneg_eq_zero
            (fun y => hnn (bsnoc y false)) hF (fun i => x i.castSucc)
      | true =>
          exact sek_eq_zero_of_cubeSum_nonneg_eq_zero
            (fun y => hnn (bsnoc y true)) hT (fun i => x i.castSucc)

/-- Split an `m + m` bit vector via `appendVec (splitLeft x) (splitRight x) = x`. -/
theorem sek_appendVec_split {m : Nat} (x : Fin (m + m) → Bool) :
    appendVec (splitLeft x) (splitRight x) = x := by
  funext k
  unfold appendVec splitLeft splitRight
  by_cases hk : k.val < m
  · simp [hk, Fin.castAdd]
  · simp [hk, Fin.natAdd]
    congr 1; ext; dsimp only; omega

/-- Inner product splits additively across `appendVec`. -/
theorem sek_bitVecDot_appendVec {m : Nat} (u1 u2 v1 v2 : Fin m → Bool) :
    bitVecDot (appendVec u1 u2) (appendVec v1 v2) =
      xor (bitVecDot u1 v1) (bitVecDot u2 v2) := by
  unfold bitVecDot
  have hsplit : {a b : Nat} → (q : Fin (a + b) → Bool) →
      finXor q = xor (finXor (fun k : Fin a => q (Fin.castAdd b k)))
                     (finXor (fun k : Fin b => q (Fin.natAdd a k))) := by
    intro a b
    induction b with
    | zero =>
        intro q
        have h0 : finXor (fun k : Fin 0 => q (Fin.natAdd a k)) = false := rfl
        have h1 : finXor (fun k : Fin a => q (Fin.castAdd 0 k)) = finXor q := rfl
        rw [h0, h1]
        cases finXor q <;> rfl
    | succ b ih =>
        intro q
        show xor (finXor (fun k : Fin (a + b) => q k.castSucc)) (q (Fin.last (a + b))) = _
        rw [ih (fun k => q k.castSucc)]
        simp only [finXor]
        have h1 : (fun k : Fin a => q (Fin.castAdd b k).castSucc) =
            (fun k : Fin a => q (Fin.castAdd (b + 1) k)) := rfl
        have h2 : (fun k : Fin b => q (Fin.natAdd a k).castSucc) =
            (fun k : Fin b => q (Fin.natAdd a k.castSucc)) := rfl
        have h3 : q (Fin.last (a + b)) = q (Fin.natAdd a (Fin.last b)) := rfl
        rw [h1, h2, h3]
        cases finXor (fun k : Fin a => q (Fin.castAdd (b + 1) k)) <;>
        cases finXor (fun k : Fin b => q (Fin.natAdd a k.castSucc)) <;>
        cases q (Fin.natAdd a (Fin.last b)) <;> rfl
  rw [hsplit]
  have hl : (fun k : Fin m => appendVec u1 u2 (Fin.castAdd m k) && appendVec v1 v2 (Fin.castAdd m k)) =
      (fun k : Fin m => u1 k && v1 k) := by
    funext k
    have h1 : appendVec u1 u2 (Fin.castAdd m k) = u1 k := by
      change splitLeft (appendVec u1 u2) k = u1 k; rw [splitLeft_appendVec]
    have h2 : appendVec v1 v2 (Fin.castAdd m k) = v1 k := by
      change splitLeft (appendVec v1 v2) k = v1 k; rw [splitLeft_appendVec]
    rw [h1, h2]
  have hr : (fun k : Fin m => appendVec u1 u2 (Fin.natAdd m k) && appendVec v1 v2 (Fin.natAdd m k)) =
      (fun k : Fin m => u2 k && v2 k) := by
    funext k
    have h1 : appendVec u1 u2 (Fin.natAdd m k) = u2 k := by
      change splitRight (appendVec u1 u2) k = u2 k; rw [splitRight_appendVec]
    have h2 : appendVec v1 v2 (Fin.natAdd m k) = v2 k := by
      change splitRight (appendVec v1 v2) k = v2 k; rw [splitRight_appendVec]
    rw [h1, h2]
  rw [hl, hr]

/-- Coordinatewise `vecXor` distributes over `appendVec`. -/
theorem sek_appendVec_xor {m : Nat} (u1 u2 v1 v2 : Fin m → Bool) :
    vecXor (appendVec u1 u2) (appendVec v1 v2) = appendVec (vecXor u1 v1) (vecXor u2 v2) := by
  funext k
  unfold vecXor appendVec
  by_cases hk : k.val < m <;> simp [hk]

/-! ### Section 2: General Affine-Scrambled + Affine-Modulated Bent Dual Transformation -/

/-- Affine-scrambled and affine-modulated Boolean function
    `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d`. -/
def sek_scrambledFn {n : Nat} (f : (Fin n → Bool) → Bool)
    (A : Fin n → Fin n → Bool) (b c : Fin n → Bool) (d : Bool) : (Fin n → Bool) → Bool :=
  fun z => xor (xor (f (vecXor (matVecF2 A z) b)) (bitVecDot c z)) d

/-- Contragredient dual of `sek_scrambledFn f A b c d`:
    `F_dual(w) = f_dual(A^{-T}(w ⊕ c)) ⊕ <b, A^{-T}(w ⊕ c)> ⊕ d`. -/
def sek_scrambledDual {n : Nat} (fDual : (Fin n → Bool) → Bool)
    (Ainv : Fin n → Fin n → Bool) (b c : Fin n → Bool) (d : Bool) : (Fin n → Bool) → Bool :=
  fun w =>
    let y := matVecF2 (sek_matTranspose Ainv) (vecXor w c)
    xor (xor (fDual y) (bitVecDot b y)) d

/-- **General Affine-Scrambled + Affine-Modulated Bent Dual Transformation**:
    Given any bent function `f` on `n = m + m` bits with dual `fDual`, any mutually inverse
    pair `(A, Ainv)` in `GL(2m, F_2)`, shift `b`, linear mask `c`, and constant `d`, the
    scrambled function `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d` is bent with exact dual
    `F_dual(w) = f_dual(A^{-T}(w ⊕ c)) ⊕ <b, A^{-T}(w ⊕ c)> ⊕ d`. -/
theorem sek_affine_scrambled_bent_dual {m : Nat}
    (f fDual : (Fin (m + m) → Bool) → Bool)
    (hDual : ∀ y : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun x => bsign (f x)) y = bsign (fDual y) * ((2 ^ m : Nat) : Int))
    (A Ainv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin (m + m) → Bool) (d : Bool) :
    ∀ w : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun z => bsign (sek_scrambledFn f A b c d z)) w =
        bsign (sek_scrambledDual fDual Ainv b c d w) * ((2 ^ m : Nat) : Int) := by
  intro w
  let φ : (Fin (m + m) → Bool) → (Fin (m + m) → Bool) := fun x => matVecF2 Ainv (vecXor x b)
  let φInv : (Fin (m + m) → Bool) → (Fin (m + m) → Bool) := fun z => vecXor (matVecF2 A z) b
  have hφL : ∀ x, φInv (φ x) = x := by
    intro x; simp only [φ, φInv, hRight, vecXor_cancel_right]
  have hφR : ∀ z, φ (φInv z) = z := by
    intro z; simp only [φ, φInv, vecXor_cancel_right, hLeft]
  let y : Fin (m + m) → Bool := matVecF2 (sek_matTranspose Ainv) (vecXor w c)
  unfold w3ef_walshUnnorm
  rw [← sek_cubeSum_bijection φ φInv hφL hφR]
  have hterm : (fun x : Fin (m + m) → Bool =>
      bsign (bitVecDot (φ x) w) * bsign (sek_scrambledFn f A b c d (φ x))) =
      (fun x : Fin (m + m) → Bool =>
        bsign (xor (bitVecDot b y) d) * (bsign (bitVecDot x y) * bsign (f x))) := by
    funext x
    unfold sek_scrambledFn
    have hfx : vecXor (matVecF2 A (φ x)) b = x := hφL x
    rw [hfx]
    have hdot : xor (bitVecDot (φ x) w) (bitVecDot c (φ x)) =
        xor (bitVecDot x y) (bitVecDot b y) := by
      rw [bitVecDot_comm c (φ x), ← bitVecDot_xor_right (φ x) w c]
      dsimp only [φ, y]
      rw [sek_bitVecDot_matVecF2, bitVecDot_xor_left]
    rw [w3ef_bsign_xor, w3ef_bsign_xor, w3ef_bsign_xor]
    have hcombine : bsign (bitVecDot (φ x) w) * bsign (bitVecDot c (φ x)) =
        bsign (bitVecDot x y) * bsign (bitVecDot b y) := by
      rw [← w3ef_bsign_xor, hdot, w3ef_bsign_xor]
    calc bsign (bitVecDot (φ x) w) * (bsign (f x) * bsign (bitVecDot c (φ x)) * bsign d)
        = (bsign (bitVecDot (φ x) w) * bsign (bitVecDot c (φ x))) * (bsign (f x) * bsign d) := by
            poly_ring_r
      _ = (bsign (bitVecDot x y) * bsign (bitVecDot b y)) * (bsign (f x) * bsign d) := by
            rw [hcombine]
      _ = bsign (bitVecDot b y) * bsign d * (bsign (bitVecDot x y) * bsign (f x)) := by
            poly_ring_r
  rw [hterm, sek_cubeSum_mul_left]
  change bsign (xor (bitVecDot b y) d) * w3ef_walshUnnorm (fun x => bsign (f x)) y = _
  rw [hDual y]
  unfold sek_scrambledDual
  dsimp only
  change bsign (xor (bitVecDot b y) d) * (bsign (fDual y) * ((2 ^ m : Nat) : Int)) =
    bsign (xor (xor (fDual y) (bitVecDot b y)) d) * ((2 ^ m : Nat) : Int)
  rw [w3ef_bsign_xor, w3ef_bsign_xor, w3ef_bsign_xor]
  poly_ring_r

/-! ### Section 3: Automatic Parseval Coset-Balance and Coordinate-Free Single-Query Break -/

/-- Coset Walsh sum along the `v`-th translate of the secret `m`-plane `z_0 ⊕ E(·, 0)`:
    `C(v) = ∑_{u ∈ F_2^m} (-1)^{F(z_0 ⊕ E(u, v)) ⊕ <l, u>}`. -/
def sek_planeCosetSum {m : Nat} (F : (Fin (m + m) → Bool) → Bool)
    (E : Fin (m + m) → Fin (m + m) → Bool) (z0 : Fin (m + m) → Bool)
    (l : Fin m → Bool) (v : Fin m → Bool) : Int :=
  cubeSum (fun u : Fin m → Bool =>
    bsign (xor (F (vecXor z0 (matVecF2 E (appendVec u v)))) (bitVecDot l u)))

/-- Exact factorization of `W_F(y* ⊕ E^{-T}(0, t))` over cosets `v ∈ F_2^m` of the secret
    `m`-plane `E(F_2^m × {0})`. -/
theorem sek_walsh_on_dual_plane {m : Nat} (F : (Fin (m + m) → Bool) → Bool)
    (E Einv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Einv (matVecF2 E z) = z)
    (hRight : ∀ z, matVecF2 E (matVecF2 Einv z) = z)
    (z0 : Fin (m + m) → Bool) (l t : Fin m → Bool) :
    let w := matVecF2 (sek_matTranspose Einv) (appendVec l t)
    w3ef_walshUnnorm (fun z => bsign (F z)) w =
      bsign (bitVecDot z0 w) *
        cubeSum (fun v : Fin m → Bool => bsign (bitVecDot v t) * sek_planeCosetSum F E z0 l v) := by
  intro w
  let φ : (Fin (m + m) → Bool) → (Fin (m + m) → Bool) := fun uv => vecXor z0 (matVecF2 E uv)
  let φInv : (Fin (m + m) → Bool) → (Fin (m + m) → Bool) := fun z => matVecF2 Einv (vecXor z0 z)
  have hφL : ∀ uv, φInv (φ uv) = uv := by
    intro uv; simp only [φ, φInv, vecXor_cancel_left, hLeft]
  have hφR : ∀ z, φ (φInv z) = z := by
    intro z; simp only [φ, φInv, hRight, vecXor_cancel_left]
  unfold w3ef_walshUnnorm
  rw [← sek_cubeSum_bijection φ φInv hφL hφR]
  have hsplit : (fun uv : Fin (m + m) → Bool => bsign (bitVecDot (φ uv) w) * bsign (F (φ uv))) =
      (fun uv : Fin (m + m) → Bool =>
        bsign (bitVecDot z0 w) *
          (bsign (bitVecDot (splitRight uv) t) *
            bsign (xor (F (vecXor z0 (matVecF2 E (appendVec (splitLeft uv) (splitRight uv)))))
                       (bitVecDot l (splitLeft uv))))) := by
    funext uv
    have huv : appendVec (splitLeft uv) (splitRight uv) = uv := sek_appendVec_split uv
    have hdot : bitVecDot (φ uv) w =
        xor (bitVecDot z0 w) (xor (bitVecDot l (splitLeft uv)) (bitVecDot (splitRight uv) t)) := by
      dsimp only [φ, w]
      rw [bitVecDot_xor_left, sek_bitVecDot_matVecF2]
      have htrans := (sek_matVecF2_comp_transpose E Einv hLeft hRight).1 (appendVec l t)
      rw [htrans]
      have hd2 : bitVecDot uv (appendVec l t) =
          xor (bitVecDot l (splitLeft uv)) (bitVecDot (splitRight uv) t) := by
        conv => lhs; rw [← huv]
        rw [sek_bitVecDot_appendVec, bitVecDot_comm (splitLeft uv) l]
      rw [hd2]
    rw [huv, hdot, w3ef_bsign_xor, w3ef_bsign_xor, w3ef_bsign_xor]
    poly_ring_r
  rw [hsplit, sek_cubeSum_mul_left,
      cubeSum_appendVec (fun u v =>
        bsign (bitVecDot v t) *
          bsign (xor (F (vecXor z0 (matVecF2 E (appendVec u v)))) (bitVecDot l u))),
      w3ef_cubeSum_comm]
  congr 1
  apply w3ef_cubeSum_congr; intro v
  rw [sek_cubeSum_mul_left]
  rfl

/-- **Automatic Parseval Coset-Balance Lemma**:
    If a bent function `F` on `n = m + m` bits is affine on ANY secret affine `m`-plane
    `z_0 ⊕ E(u, 0)` (with linear slope `l` and constant `α`), then Parseval summation over
    the dual `m`-plane `y* ⊕ W^perp` automatically forces every non-zero coset `v ≠ 0` to
    have vanishing `l`-twisted sum `sek_planeCosetSum F E z0 l v = 0`. -/
theorem sek_bent_affine_on_m_plane_forces_other_cosets_balanced {m : Nat}
    (F fDual : (Fin (m + m) → Bool) → Bool)
    (hDual : ∀ w : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun z => bsign (F z)) w = bsign (fDual w) * ((2 ^ m : Nat) : Int))
    (E Einv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Einv (matVecF2 E z) = z)
    (hRight : ∀ z, matVecF2 E (matVecF2 Einv z) = z)
    (z0 : Fin (m + m) → Bool) (α : Bool) (l : Fin m → Bool)
    (hAff : ∀ u : Fin m → Bool,
      F (vecXor z0 (matVecF2 E (appendVec u vecZero))) = xor α (bitVecDot l u)) :
    ∀ v : Fin m → Bool, v ≠ vecZero → sek_planeCosetSum F E z0 l v = 0 := by
  let C : (Fin m → Bool) → Int := sek_planeCosetSum F E z0 l
  -- Step 1: Compute ∑_{t ∈ F_2^m} W_F(E^{-T}(l, t))^2 = 2^m * 2^{2m} directly from bentness.
  have hRHS : cubeSum (fun t : Fin m → Bool =>
      w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t)) *
      w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t))) =
      ((2 ^ m : Nat) : Int) * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by
    have hsq : (fun t : Fin m → Bool =>
        w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t)) *
        w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t))) =
        (fun _ : Fin m → Bool => ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by
      funext t
      rw [hDual]
      calc bsign (fDual (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * ((2 ^ m : Nat) : Int) *
            (bsign (fDual (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * ((2 ^ m : Nat) : Int))
          = (bsign (fDual (matVecF2 (sek_matTranspose Einv) (appendVec l t))) *
              bsign (fDual (matVecF2 (sek_matTranspose Einv) (appendVec l t)))) *
            (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by poly_ring_r
        _ = ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by rw [w3ef_bsign_mul_self, one_mul]
    rw [hsq, w3ef_cubeSum_const_int]
  -- Step 2: Evaluate the same sum by Parseval orthogonality on `t`: it equals `2^m * ∑_v C(v)^2`.
  have hLHS : cubeSum (fun t : Fin m → Bool =>
      w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t)) *
      w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t))) =
      ((2 ^ m : Nat) : Int) * cubeSum (fun v : Fin m → Bool => C v * C v) := by
    have hexp : (fun t : Fin m → Bool =>
        w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t)) *
        w3ef_walshUnnorm (fun z => bsign (F z)) (matVecF2 (sek_matTranspose Einv) (appendVec l t))) =
        (fun t : Fin m → Bool =>
          cubeSum (fun v1 : Fin m → Bool =>
            cubeSum (fun v2 : Fin m → Bool =>
              bsign (bitVecDot t (vecXor v1 v2)) * (C v1 * C v2)))) := by
      funext t
      rw [sek_walsh_on_dual_plane F E Einv hLeft hRight z0 l t]
      let s := cubeSum (fun v : Fin m → Bool => bsign (bitVecDot v t) * C v)
      have hsign : (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s) *
          (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s) = s * s := by
        calc (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s) *
              (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s)
            = (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) *
                bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t)))) * (s * s) := by
                  poly_ring_r
          _ = s * s := by rw [w3ef_bsign_mul_self, one_mul]
      change (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s) *
          (bsign (bitVecDot z0 (matVecF2 (sek_matTranspose Einv) (appendVec l t))) * s) = _
      rw [hsign]
      dsimp only [s]
      rw [← w3ef_cubeSum_mul_right]
      apply w3ef_cubeSum_congr; intro v1
      rw [← sek_cubeSum_mul_left]
      apply w3ef_cubeSum_congr; intro v2
      rw [bitVecDot_xor_right, w3ef_bsign_xor, bitVecDot_comm t v1, bitVecDot_comm t v2]
      poly_ring_r
    rw [hexp, w3ef_cubeSum_comm]
    have hinner : (fun v1 : Fin m → Bool =>
        cubeSum (fun t : Fin m → Bool =>
          cubeSum (fun v2 : Fin m → Bool =>
            bsign (bitVecDot t (vecXor v1 v2)) * (C v1 * C v2)))) =
        (fun v1 : Fin m → Bool => ((2 ^ m : Nat) : Int) * (C v1 * C v1)) := by
      funext v1
      rw [w3ef_cubeSum_comm]
      have horth : (fun v2 : Fin m → Bool =>
          cubeSum (fun t : Fin m → Bool => bsign (bitVecDot t (vecXor v1 v2)) * (C v1 * C v2))) =
          (fun v2 : Fin m → Bool => if v2 = v1 then ((2 ^ m : Nat) : Int) * (C v1 * C v1) else 0) := by
        funext v2
        rw [w3ef_cubeSum_mul_right, w3ef_cubeSum_bsign_dot]
        by_cases h12 : v2 = v1
        · subst h12
          rw [vecXor_self]
          simp only [↓reduceIte]
        · have hne : vecXor v1 v2 ≠ vecZero := by
            intro hz; apply h12
            have := congrArg (fun q => vecXor v1 q) hz
            rw [vecXor_cancel_left, vecXor_zero_right] at this
            exact this
          simp only [h12, hne, ↓reduceIte, zero_mul]
      rw [horth, w3ef_cubeSum_single]
    rw [hinner, sek_cubeSum_mul_left]
  -- Step 3: Cancel `2^m > 0` to obtain `∑_v C(v)^2 = (2^m)^2`.
  have hsum_sq : cubeSum (fun v : Fin m → Bool => C v * C v) =
      ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
    have hpos : ((2 ^ m : Nat) : Int) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos m))
    have heq : ((2 ^ m : Nat) : Int) * cubeSum (fun v : Fin m → Bool => C v * C v) =
        ((2 ^ m : Nat) : Int) * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by
      rw [← hLHS, hRHS]
    exact Int.eq_of_mul_eq_mul_left hpos heq
  -- Step 4: The `v = 0` coset already contributes `C(0)^2 = (2^m)^2`.
  have hC0 : C vecZero = bsign α * ((2 ^ m : Nat) : Int) := by
    dsimp only [C]
    unfold sek_planeCosetSum
    have hc : (fun u : Fin m → Bool =>
        bsign (xor (F (vecXor z0 (matVecF2 E (appendVec u vecZero)))) (bitVecDot l u))) =
        (fun _ : Fin m → Bool => bsign α) := by
      funext u
      rw [hAff u]
      cases α <;> cases bitVecDot l u <;> rfl
    rw [hc, w3ef_cubeSum_const_int, mul_comm]
  have hC0_sq : C vecZero * C vecZero = ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
    rw [hC0]
    calc bsign α * ((2 ^ m : Nat) : Int) * (bsign α * ((2 ^ m : Nat) : Int))
        = (bsign α * bsign α) * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by poly_ring_r
      _ = ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by rw [w3ef_bsign_mul_self, one_mul]
  -- Step 5: Split out `v = 0` and deduce `C(v)^2 = 0`, hence `C(v) = 0`, for all `v ≠ 0`.
  have hsplit_zero : cubeSum (fun v : Fin m → Bool => C v * C v) =
      C vecZero * C vecZero +
      cubeSum (fun v : Fin m → Bool => if v = vecZero then 0 else C v * C v) := by
    have hpt : (fun v : Fin m → Bool => C v * C v) =
        (fun v : Fin m → Bool =>
          (if v = vecZero then C vecZero * C vecZero else 0) +
          (if v = vecZero then 0 else C v * C v)) := by
      funext v
      by_cases hv : v = vecZero
      · subst hv; simp only [↓reduceIte, Int.add_zero]
      · simp only [hv, ↓reduceIte, Int.zero_add]
    rw [hpt, cubeSum_add, w3ef_cubeSum_single]
  have hrest_zero : cubeSum (fun v : Fin m → Bool => if v = vecZero then 0 else C v * C v) = 0 := by
    have h1 : C vecZero * C vecZero +
        cubeSum (fun v : Fin m → Bool => if v = vecZero then 0 else C v * C v) =
        C vecZero * C vecZero + 0 := by
      rw [← hsplit_zero, hsum_sq, ← hC0_sq, Int.add_zero]
    exact Int.add_left_cancel h1
  intro v hv
  have hnn : ∀ x : Fin m → Bool, 0 ≤ (if x = vecZero then (0 : Int) else C x * C x) := by
    intro x
    by_cases hx : x = vecZero
    · simp only [hx, ↓reduceIte]; exact Int.le_refl 0
    · simp only [hx, ↓reduceIte]; exact sek_int_mul_self_nonneg (C x)
  have hterm0 := sek_eq_zero_of_cubeSum_nonneg_eq_zero hnn hrest_zero v
  simp only [hv, ↓reduceIte] at hterm0
  exact sek_int_mul_self_eq_zero hterm0

/-- **Coordinate-Free Secret-`m`-Plane Single-Query Extremal Break**:
    Let `(F, G)` be any extremal Forrelation pair on `n = m + m` bits
    (`W_F(w) = 2^m (-1)^{fDual(w)}` and `G(w) = fDual(w) ⊕ σ`).
    Given ANY invertible frame `(E, Einv)` in `GL(2m, F_2)`, ANY basepoint `z_0`, and ANY
    affine restriction `F(z_0 ⊕ E(u, 0)) = α ⊕ <l, u>` on the secret affine `m`-plane,
    setting `y* := E^{-T}(l, 0)` determines `fDual(y*) = α ⊕ <z_0, y*>` and recovers the
    global sign bit `σ = α ⊕ <z_0, y*> ⊕ G(y*)` in ONE single query to `G(y*)`. -/
theorem sek_secret_flat_m_plane_single_query_break {m : Nat}
    (F G fDual : (Fin (m + m) → Bool) → Bool) (σ : Bool)
    (hDual : ∀ w : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun z => bsign (F z)) w = bsign (fDual w) * ((2 ^ m : Nat) : Int))
    (hRel : ∀ w : Fin (m + m) → Bool, G w = xor (fDual w) σ)
    (E Einv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Einv (matVecF2 E z) = z)
    (hRight : ∀ z, matVecF2 E (matVecF2 Einv z) = z)
    (z0 : Fin (m + m) → Bool) (α : Bool) (l : Fin m → Bool)
    (hAff : ∀ u : Fin m → Bool,
      F (vecXor z0 (matVecF2 E (appendVec u vecZero))) = xor α (bitVecDot l u)) :
    let yStar := matVecF2 (sek_matTranspose Einv) (appendVec l vecZero)
    fDual yStar = xor α (bitVecDot z0 yStar) ∧
    σ = xor (xor α (bitVecDot z0 yStar)) (G yStar) := by
  intro yStar
  have hbal := sek_bent_affine_on_m_plane_forces_other_cosets_balanced
    F fDual hDual E Einv hLeft hRight z0 α l hAff
  have hW : w3ef_walshUnnorm (fun z => bsign (F z)) yStar =
      bsign (xor α (bitVecDot z0 yStar)) * ((2 ^ m : Nat) : Int) := by
    have h0 := sek_walsh_on_dual_plane F E Einv hLeft hRight z0 l vecZero
    dsimp only at h0
    change w3ef_walshUnnorm (fun z => bsign (F z)) yStar = _ at h0
    rw [h0]
    have hcos : (fun v : Fin m → Bool =>
        bsign (bitVecDot v vecZero) * sek_planeCosetSum F E z0 l v) =
        (fun v : Fin m → Bool =>
          if v = vecZero then bsign α * ((2 ^ m : Nat) : Int) else 0) := by
      funext v
      by_cases hv : v = vecZero
      · subst hv
        have hb0 : bsign (bitVecDot (vecZero (v := m)) vecZero) = 1 := by
          rw [bitVecDot_zero_right]; rfl
        simp only [↓reduceIte, hb0, one_mul]
        unfold sek_planeCosetSum
        have hc : (fun u : Fin m → Bool =>
            bsign (xor (F (vecXor z0 (matVecF2 E (appendVec u vecZero)))) (bitVecDot l u))) =
            (fun _ : Fin m → Bool => bsign α) := by
          funext u
          rw [hAff u]
          cases α <;> cases bitVecDot l u <;> rfl
        rw [hc, w3ef_cubeSum_const_int, mul_comm]
      · simp only [hv, ↓reduceIte, hbal v hv, mul_zero]
    rw [hcos, w3ef_cubeSum_single, w3ef_bsign_xor]
    poly_ring_r
  have hd := hDual yStar
  rw [hW] at hd
  have hpos : ((2 ^ m : Nat) : Int) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos m))
  have hbs : bsign (fDual yStar) = bsign (xor α (bitVecDot z0 yStar)) := by
    have hmul : ((2 ^ m : Nat) : Int) * bsign (fDual yStar) =
        ((2 ^ m : Nat) : Int) * bsign (xor α (bitVecDot z0 yStar)) := by
      rw [mul_comm, ← hd, mul_comm]
    exact Int.eq_of_mul_eq_mul_left hpos hmul
  have hfDual : fDual yStar = xor α (bitVecDot z0 yStar) := by
    cases h1 : fDual yStar <;> cases h2 : xor α (bitVecDot z0 yStar) <;>
      rw [h1, h2] at hbs <;> first | rfl | exact absurd hbs (by decide)
  refine ⟨hfDual, ?_⟩
  rw [hRel yStar, hfDual]
  cases xor α (bitVecDot z0 yStar) <;> cases σ <;> rfl

/-! ### Section 4: GL(n, F_2) Covariance of Derivatives, Subspaces, Hessian Kernels, & Extended Derivations -/

/-- First directional derivative of an affine-scrambled + affine-modulated function
    `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d`. -/
theorem sek_gl_deriv1_covariant {n : Nat} (f : (Fin n → Bool) → Bool)
    (A : Fin n → Fin n → Bool) (b c : Fin n → Bool) (d : Bool)
    (v z : Fin n → Bool) :
    deriv1 (sek_scrambledFn f A b c d) v z =
      xor (deriv1 f (matVecF2 A v) (vecXor (matVecF2 A z) b)) (bitVecDot c v) := by
  unfold deriv1 sek_scrambledFn
  rw [matVecF2_xor A z v, vecXor_right_comm (matVecF2 A z) (matVecF2 A v) b,
      bitVecDot_xor_right c z v]
  cases f (vecXor (vecXor (matVecF2 A z) b) (matVecF2 A v)) <;>
  cases f (vecXor (matVecF2 A z) b) <;>
  cases bitVecDot c z <;> cases bitVecDot c v <;> cases d <;> rfl

/-- Auxiliary: iterated derivative of a linear composition `z ↦ f(A z ⊕ b)`. -/
theorem sek_gl_iterDeriv_compose {n : Nat} :
    (k : Nat) → (f : (Fin n → Bool) → Bool) →
    (A : Fin n → Fin n → Bool) → (b : Fin n → Bool) →
    (dirs : Fin k → Fin n → Bool) → (z : Fin n → Bool) →
    w3ef_iterDeriv k (fun x => f (vecXor (matVecF2 A x) b)) dirs z =
      w3ef_iterDeriv k f (fun i => matVecF2 A (dirs i)) (vecXor (matVecF2 A z) b)
  | 0, _, _, _, _, _ => rfl
  | k + 1, f, A, b, dirs, z => by
      simp only [w3ef_iterDeriv]
      have h1 : deriv1 (fun x => f (vecXor (matVecF2 A x) b)) (dirs (Fin.last k)) =
          fun x => deriv1 f (matVecF2 A (dirs (Fin.last k))) (vecXor (matVecF2 A x) b) := by
        funext x
        unfold deriv1
        dsimp only
        rw [matVecF2_xor A x (dirs (Fin.last k)),
            vecXor_right_comm (matVecF2 A x) (matVecF2 A (dirs (Fin.last k))) b]
      rw [h1]
      exact sek_gl_iterDeriv_compose k (deriv1 f (matVecF2 A (dirs (Fin.last k)))) A b
        (fun i => dirs i.castSucc) z

/-- Every iterated derivative of order `k + 2 ≥ 2` annihilates the secret affine mask
    `<c, z> ⊕ d` and transforms purely covariantly under `A`. -/
theorem sek_gl_iterDeriv_covariant_ge_2 {n : Nat} (k : Nat)
    (f : (Fin n → Bool) → Bool) (A : Fin n → Fin n → Bool) (b c : Fin n → Bool) (d : Bool)
    (dirs : Fin (k + 2) → Fin n → Bool) (z : Fin n → Bool) :
    w3ef_iterDeriv (k + 2) (sek_scrambledFn f A b c d) dirs z =
      w3ef_iterDeriv (k + 2) f (fun i => matVecF2 A (dirs i)) (vecXor (matVecF2 A z) b) := by
  show w3ef_iterDeriv (k + 1) (deriv1 (sek_scrambledFn f A b c d) (dirs (Fin.last (k + 1))))
      (fun i => dirs i.castSucc) z = _
  have h1 : deriv1 (sek_scrambledFn f A b c d) (dirs (Fin.last (k + 1))) =
      fun x => xor (deriv1 f (matVecF2 A (dirs (Fin.last (k + 1)))) (vecXor (matVecF2 A x) b))
                   (bitVecDot c (dirs (Fin.last (k + 1)))) :=
    funext (sek_gl_deriv1_covariant f A b c d (dirs (Fin.last (k + 1))))
  rw [h1, w3ef_iterDeriv_xor]
  have hconst : w3ef_iterDeriv (k + 1) (fun _ : Fin n → Bool => bitVecDot c (dirs (Fin.last (k + 1))))
      (fun i => dirs i.castSucc) z = false := by
    simp only [w3ef_iterDeriv]
    have h0 : deriv1 (fun _ : Fin n → Bool => bitVecDot c (dirs (Fin.last (k + 1))))
        ((fun i : Fin (k + 1) => dirs i.castSucc) (Fin.last k)) = (fun _ => false) :=
      funext (deriv1_const _ _)
    rw [h0]
    exact w3ef_iterDeriv_const_false k _ z
  rw [hconst]
  have hxf : ∀ x : Bool, xor x false = x := fun x => by cases x <;> rfl
  rw [hxf]
  exact sek_gl_iterDeriv_compose (k + 1) (deriv1 f (matVecF2 A (dirs (Fin.last (k + 1))))) A b
    (fun i => dirs i.castSucc) z

/-- **Coordinate-Free `GL(n, F_2)` Covariance of Algebraic Degree and Derivative Subspaces**:
    For any mutually inverse `(A, Ainv)` over `F_2`, shift `b`, linear mask `c`, and constant `d`:
    1. For every `k ≥ 1`, `deg(F) ≤ k ↔ deg(f) ≤ k`.
    2. For every `k ≥ 1` and direction `v`, `v ∈ V_{k+1}(F) ↔ A v ∈ V_{k+1}(f)`
       (in particular `V_2(F) = A^{-1}(V_2(f))`). -/
theorem sek_gl_derivative_degree_invariance {n : Nat} (f : (Fin n → Bool) → Bool)
    (A Ainv : Fin n → Fin n → Bool)
    (_hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin n → Bool) (d : Bool) (k : Nat) (hk : 1 ≤ k) :
    (w3ef_degLe k (sek_scrambledFn f A b c d) ↔ w3ef_degLe k f) ∧
    (∀ v : Fin n → Bool,
      w3ef_derivSubspace (sek_scrambledFn f A b c d) k v ↔
        w3ef_derivSubspace f k (matVecF2 A v)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  constructor
  · constructor
    · intro hF dirs x
      let dirs' : Fin (r + 2) → Fin n → Bool := fun i => matVecF2 Ainv (dirs i)
      let z : Fin n → Bool := matVecF2 Ainv (vecXor x b)
      have h0 := hF dirs' z
      rw [sek_gl_iterDeriv_covariant_ge_2] at h0
      have hd : (fun i : Fin (r + 2) => matVecF2 A (dirs' i)) = dirs := by
        funext i; exact hRight (dirs i)
      have hz : vecXor (matVecF2 A z) b = x := by
        dsimp only [z]; rw [hRight, vecXor_cancel_right]
      rw [hd, hz] at h0
      exact h0
    · intro hf dirs z
      rw [sek_gl_iterDeriv_covariant_ge_2]
      exact hf (fun i => matVecF2 A (dirs i)) (vecXor (matVecF2 A z) b)
  · intro v
    unfold w3ef_derivSubspace w3ef_degLe
    have hderiv_eq : ∀ (dirs : Fin (r + 2) → Fin n → Bool) (z : Fin n → Bool),
        w3ef_iterDeriv (r + 2) (deriv1 (sek_scrambledFn f A b c d) v) dirs z =
          w3ef_iterDeriv (r + 2) (deriv1 f (matVecF2 A v))
            (fun i => matVecF2 A (dirs i)) (vecXor (matVecF2 A z) b) := by
      intro dirs z
      have h1 : deriv1 (sek_scrambledFn f A b c d) v =
          fun x => xor (deriv1 f (matVecF2 A v) (vecXor (matVecF2 A x) b)) (bitVecDot c v) :=
        funext (sek_gl_deriv1_covariant f A b c d v)
      rw [h1, w3ef_iterDeriv_xor]
      have hconst : w3ef_iterDeriv (r + 2) (fun _ : Fin n → Bool => bitVecDot c v) dirs z = false := by
        change w3ef_iterDeriv (r + 1)
          (deriv1 (fun _ : Fin n → Bool => bitVecDot c v) (dirs (Fin.last (r + 1))))
          (fun i => dirs i.castSucc) z = false
        have h0 : deriv1 (fun _ : Fin n → Bool => bitVecDot c v) (dirs (Fin.last (r + 1))) =
            (fun _ => false) := funext (deriv1_const _ _)
        rw [h0]; exact w3ef_iterDeriv_const_false (r + 1) _ z
      rw [hconst]
      have hxf : ∀ x : Bool, xor x false = x := fun x => by cases x <;> rfl
      rw [hxf]
      exact sek_gl_iterDeriv_compose (r + 2) (deriv1 f (matVecF2 A v)) A b dirs z
    constructor
    · intro hF dirs x
      let dirs' : Fin (r + 2) → Fin n → Bool := fun i => matVecF2 Ainv (dirs i)
      let z : Fin n → Bool := matVecF2 Ainv (vecXor x b)
      have h0 := hF dirs' z
      rw [hderiv_eq] at h0
      have hd : (fun i : Fin (r + 2) => matVecF2 A (dirs' i)) = dirs := by
        funext i; exact hRight (dirs i)
      have hz : vecXor (matVecF2 A z) b = x := by
        dsimp only [z]; rw [hRight, vecXor_cancel_right]
      rw [hd, hz] at h0
      exact h0
    · intro hf dirs z
      rw [hderiv_eq]
      exact hf (fun i => matVecF2 A (dirs i)) (vecXor (matVecF2 A z) b)

/-- **Coordinate-Free `GL(n, F_2)` Covariance of Second Derivatives and Cubic Hessian Slice Kernels**:
    1. `D_u D_v F(z) = D_{A u} D_{A v} f(A z ⊕ b)` for every Boolean function `f`.
    2. When `deg(f) ≤ 3`, the cubic trilinear slice `D_w D_u D_r F(z)` is independent of `z, b, c, d`
       and satisfies `D_w D_u D_r F(z) = D_{A w} D_{A u} D_{A r} f(0)`.
    3. Consequently, `u ∈ ker(M_F(r)) ↔ A u ∈ ker(M_f(A r))`, certifying exact `GL(n, F_2)`
       invariance of cubic slice kernel dimensions and ranks. -/
theorem sek_gl_second_derivative_kernel_covariance {n : Nat} (f : (Fin n → Bool) → Bool)
    (A Ainv : Fin n → Fin n → Bool)
    (_hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin n → Bool) (d : Bool) :
    (∀ u v z : Fin n → Bool,
      deriv2 (sek_scrambledFn f A b c d) u v z =
        deriv2 f (matVecF2 A u) (matVecF2 A v) (vecXor (matVecF2 A z) b)) ∧
    (w3ef_degLe 3 f →
      (∀ r u v z : Fin n → Bool,
        deriv3 (sek_scrambledFn f A b c d) r u v z =
          deriv3 f (matVecF2 A r) (matVecF2 A u) (matVecF2 A v) vecZero) ∧
      (∀ r u : Fin n → Bool,
        (∀ v : Fin n → Bool, deriv3 (sek_scrambledFn f A b c d) r u v vecZero = false) ↔
        (∀ v' : Fin n → Bool, deriv3 f (matVecF2 A r) (matVecF2 A u) v' vecZero = false))) := by
  have h2 : ∀ u v z : Fin n → Bool,
      deriv2 (sek_scrambledFn f A b c d) u v z =
        deriv2 f (matVecF2 A u) (matVecF2 A v) (vecXor (matVecF2 A z) b) := by
    intro u v z
    let dirs : Fin 2 → Fin n → Bool := fun i => if i.val = 0 then v else u
    have h := sek_gl_iterDeriv_covariant_ge_2 0 f A b c d dirs z
    exact h
  refine ⟨h2, ?_⟩
  intro hdeg3
  have h3 : ∀ r u v z : Fin n → Bool,
      deriv3 (sek_scrambledFn f A b c d) r u v z =
        deriv3 f (matVecF2 A r) (matVecF2 A u) (matVecF2 A v) vecZero := by
    intro r u v z
    let dirs : Fin 3 → Fin n → Bool := fun i =>
      match i.val with
      | 0 => v
      | 1 => u
      | _ => r
    have hcov := sek_gl_iterDeriv_covariant_ge_2 1 f A b c d dirs z
    have hshift := w3ef_iterDeriv_top_shift_invariant hdeg3 (vecXor (matVecF2 A z) b)
      (fun i => matVecF2 A (dirs i)) vecZero
    rw [w3ef_iterDeriv_translate, vecXor_zero_left] at hshift
    change w3ef_iterDeriv 3 (sek_scrambledFn f A b c d) dirs z =
      w3ef_iterDeriv 3 f (fun i => matVecF2 A (dirs i)) vecZero
    rw [hcov, hshift]
  refine ⟨h3, ?_⟩
  intro r u
  constructor
  · intro hF v'
    have hv := hF (matVecF2 Ainv v')
    rw [h3, hRight] at hv
    exact hv
  · intro hf v
    rw [h3]
    exact hf (matVecF2 A v)

/-- Top-degree `m`-linear derivative form `T_F(v_0, ..., v_{m-1}) = D_{v_0} ⋯ D_{v_{m-1}} F(0)`. -/
def sek_topForm {n : Nat} (m : Nat) (F : (Fin n → Bool) → Bool)
    (dirs : Fin m → Fin n → Bool) : Bool :=
  w3ef_iterDeriv m F dirs vecZero

/-- Extended derivation algebra predicate on an `m`-form `T`:
    `⨁_{j : Fin m} T(v_0, ..., B v_j, ..., v_{m-1}) = c ∧ T(v_0, ..., v_{m-1})`. -/
def sek_isExtDeriv {n m : Nat}
    (T : (Fin m → Fin n → Bool) → Bool)
    (B : Fin n → Fin n → Bool) (c : Bool) : Prop :=
  ∀ dirs : Fin m → Fin n → Bool,
    finXor (fun j : Fin m => T (fun i => if i = j then matVecF2 B (dirs j) else dirs i)) =
      (c && T dirs)

/-- **Exact `GL(n, F_2)` Conjugation Covariance of the Extended Derivation Algebra**:
    For any `m ≥ 2` and any `f` with `deg(f) ≤ m`, the top-degree form `T_F` of
    `F(z) = f(A z ⊕ b) ⊕ <c_mask, z> ⊕ d` is independent of `(b, c_mask, d)` and satisfies
    `(B, c) ∈ der_ext(T_F) ↔ (A B A^{-1}, c) ∈ der_ext(T_f)`. -/
theorem sek_gl_extDerivAlgebra_covariance {n m : Nat} (hm : 2 ≤ m)
    (f : (Fin n → Bool) → Bool) (hdeg : w3ef_degLe m f)
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b cMask : Fin n → Bool) (d : Bool)
    (B : Fin n → Fin n → Bool) (c : Bool) :
    sek_isExtDeriv (sek_topForm m (sek_scrambledFn f A b cMask d)) B c ↔
      sek_isExtDeriv (sek_topForm m f) (matMulF2 A (matMulF2 B Ainv)) c := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hT : ∀ dirs : Fin (r + 2) → Fin n → Bool,
      sek_topForm (r + 2) (sek_scrambledFn f A b cMask d) dirs =
        sek_topForm (r + 2) f (fun i => matVecF2 A (dirs i)) := by
    intro dirs
    unfold sek_topForm
    rw [sek_gl_iterDeriv_covariant_ge_2 r f A b cMask d dirs vecZero,
        matVecF2_zero, vecXor_zero_left]
    have hshift := w3ef_iterDeriv_top_shift_invariant hdeg b (fun i => matVecF2 A (dirs i)) vecZero
    rw [w3ef_iterDeriv_translate, vecXor_zero_left] at hshift
    exact hshift
  have hconj : ∀ v : Fin n → Bool,
      matVecF2 A (matVecF2 B v) = matVecF2 (matMulF2 A (matMulF2 B Ainv)) (matVecF2 A v) := by
    intro v
    rw [← matVecF2_comp, ← matVecF2_comp, hLeft]
  constructor
  · intro hF dirs
    let dirs' : Fin (r + 2) → Fin n → Bool := fun i => matVecF2 Ainv (dirs i)
    have h0 := hF dirs'
    rw [hT dirs'] at h0
    have hd : (fun i : Fin (r + 2) => matVecF2 A (dirs' i)) = dirs := by
      funext i; exact hRight (dirs i)
    rw [hd] at h0
    rw [← h0]
    apply finXor_congr; intro j
    rw [hT]
    congr 1; funext i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, dirs']
      rw [← matVecF2_comp, ← matVecF2_comp]
    · simp only [hij, ↓reduceIte, dirs', hRight]
  · intro hf dirs
    have h0 := hf (fun i => matVecF2 A (dirs i))
    rw [hT dirs, ← h0]
    apply finXor_congr; intro j
    rw [hT]
    congr 1; funext i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact hconj (dirs i)
    · simp only [hij, ↓reduceIte]

/-- **Projective-Symmetry Shift Linearization**:
    If `f` is invariant under a linear symmetry `M` (`f(M u) = f(u)` for all `u`), then for
    `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d`, setting `M_A := A^{-1} M A` and `z_0 := A^{-1} b`,
    the difference `F(z_0 ⊕ M_A u) ⊕ F(z_0 ⊕ u)` is purely linear in `u` (independent of `f`
    and `d`), equal to `<c, M_A u ⊕ u>`. -/
theorem sek_scalar_symmetry_shift_equation {n : Nat}
    (f : (Fin n → Bool) → Bool)
    (M A Ainv : Fin n → Fin n → Bool)
    (_hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (hSym : ∀ u, f (matVecF2 M u) = f u)
    (b c : Fin n → Bool) (d : Bool) (u : Fin n → Bool) :
    let MA := matMulF2 Ainv (matMulF2 M A)
    let z0 := matVecF2 Ainv b
    xor (sek_scrambledFn f A b c d (vecXor z0 (matVecF2 MA u)))
        (sek_scrambledFn f A b c d (vecXor z0 u)) =
      bitVecDot c (vecXor (matVecF2 MA u) u) := by
  intro MA z0
  unfold sek_scrambledFn
  have h1 : vecXor (matVecF2 A (vecXor z0 (matVecF2 MA u))) b = matVecF2 M (matVecF2 A u) := by
    dsimp only [MA, z0]
    rw [matVecF2_xor, hRight, ← matVecF2_comp, ← matVecF2_comp, hRight,
        vecXor_comm b, vecXor_cancel_right]
  have h2 : vecXor (matVecF2 A (vecXor z0 u)) b = matVecF2 A u := by
    dsimp only [z0]
    rw [matVecF2_xor, hRight, vecXor_comm b, vecXor_cancel_right]
  rw [h1, h2, hSym (matVecF2 A u), bitVecDot_xor_right c z0 (matVecF2 MA u),
      bitVecDot_xor_right c z0 u, bitVecDot_xor_right c (matVecF2 MA u) u]
  cases f (matVecF2 A u) <;> cases bitVecDot c z0 <;>
  cases bitVecDot c (matVecF2 MA u) <;> cases bitVecDot c u <;> cases d <;> rfl

/-! ### Section 5: F_{2^c} Inversion Involution and Certified c = 4 Kloosterman Separation -/

/-- General algebraic involution law: in any commutative monoid with zero, the map
    `inv 0 = 0`, `x ≠ 0 → x * inv x = 1` is a strict involution `inv (inv x) = x`. -/
theorem sek_field_inv_involutive {α : Type} [DecidableEq α]
    (zero one : α) (mul : α → α → α) (inv : α → α)
    (h_one_ne_zero : one ≠ zero)
    (h_mul_comm : ∀ a b, mul a b = mul b a)
    (h_mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h_mul_one : ∀ a, mul a one = a)
    (h_zero_mul : ∀ a, mul zero a = zero)
    (h_inv_zero : inv zero = zero)
    (h_mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one) :
    ∀ x : α, inv (inv x) = x := by
  intro x
  by_cases hx : x = zero
  · subst hx; rw [h_inv_zero, h_inv_zero]
  · have hix_ne : inv x ≠ zero := by
      intro hz
      have h1 := h_mul_inv x hx
      rw [hz, h_mul_comm, h_zero_mul] at h1
      exact h_one_ne_zero h1.symm
    have h1 := h_mul_inv (inv x) hix_ne
    have h2 := h_mul_inv x hx
    calc inv (inv x)
        = mul (inv (inv x)) one := (h_mul_one _).symm
      _ = mul (inv (inv x)) (mul x (inv x)) := by rw [h2]
      _ = mul (mul (inv x) (inv (inv x))) x := by
            rw [h_mul_comm x (inv x), ← h_mul_assoc, h_mul_comm (inv (inv x)) (inv x)]
      _ = mul one x := by rw [h1]
      _ = x := by rw [h_mul_comm, h_mul_one]

/-- Every involution `π(π(x)) = x` on `Fin N` defines an orthogonal permutation matrix
    `(U_π)_{i, j} = δ_{i, π(j)}` over `Int`. -/
theorem sek_perm_unitary_orthogonal {N : Nat} (π : Fin N → Fin N)
    (hInv : ∀ x, π (π x) = x) :
    ∀ i j : Fin N,
      finSum (fun k : Fin N =>
        (if i = π k then (1 : Int) else 0) * (if j = π k then (1 : Int) else 0)) =
      if i = j then 1 else 0 := by
  intro i j
  have hrew : (fun k : Fin N =>
      (if i = π k then (1 : Int) else 0) * (if j = π k then (1 : Int) else 0)) =
      (fun k : Fin N => if k = π i then (if i = j then (1 : Int) else 0) else 0) := by
    funext k
    by_cases hk : k = π i
    · subst hk
      rw [hInv i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    · have hne : i ≠ π k := by
        intro heq; apply hk; rw [heq, hInv k]
      simp [hk, hne]
  rw [hrew, finSum_single]

/-- Carry-less multiplication in `F_{2^c}` modulo `modPoly` (with degree `c`, bit `1 <<< c` set). -/
def sek_gf2c_mul (c modPoly : Nat) (a b : Nat) : Nat :=
  let top := 1 <<< c
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | fuel + 1, curA, curB, acc =>
        let acc' := if curB % 2 = 1 then acc ^^^ curA else acc
        let a1 := curA * 2
        let a2 := if a1 >= top then a1 ^^^ modPoly else a1
        go fuel a2 (curB / 2) acc'
  go c a b 0

/-- Square-and-multiply exponentiation in `F_{2^c}` modulo `modPoly`. -/
def sek_gf2c_pow (c modPoly : Nat) (base exp : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | fuel + 1, b, e, acc =>
        if e = 0 then acc
        else
          let acc' := if e % 2 = 1 then sek_gf2c_mul c modPoly acc b else acc
          let b' := sek_gf2c_mul c modPoly b b
          go fuel b' (e / 2) acc'
  go (c + 2) base exp 1

/-- Reversible finite-field inversion `x ↦ x^{2^c - 2}` (with `0 ↦ 0`) in `F_{2^c}`. -/
def sek_gf2c_inv (c modPoly : Nat) (x : Nat) : Nat :=
  if x = 0 then 0 else sek_gf2c_pow c modPoly x (2 ^ c - 2)

/-- `F_8 = F_2[t]/(t^3 + t + 1)` (`modPoly = 11 = 0b1011`). -/
def sek_gf8_mul (a b : Fin 8) : Fin 8 := ⟨sek_gf2c_mul 3 11 a.val b.val % 8, Nat.mod_lt _ (by omega)⟩
def sek_gf8_inv (x : Fin 8) : Fin 8 := ⟨sek_gf2c_inv 3 11 x.val % 8, Nat.mod_lt _ (by omega)⟩

/-- `F_{16} = F_2[t]/(t^4 + t + 1)` (`modPoly = 19 = 0b10011`). -/
def sek_gf16_mul (a b : Fin 16) : Fin 16 := ⟨sek_gf2c_mul 4 19 a.val b.val % 16, Nat.mod_lt _ (by omega)⟩
def sek_gf16_inv (x : Fin 16) : Fin 16 := ⟨sek_gf2c_inv 4 19 x.val % 16, Nat.mod_lt _ (by omega)⟩

/-- Trace `Tr_{F_{16}/F_2}(x) = x + x^2 + x^4 + x^8 ∈ F_2`. -/
def sek_gf16_trace (x : Fin 16) : Bool :=
  let x2 := sek_gf16_mul x x
  let x4 := sek_gf16_mul x2 x2
  let x8 := sek_gf16_mul x4 x4
  ((x.val ^^^ x2.val ^^^ x4.val ^^^ x8.val) % 2) == 1

/-- **Certified `F_{2^c}` Inversion Bijection on `F_8` (`c = 3`) and `F_{16}` (`c = 4`)**:
    `x ↦ x^{2^c - 2}` (with `0 ↦ 0`) is a strict multiplicative inverse on nonzero elements
    and an exact involution (`inv (inv x) = x`) on the entire field. -/
theorem sek_gf2c_pow_inv_bijection :
    (∀ x : Fin 8, sek_gf8_inv (sek_gf8_inv x) = x) ∧
    (∀ x : Fin 8, x.val ≠ 0 → sek_gf8_mul x (sek_gf8_inv x) = ⟨1, by omega⟩) ∧
    (∀ x : Fin 16, sek_gf16_inv (sek_gf16_inv x) = x) ∧
    (∀ x : Fin 16, x.val ≠ 0 → sek_gf16_mul x (sek_gf16_inv x) = ⟨1, by omega⟩) := by
  decide

/-- Exact 4-bit inner product on `Fin 16`. -/
def sek_bitDot4 (a b : Fin 16) : Bool :=
  let x := a.val &&& b.val
  let b0 := x % 2
  let b1 := (x / 2) % 2
  let b2 := (x / 4) % 2
  let b3 := (x / 8) % 2
  ((b0 + b1 + b2 + b3) % 2) == 1

/-- Bent quadratic phase `q(x) = (x_0 ∧ x_2) ⊕ (x_1 ∧ x_3)` on `Fin 16`. -/
def sek_bentQuad4 (x : Fin 16) : Bool :=
  let x0 := (x.val % 2) == 1
  let x1 := ((x.val / 2) % 2) == 1
  let x2 := ((x.val / 4) % 2) == 1
  let x3 := ((x.val / 8) % 2) == 1
  xor (x0 && x2) (x1 && x3)

/-- XOR on `Fin 16`. -/
def sek_xor16 (a b : Fin 16) : Fin 16 :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by omega)⟩

/-- Trace dual vector `t_α ∈ Fin 16` satisfying `<t_α, x> = Tr(α · x)` on `F_{16}`. -/
def sek_traceVec16 (α : Fin 16) : Fin 16 :=
  let b0 := if sek_gf16_trace (sek_gf16_mul α ⟨1, by omega⟩) then 1 else 0
  let b1 := if sek_gf16_trace (sek_gf16_mul α ⟨2, by omega⟩) then 2 else 0
  let b2 := if sek_gf16_trace (sek_gf16_mul α ⟨4, by omega⟩) then 4 else 0
  let b3 := if sek_gf16_trace (sek_gf16_mul α ⟨8, by omega⟩) then 8 else 0
  ⟨(b0 + b1 + b2 + b3) % 16, Nat.mod_lt _ (by omega)⟩

/-- Exact integer-scaled base Kloosterman matrix `16 · (H^{⊗4} U_inv H^{⊗4})_{u, v}`. -/
def sek_kloosterman16_base (u v : Fin 16) : Int :=
  finSum (fun x : Fin 16 => bsign (xor (sek_bitDot4 u x) (sek_bitDot4 v (sek_gf16_inv x))))

/-- Exact integer-scaled pure Kloosterman unitary
    `16 · (W_α)_{u, v} = 16 · (H^{⊗4} D_{Tr(α x)} U_inv H^{⊗4})_{u, v}`. -/
def sek_kloosterman16_pure (α u v : Fin 16) : Int :=
  finSum (fun x : Fin 16 =>
    bsign (xor (xor (sek_bitDot4 u x) (sek_gf16_trace (sek_gf16_mul α x)))
               (sek_bitDot4 v (sek_gf16_inv x))))

/-- Exact integer-scaled bent-modulated Kloosterman unitary
    `16 · (W_bent)_{u, v} = 16 · (H^{⊗4} D_q U_inv H^{⊗4})_{u, v}`. -/
def sek_kloosterman16_bent (u v : Fin 16) : Int :=
  finSum (fun x : Fin 16 =>
    bsign (xor (xor (sek_bitDot4 u x) (sek_bentQuad4 x))
               (sek_bitDot4 v (sek_gf16_inv x))))

/-- Precomputed `O(1)` lookup table for `4 · (H^{⊗4} U_inv H^{⊗4})_{u, v}`
    (i.e. `sek_kloosterman16_base u v / 4`). -/
def sek_k16_base4_tab (u v : Fin 16) : Int :=
  match u.val with
  | 0 => match v.val with | 0 => 4 | _ => 0
  | 1 => match v.val with | 0 => 0 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => -1 | 8 => -1 | 9 => 0 | 10 => -1 | 11 => 2 | 12 => 1 | 13 => 0 | 14 => 1 | _ => 2
  | 2 => match v.val with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 1 | 6 => -1 | 7 => -1 | 8 => 0 | 9 => 2 | 10 => 2 | 11 => 0 | 12 => 1 | 13 => -1 | 14 => 1 | _ => -1
  | 3 => match v.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 2 | 6 => 1 | 7 => 2 | 8 => -1 | 9 => 0 | 10 => 1 | 11 => 0 | 12 => 0 | 13 => -1 | 14 => 0 | _ => 1
  | 4 => match v.val with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 1 | 7 => -1 | 8 => 0 | 9 => 0 | 10 => 1 | 11 => -1 | 12 => 2 | 13 => 2 | 14 => -1 | _ => 1
  | 5 => match v.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => -1 | 6 => 1 | 7 => 0 | 8 => -1 | 9 => 2 | 10 => 0 | 11 => -1 | 12 => -1 | 13 => 0 | 14 => 0 | _ => 1
  | 6 => match v.val with | 0 => 0 | 1 => 0 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 0 | 8 => 2 | 9 => 0 | 10 => -1 | 11 => -1 | 12 => 1 | 13 => -1 | 14 => 0 | _ => 0
  | 7 => match v.val with | 0 => 0 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 1 | 9 => 0 | 10 => 2 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => -1 | _ => 0
  | 8 => match v.val with | 0 => 0 | 1 => -1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => -1 | 6 => 2 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 2 | _ => -1
  | 9 => match v.val with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 2 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 1 | 10 => -1 | 11 => 1 | 12 => -1 | 13 => 1 | 14 => -1 | _ => -1
  | 10 => match v.val with | 0 => 0 | 1 => -1 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => -1 | 7 => 2 | 8 => 0 | 9 => -1 | 10 => 0 | 11 => -1 | 12 => 1 | 13 => 0 | 14 => 1 | _ => 0
  | 11 => match v.val with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => -1 | 5 => -1 | 6 => -1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => -1 | 11 => 1 | 12 => 2 | 13 => 0 | 14 => 0 | _ => 0
  | 12 => match v.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 2 | 5 => -1 | 6 => 1 | 7 => 0 | 8 => 0 | 9 => -1 | 10 => 1 | 11 => 2 | 12 => 0 | 13 => -1 | 14 => -1 | _ => 0
  | 13 => match v.val with | 0 => 0 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 2 | 5 => 0 | 6 => -1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 0 | 11 => 0 | 12 => -1 | 13 => 1 | 14 => 0 | _ => 2
  | 14 => match v.val with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => 0 | 6 => 0 | 7 => -1 | 8 => 2 | 9 => -1 | 10 => 1 | 11 => 0 | 12 => -1 | 13 => 0 | 14 => 2 | _ => 1
  | _ => match v.val with | 0 => 0 | 1 => 2 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 0 | 7 => 0 | 8 => -1 | 9 => -1 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 2 | 14 => 1 | _ => -1

/-- Precomputed `O(1)` lookup table for `4 · (W_bent)_{u, v}`
    (i.e. `sek_kloosterman16_bent u v / 4`). -/
def sek_k16_bent4_tab (u v : Fin 16) : Int :=
  match u.val with
  | 0 => match v.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => -1 | 8 => -1 | 9 => 0 | 10 => 0 | 11 => 1 | 12 => 1 | 13 => 0 | 14 => 0 | _ => -1
  | 1 => match v.val with | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0 | 4 => -1 | 5 => 1 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 2 | 10 => 1 | 11 => 1 | 12 => -2 | 13 => 0 | 14 => 1 | _ => 1
  | 2 => match v.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 1 | 6 => -1 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 0 | 11 => -1 | 12 => 2 | 13 => -1 | 14 => 1 | _ => 2
  | 3 => match v.val with | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => -1 | 7 => 1 | 8 => -2 | 9 => 0 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => -1 | 14 => 0 | _ => 0
  | 4 => match v.val with | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => -2 | 6 => 1 | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 1 | 11 => 0 | 12 => 1 | 13 => 0 | 14 => -1 | _ => 0
  | 5 => match v.val with | 0 => -1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => -2 | _ => 2
  | 6 => match v.val with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => -1 | 8 => 1 | 9 => 0 | 10 => 1 | 11 => -2 | 12 => 0 | 13 => 1 | 14 => 0 | _ => -1
  | 7 => match v.val with | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => -2 | 5 => 0 | 6 => 2 | 7 => 0 | 8 => 0 | 9 => 0 | 10 => 0 | 11 => 0 | 12 => 1 | 13 => 1 | 14 => 1 | _ => 1
  | 8 => match v.val with | 0 => 1 | 1 => -1 | 2 => 2 | 3 => 0 | 4 => -1 | 5 => -1 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => -1 | 10 => 0 | 11 => 2 | 12 => 1 | 13 => 1 | 14 => 0 | _ => 0
  | 9 => match v.val with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1 | 10 => -3 | 11 => 0 | 12 => 0 | 13 => 1 | 14 => 1 | _ => 0
  | 10 => match v.val with | 0 => -1 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 0 | 11 => 0 | 12 => 0 | 13 => -2 | 14 => 1 | _ => -1
  | 11 => match v.val with | 0 => -1 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 1 | 6 => -1 | 7 => 2 | 8 => 0 | 9 => 1 | 10 => 1 | 11 => 0 | 12 => 1 | 13 => 2 | 14 => 0 | _ => -1
  | 12 => match v.val with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | 6 => 1 | 7 => 1 | 8 => -1 | 9 => -1 | 10 => 1 | 11 => -1 | 12 => -1 | 13 => 1 | 14 => 1 | _ => 1
  | 13 => match v.val with | 0 => -1 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => -1 | 7 => -2 | 8 => 0 | 9 => 1 | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 0 | _ => 1
  | 14 => match v.val with | 0 => -1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 0 | 7 => 0 | 8 => 1 | 9 => -1 | 10 => 1 | 11 => 1 | 12 => 0 | 13 => 0 | 14 => 2 | _ => 0
  | _ => match v.val with | 0 => 1 | 1 => 2 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1 | 8 => 2 | 9 => -1 | 10 => 0 | 11 => 1 | 12 => -1 | 13 => 0 | 14 => -1 | _ => 0

theorem sek_kloosterman16_base_eq_tab :
    ∀ u v : Fin 16, sek_kloosterman16_base u v = 4 * sek_k16_base4_tab u v := by
  decide

theorem sek_kloosterman16_bent_eq_tab :
    ∀ u v : Fin 16, sek_kloosterman16_bent u v = 4 * sek_k16_bent4_tab u v := by
  decide

theorem sek_kloosterman16_pure_eq_shift :
    ∀ α u v : Fin 16,
      sek_kloosterman16_pure α u v = sek_kloosterman16_base (sek_xor16 u (sek_traceVec16 α)) v := by
  have htr : ∀ α x : Fin 16,
      sek_gf16_trace (sek_gf16_mul α x) = sek_bitDot4 (sek_traceVec16 α) x := by decide
  have hxor : ∀ a b x : Fin 16,
      xor (sek_bitDot4 a x) (sek_bitDot4 b x) = sek_bitDot4 (sek_xor16 a b) x := by decide
  intro α u v
  unfold sek_kloosterman16_pure sek_kloosterman16_base
  apply finSum_congr; intro x
  rw [htr α x, hxor u (sek_traceVec16 α) x]

/-- Exact orthogonality of `W_base` and `W_bent` on `c = 4` (`(4 W)(4 W)^T = 16 I_{16}`),
    together with the exact Weil entry bound `|16 (W_α)_{u, v}| ≤ 8 = 2 · √16` for every
    off-spike pair `(u, v) ≠ (t_α, 0)`. -/
theorem sek_kloosterman16_pure_weil_bound :
    (∀ i j : Fin 16,
      finSum (fun k : Fin 16 => sek_k16_base4_tab i k * sek_k16_base4_tab j k) =
        if i = j then 16 else 0) ∧
    (∀ i j : Fin 16,
      finSum (fun k : Fin 16 => sek_k16_bent4_tab i k * sek_k16_bent4_tab j k) =
        if i = j then 16 else 0) ∧
    (∀ α u v : Fin 16,
      (u ≠ sek_traceVec16 α ∨ v.val ≠ 0) →
      w3ef_abs (sek_kloosterman16_pure α u v) ≤ 8) := by
  have h1 : ∀ i j : Fin 16,
      finSum (fun k : Fin 16 => sek_k16_base4_tab i k * sek_k16_base4_tab j k) =
        if i = j then 16 else 0 := by decide
  have h2 : ∀ i j : Fin 16,
      finSum (fun k : Fin 16 => sek_k16_bent4_tab i k * sek_k16_bent4_tab j k) =
        if i = j then 16 else 0 := by decide
  have hbase_weil : ∀ u v : Fin 16, (u.val ≠ 0 ∨ v.val ≠ 0) →
      w3ef_abs (sek_k16_base4_tab u v) ≤ 2 := by decide
  refine ⟨h1, h2, ?_⟩
  intro α u v hne
  rw [sek_kloosterman16_pure_eq_shift, sek_kloosterman16_base_eq_tab, w3ef_abs_mul]
  have h4 : w3ef_abs 4 = 4 := rfl
  rw [h4]
  have hne' : (sek_xor16 u (sek_traceVec16 α)).val ≠ 0 ∨ v.val ≠ 0 := by
    cases hne with
    | inl hu =>
        left
        have hnz : ∀ a b : Fin 16, a ≠ b → (sek_xor16 a b).val ≠ 0 := by decide
        exact hnz u (sek_traceVec16 α) hu
    | inr hv => exact Or.inr hv
  have hb := hbase_weil (sek_xor16 u (sek_traceVec16 α)) v hne'
  omega

/-- Exact unscaled 4-variable integer quadratic form `v^T M v` for symmetric `M : Fin 4 → Fin 4 → Int`. -/
def sek_quad4 (M : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) : Int :=
  finSum (fun i : Fin 4 => finSum (fun j : Fin 4 => v i * M i j * v j))

/-- Unscaled integer Sylvester / Lagrange square-completion positivity certificate for a
    `4 × 4` symmetric integer matrix `M`. -/
def sek_sylvester4_pos (M : Fin 4 → Fin 4 → Int) : Bool :=
  let m00 := M 0 0; let m01 := M 0 1; let m02 := M 0 2; let m03 := M 0 3
  let m11 := M 1 1; let m12 := M 1 2; let m13 := M 1 3
  let m22 := M 2 2; let m23 := M 2 3; let m33 := M 3 3
  let p0 := m00
  let q11 := p0 * m11 - m01 * m01
  let q12 := p0 * m12 - m01 * m02
  let q13 := p0 * m13 - m01 * m03
  let q22 := p0 * m22 - m02 * m02
  let q23 := p0 * m23 - m02 * m03
  let q33 := p0 * m33 - m03 * m03
  let p1 := q11
  let r22 := p1 * q22 - q12 * q12
  let r23 := p1 * q23 - q12 * q13
  let r33 := p1 * q33 - q13 * q13
  let p2 := r22
  let p3 := p2 * r33 - r23 * r23
  decide (0 < p0) && decide (0 < p1) && decide (0 < p2) && decide (0 < p3)

/-- Constructive Sylvester-Lagrange theorem: if `M` is symmetric and `sek_sylvester4_pos M = true`,
    then `0 ≤ v^T M v` for every integer vector `v : Fin 4 → Int`. -/
theorem sek_quad4_nonneg_of_sylvester {M : Fin 4 → Fin 4 → Int}
    (hsymm : ∀ i j, M i j = M j i)
    (hpos : sek_sylvester4_pos M = true) (v : Fin 4 → Int) :
    0 ≤ sek_quad4 M v := by
  unfold sek_sylvester4_pos at hpos
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
  obtain ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩ := hpos
  let m00 := M 0 0; let m01 := M 0 1; let m02 := M 0 2; let m03 := M 0 3
  let m11 := M 1 1; let m12 := M 1 2; let m13 := M 1 3
  let m22 := M 2 2; let m23 := M 2 3; let m33 := M 3 3
  let q11 := m00 * m11 - m01 * m01
  let q12 := m00 * m12 - m01 * m02
  let q13 := m00 * m13 - m01 * m03
  let q22 := m00 * m22 - m02 * m02
  let q23 := m00 * m23 - m02 * m03
  let q33 := m00 * m33 - m03 * m03
  let r22 := q11 * q22 - q12 * q12
  let r23 := q11 * q23 - q12 * q13
  let r33 := q11 * q33 - q13 * q13
  let p3 := r22 * r33 - r23 * r23
  have hm00_pos : 0 < m00 := hp0
  have hq11_pos : 0 < q11 := hp1
  have hr22_pos : 0 < r22 := hp2
  have hp3_pos : 0 < p3 := hp3
  let v0 := v 0; let v1 := v 1; let v2 := v 2; let v3 := v 3
  let L0 := m00 * v0 + m01 * v1 + m02 * v2 + m03 * v3
  let Q1 := q11 * v1 * v1 + 2 * q12 * v1 * v2 + 2 * q13 * v1 * v3 +
            q22 * v2 * v2 + 2 * q23 * v2 * v3 + q33 * v3 * v3
  let L1 := q11 * v1 + q12 * v2 + q13 * v3
  let Q2 := r22 * v2 * v2 + 2 * r23 * v2 * v3 + r33 * v3 * v3
  let L2 := r22 * v2 + r23 * v3
  have hQ_expand : sek_quad4 M v =
      m00 * v0 * v0 + 2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m03 * v0 * v3 +
      m11 * v1 * v1 + 2 * m12 * v1 * v2 + 2 * m13 * v1 * v3 +
      m22 * v2 * v2 + 2 * m23 * v2 * v3 + m33 * v3 * v3 := by
    have h10 : M 1 0 = M 0 1 := hsymm 1 0
    have h20 : M 2 0 = M 0 2 := hsymm 2 0
    have h30 : M 3 0 = M 0 3 := hsymm 3 0
    have h21 : M 2 1 = M 1 2 := hsymm 2 1
    have h31 : M 3 1 = M 1 3 := hsymm 3 1
    have h32 : M 3 2 = M 2 3 := hsymm 3 2
    unfold sek_quad4
    simp only [finSum, Fin.castSucc, Fin.last]
    change (((0 + (0 + v 0 * M 0 0 * v 0 + v 0 * M 0 1 * v 1 + v 0 * M 0 2 * v 2 + v 0 * M 0 3 * v 3)) +
            (0 + v 1 * M 1 0 * v 0 + v 1 * M 1 1 * v 1 + v 1 * M 1 2 * v 2 + v 1 * M 1 3 * v 3)) +
            (0 + v 2 * M 2 0 * v 0 + v 2 * M 2 1 * v 1 + v 2 * M 2 2 * v 2 + v 2 * M 2 3 * v 3)) +
            (0 + v 3 * M 3 0 * v 0 + v 3 * M 3 1 * v 1 + v 3 * M 3 2 * v 2 + v 3 * M 3 3 * v 3) = _
    rw [h10, h20, h30, h21, h31, h32]
    dsimp only [m00, m01, m02, m03, m11, m12, m13, m22, m23, m33, v0, v1, v2, v3]
    poly_ring_r
  have hstep1 : m00 * sek_quad4 M v = L0 * L0 + Q1 := by
    rw [hQ_expand]
    dsimp only [L0, Q1, q11, q12, q13, q22, q23, q33]
    poly_ring_r
  have hstep2 : q11 * Q1 = L1 * L1 + Q2 := by
    dsimp only [L1, Q1, Q2, r22, r23, r33]
    poly_ring_r
  have hstep3 : r22 * Q2 = L2 * L2 + p3 * (v3 * v3) := by
    dsimp only [L2, Q2, p3]
    poly_ring_r
  have hQ2_nn : 0 ≤ Q2 := by
    have hrhs : 0 ≤ L2 * L2 + p3 * (v3 * v3) := by
      have h1 := sek_int_mul_self_nonneg L2
      have h2 := Int.mul_nonneg (show 0 ≤ p3 by omega) (sek_int_mul_self_nonneg v3)
      omega
    have hmul : 0 ≤ r22 * Q2 := by rw [hstep3]; exact hrhs
    by_cases h : 0 ≤ Q2
    · exact h
    · have hneg := Int.mul_pos hr22_pos (show 0 < -Q2 by omega)
      rw [Int.mul_neg] at hneg; omega
  have hQ1_nn : 0 ≤ Q1 := by
    have hrhs : 0 ≤ L1 * L1 + Q2 := by
      have h1 := sek_int_mul_self_nonneg L1
      omega
    have hmul : 0 ≤ q11 * Q1 := by rw [hstep2]; exact hrhs
    by_cases h : 0 ≤ Q1
    · exact h
    · have hneg := Int.mul_pos hq11_pos (show 0 < -Q1 by omega)
      rw [Int.mul_neg] at hneg; omega
  have hQ0_mul : 0 ≤ m00 * sek_quad4 M v := by
    rw [hstep1]
    have h1 := sek_int_mul_self_nonneg L0
    omega
  by_cases h : 0 ≤ sek_quad4 M v
  · exact h
  · have hneg := Int.mul_pos hm00_pos (show 0 < -sek_quad4 M v by omega)
    rw [Int.mul_neg] at hneg; omega

/-- Squared Euclidean norm on `Fin 4 → Int`. -/
def sek_normSq4 (w : Fin 4 → Int) : Int :=
  finSum (fun i : Fin 4 => w i * w i)

/-- Principal `4 × 4` submatrix action `(Π_B W Π_B) w` for `B : Fin 4 → Fin 16`. -/
def sek_subMatVec4 (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16)
    (w : Fin 4 → Int) (i : Fin 4) : Int :=
  finSum (fun j : Fin 4 => W (B i) (B j) * w j)

/-- Gram matrix `G(W, B)_{j, l} = ∑_{i : Fin 4} W(B i, B j) · W(B i, B l)`. -/
def sek_subGram4 (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16) : Fin 4 → Fin 4 → Int :=
  fun j l => finSum (fun i : Fin 4 => W (B i) (B j) * W (B i) (B l))

/-- Exact identity `‖(Π_B W Π_B) w‖_2^2 = w^T G(W, B) w`. -/
theorem sek_normSq4_subMatVec4 (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16)
    (w : Fin 4 → Int) :
    sek_normSq4 (sek_subMatVec4 W B w) = sek_quad4 (sek_subGram4 W B) w := by
  unfold sek_normSq4 sek_subMatVec4 sek_quad4 sek_subGram4
  simp only [finSum, Fin.castSucc, Fin.last]
  poly_ring_r

/-- Exact scaled Gram deficit matrix `num · I_4 - den · G(W, B)`. -/
def sek_deficitMat4 (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16)
    (num den : Int) : Fin 4 → Fin 4 → Int :=
  fun i j => (if i.val == j.val then num else 0) - den * sek_subGram4 W B i j

theorem sek_deficitMat4_symm (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16)
    (num den : Int) (i j : Fin 4) :
    sek_deficitMat4 W B num den i j = sek_deficitMat4 W B num den j i := by
  unfold sek_deficitMat4 sek_subGram4
  have h1 : ∀ a b : Fin 4, (a.val == b.val) = (b.val == a.val) := by decide
  have h2 : finSum (fun k : Fin 4 => W (B k) (B i) * W (B k) (B j)) =
      finSum (fun k : Fin 4 => W (B k) (B j) * W (B k) (B i)) := by
    apply finSum_congr; intro k; exact mul_comm _ _
  rw [h1 i j, h2]

/-- If `sek_sylvester4_pos (sek_deficitMat4 W B num den) = true`, then
    `den · ‖(Π_B W Π_B) w‖_2^2 ≤ num · ‖w‖_2^2` for every `w : Fin 4 → Int`. -/
theorem sek_submat_bound_of_sylvester (W : Fin 16 → Fin 16 → Int) (B : Fin 4 → Fin 16)
    (num den : Int)
    (hpos : sek_sylvester4_pos (sek_deficitMat4 W B num den) = true) (w : Fin 4 → Int) :
    den * sek_normSq4 (sek_subMatVec4 W B w) ≤ num * sek_normSq4 w := by
  have hq := sek_quad4_nonneg_of_sylvester (sek_deficitMat4_symm W B num den) hpos w
  have hdiff : sek_quad4 (sek_deficitMat4 W B num den) w =
      num * sek_normSq4 w - den * sek_normSq4 (sek_subMatVec4 W B w) := by
    rw [sek_normSq4_subMatVec4]
    unfold sek_quad4 sek_deficitMat4 sek_normSq4
    simp only [finSum, Fin.castSucc, Fin.last, Fin.val_mk]
    let g := sek_subGram4 W B
    change (((0 + (0 + w 0 * (num - den * g 0 0) * w 0 +
                       w 0 * (0 - den * g 0 1) * w 1 +
                       w 0 * (0 - den * g 0 2) * w 2 +
                       w 0 * (0 - den * g 0 3) * w 3)) +
            (0 + w 1 * (0 - den * g 1 0) * w 0 +
                 w 1 * (num - den * g 1 1) * w 1 +
                 w 1 * (0 - den * g 1 2) * w 2 +
                 w 1 * (0 - den * g 1 3) * w 3)) +
            (0 + w 2 * (0 - den * g 2 0) * w 0 +
                 w 2 * (0 - den * g 2 1) * w 1 +
                 w 2 * (num - den * g 2 2) * w 2 +
                 w 2 * (0 - den * g 2 3) * w 3)) +
            (0 + w 3 * (0 - den * g 3 0) * w 0 +
                 w 3 * (0 - den * g 3 1) * w 1 +
                 w 3 * (0 - den * g 3 2) * w 2 +
                 w 3 * (num - den * g 3 3) * w 3) =
      num * (0 + w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) -
      den * ((((0 + (0 + w 0 * g 0 0 * w 0 + w 0 * g 0 1 * w 1 + w 0 * g 0 2 * w 2 + w 0 * g 0 3 * w 3)) +
               (0 + w 1 * g 1 0 * w 0 + w 1 * g 1 1 * w 1 + w 1 * g 1 2 * w 2 + w 1 * g 1 3 * w 3)) +
               (0 + w 2 * g 2 0 * w 0 + w 2 * g 2 1 * w 1 + w 2 * g 2 2 * w 2 + w 2 * g 2 3 * w 3)) +
               (0 + w 3 * g 3 0 * w 0 + w 3 * g 3 1 * w 1 + w 3 * g 3 2 * w 2 + w 3 * g 3 3 * w 3))
    poly_ring_r
  rw [hdiff] at hq
  exact Int.le_of_sub_nonneg hq

/-- Reindexing `B` by a bijection `π : Fin 4 → Fin 4` preserves `‖(Π_B W Π_B) w‖_2^2 ≤ (num/den) ‖w‖_2^2`. -/
theorem sek_submat_bound_of_perm (W : Fin 16 → Fin 16 → Int)
    (B1 B2 : Fin 4 → Fin 16) (π πInv : Fin 4 → Fin 4)
    (hL : ∀ i, πInv (π i) = i) (hR : ∀ j, π (πInv j) = j)
    (hB : ∀ i, B1 i = B2 (π i))
    (num den : Int)
    (hbound : ∀ w : Fin 4 → Int,
      den * sek_normSq4 (sek_subMatVec4 W B2 w) ≤ num * sek_normSq4 w) :
    ∀ w : Fin 4 → Int,
      den * sek_normSq4 (sek_subMatVec4 W B1 w) ≤ num * sek_normSq4 w := by
  have hfinSum_bij : ∀ (g : Fin 4 → Int),
      finSum (fun i : Fin 4 => g (π i)) = finSum g := by
    intro g
    have h1 : finSum (fun i : Fin 4 => g (π i)) =
        finSum (fun i : Fin 4 => finSum (fun j : Fin 4 => if j = π i then g j else 0)) := by
      apply finSum_congr; intro i
      have hpt : (fun j : Fin 4 => if j = π i then g j else 0) =
          (fun j : Fin 4 => if j = π i then g (π i) else 0) := by
        funext j
        by_cases hj : j = π i
        · subst hj; rfl
        · simp only [hj, ↓reduceIte]
      rw [hpt, finSum_single]
    rw [h1, finSum_comm]
    apply finSum_congr; intro j
    have h2 : (fun i : Fin 4 => if j = π i then g j else 0) =
        (fun i : Fin 4 => if i = πInv j then g j else 0) := by
      funext i
      by_cases hi : i = πInv j
      · subst hi
        simp only [hR j, ↓reduceIte]
      · have hne : j ≠ π i := by intro heq; apply hi; rw [heq, hL i]
        simp only [hi, hne, ↓reduceIte]
    rw [h2, finSum_single]
  intro w
  let w' : Fin 4 → Int := fun j => w (πInv j)
  have hnorm_w : sek_normSq4 w = sek_normSq4 w' := by
    unfold sek_normSq4
    have hc : (fun i : Fin 4 => w i * w i) = (fun i : Fin 4 => w' (π i) * w' (π i)) := by
      funext i; dsimp only [w']; rw [hL i]
    rw [hc]
    exact hfinSum_bij (fun j => w' j * w' j)
  have hmv : ∀ i : Fin 4, sek_subMatVec4 W B1 w i = sek_subMatVec4 W B2 w' (π i) := by
    intro i
    unfold sek_subMatVec4
    rw [hB i]
    have hc : (fun j : Fin 4 => W (B2 (π i)) (B1 j) * w j) =
        (fun j : Fin 4 => W (B2 (π i)) (B2 (π j)) * w' (π j)) := by
      funext j; dsimp only [w']; rw [hB j, hL j]
    rw [hc]
    exact hfinSum_bij (fun l => W (B2 (π i)) (B2 l) * w' l)
  have hnorm_mv : sek_normSq4 (sek_subMatVec4 W B1 w) = sek_normSq4 (sek_subMatVec4 W B2 w') := by
    unfold sek_normSq4
    have hc : (fun i : Fin 4 => sek_subMatVec4 W B1 w i * sek_subMatVec4 W B1 w i) =
        (fun i : Fin 4 => sek_subMatVec4 W B2 w' (π i) * sek_subMatVec4 W B2 w' (π i)) := by
      funext i; rw [hmv i]
    rw [hc]
    exact hfinSum_bij (fun j => sek_subMatVec4 W B2 w' j * sek_subMatVec4 W B2 w' j)
  rw [hnorm_mv, hnorm_w]
  exact hbound w'

/-- Affine 2-plane in `F_2^4` spanned by basepoint `a` and distinct nonzero directions `u, v`. -/
def sek_aff2Plane (a u v : Fin 16) : Fin 4 → Fin 16
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => sek_xor16 a u
  | ⟨2, _⟩ => sek_xor16 a v
  | ⟨3, _⟩ => sek_xor16 (sek_xor16 a u) v

/-- Canonical strictly ascending affine 2-plane predicate (selects exactly the 140 distinct
    affine 2-planes in `F_2^4`). -/
def sek_isCanonAff2 (a u v : Fin 16) : Bool :=
  let b0 := a.val
  let b1 := (sek_xor16 a u).val
  let b2 := (sek_xor16 a v).val
  let b3 := (sek_xor16 (sek_xor16 a u) v).val
  decide (b0 < b1) && decide (b1 < b2) && decide (b2 < b3)

/-- Exact canonicalization of any affine 2-plane `(a, u, v)` (`u ≠ 0, v ≠ 0, u ≠ v`):
    returns a canonical triple `(a', u', v')` sorted in strictly ascending order. -/
def sek_canonAff2Triple (a u v : Fin 16) : Fin 16 × Fin 16 × Fin 16 :=
  let p0 := a
  let p1 := sek_xor16 a u
  let p2 := sek_xor16 a v
  let p3 := sek_xor16 (sek_xor16 a u) v
  let swap (x y : Fin 16) : Fin 16 × Fin 16 := if x.val ≤ y.val then (x, y) else (y, x)
  let (s0, s1) := swap p0 p1
  let (s2, s3) := swap p2 p3
  let (t0, t2) := swap s0 s2
  let (t1, _t3) := swap s1 s3
  let (r1, r2) := swap t1 t2
  (t0, sek_xor16 t0 r1, sek_xor16 t0 r2)

/-- Locate `x` inside `B : Fin 4 → Fin 16`. -/
def sek_findIdx4 (B : Fin 4 → Fin 16) (x : Fin 16) : Fin 4 :=
  if B 0 = x then 0
  else if B 1 = x then 1
  else if B 2 = x then 2
  else 3

/-- Algebraic XOR identities on `Fin 16`. -/
theorem sek_xor16_comm (x y : Fin 16) : sek_xor16 x y = sek_xor16 y x := by
  ext; unfold sek_xor16; simp [Nat.xor_comm]

theorem sek_xor16_self (x : Fin 16) : sek_xor16 x x = ⟨0, by omega⟩ := by
  ext; unfold sek_xor16; simp [Nat.xor_self]

theorem sek_xor16_zero_left (x : Fin 16) : sek_xor16 ⟨0, by omega⟩ x = x := by
  ext; unfold sek_xor16; simp [Nat.zero_xor, Nat.mod_eq_of_lt x.isLt]

theorem sek_xor16_zero_right (x : Fin 16) : sek_xor16 x ⟨0, by omega⟩ = x := by
  rw [sek_xor16_comm, sek_xor16_zero_left]

theorem sek_xor16_assoc (x y z : Fin 16) :
    sek_xor16 (sek_xor16 x y) z = sek_xor16 x (sek_xor16 y z) := by
  have hlt : ∀ a b : Fin 16, a.val ^^^ b.val < 16 := by
    intro a b
    exact Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt
  ext; unfold sek_xor16
  dsimp only
  rw [Nat.mod_eq_of_lt (hlt x y), Nat.mod_eq_of_lt (hlt y z), Nat.xor_assoc]

theorem sek_xor16_cancel_left (x y : Fin 16) : sek_xor16 x (sek_xor16 x y) = y := by
  rw [← sek_xor16_assoc, sek_xor16_self, sek_xor16_zero_left]

/-- Pairwise distinctness, zero-XOR sum, and membership invariant for 4-element sorting. -/
def sek_quadInv (p0 p1 p2 p3 a b c d : Fin 16) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  sek_xor16 (sek_xor16 a b) (sek_xor16 c d) = ⟨0, by omega⟩ ∧
  (∀ z, (z = p0 ∨ z = p1 ∨ z = p2 ∨ z = p3) ↔ (z = a ∨ z = b ∨ z = c ∨ z = d))

private theorem sek_quadInv_swap01 {p0 p1 p2 p3 a b c d : Fin 16}
    (h : sek_quadInv p0 p1 p2 p3 a b c d) : sek_quadInv p0 p1 p2 p3 b a c d := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxor, hmem⟩ := h
  refine ⟨hab.symm, hbc, hbd, hac, had, hcd, ?_, ?_⟩
  · rw [sek_xor16_comm b a]; exact hxor
  · intro z; rw [hmem z]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem sek_quadInv_swap23 {p0 p1 p2 p3 a b c d : Fin 16}
    (h : sek_quadInv p0 p1 p2 p3 a b c d) : sek_quadInv p0 p1 p2 p3 a b d c := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxor, hmem⟩ := h
  refine ⟨hab, had, hac, hbd, hbc, hcd.symm, ?_, ?_⟩
  · rw [sek_xor16_comm d c]; exact hxor
  · intro z; rw [hmem z]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem sek_quadInv_swap12 {p0 p1 p2 p3 a b c d : Fin 16}
    (h : sek_quadInv p0 p1 p2 p3 a b c d) : sek_quadInv p0 p1 p2 p3 a c b d := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxor, hmem⟩ := h
  refine ⟨hac, hab, had, hbc.symm, hcd, hbd, ?_, ?_⟩
  · have hmid : sek_xor16 (sek_xor16 a c) (sek_xor16 b d) =
        sek_xor16 (sek_xor16 a b) (sek_xor16 c d) := by
      rw [sek_xor16_assoc, ← sek_xor16_assoc c b d, sek_xor16_comm c b,
          sek_xor16_assoc b c d, ← sek_xor16_assoc]
    rw [hmid]; exact hxor
  · intro z; rw [hmem z]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

private theorem sek_quadInv_swap02 {p0 p1 p2 p3 a b c d : Fin 16}
    (h : sek_quadInv p0 p1 p2 p3 a b c d) : sek_quadInv p0 p1 p2 p3 c b a d :=
  sek_quadInv_swap01 (sek_quadInv_swap12 (sek_quadInv_swap01 h))

private theorem sek_quadInv_swap13 {p0 p1 p2 p3 a b c d : Fin 16}
    (h : sek_quadInv p0 p1 p2 p3 a b c d) : sek_quadInv p0 p1 p2 p3 a d c b :=
  sek_quadInv_swap23 (sek_quadInv_swap12 (sek_quadInv_swap23 h))

/-- Exact 4-element sorting-network invariant: sorting four pairwise-distinct elements
    `(p0, p1, p2, p3)` of `Fin 16` with `p0 ⊕ p1 ⊕ p2 ⊕ p3 = 0` yields strictly ascending
    `(b0, b1, b2, b3)` with `b0 ⊕ b1 ⊕ b2 = b3` and exact bijection `sek_findIdx4`. -/
theorem sek_canonAff2_spec :
    ∀ a u v : Fin 16, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      let (a', u', v') := sek_canonAff2Triple a u v
      let B1 := sek_aff2Plane a u v
      let B2 := sek_aff2Plane a' u' v'
      let π := fun i => sek_findIdx4 B2 (B1 i)
      let πInv := fun j => sek_findIdx4 B1 (B2 j)
      sek_isCanonAff2 a' u' v' = true ∧
      (∀ i : Fin 4, πInv (π i) = i) ∧
      (∀ j : Fin 4, π (πInv j) = j) ∧
      (∀ i : Fin 4, B1 i = B2 (π i)) := by
  intro a u v hu hv huv
  let p0 := a
  let p1 := sek_xor16 a u
  let p2 := sek_xor16 a v
  let p3 := sek_xor16 (sek_xor16 a u) v
  have hneq_of_xor : ∀ x y : Fin 16, y.val ≠ 0 → x ≠ sek_xor16 x y := by
    intro x y hy heq
    have h0 := congrArg (sek_xor16 x) heq
    rw [sek_xor16_self, sek_xor16_cancel_left] at h0
    exact hy (congrArg Fin.val h0.symm)
  have hp01 : p0 ≠ p1 := hneq_of_xor a u hu
  have hp02 : p0 ≠ p2 := hneq_of_xor a v hv
  have huv_xor : (sek_xor16 u v).val ≠ 0 := by
    intro h0
    have hxy : sek_xor16 u v = ⟨0, by omega⟩ := Fin.ext h0
    have h1 := congrArg (sek_xor16 u) hxy
    rw [sek_xor16_cancel_left, sek_xor16_zero_right] at h1
    exact huv h1.symm
  have hp03 : p0 ≠ p3 := by
    dsimp only [p0, p3]; rw [sek_xor16_assoc]; exact hneq_of_xor a (sek_xor16 u v) huv_xor
  have hp12 : p1 ≠ p2 := by
    intro heq
    have h1 := congrArg (sek_xor16 a) heq
    dsimp only [p1, p2] at h1
    rw [sek_xor16_cancel_left, sek_xor16_cancel_left] at h1
    exact huv h1
  have hp13 : p1 ≠ p3 := hneq_of_xor (sek_xor16 a u) v hv
  have hp23 : p2 ≠ p3 := by
    dsimp only [p2, p3]
    rw [sek_xor16_assoc, sek_xor16_comm u v, ← sek_xor16_assoc]
    exact hneq_of_xor (sek_xor16 a v) u hu
  have hxor_all : sek_xor16 (sek_xor16 p0 p1) (sek_xor16 p2 p3) = ⟨0, by omega⟩ := by
    dsimp only [p0, p1, p2, p3]
    rw [sek_xor16_cancel_left, sek_xor16_assoc a u v, sek_xor16_comm u v, ← sek_xor16_assoc a v u,
        sek_xor16_cancel_left, sek_xor16_self]
  have hinv0 : sek_quadInv p0 p1 p2 p3 p0 p1 p2 p3 :=
    ⟨hp01, hp02, hp03, hp12, hp13, hp23, hxor_all, fun _ => Iff.rfl⟩
  -- Follow the 5 sorting-network steps linearly, preserving `sek_quadInv` and order.
  let swap (x y : Fin 16) : Fin 16 × Fin 16 := if x.val ≤ y.val then (x, y) else (y, x)
  let s0 := (swap p0 p1).1; let s1 := (swap p0 p1).2
  let s2 := (swap p2 p3).1; let s3 := (swap p2 p3).2
  let t0 := (swap s0 s2).1; let t2 := (swap s0 s2).2
  let t1 := (swap s1 s3).1; let t3 := (swap s1 s3).2
  let r1 := (swap t1 t2).1; let r2 := (swap t1 t2).2
  have hinv1 : sek_quadInv p0 p1 p2 p3 s0 s1 p2 p3 ∧ s0.val ≤ s1.val := by
    dsimp only [s0, s1, swap]
    by_cases h : p0.val ≤ p1.val
    · simp only [h, ↓reduceIte]; exact ⟨hinv0, trivial⟩
    · simp only [h, ↓reduceIte]; exact ⟨sek_quadInv_swap01 hinv0, by omega⟩
  have hinv2 : sek_quadInv p0 p1 p2 p3 s0 s1 s2 s3 ∧ s0.val ≤ s1.val ∧ s2.val ≤ s3.val := by
    dsimp only [s2, s3, swap]
    by_cases h : p2.val ≤ p3.val
    · simp only [h, ↓reduceIte]; exact ⟨hinv1.1, hinv1.2, trivial⟩
    · simp only [h, ↓reduceIte]; exact ⟨sek_quadInv_swap23 hinv1.1, hinv1.2, by omega⟩
  have hinv3 : sek_quadInv p0 p1 p2 p3 t0 s1 t2 s3 ∧
      t0.val ≤ t2.val ∧ t0.val ≤ s1.val ∧ t0.val ≤ s3.val ∧ t2.val ≤ max s1.val s3.val := by
    dsimp only [t0, t2, swap]
    by_cases h : s0.val ≤ s2.val
    · simp only [h, ↓reduceIte]; exact ⟨hinv2.1, trivial, hinv2.2.1, by omega, by omega⟩
    · simp only [h, ↓reduceIte]; exact ⟨sek_quadInv_swap02 hinv2.1, by omega, by omega, hinv2.2.2, by omega⟩
  have hinv4 : sek_quadInv p0 p1 p2 p3 t0 t1 t2 t3 ∧
      t0.val ≤ t1.val ∧ t0.val ≤ t2.val ∧ t1.val ≤ t3.val ∧ t2.val ≤ t3.val := by
    dsimp only [t1, t3, swap]
    by_cases h : s1.val ≤ s3.val
    · simp only [h, ↓reduceIte]; exact ⟨hinv3.1, hinv3.2.2.1, hinv3.2.1, trivial, by omega⟩
    · simp only [h, ↓reduceIte]; exact ⟨sek_quadInv_swap13 hinv3.1, hinv3.2.2.2.1, hinv3.2.1, by omega, by omega⟩
  have hinv5 : sek_quadInv p0 p1 p2 p3 t0 r1 r2 t3 ∧
      t0.val ≤ r1.val ∧ r1.val ≤ r2.val ∧ r2.val ≤ t3.val := by
    dsimp only [r1, r2, swap]
    by_cases h : t1.val ≤ t2.val
    · simp only [h, ↓reduceIte]; exact ⟨hinv4.1, hinv4.2.1, trivial, hinv4.2.2.2.2⟩
    · simp only [h, ↓reduceIte]; exact ⟨sek_quadInv_swap12 hinv4.1, hinv4.2.2.1, by omega, hinv4.2.2.2.1⟩
  obtain ⟨⟨hr01, _hr02, _hr03, hr12, _hr13, hr23, hxor_out, hmem⟩, hle01, hle12, hle23⟩ := hinv5
  have hlt01 : t0.val < r1.val := by
    have hne : t0.val ≠ r1.val := fun e => hr01 (Fin.ext e)
    omega
  have hlt12 : r1.val < r2.val := by
    have hne : r1.val ≠ r2.val := fun e => hr12 (Fin.ext e)
    omega
  have hlt23 : r2.val < t3.val := by
    have hne : r2.val ≠ t3.val := fun e => hr23 (Fin.ext e)
    omega
  have hb3' : sek_xor16 r1 (sek_xor16 t0 r2) = t3 := by
    have h0 := congrArg (sek_xor16 (sek_xor16 t0 r1)) hxor_out
    rw [sek_xor16_cancel_left, sek_xor16_zero_right] at h0
    have h1 := congrArg (sek_xor16 r2) h0
    rw [sek_xor16_cancel_left] at h1
    rw [h1]
    calc sek_xor16 r1 (sek_xor16 t0 r2)
        = sek_xor16 (sek_xor16 r1 t0) r2 := (sek_xor16_assoc r1 t0 r2).symm
      _ = sek_xor16 r2 (sek_xor16 r1 t0) := sek_xor16_comm _ r2
      _ = sek_xor16 r2 (sek_xor16 t0 r1) := by rw [sek_xor16_comm r1 t0]
  have hb3 : sek_xor16 (sek_xor16 t0 (sek_xor16 t0 r1)) (sek_xor16 t0 r2) = t3 := by
    rw [sek_xor16_cancel_left]; exact hb3'
  have htriple : sek_canonAff2Triple a u v = (t0, sek_xor16 t0 r1, sek_xor16 t0 r2) := rfl
  rw [htriple]
  dsimp only
  have hcan : sek_isCanonAff2 t0 (sek_xor16 t0 r1) (sek_xor16 t0 r2) = true := by
    unfold sek_isCanonAff2
    rw [sek_xor16_cancel_left, sek_xor16_cancel_left, hb3']
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hlt01, hlt12⟩, hlt23⟩
  let B1 := sek_aff2Plane a u v
  let B2 := sek_aff2Plane t0 (sek_xor16 t0 r1) (sek_xor16 t0 r2)
  have hB2_0 : B2 0 = t0 := rfl
  have hB2_1 : B2 1 = r1 := sek_xor16_cancel_left t0 r1
  have hB2_2 : B2 2 = r2 := sek_xor16_cancel_left t0 r2
  have hB2_3 : B2 3 = t3 := hb3
  have hB1_inj : ∀ i j : Fin 4, B1 i = B1 j → i = j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hij hp01
    | 1, 0 => exact absurd hij hp01.symm
    | 0, 2 => exact absurd hij hp02
    | 2, 0 => exact absurd hij hp02.symm
    | 0, 3 => exact absurd hij hp03
    | 3, 0 => exact absurd hij hp03.symm
    | 1, 2 => exact absurd hij hp12
    | 2, 1 => exact absurd hij hp12.symm
    | 1, 3 => exact absurd hij hp13
    | 3, 1 => exact absurd hij hp13.symm
    | 2, 3 => exact absurd hij hp23
    | 3, 2 => exact absurd hij hp23.symm
  have hB2_inj : ∀ i j : Fin 4, B2 i = B2 j → i = j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hval := congrArg Fin.val hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => change (B2 0).val = (B2 1).val at hval; rw [hB2_0, hB2_1] at hval; omega
    | 1, 0 => change (B2 1).val = (B2 0).val at hval; rw [hB2_0, hB2_1] at hval; omega
    | 0, 2 => change (B2 0).val = (B2 2).val at hval; rw [hB2_0, hB2_2] at hval; omega
    | 2, 0 => change (B2 2).val = (B2 0).val at hval; rw [hB2_0, hB2_2] at hval; omega
    | 0, 3 => change (B2 0).val = (B2 3).val at hval; rw [hB2_0, hB2_3] at hval; omega
    | 3, 0 => change (B2 3).val = (B2 0).val at hval; rw [hB2_0, hB2_3] at hval; omega
    | 1, 2 => change (B2 1).val = (B2 2).val at hval; rw [hB2_1, hB2_2] at hval; omega
    | 2, 1 => change (B2 2).val = (B2 1).val at hval; rw [hB2_1, hB2_2] at hval; omega
    | 1, 3 => change (B2 1).val = (B2 3).val at hval; rw [hB2_1, hB2_3] at hval; omega
    | 3, 1 => change (B2 3).val = (B2 1).val at hval; rw [hB2_1, hB2_3] at hval; omega
    | 2, 3 => change (B2 2).val = (B2 3).val at hval; rw [hB2_2, hB2_3] at hval; omega
    | 3, 2 => change (B2 3).val = (B2 2).val at hval; rw [hB2_2, hB2_3] at hval; omega
  have hfind_gen : ∀ (B : Fin 4 → Fin 16) (x : Fin 16),
      (∃ j : Fin 4, B j = x) → B (sek_findIdx4 B x) = x := by
    intro B x ⟨⟨j, hj_lt⟩, hj⟩
    unfold sek_findIdx4
    by_cases h0 : B 0 = x
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : B 1 = x
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : B 2 = x
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          match j with
          | 0 => exact absurd hj h0
          | 1 => exact absurd hj h1
          | 2 => exact absurd hj h2
          | 3 => exact hj
  have h1to2 : ∀ i : Fin 4, ∃ j : Fin 4, B2 j = B1 i := by
    intro ⟨i, hi⟩
    have hm : B1 ⟨i, hi⟩ = p0 ∨ B1 ⟨i, hi⟩ = p1 ∨ B1 ⟨i, hi⟩ = p2 ∨ B1 ⟨i, hi⟩ = p3 := by
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr rfl))
    rcases (hmem (B1 ⟨i, hi⟩)).mp hm with h | h | h | h
    · exact ⟨0, by rw [hB2_0, h]⟩
    · exact ⟨1, by rw [hB2_1, h]⟩
    · exact ⟨2, by rw [hB2_2, h]⟩
    · exact ⟨3, by rw [hB2_3, h]⟩
  have h2to1 : ∀ j : Fin 4, ∃ i : Fin 4, B1 i = B2 j := by
    intro ⟨j, hj⟩
    have hm : B2 ⟨j, hj⟩ = t0 ∨ B2 ⟨j, hj⟩ = r1 ∨ B2 ⟨j, hj⟩ = r2 ∨ B2 ⟨j, hj⟩ = t3 := by
      match j with
      | 0 => exact Or.inl hB2_0
      | 1 => exact Or.inr (Or.inl hB2_1)
      | 2 => exact Or.inr (Or.inr (Or.inl hB2_2))
      | 3 => exact Or.inr (Or.inr (Or.inr hB2_3))
    rcases (hmem (B2 ⟨j, hj⟩)).mpr hm with h | h | h | h
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨1, by rw [h]; rfl⟩
    · exact ⟨2, by rw [h]; rfl⟩
    · exact ⟨3, by rw [h]; rfl⟩
  have hB : ∀ i : Fin 4, B1 i = B2 (sek_findIdx4 B2 (B1 i)) :=
    fun i => (hfind_gen B2 (B1 i) (h1to2 i)).symm
  have hBinv : ∀ j : Fin 4, B2 j = B1 (sek_findIdx4 B1 (B2 j)) :=
    fun j => (hfind_gen B1 (B2 j) (h2to1 j)).symm
  refine ⟨hcan, ?_, ?_, hB⟩
  · intro i
    apply hB1_inj
    rw [← hBinv (sek_findIdx4 B2 (B1 i)), ← hB i]
  · intro j
    apply hB2_inj
    rw [← hB (sek_findIdx4 B1 (B2 j)), ← hBinv j]

/-- Certified check across all 140 canonical affine 2-planes:
    `105 · I_4 - 8 · (4 W_bent,B)^T (4 W_bent,B)` is strictly positive definite
    (operator norm squared `≤ 105 / 128 < 1`). -/
theorem sek_bent16_canon140_sylvester :
    ∀ a u v : Fin 16, sek_isCanonAff2 a u v = true →
      sek_sylvester4_pos (sek_deficitMat4 sek_k16_bent4_tab (sek_aff2Plane a u v) 105 8) = true := by
  decide

/-- Certified check across all 140 canonical affine 2-planes for the 4-element pure Kloosterman
    basis family `α ∈ {1, 2, 4, 8}` (`t_α ∈ {8, 4, 2, 9}`): for every canonical affine 2-plane `B`,
    at least one `α ∈ {1, 2, 4, 8}` satisfies `12 · I_4 - (4 W_α,B)^T (4 W_α,B) > 0`
    (operator norm squared `≤ 12 / 16 = 3 / 4`). -/
theorem sek_pure16_basis_canon140_sylvester :
    ∀ a u v : Fin 16, sek_isCanonAff2 a u v = true →
      (sek_sylvester4_pos (sek_deficitMat4 (fun r c => sek_k16_base4_tab (sek_xor16 r ⟨8, by omega⟩) c)
          (sek_aff2Plane a u v) 12 1) = true) ∨
      (sek_sylvester4_pos (sek_deficitMat4 (fun r c => sek_k16_base4_tab (sek_xor16 r ⟨4, by omega⟩) c)
          (sek_aff2Plane a u v) 12 1) = true) ∨
      (sek_sylvester4_pos (sek_deficitMat4 (fun r c => sek_k16_base4_tab (sek_xor16 r ⟨2, by omega⟩) c)
          (sek_aff2Plane a u v) 12 1) = true) ∨
      (sek_sylvester4_pos (sek_deficitMat4 (fun r c => sek_k16_base4_tab (sek_xor16 r ⟨9, by omega⟩) c)
          (sek_aff2Plane a u v) 12 1) = true) := by
  decide

/-- Scaled Hadamard unitary `4 · H^{⊗4}` on `Fin 16`. -/
def sek_hadamard4_scaled (u v : Fin 16) : Int :=
  bsign (sek_bitDot4 u v)

/-- **Certified `c = 4` Kloosterman vs. Stabilizer-Retention Separation**:
    1. *Clifford / Hadamard Saturation*: on the Lagrangian affine 2-plane
       `B_Lag = {0, 3, 12, 15}` (size 4), `H^{⊗4}` retains the flat vector `(1, 1, 1, 1)`
       with unit norm `‖(4 Π_{B_Lag} H^{⊗4} Π_{B_Lag}) v‖_2^2 = 16 · ‖v‖_2^2` (`‖·‖_op = 1`).
    2. *Uniform Non-Clifford Contraction*: for EVERY affine 2-plane `B = {a, a ⊕ u, a ⊕ v, a ⊕ u ⊕ v}`
       in `F_2^4` (`u ≠ 0, v ≠ 0, u ≠ v`) and EVERY integer vector `w : Fin 4 → Int`, the
       bent-modulated Kloosterman unitary `W_bent = H^{⊗4} D_q U_inv H^{⊗4}` satisfies
       `128 · ‖(16 Π_B W_bent Π_B) w‖_2^2 ≤ 105 · 256 · ‖w‖_2^2`,
       i.e. `‖Π_B W_bent Π_B‖_op^2 ≤ 105 / 128 < 1`. -/
theorem sek_kloosterman_c4_beats_stabilizer_retention :
    (let BLag := sek_aff2Plane ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨12, by omega⟩
     let v : Fin 4 → Int := fun _ => 1
     sek_normSq4 (sek_subMatVec4 sek_hadamard4_scaled BLag v) = 16 * sek_normSq4 v) ∧
    (∀ a u v : Fin 16, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      ∀ w : Fin 4 → Int,
        128 * sek_normSq4 (sek_subMatVec4 sek_kloosterman16_bent (sek_aff2Plane a u v) w) ≤
          105 * 256 * sek_normSq4 w) := by
  constructor
  · decide
  · intro a u v hu hv huv w
    have hspec := sek_canonAff2_spec a u v hu hv huv
    dsimp only at hspec
    obtain ⟨hcan, hL, hR, hB⟩ := hspec
    have hcanon_bound : ∀ w' : Fin 4 → Int,
        8 * sek_normSq4 (sek_subMatVec4 sek_k16_bent4_tab
          (sek_aff2Plane (sek_canonAff2Triple a u v).1
            (sek_canonAff2Triple a u v).2.1 (sek_canonAff2Triple a u v).2.2) w') ≤
          105 * sek_normSq4 w' :=
      sek_submat_bound_of_sylvester sek_k16_bent4_tab _ 105 8 (sek_bent16_canon140_sylvester _ _ _ hcan)
    have htab_bound := sek_submat_bound_of_perm sek_k16_bent4_tab (sek_aff2Plane a u v) _ _ _
      hL hR hB 105 8 hcanon_bound w
    have hscale : sek_normSq4 (sek_subMatVec4 sek_kloosterman16_bent (sek_aff2Plane a u v) w) =
        16 * sek_normSq4 (sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w) := by
      have hmv : ∀ i : Fin 4,
          sek_subMatVec4 sek_kloosterman16_bent (sek_aff2Plane a u v) w i =
            4 * sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w i := by
        intro i
        unfold sek_subMatVec4
        have hpt : (fun j : Fin 4 =>
            sek_kloosterman16_bent (sek_aff2Plane a u v i) (sek_aff2Plane a u v j) * w j) =
            (fun j : Fin 4 =>
              4 * (sek_k16_bent4_tab (sek_aff2Plane a u v i) (sek_aff2Plane a u v j) * w j)) := by
          funext j
          rw [sek_kloosterman16_bent_eq_tab]
          poly_ring_r
        rw [hpt]
        simp only [finSum, Fin.castSucc, Fin.last]
        poly_ring_r
      unfold sek_normSq4
      have hsq : (fun i : Fin 4 =>
          sek_subMatVec4 sek_kloosterman16_bent (sek_aff2Plane a u v) w i *
          sek_subMatVec4 sek_kloosterman16_bent (sek_aff2Plane a u v) w i) =
          (fun i : Fin 4 =>
            16 * (sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w i *
                  sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w i)) := by
        funext i; rw [hmv i]; poly_ring_r
      rw [hsq]
      simp only [finSum, Fin.castSucc, Fin.last]
      poly_ring_r
    rw [hscale]
    have hmul := Int.mul_le_mul_of_nonneg_left htab_bound (show (0 : Int) ≤ 256 by decide)
    have hL1 : (128 : Int) * (16 * sek_normSq4 (sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w)) =
        256 * (8 * sek_normSq4 (sek_subMatVec4 sek_k16_bent4_tab (sek_aff2Plane a u v) w)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
    have hR1 : (256 : Int) * (105 * sek_normSq4 w) = 105 * 256 * sek_normSq4 w := by
      rw [← Int.mul_assoc, Int.mul_comm 256 105]
    rw [hL1, ← hR1]
    exact hmul

/-- **Certified `c = 4` Pure Kloosterman 4-Element Basis Family Theorem**:
    For EVERY affine 2-plane `B ⊂ F_2^4`, there exists a basis multiplier `α ∈ {1, 2, 4, 8}`
    such that the pure Weil-bounded Kloosterman unitary `W_α = H^{⊗4} D_{Tr(α x)} U_inv H^{⊗4}`
    satisfies `4 · ‖(16 Π_B W_α Π_B) w‖_2^2 ≤ 3 · 256 · ‖w‖_2^2` (`‖Π_B W_α Π_B‖_op^2 ≤ 3 / 4`)
    for every `w : Fin 4 → Int`. -/
theorem sek_kloosterman_c4_basis_family_three_quarters :
    ∀ a u v : Fin 16, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      ∃ α : Fin 16,
        (α.val = 1 ∨ α.val = 2 ∨ α.val = 4 ∨ α.val = 8) ∧
        ∀ w : Fin 4 → Int,
          4 * sek_normSq4 (sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w) ≤
            3 * 256 * sek_normSq4 w := by
  intro a u v hu hv huv
  have hspec := sek_canonAff2_spec a u v hu hv huv
  dsimp only at hspec
  obtain ⟨hcan, hL, hR, hB⟩ := hspec
  have hlift : ∀ (α t : Fin 16), sek_traceVec16 α = t →
      sek_sylvester4_pos (sek_deficitMat4 (fun r c => sek_k16_base4_tab (sek_xor16 r t) c)
        (sek_aff2Plane (sek_canonAff2Triple a u v).1
          (sek_canonAff2Triple a u v).2.1 (sek_canonAff2Triple a u v).2.2) 12 1) = true →
      ∀ w : Fin 4 → Int,
        4 * sek_normSq4 (sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w) ≤
          3 * 256 * sek_normSq4 w := by
    intro α t ht hsylv w
    let W4 : Fin 16 → Fin 16 → Int := fun r c => sek_k16_base4_tab (sek_xor16 r t) c
    have hcanon_bound : ∀ w' : Fin 4 → Int,
        1 * sek_normSq4 (sek_subMatVec4 W4
          (sek_aff2Plane (sek_canonAff2Triple a u v).1
            (sek_canonAff2Triple a u v).2.1 (sek_canonAff2Triple a u v).2.2) w') ≤
          12 * sek_normSq4 w' :=
      sek_submat_bound_of_sylvester W4 _ 12 1 hsylv
    have htab_bound := sek_submat_bound_of_perm W4 (sek_aff2Plane a u v) _ _ _
      hL hR hB 12 1 hcanon_bound w
    have hscale : sek_normSq4 (sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w) =
        16 * sek_normSq4 (sek_subMatVec4 W4 (sek_aff2Plane a u v) w) := by
      have hmv : ∀ i : Fin 4,
          sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w i =
            4 * sek_subMatVec4 W4 (sek_aff2Plane a u v) w i := by
        intro i
        unfold sek_subMatVec4
        have hpt : (fun j : Fin 4 =>
            sek_kloosterman16_pure α (sek_aff2Plane a u v i) (sek_aff2Plane a u v j) * w j) =
            (fun j : Fin 4 =>
              4 * (W4 (sek_aff2Plane a u v i) (sek_aff2Plane a u v j) * w j)) := by
          funext j
          rw [sek_kloosterman16_pure_eq_shift, ht, sek_kloosterman16_base_eq_tab]
          dsimp only [W4]
          poly_ring_r
        rw [hpt]
        simp only [finSum, Fin.castSucc, Fin.last]
        poly_ring_r
      unfold sek_normSq4
      have hsq : (fun i : Fin 4 =>
          sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w i *
          sek_subMatVec4 (sek_kloosterman16_pure α) (sek_aff2Plane a u v) w i) =
          (fun i : Fin 4 =>
            16 * (sek_subMatVec4 W4 (sek_aff2Plane a u v) w i *
                  sek_subMatVec4 W4 (sek_aff2Plane a u v) w i)) := by
        funext i; rw [hmv i]; poly_ring_r
      rw [hsq]
      simp only [finSum, Fin.castSucc, Fin.last]
      poly_ring_r
    rw [hscale]
    have hmul := Int.mul_le_mul_of_nonneg_left htab_bound (show (0 : Int) ≤ 64 by decide)
    have hL1 : (4 : Int) * (16 * sek_normSq4 (sek_subMatVec4 W4 (sek_aff2Plane a u v) w)) =
        64 * (1 * sek_normSq4 (sek_subMatVec4 W4 (sek_aff2Plane a u v) w)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
    have hR1 : (64 : Int) * (12 * sek_normSq4 w) = 3 * 256 * sek_normSq4 w := by
      rw [← Int.mul_assoc]; rfl
    rw [hL1, ← hR1]
    exact hmul
  have h4 := sek_pure16_basis_canon140_sylvester _ _ _ hcan
  rcases h4 with h1 | h2 | h3 | h4
  · exact ⟨⟨1, by omega⟩, Or.inl rfl, hlift ⟨1, by omega⟩ ⟨8, by omega⟩ (by decide) h1⟩
  · exact ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), hlift ⟨2, by omega⟩ ⟨4, by omega⟩ (by decide) h2⟩
  · exact ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), hlift ⟨4, by omega⟩ ⟨2, by omega⟩ (by decide) h3⟩
  · exact ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), hlift ⟨8, by omega⟩ ⟨9, by omega⟩ (by decide) h4⟩

end PvPCore
