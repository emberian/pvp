/-
  PvPCore/TotalSearchMQ.lean
  Mask-Free Total Quantum Search (`TFNP ∩ FBQP` Yamakawa–Zhandry) vs.
  Underdetermined Multivariate Quadratic (`Kipnis–Patarin`) Algebraic Degree Phase Transition.

  Self-contained, `Classical.choice`-free, zero-`sorryAx` formalization over `Bool` (`F_2`) and `Int`:

  1. `F_2` vector spaces (`zeroVec`, `vecXor`, `boolParity`, `dotBool`, `linComb`), canonical
     basis expansion, and linear-pullback preservation (modeling Reed–Solomon codeword evaluation
     `x ↦ P_x(α_i)` on `N = k · m` message bits).
  2. Common-Isotropic-Subspace Quadratic Linearization (`Kipnis–Patarin` algebraic trapdoor):
     - Bilinear polarization `B Q u w` and `IsQuadratic Q` (`isQuadratic Q`),
     - Basepoint shift-invariance of `B Q` and exact 3rd-derivative characterization
       (`IsQuadratic_iff_T3_zero`),
     - Pairwise affinity (`quadratic_affine_on_isotropic_pair`),
     - Inductive subspace linearization (`quadratic_linearizes_on_isotropic_span`) and affine
       coset linearization (`quadratic_linearizes_on_isotropic_coset`),
     - Simultaneous `n`-equation collapse (`simultaneous_quadratic_system_linearizes`): on any
       common pairwise-isotropic sequence `v_1, ..., v_s`, `n` arbitrary quadratic `F_2` equations
       collapse identically to an `n × s` affine linear system `A c = b`.
  3. Computable `F_2` Gaussian-elimination kernel builder (`exists_nonzero_kernel_f2`),
     end-to-end constructive Common-Isotropic-Subspace Existence Theorem
     (`exists_common_isotropic_subspace_f2` / `exists_n_dim_isotropic_subspace_of_sq_le`), and
     explicit `F_{2^m}` polynomial root-factorization over `F2FieldMul m` (instantiated on `GF(2)`
     and `GF(16)`, `reed_solomon_root_factored_pinned_isotropic_subspace`):
     for `[n, k]` Reed–Solomon codes with `k < n ≤ 2 * k` and `4 * (n - k) ≤ m`, multiplying a
     degree-`< (n - k)` quotient `Q_y(X)` by `∏_{t < 2*k - n} (X ⊕ α_pin t)` yields an injective
     family of degree-`< k` polynomials (`(2 * k - n) + (n - k) = k`) vanishing at all `2 * k - n`
     pinned evaluation points and admitting an explicit `2 * (n - k)`-dimensional common isotropic
     subspace on all remaining `2 * (n - k)` quadratic hash coordinates.
  4. Degree-`≥ 3` Obstruction (`cubicAnd3_pairwise_isotropic_yet_non_affine`):
     for the degree-3 Boolean monomial `x_0 ∧ x_1 ∧ x_2`, the standard basis `e_0, e_1, e_2` is
     100% pairwise `B`-isotropic (`B (e_j) (e_k) = false` for all `j < k`), yet the affine formula
     fails at `e_0 ⊕ e_1 ⊕ e_2` (`true ≠ false`) due to nonzero trilinear polarization `T3`.
  5. Yamakawa–Zhandry Dual-Code Destructive Interference & Degree-Invariant Fourier Error Weight:
     - Exact dual-code character cancellation (`dual_subspace_walsh_vanishes_of_violator` and
       `dual_subspace_walsh_on_primal`): summing `(-1)^{⟨u, x⟩}` over `u ∈ C^⊥` yields `0` on
       every dual-parity-violating non-codeword `x` (by shift involution `u ↦ u ⊕ u_0`) and
       `|C^⊥|` on every primal codeword `x ∈ C`.
     - Exact Parseval & Nonzero Fourier Error-Mass Invariance (`hashWalsh_zero`,
       `hashWalsh_parseval`, `hashWalsh_nonzero_error_mass`): on each coordinate `F_{2^m}`, both
       the zero-frequency weight and total nonzero symbol-error weight `|S_i|(2^m - |S_i|)` depend
       solely on `|S_i| = |h_i^{-1}(1)|` and are completely invariant to `deg_{F_2}(h_i)`.
-/

namespace PvPCore

/-! ### Part 1: Elementary `Bool` (`F_2`) Algebra and `boolParity` -/

private theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_false_r (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem xor_false_l (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem and_xor_distrib_l (c a b : Bool) :
    (c && xor a b) = xor (c && a) (c && b) := by
  cases c <;> cases a <;> cases b <;> rfl

private theorem and_xor_distrib_r (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The all-zero bit-vector `0 ∈ F_2^N`. -/
def zeroVec {N : Nat} : Fin N → Bool := fun _ => false

/-- Coordinatewise `F_2` addition `u ⊕ w` in `F_2^N`. -/
def vecXor {N : Nat} (u w : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (u i) (w i)

/-- Scalar multiplication `a · u` over `F_2`. -/
def vecScaleBool {N : Nat} (a : Bool) (u : Fin N → Bool) : Fin N → Bool :=
  fun i => a && u i

/-- The `i`-th standard basis vector `e_i ∈ F_2^N`. -/
def stdBasisBool {N : Nat} (i : Fin N) : Fin N → Bool :=
  fun k => decide (k = i)

theorem vecXor_comm {N : Nat} (u w : Fin N → Bool) : vecXor u w = vecXor w u := by
  funext i; exact xor_comm_b (u i) (w i)

theorem vecXor_assoc {N : Nat} (u v w : Fin N → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext i; exact xor_assoc_b (u i) (v i) (w i)

theorem vecXor_zero_right {N : Nat} (u : Fin N → Bool) : vecXor u zeroVec = u := by
  funext i; exact xor_false_r (u i)

theorem vecXor_zero_left {N : Nat} (u : Fin N → Bool) : vecXor zeroVec u = u := by
  funext i; exact xor_false_l (u i)

theorem vecXor_self {N : Nat} (u : Fin N → Bool) : vecXor u u = zeroVec := by
  funext i; exact xor_self_b (u i)

theorem vecXor_cancel_left {N : Nat} (u w : Fin N → Bool) : vecXor u (vecXor u w) = w := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem vecXor_cancel_right {N : Nat} (u w : Fin N → Bool) : vecXor (vecXor u w) w = u := by
  funext i; unfold vecXor; cases u i <;> cases w i <;> rfl

theorem vecScaleBool_false {N : Nat} (u : Fin N → Bool) : vecScaleBool false u = zeroVec := rfl

theorem vecScaleBool_true {N : Nat} (u : Fin N → Bool) : vecScaleBool true u = u := by
  funext i; unfold vecScaleBool; cases u i <;> rfl

/-- `F_2` parity sum `⨁_{j : Fin s} f(j)` over `Fin s`. -/
def boolParity : {s : Nat} → (Fin s → Bool) → Bool
  | 0, _ => false
  | s + 1, f => xor (boolParity (fun j : Fin s => f j.castSucc)) (f (Fin.last s))

theorem boolParity_congr {s : Nat} {f g : Fin s → Bool} (h : ∀ j, f j = g j) :
    boolParity f = boolParity g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem boolParity_false {s : Nat} : boolParity (fun _ : Fin s => false) = false := by
  induction s with
  | zero => rfl
  | succ s ih => simp [boolParity, ih]

theorem boolParity_xor {s : Nat} (f g : Fin s → Bool) :
    boolParity (fun j => xor (f j) (g j)) = xor (boolParity f) (boolParity g) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      simp only [boolParity]
      rw [ih]
      cases boolParity (fun j : Fin s => f j.castSucc) <;>
        cases boolParity (fun j : Fin s => g j.castSucc) <;>
        cases f (Fin.last s) <;>
        cases g (Fin.last s) <;> rfl

theorem boolParity_and_left {s : Nat} (a : Bool) (f : Fin s → Bool) :
    boolParity (fun j => a && f j) = (a && boolParity f) := by
  induction s with
  | zero => cases a <;> rfl
  | succ s ih =>
      simp only [boolParity]
      rw [ih]
      cases a <;> cases boolParity (fun j : Fin s => f j.castSucc) <;> cases f (Fin.last s) <;> rfl

theorem boolParity_and_right {s : Nat} (f : Fin s → Bool) (a : Bool) :
    boolParity (fun j => f j && a) = (boolParity f && a) := by
  induction s with
  | zero => cases a <;> rfl
  | succ s ih =>
      simp only [boolParity]
      rw [ih]
      cases a <;> cases boolParity (fun j : Fin s => f j.castSucc) <;> cases f (Fin.last s) <;> rfl

theorem boolParity_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    boolParity (fun i : Fin m => boolParity (fun j : Fin n => f i j)) =
      boolParity (fun j : Fin n => boolParity (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
      simp [boolParity, boolParity_false]
  | succ m ih =>
      simp only [boolParity]
      rw [ih, ← boolParity_xor]

theorem boolParity_single {s : Nat} (k : Fin s) (val : Bool) :
    boolParity (fun j : Fin s => if j = k then val else false) = val := by
  induction s with
  | zero => exact Fin.elim0 k
  | succ s ih =>
      simp only [boolParity]
      refine Fin.lastCases ?_ (fun k0 => ?_) k
      · have h0 : (fun j : Fin s => if j.castSucc = Fin.last s then val else false) =
            (fun _ => false) := by
          funext j
          have hne : j.castSucc ≠ Fin.last s := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp [hne]
        rw [h0, boolParity_false]
        simp
      · have hne : Fin.last s ≠ k0.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        have h1 : (if Fin.last s = k0.castSucc then val else false) = false := by
          simp [hne]
        have h2 : (fun j : Fin s => if j.castSucc = k0.castSucc then val else false) =
            (fun j : Fin s => if j = k0 then val else false) := by
          funext j; simp [Fin.castSucc_inj]
        rw [h1, h2, ih k0, xor_false_r]

theorem boolParity_eq_single {s : Nat} (f : Fin s → Bool) (k : Fin s)
    (hother : ∀ j : Fin s, j ≠ k → f j = false) :
    boolParity f = f k := by
  rw [boolParity_congr (g := fun j => if j = k then f k else false)]
  · exact boolParity_single k (f k)
  · intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, hother j hjk]

/-- Standard `F_2` inner product `⟨u, c⟩ = ⨁_i (u_i ∧ c_i)`. -/
def dotBool {k : Nat} (u c : Fin k → Bool) : Bool :=
  boolParity (fun i => u i && c i)

theorem dotBool_comm {k : Nat} (u c : Fin k → Bool) : dotBool u c = dotBool c u := by
  unfold dotBool
  exact boolParity_congr (fun i => Bool.and_comm (u i) (c i))

theorem dotBool_zero_left {k : Nat} (c : Fin k → Bool) : dotBool zeroVec c = false := by
  unfold dotBool zeroVec
  exact boolParity_false

theorem dotBool_zero_right {k : Nat} (u : Fin k → Bool) : dotBool u zeroVec = false := by
  rw [dotBool_comm, dotBool_zero_left]

theorem dotBool_vecXor_left {k : Nat} (u1 u2 c : Fin k → Bool) :
    dotBool (vecXor u1 u2) c = xor (dotBool u1 c) (dotBool u2 c) := by
  unfold dotBool vecXor
  rw [← boolParity_xor]
  exact boolParity_congr (fun i => and_xor_distrib_r (u1 i) (u2 i) (c i))

theorem dotBool_vecXor_right {k : Nat} (u c1 c2 : Fin k → Bool) :
    dotBool u (vecXor c1 c2) = xor (dotBool u c1) (dotBool u c2) := by
  rw [dotBool_comm, dotBool_vecXor_left, dotBool_comm c1 u, dotBool_comm c2 u]

theorem dotBool_stdBasis_left {k : Nat} (p : Fin k) (w : Fin k → Bool) :
    dotBool (stdBasisBool p) w = w p := by
  unfold dotBool stdBasisBool
  refine (boolParity_eq_single _ p ?_).trans ?_
  · intro j hjp
    have hdec : decide (j = p) = false := decide_eq_false hjp
    rw [hdec]; rfl
  · simp

/-- `F_2`-linear combination `⨁_{j : Fin s} c_j · v_j` in `F_2^N`. -/
def linComb {s N : Nat} (c : Fin s → Bool) (v : Fin s → (Fin N → Bool)) : Fin N → Bool :=
  fun i => boolParity (fun j => c j && v j i)

theorem linComb_zero {N : Nat} (c : Fin 0 → Bool) (v : Fin 0 → (Fin N → Bool)) :
    linComb c v = zeroVec := rfl

theorem linComb_zero_coeffs {s N : Nat} (v : Fin s → (Fin N → Bool)) :
    linComb zeroVec v = zeroVec := by
  funext i
  unfold linComb zeroVec
  exact boolParity_false

theorem linComb_succ {s N : Nat} (c : Fin (s + 1) → Bool) (v : Fin (s + 1) → (Fin N → Bool)) :
    linComb c v =
      vecXor (linComb (fun j : Fin s => c j.castSucc) (fun j : Fin s => v j.castSucc))
             (vecScaleBool (c (Fin.last s)) (v (Fin.last s))) := rfl

theorem linComb_vecXor {s N : Nat} (c1 c2 : Fin s → Bool) (v : Fin s → (Fin N → Bool)) :
    linComb (vecXor c1 c2) v = vecXor (linComb c1 v) (linComb c2 v) := by
  funext i
  unfold linComb vecXor
  rw [← boolParity_xor]
  exact boolParity_congr (fun j => and_xor_distrib_r (c1 j) (c2 j) (v j i))

theorem vec_eq_linComb_stdBasisBool {N : Nat} (w : Fin N → Bool) :
    w = linComb w stdBasisBool := by
  funext i
  symm
  unfold linComb stdBasisBool
  refine (boolParity_eq_single _ i ?_).trans ?_
  · intro j hji
    have hdec : decide (i = j) = false := decide_eq_false (fun h => hji h.symm)
    rw [hdec, Bool.and_false]
  · simp

/-! ### Part 2: Common-Isotropic-Subspace Quadratic Linearization (`Kipnis–Patarin` Core) -/

/-- Second discrete derivative (bilinear polarization) of `Q : F_2^N → F_2`:
    `B Q u w = Q(u ⊕ w) ⊕ Q(u) ⊕ Q(w) ⊕ Q(0)`. -/
def B {N : Nat} (Q : (Fin N → Bool) → Bool) (u w : Fin N → Bool) : Bool :=
  xor (xor (Q (vecXor u w)) (Q u)) (xor (Q w) (Q zeroVec))

theorem B_symm {N : Nat} (Q : (Fin N → Bool) → Bool) (u w : Fin N → Bool) :
    B Q u w = B Q w u := by
  unfold B
  rw [vecXor_comm u w]
  cases Q (vecXor w u) <;> cases Q u <;> cases Q w <;> cases Q zeroVec <;> rfl

theorem B_self {N : Nat} (Q : (Fin N → Bool) → Bool) (u : Fin N → Bool) :
    B Q u u = false := by
  unfold B
  rw [vecXor_self]
  cases Q zeroVec <;> cases Q u <;> rfl

theorem B_zero_left {N : Nat} (Q : (Fin N → Bool) → Bool) (w : Fin N → Bool) :
    B Q zeroVec w = false := by
  unfold B
  rw [vecXor_zero_left]
  cases Q w <;> cases Q zeroVec <;> rfl

theorem B_zero_right {N : Nat} (Q : (Fin N → Bool) → Bool) (u : Fin N → Bool) :
    B Q u zeroVec = false := by
  rw [B_symm, B_zero_left]

theorem B_scale_left {N : Nat} (Q : (Fin N → Bool) → Bool) (a : Bool) (u w : Fin N → Bool) :
    B Q (vecScaleBool a u) w = (a && B Q u w) := by
  cases a
  · rw [vecScaleBool_false, B_zero_left]; rfl
  · rw [vecScaleBool_true]; cases B Q u w <;> rfl

theorem B_scale_right {N : Nat} (Q : (Fin N → Bool) → Bool) (b : Bool) (u w : Fin N → Bool) :
    B Q u (vecScaleBool b w) = (b && B Q u w) := by
  rw [B_symm, B_scale_left, B_symm]

/-- Exact expansion of `Q(u ⊕ w)` in terms of its polarization `B Q u w`. -/
theorem Q_vecXor_expand {N : Nat} (Q : (Fin N → Bool) → Bool) (u w : Fin N → Bool) :
    Q (vecXor u w) = xor (B Q u w) (xor (xor (Q u) (Q w)) (Q zeroVec)) := by
  unfold B
  cases Q (vecXor u w) <;> cases Q u <;> cases Q w <;> cases Q zeroVec <;> rfl

/-- If `(u, w)` is an isotropic pair (`B Q u w = false`), then `Q` acts affinely on `u ⊕ w`:
    `Q(u ⊕ w) = Q(u) ⊕ Q(w) ⊕ Q(0)`. -/
theorem quadratic_affine_on_isotropic_pair {N : Nat} (Q : (Fin N → Bool) → Bool)
    (u w : Fin N → Bool) (hiso : B Q u w = false) :
    Q (vecXor u w) = xor (xor (Q u) (Q w)) (Q zeroVec) := by
  rw [Q_vecXor_expand Q u w, hiso, xor_false_l]

/-- A Boolean function `Q : F_2^N → F_2` has algebraic degree `≤ 2` (`IsQuadratic Q`) iff its
    second discrete derivative `B Q` is `F_2`-linear in its first argument (and hence bilinear). -/
def IsQuadratic {N : Nat} (Q : (Fin N → Bool) → Bool) : Prop :=
  ∀ u1 u2 w : Fin N → Bool, B Q (vecXor u1 u2) w = xor (B Q u1 w) (B Q u2 w)

/-- Lowercase alias matching both naming conventions. -/
abbrev isQuadratic {N : Nat} (Q : (Fin N → Bool) → Bool) : Prop := IsQuadratic Q

theorem IsQuadratic.B_vecXor_right {N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (u w1 w2 : Fin N → Bool) :
    B Q u (vecXor w1 w2) = xor (B Q u w1) (B Q u w2) := by
  rw [B_symm Q u (vecXor w1 w2), hQ w1 w2 u, B_symm Q w1 u, B_symm Q w2 u]

theorem IsQuadratic.B_linComb_left {s N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (c : Fin s → Bool) (v : Fin s → (Fin N → Bool)) (w : Fin N → Bool) :
    B Q (linComb c v) w = boolParity (fun j => c j && B Q (v j) w) := by
  induction s with
  | zero =>
      rw [linComb_zero, B_zero_left]
      rfl
  | succ s ih =>
      rw [linComb_succ, hQ, ih, B_scale_left]
      rfl

theorem IsQuadratic.B_linComb_right {s N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (u : Fin N → Bool) (c : Fin s → Bool) (v : Fin s → (Fin N → Bool)) :
    B Q u (linComb c v) = boolParity (fun j => c j && B Q u (v j)) := by
  rw [B_symm, hQ.B_linComb_left]
  exact boolParity_congr (fun j => by rw [B_symm])

/-- Pulling a quadratic Boolean hash `h : F_2^m → F_2` back along any `F_2`-linear map
    `L : F_2^N → F_2^m` (such as Reed–Solomon codeword evaluation `x ↦ P_x(α_i)`)
    preserves `IsQuadratic`. -/
theorem IsQuadratic.comp_linear {N m : Nat} {h : (Fin m → Bool) → Bool} (hh : IsQuadratic h)
    (L : (Fin N → Bool) → (Fin m → Bool))
    (hL0 : L zeroVec = zeroVec)
    (hLxor : ∀ u w, L (vecXor u w) = vecXor (L u) (L w)) :
    IsQuadratic (fun x => h (L x)) := by
  have hB : ∀ u w, B (fun x => h (L x)) u w = B h (L u) (L w) := by
    intro u w
    unfold B
    dsimp only []
    rw [hLxor, hL0]
  intro u1 u2 w
  rw [hB, hB, hB, hLxor]
  exact hh (L u1) (L u2) (L w)

/-- Third discrete derivative (trilinear polarization) of `f : F_2^N → F_2` at the origin. -/
def T3 {N : Nat} (f : (Fin N → Bool) → Bool) (u v w : Fin N → Bool) : Bool :=
  xor (B (fun y => f (vecXor u y)) v w) (B f v w)

private theorem T3_eq_B_defect {N : Nat} (f : (Fin N → Bool) → Bool) (u v w : Fin N → Bool) :
    T3 f u v w = xor (B f (vecXor u v) w) (xor (B f u w) (B f v w)) := by
  unfold T3 B
  dsimp only []
  rw [vecXor_zero_right, vecXor_assoc u v w]
  cases f (vecXor u (vecXor v w)) <;>
    cases f (vecXor u v) <;>
    cases f (vecXor u w) <;>
    cases f (vecXor v w) <;>
    cases f u <;>
    cases f v <;>
    cases f w <;>
    cases f zeroVec <;> rfl

/-- `IsQuadratic Q` holds iff its third discrete derivative `T3 Q` vanishes identically,
    equivalently iff `B Q` is invariant under arbitrary affine basepoint shifts `y ↦ x_0 ⊕ y`. -/
theorem IsQuadratic_iff_T3_zero {N : Nat} (Q : (Fin N → Bool) → Bool) :
    IsQuadratic Q ↔ ∀ u v w : Fin N → Bool, T3 Q u v w = false := by
  constructor
  · intro hQ u v w
    rw [T3_eq_B_defect, hQ u v w, xor_self_b]
  · intro hT u v w
    have h0 := hT u v w
    rw [T3_eq_B_defect] at h0
    exact (xor_eq_false_iff_eq _ _).mp h0

theorem IsQuadratic.B_shift_invariant {N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (x0 u w : Fin N → Bool) :
    B (fun y => Q (vecXor x0 y)) u w = B Q u w := by
  have hT : T3 Q x0 u w = false := (IsQuadratic_iff_T3_zero Q).mp hQ x0 u w
  exact (xor_eq_false_iff_eq _ _).mp hT

theorem IsQuadratic.shift {N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (x0 : Fin N → Bool) :
    IsQuadratic (fun y => Q (vecXor x0 y)) := by
  intro u1 u2 w
  rw [hQ.B_shift_invariant, hQ.B_shift_invariant, hQ.B_shift_invariant]
  exact hQ u1 u2 w

/-- **General Gauss–Taylor Expansion of Quadratic `F_2` Polynomials**:
    For any `v : Fin s → F_2^N` (not necessarily isotropic) and any `c : Fin s → Bool`,
    a quadratic function `Q` expands into constant + linear terms + strictly upper-triangular
    bilinear cross-terms `(c_j ∧ c_k) ∧ B Q (v_j) (v_k)`. -/
theorem IsQuadratic.eval_linComb {s N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (v : Fin s → (Fin N → Bool)) (c : Fin s → Bool) :
    Q (linComb c v) =
      xor (Q zeroVec)
        (xor (boolParity (fun j => c j && xor (Q (v j)) (Q zeroVec)))
             (boolParity (fun j => boolParity (fun k =>
               if j.val < k.val then (c j && c k) && B Q (v j) (v k) else false)))) := by
  induction s with
  | zero =>
      rw [linComb_zero]
      simp [boolParity]
  | succ s ih =>
      let c' : Fin s → Bool := fun j => c j.castSucc
      let v' : Fin s → (Fin N → Bool) := fun j => v j.castSucc
      let b : Bool := c (Fin.last s)
      let w : Fin N → Bool := vecScaleBool b (v (Fin.last s))
      rw [linComb_succ]
      change Q (vecXor (linComb c' v') w) = _
      rw [Q_vecXor_expand Q (linComb c' v') w, ih v' c']
      have hBcross :
          B Q (linComb c' v') w =
            boolParity (fun j : Fin s => (c' j && b) && B Q (v' j) (v (Fin.last s))) := by
        dsimp only [w]
        rw [B_scale_right, hQ.B_linComb_left, ← boolParity_and_left]
        apply boolParity_congr
        intro j
        cases b <;> cases c' j <;> cases B Q (v' j) (v (Fin.last s)) <;> rfl
      have hw : xor (Q w) (Q zeroVec) = (b && xor (Q (v (Fin.last s))) (Q zeroVec)) := by
        dsimp only [w]
        cases b
        · rw [vecScaleBool_false, xor_self_b]; rfl
        · rw [vecScaleBool_true]; cases xor (Q (v (Fin.last s))) (Q zeroVec) <;> rfl
      have hdouble :
          boolParity (fun j : Fin (s + 1) => boolParity (fun k : Fin (s + 1) =>
            if j.val < k.val then (c j && c k) && B Q (v j) (v k) else false)) =
          xor (boolParity (fun j : Fin s => boolParity (fun k : Fin s =>
                if j.val < k.val then (c' j && c' k) && B Q (v' j) (v' k) else false)))
              (boolParity (fun j : Fin s => (c' j && b) && B Q (v' j) (v (Fin.last s)))) := by
        simp only [boolParity]
        have hlast_row :
            xor (boolParity (fun k : Fin s =>
              if (Fin.last s).val < k.castSucc.val then
                (c (Fin.last s) && c k.castSucc) && B Q (v (Fin.last s)) (v k.castSucc)
              else false))
              (if (Fin.last s).val < (Fin.last s).val then
                (c (Fin.last s) && c (Fin.last s)) && B Q (v (Fin.last s)) (v (Fin.last s))
              else false) = false := by
          have h1 : (fun k : Fin s =>
              if (Fin.last s).val < k.castSucc.val then
                (c (Fin.last s) && c k.castSucc) && B Q (v (Fin.last s)) (v k.castSucc)
              else false) = (fun _ => false) := by
            funext k
            have hnot : ¬ s < k.val := by omega
            simp [Fin.last, hnot]
          rw [h1, boolParity_false]
          simp
        rw [hlast_row, xor_false_r, ← boolParity_xor]
        apply boolParity_congr
        intro j
        have hjlast : j.val < s := j.isLt
        simp [Fin.last, hjlast, c', v', b]
      rw [hBcross, hdouble]
      simp only [boolParity]
      change xor (boolParity (fun j : Fin s => (c' j && b) && B Q (v' j) (v (Fin.last s))))
          (xor (xor (xor (Q zeroVec)
            (xor (boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec)))
                 (boolParity (fun j : Fin s => boolParity (fun k : Fin s =>
                   if j.val < k.val then (c' j && c' k) && B Q (v' j) (v' k) else false)))))
            (Q w)) (Q zeroVec)) =
        xor (Q zeroVec)
          (xor (xor (boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec)))
                    (b && xor (Q (v (Fin.last s))) (Q zeroVec)))
               (xor (boolParity (fun j : Fin s => boolParity (fun k : Fin s =>
                      if j.val < k.val then (c' j && c' k) && B Q (v' j) (v' k) else false)))
                    (boolParity (fun j : Fin s => (c' j && b) && B Q (v' j) (v (Fin.last s))))))
      rw [← hw]
      generalize boolParity (fun j : Fin s => (c' j && b) && B Q (v' j) (v (Fin.last s))) = Cross
      generalize boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec)) = Lin
      generalize boolParity (fun j : Fin s => boolParity (fun k : Fin s =>
        if j.val < k.val then (c' j && c' k) && B Q (v' j) (v' k) else false)) = Quad
      cases Q zeroVec <;> cases Cross <;> cases Lin <;> cases Quad <;> cases Q w <;> rfl

/-- Explicit syntactic degree-`≤ 2` Algebraic Normal Form (ANF) over `F_2^N`. -/
def evalQuadForm {N : Nat} (c0 : Bool) (lin : Fin N → Bool) (quad : Fin N → Fin N → Bool)
    (x : Fin N → Bool) : Bool :=
  xor c0 (xor (dotBool lin x)
    (boolParity (fun i => boolParity (fun j => quad i j && (x i && x j)))))

theorem evalQuadForm_B_eq {N : Nat} (c0 : Bool) (lin : Fin N → Bool)
    (quad : Fin N → Fin N → Bool) (u w : Fin N → Bool) :
    B (evalQuadForm c0 lin quad) u w =
      boolParity (fun i => boolParity (fun j =>
        quad i j && xor (u i && w j) (w i && u j))) := by
  unfold B evalQuadForm
  rw [dotBool_vecXor_right, dotBool_zero_right]
  have hzero_quad :
      boolParity (fun i : Fin N => boolParity (fun j : Fin N =>
        quad i j && (zeroVec i && zeroVec j))) = false := by
    unfold zeroVec
    rw [boolParity_congr (g := fun _ => false)]
    · exact boolParity_false
    · intro i
      rw [boolParity_congr (g := fun _ => false)]
      · exact boolParity_false
      · intro j; simp
  rw [hzero_quad]
  have hmerge :
      xor (xor (xor c0 (xor (xor (dotBool lin u) (dotBool lin w))
            (boolParity (fun i => boolParity (fun j =>
              quad i j && (vecXor u w i && vecXor u w j))))))
          (xor c0 (xor (dotBool lin u)
            (boolParity (fun i => boolParity (fun j => quad i j && (u i && u j)))))))
          (xor (xor c0 (xor (dotBool lin w)
            (boolParity (fun i => boolParity (fun j => quad i j && (w i && w j))))))
            (xor c0 (xor false false))) =
      xor (xor (boolParity (fun i => boolParity (fun j =>
            quad i j && (vecXor u w i && vecXor u w j))))
          (boolParity (fun i => boolParity (fun j => quad i j && (u i && u j)))))
          (boolParity (fun i => boolParity (fun j => quad i j && (w i && w j)))) := by
    generalize dotBool lin u = lu
    generalize dotBool lin w = lw
    generalize boolParity (fun i => boolParity (fun j =>
      quad i j && (vecXor u w i && vecXor u w j))) = q12
    generalize boolParity (fun i => boolParity (fun j => quad i j && (u i && u j))) = q1
    generalize boolParity (fun i => boolParity (fun j => quad i j && (w i && w j))) = q2
    cases c0 <;> cases lu <;> cases lw <;> cases q12 <;> cases q1 <;> cases q2 <;> rfl
  rw [hmerge, ← boolParity_xor, ← boolParity_xor]
  apply boolParity_congr
  intro i
  rw [← boolParity_xor, ← boolParity_xor]
  apply boolParity_congr
  intro j
  unfold vecXor
  cases quad i j <;> cases u i <;> cases w i <;> cases u j <;> cases w j <;> rfl

/-- Every syntactic degree-`≤ 2` Boolean polynomial satisfies `IsQuadratic`. -/
theorem evalQuadForm_isQuadratic {N : Nat} (c0 : Bool) (lin : Fin N → Bool)
    (quad : Fin N → Fin N → Bool) :
    IsQuadratic (evalQuadForm c0 lin quad) := by
  intro u1 u2 w
  rw [evalQuadForm_B_eq, evalQuadForm_B_eq, evalQuadForm_B_eq, ← boolParity_xor]
  apply boolParity_congr
  intro i
  rw [← boolParity_xor]
  apply boolParity_congr
  intro j
  unfold vecXor
  cases quad i j <;> cases u1 i <;> cases u2 i <;> cases w i <;>
    cases u1 j <;> cases u2 j <;> cases w j <;> rfl

/-- **Exact Degree-`≤ 2` ANF Characterization (`IsQuadratic_iff_exists_evalQuadForm`)**:
    `IsQuadratic Q` holds **if and only if** `Q` is representable by an explicit quadratic ANF
    `evalQuadForm c0 lin quad` over `F_2^N`. -/
theorem IsQuadratic_iff_exists_evalQuadForm {N : Nat} (Q : (Fin N → Bool) → Bool) :
    IsQuadratic Q ↔
      ∃ (c0 : Bool) (lin : Fin N → Bool) (quad : Fin N → Fin N → Bool),
        ∀ x : Fin N → Bool, Q x = evalQuadForm c0 lin quad x := by
  constructor
  · intro hQ
    refine ⟨Q zeroVec,
      fun i => xor (Q (stdBasisBool i)) (Q zeroVec),
      fun i j => if i.val < j.val then B Q (stdBasisBool i) (stdBasisBool j) else false,
      ?_⟩
    intro x
    have hexp := hQ.eval_linComb stdBasisBool x
    rw [← vec_eq_linComb_stdBasisBool x] at hexp
    rw [hexp]
    unfold evalQuadForm dotBool
    congr 2
    · exact boolParity_congr (fun i => Bool.and_comm (x i) _)
    · apply boolParity_congr
      intro i
      apply boolParity_congr
      intro j
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte]
        cases B Q (stdBasisBool i) (stdBasisBool j) <;> cases x i <;> cases x j <;> rfl
      · simp [hij]
  · rintro ⟨c0, lin, quad, hrepr⟩
    have hfun : Q = evalQuadForm c0 lin quad := funext hrepr
    rw [hfun]
    exact evalQuadForm_isQuadratic c0 lin quad

/-- **Common-Isotropic-Subspace Quadratic Linearization Theorem**:
    For any quadratic `Q : F_2^N → F_2` and any sequence `v : Fin s → F_2^N` that is strictly
    upper-triangularly `B Q`-orthogonal (`j < k → B Q (v j) (v k) = false`; diagonal self-isotropy
    is automatic over `F_2` since scalars `c_j ∈ {0, 1}` do not repeat), `Q` collapses identically
    on `linComb c v` to an exact affine `F_2`-linear form in `c_1, ..., c_s`. -/
theorem quadratic_linearizes_on_isotropic_span {s N : Nat}
    {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (v : Fin s → (Fin N → Bool))
    (hiso : ∀ j k : Fin s, j.val < k.val → B Q (v j) (v k) = false)
    (c : Fin s → Bool) :
    Q (linComb c v) = xor (Q zeroVec) (boolParity (fun j => c j && xor (Q (v j)) (Q zeroVec))) := by
  induction s with
  | zero =>
      rw [linComb_zero, boolParity]
      exact (xor_false_r (Q zeroVec)).symm
  | succ s ih =>
      let c' : Fin s → Bool := fun j => c j.castSucc
      let v' : Fin s → (Fin N → Bool) := fun j => v j.castSucc
      let b : Bool := c (Fin.last s)
      let w : Fin N → Bool := vecScaleBool b (v (Fin.last s))
      have hiso' : ∀ j k : Fin s, j.val < k.val → B Q (v' j) (v' k) = false := by
        intro j k hjk
        exact hiso j.castSucc k.castSucc hjk
      have horth : B Q (linComb c' v') w = false := by
        rw [B_scale_right, hQ.B_linComb_left]
        have hzero : (fun j : Fin s => c' j && B Q (v' j) (v (Fin.last s))) = (fun _ => false) := by
          funext j
          have hjlt : (j.castSucc).val < (Fin.last s).val := j.isLt
          rw [hiso j.castSucc (Fin.last s) hjlt, Bool.and_false]
        rw [hzero, boolParity_false, Bool.and_false]
      rw [linComb_succ]
      change Q (vecXor (linComb c' v') w) = _
      rw [quadratic_affine_on_isotropic_pair Q (linComb c' v') w horth]
      rw [ih v' hiso' c']
      have hw : xor (Q w) (Q zeroVec) = (b && xor (Q (v (Fin.last s))) (Q zeroVec)) := by
        dsimp only [w]
        cases hb : b
        · rw [vecScaleBool_false, xor_self_b]; rfl
        · rw [vecScaleBool_true]; cases xor (Q (v (Fin.last s))) (Q zeroVec) <;> rfl
      simp only [boolParity]
      change xor (xor (xor (Q zeroVec) (boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec)))) (Q w)) (Q zeroVec) =
        xor (Q zeroVec) (xor (boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec))) (b && xor (Q (v (Fin.last s))) (Q zeroVec)))
      rw [← hw]
      generalize boolParity (fun j : Fin s => c' j && xor (Q (v' j)) (Q zeroVec)) = P
      cases Q zeroVec <;> cases P <;> cases Q w <;> rfl

/-- Affine coset generalization: because `B Q` is shift-invariant (`IsQuadratic.B_shift_invariant`),
    a single common isotropic tuple `v` simultaneously linearizes `Q` on every affine coset
    `x_0 ⊕ span(v)`, with rotated linear coefficients `Q(x_0 ⊕ v_j) ⊕ Q(x_0)`. -/
theorem quadratic_linearizes_on_isotropic_coset {s N : Nat}
    {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (x0 : Fin N → Bool)
    (v : Fin s → (Fin N → Bool))
    (hiso : ∀ j k : Fin s, j.val < k.val → B Q (v j) (v k) = false)
    (c : Fin s → Bool) :
    Q (vecXor x0 (linComb c v)) =
      xor (Q x0) (boolParity (fun j => c j && xor (Q (vecXor x0 (v j))) (Q x0))) := by
  let Qx : (Fin N → Bool) → Bool := fun y => Q (vecXor x0 y)
  have hQx : IsQuadratic Qx := hQ.shift x0
  have hiso_x : ∀ j k : Fin s, j.val < k.val → B Qx (v j) (v k) = false := by
    intro j k hjk
    rw [hQ.B_shift_invariant]
    exact hiso j k hjk
  have hlin := quadratic_linearizes_on_isotropic_span hQx v hiso_x c
  simpa [Qx, vecXor_zero_right] using hlin

/-- Reduced `n × s` `F_2` linear matrix induced by restricting `Qs` to `span(v)`. -/
def isotropicLinMat {n s N : Nat} (Qs : Fin n → ((Fin N → Bool) → Bool))
    (v : Fin s → (Fin N → Bool)) : Fin n → Fin s → Bool :=
  fun r j => xor (Qs r (v j)) (Qs r zeroVec)

/-- Reduced `n`-bit RHS vector for solving `Qs r (linComb c v) = targets r`. -/
def isotropicTargetRhs {n N : Nat} (Qs : Fin n → ((Fin N → Bool) → Bool))
    (targets : Fin n → Bool) : Fin n → Bool :=
  fun r => xor (targets r) (Qs r zeroVec)

/-- **Simultaneous Quadratic System Linearization**:
    On any common pairwise-isotropic tuple `v : Fin s → F_2^N`, solving `n` arbitrary quadratic
    equations `Qs r (linComb c v) = targets r` (`r = 1..n`) is **identically equivalent** to
    solving the `n × s` `F_2`-linear system `dotBool (isotropicLinMat Qs v r) c = isotropicTargetRhs Qs targets r`. -/
theorem simultaneous_quadratic_system_linearizes {n s N : Nat}
    (Qs : Fin n → ((Fin N → Bool) → Bool))
    (hQs : ∀ r : Fin n, IsQuadratic (Qs r))
    (v : Fin s → (Fin N → Bool))
    (hiso : ∀ (r : Fin n) (j k : Fin s), j.val < k.val → B (Qs r) (v j) (v k) = false)
    (targets : Fin n → Bool) (c : Fin s → Bool) :
    (∀ r : Fin n, Qs r (linComb c v) = targets r) ↔
      (∀ r : Fin n, dotBool (isotropicLinMat Qs v r) c = isotropicTargetRhs Qs targets r) := by
  constructor
  · intro hsol r
    have hr := hsol r
    rw [quadratic_linearizes_on_isotropic_span (hQs r) v (hiso r) c] at hr
    rw [dotBool_comm]
    unfold dotBool isotropicLinMat isotropicTargetRhs
    rw [← hr]
    generalize boolParity (fun j => c j && xor (Qs r (v j)) (Qs r zeroVec)) = P
    cases Qs r zeroVec <;> cases P <;> rfl
  · intro hlin r
    have hr := hlin r
    rw [dotBool_comm] at hr
    unfold dotBool isotropicLinMat isotropicTargetRhs at hr
    rw [quadratic_linearizes_on_isotropic_span (hQs r) v (hiso r) c, hr]
    cases targets r <;> cases Qs r zeroVec <;> rfl

/-! ### Part 3: Computable `F_2` Kernel Builder & Guaranteed `N ≥ n^2` Isotropic Subspaces -/

private def findRowTrue : {c : Nat} → (Fin c → Bool) → Option (Fin c)
  | 0, _ => none
  | c + 1, row =>
      if row (Fin.last c) then some (Fin.last c)
      else match findRowTrue (fun j : Fin c => row j.castSucc) with
        | some j => some j.castSucc
        | none => none

private theorem findRowTrue_some : {c : Nat} → (row : Fin c → Bool) → {q0 : Fin c} →
    findRowTrue row = some q0 → row q0 = true
  | 0, _, _, h => by cases h
  | c + 1, row, q0, h => by
      simp only [findRowTrue] at h
      by_cases hl : row (Fin.last c) = true
      · simp [hl] at h
        subst h
        exact hl
      · have hlf : row (Fin.last c) = false := by cases hrb : row (Fin.last c) <;> simp_all
        simp [hlf] at h
        cases hm : findRowTrue (fun j : Fin c => row j.castSucc) with
        | none => simp [hm] at h
        | some j =>
            simp [hm] at h
            subst h
            exact findRowTrue_some (fun j : Fin c => row j.castSucc) hm

private theorem findRowTrue_none : {c : Nat} → (row : Fin c → Bool) →
    findRowTrue row = none → ∀ q : Fin c, row q = false
  | 0, _, _, q => Fin.elim0 q
  | c + 1, row, h, q => by
      simp only [findRowTrue] at h
      by_cases hl : row (Fin.last c) = true
      · simp [hl] at h
      · have hlf : row (Fin.last c) = false := by cases hrb : row (Fin.last c) <;> simp_all
        simp [hlf] at h
        cases hm : findRowTrue (fun j : Fin c => row j.castSucc) with
        | some j => simp [hm] at h
        | none =>
            refine Fin.lastCases hlf (fun j => ?_) q
            exact findRowTrue_none (fun j : Fin c => row j.castSucc) hm j

private def swapFinMQ {n : Nat} (a b k : Fin n) : Fin n :=
  if k = a then b else if k = b then a else k

private theorem swapFinMQ_involutive {n : Nat} (a b k : Fin n) :
    swapFinMQ a b (swapFinMQ a b k) = k := by
  unfold swapFinMQ
  by_cases hka : k = a
  · subst hka
    by_cases hab : k = b
    · subst hab; simp
    · have hba : b ≠ k := fun h => hab h.symm
      simp [hba]
  · by_cases hkb : k = b
    · subst hkb; simp [hka]
    · simp [hka, hkb]

private theorem swapFinMQ_right {n : Nat} (a b : Fin n) :
    swapFinMQ a b b = a := by
  unfold swapFinMQ
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

private theorem boolParity_swap {n : Nat} (a b : Fin n) (f : Fin n → Bool) :
    boolParity (fun k : Fin n => f (swapFinMQ a b k)) = boolParity f := by
  by_cases hab : a = b
  · subst hab
    exact boolParity_congr (fun k => by unfold swapFinMQ; by_cases h : k = a <;> simp [h])
  · apply (xor_eq_false_iff_eq _ _).mp
    rw [← boolParity_xor]
    have hpair : (fun k : Fin n => xor (f (swapFinMQ a b k)) (f k)) =
        (fun k : Fin n => xor (if k = a then xor (f b) (f a) else false)
                              (if k = b then xor (f a) (f b) else false)) := by
      funext k
      unfold swapFinMQ
      by_cases hka : k = a
      · subst hka
        simp [hab]
      · by_cases hkb : k = b
        · subst hkb
          simp [hka]
        · simp [hka, hkb]
    rw [hpair, boolParity_xor, boolParity_single, boolParity_single]
    cases f a <;> cases f b <;> rfl

private def extendBoolVec {n : Nat} (v : Fin n → Bool) (lastVal : Bool) : Fin (n + 1) → Bool :=
  fun q => if h : q.val < n then v ⟨q.val, h⟩ else lastVal

private theorem extendBoolVec_castSucc {n : Nat} (v : Fin n → Bool) (lastVal : Bool) (p : Fin n) :
    extendBoolVec v lastVal p.castSucc = v p := by
  simp [extendBoolVec, p.isLt]

private theorem extendBoolVec_last {n : Nat} (v : Fin n → Bool) (lastVal : Bool) :
    extendBoolVec v lastVal (Fin.last n) = lastVal := by
  simp [extendBoolVec]

/-- Computable Gaussian-elimination solver producing a nonzero kernel vector of any
    `r × (r + 1)` matrix over `F_2` (`Bool`). -/
def findKernelVecF2 : (r : Nat) → (Fin r → Fin (r + 1) → Bool) → (Fin (r + 1) → Bool)
  | 0, _ => fun _ => true
  | r + 1, A =>
      match findRowTrue (A (Fin.last r)) with
      | none =>
          extendBoolVec (findKernelVecF2 r (fun i p => A i.castSucc p.castSucc)) false
      | some q0 =>
          let σ : Fin (r + 2) → Fin (r + 2) := swapFinMQ q0 (Fin.last (r + 1))
          let A1 : Fin (r + 1) → Fin (r + 2) → Bool := fun i q => A i (σ q)
          let Bmat : Fin r → Fin (r + 1) → Bool := fun i p =>
            xor (A1 i.castSucc p.castSucc)
                (A1 i.castSucc (Fin.last (r + 1)) && A1 (Fin.last r) p.castSucc)
          let y : Fin (r + 1) → Bool := findKernelVecF2 r Bmat
          let lastBit : Bool := dotBool (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc) y
          let x1 : Fin (r + 2) → Bool := extendBoolVec y lastBit
          fun q => x1 (σ q)

theorem findKernelVecF2_nonzero :
    ∀ (r : Nat) (A : Fin r → Fin (r + 1) → Bool),
      ∃ p : Fin (r + 1), findKernelVecF2 r A p = true
  | 0, _ => ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | r + 1, A => by
      unfold findKernelVecF2
      cases hm : findRowTrue (A (Fin.last r)) with
      | none =>
          simp only []
          obtain ⟨p0, hp0⟩ := findKernelVecF2_nonzero r (fun i p => A i.castSucc p.castSucc)
          exact ⟨p0.castSucc, by rw [extendBoolVec_castSucc]; exact hp0⟩
      | some q0 =>
          simp only []
          let σ : Fin (r + 2) → Fin (r + 2) := swapFinMQ q0 (Fin.last (r + 1))
          let A1 : Fin (r + 1) → Fin (r + 2) → Bool := fun i q => A i (σ q)
          let Bmat : Fin r → Fin (r + 1) → Bool := fun i p =>
            xor (A1 i.castSucc p.castSucc)
                (A1 i.castSucc (Fin.last (r + 1)) && A1 (Fin.last r) p.castSucc)
          obtain ⟨p0, hp0⟩ := findKernelVecF2_nonzero r Bmat
          refine ⟨σ p0.castSucc, ?_⟩
          have hinv : swapFinMQ q0 (Fin.last (r + 1)) (σ p0.castSucc) = p0.castSucc :=
            swapFinMQ_involutive q0 (Fin.last (r + 1)) p0.castSucc
          rw [hinv, extendBoolVec_castSucc]
          exact hp0

theorem findKernelVecF2_spec :
    ∀ (r : Nat) (A : Fin r → Fin (r + 1) → Bool) (i : Fin r),
      dotBool (A i) (findKernelVecF2 r A) = false
  | 0, _, i => Fin.elim0 i
  | r + 1, A, i => by
      unfold findKernelVecF2
      cases hm : findRowTrue (A (Fin.last r)) with
      | none =>
          simp only []
          have hlast := findRowTrue_none (A (Fin.last r)) hm
          refine Fin.lastCases ?_ (fun j => ?_) i
          · unfold dotBool
            rw [boolParity_congr (g := fun _ => false)]
            · exact boolParity_false
            · intro q; rw [hlast q, Bool.false_and]
          · unfold dotBool
            simp only [boolParity, extendBoolVec_castSucc, extendBoolVec_last, Bool.and_false, xor_false_r]
            exact findKernelVecF2_spec r (fun i0 p => A i0.castSucc p.castSucc) j
      | some q0 =>
          simp only []
          have hq0 : A (Fin.last r) q0 = true := findRowTrue_some (A (Fin.last r)) hm
          let σ : Fin (r + 2) → Fin (r + 2) := swapFinMQ q0 (Fin.last (r + 1))
          let A1 : Fin (r + 1) → Fin (r + 2) → Bool := fun i0 q => A i0 (σ q)
          let Bmat : Fin r → Fin (r + 1) → Bool := fun i0 p =>
            xor (A1 i0.castSucc p.castSucc)
                (A1 i0.castSucc (Fin.last (r + 1)) && A1 (Fin.last r) p.castSucc)
          let y : Fin (r + 1) → Bool := findKernelVecF2 r Bmat
          let lastBit : Bool := dotBool (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc) y
          let x1 : Fin (r + 2) → Bool := extendBoolVec y lastBit
          have hx1 : dotBool (A1 i) x1 = false := by
            unfold dotBool
            simp only [boolParity, x1, extendBoolVec_castSucc, extendBoolVec_last]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have hpiv : A1 (Fin.last r) (Fin.last (r + 1)) = true := by
                dsimp only [A1, σ]
                rw [swapFinMQ_right]
                exact hq0
              rw [hpiv, Bool.true_and]
              exact xor_self_b lastBit
            · change xor (boolParity (fun p : Fin (r + 1) => A1 j.castSucc p.castSucc && y p))
                (A1 j.castSucc (Fin.last (r + 1)) &&
                  boolParity (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc && y p)) = false
              rw [← boolParity_and_left, ← boolParity_xor]
              have hcongr :
                  (fun p : Fin (r + 1) =>
                    xor (A1 j.castSucc p.castSucc && y p)
                        (A1 j.castSucc (Fin.last (r + 1)) && (A1 (Fin.last r) p.castSucc && y p))) =
                  (fun p : Fin (r + 1) => Bmat j p && y p) := by
                funext p
                dsimp only [Bmat]
                cases A1 j.castSucc p.castSucc <;>
                  cases A1 j.castSucc (Fin.last (r + 1)) <;>
                  cases A1 (Fin.last r) p.castSucc <;>
                  cases y p <;> rfl
              rw [hcongr]
              exact findKernelVecF2_spec r Bmat j
          unfold dotBool
          rw [← boolParity_swap q0 (Fin.last (r + 1))]
          refine (boolParity_congr (fun k => ?_)).trans hx1
          dsimp only [A1, x1, y, lastBit, Bmat, σ]
          rw [swapFinMQ_involutive q0 (Fin.last (r + 1)) k]
          rfl

/-- Rectangular extension (`r < c`): pad the `r × (r + 1)` kernel vector with trailing `false`s. -/
def findKernelVecF2Rect {r c : Nat} (h : r < c) (M : Fin r → Fin c → Bool) : Fin c → Bool :=
  let z := findKernelVecF2 r (fun i p => M i ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩)
  fun q => if hq : q.val < r + 1 then z ⟨q.val, hq⟩ else false

private theorem boolParity_prefix_trim {m c : Nat} (hm : m ≤ c) (f : Fin c → Bool)
    (htail : ∀ q : Fin c, m ≤ q.val → f q = false) :
    boolParity f = boolParity (fun p : Fin m => f ⟨p.val, Nat.lt_of_lt_of_le p.isLt hm⟩) := by
  induction c with
  | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0
      rfl
  | succ c ih =>
      by_cases hmc : m = c + 1
      · subst hmc
        rfl
      · have hle : m ≤ c := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hm hmc)
        simp only [boolParity]
        have hlast : f (Fin.last c) = false := htail (Fin.last c) hle
        rw [hlast, xor_false_r]
        exact ih hle (fun q : Fin c => f q.castSucc) (fun q hq => htail q.castSucc hq)

theorem findKernelVecF2Rect_nonzero {r c : Nat} (h : r < c) (M : Fin r → Fin c → Bool) :
    ∃ q : Fin c, findKernelVecF2Rect h M q = true := by
  obtain ⟨p0, hp0⟩ := findKernelVecF2_nonzero r (fun i p => M i ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩)
  refine ⟨⟨p0.val, Nat.lt_of_lt_of_le p0.isLt h⟩, ?_⟩
  unfold findKernelVecF2Rect
  simp [p0.isLt, hp0]

theorem findKernelVecF2Rect_spec {r c : Nat} (h : r < c) (M : Fin r → Fin c → Bool) (i : Fin r) :
    dotBool (M i) (findKernelVecF2Rect h M) = false := by
  unfold dotBool
  rw [boolParity_prefix_trim (m := r + 1) h]
  · have hcongr :
        (fun p : Fin (r + 1) =>
          M i ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩ &&
            findKernelVecF2Rect h M ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩) =
        (fun p : Fin (r + 1) =>
          M i ⟨p.val, Nat.lt_of_lt_of_le p.isLt h⟩ &&
            findKernelVecF2 r (fun i0 p0 => M i0 ⟨p0.val, Nat.lt_of_lt_of_le p0.isLt h⟩) p) := by
      funext p
      unfold findKernelVecF2Rect
      simp [p.isLt]
    rw [hcongr]
    exact findKernelVecF2_spec r (fun i0 p0 => M i0 ⟨p0.val, Nat.lt_of_lt_of_le p0.isLt h⟩) i
  · intro q hq
    unfold findKernelVecF2Rect
    have hnot : ¬ q.val < r + 1 := Nat.not_lt.mpr hq
    simp [hnot]

/-- **Constructive `F_2` Kernel Existence Theorem**:
    Every `r × c` matrix over `F_2` with `r < c` admits a nonzero kernel vector. -/
theorem exists_nonzero_kernel_f2 {r c : Nat} (h : r < c) (M : Fin r → Fin c → Bool) :
    ∃ w : Fin c → Bool,
      (∃ q : Fin c, w q = true) ∧ (∀ i : Fin r, dotBool (M i) w = false) :=
  ⟨findKernelVecF2Rect h M, findKernelVecF2Rect_nonzero h M, findKernelVecF2Rect_spec h M⟩

/-- Row covector representing the linear functional `w ↦ B Q u w` on `F_2^N`. -/
def polarRow {N : Nat} (Q : (Fin N → Bool) → Bool) (u : Fin N → Bool) : Fin N → Bool :=
  fun i => B Q u (stdBasisBool i)

theorem B_eq_dotBool_polarRow {N : Nat} {Q : (Fin N → Bool) → Bool} (hQ : IsQuadratic Q)
    (u w : Fin N → Bool) :
    B Q u w = dotBool (polarRow Q u) w := by
  conv => lhs; rw [vec_eq_linComb_stdBasisBool w]
  rw [hQ.B_linComb_right]
  unfold dotBool polarRow
  exact boolParity_congr (fun i => Bool.and_comm (w i) (B Q u (stdBasisBool i)))

/-- Echelon-pivoted pairwise-isotropic sequence of `j` vectors in `F_2^N`. -/
structure EchelonIsotropicTuple (n N : Nat) (Qs : Fin n → ((Fin N → Bool) → Bool)) (j : Nat) where
  vecs : Fin j → (Fin N → Bool)
  pivots : Fin j → Fin N
  pivot_diag : ∀ a : Fin j, vecs a (pivots a) = true
  pivot_upper : ∀ a b : Fin j, a.val < b.val → vecs b (pivots a) = false
  isotropic : ∀ (r : Fin n) (a b : Fin j), a.val < b.val → B (Qs r) (vecs a) (vecs b) = false

theorem EchelonIsotropicTuple.linComb_eq_zero_imp {n N j : Nat}
    {Qs : Fin n → ((Fin N → Bool) → Bool)}
    (T : EchelonIsotropicTuple n N Qs j)
    (c : Fin j → Bool) (hzero : linComb c T.vecs = zeroVec) :
    c = zeroVec := by
  suffices hall : ∀ k : Nat, ∀ a : Fin j, a.val < k → c a = false by
    funext a
    exact hall j a a.isLt
  intro k
  induction k with
  | zero =>
      intro a ha
      exact absurd ha (Nat.not_lt_zero _)
  | succ k ih =>
      intro a ha
      by_cases hlt : a.val < k
      · exact ih a hlt
      · have hak : a.val = k := Nat.le_antisymm (Nat.lt_succ_iff.mp ha) (Nat.not_lt.mp hlt)
        have heval : linComb c T.vecs (T.pivots a) = false := by
          rw [hzero]; rfl
        unfold linComb at heval
        rw [boolParity_eq_single _ a] at heval
        · rw [T.pivot_diag a, Bool.and_true] at heval
          exact heval
        · intro b hba
          by_cases hba_lt : b.val < a.val
          · have hcb : c b = false := ih b (hak ▸ hba_lt)
            rw [hcb, Bool.false_and]
          · have hab_lt : a.val < b.val :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hba_lt) (fun h => hba (Fin.ext h.symm))
            rw [T.pivot_upper a b hab_lt, Bool.and_false]

theorem EchelonIsotropicTuple.linComb_injective {n N j : Nat}
    {Qs : Fin n → ((Fin N → Bool) → Bool)}
    (T : EchelonIsotropicTuple n N Qs j) :
    ∀ c1 c2 : Fin j → Bool, linComb c1 T.vecs = linComb c2 T.vecs → c1 = c2 := by
  intro c1 c2 heq
  have hdiff : linComb (vecXor c1 c2) T.vecs = zeroVec := by
    rw [linComb_vecXor, heq, vecXor_self]
  have hc0 := T.linComb_eq_zero_imp (vecXor c1 c2) hdiff
  funext a
  have ha : xor (c1 a) (c2 a) = false := congrFun hc0 a
  exact (xor_eq_false_iff_eq _ _).mp ha

/-- Step constructor adding one new linearly independent `B`-orthogonal vector via `F_2`
    Gaussian elimination against `j * n` polar rows + `j` echelon pivot-clearing rows. -/
def extendEchelonIsotropic {n N j : Nat}
    (Qs : Fin n → ((Fin N → Bool) → Bool))
    (hQs : ∀ r : Fin n, IsQuadratic (Qs r))
    (T : EchelonIsotropicTuple n N Qs j)
    (hj : j * n + j < N) :
    EchelonIsotropicTuple n N Qs (j + 1) :=
  let M : Fin (j * n + j) → Fin N → Bool := fun idx =>
    if h : idx.val < j * n then
      have hn : 0 < n := by
        cases n with
        | zero => simp at h
        | succ n' => exact Nat.succ_pos n'
      have ha : idx.val / n < j := (Nat.div_lt_iff_lt_mul hn).mpr h
      have hr : idx.val % n < n := Nat.mod_lt _ hn
      polarRow (Qs ⟨idx.val % n, hr⟩) (T.vecs ⟨idx.val / n, ha⟩)
    else
      stdBasisBool (T.pivots ⟨idx.val - j * n, by omega⟩)
  let w : Fin N → Bool := findKernelVecF2Rect hj M
  let pLast : Fin N :=
    match hm : findRowTrue w with
    | some p => p
    | none =>
        False.elim (by
          obtain ⟨q, hq⟩ := findKernelVecF2Rect_nonzero hj M
          have hfalse := findRowTrue_none w hm q
          change w q = true at hq
          rw [hq] at hfalse
          cases hfalse)
  { vecs := fun a => if ha : a.val < j then T.vecs ⟨a.val, ha⟩ else w
    pivots := fun a => if ha : a.val < j then T.pivots ⟨a.val, ha⟩ else pLast
    pivot_diag := by
      intro a
      by_cases ha : a.val < j
      · simp [ha, T.pivot_diag ⟨a.val, ha⟩]
      · simp only [ha, ↓reduceDIte]
        dsimp only [pLast]
        split
        · next p hm => exact findRowTrue_some w hm
        · next hm =>
            exfalso
            obtain ⟨q, hq⟩ := findKernelVecF2Rect_nonzero hj M
            have hfalse := findRowTrue_none w hm q
            change w q = true at hq
            rw [hq] at hfalse
            cases hfalse
    pivot_upper := by
      intro a b hab
      have ha : a.val < j := by omega
      by_cases hb : b.val < j
      · simp [ha, hb]
        exact T.pivot_upper ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
      · simp only [ha, hb, ↓reduceDIte]
        let idx : Fin (j * n + j) := ⟨j * n + a.val, by omega⟩
        have hspec := findKernelVecF2Rect_spec hj M idx
        have hMidx : M idx = stdBasisBool (T.pivots ⟨a.val, ha⟩) := by
          dsimp only [M, idx]
          have hnot : ¬ (j * n + a.val < j * n) := by omega
          simp only [hnot, ↓reduceDIte]
          have hfin : (⟨j * n + a.val - j * n, by omega⟩ : Fin j) = ⟨a.val, ha⟩ := by
            apply Fin.ext
            dsimp only []
            omega
          rw [hfin]
        rw [hMidx, dotBool_stdBasis_left] at hspec
        exact hspec
    isotropic := by
      intro r a b hab
      have ha : a.val < j := by omega
      by_cases hb : b.val < j
      · simp [ha, hb]
        exact T.isotropic r ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
      · simp only [ha, hb, ↓reduceDIte]
        have hlt_mul : a.val * n + r.val < j * n := by
          have hle : a.val + 1 ≤ j := ha
          calc a.val * n + r.val
              < a.val * n + n := Nat.add_lt_add_left r.isLt (a.val * n)
            _ = (a.val + 1) * n := (Nat.succ_mul a.val n).symm
            _ ≤ j * n := Nat.mul_le_mul_right n hle
        let idx : Fin (j * n + j) := ⟨a.val * n + r.val, by omega⟩
        have hspec := findKernelVecF2Rect_spec hj M idx
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        have hdiv : (a.val * n + r.val) / n = a.val := by
          rw [Nat.mul_comm a.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hmod : (a.val * n + r.val) % n = r.val := by
          rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        have hMidx : M idx = polarRow (Qs r) (T.vecs ⟨a.val, ha⟩) := by
          dsimp only [M, idx]
          simp only [hlt_mul, ↓reduceDIte]
          have hr_eq : (⟨(a.val * n + r.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = r :=
            Fin.ext hmod
          have ha_eq :
              (⟨(a.val * n + r.val) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hlt_mul⟩ : Fin j) =
                ⟨a.val, ha⟩ :=
            Fin.ext hdiv
          rw [hr_eq, ha_eq]
        rw [hMidx] at hspec
        rw [B_eq_dotBool_polarRow (hQs r)]
        exact hspec }

/-- Computably build an `s`-vector echelon common-isotropic tuple whenever every step `j < s`
    satisfies `j * (n + 1) < N`. -/
def buildEchelonIsotropic (n N : Nat)
    (Qs : Fin n → ((Fin N → Bool) → Bool))
    (hQs : ∀ r : Fin n, IsQuadratic (Qs r)) :
    (s : Nat) → (∀ j : Nat, j < s → j * n + j < N) → EchelonIsotropicTuple n N Qs s
  | 0, _ =>
      { vecs := Fin.elim0
        pivots := Fin.elim0
        pivot_diag := fun a => Fin.elim0 a
        pivot_upper := fun a => Fin.elim0 a
        isotropic := fun _ a => Fin.elim0 a }
  | s + 1, hbound =>
      let prev := buildEchelonIsotropic n N Qs hQs s (fun j hj => hbound j (Nat.lt_succ_of_lt hj))
      extendEchelonIsotropic Qs hQs prev (hbound s (Nat.lt_succ_self s))

/-- **Constructive Common-Isotropic-Subspace Existence & Linearization Theorem**:
    Whenever `1 ≤ s` and `(s - 1) * (n + 1) < N`, any family of `n` quadratic `F_2` polynomials
    `Qs : Fin n → (F_2^N → F_2)` admits an explicitly computable `s`-dimensional subspace
    (`linComb · v` injective) on which all `n` polynomials are simultaneously affine. -/
theorem exists_common_isotropic_subspace_f2 {n s N : Nat}
    (hs : 1 ≤ s) (hN : (s - 1) * (n + 1) < N)
    (Qs : Fin n → ((Fin N → Bool) → Bool))
    (hQs : ∀ r : Fin n, IsQuadratic (Qs r)) :
    ∃ v : Fin s → (Fin N → Bool),
      (∀ c1 c2 : Fin s → Bool, linComb c1 v = linComb c2 v → c1 = c2) ∧
      (∀ (r : Fin n) (j k : Fin s), j.val < k.val → B (Qs r) (v j) (v k) = false) ∧
      (∀ (r : Fin n) (c : Fin s → Bool),
        Qs r (linComb c v) = xor (Qs r zeroVec) (dotBool (isotropicLinMat Qs v r) c)) := by
  have hstep : ∀ j : Nat, j < s → j * n + j < N := by
    intro j hj
    have hjle : j ≤ s - 1 := by omega
    calc j * n + j
        = j * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ (s - 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) hjle
      _ < N := hN
  let T := buildEchelonIsotropic n N Qs hQs s hstep
  refine ⟨T.vecs, T.linComb_injective, T.isotropic, ?_⟩
  intro r c
  rw [quadratic_linearizes_on_isotropic_span (hQs r) T.vecs (T.isotropic r) c, dotBool_comm]
  rfl

/-- **`N ≥ n^2` Guaranteed `n`-Dimensional Isotropic Linearization Corollary**:
    For any `1 ≤ n` and `n * n ≤ N`, `(n - 1) * (n + 1) = n^2 - 1 < N`, so every system of `n`
    quadratic Boolean equations in `N ≥ n^2` variables possesses an `n`-dimensional subspace on
    which all `n` quadratic equations collapse identically to `n` affine linear equations. -/
theorem exists_n_dim_isotropic_subspace_of_sq_le {n N : Nat}
    (hn : 1 ≤ n) (hN : n * n ≤ N)
    (Qs : Fin n → ((Fin N → Bool) → Bool))
    (hQs : ∀ r : Fin n, IsQuadratic (Qs r)) :
    ∃ v : Fin n → (Fin N → Bool),
      (∀ c1 c2 : Fin n → Bool, linComb c1 v = linComb c2 v → c1 = c2) ∧
      (∀ (r : Fin n) (j k : Fin n), j.val < k.val → B (Qs r) (v j) (v k) = false) ∧
      (∀ (r : Fin n) (c : Fin n → Bool),
        Qs r (linComb c v) = xor (Qs r zeroVec) (dotBool (isotropicLinMat Qs v r) c)) := by
  have hlt : (n - 1) * (n + 1) < N := by
    have hsq : (n - 1) * (n + 1) + 1 = n * n := by
      cases n with
      | zero => omega
      | succ m =>
          simp only [Nat.add_sub_cancel]
          calc m * (m + 1 + 1) + 1
              = m * ((m + 1) + 1) + 1 := rfl
            _ = m * (m + 1) + m * 1 + 1 := by rw [Nat.mul_add]
            _ = (m * m + m * 1) + m * 1 + 1 := by rw [Nat.mul_add]
            _ = (m * m + 1 * m) + (m + 1) * 1 := by omega
            _ = m * (m + 1) + 1 * (m + 1) := by
                rw [Nat.mul_add, Nat.one_mul, Nat.mul_one]
                omega
            _ = (m + 1) * (m + 1) := (Nat.add_mul m 1 (m + 1)).symm
    omega
  exact exists_common_isotropic_subspace_f2 hn hlt Qs hQs

/-- **Generic `F_2`-Linear Parameterized Pinning Core (`m ≥ 4(n - k)`)**:
    Abstract `F_2`-linear core underlying Reed–Solomon root-pinning: given any `2 * (n - k)`
    `F_2`-linear evaluation pullbacks
    `evalRem : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool) → (Fin m → Bool)` and quadratic
    hashes `hashesRem`, the bound `4 * (n - k) ≤ m` (`k < n`) implies
    `(2 * (n - k))^2 ≤ (n - k) * m`, guaranteeing an explicit `2 * (n - k)`-dimensional common
    isotropic subspace. The rate hypothesis `hrate : n ≤ 2 * k` is unused by this abstract linear
    core; see `reed_solomon_root_factored_pinned_isotropic_subspace` below for the end-to-end
    `F_{2^m}` polynomial root-factorization theorem where `hrate : n ≤ 2 * k` is load-bearing for
    the Reed–Solomon degree bound `(2 * k - n) + (n - k) = k`. -/
theorem reed_solomon_pinned_isotropic_subspace {n k m : Nat}
    (hrate : n ≤ 2 * k) (hkn : k < n) (hm : 4 * (n - k) ≤ m)
    (evalRem : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool) → (Fin m → Bool))
    (hLin0 : ∀ i, evalRem i zeroVec = zeroVec)
    (hLinXor : ∀ i u w, evalRem i (vecXor u w) = vecXor (evalRem i u) (evalRem i w))
    (hashesRem : Fin (2 * (n - k)) → ((Fin m → Bool) → Bool))
    (hQuadHashes : ∀ i, IsQuadratic (hashesRem i)) :
    let QsRem : Fin (2 * (n - k)) → ((Fin ((n - k) * m) → Bool) → Bool) :=
      fun i y => hashesRem i (evalRem i y)
    ∃ v : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool),
      (∀ c1 c2, linComb c1 v = linComb c2 v → c1 = c2) ∧
      (∀ i j l, j.val < l.val → B (QsRem i) (v j) (v l) = false) ∧
      (∀ i c, QsRem i (linComb c v) =
        xor (QsRem i zeroVec) (dotBool (isotropicLinMat QsRem v i) c)) := by
  let d := n - k
  have hd_pos : 1 ≤ 2 * d := by dsimp only [d]; omega
  have hsq : (2 * d) * (2 * d) ≤ d * m := by
    have h4 : (2 * d) * (2 * d) = d * (4 * d) := by
      calc (2 * d) * (2 * d)
          = 2 * d * (2 * d) := rfl
        _ = d * 2 * (2 * d) := by rw [Nat.mul_comm 2 d]
        _ = d * (2 * (2 * d)) := Nat.mul_assoc d 2 (2 * d)
        _ = d * ((2 * 2) * d) := by rw [Nat.mul_assoc 2 2 d]
        _ = d * (4 * d) := rfl
    rw [h4]
    exact Nat.mul_le_mul_left d hm
  have hQsRem : ∀ i : Fin (2 * (n - k)), IsQuadratic (fun y => hashesRem i (evalRem i y)) :=
    fun i => (hQuadHashes i).comp_linear (evalRem i) (hLin0 i) (hLinXor i)
  let _ := hrate
  exact exists_n_dim_isotropic_subspace_of_sq_le hd_pos hsq
    (fun i y => hashesRem i (evalRem i y)) hQsRem

/-! #### Explicit `F_{2^m}` Polynomial Algebra and End-to-End Reed–Solomon Root Factorization -/

/-- Commutative characteristic-2 algebra / extension-field multiplication structure on
    `Fin m → Bool` (`zero := zeroVec`, addition `:= vecXor`). -/
structure F2FieldMul (m : Nat) where
  mul : (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool)
  one : Fin m → Bool
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_zeroVec_left : ∀ a, mul zeroVec a = zeroVec
  mul_zeroVec_right : ∀ a, mul a zeroVec = zeroVec
  left_distrib_vecXor : ∀ a b c, mul a (vecXor b c) = vecXor (mul a b) (mul a c)
  right_distrib_vecXor : ∀ a b c, mul (vecXor a b) c = vecXor (mul a c) (mul b c)

/-- Base field `GF(2)` (`m = 1`) as a concrete `F2FieldMul 1` instance via `Bool.and`. -/
def f2FieldMul1 : F2FieldMul 1 where
  mul a b := fun i => a i && b i
  one := fun _ => true
  mul_comm a b := by funext i; exact Bool.and_comm (a i) (b i)
  mul_assoc a b c := by funext i; exact Bool.and_assoc (a i) (b i) (c i)
  one_mul a := by funext i; exact Bool.true_and (a i)
  mul_one a := by funext i; exact Bool.and_true (a i)
  mul_zeroVec_left a := by funext i; exact Bool.false_and (a i)
  mul_zeroVec_right a := by funext i; exact Bool.and_false (a i)
  left_distrib_vecXor a b c := by funext i; exact and_xor_distrib_l (a i) (b i) (c i)
  right_distrib_vecXor a b c := by funext i; exact and_xor_distrib_r (a i) (b i) (c i)

private def vec4OfBits (x0 x1 x2 x3 : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨n + 4, h⟩ => False.elim (by omega)

private theorem eq_vec4OfBits (a : Fin 4 → Bool) :
    a = vec4OfBits (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) (a ⟨2, by decide⟩) (a ⟨3, by decide⟩) := by
  funext ⟨i, hi⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => omega

private def gf16MonomialMod : Nat → (Fin 4 → Bool)
  | 0 => vec4OfBits true false false false
  | 1 => vec4OfBits false true false false
  | 2 => vec4OfBits false false true false
  | 3 => vec4OfBits false false false true
  | 4 => vec4OfBits true true false false
  | 5 => vec4OfBits false true true false
  | _ => vec4OfBits false false true true

private def gf16BasisMul (i j : Fin 4) : Fin 4 → Bool :=
  gf16MonomialMod (i.val + j.val)

/-- Bilinear multiplication in `GF(16) = F_2[T] / (T^4 + T + 1)` on `Fin 4 → Bool`, matching the
    irreducible modulus `0b10011` (`T^4 + T + 1`) in `rust/src/mq_yz.rs`. -/
def gf16Mul (a b : Fin 4 → Bool) : Fin 4 → Bool :=
  fun k => boolParity (fun i : Fin 4 => boolParity (fun j : Fin 4 =>
    (a i && b j) && gf16BasisMul i j k))

private theorem gf16Mul_zeroVec_left (a : Fin 4 → Bool) : gf16Mul zeroVec a = zeroVec := by
  funext k
  unfold gf16Mul zeroVec
  rw [boolParity_congr (g := fun _ => false) (fun i => by simp [boolParity_false])]
  exact boolParity_false

private theorem gf16Mul_zeroVec_right (a : Fin 4 → Bool) : gf16Mul a zeroVec = zeroVec := by
  funext k
  unfold gf16Mul zeroVec
  rw [boolParity_congr (g := fun _ => false) (fun i => by simp [boolParity_false])]
  exact boolParity_false

private theorem gf16Mul_left_distrib (a b c : Fin 4 → Bool) :
    gf16Mul a (vecXor b c) = vecXor (gf16Mul a b) (gf16Mul a c) := by
  funext k
  unfold gf16Mul vecXor
  rw [← boolParity_xor]
  apply boolParity_congr
  intro i
  rw [← boolParity_xor]
  apply boolParity_congr
  intro j
  cases a i <;> cases b j <;> cases c j <;> cases gf16BasisMul i j k <;> rfl

private theorem gf16Mul_right_distrib (a b c : Fin 4 → Bool) :
    gf16Mul (vecXor a b) c = vecXor (gf16Mul a c) (gf16Mul b c) := by
  funext k
  unfold gf16Mul vecXor
  rw [← boolParity_xor]
  apply boolParity_congr
  intro i
  rw [← boolParity_xor]
  apply boolParity_congr
  intro j
  cases a i <;> cases b i <;> cases c j <;> cases gf16BasisMul i j k <;> rfl

private theorem gf16Mul_scale_left (s : Bool) (a b : Fin 4 → Bool) :
    gf16Mul (vecScaleBool s a) b = vecScaleBool s (gf16Mul a b) := by
  cases s
  · rw [vecScaleBool_false, vecScaleBool_false, gf16Mul_zeroVec_left]
  · rw [vecScaleBool_true, vecScaleBool_true]

private theorem gf16Mul_scale_right (a : Fin 4 → Bool) (s : Bool) (b : Fin 4 → Bool) :
    gf16Mul a (vecScaleBool s b) = vecScaleBool s (gf16Mul a b) := by
  cases s
  · rw [vecScaleBool_false, vecScaleBool_false, gf16Mul_zeroVec_right]
  · rw [vecScaleBool_true, vecScaleBool_true]

private theorem gf16Mul_linComb_left {s : Nat} (c : Fin s → Bool)
    (v : Fin s → (Fin 4 → Bool)) (b : Fin 4 → Bool) :
    gf16Mul (linComb c v) b = linComb c (fun j => gf16Mul (v j) b) := by
  induction s with
  | zero =>
      rw [linComb_zero, linComb_zero, gf16Mul_zeroVec_left]
  | succ s ih =>
      rw [linComb_succ, gf16Mul_right_distrib, ih, gf16Mul_scale_left]
      rfl

private theorem gf16Mul_linComb_right {s : Nat} (a : Fin 4 → Bool)
    (c : Fin s → Bool) (v : Fin s → (Fin 4 → Bool)) :
    gf16Mul a (linComb c v) = linComb c (fun j => gf16Mul a (v j)) := by
  induction s with
  | zero =>
      rw [linComb_zero, linComb_zero, gf16Mul_zeroVec_right]
  | succ s ih =>
      rw [linComb_succ, gf16Mul_left_distrib, ih, gf16Mul_scale_right]
      rfl

private theorem gf16Mul_stdBasis (i j : Fin 4) :
    gf16Mul (stdBasisBool i) (stdBasisBool j) = gf16BasisMul i j := by
  funext k
  revert i j k
  decide

private theorem gf16Mul_basis_assoc (i j l : Fin 4) :
    gf16Mul (gf16Mul (stdBasisBool i) (stdBasisBool j)) (stdBasisBool l) =
      gf16Mul (stdBasisBool i) (gf16Mul (stdBasisBool j) (stdBasisBool l)) := by
  funext k
  revert i j l k
  decide

/-- Concrete extension-field instance `GF(16)` (`m = 4`), inhabiting `4 * (n - k) ≤ m` at
    `n - k = 1` (e.g. `[n = 3, k = 2]` or `[n = 16, k = 15]`). -/
def gf16FieldMul : F2FieldMul 4 where
  mul := gf16Mul
  one := stdBasisBool ⟨0, by decide⟩
  mul_comm a b := by
    funext k
    unfold gf16Mul
    rw [boolParity_comm]
    apply boolParity_congr
    intro j
    apply boolParity_congr
    intro i
    have hsym : gf16BasisMul i j k = gf16BasisMul j i k := by
      unfold gf16BasisMul
      rw [Nat.add_comm]
    rw [Bool.and_comm (a i) (b j), hsym]
  mul_assoc a b c := by
    conv => lhs; rw [vec_eq_linComb_stdBasisBool a, vec_eq_linComb_stdBasisBool b,
                     vec_eq_linComb_stdBasisBool c]
    conv => rhs; rw [vec_eq_linComb_stdBasisBool a, vec_eq_linComb_stdBasisBool b,
                     vec_eq_linComb_stdBasisBool c]
    simp only [gf16Mul_linComb_left, gf16Mul_linComb_right, gf16Mul_basis_assoc]
  one_mul a := by
    conv => lhs; rw [vec_eq_linComb_stdBasisBool a]
    rw [gf16Mul_linComb_right]
    have hid : (fun j : Fin 4 => gf16Mul (stdBasisBool ⟨0, by decide⟩) (stdBasisBool j)) =
        stdBasisBool := by
      funext j k
      revert j k
      decide
    rw [hid, ← vec_eq_linComb_stdBasisBool a]
  mul_one a := by
    conv => lhs; rw [vec_eq_linComb_stdBasisBool a]
    rw [gf16Mul_linComb_left]
    have hid : (fun j : Fin 4 => gf16Mul (stdBasisBool j) (stdBasisBool ⟨0, by decide⟩)) =
        stdBasisBool := by
      funext j k
      revert j k
      decide
    rw [hid, ← vec_eq_linComb_stdBasisBool a]
  mul_zeroVec_left := gf16Mul_zeroVec_left
  mul_zeroVec_right := gf16Mul_zeroVec_right
  left_distrib_vecXor := gf16Mul_left_distrib
  right_distrib_vecXor := gf16Mul_right_distrib

private def bitsOfFin16 (u : Fin 16) : Fin 4 → Bool :=
  fun i => decide ((u.val / 2 ^ i.val) % 2 = 1)

private def fin16OfBits (a : Fin 4 → Bool) : Fin 16 :=
  ⟨(if a ⟨0, by decide⟩ then 1 else 0) +
   (if a ⟨1, by decide⟩ then 2 else 0) +
   (if a ⟨2, by decide⟩ then 4 else 0) +
   (if a ⟨3, by decide⟩ then 8 else 0), by
    cases a ⟨0, by decide⟩ <;> cases a ⟨1, by decide⟩ <;>
      cases a ⟨2, by decide⟩ <;> cases a ⟨3, by decide⟩ <;> decide⟩

private theorem bitsOfFin16_fin16OfBits (a : Fin 4 → Bool) :
    bitsOfFin16 (fin16OfBits a) = a := by
  rw [eq_vec4OfBits a]
  generalize a ⟨0, by decide⟩ = a0; generalize a ⟨1, by decide⟩ = a1
  generalize a ⟨2, by decide⟩ = a2; generalize a ⟨3, by decide⟩ = a3
  funext i
  revert a0 a1 a2 a3 i
  decide

/-- Integral-domain / field non-degeneracy of `gf16Mul`: `GF(16)` has no zero divisors. -/
theorem gf16Mul_no_zero_divisors (a b : Fin 4 → Bool)
    (h : gf16Mul a b = zeroVec) : a = zeroVec ∨ b = zeroVec := by
  have h16 : ∀ u v : Fin 16,
      (∀ k : Fin 4, gf16Mul (bitsOfFin16 u) (bitsOfFin16 v) k = false) →
      u = ⟨0, by decide⟩ ∨ v = ⟨0, by decide⟩ := by
    decide
  rw [← bitsOfFin16_fin16OfBits a, ← bitsOfFin16_fin16OfBits b] at h
  rcases h16 (fin16OfBits a) (fin16OfBits b) (fun k => congrFun h k) with hu | hv
  · left
    rw [← bitsOfFin16_fin16OfBits a, hu]
    funext k; revert k; decide
  · right
    rw [← bitsOfFin16_fin16OfBits b, hv]
    funext k; revert k; decide

/-- Evaluate an `F_{2^m}` polynomial `coeffs = [c_0, c_1, ..., c_{d-1}]` (`∑_{j < d} c_j x^j`)
    at `x ∈ F_{2^m}` via Horner's rule over `F : F2FieldMul m`. -/
def f2mPolyEval {m : Nat} (F : F2FieldMul m) :
    List (Fin m → Bool) → (Fin m → Bool) → (Fin m → Bool)
  | [], _ => zeroVec
  | c :: cs, x => vecXor c (F.mul x (f2mPolyEval F cs x))

/-- Coefficientwise `F_{2^m}` polynomial addition. -/
def f2mPolyAdd {m : Nat} :
    List (Fin m → Bool) → List (Fin m → Bool) → List (Fin m → Bool)
  | [], qs => qs
  | p :: ps, [] => p :: ps
  | p :: ps, q :: qs => vecXor p q :: f2mPolyAdd ps qs

theorem f2mPolyAdd_length {m : Nat} :
    ∀ (ps qs : List (Fin m → Bool)),
      (f2mPolyAdd ps qs).length = max ps.length qs.length
  | [], qs => by simp [f2mPolyAdd]
  | p :: ps, [] => by simp [f2mPolyAdd]
  | p :: ps, q :: qs => by
      simp only [f2mPolyAdd, List.length_cons, f2mPolyAdd_length ps qs]
      omega

theorem f2mPolyEval_add {m : Nat} (F : F2FieldMul m) :
    ∀ (ps qs : List (Fin m → Bool)) (x : Fin m → Bool),
      f2mPolyEval F (f2mPolyAdd ps qs) x =
        vecXor (f2mPolyEval F ps x) (f2mPolyEval F qs x)
  | [], qs, x => by
      simp only [f2mPolyAdd, f2mPolyEval]
      exact (vecXor_zero_left _).symm
  | p :: ps, [], x => by
      simp only [f2mPolyAdd, f2mPolyEval]
      exact (vecXor_zero_right _).symm
  | p :: ps, q :: qs, x => by
      simp only [f2mPolyAdd, f2mPolyEval]
      rw [f2mPolyEval_add F ps qs x, F.left_distrib_vecXor]
      funext i
      unfold vecXor
      cases p i <;> cases q i <;>
        cases (F.mul x (f2mPolyEval F ps x)) i <;>
        cases (F.mul x (f2mPolyEval F qs x)) i <;> rfl

theorem f2mPolyEval_scale {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool) :
    ∀ (ps : List (Fin m → Bool)) (x : Fin m → Bool),
      f2mPolyEval F (ps.map (F.mul α)) x = F.mul α (f2mPolyEval F ps x)
  | [], _ => by
      simp only [List.map, f2mPolyEval]
      exact (F.mul_zeroVec_right α).symm
  | p :: ps, x => by
      simp only [List.map, f2mPolyEval]
      rw [f2mPolyEval_scale F α ps x]
      have hcomm : F.mul x (F.mul α (f2mPolyEval F ps x)) =
          F.mul α (F.mul x (f2mPolyEval F ps x)) := by
        rw [← F.mul_assoc, F.mul_comm x α, F.mul_assoc]
      rw [hcomm, ← F.left_distrib_vecXor]

/-- Multiply an `F_{2^m}` polynomial `ps` by the monic linear factor `(X ⊕ α)`. -/
def f2mPolyMulLinear {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    (ps : List (Fin m → Bool)) : List (Fin m → Bool) :=
  f2mPolyAdd (zeroVec :: ps) (ps.map (F.mul α))

theorem f2mPolyMulLinear_length {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    (ps : List (Fin m → Bool)) :
    (f2mPolyMulLinear F α ps).length = ps.length + 1 := by
  unfold f2mPolyMulLinear
  rw [f2mPolyAdd_length, List.length_cons, List.length_map]
  omega

theorem f2mPolyEval_mulLinear {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    (ps : List (Fin m → Bool)) (x : Fin m → Bool) :
    f2mPolyEval F (f2mPolyMulLinear F α ps) x =
      F.mul (vecXor x α) (f2mPolyEval F ps x) := by
  unfold f2mPolyMulLinear
  rw [f2mPolyEval_add, f2mPolyEval, vecXor_zero_left, f2mPolyEval_scale,
      ← F.right_distrib_vecXor]

theorem f2mPolyEval_mulLinear_root {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    (ps : List (Fin m → Bool)) :
    f2mPolyEval F (f2mPolyMulLinear F α ps) α = zeroVec := by
  rw [f2mPolyEval_mulLinear, vecXor_self, F.mul_zeroVec_left]

theorem f2mPolyMulLinear_add {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    (ps qs : List (Fin m → Bool)) (hlen : ps.length = qs.length) :
    f2mPolyMulLinear F α (f2mPolyAdd ps qs) =
      f2mPolyAdd (f2mPolyMulLinear F α ps) (f2mPolyMulLinear F α qs) := by
  have haux : ∀ (d1 d2 : Fin m → Bool) (as bs : List (Fin m → Bool)),
      as.length = bs.length →
      f2mPolyAdd (vecXor d1 d2 :: f2mPolyAdd as bs) ((f2mPolyAdd as bs).map (F.mul α)) =
        f2mPolyAdd (f2mPolyAdd (d1 :: as) (as.map (F.mul α)))
                   (f2mPolyAdd (d2 :: bs) (bs.map (F.mul α))) := by
    intro d1 d2 as
    induction as generalizing d1 d2 with
    | nil =>
        intro bs hbs
        cases bs with
        | nil => rfl
        | cons _ _ => cases hbs
    | cons a as ih =>
        intro bs hbs
        cases bs with
        | nil => cases hbs
        | cons b bs =>
            have hbs' : as.length = bs.length := Nat.succ.inj hbs
            dsimp only [f2mPolyAdd, List.map]
            rw [F.left_distrib_vecXor, ih a b bs hbs']
            apply congrArg (· :: _)
            funext i
            unfold vecXor
            cases d1 i <;> cases d2 i <;> cases (F.mul α a) i <;> cases (F.mul α b) i <;> rfl
  have hz : (zeroVec : Fin m → Bool) = vecXor zeroVec zeroVec := (vecXor_self zeroVec).symm
  unfold f2mPolyMulLinear
  conv => lhs; rw [hz]
  exact haux zeroVec zeroVec ps qs hlen

private theorem f2mPolyMulLinear_inj_aux {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool) :
    ∀ (as : List (Fin m → Bool)) (d1 d2 : Fin m → Bool) (bs : List (Fin m → Bool)),
      as.length = bs.length →
      f2mPolyAdd (d1 :: as) (as.map (F.mul α)) = f2mPolyAdd (d2 :: bs) (bs.map (F.mul α)) →
      d1 = d2 ∧ as = bs
  | [], d1, d2, [], _, heq => by
      dsimp only [f2mPolyAdd, List.map] at heq
      exact ⟨(List.cons.inj heq).1, rfl⟩
  | [], _, _, _ :: _, hlen, _ => by cases hlen
  | _ :: _, _, _, [], hlen, _ => by cases hlen
  | a :: as, d1, d2, b :: bs, hlen, heq => by
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      dsimp only [f2mPolyAdd, List.map] at heq
      obtain ⟨hhead, htail⟩ := List.cons.inj heq
      obtain ⟨hab, hasbs⟩ := f2mPolyMulLinear_inj_aux F α as a b bs hlen' htail
      subst hab
      subst hasbs
      have hd : d1 = d2 := by
        calc d1 = vecXor (vecXor d1 (F.mul α a)) (F.mul α a) := (vecXor_cancel_right d1 _).symm
          _ = vecXor (vecXor d2 (F.mul α a)) (F.mul α a) := by rw [hhead]
          _ = d2 := vecXor_cancel_right d2 _
      exact ⟨hd, rfl⟩

theorem f2mPolyMulLinear_injective {m : Nat} (F : F2FieldMul m) (α : Fin m → Bool)
    {ps qs : List (Fin m → Bool)} (hlen : ps.length = qs.length)
    (heq : f2mPolyMulLinear F α ps = f2mPolyMulLinear F α qs) : ps = qs :=
  (f2mPolyMulLinear_inj_aux F α ps zeroVec zeroVec qs hlen heq).2

/-- Multiply `ps` by a finite product of `r` monic linear factors `∏_{t : Fin r} (X ⊕ αs t)`. -/
def f2mMulLinearFactors {m : Nat} (F : F2FieldMul m) :
    {r : Nat} → (Fin r → (Fin m → Bool)) → List (Fin m → Bool) → List (Fin m → Bool)
  | 0, _, ps => ps
  | r + 1, αs, ps =>
      f2mPolyMulLinear F (αs (Fin.last r))
        (f2mMulLinearFactors F (fun t : Fin r => αs t.castSucc) ps)

/-- Field-element evaluation `∏_{t : Fin r} (x ⊕ αs t)` of the vanishing factor product. -/
def f2mVanishingProd {m : Nat} (F : F2FieldMul m) :
    {r : Nat} → (Fin r → (Fin m → Bool)) → (Fin m → Bool) → (Fin m → Bool)
  | 0, _, _ => F.one
  | r + 1, αs, x =>
      F.mul (vecXor x (αs (Fin.last r)))
        (f2mVanishingProd F (fun t : Fin r => αs t.castSucc) x)

theorem f2mMulLinearFactors_length {m : Nat} (F : F2FieldMul m) :
    ∀ {r : Nat} (αs : Fin r → (Fin m → Bool)) (ps : List (Fin m → Bool)),
      (f2mMulLinearFactors F αs ps).length = r + ps.length
  | 0, _, ps => by simp [f2mMulLinearFactors]
  | r + 1, αs, ps => by
      simp only [f2mMulLinearFactors, f2mPolyMulLinear_length,
        f2mMulLinearFactors_length F (fun t : Fin r => αs t.castSucc) ps]
      omega

theorem f2mMulLinearFactors_injective {m : Nat} (F : F2FieldMul m) :
    ∀ {r : Nat} (αs : Fin r → (Fin m → Bool)) {ps qs : List (Fin m → Bool)},
      ps.length = qs.length →
      f2mMulLinearFactors F αs ps = f2mMulLinearFactors F αs qs →
      ps = qs
  | 0, _, _, _, _, heq => heq
  | r + 1, αs, ps, qs, hlen, heq => by
      simp only [f2mMulLinearFactors] at heq
      have hlen' :
          (f2mMulLinearFactors F (fun t : Fin r => αs t.castSucc) ps).length =
          (f2mMulLinearFactors F (fun t : Fin r => αs t.castSucc) qs).length := by
        rw [f2mMulLinearFactors_length, f2mMulLinearFactors_length, hlen]
      have hinner := f2mPolyMulLinear_injective F (αs (Fin.last r)) hlen' heq
      exact f2mMulLinearFactors_injective F (fun t : Fin r => αs t.castSucc) hlen hinner

theorem f2mPolyEval_mulLinearFactors {m : Nat} (F : F2FieldMul m) :
    ∀ {r : Nat} (αs : Fin r → (Fin m → Bool)) (ps : List (Fin m → Bool)) (x : Fin m → Bool),
      f2mPolyEval F (f2mMulLinearFactors F αs ps) x =
        F.mul (f2mVanishingProd F αs x) (f2mPolyEval F ps x)
  | 0, _, ps, x => by
      simp only [f2mMulLinearFactors, f2mVanishingProd]
      exact (F.one_mul _).symm
  | r + 1, αs, ps, x => by
      simp only [f2mMulLinearFactors, f2mVanishingProd, f2mPolyEval_mulLinear,
        f2mPolyEval_mulLinearFactors F (fun t : Fin r => αs t.castSucc) ps x]
      rw [← F.mul_assoc]

theorem f2mVanishingProd_root {m : Nat} (F : F2FieldMul m) :
    ∀ {r : Nat} (αs : Fin r → (Fin m → Bool)) (t : Fin r),
      f2mVanishingProd F αs (αs t) = zeroVec
  | 0, _, t => Fin.elim0 t
  | r + 1, αs, t => by
      simp only [f2mVanishingProd]
      refine Fin.lastCases ?_ (fun t0 => ?_) t
      · rw [vecXor_self, F.mul_zeroVec_left]
      · rw [f2mVanishingProd_root F (fun s : Fin r => αs s.castSucc) t0, F.mul_zeroVec_right]

/-- Unpack a bit-vector `y : Fin (d * m) → Bool` into `d` coefficients in `Fin m → Bool`
    representing a quotient polynomial `Q_y(X)` of degree `< d`. -/
def unpackF2mCoeffs : (d m : Nat) → (Fin (d * m) → Bool) → List (Fin m → Bool)
  | 0, _, _ => []
  | d + 1, m, y =>
      let head : Fin m → Bool := fun b =>
        y ⟨b.val, by
          have : 1 * m ≤ (d + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos d)
          omega⟩
      let tail : Fin (d * m) → Bool := fun idx =>
        y ⟨m + idx.val, by
          have : (d + 1) * m = m + d * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega⟩
      head :: unpackF2mCoeffs d m tail

theorem unpackF2mCoeffs_length :
    ∀ (d m : Nat) (y : Fin (d * m) → Bool), (unpackF2mCoeffs d m y).length = d
  | 0, _, _ => rfl
  | d + 1, m, y => by
      simp only [unpackF2mCoeffs, List.length_cons, unpackF2mCoeffs_length d m]

theorem unpackF2mCoeffs_injective :
    ∀ (d m : Nat) {y1 y2 : Fin (d * m) → Bool},
      unpackF2mCoeffs d m y1 = unpackF2mCoeffs d m y2 → y1 = y2
  | 0, _, y1, y2, _ => by
      funext idx
      exact Fin.elim0 (by simpa using idx)
  | d + 1, m, y1, y2, heq => by
      simp only [unpackF2mCoeffs, List.cons.injEq] at heq
      obtain ⟨hhead, htail⟩ := heq
      have hrec := unpackF2mCoeffs_injective d m htail
      funext ⟨i, hi⟩
      by_cases him : i < m
      · exact congrFun hhead ⟨i, him⟩
      · have hsub : i - m < d * m := by
          have : (d + 1) * m = m + d * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        have hidx := congrFun hrec ⟨i - m, hsub⟩
        dsimp only at hidx
        have heqi : m + (i - m) = i := by omega
        have hfin : (⟨m + (i - m), by
            have : (d + 1) * m = m + d * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            omega⟩ : Fin ((d + 1) * m)) = ⟨i, hi⟩ := Fin.ext heqi
        rwa [hfin] at hidx

theorem unpackF2mCoeffs_vecXor :
    ∀ (d m : Nat) (u w : Fin (d * m) → Bool),
      unpackF2mCoeffs d m (vecXor u w) =
        f2mPolyAdd (unpackF2mCoeffs d m u) (unpackF2mCoeffs d m w)
  | 0, _, _, _ => rfl
  | d + 1, m, u, w => by
      simp only [unpackF2mCoeffs, f2mPolyAdd]
      congr 1
      exact unpackF2mCoeffs_vecXor d m _ _

theorem f2mPolyEval_unpack_zeroVec {m : Nat} (F : F2FieldMul m) :
    ∀ (d : Nat) (x : Fin m → Bool),
      f2mPolyEval F (unpackF2mCoeffs d m zeroVec) x = zeroVec
  | 0, _ => rfl
  | d + 1, x => by
      simp only [unpackF2mCoeffs, f2mPolyEval]
      have hhead : (fun b : Fin m => (zeroVec : Fin ((d + 1) * m) → Bool) ⟨b.val, by
          have : 1 * m ≤ (d + 1) * m := Nat.mul_le_mul_right m (Nat.succ_pos d)
          omega⟩) = zeroVec := rfl
      have htail : (fun idx : Fin (d * m) => (zeroVec : Fin ((d + 1) * m) → Bool) ⟨m + idx.val, by
          have : (d + 1) * m = m + d * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega⟩) = zeroVec := rfl
      rw [hhead, htail, f2mPolyEval_unpack_zeroVec F d x, F.mul_zeroVec_right, vecXor_self]

theorem f2mPolyEval_unpack_vecXor {m : Nat} (F : F2FieldMul m) (d : Nat)
    (u w : Fin (d * m) → Bool) (x : Fin m → Bool) :
    f2mPolyEval F (unpackF2mCoeffs d m (vecXor u w)) x =
      vecXor (f2mPolyEval F (unpackF2mCoeffs d m u) x)
             (f2mPolyEval F (unpackF2mCoeffs d m w) x) := by
  rw [unpackF2mCoeffs_vecXor, f2mPolyEval_add]

/-- Root-factored `[n, k]` Reed–Solomon message polynomial
    `P_y(X) := (∏_{t < 2*k - n} (X ⊕ α_pin t)) * Q_y(X)` parameterized by
    `y : Fin ((n - k) * m) → Bool` (`deg(Q_y) < n - k`). -/
def f2mRsRootFactoredPoly {m : Nat} (F : F2FieldMul m) (n k : Nat)
    (α_pin : Fin (2 * k - n) → (Fin m → Bool))
    (y : Fin ((n - k) * m) → Bool) : List (Fin m → Bool) :=
  f2mMulLinearFactors F α_pin (unpackF2mCoeffs (n - k) m y)

/-- **End-to-End Reed–Solomon Root-Factored Common-Isotropic-Subspace Theorem**:
    Over any `F : F2FieldMul m` with Reed–Solomon parameters `[n, k]` satisfying `k < n` and rate
    `k / n ≥ 1/2` (`hrate : n ≤ 2 * k`), partition the `n = 2 * (n - k) + (2 * k - n)` evaluation
    points into `r = 2 * k - n` pinned points `α_pin` and `n' = 2 * (n - k)` remaining points
    `α_rem`. Forming `P_y(X) := (∏_{t < 2*k - n} (X ⊕ α_pin t)) * Q_y(X)` via
    `f2mRsRootFactoredPoly F n k α_pin y`:
    1. **Load-bearing rate / degree bound**: every `P_y` has `(2 * k - n) + (n - k) = k`
       coefficients (`deg(P_y) < k`, a genuine `[n, k]` Reed–Solomon message polynomial), and
       `y ↦ P_y` is injective.
    2. **Exact root pinning**: for every `y` and every `t : Fin (2 * k - n)`,
       `f2mPolyEval F P_y (α_pin t) = zeroVec` (fixing every pinned hash `hashesPin t` to
       `hashesPin t zeroVec`).
    3. **`F_2`-linearity and `2 * (n - k)`-dimensional common isotropic subspace**: at every
       unpinned point `α_rem i`, `y ↦ f2mPolyEval F P_y (α_rem i)` is `F_2`-linear, and whenever
       `4 * (n - k) ≤ m`, there exists an explicit `2 * (n - k)`-dimensional subspace
       `v : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool)` (producing `2^{2(n - k)}` distinct
       degree-`< k` Reed–Solomon polynomials) on which all `2 * (n - k)` unpinned quadratic hashes
       collapse simultaneously to affine linear equations while all `2 * k - n` pinned coordinates
       vanish identically. -/
theorem reed_solomon_root_factored_pinned_isotropic_subspace {n k m : Nat}
    (F : F2FieldMul m)
    (hrate : n ≤ 2 * k) (hkn : k < n) (hm : 4 * (n - k) ≤ m)
    (α_pin : Fin (2 * k - n) → (Fin m → Bool))
    (α_rem : Fin (2 * (n - k)) → (Fin m → Bool))
    (hashesPin : Fin (2 * k - n) → ((Fin m → Bool) → Bool))
    (hashesRem : Fin (2 * (n - k)) → ((Fin m → Bool) → Bool))
    (hQuadHashes : ∀ i, IsQuadratic (hashesRem i)) :
    let Py : (Fin ((n - k) * m) → Bool) → List (Fin m → Bool) :=
      f2mRsRootFactoredPoly F n k α_pin
    let evalRem : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool) → (Fin m → Bool) :=
      fun i y => f2mPolyEval F (Py y) (α_rem i)
    let QsRem : Fin (2 * (n - k)) → ((Fin ((n - k) * m) → Bool) → Bool) :=
      fun i y => hashesRem i (evalRem i y)
    (2 * (n - k) + (2 * k - n) = n) ∧
    (∀ y, (Py y).length = k) ∧
    (∀ y1 y2, Py y1 = Py y2 → y1 = y2) ∧
    (∀ y (t : Fin (2 * k - n)),
      f2mPolyEval F (Py y) (α_pin t) = zeroVec ∧
      hashesPin t (f2mPolyEval F (Py y) (α_pin t)) = hashesPin t zeroVec) ∧
    (∀ i, evalRem i zeroVec = zeroVec) ∧
    (∀ i u w, evalRem i (vecXor u w) = vecXor (evalRem i u) (evalRem i w)) ∧
    (∃ v : Fin (2 * (n - k)) → (Fin ((n - k) * m) → Bool),
      (∀ c1 c2, linComb c1 v = linComb c2 v → c1 = c2) ∧
      (∀ c1 c2, Py (linComb c1 v) = Py (linComb c2 v) → c1 = c2) ∧
      (∀ i j l, j.val < l.val → B (QsRem i) (v j) (v l) = false) ∧
      (∀ i c, QsRem i (linComb c v) =
        xor (QsRem i zeroVec) (dotBool (isotropicLinMat QsRem v i) c)) ∧
      (∀ (t : Fin (2 * k - n)) c,
        f2mPolyEval F (Py (linComb c v)) (α_pin t) = zeroVec ∧
        hashesPin t (f2mPolyEval F (Py (linComb c v)) (α_pin t)) = hashesPin t zeroVec)) := by
  dsimp only
  have hpart : 2 * (n - k) + (2 * k - n) = n := by omega
  have hdeg : ∀ y : Fin ((n - k) * m) → Bool,
      (f2mRsRootFactoredPoly F n k α_pin y).length = k := by
    intro y
    unfold f2mRsRootFactoredPoly
    rw [f2mMulLinearFactors_length, unpackF2mCoeffs_length]
    omega
  have hinj_Py : ∀ y1 y2 : Fin ((n - k) * m) → Bool,
      f2mRsRootFactoredPoly F n k α_pin y1 = f2mRsRootFactoredPoly F n k α_pin y2 → y1 = y2 := by
    intro y1 y2 heq
    unfold f2mRsRootFactoredPoly at heq
    have hlen : (unpackF2mCoeffs (n - k) m y1).length = (unpackF2mCoeffs (n - k) m y2).length := by
      rw [unpackF2mCoeffs_length, unpackF2mCoeffs_length]
    exact unpackF2mCoeffs_injective (n - k) m (f2mMulLinearFactors_injective F α_pin hlen heq)
  have hpin : ∀ (y : Fin ((n - k) * m) → Bool) (t : Fin (2 * k - n)),
      f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin y) (α_pin t) = zeroVec ∧
      hashesPin t (f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin y) (α_pin t)) =
        hashesPin t zeroVec := by
    intro y t
    have hz : f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin y) (α_pin t) = zeroVec := by
      unfold f2mRsRootFactoredPoly
      rw [f2mPolyEval_mulLinearFactors, f2mVanishingProd_root, F.mul_zeroVec_left]
    exact ⟨hz, by rw [hz]⟩
  have hLin0 : ∀ i : Fin (2 * (n - k)),
      f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin zeroVec) (α_rem i) = zeroVec := by
    intro i
    unfold f2mRsRootFactoredPoly
    rw [f2mPolyEval_mulLinearFactors, f2mPolyEval_unpack_zeroVec, F.mul_zeroVec_right]
  have hLinXor : ∀ (i : Fin (2 * (n - k))) (u w : Fin ((n - k) * m) → Bool),
      f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin (vecXor u w)) (α_rem i) =
        vecXor (f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin u) (α_rem i))
               (f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin w) (α_rem i)) := by
    intro i u w
    unfold f2mRsRootFactoredPoly
    rw [f2mPolyEval_mulLinearFactors, f2mPolyEval_mulLinearFactors, f2mPolyEval_mulLinearFactors,
        f2mPolyEval_unpack_vecXor, F.left_distrib_vecXor]
  obtain ⟨v, hvinj, hviso, hvlin⟩ :=
    reed_solomon_pinned_isotropic_subspace hrate hkn hm
      (fun i y => f2mPolyEval F (f2mRsRootFactoredPoly F n k α_pin y) (α_rem i))
      hLin0 hLinXor hashesRem hQuadHashes
  refine ⟨hpart, hdeg, hinj_Py, hpin, hLin0, hLinXor,
    ⟨v, hvinj, fun c1 c2 hPy => hvinj c1 c2 (hinj_Py _ _ hPy), hviso, hvlin,
     fun t c => hpin (linComb c v) t⟩⟩

/-! ### Part 4: Degree-`≥ 3` Obstruction — Pairwise `B`-Orthogonality Fails on Cubic Hashes -/

/-- Canonical degree-3 Boolean monomial `Q(x) = x_0 ∧ x_1 ∧ x_2` on `F_2^3`. -/
def cubicAnd3 (x : Fin 3 → Bool) : Bool :=
  x ⟨0, by decide⟩ && x ⟨1, by decide⟩ && x ⟨2, by decide⟩

theorem cubicAnd3_not_isQuadratic : ¬ IsQuadratic cubicAnd3 := by
  intro hQ
  have hT := (IsQuadratic_iff_T3_zero cubicAnd3).mp hQ
    (stdBasisBool ⟨0, by decide⟩) (stdBasisBool ⟨1, by decide⟩) (stdBasisBool ⟨2, by decide⟩)
  revert hT
  decide

theorem cubicAnd3_T3_basis_true :
    T3 cubicAnd3 (stdBasisBool ⟨0, by decide⟩)
      (stdBasisBool ⟨1, by decide⟩) (stdBasisBool ⟨2, by decide⟩) = true := by
  decide

/-- **Degree-3 Counterexample to 2-Body Isotropic Subspace Linearization**:
    For `cubicAnd3(x) = x_0 ∧ x_1 ∧ x_2`:
    1. All three standard basis vectors `e_0, e_1, e_2` are **pairwise `B`-isotropic**
       (`B cubicAnd3 e_j e_k = false` for all `j < k`), so a 2-body polar linearizer accepts
       the entire 3-dimensional space `F_2^3`.
    2. Yet at `c = (1, 1, 1)` (`e_0 ⊕ e_1 ⊕ e_2`), `cubicAnd3(e_0 ⊕ e_1 ⊕ e_2) = true`
       while the affine linearization formula predicts `false`, proving that degree-`≥ 3`
       coordinate hashes resist 2-body isotropic subspace linearization. -/
theorem cubicAnd3_pairwise_isotropic_yet_non_affine :
    (∀ j k : Fin 3, j.val < k.val →
      B cubicAnd3 (stdBasisBool j) (stdBasisBool k) = false) ∧
    cubicAnd3 (linComb (fun _ => true) stdBasisBool) = true ∧
    xor (cubicAnd3 zeroVec)
      (boolParity (fun j : Fin 3 =>
        true && xor (cubicAnd3 (stdBasisBool j)) (cubicAnd3 zeroVec))) = false := by
  refine ⟨?_, by decide, by decide⟩
  intro j k hjk
  revert j k hjk
  decide

/-- General `d`-way conjunction `andAll_d(x) = x_0 ∧ x_1 ∧ ... ∧ x_{d-1}` of exact `F_2` degree `d`. -/
def andAll : {d : Nat} → (Fin d → Bool) → Bool
  | 0, _ => true
  | d + 1, x => andAll (fun j : Fin d => x j.castSucc) && x (Fin.last d)

private theorem andAll_eq_false_of_zero_coord :
    ∀ {d : Nat} (x : Fin d → Bool) (m : Fin d), x m = false → andAll x = false
  | 0, _, m, _ => Fin.elim0 m
  | d + 1, x, m, hm => by
      simp only [andAll]
      refine Fin.lastCases (motive := fun m => x m = false → _) ?_ (fun m0 => ?_) m hm
      · intro hl
        rw [hl, Bool.and_false]
      · intro hm0
        rw [andAll_eq_false_of_zero_coord (fun j : Fin d => x j.castSucc) m0 hm0, Bool.false_and]

private theorem andAll_all_true :
    ∀ {d : Nat}, andAll (fun _ : Fin d => true) = true
  | 0 => rfl
  | d + 1 => by simp [andAll, andAll_all_true]

private theorem exists_third_coord {d : Nat} (hd : 3 ≤ d) (j k : Fin d) :
    ∃ m : Fin d, m ≠ j ∧ m ≠ k := by
  let c0 : Fin d := ⟨0, by omega⟩
  let c1 : Fin d := ⟨1, by omega⟩
  let c2 : Fin d := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := by intro h; have hv := congrArg Fin.val h; simp [c0, c1] at hv
  have h02 : c0 ≠ c2 := by intro h; have hv := congrArg Fin.val h; simp [c0, c2] at hv
  have h12 : c1 ≠ c2 := by intro h; have hv := congrArg Fin.val h; simp [c1, c2] at hv
  by_cases h0j : c0 = j
  · by_cases h1k : c1 = k
    · exact ⟨c2, fun h => h02 (h0j.trans h.symm), fun h => h12 (h1k.trans h.symm)⟩
    · exact ⟨c1, fun h => h01 (h0j.trans h.symm), h1k⟩
  · by_cases h0k : c0 = k
    · by_cases h1j : c1 = j
      · exact ⟨c2, fun h => h12 (h1j.trans h.symm), fun h => h02 (h0k.trans h.symm)⟩
      · exact ⟨c1, h1j, fun h => h01 (h0k.trans h.symm)⟩
    · exact ⟨c0, h0j, h0k⟩

/-- **Arbitrary High-Degree (`d ≥ 3`) Failure of 2-Body Isotropic Subspace Linearization**:
    For every degree `d ≥ 3`, ALL `d` standard basis vectors `e_0, ..., e_{d-1}` satisfy
    `B andAll e_j e_k = false` (every pair is 2-body isotropic because every vector in
    `{0, e_j, e_k, e_j ⊕ e_k}` has weight `≤ 2 < d`), yet at the all-ones vector
    `linComb (fun _ => true) stdBasisBool`, `andAll` evaluates to `true` while the affine
    linearization formula evaluates to `false`. -/
theorem high_degree_andAll_isotropic_yet_non_affine {d : Nat} (hd : 3 ≤ d) :
    (∀ j k : Fin d, B andAll (stdBasisBool j) (stdBasisBool k) = false) ∧
    andAll (linComb (fun _ : Fin d => true) stdBasisBool) = true ∧
    xor (andAll (zeroVec : Fin d → Bool))
      (boolParity (fun j : Fin d =>
        true && xor (andAll (stdBasisBool j)) (andAll (zeroVec : Fin d → Bool)))) = false := by
  have hz : andAll (zeroVec : Fin d → Bool) = false :=
    andAll_eq_false_of_zero_coord zeroVec ⟨0, by omega⟩ rfl
  have he : ∀ j : Fin d, andAll (stdBasisBool j) = false := by
    intro j
    obtain ⟨m, hmj, _⟩ := exists_third_coord hd j j
    apply andAll_eq_false_of_zero_coord (stdBasisBool j) m
    unfold stdBasisBool
    exact decide_eq_false hmj
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    obtain ⟨m, hmj, hmk⟩ := exists_third_coord hd j k
    have hjk : andAll (vecXor (stdBasisBool j) (stdBasisBool k)) = false := by
      apply andAll_eq_false_of_zero_coord _ m
      unfold vecXor stdBasisBool
      rw [decide_eq_false hmj, decide_eq_false hmk]
      rfl
    unfold B
    rw [hjk, he j, he k, hz]
    rfl
  · rw [← vec_eq_linComb_stdBasisBool (fun _ : Fin d => true)]
    exact andAll_all_true
  · rw [hz]
    have hpar : (fun j : Fin d => true && xor (andAll (stdBasisBool j)) false) =
        (fun _ : Fin d => false) := by
      funext j
      rw [he j]
      rfl
    rw [hpar, boolParity_false]
    rfl

/-! ### Part 5: Yamakawa–Zhandry Dual-Code Interference & Degree-Invariant Fourier Error Weight -/

private def bsnocMQ {k : Nat} (x : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else b

private theorem bsnocMQ_castSucc {k : Nat} (x : Fin k → Bool) (b : Bool) (j : Fin k) :
    bsnocMQ x b j.castSucc = x j := by
  simp [bsnocMQ, j.isLt]

private theorem bsnocMQ_last {k : Nat} (x : Fin k → Bool) (b : Bool) :
    bsnocMQ x b (Fin.last k) = b := by
  simp [bsnocMQ]

private theorem vecXor_bsnocMQ {k : Nat} (u w : Fin k → Bool) (a b : Bool) :
    vecXor (bsnocMQ u a) (bsnocMQ w b) = bsnocMQ (vecXor u w) (xor a b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [vecXor, bsnocMQ_last]
  · simp [vecXor, bsnocMQ_castSucc]

/-- Sum of an `Int`-valued function over the entire Boolean cube `{0, 1}^k`. -/
def cubeSumBool : {k : Nat} → ((Fin k → Bool) → Int) → Int
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      cubeSumBool (fun x => f (bsnocMQ x false)) +
        cubeSumBool (fun x => f (bsnocMQ x true))

theorem cubeSumBool_congr {k : Nat} {f g : (Fin k → Bool) → Int} (h : ∀ x, f x = g x) :
    cubeSumBool f = cubeSumBool g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem cubeSumBool_add {k : Nat} (f g : (Fin k → Bool) → Int) :
    cubeSumBool (fun x => f x + g x) = cubeSumBool f + cubeSumBool g := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cubeSumBool]
      rw [ih, ih]
      omega

theorem cubeSumBool_neg {k : Nat} (f : (Fin k → Bool) → Int) :
    cubeSumBool (fun x => -f x) = -cubeSumBool f := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cubeSumBool]
      rw [ih, ih]
      omega

theorem cubeSumBool_mul_const {k : Nat} (c : Int) (f : (Fin k → Bool) → Int) :
    cubeSumBool (fun x => c * f x) = c * cubeSumBool f := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cubeSumBool]
      rw [ih, ih, Int.mul_add]

/-- Reindexing `cubeSumBool` by any fixed `F_2^k` translation `u ↦ u ⊕ u_0` leaves the sum invariant. -/
theorem cubeSumBool_vecXor_right {k : Nat} (f : (Fin k → Bool) → Int) (u0 : Fin k → Bool) :
    cubeSumBool (fun u => f (vecXor u u0)) = cubeSumBool f := by
  induction k with
  | zero =>
      simp only [cubeSumBool]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      simp only [cubeSumBool]
      let u0' : Fin k → Bool := fun j => u0 j.castSucc
      have hu0 : u0 = bsnocMQ u0' (u0 (Fin.last k)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [bsnocMQ_last]
        · simp [bsnocMQ_castSucc, u0']
      conv => lhs; rw [hu0]
      simp only [vecXor_bsnocMQ]
      cases u0 (Fin.last k)
      · simp only [xor_false_r]
        rw [ih (fun u => f (bsnocMQ u false)) u0', ih (fun u => f (bsnocMQ u true)) u0']
      · have hxf : xor false true = true := rfl
        have hxt : xor true true = false := rfl
        rw [hxf, hxt]
        rw [ih (fun u => f (bsnocMQ u true)) u0', ih (fun u => f (bsnocMQ u false)) u0']
        exact Int.add_comm _ _

/-- Additive Walsh character `χ_u(x) = (-1)^{⟨u, x⟩} ∈ {-1, +1} ⊂ Int`. -/
def chiBool {k : Nat} (u x : Fin k → Bool) : Int :=
  if dotBool u x then -1 else 1

theorem chiBool_comm {k : Nat} (u x : Fin k → Bool) : chiBool u x = chiBool x u := by
  unfold chiBool
  rw [dotBool_comm]

theorem chiBool_zero_left {k : Nat} (x : Fin k → Bool) : chiBool zeroVec x = 1 := by
  unfold chiBool
  rw [dotBool_zero_left]
  rfl

theorem chiBool_vecXor_left {k : Nat} (u1 u2 x : Fin k → Bool) :
    chiBool (vecXor u1 u2) x = chiBool u1 x * chiBool u2 x := by
  unfold chiBool
  rw [dotBool_vecXor_left]
  cases dotBool u1 x <;> cases dotBool u2 x <;> rfl

private theorem chiBool_bsnocMQ {k : Nat} (u x : Fin k → Bool) (a b : Bool) :
    chiBool (bsnocMQ u a) (bsnocMQ x b) = chiBool u x * (if a && b then -1 else 1) := by
  unfold chiBool dotBool
  simp only [boolParity, bsnocMQ_castSucc, bsnocMQ_last]
  cases boolParity (fun j : Fin k => u j && x j) <;> cases a <;> cases b <;> rfl

/-- Unnormalized character sum `∑_{u ∈ C^⊥} (-1)^{⟨u, x⟩}` over a subspace indicator `inDual`. -/
def dualCharSum {k : Nat} (inDual : (Fin k → Bool) → Bool) (x : Fin k → Bool) : Int :=
  cubeSumBool (fun u => if inDual u then chiBool u x else 0)

/-- Cardinality `|C^⊥| = ∑_{u ∈ C^⊥} 1` of the dual subspace indicator `inDual`. -/
def dualCard {k : Nat} (inDual : (Fin k → Bool) → Bool) : Int :=
  cubeSumBool (fun u => if inDual u then 1 else 0)

/-- **Yamakawa–Zhandry Dual-Code Destructive Interference Theorem**:
    Suppose `inDual` is closed under translation by dual vectors (`inDual u0 = true →
    inDual (u ⊕ u_0) = inDual u`, which holds for every linear code `C^⊥`). Whenever `x` violates
    even a single dual parity check `u_0 ∈ C^⊥` (`dotBool u0 x = true`, i.e. `x ∉ (C^⊥)^⊥ = C`),
    the shift involution `u ↦ u ⊕ u_0` negates every term and forces `dualCharSum inDual x = 0`. -/
theorem dual_subspace_walsh_vanishes_of_violator {k : Nat}
    (inDual : (Fin k → Bool) → Bool)
    (hclosed : ∀ u u0 : Fin k → Bool, inDual u0 = true → inDual (vecXor u u0) = inDual u)
    (x u0 : Fin k → Bool)
    (hu0 : inDual u0 = true)
    (hviol : dotBool u0 x = true) :
    dualCharSum inDual x = 0 := by
  have hshift : dualCharSum inDual x = -dualCharSum inDual x := by
    calc dualCharSum inDual x
        = cubeSumBool (fun u => if inDual (vecXor u u0) then chiBool (vecXor u u0) x else 0) :=
          (cubeSumBool_vecXor_right (fun u => if inDual u then chiBool u x else 0) u0).symm
      _ = cubeSumBool (fun u => -(if inDual u then chiBool u x else 0)) := by
          apply cubeSumBool_congr
          intro u
          rw [hclosed u u0 hu0]
          cases inDual u
          · rfl
          · simp only [↓reduceIte, chiBool_vecXor_left]
            unfold chiBool
            rw [hviol]
            simp
      _ = -dualCharSum inDual x := cubeSumBool_neg _
  omega

/-- **Constructive Interference on Primal Codewords `x ∈ C`**:
    Whenever `x` is orthogonal to every `u ∈ C^⊥` (`∀ u, inDual u = true → dotBool u x = false`),
    every dual character evaluates to `+1` and `dualCharSum inDual x = |C^⊥|`. -/
theorem dual_subspace_walsh_on_primal {k : Nat}
    (inDual : (Fin k → Bool) → Bool)
    (x : Fin k → Bool)
    (hprimal : ∀ u : Fin k → Bool, inDual u = true → dotBool u x = false) :
    dualCharSum inDual x = dualCard inDual := by
  unfold dualCharSum dualCard
  apply cubeSumBool_congr
  intro u
  cases hu : inDual u
  · rfl
  · simp only [↓reduceIte]
    unfold chiBool
    rw [hprimal u hu]
    rfl

/-- Explicit connection between a primal code indicator `inCode` and a dual code indicator `inDual`:
    if `inDual` is linear and dual to `inCode` (`inDual u = true → inCode c = true → dotBool u c = false`),
    every primal codeword `c` receives full constructive weight `dualCard inDual`, whereas any
    string `x` failing a dual check `u_0` receives exact weight `0`. -/
theorem dual_code_projector_dichotomy {k : Nat}
    (inCode inDual : (Fin k → Bool) → Bool)
    (hclosed : ∀ u u0 : Fin k → Bool, inDual u0 = true → inDual (vecXor u u0) = inDual u)
    (horth : ∀ u c : Fin k → Bool, inDual u = true → inCode c = true → dotBool u c = false) :
    (∀ c : Fin k → Bool, inCode c = true → dualCharSum inDual c = dualCard inDual) ∧
    (∀ x u0 : Fin k → Bool, inDual u0 = true → dotBool u0 x = true → dualCharSum inDual x = 0) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    exact dual_subspace_walsh_on_primal inDual c (fun u hu => horth u c hu hc)
  · intro x u0 hu0 hviol
    exact dual_subspace_walsh_vanishes_of_violator inDual hclosed x u0 hu0 hviol

/-- Full post-uncomputation inverse-QFT amplitude of the coherent Yamakawa–Zhandry pipeline:
    starting from `∑_{u ∈ C^⊥} ∑_{e ∈ E_good} ψ̂(e) |u ⊕ e⟩` (after uncomputing `|u⟩` on the
    decodable error set `inGoodErr`) and applying `QFT^{-1}`, the unnormalized amplitude at `x` is
    `∑_{u ∈ C^⊥} ∑_{e ∈ E_good} ψ̂(e) (-1)^{⟨u ⊕ e, x⟩}`. -/
def yzPostQftAmp {k : Nat} (inDual inGoodErr : (Fin k → Bool) → Bool)
    (psiHat : (Fin k → Bool) → Int) (x : Fin k → Bool) : Int :=
  cubeSumBool (fun u =>
    if inDual u then
      cubeSumBool (fun e => if inGoodErr e then psiHat e * chiBool (vecXor u e) x else 0)
    else 0)

private theorem cubeSumBool_mul_const_right {k : Nat} (f : (Fin k → Bool) → Int) (c : Int) :
    cubeSumBool (fun x => f x * c) = cubeSumBool f * c := by
  have h : (fun x => f x * c) = (fun x => c * f x) := funext (fun x => Int.mul_comm (f x) c)
  rw [h, cubeSumBool_mul_const, Int.mul_comm]

/-- **Exact Factorization of the Coherent Post-Uncomputation Yamakawa–Zhandry Amplitude**:
    `yzPostQftAmp` factors into the dual-code character sum `dualCharSum inDual x` times the
    good-error inverse Fourier amplitude `∑_{e ∈ E_good} ψ̂(e) (-1)^{⟨e, x⟩}`. -/
theorem yzPostQftAmp_factorizes {k : Nat} (inDual inGoodErr : (Fin k → Bool) → Bool)
    (psiHat : (Fin k → Bool) → Int) (x : Fin k → Bool) :
    yzPostQftAmp inDual inGoodErr psiHat x =
      dualCharSum inDual x *
        cubeSumBool (fun e => if inGoodErr e then psiHat e * chiBool e x else 0) := by
  unfold yzPostQftAmp dualCharSum
  let Eamp : Int := cubeSumBool (fun e => if inGoodErr e then psiHat e * chiBool e x else 0)
  have dinner : ∀ u : Fin k → Bool,
      (if inDual u then
        cubeSumBool (fun e => if inGoodErr e then psiHat e * chiBool (vecXor u e) x else 0)
      else 0) =
      (if inDual u then chiBool u x else 0) * Eamp := by
    intro u
    cases inDual u
    · simp
    · simp only [↓reduceIte]
      have hpull :
          (fun e : Fin k → Bool => if inGoodErr e then psiHat e * chiBool (vecXor u e) x else 0) =
          (fun e : Fin k → Bool =>
            chiBool u x * (if inGoodErr e then psiHat e * chiBool e x else 0)) := by
        funext e
        cases inGoodErr e
        · simp
        · simp only [↓reduceIte, chiBool_vecXor_left]
          rw [← Int.mul_assoc, Int.mul_comm (psiHat e) (chiBool u x), Int.mul_assoc]
      rw [cubeSumBool_congr (fun e => congrFun hpull e), cubeSumBool_mul_const]
  rw [cubeSumBool_congr dinner, cubeSumBool_mul_const_right]

/-- **100% Primal-Code Purity of Coherent Yamakawa–Zhandry (`yzPostQftAmp_vanishes_outside_code`)**:
    For any decodable error set `inGoodErr` (bounded-distance Berlekamp–Welch, unambiguous Sudan
    list decoding, or coset-leader lookup) and any Fourier profile `psiHat`, destructive quantum
    interference over `u ∈ C^⊥` forces the output amplitude on every dual-violating non-codeword
    `x ∉ C` to be **identically zero**. -/
theorem yzPostQftAmp_vanishes_outside_code {k : Nat}
    (inDual inGoodErr : (Fin k → Bool) → Bool)
    (hclosed : ∀ u u0 : Fin k → Bool, inDual u0 = true → inDual (vecXor u u0) = inDual u)
    (psiHat : (Fin k → Bool) → Int)
    (x u0 : Fin k → Bool)
    (hu0 : inDual u0 = true)
    (hviol : dotBool u0 x = true) :
    yzPostQftAmp inDual inGoodErr psiHat x = 0 := by
  rw [yzPostQftAmp_factorizes,
      dual_subspace_walsh_vanishes_of_violator inDual hclosed x u0 hu0 hviol,
      Int.zero_mul]

/-- On every primal codeword `c ∈ C`, all `|C^⊥|` dual shifts interfere constructively to amplify
    the truncated inverse-Fourier witness amplitude by `dualCard inDual`. -/
theorem yzPostQftAmp_on_primal_codeword {k : Nat}
    (inDual inGoodErr : (Fin k → Bool) → Bool)
    (psiHat : (Fin k → Bool) → Int)
    (c : Fin k → Bool)
    (hprimal : ∀ u : Fin k → Bool, inDual u = true → dotBool u c = false) :
    yzPostQftAmp inDual inGoodErr psiHat c =
      dualCard inDual *
        cubeSumBool (fun e => if inGoodErr e then psiHat e * chiBool e c else 0) := by
  rw [yzPostQftAmp_factorizes, dual_subspace_walsh_on_primal inDual c hprimal]

/-! ### Part 6: Coordinate QFT Error-Mass Degree Invariance (Parseval over `F_{2^m}`) -/

/-- Unnormalized Walsh-Hadamard transform `(W f)(e) = ∑_{z ∈ {0,1}^m} f(z) (-1)^{⟨e, z⟩}`. -/
def walshTransformInt {m : Nat} (f : (Fin m → Bool) → Int) (e : Fin m → Bool) : Int :=
  cubeSumBool (fun z => f z * chiBool e z)

/-- Exact Parseval identity on `{0, 1}^m`:
    `∑_{e ∈ {0,1}^m} (W f)(e)^2 = 2^m · ∑_{z ∈ {0,1}^m} f(z)^2`. -/
theorem walshTransformInt_parseval :
    ∀ {m : Nat} (f : (Fin m → Bool) → Int),
      cubeSumBool (fun e => walshTransformInt f e * walshTransformInt f e) =
        (2 ^ m : Int) * cubeSumBool (fun z => f z * f z)
  | 0, f => by
      simp [cubeSumBool, walshTransformInt, chiBool, dotBool, boolParity]
  | m + 1, f => by
      let f0 : (Fin m → Bool) → Int := fun z => f (bsnocMQ z false)
      let f1 : (Fin m → Bool) → Int := fun z => f (bsnocMQ z true)
      have hW0 : ∀ e : Fin m → Bool,
          walshTransformInt f (bsnocMQ e false) = walshTransformInt f0 e + walshTransformInt f1 e := by
        intro e
        unfold walshTransformInt
        simp only [cubeSumBool, chiBool_bsnocMQ]
        congr 1
        · apply cubeSumBool_congr; intro z; simp [f0]
        · apply cubeSumBool_congr; intro z; simp [f1]
      have hW1 : ∀ e : Fin m → Bool,
          walshTransformInt f (bsnocMQ e true) = walshTransformInt f0 e - walshTransformInt f1 e := by
        intro e
        unfold walshTransformInt
        simp only [cubeSumBool, chiBool_bsnocMQ]
        rw [Int.sub_eq_add_neg, ← cubeSumBool_neg]
        congr 1
        · apply cubeSumBool_congr; intro z; simp [f0]
        · apply cubeSumBool_congr
          intro z
          simp only [Bool.true_and, ↓reduceIte, f1]
          rw [← Int.mul_assoc, Int.mul_neg]
          omega
      have hsum0 :
          cubeSumBool (fun e : Fin m → Bool =>
            walshTransformInt f (bsnocMQ e false) * walshTransformInt f (bsnocMQ e false)) =
          cubeSumBool (fun e : Fin m → Bool =>
            (walshTransformInt f0 e + walshTransformInt f1 e) *
              (walshTransformInt f0 e + walshTransformInt f1 e)) :=
        cubeSumBool_congr (fun e => by rw [hW0 e])
      have hsum1 :
          cubeSumBool (fun e : Fin m → Bool =>
            walshTransformInt f (bsnocMQ e true) * walshTransformInt f (bsnocMQ e true)) =
          cubeSumBool (fun e : Fin m → Bool =>
            (walshTransformInt f0 e - walshTransformInt f1 e) *
              (walshTransformInt f0 e - walshTransformInt f1 e)) :=
        cubeSumBool_congr (fun e => by rw [hW1 e])
      simp only [cubeSumBool]
      rw [hsum0, hsum1, ← cubeSumBool_add]
      have hquad :
          (fun e : Fin m → Bool =>
            (walshTransformInt f0 e + walshTransformInt f1 e) *
              (walshTransformInt f0 e + walshTransformInt f1 e) +
            (walshTransformInt f0 e - walshTransformInt f1 e) *
              (walshTransformInt f0 e - walshTransformInt f1 e)) =
          (fun e : Fin m → Bool =>
            2 * (walshTransformInt f0 e * walshTransformInt f0 e +
                 walshTransformInt f1 e * walshTransformInt f1 e)) := by
        funext e
        generalize walshTransformInt f0 e = a
        generalize walshTransformInt f1 e = b
        rw [Int.add_mul, Int.mul_add, Int.mul_add,
            Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
        omega
      rw [hquad, cubeSumBool_mul_const, cubeSumBool_add,
          walshTransformInt_parseval f0, walshTransformInt_parseval f1]
      have hpow : (2 ^ (m + 1) : Int) = 2 * (2 ^ m : Int) := by
        rw [Int.pow_succ]; omega
      rw [hpow]
      change 2 * ((2 ^ m : Int) * cubeSumBool (fun z => f0 z * f0 z) +
                  (2 ^ m : Int) * cubeSumBool (fun z => f1 z * f1 z)) =
             2 * (2 ^ m : Int) * (cubeSumBool (fun z => f0 z * f0 z) +
                                  cubeSumBool (fun z => f1 z * f1 z))
      rw [← Int.mul_add, Int.mul_assoc]

/-- Unnormalized QFT amplitude `∑_{z ∈ h^{-1}(1)} (-1)^{⟨e, z⟩}` of a coordinate hash `h : F_{2^m} → {0,1}`. -/
def hashWalsh {m : Nat} (h : (Fin m → Bool) → Bool) (e : Fin m → Bool) : Int :=
  walshTransformInt (fun z => if h z then 1 else 0) e

/-- Support size `|S| = |h^{-1}(1)|` of a coordinate hash `h : F_{2^m} → {0,1}`. -/
def hashCard {m : Nat} (h : (Fin m → Bool) → Bool) : Int :=
  cubeSumBool (fun z => if h z then 1 else 0)

theorem hashWalsh_zero {m : Nat} (h : (Fin m → Bool) → Bool) :
    hashWalsh h zeroVec = hashCard h := by
  unfold hashWalsh walshTransformInt hashCard
  apply cubeSumBool_congr
  intro z
  rw [chiBool_zero_left, Int.mul_one]

theorem hashWalsh_parseval {m : Nat} (h : (Fin m → Bool) → Bool) :
    cubeSumBool (fun e => hashWalsh h e * hashWalsh h e) = (2 ^ m : Int) * hashCard h := by
  unfold hashWalsh
  rw [walshTransformInt_parseval]
  congr 1
  unfold hashCard
  apply cubeSumBool_congr
  intro z
  cases h z <;> rfl

/-- Computable test checking whether `e : Fin m → Bool` equals `zeroVec`. -/
def isZeroVec : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, e => (!e (Fin.last m)) && isZeroVec (fun j : Fin m => e j.castSucc)

theorem isZeroVec_eq_true_iff :
    ∀ {m : Nat} (e : Fin m → Bool), isZeroVec e = true ↔ e = zeroVec
  | 0, e => by
      simp only [isZeroVec, true_iff]
      funext i
      exact Fin.elim0 i
  | m + 1, e => by
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true']
      rw [isZeroVec_eq_true_iff (fun j : Fin m => e j.castSucc)]
      constructor
      · rintro ⟨hl, hcast⟩
        funext i
        refine Fin.lastCases hl (fun j => ?_) i
        exact congrFun hcast j
      · intro he
        refine ⟨congrFun he (Fin.last m), ?_⟩
        funext j
        exact congrFun he j.castSucc

private theorem cubeSumBool_split_zeroVec :
    ∀ {m : Nat} (g : (Fin m → Bool) → Int),
      cubeSumBool g = g zeroVec + cubeSumBool (fun e => if isZeroVec e then 0 else g e)
  | 0, g => by
      simp only [cubeSumBool, isZeroVec, ↓reduceIte, Int.add_zero]
      have hz : (Fin.elim0 : Fin 0 → Bool) = zeroVec := by funext i; exact Fin.elim0 i
      rw [hz]
  | m + 1, g => by
      simp only [cubeSumBool]
      rw [cubeSumBool_split_zeroVec (fun e => g (bsnocMQ e false))]
      have hz0 : bsnocMQ (zeroVec : Fin m → Bool) false = zeroVec := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [bsnocMQ_last, zeroVec]
        · simp [bsnocMQ_castSucc, zeroVec]
      have h0 : (fun e : Fin m → Bool =>
          if isZeroVec e then 0 else g (bsnocMQ e false)) =
          (fun e : Fin m → Bool => if isZeroVec (bsnocMQ e false) then 0 else g (bsnocMQ e false)) := by
        funext e
        simp [isZeroVec, bsnocMQ_last, bsnocMQ_castSucc]
      have h1 : (fun e : Fin m → Bool => g (bsnocMQ e true)) =
          (fun e : Fin m → Bool => if isZeroVec (bsnocMQ e true) then 0 else g (bsnocMQ e true)) := by
        funext e
        simp [isZeroVec, bsnocMQ_last]
      rw [hz0, h0, Int.add_assoc]
      congr 1
      congr 1
      exact congrArg cubeSumBool h1

/-- **Degree-Invariant Quantum Error-Mass Identity**:
    For any Boolean hash `h : F_{2^m} → {0, 1}` — whether degree 1 (affine), degree 2 (quadratic),
    or degree `m - 1` (finite-field inversion `Tr(λ z^{2^m - 2})`) — the total squared Fourier
    weight on nonzero error frequencies `isZeroVec e = false` equals `|S| · (2^m - |S|)`, depending
    **exclusively** on `|S| = hashCard h` and **not at all** on `deg_{F_2}(h)`. -/
theorem hashWalsh_nonzero_error_mass {m : Nat} (h : (Fin m → Bool) → Bool) :
    cubeSumBool (fun e => if isZeroVec e then 0 else hashWalsh h e * hashWalsh h e) =
      hashCard h * ((2 ^ m : Int) - hashCard h) := by
  have hp := hashWalsh_parseval h
  rw [cubeSumBool_split_zeroVec, hashWalsh_zero] at hp
  rw [Int.mul_sub, Int.mul_comm (hashCard h) (2 ^ m : Int)]
  omega

/-! ### Part 7: Kernel-Executed Ground-Truth Witnesses (`decide`, Zero Axioms) -/

/-- Two genuinely non-affine degree-2 Boolean polynomials on `F_2^4` (`n = 2`, `N = 4 = n^2`):
    `Q_0(x) = (x_0 ∧ x_1) ⊕ (x_2 ∧ x_3) ⊕ x_0`
    `Q_1(x) = (x_0 ∧ x_2) ⊕ (x_1 ∧ x_3) ⊕ x_1`. -/
def concreteQuadSys2x4 (r : Fin 2) (x : Fin 4 → Bool) : Bool :=
  if r.val = 0 then
    xor (xor (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)
             (x ⟨2, by decide⟩ && x ⟨3, by decide⟩))
        (x ⟨0, by decide⟩)
  else
    xor (xor (x ⟨0, by decide⟩ && x ⟨2, by decide⟩)
             (x ⟨1, by decide⟩ && x ⟨3, by decide⟩))
        (x ⟨1, by decide⟩)

private def mkVec2 (b0 b1 : Bool) (j : Fin 2) : Bool :=
  if j.val = 0 then b0 else b1

private def mkVec4 (b0 b1 b2 b3 : Bool) (i : Fin 4) : Bool :=
  if i.val = 0 then b0 else if i.val = 1 then b1 else if i.val = 2 then b2 else b3

/-- **Executable Non-Vacuity Witness for Common-Isotropic-Subspace Linearization**:
    Both `Q_0` and `Q_1` have non-vanishing bilinear polarizations (`B ≠ 0`), yet at `N = 4 = 2^2`
    there exists an explicit 2-dimensional common isotropic basis `v_0, v_1 ∈ F_2^4` on which both
    `Q_0` and `Q_1` linearize identically across all `2^2 = 4` coefficient vectors and yield a
    certified witness `x* ∈ span(v_0, v_1)` solving `Q_0(x*) = true ∧ Q_1(x*) = true`. -/
theorem concrete_mq_2x4_isotropic_witness :
    B (concreteQuadSys2x4 ⟨0, by decide⟩)
      (stdBasisBool ⟨0, by decide⟩) (stdBasisBool ⟨1, by decide⟩) = true ∧
    B (concreteQuadSys2x4 ⟨1, by decide⟩)
      (stdBasisBool ⟨0, by decide⟩) (stdBasisBool ⟨2, by decide⟩) = true ∧
    (let v : Fin 2 → (Fin 4 → Bool) := fun j =>
      if j.val = 0 then mkVec4 true false false true else mkVec4 false true true false
     (∀ r : Fin 2, B (concreteQuadSys2x4 r) (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) = false) ∧
     (∀ (r : Fin 2) (c0 c1 : Bool),
       concreteQuadSys2x4 r (linComb (mkVec2 c0 c1) v) =
         xor (concreteQuadSys2x4 r zeroVec)
             (dotBool (isotropicLinMat concreteQuadSys2x4 v r) (mkVec2 c0 c1))) ∧
     (let xStar := linComb (mkVec2 true true) v
      concreteQuadSys2x4 ⟨0, by decide⟩ xStar = true ∧
      concreteQuadSys2x4 ⟨1, by decide⟩ xStar = true)) := by
  decide

/-- **Executable Non-Vacuity Witness for Coherent Yamakawa–Zhandry Interference**:
    On `F_2^4` with primal even-parity code `C = {x : x_0 ⊕ x_1 ⊕ x_2 ⊕ x_3 = 0}` and dual
    repetition code `C^⊥ = {0000, 1111}`, under bounded-distance decoding `wt(e) ≤ 1`,
    `yzPostQftAmp` vanishes identically (`= 0`) on ALL 8 odd-parity non-codewords while strictly
    amplifying valid witnesses on `C`. -/
theorem concrete_yz_parity4_interference_witness :
    let inDual : (Fin 4 → Bool) → Bool := fun u =>
      isZeroVec u || (u ⟨0, by decide⟩ && u ⟨1, by decide⟩ && u ⟨2, by decide⟩ && u ⟨3, by decide⟩)
    let inGoodErr : (Fin 4 → Bool) → Bool := fun e =>
      let w : Nat :=
        (if e ⟨0, by decide⟩ then 1 else 0) +
        (if e ⟨1, by decide⟩ then 1 else 0) +
        (if e ⟨2, by decide⟩ then 1 else 0) +
        (if e ⟨3, by decide⟩ then 1 else 0)
      decide (w ≤ 1)
    let psiHat : (Fin 4 → Bool) → Int := fun _ => 1
    (∀ b0 b1 b2 b3 : Bool,
      boolParity (mkVec4 b0 b1 b2 b3) = true →
        yzPostQftAmp inDual inGoodErr psiHat (mkVec4 b0 b1 b2 b3) = 0) ∧
    yzPostQftAmp inDual inGoodErr psiHat zeroVec = 10 := by
  decide

end PvPCore
