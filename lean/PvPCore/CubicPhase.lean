/-
  PvPCore/CubicPhase.lean
  Cubic F_2 Phase-Hypergraph Calculus, Symplectic Radical Polarizations, Algebraic
  Destructive-Interference Certificates (`coPromiseBQP` Involution & Annihilator Hierarchy),
  and Exact `{H, D}` Sandwich Path-Sum Compilation over `CommRingOps` and `DyadicQ`.

  Main machine-checked results (constructive and `Classical.choice`-free):
  1. **Alternating Trilinear Radical Law over `Bool` (`F_2`)**:
     - `deriv2_self_zero`: `deriv2 f a a x = false` for every Boolean function `f`, direction `a`,
       and basepoint `x`.
     - `trilinear_radical_contains_dir`: `deriv3 f a a w x = false`, certifying that every
       direction `a ∈ F_2^v` lies in the symplectic radical `rad(B_a)` of the directional
       polarization `B_a(u, w) = Δ_a Δ_u Δ_w P`.
  2. **Gowers `U^3` Degree-Drop & Hadamard-Coupling Blindness for Cubic Hypergraphs**:
     - `cubic_deriv1_is_quadratic`: for any cubic hypergraph polynomial
       `evalCubic c0 lin quad cub`, its directional derivative `deriv1 (evalCubic ...) a` has
       identically zero third discrete derivative (`deriv3 (deriv1 (evalCubic ...) a) u v_dir w x = false`),
       formally placing every directional slice in the `O(v^3)` Dickson–Arf quadratic class.
     - `cubic_deriv3_const` & `cubic_forrelation_polarization_blind_to_hadamard`: the third
       derivative of `evalCubic` is constant in `x` and completely independent of `c0`, `lin`,
       and `quad` (so the middle Hadamard inner product `x · y` in 2-sandwich Cubic Forrelation
       is invisible to the `U^3` trilinear form).
  3. **Three-Rung Proof-Complexity Hierarchy for Destructive Interference (`phaseSum P = 0`)**:
     - `phaseSum_eq_zero_of_involution`, `phaseSum_eq_zero_of_shift_flip`, and
       `phaseSum_eq_zero_of_affine_involution`: constructive `coPromiseBQP` vanishing witnesses
       via involutive sign-flipping bijections `σ(σ(x)) = x`, `P(σ(x)) = !P(x)` (proved without
       `Classical.choice` through `Fin (2^v) ≃ (Fin v → Bool)` and Kronecker-delta double sums),
       plus `phaseSum_eq_zero_of_radical_flip` for symplectic-radical shifts.
     - **Rung 1 (`v = 4`, `P_no_shift = x_0 ⊕ x_1 x_2 ⊕ x_0 x_1 x_3`)**:
       `phaseSum_P_no_shift_eq_zero`, `no_shift_flips_P_no_shift`, and
       `affine_involution_flips_P_no_shift` — separates affine-involution witnesses strictly
       above translation-flip witnesses.
     - **Rung 2 (`v = 6`, `P_no_affine = x_0 ⊕ x_1 ⊕ x_0 x_1 ⊕ x_0 x_2 x_3 ⊕ x_0 x_4 x_5 ⊕ x_1 x_3 x_4`)**:
       `phaseSum_P_no_affine_eq_zero`, `rm26_no_annihilator_of_not_P_no_affine`, and
       `no_affine_bijection_flips_P_no_affine` (`no_affine_involution_flips_P_no_affine`) —
       uses an exact `22 × 22` invertible `F_2` Reed–Muller witness matrix on `P_no_affine⁻¹(false)`
       to prove degree-2 Algebraic Immunity asymmetry (`dim Ann_2(P) = 1` vs `dim Ann_2(!P) = 0`),
       ruling out EVERY invertible `F_2`-affine map `x ↦ A x ⊕ a ∈ AGL(6, F_2)`.
  4. **1-Sandwich & 2-Sandwich `{H, D}` Path-Sum Compilation, Wiener–Khinchin & Gold Cubic Bent**:
     - `one_sandwich_walsh_path_sum` / `one_sandwich_path_sum` (`(H^{⊗n} D_f H^{⊗n})_{0,0}`) and
       `two_sandwich_walsh_cubic_forrelation` / `two_sandwich_cubic_forrelation`
       (`(H^{⊗n} D_g H^{⊗n} D_f H^{⊗n})_{0,0}` = Cubic Forrelation) proved for all `n : Nat`
       over any `CommRingOps R` and normalized `DyadicQ`, plus explicit 1-qubit `hadamard2`
       specializations and `{X, CNOT, Toffoli} ↔ {H, Z, CZ, CCZ}` gate-rewrite theorems
       (`hadamard2_pauliZ2_hadamard2`, `ih4_cz4_ih4_eq_cnot4`, `iih8_ccz8_iih8_eq_toffoli8`) and
       the `O(t)` symbolic `DiagCubicGate` hypergraph compiler `evalDiagCircuitMat_eq_compileDiagCircuit`.
     - `phaseSum_sq_eq_cubeSum_deriv1` & `bent_walsh_sq_eq_pow2`: squared phase sums decompose
       into directional `deriv1` slices, certifying flat Gauss-sum Walsh magnitude `|f̂(y)|^2 = 2^n`
       whenever all nonzero shifts vanish.
     - Symbolic Maiorana–McFarland / Gold APN bentness (`mmPhase_all_nonzero_shifts_balanced`)
       instantiated at BOTH `k = 3` (`n = 6`, `goldBent6` + `goldDual6`, proving
       `gold_cubic_forrelation_unit_amplitude`: `(H^{⊗6} D_g H^{⊗6} D_f H^{⊗6})_{0,0} = 1` with
       `phaseSum = 512 = 2^9 > 2^4` Ax–Katz floor) AND `k = 5` (`n = 10`, `goldBent10` over `F_32`,
       proving `goldBent10_all_nonzero_shifts_balanced` and `goldBent10_walsh_sq_eq_1024`).
-/

import PvPCore.SensitivityBounds

namespace PvPCore

open CommRingOps

/-! ### Section 1: `F_2^v` Vector Calculus & Constructive Cube Quantifiers -/

/-- All-zero bitstring `0 ∈ F_2^v`. -/
def vecZero {v : Nat} : Fin v → Bool := fun _ => false

/-- Coordinatewise XOR `x ⊕ y` on `F_2^v`. -/
def vecXor {v : Nat} (x y : Fin v → Bool) : Fin v → Bool := fun i => xor (x i) (y i)

theorem bsnoc_eta {v : Nat} (x : Fin (v + 1) → Bool) :
    bsnoc (fun j : Fin v => x j.castSucc) (x (Fin.last v)) = x := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact bsnoc_last _ _
  · exact bsnoc_castSucc _ _ j

theorem bsnoc_zero (v : Nat) : bsnoc (vecZero (v := v)) false = vecZero := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · exact bsnoc_last _ _
  · exact bsnoc_castSucc _ _ j

/-- Constructive `DecidableEq` on `Fin v → Bool` without `Classical.choice`. -/
instance decEqBitVec {v : Nat} : DecidableEq (Fin v → Bool) := fun x y =>
  if h : ∀ i : Fin v, x i = y i then isTrue (funext h)
  else isFalse (fun heq => h (fun i => congrFun heq i))

/-- Executable universal quantifier over all `2^v` points of `Fin v → Bool`. -/
def allCube : {v : Nat} → ((Fin v → Bool) → Bool) → Bool
  | 0, p => p (fun i => i.elim0)
  | _ + 1, p => allCube (fun x => p (bsnoc x false)) && allCube (fun x => p (bsnoc x true))

theorem allCube_eq_true_iff : {v : Nat} → (p : (Fin v → Bool) → Bool) →
    (allCube p = true ↔ ∀ x : Fin v → Bool, p x = true)
  | 0, p => by
      simp only [allCube]
      constructor
      · intro h x
        have hx : x = (fun i => i.elim0) := funext (fun i => i.elim0)
        rw [hx]; exact h
      · intro h; exact h _
  | v + 1, p => by
      simp only [allCube, Bool.and_eq_true, allCube_eq_true_iff]
      constructor
      · rintro ⟨hf, ht⟩ x
        rw [← bsnoc_eta x]
        cases x (Fin.last v) with
        | false => exact hf _
        | true => exact ht _
      · intro h
        exact ⟨fun y => h (bsnoc y false), fun y => h (bsnoc y true)⟩

/-- Constructive `Decidable` instance for `∀ x : Fin v → Bool, P x`. -/
instance decForallCube {v : Nat} (P : (Fin v → Bool) → Prop) [∀ x, Decidable (P x)] :
    Decidable (∀ x : Fin v → Bool, P x) :=
  if h : allCube (fun x => decide (P x)) = true then
    isTrue (fun x => of_decide_eq_true ((allCube_eq_true_iff _).mp h x))
  else
    isFalse (fun hall => h ((allCube_eq_true_iff _).mpr (fun x => decide_eq_true (hall x))))

/-- Constructive `Decidable` instance for `∃ x : Fin v → Bool, P x`. -/
instance decExistsCube {v : Nat} (P : (Fin v → Bool) → Prop) [∀ x, Decidable (P x)] :
    Decidable (∃ x : Fin v → Bool, P x) :=
  if h : ∀ x : Fin v → Bool, ¬ P x then
    isFalse (fun ⟨x, hx⟩ => h x hx)
  else
    -- Find witness constructively via negated `allCube`
    let rec findWitness : {w : Nat} → (Q : (Fin w → Bool) → Prop) → [∀ z, Decidable (Q z)] →
        (¬ ∀ z, ¬ Q z) → ∃ z, Q z
      | 0, Q, _, hnot =>
          let z0 : Fin 0 → Bool := fun i => i.elim0
          if hz : Q z0 then ⟨z0, hz⟩
          else absurd (fun z => by
            have heq : z = z0 := funext (fun i => i.elim0)
            rw [heq]; exact hz) hnot
      | w + 1, Q, _, hnot =>
          if hf : ∀ y : Fin w → Bool, ¬ Q (bsnoc y false) then
            have ht : ¬ ∀ y : Fin w → Bool, ¬ Q (bsnoc y true) := fun ht =>
              hnot (fun z => by
                rw [← bsnoc_eta z]
                cases z (Fin.last w) with
                | false => exact hf _
                | true => exact ht _)
            let ⟨y, hy⟩ := findWitness (fun y => Q (bsnoc y true)) ht
            ⟨bsnoc y true, hy⟩
          else
            let ⟨y, hy⟩ := findWitness (fun y => Q (bsnoc y false)) hf
            ⟨bsnoc y false, hy⟩
    isTrue (findWitness P h)

-- Elementary `Bool` XOR identities used throughout discrete differentiation

private theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem xor_false_right_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem xor_false_left_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem xor_xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem xor_xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem xor_four_comm (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem xor_eq_true_iff_not (a b : Bool) : xor a b = true ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem vecXor_comm {v : Nat} (x y : Fin v → Bool) : vecXor x y = vecXor y x :=
  funext (fun i => xor_comm_b (x i) (y i))

theorem vecXor_assoc {v : Nat} (x y z : Fin v → Bool) :
    vecXor (vecXor x y) z = vecXor x (vecXor y z) :=
  funext (fun i => xor_assoc_b (x i) (y i) (z i))

theorem vecXor_zero_right {v : Nat} (x : Fin v → Bool) : vecXor x vecZero = x :=
  funext (fun i => xor_false_right_b (x i))

theorem vecXor_zero_left {v : Nat} (x : Fin v → Bool) : vecXor vecZero x = x :=
  funext (fun i => xor_false_left_b (x i))

theorem vecXor_self {v : Nat} (x : Fin v → Bool) : vecXor x x = vecZero :=
  funext (fun i => xor_self_b (x i))

theorem vecXor_cancel_right {v : Nat} (x a : Fin v → Bool) : vecXor (vecXor x a) a = x :=
  funext (fun i => xor_xor_cancel_right (x i) (a i))

theorem vecXor_cancel_left {v : Nat} (a x : Fin v → Bool) : vecXor a (vecXor a x) = x :=
  funext (fun i => xor_xor_cancel_left (a i) (x i))

theorem vecXor_right_comm {v : Nat} (x a b : Fin v → Bool) :
    vecXor (vecXor x a) b = vecXor (vecXor x b) a := by
  rw [vecXor_assoc, vecXor_comm a b, ← vecXor_assoc]

/-! ### Section 2: Discrete Derivatives & Alternating Trilinear Radical Theorem -/

/-- First-order discrete directional derivative `Δ_a f(x) = f(x ⊕ a) ⊕ f(x)`. -/
def deriv1 {v : Nat} (f : (Fin v → Bool) → Bool) (a : Fin v → Bool) (x : Fin v → Bool) : Bool :=
  xor (f (vecXor x a)) (f x)

/-- Homogeneous directional derivative `D_a f(x) = f(x ⊕ a) ⊕ f(x) ⊕ f(a) ⊕ f(0)`
    (vanishes identically at `x = 0`). -/
def homogDeriv1 {v : Nat} (f : (Fin v → Bool) → Bool) (a : Fin v → Bool)
    (x : Fin v → Bool) : Bool :=
  xor (deriv1 f a x) (deriv1 f a vecZero)

/-- Second-order discrete derivative `Δ_u Δ_a f(x)`. -/
def deriv2 {v : Nat} (f : (Fin v → Bool) → Bool) (a u : Fin v → Bool) (x : Fin v → Bool) : Bool :=
  deriv1 (deriv1 f a) u x

/-- Third-order discrete derivative (trilinear polarization) `Δ_w Δ_u Δ_a f(x)`. -/
def deriv3 {v : Nat} (f : (Fin v → Bool) → Bool) (a u w : Fin v → Bool)
    (x : Fin v → Bool) : Bool :=
  deriv1 (deriv2 f a u) w x

theorem homogDeriv1_at_zero {v : Nat} (f : (Fin v → Bool) → Bool) (a : Fin v → Bool) :
    homogDeriv1 f a vecZero = false :=
  xor_self_b _

theorem deriv1_zero_dir {v : Nat} (f : (Fin v → Bool) → Bool) (x : Fin v → Bool) :
    deriv1 f vecZero x = false := by
  unfold deriv1
  rw [vecXor_zero_right, xor_self_b]

theorem deriv1_const {v : Nat} (c : Bool) (a x : Fin v → Bool) :
    deriv1 (fun _ : Fin v → Bool => c) a x = false :=
  xor_self_b c

theorem deriv1_xor_fn {v : Nat} (f g : (Fin v → Bool) → Bool) (a x : Fin v → Bool) :
    deriv1 (fun z => xor (f z) (g z)) a x = xor (deriv1 f a x) (deriv1 g a x) :=
  xor_four_comm _ _ _ _

theorem deriv2_xor_fn {v : Nat} (f g : (Fin v → Bool) → Bool) (a u x : Fin v → Bool) :
    deriv2 (fun z => xor (f z) (g z)) a u x = xor (deriv2 f a u x) (deriv2 g a u x) := by
  unfold deriv2
  have h : deriv1 (fun z => xor (f z) (g z)) a = fun z => xor (deriv1 f a z) (deriv1 g a z) :=
    funext (deriv1_xor_fn f g a)
  rw [h, deriv1_xor_fn]

theorem deriv3_xor_fn {v : Nat} (f g : (Fin v → Bool) → Bool) (a u w x : Fin v → Bool) :
    deriv3 (fun z => xor (f z) (g z)) a u w x = xor (deriv3 f a u w x) (deriv3 g a u w x) := by
  unfold deriv3
  have h : deriv2 (fun z => xor (f z) (g z)) a u = fun z => xor (deriv2 f a u z) (deriv2 g a u z) :=
    funext (deriv2_xor_fn f g a u)
  rw [h, deriv1_xor_fn]

theorem deriv1_homogDeriv1_eq {v : Nat} (f : (Fin v → Bool) → Bool) (a u x : Fin v → Bool) :
    deriv1 (homogDeriv1 f a) u x = deriv2 f a u x := by
  unfold homogDeriv1
  rw [deriv1_xor_fn, deriv1_const, xor_false_right_b]
  rfl

theorem deriv2_comm {v : Nat} (f : (Fin v → Bool) → Bool) (a u x : Fin v → Bool) :
    deriv2 f a u x = deriv2 f u a x := by
  unfold deriv2 deriv1
  rw [vecXor_right_comm x u a]
  exact xor_four_comm _ _ _ _

/-- **Alternating Second-Derivative Theorem**: over `F_2`, repeating a direction `a` annihilates
    the second discrete derivative `Δ_a Δ_a f(x) = 0` for EVERY Boolean function `f`. -/
theorem deriv2_self_zero {v : Nat} (f : (Fin v → Bool) → Bool) (a x : Fin v → Bool) :
    deriv2 f a a x = false := by
  unfold deriv2 deriv1
  rw [vecXor_cancel_right x a]
  cases f x <;> cases f (vecXor x a) <;> rfl

/-- **Alternating Trilinear Radical Theorem**: for every Boolean function `f` and direction `a`,
    `Δ_w Δ_a Δ_a f(x) = false`. In particular, for any cubic polynomial `P`, every direction `a`
    lies inside the symplectic radical `rad(B_a)` of the directional polarization `B_a(u, w)`. -/
theorem trilinear_radical_contains_dir {v : Nat} (f : (Fin v → Bool) → Bool)
    (a w x : Fin v → Bool) :
    deriv3 f a a w x = false := by
  unfold deriv3 deriv1
  rw [deriv2_self_zero, deriv2_self_zero]
  rfl

theorem deriv3_symm_12 {v : Nat} (f : (Fin v → Bool) → Bool) (a u w x : Fin v → Bool) :
    deriv3 f a u w x = deriv3 f u a w x := by
  unfold deriv3
  have h : deriv2 f a u = deriv2 f u a := funext (deriv2_comm f a u)
  rw [h]

theorem deriv3_symm_23 {v : Nat} (f : (Fin v → Bool) → Bool) (a u w x : Fin v → Bool) :
    deriv3 f a u w x = deriv3 f a w u x :=
  deriv2_comm (deriv1 f a) u w x

theorem trilinear_radical_contains_dir_mid {v : Nat} (f : (Fin v → Bool) → Bool)
    (a w x : Fin v → Bool) :
    deriv3 f w a a x = false := by
  rw [← deriv3_symm_23, deriv3_symm_12, deriv3_symm_23]
  exact trilinear_radical_contains_dir f a w x

/-- Any Boolean function with vanishing first derivative against `vecZero` is constant. -/
theorem eq_const_of_deriv1_zero {v : Nat} {g : (Fin v → Bool) → Bool}
    (h : ∀ u : Fin v → Bool, deriv1 g u vecZero = false) (x : Fin v → Bool) :
    g x = g vecZero := by
  have hx := h x
  unfold deriv1 at hx
  rw [vecXor_zero_left] at hx
  exact (xor_eq_false_iff _ _).mp hx

/-! ### Section 3: Explicit Cubic Hypergraphs & Gowers `U^3` Quadratic Degree-Drop -/

/-- Structural XOR fold `⨁_{i : Fin n} f(i)` over `Fin n`. -/
def finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finXor_const_false {n : Nat} : finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finXor, ih]; rfl

theorem finXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXor f = finXor g := by
  rw [funext h]

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
    finXor (fun i => xor (f i) (g i)) = xor (finXor f) (finXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finXor]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      exact xor_four_comm _ _ _ _

theorem finXor_single {n : Nat} (k : Fin n) (b : Bool) :
    finXor (fun i : Fin n => if i = k then b else false) = b := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
      simp only [finXor]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have hz : (fun i : Fin n => if i.castSucc = Fin.last n then b else false) =
            (fun _ => false) := by
          funext i; simp [Fin.castSucc_ne_last i]
        rw [hz, finXor_const_false]
        simp only [↓reduceIte]
        exact xor_false_left_b b
      · simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, xor_false_right_b]
        have hc : (fun i : Fin n => if i.castSucc = j.castSucc then b else false) =
            (fun i : Fin n => if i = j then b else false) := by
          funext i; simp [Fin.castSucc_inj]
        rw [hc]; exact ih j

theorem and_finXor_right {n : Nat} (a : Bool) (f : Fin n → Bool) :
    (a && finXor f) = finXor (fun i => a && f i) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
      simp only [finXor]
      rw [← ih (fun i => f i.castSucc)]
      cases a <;> cases finXor (fun i : Fin n => f i.castSucc) <;> cases f (Fin.last n) <;> rfl

theorem and_finXor_left {n : Nat} (f : Fin n → Bool) (a : Bool) :
    (finXor f && a) = finXor (fun i => f i && a) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
      simp only [finXor]
      rw [← ih (fun i => f i.castSucc)]
      cases a <;> cases finXor (fun i : Fin n => f i.castSucc) <;> cases f (Fin.last n) <;> rfl

theorem finXor_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXor (fun i => finXor (fun j => f i j)) = finXor (fun j => finXor (fun i => f i j)) := by
  induction m with
  | zero => exact finXor_const_false.symm
  | succ m ih =>
      simp only [finXor]
      rw [ih (fun i j => f i.castSucc j), ← finXor_xor]

theorem deriv1_finXor {v n : Nat} (F : Fin n → (Fin v → Bool) → Bool) (a x : Fin v → Bool) :
    deriv1 (fun z => finXor (fun i => F i z)) a x = finXor (fun i => deriv1 (F i) a x) := by
  induction n with
  | zero => exact deriv1_const false a x
  | succ n ih =>
      simp only [finXor]
      rw [deriv1_xor_fn, ih (fun i => F i.castSucc)]

theorem deriv2_finXor {v n : Nat} (F : Fin n → (Fin v → Bool) → Bool) (a u x : Fin v → Bool) :
    deriv2 (fun z => finXor (fun i => F i z)) a u x = finXor (fun i => deriv2 (F i) a u x) := by
  unfold deriv2
  have h : deriv1 (fun z => finXor (fun i => F i z)) a =
      fun z => finXor (fun i => deriv1 (F i) a z) :=
    funext (deriv1_finXor F a)
  rw [h, deriv1_finXor]

theorem deriv3_finXor {v n : Nat} (F : Fin n → (Fin v → Bool) → Bool) (a u w x : Fin v → Bool) :
    deriv3 (fun z => finXor (fun i => F i z)) a u w x = finXor (fun i => deriv3 (F i) a u w x) := by
  unfold deriv3
  have h : deriv2 (fun z => finXor (fun i => F i z)) a u =
      fun z => finXor (fun i => deriv2 (F i) a u z) :=
    funext (deriv2_finXor F a u)
  rw [h, deriv1_finXor]

/-- Degree-1 homogeneous evaluation `⨁_i lin_i x_i`. -/
def evalLin {v : Nat} (lin : Fin v → Bool) (x : Fin v → Bool) : Bool :=
  finXor (fun i => lin i && x i)

/-- Degree-2 homogeneous evaluation `⨁_{i, j} quad_{i,j} x_i x_j`. -/
def evalQuad {v : Nat} (quad : Fin v → Fin v → Bool) (x : Fin v → Bool) : Bool :=
  finXor (fun i => finXor (fun j => quad i j && x i && x j))

/-- Degree-3 homogeneous evaluation `⨁_{i, j, k} cub_{i,j,k} x_i x_j x_k`. -/
def evalCubHomog {v : Nat} (cub : Fin v → Fin v → Fin v → Bool) (x : Fin v → Bool) : Bool :=
  finXor (fun i => finXor (fun j => finXor (fun k => cub i j k && x i && x j && x k)))

/-- Explicit cubic `F_2` phase-hypergraph polynomial `P(x) = c_0 ⊕ L(x) ⊕ Q(x) ⊕ C(x)`. -/
def evalCubic {v : Nat} (c0 : Bool) (lin : Fin v → Bool)
    (quad : Fin v → Fin v → Bool) (cub : Fin v → Fin v → Fin v → Bool)
    (x : Fin v → Bool) : Bool :=
  xor (xor c0 (evalLin lin x)) (xor (evalQuad quad x) (evalCubHomog cub x))

-- Monomial-level exact derivative reductions

private theorem deriv1_mono1 {v : Nat} (c : Bool) (i : Fin v) (a x : Fin v → Bool) :
    deriv1 (fun z => c && z i) a x = (c && a i) := by
  unfold deriv1 vecXor; dsimp only
  cases c <;> cases x i <;> cases a i <;> rfl

private theorem deriv2_mono1 {v : Nat} (c : Bool) (i : Fin v) (a u x : Fin v → Bool) :
    deriv2 (fun z => c && z i) a u x = false := by
  unfold deriv2
  have h : deriv1 (fun z => c && z i) a = fun _ => (c && a i) := funext (deriv1_mono1 c i a)
  rw [h, deriv1_const]

private theorem deriv3_mono1 {v : Nat} (c : Bool) (i : Fin v) (a u w x : Fin v → Bool) :
    deriv3 (fun z => c && z i) a u w x = false := by
  unfold deriv3
  have h : deriv2 (fun z => c && z i) a u = fun _ => false := funext (deriv2_mono1 c i a u)
  rw [h, deriv1_const]

private theorem deriv1_mono2 {v : Nat} (c : Bool) (i j : Fin v) (a x : Fin v → Bool) :
    deriv1 (fun z => c && z i && z j) a x =
      xor (xor ((c && a j) && x i) ((c && a i) && x j)) (c && a i && a j) := by
  unfold deriv1 vecXor; dsimp only
  cases c <;> cases x i <;> cases x j <;> cases a i <;> cases a j <;> rfl

private theorem deriv2_mono2 {v : Nat} (c : Bool) (i j : Fin v) (a u x : Fin v → Bool) :
    deriv2 (fun z => c && z i && z j) a u x =
      xor (c && a j && u i) (c && a i && u j) := by
  unfold deriv2
  have h : deriv1 (fun z => c && z i && z j) a =
      fun z => xor (xor ((c && a j) && z i) ((c && a i) && z j)) (c && a i && a j) :=
    funext (deriv1_mono2 c i j a)
  rw [h, deriv1_xor_fn, deriv1_xor_fn, deriv1_mono1, deriv1_mono1, deriv1_const,
    xor_false_right_b]

private theorem deriv3_mono2 {v : Nat} (c : Bool) (i j : Fin v) (a u w x : Fin v → Bool) :
    deriv3 (fun z => c && z i && z j) a u w x = false := by
  unfold deriv3
  have h : deriv2 (fun z => c && z i && z j) a u =
      fun _ => xor (c && a j && u i) (c && a i && u j) :=
    funext (deriv2_mono2 c i j a u)
  rw [h, deriv1_const]

private theorem deriv1_mono3 {v : Nat} (c : Bool) (i j k : Fin v) (a x : Fin v → Bool) :
    deriv1 (fun z => c && z i && z j && z k) a x =
      xor
        (xor (xor ((c && a k) && x i && x j) ((c && a j) && x i && x k))
             ((c && a i) && x j && x k))
        (xor (xor (xor ((c && a j && a k) && x i) ((c && a i && a k) && x j))
                  ((c && a i && a j) && x k))
             (c && a i && a j && a k)) := by
  unfold deriv1 vecXor; dsimp only
  cases c <;> cases x i <;> cases x j <;> cases x k <;>
    cases a i <;> cases a j <;> cases a k <;> rfl

/-- Exact 6-permutation trilinear polarization of a single cubic hyperedge `c · x_i x_j x_k`. -/
def mono3Polarize {v : Nat} (c : Bool) (i j k : Fin v) (a u w : Fin v → Bool) : Bool :=
  c && xor (xor (xor (a i && u j && w k) (a i && u k && w j))
                (xor (a j && u i && w k) (a j && u k && w i)))
           (xor (a k && u i && w j) (a k && u j && w i))

private theorem deriv3_mono3 {v : Nat} (c : Bool) (i j k : Fin v) (a u w x : Fin v → Bool) :
    deriv3 (fun z => c && z i && z j && z k) a u w x = mono3Polarize c i j k a u w := by
  show deriv2 (deriv1 (fun z => c && z i && z j && z k) a) u w x = _
  have h1 : deriv1 (fun z => c && z i && z j && z k) a =
      fun z => xor
        (xor (xor ((c && a k) && z i && z j) ((c && a j) && z i && z k))
             ((c && a i) && z j && z k))
        (xor (xor (xor ((c && a j && a k) && z i) ((c && a i && a k) && z j))
                  ((c && a i && a j) && z k))
             (c && a i && a j && a k)) :=
    funext (deriv1_mono3 c i j k a)
  rw [h1, deriv2_xor_fn, deriv2_xor_fn, deriv2_xor_fn, deriv2_mono2, deriv2_mono2, deriv2_mono2,
    deriv2_xor_fn, deriv2_xor_fn, deriv2_xor_fn, deriv2_mono1, deriv2_mono1, deriv2_mono1]
  have hconst : deriv2 (fun _ : Fin v → Bool => c && a i && a j && a k) u w x = false := by
    dsimp only [deriv2]; rw [funext (deriv1_const _ u)]; exact deriv1_const _ w x
  rw [hconst]
  unfold mono3Polarize
  cases c <;> cases a i <;> cases a j <;> cases a k <;>
    cases u i <;> cases u j <;> cases u k <;>
    cases w i <;> cases w j <;> cases w k <;> rfl

/-- Exact basepoint-independent symplectic trilinear polarization `B_a(u, w)` of `cub`. -/
def cubicPolarize {v : Nat} (cub : Fin v → Fin v → Fin v → Bool)
    (a u w : Fin v → Bool) : Bool :=
  finXor (fun i => finXor (fun j => finXor (fun k => mono3Polarize (cub i j k) i j k a u w)))

theorem evalLin_deriv3_zero {v : Nat} (lin : Fin v → Bool) (a u w x : Fin v → Bool) :
    deriv3 (evalLin lin) a u w x = false := by
  unfold evalLin
  rw [deriv3_finXor]
  simp only [deriv3_mono1, finXor_const_false]

theorem evalQuad_deriv3_zero {v : Nat} (quad : Fin v → Fin v → Bool) (a u w x : Fin v → Bool) :
    deriv3 (evalQuad quad) a u w x = false := by
  unfold evalQuad
  rw [deriv3_finXor]
  have h : (fun i => deriv3 (fun z => finXor (fun j => quad i j && z i && z j)) a u w x) =
      (fun _ => false) := by
    funext i
    rw [deriv3_finXor]
    simp only [deriv3_mono2, finXor_const_false]
  rw [h, finXor_const_false]

/-- **Cubic Trilinear Polarization Theorem**: the 3rd discrete derivative of ANY cubic hypergraph
    polynomial `evalCubic c0 lin quad cub` is completely independent of `x`, `c0`, `lin`, and `quad`,
    equalling `cubicPolarize cub a u w`. -/
theorem cubic_deriv3_const {v : Nat} (c0 : Bool) (lin : Fin v → Bool)
    (quad : Fin v → Fin v → Bool) (cub : Fin v → Fin v → Fin v → Bool)
    (a u w x : Fin v → Bool) :
    deriv3 (evalCubic c0 lin quad cub) a u w x = cubicPolarize cub a u w := by
  unfold evalCubic
  rw [deriv3_xor_fn, deriv3_xor_fn, deriv3_xor_fn]
  have hc0 : deriv3 (fun _ : Fin v → Bool => c0) a u w x = false := by
    unfold deriv3 deriv2
    have h1 : deriv1 (fun _ : Fin v → Bool => c0) a = fun _ => false := funext (deriv1_const c0 a)
    rw [h1]
    have h2 : deriv1 (fun _ : Fin v → Bool => false) u = fun _ => false :=
      funext (deriv1_const false u)
    rw [h2]
    exact deriv1_const false w x
  rw [hc0, evalLin_deriv3_zero, evalQuad_deriv3_zero,
      xor_false_left_b, xor_false_left_b, xor_false_left_b]
  unfold evalCubHomog cubicPolarize
  rw [deriv3_finXor]
  apply finXor_congr; intro i
  rw [deriv3_finXor]
  apply finXor_congr; intro j
  rw [deriv3_finXor]
  apply finXor_congr; intro k
  exact deriv3_mono3 (cub i j k) i j k a u w x

/-- **Hadamard-Coupling Blindness of `U^3` Polarization**: adding ANY quadratic coupling `quad'`
    (such as the middle Hadamard layer `x · y` in 2-sandwich Cubic Forrelation) leaves the third
    discrete derivative identically unchanged. -/
theorem cubic_forrelation_polarization_blind_to_hadamard {v : Nat}
    (c0 : Bool) (lin : Fin v → Bool)
    (quad quad' : Fin v → Fin v → Bool) (cub : Fin v → Fin v → Fin v → Bool)
    (a u w x : Fin v → Bool) :
    deriv3 (evalCubic c0 lin (fun i j => xor (quad i j) (quad' i j)) cub) a u w x =
      deriv3 (evalCubic c0 lin quad cub) a u w x := by
  rw [cubic_deriv3_const, cubic_deriv3_const]

/-- **Gowers `U^3` Quadratic Degree-Drop Theorem**: for ANY cubic hypergraph polynomial
    `P = evalCubic c0 lin quad cub` and ANY direction `a`, its directional derivative `deriv1 P a`
    has identically vanishing third-order discrete derivative (`deg(Δ_a P) ≤ 2`), placing every
    directional slice in the polynomial-time Clifford/Dickson quadratic class. -/
theorem cubic_deriv1_is_quadratic {v : Nat} (c0 : Bool) (lin : Fin v → Bool)
    (quad : Fin v → Fin v → Bool) (cub : Fin v → Fin v → Fin v → Bool)
    (a u v_dir w x : Fin v → Bool) :
    deriv3 (deriv1 (evalCubic c0 lin quad cub) a) u v_dir w x = false := by
  unfold deriv3
  have h2 : deriv2 (deriv1 (evalCubic c0 lin quad cub) a) u v_dir =
      fun z => cubicPolarize cub a u v_dir := by
    funext z
    exact cubic_deriv3_const c0 lin quad cub a u v_dir z
  rw [h2, deriv1_const]

theorem cubic_homogDeriv1_is_quadratic {v : Nat} (c0 : Bool) (lin : Fin v → Bool)
    (quad : Fin v → Fin v → Bool) (cub : Fin v → Fin v → Fin v → Bool)
    (a u v_dir w x : Fin v → Bool) :
    deriv3 (homogDeriv1 (evalCubic c0 lin quad cub) a) u v_dir w x = false := by
  unfold deriv3 deriv2
  have h1 : deriv1 (homogDeriv1 (evalCubic c0 lin quad cub) a) u =
      deriv2 (evalCubic c0 lin quad cub) a u :=
    funext (deriv1_homogDeriv1_eq _ a u)
  rw [h1]
  exact cubic_deriv1_is_quadratic c0 lin quad cub a u v_dir w x

/-! ### Section 4: Binary Indexing `Fin (2^v) ≃ (Fin v → Bool)`, Bijection Sums & `coPromiseBQP` Certificates -/

private theorem sub_pow2_lt {v m : Nat} (hm : m < 2 ^ (v + 1)) : m - 2 ^ v < 2 ^ v := by
  rw [Nat.pow_succ, Nat.mul_two] at hm
  omega

private theorem add_pow2_lt {v m : Nat} (hm : m < 2 ^ v) : 2 ^ v + m < 2 ^ (v + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  omega

private theorem lt_pow2_succ {v m : Nat} (hm : m < 2 ^ v) : m < 2 ^ (v + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- Exact binary decoding `Fin (2^v) → (Fin v → Bool)` compatible with `bsnoc` and `cubeSum`. -/
def decodeBits : {v : Nat} → Fin (2 ^ v) → (Fin v → Bool)
  | 0, _ => fun k => k.elim0
  | v + 1, idx =>
      if h : idx.val < 2 ^ v then
        bsnoc (decodeBits ⟨idx.val, h⟩) false
      else
        bsnoc (decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩) true

theorem decodeBits_succ_lt {v : Nat} (idx : Fin (2 ^ (v + 1))) (hlt : idx.val < 2 ^ v) :
    decodeBits idx = bsnoc (decodeBits ⟨idx.val, hlt⟩) false := by
  change (if h : idx.val < 2 ^ v then bsnoc (decodeBits ⟨idx.val, h⟩) false
          else bsnoc (decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩) true) = _
  split
  · rfl
  · rename_i hn; exact absurd hlt hn

theorem decodeBits_succ_ge {v : Nat} (idx : Fin (2 ^ (v + 1))) (hnlt : ¬ idx.val < 2 ^ v) :
    decodeBits idx = bsnoc (decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩) true := by
  change (if h : idx.val < 2 ^ v then bsnoc (decodeBits ⟨idx.val, h⟩) false
          else bsnoc (decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩) true) = _
  split
  · rename_i hl; exact absurd hl hnlt
  · rfl

private def encodeBitsStep {v : Nat} (sub : Fin (2 ^ v)) (b : Bool) : Fin (2 ^ (v + 1)) :=
  if b then ⟨2 ^ v + sub.val, add_pow2_lt sub.isLt⟩
  else ⟨sub.val, lt_pow2_succ sub.isLt⟩

/-- Exact binary encoding `(Fin v → Bool) → Fin (2^v)`. -/
def encodeBits : {v : Nat} → (Fin v → Bool) → Fin (2 ^ v)
  | 0, _ => ⟨0, by decide⟩
  | v + 1, x => encodeBitsStep (encodeBits (fun i : Fin v => x i.castSucc)) (x (Fin.last v))

/-- Computational basis index `|0^v⟩` in `Fin (2^v)`. -/
def zeroIdx (v : Nat) : Fin (2 ^ v) := ⟨0, Nat.two_pow_pos v⟩

theorem decodeBits_zeroIdx (v : Nat) : decodeBits (zeroIdx v) = vecZero := by
  induction v with
  | zero => funext k; exact k.elim0
  | succ v ih =>
      have hlt : (zeroIdx (v + 1)).val < 2 ^ v := Nat.two_pow_pos v
      rw [decodeBits_succ_lt (zeroIdx (v + 1)) hlt]
      change bsnoc (decodeBits (zeroIdx v)) false = vecZero
      rw [ih, bsnoc_zero]

theorem decodeBits_encodeBits : {v : Nat} → (x : Fin v → Bool) →
    decodeBits (encodeBits x) = x
  | 0, x => funext (fun k => k.elim0)
  | v + 1, x => by
      simp only [encodeBits, encodeBitsStep]
      cases hx : x (Fin.last v) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hlt : (encodeBits (fun i : Fin v => x i.castSucc)).val < 2 ^ v :=
            (encodeBits _).isLt
          rw [decodeBits_succ_lt _ hlt, decodeBits_encodeBits, ← hx]
          exact bsnoc_eta x
      | true =>
          simp only [↓reduceIte]
          have hnlt : ¬ (2 ^ v + (encodeBits (fun i : Fin v => x i.castSucc)).val < 2 ^ v) := by
            omega
          rw [decodeBits_succ_ge _ hnlt]
          have hsub : (⟨2 ^ v + (encodeBits (fun i : Fin v => x i.castSucc)).val - 2 ^ v,
              sub_pow2_lt (add_pow2_lt (encodeBits _).isLt)⟩ : Fin (2 ^ v)) =
              encodeBits (fun i : Fin v => x i.castSucc) := by
            ext; dsimp only; omega
          rw [hsub, decodeBits_encodeBits, ← hx]
          exact bsnoc_eta x

theorem encodeBits_decodeBits : {v : Nat} → (idx : Fin (2 ^ v)) →
    encodeBits (decodeBits idx) = idx
  | 0, idx => by
      ext; dsimp [encodeBits]
      have hi := idx.isLt
      omega
  | v + 1, idx => by
      by_cases hlt : idx.val < 2 ^ v
      · rw [decodeBits_succ_lt idx hlt]
        simp only [encodeBits, bsnoc_last]
        have hslice : (fun i : Fin v => bsnoc (decodeBits ⟨idx.val, hlt⟩) false i.castSucc) =
            decodeBits ⟨idx.val, hlt⟩ := funext (bsnoc_castSucc _ false)
        rw [hslice, encodeBits_decodeBits]
        rfl
      · rw [decodeBits_succ_ge idx hlt]
        simp only [encodeBits, bsnoc_last]
        have hslice : (fun i : Fin v =>
            bsnoc (decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩) true i.castSucc) =
            decodeBits ⟨idx.val - 2 ^ v, sub_pow2_lt idx.isLt⟩ := funext (bsnoc_castSucc _ true)
        rw [hslice, encodeBits_decodeBits]
        ext; dsimp [encodeBitsStep]; omega

private theorem finSum_reindex_eq {R : Type} [CommRingOps R] {m n : Nat} (h : m = n)
    (f : Fin n → R) :
    finSum (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) = finSum f := by
  subst h; rfl

/-- Equivalence between structural hypercube summation `cubeSum` and `finSum` over `Fin (2^v)`. -/
theorem cubeSum_eq_finSum {R : Type} [CommRingOps R] :
    {v : Nat} → (g : (Fin v → Bool) → R) →
    cubeSum g = finSum (fun idx : Fin (2 ^ v) => g (decodeBits idx))
  | 0, g => by
      simp only [cubeSum, finSum, zero_add]
      congr 1
  | v + 1, g => by
      simp only [cubeSum]
      rw [cubeSum_eq_finSum (fun x => g (bsnoc x false)),
          cubeSum_eq_finSum (fun x => g (bsnoc x true))]
      have hpow : 2 ^ v + 2 ^ v = 2 ^ (v + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [← finSum_reindex_eq hpow (fun idx : Fin (2 ^ (v + 1)) => g (decodeBits idx))]
      rw [finSum_split]
      congr 1
      · apply finSum_congr; intro i
        dsimp only [Fin.castAdd]
        rw [decodeBits_succ_lt _ i.isLt]
        rfl
      · apply finSum_congr; intro j
        dsimp only [Fin.natAdd]
        have hnlt : ¬ (2 ^ v + j.val < 2 ^ v) := by omega
        rw [decodeBits_succ_ge _ hnlt]
        congr 3
        ext; dsimp only; omega

/-- Constructive bijection invariance of `finSum` over any `CommRingOps R` via Kronecker-delta
    double summation (`finSum_single` + `finSum_comm`), completely avoiding `Classical.choice`. -/
theorem finSum_bijection {R : Type} [CommRingOps R] {N : Nat}
    (π τ : Fin N → Fin N)
    (hleft : ∀ i, τ (π i) = i) (hright : ∀ j, π (τ j) = j)
    (F : Fin N → R) :
    finSum (fun i => F (π i)) = finSum F := by
  have h1 : (fun i : Fin N => F (π i)) =
      (fun i : Fin N => finSum (fun j : Fin N => if j = π i then F j else 0)) := by
    funext i
    have hc : (fun j : Fin N => if j = π i then F j else 0) =
        (fun j : Fin N => if j = π i then F (π i) else 0) := by
      funext j
      split
      · rename_i hj; rw [hj]
      · rfl
    rw [hc]
    exact (finSum_single (π i) (F (π i))).symm
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  have hiff : ∀ i : Fin N, (j = π i) ↔ (i = τ j) := by
    intro i
    constructor
    · intro h; subst h; exact (hleft i).symm
    · intro h; subst h; exact (hright j).symm
  have h2 : (fun i : Fin N => if j = π i then F j else 0) =
      (fun i : Fin N => if i = τ j then F j else 0) := by
    funext i
    split
    · rename_i hij
      have hit : i = τ j := (hiff i).mp hij
      split
      · rfl
      · rename_i hni; exact absurd hit hni
    · rename_i hnij
      split
      · rename_i hit; exact absurd ((hiff i).mpr hit) hnij
      · rfl
  rw [h2]
  exact finSum_single (τ j) (F j)

/-- Constructive bijection invariance of `cubeSum` on `Fin v → Bool`. -/
theorem cubeSum_bijection {R : Type} [CommRingOps R] {v : Nat}
    (σ ρ : (Fin v → Bool) → (Fin v → Bool))
    (hleft : ∀ x, ρ (σ x) = x) (hright : ∀ y, σ (ρ y) = y)
    (g : (Fin v → Bool) → R) :
    cubeSum (fun x => g (σ x)) = cubeSum g := by
  rw [cubeSum_eq_finSum, cubeSum_eq_finSum]
  let π : Fin (2 ^ v) → Fin (2 ^ v) := fun i => encodeBits (σ (decodeBits i))
  let τ : Fin (2 ^ v) → Fin (2 ^ v) := fun j => encodeBits (ρ (decodeBits j))
  have hπ : (fun idx : Fin (2 ^ v) => g (σ (decodeBits idx))) =
      (fun idx : Fin (2 ^ v) => g (decodeBits (π idx))) := by
    funext idx
    dsimp [π]
    rw [decodeBits_encodeBits]
  rw [hπ]
  exact finSum_bijection π τ
    (fun i => by dsimp [π, τ]; rw [decodeBits_encodeBits, hleft, encodeBits_decodeBits])
    (fun j => by dsimp [π, τ]; rw [decodeBits_encodeBits, hright, encodeBits_decodeBits])
    (fun idx => g (decodeBits idx))

/-- Constructive involution invariance of `cubeSum`. -/
theorem cubeSum_involution {R : Type} [CommRingOps R] {v : Nat}
    (σ : (Fin v → Bool) → (Fin v → Bool))
    (hinv : ∀ x, σ (σ x) = x)
    (g : (Fin v → Bool) → R) :
    cubeSum (fun x => g (σ x)) = cubeSum g :=
  cubeSum_bijection σ σ hinv hinv g

/-- Exact integer phase sum `∑_{x ∈ F_2^v} (-1)^{P(x)}` of a Boolean polynomial `P`. -/
def phaseSum {v : Nat} (P : (Fin v → Bool) → Bool) : Int :=
  cubeSum (fun x => bsign (P x))

theorem bsign_not (b : Bool) : bsign (!b) = -bsign b := by
  cases b <;> rfl

/-- **General Involution Destructive-Interference Theorem (`coPromiseBQP` Pairing Witness)**:
    if an involution `σ` on `F_2^v` flips `P` everywhere (`P(σ(x)) = !P(x)`), then
    `2 * phaseSum P = 0` and `phaseSum P = 0`. -/
theorem two_mul_phaseSum_eq_zero_of_involution {v : Nat}
    {P : (Fin v → Bool) → Bool}
    (σ : (Fin v → Bool) → (Fin v → Bool))
    (hinv : ∀ x, σ (σ x) = x)
    (hflip : ∀ x, P (σ x) = !(P x)) :
    2 * phaseSum P = 0 := by
  have hsum : phaseSum P = -phaseSum P := by
    calc phaseSum P
        = cubeSum (fun x => bsign (P (σ x))) := (cubeSum_involution σ hinv _).symm
      _ = cubeSum (fun x => -bsign (P x)) := by
          have hc : (fun x => bsign (P (σ x))) = (fun x => -bsign (P x)) := by
            funext x; rw [hflip x, bsign_not]
          rw [hc]
      _ = -phaseSum P := cubeSum_neg _
  omega

theorem phaseSum_eq_zero_of_involution {v : Nat}
    {P : (Fin v → Bool) → Bool}
    (σ : (Fin v → Bool) → (Fin v → Bool))
    (hinv : ∀ x, σ (σ x) = x)
    (hflip : ∀ x, P (σ x) = !(P x)) :
    phaseSum P = 0 := by
  have h2 := two_mul_phaseSum_eq_zero_of_involution σ hinv hflip
  omega

/-- **Shift-Flip Destructive-Interference Certificate**: if a translation `x ↦ x ⊕ a` flips `P`
    everywhere (`P(x ⊕ a) = !P(x)`), then `phaseSum P = 0`. -/
theorem phaseSum_eq_zero_of_shift_flip {v : Nat}
    {P : (Fin v → Bool) → Bool}
    (a : Fin v → Bool)
    (hflip : ∀ x : Fin v → Bool, P (vecXor x a) = !(P x)) :
    phaseSum P = 0 :=
  phaseSum_eq_zero_of_involution (fun x => vecXor x a) (fun x => vecXor_cancel_right x a) hflip

/-- **Symplectic-Radical / Cubic-Center Shift Certificate**: if `Δ_u Δ_a P(0) = 0` for all `u`
    and `Δ_a P` is degree-0 (`∀ u, deriv2 P a u vecZero = false`, automatic for degree-`≤ 2` `P`
    when `a ∈ rad(B)`) with `P(a) ⊕ P(0) = true`, then `P(x ⊕ a) = !P(x)` everywhere and
    `phaseSum P = 0`. -/
theorem phaseSum_eq_zero_of_radical_flip {v : Nat}
    {P : (Fin v → Bool) → Bool} (a : Fin v → Bool)
    (hrad : ∀ u : Fin v → Bool, deriv2 P a u vecZero = false)
    (hodd : xor (P a) (P vecZero) = true) :
    phaseSum P = 0 := by
  apply phaseSum_eq_zero_of_shift_flip a
  intro x
  have hconst : deriv1 P a x = deriv1 P a vecZero :=
    eq_const_of_deriv1_zero hrad x
  have h0 : deriv1 P a vecZero = true := by
    unfold deriv1; rw [vecXor_zero_left]; exact hodd
  rw [h0] at hconst
  exact (xor_eq_true_iff_not _ _).mp hconst

/-! ### Section 5: `F_2` Matrix-Affine Maps & The Three-Rung Refutation Separation Hierarchy -/

/-- `m × n` Boolean matrix-vector multiplication over `F_2`. -/
def matVecF2 {m n : Nat} (A : Fin m → Fin n → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  fun i => finXor (fun j => A i j && x j)

/-- `m × k × n` Boolean matrix multiplication over `F_2`. -/
def matMulF2 {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool) :
    Fin m → Fin n → Bool :=
  fun i j => finXor (fun l => A i l && B l j)

/-- `n × n` Boolean identity matrix over `F_2`. -/
def matIdF2 (n : Nat) : Fin n → Fin n → Bool :=
  fun i j => decide (i = j)

/-- `F_2`-affine transformation `τ(x) = A x ⊕ a`. -/
def affineMap {v : Nat} (A : Fin v → Fin v → Bool) (a : Fin v → Bool)
    (x : Fin v → Bool) : Fin v → Bool :=
  vecXor (matVecF2 A x) a

theorem matVecF2_zero {m n : Nat} (A : Fin m → Fin n → Bool) :
    matVecF2 A vecZero = vecZero := by
  funext i
  unfold matVecF2 vecZero
  have h : (fun j : Fin n => A i j && false) = (fun _ => false) := by
    funext j; cases A i j <;> rfl
  rw [h, finXor_const_false]

theorem matVecF2_xor {m n : Nat} (A : Fin m → Fin n → Bool) (x y : Fin n → Bool) :
    matVecF2 A (vecXor x y) = vecXor (matVecF2 A x) (matVecF2 A y) := by
  funext i
  unfold matVecF2 vecXor
  rw [← finXor_xor]
  apply finXor_congr; intro j
  cases A i j <;> cases x j <;> cases y j <;> rfl

theorem matVecF2_id {n : Nat} (x : Fin n → Bool) : matVecF2 (matIdF2 n) x = x := by
  funext i
  unfold matVecF2 matIdF2
  have h : (fun j : Fin n => decide (i = j) && x j) =
      (fun j : Fin n => if j = i then x i else false) := by
    funext j
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := fun e => hij e.symm
      simp [hij, hji]
  rw [h, finXor_single]

theorem matVecF2_comp {m k n : Nat} (A : Fin m → Fin k → Bool) (B : Fin k → Fin n → Bool)
    (x : Fin n → Bool) :
    matVecF2 A (matVecF2 B x) = matVecF2 (matMulF2 A B) x := by
  funext i
  unfold matVecF2 matMulF2
  have h1 : (fun l : Fin k => A i l && finXor (fun j : Fin n => B l j && x j)) =
      (fun l : Fin k => finXor (fun j : Fin n => A i l && B l j && x j)) := by
    funext l
    rw [and_finXor_right]
    apply finXor_congr; intro j
    cases A i l <;> cases B l j <;> cases x j <;> rfl
  rw [h1, finXor_comm]
  apply finXor_congr; intro j
  rw [and_finXor_left]

theorem affineMap_involutive {v : Nat} (A : Fin v → Fin v → Bool) (a : Fin v → Bool)
    (hA : matMulF2 A A = matIdF2 v) (ha : matVecF2 A a = a) (x : Fin v → Bool) :
    affineMap A a (affineMap A a x) = x := by
  unfold affineMap
  rw [matVecF2_xor, matVecF2_comp, hA, matVecF2_id, ha, vecXor_cancel_right]

/-- **Affine-Involution Destructive-Interference Certificate**: if `A^2 = I`, `A a = a`, and
    `P(A x ⊕ a) = !P(x)` for all `x`, then `phaseSum P = 0`. -/
theorem phaseSum_eq_zero_of_affine_involution {v : Nat}
    {P : (Fin v → Bool) → Bool}
    (A : Fin v → Fin v → Bool) (a : Fin v → Bool)
    (hA : matMulF2 A A = matIdF2 v) (ha : matVecF2 A a = a)
    (hflip : ∀ x : Fin v → Bool, P (affineMap A a x) = !(P x)) :
    phaseSum P = 0 :=
  phaseSum_eq_zero_of_involution (affineMap A a) (affineMap_involutive A a hA ha) hflip

/-! #### Rung 1 (`v = 4`): Vanishing Cubic Sum With NO Translation Flip, Certified by Affine Involution -/

/-- Explicit 3-gate cubic phase polynomial on `v = 4` variables:
    `P_no_shift(x) = x_0 ⊕ x_1 x_2 ⊕ x_0 x_1 x_3` (`Z(0)`, `CZ(1,2)`, `CCZ(0,1,3)`). -/
def P_no_shift : (Fin 4 → Bool) → Bool :=
  evalCubic false
    (fun i => i.val == 0)
    (fun i j => i.val == 1 && j.val == 2)
    (fun i j k => i.val == 0 && j.val == 1 && k.val == 3)

theorem P_no_shift_closed_form (x : Fin 4 → Bool) :
    P_no_shift x = xor (xor (x 0) (x 1 && x 2)) (x 0 && x 1 && x 3) := by
  revert x; decide

theorem phaseSum_P_no_shift_eq_zero : phaseSum P_no_shift = 0 := by
  decide

/-- **Incompleteness of Translation-Flip Certificates**: `P_no_shift` has `phaseSum = 0`, yet
    NO translation `x ↦ x ⊕ a` satisfies `∀ x, P_no_shift(x ⊕ a) = !P_no_shift(x)`. -/
theorem no_shift_flips_P_no_shift :
    ∀ a : Fin 4 → Bool, ¬ (∀ x : Fin 4 → Bool, P_no_shift (vecXor x a) = !(P_no_shift x)) := by
  decide

/-- Explicit `4 × 4` `F_2` involution matrix `A_no_shift`: `CNOT(1, 0)` + `CNOT(1, 2)`. -/
def A_no_shift : Fin 4 → Fin 4 → Bool := fun i j =>
  (i.val == j.val) || (i.val == 0 && j.val == 1) || (i.val == 2 && j.val == 1)

/-- Translation vector `a_no_shift = (1, 0, 0, 0)` (`X(0)`). -/
def a_no_shift : Fin 4 → Bool := fun i => i.val == 0

theorem A_no_shift_sq : matMulF2 A_no_shift A_no_shift = matIdF2 4 := by
  funext i j; revert i j; decide
theorem A_no_shift_fixes_a : matVecF2 A_no_shift a_no_shift = a_no_shift := by
  funext i; revert i; decide

/-- Even though no translation flips `P_no_shift`, the affine involution
    `σ(x) = (x_0 ⊕ x_1 ⊕ 1, x_1, x_2 ⊕ x_1, x_3)` DOES flip `P_no_shift` everywhere! -/
theorem affine_involution_flips_P_no_shift :
    ∀ x : Fin 4 → Bool, P_no_shift (affineMap A_no_shift a_no_shift x) = !(P_no_shift x) := by
  decide

/-! #### Rung 2 (`v = 6`): Vanishing Cubic Sum With NO Affine Bijection Flip (`AGL(6, F_2)` Obstruction) -/

/-- Explicit 6-monomial cubic phase polynomial on `v = 6` variables:
    `P_no_affine(x) = x_0 ⊕ x_1 ⊕ x_0 x_1 ⊕ x_0 x_2 x_3 ⊕ x_0 x_4 x_5 ⊕ x_1 x_3 x_4`. -/
def P_no_affine : (Fin 6 → Bool) → Bool :=
  evalCubic false
    (fun i => i.val == 0 || i.val == 1)
    (fun i j => i.val == 0 && j.val == 1)
    (fun i j k =>
      (i.val == 0 && j.val == 2 && k.val == 3) ||
      (i.val == 0 && j.val == 4 && k.val == 5) ||
      (i.val == 1 && j.val == 3 && k.val == 4))

theorem phaseSum_P_no_affine_eq_zero : phaseSum P_no_affine = 0 := by
  decide

theorem P_no_affine_zero_on_codim2_subspace (x : Fin 6 → Bool)
    (hx0 : x 0 = false) (hx1 : x 1 = false) :
    P_no_affine x = false := by
  revert x; decide

/-- The 22 multilinear basis monomials of the Reed–Muller code `RM(2, 6)`:
    index `0` is `1`, `1..6` are `y_0..y_5`, and `7..21` are `y_i y_j` (`0 ≤ i < j < 6`). -/
def monoRM26 (k : Fin 22) (y : Fin 6 → Bool) : Bool :=
  match k.val with
  | 0 => true
  | 1 => y 0 | 2 => y 1 | 3 => y 2 | 4 => y 3 | 5 => y 4 | 6 => y 5
  | 7 => y 0 && y 1 | 8 => y 0 && y 2 | 9 => y 0 && y 3 | 10 => y 0 && y 4 | 11 => y 0 && y 5
  | 12 => y 1 && y 2 | 13 => y 1 && y 3 | 14 => y 1 && y 4 | 15 => y 1 && y 5
  | 16 => y 2 && y 3 | 17 => y 2 && y 4 | 18 => y 2 && y 5
  | 19 => y 3 && y 4 | 20 => y 3 && y 5
  | _ => y 4 && y 5

/-- Canonical index in `Fin 22` of the quadratic product `y_i && y_j` (`y_i^2 = y_i` on diagonal). -/
def pairToRM26 (i j : Fin 6) : Fin 22 :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a == b then
    match a with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩
    | 3 => ⟨4, by decide⟩ | 4 => ⟨5, by decide⟩ | _ => ⟨6, by decide⟩
  else
    match a, b with
    | 0, 1 => ⟨7, by decide⟩  | 0, 2 => ⟨8, by decide⟩  | 0, 3 => ⟨9, by decide⟩
    | 0, 4 => ⟨10, by decide⟩ | 0, 5 => ⟨11, by decide⟩
    | 1, 2 => ⟨12, by decide⟩ | 1, 3 => ⟨13, by decide⟩ | 1, 4 => ⟨14, by decide⟩
    | 1, 5 => ⟨15, by decide⟩
    | 2, 3 => ⟨16, by decide⟩ | 2, 4 => ⟨17, by decide⟩ | 2, 5 => ⟨18, by decide⟩
    | 3, 4 => ⟨19, by decide⟩ | 3, 5 => ⟨20, by decide⟩
    | _, _ => ⟨21, by decide⟩

theorem monoRM26_pairToRM26 (i j : Fin 6) (y : Fin 6 → Bool) :
    monoRM26 (pairToRM26 i j) y = (y i && y j) := by
  revert i j y; decide

/-- Evaluate a `22`-coefficient polynomial in `RM(2, 6)` at `y ∈ F_2^6`. -/
def evalRM26 (coeffs : Fin 22 → Bool) (y : Fin 6 → Bool) : Bool :=
  finXor (fun k : Fin 22 => coeffs k && monoRM26 k y)

theorem evalRM26_zero (y : Fin 6 → Bool) : evalRM26 vecZero y = false := by
  unfold evalRM26 vecZero
  simp only [Bool.false_and, finXor_const_false]

/-- Expand the product `(c1 ⊕ ⨁_i l1_i y_i) && (c2 ⊕ ⨁_j l2_j y_j)` of ANY two affine forms on
    `F_2^6` into its exact `RM(2, 6)` coefficient vector. -/
def mulAff6ToRM26 (c1 : Bool) (l1 : Fin 6 → Bool) (c2 : Bool) (l2 : Fin 6 → Bool) :
    Fin 22 → Bool := fun k =>
  xor
    (xor (if k = ⟨0, by decide⟩ then c1 && c2 else false)
         (finXor (fun i : Fin 6 =>
           if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false)))
    (finXor (fun i : Fin 6 => finXor (fun j : Fin 6 =>
      if k = pairToRM26 i j then l1 i && l2 j else false)))

theorem evalRM26_mulAff6 (c1 : Bool) (l1 : Fin 6 → Bool) (c2 : Bool) (l2 : Fin 6 → Bool)
    (y : Fin 6 → Bool) :
    evalRM26 (mulAff6ToRM26 c1 l1 c2 l2) y =
      (xor c1 (evalLin l1 y) && xor c2 (evalLin l2 y)) := by
  unfold evalRM26 mulAff6ToRM26 evalLin
  have hdist : (fun k : Fin 22 =>
      (xor (xor (if k = ⟨0, by decide⟩ then c1 && c2 else false)
                (finXor (fun i : Fin 6 =>
                  if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false)))
           (finXor (fun i : Fin 6 => finXor (fun j : Fin 6 =>
             if k = pairToRM26 i j then l1 i && l2 j else false)))) && monoRM26 k y) =
      (fun k : Fin 22 =>
        xor (xor ((if k = ⟨0, by decide⟩ then c1 && c2 else false) && monoRM26 k y)
                 (finXor (fun i : Fin 6 =>
                   (if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false) &&
                     monoRM26 k y)))
            (finXor (fun i : Fin 6 => finXor (fun j : Fin 6 =>
              (if k = pairToRM26 i j then l1 i && l2 j else false) && monoRM26 k y)))) := by
    funext k
    have hx : ∀ a b c m : Bool, (xor (xor a b) c && m) = xor (xor (a && m) (b && m)) (c && m) := by
      decide
    rw [hx, and_finXor_left, and_finXor_left]
    congr 1
    apply finXor_congr; intro i
    exact and_finXor_left _ _
  rw [hdist, finXor_xor, finXor_xor]
  -- Term 0: constant
  have ht0 : finXor (fun k : Fin 22 =>
      (if k = ⟨0, by decide⟩ then c1 && c2 else false) && monoRM26 k y) = (c1 && c2) := by
    have hc : (fun k : Fin 22 =>
        (if k = ⟨0, by decide⟩ then c1 && c2 else false) && monoRM26 k y) =
        (fun k : Fin 22 => if k = ⟨0, by decide⟩ then c1 && c2 else false) := by
      funext k
      split
      · rename_i hk; rw [hk]; dsimp [monoRM26]; exact Bool.and_true _
      · rfl
    rw [hc, finXor_single]
  -- Term 1: linear
  have ht1 : finXor (fun k : Fin 22 => finXor (fun i : Fin 6 =>
      (if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false) && monoRM26 k y)) =
      xor (c1 && finXor (fun i : Fin 6 => l2 i && y i))
          (finXor (fun i : Fin 6 => l1 i && y i) && c2) := by
    rw [finXor_comm]
    have hc : (fun i : Fin 6 => finXor (fun k : Fin 22 =>
        (if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false) && monoRM26 k y)) =
        (fun i : Fin 6 => xor ((c1 && l2 i) && y i) ((l1 i && y i) && c2)) := by
      funext i
      have hk1 : (fun k : Fin 22 =>
          (if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) else false) && monoRM26 k y) =
          (fun k : Fin 22 =>
            if k = pairToRM26 i i then xor (c1 && l2 i) (l1 i && c2) && monoRM26 (pairToRM26 i i) y
            else false) := by
        funext k
        by_cases hk : k = pairToRM26 i i
        · subst hk; simp
        · simp [hk]
      rw [hk1, finXor_single, monoRM26_pairToRM26]
      cases c1 <;> cases c2 <;> cases l1 i <;> cases l2 i <;> cases y i <;> rfl
    rw [hc, finXor_xor, and_finXor_right, and_finXor_left]
    congr 1
    · apply finXor_congr; intro i; cases c1 <;> cases l2 i <;> cases y i <;> rfl
  -- Term 2: bilinear
  have ht2 : finXor (fun k : Fin 22 => finXor (fun i : Fin 6 => finXor (fun j : Fin 6 =>
      (if k = pairToRM26 i j then l1 i && l2 j else false) && monoRM26 k y))) =
      (finXor (fun i : Fin 6 => l1 i && y i) && finXor (fun j : Fin 6 => l2 j && y j)) := by
    rw [finXor_comm]
    rw [and_finXor_left]
    apply finXor_congr; intro i
    rw [finXor_comm, and_finXor_right]
    apply finXor_congr; intro j
    have hk2 : (fun k : Fin 22 =>
        (if k = pairToRM26 i j then l1 i && l2 j else false) && monoRM26 k y) =
        (fun k : Fin 22 =>
          if k = pairToRM26 i j then (l1 i && l2 j) && monoRM26 (pairToRM26 i j) y else false) := by
      funext k
      by_cases hk : k = pairToRM26 i j
      · subst hk; simp
      · simp [hk]
    rw [hk2, finXor_single, monoRM26_pairToRM26]
    cases l1 i <;> cases l2 j <;> cases y i <;> cases y j <;> rfl
  rw [ht0, ht1, ht2]
  cases c1 <;> cases c2 <;>
    cases finXor (fun i : Fin 6 => l1 i && y i) <;>
    cases finXor (fun j : Fin 6 => l2 j && y j) <;> rfl

/-- The 22 witness bitstrings in `P_no_affine⁻¹(false)` whose `RM(2, 6)` evaluation matrix has
    full rank 22 over `F_2`. -/
def rm26WitnessIdx (r : Fin 22) : Fin 64 :=
  match r.val with
  | 0 => ⟨0, by decide⟩   | 1 => ⟨4, by decide⟩   | 2 => ⟨8, by decide⟩   | 3 => ⟨12, by decide⟩
  | 4 => ⟨13, by decide⟩  | 5 => ⟨15, by decide⟩  | 6 => ⟨16, by decide⟩  | 7 => ⟨20, by decide⟩
  | 8 => ⟨24, by decide⟩  | 9 => ⟨26, by decide⟩  | 10 => ⟨27, by decide⟩ | 11 => ⟨29, by decide⟩
  | 12 => ⟨30, by decide⟩ | 13 => ⟨32, by decide⟩ | 14 => ⟨36, by decide⟩ | 15 => ⟨40, by decide⟩
  | 16 => ⟨45, by decide⟩ | 17 => ⟨47, by decide⟩ | 18 => ⟨48, by decide⟩ | 19 => ⟨49, by decide⟩
  | 20 => ⟨51, by decide⟩ | _ => ⟨53, by decide⟩

def rm26WitnessPt (r : Fin 22) : Fin 6 → Bool :=
  fun i => (((rm26WitnessIdx r).val >>> i.val) &&& 1) == 1

/-- `22 × 22` Reed–Muller evaluation matrix `E_{r, k} = monoRM26 k (rm26WitnessPt r)`. -/
def rm26EvalMat : Fin 22 → Fin 22 → Bool :=
  fun r k => monoRM26 k (rm26WitnessPt r)

/-- Exact bit-packed rows of the `22 × 22` `F_2` inverse matrix `rm26EvalInv`. -/
def rm26InvRowMask (r : Fin 22) : Nat :=
  match r.val with
  | 0 => 1       | 1 => 911808   | 2 => 1774031  | 3 => 3        | 4 => 5        | 5 => 65
  | 6 => 8193    | 7 => 2649868  | 8 => 2646211  | 9 => 2459931  | 10 => 2519    | 11 => 122903
  | 12 => 4815   | 13 => 3370044 | 14 => 2653939 | 15 => 196656  | 16 => 15      | 17 => 195
  | 18 => 24579  | 19 => 325     | 20 => 40965   | _ => 270401

def rm26EvalInv : Fin 22 → Fin 22 → Bool :=
  fun r c => (((rm26InvRowMask r) >>> c.val) &&& 1) == 1

theorem rm26WitnessPt_in_zero_set : ∀ r : Fin 22, P_no_affine (rm26WitnessPt r) = false := by
  decide

theorem rm26EvalInv_mul_evalMat : matMulF2 rm26EvalInv rm26EvalMat = matIdF2 22 := by
  funext i j; revert i j; decide

/-- **Exact Degree-2 Algebraic Immunity Lower Bound on `!P_no_affine`**:
    every polynomial in `RM(2, 6)` that vanishes wherever `P_no_affine y = false` is identically `0`. -/
theorem rm26_no_annihilator_of_not_P_no_affine (coeffs : Fin 22 → Bool)
    (hann : ∀ y : Fin 6 → Bool, P_no_affine y = false → evalRM26 coeffs y = false) :
    coeffs = vecZero := by
  have heval : matVecF2 rm26EvalMat coeffs = vecZero := by
    funext r
    unfold matVecF2 rm26EvalMat
    have hcomm : (fun k : Fin 22 => monoRM26 k (rm26WitnessPt r) && coeffs k) =
        (fun k : Fin 22 => coeffs k && monoRM26 k (rm26WitnessPt r)) := by
      funext k; exact Bool.and_comm _ _
    rw [hcomm]
    exact hann (rm26WitnessPt r) (rm26WitnessPt_in_zero_set r)
  calc coeffs
      = matVecF2 (matIdF2 22) coeffs := (matVecF2_id coeffs).symm
    _ = matVecF2 (matMulF2 rm26EvalInv rm26EvalMat) coeffs := by rw [rm26EvalInv_mul_evalMat]
    _ = matVecF2 rm26EvalInv (matVecF2 rm26EvalMat coeffs) := (matVecF2_comp _ _ _).symm
    _ = matVecF2 rm26EvalInv vecZero := by rw [heval]
    _ = vecZero := matVecF2_zero rm26EvalInv

/-- **`AGL(6, F_2)` Affine-Bijection Obstruction Theorem**:
    `P_no_affine` is a vanishing cubic phase polynomial (`phaseSum P_no_affine = 0`) for which
    NO invertible `F_2`-affine map `x ↦ A x ⊕ a ∈ AGL(6, F_2)` shifts `P_no_affine` to `!P_no_affine`. -/
theorem no_affine_bijection_flips_P_no_affine
    (A A_inv : Fin 6 → Fin 6 → Bool) (a : Fin 6 → Bool)
    (_hinv : matMulF2 A_inv A = matIdF2 6)
    (hinvR : matMulF2 A A_inv = matIdF2 6) :
    ¬ (∀ x : Fin 6 → Bool, P_no_affine (affineMap A a x) = !(P_no_affine x)) := by
  intro hflip
  -- Inverse affine map `σ(y) = A_inv (y ⊕ a) = A_inv y ⊕ A_inv a`
  let b : Fin 6 → Bool := matVecF2 A_inv a
  let σ : (Fin 6 → Bool) → (Fin 6 → Bool) := affineMap A_inv b
  have hright : ∀ y : Fin 6 → Bool, affineMap A a (σ y) = y := by
    intro y
    unfold σ affineMap
    rw [matVecF2_xor, matVecF2_comp, hinvR, matVecF2_id]
    have hab : matVecF2 A b = a := by
      dsimp [b]; rw [matVecF2_comp, hinvR, matVecF2_id]
    rw [hab, vecXor_cancel_right]
  have hleft0 : σ (affineMap A a vecZero) = vecZero := by
    unfold σ affineMap
    rw [matVecF2_zero A, vecXor_zero_left]
    exact vecXor_self b
  -- Pull back the codim-2 annihilator `(!x_0) && (!x_1)` along `σ`
  let c1 : Bool := !(b 0)
  let l1 : Fin 6 → Bool := fun j => A_inv 0 j
  let c2 : Bool := !(b 1)
  let l2 : Fin 6 → Bool := fun j => A_inv 1 j
  let coeffs : Fin 22 → Bool := mulAff6ToRM26 c1 l1 c2 l2
  have hq : ∀ y : Fin 6 → Bool, evalRM26 coeffs y = ((!(σ y 0)) && (!(σ y 1))) := by
    intro y
    dsimp [coeffs]
    rw [evalRM26_mulAff6]
    have h0 : xor c1 (evalLin l1 y) = !(σ y 0) := by
      dsimp [c1, l1, σ, affineMap, vecXor, matVecF2, evalLin]
      cases finXor (fun j : Fin 6 => A_inv 0 j && y j) <;> cases b 0 <;> rfl
    have h1 : xor c2 (evalLin l2 y) = !(σ y 1) := by
      dsimp [c2, l2, σ, affineMap, vecXor, matVecF2, evalLin]
      cases finXor (fun j : Fin 6 => A_inv 1 j && y j) <;> cases b 1 <;> rfl
    rw [h0, h1]
  have hann : ∀ y : Fin 6 → Bool, P_no_affine y = false → evalRM26 coeffs y = false := by
    intro y hy
    rw [hq y]
    cases hs0 : σ y 0 with
    | true => rfl
    | false =>
        cases hs1 : σ y 1 with
        | true => rfl
        | false =>
            have hp0 : P_no_affine (σ y) = false :=
              P_no_affine_zero_on_codim2_subspace (σ y) hs0 hs1
            have hfy := hflip (σ y)
            rw [hright y, hy, hp0] at hfy
            exact Bool.noConfusion hfy
  have hzero : coeffs = vecZero := rm26_no_annihilator_of_not_P_no_affine coeffs hann
  -- Evaluate `coeffs` at `y_0 = affineMap A a vecZero`, where `σ y_0 = vecZero` forces `true = false`!
  have htrue : evalRM26 coeffs (affineMap A a vecZero) = true := by
    rw [hq, hleft0]
    rfl
  rw [hzero, evalRM26_zero] at htrue
  exact Bool.noConfusion htrue

/-- Corollary: NO affine involution `x ↦ A x ⊕ a` (`A^2 = I`, `A a = a`) flips `P_no_affine`. -/
theorem no_affine_involution_flips_P_no_affine
    (A : Fin 6 → Fin 6 → Bool) (a : Fin 6 → Bool)
    (hA : matMulF2 A A = matIdF2 6) :
    ¬ (∀ x : Fin 6 → Bool, P_no_affine (affineMap A a x) = !(P_no_affine x)) :=
  no_affine_bijection_flips_P_no_affine A A a hA hA

/-! ### Section 6: 1-Sandwich & 2-Sandwich `{H, D}` Path-Sum Identities & Gold Cubic Bent Witness -/

/-- `F_2` standard dot product `x · y = ⨁_{i : Fin n} x_i y_i`. -/
def bitVecDot {n : Nat} (x y : Fin n → Bool) : Bool :=
  finXor (fun i => x i && y i)

theorem bitVecDot_comm {n : Nat} (x y : Fin n → Bool) : bitVecDot x y = bitVecDot y x := by
  unfold bitVecDot
  apply finXor_congr; intro i
  exact Bool.and_comm _ _

theorem bitVecDot_zero_left {n : Nat} (y : Fin n → Bool) : bitVecDot vecZero y = false := by
  unfold bitVecDot vecZero
  simp only [Bool.false_and, finXor_const_false]

theorem bitVecDot_zero_right {n : Nat} (x : Fin n → Bool) : bitVecDot x vecZero = false := by
  rw [bitVecDot_comm, bitVecDot_zero_left]

/-- Ring-valued `±1` phase `(-1)^b` in any `CommRingOps R`. -/
def phaseR {R : Type} [CommRingOps R] (b : Bool) : R :=
  if b then -1 else 1

theorem phaseR_false {R : Type} [CommRingOps R] : (phaseR false : R) = 1 := rfl
theorem phaseR_true {R : Type} [CommRingOps R] : (phaseR true : R) = -1 := rfl

theorem phaseR_xor {R : Type} [CommRingOps R] (a b : Bool) :
    (phaseR (xor a b) : R) = phaseR a * phaseR b := by
  cases a <;> cases b <;> dsimp [phaseR]
  · exact (one_mul (1 : R)).symm
  · exact (one_mul (-1 : R)).symm
  · exact (mul_one (-1 : R)).symm
  · exact (one_mul (1 : R)).symm.trans (neg_mul_neg (1 : R) (1 : R)).symm

theorem phaseR_eq_intCast {R : Type} [CommRingOps R] (b : Bool) :
    (phaseR b : R) = CommRingOps.intCast (bsign b) := by
  cases b
  · exact intCast_one.symm
  · show (-1 : R) = -(natCast 1 : R)
    rw [natCast_one]

theorem cubeSum_intCast {R : Type} [CommRingOps R] :
    {v : Nat} → (f : (Fin v → Bool) → Int) →
    cubeSum (fun x => (CommRingOps.intCast (f x) : R)) = CommRingOps.intCast (cubeSum f)
  | 0, _ => rfl
  | _ + 1, f => by
      simp only [cubeSum]
      rw [cubeSum_intCast (fun x => f (bsnoc x false)),
          cubeSum_intCast (fun x => f (bsnoc x true)), intCast_add]

theorem cubeSum_phaseR_eq_intCast {R : Type} [CommRingOps R] {v : Nat}
    (P : (Fin v → Bool) → Bool) :
    cubeSum (fun x => (phaseR (P x) : R)) = CommRingOps.intCast (phaseSum P) := by
  have hc : (fun x => (phaseR (P x) : R)) = (fun x => CommRingOps.intCast (bsign (P x))) :=
    funext (fun x => phaseR_eq_intCast (P x))
  rw [hc, cubeSum_intCast]
  rfl

/-- Unnormalized `2^n × 2^n` Walsh–Hadamard matrix `(W_n)_{i, j} = (-1)^{x_i · x_j}` over `R`. -/
def walshMat (n : Nat) {R : Type} [CommRingOps R] : Mat (2 ^ n) (2 ^ n) R :=
  fun i j => phaseR (bitVecDot (decodeBits i) (decodeBits j))

/-- Diagonal `2^n × 2^n` `±1` phase oracle `(D_f)_{i, j} = δ_{i, j} (-1)^{f(x_i)}` over `R`. -/
def diagPhaseMat {n : Nat} {R : Type} [CommRingOps R] (f : (Fin n → Bool) → Bool) :
    Mat (2 ^ n) (2 ^ n) R :=
  fun i j => if i = j then phaseR (f (decodeBits i)) else 0

theorem walshMat_zero_left {R : Type} [CommRingOps R] (n : Nat) (j : Fin (2 ^ n)) :
    (walshMat n (zeroIdx n) j : R) = 1 := by
  unfold walshMat
  rw [decodeBits_zeroIdx, bitVecDot_zero_left, phaseR_false]

theorem walshMat_zero_right {R : Type} [CommRingOps R] (n : Nat) (i : Fin (2 ^ n)) :
    (walshMat n i (zeroIdx n) : R) = 1 := by
  unfold walshMat
  rw [decodeBits_zeroIdx, bitVecDot_zero_right, phaseR_false]

theorem matMul_diagPhaseMat_left {R : Type} [CommRingOps R] {n : Nat}
    (f : (Fin n → Bool) → Bool) (M : Mat (2 ^ n) (2 ^ n) R) (i j : Fin (2 ^ n)) :
    matMul (diagPhaseMat f) M i j = phaseR (f (decodeBits i)) * M i j := by
  unfold matMul diagPhaseMat
  rw [finSum_eq_single i (fun l hl => by
    have hil : i ≠ l := fun e => hl e.symm
    simp [hil, zero_mul])]
  simp

theorem matMul_diagPhaseMat_right {R : Type} [CommRingOps R] {n : Nat}
    (M : Mat (2 ^ n) (2 ^ n) R) (f : (Fin n → Bool) → Bool) (i j : Fin (2 ^ n)) :
    matMul M (diagPhaseMat f) i j = M i j * phaseR (f (decodeBits j)) := by
  unfold matMul diagPhaseMat
  rw [finSum_eq_single j (fun l hl => by simp [hl, mul_zero])]
  simp

/-- Concatenate `x, y ∈ F_2^n` into `(x, y) ∈ F_2^{n + n}` and split back. -/
def appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) : Fin (m + n) → Bool :=
  fun k => if h : k.val < m then x ⟨k.val, h⟩ else y ⟨k.val - m, by omega⟩

def splitLeft {m n : Nat} (z : Fin (m + n) → Bool) : Fin m → Bool :=
  fun i => z (Fin.castAdd n i)

def splitRight {m n : Nat} (z : Fin (m + n) → Bool) : Fin n → Bool :=
  fun j => z (Fin.natAdd m j)

theorem splitLeft_appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitLeft (appendVec x y) = x := by
  funext i
  unfold splitLeft appendVec Fin.castAdd
  simp [i.isLt]

theorem splitRight_appendVec {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitRight (appendVec x y) = y := by
  funext j
  unfold splitRight appendVec Fin.natAdd
  dsimp only
  split
  · rename_i hlt; omega
  · congr 1; ext; dsimp only; omega

theorem appendVec_bsnoc {m n : Nat} (x : Fin m → Bool) (y : Fin n → Bool) (b : Bool) :
    bsnoc (appendVec x y) b =
      fun k : Fin (m + (n + 1)) =>
        appendVec x (bsnoc y b) ⟨k.val, by omega⟩ := by
  funext k
  unfold bsnoc appendVec
  by_cases hk1 : k.val < m + n
  · by_cases hkm : k.val < m
    · simp [hk1, hkm]
    · have hk2 : k.val - m < n := by omega
      simp [hk1, hkm, hk2]
  · have hnkm : ¬ (k.val < m) := by omega
    have hnk2 : ¬ (k.val - m < n) := by omega
    simp [hk1, hnkm, hnk2]

/-- Product-cube Fubini identity: summing over `Fin (m + n) → Bool` splits into nested `cubeSum`s
    over `x : Fin m → Bool` and `y : Fin n → Bool`. -/
theorem cubeSum_appendVec {R : Type} [CommRingOps R] {m : Nat} :
    {n : Nat} → (F : (Fin m → Bool) → (Fin n → Bool) → R) →
    cubeSum (fun z : Fin (m + n) → Bool => F (splitLeft z) (splitRight z)) =
      cubeSum (fun x : Fin m → Bool => cubeSum (fun y : Fin n → Bool => F x y))
  | 0, F => by
      have hl : ∀ z : Fin (m + 0) → Bool,
          F (splitLeft z) (splitRight z) =
            F (fun i : Fin m => z (Fin.castAdd 0 i)) (fun j : Fin 0 => j.elim0) := by
        intro z
        congr 1
        funext j; exact j.elim0
      simp only [cubeSum, hl]
      rfl
  | n + 1, F => by
      have hstep : cubeSum (fun z : Fin (m + (n + 1)) → Bool =>
            F (splitLeft (m := m) (n := n + 1) z) (splitRight (m := m) (n := n + 1) z)) =
          cubeSum (fun w : Fin (m + n) → Bool =>
            F (splitLeft (m := m) (n := n + 1) (bsnoc w false))
              (splitRight (m := m) (n := n + 1) (bsnoc w false))) +
          cubeSum (fun w : Fin (m + n) → Bool =>
            F (splitLeft (m := m) (n := n + 1) (bsnoc w true))
              (splitRight (m := m) (n := n + 1) (bsnoc w true))) := rfl
      have hsl : ∀ (w : Fin (m + n) → Bool) (b : Bool),
          splitLeft (m := m) (n := n + 1) (bsnoc w b) = splitLeft (m := m) (n := n) w := by
        intro w b; funext i
        unfold splitLeft bsnoc Fin.castAdd
        have hi : i.val < m + n := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)
        simp [hi]; rfl
      have hsr : ∀ (w : Fin (m + n) → Bool) (b : Bool),
          splitRight (m := m) (n := n + 1) (bsnoc w b) =
            bsnoc (splitRight (m := m) (n := n) w) b := by
        intro w b; funext j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · rw [bsnoc_last]
          unfold splitRight bsnoc Fin.natAdd Fin.last
          have hn : ¬ (m + n < m + n) := Nat.lt_irrefl _
          simp [hn]
        · rw [bsnoc_castSucc]
          unfold splitRight bsnoc Fin.natAdd Fin.castSucc
          have hl : m + l.val < m + n := Nat.add_lt_add_left l.isLt m
          simp [hl]
      rw [hstep]
      simp only [hsl, hsr]
      rw [cubeSum_appendVec (fun x y => F x (bsnoc y false)),
          cubeSum_appendVec (fun x y => F x (bsnoc y true)),
          ← cubeSum_add]
      rfl

/-- 2-Sandwich **Cubic Forrelation Phase Polynomial** `P(x, y) = f(x) ⊕ x · y ⊕ g(y)` on `2n`
    binary path variables `Fin (n + n) → Bool`. -/
def forrelationPhase {n : Nat} (f g : (Fin n → Bool) → Bool) (z : Fin (n + n) → Bool) : Bool :=
  xor (xor (f (splitLeft z)) (bitVecDot (splitLeft z) (splitRight z))) (g (splitRight z))

/-- **Unnormalized 1-Sandwich `{W_n, D_f}` Path-Sum Identity** over any `CommRingOps R`:
    `(W_n · D_f · W_n)_{0, 0} = ∑_{x ∈ F_2^n} (-1)^{f(x)}`. -/
theorem one_sandwich_walsh_path_sum {R : Type} [CommRingOps R] {n : Nat}
    (f : (Fin n → Bool) → Bool) :
    matMul (matMul (walshMat n (R := R)) (diagPhaseMat (R := R) f)) (walshMat n (R := R))
        (zeroIdx n) (zeroIdx n) =
      CommRingOps.intCast (phaseSum f) := by
  change finSum (fun k : Fin (2 ^ n) =>
      matMul (walshMat n (R := R)) (diagPhaseMat (R := R) f) (zeroIdx n) k *
        walshMat n (R := R) k (zeroIdx n)) = _
  have h1 : (fun k : Fin (2 ^ n) =>
      matMul (walshMat n (R := R)) (diagPhaseMat (R := R) f) (zeroIdx n) k *
        walshMat n (R := R) k (zeroIdx n)) =
      (fun k : Fin (2 ^ n) => (phaseR (f (decodeBits k)) : R)) := by
    funext k
    rw [matMul_diagPhaseMat_right, walshMat_zero_left, walshMat_zero_right, one_mul, mul_one]
  rw [h1, ← cubeSum_eq_finSum (fun x => (phaseR (f x) : R)), cubeSum_phaseR_eq_intCast]

/-- **Unnormalized 2-Sandwich `{W_n, D_g, W_n, D_f, W_n}` Cubic Forrelation Identity** over any
    `CommRingOps R`:
    `(W_n · D_g · W_n · D_f · W_n)_{0, 0} = ∑_{x, y ∈ F_2^n} (-1)^{f(x) ⊕ x·y ⊕ g(y)}`. -/
theorem two_sandwich_walsh_cubic_forrelation {R : Type} [CommRingOps R] {n : Nat}
    (f g : (Fin n → Bool) → Bool) :
    matMul (matMul (matMul (matMul (walshMat n (R := R)) (diagPhaseMat (R := R) g))
        (walshMat n (R := R))) (diagPhaseMat (R := R) f))
        (walshMat n (R := R)) (zeroIdx n) (zeroIdx n) =
      CommRingOps.intCast (phaseSum (forrelationPhase f g)) := by
  rw [matMul_assoc
        (matMul (matMul (walshMat n (R := R)) (diagPhaseMat (R := R) g)) (walshMat n (R := R)))
        (diagPhaseMat (R := R) f) (walshMat n (R := R)),
      matMul_assoc (matMul (walshMat n (R := R)) (diagPhaseMat (R := R) g))
        (walshMat n (R := R)) (matMul (diagPhaseMat (R := R) f) (walshMat n (R := R)))]
  change finSum (fun j : Fin (2 ^ n) =>
      matMul (walshMat n (R := R)) (diagPhaseMat (R := R) g) (zeroIdx n) j *
        matMul (walshMat n (R := R)) (matMul (diagPhaseMat (R := R) f) (walshMat n (R := R)))
          j (zeroIdx n)) = _
  have houter : (fun j : Fin (2 ^ n) =>
      matMul (walshMat n (R := R)) (diagPhaseMat (R := R) g) (zeroIdx n) j *
        matMul (walshMat n (R := R)) (matMul (diagPhaseMat (R := R) f) (walshMat n (R := R)))
          j (zeroIdx n)) =
      (fun j : Fin (2 ^ n) => finSum (fun i : Fin (2 ^ n) =>
        (phaseR (xor (xor (f (decodeBits i)) (bitVecDot (decodeBits i) (decodeBits j)))
                     (g (decodeBits j))) : R))) := by
    funext j
    rw [matMul_diagPhaseMat_right, walshMat_zero_left, one_mul]
    change phaseR (g (decodeBits j)) *
        finSum (fun i : Fin (2 ^ n) =>
          walshMat n (R := R) j i *
            matMul (diagPhaseMat (R := R) f) (walshMat n (R := R)) i (zeroIdx n)) = _
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rw [matMul_diagPhaseMat_left, walshMat_zero_right, mul_one]
    unfold walshMat
    rw [bitVecDot_comm (decodeBits j) (decodeBits i), phaseR_xor, phaseR_xor]
    poly_ring_r
  rw [houter, finSum_comm]
  have hcube1 : finSum (fun i : Fin (2 ^ n) => finSum (fun j : Fin (2 ^ n) =>
      (phaseR (xor (xor (f (decodeBits i)) (bitVecDot (decodeBits i) (decodeBits j)))
                   (g (decodeBits j))) : R))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        (phaseR (xor (xor (f x) (bitVecDot x y)) (g y)) : R))) := by
    rw [cubeSum_eq_finSum (R := R) (fun x => cubeSum (fun y =>
      (phaseR (xor (xor (f x) (bitVecDot x y)) (g y)) : R)))]
    apply finSum_congr; intro i
    exact (cubeSum_eq_finSum (R := R) (fun y =>
      (phaseR (xor (xor (f (decodeBits i)) (bitVecDot (decodeBits i) y)) (g y)) : R))).symm
  rw [hcube1, ← cubeSum_appendVec (fun x y => (phaseR (xor (xor (f x) (bitVecDot x y)) (g y)) : R))]
  exact cubeSum_phaseR_eq_intCast (forrelationPhase f g)

/-! #### Exact Normalized `{H, D}` Sandwich Identities in `DyadicQ = Z[1/√2]` -/

/-- `1/√2` and `1/2` in the exact Giles–Selinger quotient ring `DyadicQ`. -/
def invSqrt2Q : DyadicQ := DyadicQ.mk Dyadic.invSqrt2
def halfQ : DyadicQ := DyadicQ.mk Dyadic.half
/-- `1/(2√2) = (1/√2)^3` in `DyadicQ`. -/
def invTwoSqrt2Q : DyadicQ := npow invSqrt2Q 3

theorem invSqrt2Q_sq : invSqrt2Q * invSqrt2Q = halfQ :=
  Quotient.sound Dyadic.invSqrt2_sq

theorem npow_mul_distrib {R : Type} [CommRingOps R] (a b : R) :
    (n : Nat) → npow (a * b) n = npow a n * npow b n
  | 0 => (one_mul 1).symm
  | n + 1 => by
      simp only [npow]
      rw [npow_mul_distrib a b n]
      poly_ring_r

theorem invSqrt2Q_npow_sq (n : Nat) : npow invSqrt2Q n * npow invSqrt2Q n = npow halfQ n := by
  rw [← npow_mul_distrib, invSqrt2Q_sq]

/-- Normalized `n`-qubit Hadamard matrix `H^{⊗n} = (1/√2)^n W_n` in `DyadicQ`. -/
def hadamardCubeQ (n : Nat) : Mat (2 ^ n) (2 ^ n) DyadicQ :=
  matScale (npow invSqrt2Q n) (walshMat n)

/-- Normalized `n`-qubit diagonal `±1` phase gate `D_f` in `DyadicQ`. -/
def diagPhaseQ {n : Nat} (f : (Fin n → Bool) → Bool) : Mat (2 ^ n) (2 ^ n) DyadicQ :=
  diagPhaseMat f

/-- Sanity bridge: on `n = 1` qubit, `hadamardCubeQ 1` coincides entrywise with `hadamard2`
    from `PvPCore/Dyadic.lean`. -/
theorem hadamardCubeQ_one_eq_hadamard2 : hadamardCubeQ 1 = DyadicQ.matMk hadamard2 := by
  funext i j
  revert i j; decide

/-- **Normalized 1-Sandwich `{H, D}` Path-Sum Theorem in `DyadicQ`**:
    `(H^{⊗n} · D_f · H^{⊗n})_{0, 0} = (1/2)^n · ∑_{x ∈ F_2^n} (-1)^{f(x)}`. -/
theorem one_sandwich_path_sum {n : Nat} (f : (Fin n → Bool) → Bool) :
    matMul (matMul (hadamardCubeQ n) (diagPhaseQ f)) (hadamardCubeQ n) (zeroIdx n) (zeroIdx n) =
      npow halfQ n * CommRingOps.intCast (phaseSum f) := by
  unfold hadamardCubeQ diagPhaseQ
  rw [matMul_scale_left, matMul_scale_left, matMul_scale_right]
  dsimp [matScale]
  rw [one_sandwich_walsh_path_sum, ← mul_assoc, invSqrt2Q_npow_sq]

/-- Explicit 1-qubit (`n = 1`) specialization using `hadamard2`:
    `(H · D_f · H)_{0, 0} = (1/2) ∑_{x ∈ F_2^1} (-1)^{f(x)}`. -/
theorem one_sandwich_path_sum_1q (f : (Fin 1 → Bool) → Bool) :
    matMul (matMul (DyadicQ.matMk hadamard2) (diagPhaseQ f)) (DyadicQ.matMk hadamard2)
        (zeroIdx 1) (zeroIdx 1) =
      halfQ * CommRingOps.intCast (phaseSum f) := by
  rw [← hadamardCubeQ_one_eq_hadamard2, one_sandwich_path_sum]
  simp only [npow, one_mul]

/-- **Normalized 2-Sandwich `{H, D_g, H, D_f, H}` Cubic Forrelation Theorem in `DyadicQ`**:
    `(H^{⊗n} · D_g · H^{⊗n} · D_f · H^{⊗n})_{0, 0} = (1/√2)^{3n} · ∑_{x, y ∈ F_2^n} (-1)^{f(x) ⊕ x·y ⊕ g(y)}`. -/
theorem two_sandwich_cubic_forrelation {n : Nat} (f g : (Fin n → Bool) → Bool) :
    matMul (matMul (matMul (matMul (hadamardCubeQ n) (diagPhaseQ g)) (hadamardCubeQ n))
        (diagPhaseQ f)) (hadamardCubeQ n) (zeroIdx n) (zeroIdx n) =
      npow invSqrt2Q (3 * n) * CommRingOps.intCast (phaseSum (forrelationPhase f g)) := by
  unfold hadamardCubeQ diagPhaseQ
  simp only [matMul_scale_left, matMul_scale_right]
  dsimp [matScale]
  rw [two_sandwich_walsh_cubic_forrelation]
  have h3 : 3 * n = n + n + n := by omega
  rw [h3, npow_add, npow_add]
  poly_ring_r

/-- Explicit 1-qubit (`n = 1`) specialization using `hadamard2`:
    `(H · D_g · H · D_f · H)_{0, 0} = (1 / 2√2) ∑_{x, y ∈ F_2^1} (-1)^{f(x) ⊕ x·y ⊕ g(y)}`. -/
theorem two_sandwich_cubic_forrelation_1q (f g : (Fin 1 → Bool) → Bool) :
    matMul (matMul (matMul (matMul (DyadicQ.matMk hadamard2) (diagPhaseQ g))
        (DyadicQ.matMk hadamard2)) (diagPhaseQ f)) (DyadicQ.matMk hadamard2)
        (zeroIdx 1) (zeroIdx 1) =
      invTwoSqrt2Q * CommRingOps.intCast (phaseSum (forrelationPhase f g)) := by
  rw [← hadamardCubeQ_one_eq_hadamard2, two_sandwich_cubic_forrelation]
  rfl

theorem natCast_dyadicQ (k : Nat) :
    (CommRingOps.natCast k : DyadicQ) = DyadicQ.mk (Dyadic.ofNat k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [natCast_succ, ih, ← DyadicQ.mk_one, ← DyadicQ.mk_add, ← Dyadic.ofNat_one,
          Dyadic.ofNat_add]

theorem intCast_dyadicQ (z : Int) :
    (CommRingOps.intCast z : DyadicQ) = DyadicQ.mk (Dyadic.ofInt z) := by
  cases z with
  | ofNat k => exact natCast_dyadicQ k
  | negSucc k =>
      show -(CommRingOps.natCast (k + 1) : DyadicQ) = _
      rw [natCast_dyadicQ, ← DyadicQ.mk_neg]
      rfl

/-! #### Gold Cubic Bent Witness (`n = 6`, `h = 18`, `v = 12`): Unitarity Beats Generic Ax–Katz -/

/-- Gold's cubic bent function `f_Gold(x_1, x_2) = Tr_{F_8/F_2}(x_1 x_2^3)` on `n = 6` bits
    in the self-dual normal basis `{β, β^2, β^4}` of `F_8 = F_2[x]/(x^3 + x + 1)` (pure degree 3). -/
def goldBent6 : (Fin 6 → Bool) → Bool := fun x =>
  xor (xor (xor ((x 0 ^^ x 2) && x 3) ((x 0 ^^ x 1) && x 4)) ((x 1 ^^ x 2) && x 5))
      (xor (xor (x 1 && x 3 && x 4) (x 0 && x 3 && x 5)) (x 2 && x 4 && x 5))

/-- Exact cubic dual `g_Gold(y_1, y_2) = Tr_{F_8/F_2}(y_2 y_1^5)` of `goldBent6` (also pure degree 3,
    since `3⁻¹ mod 7 = 5 = 2^0 + 2^2` has binary weight 2). -/
def goldDual6 : (Fin 6 → Bool) → Bool := fun y =>
  xor (xor (xor ((y 1 ^^ y 2) && y 3) ((y 0 ^^ y 2) && y 4)) ((y 0 ^^ y 1) && y 5))
      (xor (xor (y 0 && y 1 && y 3) (y 1 && y 2 && y 4)) (y 0 && y 2 && y 5))

/-- **Exact Bentness of Gold's Cubic Function**: EVERY nonzero shift `a ≠ 0` in `F_2^6` has
    identically balanced directional derivative `phaseSum (deriv1 goldBent6 a) = 0`. -/
theorem goldBent6_all_nonzero_shifts_balanced :
    ∀ a : Fin 6 → Bool, a ≠ vecZero → phaseSum (deriv1 goldBent6 a) = 0 := by
  decide

/-- **Exact Unitarity Saturation on `v = 12` Cubic Forrelation**:
    `phaseSum (forrelationPhase goldBent6 goldDual6) = 512 = 2^9 = 2^{3n/2}`
    (2-adic valuation `9`, strictly exceeding the generic Ax–Katz floor `⌈12/3⌉ = 4`). -/
theorem goldBent6_cubic_forrelation_sum :
    phaseSum (forrelationPhase goldBent6 goldDual6) = 512 := by
  decide

/-- **6-Qubit Gold Cubic Forrelation Unit Amplitude Theorem**:
    without multiplying `64 × 64` matrices, `two_sandwich_cubic_forrelation` compiles
    `(H^{⊗6} · D_{g_Gold} · H^{⊗6} · D_{f_Gold} · H^{⊗6})_{0, 0}` directly to `1 : DyadicQ`. -/
theorem gold_cubic_forrelation_unit_amplitude :
    matMul (matMul (matMul (matMul (hadamardCubeQ 6) (diagPhaseQ goldDual6)) (hadamardCubeQ 6))
        (diagPhaseQ goldBent6)) (hadamardCubeQ 6) (zeroIdx 6) (zeroIdx 6) = 1 := by
  rw [two_sandwich_cubic_forrelation, goldBent6_cubic_forrelation_sum, intCast_dyadicQ]
  have h18 : npow invSqrt2Q 18 = DyadicQ.mk ⟨1, 0, 9⟩ := by
    show npow (DyadicQ.mk Dyadic.invSqrt2) 18 = DyadicQ.mk ⟨1, 0, 9⟩
    simp only [npow, ← DyadicQ.mk_one, ← DyadicQ.mk_mul]
    exact Quotient.sound (by decide)
  rw [h18, ← DyadicQ.mk_mul, ← DyadicQ.mk_one]
  exact Quotient.sound (by decide)

/-! ### Section 7: Squared-Amplitude `U^3` Slice Identity, Symbolic Gold `n = 10` Bentness & Gate Compiler -/

theorem cubeSum_mul_right {R : Type} [CommRingOps R] :
    {v : Nat} → (f : (Fin v → Bool) → R) → (c : R) →
    cubeSum (fun x => f x * c) = cubeSum f * c
  | 0, _, _ => rfl
  | _ + 1, f, c => by
      simp only [cubeSum]
      rw [cubeSum_mul_right (fun x => f (bsnoc x false)) c,
          cubeSum_mul_right (fun x => f (bsnoc x true)) c, right_distrib]

theorem cubeSum_zero_const {R : Type} [CommRingOps R] :
    {v : Nat} → cubeSum (fun _ : Fin v → Bool => (0 : R)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [cubeSum]; rw [cubeSum_zero_const, add_zero]

theorem cubeSum_comm {R : Type} [CommRingOps R] :
    {m n : Nat} → (F : (Fin m → Bool) → (Fin n → Bool) → R) →
    cubeSum (fun x => cubeSum (fun y => F x y)) =
      cubeSum (fun y => cubeSum (fun x => F x y))
  | 0, _, _ => rfl
  | _ + 1, _, F => by
      simp only [cubeSum]
      rw [cubeSum_comm (fun x y => F (bsnoc x false) y),
          cubeSum_comm (fun x y => F (bsnoc x true) y), ← cubeSum_add]

theorem bsign_xor (a b : Bool) : bsign (xor a b) = bsign a * bsign b := by
  cases a <;> cases b <;> rfl

/-- **Exact Squared-Amplitude Directional Decomposition**:
    `(∑_x (-1)^{P(x)})^2 = ∑_a ∑_x (-1)^{Δ_a P(x)}`. For cubic `P`, `cubic_deriv1_is_quadratic`
    guarantees every `a`-slice on the RHS is a degree-`≤ 2` quadratic exponential sum. -/
theorem phaseSum_sq_eq_cubeSum_deriv1 {v : Nat} (P : (Fin v → Bool) → Bool) :
    phaseSum P * phaseSum P = cubeSum (fun a => phaseSum (deriv1 P a)) := by
  unfold phaseSum
  rw [← cubeSum_mul_left]
  have hshift : ∀ x : Fin v → Bool,
      bsign (P x) * cubeSum (fun y => bsign (P y)) =
        cubeSum (fun a => bsign (deriv1 P a x)) := by
    intro x
    rw [← cubeSum_mul_left,
        ← cubeSum_involution (fun a => vecXor x a) (vecXor_cancel_left x)
            (fun y => bsign (P x) * bsign (P y))]
    congr 1; funext a
    unfold deriv1
    rw [bsign_xor, Int.mul_comm]
  have hcongr : (fun y : Fin v → Bool => cubeSum (fun x => bsign (P x)) * bsign (P y)) =
      (fun y => cubeSum (fun a => bsign (deriv1 P a y))) := by
    funext y; rw [Int.mul_comm, hshift y]
  rw [hcongr]
  exact cubeSum_comm _

theorem phaseSum_const_false : (v : Nat) → phaseSum (fun _ : Fin v → Bool => false) = (2 ^ v : Int)
  | 0 => rfl
  | v + 1 => by
      unfold phaseSum; simp only [cubeSum]
      change phaseSum (fun _ : Fin v → Bool => false) +
          phaseSum (fun _ : Fin v → Bool => false) = _
      rw [phaseSum_const_false v, Int.pow_succ]
      omega

theorem bitVecDot_xor_left {n : Nat} (x y z : Fin n → Bool) :
    bitVecDot (vecXor x y) z = xor (bitVecDot x z) (bitVecDot y z) := by
  unfold bitVecDot vecXor
  rw [← finXor_xor]
  apply finXor_congr; intro i
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem bitVecDot_xor_right {n : Nat} (x y z : Fin n → Bool) :
    bitVecDot x (vecXor y z) = xor (bitVecDot x y) (bitVecDot x z) := by
  rw [bitVecDot_comm, bitVecDot_xor_left, bitVecDot_comm y x, bitVecDot_comm z x]

theorem bitVecDot_singleMask_left {n : Nat} (i : Fin n) (w : Fin n → Bool) :
    bitVecDot (singleMask i) w = w i := by
  unfold bitVecDot singleMask
  have hc : (fun k : Fin n => decide (k = i) && w k) =
      (fun k : Fin n => if k = i then w i else false) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  rw [hc, finXor_single]

/-- Constructive search for a set coordinate `w i = true` when `w ≠ vecZero`. -/
def findSetBit : {n : Nat} → (w : Fin n → Bool) → (w ≠ vecZero) → { i : Fin n // w i = true }
  | 0, _, hw => absurd (funext fun i => i.elim0) hw
  | n + 1, w, hw =>
      if hl : w (Fin.last n) = true then
        ⟨Fin.last n, hl⟩
      else
        have h0 : w (Fin.last n) = false := by
          cases hx : w (Fin.last n)
          · rfl
          · exact absurd hx hl
        have hsub : (fun j : Fin n => w j.castSucc) ≠ vecZero := fun heq => hw (by
          rw [← bsnoc_eta w, heq, h0, bsnoc_zero])
        let ⟨j, hj⟩ := findSetBit (fun j : Fin n => w j.castSucc) hsub
        ⟨j.castSucc, hj⟩

/-- **Character Orthogonality on `F_2^n`**: `∑_{x ∈ F_2^n} (-1)^{x · w} = 2^n · δ_{w, 0}`. -/
theorem phaseSum_bitVecDot {n : Nat} (w : Fin n → Bool) :
    phaseSum (fun x => bitVecDot x w) = if w = vecZero then (2 ^ n : Int) else 0 := by
  by_cases hw : w = vecZero
  · subst hw
    simp only [↓reduceIte, bitVecDot_zero_right]
    exact phaseSum_const_false n
  · simp only [hw, ↓reduceIte]
    let ⟨i, hi⟩ := findSetBit w hw
    apply phaseSum_eq_zero_of_shift_flip (singleMask i)
    intro x
    rw [bitVecDot_xor_left, bitVecDot_singleMask_left, hi]
    cases bitVecDot x w <;> rfl

/-- **Wiener–Khinchin / Exact Gauss-Sum Floor Theorem**:
    if every nonzero directional derivative `deriv1 f a` (`a ≠ 0`) has vanishing phase sum, then
    every Walsh coefficient `∑_x (-1)^{f(x) ⊕ x·y}` has squared magnitude `2^n` (`|f̂(y)| = 1`). -/
theorem bent_walsh_sq_eq_pow2 {n : Nat} (f : (Fin n → Bool) → Bool)
    (hbent : ∀ a : Fin n → Bool, a ≠ vecZero → phaseSum (deriv1 f a) = 0)
    (y : Fin n → Bool) :
    phaseSum (fun x => xor (f x) (bitVecDot x y)) *
      phaseSum (fun x => xor (f x) (bitVecDot x y)) = (2 ^ n : Int) := by
  let fy : (Fin n → Bool) → Bool := fun x => xor (f x) (bitVecDot x y)
  change phaseSum fy * phaseSum fy = _
  rw [phaseSum_sq_eq_cubeSum_deriv1 fy, cubeSum_eq_finSum (R := Int)]
  rw [finSum_eq_single (zeroIdx n)]
  · rw [decodeBits_zeroIdx]
    have hd0 : deriv1 fy vecZero = fun _ => false := funext (deriv1_zero_dir fy)
    rw [hd0]
    exact phaseSum_const_false n
  · intro idx hidx
    have hnz : decodeBits idx ≠ vecZero := fun heq => hidx (by
      rw [← encodeBits_decodeBits idx, heq, ← decodeBits_zeroIdx n, encodeBits_decodeBits])
    have hdfy : deriv1 fy (decodeBits idx) =
        fun x => xor (bitVecDot (decodeBits idx) y) (deriv1 f (decodeBits idx) x) := by
      funext x
      dsimp [fy]
      rw [deriv1_xor_fn]
      have hlin : deriv1 (fun z => bitVecDot z y) (decodeBits idx) x = bitVecDot (decodeBits idx) y := by
        unfold deriv1; dsimp only
        rw [bitVecDot_xor_left]
        cases bitVecDot x y <;> cases bitVecDot (decodeBits idx) y <;> rfl
      rw [hlin, xor_comm_b]
    have hp : phaseSum (deriv1 fy (decodeBits idx)) =
        bsign (bitVecDot (decodeBits idx) y) * phaseSum (deriv1 f (decodeBits idx)) := by
      unfold phaseSum
      rw [hdfy, ← cubeSum_mul_left]
      congr 1; funext x; exact bsign_xor _ _
    rw [hp, hbent (decodeBits idx) hnz, Int.mul_zero]

theorem goldBent6_walsh_sq_eq_64 (y : Fin 6 → Bool) :
    phaseSum (fun x => xor (goldBent6 x) (bitVecDot x y)) *
      phaseSum (fun x => xor (goldBent6 x) (bitVecDot x y)) = 64 :=
  bent_walsh_sq_eq_pow2 goldBent6 goldBent6_all_nonzero_shifts_balanced y

/-! #### Symbolic Maiorana–McFarland / Gold APN Cubic Bent Family (`k = 5`, `n = 10` over `F_32`) -/

/-- Bipartite Maiorana–McFarland phase `f_π(x_1, x_2) = x_1 · π(x_2)` on `Fin (k + k) → Bool`. -/
def mmPhase {k : Nat} (π : (Fin k → Bool) → (Fin k → Bool)) (z : Fin (k + k) → Bool) : Bool :=
  bitVecDot (splitLeft z) (π (splitRight z))

/-- **Symbolic Maiorana–McFarland Bentness Theorem**: for ANY bijection `π` on `F_2^k` (with
    two-sided inverse `π_inv`), EVERY nonzero shift `a ≠ 0` in `F_2^{2k}` has `phaseSum (deriv1 (mmPhase π) a) = 0`. -/
theorem mmPhase_all_nonzero_shifts_balanced {k : Nat}
    (π π_inv : (Fin k → Bool) → (Fin k → Bool))
    (hleft : ∀ x, π_inv (π x) = x) (hright : ∀ y, π (π_inv y) = y)
    (a : Fin (k + k) → Bool) (ha : a ≠ vecZero) :
    phaseSum (deriv1 (mmPhase π) a) = 0 := by
  let a1 : Fin k → Bool := splitLeft a
  let a2 : Fin k → Bool := splitRight a
  have hsplit_xor : ∀ x1 x2 : Fin k → Bool,
      deriv1 (mmPhase π) a (appendVec x1 x2) =
        xor (bitVecDot a1 (π (vecXor x2 a2)))
            (bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2))) := by
    intro x1 x2
    unfold deriv1 mmPhase
    have hsl : splitLeft (vecXor (appendVec x1 x2) a) = vecXor x1 a1 := by
      funext i; unfold splitLeft vecXor; rw [← funext_iff.mp (splitLeft_appendVec x1 x2) i]; rfl
    have hsr : splitRight (vecXor (appendVec x1 x2) a) = vecXor x2 a2 := by
      funext j; unfold splitRight vecXor; rw [← funext_iff.mp (splitRight_appendVec x1 x2) j]; rfl
    rw [hsl, hsr, splitLeft_appendVec, splitRight_appendVec, bitVecDot_xor_left]
    have hdx : xor (bitVecDot x1 (π (vecXor x2 a2))) (bitVecDot x1 (π x2)) =
        bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2)) := (bitVecDot_xor_right _ _ _).symm
    rw [← hdx]
    cases bitVecDot x1 (π (vecXor x2 a2)) <;> cases bitVecDot a1 (π (vecXor x2 a2)) <;>
      cases bitVecDot x1 (π x2) <;> rfl
  have hrew : phaseSum (deriv1 (mmPhase π) a) =
      cubeSum (fun x2 : Fin k → Bool =>
        cubeSum (fun x1 : Fin k → Bool =>
          bsign (xor (bitVecDot a1 (π (vecXor x2 a2)))
                     (bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2)))))) := by
    unfold phaseSum
    have heta : (fun z : Fin (k + k) → Bool => bsign (deriv1 (mmPhase π) a z)) =
        (fun z => bsign (deriv1 (mmPhase π) a (appendVec (splitLeft z) (splitRight z)))) := by
      funext z
      have hz : appendVec (splitLeft z) (splitRight z) = z := by
        funext idx
        unfold appendVec splitLeft splitRight Fin.castAdd Fin.natAdd
        dsimp only
        split
        · rfl
        · congr 1; ext; dsimp only; omega
      rw [hz]
    rw [heta, cubeSum_appendVec (fun x1 x2 => bsign (deriv1 (mmPhase π) a (appendVec x1 x2)))]
    simp only [hsplit_xor]
    exact cubeSum_comm _
  rw [hrew]
  by_cases ha2 : a2 = vecZero
  · have ha1 : a1 ≠ vecZero := fun ha1 => ha (by
      funext idx
      by_cases hlt : idx.val < k
      · have h := congrFun ha1 ⟨idx.val, hlt⟩
        dsimp [a1, splitLeft, Fin.castAdd, vecZero] at h ⊢
        exact h
      · have h := congrFun ha2 ⟨idx.val - k, by omega⟩
        have hidx : (⟨k + (idx.val - k), by omega⟩ : Fin (k + k)) = idx := by ext; dsimp; omega
        dsimp [a2, splitRight, Fin.natAdd, vecZero] at h ⊢
        rw [hidx] at h
        exact h)
    rw [cubeSum_comm]
    have hinner : ∀ x1 : Fin k → Bool,
        cubeSum (fun x2 : Fin k → Bool =>
          bsign (xor (bitVecDot a1 (π (vecXor x2 a2)))
                     (bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2))))) = 0 := by
      intro x1
      have hsimp : (fun x2 : Fin k → Bool =>
          bsign (xor (bitVecDot a1 (π (vecXor x2 a2)))
                     (bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2))))) =
          (fun x2 => bsign (bitVecDot (π x2) a1)) := by
        funext x2
        rw [ha2, vecXor_zero_right, vecXor_self, bitVecDot_zero_right, xor_false_right_b,
            bitVecDot_comm]
      rw [hsimp, cubeSum_bijection π π_inv hleft hright (fun u => bsign (bitVecDot u a1))]
      change phaseSum (fun u => bitVecDot u a1) = 0
      rw [phaseSum_bitVecDot]
      simp [ha1]
    simp only [hinner]
    exact cubeSum_zero_const
  · have hinner2 : ∀ x2 : Fin k → Bool,
        cubeSum (fun x1 : Fin k → Bool =>
          bsign (xor (bitVecDot a1 (π (vecXor x2 a2)))
                     (bitVecDot x1 (vecXor (π (vecXor x2 a2)) (π x2))))) = 0 := by
      intro x2
      let w : Fin k → Bool := vecXor (π (vecXor x2 a2)) (π x2)
      have hw : w ≠ vecZero := fun hw0 => ha2 (by
        have heq : π (vecXor x2 a2) = π x2 := by
          funext i
          exact (xor_eq_false_iff _ _).mp (congrFun hw0 i)
        have hinj : vecXor x2 a2 = x2 := by
          rw [← hleft (vecXor x2 a2), heq, hleft]
        have ha2_eq : a2 = vecXor x2 (vecXor x2 a2) := (vecXor_cancel_left x2 a2).symm
        rw [ha2_eq, hinj, vecXor_self])
      have hpull : (fun x1 : Fin k → Bool =>
          bsign (xor (bitVecDot a1 (π (vecXor x2 a2))) (bitVecDot x1 w))) =
          (fun x1 => bsign (bitVecDot a1 (π (vecXor x2 a2))) * bsign (bitVecDot x1 w)) :=
        funext (fun x1 => bsign_xor _ _)
      change cubeSum (fun x1 => bsign (xor (bitVecDot a1 (π (vecXor x2 a2))) (bitVecDot x1 w))) = 0
      rw [hpull, cubeSum_mul_left]
      change bsign (bitVecDot a1 (π (vecXor x2 a2))) * phaseSum (fun x1 => bitVecDot x1 w) = 0
      rw [phaseSum_bitVecDot]
      simp [hw]
    simp only [hinner2]
    exact cubeSum_zero_const

/-- Cyclic index `(i + d) mod 5` on `Fin 5` for normal-basis arithmetic in `F_32`. -/
def cyc5 (i : Fin 5) (d : Nat) : Fin 5 :=
  ⟨(i.val + d) % 5, Nat.mod_lt _ (by decide)⟩

/-- Gold APN cubing map `x ↦ x^3` on `F_32` in the self-dual normal basis
    `{γ, γ^2, γ^4, γ^8, γ^{16}}` of `F_2[t]/(t^5 + t^2 + 1)` (pure quadratic of degree 2). -/
def goldCube5 (x : Fin 5 → Bool) : Fin 5 → Bool := fun i =>
  xor (xor (xor (x i) (x (cyc5 i 2)))
           (xor (x (cyc5 i 1) && x (cyc5 i 2)) (x i && x (cyc5 i 3))))
      (xor (xor (x (cyc5 i 1) && x (cyc5 i 3)) (x (cyc5 i 2) && x (cyc5 i 3)))
           (x (cyc5 i 3) && x (cyc5 i 4)))

/-- Exact inverse `x ↦ x^{21}` of `goldCube5` on `F_32` in the self-dual normal basis
    (cyclic degree-3 ANF, since `21 = 2^0 + 2^2 + 2^4` has binary weight 3). -/
def goldInv5 (x : Fin 5 → Bool) : Fin 5 → Bool := fun i =>
  xor (xor (xor (xor (x i) (x i && x (cyc5 i 1)))
                (xor (x (cyc5 i 2)) (x i && x (cyc5 i 1) && x (cyc5 i 3))))
           (xor (xor (x (cyc5 i 2) && x (cyc5 i 3)) (x (cyc5 i 4)))
                (xor (x (cyc5 i 1) && x (cyc5 i 4)) (x i && x (cyc5 i 1) && x (cyc5 i 4)))))
      (xor (xor (x i && x (cyc5 i 2) && x (cyc5 i 4))
                (x (cyc5 i 1) && x (cyc5 i 3) && x (cyc5 i 4)))
           (x (cyc5 i 2) && x (cyc5 i 3) && x (cyc5 i 4)))

theorem goldCube5_left_inv : ∀ x : Fin 5 → Bool, goldInv5 (goldCube5 x) = x := by decide
theorem goldCube5_right_inv : ∀ y : Fin 5 → Bool, goldCube5 (goldInv5 y) = y := by decide

/-- **Gold's 10-Qubit Cubic Bent Function** `f(x_1, x_2) = Tr_{F_32/F_2}(x_1 x_2^3)` on `n = 10`
    bits (`k = 5`, pure algebraic degree `1 + 2 = 3`). -/
def goldBent10 : (Fin 10 → Bool) → Bool := mmPhase goldCube5

/-- **10-Qubit Gold Cubic Bentness Theorem**: EVERY nonzero shift `a ∈ F_2^{10} \ {0}` (`1,023`
    directions) has identically balanced directional derivative `phaseSum (deriv1 goldBent10 a) = 0`. -/
theorem goldBent10_all_nonzero_shifts_balanced :
    ∀ a : Fin 10 → Bool, a ≠ vecZero → phaseSum (deriv1 goldBent10 a) = 0 :=
  mmPhase_all_nonzero_shifts_balanced goldCube5 goldInv5 goldCube5_left_inv goldCube5_right_inv

/-- **10-Qubit Gold Cubic Exact Gauss-Sum Floor**: EVERY frequency `y ∈ F_2^{10}` (`1,024`
    Walsh coefficients) satisfies `|∑_x (-1)^{goldBent10(x) ⊕ x·y}|^2 = 1024 = 2^{10}`. -/
theorem goldBent10_walsh_sq_eq_1024 (y : Fin 10 → Bool) :
    phaseSum (fun x => xor (goldBent10 x) (bitVecDot x y)) *
      phaseSum (fun x => xor (goldBent10 x) (bitVecDot x y)) = 1024 :=
  bent_walsh_sq_eq_pow2 goldBent10 goldBent10_all_nonzero_shifts_balanced y

/-! #### Symbolic `{Z, CZ, CCZ}` Hypergraph Compiler & `{X, CNOT, Toffoli}` Hadamard Rewrites -/

/-- `4 × 4` `CZ` gate, `8 × 8` `CCZ` gate, and target-wire Hadamard embeddings `I_2 ⊗ H`, `I_4 ⊗ H`
    over `Dyadic`, matching the qubit conventions of `cnot4` and `toffoli8` in `PvPCore/Dyadic.lean`. -/
def cz4 : Mat 4 4 Dyadic := fun i j =>
  if i = j then (if i.val = 3 then Dyadic.ofInt (-1) else Dyadic.one) else Dyadic.zero

def ccz8 : Mat 8 8 Dyadic := fun i j =>
  if i = j then (if i.val = 7 then Dyadic.ofInt (-1) else Dyadic.one) else Dyadic.zero

def ih4 : Mat 4 4 Dyadic := fun i j =>
  if i.val / 2 = j.val / 2 then
    hadamard2 ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
  else Dyadic.zero

def iih8 : Mat 8 8 Dyadic := fun i j =>
  if i.val / 2 = j.val / 2 then
    hadamard2 ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
  else Dyadic.zero

/-- Exact gate-compilation identity `H · Z · H ≈ X`. -/
theorem hadamard2_pauliZ2_hadamard2 :
    MatEquiv (matMul (matMul hadamard2 pauliZ2) hadamard2) pauliX2 := by decide

/-- Exact gate-compilation identity `(I ⊗ H) · CZ · (I ⊗ H) ≈ CNOT`. -/
theorem ih4_cz4_ih4_eq_cnot4 :
    MatEquiv (matMul (matMul ih4 cz4) ih4) cnot4 := by decide

/-- Exact gate-compilation identity `(I ⊗ I ⊗ H) · CCZ · (I ⊗ I ⊗ H) ≈ Toffoli`. -/
theorem iih8_ccz8_iih8_eq_toffoli8 :
    MatEquiv (matMul (matMul iih8 ccz8) iih8) toffoli8 := by decide

/-- Primitive diagonal `{Z, CZ, CCZ}` gate syntax on `n` wires. -/
inductive DiagCubicGate (n : Nat) where
  | z (a : Fin n)
  | cz (a b : Fin n)
  | ccz (a b c : Fin n)
  deriving Repr, DecidableEq

/-- Explicit symbolic cubic `F_2` hypergraph state on `n` variables. -/
structure CubicHypergraph (n : Nat) where
  c0 : Bool
  lin : Fin n → Bool
  quad : Fin n → Fin n → Bool
  cub : Fin n → Fin n → Fin n → Bool

def CubicHypergraph.empty (n : Nat) : CubicHypergraph n :=
  ⟨false, fun _ => false, fun _ _ => false, fun _ _ _ => false⟩

def CubicHypergraph.eval {n : Nat} (H : CubicHypergraph n) (x : Fin n → Bool) : Bool :=
  evalCubic H.c0 H.lin H.quad H.cub x

/-- `O(1)` hyperedge toggle step for a single `{Z, CZ, CCZ}` gate. -/
def stepDiagHypergraph {n : Nat} (g : DiagCubicGate n) (H : CubicHypergraph n) :
    CubicHypergraph n :=
  match g with
  | .z a =>
      { H with lin := fun i => if i = a then !(H.lin i) else H.lin i }
  | .cz a b =>
      { H with quad := fun i j => if i = a ∧ j = b then !(H.quad i j) else H.quad i j }
  | .ccz a b c =>
      { H with cub := fun i j k =>
          if i = a ∧ j = b ∧ k = c then !(H.cub i j k) else H.cub i j k }

/-- `O(t)` symbolic compiler folding a `{Z, CZ, CCZ}` circuit into a `CubicHypergraph`. -/
def compileDiagCircuit {n : Nat} : List (DiagCubicGate n) → CubicHypergraph n
  | [] => CubicHypergraph.empty n
  | g :: gs => stepDiagHypergraph g (compileDiagCircuit gs)

/-- Matrix semantics of a single `DiagCubicGate` over any `CommRingOps R`. -/
def evalDiagGateMat {n : Nat} {R : Type} [CommRingOps R] (g : DiagCubicGate n) :
    Mat (2 ^ n) (2 ^ n) R :=
  match g with
  | .z a => diagPhaseMat (fun x => x a)
  | .cz a b => diagPhaseMat (fun x => x a && x b)
  | .ccz a b c => diagPhaseMat (fun x => x a && x b && x c)

/-- Matrix semantics of a `{Z, CZ, CCZ}` gate list over any `CommRingOps R`. -/
def evalDiagCircuitMat {n : Nat} {R : Type} [CommRingOps R] :
    List (DiagCubicGate n) → Mat (2 ^ n) (2 ^ n) R
  | [] => matId (2 ^ n)
  | g :: gs => matMul (evalDiagGateMat g) (evalDiagCircuitMat gs)

theorem diagPhaseMat_false {n : Nat} {R : Type} [CommRingOps R] :
    diagPhaseMat (R := R) (fun _ : Fin n → Bool => false) = matId (2 ^ n) := by
  funext i j
  unfold diagPhaseMat matId
  split <;> rfl

theorem diagPhaseMat_mul {n : Nat} {R : Type} [CommRingOps R]
    (f g : (Fin n → Bool) → Bool) :
    matMul (diagPhaseMat (R := R) f) (diagPhaseMat (R := R) g) =
      diagPhaseMat (R := R) (fun x => xor (f x) (g x)) := by
  funext i j
  rw [matMul_diagPhaseMat_left]
  unfold diagPhaseMat
  split
  · rename_i hij; subst hij; rw [← phaseR_xor]
  · exact mul_zero _

theorem stepDiagHypergraph_eval {n : Nat} (g : DiagCubicGate n) (H : CubicHypergraph n)
    (x : Fin n → Bool) :
    (stepDiagHypergraph g H).eval x =
      xor (match g with
           | .z a => x a
           | .cz a b => x a && x b
           | .ccz a b c => x a && x b && x c)
          (H.eval x) := by
  cases g with
  | z a =>
      unfold stepDiagHypergraph CubicHypergraph.eval evalCubic evalLin
      dsimp only
      have hlin : finXor (fun i : Fin n => (if i = a then !(H.lin i) else H.lin i) && x i) =
          xor (x a) (finXor (fun i : Fin n => H.lin i && x i)) := by
        have hsplit : (fun i : Fin n => (if i = a then !(H.lin i) else H.lin i) && x i) =
            (fun i : Fin n => xor (if i = a then x a else false) (H.lin i && x i)) := by
          funext i
          by_cases hi : i = a
          · subst hi; simp only [↓reduceIte]; cases H.lin i <;> cases x i <;> rfl
          · simp only [hi, ↓reduceIte]; exact (xor_false_left_b _).symm
        rw [hsplit, finXor_xor, finXor_single]
      rw [hlin]
      cases H.c0 <;> cases x a <;> cases finXor (fun i : Fin n => H.lin i && x i) <;>
        cases evalQuad H.quad x <;> cases evalCubHomog H.cub x <;> rfl
  | cz a b =>
      unfold stepDiagHypergraph CubicHypergraph.eval evalCubic evalQuad
      dsimp only
      have hquad : finXor (fun i : Fin n => finXor (fun j : Fin n =>
          (if i = a ∧ j = b then !(H.quad i j) else H.quad i j) && x i && x j)) =
          xor (x a && x b) (finXor (fun i : Fin n => finXor (fun j : Fin n =>
            H.quad i j && x i && x j))) := by
        have hsplit : ∀ i : Fin n,
            finXor (fun j : Fin n =>
              (if i = a ∧ j = b then !(H.quad i j) else H.quad i j) && x i && x j) =
              xor (if i = a then (x a && x b) else false)
                  (finXor (fun j : Fin n => H.quad i j && x i && x j)) := by
          intro i
          have hsj : (fun j : Fin n =>
              (if i = a ∧ j = b then !(H.quad i j) else H.quad i j) && x i && x j) =
              (fun j : Fin n =>
                xor (if j = b then (if i = a then x a && x b else false) else false)
                    (H.quad i j && x i && x j)) := by
            funext j
            by_cases hi : i = a <;> by_cases hj : j = b
            · subst hi; subst hj; simp only [and_self, ↓reduceIte]
              cases H.quad i j <;> cases x i <;> cases x j <;> rfl
            all_goals
              simp only [hi, hj, and_false, false_and, ↓reduceIte]
              exact (xor_false_left_b _).symm
          rw [hsj, finXor_xor, finXor_single]
        rw [finXor_congr hsplit, finXor_xor, finXor_single]
      rw [hquad]
      cases H.c0 <;> cases evalLin H.lin x <;> cases (x a && x b) <;>
        cases finXor (fun i : Fin n => finXor (fun j : Fin n => H.quad i j && x i && x j)) <;>
        cases evalCubHomog H.cub x <;> rfl
  | ccz a b c =>
      unfold stepDiagHypergraph CubicHypergraph.eval evalCubic evalCubHomog
      dsimp only
      have hcub : finXor (fun i : Fin n => finXor (fun j : Fin n => finXor (fun k : Fin n =>
          (if i = a ∧ j = b ∧ k = c then !(H.cub i j k) else H.cub i j k) &&
            x i && x j && x k))) =
          xor (x a && x b && x c) (finXor (fun i : Fin n => finXor (fun j : Fin n =>
            finXor (fun k : Fin n => H.cub i j k && x i && x j && x k)))) := by
        have hsi : ∀ i : Fin n,
            finXor (fun j : Fin n => finXor (fun k : Fin n =>
              (if i = a ∧ j = b ∧ k = c then !(H.cub i j k) else H.cub i j k) &&
                x i && x j && x k)) =
              xor (if i = a then (x a && x b && x c) else false)
                  (finXor (fun j : Fin n => finXor (fun k : Fin n =>
                    H.cub i j k && x i && x j && x k))) := by
          intro i
          have hsj : ∀ j : Fin n,
              finXor (fun k : Fin n =>
                (if i = a ∧ j = b ∧ k = c then !(H.cub i j k) else H.cub i j k) &&
                  x i && x j && x k) =
                xor (if j = b then (if i = a then x a && x b && x c else false) else false)
                    (finXor (fun k : Fin n => H.cub i j k && x i && x j && x k)) := by
            intro j
            have hsk : (fun k : Fin n =>
                (if i = a ∧ j = b ∧ k = c then !(H.cub i j k) else H.cub i j k) &&
                  x i && x j && x k) =
                (fun k : Fin n =>
                  xor (if k = c then (if j = b then (if i = a then x a && x b && x c else false)
                                      else false) else false)
                      (H.cub i j k && x i && x j && x k)) := by
              funext k
              by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = c
              · subst hi; subst hj; subst hk; simp only [and_self, ↓reduceIte]
                cases H.cub i j k <;> cases x i <;> cases x j <;> cases x k <;> rfl
              all_goals
                simp only [hi, hj, hk, and_false, false_and, ↓reduceIte]
                exact (xor_false_left_b _).symm
            rw [hsk, finXor_xor, finXor_single]
          rw [finXor_congr hsj, finXor_xor, finXor_single]
        rw [finXor_congr hsi, finXor_xor, finXor_single]
      rw [hcub]
      cases H.c0 <;> cases evalLin H.lin x <;> cases evalQuad H.quad x <;>
        cases (x a && x b && x c) <;>
        cases finXor (fun i : Fin n => finXor (fun j : Fin n => finXor (fun k : Fin n =>
          H.cub i j k && x i && x j && x k))) <;> rfl

/-- **Exact `O(t)` Diagonal `{Z, CZ, CCZ}` Hypergraph Compiler Soundness**:
    the `2^n × 2^n` matrix product of ANY `{Z, CZ, CCZ}` circuit equals the diagonal phase oracle
    of its compiled `CubicHypergraph`. -/
theorem evalDiagCircuitMat_eq_compileDiagCircuit {n : Nat} {R : Type} [CommRingOps R]
    (gs : List (DiagCubicGate n)) :
    evalDiagCircuitMat (R := R) gs = diagPhaseMat (R := R) (compileDiagCircuit gs).eval := by
  induction gs with
  | nil =>
      simp only [evalDiagCircuitMat, compileDiagCircuit]
      have hemp : (CubicHypergraph.empty n).eval = fun _ => false := by
        funext x
        unfold CubicHypergraph.empty CubicHypergraph.eval evalCubic evalLin evalQuad evalCubHomog
        simp only [Bool.false_and, finXor_const_false]
        rfl
      rw [hemp, diagPhaseMat_false]
  | cons g gs ih =>
      simp only [evalDiagCircuitMat, compileDiagCircuit]
      rw [ih]
      cases g with
      | z a =>
          unfold evalDiagGateMat
          rw [diagPhaseMat_mul]
          congr 1; funext x
          exact (stepDiagHypergraph_eval (.z a) (compileDiagCircuit gs) x).symm
      | cz a b =>
          unfold evalDiagGateMat
          rw [diagPhaseMat_mul]
          congr 1; funext x
          exact (stepDiagHypergraph_eval (.cz a b) (compileDiagCircuit gs) x).symm
      | ccz a b c =>
          unfold evalDiagGateMat
          rw [diagPhaseMat_mul]
          congr 1; funext x
          exact (stepDiagHypergraph_eval (.ccz a b c) (compileDiagCircuit gs) x).symm

end PvPCore
