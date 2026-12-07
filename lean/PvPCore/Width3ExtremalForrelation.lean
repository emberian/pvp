/-
  PvPCore/Width3ExtremalForrelation.lean
  Double Critical Width Phase Transition (`w*_exact = 3 < w*_approx = 4`) for Permuted ROBP
  `2`-Forrelation & White-Box Extremal Forrelation Cryptanalysis (`Classical.choice`-Free,
  Zero `Lean.ofReduceBool`).

  Main machine-checked theorems:
  1. **Part 1 — Width-2 ROBP Exact CP-Rank `≤ N + 1` Collapse (`Theorem 1.1`)**:
     - `w3ef_width2_affine_recurrence`: exact 2-state sign recurrence
       `Z_i(x) = c_i(x_i) + m_i(x_i) · Z_{i-1}(x)` with `c_i(b), m_i(b) ∈ {-1, 0, +1}`.
     - `w3ef_width2_cp_rank_le_succ`: exact integer CP-rank `≤ N + 1` tensor-product
       decomposition of `(-1)^{f(x)}` for every width-2 ROBP `f`.
     - `w3ef_width2_fourier_l1_le_succ` & `w3ef_width2_forrelation_bound`:
       unconditional Fourier `L_1`-norm ceiling `∑_α |W_f(α)| ≤ (N + 1) · 2^N` and
       `|S(f, g)| ≤ (N + 1) · 2^N` against every Boolean function `g`, plus the exact
       permuted rank-1 transfer-matrix evaluation identity `w3ef_rank1_permuted_forr_eq`.
  2. **Part 2 — Width-`(3, 3)` Read-Once CNF `× V_copy^⊥` Exact `#SAT` / `GapP` Identity (`Theorem 1.2`)**:
     - `w3ef_cnfROBP` & `w3ef_evenParityGroupsROBP`: explicit width-3 ROBPs for arbitrary
       read-once CNFs and arbitrary disjoint even-parity conjunctions, with exact semantics
       `w3ef_cnfROBP_eval` and `w3ef_evenParityGroupsROBP_eval`.
     - `w3ef_width3_cnf_dualCopy_exact_identity` (and `CommRingOps` version
       `w3ef_width3_cnf_dualCopy_ring_identity`): exact integer identity
       `S(f, g ∘ π) = 2^{N - V + 2} · #SAT(Ψ) - 2^N · (1 + 2 Ψ(0^V))` for every CNF `Ψ`
       and variable-grouping permutation `π`.
     - `w3ef_gapP_cnf_selector_identity` & `w3ef_pure_perm_vertexCover_identity`:
       exact `GapP` difference reduction `S = 2^{N - V + 2} (#A - #B)` and fixed-function
       pure-permutation `#Vertex-Cover` identity for `f_{OR_2} × (g_{EVEN_3} ∘ π)`.
  3. **Part 3 — Exact `11/4 < 2√2` Three-Step Coupled `L_1`-Contraction & Bent Impossibility (`Theorem 1.4`)**:
     - `w3ef_hexagon_decomp`: exact conic decomposition of every `u ∈ W = {u_0 + u_1 + u_2 = 0}`
       into the 6 signed basis differences `±(1, -1, 0), ±(1, 0, -1), ±(0, 1, -1)` preserving `‖u‖_1`.
     - `w3ef_one_step_l1_le` (`≤ 3/2`), `w3ef_two_step_l1_le` (`≤ 2`), and
       `w3ef_width3_three_step_l1_le_11_div_4`: exact scaled 3-step coupled `L_1`-contraction
       `∑_{α ∈ {0,1}^3} ‖u^T M_{2,α_1}^{(1)} M_{2,α_2}^{(2)} M_{2,α_3}^{(3)}‖_1 ≤ 22 · ‖u‖_1`
       (unscaled `22/8 = 11/4 < 2√2`), certified cleanly via `S_3`-canonicalization into
       `S1_crit`, `S2_4`, `S2_6` (`486` total kernel cases, zero `Lean.ofReduceBool`).
     - `w3ef_width3_fourier_l1_le` & `w3ef_width3_forrelation_sixth_pow_decay`:
       unconditional exponential decay for `N = 3Q + R` (`R < 3`):
       `49 · 128^Q · 2^R · S(f, g)^2 ≤ 1296 · 121^Q · 2^{3(3Q + R)}` (`121 < 128`).
     - `w3ef_no_width3_bent_for_N_ge_4` (proved unconditionally for all `N ≥ 3` via exact
       Parseval + last-layer pigeonhole sign-definiteness).
  4. **Part 4 — White-Box Extremal Forrelation Collapse, Linear-Derivative Chain, & Char-2 Cubic `M^#` Singularity (`Theorems 2.1, 2.3, 2.4`)**:
     - `w3ef_extremal_single_point_sign` & `w3ef_extremal_forrSum_eq`:
       `(-1)^σ · 2^m = (-1)^{g(0^n)} · ∑_x (-1)^{f(x)}` and `S(f, g) = (-1)^σ · 2^{3m}`.
     - `w3ef_top_degree_derivative_linear` & `w3ef_gs_kernel_in_V2`:
       linearity of the top-degree iterated derivative on `V_r`, proving every `V_{r-1}` is an
       `F_2`-subspace and `ker(A_2) ⊆ V_2` for every Girish–Servedio degree-`d` polynomial.
     - `w3ef_char2_cubic_slice_singular`, `w3ef_cubic_block_slice_kernel`, &
       `w3ef_mm_subspace_single_query_break`: characteristic-2 off-diagonal slice identity
       `B(r_2) · r_2 = 0` (`r_2 ∈ ker(B(r_2))`), block kernel localization, and single-query
       subspace recovery break `σ = f(0) ⊕ g(y^*)`.
-/

import PvPCore.CubicPhase

namespace PvPCore

open CommRingOps

/-! ### Section 0: Core Integer `L_1`, Cube Sums, Walsh-Fourier & ROBP Preliminaries -/

/-- Constructive integer absolute value returning `Int`. -/
def w3ef_abs (z : Int) : Int := if 0 ≤ z then z else -z

theorem w3ef_abs_nonneg (z : Int) : 0 ≤ w3ef_abs z := by
  unfold w3ef_abs; split <;> omega

theorem w3ef_abs_of_nonneg {z : Int} (h : 0 ≤ z) : w3ef_abs z = z := by
  unfold w3ef_abs; simp [h]

theorem w3ef_abs_of_nonpos {z : Int} (h : z ≤ 0) : w3ef_abs z = -z := by
  unfold w3ef_abs; split <;> omega

theorem w3ef_abs_zero : w3ef_abs 0 = 0 := rfl

theorem w3ef_abs_neg (z : Int) : w3ef_abs (-z) = w3ef_abs z := by
  unfold w3ef_abs; split <;> split <;> omega

theorem w3ef_le_abs (z : Int) : z ≤ w3ef_abs z := by
  unfold w3ef_abs; split <;> omega

theorem w3ef_neg_le_abs (z : Int) : -z ≤ w3ef_abs z := by
  unfold w3ef_abs; split <;> omega

theorem w3ef_abs_le_iff {z b : Int} : w3ef_abs z ≤ b ↔ (-b ≤ z ∧ z ≤ b) := by
  unfold w3ef_abs
  split
  · constructor
    · intro h; exact ⟨by omega, by omega⟩
    · intro ⟨_, h2⟩; exact h2
  · constructor
    · intro h; exact ⟨by omega, by omega⟩
    · intro ⟨h1, _⟩; omega

theorem w3ef_abs_add_le (a b : Int) : w3ef_abs (a + b) ≤ w3ef_abs a + w3ef_abs b := by
  unfold w3ef_abs; split <;> split <;> split <;> omega

theorem w3ef_abs_sub_le (a b : Int) : w3ef_abs (a - b) ≤ w3ef_abs a + w3ef_abs b := by
  unfold w3ef_abs; split <;> split <;> split <;> omega

theorem w3ef_abs_mul (a b : Int) : w3ef_abs (a * b) = w3ef_abs a * w3ef_abs b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [w3ef_abs_of_nonneg ha, w3ef_abs_of_nonneg hb, w3ef_abs_of_nonneg (Int.mul_nonneg ha hb)]
    · have hb' : b ≤ 0 := by omega
      have hmul : a * b ≤ 0 := by
        have h0 := Int.mul_nonneg ha (show 0 ≤ -b by omega)
        rw [Int.mul_neg] at h0; omega
      rw [w3ef_abs_of_nonneg ha, w3ef_abs_of_nonpos hb', w3ef_abs_of_nonpos hmul, Int.mul_neg]
  · by_cases hb : 0 ≤ b
    · have ha' : a ≤ 0 := by omega
      have hmul : a * b ≤ 0 := by
        have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) hb
        rw [Int.neg_mul] at h0; omega
      rw [w3ef_abs_of_nonpos ha', w3ef_abs_of_nonneg hb, w3ef_abs_of_nonpos hmul, Int.neg_mul]
    · have ha' : a ≤ 0 := by omega
      have hb' : b ≤ 0 := by omega
      have hmul : 0 ≤ a * b := by
        have h0 := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
        rw [Int.neg_mul_neg] at h0; exact h0
      rw [w3ef_abs_of_nonpos ha', w3ef_abs_of_nonpos hb',
          w3ef_abs_of_nonneg hmul, Int.neg_mul_neg]

theorem w3ef_abs_sq (z : Int) : w3ef_abs z * w3ef_abs z = z * z := by
  unfold w3ef_abs
  split
  · rfl
  · exact Int.neg_mul_neg z z

theorem w3ef_abs_bsign (b : Bool) : w3ef_abs (bsign b) = 1 := by
  cases b <;> rfl

theorem w3ef_bsign_mul_self (b : Bool) : bsign b * bsign b = 1 := by
  cases b <;> rfl

theorem w3ef_bsign_xor (a b : Bool) : bsign (xor a b) = bsign a * bsign b := by
  cases a <;> cases b <;> rfl

theorem w3ef_abs_add_plus_abs_sub (a b : Int) :
    w3ef_abs (a + b) + w3ef_abs (a - b) = 2 * max (w3ef_abs a) (w3ef_abs b) := by
  unfold w3ef_abs
  split <;> split <;> split <;> split <;> omega

/-- Structural finite product over `Fin N`. -/
def w3ef_finProd {R : Type} [One R] [Mul R] : {N : Nat} → (Fin N → R) → R
  | 0, _ => 1
  | n + 1, f => w3ef_finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

theorem w3ef_finProd_congr {R : Type} [One R] [Mul R] {N : Nat} {f g : Fin N → R}
    (h : ∀ i, f i = g i) : w3ef_finProd f = w3ef_finProd g := by
  rw [funext h]

theorem w3ef_finProd_ones {R : Type} [CommRingOps R] {N : Nat} :
    w3ef_finProd (fun _ : Fin N => (1 : R)) = 1 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [w3ef_finProd, ih, mul_one]

theorem w3ef_finProd_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ w3ef_finProd f := by
  induction N with
  | zero => show (0 : Int) ≤ 1; omega
  | succ n ih =>
      simp only [w3ef_finProd]
      exact Int.mul_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem w3ef_finProd_le_finProd {N : Nat} {f g : Fin N → Int}
    (hf : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ g i) :
    w3ef_finProd f ≤ w3ef_finProd g := by
  induction N with
  | zero => exact Int.le_refl 1
  | succ n ih =>
      simp only [w3ef_finProd]
      have h1 := ih (fun i => hf i.castSucc) (fun i => hle i.castSucc)
      have h2 := hle (Fin.last n)
      have hp1 : 0 ≤ w3ef_finProd (fun i : Fin n => f i.castSucc) :=
        w3ef_finProd_nonneg (fun i => hf i.castSucc)
      have hp2 : 0 ≤ g (Fin.last n) := Int.le_trans (hf (Fin.last n)) h2
      calc w3ef_finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)
          ≤ w3ef_finProd (fun i : Fin n => f i.castSucc) * g (Fin.last n) :=
            Int.mul_le_mul_of_nonneg_left h2 hp1
        _ ≤ w3ef_finProd (fun i : Fin n => g i.castSucc) * g (Fin.last n) :=
            Int.mul_le_mul_of_nonneg_right h1 hp2

theorem w3ef_finProd_const_two (N : Nat) :
    w3ef_finProd (fun _ : Fin N => (2 : Int)) = (2 ^ N : Int) := by
  induction N with
  | zero => rfl
  | succ n ih =>
      simp only [w3ef_finProd, ih]
      rw [Int.pow_succ]

theorem w3ef_finProd_abs {N : Nat} (f : Fin N → Int) :
    w3ef_abs (w3ef_finProd f) = w3ef_finProd (fun i => w3ef_abs (f i)) := by
  induction N with
  | zero => rfl
  | succ n ih =>
      simp only [w3ef_finProd, w3ef_abs_mul, ih]

theorem w3ef_finSum_le_finSum {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      omega

theorem w3ef_abs_finSum_le {N : Nat} (f : Fin N → Int) :
    w3ef_abs (finSum f) ≤ finSum (fun i => w3ef_abs (f i)) := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := w3ef_abs_add_le (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))
      have h2 := ih (fun i => f i.castSucc)
      omega

theorem w3ef_finSum_const {N : Nat} (c : Int) :
    finSum (fun _ : Fin N => c) = (N : Int) * c := by
  induction N with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum, ih]
      have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [h, Int.add_mul, Int.one_mul]

theorem w3ef_cubeSum_congr {R : Type} [Zero R] [Add R] {N : Nat} {f g : (Fin N → Bool) → R}
    (h : ∀ x, f x = g x) : cubeSum f = cubeSum g := by
  rw [funext h]

theorem w3ef_cubeSum_zero {R : Type} [CommRingOps R] {N : Nat} :
    cubeSum (fun _ : Fin N → Bool => (0 : R)) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih, add_zero]

theorem w3ef_cubeSum_mul_right {R : Type} [CommRingOps R] {N : Nat}
    (f : (Fin N → Bool) → R) (c : R) :
    cubeSum (fun x => f x * c) = cubeSum f * c := by
  induction N with
  | zero => rfl
  | succ n ih =>
      simp only [cubeSum]
      rw [ih (fun x => f (bsnoc x false)), ih (fun x => f (bsnoc x true)), right_distrib]

theorem w3ef_cubeSum_const {R : Type} [CommRingOps R] {N : Nat} (c : R) :
    cubeSum (fun _ : Fin N → Bool => c) = CommRingOps.natCast (2 ^ N) * c := by
  induction N with
  | zero => simp only [cubeSum, Nat.pow_zero, natCast_one, one_mul]
  | succ n ih =>
      simp only [cubeSum, ih]
      rw [Nat.pow_succ, Nat.mul_two, natCast_add, right_distrib]

theorem w3ef_cubeSum_const_int {N : Nat} (c : Int) :
    cubeSum (fun _ : Fin N → Bool => c) = ((2 ^ N : Nat) : Int) * c := by
  induction N with
  | zero => simp [cubeSum]
  | succ n ih =>
      simp only [cubeSum, ih]
      have h : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_two]; omega
      rw [h, Int.add_mul]

theorem w3ef_cubeSum_le_cubeSum {N : Nat} {f g : (Fin N → Bool) → Int}
    (h : ∀ x, f x ≤ g x) : cubeSum f ≤ cubeSum g := by
  induction N with
  | zero => exact h _
  | succ n ih =>
      simp only [cubeSum]
      have h1 := ih (fun x => h (bsnoc x false))
      have h2 := ih (fun x => h (bsnoc x true))
      omega

theorem w3ef_abs_cubeSum_le {N : Nat} (f : (Fin N → Bool) → Int) :
    w3ef_abs (cubeSum f) ≤ cubeSum (fun x => w3ef_abs (f x)) := by
  induction N with
  | zero => exact Int.le_refl _
  | succ n ih =>
      simp only [cubeSum]
      have h0 := w3ef_abs_add_le
        (cubeSum (fun x => f (bsnoc x false))) (cubeSum (fun x => f (bsnoc x true)))
      have h1 := ih (fun x => f (bsnoc x false))
      have h2 := ih (fun x => f (bsnoc x true))
      omega

theorem w3ef_cubeSum_comm {R : Type} [CommRingOps R] {m n : Nat}
    (F : (Fin m → Bool) → (Fin n → Bool) → R) :
    cubeSum (fun x => cubeSum (fun y => F x y)) = cubeSum (fun y => cubeSum (fun x => F x y)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [cubeSum]
      rw [ih (fun x y => F (bsnoc x false) y), ih (fun x y => F (bsnoc x true) y), ← cubeSum_add]

theorem w3ef_cubeSum_finSum_comm {R : Type} [CommRingOps R] {N K : Nat}
    (F : (Fin N → Bool) → Fin K → R) :
    cubeSum (fun x => finSum (fun k => F x k)) = finSum (fun k => cubeSum (fun x => F x k)) := by
  induction K with
  | zero =>
      simp only [finSum]
      exact w3ef_cubeSum_zero
  | succ k ih =>
      simp only [finSum]
      rw [cubeSum_add, ih (fun x i => F x i.castSucc)]

theorem w3ef_cubeSum_single {R : Type} [CommRingOps R] {N : Nat}
    (x0 : Fin N → Bool) (v : R) :
    cubeSum (fun x : Fin N → Bool => if x = x0 then v else 0) = v := by
  rw [cubeSum_eq_finSum]
  have hc : (fun idx : Fin (2 ^ N) => if decodeBits idx = x0 then v else (0 : R)) =
      (fun idx : Fin (2 ^ N) => if idx = encodeBits x0 then v else 0) := by
    funext idx
    by_cases h : idx = encodeBits x0
    · subst h; simp [decodeBits_encodeBits]
    · have hne : decodeBits idx ≠ x0 := by
        intro heq; apply h
        rw [← heq, encodeBits_decodeBits]
      simp [h, hne]
  rw [hc, finSum_single]

theorem w3ef_cubeSum_finProd {R : Type} [CommRingOps R] :
    {N : Nat} → (ψ : Fin N → Bool → R) →
    cubeSum (fun x : Fin N → Bool => w3ef_finProd (fun j => ψ j (x j))) =
      w3ef_finProd (fun j => ψ j false + ψ j true)
  | 0, _ => rfl
  | n + 1, ψ => by
      simp only [cubeSum, w3ef_finProd]
      have hf : (fun x : Fin n → Bool =>
          w3ef_finProd (fun j : Fin n => ψ j.castSucc (bsnoc x false j.castSucc)) *
            ψ (Fin.last n) (bsnoc x false (Fin.last n))) =
          (fun x : Fin n → Bool =>
            w3ef_finProd (fun j : Fin n => ψ j.castSucc (x j)) * ψ (Fin.last n) false) := by
        funext x
        simp only [bsnoc_castSucc, bsnoc_last]
      have ht : (fun x : Fin n → Bool =>
          w3ef_finProd (fun j : Fin n => ψ j.castSucc (bsnoc x true j.castSucc)) *
            ψ (Fin.last n) (bsnoc x true (Fin.last n))) =
          (fun x : Fin n → Bool =>
            w3ef_finProd (fun j : Fin n => ψ j.castSucc (x j)) * ψ (Fin.last n) true) := by
        funext x
        simp only [bsnoc_castSucc, bsnoc_last]
      rw [hf, ht, w3ef_cubeSum_mul_right, w3ef_cubeSum_mul_right,
          w3ef_cubeSum_finProd (fun j => ψ j.castSucc), ← left_distrib]

theorem w3ef_bitVecDot_bsnoc {n : Nat} (x y : Fin n → Bool) (bx by_ : Bool) :
    bitVecDot (bsnoc x bx) (bsnoc y by_) = xor (bitVecDot x y) (bx && by_) := by
  unfold bitVecDot
  simp only [finXor, bsnoc_castSucc, bsnoc_last]

theorem w3ef_bitVecDot_xor_left {n : Nat} (x y z : Fin n → Bool) :
    bitVecDot (vecXor x y) z = xor (bitVecDot x z) (bitVecDot y z) := by
  unfold bitVecDot vecXor
  rw [← finXor_xor]
  apply finXor_congr; intro i
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem w3ef_bitVecDot_xor_right {n : Nat} (x y z : Fin n → Bool) :
    bitVecDot x (vecXor y z) = xor (bitVecDot x y) (bitVecDot x z) := by
  rw [bitVecDot_comm, w3ef_bitVecDot_xor_left, bitVecDot_comm y x, bitVecDot_comm z x]

/-- Orthogonality of Walsh characters over any `CommRingOps R`:
    `∑_{x ∈ F_2^N} (-1)^{x · y} = 2^N` if `y = 0` and `0` otherwise. -/
theorem w3ef_cubeSum_phaseR_dot {R : Type} [CommRingOps R] :
    {N : Nat} → (y : Fin N → Bool) →
    cubeSum (fun x : Fin N → Bool => (phaseR (bitVecDot x y) : R)) =
      if y = vecZero then CommRingOps.natCast (2 ^ N) else 0
  | 0, y => by
      have hy : y = vecZero := funext (fun i => i.elim0)
      subst hy
      simp only [cubeSum, bitVecDot_zero_right, phaseR_false, Nat.pow_zero, natCast_one, ↓reduceIte]
  | n + 1, y => by
      simp only [cubeSum]
      have hsplit : ∀ b : Bool,
          (fun x : Fin n → Bool => (phaseR (bitVecDot (bsnoc x b) y) : R)) =
            (fun x : Fin n → Bool =>
              phaseR (bitVecDot x (fun j => y j.castSucc)) * phaseR (b && y (Fin.last n))) := by
        intro b; funext x
        conv => lhs; rw [← bsnoc_eta y]
        rw [w3ef_bitVecDot_bsnoc, phaseR_xor]
      rw [hsplit false, hsplit true, w3ef_cubeSum_mul_right, w3ef_cubeSum_mul_right,
          ← left_distrib, w3ef_cubeSum_phaseR_dot (fun j : Fin n => y j.castSucc)]
      cases hlast : y (Fin.last n) with
      | true =>
          have hne : y ≠ vecZero := by
            intro heq
            have h0 := congrFun heq (Fin.last n)
            rw [hlast] at h0
            exact Bool.noConfusion h0
          simp only [Bool.false_and, Bool.true_and, phaseR_false, phaseR_true, add_neg, mul_zero,
            hne, ↓reduceIte]
      | false =>
          simp only [Bool.false_and, Bool.true_and, phaseR_false]
          by_cases hpre : (fun j : Fin n => y j.castSucc) = vecZero
          · have hy0 : y = vecZero := by
              funext k
              refine Fin.lastCases ?_ (fun j => ?_) k
              · exact hlast
              · exact congrFun hpre j
            simp only [hpre, ↓reduceIte]
            have hite : (if y = vecZero then (CommRingOps.natCast (2 ^ (n + 1)) : R) else 0) =
                CommRingOps.natCast (2 ^ (n + 1)) := by simp [hy0]
            rw [hite, Nat.pow_succ, Nat.mul_two, natCast_add, left_distrib, mul_one]
          · have hne : y ≠ vecZero := by
              intro heq; apply hpre
              funext j; exact congrFun heq j.castSucc
            simp only [hpre, hne, ↓reduceIte, zero_mul]

theorem w3ef_natCast_int (k : Nat) : (CommRingOps.natCast k : Int) = (k : Int) := by
  induction k with
  | zero => rfl
  | succ n ih => rw [CommRingOps.natCast_succ, ih]; omega

theorem w3ef_cubeSum_bsign_dot {N : Nat} (y : Fin N → Bool) :
    cubeSum (fun x : Fin N → Bool => bsign (bitVecDot x y)) =
      if y = vecZero then ((2 ^ N : Nat) : Int) else 0 := by
  have h := w3ef_cubeSum_phaseR_dot (R := Int) y
  have h1 : (fun x : Fin N → Bool => (phaseR (bitVecDot x y) : Int)) =
      (fun x : Fin N → Bool => bsign (bitVecDot x y)) := by
    funext x; cases bitVecDot x y <;> rfl
  rw [h1, w3ef_natCast_int] at h
  exact h

/-- Unnormalized Walsh-Fourier transform `W_f(α) = ∑_x (-1)^{x · α} f(x)` (equals `2^N f̂(α)`). -/
def w3ef_walshUnnorm {N : Nat} (f : (Fin N → Bool) → Int) (α : Fin N → Bool) : Int :=
  cubeSum (fun x => bsign (bitVecDot x α) * f x)

/-- Scaled Fourier `L_1`-norm `∑_α |W_f(α)| = 2^N ‖f̂‖_1`. -/
def w3ef_fourierL1Scaled {N : Nat} (f : (Fin N → Bool) → Int) : Int :=
  cubeSum (fun α => w3ef_abs (w3ef_walshUnnorm f α))

/-- Unnormalized integer `2`-Forrelation sum `S(f, g) = ∑_{x, y} (-1)^{f(x) ⊕ x·y ⊕ g(y)}`. -/
def w3ef_forrSum {N : Nat} (f g : (Fin N → Bool) → Bool) : Int :=
  cubeSum (fun x => cubeSum (fun y => bsign (xor (xor (f x) (bitVecDot x y)) (g y))))

theorem w3ef_forrSum_eq_phaseSum {N : Nat} (f g : (Fin N → Bool) → Bool) :
    w3ef_forrSum f g = phaseSum (forrelationPhase f g) := by
  unfold w3ef_forrSum phaseSum forrelationPhase
  exact (cubeSum_appendVec (fun x y => bsign (xor (xor (f x) (bitVecDot x y)) (g y)))).symm

theorem w3ef_forrSum_eq_walsh_dot {N : Nat} (f g : (Fin N → Bool) → Bool) :
    w3ef_forrSum f g =
      cubeSum (fun y => w3ef_walshUnnorm (fun x => bsign (f x)) y * bsign (g y)) := by
  unfold w3ef_forrSum w3ef_walshUnnorm
  rw [w3ef_cubeSum_comm]
  apply w3ef_cubeSum_congr; intro y
  rw [← w3ef_cubeSum_mul_right]
  apply w3ef_cubeSum_congr; intro x
  rw [w3ef_bsign_xor, w3ef_bsign_xor]
  poly_ring_r

/-- **Universal `L_1`-Forrelation Ceiling (Eq. 1)**: for every pair of Boolean functions `f, g`,
    `|S(f, g)| ≤ ∑_y |W_f(y)| = 2^N ‖(-1)^f̂‖_1`. -/
theorem w3ef_forrSum_le_fourierL1 {N : Nat} (f g : (Fin N → Bool) → Bool) :
    w3ef_abs (w3ef_forrSum f g) ≤ w3ef_fourierL1Scaled (fun x => bsign (f x)) := by
  rw [w3ef_forrSum_eq_walsh_dot]
  calc w3ef_abs (cubeSum (fun y => w3ef_walshUnnorm (fun x => bsign (f x)) y * bsign (g y)))
      ≤ cubeSum (fun y => w3ef_abs (w3ef_walshUnnorm (fun x => bsign (f x)) y * bsign (g y))) :=
        w3ef_abs_cubeSum_le _
    _ = w3ef_fourierL1Scaled (fun x => bsign (f x)) := by
        unfold w3ef_fourierL1Scaled
        apply w3ef_cubeSum_congr; intro y
        rw [w3ef_abs_mul, w3ef_abs_bsign, mul_one]

/-- Exact integer Parseval identity: `∑_α W_f(α)^2 = 2^N ∑_x f(x)^2`. -/
theorem w3ef_parseval :
    {N : Nat} → (f : (Fin N → Bool) → Int) →
    cubeSum (fun α => w3ef_walshUnnorm f α * w3ef_walshUnnorm f α) =
      ((2 ^ N : Nat) : Int) * cubeSum (fun x => f x * f x)
  | 0, f => by
      simp only [cubeSum, w3ef_walshUnnorm, Nat.pow_zero]
      have hd : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hd]
      change (1 * f (fun k => k.elim0)) * (1 * f (fun k => k.elim0)) =
        (1 : Int) * (f (fun k => k.elim0) * f (fun k => k.elim0))
      poly_ring_r
  | n + 1, f => by
      let f0 : (Fin n → Bool) → Int := fun x => f (bsnoc x false)
      let f1 : (Fin n → Bool) → Int := fun x => f (bsnoc x true)
      have h0 : ∀ α : Fin n → Bool,
          w3ef_walshUnnorm f (bsnoc α false) = w3ef_walshUnnorm f0 α + w3ef_walshUnnorm f1 α := by
        intro α
        unfold w3ef_walshUnnorm
        simp only [cubeSum]
        congr 1
        · apply w3ef_cubeSum_congr; intro x
          rw [w3ef_bitVecDot_bsnoc]; simp [f0]
        · apply w3ef_cubeSum_congr; intro x
          rw [w3ef_bitVecDot_bsnoc]; simp [f1]
      have h1 : ∀ α : Fin n → Bool,
          w3ef_walshUnnorm f (bsnoc α true) = w3ef_walshUnnorm f0 α - w3ef_walshUnnorm f1 α := by
        intro α
        unfold w3ef_walshUnnorm
        simp only [cubeSum]
        have hf0 : cubeSum (fun x => bsign (bitVecDot (bsnoc x false) (bsnoc α true)) * f (bsnoc x false)) =
            cubeSum (fun x => bsign (bitVecDot x α) * f0 x) := by
          apply w3ef_cubeSum_congr; intro x
          rw [w3ef_bitVecDot_bsnoc]; simp [f0]
        have hf1 : cubeSum (fun x => bsign (bitVecDot (bsnoc x true) (bsnoc α true)) * f (bsnoc x true)) =
            -cubeSum (fun x => bsign (bitVecDot x α) * f1 x) := by
          rw [← cubeSum_neg]
          apply w3ef_cubeSum_congr; intro x
          rw [w3ef_bitVecDot_bsnoc, Bool.true_and, w3ef_bsign_xor]
          dsimp [f1]
          change bsign (bitVecDot x α) * (-1) * f (bsnoc x true) = -(bsign (bitVecDot x α) * f (bsnoc x true))
          poly_ring_r
        rw [hf0, hf1, sub_eq_add_neg]
      simp only [cubeSum, h0, h1]
      rw [← cubeSum_add]
      have hpar : (fun α : Fin n → Bool =>
          (w3ef_walshUnnorm f0 α + w3ef_walshUnnorm f1 α) * (w3ef_walshUnnorm f0 α + w3ef_walshUnnorm f1 α) +
          (w3ef_walshUnnorm f0 α - w3ef_walshUnnorm f1 α) * (w3ef_walshUnnorm f0 α - w3ef_walshUnnorm f1 α)) =
          (fun α : Fin n → Bool =>
            2 * (w3ef_walshUnnorm f0 α * w3ef_walshUnnorm f0 α +
                 w3ef_walshUnnorm f1 α * w3ef_walshUnnorm f1 α)) := by
        funext α; poly_ring_r
      rw [hpar, cubeSum_mul_left, cubeSum_add, w3ef_parseval f0, w3ef_parseval f1]
      have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
        rw [Nat.pow_succ]; omega
      rw [hpow]
      dsimp [f0, f1]
      poly_ring_r

/-- Read-Once Branching Program (ROBP) of width `w` on `N` input variables read in order
    `0, 1, …, N - 1`. -/
structure W3efROBP (N w : Nat) where
  init : Fin w
  step : Fin N → Bool → Fin w → Fin w
  out  : Fin w → Bool

/-- Execute an ROBP from initial state `s0` across variables `0, …, N - 1`. -/
def w3ef_evalState : {N w : Nat} → Fin w → (Fin N → Bool → Fin w → Fin w) → (Fin N → Bool) → Fin w
  | 0, _, s0, _, _ => s0
  | n + 1, _, s0, step, x =>
      step (Fin.last n) (x (Fin.last n))
        (w3ef_evalState s0 (fun i => step i.castSucc) (fun i => x i.castSucc))

/-- Boolean function computed by a width-`w` ROBP. -/
def w3ef_eval {N w : Nat} (P : W3efROBP N w) (x : Fin N → Bool) : Bool :=
  P.out (w3ef_evalState P.init P.step x)

theorem w3ef_evalState_bsnoc {n w : Nat} (s0 : Fin w) (step : Fin (n + 1) → Bool → Fin w → Fin w)
    (x : Fin n → Bool) (b : Bool) :
    w3ef_evalState s0 step (bsnoc x b) =
      step (Fin.last n) b (w3ef_evalState s0 (fun i => step i.castSucc) x) := by
  simp only [w3ef_evalState, bsnoc_last]
  have h : (fun i : Fin n => bsnoc x b i.castSucc) = x := funext (bsnoc_castSucc x b)
  rw [h]

/-! ### Section 1: Part 1 — Width-2 ROBP Exact CP-Rank `≤ N + 1` Collapse (`Theorem 1.1`) -/

/-- Sign encoding `(-1)^s ∈ {+1, -1}` of a width-2 state `s : Fin 2`. -/
def w3ef_stateSign (s : Fin 2) : Int :=
  if s.val = 0 then 1 else -1

/-- Affine intercept `c(b) = ((-1)^{T_b(0)} + (-1)^{T_b(1)}) / 2 ∈ {-1, 0, +1}` of a width-2 layer. -/
def w3ef_w2Const (T : Bool → Fin 2 → Fin 2) (b : Bool) : Int :=
  (w3ef_stateSign (T b ⟨0, by decide⟩) + w3ef_stateSign (T b ⟨1, by decide⟩)) / 2

/-- Affine slope `m(b) = ((-1)^{T_b(0)} - (-1)^{T_b(1)}) / 2 ∈ {-1, 0, +1}` of a width-2 layer. -/
def w3ef_w2Slope (T : Bool → Fin 2 → Fin 2) (b : Bool) : Int :=
  (w3ef_stateSign (T b ⟨0, by decide⟩) - w3ef_stateSign (T b ⟨1, by decide⟩)) / 2

theorem w3ef_w2Const_abs_le_one (T : Bool → Fin 2 → Fin 2) (b : Bool) :
    w3ef_abs (w3ef_w2Const T b) ≤ 1 := by
  unfold w3ef_w2Const w3ef_stateSign w3ef_abs
  rcases h0 : T b ⟨0, by decide⟩ with ⟨v0, hv0⟩
  rcases h1 : T b ⟨1, by decide⟩ with ⟨v1, hv1⟩
  have h0c : v0 = 0 ∨ v0 = 1 := by omega
  have h1c : v1 = 0 ∨ v1 = 1 := by omega
  rcases h0c with rfl | rfl <;> rcases h1c with rfl | rfl <;> (show _ ≤ 1; omega)

theorem w3ef_w2Slope_abs_le_one (T : Bool → Fin 2 → Fin 2) (b : Bool) :
    w3ef_abs (w3ef_w2Slope T b) ≤ 1 := by
  unfold w3ef_w2Slope w3ef_stateSign w3ef_abs
  rcases h0 : T b ⟨0, by decide⟩ with ⟨v0, hv0⟩
  rcases h1 : T b ⟨1, by decide⟩ with ⟨v1, hv1⟩
  have h0c : v0 = 0 ∨ v0 = 1 := by omega
  have h1c : v1 = 0 ∨ v1 = 1 := by omega
  rcases h0c with rfl | rfl <;> rcases h1c with rfl | rfl <;> (show _ ≤ 1; omega)

/-- **Exact Width-2 Affine Sign Recurrence (`Theorem 1.1`, core step)**:
    for every transition `T : Bool → Fin 2 → Fin 2`, input bit `b`, and previous state `s : Fin 2`,
    `(-1)^{T_b(s)} = c(b) + m(b) · (-1)^s`. -/
theorem w3ef_width2_affine_recurrence (T : Bool → Fin 2 → Fin 2) (b : Bool) (s : Fin 2) :
    w3ef_stateSign (T b s) = w3ef_w2Const T b + w3ef_w2Slope T b * w3ef_stateSign s := by
  rcases s with ⟨vs, hvs⟩
  have hsv : vs = 0 ∨ vs = 1 := by omega
  rcases hsv with rfl | rfl
  · change w3ef_stateSign (T b ⟨0, by decide⟩) =
      w3ef_w2Const T b + w3ef_w2Slope T b * 1
    unfold w3ef_w2Const w3ef_w2Slope w3ef_stateSign
    rcases h0 : T b ⟨0, by decide⟩ with ⟨v0, hv0⟩
    rcases h1 : T b ⟨1, by decide⟩ with ⟨v1, hv1⟩
    have h0c : v0 = 0 ∨ v0 = 1 := by omega
    have h1c : v1 = 0 ∨ v1 = 1 := by omega
    rcases h0c with rfl | rfl <;> rcases h1c with rfl | rfl <;> rfl
  · change w3ef_stateSign (T b ⟨1, by decide⟩) =
      w3ef_w2Const T b + w3ef_w2Slope T b * (-1)
    unfold w3ef_w2Const w3ef_w2Slope w3ef_stateSign
    rcases h0 : T b ⟨0, by decide⟩ with ⟨v0, hv0⟩
    rcases h1 : T b ⟨1, by decide⟩ with ⟨v1, hv1⟩
    have h0c : v0 = 0 ∨ v0 = 1 := by omega
    have h1c : v1 = 0 ∨ v1 = 1 := by omega
    rcases h0c with rfl | rfl <;> rcases h1c with rfl | rfl <;> rfl

/-- Rank-1 factor `φ_{k, j}(b) ∈ {-1, 0, +1}` for the `k`-th CP term (`k : Fin (N + 1)`) of
    the state-sign function `Z_N(x) = (-1)^{s_N(x)}`.
    - `k = 0`: `∏_j m_j(x_j)` (scaled by `(-1)^{s_0}`).
    - `k = i + 1`: `1` on `j < i`, `c_i(x_i)` at `j = i`, and `m_j(x_j)` on `j > i`. -/
def w3ef_w2StateFactor {N : Nat} (step : Fin N → Bool → Fin 2 → Fin 2)
    (k : Fin (N + 1)) (j : Fin N) (b : Bool) : Int :=
  if k.val = 0 then w3ef_w2Slope (step j) b
  else if j.val + 1 < k.val then 1
  else if j.val + 1 = k.val then w3ef_w2Const (step j) b
  else w3ef_w2Slope (step j) b

/-- Outer sign coefficient `σ_k ∈ {-1, +1}` for the `k`-th CP term of `Z_N(x)`. -/
def w3ef_w2StateCoeff {N : Nat} (s0 : Fin 2) (k : Fin (N + 1)) : Int :=
  if k.val = 0 then w3ef_stateSign s0 else 1

theorem w3ef_w2StateFactor_abs_le_one {N : Nat} (step : Fin N → Bool → Fin 2 → Fin 2)
    (k : Fin (N + 1)) (j : Fin N) (b : Bool) :
    w3ef_abs (w3ef_w2StateFactor step k j b) ≤ 1 := by
  unfold w3ef_w2StateFactor
  split
  · exact w3ef_w2Slope_abs_le_one (step j) b
  · split
    · exact Int.le_refl 1
    · split
      · exact w3ef_w2Const_abs_le_one (step j) b
      · exact w3ef_w2Slope_abs_le_one (step j) b

theorem w3ef_w2StateCoeff_abs_le_one {N : Nat} (s0 : Fin 2) (k : Fin (N + 1)) :
    w3ef_abs (w3ef_w2StateCoeff s0 k) ≤ 1 := by
  unfold w3ef_w2StateCoeff w3ef_stateSign w3ef_abs
  split
  · rcases s0 with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> exact Int.le_refl 1
  · exact Int.le_refl 1

/-- Exact unrolling of the width-2 affine recurrence into `N + 1` rank-1 tensor products. -/
theorem w3ef_width2_stateSign_cp_decomp :
    {N : Nat} → (s0 : Fin 2) → (step : Fin N → Bool → Fin 2 → Fin 2) → (x : Fin N → Bool) →
    w3ef_stateSign (w3ef_evalState s0 step x) =
      finSum (fun k : Fin (N + 1) =>
        w3ef_w2StateCoeff s0 k * w3ef_finProd (fun j : Fin N => w3ef_w2StateFactor step k j (x j)))
  | 0, s0, _, _ => by
      simp only [w3ef_evalState, finSum, w3ef_finProd, w3ef_w2StateCoeff, Fin.val_last, ↓reduceIte]
      rw [zero_add, mul_one]
  | n + 1, s0, step, x => by
      rw [← bsnoc_eta x, w3ef_evalState_bsnoc, w3ef_width2_affine_recurrence]
      let x' : Fin n → Bool := fun i => x i.castSucc
      let step' : Fin n → Bool → Fin 2 → Fin 2 := fun i => step i.castSucc
      let bn : Bool := x (Fin.last n)
      rw [w3ef_width2_stateSign_cp_decomp s0 step' x']
      conv => rhs; unfold finSum
      have hlast_coeff : w3ef_w2StateCoeff s0 (Fin.last (n + 1)) = 1 := by
        simp [w3ef_w2StateCoeff]
      have hlast_prod :
          w3ef_finProd (fun j : Fin (n + 1) =>
            w3ef_w2StateFactor step (Fin.last (n + 1)) j (bsnoc x' bn j)) =
            w3ef_w2Const (step (Fin.last n)) bn := by
        simp only [w3ef_finProd, bsnoc_last]
        have hpre : (fun j : Fin n =>
            w3ef_w2StateFactor step (Fin.last (n + 1)) j.castSucc (bsnoc x' bn j.castSucc)) =
            (fun _ : Fin n => (1 : Int)) := by
          funext j
          unfold w3ef_w2StateFactor
          simp
        have hlt : w3ef_w2StateFactor step (Fin.last (n + 1)) (Fin.last n) bn =
            w3ef_w2Const (step (Fin.last n)) bn := by
          unfold w3ef_w2StateFactor
          simp
        rw [hpre, w3ef_finProd_ones, hlt, one_mul]
      have hcast :
          finSum (fun k : Fin (n + 1) =>
            w3ef_w2StateCoeff s0 k.castSucc *
              w3ef_finProd (fun j : Fin (n + 1) =>
                w3ef_w2StateFactor step k.castSucc j (bsnoc x' bn j))) =
          w3ef_w2Slope (step (Fin.last n)) bn *
            finSum (fun k : Fin (n + 1) =>
              w3ef_w2StateCoeff s0 k *
                w3ef_finProd (fun j : Fin n => w3ef_w2StateFactor step' k j (x' j))) := by
        rw [← finSum_mul_left]
        apply finSum_congr; intro k
        have hc : w3ef_w2StateCoeff s0 k.castSucc = w3ef_w2StateCoeff s0 k := rfl
        simp only [w3ef_finProd, bsnoc_last, bsnoc_castSucc, hc]
        have hpre : (fun j : Fin n =>
            w3ef_w2StateFactor step k.castSucc j.castSucc (x' j)) =
            (fun j : Fin n => w3ef_w2StateFactor step' k j (x' j)) := by
          funext j; rfl
        have hlast_f : w3ef_w2StateFactor step k.castSucc (Fin.last n) bn =
            w3ef_w2Slope (step (Fin.last n)) bn := by
          unfold w3ef_w2StateFactor
          by_cases hk0 : k.castSucc.val = 0
          · simp only [hk0, ↓reduceIte]
          · have hlt1 : ¬ ((Fin.last n).val + 1 < k.castSucc.val) := by
              have hklt := k.isLt; simp only [Fin.val_castSucc, Fin.val_last]; omega
            have heq1 : ¬ ((Fin.last n).val + 1 = k.castSucc.val) := by
              have hklt := k.isLt; simp only [Fin.val_castSucc, Fin.val_last]; omega
            simp only [hk0, hlt1, heq1, ↓reduceIte]
        rw [hpre, hlast_f]
        poly_ring_r
      dsimp only
      rw [hlast_coeff, hlast_prod, hcast, one_mul, add_comm]

/-- Output decomposition `bsign (out s) = c_out + m_out * (-1)^s` for width 2. -/
theorem w3ef_width2_out_cases (out : Fin 2 → Bool) :
    (∀ s : Fin 2, bsign (out s) = bsign (out ⟨0, by decide⟩)) ∨
    (∀ s : Fin 2, bsign (out s) = bsign (out ⟨0, by decide⟩) * w3ef_stateSign s) := by
  have hcase : ∀ s : Fin 2, s = ⟨0, by decide⟩ ∨ s = ⟨1, by decide⟩ := by
    intro ⟨v, hv⟩
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  cases h0 : out ⟨0, by decide⟩ <;> cases h1 : out ⟨1, by decide⟩
  · left; intro s; rcases hcase s with rfl | rfl
    · rw [h0]
    · rw [h1]
  · right; intro s; rcases hcase s with rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
  · right; intro s; rcases hcase s with rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
  · left; intro s; rcases hcase s with rfl | rfl
    · rw [h0]
    · rw [h1]

/-- **Theorem 1.1(1) (`w3ef_width2_cp_rank_le_succ`)**:
    Every width-2 ROBP `P : W3efROBP N 2` has exact integer CP-rank `≤ N + 1`:
    `(-1)^{P(x)} = ∑_{k=0}^N σ_k ∏_{j=0}^{N-1} φ_{k, j}(x_j)` with `|σ_k| ≤ 1` and `|φ_{k, j}(b)| ≤ 1`. -/
theorem w3ef_width2_cp_rank_le_succ {N : Nat} (P : W3efROBP N 2) :
    ∃ (σ : Fin (N + 1) → Int) (φ : Fin (N + 1) → Fin N → Bool → Int),
      (∀ k, w3ef_abs (σ k) ≤ 1) ∧
      (∀ k j b, w3ef_abs (φ k j b) ≤ 1) ∧
      (∀ x : Fin N → Bool,
        bsign (w3ef_eval P x) = finSum (fun k => σ k * w3ef_finProd (fun j => φ k j (x j)))) := by
  rcases w3ef_width2_out_cases P.out with hconst | hprop
  · refine ⟨fun k => if k.val = 0 then bsign (P.out ⟨0, by decide⟩) else 0,
            fun _ _ _ => 1, ?_, ?_, ?_⟩
    · intro k; dsimp only; split
      · rw [w3ef_abs_bsign]; exact Int.le_refl 1
      · exact (by decide : (0 : Int) ≤ 1)
    · intro _ _ _; exact Int.le_refl 1
    · intro x
      unfold w3ef_eval
      rw [hconst (w3ef_evalState P.init P.step x)]
      have hterm : (fun k : Fin (N + 1) =>
          (if k.val = 0 then bsign (P.out ⟨0, by decide⟩) else 0) *
            w3ef_finProd (fun _ : Fin N => (1 : Int))) =
          (fun k : Fin (N + 1) =>
            if k = ⟨0, Nat.zero_lt_succ N⟩ then bsign (P.out ⟨0, by decide⟩) else 0) := by
        funext k
        rw [w3ef_finProd_ones, mul_one]
        by_cases hk : k = ⟨0, Nat.zero_lt_succ N⟩
        · subst hk; simp
        · have hv : k.val ≠ 0 := by intro h; apply hk; ext; exact h
          simp only [hv, hk, ↓reduceIte]
      rw [hterm, finSum_single]
  · refine ⟨fun k => bsign (P.out ⟨0, by decide⟩) * w3ef_w2StateCoeff P.init k,
            w3ef_w2StateFactor P.step, ?_, ?_, ?_⟩
    · intro k
      rw [w3ef_abs_mul, w3ef_abs_bsign, one_mul]
      exact w3ef_w2StateCoeff_abs_le_one P.init k
    · intro k j b
      exact w3ef_w2StateFactor_abs_le_one P.step k j b
    · intro x
      unfold w3ef_eval
      rw [hprop (w3ef_evalState P.init P.step x),
          w3ef_width2_stateSign_cp_decomp P.init P.step x, ← finSum_mul_left]
      apply finSum_congr; intro k
      rw [mul_assoc]

private theorem w3ef_bsign_finXor_mul_finProd :
    {m : Nat} → (p : Fin m → Bool) → (q : Fin m → Int) →
    bsign (finXor p) * w3ef_finProd q = w3ef_finProd (fun i => bsign (p i) * q i)
  | 0, _, _ => by simp [finXor, w3ef_finProd, bsign]
  | k + 1, p, q => by
      simp only [finXor, w3ef_finProd, w3ef_bsign_xor]
      rw [← w3ef_bsign_finXor_mul_finProd (fun i : Fin k => p i.castSucc) (fun i : Fin k => q i.castSucc)]
      poly_ring_r

/-- The unnormalized Walsh transform of any rank-1 tensor product factorizes completely. -/
theorem w3ef_walshUnnorm_rank1 {N : Nat} (ψ : Fin N → Bool → Int) (α : Fin N → Bool) :
    w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => ψ j (x j))) α =
      w3ef_finProd (fun j => ψ j false + bsign (α j) * ψ j true) := by
  unfold w3ef_walshUnnorm
  have hfac : (fun x : Fin N → Bool =>
      bsign (bitVecDot x α) * w3ef_finProd (fun j => ψ j (x j))) =
      (fun x : Fin N → Bool =>
        w3ef_finProd (fun j => bsign (x j && α j) * ψ j (x j))) := by
    funext x
    exact w3ef_bsign_finXor_mul_finProd (fun j => x j && α j) (fun j => ψ j (x j))
  rw [hfac, w3ef_cubeSum_finProd (fun j b => bsign (b && α j) * ψ j b)]
  apply w3ef_finProd_congr; intro j
  simp [bsign]

/-- Every rank-1 tensor product with `|ψ j b| ≤ 1` has scaled Fourier `L_1`-norm `≤ 2^N`. -/
theorem w3ef_fourierL1Scaled_rank1_le {N : Nat} (ψ : Fin N → Bool → Int)
    (hψ : ∀ j b, w3ef_abs (ψ j b) ≤ 1) :
    w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => ψ j (x j))) ≤ ((2 ^ N : Nat) : Int) := by
  unfold w3ef_fourierL1Scaled
  have h1 : (fun α : Fin N → Bool =>
      w3ef_abs (w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => ψ j (x j))) α)) =
      (fun α : Fin N → Bool =>
        w3ef_finProd (fun j => w3ef_abs (ψ j false + bsign (α j) * ψ j true))) := by
    funext α
    rw [w3ef_walshUnnorm_rank1, w3ef_finProd_abs]
  rw [h1, w3ef_cubeSum_finProd (fun j b => w3ef_abs (ψ j false + bsign b * ψ j true))]
  have h2 : w3ef_finProd (fun j : Fin N =>
      w3ef_abs (ψ j false + bsign false * ψ j true) +
      w3ef_abs (ψ j false + bsign true * ψ j true)) ≤
      w3ef_finProd (fun _ : Fin N => (2 : Int)) := by
    apply w3ef_finProd_le_finProd
    · intro j
      have ha := w3ef_abs_nonneg (ψ j false + bsign false * ψ j true)
      have hb := w3ef_abs_nonneg (ψ j false + bsign true * ψ j true)
      omega
    · intro j
      have h0 := hψ j false
      have h1' := hψ j true
      have heq0 : ψ j false + bsign false * ψ j true = ψ j false + ψ j true := by
        simp [bsign]
      have heq1 : ψ j false + bsign true * ψ j true = ψ j false - ψ j true := by
        simp [bsign]; omega
      rw [heq0, heq1, w3ef_abs_add_plus_abs_sub]
      omega
  rw [w3ef_finProd_const_two] at h2
  have hpow : ∀ m : Nat, (2 : Int) ^ m = ((2 ^ m : Nat) : Int) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => rw [Int.pow_succ, ih, Nat.pow_succ]; omega
  rw [← hpow N]
  exact h2

/-- **Theorem 1.1(3) (`w3ef_width2_fourier_l1_le_succ`)**:
    Every width-2 ROBP `P` on `N` bits satisfies `∑_α |W_P(α)| ≤ (N + 1) · 2^N`,
    i.e., `‖(-1)^P̂‖_1 ≤ N + 1`. -/
theorem w3ef_width2_fourier_l1_le_succ {N : Nat} (P : W3efROBP N 2) :
    w3ef_fourierL1Scaled (fun x => bsign (w3ef_eval P x)) ≤
      ((N + 1 : Nat) : Int) * ((2 ^ N : Nat) : Int) := by
  obtain ⟨σ, φ, hσ, hφ, hdecomp⟩ := w3ef_width2_cp_rank_le_succ P
  have hwalsh : ∀ α : Fin N → Bool,
      w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α =
        finSum (fun k : Fin (N + 1) =>
          σ k * w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => φ k j (x j))) α) := by
    intro α
    unfold w3ef_walshUnnorm
    have hpt : (fun x : Fin N → Bool => bsign (bitVecDot x α) * bsign (w3ef_eval P x)) =
        (fun x : Fin N → Bool => finSum (fun k : Fin (N + 1) =>
          σ k * (bsign (bitVecDot x α) * w3ef_finProd (fun j => φ k j (x j))))) := by
      funext x
      rw [hdecomp x, ← finSum_mul_left]
      apply finSum_congr; intro k; poly_ring_r
    rw [hpt, w3ef_cubeSum_finSum_comm]
    apply finSum_congr; intro k
    rw [cubeSum_mul_left]
  calc w3ef_fourierL1Scaled (fun x => bsign (w3ef_eval P x))
      = cubeSum (fun α => w3ef_abs (finSum (fun k : Fin (N + 1) =>
          σ k * w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => φ k j (x j))) α))) := by
        unfold w3ef_fourierL1Scaled
        apply w3ef_cubeSum_congr; intro α; rw [hwalsh α]
    _ ≤ cubeSum (fun α => finSum (fun k : Fin (N + 1) =>
          w3ef_abs (σ k * w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => φ k j (x j))) α))) := by
        apply w3ef_cubeSum_le_cubeSum; intro α
        exact w3ef_abs_finSum_le _
    _ = finSum (fun k : Fin (N + 1) =>
          w3ef_abs (σ k) * w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => φ k j (x j)))) := by
        rw [w3ef_cubeSum_finSum_comm]
        apply finSum_congr; intro k
        unfold w3ef_fourierL1Scaled
        rw [← cubeSum_mul_left]
        apply w3ef_cubeSum_congr; intro α
        exact w3ef_abs_mul _ _
    _ ≤ finSum (fun _ : Fin (N + 1) => ((2 ^ N : Nat) : Int)) := by
        apply w3ef_finSum_le_finSum; intro k
        have h1 := hσ k
        have h2 := w3ef_fourierL1Scaled_rank1_le (φ k) (hφ k)
        have h3 : 0 ≤ w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => φ k j (x j))) := by
          unfold w3ef_fourierL1Scaled
          have hz : cubeSum (fun _ : Fin N → Bool => (0 : Int)) = 0 := w3ef_cubeSum_zero
          rw [← hz]
          exact w3ef_cubeSum_le_cubeSum (fun α => w3ef_abs_nonneg _)
        calc w3ef_abs (σ k) * w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => φ k j (x j)))
            ≤ 1 * w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => φ k j (x j))) :=
              Int.mul_le_mul_of_nonneg_right h1 h3
          _ = w3ef_fourierL1Scaled (fun x => w3ef_finProd (fun j => φ k j (x j))) := one_mul _
          _ ≤ ((2 ^ N : Nat) : Int) := h2
    _ = ((N + 1 : Nat) : Int) * ((2 ^ N : Nat) : Int) := w3ef_finSum_const _

/-- **Theorem 1.1(3) Corollary (`w3ef_width2_forrelation_bound`)**:
    For every width-2 ROBP `P` and every Boolean function `g : (Fin N → Bool) → Bool` whatsoever,
    `|S(P, g)| ≤ (N + 1) · 2^N` (equivalently `|Φ(P, g)| ≤ (N + 1) · 2^{-N/2}`). -/
theorem w3ef_width2_forrelation_bound {N : Nat} (P : W3efROBP N 2) (g : (Fin N → Bool) → Bool) :
    w3ef_abs (w3ef_forrSum (w3ef_eval P) g) ≤ ((N + 1 : Nat) : Int) * ((2 ^ N : Nat) : Int) :=
  Int.le_trans (w3ef_forrSum_le_fourierL1 (w3ef_eval P) g) (w3ef_width2_fourier_l1_le_succ P)

/-- Transfer-vector propagation of a rank-1 weight vector `w : Fin N → Bool → Int` through a
    width-`w_g` ROBP `Q` in `Q`'s own variable order (`O(N w_g)` integer operations). -/
def w3ef_weightedROBPVec : {N w : Nat} → (Fin w → Int) → (Fin N → Bool → Fin w → Fin w) →
    (Fin N → Bool → Int) → Fin w → Int
  | 0, _, v, _, _ => v
  | n + 1, _, v, step, wt =>
      let prev := w3ef_weightedROBPVec v (fun i => step i.castSucc) (fun i => wt i.castSucc)
      fun s => finSum (fun t =>
        (if step (Fin.last n) false t = s then wt (Fin.last n) false * prev t else 0) +
        (if step (Fin.last n) true t = s then wt (Fin.last n) true * prev t else 0))

/-- Exact `O(N w_g)` transfer-vector contraction identity:
    `∑_z (-1)^{Q(z)} ∏_r wt_r(z_r) = ⟨w3ef_weightedROBPVec e_{init} step wt, (-1)^{Q.out}⟩`. -/
theorem w3ef_weightedROBPVec_dot_eq :
    {N w : Nat} → (s0 : Fin w) → (step : Fin N → Bool → Fin w → Fin w) →
    (wt : Fin N → Bool → Int) → (outVal : Fin w → Int) →
    cubeSum (fun z : Fin N → Bool =>
      outVal (w3ef_evalState s0 step z) * w3ef_finProd (fun r => wt r (z r))) =
    finSum (fun s : Fin w =>
      w3ef_weightedROBPVec (fun s' => if s' = s0 then 1 else 0) step wt s * outVal s)
  | 0, w, s0, _, _, outVal => by
      simp only [cubeSum, w3ef_evalState, w3ef_finProd, mul_one, w3ef_weightedROBPVec]
      have h : (fun s : Fin w => (if s = s0 then (1 : Int) else 0) * outVal s) =
          (fun s : Fin w => if s = s0 then outVal s0 else 0) := by
        funext s; split
        · rename_i hs; subst hs; simp
        · simp
      rw [h, finSum_single]
  | n + 1, w, s0, step, wt, outVal => by
      simp only [cubeSum, w3ef_weightedROBPVec]
      let step' := fun i : Fin n => step i.castSucc
      let wt' := fun i : Fin n => wt i.castSucc
      let prev := w3ef_weightedROBPVec (fun s' => if s' = s0 then 1 else 0) step' wt'
      have hsplit : ∀ b : Bool,
          cubeSum (fun z : Fin n → Bool =>
            outVal (w3ef_evalState s0 step (bsnoc z b)) *
              w3ef_finProd (fun r : Fin (n + 1) => wt r (bsnoc z b r))) =
          finSum (fun t : Fin w => prev t * (wt (Fin.last n) b * outVal (step (Fin.last n) b t))) := by
        intro b
        have h1 : (fun z : Fin n → Bool =>
            outVal (w3ef_evalState s0 step (bsnoc z b)) *
              w3ef_finProd (fun r : Fin (n + 1) => wt r (bsnoc z b r))) =
            (fun z : Fin n → Bool =>
              (wt (Fin.last n) b * outVal (step (Fin.last n) b (w3ef_evalState s0 step' z))) *
                w3ef_finProd (fun r : Fin n => wt' r (z r))) := by
          funext z
          rw [w3ef_evalState_bsnoc]
          simp only [w3ef_finProd, bsnoc_last, bsnoc_castSucc]
          dsimp [step', wt']
          poly_ring_r
        rw [h1, w3ef_weightedROBPVec_dot_eq s0 step' wt'
          (fun t => wt (Fin.last n) b * outVal (step (Fin.last n) b t))]
      rw [hsplit false, hsplit true, ← finSum_add]
      have hrhs : finSum (fun s : Fin w =>
          finSum (fun t : Fin w =>
            (if step (Fin.last n) false t = s then wt (Fin.last n) false * prev t else 0) +
            (if step (Fin.last n) true t = s then wt (Fin.last n) true * prev t else 0)) * outVal s) =
          finSum (fun t : Fin w =>
            finSum (fun s : Fin w =>
              ((if step (Fin.last n) false t = s then wt (Fin.last n) false * prev t else 0) +
               (if step (Fin.last n) true t = s then wt (Fin.last n) true * prev t else 0)) * outVal s)) := by
        rw [← finSum_comm]
        apply finSum_congr; intro s
        rw [← finSum_mul_right]
      rw [hrhs]
      apply finSum_congr; intro t
      have hdist : (fun s : Fin w =>
          ((if step (Fin.last n) false t = s then wt (Fin.last n) false * prev t else 0) +
           (if step (Fin.last n) true t = s then wt (Fin.last n) true * prev t else 0)) * outVal s) =
          (fun s : Fin w =>
            (if step (Fin.last n) false t = s then wt (Fin.last n) false * prev t * outVal (step (Fin.last n) false t) else 0) +
            (if step (Fin.last n) true t = s then wt (Fin.last n) true * prev t * outVal (step (Fin.last n) true t) else 0)) := by
        funext s
        rw [right_distrib]
        congr 1
        · split
          · rename_i hs; rw [hs]
          · rw [zero_mul]
        · split
          · rename_i hs; rw [hs]
          · rw [zero_mul]
      rw [hdist, finSum_add, finSum_single_right, finSum_single_right]
      poly_ring_r

private def w3ef_swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem w3ef_swapFin_involutive {n : Nat} (a b x : Fin n) :
    w3ef_swapFin a b (w3ef_swapFin a b x) = x := by
  unfold w3ef_swapFin
  by_cases hxa : x = a
  · subst hxa
    by_cases hab : x = b <;> simp [hab, Ne.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

private theorem w3ef_finProd_replace_mul {R : Type} [CommRingOps R] :
    {n : Nat} → (f : Fin n → R) → (k : Fin n) → (c d : R) →
    w3ef_finProd (fun i => if i = k then c else f i) * d =
    w3ef_finProd (fun i => if i = k then d else f i) * c
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, c, d => by
      simp only [w3ef_finProd]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = Fin.last n then c else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := by
          funext i; simp [Fin.castSucc_ne_last i]
        have h2 : (fun i : Fin n => if i.castSucc = Fin.last n then d else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := by
          funext i; simp [Fin.castSucc_ne_last i]
        rw [h1, h2]
        poly_ring_r
      · simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = j.castSucc then c else f i.castSucc) =
            (fun i : Fin n => if i = j then c else f i.castSucc) := by
          funext i; simp [Fin.castSucc_inj]
        have h2 : (fun i : Fin n => if i.castSucc = j.castSucc then d else f i.castSucc) =
            (fun i : Fin n => if i = j then d else f i.castSucc) := by
          funext i; simp [Fin.castSucc_inj]
        rw [h1, h2]
        have ih := w3ef_finProd_replace_mul (fun i : Fin n => f i.castSucc) j c d
        calc (w3ef_finProd (fun i => if i = j then c else f i.castSucc) * f (Fin.last n)) * d
            = (w3ef_finProd (fun i => if i = j then c else f i.castSucc) * d) * f (Fin.last n) := by
              poly_ring_r
          _ = (w3ef_finProd (fun i => if i = j then d else f i.castSucc) * c) * f (Fin.last n) := by
              rw [ih]
          _ = (w3ef_finProd (fun i => if i = j then d else f i.castSucc) * f (Fin.last n)) * c := by
              poly_ring_r

private theorem w3ef_finProd_swap_last {R : Type} [CommRingOps R] {n : Nat}
    (f : Fin (n + 1) → R) (p : Fin (n + 1)) :
    w3ef_finProd (fun i => f (w3ef_swapFin p (Fin.last n) i)) = w3ef_finProd f := by
  refine Fin.lastCases ?_ (fun j => ?_) p
  · apply w3ef_finProd_congr; intro i
    unfold w3ef_swapFin
    by_cases h : i = Fin.last n
    · subst h; simp
    · simp [h]
  · simp only [w3ef_finProd]
    have hlast : w3ef_swapFin j.castSucc (Fin.last n) (Fin.last n) = j.castSucc := by
      unfold w3ef_swapFin
      simp [(Fin.castSucc_ne_last j).symm]
    have hpre : (fun i : Fin n => f (w3ef_swapFin j.castSucc (Fin.last n) i.castSucc)) =
        (fun i : Fin n => if i = j then f (Fin.last n) else f i.castSucc) := by
      funext i
      unfold w3ef_swapFin
      by_cases hij : i = j
      · subst hij; simp
      · have hne1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp [hij, hne1, Fin.castSucc_ne_last i]
    rw [hlast, hpre]
    have hrep := w3ef_finProd_replace_mul (fun i : Fin n => f i.castSucc) j (f (Fin.last n)) (f j.castSucc)
    have hsame : (fun i : Fin n => if i = j then f j.castSucc else f i.castSucc) =
        (fun i : Fin n => f i.castSucc) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsame] at hrep
    exact hrep

/-- Bijection invariance of `w3ef_finProd` over any `CommRingOps R` (`Classical.choice`-free). -/
theorem w3ef_finProd_bijection {R : Type} [CommRingOps R] :
    {N : Nat} → (π πInv : Fin N → Fin N) →
    (∀ i, πInv (π i) = i) → (∀ j, π (πInv j) = j) →
    (a : Fin N → R) →
    w3ef_finProd (fun r => a (π r)) = w3ef_finProd a
  | 0, _, _, _, _, _ => rfl
  | n + 1, π, πInv, hleft, hright, a => by
      let p : Fin (n + 1) := π (Fin.last n)
      let σ : Fin (n + 1) → Fin (n + 1) := w3ef_swapFin p (Fin.last n)
      let π1 : Fin (n + 1) → Fin (n + 1) := fun i => σ (π i)
      let π1Inv : Fin (n + 1) → Fin (n + 1) := fun j => πInv (σ j)
      have hπ1_last : π1 (Fin.last n) = Fin.last n := by
        dsimp [π1, σ, p, w3ef_swapFin]; simp
      have hπ1_left : ∀ i, π1Inv (π1 i) = i := by
        intro i; dsimp [π1, π1Inv, σ]; rw [w3ef_swapFin_involutive, hleft]
      have hπ1_right : ∀ j, π1 (π1Inv j) = j := by
        intro j; dsimp [π1, π1Inv, σ]; rw [hright, w3ef_swapFin_involutive]
      have hπ1_lt : ∀ i : Fin n, (π1 i.castSucc).val < n := by
        intro i
        have hne : π1 i.castSucc ≠ Fin.last n := by
          intro h
          have h1 := congrArg π1Inv h
          rw [hπ1_left, ← hπ1_last, hπ1_left] at h1
          exact Fin.castSucc_ne_last i h1
        have hlt := (π1 i.castSucc).isLt
        have hne_val : (π1 i.castSucc).val ≠ n := by
          intro hv; apply hne; ext; exact hv
        omega
      have hπ1Inv_lt : ∀ j : Fin n, (π1Inv j.castSucc).val < n := by
        intro j
        have hne : π1Inv j.castSucc ≠ Fin.last n := by
          intro h
          have h1 := congrArg π1 h
          rw [hπ1_right, hπ1_last] at h1
          exact Fin.castSucc_ne_last j h1
        have hlt := (π1Inv j.castSucc).isLt
        have hne_val : (π1Inv j.castSucc).val ≠ n := by
          intro hv; apply hne; ext; exact hv
        omega
      let ρ : Fin n → Fin n := fun i => ⟨(π1 i.castSucc).val, hπ1_lt i⟩
      let ρInv : Fin n → Fin n := fun j => ⟨(π1Inv j.castSucc).val, hπ1Inv_lt j⟩
      have hρ_cast : ∀ i : Fin n, (ρ i).castSucc = π1 i.castSucc := by
        intro i; ext; rfl
      have hρInv_cast : ∀ j : Fin n, (ρInv j).castSucc = π1Inv j.castSucc := by
        intro j; ext; rfl
      have hρ_left : ∀ i, ρInv (ρ i) = i := by
        intro i; apply Fin.castSucc_inj.mp
        rw [hρInv_cast, hρ_cast, hπ1_left]
      have hρ_right : ∀ j, ρ (ρInv j) = j := by
        intro j; apply Fin.castSucc_inj.mp
        rw [hρ_cast, hρInv_cast, hπ1_right]
      let b : Fin (n + 1) → R := fun j => a (σ j)
      have ha_eq : (fun r : Fin (n + 1) => a (π r)) = (fun r : Fin (n + 1) => b (π1 r)) := by
        funext r; dsimp [b, π1, σ]; rw [w3ef_swapFin_involutive]
      rw [ha_eq]
      simp only [w3ef_finProd, hπ1_last]
      have hpre : (fun r : Fin n => b (π1 r.castSucc)) = (fun r : Fin n => b (ρ r).castSucc) := by
        funext r; rw [hρ_cast]
      rw [hpre, w3ef_finProd_bijection ρ ρInv hρ_left hρ_right (fun j : Fin n => b j.castSucc)]
      change w3ef_finProd b = w3ef_finProd a
      exact w3ef_finProd_swap_last a p

/-- **Theorem 1.1(2) (`w3ef_rank1_permuted_forr_eq`)**:
    Under any wire permutation `π` (with inverse `πInv`), the `2`-Forrelation of a rank-1 tensor
    product `∏_j ψ_j(x_j)` against `g ∘ π` (for any width-`w_g` ROBP `Q`) collapses to a single
    `O(N w_g)` transfer-vector inner product in `Q`'s own variable order. -/
theorem w3ef_rank1_permuted_forr_eq {N w : Nat}
    (ψ : Fin N → Bool → Int) (Q : W3efROBP N w)
    (π πInv : Fin N → Fin N)
    (hleft : ∀ i, πInv (π i) = i) (hright : ∀ j, π (πInv j) = j) :
    cubeSum (fun y : Fin N → Bool =>
      w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => ψ j (x j))) y *
        bsign (w3ef_eval Q (fun r => y (π r)))) =
    finSum (fun s : Fin w =>
      w3ef_weightedROBPVec (fun s' => if s' = Q.init then 1 else 0) Q.step
        (fun r b => ψ (π r) false + bsign b * ψ (π r) true) s * bsign (Q.out s)) := by
  have hrew : (fun y : Fin N → Bool =>
      w3ef_walshUnnorm (fun x => w3ef_finProd (fun j => ψ j (x j))) y *
        bsign (w3ef_eval Q (fun r => y (π r)))) =
      (fun y : Fin N → Bool =>
        (fun z : Fin N → Bool =>
          bsign (w3ef_eval Q z) *
            w3ef_finProd (fun r => ψ (π r) false + bsign (z r) * ψ (π r) true))
          (fun r => y (π r))) := by
    funext y
    rw [w3ef_walshUnnorm_rank1, mul_comm]
    congr 1
    exact (w3ef_finProd_bijection π πInv hleft hright
      (fun j => ψ j false + bsign (y j) * ψ j true)).symm
  rw [hrew]
  have hbij := cubeSum_bijection (R := Int)
    (fun (y : Fin N → Bool) (r : Fin N) => y (π r))
    (fun (z : Fin N → Bool) (j : Fin N) => z (πInv j))
    (fun y => funext (fun j => by change y (π (πInv j)) = y j; rw [hright]))
    (fun z => funext (fun r => by change z (πInv (π r)) = z r; rw [hleft]))
    (fun z => bsign (w3ef_eval Q z) *
      w3ef_finProd (fun r => ψ (π r) false + bsign (z r) * ψ (π r) true))
  rw [hbij]
  exact w3ef_weightedROBPVec_dot_eq Q.init Q.step
    (fun r b => ψ (π r) false + bsign b * ψ (π r) true) (fun s => bsign (Q.out s))

/-! ### Section 2: Part 2 — Width-`(3, 3)` Read-Once CNF `× V_copy^⊥` Exact `#SAT` / `GapP` Identity (`Theorem 1.2`) -/

private theorem w3ef_finXor_replace_xor :
    {n : Nat} → (f : Fin n → Bool) → (k : Fin n) → (c d : Bool) →
    xor (finXor (fun i => if i = k then c else f i)) d =
    xor (finXor (fun i => if i = k then d else f i)) c
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, c, d => by
      simp only [finXor]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = Fin.last n then c else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := by
          funext i; simp [Fin.castSucc_ne_last i]
        have h2 : (fun i : Fin n => if i.castSucc = Fin.last n then d else f i.castSucc) =
            (fun i : Fin n => f i.castSucc) := by
          funext i; simp [Fin.castSucc_ne_last i]
        rw [h1, h2]
        cases finXor (fun i : Fin n => f i.castSucc) <;> cases c <;> cases d <;> rfl
      · simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte]
        have h1 : (fun i : Fin n => if i.castSucc = j.castSucc then c else f i.castSucc) =
            (fun i : Fin n => if i = j then c else f i.castSucc) := by
          funext i; simp [Fin.castSucc_inj]
        have h2 : (fun i : Fin n => if i.castSucc = j.castSucc then d else f i.castSucc) =
            (fun i : Fin n => if i = j then d else f i.castSucc) := by
          funext i; simp [Fin.castSucc_inj]
        rw [h1, h2]
        have ih := w3ef_finXor_replace_xor (fun i : Fin n => f i.castSucc) j c d
        have hswap : ∀ a b e : Bool, xor (xor a b) e = xor (xor a e) b := by
          intro a b e; cases a <;> cases b <;> cases e <;> rfl
        rw [hswap _ (f (Fin.last n)) d, ih, hswap _ c (f (Fin.last n))]

private theorem w3ef_finXor_swap_last {n : Nat} (f : Fin (n + 1) → Bool) (p : Fin (n + 1)) :
    finXor (fun i => f (w3ef_swapFin p (Fin.last n) i)) = finXor f := by
  refine Fin.lastCases ?_ (fun j => ?_) p
  · apply finXor_congr; intro i
    unfold w3ef_swapFin
    by_cases h : i = Fin.last n
    · subst h; simp
    · simp [h]
  · simp only [finXor]
    have hlast : w3ef_swapFin j.castSucc (Fin.last n) (Fin.last n) = j.castSucc := by
      unfold w3ef_swapFin; simp [(Fin.castSucc_ne_last j).symm]
    have hpre : (fun i : Fin n => f (w3ef_swapFin j.castSucc (Fin.last n) i.castSucc)) =
        (fun i : Fin n => if i = j then f (Fin.last n) else f i.castSucc) := by
      funext i
      unfold w3ef_swapFin
      by_cases hij : i = j
      · subst hij; simp
      · have hne1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
        simp [hij, hne1, Fin.castSucc_ne_last i]
    rw [hlast, hpre]
    have hrep := w3ef_finXor_replace_xor (fun i : Fin n => f i.castSucc) j (f (Fin.last n)) (f j.castSucc)
    have hsame : (fun i : Fin n => if i = j then f j.castSucc else f i.castSucc) =
        (fun i : Fin n => f i.castSucc) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hsame] at hrep
    exact hrep

/-- Bijection invariance of `finXor` (`Classical.choice`-free). -/
theorem w3ef_finXor_bijection :
    {N : Nat} → (π πInv : Fin N → Fin N) →
    (∀ i, πInv (π i) = i) → (∀ j, π (πInv j) = j) →
    (a : Fin N → Bool) →
    finXor (fun r => a (π r)) = finXor a
  | 0, _, _, _, _, _ => rfl
  | n + 1, π, πInv, hleft, hright, a => by
      let p : Fin (n + 1) := π (Fin.last n)
      let σ : Fin (n + 1) → Fin (n + 1) := w3ef_swapFin p (Fin.last n)
      let π1 : Fin (n + 1) → Fin (n + 1) := fun i => σ (π i)
      let π1Inv : Fin (n + 1) → Fin (n + 1) := fun j => πInv (σ j)
      have hπ1_last : π1 (Fin.last n) = Fin.last n := by
        dsimp [π1, σ, p, w3ef_swapFin]; simp
      have hπ1_left : ∀ i, π1Inv (π1 i) = i := by
        intro i; dsimp [π1, π1Inv, σ]; rw [w3ef_swapFin_involutive, hleft]
      have hπ1_right : ∀ j, π1 (π1Inv j) = j := by
        intro j; dsimp [π1, π1Inv, σ]; rw [hright, w3ef_swapFin_involutive]
      have hπ1_lt : ∀ i : Fin n, (π1 i.castSucc).val < n := by
        intro i
        have hne : π1 i.castSucc ≠ Fin.last n := by
          intro h
          have h1 := congrArg π1Inv h
          rw [hπ1_left, ← hπ1_last, hπ1_left] at h1
          exact Fin.castSucc_ne_last i h1
        have hlt := (π1 i.castSucc).isLt
        have hne_val : (π1 i.castSucc).val ≠ n := by intro hv; apply hne; ext; exact hv
        omega
      have hπ1Inv_lt : ∀ j : Fin n, (π1Inv j.castSucc).val < n := by
        intro j
        have hne : π1Inv j.castSucc ≠ Fin.last n := by
          intro h
          have h1 := congrArg π1 h
          rw [hπ1_right, hπ1_last] at h1
          exact Fin.castSucc_ne_last j h1
        have hlt := (π1Inv j.castSucc).isLt
        have hne_val : (π1Inv j.castSucc).val ≠ n := by intro hv; apply hne; ext; exact hv
        omega
      let ρ : Fin n → Fin n := fun i => ⟨(π1 i.castSucc).val, hπ1_lt i⟩
      let ρInv : Fin n → Fin n := fun j => ⟨(π1Inv j.castSucc).val, hπ1Inv_lt j⟩
      have hρ_cast : ∀ i : Fin n, (ρ i).castSucc = π1 i.castSucc := by intro i; ext; rfl
      have hρInv_cast : ∀ j : Fin n, (ρInv j).castSucc = π1Inv j.castSucc := by intro j; ext; rfl
      have hρ_left : ∀ i, ρInv (ρ i) = i := by
        intro i; apply Fin.castSucc_inj.mp; rw [hρInv_cast, hρ_cast, hπ1_left]
      have hρ_right : ∀ j, ρ (ρInv j) = j := by
        intro j; apply Fin.castSucc_inj.mp; rw [hρ_cast, hρInv_cast, hπ1_right]
      let b : Fin (n + 1) → Bool := fun j => a (σ j)
      have ha_eq : (fun r : Fin (n + 1) => a (π r)) = (fun r : Fin (n + 1) => b (π1 r)) := by
        funext r; dsimp [b, π1, σ]; rw [w3ef_swapFin_involutive]
      rw [ha_eq]
      simp only [finXor, hπ1_last]
      have hpre : (fun r : Fin n => b (π1 r.castSucc)) = (fun r : Fin n => b (ρ r).castSucc) := by
        funext r; rw [hρ_cast]
      rw [hpre, w3ef_finXor_bijection ρ ρInv hρ_left hρ_right (fun j : Fin n => b j.castSucc)]
      change finXor b = finXor a
      exact w3ef_finXor_swap_last a p

/-- Explicit width-3 ROBP computing an arbitrary read-once CNF in clause order.
    States: `0` = alive (current clause unsat), `1` = alive (current clause sat), `2` = dead.
    Literal `i` is positive when `negOf i = false` and negated when `negOf i = true`. -/
def w3ef_cnfStep {N : Nat} (negOf isClauseEnd : Fin N → Bool)
    (i : Fin N) (b : Bool) (s : Fin 3) : Fin 3 :=
  let litSat := b != negOf i
  if isClauseEnd i then
    match s.val with
    | 0 => if litSat then ⟨0, by decide⟩ else ⟨2, by decide⟩
    | 1 => ⟨0, by decide⟩
    | _ => ⟨2, by decide⟩
  else
    match s.val with
    | 0 => if litSat then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩

def w3ef_cnfROBP {N : Nat} (negOf isClauseEnd : Fin N → Bool) : W3efROBP N 3 where
  init := ⟨0, by decide⟩
  step := w3ef_cnfStep negOf isClauseEnd
  out := fun s => decide (s.val = 0)

/-- Every closed clause (ending at an index `e` with `isClauseEnd e = true`) has a satisfied literal. -/
def w3ef_allClosedClausesSat {N : Nat} (negOf isClauseEnd : Fin N → Bool)
    (x : Fin N → Bool) : Prop :=
  ∀ e : Fin N, isClauseEnd e = true →
    ∃ j : Fin N, j.val ≤ e.val ∧
      (∀ k : Fin N, j.val ≤ k.val → k.val < e.val → isClauseEnd k = false) ∧
      (x j != negOf j) = true

/-- The trailing open clause (after the last `isClauseEnd = true`) contains a satisfied literal. -/
def w3ef_openClauseSat {N : Nat} (negOf isClauseEnd : Fin N → Bool)
    (x : Fin N → Bool) : Prop :=
  ∃ j : Fin N, (∀ k : Fin N, j.val ≤ k.val → isClauseEnd k = false) ∧ (x j != negOf j) = true

/-- Exact 3-state invariant of `w3ef_cnfROBP` across all prefixes `N`. -/
theorem w3ef_cnfROBP_state_spec :
    {N : Nat} → (negOf isClauseEnd : Fin N → Bool) → (x : Fin N → Bool) →
    let s := w3ef_evalState ⟨0, by decide⟩ (w3ef_cnfStep negOf isClauseEnd) x
    (s.val = 0 ↔ w3ef_allClosedClausesSat negOf isClauseEnd x ∧ ¬ w3ef_openClauseSat negOf isClauseEnd x) ∧
    (s.val = 1 ↔ w3ef_allClosedClausesSat negOf isClauseEnd x ∧ w3ef_openClauseSat negOf isClauseEnd x) ∧
    (s.val = 2 ↔ ¬ w3ef_allClosedClausesSat negOf isClauseEnd x)
  | 0, negOf, isClauseEnd, x => by
      dsimp only [w3ef_evalState]
      have hclosed : w3ef_allClosedClausesSat negOf isClauseEnd x := fun e => e.elim0
      have hopen : ¬ w3ef_openClauseSat negOf isClauseEnd x := fun ⟨j, _⟩ => j.elim0
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨fun _ => ⟨hclosed, hopen⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, ho⟩ => absurd ho hopen⟩
      · exact ⟨fun h => absurd h (by decide), fun hn => absurd hclosed hn⟩
  | n + 1, negOf, isClauseEnd, x => by
      let neg' : Fin n → Bool := fun i => negOf i.castSucc
      let end' : Fin n → Bool := fun i => isClauseEnd i.castSucc
      let x' : Fin n → Bool := fun i => x i.castSucc
      let sPrev := w3ef_evalState ⟨0, by decide⟩ (w3ef_cnfStep neg' end') x'
      have ih := w3ef_cnfROBP_state_spec neg' end' x'
      have hstep : w3ef_evalState ⟨0, by decide⟩ (w3ef_cnfStep negOf isClauseEnd) x =
          w3ef_cnfStep negOf isClauseEnd (Fin.last n) (x (Fin.last n)) sPrev := rfl
      have hsv : sPrev.val = 0 ∨ sPrev.val = 1 ∨ sPrev.val = 2 := by
        have := sPrev.isLt; omega
      cases hend : isClauseEnd (Fin.last n) with
      | false =>
          have hall_iff : w3ef_allClosedClausesSat negOf isClauseEnd x ↔
              w3ef_allClosedClausesSat neg' end' x' := by
            constructor
            · intro h e he
              obtain ⟨j, hjle, hmid, hsat⟩ := h e.castSucc he
              have hjlt : j.val < n := Nat.lt_of_le_of_lt hjle e.isLt
              refine ⟨⟨j.val, hjlt⟩, hjle, ?_, hsat⟩
              intro k hk1 hk2
              exact hmid k.castSucc hk1 hk2
            · intro h e he
              refine Fin.lastCases (fun he' => absurd (hend.symm.trans he') (by decide)) (fun e' he' => ?_) e he
              obtain ⟨j, hjle, hmid, hsat⟩ := h e' he'
              refine ⟨j.castSucc, hjle, ?_, hsat⟩
              intro k hk1 hk2
              have hklt : k.val < n := Nat.lt_trans hk2 e'.isLt
              exact hmid ⟨k.val, hklt⟩ hk1 hk2
          have hopen_iff : w3ef_openClauseSat negOf isClauseEnd x ↔
              (w3ef_openClauseSat neg' end' x' ∨ (x (Fin.last n) != negOf (Fin.last n)) = true) := by
            constructor
            · rintro ⟨j, hall, hsat⟩
              refine Fin.lastCases (fun _ hsat' => Or.inr hsat') (fun j' hall' hsat' => Or.inl ?_) j hall hsat
              refine ⟨j', ?_, hsat'⟩
              intro k hk
              exact hall' k.castSucc hk
            · rintro (⟨j', hall', hsat'⟩ | hsat)
              · refine ⟨j'.castSucc, ?_, hsat'⟩
                intro k hk
                refine Fin.lastCases (fun _ => hend) (fun k' hk' => hall' k' hk') k hk
              · refine ⟨Fin.last n, ?_, hsat⟩
                intro k hk
                have hk_eq : k = Fin.last n := by
                  ext; have := k.isLt; simp only [Fin.val_last] at hk ⊢; omega
                rw [hk_eq]; exact hend
          dsimp only
          rw [hstep]; unfold w3ef_cnfStep
          simp only [hend, Bool.false_eq_true, ↓reduceIte]
          rcases hsv with h0 | h1 | h2
          · have hA := ih.1.mp h0
            rw [h0]
            cases hlit : (x (Fin.last n) != negOf (Fin.last n)) with
            | false =>
                have hno : ¬ w3ef_openClauseSat negOf isClauseEnd x := by
                  intro ho; rcases hopen_iff.mp ho with h' | h'
                  · exact hA.2 h'
                  · rw [hlit] at h'; exact Bool.noConfusion h'
                refine ⟨⟨fun _ => ⟨hall_iff.mpr hA.1, hno⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, ho⟩ => absurd ho hno⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
            | true =>
                have hyes : w3ef_openClauseSat negOf isClauseEnd x := hopen_iff.mpr (Or.inr hlit)
                refine ⟨⟨fun h => by simp at h, fun ⟨_, hno⟩ => absurd hyes hno⟩,
                        ⟨fun _ => ⟨hall_iff.mpr hA.1, hyes⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
          · have hA := ih.2.1.mp h1
            rw [h1]
            have hyes : w3ef_openClauseSat negOf isClauseEnd x := hopen_iff.mpr (Or.inl hA.2)
            refine ⟨⟨fun h => by simp at h, fun ⟨_, hno⟩ => absurd hyes hno⟩,
                    ⟨fun _ => ⟨hall_iff.mpr hA.1, hyes⟩, fun _ => by simp⟩,
                    ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
          · have hA := ih.2.2.mp h2
            rw [h2]
            have hno : ¬ w3ef_allClosedClausesSat negOf isClauseEnd x := fun h => hA (hall_iff.mp h)
            refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun _ => hno, fun _ => by simp⟩⟩
      | true =>
          have hopen_false : ¬ w3ef_openClauseSat negOf isClauseEnd x := by
            rintro ⟨j, hall, _⟩
            have hle : j.val ≤ (Fin.last n).val := Nat.le_of_lt_succ j.isLt
            have := hall (Fin.last n) hle
            rw [hend] at this
            exact Bool.noConfusion this
          have hall_iff : w3ef_allClosedClausesSat negOf isClauseEnd x ↔
              (w3ef_allClosedClausesSat neg' end' x' ∧
                (w3ef_openClauseSat neg' end' x' ∨ (x (Fin.last n) != negOf (Fin.last n)) = true)) := by
            constructor
            · intro h
              refine ⟨?_, ?_⟩
              · intro e he
                obtain ⟨j, hjle, hmid, hsat⟩ := h e.castSucc he
                have hjlt : j.val < n := Nat.lt_of_le_of_lt hjle e.isLt
                refine ⟨⟨j.val, hjlt⟩, hjle, ?_, hsat⟩
                intro k hk1 hk2; exact hmid k.castSucc hk1 hk2
              · obtain ⟨j, _, hmid, hsat⟩ := h (Fin.last n) hend
                refine Fin.lastCases (fun _ hsat' => Or.inr hsat') (fun j' hmid' hsat' => Or.inl ?_) j hmid hsat
                refine ⟨j', ?_, hsat'⟩
                intro k hk
                exact hmid' k.castSucc hk k.isLt
            · rintro ⟨hprev, hcur⟩ e he
              refine Fin.lastCases (fun _ => ?_) (fun e' he' => ?_) e he
              · rcases hcur with ⟨j', hall', hsat'⟩ | hsat
                · refine ⟨j'.castSucc, Nat.le_of_lt j'.isLt, ?_, hsat'⟩
                  intro k hk1 hk2
                  exact hall' ⟨k.val, hk2⟩ hk1
                · refine ⟨Fin.last n, Nat.le_refl _, ?_, hsat⟩
                  intro k hk1 hk2; omega
              · obtain ⟨j', hjle, hmid, hsat⟩ := hprev e' he'
                refine ⟨j'.castSucc, hjle, ?_, hsat⟩
                intro k hk1 hk2
                exact hmid ⟨k.val, Nat.lt_trans hk2 e'.isLt⟩ hk1 hk2
          dsimp only
          rw [hstep]; unfold w3ef_cnfStep
          simp only [hend, ↓reduceIte]
          rcases hsv with h0 | h1 | h2
          · have hA := ih.1.mp h0
            rw [h0]
            cases hlit : (x (Fin.last n) != negOf (Fin.last n)) with
            | false =>
                have hno : ¬ w3ef_allClosedClausesSat negOf isClauseEnd x := by
                  intro h; rcases (hall_iff.mp h).2 with ho | hl
                  · exact hA.2 ho
                  · rw [hlit] at hl; exact Bool.noConfusion hl
                refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                        ⟨fun h => by simp at h, fun ⟨_, ho⟩ => absurd ho hopen_false⟩,
                        ⟨fun _ => hno, fun _ => by simp⟩⟩
            | true =>
                have hyes : w3ef_allClosedClausesSat negOf isClauseEnd x :=
                  hall_iff.mpr ⟨hA.1, Or.inr hlit⟩
                refine ⟨⟨fun _ => ⟨hyes, hopen_false⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, ho⟩ => absurd ho hopen_false⟩,
                        ⟨fun h => by simp at h, fun hn => absurd hyes hn⟩⟩
          · have hA := ih.2.1.mp h1
            rw [h1]
            have hyes : w3ef_allClosedClausesSat negOf isClauseEnd x :=
              hall_iff.mpr ⟨hA.1, Or.inl hA.2⟩
            refine ⟨⟨fun _ => ⟨hyes, hopen_false⟩, fun _ => by simp⟩,
                    ⟨fun h => by simp at h, fun ⟨_, ho⟩ => absurd ho hopen_false⟩,
                    ⟨fun h => by simp at h, fun hn => absurd hyes hn⟩⟩
          · have hA := ih.2.2.mp h2
            rw [h2]
            have hno : ¬ w3ef_allClosedClausesSat negOf isClauseEnd x := fun h => hA (hall_iff.mp h).1
            refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun h => by simp at h, fun ⟨_, ho⟩ => absurd ho hopen_false⟩,
                    ⟨fun _ => hno, fun _ => by simp⟩⟩

/-- **Exact Semantics of Width-3 Read-Once CNF ROBP (`w3ef_cnfROBP_eval`)**:
    when the last literal terminates a clause, `w3ef_cnfROBP` accepts `x` iff every closed clause
    contains at least one satisfied literal. -/
theorem w3ef_cnfROBP_eval {n : Nat} (negOf isClauseEnd : Fin (n + 1) → Bool)
    (hLast : isClauseEnd (Fin.last n) = true) (x : Fin (n + 1) → Bool) :
    w3ef_eval (w3ef_cnfROBP negOf isClauseEnd) x = true ↔
      w3ef_allClosedClausesSat negOf isClauseEnd x := by
  have hspec := w3ef_cnfROBP_state_spec negOf isClauseEnd x
  have hopen_false : ¬ w3ef_openClauseSat negOf isClauseEnd x := by
    rintro ⟨j, hall, _⟩
    have := hall (Fin.last n) (Nat.le_of_lt_succ j.isLt)
    rw [hLast] at this
    exact Bool.noConfusion this
  unfold w3ef_eval w3ef_cnfROBP
  dsimp only
  rw [decide_eq_true_iff, hspec.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hopen_false⟩⟩

/-- Explicit width-3 ROBP computing an arbitrary disjoint even-parity conjunction in
    variable-group order. States: `0` = alive (parity 0), `1` = alive (parity 1), `2` = dead. -/
def w3ef_evenParityStep {N : Nat} (isGroupEnd : Fin N → Bool)
    (i : Fin N) (b : Bool) (s : Fin 3) : Fin 3 :=
  if isGroupEnd i then
    match s.val with
    | 0 => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩
    | 1 => if b then ⟨0, by decide⟩ else ⟨2, by decide⟩
    | _ => ⟨2, by decide⟩
  else
    match s.val with
    | 0 => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    | 1 => if b then ⟨0, by decide⟩ else ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩

def w3ef_evenParityGroupsROBP {N : Nat} (isGroupEnd : Fin N → Bool) : W3efROBP N 3 where
  init := ⟨0, by decide⟩
  step := w3ef_evenParityStep isGroupEnd
  out := fun s => decide (s.val = 0)

/-- Parity of the closed group ending at `e` (`isGroupEnd e = true`). -/
def w3ef_closedGroupParity {N : Nat} (isGroupEnd : Fin N → Bool) (y : Fin N → Bool) (e : Fin N) : Bool :=
  finXor (fun j : Fin N =>
    if decide (j.val ≤ e.val) && decide (∀ k : Fin N, j.val ≤ k.val → k.val < e.val → isGroupEnd k = false)
    then y j else false)

/-- Every closed group has even parity (`0`). -/
def w3ef_allClosedGroupsEven {N : Nat} (isGroupEnd : Fin N → Bool) (y : Fin N → Bool) : Prop :=
  ∀ e : Fin N, isGroupEnd e = true → w3ef_closedGroupParity isGroupEnd y e = false

/-- Parity of the trailing open group (positions after the last `isGroupEnd = true`). -/
def w3ef_openGroupParity {N : Nat} (isGroupEnd : Fin N → Bool) (y : Fin N → Bool) : Bool :=
  finXor (fun j : Fin N =>
    if decide (∀ k : Fin N, j.val ≤ k.val → isGroupEnd k = false) then y j else false)

/-- Exact 3-state invariant of `w3ef_evenParityGroupsROBP` across all prefixes `N`. -/
theorem w3ef_evenParityGroupsROBP_state_spec :
    {N : Nat} → (isGroupEnd : Fin N → Bool) → (y : Fin N → Bool) →
    let s := w3ef_evalState ⟨0, by decide⟩ (w3ef_evenParityStep isGroupEnd) y
    (s.val = 0 ↔ w3ef_allClosedGroupsEven isGroupEnd y ∧ w3ef_openGroupParity isGroupEnd y = false) ∧
    (s.val = 1 ↔ w3ef_allClosedGroupsEven isGroupEnd y ∧ w3ef_openGroupParity isGroupEnd y = true) ∧
    (s.val = 2 ↔ ¬ w3ef_allClosedGroupsEven isGroupEnd y)
  | 0, isGroupEnd, y => by
      dsimp only [w3ef_evalState]
      have hclosed : w3ef_allClosedGroupsEven isGroupEnd y := fun e => e.elim0
      have hopen : w3ef_openGroupParity isGroupEnd y = false := rfl
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨fun _ => ⟨hclosed, hopen⟩, fun _ => rfl⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨_, ho⟩ => by rw [hopen] at ho; exact Bool.noConfusion ho⟩
      · exact ⟨fun h => absurd h (by decide), fun hn => absurd hclosed hn⟩
  | n + 1, isGroupEnd, y => by
      let end' : Fin n → Bool := fun i => isGroupEnd i.castSucc
      let y' : Fin n → Bool := fun i => y i.castSucc
      let sPrev := w3ef_evalState ⟨0, by decide⟩ (w3ef_evenParityStep end') y'
      have ih := w3ef_evenParityGroupsROBP_state_spec end' y'
      have hstep : w3ef_evalState ⟨0, by decide⟩ (w3ef_evenParityStep isGroupEnd) y =
          w3ef_evenParityStep isGroupEnd (Fin.last n) (y (Fin.last n)) sPrev := rfl
      have hsv : sPrev.val = 0 ∨ sPrev.val = 1 ∨ sPrev.val = 2 := by
        have := sPrev.isLt; omega
      have hclosed_cast : ∀ e' : Fin n,
          w3ef_closedGroupParity isGroupEnd y e'.castSucc = w3ef_closedGroupParity end' y' e' := by
        intro e'
        unfold w3ef_closedGroupParity
        simp only [finXor]
        have hlast_f : (if decide ((Fin.last n).val ≤ e'.castSucc.val) &&
            decide (∀ k : Fin (n + 1), (Fin.last n).val ≤ k.val → k.val < e'.castSucc.val → isGroupEnd k = false)
            then y (Fin.last n) else false) = false := by
          have hnot : ¬ ((Fin.last n).val ≤ e'.castSucc.val) := by
            have := e'.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
          rw [decide_eq_false hnot]; rfl
        rw [hlast_f]
        have hxor_false : ∀ a : Bool, xor a false = a := fun a => by cases a <;> rfl
        rw [hxor_false]
        apply finXor_congr; intro j
        have hcond : (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e'.val → isGroupEnd k = false) ↔
            (∀ k : Fin n, j.val ≤ k.val → k.val < e'.val → end' k = false) := by
          constructor
          · intro h k hk1 hk2; exact h k.castSucc hk1 hk2
          · intro h k hk1 hk2
            have hklt : k.val < n := Nat.lt_trans hk2 e'.isLt
            exact h ⟨k.val, hklt⟩ hk1 hk2
        simp only [Fin.val_castSucc]
        by_cases h1 : j.val ≤ e'.val
        · by_cases h2 : ∀ k : Fin n, j.val ≤ k.val → k.val < e'.val → end' k = false
          · have h2' := hcond.mpr h2
            simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_true h2', Bool.and_true, ↓reduceIte, y']
          · have h2' : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e'.val → isGroupEnd k = false) :=
              fun h => h2 (hcond.mp h)
            simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_false h2', Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
        · simp only [decide_eq_false h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hend : isGroupEnd (Fin.last n) with
      | false =>
          have hall_iff : w3ef_allClosedGroupsEven isGroupEnd y ↔ w3ef_allClosedGroupsEven end' y' := by
            constructor
            · intro h e' he'; rw [← hclosed_cast e']; exact h e'.castSucc he'
            · intro h e he
              refine Fin.lastCases (fun he' => absurd (hend.symm.trans he') (by decide)) (fun e' he' => ?_) e he
              rw [hclosed_cast e']; exact h e' he'
          have hopen_eq : w3ef_openGroupParity isGroupEnd y =
              xor (w3ef_openGroupParity end' y') (y (Fin.last n)) := by
            unfold w3ef_openGroupParity
            simp only [finXor]
            congr 1
            · apply finXor_congr; intro j
              simp only [Fin.val_castSucc]
              have hcond : (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) ↔
                  (∀ k : Fin n, j.val ≤ k.val → end' k = false) := by
                constructor
                · intro h k hk; exact h k.castSucc hk
                · intro h k hk
                  refine Fin.lastCases (fun _ => hend) (fun k' hk' => h k' hk') k hk
              by_cases h2 : ∀ k : Fin n, j.val ≤ k.val → end' k = false
              · have h2' := hcond.mpr h2
                simp only [decide_eq_true h2, decide_eq_true h2', ↓reduceIte, y']
              · have h2' : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) :=
                  fun h => h2 (hcond.mp h)
                simp only [decide_eq_false h2, decide_eq_false h2', Bool.false_eq_true, ↓reduceIte]
            · have hlast_t : ∀ k : Fin (n + 1), (Fin.last n).val ≤ k.val → isGroupEnd k = false := by
                intro k hk
                have hk_eq : k = Fin.last n := by
                  ext; have := k.isLt; simp only [Fin.val_last] at hk ⊢; omega
                rw [hk_eq]; exact hend
              simp only [decide_eq_true hlast_t, ↓reduceIte]
          dsimp only
          rw [hstep]; unfold w3ef_evenParityStep
          simp only [hend, Bool.false_eq_true, ↓reduceIte]
          rcases hsv with h0 | h1 | h2
          · have hA := ih.1.mp h0
            rw [h0]
            cases hy : y (Fin.last n) with
            | false =>
                have ho : w3ef_openGroupParity isGroupEnd y = false := by rw [hopen_eq, hA.2, hy]; rfl
                refine ⟨⟨fun _ => ⟨hall_iff.mpr hA.1, ho⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [ho] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
            | true =>
                have ho : w3ef_openGroupParity isGroupEnd y = true := by rw [hopen_eq, hA.2, hy]; rfl
                refine ⟨⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [ho] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun _ => ⟨hall_iff.mpr hA.1, ho⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
          · have hA := ih.2.1.mp h1
            rw [h1]
            cases hy : y (Fin.last n) with
            | false =>
                have ho : w3ef_openGroupParity isGroupEnd y = true := by rw [hopen_eq, hA.2, hy]; rfl
                refine ⟨⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [ho] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun _ => ⟨hall_iff.mpr hA.1, ho⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
            | true =>
                have ho : w3ef_openGroupParity isGroupEnd y = false := by rw [hopen_eq, hA.2, hy]; rfl
                refine ⟨⟨fun _ => ⟨hall_iff.mpr hA.1, ho⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [ho] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun h => by simp at h, fun hn => absurd (hall_iff.mpr hA.1) hn⟩⟩
          · have hA := ih.2.2.mp h2
            rw [h2]
            have hno : ¬ w3ef_allClosedGroupsEven isGroupEnd y := fun h => hA (hall_iff.mp h)
            refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun _ => hno, fun _ => by simp⟩⟩
      | true =>
          have hopen_false : w3ef_openGroupParity isGroupEnd y = false := by
            unfold w3ef_openGroupParity
            have hz : (fun j : Fin (n + 1) =>
                if decide (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) then y j else false) =
                (fun _ => false) := by
              funext j
              have hnot : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) := by
                intro hall
                have := hall (Fin.last n) (Nat.le_of_lt_succ j.isLt)
                rw [hend] at this; exact Bool.noConfusion this
              rw [decide_eq_false hnot]; rfl
            rw [hz, finXor_const_false]
          have hlast_par : w3ef_closedGroupParity isGroupEnd y (Fin.last n) =
              xor (w3ef_openGroupParity end' y') (y (Fin.last n)) := by
            unfold w3ef_closedGroupParity w3ef_openGroupParity
            simp only [finXor]
            congr 1
            · apply finXor_congr; intro j
              simp only [Fin.val_castSucc, Fin.val_last]
              have hle : j.val ≤ n := Nat.le_of_lt j.isLt
              have hcond : (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < n → isGroupEnd k = false) ↔
                  (∀ k : Fin n, j.val ≤ k.val → end' k = false) := by
                constructor
                · intro h k hk; exact h k.castSucc hk k.isLt
                · intro h k hk1 hk2; exact h ⟨k.val, hk2⟩ hk1
              by_cases h2 : ∀ k : Fin n, j.val ≤ k.val → end' k = false
              · have h2' := hcond.mpr h2
                simp only [decide_eq_true hle, decide_eq_true h2, decide_eq_true h2', Bool.and_true, ↓reduceIte, y']
              · have h2' : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < n → isGroupEnd k = false) :=
                  fun h => h2 (hcond.mp h)
                simp only [decide_eq_true hle, decide_eq_false h2, decide_eq_false h2', Bool.and_false,
                  Bool.false_eq_true, ↓reduceIte]
            · have hle : (Fin.last n).val ≤ (Fin.last n).val := Nat.le_refl _
              have hvac : ∀ k : Fin (n + 1), (Fin.last n).val ≤ k.val → k.val < (Fin.last n).val → isGroupEnd k = false := by
                intro k hk1 hk2; omega
              simp only [decide_eq_true hle, decide_eq_true hvac, Bool.and_true, ↓reduceIte]
          have hall_iff : w3ef_allClosedGroupsEven isGroupEnd y ↔
              (w3ef_allClosedGroupsEven end' y' ∧ xor (w3ef_openGroupParity end' y') (y (Fin.last n)) = false) := by
            constructor
            · intro h
              refine ⟨fun e' he' => by rw [← hclosed_cast e']; exact h e'.castSucc he', ?_⟩
              rw [← hlast_par]; exact h (Fin.last n) hend
            · rintro ⟨hprev, hcur⟩ e he
              refine Fin.lastCases (fun _ => by rw [hlast_par]; exact hcur) (fun e' he' => ?_) e he
              rw [hclosed_cast e']; exact hprev e' he'
          dsimp only
          rw [hstep]; unfold w3ef_evenParityStep
          simp only [hend, ↓reduceIte]
          rcases hsv with h0 | h1 | h2
          · have hA := ih.1.mp h0
            rw [h0]
            cases hy : y (Fin.last n) with
            | false =>
                have hyes : w3ef_allClosedGroupsEven isGroupEnd y :=
                  hall_iff.mpr ⟨hA.1, by rw [hA.2, hy]; rfl⟩
                refine ⟨⟨fun _ => ⟨hyes, hopen_false⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [hopen_false] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun h => by simp at h, fun hn => absurd hyes hn⟩⟩
            | true =>
                have hno : ¬ w3ef_allClosedGroupsEven isGroupEnd y := by
                  intro h; have h2 := (hall_iff.mp h).2; rw [hA.2, hy] at h2; exact Bool.noConfusion h2
                refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [hopen_false] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun _ => hno, fun _ => by simp⟩⟩
          · have hA := ih.2.1.mp h1
            rw [h1]
            cases hy : y (Fin.last n) with
            | false =>
                have hno : ¬ w3ef_allClosedGroupsEven isGroupEnd y := by
                  intro h; have h2 := (hall_iff.mp h).2; rw [hA.2, hy] at h2; exact Bool.noConfusion h2
                refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [hopen_false] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun _ => hno, fun _ => by simp⟩⟩
            | true =>
                have hyes : w3ef_allClosedGroupsEven isGroupEnd y :=
                  hall_iff.mpr ⟨hA.1, by rw [hA.2, hy]; rfl⟩
                refine ⟨⟨fun _ => ⟨hyes, hopen_false⟩, fun _ => by simp⟩,
                        ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [hopen_false] at h'; exact Bool.noConfusion h'⟩,
                        ⟨fun h => by simp at h, fun hn => absurd hyes hn⟩⟩
          · have hA := ih.2.2.mp h2
            rw [h2]
            have hno : ¬ w3ef_allClosedGroupsEven isGroupEnd y := fun h => hA (hall_iff.mp h).1
            refine ⟨⟨fun h => by simp at h, fun ⟨hc, _⟩ => absurd hc hno⟩,
                    ⟨fun h => by simp at h, fun ⟨_, h'⟩ => by rw [hopen_false] at h'; exact Bool.noConfusion h'⟩,
                    ⟨fun _ => hno, fun _ => by simp⟩⟩

/-- **Exact Semantics of Width-3 Disjoint Even-Parity ROBP (`w3ef_evenParityGroupsROBP_eval`)**. -/
theorem w3ef_evenParityGroupsROBP_eval {n : Nat} (isGroupEnd : Fin (n + 1) → Bool)
    (hLast : isGroupEnd (Fin.last n) = true) (y : Fin (n + 1) → Bool) :
    w3ef_eval (w3ef_evenParityGroupsROBP isGroupEnd) y = true ↔
      w3ef_allClosedGroupsEven isGroupEnd y := by
  have hspec := w3ef_evenParityGroupsROBP_state_spec isGroupEnd y
  have hopen_false : w3ef_openGroupParity isGroupEnd y = false := by
    unfold w3ef_openGroupParity
    have hz : (fun j : Fin (n + 1) =>
        if decide (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) then y j else false) =
        (fun _ => false) := by
      funext j
      have hnot : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → isGroupEnd k = false) := by
        intro hall
        have := hall (Fin.last n) (Nat.le_of_lt_succ j.isLt)
        rw [hLast] at this; exact Bool.noConfusion this
      simp [hnot]
    rw [hz, finXor_const_false]
  unfold w3ef_eval w3ef_evenParityGroupsROBP
  dsimp only
  rw [decide_eq_true_iff, hspec.1]
  exact ⟨fun h => h.1, fun h => ⟨h, hopen_false⟩⟩

/-- Copy-subspace embedding `z ↦ (z_{varOf(0)}, …, z_{varOf(N-1)}) ∈ V_copy ⊆ F_2^N`. -/
def w3ef_replicate {N V : Nat} (varOf : Fin N → Fin V) (z : Fin V → Bool) : Fin N → Bool :=
  fun i => z (varOf i)

/-- Parity syndrome of `y` on variable `v`: `⨁_{i : varOf(i) = v} y_i`. -/
def w3ef_varGroupParity {N V : Nat} (varOf : Fin N → Fin V) (y : Fin N → Bool) (v : Fin V) : Bool :=
  finXor (fun i : Fin N => if varOf i = v then y i else false)

/-- Membership indicator for the dual copy subspace `V_copy^⊥ = {y : ∀ v, ⨁_{varOf i = v} y_i = 0}`. -/
def w3ef_inDualCopy {N V : Nat} (varOf : Fin N → Fin V) (y : Fin N → Bool) : Bool :=
  decide (∀ v : Fin V, w3ef_varGroupParity varOf y v = false)

/-- Exact satisfying-assignment count `#SAT(Ψ)` of a Boolean formula `Ψ` on `V` variables. -/
def w3ef_satCount {V : Nat} (Ψ : (Fin V → Bool) → Bool) : Int :=
  cubeSum (fun z : Fin V → Bool => if Ψ z then 1 else 0)

/-- Grouping wire permutation bridge: when `π` groups all literal slots of each variable `v` into
    a contiguous block marked by `isGroupEnd`, the width-3 even-parity ROBP on `y ∘ π` computes
    the exact dual copy-subspace membership `w3ef_inDualCopy varOf y`. -/
theorem w3ef_grouped_evenParityROBP_eq_inDualCopy {n V : Nat}
    (varOf : Fin (n + 1) → Fin V) (isGroupEnd : Fin (n + 1) → Bool)
    (π πInv : Fin (n + 1) → Fin (n + 1))
    (hleft : ∀ i, πInv (π i) = i) (hright : ∀ j, π (πInv j) = j)
    (hLast : isGroupEnd (Fin.last n) = true)
    (hBlock : ∀ (e : Fin (n + 1)), isGroupEnd e = true →
      ∀ j : Fin (n + 1),
        (j.val ≤ e.val ∧ ∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e.val → isGroupEnd k = false) ↔
        varOf (π j) = varOf (π e))
    (hEndOfVar : ∀ v : Fin V, ∃ e : Fin (n + 1), isGroupEnd e = true ∧ varOf (π e) = v)
    (y : Fin (n + 1) → Bool) :
    w3ef_eval (w3ef_evenParityGroupsROBP isGroupEnd) (fun r => y (π r)) =
      w3ef_inDualCopy varOf y := by
  have hiff : w3ef_eval (w3ef_evenParityGroupsROBP isGroupEnd) (fun r => y (π r)) = true ↔
      w3ef_inDualCopy varOf y = true := by
    rw [w3ef_evenParityGroupsROBP_eval isGroupEnd hLast]
    unfold w3ef_inDualCopy w3ef_allClosedGroupsEven
    rw [decide_eq_true_iff]
    have hpar_eq : ∀ e : Fin (n + 1), isGroupEnd e = true →
        w3ef_closedGroupParity isGroupEnd (fun r => y (π r)) e =
        w3ef_varGroupParity varOf y (varOf (π e)) := by
      intro e he
      unfold w3ef_closedGroupParity w3ef_varGroupParity
      have hc : (fun j : Fin (n + 1) =>
          if decide (j.val ≤ e.val) && decide (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e.val → isGroupEnd k = false)
          then y (π j) else false) =
          (fun j : Fin (n + 1) => if varOf (π j) = varOf (π e) then y (π j) else false) := by
        funext j
        have hb := hBlock e he j
        by_cases h : varOf (π j) = varOf (π e)
        · obtain ⟨h1, h2⟩ := hb.mpr h
          rw [decide_eq_true h1, decide_eq_true h2]
          simp [h]
        · have hnot : ¬ (j.val ≤ e.val ∧ ∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e.val → isGroupEnd k = false) :=
            fun hp => h (hb.mp hp)
          by_cases h1 : j.val ≤ e.val
          · have h2 : ¬ (∀ k : Fin (n + 1), j.val ≤ k.val → k.val < e.val → isGroupEnd k = false) :=
              fun hp => hnot ⟨h1, hp⟩
            rw [decide_eq_true h1, decide_eq_false h2]
            simp [h]
          · rw [decide_eq_false h1]
            simp [h]
      rw [hc]
      exact w3ef_finXor_bijection π πInv hleft hright (fun i => if varOf i = varOf (π e) then y i else false)
    constructor
    · intro h v
      obtain ⟨e, he, hv⟩ := hEndOfVar v
      rw [← hv, ← hpar_eq e he]
      exact h e he
    · intro h e he
      rw [hpar_eq e he]
      exact h (varOf (π e))
  cases h1 : w3ef_eval (w3ef_evenParityGroupsROBP isGroupEnd) (fun r => y (π r)) <;>
    cases h2 : w3ef_inDualCopy varOf y
  · rfl
  · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
  · exact absurd (hiff.mp h1) (by rw [h2]; decide)
  · rfl

/-- Exact adjoint dot-product identity: `replicate(z) · y = z · varGroupParity(y)`. -/
theorem w3ef_bitVecDot_replicate {N V : Nat} (varOf : Fin N → Fin V)
    (z : Fin V → Bool) (y : Fin N → Bool) :
    bitVecDot (w3ef_replicate varOf z) y = bitVecDot z (w3ef_varGroupParity varOf y) := by
  unfold bitVecDot w3ef_replicate w3ef_varGroupParity
  have h1 : (fun v : Fin V => z v && finXor (fun i : Fin N => if varOf i = v then y i else false)) =
      (fun v : Fin V => finXor (fun i : Fin N => if varOf i = v then z v && y i else false)) := by
    funext v
    rw [and_finXor_right]
    apply finXor_congr; intro i
    by_cases h : varOf i = v <;> simp [h]
  rw [h1, finXor_comm]
  apply finXor_congr; intro i
  have h2 : (fun v : Fin V => if varOf i = v then z v && y i else false) =
      (fun v : Fin V => if v = varOf i then z (varOf i) && y i else false) := by
    funext v
    by_cases h : v = varOf i
    · subst h; simp
    · have h' : varOf i ≠ v := fun heq => h heq.symm
      simp [h, h']
  rw [h2, finXor_single]

/-- Exact Walsh character sum representation of `V_copy^⊥` over any `CommRingOps R`:
    `2^V · 1[y ∈ V_copy^⊥] = ∑_{z ∈ F_2^V} (-1)^{replicate(z) · y}`. -/
theorem w3ef_inDualCopy_walsh_expansion {R : Type} [CommRingOps R] {N V : Nat}
    (varOf : Fin N → Fin V) (y : Fin N → Bool) :
    CommRingOps.natCast (2 ^ V) * (if w3ef_inDualCopy varOf y then (1 : R) else 0) =
      cubeSum (fun z : Fin V → Bool => (phaseR (bitVecDot (w3ef_replicate varOf z) y) : R)) := by
  have hc : (fun z : Fin V → Bool => (phaseR (bitVecDot (w3ef_replicate varOf z) y) : R)) =
      (fun z : Fin V → Bool => (phaseR (bitVecDot z (w3ef_varGroupParity varOf y)) : R)) := by
    funext z; rw [w3ef_bitVecDot_replicate]
  rw [hc, w3ef_cubeSum_phaseR_dot]
  have hiff : w3ef_varGroupParity varOf y = vecZero ↔ w3ef_inDualCopy varOf y = true := by
    unfold w3ef_inDualCopy
    rw [decide_eq_true_iff]
    constructor
    · intro h v; exact congrFun h v
    · intro h; funext v; exact h v
  by_cases h : w3ef_inDualCopy varOf y = true
  · have h0 := hiff.mpr h
    simp only [h, h0, ↓reduceIte, mul_one]
  · have h0 : w3ef_varGroupParity varOf y ≠ vecZero := fun heq => h (hiff.mp heq)
    simp only [h, h0, Bool.false_eq_true, ↓reduceIte, mul_zero]

/-- **Theorem 1.2(1) Ring Form (`w3ef_width3_cnf_dualCopy_ring_identity`)**:
    Over any commutative ring `CommRingOps R`, for any Boolean function `f : F_2^N → Bool`
    and any surjective variable map `varOf : Fin N → Fin V` (witnessed by a right-inverse `rep`),
    `2^V · S_R(f, V_copy^⊥) = 2^{N+2} · #SAT_R(Ψ) - 2^{N+V} · (1 + 2 Ψ(0^V))`
    where `Ψ(z) = f(replicate(z))`. -/
theorem w3ef_width3_cnf_dualCopy_ring_identity {R : Type} [CommRingOps R] {N V : Nat}
    (varOf : Fin N → Fin V) (rep : Fin V → Fin N) (hrep : ∀ v, varOf (rep v) = v)
    (f : (Fin N → Bool) → Bool) :
    CommRingOps.natCast (2 ^ V) *
      cubeSum (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool =>
        (phaseR (xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y)) : R))) =
    CommRingOps.natCast (4 * 2 ^ N) *
      cubeSum (fun z : Fin V → Bool => if f (w3ef_replicate varOf z) then (1 : R) else 0) -
    CommRingOps.natCast (2 ^ V * 2 ^ N) *
      (1 + (if f (w3ef_replicate varOf vecZero) then (1 + 1 : R) else 0)) := by
  let indA : (Fin N → Bool) → R := fun x => if f x then 1 else 0
  let indB : (Fin N → Bool) → R := fun y => if w3ef_inDualCopy varOf y then 1 else 0
  have hphaseA : ∀ x : Fin N → Bool, (phaseR (f x) : R) = 1 - (1 + 1) * indA x := by
    intro x; dsimp [indA]; cases f x
    · simp only [phaseR_false, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    · simp only [phaseR_true, ↓reduceIte, mul_one]
      have hsub : (1 : R) - (1 + 1) = -1 := by poly_ring_r
      exact hsub.symm
  have hphaseB : ∀ y : Fin N → Bool, (phaseR (w3ef_inDualCopy varOf y) : R) = 1 - (1 + 1) * indB y := by
    intro y; dsimp [indB]; cases w3ef_inDualCopy varOf y
    · simp only [phaseR_false, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    · simp only [phaseR_true, ↓reduceIte, mul_one]
      have hsub : (1 : R) - (1 + 1) = -1 := by poly_ring_r
      exact hsub.symm
  have hindB0 : indB vecZero = 1 := by
    dsimp [indB]
    have h0 : w3ef_inDualCopy varOf vecZero = true := by
      unfold w3ef_inDualCopy w3ef_varGroupParity
      rw [decide_eq_true_iff]; intro v
      have hz : (fun i : Fin N => if varOf i = v then vecZero i else false) = (fun _ => false) := by
        funext i; by_cases h : varOf i = v <;> simp [h, vecZero, zeroVec]
      rw [hz, finXor_const_false]
    simp [h0]
  have hrep0 : w3ef_replicate varOf vecZero = vecZero := by
    funext i; rfl
  -- Expand the inner double sum using `(-1)^f = 1 - 2·1_A`, `(-1)^g = 1 - 2·1_B`
  have hexpand :
      cubeSum (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool =>
        (phaseR (xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y)) : R))) =
      CommRingOps.natCast (2 ^ N) -
      (1 + 1) * CommRingOps.natCast (2 ^ N) * indA vecZero -
      (1 + 1) * CommRingOps.natCast (2 ^ N) +
      (1 + 1) * (1 + 1) *
        cubeSum (fun x => indA x * cubeSum (fun y => indB y * phaseR (bitVecDot x y))) := by
    have hpt : (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool =>
        (phaseR (xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y)) : R))) =
        (fun x : Fin N → Bool =>
          cubeSum (fun y => (phaseR (bitVecDot x y) : R)) -
          (1 + 1) * indA x * cubeSum (fun y => (phaseR (bitVecDot x y) : R)) -
          (1 + 1) * cubeSum (fun y => indB y * phaseR (bitVecDot x y)) +
          (1 + 1) * (1 + 1) * (indA x * cubeSum (fun y => indB y * phaseR (bitVecDot x y)))) := by
      funext x
      have hin : (fun y : Fin N → Bool =>
          (phaseR (xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y)) : R)) =
          (fun y : Fin N → Bool =>
            (phaseR (bitVecDot x y) : R) -
            (1 + 1) * indA x * phaseR (bitVecDot x y) -
            (1 + 1) * (indB y * phaseR (bitVecDot x y)) +
            (1 + 1) * (1 + 1) * (indA x * (indB y * phaseR (bitVecDot x y)))) := by
        funext y
        rw [phaseR_xor, phaseR_xor, hphaseA x, hphaseB y]
        poly_ring_r
      rw [hin, cubeSum_add, cubeSum_sub, cubeSum_sub, cubeSum_mul_left, cubeSum_mul_left,
          cubeSum_mul_left, cubeSum_mul_left]
    rw [hpt, cubeSum_add, cubeSum_sub, cubeSum_sub]
    have hT1 : cubeSum (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R))) =
        CommRingOps.natCast (2 ^ N) := by
      have h1 : (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R))) =
          (fun x : Fin N → Bool => if x = vecZero then CommRingOps.natCast (2 ^ N) else 0) := by
        funext x
        have hc : (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R)) =
            (fun y : Fin N → Bool => (phaseR (bitVecDot y x) : R)) := by
          funext y; rw [bitVecDot_comm]
        rw [hc, w3ef_cubeSum_phaseR_dot]
      rw [h1, w3ef_cubeSum_single]
    have hT2 : cubeSum (fun x : Fin N → Bool =>
        (1 + 1) * indA x * cubeSum (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R))) =
        (1 + 1) * CommRingOps.natCast (2 ^ N) * indA vecZero := by
      have h1 : (fun x : Fin N → Bool =>
          (1 + 1) * indA x * cubeSum (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R))) =
          (fun x : Fin N → Bool =>
            if x = vecZero then (1 + 1) * CommRingOps.natCast (2 ^ N) * indA vecZero else 0) := by
        funext x
        have hc : (fun y : Fin N → Bool => (phaseR (bitVecDot x y) : R)) =
            (fun y : Fin N → Bool => (phaseR (bitVecDot y x) : R)) := by
          funext y; rw [bitVecDot_comm]
        rw [hc, w3ef_cubeSum_phaseR_dot]
        by_cases hx : x = vecZero
        · subst hx; simp only [↓reduceIte]; poly_ring_r
        · simp only [hx, ↓reduceIte, mul_zero]
      rw [h1, w3ef_cubeSum_single]
    have hT3 : cubeSum (fun x : Fin N → Bool =>
        (1 + 1) * cubeSum (fun y : Fin N → Bool => indB y * phaseR (bitVecDot x y))) =
        (1 + 1) * CommRingOps.natCast (2 ^ N) := by
      rw [cubeSum_mul_left, w3ef_cubeSum_comm]
      have h1 : (fun y : Fin N → Bool => cubeSum (fun x : Fin N → Bool => indB y * phaseR (bitVecDot x y))) =
          (fun y : Fin N → Bool => if y = vecZero then CommRingOps.natCast (2 ^ N) else 0) := by
        funext y
        rw [cubeSum_mul_left, w3ef_cubeSum_phaseR_dot]
        by_cases hy : y = vecZero
        · subst hy; simp only [↓reduceIte, hindB0, one_mul]
        · simp only [hy, ↓reduceIte, mul_zero]
      rw [h1, w3ef_cubeSum_single]
    rw [hT1, hT2, hT3, cubeSum_mul_left]
  -- Evaluate the cross term multiplied by `2^V` via `w3ef_inDualCopy_walsh_expansion`
  have hcross : CommRingOps.natCast (2 ^ V) *
      cubeSum (fun x => indA x * cubeSum (fun y => indB y * phaseR (bitVecDot x y))) =
      CommRingOps.natCast (2 ^ N) *
        cubeSum (fun z : Fin V → Bool => indA (w3ef_replicate varOf z)) := by
    rw [← cubeSum_mul_left]
    have h1 : (fun x : Fin N → Bool => CommRingOps.natCast (2 ^ V) *
        (indA x * cubeSum (fun y : Fin N → Bool => indB y * phaseR (bitVecDot x y)))) =
        (fun x : Fin N → Bool => indA x *
          cubeSum (fun z : Fin V → Bool =>
            cubeSum (fun y : Fin N → Bool =>
              (phaseR (bitVecDot y (vecXor (w3ef_replicate varOf z) x)) : R)))) := by
      funext x
      rw [mul_left_comm, ← cubeSum_mul_left]
      congr 1
      have h2 : (fun y : Fin N → Bool => CommRingOps.natCast (2 ^ V) * (indB y * phaseR (bitVecDot x y))) =
          (fun y : Fin N → Bool =>
            cubeSum (fun z : Fin V → Bool =>
              (phaseR (bitVecDot y (vecXor (w3ef_replicate varOf z) x)) : R))) := by
        funext y
        rw [← mul_assoc, w3ef_inDualCopy_walsh_expansion (R := R) varOf y, ← w3ef_cubeSum_mul_right]
        apply w3ef_cubeSum_congr; intro z
        rw [← phaseR_xor, bitVecDot_comm (w3ef_replicate varOf z) y, bitVecDot_comm x y,
            ← w3ef_bitVecDot_xor_right]
      rw [h2, w3ef_cubeSum_comm]
    rw [h1]
    have h2 : (fun x : Fin N → Bool => indA x *
        cubeSum (fun z : Fin V → Bool =>
          cubeSum (fun y : Fin N → Bool =>
            (phaseR (bitVecDot y (vecXor (w3ef_replicate varOf z) x)) : R)))) =
        (fun x : Fin N → Bool => cubeSum (fun z : Fin V → Bool =>
          if x = w3ef_replicate varOf z then CommRingOps.natCast (2 ^ N) * indA x else 0)) := by
      funext x
      rw [← cubeSum_mul_left]
      apply w3ef_cubeSum_congr; intro z
      rw [w3ef_cubeSum_phaseR_dot]
      have hiff : vecXor (w3ef_replicate varOf z) x = vecZero ↔ x = w3ef_replicate varOf z := by
        constructor
        · intro h; funext i
          have hi := congrFun h i
          dsimp [vecXor, vecZero, zeroVec] at hi
          cases hx : x i <;> cases hz : w3ef_replicate varOf z i <;> rw [hx, hz] at hi <;> first | rfl | exact Bool.noConfusion hi
        · intro h; subst h; funext i; dsimp [vecXor, vecZero, zeroVec]; cases w3ef_replicate varOf z i <;> rfl
      by_cases hx : x = w3ef_replicate varOf z
      · have h0 := hiff.mpr hx
        rw [h0]
        simp only [hx, ↓reduceIte, mul_comm]
      · have h0 : vecXor (w3ef_replicate varOf z) x ≠ vecZero := fun heq => hx (hiff.mp heq)
        simp only [hx, h0, ↓reduceIte, mul_zero]
    rw [h2, w3ef_cubeSum_comm, ← cubeSum_mul_left]
    apply w3ef_cubeSum_congr; intro z
    have h3 : (fun x : Fin N → Bool =>
        if x = w3ef_replicate varOf z then CommRingOps.natCast (2 ^ N) * indA x else (0 : R)) =
        (fun x : Fin N → Bool =>
          if x = w3ef_replicate varOf z then CommRingOps.natCast (2 ^ N) * indA (w3ef_replicate varOf z) else 0) := by
      funext x; split
      · rename_i hx; rw [hx]
      · rfl
    rw [h3, w3ef_cubeSum_single]
  -- Combine with algebra.
  have _ := hrep -- surjectivity witness used in the `Int` specialization for `V ≤ N`
  rw [hexpand]
  have h4 : (CommRingOps.natCast (4 * 2 ^ N) : R) = ((1 + 1) * (1 + 1)) * CommRingOps.natCast (2 ^ N) := by
    rw [natCast_mul]
    have : (CommRingOps.natCast 4 : R) = (1 + 1) * (1 + 1) := by
      change ((((0 + 1) + 1) + 1) + 1 : R) = (1 + 1) * (1 + 1)
      poly_ring_r
    rw [this]
  have hVN : (CommRingOps.natCast (2 ^ V * 2 ^ N) : R) =
      CommRingOps.natCast (2 ^ V) * CommRingOps.natCast (2 ^ N) := natCast_mul _ _
  have h2R : (if f (w3ef_replicate varOf vecZero) then (1 + 1 : R) else 0) =
      (1 + 1) * indA vecZero := by
    rw [hrep0]; dsimp [indA]
    cases f vecZero
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, mul_one]
  rw [h4, hVN, h2R]
  calc CommRingOps.natCast (2 ^ V) *
        (CommRingOps.natCast (2 ^ N) - (1 + 1) * CommRingOps.natCast (2 ^ N) * indA vecZero -
          (1 + 1) * CommRingOps.natCast (2 ^ N) +
          (1 + 1) * (1 + 1) * cubeSum (fun x => indA x * cubeSum (fun y => indB y * phaseR (bitVecDot x y))))
      = ((1 + 1) * (1 + 1)) * (CommRingOps.natCast (2 ^ V) *
          cubeSum (fun x => indA x * cubeSum (fun y => indB y * phaseR (bitVecDot x y)))) -
        CommRingOps.natCast (2 ^ V) * CommRingOps.natCast (2 ^ N) * (1 + (1 + 1) * indA vecZero) := by
        poly_ring_r
    _ = ((1 + 1) * (1 + 1)) * CommRingOps.natCast (2 ^ N) *
          cubeSum (fun z : Fin V → Bool => indA (w3ef_replicate varOf z)) -
        CommRingOps.natCast (2 ^ V) * CommRingOps.natCast (2 ^ N) * (1 + (1 + 1) * indA vecZero) := by
        rw [hcross]; poly_ring_r

/-- Constructive cardinality bound from an injective map `Fin V → Fin N` (`Classical.choice`-free). -/
private theorem w3ef_le_of_fin_inj :
    {V N : Nat} → (rep : Fin V → Fin N) → (∀ a b, rep a = rep b → a = b) → V ≤ N
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, rep, _ => (rep ⟨0, Nat.zero_lt_succ _⟩).elim0
  | v + 1, n + 1, rep, hinj => by
      let p : Fin (n + 1) := rep (Fin.last v)
      let σ : Fin (n + 1) → Fin (n + 1) := w3ef_swapFin p (Fin.last n)
      have hlt : ∀ i : Fin v, (σ (rep i.castSucc)).val < n := by
        intro i
        have hne : σ (rep i.castSucc) ≠ Fin.last n := by
          intro h
          have h1 : rep i.castSucc = p := by
            have := congrArg σ h
            dsimp [σ] at this
            rw [w3ef_swapFin_involutive] at this
            have hs : w3ef_swapFin p (Fin.last n) (Fin.last n) = p := by
              unfold w3ef_swapFin; by_cases hp : Fin.last n = p <;> simp [hp]
            rw [hs] at this
            exact this
          exact Fin.castSucc_ne_last i (hinj i.castSucc (Fin.last v) h1)
        have h := (σ (rep i.castSucc)).isLt
        have hval : (σ (rep i.castSucc)).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let rep' : Fin v → Fin n := fun i => ⟨(σ (rep i.castSucc)).val, hlt i⟩
      have hinj' : ∀ a b, rep' a = rep' b → a = b := by
        intro a b hab
        have hval : (σ (rep a.castSucc)).val = (σ (rep b.castSucc)).val :=
          congrArg (fun x : Fin n => x.val) hab
        have h1 : σ (rep a.castSucc) = σ (rep b.castSucc) := Fin.ext hval
        have h2 := congrArg σ h1
        dsimp [σ] at h2
        rw [w3ef_swapFin_involutive, w3ef_swapFin_involutive] at h2
        exact Fin.castSucc_inj.mp (hinj a.castSucc b.castSucc h2)
      exact Nat.succ_le_succ (w3ef_le_of_fin_inj rep' hinj')

/-- **Theorem 1.2(1) (`w3ef_width3_cnf_dualCopy_exact_identity`)**:
    For any read-once CNF `f` on `N` literal occurrences over `V` variables (every variable occurring
    at least once via `rep`) with induced CNF `Ψ(z) := f(replicate(z))`, and any wire-permuted
    disjoint even-parity ROBP `g_π` computing `V_copy^⊥`, the exact integer `2`-Forrelation sum is
    `S(f, g_π) = 2^{N - V + 2} · #SAT(Ψ) - 2^N · (1 + 2 · Ψ(0^V))`. -/
theorem w3ef_width3_cnf_dualCopy_exact_identity {N V : Nat}
    (varOf : Fin N → Fin V) (rep : Fin V → Fin N) (hrep : ∀ v, varOf (rep v) = v)
    (f gPerm : (Fin N → Bool) → Bool)
    (hg : ∀ y, gPerm y = w3ef_inDualCopy varOf y) :
    w3ef_forrSum f gPerm =
      ((2 ^ (N - V + 2) : Nat) : Int) * w3ef_satCount (fun z => f (w3ef_replicate varOf z)) -
      ((2 ^ N : Nat) : Int) * (1 + 2 * (if f (w3ef_replicate varOf vecZero) then (1 : Int) else 0)) := by
  have hVN : V ≤ N := w3ef_le_of_fin_inj rep (fun a b hab => by
    have := congrArg varOf hab; rwa [hrep a, hrep b] at this)
  have hring := w3ef_width3_cnf_dualCopy_ring_identity (R := Int) varOf rep hrep f
  have hforr : w3ef_forrSum f gPerm =
      cubeSum (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool =>
        (phaseR (xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y)) : Int))) := by
    unfold w3ef_forrSum
    apply w3ef_cubeSum_congr; intro x
    apply w3ef_cubeSum_congr; intro y
    rw [hg y]
    cases xor (xor (f x) (bitVecDot x y)) (w3ef_inDualCopy varOf y) <;> rfl
  rw [← hforr] at hring
  simp only [w3ef_natCast_int] at hring
  have hpow : 2 ^ V * 2 ^ (N - V + 2) = 4 * 2 ^ N := by
    rw [← Nat.pow_add]
    have hexp : V + (N - V + 2) = N + 2 := by omega
    rw [hexp, Nat.pow_add]; omega
  have hpos : (0 : Int) < ((2 ^ V : Nat) : Int) := by
    have := Nat.two_pow_pos V; omega
  have hsat_eq : cubeSum (fun z : Fin V → Bool => if f (w3ef_replicate varOf z) then (1 : Int) else 0) =
      w3ef_satCount (fun z => f (w3ef_replicate varOf z)) := rfl
  have hzero_eq : (if f (w3ef_replicate varOf vecZero) then (1 + 1 : Int) else 0) =
      2 * (if f (w3ef_replicate varOf vecZero) then (1 : Int) else 0) := by
    cases f (w3ef_replicate varOf vecZero) <;> rfl
  rw [hsat_eq, hzero_eq] at hring
  have hmul_eq : ((2 ^ V : Nat) : Int) * w3ef_forrSum f gPerm =
      ((2 ^ V : Nat) : Int) *
        (((2 ^ (N - V + 2) : Nat) : Int) * w3ef_satCount (fun z => f (w3ef_replicate varOf z)) -
         ((2 ^ N : Nat) : Int) * (1 + 2 * (if f (w3ef_replicate varOf vecZero) then (1 : Int) else 0))) := by
    rw [hring]
    have h1 : ((4 * 2 ^ N : Nat) : Int) = ((2 ^ V : Nat) : Int) * ((2 ^ (N - V + 2) : Nat) : Int) := by
      rw [← hpow]; exact Int.natCast_mul _ _
    have h2 : ((2 ^ V * 2 ^ N : Nat) : Int) = ((2 ^ V : Nat) : Int) * ((2 ^ N : Nat) : Int) :=
      Int.natCast_mul _ _
    rw [h1, h2]
    poly_ring_r
  exact Int.eq_of_mul_eq_mul_left (by omega) hmul_eq

/-- **Theorem 1.2(2) (`w3ef_gapP_cnf_selector_identity`)**:
    Whenever a CNF `Ψ` on `V ≥ 2` variables satisfies `Ψ(0^V) = false` and
    `#SAT(Ψ) = 2^{V - 2} + (#A - #B)`, the width-`(3, 3)` `2`-Forrelation sum collapses to the exact
    scaled `GapP` difference `S(f, g_π) = 2^{N - V + 2} · (#A - #B)`. -/
theorem w3ef_gapP_cnf_selector_identity {N V : Nat} (hV : 2 ≤ V)
    (varOf : Fin N → Fin V) (rep : Fin V → Fin N) (hrep : ∀ v, varOf (rep v) = v)
    (f gPerm : (Fin N → Bool) → Bool) (hg : ∀ y, gPerm y = w3ef_inDualCopy varOf y)
    (gap : Int)
    (hZero : f (w3ef_replicate varOf vecZero) = false)
    (hCount : w3ef_satCount (fun z => f (w3ef_replicate varOf z)) = ((2 ^ (V - 2) : Nat) : Int) + gap) :
    w3ef_forrSum f gPerm = ((2 ^ (N - V + 2) : Nat) : Int) * gap := by
  have hVN : V ≤ N := w3ef_le_of_fin_inj rep (fun a b hab => by
    have := congrArg varOf hab; rwa [hrep a, hrep b] at this)
  rw [w3ef_width3_cnf_dualCopy_exact_identity varOf rep hrep f gPerm hg, hZero, hCount]
  have hpow : ((2 ^ (N - V + 2) : Nat) : Int) * ((2 ^ (V - 2) : Nat) : Int) = ((2 ^ N : Nat) : Int) := by
    have hnat : 2 ^ (N - V + 2) * 2 ^ (V - 2) = 2 ^ N := by
      rw [← Nat.pow_add]
      have : N - V + 2 + (V - 2) = N := by omega
      rw [this]
    rw [← Int.natCast_mul, hnat]
  simp only [Bool.false_eq_true, ↓reduceIte]
  calc ((2 ^ (N - V + 2) : Nat) : Int) * (((2 ^ (V - 2) : Nat) : Int) + gap) -
        ((2 ^ N : Nat) : Int) * (1 + 2 * 0)
      = ((2 ^ (N - V + 2) : Nat) : Int) * ((2 ^ (V - 2) : Nat) : Int) +
        ((2 ^ (N - V + 2) : Nat) : Int) * gap - ((2 ^ N : Nat) : Int) := by poly_ring_r
    _ = ((2 ^ N : Nat) : Int) + ((2 ^ (N - V + 2) : Nat) : Int) * gap - ((2 ^ N : Nat) : Int) := by
        rw [hpow]
    _ = ((2 ^ (N - V + 2) : Nat) : Int) * gap := by poly_ring_r

/-- Fixed universal width-3 ROBP `f_{OR_2}(x) = ⋀_{e=0}^{E-1} (x_{2e} ∨ x_{2e+1})` on `2E` wires. -/
def w3ef_or2ROBP (E : Nat) : W3efROBP (2 * E) 3 :=
  w3ef_cnfROBP (fun _ => false) (fun i => i.val % 2 == 1)

/-- Fixed universal width-3 ROBP `g_{EVEN_3}(y) = ⋀_{v=0}^{V-1} 1[y_{3v} ⊕ y_{3v+1} ⊕ y_{3v+2} = 0]`
    on `3V` wires. -/
def w3ef_even3ROBP (V : Nat) : W3efROBP (3 * V) 3 :=
  w3ef_evenParityGroupsROBP (fun i => i.val % 3 == 2)

/-- **Theorem 1.2(3) (`w3ef_pure_perm_vertexCover_identity`)**:
    For any `3`-regular graph incidence on `V ≥ 1` vertices (`N = 3V` wires, every edge a positive
    `2`-clause `z_u ∨ z_v` so `Ψ_G(0^V) = false`), fixing BOTH universal width-3 ROBPs
    `f_{OR_2}` and `g_{EVEN_3}` and varying only the wire permutation `π` yields
    `S(f_{OR_2}, g_{EVEN_3} ∘ π) = 2^{2V + 2} · #VC(G) - 2^{3V}`. -/
theorem w3ef_pure_perm_vertexCover_identity {V : Nat}
    (varOf : Fin (3 * V) → Fin V) (rep : Fin V → Fin (3 * V)) (hrep : ∀ v, varOf (rep v) = v)
    (fOR2 gPerm : (Fin (3 * V) → Bool) → Bool)
    (hfZero : fOR2 vecZero = false)
    (hg : ∀ y, gPerm y = w3ef_inDualCopy varOf y) :
    w3ef_forrSum fOR2 gPerm =
      ((2 ^ (2 * V + 2) : Nat) : Int) * w3ef_satCount (fun z => fOR2 (w3ef_replicate varOf z)) -
      ((2 ^ (3 * V) : Nat) : Int) := by
  have h := w3ef_width3_cnf_dualCopy_exact_identity varOf rep hrep fOR2 gPerm hg
  have hrep0 : w3ef_replicate varOf vecZero = vecZero := funext (fun _ => rfl)
  rw [hrep0, hfZero] at h
  have hexp : 3 * V - V + 2 = 2 * V + 2 := by omega
  rw [hexp] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [h]; poly_ring_r

/-! ### Section 3: Part 3 — Exact `11/4 < 2√2` Three-Step Coupled `L_1`-Contraction & Bent Impossibility (`Theorem 1.4`) -/

/-- Exact 3-coordinate integer vector in `Z^3` for width-3 ROBP transfer analysis. -/
structure W3efVec where
  v0 : Int
  v1 : Int
  v2 : Int
  deriving DecidableEq

/-- `L_1`-norm `‖u‖_1 = |u_0| + |u_1| + |u_2|` on `Z^3`. -/
def W3efVec.l1 (u : W3efVec) : Int :=
  w3ef_abs u.v0 + w3ef_abs u.v1 + w3ef_abs u.v2

/-- Zero-sum hyperplane `W = {u ∈ Z^3 : u_0 + u_1 + u_2 = 0}`. -/
def W3efVec.inW (u : W3efVec) : Prop :=
  u.v0 + u.v1 + u.v2 = 0

/-- Entrywise nonnegativity cone (`u_0, u_1, u_2 ≥ 0`). -/
def W3efVec.nonneg (u : W3efVec) : Prop :=
  0 ≤ u.v0 ∧ 0 ≤ u.v1 ∧ 0 ≤ u.v2

def W3efVec.add (u v : W3efVec) : W3efVec := ⟨u.v0 + v.v0, u.v1 + v.v1, u.v2 + v.v2⟩
def W3efVec.sub (u v : W3efVec) : W3efVec := ⟨u.v0 - v.v0, u.v1 - v.v1, u.v2 - v.v2⟩
def W3efVec.neg (u : W3efVec) : W3efVec := ⟨-u.v0, -u.v1, -u.v2⟩
def W3efVec.smul (c : Int) (u : W3efVec) : W3efVec := ⟨c * u.v0, c * u.v1, c * u.v2⟩
def W3efVec.dot (u v : W3efVec) : Int := u.v0 * v.v0 + u.v1 * v.v1 + u.v2 * v.v2

theorem W3efVec.l1_nonneg (u : W3efVec) : 0 ≤ u.l1 := by
  unfold W3efVec.l1
  have h0 := w3ef_abs_nonneg u.v0
  have h1 := w3ef_abs_nonneg u.v1
  have h2 := w3ef_abs_nonneg u.v2
  omega

theorem W3efVec.l1_neg (u : W3efVec) : u.neg.l1 = u.l1 := by
  unfold W3efVec.l1 W3efVec.neg
  rw [w3ef_abs_neg, w3ef_abs_neg, w3ef_abs_neg]

theorem W3efVec.l1_add_le (u v : W3efVec) : (u.add v).l1 ≤ u.l1 + v.l1 := by
  unfold W3efVec.l1 W3efVec.add
  dsimp only
  have h0 := w3ef_abs_add_le u.v0 v.v0
  have h1 := w3ef_abs_add_le u.v1 v.v1
  have h2 := w3ef_abs_add_le u.v2 v.v2
  omega

theorem W3efVec.l1_smul {c : Int} (hc : 0 ≤ c) (u : W3efVec) : (u.smul c).l1 = c * u.l1 := by
  unfold W3efVec.l1 W3efVec.smul
  dsimp only
  rw [w3ef_abs_mul, w3ef_abs_mul, w3ef_abs_mul, w3ef_abs_of_nonneg hc]
  poly_ring_r

theorem W3efVec.abs_dot_bsign_le_l1 (u : W3efVec) (out : Fin 3 → Bool) :
    w3ef_abs (u.dot ⟨bsign (out ⟨0, by decide⟩), bsign (out ⟨1, by decide⟩), bsign (out ⟨2, by decide⟩)⟩) ≤
      u.l1 := by
  unfold W3efVec.dot W3efVec.l1
  dsimp only
  have h1 := w3ef_abs_add_le (u.v0 * bsign (out ⟨0, by decide⟩) + u.v1 * bsign (out ⟨1, by decide⟩))
    (u.v2 * bsign (out ⟨2, by decide⟩))
  have h2 := w3ef_abs_add_le (u.v0 * bsign (out ⟨0, by decide⟩)) (u.v1 * bsign (out ⟨1, by decide⟩))
  rw [w3ef_abs_mul u.v2, w3ef_abs_bsign, mul_one] at h1
  rw [w3ef_abs_mul u.v0, w3ef_abs_mul u.v1, w3ef_abs_bsign, w3ef_abs_bsign, mul_one, mul_one] at h2
  omega

/-- The 6 elements of the symmetric group `S_3` acting on `Fin 3`. -/
inductive W3efPerm3 where
  | p012 | p021 | p102 | p120 | p201 | p210
  deriving DecidableEq

def W3efPerm3.eval : W3efPerm3 → Fin 3 → Fin 3
  | .p012, i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩
  | .p021, i => match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨1, by decide⟩
  | .p102, i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨2, by decide⟩
  | .p120, i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | .p201, i => match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨0, by decide⟩ | _ => ⟨1, by decide⟩
  | .p210, i => match i.val with | 0 => ⟨2, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩

def W3efPerm3.inv : W3efPerm3 → W3efPerm3
  | .p012 => .p012
  | .p021 => .p021
  | .p102 => .p102
  | .p120 => .p201
  | .p201 => .p120
  | .p210 => .p210

def W3efPerm3.permVec (p : W3efPerm3) (u : W3efVec) : W3efVec :=
  match p with
  | .p012 => ⟨u.v0, u.v1, u.v2⟩
  | .p021 => ⟨u.v0, u.v2, u.v1⟩
  | .p102 => ⟨u.v1, u.v0, u.v2⟩
  | .p120 => ⟨u.v1, u.v2, u.v0⟩
  | .p201 => ⟨u.v2, u.v0, u.v1⟩
  | .p210 => ⟨u.v2, u.v1, u.v0⟩

theorem W3efPerm3.permVec_l1 (p : W3efPerm3) (u : W3efVec) : (p.permVec u).l1 = u.l1 := by
  cases p <;> (unfold W3efPerm3.permVec W3efVec.l1; dsimp only; try omega)

theorem W3efPerm3.permVec_neg (p : W3efPerm3) (u : W3efVec) :
    p.permVec u.neg = (p.permVec u).neg := by
  cases p <;> rfl

/-- Canonical extreme vector `u_A = (1, -1, 0) ∈ W` (`‖u_A‖_1 = 2`). -/
def w3ef_uA : W3efVec := ⟨1, -1, 0⟩

/-- **Hexagon Conic Decomposition Lemma (`w3ef_hexagon_decomp`)**:
    Every integer vector `u ∈ W = {u_0 + u_1 + u_2 = 0}` decomposes as a nonnegative conic
    combination `u = c_1 · (p_1 u_A) + c_2 · (p_2 u_A)` of two `S_3`-permutations of `u_A = (1, -1, 0)`
    with exact `L_1`-additivity `u.l1 = 2 * c_1 + 2 * c_2`. -/
theorem w3ef_hexagon_decomp (u : W3efVec) (hW : u.inW) :
    ∃ (c1 c2 : Int) (p1 p2 : W3efPerm3),
      0 ≤ c1 ∧ 0 ≤ c2 ∧
      u = ((p1.permVec w3ef_uA).smul c1).add ((p2.permVec w3ef_uA).smul c2) ∧
      u.l1 = 2 * c1 + 2 * c2 := by
  rcases u with ⟨a, b, c⟩
  unfold W3efVec.inW at hW
  dsimp only at hW
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · refine ⟨a, b, .p021, .p201, ha, hb, ?_, ?_⟩
      · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
      · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonneg ha, w3ef_abs_of_nonneg hb, w3ef_abs_of_nonpos (by omega)]; omega
    · by_cases hc : 0 ≤ c
      · refine ⟨a, c, .p012, .p210, ha, hc, ?_, ?_⟩
        · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
        · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonneg ha, w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonneg hc]; omega
      · refine ⟨-b, -c, .p012, .p021, by omega, by omega, ?_, ?_⟩
        · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
        · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonneg ha, w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonpos (by omega)]; omega
  · by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · refine ⟨b, c, .p102, .p120, hb, hc, ?_, ?_⟩
        · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
        · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonneg hb, w3ef_abs_of_nonneg hc]; omega
      · refine ⟨-a, -c, .p102, .p201, by omega, by omega, ?_, ?_⟩
        · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
        · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonneg hb, w3ef_abs_of_nonpos (by omega)]; omega
    · refine ⟨-a, -b, .p120, .p210, by omega, by omega, ?_, ?_⟩
      · simp [W3efPerm3.permVec, w3ef_uA, W3efVec.smul, W3efVec.add]; omega
      · unfold W3efVec.l1; dsimp only; rw [w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonpos (by omega), w3ef_abs_of_nonneg (by omega)]; omega

/-- Transition map `T : Fin 3 → Fin 3` represented explicitly by its 3 outputs (`|T_3| = 27`). -/
structure W3efMap3 where
  t0 : Fin 3
  t1 : Fin 3
  t2 : Fin 3
  deriving DecidableEq

/-- Transition layer `(T_0, T_1) ∈ T_3 × T_3` of a width-3 ROBP (`|T_3 × T_3| = 729`). -/
structure W3efLayer3 where
  m0 : W3efMap3
  m1 : W3efMap3
  deriving DecidableEq

def W3efMap3.ofFn (f : Fin 3 → Fin 3) : W3efMap3 :=
  ⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩⟩

def W3efMap3.eval (m : W3efMap3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => m.t0
  | 1 => m.t1
  | _ => m.t2

def W3efLayer3.ofStep (f : Bool → Fin 3 → Fin 3) : W3efLayer3 :=
  ⟨W3efMap3.ofFn (f false), W3efMap3.ofFn (f true)⟩

/-- Row-vector right-multiplication `u^T A_m` for a `0-1` row-stochastic transition map `m ∈ T_3`. -/
def w3ef_applyMap (m : W3efMap3) (u : W3efVec) : W3efVec :=
  { v0 := (if m.t0.val = 0 then u.v0 else 0) + (if m.t1.val = 0 then u.v1 else 0) + (if m.t2.val = 0 then u.v2 else 0),
    v1 := (if m.t0.val = 1 then u.v0 else 0) + (if m.t1.val = 1 then u.v1 else 0) + (if m.t2.val = 1 then u.v2 else 0),
    v2 := (if m.t0.val = 2 then u.v0 else 0) + (if m.t1.val = 2 then u.v1 else 0) + (if m.t2.val = 2 then u.v2 else 0) }

/-- Scaled Walsh layer operators `M_{2,0} = A_0 + A_1` and `M_{2,1} = A_0 - A_1`. -/
def w3ef_step0 (L : W3efLayer3) (u : W3efVec) : W3efVec :=
  (w3ef_applyMap L.m0 u).add (w3ef_applyMap L.m1 u)

def w3ef_step1 (L : W3efLayer3) (u : W3efVec) : W3efVec :=
  (w3ef_applyMap L.m0 u).sub (w3ef_applyMap L.m1 u)

/-- Scaled 1-step, 2-step, and 3-step `L_1`-branch sums on `Z^3`. -/
def w3ef_step1L1 (L : W3efLayer3) (u : W3efVec) : Int :=
  (w3ef_step0 L u).l1 + (w3ef_step1 L u).l1

def w3ef_step2L1 (L1 L2 : W3efLayer3) (u : W3efVec) : Int :=
  w3ef_step1L1 L2 (w3ef_step0 L1 u) + w3ef_step1L1 L2 (w3ef_step1 L1 u)

def w3ef_step3L1 (L1 L2 L3 : W3efLayer3) (u : W3efVec) : Int :=
  w3ef_step2L1 L2 L3 (w3ef_step0 L1 u) + w3ef_step2L1 L2 L3 (w3ef_step1 L1 u)

private theorem w3ef_ite_add (P : Prop) [d : Decidable P] (a b : Int) :
    @ite Int P d (a + b) 0 = @ite Int P d a 0 + @ite Int P d b 0 := by
  cases d
  · rfl
  · rfl

private theorem w3ef_ite_neg (P : Prop) [d : Decidable P] (a : Int) :
    @ite Int P d (-a) 0 = -(@ite Int P d a 0) := by
  cases d
  · rfl
  · rfl

private theorem w3ef_ite_smul (P : Prop) [d : Decidable P] (c a : Int) :
    @ite Int P d (c * a) 0 = c * (@ite Int P d a 0) := by
  cases d
  · exact (Int.mul_zero c).symm
  · rfl

private theorem w3ef_ite_nonneg (P : Prop) [d : Decidable P] {a : Int} (ha : 0 ≤ a) :
    0 ≤ @ite Int P d a 0 := by
  cases d
  · exact Int.le_refl 0
  · exact ha

private theorem w3ef_ite_sum3 (t : Fin 3) (a : Int) :
    (if t.val = 0 then a else 0) + (if t.val = 1 then a else 0) + (if t.val = 2 then a else 0) = a := by
  rcases t with ⟨v, hv⟩
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;> omega

theorem w3ef_applyMap_add (m : W3efMap3) (u v : W3efVec) :
    w3ef_applyMap m (u.add v) = (w3ef_applyMap m u).add (w3ef_applyMap m v) := by
  unfold w3ef_applyMap W3efVec.add
  dsimp only
  simp only [w3ef_ite_add]
  congr 1 <;> omega

theorem w3ef_applyMap_neg (m : W3efMap3) (u : W3efVec) :
    w3ef_applyMap m u.neg = (w3ef_applyMap m u).neg := by
  unfold w3ef_applyMap W3efVec.neg
  dsimp only
  simp only [w3ef_ite_neg]
  congr 1 <;> omega

theorem w3ef_applyMap_smul (m : W3efMap3) (c : Int) (u : W3efVec) :
    w3ef_applyMap m (u.smul c) = (w3ef_applyMap m u).smul c := by
  have hd2 : ∀ x y : Int, c * x + c * y = c * (x + y) := fun x y => by poly_ring_r
  unfold w3ef_applyMap W3efVec.smul
  dsimp only
  simp only [w3ef_ite_smul, hd2]

theorem w3ef_applyMap_sum (m : W3efMap3) (u : W3efVec) :
    (w3ef_applyMap m u).v0 + (w3ef_applyMap m u).v1 + (w3ef_applyMap m u).v2 =
      u.v0 + u.v1 + u.v2 := by
  have h0 := w3ef_ite_sum3 m.t0 u.v0
  have h1 := w3ef_ite_sum3 m.t1 u.v1
  have h2 := w3ef_ite_sum3 m.t2 u.v2
  unfold w3ef_applyMap
  dsimp only
  omega

theorem w3ef_applyMap_nonneg (m : W3efMap3) {u : W3efVec} (h : u.nonneg) :
    (w3ef_applyMap m u).nonneg := by
  rcases h with ⟨hu0, hu1, hu2⟩
  unfold w3ef_applyMap W3efVec.nonneg
  dsimp only
  have a00 := w3ef_ite_nonneg (m.t0.val = 0) hu0
  have a10 := w3ef_ite_nonneg (m.t1.val = 0) hu1
  have a20 := w3ef_ite_nonneg (m.t2.val = 0) hu2
  have a01 := w3ef_ite_nonneg (m.t0.val = 1) hu0
  have a11 := w3ef_ite_nonneg (m.t1.val = 1) hu1
  have a21 := w3ef_ite_nonneg (m.t2.val = 1) hu2
  have a02 := w3ef_ite_nonneg (m.t0.val = 2) hu0
  have a12 := w3ef_ite_nonneg (m.t1.val = 2) hu1
  have a22 := w3ef_ite_nonneg (m.t2.val = 2) hu2
  exact ⟨by omega, by omega, by omega⟩

theorem w3ef_step0_inW (L : W3efLayer3) {u : W3efVec} (h : u.inW) : (w3ef_step0 L u).inW := by
  unfold W3efVec.inW w3ef_step0 W3efVec.add
  dsimp only
  have h0 := w3ef_applyMap_sum L.m0 u
  have h1 := w3ef_applyMap_sum L.m1 u
  unfold W3efVec.inW at h
  omega

theorem w3ef_step1_inW (L : W3efLayer3) (u : W3efVec) : (w3ef_step1 L u).inW := by
  unfold W3efVec.inW w3ef_step1 W3efVec.sub
  dsimp only
  have h0 := w3ef_applyMap_sum L.m0 u
  have h1 := w3ef_applyMap_sum L.m1 u
  omega

theorem w3ef_step0_nonneg (L : W3efLayer3) {u : W3efVec} (h : u.nonneg) :
    (w3ef_step0 L u).nonneg := by
  have h0 := w3ef_applyMap_nonneg L.m0 h
  have h1 := w3ef_applyMap_nonneg L.m1 h
  unfold W3efVec.nonneg w3ef_step0 W3efVec.add at *
  dsimp only at *
  exact ⟨by omega, by omega, by omega⟩

theorem w3ef_step0_nonneg_l1 (L : W3efLayer3) {u : W3efVec} (h : u.nonneg) :
    (w3ef_step0 L u).l1 = 2 * u.l1 := by
  have hn := w3ef_step0_nonneg L h
  have h0 := w3ef_applyMap_sum L.m0 u
  have h1 := w3ef_applyMap_sum L.m1 u
  unfold W3efVec.nonneg at h hn
  unfold W3efVec.l1 w3ef_step0 W3efVec.add at *
  dsimp only at *
  rw [w3ef_abs_of_nonneg hn.1, w3ef_abs_of_nonneg hn.2.1, w3ef_abs_of_nonneg hn.2.2,
      w3ef_abs_of_nonneg h.1, w3ef_abs_of_nonneg h.2.1, w3ef_abs_of_nonneg h.2.2]
  omega

theorem w3ef_step1_nonneg_l1_le (L : W3efLayer3) {u : W3efVec} (h : u.nonneg) :
    (w3ef_step1 L u).l1 ≤ 2 * u.l1 := by
  have h0n := w3ef_applyMap_nonneg L.m0 h
  have h1n := w3ef_applyMap_nonneg L.m1 h
  have h0s := w3ef_applyMap_sum L.m0 u
  have h1s := w3ef_applyMap_sum L.m1 u
  unfold W3efVec.nonneg at h h0n h1n
  unfold W3efVec.l1 w3ef_step1 W3efVec.sub
  dsimp only
  have ha0 := w3ef_abs_sub_le (w3ef_applyMap L.m0 u).v0 (w3ef_applyMap L.m1 u).v0
  have ha1 := w3ef_abs_sub_le (w3ef_applyMap L.m0 u).v1 (w3ef_applyMap L.m1 u).v1
  have ha2 := w3ef_abs_sub_le (w3ef_applyMap L.m0 u).v2 (w3ef_applyMap L.m1 u).v2
  rw [w3ef_abs_of_nonneg h0n.1, w3ef_abs_of_nonneg h1n.1] at ha0
  rw [w3ef_abs_of_nonneg h0n.2.1, w3ef_abs_of_nonneg h1n.2.1] at ha1
  rw [w3ef_abs_of_nonneg h0n.2.2, w3ef_abs_of_nonneg h1n.2.2] at ha2
  rw [w3ef_abs_of_nonneg h.1, w3ef_abs_of_nonneg h.2.1, w3ef_abs_of_nonneg h.2.2]
  omega

theorem w3ef_step0_add (L : W3efLayer3) (u v : W3efVec) :
    w3ef_step0 L (u.add v) = (w3ef_step0 L u).add (w3ef_step0 L v) := by
  unfold w3ef_step0
  rw [w3ef_applyMap_add, w3ef_applyMap_add]
  unfold W3efVec.add
  dsimp only
  congr 1 <;> omega

theorem w3ef_step1_add (L : W3efLayer3) (u v : W3efVec) :
    w3ef_step1 L (u.add v) = (w3ef_step1 L u).add (w3ef_step1 L v) := by
  unfold w3ef_step1
  rw [w3ef_applyMap_add, w3ef_applyMap_add]
  unfold W3efVec.add W3efVec.sub
  dsimp only
  congr 1 <;> omega

theorem w3ef_step0_neg (L : W3efLayer3) (u : W3efVec) :
    w3ef_step0 L u.neg = (w3ef_step0 L u).neg := by
  unfold w3ef_step0
  rw [w3ef_applyMap_neg, w3ef_applyMap_neg]
  unfold W3efVec.add W3efVec.neg
  dsimp only
  congr 1 <;> omega

theorem w3ef_step1_neg (L : W3efLayer3) (u : W3efVec) :
    w3ef_step1 L u.neg = (w3ef_step1 L u).neg := by
  unfold w3ef_step1
  rw [w3ef_applyMap_neg, w3ef_applyMap_neg]
  unfold W3efVec.sub W3efVec.neg
  dsimp only
  congr 1 <;> omega

theorem w3ef_step0_smul (L : W3efLayer3) (c : Int) (u : W3efVec) :
    w3ef_step0 L (u.smul c) = (w3ef_step0 L u).smul c := by
  have hd : ∀ x y : Int, c * x + c * y = c * (x + y) := fun x y => by poly_ring_r
  unfold w3ef_step0
  rw [w3ef_applyMap_smul, w3ef_applyMap_smul]
  unfold W3efVec.add W3efVec.smul; simp [hd]

theorem w3ef_step1_smul (L : W3efLayer3) (c : Int) (u : W3efVec) :
    w3ef_step1 L (u.smul c) = (w3ef_step1 L u).smul c := by
  have hd : ∀ x y : Int, c * x - c * y = c * (x - y) := fun x y => by poly_ring_r
  unfold w3ef_step1
  rw [w3ef_applyMap_smul, w3ef_applyMap_smul]
  unfold W3efVec.sub W3efVec.smul; simp [hd]

theorem w3ef_step1L1_neg (L : W3efLayer3) (u : W3efVec) : w3ef_step1L1 L u.neg = w3ef_step1L1 L u := by
  unfold w3ef_step1L1
  rw [w3ef_step0_neg, w3ef_step1_neg, W3efVec.l1_neg, W3efVec.l1_neg]

theorem w3ef_step1L1_add_le (L : W3efLayer3) (u v : W3efVec) :
    w3ef_step1L1 L (u.add v) ≤ w3ef_step1L1 L u + w3ef_step1L1 L v := by
  unfold w3ef_step1L1
  rw [w3ef_step0_add, w3ef_step1_add]
  have h0 := W3efVec.l1_add_le (w3ef_step0 L u) (w3ef_step0 L v)
  have h1 := W3efVec.l1_add_le (w3ef_step1 L u) (w3ef_step1 L v)
  omega

theorem w3ef_step1L1_smul (L : W3efLayer3) {c : Int} (hc : 0 ≤ c) (u : W3efVec) :
    w3ef_step1L1 L (u.smul c) = c * w3ef_step1L1 L u := by
  unfold w3ef_step1L1
  rw [w3ef_step0_smul, w3ef_step1_smul, W3efVec.l1_smul hc, W3efVec.l1_smul hc]
  poly_ring_r

theorem w3ef_step2L1_neg (L1 L2 : W3efLayer3) (u : W3efVec) :
    w3ef_step2L1 L1 L2 u.neg = w3ef_step2L1 L1 L2 u := by
  unfold w3ef_step2L1
  rw [w3ef_step0_neg, w3ef_step1_neg, w3ef_step1L1_neg, w3ef_step1L1_neg]

theorem w3ef_step2L1_add_le (L1 L2 : W3efLayer3) (u v : W3efVec) :
    w3ef_step2L1 L1 L2 (u.add v) ≤ w3ef_step2L1 L1 L2 u + w3ef_step2L1 L1 L2 v := by
  unfold w3ef_step2L1
  rw [w3ef_step0_add, w3ef_step1_add]
  have h0 := w3ef_step1L1_add_le L2 (w3ef_step0 L1 u) (w3ef_step0 L1 v)
  have h1 := w3ef_step1L1_add_le L2 (w3ef_step1 L1 u) (w3ef_step1 L1 v)
  omega

theorem w3ef_step2L1_smul (L1 L2 : W3efLayer3) {c : Int} (hc : 0 ≤ c) (u : W3efVec) :
    w3ef_step2L1 L1 L2 (u.smul c) = c * w3ef_step2L1 L1 L2 u := by
  unfold w3ef_step2L1
  rw [w3ef_step0_smul, w3ef_step1_smul, w3ef_step1L1_smul L2 hc, w3ef_step1L1_smul L2 hc]
  poly_ring_r

theorem w3ef_step3L1_add_le (L1 L2 L3 : W3efLayer3) (u v : W3efVec) :
    w3ef_step3L1 L1 L2 L3 (u.add v) ≤ w3ef_step3L1 L1 L2 L3 u + w3ef_step3L1 L1 L2 L3 v := by
  unfold w3ef_step3L1
  rw [w3ef_step0_add, w3ef_step1_add]
  have h0 := w3ef_step2L1_add_le L2 L3 (w3ef_step0 L1 u) (w3ef_step0 L1 v)
  have h1 := w3ef_step2L1_add_le L2 L3 (w3ef_step1 L1 u) (w3ef_step1 L1 v)
  omega

theorem w3ef_step3L1_smul (L1 L2 L3 : W3efLayer3) {c : Int} (hc : 0 ≤ c) (u : W3efVec) :
    w3ef_step3L1 L1 L2 L3 (u.smul c) = c * w3ef_step3L1 L1 L2 L3 u := by
  unfold w3ef_step3L1
  rw [w3ef_step0_smul, w3ef_step1_smul, w3ef_step2L1_smul L2 L3 hc, w3ef_step2L1_smul L2 L3 hc]
  poly_ring_r

/-- Input and output `S_3`-relabeling of transition maps and layers. -/
def W3efPerm3.precompMap (p : W3efPerm3) (m : W3efMap3) : W3efMap3 :=
  match p with
  | .p012 => ⟨m.t0, m.t1, m.t2⟩
  | .p021 => ⟨m.t0, m.t2, m.t1⟩
  | .p102 => ⟨m.t1, m.t0, m.t2⟩
  | .p120 => ⟨m.t1, m.t2, m.t0⟩
  | .p201 => ⟨m.t2, m.t0, m.t1⟩
  | .p210 => ⟨m.t2, m.t1, m.t0⟩

def W3efPerm3.postcompMap (p : W3efPerm3) (m : W3efMap3) : W3efMap3 :=
  ⟨p.eval m.t0, p.eval m.t1, p.eval m.t2⟩

def W3efPerm3.precompLayer (p : W3efPerm3) (L : W3efLayer3) : W3efLayer3 :=
  ⟨p.precompMap L.m0, p.precompMap L.m1⟩

def W3efPerm3.postcompLayer (p : W3efPerm3) (L : W3efLayer3) : W3efLayer3 :=
  ⟨p.postcompMap L.m0, p.postcompMap L.m1⟩

theorem w3ef_applyMap_permVec (p : W3efPerm3) (m : W3efMap3) (u : W3efVec) :
    w3ef_applyMap m (p.permVec u) = w3ef_applyMap (p.inv.precompMap m) u := by
  cases p <;> (unfold W3efPerm3.permVec W3efPerm3.inv W3efPerm3.precompMap w3ef_applyMap; dsimp only; try (congr 1 <;> omega))

private theorem w3ef_ite_postcomp0 (p : W3efPerm3) (t : Fin 3) (x : Int) :
    (if (p.eval t).val = 0 then x else 0) = if t.val = (p.inv.eval ⟨0, by decide⟩).val then x else 0 := by
  rcases t with ⟨tv, htv⟩
  have ht : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  cases p <;> rcases ht with rfl | rfl | rfl <;> rfl

private theorem w3ef_ite_postcomp1 (p : W3efPerm3) (t : Fin 3) (x : Int) :
    (if (p.eval t).val = 1 then x else 0) = if t.val = (p.inv.eval ⟨1, by decide⟩).val then x else 0 := by
  rcases t with ⟨tv, htv⟩
  have ht : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  cases p <;> rcases ht with rfl | rfl | rfl <;> rfl

private theorem w3ef_ite_postcomp2 (p : W3efPerm3) (t : Fin 3) (x : Int) :
    (if (p.eval t).val = 2 then x else 0) = if t.val = (p.inv.eval ⟨2, by decide⟩).val then x else 0 := by
  rcases t with ⟨tv, htv⟩
  have ht : tv = 0 ∨ tv = 1 ∨ tv = 2 := by omega
  cases p <;> rcases ht with rfl | rfl | rfl <;> rfl

theorem w3ef_applyMap_postcomp (p : W3efPerm3) (m : W3efMap3) (u : W3efVec) :
    w3ef_applyMap (p.postcompMap m) u = p.inv.permVec (w3ef_applyMap m u) := by
  unfold W3efPerm3.postcompMap w3ef_applyMap
  dsimp only
  rw [w3ef_ite_postcomp0 p m.t0 u.v0, w3ef_ite_postcomp0 p m.t1 u.v1, w3ef_ite_postcomp0 p m.t2 u.v2,
      w3ef_ite_postcomp1 p m.t0 u.v0, w3ef_ite_postcomp1 p m.t1 u.v1, w3ef_ite_postcomp1 p m.t2 u.v2,
      w3ef_ite_postcomp2 p m.t0 u.v0, w3ef_ite_postcomp2 p m.t1 u.v1, w3ef_ite_postcomp2 p m.t2 u.v2]
  cases p <;> rfl

theorem w3ef_step0_permVec (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step0 L (p.permVec u) = w3ef_step0 (p.inv.precompLayer L) u := by
  unfold w3ef_step0 W3efPerm3.precompLayer
  rw [w3ef_applyMap_permVec, w3ef_applyMap_permVec]

theorem w3ef_step1_permVec (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step1 L (p.permVec u) = w3ef_step1 (p.inv.precompLayer L) u := by
  unfold w3ef_step1 W3efPerm3.precompLayer
  rw [w3ef_applyMap_permVec, w3ef_applyMap_permVec]

theorem w3ef_step0_postcomp (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step0 (p.postcompLayer L) u = p.inv.permVec (w3ef_step0 L u) := by
  unfold w3ef_step0 W3efPerm3.postcompLayer
  rw [w3ef_applyMap_postcomp, w3ef_applyMap_postcomp]
  cases p <;> rfl

theorem w3ef_step1_postcomp (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step1 (p.postcompLayer L) u = p.inv.permVec (w3ef_step1 L u) := by
  unfold w3ef_step1 W3efPerm3.postcompLayer
  rw [w3ef_applyMap_postcomp, w3ef_applyMap_postcomp]
  cases p <;> rfl

theorem w3ef_step1L1_permVec (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step1L1 L (p.permVec u) = w3ef_step1L1 (p.inv.precompLayer L) u := by
  unfold w3ef_step1L1
  rw [w3ef_step0_permVec, w3ef_step1_permVec]

theorem w3ef_step1L1_postcomp (p : W3efPerm3) (L : W3efLayer3) (u : W3efVec) :
    w3ef_step1L1 (p.postcompLayer L) u = w3ef_step1L1 L u := by
  unfold w3ef_step1L1
  rw [w3ef_step0_postcomp, w3ef_step1_postcomp, W3efPerm3.permVec_l1, W3efPerm3.permVec_l1]

theorem w3ef_step2L1_permVec (p : W3efPerm3) (L1 L2 : W3efLayer3) (u : W3efVec) :
    w3ef_step2L1 L1 L2 (p.permVec u) = w3ef_step2L1 (p.inv.precompLayer L1) L2 u := by
  unfold w3ef_step2L1
  rw [w3ef_step0_permVec, w3ef_step1_permVec]

theorem w3ef_step3L1_permVec (p : W3efPerm3) (L1 L2 L3 : W3efLayer3) (u : W3efVec) :
    w3ef_step3L1 L1 L2 L3 (p.permVec u) = w3ef_step3L1 (p.inv.precompLayer L1) L2 L3 u := by
  unfold w3ef_step3L1
  rw [w3ef_step0_permVec, w3ef_step1_permVec]

/-- The 5 canonical `S_3`-output orbits of `T_3`: bijection `(0,1,2)`, three rank-2 merges,
    and constant `(0,0,0)`. Reduces every `729`-case layer check to `5 × 27 = 135` cases. -/
inductive W3efCanonMap3 where
  | c012 | c001 | c010 | c100 | c000
  deriving DecidableEq

def W3efCanonMap3.toMap : W3efCanonMap3 → W3efMap3
  | .c012 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
  | .c001 => ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩
  | .c010 => ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  | .c100 => ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  | .c000 => ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

private def w3ef_allPerm3 : List W3efPerm3 := [.p012, .p021, .p102, .p120, .p201, .p210]
private def w3ef_allCanon3 : List W3efCanonMap3 := [.c012, .c001, .c010, .c100, .c000]
private def w3ef_allFin3 : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

private theorem w3ef_fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem w3ef_mem_allFin3 (x : Fin 3) : x ∈ w3ef_allFin3 := by
  rcases w3ef_fin3_cases x with rfl | rfl | rfl
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private theorem w3ef_mem_allCanon3 (c : W3efCanonMap3) : c ∈ w3ef_allCanon3 := by
  cases c
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))

private def w3ef_forAll27 (f : Fin 3 → Fin 3 → Fin 3 → Bool) : Bool :=
  w3ef_allFin3.all (fun b0 =>
    w3ef_allFin3.all (fun b1 =>
      w3ef_allFin3.all (fun b2 => f b0 b1 b2)))

private theorem w3ef_of_forAll27 {f : Fin 3 → Fin 3 → Fin 3 → Bool}
    (h : w3ef_forAll27 f = true) (b0 b1 b2 : Fin 3) : f b0 b1 b2 = true := by
  have h1 := List.all_eq_true.mp h b0 (w3ef_mem_allFin3 b0)
  have h2 := List.all_eq_true.mp h1 b1 (w3ef_mem_allFin3 b1)
  exact List.all_eq_true.mp h2 b2 (w3ef_mem_allFin3 b2)

private def w3ef_forAllCanon135 (f : W3efCanonMap3 → Fin 3 → Fin 3 → Fin 3 → Bool) : Bool :=
  w3ef_allCanon3.all (fun c => w3ef_forAll27 (f c))

private theorem w3ef_of_forAllCanon135 {f : W3efCanonMap3 → Fin 3 → Fin 3 → Fin 3 → Bool}
    (h : w3ef_forAllCanon135 f = true) (c : W3efCanonMap3) (b0 b1 b2 : Fin 3) :
    f c b0 b1 b2 = true :=
  w3ef_of_forAll27 (List.all_eq_true.mp h c (w3ef_mem_allCanon3 c)) b0 b1 b2

/-- Constructive `S_3`-canonicalizer for any `m ∈ T_3` (checked on all 27 maps by kernel `decide`). -/
private def w3ef_canonCheck (t0 t1 t2 : Fin 3) : Bool :=
  let m : W3efMap3 := ⟨t0, t1, t2⟩
  w3ef_allPerm3.any (fun p => w3ef_allCanon3.any (fun c => p.postcompMap m == c.toMap))

private theorem w3ef_canonCheck_all : ∀ t0 t1 t2 : Fin 3, w3ef_canonCheck t0 t1 t2 = true := by
  decide

theorem w3ef_canonMap3_exists (m : W3efMap3) :
    ∃ (p : W3efPerm3) (c : W3efCanonMap3), p.postcompMap m = c.toMap := by
  have h := w3ef_canonCheck_all m.t0 m.t1 m.t2
  unfold w3ef_canonCheck at h
  rw [List.any_eq_true] at h
  obtain ⟨p, _, hp⟩ := h
  rw [List.any_eq_true] at hp
  obtain ⟨c, _, hc⟩ := hp
  exact ⟨p, c, eq_of_beq hc⟩

/-! #### Exact 1-Step Bound (`≤ 3/2`) & `S1_crit` Classification (`81` kernel cases) -/

private def w3ef_eqSigned (v u : W3efVec) : Bool :=
  (v == u) || (v == u.neg)

private theorem w3ef_step1L1_of_eqSigned {L : W3efLayer3} {v u : W3efVec}
    (h : w3ef_eqSigned v u = true) : w3ef_step1L1 L v = w3ef_step1L1 L u := by
  unfold w3ef_eqSigned at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rw [eq_of_beq h1]
  · rw [eq_of_beq h2, w3ef_step1L1_neg]

private theorem w3ef_step2L1_of_eqSigned {L1 L2 : W3efLayer3} {v u : W3efVec}
    (h : w3ef_eqSigned v u = true) : w3ef_step2L1 L1 L2 v = w3ef_step2L1 L1 L2 u := by
  unfold w3ef_eqSigned at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rw [eq_of_beq h1]
  · rw [eq_of_beq h2, w3ef_step2L1_neg]

/-- Canonical critical 1-step pair `S1[1] = ((2, -1, -1), (0, -1, 1))`. -/
def w3ef_S1v0 : W3efVec := ⟨2, -1, -1⟩
def w3ef_S1v1 : W3efVec := ⟨0, -1, 1⟩

private def w3ef_s1MatchesCrit (v0 v1 : W3efVec) : Bool :=
  w3ef_allPerm3.any (fun p =>
    let c0 := p.permVec w3ef_S1v0
    let c1 := p.permVec w3ef_S1v1
    (w3ef_eqSigned v0 c0 && w3ef_eqSigned v1 c1) ||
    (w3ef_eqSigned v0 c1 && w3ef_eqSigned v1 c0))

private def w3ef_s1Check (a0 a1 b0 b1 : Fin 3) : Bool :=
  let L : W3efLayer3 := ⟨⟨a0, a1, ⟨0, by decide⟩⟩, ⟨b0, b1, ⟨0, by decide⟩⟩⟩
  let v0 := w3ef_step0 L w3ef_uA
  let v1 := w3ef_step1 L w3ef_uA
  let s := v0.l1 + v1.l1
  decide (s ≤ 6) && (decide (s ≤ 4) || w3ef_s1MatchesCrit v0 v1)

private theorem w3ef_s1Check_all :
    ∀ a0 a1 b0 b1 : Fin 3, w3ef_s1Check a0 a1 b0 b1 = true := by
  decide

private theorem w3ef_step_uA_indep_t2 (L : W3efLayer3) :
    let L' : W3efLayer3 := ⟨⟨L.m0.t0, L.m0.t1, ⟨0, by decide⟩⟩, ⟨L.m1.t0, L.m1.t1, ⟨0, by decide⟩⟩⟩
    w3ef_step0 L w3ef_uA = w3ef_step0 L' w3ef_uA ∧
    w3ef_step1 L w3ef_uA = w3ef_step1 L' w3ef_uA := by
  have hmap : ∀ (m : W3efMap3),
      w3ef_applyMap m w3ef_uA = w3ef_applyMap ⟨m.t0, m.t1, ⟨0, by decide⟩⟩ w3ef_uA := by
    intro m
    unfold w3ef_applyMap w3ef_uA
    simp
  dsimp only
  unfold w3ef_step0 w3ef_step1
  rw [hmap L.m0, hmap L.m1]
  exact ⟨rfl, rfl⟩

/-- Exact 1-step bound `≤ 6 = 3 · ‖u_A‖_1` on `u_A = (1, -1, 0)`. -/
theorem w3ef_one_step_uA_le_6 (L : W3efLayer3) : w3ef_step1L1 L w3ef_uA ≤ 6 := by
  have hc := w3ef_s1Check_all L.m0.t0 L.m0.t1 L.m1.t0 L.m1.t1
  unfold w3ef_s1Check at hc
  rw [Bool.and_eq_true] at hc
  have hle := of_decide_eq_true hc.1
  have hind := w3ef_step_uA_indep_t2 L
  unfold w3ef_step1L1
  rw [hind.1, hind.2]
  exact hle

/-- **Exact 1-Step `L_1`-Contraction Bound (`≤ 3/2`) for ALL `u ∈ W` (`w3ef_one_step_l1_le`)**:
    scaled by 2, `‖u^T (A_0 + A_1)‖_1 + ‖u^T (A_0 - A_1)‖_1 ≤ 3 · ‖u‖_1`. -/
theorem w3ef_one_step_l1_le (L : W3efLayer3) (u : W3efVec) (hW : u.inW) :
    w3ef_step1L1 L u ≤ 3 * u.l1 := by
  obtain ⟨c1, c2, p1, p2, hc1, hc2, hu, hl1⟩ := w3ef_hexagon_decomp u hW
  rw [hl1, hu]
  calc w3ef_step1L1 L (((p1.permVec w3ef_uA).smul c1).add ((p2.permVec w3ef_uA).smul c2))
      ≤ w3ef_step1L1 L ((p1.permVec w3ef_uA).smul c1) +
        w3ef_step1L1 L ((p2.permVec w3ef_uA).smul c2) := w3ef_step1L1_add_le L _ _
    _ = c1 * w3ef_step1L1 (p1.inv.precompLayer L) w3ef_uA +
        c2 * w3ef_step1L1 (p2.inv.precompLayer L) w3ef_uA := by
        rw [w3ef_step1L1_smul L hc1, w3ef_step1L1_smul L hc2,
            w3ef_step1L1_permVec, w3ef_step1L1_permVec]
    _ ≤ c1 * 6 + c2 * 6 := by
        have h1 := Int.mul_le_mul_of_nonneg_left (w3ef_one_step_uA_le_6 (p1.inv.precompLayer L)) hc1
        have h2 := Int.mul_le_mul_of_nonneg_left (w3ef_one_step_uA_le_6 (p2.inv.precompLayer L)) hc2
        omega
    _ = 3 * (2 * c1 + 2 * c2) := by omega

/-! #### Exact 2-Step Bound (`≤ 2`) & Critical Forms `S2[4]`, `S2[6]` (`135` kernel cases each) -/

/-- Canonical critical 2-step 4-tuples `S2[4]` and `S2[6]`. -/
def w3ef_S2_4_a0 : W3efVec := ⟨-3, 0, 3⟩
def w3ef_S2_4_a1 : W3efVec := ⟨-1, 0, 1⟩
def w3ef_S2_4_a2 : W3efVec := ⟨-1, 2, -1⟩

def w3ef_S2_6_b0 : W3efVec := ⟨-3, 1, 2⟩
def w3ef_S2_6_b1 : W3efVec := ⟨-1, 3, -2⟩
def w3ef_S2_6_b2 : W3efVec := ⟨-1, 1, 0⟩

private def w3ef_matchesS2_4 (w0 w1 w2 w3 : W3efVec) : Bool :=
  w3ef_allPerm3.any (fun p =>
    let a0 := p.permVec w3ef_S2_4_a0
    let a1 := p.permVec w3ef_S2_4_a1
    let a2 := p.permVec w3ef_S2_4_a2
    ((w3ef_eqSigned w0 a0 && w3ef_eqSigned w1 a2) || (w3ef_eqSigned w0 a2 && w3ef_eqSigned w1 a0)) &&
    ((w3ef_eqSigned w2 a1 && w3ef_eqSigned w3 a2) || (w3ef_eqSigned w2 a2 && w3ef_eqSigned w3 a1)))

private def w3ef_matchesS2_6 (w0 w1 w2 w3 : W3efVec) : Bool :=
  w3ef_allPerm3.any (fun p =>
    let b0 := p.permVec w3ef_S2_6_b0
    let b1 := p.permVec w3ef_S2_6_b1
    let b2 := p.permVec w3ef_S2_6_b2
    ((w3ef_eqSigned w0 b0 && w3ef_eqSigned w1 b1) || (w3ef_eqSigned w0 b1 && w3ef_eqSigned w1 b0)) &&
    w3ef_eqSigned w2 b2 && w3ef_eqSigned w3 b2)

/-- Step 2 check on `S1_crit` across all `5 × 27 = 135` output-canonicalized layers `L_2`. -/
private def w3ef_s2Check (c : W3efCanonMap3) (b0 b1 b2 : Fin 3) : Bool :=
  let L : W3efLayer3 := ⟨c.toMap, ⟨b0, b1, b2⟩⟩
  let w0 := w3ef_step0 L w3ef_S1v0
  let w1 := w3ef_step1 L w3ef_S1v0
  let w2 := w3ef_step0 L w3ef_S1v1
  let w3 := w3ef_step1 L w3ef_S1v1
  let s := w0.l1 + w1.l1 + w2.l1 + w3.l1
  decide (s ≤ 16) && (decide (s ≤ 14) || w3ef_matchesS2_4 w0 w1 w2 w3 || w3ef_matchesS2_6 w0 w1 w2 w3)

private theorem w3ef_s2Check_all :
    ∀ (c : W3efCanonMap3) (b0 b1 b2 : Fin 3), w3ef_s2Check c b0 b1 b2 = true :=
  w3ef_of_forAllCanon135 (by decide)

/-- Step 3 check on `S2[4]` across all `5 × 27 = 135` output-canonicalized layers `L_3` (`≤ 44`). -/
private def w3ef_s3Check4 (c : W3efCanonMap3) (b0 b1 b2 : Fin 3) : Bool :=
  let L : W3efLayer3 := ⟨c.toMap, ⟨b0, b1, b2⟩⟩
  decide (w3ef_step1L1 L w3ef_S2_4_a0 + w3ef_step1L1 L w3ef_S2_4_a1 +
          w3ef_step1L1 L w3ef_S2_4_a2 + w3ef_step1L1 L w3ef_S2_4_a2 ≤ 44)

private theorem w3ef_s3Check4_all :
    ∀ (c : W3efCanonMap3) (b0 b1 b2 : Fin 3), w3ef_s3Check4 c b0 b1 b2 = true :=
  w3ef_of_forAllCanon135 (by decide)

/-- Step 3 check on `S2[6]` across all `5 × 27 = 135` output-canonicalized layers `L_3` (`≤ 44`). -/
private def w3ef_s3Check6 (c : W3efCanonMap3) (b0 b1 b2 : Fin 3) : Bool :=
  let L : W3efLayer3 := ⟨c.toMap, ⟨b0, b1, b2⟩⟩
  decide (w3ef_step1L1 L w3ef_S2_6_b0 + w3ef_step1L1 L w3ef_S2_6_b1 +
          w3ef_step1L1 L w3ef_S2_6_b2 + w3ef_step1L1 L w3ef_S2_6_b2 ≤ 44)

private theorem w3ef_s3Check6_all :
    ∀ (c : W3efCanonMap3) (b0 b1 b2 : Fin 3), w3ef_s3Check6 c b0 b1 b2 = true :=
  w3ef_of_forAllCanon135 (by decide)

private theorem w3ef_s3_S2_4_bound (L : W3efLayer3) :
    w3ef_step1L1 L w3ef_S2_4_a0 + w3ef_step1L1 L w3ef_S2_4_a1 +
    w3ef_step1L1 L w3ef_S2_4_a2 + w3ef_step1L1 L w3ef_S2_4_a2 ≤ 44 := by
  obtain ⟨p, c, hpc⟩ := w3ef_canonMap3_exists L.m0
  let L' := p.postcompLayer L
  have h1 : L' = ⟨c.toMap, p.postcompMap L.m1⟩ := by
    dsimp [L', W3efPerm3.postcompLayer]; rw [hpc]
  have hinv : ∀ u, w3ef_step1L1 L u = w3ef_step1L1 L' u := fun u => (w3ef_step1L1_postcomp p L u).symm
  rw [hinv, hinv, hinv, h1]
  exact of_decide_eq_true (w3ef_s3Check4_all c (p.postcompMap L.m1).t0 (p.postcompMap L.m1).t1 (p.postcompMap L.m1).t2)

private theorem w3ef_s3_S2_6_bound (L : W3efLayer3) :
    w3ef_step1L1 L w3ef_S2_6_b0 + w3ef_step1L1 L w3ef_S2_6_b1 +
    w3ef_step1L1 L w3ef_S2_6_b2 + w3ef_step1L1 L w3ef_S2_6_b2 ≤ 44 := by
  obtain ⟨p, c, hpc⟩ := w3ef_canonMap3_exists L.m0
  let L' := p.postcompLayer L
  have h1 : L' = ⟨c.toMap, p.postcompMap L.m1⟩ := by
    dsimp [L', W3efPerm3.postcompLayer]; rw [hpc]
  have hinv : ∀ u, w3ef_step1L1 L u = w3ef_step1L1 L' u := fun u => (w3ef_step1L1_postcomp p L u).symm
  rw [hinv, hinv, hinv, h1]
  exact of_decide_eq_true (w3ef_s3Check6_all c (p.postcompMap L.m1).t0 (p.postcompMap L.m1).t1 (p.postcompMap L.m1).t2)

private theorem w3ef_two_step_S1crit_le_16 (L2 : W3efLayer3) :
    w3ef_step1L1 L2 w3ef_S1v0 + w3ef_step1L1 L2 w3ef_S1v1 ≤ 16 := by
  obtain ⟨p, c, hpc⟩ := w3ef_canonMap3_exists L2.m0
  have hinv0 := (w3ef_step1L1_postcomp p L2 w3ef_S1v0).symm
  have hinv1 := (w3ef_step1L1_postcomp p L2 w3ef_S1v1).symm
  rw [hinv0, hinv1]
  rcases hm1 : p.postcompMap L2.m1 with ⟨b0, b1, b2⟩
  have hL : p.postcompLayer L2 = ⟨c.toMap, ⟨b0, b1, b2⟩⟩ := by
    dsimp [W3efPerm3.postcompLayer]; rw [hpc, hm1]
  rw [hL]
  have hc := w3ef_s2Check_all c b0 b1 b2
  unfold w3ef_s2Check at hc
  rw [Bool.and_eq_true] at hc
  have hle := of_decide_eq_true hc.1
  unfold w3ef_step1L1; omega

/-- Exact 2-step bound `≤ 16 = 8 · ‖u_A‖_1` on `u_A`. -/
theorem w3ef_two_step_uA_le_16 (L1 L2 : W3efLayer3) :
    w3ef_step2L1 L1 L2 w3ef_uA ≤ 16 := by
  have hind := w3ef_step_uA_indep_t2 L1
  have hc := w3ef_s1Check_all L1.m0.t0 L1.m0.t1 L1.m1.t0 L1.m1.t1
  unfold w3ef_s1Check at hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hc
  unfold w3ef_step2L1
  rcases hc.2 with hle4 | hcrit
  · have hs4 := of_decide_eq_true hle4
    have huAW : w3ef_uA.inW := rfl
    have h0 := w3ef_one_step_l1_le L2 (w3ef_step0 L1 w3ef_uA) (w3ef_step0_inW L1 huAW)
    have h1 := w3ef_one_step_l1_le L2 (w3ef_step1 L1 w3ef_uA) (w3ef_step1_inW L1 w3ef_uA)
    rw [hind.1] at h0
    rw [hind.2] at h1
    rw [hind.1, hind.2]
    omega
  · unfold w3ef_s1MatchesCrit at hcrit
    rw [List.any_eq_true] at hcrit
    obtain ⟨p, _, hp⟩ := hcrit
    rw [Bool.or_eq_true] at hp
    rw [hind.1, hind.2]
    rcases hp with hdir | hsw
    · rw [Bool.and_eq_true] at hdir
      rw [w3ef_step1L1_of_eqSigned hdir.1, w3ef_step1L1_of_eqSigned hdir.2,
          w3ef_step1L1_permVec, w3ef_step1L1_permVec]
      exact w3ef_two_step_S1crit_le_16 (p.inv.precompLayer L2)
    · rw [Bool.and_eq_true] at hsw
      rw [w3ef_step1L1_of_eqSigned hsw.1, w3ef_step1L1_of_eqSigned hsw.2,
          w3ef_step1L1_permVec, w3ef_step1L1_permVec, add_comm]
      exact w3ef_two_step_S1crit_le_16 (p.inv.precompLayer L2)

/-- **Exact 2-Step `L_1`-Contraction Bound (`≤ 2`) for ALL `u ∈ W` (`w3ef_two_step_l1_le`)**:
    scaled by 4, `∑_{α ∈ {0,1}^2} ‖u^T M_{2,α_1}^{(1)} M_{2,α_2}^{(2)}‖_1 ≤ 8 · ‖u‖_1`. -/
theorem w3ef_two_step_l1_le (L1 L2 : W3efLayer3) (u : W3efVec) (hW : u.inW) :
    w3ef_step2L1 L1 L2 u ≤ 8 * u.l1 := by
  obtain ⟨c1, c2, p1, p2, hc1, hc2, hu, hl1⟩ := w3ef_hexagon_decomp u hW
  rw [hl1, hu]
  calc w3ef_step2L1 L1 L2 (((p1.permVec w3ef_uA).smul c1).add ((p2.permVec w3ef_uA).smul c2))
      ≤ w3ef_step2L1 L1 L2 ((p1.permVec w3ef_uA).smul c1) +
        w3ef_step2L1 L1 L2 ((p2.permVec w3ef_uA).smul c2) := w3ef_step2L1_add_le L1 L2 _ _
    _ = c1 * w3ef_step2L1 (p1.inv.precompLayer L1) L2 w3ef_uA +
        c2 * w3ef_step2L1 (p2.inv.precompLayer L1) L2 w3ef_uA := by
        rw [w3ef_step2L1_smul L1 L2 hc1, w3ef_step2L1_smul L1 L2 hc2,
            w3ef_step2L1_permVec, w3ef_step2L1_permVec]
    _ ≤ c1 * 16 + c2 * 16 := by
        have h1 := Int.mul_le_mul_of_nonneg_left (w3ef_two_step_uA_le_16 (p1.inv.precompLayer L1) L2) hc1
        have h2 := Int.mul_le_mul_of_nonneg_left (w3ef_two_step_uA_le_16 (p2.inv.precompLayer L1) L2) hc2
        omega
    _ = 8 * (2 * c1 + 2 * c2) := by omega

/-- Exact 2-more-step bound (`≤ 44`) from `S1_crit = ((2, -1, -1), (0, -1, 1))`. -/
private theorem w3ef_step2L1_S1crit_le_44 (L2 L3 : W3efLayer3) :
    w3ef_step2L1 L2 L3 w3ef_S1v0 + w3ef_step2L1 L2 L3 w3ef_S1v1 ≤ 44 := by
  obtain ⟨q, c, hqc⟩ := w3ef_canonMap3_exists L2.m0
  rcases hm1 : q.postcompMap L2.m1 with ⟨b0, b1, b2⟩
  let L2c : W3efLayer3 := ⟨c.toMap, ⟨b0, b1, b2⟩⟩
  have hL2' : q.postcompLayer L2 = L2c := by
    dsimp [L2c, W3efPerm3.postcompLayer]; rw [hqc, hm1]
  let L3' : W3efLayer3 := q.inv.precompLayer L3
  have hcancel : q.inv.inv.precompLayer L3' = L3 := by
    dsimp [L3', W3efPerm3.precompLayer, W3efPerm3.precompMap, W3efPerm3.inv]
    cases q <;> rfl
  have hstep_shift : ∀ u, w3ef_step2L1 L2 L3 u = w3ef_step2L1 L2c L3' u := by
    intro u
    unfold w3ef_step2L1
    have hp0 : w3ef_step0 L2c u = q.inv.permVec (w3ef_step0 L2 u) := by
      rw [← hL2']; exact w3ef_step0_postcomp q L2 u
    have hp1 : w3ef_step1 L2c u = q.inv.permVec (w3ef_step1 L2 u) := by
      rw [← hL2']; exact w3ef_step1_postcomp q L2 u
    rw [hp0, hp1, w3ef_step1L1_permVec, w3ef_step1L1_permVec, hcancel]
  rw [hstep_shift w3ef_S1v0, hstep_shift w3ef_S1v1]
  have hc := w3ef_s2Check_all c b0 b1 b2
  unfold w3ef_s2Check at hc
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hc
  unfold w3ef_step2L1
  rcases hc.2 with (hle14 | hm4) | hm6
  · have hs14 := of_decide_eq_true hle14
    have hW0 : w3ef_S1v0.inW := rfl
    have hW1 : w3ef_S1v1.inW := rfl
    have hw0 := w3ef_one_step_l1_le L3' (w3ef_step0 L2c w3ef_S1v0) (w3ef_step0_inW L2c hW0)
    have hw1 := w3ef_one_step_l1_le L3' (w3ef_step1 L2c w3ef_S1v0) (w3ef_step1_inW L2c w3ef_S1v0)
    have hw2 := w3ef_one_step_l1_le L3' (w3ef_step0 L2c w3ef_S1v1) (w3ef_step0_inW L2c hW1)
    have hw3 := w3ef_one_step_l1_le L3' (w3ef_step1 L2c w3ef_S1v1) (w3ef_step1_inW L2c w3ef_S1v1)
    change w3ef_step1L1 L3' (w3ef_step0 L2c w3ef_S1v0) + w3ef_step1L1 L3' (w3ef_step1 L2c w3ef_S1v0) +
      (w3ef_step1L1 L3' (w3ef_step0 L2c w3ef_S1v1) + w3ef_step1L1 L3' (w3ef_step1 L2c w3ef_S1v1)) ≤ 44
    dsimp only [L2c] at hw0 hw1 hw2 hw3 ⊢
    omega
  · unfold w3ef_matchesS2_4 at hm4
    rw [List.any_eq_true] at hm4
    obtain ⟨p, _, hp⟩ := hm4
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hp
    have hL3p := w3ef_s3_S2_4_bound (p.inv.precompLayer L3')
    rcases hp.1 with h01 | h01 <;> rcases hp.2 with h23 | h23 <;>
    · rw [Bool.and_eq_true] at h01 h23
      change w3ef_step1L1 L3' (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        w3ef_step1L1 L3' (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        (w3ef_step1L1 L3' (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1) +
         w3ef_step1L1 L3' (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1)) ≤ 44
      rw [w3ef_step1L1_of_eqSigned h01.1, w3ef_step1L1_of_eqSigned h01.2,
          w3ef_step1L1_of_eqSigned h23.1, w3ef_step1L1_of_eqSigned h23.2]
      simp only [w3ef_step1L1_permVec]
      omega
  · unfold w3ef_matchesS2_6 at hm6
    rw [List.any_eq_true] at hm6
    obtain ⟨p, _, hp⟩ := hm6
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hp
    have hL3p := w3ef_s3_S2_6_bound (p.inv.precompLayer L3')
    rcases hp.1.1 with h01 | h01 <;>
    · rw [Bool.and_eq_true] at h01
      change w3ef_step1L1 L3' (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        w3ef_step1L1 L3' (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        (w3ef_step1L1 L3' (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1) +
         w3ef_step1L1 L3' (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1)) ≤ 44
      rw [w3ef_step1L1_of_eqSigned h01.1, w3ef_step1L1_of_eqSigned h01.2,
          w3ef_step1L1_of_eqSigned hp.1.2, w3ef_step1L1_of_eqSigned hp.2]
      simp only [w3ef_step1L1_permVec]
      omega

/-- Exact 3-step bound `≤ 44 = 22 · ‖u_A‖_1` on `u_A = (1, -1, 0)`. -/
theorem w3ef_three_step_uA_le_44 (L1 L2 L3 : W3efLayer3) :
    w3ef_step3L1 L1 L2 L3 w3ef_uA ≤ 44 := by
  have hind := w3ef_step_uA_indep_t2 L1
  have hc := w3ef_s1Check_all L1.m0.t0 L1.m0.t1 L1.m1.t0 L1.m1.t1
  unfold w3ef_s1Check at hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hc
  unfold w3ef_step3L1
  rcases hc.2 with hle4 | hcrit
  · have hs4 := of_decide_eq_true hle4
    have huAW : w3ef_uA.inW := rfl
    have h0 := w3ef_two_step_l1_le L2 L3 (w3ef_step0 L1 w3ef_uA) (w3ef_step0_inW L1 huAW)
    have h1 := w3ef_two_step_l1_le L2 L3 (w3ef_step1 L1 w3ef_uA) (w3ef_step1_inW L1 w3ef_uA)
    rw [hind.1] at h0
    rw [hind.2] at h1
    rw [hind.1, hind.2]
    omega
  · unfold w3ef_s1MatchesCrit at hcrit
    rw [List.any_eq_true] at hcrit
    obtain ⟨p, _, hp⟩ := hcrit
    rw [Bool.or_eq_true] at hp
    rw [hind.1, hind.2]
    rcases hp with hdir | hsw
    · rw [Bool.and_eq_true] at hdir
      rw [w3ef_step2L1_of_eqSigned hdir.1, w3ef_step2L1_of_eqSigned hdir.2,
          w3ef_step2L1_permVec, w3ef_step2L1_permVec]
      exact w3ef_step2L1_S1crit_le_44 (p.inv.precompLayer L2) L3
    · rw [Bool.and_eq_true] at hsw
      rw [w3ef_step2L1_of_eqSigned hsw.1, w3ef_step2L1_of_eqSigned hsw.2,
          w3ef_step2L1_permVec, w3ef_step2L1_permVec, add_comm]
      exact w3ef_step2L1_S1crit_le_44 (p.inv.precompLayer L2) L3

/-- **Theorem 1.4(1) (`w3ef_width3_three_step_l1_le_11_div_4`)**:
    For every triple of arbitrary width-3 transition layers `L1, L2, L3 ∈ T_3 × T_3` and every
    zero-sum integer vector `u ∈ W = {u_0 + u_1 + u_2 = 0}`, the exact scaled 3-step coupled
    `L_1`-contraction satisfies
    `∑_{α ∈ {0,1}^3} ‖u^T M_{2,α_1}^{(1)} M_{2,α_2}^{(2)} M_{2,α_3}^{(3)}‖_1 ≤ 22 · ‖u‖_1`
    (equivalently unscaled `22 / 8 = 11 / 4 < 2√2`). -/
theorem w3ef_width3_three_step_l1_le_11_div_4 (L1 L2 L3 : W3efLayer3) (u : W3efVec) (hW : u.inW) :
    w3ef_step3L1 L1 L2 L3 u ≤ 22 * u.l1 := by
  obtain ⟨c1, c2, p1, p2, hc1, hc2, hu, hl1⟩ := w3ef_hexagon_decomp u hW
  rw [hl1, hu]
  calc w3ef_step3L1 L1 L2 L3 (((p1.permVec w3ef_uA).smul c1).add ((p2.permVec w3ef_uA).smul c2))
      ≤ w3ef_step3L1 L1 L2 L3 ((p1.permVec w3ef_uA).smul c1) +
        w3ef_step3L1 L1 L2 L3 ((p2.permVec w3ef_uA).smul c2) := w3ef_step3L1_add_le L1 L2 L3 _ _
    _ = c1 * w3ef_step3L1 (p1.inv.precompLayer L1) L2 L3 w3ef_uA +
        c2 * w3ef_step3L1 (p2.inv.precompLayer L1) L2 L3 w3ef_uA := by
        rw [w3ef_step3L1_smul L1 L2 L3 hc1, w3ef_step3L1_smul L1 L2 L3 hc2,
            w3ef_step3L1_permVec, w3ef_step3L1_permVec]
    _ ≤ c1 * 44 + c2 * 44 := by
        have h1 := Int.mul_le_mul_of_nonneg_left (w3ef_three_step_uA_le_44 (p1.inv.precompLayer L1) L2 L3) hc1
        have h2 := Int.mul_le_mul_of_nonneg_left (w3ef_three_step_uA_le_44 (p2.inv.precompLayer L1) L2 L3) hc2
        omega
    _ = 22 * (2 * c1 + 2 * c2) := by omega

/-! #### Exact 4-Step Coupled `L_1`-Contraction Bound (`≤ 15/4 = 120/32`, Tight on `u_A`) -/

def w3ef_step4L1 (L1 L2 L3 L4 : W3efLayer3) (u : W3efVec) : Int :=
  w3ef_step3L1 L2 L3 L4 (w3ef_step0 L1 u) + w3ef_step3L1 L2 L3 L4 (w3ef_step1 L1 u)

theorem w3ef_step3L1_neg (L1 L2 L3 : W3efLayer3) (u : W3efVec) :
    w3ef_step3L1 L1 L2 L3 u.neg = w3ef_step3L1 L1 L2 L3 u := by
  unfold w3ef_step3L1
  rw [w3ef_step0_neg, w3ef_step1_neg, w3ef_step2L1_neg, w3ef_step2L1_neg]

private theorem w3ef_step3L1_of_eqSigned {L1 L2 L3 : W3efLayer3} {v u : W3efVec}
    (h : w3ef_eqSigned v u = true) : w3ef_step3L1 L1 L2 L3 v = w3ef_step3L1 L1 L2 L3 u := by
  unfold w3ef_eqSigned at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rw [eq_of_beq h1]
  · rw [eq_of_beq h2, w3ef_step3L1_neg]

theorem w3ef_step4L1_add_le (L1 L2 L3 L4 : W3efLayer3) (u v : W3efVec) :
    w3ef_step4L1 L1 L2 L3 L4 (u.add v) ≤ w3ef_step4L1 L1 L2 L3 L4 u + w3ef_step4L1 L1 L2 L3 L4 v := by
  unfold w3ef_step4L1
  rw [w3ef_step0_add, w3ef_step1_add]
  have h0 := w3ef_step3L1_add_le L2 L3 L4 (w3ef_step0 L1 u) (w3ef_step0 L1 v)
  have h1 := w3ef_step3L1_add_le L2 L3 L4 (w3ef_step1 L1 u) (w3ef_step1 L1 v)
  omega

theorem w3ef_step4L1_smul (L1 L2 L3 L4 : W3efLayer3) {c : Int} (hc : 0 ≤ c) (u : W3efVec) :
    w3ef_step4L1 L1 L2 L3 L4 (u.smul c) = c * w3ef_step4L1 L1 L2 L3 L4 u := by
  unfold w3ef_step4L1
  rw [w3ef_step0_smul, w3ef_step1_smul, w3ef_step3L1_smul L2 L3 L4 hc, w3ef_step3L1_smul L2 L3 L4 hc]
  poly_ring_r

theorem w3ef_step4L1_permVec (p : W3efPerm3) (L1 L2 L3 L4 : W3efLayer3) (u : W3efVec) :
    w3ef_step4L1 L1 L2 L3 L4 (p.permVec u) = w3ef_step4L1 (p.inv.precompLayer L1) L2 L3 L4 u := by
  unfold w3ef_step4L1
  rw [w3ef_step0_permVec, w3ef_step1_permVec]

private def w3ef_s34Check4 (c3 : W3efCanonMap3) (b0 b1 b2 : Fin 3) : Bool :=
  let L3 : W3efLayer3 := ⟨c3.toMap, ⟨b0, b1, b2⟩⟩
  let x0 := w3ef_step0 L3 w3ef_S2_4_a0
  let x1 := w3ef_step1 L3 w3ef_S2_4_a0
  let x2 := w3ef_step0 L3 w3ef_S2_4_a1
  let x3 := w3ef_step1 L3 w3ef_S2_4_a1
  let x4 := w3ef_step0 L3 w3ef_S2_4_a2
  let x5 := w3ef_step1 L3 w3ef_S2_4_a2
  let s3 := x0.l1 + x1.l1 + x2.l1 + x3.l1 + x4.l1 + x5.l1 + x4.l1 + x5.l1
  decide (s3 ≤ 40) ||
    w3ef_allCanon3.all (fun c4 =>
      w3ef_allFin3.all (fun d0 =>
        w3ef_allFin3.all (fun d1 =>
          w3ef_allFin3.all (fun d2 =>
            let L4 : W3efLayer3 := ⟨c4.toMap, ⟨d0, d1, d2⟩⟩
            decide (w3ef_step1L1 L4 x0 + w3ef_step1L1 L4 x1 +
                    w3ef_step1L1 L4 x2 + w3ef_step1L1 L4 x3 +
                    w3ef_step1L1 L4 x4 + w3ef_step1L1 L4 x5 +
                    w3ef_step1L1 L4 x4 + w3ef_step1L1 L4 x5 ≤ 120)))))

private theorem w3ef_s34Check4_all :
    ∀ (c3 : W3efCanonMap3) (b0 b1 b2 : Fin 3), w3ef_s34Check4 c3 b0 b1 b2 = true :=
  w3ef_of_forAllCanon135 (by decide)

private def w3ef_s34Check6 (c3 : W3efCanonMap3) (b0 b1 b2 : Fin 3) : Bool :=
  let L3 : W3efLayer3 := ⟨c3.toMap, ⟨b0, b1, b2⟩⟩
  let x0 := w3ef_step0 L3 w3ef_S2_6_b0
  let x1 := w3ef_step1 L3 w3ef_S2_6_b0
  let x2 := w3ef_step0 L3 w3ef_S2_6_b1
  let x3 := w3ef_step1 L3 w3ef_S2_6_b1
  let x4 := w3ef_step0 L3 w3ef_S2_6_b2
  let x5 := w3ef_step1 L3 w3ef_S2_6_b2
  let s3 := x0.l1 + x1.l1 + x2.l1 + x3.l1 + x4.l1 + x5.l1 + x4.l1 + x5.l1
  decide (s3 ≤ 40) ||
    w3ef_allCanon3.all (fun c4 =>
      w3ef_allFin3.all (fun d0 =>
        w3ef_allFin3.all (fun d1 =>
          w3ef_allFin3.all (fun d2 =>
            let L4 : W3efLayer3 := ⟨c4.toMap, ⟨d0, d1, d2⟩⟩
            decide (w3ef_step1L1 L4 x0 + w3ef_step1L1 L4 x1 +
                    w3ef_step1L1 L4 x2 + w3ef_step1L1 L4 x3 +
                    w3ef_step1L1 L4 x4 + w3ef_step1L1 L4 x5 +
                    w3ef_step1L1 L4 x4 + w3ef_step1L1 L4 x5 ≤ 120)))))

private theorem w3ef_s34Check6_c012 : ∀ b0 b1 b2 : Fin 3, w3ef_s34Check6 .c012 b0 b1 b2 = true :=
  w3ef_of_forAll27 (by decide)
private theorem w3ef_s34Check6_c001 : ∀ b0 b1 b2 : Fin 3, w3ef_s34Check6 .c001 b0 b1 b2 = true :=
  w3ef_of_forAll27 (by decide)
private theorem w3ef_s34Check6_c010 : ∀ b0 b1 b2 : Fin 3, w3ef_s34Check6 .c010 b0 b1 b2 = true :=
  w3ef_of_forAll27 (by decide)
private theorem w3ef_s34Check6_c100 : ∀ b0 b1 b2 : Fin 3, w3ef_s34Check6 .c100 b0 b1 b2 = true :=
  w3ef_of_forAll27 (by decide)
private theorem w3ef_s34Check6_c000 : ∀ b0 b1 b2 : Fin 3, w3ef_s34Check6 .c000 b0 b1 b2 = true :=
  w3ef_of_forAll27 (by decide)

private theorem w3ef_s34Check6_all :
    ∀ (c3 : W3efCanonMap3) (b0 b1 b2 : Fin 3), w3ef_s34Check6 c3 b0 b1 b2 = true
  | .c012 => w3ef_s34Check6_c012
  | .c001 => w3ef_s34Check6_c001
  | .c010 => w3ef_s34Check6_c010
  | .c100 => w3ef_s34Check6_c100
  | .c000 => w3ef_s34Check6_c000

private theorem w3ef_s34_S2_4_bound (L3 L4 : W3efLayer3) :
    w3ef_step2L1 L3 L4 w3ef_S2_4_a0 + w3ef_step2L1 L3 L4 w3ef_S2_4_a1 +
    w3ef_step2L1 L3 L4 w3ef_S2_4_a2 + w3ef_step2L1 L3 L4 w3ef_S2_4_a2 ≤ 120 := by
  obtain ⟨q, c3, hqc⟩ := w3ef_canonMap3_exists L3.m0
  rcases hm1 : q.postcompMap L3.m1 with ⟨b0, b1, b2⟩
  let L3c : W3efLayer3 := ⟨c3.toMap, ⟨b0, b1, b2⟩⟩
  have hL3' : q.postcompLayer L3 = L3c := by
    dsimp [L3c, W3efPerm3.postcompLayer]; rw [hqc, hm1]
  let L4' : W3efLayer3 := q.inv.precompLayer L4
  have hcancel : q.inv.inv.precompLayer L4' = L4 := by
    dsimp [L4', W3efPerm3.precompLayer, W3efPerm3.precompMap, W3efPerm3.inv]
    cases q <;> rfl
  have hshift : ∀ u, w3ef_step2L1 L3 L4 u = w3ef_step2L1 L3c L4' u := by
    intro u; unfold w3ef_step2L1
    have hp0 : w3ef_step0 L3c u = q.inv.permVec (w3ef_step0 L3 u) := by
      rw [← hL3']; exact w3ef_step0_postcomp q L3 u
    have hp1 : w3ef_step1 L3c u = q.inv.permVec (w3ef_step1 L3 u) := by
      rw [← hL3']; exact w3ef_step1_postcomp q L3 u
    rw [hp0, hp1, w3ef_step1L1_permVec, w3ef_step1L1_permVec, hcancel]
  rw [hshift w3ef_S2_4_a0, hshift w3ef_S2_4_a1, hshift w3ef_S2_4_a2]
  have hc := w3ef_s34Check4_all c3 b0 b1 b2
  unfold w3ef_s34Check4 at hc
  dsimp only [L3c] at *
  let x0 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a0
  let x1 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a0
  let x2 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a1
  let x3 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a1
  let x4 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a2
  let x5 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_4_a2
  rw [Bool.or_eq_true] at hc
  rcases hc with hs3Dec | hc
  · have hs3 : x0.l1 + x1.l1 + x2.l1 + x3.l1 + x4.l1 + x5.l1 + x4.l1 + x5.l1 ≤ 40 :=
      of_decide_eq_true hs3Dec
    have hA0 : w3ef_S2_4_a0.inW := rfl
    have hA1 : w3ef_S2_4_a1.inW := rfl
    have hA2 : w3ef_S2_4_a2.inW := rfl
    have h0 := w3ef_one_step_l1_le L4' x0 (w3ef_step0_inW _ hA0)
    have h1 := w3ef_one_step_l1_le L4' x1 (w3ef_step1_inW _ _)
    have h2 := w3ef_one_step_l1_le L4' x2 (w3ef_step0_inW _ hA1)
    have h3 := w3ef_one_step_l1_le L4' x3 (w3ef_step1_inW _ _)
    have h4 := w3ef_one_step_l1_le L4' x4 (w3ef_step0_inW _ hA2)
    have h5 := w3ef_one_step_l1_le L4' x5 (w3ef_step1_inW _ _)
    unfold w3ef_step2L1
    change (w3ef_step1L1 L4' x0 + w3ef_step1L1 L4' x1) +
           (w3ef_step1L1 L4' x2 + w3ef_step1L1 L4' x3) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) ≤ 120
    omega
  · obtain ⟨p4, c4, hp4⟩ := w3ef_canonMap3_exists L4'.m0
    rcases hd : p4.postcompMap L4'.m1 with ⟨d0, d1, d2⟩
    let L4c : W3efLayer3 := ⟨c4.toMap, ⟨d0, d1, d2⟩⟩
    have hL4c : p4.postcompLayer L4' = L4c := by
      dsimp [L4c, W3efPerm3.postcompLayer]; rw [hp4, hd]
    have hinv : ∀ u, w3ef_step1L1 L4' u = w3ef_step1L1 L4c u :=
      fun u => by rw [← hL4c]; exact (w3ef_step1L1_postcomp p4 L4' u).symm
    have h1 := List.all_eq_true.mp hc c4 (w3ef_mem_allCanon3 c4)
    have h2 := List.all_eq_true.mp h1 d0 (w3ef_mem_allFin3 d0)
    have h3 := List.all_eq_true.mp h2 d1 (w3ef_mem_allFin3 d1)
    have h4 := of_decide_eq_true (List.all_eq_true.mp h3 d2 (w3ef_mem_allFin3 d2))
    unfold w3ef_step2L1
    change (w3ef_step1L1 L4' x0 + w3ef_step1L1 L4' x1) +
           (w3ef_step1L1 L4' x2 + w3ef_step1L1 L4' x3) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) ≤ 120
    rw [hinv x0, hinv x1, hinv x2, hinv x3, hinv x4, hinv x5]
    dsimp only [L4c, x0, x1, x2, x3, x4, x5] at h4 ⊢
    omega

private theorem w3ef_s34_S2_6_bound (L3 L4 : W3efLayer3) :
    w3ef_step2L1 L3 L4 w3ef_S2_6_b0 + w3ef_step2L1 L3 L4 w3ef_S2_6_b1 +
    w3ef_step2L1 L3 L4 w3ef_S2_6_b2 + w3ef_step2L1 L3 L4 w3ef_S2_6_b2 ≤ 120 := by
  obtain ⟨q, c3, hqc⟩ := w3ef_canonMap3_exists L3.m0
  rcases hm1 : q.postcompMap L3.m1 with ⟨b0, b1, b2⟩
  let L3c : W3efLayer3 := ⟨c3.toMap, ⟨b0, b1, b2⟩⟩
  have hL3' : q.postcompLayer L3 = L3c := by
    dsimp [L3c, W3efPerm3.postcompLayer]; rw [hqc, hm1]
  let L4' : W3efLayer3 := q.inv.precompLayer L4
  have hcancel : q.inv.inv.precompLayer L4' = L4 := by
    dsimp [L4', W3efPerm3.precompLayer, W3efPerm3.precompMap, W3efPerm3.inv]
    cases q <;> rfl
  have hshift : ∀ u, w3ef_step2L1 L3 L4 u = w3ef_step2L1 L3c L4' u := by
    intro u; unfold w3ef_step2L1
    have hp0 : w3ef_step0 L3c u = q.inv.permVec (w3ef_step0 L3 u) := by
      rw [← hL3']; exact w3ef_step0_postcomp q L3 u
    have hp1 : w3ef_step1 L3c u = q.inv.permVec (w3ef_step1 L3 u) := by
      rw [← hL3']; exact w3ef_step1_postcomp q L3 u
    rw [hp0, hp1, w3ef_step1L1_permVec, w3ef_step1L1_permVec, hcancel]
  rw [hshift w3ef_S2_6_b0, hshift w3ef_S2_6_b1, hshift w3ef_S2_6_b2]
  have hc := w3ef_s34Check6_all c3 b0 b1 b2
  unfold w3ef_s34Check6 at hc
  dsimp only [L3c] at *
  let x0 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b0
  let x1 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b0
  let x2 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b1
  let x3 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b1
  let x4 := w3ef_step0 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b2
  let x5 := w3ef_step1 ⟨c3.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S2_6_b2
  rw [Bool.or_eq_true] at hc
  rcases hc with hs3Dec | hc
  · have hs3 : x0.l1 + x1.l1 + x2.l1 + x3.l1 + x4.l1 + x5.l1 + x4.l1 + x5.l1 ≤ 40 :=
      of_decide_eq_true hs3Dec
    have hB0 : w3ef_S2_6_b0.inW := rfl
    have hB1 : w3ef_S2_6_b1.inW := rfl
    have hB2 : w3ef_S2_6_b2.inW := rfl
    have h0 := w3ef_one_step_l1_le L4' x0 (w3ef_step0_inW _ hB0)
    have h1 := w3ef_one_step_l1_le L4' x1 (w3ef_step1_inW _ _)
    have h2 := w3ef_one_step_l1_le L4' x2 (w3ef_step0_inW _ hB1)
    have h3 := w3ef_one_step_l1_le L4' x3 (w3ef_step1_inW _ _)
    have h4 := w3ef_one_step_l1_le L4' x4 (w3ef_step0_inW _ hB2)
    have h5 := w3ef_one_step_l1_le L4' x5 (w3ef_step1_inW _ _)
    unfold w3ef_step2L1
    change (w3ef_step1L1 L4' x0 + w3ef_step1L1 L4' x1) +
           (w3ef_step1L1 L4' x2 + w3ef_step1L1 L4' x3) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) ≤ 120
    omega
  · obtain ⟨p4, c4, hp4⟩ := w3ef_canonMap3_exists L4'.m0
    rcases hd : p4.postcompMap L4'.m1 with ⟨d0, d1, d2⟩
    let L4c : W3efLayer3 := ⟨c4.toMap, ⟨d0, d1, d2⟩⟩
    have hL4c : p4.postcompLayer L4' = L4c := by
      dsimp [L4c, W3efPerm3.postcompLayer]; rw [hp4, hd]
    have hinv : ∀ u, w3ef_step1L1 L4' u = w3ef_step1L1 L4c u :=
      fun u => by rw [← hL4c]; exact (w3ef_step1L1_postcomp p4 L4' u).symm
    have h1 := List.all_eq_true.mp hc c4 (w3ef_mem_allCanon3 c4)
    have h2 := List.all_eq_true.mp h1 d0 (w3ef_mem_allFin3 d0)
    have h3 := List.all_eq_true.mp h2 d1 (w3ef_mem_allFin3 d1)
    have h4 := of_decide_eq_true (List.all_eq_true.mp h3 d2 (w3ef_mem_allFin3 d2))
    unfold w3ef_step2L1
    change (w3ef_step1L1 L4' x0 + w3ef_step1L1 L4' x1) +
           (w3ef_step1L1 L4' x2 + w3ef_step1L1 L4' x3) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) +
           (w3ef_step1L1 L4' x4 + w3ef_step1L1 L4' x5) ≤ 120
    rw [hinv x0, hinv x1, hinv x2, hinv x3, hinv x4, hinv x5]
    dsimp only [L4c, x0, x1, x2, x3, x4, x5] at h4 ⊢
    omega

private theorem w3ef_step3L1_S1crit_le_120 (L2 L3 L4 : W3efLayer3) :
    w3ef_step3L1 L2 L3 L4 w3ef_S1v0 + w3ef_step3L1 L2 L3 L4 w3ef_S1v1 ≤ 120 := by
  obtain ⟨q, c, hqc⟩ := w3ef_canonMap3_exists L2.m0
  rcases hm1 : q.postcompMap L2.m1 with ⟨b0, b1, b2⟩
  let L2c : W3efLayer3 := ⟨c.toMap, ⟨b0, b1, b2⟩⟩
  have hL2' : q.postcompLayer L2 = L2c := by
    dsimp [L2c, W3efPerm3.postcompLayer]; rw [hqc, hm1]
  let L3' : W3efLayer3 := q.inv.precompLayer L3
  have hcancel : q.inv.inv.precompLayer L3' = L3 := by
    dsimp [L3', W3efPerm3.precompLayer, W3efPerm3.precompMap, W3efPerm3.inv]
    cases q <;> rfl
  have hstep_shift : ∀ u, w3ef_step3L1 L2 L3 L4 u = w3ef_step3L1 L2c L3' L4 u := by
    intro u; unfold w3ef_step3L1
    have hp0 : w3ef_step0 L2c u = q.inv.permVec (w3ef_step0 L2 u) := by
      rw [← hL2']; exact w3ef_step0_postcomp q L2 u
    have hp1 : w3ef_step1 L2c u = q.inv.permVec (w3ef_step1 L2 u) := by
      rw [← hL2']; exact w3ef_step1_postcomp q L2 u
    rw [hp0, hp1, w3ef_step2L1_permVec, w3ef_step2L1_permVec, hcancel]
  rw [hstep_shift w3ef_S1v0, hstep_shift w3ef_S1v1]
  have hc := w3ef_s2Check_all c b0 b1 b2
  unfold w3ef_s2Check at hc
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hc
  unfold w3ef_step3L1
  rcases hc.2 with (hle14 | hm4) | hm6
  · have hs14 := of_decide_eq_true hle14
    have hW0 : w3ef_S1v0.inW := rfl
    have hW1 : w3ef_S1v1.inW := rfl
    have hw0 := w3ef_two_step_l1_le L3' L4 (w3ef_step0 L2c w3ef_S1v0) (w3ef_step0_inW L2c hW0)
    have hw1 := w3ef_two_step_l1_le L3' L4 (w3ef_step1 L2c w3ef_S1v0) (w3ef_step1_inW L2c w3ef_S1v0)
    have hw2 := w3ef_two_step_l1_le L3' L4 (w3ef_step0 L2c w3ef_S1v1) (w3ef_step0_inW L2c hW1)
    have hw3 := w3ef_two_step_l1_le L3' L4 (w3ef_step1 L2c w3ef_S1v1) (w3ef_step1_inW L2c w3ef_S1v1)
    change w3ef_step2L1 L3' L4 (w3ef_step0 L2c w3ef_S1v0) + w3ef_step2L1 L3' L4 (w3ef_step1 L2c w3ef_S1v0) +
      (w3ef_step2L1 L3' L4 (w3ef_step0 L2c w3ef_S1v1) + w3ef_step2L1 L3' L4 (w3ef_step1 L2c w3ef_S1v1)) ≤ 120
    dsimp only [L2c] at hw0 hw1 hw2 hw3 ⊢
    omega
  · unfold w3ef_matchesS2_4 at hm4
    rw [List.any_eq_true] at hm4
    obtain ⟨p, _, hp⟩ := hm4
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hp
    have hL3p := w3ef_s34_S2_4_bound (p.inv.precompLayer L3') L4
    rcases hp.1 with h01 | h01 <;> rcases hp.2 with h23 | h23 <;>
    · rw [Bool.and_eq_true] at h01 h23
      change w3ef_step2L1 L3' L4 (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        w3ef_step2L1 L3' L4 (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        (w3ef_step2L1 L3' L4 (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1) +
         w3ef_step2L1 L3' L4 (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1)) ≤ 120
      rw [w3ef_step2L1_of_eqSigned h01.1, w3ef_step2L1_of_eqSigned h01.2,
          w3ef_step2L1_of_eqSigned h23.1, w3ef_step2L1_of_eqSigned h23.2]
      simp only [w3ef_step2L1_permVec]
      omega
  · unfold w3ef_matchesS2_6 at hm6
    rw [List.any_eq_true] at hm6
    obtain ⟨p, _, hp⟩ := hm6
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hp
    have hL3p := w3ef_s34_S2_6_bound (p.inv.precompLayer L3') L4
    rcases hp.1.1 with h01 | h01 <;>
    · rw [Bool.and_eq_true] at h01
      change w3ef_step2L1 L3' L4 (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        w3ef_step2L1 L3' L4 (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v0) +
        (w3ef_step2L1 L3' L4 (w3ef_step0 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1) +
         w3ef_step2L1 L3' L4 (w3ef_step1 ⟨c.toMap, ⟨b0, b1, b2⟩⟩ w3ef_S1v1)) ≤ 120
      rw [w3ef_step2L1_of_eqSigned h01.1, w3ef_step2L1_of_eqSigned h01.2,
          w3ef_step2L1_of_eqSigned hp.1.2, w3ef_step2L1_of_eqSigned hp.2]
      simp only [w3ef_step2L1_permVec]
      omega

/-- Exact 4-step bound `≤ 120 = 60 · ‖u_A‖_1` on `u_A = (1, -1, 0)`. -/
theorem w3ef_four_step_uA_le_120 (L1 L2 L3 L4 : W3efLayer3) :
    w3ef_step4L1 L1 L2 L3 L4 w3ef_uA ≤ 120 := by
  have hind := w3ef_step_uA_indep_t2 L1
  have hc := w3ef_s1Check_all L1.m0.t0 L1.m0.t1 L1.m1.t0 L1.m1.t1
  unfold w3ef_s1Check at hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hc
  unfold w3ef_step4L1
  rcases hc.2 with hle4 | hcrit
  · have hs4 := of_decide_eq_true hle4
    have huAW : w3ef_uA.inW := rfl
    have h0 := w3ef_width3_three_step_l1_le_11_div_4 L2 L3 L4 (w3ef_step0 L1 w3ef_uA) (w3ef_step0_inW L1 huAW)
    have h1 := w3ef_width3_three_step_l1_le_11_div_4 L2 L3 L4 (w3ef_step1 L1 w3ef_uA) (w3ef_step1_inW L1 w3ef_uA)
    rw [hind.1] at h0
    rw [hind.2] at h1
    rw [hind.1, hind.2]
    omega
  · unfold w3ef_s1MatchesCrit at hcrit
    rw [List.any_eq_true] at hcrit
    obtain ⟨p, _, hp⟩ := hcrit
    rw [Bool.or_eq_true] at hp
    rw [hind.1, hind.2]
    rcases hp with hdir | hsw
    · rw [Bool.and_eq_true] at hdir
      rw [w3ef_step3L1_of_eqSigned hdir.1, w3ef_step3L1_of_eqSigned hdir.2,
          w3ef_step3L1_permVec, w3ef_step3L1_permVec]
      exact w3ef_step3L1_S1crit_le_120 (p.inv.precompLayer L2) L3 L4
    · rw [Bool.and_eq_true] at hsw
      rw [w3ef_step3L1_of_eqSigned hsw.1, w3ef_step3L1_of_eqSigned hsw.2,
          w3ef_step3L1_permVec, w3ef_step3L1_permVec, add_comm]
      exact w3ef_step3L1_S1crit_le_120 (p.inv.precompLayer L2) L3 L4

/-- **Exact 4-Step `15/4` Coupled `L_1`-Contraction Bound (`w3ef_width3_four_step_l1_le_15_div_4`)**:
    For every 4-tuple of width-3 transition layers `L1, L2, L3, L4 ∈ T_3 × T_3` and every
    zero-sum integer vector `u ∈ W = {u_0 + u_1 + u_2 = 0}`, the exact scaled 4-step coupled
    `L_1`-contraction satisfies `w3ef_step4L1 L1 L2 L3 L4 u ≤ 60 · ‖u‖_1`
    (equivalently unscaled `60 / 16 = 15 / 4`, matching the unpruned `729^4` Rust search). -/
theorem w3ef_width3_four_step_l1_le_15_div_4 (L1 L2 L3 L4 : W3efLayer3) (u : W3efVec) (hW : u.inW) :
    w3ef_step4L1 L1 L2 L3 L4 u ≤ 60 * u.l1 := by
  obtain ⟨c1, c2, p1, p2, hc1, hc2, hu, hl1⟩ := w3ef_hexagon_decomp u hW
  rw [hl1, hu]
  calc w3ef_step4L1 L1 L2 L3 L4 (((p1.permVec w3ef_uA).smul c1).add ((p2.permVec w3ef_uA).smul c2))
      ≤ w3ef_step4L1 L1 L2 L3 L4 ((p1.permVec w3ef_uA).smul c1) +
        w3ef_step4L1 L1 L2 L3 L4 ((p2.permVec w3ef_uA).smul c2) := w3ef_step4L1_add_le L1 L2 L3 L4 _ _
    _ = c1 * w3ef_step4L1 (p1.inv.precompLayer L1) L2 L3 L4 w3ef_uA +
        c2 * w3ef_step4L1 (p2.inv.precompLayer L1) L2 L3 L4 w3ef_uA := by
        rw [w3ef_step4L1_smul L1 L2 L3 L4 hc1, w3ef_step4L1_smul L1 L2 L3 L4 hc2,
            w3ef_step4L1_permVec, w3ef_step4L1_permVec]
    _ ≤ c1 * 120 + c2 * 120 := by
        have h1 := Int.mul_le_mul_of_nonneg_left (w3ef_four_step_uA_le_120 (p1.inv.precompLayer L1) L2 L3 L4) hc1
        have h2 := Int.mul_le_mul_of_nonneg_left (w3ef_four_step_uA_le_120 (p2.inv.precompLayer L1) L2 L3 L4) hc2
        omega
    _ = 60 * (2 * c1 + 2 * c2) := by omega

/-- Explicit 4-step tightness witness achieving `w3ef_step4L1 = 120 = 60 · ‖u_A‖_1` (`120 / 32 = 15 / 4`). -/
theorem w3ef_four_step_120_tight :
    let L1 : W3efLayer3 := ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩⟩
    let L2 : W3efLayer3 := ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩⟩
    let L3 : W3efLayer3 := ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩⟩
    w3ef_step4L1 L1 L2 L3 L3 w3ef_uA = 120 := by
  decide

/-! #### Global Induction on `N = 3Q + R` & Unconditional Exponential Decay `(121/128)^Q` -/

/-- Exact unnormalized state-vector Walsh propagation `u^T M_{2,α_0}^{(0)} ⋯ M_{2,α_{N-1}}^{(N-1)}`. -/
def w3ef_robpWalshVec : {N : Nat} → W3efVec → (Fin N → W3efLayer3) → (Fin N → Bool) → W3efVec
  | 0, u, _, _ => u
  | n + 1, u, layers, α =>
      let prev := w3ef_robpWalshVec u (fun i => layers i.castSucc) (fun i => α i.castSucc)
      if α (Fin.last n) then w3ef_step1 (layers (Fin.last n)) prev
      else w3ef_step0 (layers (Fin.last n)) prev

/-- Basis indicator vector `e_s ∈ Z^3` for state `s : Fin 3`. -/
def w3ef_basisVec (s : Fin 3) : W3efVec :=
  match s.val with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

theorem w3ef_basisVec_nonneg (s : Fin 3) : (w3ef_basisVec s).nonneg := by
  have h01 : (0 : Int) ≤ 1 := by decide
  rcases s with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨h01, Int.le_refl 0, Int.le_refl 0⟩
  · exact ⟨Int.le_refl 0, h01, Int.le_refl 0⟩
  · exact ⟨Int.le_refl 0, Int.le_refl 0, h01⟩

theorem w3ef_basisVec_l1 (s : Fin 3) : (w3ef_basisVec s).l1 = 1 := by
  rcases s with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

/-- Output sign vector `(bsign(out 0), bsign(out 1), bsign(out 2))`. -/
def w3ef_outVec (out : Fin 3 → Bool) : W3efVec :=
  ⟨bsign (out ⟨0, by decide⟩), bsign (out ⟨1, by decide⟩), bsign (out ⟨2, by decide⟩)⟩

/-- Convert a width-3 ROBP's transition function to `W3efLayer3` layers. -/
def w3ef_robpLayers {N : Nat} (P : W3efROBP N 3) : Fin N → W3efLayer3 :=
  fun i => W3efLayer3.ofStep (P.step i)

private theorem w3ef_ite_dot3 (t : Fin 3) (a : Int) (out : Fin 3 → Bool) :
    (if t.val = 0 then a else 0) * bsign (out ⟨0, by decide⟩) +
    (if t.val = 1 then a else 0) * bsign (out ⟨1, by decide⟩) +
    (if t.val = 2 then a else 0) * bsign (out ⟨2, by decide⟩) =
      a * bsign (out t) := by
  rcases t with ⟨v, hv⟩
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;> simp

private theorem w3ef_applyMap_dot_out (f : Fin 3 → Fin 3) (u : W3efVec) (out : Fin 3 → Bool) :
    (w3ef_applyMap (W3efMap3.ofFn f) u).dot (w3ef_outVec out) =
      u.dot (w3ef_outVec (fun s => out (f s))) := by
  have h0 := w3ef_ite_dot3 (f ⟨0, by decide⟩) u.v0 out
  have h1 := w3ef_ite_dot3 (f ⟨1, by decide⟩) u.v1 out
  have h2 := w3ef_ite_dot3 (f ⟨2, by decide⟩) u.v2 out
  unfold W3efMap3.ofFn w3ef_applyMap W3efVec.dot w3ef_outVec
  dsimp only
  calc ((if (f ⟨0, by decide⟩).val = 0 then u.v0 else 0) +
        (if (f ⟨1, by decide⟩).val = 0 then u.v1 else 0) +
        (if (f ⟨2, by decide⟩).val = 0 then u.v2 else 0)) * bsign (out ⟨0, by decide⟩) +
       ((if (f ⟨0, by decide⟩).val = 1 then u.v0 else 0) +
        (if (f ⟨1, by decide⟩).val = 1 then u.v1 else 0) +
        (if (f ⟨2, by decide⟩).val = 1 then u.v2 else 0)) * bsign (out ⟨1, by decide⟩) +
       ((if (f ⟨0, by decide⟩).val = 2 then u.v0 else 0) +
        (if (f ⟨1, by decide⟩).val = 2 then u.v1 else 0) +
        (if (f ⟨2, by decide⟩).val = 2 then u.v2 else 0)) * bsign (out ⟨2, by decide⟩)
      = ((if (f ⟨0, by decide⟩).val = 0 then u.v0 else 0) * bsign (out ⟨0, by decide⟩) +
         (if (f ⟨0, by decide⟩).val = 1 then u.v0 else 0) * bsign (out ⟨1, by decide⟩) +
         (if (f ⟨0, by decide⟩).val = 2 then u.v0 else 0) * bsign (out ⟨2, by decide⟩)) +
        ((if (f ⟨1, by decide⟩).val = 0 then u.v1 else 0) * bsign (out ⟨0, by decide⟩) +
         (if (f ⟨1, by decide⟩).val = 1 then u.v1 else 0) * bsign (out ⟨1, by decide⟩) +
         (if (f ⟨1, by decide⟩).val = 2 then u.v1 else 0) * bsign (out ⟨2, by decide⟩)) +
        ((if (f ⟨2, by decide⟩).val = 0 then u.v2 else 0) * bsign (out ⟨0, by decide⟩) +
         (if (f ⟨2, by decide⟩).val = 1 then u.v2 else 0) * bsign (out ⟨1, by decide⟩) +
         (if (f ⟨2, by decide⟩).val = 2 then u.v2 else 0) * bsign (out ⟨2, by decide⟩)) := by poly_ring_r
    _ = u.v0 * bsign (out (f ⟨0, by decide⟩)) +
        u.v1 * bsign (out (f ⟨1, by decide⟩)) +
        u.v2 * bsign (out (f ⟨2, by decide⟩)) := by rw [h0, h1, h2]

/-- Exact integer matrix-product formula for the unnormalized Walsh transform of any width-3 ROBP:
    `W_P(α) = ⟨e_{init}^T M_{2,α_0}^{(0)} ⋯ M_{2,α_{N-1}}^{(N-1)}, (-1)^{P.out}⟩`. -/
theorem w3ef_walshUnnorm_robp_eq_dot :
    {N : Nat} → (s0 : Fin 3) → (step : Fin N → Bool → Fin 3 → Fin 3) →
    (out : Fin 3 → Bool) → (α : Fin N → Bool) →
    w3ef_walshUnnorm (fun x => bsign (out (w3ef_evalState s0 step x))) α =
      (w3ef_robpWalshVec (w3ef_basisVec s0) (fun i => W3efLayer3.ofStep (step i)) α).dot (w3ef_outVec out)
  | 0, s0, _, out, α => by
      unfold w3ef_walshUnnorm w3ef_robpWalshVec w3ef_evalState
      simp only [cubeSum]
      have hd : bitVecDot (fun k : Fin 0 => k.elim0) α = false := rfl
      rw [hd]
      change 1 * bsign (out s0) = (w3ef_basisVec s0).dot (w3ef_outVec out)
      rcases s0 with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> (unfold w3ef_basisVec W3efVec.dot w3ef_outVec; simp)
  | n + 1, s0, step, out, α => by
      let step' := fun i : Fin n => step i.castSucc
      let α' := fun i : Fin n => α i.castSucc
      let layers' := fun i : Fin n => W3efLayer3.ofStep (step' i)
      let prev := w3ef_robpWalshVec (w3ef_basisVec s0) layers' α'
      have h0 : cubeSum (fun x : Fin n → Bool =>
          bsign (bitVecDot (bsnoc x false) α) * bsign (out (w3ef_evalState s0 step (bsnoc x false)))) =
          prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) false s))) := by
        have hc : (fun x : Fin n → Bool =>
            bsign (bitVecDot (bsnoc x false) α) * bsign (out (w3ef_evalState s0 step (bsnoc x false)))) =
            (fun x : Fin n → Bool =>
              bsign (bitVecDot x α') * bsign (out (step (Fin.last n) false (w3ef_evalState s0 step' x)))) := by
          funext x
          rw [w3ef_evalState_bsnoc]
          conv => lhs; rw [← bsnoc_eta α]
          rw [w3ef_bitVecDot_bsnoc]; simp [α', step']
        rw [hc]
        exact w3ef_walshUnnorm_robp_eq_dot s0 step' (fun s => out (step (Fin.last n) false s)) α'
      have h1 : cubeSum (fun x : Fin n → Bool =>
          bsign (bitVecDot (bsnoc x true) α) * bsign (out (w3ef_evalState s0 step (bsnoc x true)))) =
          bsign (α (Fin.last n)) * prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) true s))) := by
        have hc : (fun x : Fin n → Bool =>
            bsign (bitVecDot (bsnoc x true) α) * bsign (out (w3ef_evalState s0 step (bsnoc x true)))) =
            (fun x : Fin n → Bool =>
              bsign (α (Fin.last n)) *
                (bsign (bitVecDot x α') * bsign (out (step (Fin.last n) true (w3ef_evalState s0 step' x))))) := by
          funext x
          rw [w3ef_evalState_bsnoc]
          conv => lhs; rw [← bsnoc_eta α]
          rw [w3ef_bitVecDot_bsnoc, Bool.true_and, w3ef_bsign_xor]
          dsimp [α', step']
          poly_ring_r
        rw [hc, cubeSum_mul_left]
        congr 1
        exact w3ef_walshUnnorm_robp_eq_dot s0 step' (fun s => out (step (Fin.last n) true s)) α'
      unfold w3ef_walshUnnorm
      simp only [cubeSum]
      rw [h0, h1]
      unfold w3ef_robpWalshVec
      dsimp only
      have hdot_add : ∀ a b c : W3efVec, (a.add b).dot c = a.dot c + b.dot c := by
        intro a b c; unfold W3efVec.add W3efVec.dot; dsimp only; poly_ring_r
      have hdot_sub : ∀ a b c : W3efVec, (a.sub b).dot c = a.dot c - b.dot c := by
        intro a b c; unfold W3efVec.sub W3efVec.dot; dsimp only; poly_ring_r
      cases hlast : α (Fin.last n) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bsign, one_mul]
          unfold w3ef_step0 W3efLayer3.ofStep
          rw [hdot_add, w3ef_applyMap_dot_out, w3ef_applyMap_dot_out]
          rfl
      | true =>
          simp only [↓reduceIte, bsign]
          unfold w3ef_step1 W3efLayer3.ofStep
          rw [hdot_sub, w3ef_applyMap_dot_out, w3ef_applyMap_dot_out]
          change prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) false s))) +
              (-1) * prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) true s))) =
            prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) false s))) -
              prev.dot (w3ef_outVec (fun s => out (step (Fin.last n) true s)))
          poly_ring_r

/-- Total scaled `L_1`-norm across all `2^N` Walsh branches starting from vector `u`. -/
def w3ef_branchL1Sum {N : Nat} (u : W3efVec) (layers : Fin N → W3efLayer3) : Int :=
  cubeSum (fun α : Fin N → Bool => (w3ef_robpWalshVec u layers α).l1)

theorem w3ef_robpWalshVec_inW :
    {N : Nat} → {u : W3efVec} → u.inW → (layers : Fin N → W3efLayer3) → (α : Fin N → Bool) →
    (w3ef_robpWalshVec u layers α).inW
  | 0, _, hW, _, _ => hW
  | n + 1, u, hW, layers, α => by
      unfold w3ef_robpWalshVec
      dsimp only
      have ih := w3ef_robpWalshVec_inW hW (fun i => layers i.castSucc) (fun i => α i.castSucc)
      cases α (Fin.last n)
      · exact w3ef_step0_inW _ ih
      · exact w3ef_step1_inW _ _

private theorem w3ef_robpWalshVec_split {m k : Nat} (u : W3efVec)
    (layers : Fin (m + k) → W3efLayer3) (α : Fin (m + k) → Bool) :
    w3ef_robpWalshVec u layers α =
      w3ef_robpWalshVec
        (w3ef_robpWalshVec u (fun i : Fin m => layers (Fin.castAdd k i)) (splitLeft α))
        (fun j : Fin k => layers (Fin.natAdd m j))
        (splitRight α) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (if α (Fin.last (m + k)) then
          w3ef_step1 (layers (Fin.last (m + k)))
            (w3ef_robpWalshVec u (fun i : Fin (m + k) => layers i.castSucc) (fun i : Fin (m + k) => α i.castSucc))
        else
          w3ef_step0 (layers (Fin.last (m + k)))
            (w3ef_robpWalshVec u (fun i : Fin (m + k) => layers i.castSucc) (fun i : Fin (m + k) => α i.castSucc))) = _
      have hih := ih (fun i : Fin (m + k) => layers i.castSucc) (fun i : Fin (m + k) => α i.castSucc)
      rw [hih]
      rfl

/-- Splitting `w3ef_branchL1Sum` across prefix `m` and suffix `k` layers (`m + k`). -/
theorem w3ef_branchL1Sum_split {m k : Nat} (u : W3efVec) (layers : Fin (m + k) → W3efLayer3) :
    w3ef_branchL1Sum u layers =
      cubeSum (fun αL : Fin m → Bool =>
        w3ef_branchL1Sum
          (w3ef_robpWalshVec u (fun i => layers (Fin.castAdd k i)) αL)
          (fun j => layers (Fin.natAdd m j))) := by
  unfold w3ef_branchL1Sum
  have hc : (fun α : Fin (m + k) → Bool => (w3ef_robpWalshVec u layers α).l1) =
      (fun α : Fin (m + k) → Bool =>
        (w3ef_robpWalshVec
          (w3ef_robpWalshVec u (fun i => layers (Fin.castAdd k i)) (splitLeft α))
          (fun j => layers (Fin.natAdd m j)) (splitRight α)).l1) := by
    funext α; rw [w3ef_robpWalshVec_split]
  rw [hc]
  exact cubeSum_appendVec (fun αL αR =>
    (w3ef_robpWalshVec
      (w3ef_robpWalshVec u (fun i => layers (Fin.castAdd k i)) αL)
      (fun j => layers (Fin.natAdd m j)) αR).l1)

/-- Exact 1-, 2-, and 3-layer specializations of `w3ef_branchL1Sum`. -/
theorem w3ef_branchL1Sum_one (u : W3efVec) (layers : Fin 1 → W3efLayer3) :
    w3ef_branchL1Sum u layers = w3ef_step1L1 (layers ⟨0, by decide⟩) u := by
  unfold w3ef_branchL1Sum w3ef_step1L1
  simp only [cubeSum, w3ef_robpWalshVec, bsnoc_last]
  rfl

theorem w3ef_branchL1Sum_two (u : W3efVec) (layers : Fin 2 → W3efLayer3) :
    w3ef_branchL1Sum u layers =
      w3ef_step2L1 (layers ⟨0, by decide⟩) (layers ⟨1, by decide⟩) u := by
  unfold w3ef_branchL1Sum w3ef_step2L1 w3ef_step1L1
  simp only [cubeSum, w3ef_robpWalshVec, bsnoc_last, bsnoc_castSucc, Bool.false_eq_true, ↓reduceIte]
  have h0 : (Fin.last 0).castSucc = (⟨0, by decide⟩ : Fin 2) := rfl
  have h1 : Fin.last 1 = (⟨1, by decide⟩ : Fin 2) := rfl
  rw [h0, h1]
  omega

theorem w3ef_branchL1Sum_three (u : W3efVec) (layers : Fin 3 → W3efLayer3) :
    w3ef_branchL1Sum u layers =
      w3ef_step3L1 (layers ⟨0, by decide⟩) (layers ⟨1, by decide⟩) (layers ⟨2, by decide⟩) u := by
  unfold w3ef_branchL1Sum w3ef_step3L1 w3ef_step2L1 w3ef_step1L1
  simp only [cubeSum, w3ef_robpWalshVec, bsnoc_last, bsnoc_castSucc, Bool.false_eq_true, ↓reduceIte]
  have h0 : (Fin.last 0).castSucc.castSucc = (⟨0, by decide⟩ : Fin 3) := rfl
  have h1 : (Fin.last 1).castSucc = (⟨1, by decide⟩ : Fin 3) := rfl
  have h2 : Fin.last 2 = (⟨2, by decide⟩ : Fin 3) := rfl
  rw [h0, h1, h2]
  omega

private theorem w3ef_branchL1Sum_cast {m n : Nat} (h : m = n) (u : W3efVec)
    (layers : Fin m → W3efLayer3) :
    w3ef_branchL1Sum u layers = w3ef_branchL1Sum u (fun i : Fin n => layers ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩) := by
  subst h; rfl

private theorem w3ef_int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k
  | 0 => by rw [Int.pow_zero]; omega
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (w3ef_int_pow_nonneg ha k) ha

/-- Inductive `W`-space `L_1`-norm bound over `3 * q + r` layers (`r < 3`). -/
theorem w3ef_branchL1Sum_inW_bound :
    (q : Nat) → {r : Nat} → (hr : r < 3) → (u : W3efVec) → u.inW →
    (layers : Fin (3 * q + r) → W3efLayer3) →
    w3ef_branchL1Sum u layers ≤
      (if r = 0 then (1 : Int) else if r = 1 then 3 else 8) * (22 : Int) ^ q * u.l1
  | 0, r, hr, u, hW, layers => by
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl | rfl
      · unfold w3ef_branchL1Sum
        simp only [cubeSum, w3ef_robpWalshVec, Int.pow_zero, ↓reduceIte, mul_one, one_mul]
        exact Int.le_refl _
      · change w3ef_branchL1Sum u layers ≤ 3 * 1 * u.l1
        rw [w3ef_branchL1Sum_one]
        have h := w3ef_one_step_l1_le (layers ⟨0, by decide⟩) u hW
        omega
      · change w3ef_branchL1Sum u layers ≤ 8 * 1 * u.l1
        rw [w3ef_branchL1Sum_two]
        have h := w3ef_two_step_l1_le (layers ⟨0, by decide⟩) (layers ⟨1, by decide⟩) u hW
        omega
  | q + 1, r, hr, u, hW, layers => by
      have hdim : 3 * (q + 1) + r = (3 * q + r) + 3 := by omega
      let layers' : Fin ((3 * q + r) + 3) → W3efLayer3 := fun i => layers ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hdim.symm⟩
      rw [w3ef_branchL1Sum_cast hdim u layers, w3ef_branchL1Sum_split]
      have hstep : ∀ αL : Fin (3 * q + r) → Bool,
          w3ef_branchL1Sum (w3ef_robpWalshVec u (fun i => layers' (Fin.castAdd 3 i)) αL)
            (fun j : Fin 3 => layers' (Fin.natAdd (3 * q + r) j)) ≤
          22 * (w3ef_robpWalshVec u (fun i => layers' (Fin.castAdd 3 i)) αL).l1 := by
        intro αL
        rw [w3ef_branchL1Sum_three]
        exact w3ef_width3_three_step_l1_le_11_div_4 _ _ _ _ (w3ef_robpWalshVec_inW hW _ αL)
      calc cubeSum (fun αL : Fin (3 * q + r) → Bool =>
              w3ef_branchL1Sum (w3ef_robpWalshVec u (fun i => layers' (Fin.castAdd 3 i)) αL)
                (fun j : Fin 3 => layers' (Fin.natAdd (3 * q + r) j)))
          ≤ cubeSum (fun αL : Fin (3 * q + r) → Bool =>
              22 * (w3ef_robpWalshVec u (fun i => layers' (Fin.castAdd 3 i)) αL).l1) :=
            w3ef_cubeSum_le_cubeSum hstep
        _ = 22 * w3ef_branchL1Sum u (fun i => layers' (Fin.castAdd 3 i)) := cubeSum_mul_left _ _
        _ ≤ 22 * ((if r = 0 then (1 : Int) else if r = 1 then 3 else 8) * (22 : Int) ^ q * u.l1) :=
            Int.mul_le_mul_of_nonneg_left
              (w3ef_branchL1Sum_inW_bound q hr u hW (fun i => layers' (Fin.castAdd 3 i))) (by omega)
        _ = (if r = 0 then (1 : Int) else if r = 1 then 3 else 8) * (22 : Int) ^ (q + 1) * u.l1 := by
            rw [Int.pow_succ]; poly_ring_r

/-- Peeling 1 layer from the front of `w3ef_branchL1Sum`. -/
private theorem w3ef_branchL1Sum_peel1 {m : Nat} (p : W3efVec) (layers : Fin (1 + m) → W3efLayer3) :
    w3ef_branchL1Sum p layers =
      w3ef_branchL1Sum (w3ef_step0 (layers ⟨0, by omega⟩) p) (fun j : Fin m => layers (Fin.natAdd 1 j)) +
      w3ef_branchL1Sum (w3ef_step1 (layers ⟨0, by omega⟩) p) (fun j : Fin m => layers (Fin.natAdd 1 j)) := by
  rw [w3ef_branchL1Sum_split (m := 1) (k := m) p layers]
  simp only [cubeSum, w3ef_robpWalshVec, bsnoc_last]
  rfl

/-- Peeling 3 layers from the front of a nonnegative vector `p`:
    branch `(0,0,0)` stays nonnegative with `l1 = 8 * p.l1`, while the 7 nonzero branches lie in `W`
    and sum in `L_1` to at most `36 * p.l1`. -/
private theorem w3ef_branchL1Sum_nonneg_peel3 {m : Nat} (p : W3efVec) (hp : p.nonneg)
    (layers : Fin (3 + m) → W3efLayer3) :
    ∃ (p3 : W3efVec) (tail : Fin m → W3efLayer3),
      p3.nonneg ∧ p3.l1 = 8 * p.l1 ∧
      ∀ (C : Int), 0 ≤ C →
        (∀ u : W3efVec, u.inW → w3ef_branchL1Sum u tail ≤ C * u.l1) →
        w3ef_branchL1Sum p layers ≤ w3ef_branchL1Sum p3 tail + 36 * C * p.l1 := by
  let L0 := layers ⟨0, by omega⟩
  let L1 := layers ⟨1, by omega⟩
  let L2 := layers ⟨2, by omega⟩
  let tail : Fin m → W3efLayer3 := fun j => layers (Fin.natAdd 3 j)
  let p1 := w3ef_step0 L0 p
  let u1 := w3ef_step1 L0 p
  let p2 := w3ef_step0 L1 p1
  let u2 := w3ef_step1 L1 p1
  let p3 := w3ef_step0 L2 p2
  let u3 := w3ef_step1 L2 p2
  have hp1 : p1.nonneg := w3ef_step0_nonneg L0 hp
  have hp2 : p2.nonneg := w3ef_step0_nonneg L1 hp1
  have hp3 : p3.nonneg := w3ef_step0_nonneg L2 hp2
  have hp1_l1 : p1.l1 = 2 * p.l1 := w3ef_step0_nonneg_l1 L0 hp
  have hp2_l1 : p2.l1 = 4 * p.l1 := by rw [w3ef_step0_nonneg_l1 L1 hp1, hp1_l1]; omega
  have hp3_l1 : p3.l1 = 8 * p.l1 := by rw [w3ef_step0_nonneg_l1 L2 hp2, hp2_l1]; omega
  have hu1_l1 : u1.l1 ≤ 2 * p.l1 := w3ef_step1_nonneg_l1_le L0 hp
  have hu2_l1 : u2.l1 ≤ 4 * p.l1 := by
    have h := w3ef_step1_nonneg_l1_le L1 hp1
    change u2.l1 ≤ 2 * p1.l1 at h; omega
  have hu3_l1 : u3.l1 ≤ 8 * p.l1 := by
    have h := w3ef_step1_nonneg_l1_le L2 hp2
    change u3.l1 ≤ 2 * p2.l1 at h; omega
  refine ⟨p3, tail, hp3, hp3_l1, ?_⟩
  intro C hC hWbound
  rw [w3ef_branchL1Sum_split (m := 3) (k := m) p layers]
  simp only [cubeSum, w3ef_robpWalshVec, bsnoc_last, bsnoc_castSucc]
  -- The 8 prefix vectors are:
  -- (false,false,false) -> p3
  -- (false,false,true)  -> u3 (in W, l1 ≤ 8 p.l1)
  -- (false,true,false)  -> step0 L2 u2 (in W)
  -- (false,true,true)   -> step1 L2 u2 (in W)
  -- (true,false,false)  -> step0 L2 (step0 L1 u1) (in W)
  -- (true,false,true)   -> step1 L2 (step0 L1 u1) (in W)
  -- (true,true,false)   -> step0 L2 (step1 L1 u1) (in W)
  -- (true,true,true)    -> step1 L2 (step1 L1 u1) (in W)
  have hu1W : u1.inW := w3ef_step1_inW L0 p
  have hu2W : u2.inW := w3ef_step1_inW L1 p1
  have hu3W : u3.inW := w3ef_step1_inW L2 p2
  have hb_u3 := hWbound u3 hu3W
  have hb_u20 := hWbound (w3ef_step0 L2 u2) (w3ef_step0_inW L2 hu2W)
  have hb_u21 := hWbound (w3ef_step1 L2 u2) (w3ef_step1_inW L2 u2)
  have hb_u100 := hWbound (w3ef_step0 L2 (w3ef_step0 L1 u1)) (w3ef_step0_inW L2 (w3ef_step0_inW L1 hu1W))
  have hb_u101 := hWbound (w3ef_step1 L2 (w3ef_step0 L1 u1)) (w3ef_step1_inW L2 _)
  have hb_u110 := hWbound (w3ef_step0 L2 (w3ef_step1 L1 u1)) (w3ef_step0_inW L2 (w3ef_step1_inW L1 u1))
  have hb_u111 := hWbound (w3ef_step1 L2 (w3ef_step1 L1 u1)) (w3ef_step1_inW L2 _)
  have h1u2 : (w3ef_step0 L2 u2).l1 + (w3ef_step1 L2 u2).l1 ≤ 12 * p.l1 := by
    have := w3ef_one_step_l1_le L2 u2 hu2W
    unfold w3ef_step1L1 at this; omega
  have h2u1 : (w3ef_step0 L2 (w3ef_step0 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step0 L1 u1)).l1 +
      ((w3ef_step0 L2 (w3ef_step1 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step1 L1 u1)).l1) ≤ 16 * p.l1 := by
    have := w3ef_two_step_l1_le L1 L2 u1 hu1W
    unfold w3ef_step2L1 w3ef_step1L1 at this; omega
  have htotW : u3.l1 + ((w3ef_step0 L2 u2).l1 + (w3ef_step1 L2 u2).l1) +
      ((w3ef_step0 L2 (w3ef_step0 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step0 L1 u1)).l1 +
      ((w3ef_step0 L2 (w3ef_step1 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step1 L1 u1)).l1)) ≤ 36 * p.l1 := by
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left htotW hC
  have hL0 : layers (Fin.castAdd m ⟨0, by decide⟩) = L0 := rfl
  have hL1 : layers (Fin.castAdd m ⟨1, by decide⟩) = L1 := rfl
  have hL2 : layers (Fin.castAdd m ⟨2, by decide⟩) = L2 := rfl
  change
    ((w3ef_branchL1Sum p3 tail + w3ef_branchL1Sum (w3ef_step0 L2 (w3ef_step0 L1 u1)) tail) +
     (w3ef_branchL1Sum (w3ef_step0 L2 u2) tail + w3ef_branchL1Sum (w3ef_step0 L2 (w3ef_step1 L1 u1)) tail)) +
    ((w3ef_branchL1Sum u3 tail + w3ef_branchL1Sum (w3ef_step1 L2 (w3ef_step0 L1 u1)) tail) +
     (w3ef_branchL1Sum (w3ef_step1 L2 u2) tail + w3ef_branchL1Sum (w3ef_step1 L2 (w3ef_step1 L1 u1)) tail)) ≤
    w3ef_branchL1Sum p3 tail + 36 * C * p.l1
  have hCsum :
      C * u3.l1 + C * (w3ef_step0 L2 u2).l1 + C * (w3ef_step1 L2 u2).l1 +
      C * (w3ef_step0 L2 (w3ef_step0 L1 u1)).l1 + C * (w3ef_step1 L2 (w3ef_step0 L1 u1)).l1 +
      C * (w3ef_step0 L2 (w3ef_step1 L1 u1)).l1 + C * (w3ef_step1 L2 (w3ef_step1 L1 u1)).l1 =
      C * (u3.l1 + ((w3ef_step0 L2 u2).l1 + (w3ef_step1 L2 u2).l1) +
        ((w3ef_step0 L2 (w3ef_step0 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step0 L1 u1)).l1 +
        ((w3ef_step0 L2 (w3ef_step1 L1 u1)).l1 + (w3ef_step1 L2 (w3ef_step1 L1 u1)).l1))) := by
    poly_ring_r
  have hC36 : C * (36 * p.l1) = 36 * C * p.l1 := by poly_ring_r
  omega

/-- Exact global `L_1`-norm ceiling for any nonnegative starting vector `p` over `3 * Q + R` layers:
    `7 * w3ef_branchL1Sum p layers ≤ K_R * 22^Q * p.l1` where `K_0 = 18`, `K_1 = 54`, `K_2 = 144`
    (equivalently `≤ 36 * 22^Q * 2^R * p.l1`). -/
theorem w3ef_branchL1Sum_nonneg_bound :
    (Q : Nat) → {R : Nat} → (hR : R < 3) → (p : W3efVec) → p.nonneg →
    (layers : Fin (3 * Q + R) → W3efLayer3) →
    7 * w3ef_branchL1Sum p layers ≤
      (if R = 0 then (18 : Int) else if R = 1 then 54 else 144) * (22 : Int) ^ Q * p.l1
  | 0, R, hR, p, hp, layers => by
      have hp_nn : 0 ≤ p.l1 := p.l1_nonneg
      have hRc : R = 0 ∨ R = 1 ∨ R = 2 := by omega
      rcases hRc with rfl | rfl | rfl
      · unfold w3ef_branchL1Sum
        simp only [cubeSum, w3ef_robpWalshVec, Int.pow_zero, ↓reduceIte, mul_one]
        omega
      · change 7 * w3ef_branchL1Sum p layers ≤ 54 * 1 * p.l1
        rw [w3ef_branchL1Sum_one]
        unfold w3ef_step1L1
        have h0 := w3ef_step0_nonneg_l1 (layers ⟨0, by decide⟩) hp
        have h1 := w3ef_step1_nonneg_l1_le (layers ⟨0, by decide⟩) hp
        omega
      · change 7 * w3ef_branchL1Sum p layers ≤ 144 * 1 * p.l1
        rw [w3ef_branchL1Sum_two]
        unfold w3ef_step2L1 w3ef_step1L1
        let L0 := layers ⟨0, by decide⟩
        let L1 := layers ⟨1, by decide⟩
        have hp1 := w3ef_step0_nonneg L0 hp
        have hp1_l1 := w3ef_step0_nonneg_l1 L0 hp
        have hu1_l1 := w3ef_step1_nonneg_l1_le L0 hp
        have hp2_l1 := w3ef_step0_nonneg_l1 L1 hp1
        have hu2_l1 := w3ef_step1_nonneg_l1_le L1 hp1
        have h1u1 := w3ef_one_step_l1_le L1 (w3ef_step1 L0 p) (w3ef_step1_inW L0 p)
        unfold w3ef_step1L1 at h1u1
        change 7 * (((w3ef_step0 L1 (w3ef_step0 L0 p)).l1 + (w3ef_step1 L1 (w3ef_step0 L0 p)).l1) +
          ((w3ef_step0 L1 (w3ef_step1 L0 p)).l1 + (w3ef_step1 L1 (w3ef_step1 L0 p)).l1)) ≤ 144 * 1 * p.l1
        omega
  | Q + 1, R, hR, p, hp, layers => by
      have hdim : 3 * (Q + 1) + R = 3 + (3 * Q + R) := by omega
      let layers' : Fin (3 + (3 * Q + R)) → W3efLayer3 := fun i => layers ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hdim.symm⟩
      rw [w3ef_branchL1Sum_cast hdim p layers]
      obtain ⟨p3, tail, hp3, hp3_l1, hpeel⟩ := w3ef_branchL1Sum_nonneg_peel3 p hp layers'
      let cR : Int := if R = 0 then 1 else if R = 1 then 3 else 8
      let KR : Int := if R = 0 then 18 else if R = 1 then 54 else 144
      have hC_nn : 0 ≤ cR * (22 : Int) ^ Q := by
        have h22 : (0 : Int) ≤ (22 : Int) ^ Q := w3ef_int_pow_nonneg (by omega) Q
        have hcR : 0 ≤ cR := by
          have hRc : R = 0 ∨ R = 1 ∨ R = 2 := by omega
          rcases hRc with rfl | rfl | rfl <;> decide
        exact Int.mul_nonneg hcR h22
      have hstep := hpeel (cR * (22 : Int) ^ Q) hC_nn (fun u hW => w3ef_branchL1Sum_inW_bound Q hR u hW tail)
      have hih : 7 * w3ef_branchL1Sum p3 tail ≤ KR * (22 : Int) ^ Q * (8 * p.l1) := by
        have h := w3ef_branchL1Sum_nonneg_bound Q hR p3 hp3 tail
        rw [hp3_l1] at h; exact h
      have halg : 8 * KR + 7 * 36 * cR = 22 * KR := by
        have hRc : R = 0 ∨ R = 1 ∨ R = 2 := by omega
        rcases hRc with rfl | rfl | rfl <;> dsimp [KR, cR] <;> omega
      have h7 : 7 * w3ef_branchL1Sum p layers' ≤ 7 * w3ef_branchL1Sum p3 tail + 7 * (36 * (cR * (22 : Int) ^ Q) * p.l1) := by
        omega
      calc 7 * w3ef_branchL1Sum p layers'
          ≤ 7 * w3ef_branchL1Sum p3 tail + 7 * (36 * (cR * (22 : Int) ^ Q) * p.l1) := h7
        _ ≤ KR * (22 : Int) ^ Q * (8 * p.l1) + 7 * (36 * (cR * (22 : Int) ^ Q) * p.l1) := by omega
        _ = (8 * KR + 7 * 36 * cR) * (22 : Int) ^ Q * p.l1 := by poly_ring_r
        _ = (22 * KR) * (22 : Int) ^ Q * p.l1 := by rw [halg]
        _ = KR * (22 : Int) ^ (Q + 1) * p.l1 := by rw [Int.pow_succ]; poly_ring_r

/-- **Theorem 1.4(2) (`w3ef_width3_fourier_l1_le`)**:
    For every `N = 3Q + R` (`R < 3`) and every general width-3 ROBP `P : W3efROBP (3 * Q + R) 3`,
    `7 · ∑_α |W_P(α)| ≤ 36 · 22^Q · 2^R`
    (equivalently `‖(-1)^P̂‖_1 ≤ (36 / 7) · (11 / 4)^Q = O(1.40102^N)`). -/
theorem w3ef_width3_fourier_l1_le {Q R : Nat} (hR : R < 3) (P : W3efROBP (3 * Q + R) 3) :
    7 * w3ef_fourierL1Scaled (fun x => bsign (w3ef_eval P x)) ≤
      36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int) := by
  have hle : w3ef_fourierL1Scaled (fun x => bsign (w3ef_eval P x)) ≤
      w3ef_branchL1Sum (w3ef_basisVec P.init) (w3ef_robpLayers P) := by
    unfold w3ef_fourierL1Scaled w3ef_branchL1Sum w3ef_eval w3ef_robpLayers
    apply w3ef_cubeSum_le_cubeSum; intro α
    rw [w3ef_walshUnnorm_robp_eq_dot]
    exact W3efVec.abs_dot_bsign_le_l1 _ P.out
  have hb := w3ef_branchL1Sum_nonneg_bound Q hR (w3ef_basisVec P.init) (w3ef_basisVec_nonneg P.init) (w3ef_robpLayers P)
  rw [w3ef_basisVec_l1, mul_one] at hb
  have hK : (if R = 0 then (18 : Int) else if R = 1 then 54 else 144) ≤ 36 * ((2 ^ R : Nat) : Int) := by
    have hRc : R = 0 ∨ R = 1 ∨ R = 2 := by omega
    rcases hRc with rfl | rfl | rfl <;> decide
  have h22 : (0 : Int) ≤ (22 : Int) ^ Q := w3ef_int_pow_nonneg (by omega) Q
  have hmul := Int.mul_le_mul_of_nonneg_right hK h22
  have hcomm : 36 * ((2 ^ R : Nat) : Int) * (22 : Int) ^ Q = 36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int) := by
    poly_ring_r
  omega

/-- **Theorem 1.4(3) (`w3ef_width3_forrelation_sixth_pow_decay`)**:
    For every `N = 3Q + R` (`R < 3`), every general width-3 ROBP `P`, and every Boolean function `g`
    whatsoever (even an arbitrary circuit or oracle),
    `49 · 128^Q · 2^R · S(P, g)^2 ≤ 1296 · 121^Q · 2^{3(3Q + R)}`
    (equivalently `Φ(P, g)^2 ≤ (1296 / (49 · 2^R)) · (121 / 128)^Q`, decaying exponentially since `121 < 128`). -/
theorem w3ef_width3_forrelation_sixth_pow_decay {Q R : Nat} (hR : R < 3)
    (P : W3efROBP (3 * Q + R) 3) (g : (Fin (3 * Q + R) → Bool) → Bool) :
    49 * (128 : Int) ^ Q * ((2 ^ R : Nat) : Int) * (w3ef_forrSum (w3ef_eval P) g * w3ef_forrSum (w3ef_eval P) g) ≤
      1296 * (121 : Int) ^ Q * ((2 ^ (3 * (3 * Q + R)) : Nat) : Int) := by
  have h1 : 7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g) ≤ 36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int) := by
    have ha := w3ef_forrSum_le_fourierL1 (w3ef_eval P) g
    have hb := w3ef_width3_fourier_l1_le hR P
    omega
  have hnn : 0 ≤ 7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g) := by
    have := w3ef_abs_nonneg (w3ef_forrSum (w3ef_eval P) g); omega
  have hsq : (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g)) * (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g)) ≤
      (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) * (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) := by
    calc (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g)) * (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g))
        ≤ (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g)) * (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) :=
          Int.mul_le_mul_of_nonneg_left h1 hnn
      _ ≤ (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) * (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) :=
          Int.mul_le_mul_of_nonneg_right h1 (Int.le_trans hnn h1)
  have h128_nn : (0 : Int) ≤ (128 : Int) ^ Q * ((2 ^ R : Nat) : Int) :=
    Int.mul_nonneg (w3ef_int_pow_nonneg (by omega) Q) (Int.natCast_nonneg (2 ^ R))
  have hmul := Int.mul_le_mul_of_nonneg_left hsq h128_nn
  have hlhs : ((128 : Int) ^ Q * ((2 ^ R : Nat) : Int)) *
      ((7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g)) * (7 * w3ef_abs (w3ef_forrSum (w3ef_eval P) g))) =
      49 * (128 : Int) ^ Q * ((2 ^ R : Nat) : Int) * (w3ef_forrSum (w3ef_eval P) g * w3ef_forrSum (w3ef_eval P) g) := by
    have habs := w3ef_abs_sq (w3ef_forrSum (w3ef_eval P) g)
    have h49 : ∀ x y z : Int, (x * y) * ((7 * z) * (7 * z)) = 49 * x * y * (z * z) := fun x y z => by poly_ring_r
    rw [h49, habs]
  have hrhs_pow : ∀ q : Nat, (128 : Int) ^ q * ((22 : Int) ^ q * (22 : Int) ^ q) =
      (121 : Int) ^ q * ((2 ^ (9 * q) : Nat) : Int) := by
    intro q
    induction q with
    | zero => rfl
    | succ k ih =>
        have h9 : ((2 ^ (9 * (k + 1)) : Nat) : Int) = ((2 ^ (9 * k) : Nat) : Int) * 512 := by
          have : 2 ^ (9 * (k + 1)) = 2 ^ (9 * k) * 512 := by
            have : 9 * (k + 1) = 9 * k + 9 := by omega
            rw [this, Nat.pow_add]
          rw [this, Int.natCast_mul]; rfl
        have hnum : (128 : Int) * 22 * 22 = 121 * 512 := by decide
        have hre1 : ∀ a b c d e : Int, a * d * ((b * e) * (c * e)) = (a * (b * c)) * (d * e * e) :=
          fun a b c d e => by poly_ring_r
        have hre2 : ∀ a b c d : Int, (a * b) * (c * d) = (a * c) * (b * d) :=
          fun a b c d => by poly_ring_r
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, h9, hre1, ih, hnum, hre2]
  have h2R3 : ((2 ^ R : Nat) : Int) * (((2 ^ R : Nat) : Int) * ((2 ^ R : Nat) : Int)) =
      ((2 ^ (3 * R) : Nat) : Int) := by
    have hnat : 2 ^ R * (2 ^ R * 2 ^ R) = 2 ^ (3 * R) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    rw [← Int.natCast_mul, ← Int.natCast_mul, hnat]
  have hpow_tot : ((2 ^ (9 * Q) : Nat) : Int) * ((2 ^ (3 * R) : Nat) : Int) =
      ((2 ^ (3 * (3 * Q + R)) : Nat) : Int) := by
    have hnat : 2 ^ (9 * Q) * 2 ^ (3 * R) = 2 ^ (3 * (3 * Q + R)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← Int.natCast_mul, hnat]
  have hrhs : ((128 : Int) ^ Q * ((2 ^ R : Nat) : Int)) *
      ((36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int)) * (36 * (22 : Int) ^ Q * ((2 ^ R : Nat) : Int))) =
      1296 * (121 : Int) ^ Q * ((2 ^ (3 * (3 * Q + R)) : Nat) : Int) := by
    have h36 : (36 : Int) * 36 = 1296 := by decide
    have hre1 : ∀ a b c d : Int, (a * b) * ((d * c * b) * (d * c * b)) = (d * d) * (a * (c * c)) * (b * (b * b)) :=
      fun a b c d => by poly_ring_r
    have hre2 : ∀ a b c d : Int, a * (b * c) * d = a * b * (c * d) :=
      fun a b c d => by poly_ring_r
    rw [hre1, h36, hrhs_pow Q, h2R3, hre2, hpow_tot]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-! #### Unconditional Bent Impossibility for ALL Width-3 ROBPs on `N ≥ 3` (hence `N ≥ 4`) -/

/-- Pigeonhole on the 4 1-bit residual functions `Bool × Bool`: any map `Fin 3 → Bool × Bool`
    misses at least one of `(false, false), (true, true), (false, true), (true, false)`. -/
private theorem w3ef_pigeonhole_3_to_4 (g : Fin 3 → Bool × Bool) :
    (∀ s, g s ≠ (false, false)) ∨ (∀ s, g s ≠ (true, true)) ∨
    (∀ s, g s ≠ (false, true))  ∨ (∀ s, g s ≠ (true, false)) := by
  have hpair : ∀ (a b c : Bool × Bool),
      (a ≠ (false, false) ∧ b ≠ (false, false) ∧ c ≠ (false, false)) ∨
      (a ≠ (true, true)   ∧ b ≠ (true, true)   ∧ c ≠ (true, true)) ∨
      (a ≠ (false, true)  ∧ b ≠ (false, true)  ∧ c ≠ (false, true)) ∨
      (a ≠ (true, false)  ∧ b ≠ (true, false)  ∧ c ≠ (true, false)) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> decide
  have hcase : ∀ s : Fin 3, s = ⟨0, by decide⟩ ∨ s = ⟨1, by decide⟩ ∨ s = ⟨2, by decide⟩ := by
    intro ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hpair (g ⟨0, by decide⟩) (g ⟨1, by decide⟩) (g ⟨2, by decide⟩) with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; intro s; rcases hcase s with rfl | rfl | rfl <;> assumption
  · right; left; intro s; rcases hcase s with rfl | rfl | rfl <;> assumption
  · right; right; left; intro s; rcases hcase s with rfl | rfl | rfl <;> assumption
  · right; right; right; intro s; rcases hcase s with rfl | rfl | rfl <;> assumption

/-- Helper: if a half-Walsh slice `h : F_2^n → {-2, 0, +2}` is sign-definite (`h(x')^2 = ±2 h(x')`)
    and every Walsh coefficient satisfies `W_h(α')^2 = 2^{n+1}`, then `n = 1` (`N = 2`). -/
private theorem w3ef_sign_definite_bent_forces_n_eq_1 {n : Nat}
    (h : (Fin n → Bool) → Int) (sgn : Int) (hsgn : sgn * sgn = 1)
    (hquad : ∀ x', h x' * h x' = (2 * sgn) * h x')
    (hbent : ∀ α', w3ef_walshUnnorm h α' * w3ef_walshUnnorm h α' = ((2 ^ (n + 1) : Nat) : Int)) :
    n = 1 := by
  have hpar := w3ef_parseval h
  have hlhs : cubeSum (fun α' : Fin n → Bool => w3ef_walshUnnorm h α' * w3ef_walshUnnorm h α') =
      ((2 ^ n : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int) := by
    rw [w3ef_cubeSum_congr hbent, w3ef_cubeSum_const_int]
  have hrhs : ((2 ^ n : Nat) : Int) * cubeSum (fun x' => h x' * h x') =
      ((2 ^ n : Nat) : Int) * ((2 * sgn) * w3ef_walshUnnorm h vecZero) := by
    congr 1
    rw [w3ef_cubeSum_congr hquad, cubeSum_mul_left]
    congr 1
    unfold w3ef_walshUnnorm
    apply w3ef_cubeSum_congr; intro x'
    rw [bitVecDot_zero_right]; simp [bsign]
  rw [hlhs, hrhs] at hpar
  -- Cancel `2^n` and square both sides: `(2^{n+1})^2 = 4 * W_h(0)^2 = 4 * 2^{n+1} = 2^{n+3}`
  have hpos : ((2 ^ n : Nat) : Int) ≠ 0 := by
    have := Nat.two_pow_pos n; omega
  have hcancel : ((2 ^ (n + 1) : Nat) : Int) = (2 * sgn) * w3ef_walshUnnorm h vecZero :=
    Int.eq_of_mul_eq_mul_left hpos hpar
  have hsq : ((2 ^ (n + 1) : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int) =
      4 * ((2 ^ (n + 1) : Nat) : Int) := by
    calc ((2 ^ (n + 1) : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int)
        = ((2 * sgn) * w3ef_walshUnnorm h vecZero) * ((2 * sgn) * w3ef_walshUnnorm h vecZero) := by
          rw [hcancel]
      _ = 4 * (sgn * sgn) * (w3ef_walshUnnorm h vecZero * w3ef_walshUnnorm h vecZero) := by poly_ring_r
      _ = 4 * ((2 ^ (n + 1) : Nat) : Int) := by rw [hsgn, hbent vecZero]; poly_ring_r
  have hpos2 : ((2 ^ (n + 1) : Nat) : Int) ≠ 0 := by
    have := Nat.two_pow_pos (n + 1); omega
  have heq4 : ((2 ^ (n + 1) : Nat) : Int) = 4 := by
    have hmul : ((2 ^ (n + 1) : Nat) : Int) * ((2 ^ (n + 1) : Nat) : Int) =
        ((2 ^ (n + 1) : Nat) : Int) * 4 := by rw [hsq, mul_comm]
    exact Int.eq_of_mul_eq_mul_left hpos2 hmul
  have hnat4 : 2 ^ (n + 1) = 4 := by omega
  by_cases hn0 : n = 0
  · subst hn0; simp at hnat4
  · by_cases hn1 : n = 1
    · exact hn1
    · have hge2 : 2 ≤ n := by omega
      have hge3 : 3 ≤ n + 1 := by omega
      have hpow8 : 8 ≤ 2 ^ (n + 1) := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) hge3
        simpa using h
      omega

/-- **Unconditional Bent Impossibility for ALL Width-3 ROBPs on `N ≥ 3` (`w3ef_no_width3_bent_for_N_ge_3`)**:
    No width-3 ROBP on `N ≥ 3` bits can be bent (i.e., have `W_P(α)^2 = 2^N` for all `α`).
    (Tight: `x_0 x_1` is bent at `N = 2` with width 2 ≤ 3) -/
theorem w3ef_no_width3_bent_for_N_ge_3 {N : Nat} (hN : 3 ≤ N) (P : W3efROBP N 3) :
    ¬ (∀ α : Fin N → Bool,
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α *
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α = ((2 ^ N : Nat) : Int)) := by
  cases N with
  | zero => omega
  | succ n =>
      intro hbent
      let g : Fin 3 → Bool × Bool := fun s =>
        (P.out (P.step (Fin.last n) false s), P.out (P.step (Fin.last n) true s))
      let f0 : (Fin n → Bool) → Bool := fun x' => w3ef_eval P (bsnoc x' false)
      let f1 : (Fin n → Bool) → Bool := fun x' => w3ef_eval P (bsnoc x' true)
      have hpair_mem : ∀ x' : Fin n → Bool,
          (f0 x', f1 x') = g (w3ef_evalState P.init (fun i => P.step i.castSucc) x') := by
        intro x'
        dsimp [f0, f1, g, w3ef_eval]
        rw [w3ef_evalState_bsnoc, w3ef_evalState_bsnoc]
      let hPlus : (Fin n → Bool) → Int := fun x' => bsign (f0 x') + bsign (f1 x')
      let hMinus : (Fin n → Bool) → Int := fun x' => bsign (f0 x') - bsign (f1 x')
      have hWPlus : ∀ α' : Fin n → Bool,
          w3ef_walshUnnorm hPlus α' = w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) (bsnoc α' false) := by
        intro α'
        unfold w3ef_walshUnnorm hPlus
        simp only [cubeSum]
        rw [← cubeSum_add]
        apply w3ef_cubeSum_congr; intro x'
        rw [w3ef_bitVecDot_bsnoc, w3ef_bitVecDot_bsnoc]
        simp only [Bool.and_false, Bool.xor_false]
        dsimp [f0, f1]; poly_ring_r
      have hWMinus : ∀ α' : Fin n → Bool,
          w3ef_walshUnnorm hMinus α' = w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) (bsnoc α' true) := by
        intro α'
        unfold w3ef_walshUnnorm hMinus
        simp only [cubeSum]
        rw [← cubeSum_add]
        apply w3ef_cubeSum_congr; intro x'
        rw [w3ef_bitVecDot_bsnoc, w3ef_bitVecDot_bsnoc, Bool.false_and, Bool.true_and,
            Bool.xor_false, w3ef_bsign_xor]
        dsimp [f0, f1]
        change bsign (bitVecDot x' α') * (bsign (w3ef_eval P (bsnoc x' false)) - bsign (w3ef_eval P (bsnoc x' true))) =
          bsign (bitVecDot x' α') * bsign (w3ef_eval P (bsnoc x' false)) +
          bsign (bitVecDot x' α') * (-1) * bsign (w3ef_eval P (bsnoc x' true))
        poly_ring_r
      have hbentPlus : ∀ α', w3ef_walshUnnorm hPlus α' * w3ef_walshUnnorm hPlus α' = ((2 ^ (n + 1) : Nat) : Int) := by
        intro α'; rw [hWPlus]; exact hbent (bsnoc α' false)
      have hbentMinus : ∀ α', w3ef_walshUnnorm hMinus α' * w3ef_walshUnnorm hMinus α' = ((2 ^ (n + 1) : Nat) : Int) := by
        intro α'; rw [hWMinus]; exact hbent (bsnoc α' true)
      have hn1 : n = 1 := by
        rcases w3ef_pigeonhole_3_to_4 g with hmiss | hmiss | hmiss | hmiss
        · apply w3ef_sign_definite_bent_forces_n_eq_1 hPlus (-1) rfl _ hbentPlus
          intro x'
          have hne := hmiss (w3ef_evalState P.init (fun i => P.step i.castSucc) x')
          rw [← hpair_mem x'] at hne
          dsimp [hPlus]
          cases h0 : f0 x' <;> cases h1 : f1 x'
          · exact absurd (by rw [h0, h1]) hne
          · rfl
          · rfl
          · rfl
        · apply w3ef_sign_definite_bent_forces_n_eq_1 hPlus 1 rfl _ hbentPlus
          intro x'
          have hne := hmiss (w3ef_evalState P.init (fun i => P.step i.castSucc) x')
          rw [← hpair_mem x'] at hne
          dsimp [hPlus]
          cases h0 : f0 x' <;> cases h1 : f1 x'
          · rfl
          · rfl
          · rfl
          · exact absurd (by rw [h0, h1]) hne
        · apply w3ef_sign_definite_bent_forces_n_eq_1 hMinus (-1) rfl _ hbentMinus
          intro x'
          have hne := hmiss (w3ef_evalState P.init (fun i => P.step i.castSucc) x')
          rw [← hpair_mem x'] at hne
          dsimp [hMinus]
          cases h0 : f0 x' <;> cases h1 : f1 x'
          · rfl
          · exact absurd (by rw [h0, h1]) hne
          · rfl
          · rfl
        · apply w3ef_sign_definite_bent_forces_n_eq_1 hMinus 1 rfl _ hbentMinus
          intro x'
          have hne := hmiss (w3ef_evalState P.init (fun i => P.step i.castSucc) x')
          rw [← hpair_mem x'] at hne
          dsimp [hMinus]
          cases h0 : f0 x' <;> cases h1 : f1 x'
          · rfl
          · rfl
          · exact absurd (by rw [h0, h1]) hne
          · rfl
      omega

/-- **Theorem 1.4(2) Corollary (`w3ef_no_width3_robp_bent_ge_4` & `w3ef_no_width3_bent_for_N_ge_4`)**:
    No width-3 ROBP on `N ≥ 4` bits is bent. -/
theorem w3ef_no_width3_robp_bent_ge_4 {N : Nat} (hN : 4 ≤ N) (P : W3efROBP N 3) :
    ¬ (∀ α : Fin N → Bool,
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α *
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α = ((2 ^ N : Nat) : Int)) :=
  w3ef_no_width3_bent_for_N_ge_3 (by omega) P

theorem w3ef_no_width3_bent_for_N_ge_4 {N : Nat} (hN : 4 ≤ N) (P : W3efROBP N 3) :
    ¬ (∀ α : Fin N → Bool,
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α *
        w3ef_walshUnnorm (fun x => bsign (w3ef_eval P x)) α = ((2 ^ N : Nat) : Int)) :=
  w3ef_no_width3_robp_bent_ge_4 hN P

/-! ### Section 4: Part 4 — White-Box Extremal Forrelation Collapse, Linear-Derivative Chain, & Char-2 Cubic `M^#` Singularity (`Theorems 2.1, 2.3, 2.4`) -/

/-- **Theorem 2.1 (`w3ef_extremal_single_point_sign`)**:
    If `f : F_2^{2m} → Bool` is bent with dual `fDual` (`(-1)^{fDual(y)} · 2^m = W_f(y)`) and
    `g(y) = fDual(y) ⊕ σ`, then the global sign bit `σ` collapses to a single-point evaluation
    `g(0^n)` times the bias sum `∑_x (-1)^{f(x)}`:
    `(-1)^σ · 2^m = (-1)^{g(0^n)} · ∑_x (-1)^{f(x)}`. -/
theorem w3ef_extremal_single_point_sign {m : Nat}
    (f g fDual : (Fin (2 * m) → Bool) → Bool) (σ : Bool)
    (hDual : ∀ y : Fin (2 * m) → Bool,
      bsign (fDual y) * ((2 ^ m : Nat) : Int) = w3ef_walshUnnorm (fun x => bsign (f x)) y)
    (hRel : ∀ y : Fin (2 * m) → Bool, g y = xor (fDual y) σ) :
    bsign σ * ((2 ^ m : Nat) : Int) = bsign (g vecZero) * phaseSum f := by
  have hW0 : w3ef_walshUnnorm (fun x => bsign (f x)) vecZero = phaseSum f := by
    unfold w3ef_walshUnnorm phaseSum
    apply w3ef_cubeSum_congr; intro x
    rw [bitVecDot_zero_right]; simp [bsign]
  have h0 := hDual vecZero
  rw [hW0] at h0
  rw [hRel vecZero, w3ef_bsign_xor, ← h0]
  calc bsign σ * ((2 ^ m : Nat) : Int)
      = (bsign (fDual vecZero) * bsign (fDual vecZero)) * (bsign σ * ((2 ^ m : Nat) : Int)) := by
        rw [w3ef_bsign_mul_self, one_mul]
    _ = bsign (fDual vecZero) * bsign σ * (bsign (fDual vecZero) * ((2 ^ m : Nat) : Int)) := by
        poly_ring_r

/-- Exact extremality identity: under the dual-bent relation `g = fDual ⊕ σ`, the `2`-Forrelation
    integer sum is `S(f, g) = (-1)^σ · 2^{3m}` (i.e., `Φ(f, g) = (-1)^σ ∈ {-1, +1}`). -/
theorem w3ef_extremal_forrSum_eq {m : Nat}
    (f g fDual : (Fin (2 * m) → Bool) → Bool) (σ : Bool)
    (hDual : ∀ y : Fin (2 * m) → Bool,
      bsign (fDual y) * ((2 ^ m : Nat) : Int) = w3ef_walshUnnorm (fun x => bsign (f x)) y)
    (hRel : ∀ y : Fin (2 * m) → Bool, g y = xor (fDual y) σ) :
    w3ef_forrSum f g = bsign σ * ((2 ^ (3 * m) : Nat) : Int) := by
  rw [w3ef_forrSum_eq_walsh_dot]
  have hterm : (fun y : Fin (2 * m) → Bool =>
      w3ef_walshUnnorm (fun x => bsign (f x)) y * bsign (g y)) =
      (fun _ : Fin (2 * m) → Bool => bsign σ * ((2 ^ m : Nat) : Int)) := by
    funext y
    rw [← hDual y, hRel y, w3ef_bsign_xor]
    calc bsign (fDual y) * ((2 ^ m : Nat) : Int) * (bsign (fDual y) * bsign σ)
        = (bsign (fDual y) * bsign (fDual y)) * (bsign σ * ((2 ^ m : Nat) : Int)) := by poly_ring_r
      _ = bsign σ * ((2 ^ m : Nat) : Int) := by rw [w3ef_bsign_mul_self, one_mul]
  rw [hterm, w3ef_cubeSum_const_int]
  have hpow : ((2 ^ (2 * m) : Nat) : Int) * ((2 ^ m : Nat) : Int) = ((2 ^ (3 * m) : Nat) : Int) := by
    have hnat : 2 ^ (2 * m) * 2 ^ m = 2 ^ (3 * m) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← Int.natCast_mul, hnat]
  calc ((2 ^ (2 * m) : Nat) : Int) * (bsign σ * ((2 ^ m : Nat) : Int))
      = bsign σ * (((2 ^ (2 * m) : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by poly_ring_r
    _ = bsign σ * ((2 ^ (3 * m) : Nat) : Int) := by rw [hpow]

/-! #### Exact Linear-Derivative Chain (`Theorem 2.3`) -/

/-- `k`-th iterated discrete directional derivative `D_{d_{k-1}} ⋯ D_{d_0} f(x)`. -/
def w3ef_iterDeriv {n : Nat} :
    (k : Nat) → ((Fin n → Bool) → Bool) → (Fin k → Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, f, _, x => f x
  | k + 1, f, dirs, x =>
      w3ef_iterDeriv k (deriv1 f (dirs (Fin.last k))) (fun i => dirs i.castSucc) x

/-- Reed–Muller / Gowers algebraic-degree predicate `deg(g) ≤ d`:
    every `(d + 1)`-st iterated discrete derivative vanishes identically. -/
def w3ef_degLe {n : Nat} (d : Nat) (g : (Fin n → Bool) → Bool) : Prop :=
  ∀ (dirs : Fin (d + 1) → Fin n → Bool) (x : Fin n → Bool), w3ef_iterDeriv (d + 1) g dirs x = false

/-- The `r`-th linear-derivative chain set `V_r = {u : deg(D_u f) ≤ r - 1}` (indexed by `k = r - 1`). -/
def w3ef_derivSubspace {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) (u : Fin n → Bool) : Prop :=
  w3ef_degLe k (deriv1 f u)

theorem w3ef_iterDeriv_const_false {n : Nat} :
    (k : Nat) → (dirs : Fin k → Fin n → Bool) → (x : Fin n → Bool) →
    w3ef_iterDeriv k (fun _ => false) dirs x = false
  | 0, _, _ => rfl
  | k + 1, dirs, x => by
      simp only [w3ef_iterDeriv]
      have h : deriv1 (fun _ : Fin n → Bool => false) (dirs (Fin.last k)) = (fun _ => false) :=
        funext (deriv1_const false _)
      rw [h]
      exact w3ef_iterDeriv_const_false k (fun i => dirs i.castSucc) x

theorem w3ef_iterDeriv_xor {n : Nat} :
    (k : Nat) → (f g : (Fin n → Bool) → Bool) → (dirs : Fin k → Fin n → Bool) → (x : Fin n → Bool) →
    w3ef_iterDeriv k (fun z => xor (f z) (g z)) dirs x =
      xor (w3ef_iterDeriv k f dirs x) (w3ef_iterDeriv k g dirs x)
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, dirs, x => by
      simp only [w3ef_iterDeriv]
      have h : deriv1 (fun z => xor (f z) (g z)) (dirs (Fin.last k)) =
          fun z => xor (deriv1 f (dirs (Fin.last k)) z) (deriv1 g (dirs (Fin.last k)) z) :=
        funext (deriv1_xor_fn f g _)
      rw [h]
      exact w3ef_iterDeriv_xor k _ _ (fun i => dirs i.castSucc) x

theorem w3ef_iterDeriv_translate {n : Nat} :
    (k : Nat) → (g : (Fin n → Bool) → Bool) → (v : Fin n → Bool) →
    (dirs : Fin k → Fin n → Bool) → (x : Fin n → Bool) →
    w3ef_iterDeriv k (fun z => g (vecXor z v)) dirs x = w3ef_iterDeriv k g dirs (vecXor x v)
  | 0, _, _, _, _ => rfl
  | k + 1, g, v, dirs, x => by
      simp only [w3ef_iterDeriv]
      have h : deriv1 (fun z => g (vecXor z v)) (dirs (Fin.last k)) =
          fun z => deriv1 g (dirs (Fin.last k)) (vecXor z v) := by
        funext z
        unfold deriv1
        dsimp only
        rw [vecXor_right_comm z (dirs (Fin.last k)) v]
      rw [h]
      exact w3ef_iterDeriv_translate k _ v (fun i => dirs i.castSucc) x

private theorem w3ef_iterDeriv_comm_deriv1 {n : Nat} :
    (k : Nat) → (g : (Fin n → Bool) → Bool) → (v : Fin n → Bool) →
    (dirs : Fin k → Fin n → Bool) → (x : Fin n → Bool) →
    deriv1 (w3ef_iterDeriv k g dirs) v x = w3ef_iterDeriv k (deriv1 g v) dirs x
  | 0, _, _, _, _ => rfl
  | k + 1, g, v, dirs, x => by
      have hstep : w3ef_iterDeriv (k + 1) g dirs =
          w3ef_iterDeriv k (deriv1 g (dirs (Fin.last k))) (fun i => dirs i.castSucc) := rfl
      rw [hstep, w3ef_iterDeriv_comm_deriv1 k (deriv1 g (dirs (Fin.last k))) v (fun i => dirs i.castSucc) x]
      have hc : deriv1 (deriv1 g (dirs (Fin.last k))) v = deriv1 (deriv1 g v) (dirs (Fin.last k)) :=
        funext (fun z => deriv2_comm g (dirs (Fin.last k)) v z)
      rw [hc]
      rfl

/-- Translating the input of any degree-`≤ k` polynomial leaves its homogeneous degree-`k`
    iterated derivative identically unchanged. -/
theorem w3ef_iterDeriv_top_shift_invariant {n : Nat} {k : Nat} {g : (Fin n → Bool) → Bool}
    (hdeg : w3ef_degLe k g) (v : Fin n → Bool) (dirs : Fin k → Fin n → Bool) (x : Fin n → Bool) :
    w3ef_iterDeriv k (fun z => g (vecXor z v)) dirs x = w3ef_iterDeriv k g dirs x := by
  rw [w3ef_iterDeriv_translate]
  let dirs' : Fin (k + 1) → Fin n → Bool := fun i =>
    if h : i.val < k then dirs ⟨i.val, h⟩ else v
  have hlast : dirs' (Fin.last k) = v := by simp [dirs']
  have hpre : (fun i : Fin k => dirs' i.castSucc) = dirs := by
    funext i; simp [dirs', i.isLt]
  have hzero := hdeg dirs' x
  simp only [w3ef_iterDeriv, hlast, hpre] at hzero
  rw [← w3ef_iterDeriv_comm_deriv1] at hzero
  unfold deriv1 at hzero
  cases ha : w3ef_iterDeriv k g dirs (vecXor x v) <;> cases hb : w3ef_iterDeriv k g dirs x <;>
    rw [ha, hb] at hzero <;> first | rfl | exact Bool.noConfusion hzero

/-- Exact derivative cocycle identity: `D_{u ⊕ v} f(x) = (D_u f)(x ⊕ v) ⊕ (D_v f)(x)`. -/
theorem w3ef_deriv1_cocycle {n : Nat} (f : (Fin n → Bool) → Bool) (u v x : Fin n → Bool) :
    deriv1 f (vecXor u v) x = xor (deriv1 f u (vecXor x v)) (deriv1 f v x) := by
  unfold deriv1
  have hx : vecXor x (vecXor u v) = vecXor (vecXor x v) u := by
    rw [← vecXor_assoc, vecXor_right_comm x u v]
  rw [hx]
  cases f (vecXor (vecXor x v) u) <;> cases f (vecXor x v) <;> cases f x <;> rfl

/-- **Theorem 2.3(1) (`w3ef_top_degree_derivative_linear`)**:
    For any Boolean function `f : F_2^n → Bool`, any `k` (representing degree `r - 1`), and any
    `u, v` with `deg(D_u f) ≤ k` and `deg(D_v f) ≤ k`:
    1. `deg(D_{u ⊕ v} f) ≤ k` (`V_{k+1}` is closed under XOR), AND
    2. the top homogeneous degree-`k` derivative is strictly `F_2`-linear in `u`:
       `w3ef_iterDeriv k (D_{u ⊕ v} f) = w3ef_iterDeriv k (D_u f) ⊕ w3ef_iterDeriv k (D_v f)`. -/
theorem w3ef_top_degree_derivative_linear {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat)
    {u v : Fin n → Bool}
    (hu : w3ef_degLe k (deriv1 f u)) (hv : w3ef_degLe k (deriv1 f v)) :
    w3ef_degLe k (deriv1 f (vecXor u v)) ∧
    ∀ (dirs : Fin k → Fin n → Bool) (x : Fin n → Bool),
      w3ef_iterDeriv k (deriv1 f (vecXor u v)) dirs x =
        xor (w3ef_iterDeriv k (deriv1 f u) dirs x) (w3ef_iterDeriv k (deriv1 f v) dirs x) := by
  have hfn : deriv1 f (vecXor u v) = fun z => xor (deriv1 f u (vecXor z v)) (deriv1 f v z) :=
    funext (w3ef_deriv1_cocycle f u v)
  constructor
  · intro dirs x
    rw [hfn, w3ef_iterDeriv_xor, w3ef_iterDeriv_translate, hu dirs (vecXor x v), hv dirs x]
    rfl
  · intro dirs x
    rw [hfn, w3ef_iterDeriv_xor, w3ef_iterDeriv_top_shift_invariant hu v dirs x]

/-- **Theorem 2.3(2) (`w3ef_linear_chain_subspace`)**:
    Every level `V_{k+1} = {u : deg(D_u f) ≤ k}` of the Linear-Derivative Chain is an exact
    `F_2`-linear subspace of `F_2^n` (`0 ∈ V_{k+1}` and closed under `vecXor`). -/
theorem w3ef_linear_chain_subspace {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) :
    w3ef_derivSubspace f k vecZero ∧
    ∀ u v : Fin n → Bool, w3ef_derivSubspace f k u → w3ef_derivSubspace f k v →
      w3ef_derivSubspace f k (vecXor u v) := by
  constructor
  · intro dirs x
    have h0 : deriv1 f vecZero = fun _ => false := funext (deriv1_zero_dir f)
    rw [h0]
    exact w3ef_iterDeriv_const_false (k + 1) dirs x
  · intro u v hu hv
    exact (w3ef_top_degree_derivative_linear f k hu hv).1

/-- **Theorem 2.3(3) (`w3ef_gs_kernel_in_V2`)**:
    For every Girish–Servedio affine-scrambled Maiorana–McFarland function
    `f(x) = ⟨A_1 x, A_2 x⟩ ⊕ ⟨x, a⟩ ⊕ h(A_2 x)` (with arbitrary worst-case `h : F_2^m → Bool`),
    every vector `u ∈ ker(A_2)` yields a strictly affine derivative `D_u f` (`deg(D_u f) ≤ 1`),
    so `ker(A_2) ⊆ V_2` unconditionally. -/
theorem w3ef_gs_kernel_in_V2 {m : Nat}
    (A1 A2 : Fin m → Fin (2 * m) → Bool) (a : Fin (2 * m) → Bool) (h : (Fin m → Bool) → Bool)
    (u : Fin (2 * m) → Bool) (hu : matVecF2 A2 u = vecZero) :
    let f : (Fin (2 * m) → Bool) → Bool := fun x =>
      xor (xor (bitVecDot (matVecF2 A1 x) (matVecF2 A2 x)) (bitVecDot x a)) (h (matVecF2 A2 x))
    (∀ x, deriv1 f u x = xor (bitVecDot (matVecF2 A1 u) (matVecF2 A2 x)) (bitVecDot u a)) ∧
    w3ef_derivSubspace f 1 u := by
  intro f
  have hdu : ∀ x : Fin (2 * m) → Bool,
      deriv1 f u x = xor (bitVecDot (matVecF2 A1 u) (matVecF2 A2 x)) (bitVecDot u a) := by
    intro x
    unfold deriv1
    dsimp only [f]
    rw [matVecF2_xor A1 x u, matVecF2_xor A2 x u, hu, vecXor_zero_right,
        w3ef_bitVecDot_xor_left (matVecF2 A1 x) (matVecF2 A1 u) (matVecF2 A2 x),
        w3ef_bitVecDot_xor_left x u a]
    cases bitVecDot (matVecF2 A1 x) (matVecF2 A2 x) <;>
    cases bitVecDot (matVecF2 A1 u) (matVecF2 A2 x) <;>
    cases bitVecDot x a <;>
    cases bitVecDot u a <;>
    cases h (matVecF2 A2 x) <;> rfl
  refine ⟨hdu, ?_⟩
  intro dirs x
  show deriv1 (deriv1 (deriv1 f u) (dirs (Fin.last 1))) (dirs (Fin.castSucc (Fin.last 0))) x = false
  have h1 : deriv1 (deriv1 f u) (dirs (Fin.last 1)) =
      fun _ => bitVecDot (matVecF2 A1 u) (matVecF2 A2 (dirs (Fin.last 1))) := by
    funext z
    change xor (deriv1 f u (vecXor z (dirs (Fin.last 1)))) (deriv1 f u z) =
      bitVecDot (matVecF2 A1 u) (matVecF2 A2 (dirs (Fin.last 1)))
    rw [hdu (vecXor z (dirs (Fin.last 1))), hdu z, matVecF2_xor A2 z _,
        w3ef_bitVecDot_xor_right (matVecF2 A1 u)]
    cases bitVecDot (matVecF2 A1 u) (matVecF2 A2 z) <;>
    cases bitVecDot (matVecF2 A1 u) (matVecF2 A2 (dirs (Fin.last 1))) <;>
    cases bitVecDot u a <;> rfl
  rw [h1]
  exact deriv1_const _ (dirs (Fin.castSucc (Fin.last 0))) x

/-! #### Characteristic-2 Cubic `M^#` Singularity & Corank-2 Kernel Attack (`Theorem 2.4`) -/

/-- Characteristic-2 double-XOR pairing identity: for every symmetric zero-diagonal matrix `M` over
    `F_2`, `⨁_{i, j} M(i, j) = false` (off-diagonal pairs `(i, j)` and `(j, i)` cancel identically). -/
theorem w3ef_finXor_symm_zero_diag :
    {m : Nat} → (M : Fin m → Fin m → Bool) →
    (∀ i j, M i j = M j i) → (∀ i, M i i = false) →
    finXor (fun i => finXor (fun j => M i j)) = false
  | 0, _, _, _ => rfl
  | m + 1, M, hsymm, hdiag => by
      simp only [finXor]
      rw [finXor_xor]
      have hih := w3ef_finXor_symm_zero_diag (fun i j : Fin m => M i.castSucc j.castSucc)
        (fun i j => hsymm i.castSucc j.castSucc) (fun i => hdiag i.castSucc)
      have hcross : finXor (fun i : Fin m => M i.castSucc (Fin.last m)) =
          finXor (fun j : Fin m => M (Fin.last m) j.castSucc) :=
        finXor_congr (fun i => hsymm i.castSucc (Fin.last m))
      rw [hih, hcross, hdiag (Fin.last m)]
      cases finXor (fun j : Fin m => M (Fin.last m) j.castSucc) <;> rfl

/-- Off-diagonal `m × m` bilinear slice `B(r_2)` of a cubic `M^#` polynomial
    `⟨x_1, π(x_2)⟩` with symmetric zero-diagonal quadratic coefficient tensor `qsym a i j`. -/
def w3ef_cubicSliceB {m : Nat} (qsym : Fin m → Fin m → Fin m → Bool)
    (r2 : Fin m → Bool) : Fin m → Fin m → Bool :=
  fun a j => finXor (fun i : Fin m => qsym a i j && r2 i)

/-- **Theorem 2.4(1) (`w3ef_char2_cubic_slice_singular`)**:
    For every quadratic map `π : F_2^m → F_2^m` (encoded by any symmetric zero-diagonal tensor
    `qsym`) and every slice direction `r_2 ∈ F_2^m`, the off-diagonal slice matrix `B(r_2)` satisfies
    `B(r_2) · r_2 = 0` over `F_2`, proving `r_2 ∈ ker(B(r_2))` unconditionally. -/
theorem w3ef_char2_cubic_slice_singular {m : Nat}
    (qsym : Fin m → Fin m → Fin m → Bool)
    (hsymm : ∀ a i j, qsym a i j = qsym a j i)
    (hdiag : ∀ a i, qsym a i i = false)
    (r2 : Fin m → Bool) :
    matVecF2 (w3ef_cubicSliceB qsym r2) r2 = vecZero := by
  funext a
  unfold matVecF2 w3ef_cubicSliceB
  have hdist : (fun j : Fin m => finXor (fun i : Fin m => qsym a i j && r2 i) && r2 j) =
      (fun j : Fin m => finXor (fun i : Fin m => qsym a i j && r2 i && r2 j)) := by
    funext j; exact and_finXor_left _ _
  rw [hdist]
  exact w3ef_finXor_symm_zero_diag (fun j i => qsym a i j && r2 i && r2 j)
    (fun j i => by rw [hsymm a i j]; cases qsym a j i <;> cases r2 i <;> cases r2 j <;> rfl)
    (fun i => by rw [hdiag a i]; rfl)

/-- Full `2m × 2m` balanced Oil-and-Vinegar block slice matrix
    `M(r) = [[0, B(r_2)], [B(r_2)^T, C(r)]]` in hidden coordinates `(x_1, x_2)`. -/
def w3ef_cubicBlockSlice {m : Nat} (qsym : Fin m → Fin m → Fin m → Bool)
    (C : Fin m → Fin m → Bool) (r2 : Fin m → Bool) : Fin (m + m) → Fin (m + m) → Bool :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then false
      else w3ef_cubicSliceB qsym r2 ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else
      if hj : j.val < m then w3ef_cubicSliceB qsym r2 ⟨j.val, hj⟩ ⟨i.val - m, by omega⟩
      else C ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩

private theorem w3ef_finXor_split {a : Nat} :
    {b : Nat} → (q : Fin (a + b) → Bool) →
    finXor q = xor (finXor (fun k : Fin a => q (Fin.castAdd b k)))
                   (finXor (fun k : Fin b => q (Fin.natAdd a k)))
  | 0, q => by
      have h0 : finXor (fun k : Fin 0 => q (Fin.natAdd a k)) = false := rfl
      have h1 : finXor (fun k : Fin a => q (Fin.castAdd 0 k)) = finXor q := rfl
      rw [h0, h1]
      cases finXor q <;> rfl
  | b + 1, q => by
      show xor (finXor (fun k : Fin (a + b) => q k.castSucc)) (q (Fin.last (a + b))) = _
      rw [w3ef_finXor_split (fun k => q k.castSucc)]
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

/-- **Theorem 2.4(2) (`w3ef_cubic_block_slice_kernel`)**:
    1. Every `u = (u_1, 0) ∈ K` with `u_1 ∈ ker(B(r_2)^T)` lies in `ker(M(r))`.
    2. For every `u = (u_1, 0) ∈ K` (`r_2 = 0`), the slice `M(u)` has `B(0) = 0` and annihilates
       the entire `m`-dimensional subspace `K` (`rank(M(u)) ≤ m`). -/
theorem w3ef_cubic_block_slice_kernel {m : Nat}
    (qsym : Fin m → Fin m → Fin m → Bool) (C : Fin m → Fin m → Bool) (r2 : Fin m → Bool) :
    (∀ u1 : Fin m → Bool,
      matVecF2 (fun j a => w3ef_cubicSliceB qsym r2 a j) u1 = vecZero →
      matVecF2 (w3ef_cubicBlockSlice qsym C r2) (appendVec u1 vecZero) = vecZero) ∧
    (∀ v1 : Fin m → Bool,
      matVecF2 (w3ef_cubicBlockSlice qsym C vecZero) (appendVec v1 vecZero) = vecZero) := by
  have haux : ∀ (r2' u1 : Fin m → Bool),
      matVecF2 (fun j a => w3ef_cubicSliceB qsym r2' a j) u1 = vecZero →
      matVecF2 (w3ef_cubicBlockSlice qsym C r2') (appendVec u1 vecZero) = vecZero := by
    intro r2' u1 hu1
    funext i
    unfold matVecF2
    rw [w3ef_finXor_split]
    have hright0 : finXor (fun k : Fin m =>
        w3ef_cubicBlockSlice qsym C r2' i (Fin.natAdd m k) && appendVec u1 vecZero (Fin.natAdd m k)) = false := by
      have hz : (fun k : Fin m =>
          w3ef_cubicBlockSlice qsym C r2' i (Fin.natAdd m k) && appendVec u1 vecZero (Fin.natAdd m k)) =
          (fun _ => false) := by
        funext k
        have : appendVec u1 vecZero (Fin.natAdd m k) = false := by
          change splitRight (appendVec u1 vecZero) k = false
          rw [splitRight_appendVec]; rfl
        rw [this, Bool.and_false]
      rw [hz, finXor_const_false]
    rw [hright0]
    have hxf : ∀ b : Bool, xor b false = b := fun b => by cases b <;> rfl
    rw [hxf]
    by_cases hi : i.val < m
    · have hz : (fun k : Fin m =>
          w3ef_cubicBlockSlice qsym C r2' i (Fin.castAdd m k) && appendVec u1 vecZero (Fin.castAdd m k)) =
          (fun _ => false) := by
        funext k
        unfold w3ef_cubicBlockSlice
        simp only [hi, Fin.val_castAdd, k.isLt, ↓reduceDIte, Bool.false_and]
      rw [hz, finXor_const_false]; rfl
    · have hleft_eq : (fun k : Fin m =>
          w3ef_cubicBlockSlice qsym C r2' i (Fin.castAdd m k) && appendVec u1 vecZero (Fin.castAdd m k)) =
          (fun k : Fin m => w3ef_cubicSliceB qsym r2' k ⟨i.val - m, by omega⟩ && u1 k) := by
        funext k
        unfold w3ef_cubicBlockSlice
        have hu : appendVec u1 vecZero (Fin.castAdd m k) = u1 k := by
          change splitLeft (appendVec u1 vecZero) k = u1 k
          rw [splitLeft_appendVec]
        simp only [hi, Fin.val_castAdd, k.isLt, ↓reduceDIte, hu]
      rw [hleft_eq]
      exact congrFun hu1 ⟨i.val - m, by omega⟩
  refine ⟨haux r2, fun v1 => haux vecZero v1 ?_⟩
  funext j
  unfold matVecF2 w3ef_cubicSliceB
  have hz : (fun a : Fin m => finXor (fun i : Fin m => qsym a i j && vecZero i) && v1 a) =
      (fun _ => false) := by
    funext a
    have hz1 : (fun i : Fin m => qsym a i j && vecZero i) = (fun _ => false) := by
      funext i; simp [vecZero, zeroVec]
    rw [hz1, finXor_const_false, Bool.false_and]
  rw [hz, finXor_const_false]; rfl

/-- **Theorem 2.4(3) (`w3ef_mm_subspace_single_query_break`)**:
    Once the hidden subspace `K = {(x_1, 0)}` of a bent `M^#` function `f` is recovered and `y^*`
    is solved from the linear system `f(x_1, 0) = f(0, 0) ⊕ ⟨x_1, y_1^*⟩`, a single query to
    `g(y^*)` recovers the global sign bit `σ = f(0, 0) ⊕ g(y^*)`. -/
theorem w3ef_mm_subspace_single_query_break {m : Nat}
    (f g fDual : (Fin (m + m) → Bool) → Bool) (σ : Bool)
    (hDual : ∀ y : Fin (m + m) → Bool,
      bsign (fDual y) * ((2 ^ m : Nat) : Int) = w3ef_walshUnnorm (fun x => bsign (f x)) y)
    (hRel : ∀ y : Fin (m + m) → Bool, g y = xor (fDual y) σ)
    (y1 : Fin m → Bool)
    (hAffineK : ∀ x1 : Fin m → Bool,
      f (appendVec x1 vecZero) = xor (f vecZero) (bitVecDot x1 y1))
    (hBalOther : ∀ x2 : Fin m → Bool, x2 ≠ vecZero →
      cubeSum (fun x1 : Fin m → Bool => bsign (xor (f (appendVec x1 x2)) (bitVecDot x1 y1))) = 0) :
    σ = xor (f vecZero) (g (appendVec y1 vecZero)) := by
  let yStar : Fin (m + m) → Bool := appendVec y1 vecZero
  have hW : w3ef_walshUnnorm (fun x => bsign (f x)) yStar =
      bsign (f vecZero) * ((2 ^ m : Nat) : Int) := by
    unfold w3ef_walshUnnorm
    have hsplit : (fun x : Fin (m + m) → Bool => bsign (bitVecDot x yStar) * bsign (f x)) =
        (fun x : Fin (m + m) → Bool =>
          bsign (xor (f (appendVec (splitLeft x) (splitRight x))) (bitVecDot (splitLeft x) y1))) := by
      funext x
      have hx : appendVec (splitLeft x) (splitRight x) = x := by
        funext k; unfold appendVec splitLeft splitRight
        by_cases hk : k.val < m <;> simp [hk, Fin.castAdd, Fin.natAdd]
        congr 1; ext; dsimp only; omega
      have hdot : bitVecDot x yStar = bitVecDot (splitLeft x) y1 := by
        unfold bitVecDot
        rw [w3ef_finXor_split]
        have hr0 : finXor (fun k : Fin m => x (Fin.natAdd m k) && yStar (Fin.natAdd m k)) = false := by
          have hz : (fun k : Fin m => x (Fin.natAdd m k) && yStar (Fin.natAdd m k)) = (fun _ => false) := by
            funext k
            have : yStar (Fin.natAdd m k) = false := by
              change splitRight (appendVec y1 vecZero) k = false
              rw [splitRight_appendVec]; rfl
            rw [this, Bool.and_false]
          rw [hz, finXor_const_false]
        have hl : (fun k : Fin m => x (Fin.castAdd m k) && yStar (Fin.castAdd m k)) =
            (fun k : Fin m => splitLeft x k && y1 k) := by
          funext k
          have : yStar (Fin.castAdd m k) = y1 k := by
            change splitLeft (appendVec y1 vecZero) k = y1 k
            rw [splitLeft_appendVec]
          rw [this]; rfl
        rw [hr0, hl]
        cases finXor (fun k : Fin m => splitLeft x k && y1 k) <;> rfl
      rw [hx, hdot, w3ef_bsign_xor, mul_comm]
    rw [hsplit,
        cubeSum_appendVec (fun x1 x2 => bsign (xor (f (appendVec x1 x2)) (bitVecDot x1 y1))),
        w3ef_cubeSum_comm]
    have hcoset : (fun x2 : Fin m → Bool =>
        cubeSum (fun x1 : Fin m → Bool => bsign (xor (f (appendVec x1 x2)) (bitVecDot x1 y1)))) =
        (fun x2 : Fin m → Bool => if x2 = vecZero then bsign (f vecZero) * ((2 ^ m : Nat) : Int) else 0) := by
      funext x2
      by_cases hx2 : x2 = vecZero
      · subst hx2
        simp only [↓reduceIte]
        have hc : (fun x1 : Fin m → Bool => bsign (xor (f (appendVec x1 vecZero)) (bitVecDot x1 y1))) =
            (fun _ : Fin m → Bool => bsign (f vecZero)) := by
          funext x1
          rw [hAffineK x1]
          cases f vecZero <;> cases bitVecDot x1 y1 <;> rfl
        rw [hc, w3ef_cubeSum_const_int, mul_comm]
      · simp only [hx2, ↓reduceIte]
        exact hBalOther x2 hx2
    rw [hcoset, w3ef_cubeSum_single]
  have hd := hDual yStar
  rw [hW] at hd
  have hpos : ((2 ^ m : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos m; omega
  have hbs : bsign (fDual yStar) = bsign (f vecZero) := by
    have hmul : ((2 ^ m : Nat) : Int) * bsign (fDual yStar) = ((2 ^ m : Nat) : Int) * bsign (f vecZero) := by
      rw [mul_comm, hd, mul_comm]
    exact Int.eq_of_mul_eq_mul_left hpos hmul
  have hfDual : fDual yStar = f vecZero := by
    cases h1 : fDual yStar <;> cases h2 : f vecZero <;> rw [h1, h2] at hbs <;>
      first | rfl | exact absurd hbs (by decide)
  rw [hRel yStar, hfDual]
  cases f vecZero <;> cases σ <;> rfl

end PvPCore
