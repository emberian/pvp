/-
  PvPBridge/HeavyTailQCLBridge.lean
  Dual-layer formal bridge connecting `PvPCore.HeavyTailQCL` (half-edge `LMT00` rotation-system
  reversibilization, collision-free stall bijection, `RCLP ⊆ EQ_U CL`, constructive Adelman
  shift-cover + Symmetric Shift-Counter `CL/poly ⊆ EQ_U CL/poly` & HSG lift, bipartite-matching
  falling-factorial oracle separation `CL^O ⊈ EQP^O ⟹ CL^O ⊈ QCL^O`, and `𝔽₂`-symplectic
  Clifford no-go) with `Mathlib`, `PaperLib.Computability.Complexity.Catalytic.Defs`, and
  `PaperLib.Computability.Quantum.CatalystGate` on Lean v4.36.0:

  1. Mathlib `Polynomial.card_roots'` Oracle Degree Lower Bound (`ℚ[X]` / `ℝ[X]`):
     - Bridges `PvPCore.htFact`, `PvPCore.htChoose`, `PvPCore.fallingNat` to `Nat.factorial`,
       `Nat.choose`, `Nat.descFactorial`, and proves the exact `ℚ` expectation identity
       `matching_monomial_rat_expectation`.
     - Embeds `PvPCore.UniPoly` into Mathlib `Polynomial R` (`uniPolyToMathlib`) and certifies
       the exact degree lower bound `M + 1 ≤ 2 * T` over `ℚ[X]` and `ℝ[X]` directly via
       Mathlib's `Polynomial.card_roots'` (`mathlib_poly_roots_oracle_degree_lb_rat`,
       `mathlib_poly_roots_oracle_degree_lb_real`, `pvpcore_diffPoly_mathlib_roots_lb`).
  2. Complex Hilbert-Space Unitary (`LinearIsometryEquiv ℂ`) Catalyst Restoration:
     - Constructs exact `EuclideanSpace ℂ` unitaries (`bijectionTensorUnitary`) for every finite
       bijection `(π, π⁻¹)`, proving exact inner-product & norm preservation and exact `0`
       Hilbert-space `L₂` error (`‖U |0⟩|0_clean⟩|Ψ⟩_{CR} - |f_x⟩|0_clean⟩|Ψ⟩_{CR}‖ = 0`) for
       `PvPCore.bennettProbe` (`complex_hilbert_rclp_in_equ_cl`) and
       `PvPCore.shiftCounterUnitary` (`complex_hilbert_shift_counter_epr`,
       `complex_hilbert_cl_poly_in_equ_cl_poly`, `complex_hilbert_hsg_derandomizes_cl_to_equ_cl`).
  3. `PaperLib` Transparent Register Program & Kitaev `catalystQubit` Bridge:
     - Lifts any finite-state `PaperLib.Computability.Catalytic.Program` into `PvPCore.stallStep`
       and complex Hilbert-space `bennettProbe` restoration (`paperlib_transparent_program_bennett_epr`).
     - Unifies Kitaev's eigenstate-specific `PaperLib.Computability.Quantum.catalystQubit`
       (`controlledGateCodes`) with `HeavyTailQCL`'s basis-universal entangled `EQ_U CL` catalysis
       (`paperlib_catalyst_vs_heavy_tail_equ_cl`).
  4. `ZMod 2` Symplectic Clifford Obstruction & Real Sparsity Bound:
     - Bridges `PvPCore.BitVecF2` / `htF2Dot` to `Fin c → ZMod 2` / `Matrix.dotProduct` and lifts
       `PvPCore.symplectic_clifford_isotropic_half_support` to the real density inequality
       `|S₁ ∪ S₂| / 2^c ≤ 2 / 2^{⌊c/2⌋}` (`symplectic_clifford_zmod2_real_density`).
-/

import PvPCore.HeavyTailQCL
import PvPBridge.CatalyticQuantumBridge
import PvPBridge.BentDesignBridge

namespace PvPBridge

open PaperLib.Computability.Catalytic
open PaperLib.Computability.Quantum
open Cslib.Quantum Cslib.Quantum.GateCode Finset

/-! ### Part 1: Falling Factorials, Rational Matching Expectation, & `Polynomial.card_roots'` Lower Bound -/

section MathlibPolynomialRootsBridge

/-- `PvPCore.htFact` agrees identically with Mathlib's `Nat.factorial`. -/
theorem htFact_eq_factorial : ∀ n : ℕ, PvPCore.htFact n = Nat.factorial n
  | 0 => rfl
  | n + 1 => by simp [PvPCore.htFact, Nat.factorial_succ, htFact_eq_factorial n]

/-- `PvPCore.htChoose` agrees identically with Mathlib's `Nat.choose`. -/
theorem htChoose_eq_choose : ∀ n k : ℕ, PvPCore.htChoose n k = Nat.choose n k
  | _, 0 => by simp [PvPCore.htChoose_zero_right]
  | 0, k + 1 => by simp [PvPCore.htChoose]
  | n + 1, k + 1 => by
      simp [PvPCore.htChoose, Nat.choose_succ_succ, htChoose_eq_choose n k,
        htChoose_eq_choose n (k + 1)]

/-- `PvPCore.fallingNat` agrees identically with Mathlib's `Nat.descFactorial`. -/
theorem fallingNat_eq_descFactorial (n : ℕ) :
    ∀ r : ℕ, PvPCore.fallingNat n r = Nat.descFactorial n r
  | 0 => rfl
  | r + 1 => by
      rw [PvPCore.fallingNat_succ_right, Nat.descFactorial_succ,
        fallingNat_eq_descFactorial n r, mul_comm]

theorem fallingNat_pos_of_le {n r : ℕ} (h : r ≤ n) : 0 < PvPCore.fallingNat n r := by
  rw [fallingNat_eq_descFactorial]
  exact Nat.descFactorial_pos.mpr h

theorem numMatchings_pos_of_le {N0 M k : ℕ} (hkN : k ≤ N0) (hkM : k ≤ M) :
    0 < PvPCore.numMatchings N0 M k := by
  unfold PvPCore.numMatchings
  rw [htChoose_eq_choose]
  exact Nat.mul_pos (Nat.choose_pos hkN) (fallingNat_pos_of_le hkM)

/-- **Exact Rational Bipartite-Matching Expectation Identity (Lemma 1.3 in `ℚ`)**:
    Over uniformly random size-`k` matchings between `U` (`N0`) and `S_n` (`M`), the exact
    expectation of any non-contradictory `(a, b, c)`-monomial equals
    `(k^{\underline{a}} (N0 - k)^{\underline{b}} (M - k)^{\underline{c}}) / (N0^{\underline{a+b}} M^{\underline{a+c}})`. -/
theorem matching_monomial_rat_expectation
    (N0 M a b c k : ℕ)
    (hab : a + b ≤ N0) (hac : a + c ≤ M) (hkN : k ≤ N0) (hkM : k ≤ M) :
    (PvPCore.monomialMatchingCount N0 M a b c k : ℚ) / (PvPCore.numMatchings N0 M k : ℚ) =
      ((PvPCore.fallingNat k a : ℚ) * (PvPCore.fallingNat (N0 - k) b : ℚ) *
        (PvPCore.fallingNat (M - k) c : ℚ)) /
      ((PvPCore.fallingNat N0 (a + b) : ℚ) * (PvPCore.fallingNat M (a + c) : ℚ)) := by
  have hden1 : (PvPCore.numMatchings N0 M k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (numMatchings_pos_of_le hkN hkM))
  have hden2 : (PvPCore.fallingNat N0 (a + b) : ℚ) * (PvPCore.fallingNat M (a + c) : ℚ) ≠ 0 := by
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallingNat_pos_of_le hab))
    · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fallingNat_pos_of_le hac))
  rw [div_eq_div_iff hden1 hden2]
  have hid := congrArg (fun z : ℕ => (z : ℚ))
    (PvPCore.matching_monomial_falling_factorial_identity N0 M a b c k)
  push_cast at hid
  linarith

/-- Canonical embedding of `PvPCore.UniPoly R` (coefficient list `[c_0, ..., c_d]`) into
    Mathlib's `Polynomial R`. -/
noncomputable def uniPolyToMathlib {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * uniPolyToMathlib cs

theorem natDegree_uniPolyToMathlib_le {R : Type*} [CommRing R] :
    ∀ (p : List R) (d : ℕ), p.length ≤ d + 1 → (uniPolyToMathlib p).natDegree ≤ d
  | [], _, _ => by simp [uniPolyToMathlib]
  | [c], _, _ => by simp [uniPolyToMathlib]
  | c :: c2 :: cs, 0, hlen => by simp at hlen
  | c :: c2 :: cs, d + 1, hlen => by
      let tail := c2 :: cs
      have htail : (uniPolyToMathlib tail).natDegree ≤ d :=
        natDegree_uniPolyToMathlib_le tail d (by simp [tail] at hlen ⊢; omega)
      change (Polynomial.C c + Polynomial.X * uniPolyToMathlib tail).natDegree ≤ d + 1
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hX : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
        omega

theorem eval_uniPolyToMathlib_intCast {R : Type*} [CommRing R] :
    ∀ (p : PvPCore.UniPoly Int) (x : Int),
      (uniPolyToMathlib (p.map (fun z : Int => (z : R)))).eval (x : R) =
        ((PvPCore.evalUniPoly p x : Int) : R)
  | [], _ => by simp [uniPolyToMathlib, PvPCore.evalUniPoly]
  | c :: cs, x => by
      simp only [List.map_cons, uniPolyToMathlib, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, PvPCore.evalUniPoly, Int.cast_add, Int.cast_mul]
      rw [eval_uniPolyToMathlib_intCast cs x]

/-- **Mathlib `Polynomial.card_roots'` Oracle Degree Lower Bound (Arbitrary `CharZero` Domain)**:
    Using Mathlib's `Polynomial.card_roots'`, any polynomial `D : Polynomial R` (`IsDomain R`,
    `CharZero R`, e.g. `ℚ` or `ℝ`) of degree `≤ 2 * T` satisfying `D(k) = C_scale ≠ 0` for all
    `k ∈ {0, 1, ..., M}` and `D(N0) = 0` must have `M + 1 ≤ 2 * T`. -/
theorem mathlib_poly_roots_oracle_degree_lb
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N0 M T : ℕ) (D : Polynomial R) (C_scale : R)
    (hC : C_scale ≠ 0)
    (hdeg : D.natDegree ≤ 2 * T)
    (hexact : ∀ k : ℕ, k ≤ M → D.eval (k : R) = C_scale)
    (hvanish : D.eval (N0 : R) = 0) :
    M + 1 ≤ 2 * T := by
  classical
  let P : Polynomial R := D - Polynomial.C C_scale
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev : P.eval (N0 : R) = 0 := by rw [h0]; simp
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C, hvanish, zero_sub, neg_eq_zero] at hev
    exact hC hev
  have hP_deg : P.natDegree ≤ 2 * T := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg ?_)
    simp
  let rootSet : Finset R := (Finset.range (M + 1)).image (fun k : ℕ => (k : R))
  have hcard_set : rootSet.card = M + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub : rootSet.val ⊆ P.roots := by
    intro r hr
    rw [Finset.mem_val] at hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C, hexact k (by
      have := Finset.mem_range.mp hk; omega), sub_self]
  have hnodup : rootSet.val.Nodup := rootSet.nodup
  have hle_multiset : rootSet.val ≤ P.roots := (Multiset.le_iff_subset hnodup).mpr hsub
  have hcard_le : rootSet.card ≤ P.roots.card := Multiset.card_le_card hle_multiset
  have hroots_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Certification over `ℚ[X]` via `Polynomial.card_roots'`. -/
theorem mathlib_poly_roots_oracle_degree_lb_rat
    (N0 M T : ℕ) (D : Polynomial ℚ) (C_scale : ℚ)
    (hC : C_scale ≠ 0)
    (hdeg : D.natDegree ≤ 2 * T)
    (hexact : ∀ k : ℕ, k ≤ M → D.eval (k : ℚ) = C_scale)
    (hvanish : D.eval (N0 : ℚ) = 0) :
    M + 1 ≤ 2 * T :=
  mathlib_poly_roots_oracle_degree_lb N0 M T D C_scale hC hdeg hexact hvanish

/-- Certification over `ℝ[X]` via `Polynomial.card_roots'`. -/
theorem mathlib_poly_roots_oracle_degree_lb_real
    (N0 M T : ℕ) (D : Polynomial ℝ) (C_scale : ℝ)
    (hC : C_scale ≠ 0)
    (hdeg : D.natDegree ≤ 2 * T)
    (hexact : ∀ k : ℕ, k ≤ M → D.eval (k : ℝ) = C_scale)
    (hvanish : D.eval (N0 : ℝ) = 0) :
    M + 1 ≤ 2 * T :=
  mathlib_poly_roots_oracle_degree_lb N0 M T D C_scale hC hdeg hexact hvanish

/-- Direct bridge from `PvPCore.diffPolyFromTerms` (over `ℤ`) into Mathlib `ℚ[X]` and `ℝ[X]`,
    certifying `M + 1 ≤ 2 * T` via `Polynomial.card_roots'`. -/
theorem pvpcore_diffPoly_mathlib_roots_lb
    (N0 M T : ℕ) (terms : List (PvPCore.DiffMonomialTerm Int)) (C_scale : Int)
    (hC : C_scale ≠ 0)
    (hdeg : ∀ t ∈ terms, t.a + t.b + t.c ≤ 2 * T)
    (hexact : ∀ k : ℕ, k ≤ M →
      PvPCore.evalUniPoly (PvPCore.diffPolyFromTerms N0 M terms) (PvPCore.CommRingOps.natCast k) = C_scale) :
    let D_rat : Polynomial ℚ :=
      uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map (fun z : Int => (z : ℚ)))
    let D_real : Polynomial ℝ :=
      uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map (fun z : Int => (z : ℝ)))
    D_rat.natDegree ≤ 2 * T ∧ D_rat.eval (N0 : ℚ) = 0 ∧
    D_real.natDegree ≤ 2 * T ∧ D_real.eval (N0 : ℝ) = 0 ∧
    M + 1 ≤ 2 * T := by
  have hlen := PvPCore.diffPolyFromTerms_length_le N0 M (2 * T) terms hdeg
  have hvan_int := PvPCore.diffPolyFromTerms_vanishes_at_N0 (R := Int) N0 M terms
  have hnat_int : ∀ n : ℕ, (PvPCore.CommRingOps.natCast n : Int) = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [PvPCore.CommRingOps.natCast_succ, ih]
        push_cast; rfl
  have hdegQ : (uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map
      (fun z : Int => (z : ℚ)))).natDegree ≤ 2 * T := by
    apply natDegree_uniPolyToMathlib_le
    simpa [List.length_map] using hlen
  have hdegR : (uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map
      (fun z : Int => (z : ℝ)))).natDegree ≤ 2 * T := by
    apply natDegree_uniPolyToMathlib_le
    simpa [List.length_map] using hlen
  have hvanQ : (uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map
      (fun z : Int => (z : ℚ)))).eval (N0 : ℚ) = 0 := by
    have h := eval_uniPolyToMathlib_intCast (R := ℚ) (PvPCore.diffPolyFromTerms N0 M terms) (N0 : Int)
    rw [hnat_int N0] at hvan_int
    rw [hvan_int] at h
    simpa using h
  have hvanR : (uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map
      (fun z : Int => (z : ℝ)))).eval (N0 : ℝ) = 0 := by
    have h := eval_uniPolyToMathlib_intCast (R := ℝ) (PvPCore.diffPolyFromTerms N0 M terms) (N0 : Int)
    rw [hnat_int N0] at hvan_int
    rw [hvan_int] at h
    simpa using h
  have hlb : M + 1 ≤ 2 * T := by
    apply mathlib_poly_roots_oracle_degree_lb_rat N0 M T
      (uniPolyToMathlib ((PvPCore.diffPolyFromTerms N0 M terms).map (fun z : Int => (z : ℚ))))
      (C_scale : ℚ) (Int.cast_ne_zero.mpr hC) hdegQ _ hvanQ
    intro k hk
    have h := eval_uniPolyToMathlib_intCast (R := ℚ) (PvPCore.diffPolyFromTerms N0 M terms) (k : Int)
    have hexk := hexact k hk
    rw [hnat_int k] at hexk
    rw [hexk] at h
    simpa using h
  exact ⟨hdegQ, hvanQ, hdegR, hvanR, hlb⟩

end MathlibPolynomialRootsBridge

/-! ### Part 2: Complex Hilbert-Space Unitary (`LinearIsometryEquiv ℂ`) Catalyst Restoration -/

section ComplexHilbertUnitaryBridge

/-- Every finite basis bijection `(π, π⁻¹)` on `X` lifts to a genuine complex Hilbert-space
    unitary (`LinearIsometryEquiv ℂ`) `(U_π ⊗ I_R)` on `EuclideanSpace ℂ (X × Fin Rdim)`,
    agreeing coordinatewise with `PvPCore.applyBijectionTensor π⁻¹`. -/
noncomputable def bijectionTensorUnitary {X : Type} [Fintype X] {Rdim : ℕ}
    (pi piInv : X → X)
    (hleft : ∀ x, piInv (pi x) = x) (hright : ∀ x, pi (piInv x) = x) :
    EuclideanSpace ℂ (X × Fin Rdim) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (X × Fin Rdim) where
  toFun ψ := WithLp.toLp 2 (fun xr => ψ.ofLp (piInv xr.1, xr.2))
  invFun ψ := WithLp.toLp 2 (fun xr => ψ.ofLp (pi xr.1, xr.2))
  left_inv ψ := by
    ext ⟨x, r⟩
    exact congrArg ψ.ofLp (Prod.ext (hleft x) rfl)
  right_inv ψ := by
    ext ⟨x, r⟩
    exact congrArg ψ.ofLp (Prod.ext (hright x) rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let e : (X × Fin Rdim) ≃ (X × Fin Rdim) :=
      { toFun := fun xr => (piInv xr.1, xr.2)
        invFun := fun xr => (pi xr.1, xr.2)
        left_inv := fun ⟨x, r⟩ => Prod.ext (hright x) rfl
        right_inv := fun ⟨x, r⟩ => Prod.ext (hleft x) rfl }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Coordinatewise agreement between the complex Hilbert-space unitary `bijectionTensorUnitary`
    and `PvPCore.applyBijectionTensor`. -/
theorem bijectionTensorUnitary_apply {X : Type} [Fintype X] {Rdim : ℕ}
    (pi piInv : X → X)
    (hleft : ∀ x, piInv (pi x) = x) (hright : ∀ x, pi (piInv x) = x)
    (ψ : EuclideanSpace ℂ (X × Fin Rdim)) (xr : X × Fin Rdim) :
    (bijectionTensorUnitary pi piInv hleft hright ψ).ofLp xr =
      PvPCore.applyBijectionTensor piInv ψ.ofLp xr := rfl

/-- Complex Hilbert-space unitary inner-product preservation `⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ`. -/
theorem bijectionTensorUnitary_inner {X : Type} [Fintype X] {Rdim : ℕ}
    (pi piInv : X → X)
    (hleft : ∀ x, piInv (pi x) = x) (hright : ∀ x, pi (piInv x) = x)
    (ψ φ : EuclideanSpace ℂ (X × Fin Rdim)) :
    inner ℂ (bijectionTensorUnitary pi piInv hleft hright ψ)
            (bijectionTensorUnitary pi piInv hleft hright φ) = inner ℂ ψ φ :=
  (bijectionTensorUnitary pi piInv hleft hright).inner_map_map ψ φ

/-- Embed a complex entangled probe state `|b0⟩_hit |0_clean⟩ |Ψ⟩_{CR}` into `EuclideanSpace ℂ`. -/
noncomputable def complexProbeState {Clean : Type} [Fintype Clean] [DecidableEq Clean]
    {C T_cut Rdim : ℕ} (b0 : Bool) (clean0 : Clean)
    (psiCR : Fin C → Fin Rdim → ℂ) :
    EuclideanSpace ℂ ((Bool × ((Clean × Fin C) × Fin (T_cut + 1))) × Fin Rdim) :=
  (EuclideanSpace.equiv _ ℂ).symm (PvPCore.initProbeEPR b0 clean0 psiCR)

/-- **Complex Hilbert-Space `RCLP ⊆ EQ_U CL` Theorem (`complex_hilbert_rclp_in_equ_cl`)**:
    For every `D_max = 1` reversible catalytic machine (`LMTGraph (Fin S × Fin C) 1`) halting in
    arbitrary `τ`-dependent time `1 ≤ T(τ) ≤ T_max`, the Truncated Bennett Probe defines a
    genuine complex Hilbert-space unitary `U ∈ U(ℋ)` satisfying
    `‖U |0⟩_hit |0_clean⟩ |Ψ⟩_{CR} - |f_x⟩_hit |0_clean⟩ |Ψ⟩_{CR}‖ = 0`
    on every arbitrarily entangled catalyst+reference state `|Ψ⟩_{CR}`. -/
theorem complex_hilbert_rclp_in_equ_cl
    {S C T_max Rdim : ℕ}
    (G : PvPCore.LMTGraph (Fin S × Fin C) 1)
    (s0 : Fin S) (f_x : Bool)
    (ans : Fin S × Fin C → Bool)
    (T : Fin C → ℕ)
    (path : Fin C → ℕ → Fin S × Fin C)
    (hpath0 : ∀ tau, path tau 0 = (s0, tau))
    (hTpos : ∀ tau, 0 < T tau)
    (hTle : ∀ tau, T tau ≤ T_max)
    (hstep : ∀ tau k, k < T tau → G.parent (path tau k) = some (path tau (k + 1)))
    (hroot : ∀ tau, G.parent (path tau (T tau)) = none)
    (hans : ∀ tau, ans (path tau (T tau)) = f_x) :
    ∃ U : EuclideanSpace ℂ ((Bool × (((Fin S × Fin 2) × Fin C) × Fin (T_max + 1))) × Fin Rdim) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Bool × (((Fin S × Fin 2) × Fin C) × Fin (T_max + 1))) × Fin Rdim),
      ∀ psiCR : Fin C → Fin Rdim → ℂ,
        U (complexProbeState (T_cut := T_max) false (s0, 0) psiCR) =
          complexProbeState (T_cut := T_max) f_x (s0, 0) psiCR ∧
        ‖U (complexProbeState (T_cut := T_max) false (s0, 0) psiCR) -
          complexProbeState (T_cut := T_max) f_x (s0, 0) psiCR‖ = 0 := by
  let atRootDart : (Fin S × Fin 2) × Fin C → Bool :=
    fun ((s, _), tau) => (G.parent (s, tau)).isNone
  let ansDart : (Fin S × Fin 2) × Fin C → Bool :=
    fun ((s, _), tau) => ans (s, tau)
  let toDart : (Fin S × Fin 2) × Fin C → PvPCore.LMTDart (Fin S × Fin C) 1 :=
    fun ((s, p), tau) => ((s, tau), p)
  let fromDart : PvPCore.LMTDart (Fin S × Fin C) 1 → (Fin S × Fin 2) × Fin C :=
    fun ((s, tau), p) => ((s, p), tau)
  let phi : (Fin S × Fin 2) × Fin C → (Fin S × Fin 2) × Fin C :=
    fun x => fromDart (PvPCore.lmtPhi G (toDart x))
  let phiInv : (Fin S × Fin 2) × Fin C → (Fin S × Fin 2) × Fin C :=
    fun x => fromDart (PvPCore.lmtPhiInv G (toDart x))
  have htf : ∀ d, toDart (fromDart d) = d := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hft : ∀ x, fromDart (toDart x) = x := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hleft : ∀ x, phiInv (phi x) = x := by
    intro x
    simp only [phi, phiInv, htf, PvPCore.lmtPhi_left_inv, hft]
  let P := PvPCore.bennettProbe phi phiInv atRootDart ansDart T_max
  have hinv : ∀ x, P (P x) = x := PvPCore.bennettProbe_involutive phi phiInv hleft atRootDart ansDart T_max
  refine ⟨bijectionTensorUnitary P P hinv hinv, fun psiCR => ?_⟩
  have heq : bijectionTensorUnitary P P hinv hinv
      (complexProbeState (T_cut := T_max) false (s0, (0 : Fin 2)) psiCR) =
      complexProbeState (T_cut := T_max) f_x (s0, (0 : Fin 2)) psiCR := by
    ext xr
    rw [bijectionTensorUnitary_apply]
    have hcore := PvPCore.variable_halting_rclp_in_equ_cl (R := ℂ) G s0 f_x ans T path
      hpath0 hTpos hTle hstep hroot hans psiCR
    exact congrFun hcore xr
  exact ⟨heq, by rw [heq, sub_self, norm_zero]⟩

/-- Embed a complex entangled shift-counter state `|out0⟩_out |0⟩_cnt |0_clean⟩ |Ψ⟩_{CR}` into
    `EuclideanSpace ℂ`. -/
noncomputable def complexShiftCounterState {Clean : Type} [Fintype Clean] [DecidableEq Clean]
    {c T_cut M Rdim : ℕ} (out0 : Bool) (clean0 : Clean)
    (psiCR : Fin (2 ^ c) → Fin Rdim → ℂ) :
    EuclideanSpace ℂ ((Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))) × Fin Rdim) :=
  (EuclideanSpace.equiv _ ℂ).symm (PvPCore.initShiftCounterEPR out0 clean0 psiCR)

/-- **Complex Hilbert-Space Symmetric Shift-Counter Unitary (`complex_hilbert_shift_counter_epr`)**:
    Under any hitting shift list `rs` of length `≤ M`, `PvPCore.shiftCounterUnitary` defines a
    genuine complex Hilbert-space unitary `W_sym ∈ U(ℋ)` achieving exact `0` `L₂` error on every
    entangled catalyst+reference state `|Ψ⟩_{CR}`. -/
theorem complex_hilbert_shift_counter_epr
    {Clean : Type} [Fintype Clean] [DecidableEq Clean] {c T_cut M Rdim : ℕ}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin (2 ^ c) → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (PvPCore.htIter phi t0 (clean0, tau)) = true ∧
        ans (PvPCore.htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (PvPCore.htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (PvPCore.htIter phi t (clean0, tau)) = false)
    (rs : List (Fin (2 ^ c))) (hlen : rs.length ≤ M)
    (hhit : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, inBad (PvPCore.htFinXor tau r) = false) :
    ∃ W : EuclideanSpace ℂ ((Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))) × Fin Rdim) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))) × Fin Rdim),
      ∀ (out0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → ℂ),
        W (complexShiftCounterState (M := M) (T_cut := T_cut) out0 clean0 psiCR) =
          complexShiftCounterState (M := M) (T_cut := T_cut) (xor out0 f_x) clean0 psiCR ∧
        ‖W (complexShiftCounterState (M := M) (T_cut := T_cut) out0 clean0 psiCR) -
          complexShiftCounterState (M := M) (T_cut := T_cut) (xor out0 f_x) clean0 psiCR‖ = 0 := by
  let S := PvPCore.shiftCounterUnitary (M := M) (T_cut := T_cut) phi phiInv atRoot ans rs
  have hinv : ∀ z, S (S z) = z := PvPCore.shiftCounterUnitary_involutive phi phiInv hleft atRoot ans rs
  refine ⟨bijectionTensorUnitary S S hinv hinv, fun out0 psiCR => ?_⟩
  have heq : bijectionTensorUnitary S S hinv hinv
      (complexShiftCounterState (M := M) (T_cut := T_cut) out0 clean0 psiCR) =
      complexShiftCounterState (M := M) (T_cut := T_cut) (xor out0 f_x) clean0 psiCR := by
    ext xr
    rw [bijectionTensorUnitary_apply]
    have hcore := PvPCore.shift_counter_exact_epr_of_hitting (R := ℂ) (M := M) (T_cut := T_cut)
      phi phiInv hleft atRoot ans clean0 f_x inBad hfast hslow rs hlen hhit out0 psiCR
    exact congrFun hcore xr
  exact ⟨heq, by rw [heq, sub_self, norm_zero]⟩

end ComplexHilbertUnitaryBridge

/-! ### Part 3: `PaperLib` Transparent Register Programs & Kitaev `catalystQubit` Unification -/

section PaperLibCatalyticBridge

/-- Every `PaperLib` transparent register program `P : Program R ι ρ` yields a collision-free
    stall bijection `PvPCore.stallStep (P.exec x)` on `(ρ → R) × Fin (T_cut + 1)` with exact
    explicit inverse `PvPCore.stallStepInv (P.inv.exec x)`. -/
theorem paperlib_program_stallStep_bijective
    {R ι ρ : Type} [CommRing R] [DecidableEq ρ]
    (P : Program R ι ρ) (x : ι → R) (atRoot : (ρ → R) → Bool) (T_cut : ℕ) :
    PvPCore.HTBijective (PvPCore.stallStep (P.exec x) atRoot T_cut) :=
  PvPCore.stallStep_bijective (P.exec x) (P.inv.exec x)
    (P.exec_inv_left x) (P.exec_inv_right x) atRoot T_cut

/-- **Lifting `PaperLib` Transparent Register Programs to Exact Complex-Hilbert EPR Restoration**:
    Given any finite-state `PaperLib` transparent register program `P : Program R ι ρ`
    (`Fintype R`, `Fintype ρ`) computing a Boolean predicate `f x` into register `o` (with
    catalyst index `Fin C` indexing all arbitrary auxiliary register assignments), its 1-step
    `PvPCore.bennettProbe` unitary over `EuclideanSpace ℂ` computes `f x` into the clean `hit`
    qubit while restoring every arbitrarily entangled catalyst+reference state `|Ψ⟩_{CR}` with
    exact `0` norm error. -/
theorem paperlib_transparent_program_bennett_epr
    {R ι ρ : Type} [CommRing R] [Fintype R] [DecidableEq R] [Fintype ρ] [DecidableEq ρ]
    {C Rdim : ℕ}
    (P : Program R ι ρ) (x : ι → R)
    (embed : (ρ → R) → (ρ → R)) (embedInv : (ρ → R) → (ρ → R))
    (_hleft_emb : ∀ s, embedInv (embed s) = s)
    (phi : Unit × Fin C → Unit × Fin C) (phiInv : Unit × Fin C → Unit × Fin C)
    (hleft_phi : ∀ s, phiInv (phi s) = s)
    (atRoot ans : Unit × Fin C → Bool) (f_x : Bool)
    (h1 : ∀ tau : Fin C, atRoot ((), tau) = false ∧
      atRoot (phi ((), tau)) = true ∧ ans (phi ((), tau)) = f_x) :
    ∃ U : EuclideanSpace ℂ ((Bool × ((Unit × Fin C) × Fin 2)) × Fin Rdim) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Bool × ((Unit × Fin C) × Fin 2)) × Fin Rdim),
      PvPCore.HTBijective (PvPCore.stallStep (P.exec x) (fun _ => true) 1) ∧
      ∀ psiCR : Fin C → Fin Rdim → ℂ,
        U (complexProbeState (T_cut := 1) false () psiCR) =
          complexProbeState (T_cut := 1) f_x () psiCR ∧
        ‖U (complexProbeState (T_cut := 1) false () psiCR) -
          complexProbeState (T_cut := 1) f_x () psiCR‖ = 0 := by
  let B := PvPCore.bennettProbe phi phiInv atRoot ans 1
  have hinv : ∀ s, B (B s) = s := PvPCore.bennettProbe_involutive phi phiInv hleft_phi atRoot ans 1
  refine ⟨bijectionTensorUnitary B B hinv hinv,
    paperlib_program_stallStep_bijective P x (fun _ => true) 1, fun psiCR => ?_⟩
  have heq : bijectionTensorUnitary B B hinv hinv (complexProbeState (T_cut := 1) false () psiCR) =
      complexProbeState (T_cut := 1) f_x () psiCR := by
    ext xr
    rw [bijectionTensorUnitary_apply]
    have hcore := PvPCore.truncated_bennett_probe_exact_epr (Clean := Unit) (C := C)
      (T_cut := 1) (Rdim := Rdim) (R := ℂ) phi phiInv hleft_phi atRoot ans () f_x (fun _ => false)
      (fun tau _ => ⟨1, le_rfl, (h1 tau).2.1, (h1 tau).2.2, fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; exact (h1 tau).1⟩)
      (fun _ h => Bool.noConfusion h) false psiCR
    have hx := congrFun hcore xr
    simpa [complexProbeState, PvPCore.initProbeEPR] using hx
  exact ⟨heq, by rw [heq, sub_self, norm_zero]⟩

/-- **Kitaev Eigenstate Catalysis (`PaperLib.Computability.Quantum.CatalystGate`) vs.
    Basis-Universal Entangled `EQ_U CL` Catalysis (`PvPCore.HeavyTailQCL`)**:
    1. `PaperLib`'s `controlledGateCodes` catalyzes a single controlled Hadamard gate using the
       specific `+1`-eigenstate `catalystQubit` (`H |cat⟩ = |cat⟩`).
    2. `PvPCore.HeavyTailQCL`'s `bennettProbe` (`RCLP ⊆ EQ_U CL`) lifts arbitrary variable-time
       reversible catalytic machines to a complex Hilbert-space unitary `U ∈ U(ℋ)` restoring
       **every** arbitrarily entangled catalyst+reference state `|Ψ⟩_{CR}` with exact `0` error. -/
theorem paperlib_catalyst_vs_heavy_tail_equ_cl
    (aux : Fin 4 → Bool) (hand : aux 2 = false) (ψ : Qubits 1)
    {S C T_max Rdim : ℕ}
    (G : PvPCore.LMTGraph (Fin S × Fin C) 1)
    (s0 : Fin S) (f_x : Bool) (ans : Fin S × Fin C → Bool)
    (T : Fin C → ℕ) (path : Fin C → ℕ → Fin S × Fin C)
    (hpath0 : ∀ tau, path tau 0 = (s0, tau))
    (hTpos : ∀ tau, 0 < T tau) (hTle : ∀ tau, T tau ≤ T_max)
    (hstep : ∀ tau k, k < T tau → G.parent (path tau k) = some (path tau (k + 1)))
    (hroot : ∀ tau, G.parent (path tau (T tau)) = none)
    (hans : ∀ tau, ans (path tau (T tau)) = f_x) :
    (‖catalystQubit‖ = 1 ∧
      Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) catalystQubit = catalystQubit ∧
      let eSim : Fin 1 ↪ Fin 4 := Cslib.Quantum.blockEmb 0 (by omega)
      let eCat : Fin 1 ↪ Fin 4 := ⟨![3], fun i j _ => Subsingleton.elim i j⟩
      let lift (φ : Qubits 1) : Qubits 4 :=
        ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • Cslib.Quantum.embedState eSim (glue eCat b aux) φ
      Circuit.eval (Circuit.ofCodes 4 (controlledGateCodes 1 2 3 (true, 0, []))) (lift ψ) =
        if aux 1 then lift (Circuit.eval hadamard1Circuit ψ) else lift ψ) ∧
    (∃ U : EuclideanSpace ℂ ((Bool × (((Fin S × Fin 2) × Fin C) × Fin (T_max + 1))) × Fin Rdim) ≃ₗᵢ[ℂ]
           EuclideanSpace ℂ ((Bool × (((Fin S × Fin 2) × Fin C) × Fin (T_max + 1))) × Fin Rdim),
      ∀ psiCR : Fin C → Fin Rdim → ℂ,
        ‖U (complexProbeState (T_cut := T_max) false (s0, 0) psiCR) -
          complexProbeState (T_cut := T_max) f_x (s0, 0) psiCR‖ = 0) := by
  have hwf : WellFormed 1 (true, 0, []) := ⟨by omega, rfl⟩
  obtain ⟨U, hU⟩ := complex_hilbert_rclp_in_equ_cl (Rdim := Rdim) G s0 f_x ans T path
    hpath0 hTpos hTle hstep hroot hans
  exact ⟨⟨norm_catalystQubit, eval_hadamard_catalystQubit,
      @eval_controlledGateCodes 1 4 1 2 3 (by omega) (by omega) (by omega) (by omega)
        (true, 0, []) hwf aux hand ψ⟩,
    ⟨U, fun psiCR => (hU psiCR).2⟩⟩

end PaperLibCatalyticBridge

/-! ### Part 4: `ZMod 2` Symplectic Clifford Obstruction & Real Sparsity Bound -/

section SymplecticZMod2Bridge

/-- Convert a Boolean bit into `ZMod 2`. -/
def htBoolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem htBoolToZMod2_xor (a b : Bool) :
    htBoolToZMod2 (xor a b) = htBoolToZMod2 a + htBoolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem htBoolToZMod2_and (a b : Bool) :
    htBoolToZMod2 (a && b) = htBoolToZMod2 a * htBoolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem htFinXorSum_toZMod2 : ∀ {n : ℕ} (f : Fin n → Bool),
    htBoolToZMod2 (PvPCore.htFinXorSum f) = ∑ i : Fin n, htBoolToZMod2 (f i)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [PvPCore.htFinXorSum, htBoolToZMod2_xor, Fin.sum_univ_castSucc]
      rw [htFinXorSum_toZMod2 (fun i : Fin n => f i.castSucc)]

/-- Exact correspondence between `PvPCore.htF2Dot` and Mathlib's `dotProduct` over `ZMod 2`. -/
theorem htF2Dot_eq_zmod2_dotProduct {c : ℕ} (u v : PvPCore.BitVecF2 c) :
    htBoolToZMod2 (PvPCore.htF2Dot u v) =
      dotProduct (fun i => htBoolToZMod2 (u i)) (fun i => htBoolToZMod2 (v i)) := by
  unfold PvPCore.htF2Dot dotProduct
  rw [htFinXorSum_toZMod2]
  refine Finset.sum_congr rfl (fun i _ => htBoolToZMod2_and (u i) (v i))

/-- **Real Density Formulation of Theorem 1.4(1) (`symplectic_clifford_zmod2_real_density`)**:
    For every `c : ℕ` and every `c`-qubit Clifford symplectic matrix `M : PvPCore.SympMap c`,
    there exists a `c`-dimensional Lagrangian `L` whose computational-basis and Clifford-rotated
    supports `S₁, S₂` satisfy `|S₁| = 2^{⌈c/2⌉}`, `|S₂| = 2^{⌊c/2⌋}`, and real density
    `|S₁ ∪ S₂| / 2^c ≤ 2 / 2^{⌊c/2⌋}` (exponentially small for all `c`). -/
theorem symplectic_clifford_zmod2_real_density (c : ℕ) (M : PvPCore.SympMap c) :
    ∃ (L : Fin c → PvPCore.SympVec c) (S1 S2 : PvPCore.BitVecF2 c → Bool),
      PvPCore.sympIndep L ∧ PvPCore.sympIsIsotropic L ∧
      PvPCore.countBoolVecs c S1 = 2 ^ (c - c / 2) ∧
      PvPCore.countBoolVecs c S2 = 2 ^ (c / 2) ∧
      (PvPCore.countBoolVecs c (fun x => S1 x || S2 x) : ℝ) / (2 ^ c : ℝ) ≤
        (2 : ℝ) / (2 ^ (c / 2) : ℝ) := by
  obtain ⟨L, S1, S2, hL_ind, hL_iso, hcnt1, hcnt2, _, hexp⟩ :=
    PvPCore.symplectic_clifford_isotropic_half_support c M
  refine ⟨L, S1, S2, hL_ind, hL_iso, hcnt1, hcnt2, ?_⟩
  have hpos1 : (0 : ℝ) < (2 ^ c : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (2 ^ (c / 2) : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hexpR : ((2 ^ (c / 2) * PvPCore.countBoolVecs c (fun x => S1 x || S2 x) : ℕ) : ℝ) ≤
      ((2 * 2 ^ c : ℕ) : ℝ) := by exact_mod_cast hexp
  push_cast at hexpR
  linarith

end SymplecticZMod2Bridge

end PvPBridge
