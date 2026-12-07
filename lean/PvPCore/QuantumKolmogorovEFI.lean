/-
  PvPCore/QuantumKolmogorovEFI.lean
  Quantum state description complexity (`StateKt`), smoothed `GapH` promise structure
  (`arXiv:2510.07859`, `2610.18799`), `EFI` purification pairs & single-copy `1-PRS`
  equivalence core, Kretschmer's Schism (`arXiv:2103.09320`: `CAPP` / `PP` counting breaks
  every bounded-key `PRS` while `PromiseGap` stays trapped inside `OffPromiseZone`), and
  Aaronson–Kuperberg Boolean-oracle synthesis (`openai/math` Family 283) absorbing state
  description complexity into classical truth-table Kolmogorov complexity.

  100% Classical.choice-free constructive algebra and combinatorics over any
  `CommRingOps R`, `LinearOrderedCommRing R`, and `DyadicQ = Z[1/sqrt(2)]`.
-/

import PvPCore.MetaCAPP
import PvPCore.Syntax
import PvPCore.WAYCatalytic

namespace PvPCore

/-! ### Part 1: Quantum State Description Complexity (`StateKt`) & Smoothed `GapH` -/

/-- `D`-dimensional complex amplitude vector over `ComplexPair R`. -/
abbrev CState (D : Nat) (R : Type) : Type := Fin D → ComplexPair R

/-- Abstract state synthesizer mapping classical descriptions `p : P` to `D`-dimensional states. -/
abbrev StateSynthesizer (P : Type) (D : Nat) (R : Type) : Type := P → CState D R

/-- Rank-1 complex projector `|ψ⟩⟨ψ|` with `(i, j)`-entry `ψ_i · conj(ψ_j)`. -/
def cProjKet {D : Nat} {R : Type} [CommRingOps R] (ψ : CState D R) : Mat D D (ComplexPair R) :=
  fun i j => ψ i * ComplexPair.conj (ψ j)

/-- Complex Frobenius norm squared `‖A‖_F² = ∑_{i, j} |A_{i,j}|²`. -/
def cFrobNormSq {m n : Nat} {R : Type} [CommRingOps R] (A : Mat m n (ComplexPair R)) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin n => ComplexPair.normSq (A i j)))

section ComplexHilbertGeometry

open CommRingOps ComplexPair LinearOrderedCommRing

section RingIdentities
variable {R : Type} [CommRingOps R]

theorem normSq_conj (z : ComplexPair R) : normSq (conj z) = normSq z := by
  simp only [normSq, conj_re, conj_im]; poly_ring_r

theorem normSq_neg (z : ComplexPair R) : normSq (-z) = normSq z := by
  simp only [normSq, neg_re, neg_im]; poly_ring_r

theorem normSq_one_c : normSq (1 : ComplexPair R) = (1 : R) := by
  simp only [normSq, one_re, one_im]; poly_ring_r

theorem normSq_zero_c : normSq (0 : ComplexPair R) = (0 : R) := by
  simp only [normSq, zero_re, zero_im]; poly_ring_r

/-- Exact complex Apollonius / parallelogram identity: `|z + w|² + |z - w|² = 2 (|z|² + |w|²)`. -/
theorem normSq_parallelogram (z w : ComplexPair R) :
    normSq (z + w) + normSq (z - w) = natCast 2 * (normSq z + normSq w) := by
  simp only [normSq, add_re, add_im, sub_re, sub_im]; poly_ring_r

theorem normSq_cInner_comm {D : Nat} (u v : CState D R) :
    normSq (cInner u v) = normSq (cInner v u) := by
  rw [← conj_cInner u v, normSq_conj]

theorem normSq_cInner_self_unit {D : Nat} {ψ : CState D R} (hψ : cNormSq ψ = 1) :
    normSq (cInner ψ ψ) = 1 := by
  rw [cInner_self_eq_ofReal_cNormSq, hψ, normSq_ofReal, one_mul]

theorem cInner_cMatVec_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (u v : CState D R) :
    cInner (cMatVec U u) (cMatVec U v) = cInner u v := by
  have hid : cMatVec (matId D) u = u := by
    funext i; unfold cMatVec matId
    rw [finSum_congr (g := fun j => if i = j then u i else 0)
      (fun j => by by_cases h : i = j <;> simp [h, one_mul, zero_mul])]
    exact finSum_single_right i (u i)
  calc cInner (cMatVec U u) (cMatVec U v)
      = cQuadForm (cMatVec U u) U v := rfl
    _ = cInner (cMatVec (cAdjoint U) (cMatVec U u)) v := cQuadForm_eq_adjoint_left _ U v
    _ = cInner u v := by
        congr 1; funext k; unfold cMatVec
        calc finSum (fun i => cAdjoint U k i * finSum (fun j => U i j * u j))
            = finSum (fun i => finSum (fun j => cAdjoint U k i * (U i j * u j))) :=
                finSum_congr (fun _ => (finSum_mul_left _ _).symm)
          _ = finSum (fun j => finSum (fun i => (cAdjoint U k i * U i j) * u j)) := by
                rw [finSum_comm]
                exact finSum_congr (fun _ => finSum_congr (fun _ => (mul_assoc _ _ _).symm))
          _ = finSum (fun j => matMul (cAdjoint U) U k j * u j) :=
                finSum_congr (fun _ => finSum_mul_right _ _)
          _ = u k := by rw [hU.1]; exact congrFun hid k

theorem cFrobNormSq_sub_comm {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cFrobNormSq (matSub A B) = cFrobNormSq (matSub B A) := by
  unfold cFrobNormSq matSub
  refine finSum_congr (fun i => finSum_congr (fun j => ?_))
  rw [← normSq_neg (A i j - B i j), show -(A i j - B i j) = B i j - A i j by
    ext <;> simp <;> poly_ring_r]

theorem cFrobNormSq_zero {m n : Nat} : cFrobNormSq (matZero m n : Mat m n (ComplexPair R)) = 0 := by
  unfold cFrobNormSq matZero
  exact finSum_eq_zero (fun _ => finSum_eq_zero (fun _ => normSq_zero_c))

theorem cFrobNormSq_sub_self {m n : Nat} (A : Mat m n (ComplexPair R)) :
    cFrobNormSq (matSub A A) = 0 := by
  have hz : matSub A A = matZero m n := by
    funext i j; unfold matSub matZero; ext <;> simp <;> poly_ring_r
  rw [hz]; exact cFrobNormSq_zero

/-- **Exact Rank-1 Projector Frobenius Identity (`cFrobNormSq_projKet_sub`)**:
    `‖ |ψ⟩⟨ψ| - |φ⟩⟨φ| ‖_F² = (‖ψ‖²)² + (‖φ‖²)² - 2 |⟨ψ | φ⟩|²`. -/
theorem cFrobNormSq_projKet_sub {D : Nat} (ψ φ : CState D R) :
    cFrobNormSq (matSub (cProjKet ψ) (cProjKet φ)) =
      cNormSq ψ * cNormSq ψ + cNormSq φ * cNormSq φ -
        natCast 2 * normSq (cInner ψ φ) := by
  apply ofReal_injective
  unfold cFrobNormSq matSub cProjKet
  rw [ofReal_sub, ofReal_add, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_finSum]
  have hpt : ∀ i j : Fin D,
      ofReal (normSq (ψ i * conj (ψ j) - φ i * conj (φ j))) =
        ((ψ i * conj (ψ i)) * (ψ j * conj (ψ j)) +
         (φ i * conj (φ i)) * (φ j * conj (φ j))) -
        ((conj (ψ i) * φ i) * (conj (φ j) * ψ j) +
         (ψ i * conj (φ i)) * (conj (ψ j) * φ j)) := fun i j => by
    rw [← mul_conj, conj_sub, conj_mul, conj_mul, conj_conj, conj_conj]; poly_ring_r
  have hrow : ∀ i : Fin D,
      ofReal (finSum (fun j : Fin D => normSq (ψ i * conj (ψ j) - φ i * conj (φ j)))) =
        finSum (fun j : Fin D =>
          ((ψ i * conj (ψ i)) * (ψ j * conj (ψ j)) +
           (φ i * conj (φ i)) * (φ j * conj (φ j))) -
          ((conj (ψ i) * φ i) * (conj (φ j) * ψ j) +
           (ψ i * conj (φ i)) * (conj (ψ j) * φ j))) := fun i => by
    rw [ofReal_finSum]; exact finSum_congr (hpt i)
  rw [finSum_congr hrow]
  simp only [finSum_sub, finSum_add]
  rw [finSum_outer_prod (fun i => ψ i * conj (ψ i)) (fun j => ψ j * conj (ψ j)),
      finSum_outer_prod (fun i => φ i * conj (φ i)) (fun j => φ j * conj (φ j)),
      finSum_outer_prod (fun i => conj (ψ i) * φ i) (fun j => conj (φ j) * ψ j),
      finSum_outer_prod (fun i => ψ i * conj (φ i)) (fun j => conj (ψ j) * φ j)]
  have hself : ∀ u : CState D R, finSum (fun i => u i * conj (u i)) = ofReal (cNormSq u) := by
    intro u; rw [← cInner_self_eq_ofReal_cNormSq]; unfold cInner
    exact finSum_congr (fun i => mul_comm (u i) (conj (u i)))
  have hcross2 : finSum (fun i => ψ i * conj (φ i)) = cInner φ ψ := by
    unfold cInner
    exact finSum_congr (fun i => mul_comm (ψ i) (conj (φ i)))
  change (finSum (fun i => ψ i * conj (ψ i)) * finSum (fun j => ψ j * conj (ψ j)) +
          finSum (fun i => φ i * conj (φ i)) * finSum (fun j => φ j * conj (φ j))) -
         (cInner ψ φ * cInner φ ψ +
          finSum (fun i => ψ i * conj (φ i)) * cInner ψ φ) = _
  rw [hself ψ, hself φ, hcross2, ← conj_cInner ψ φ, mul_conj, conj_mul_self]
  have h2 : (ofReal (natCast 2) : ComplexPair R) = 1 + 1 := by
    ext <;> simp [natCast_succ, natCast_zero] <;> poly_ring_r
  rw [h2]; poly_ring_r

/-- Unit-state specialization: `‖ |ψ⟩⟨ψ| - |φ⟩⟨φ| ‖_F² = 2 (1 - |⟨ψ | φ⟩|²)` (= `2 d_tr(|ψ⟩, |φ|)²`). -/
theorem cFrobNormSq_projKet_sub_unit {D : Nat} {ψ φ : CState D R}
    (hψ : cNormSq ψ = 1) (hφ : cNormSq φ = 1) :
    cFrobNormSq (matSub (cProjKet ψ) (cProjKet φ)) =
      natCast 2 * (1 - normSq (cInner ψ φ)) := by
  rw [cFrobNormSq_projKet_sub, hψ, hφ]; poly_ring_r

end RingIdentities

section OrderedIdentities
variable {R : Type} [LinearOrderedCommRing R]

theorem normSq_eq_zero_iff (z : ComplexPair R) : normSq z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun h => by rw [h]; exact normSq_zero_c⟩
  rcases lt_trichotomy z.re 0 with hre | hre | hre
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im) (mul_self_pos (ne_of_lt hre))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)
  · rcases lt_trichotomy z.im 0 with him | him | him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re) (mul_self_pos (ne_of_lt him))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
    · exact ComplexPair.ext hre him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re)
        (mul_self_pos (fun e => ne_of_lt him e.symm))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im)
      (mul_self_pos (fun e => ne_of_lt hre e.symm))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)

theorem cNormSq_eq_zero_iff {D : Nat} (u : CState D R) :
    cNormSq u = 0 ↔ ∀ i : Fin D, u i = 0 := by
  unfold cNormSq
  induction D with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | succ D ih =>
      simp only [finSum]
      have h1 : le 0 (finSum (fun i : Fin D => normSq (u i.castSucc))) :=
        finSum_nonneg (fun i => normSq_nonneg _)
      have h2 : le 0 (normSq (u (Fin.last D))) := normSq_nonneg _
      refine ⟨fun hz i => ?_, fun hall => ?_⟩
      · have hlast0 : normSq (u (Fin.last D)) = 0 := by
          rcases h2 with hpos | heq
          · exact absurd (hz ▸ add_pos_of_nonneg_of_pos h1 hpos) (lt_irrefl 0)
          · exact heq.symm
        have hinit0 : finSum (fun j : Fin D => normSq (u j.castSucc)) = 0 := by
          rw [hlast0, add_zero] at hz; exact hz
        refine Fin.lastCases ((normSq_eq_zero_iff _).mp hlast0) ?_ i
        intro j; exact (ih (fun k => u k.castSucc)).mp hinit0 j
      · rw [(ih (fun k => u k.castSucc)).mpr (fun k => hall k.castSucc),
            (normSq_eq_zero_iff _).mpr (hall (Fin.last D)), add_zero]

/-- **General Division-Free Cauchy-Schwarz Inequality (`cInner_normSq_le_mul_cNormSq`)**:
    `|⟨u | v⟩|² ≤ ‖u‖² · ‖v‖²` over any `LinearOrderedCommRing R` (`100%` Choice-free). -/
theorem cInner_normSq_le_mul_cNormSq {D : Nat} (u v : CState D R) :
    le (normSq (cInner u v)) (cNormSq u * cNormSq v) := by
  rcases cNormSq_nonneg u with hu_pos | hu_zero
  · let α := cNormSq u
    let μ := cInner u v
    let w : CState D R := fun i => ofReal α * v i - μ * u i
    have hw_nn : le 0 (cNormSq w) := cNormSq_nonneg w
    have hw_eq : cNormSq w = α * (α * cNormSq v - normSq μ) := by
      apply ofReal_injective; rw [← cInner_self_eq_ofReal_cNormSq]
      have hpt : ∀ i : Fin D, conj (w i) * w i =
          ((ofReal α * ofReal α) * (conj (v i) * v i) -
            (ofReal α * μ) * (conj (v i) * u i) -
            (ofReal α * conj μ) * (conj (u i) * v i)) +
            (conj μ * μ) * (conj (u i) * u i) := fun i => by
        dsimp [w]; rw [conj_sub, conj_mul, conj_mul, conj_ofReal]; poly_ring_r
      unfold cInner
      rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_sub,
          finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_mul_left]
      change ((ofReal α * ofReal α) * cInner v v -
              (ofReal α * μ) * cInner v u -
              (ofReal α * conj μ) * cInner u v) +
             (conj μ * μ) * cInner u u = ofReal (α * (α * cNormSq v - normSq μ))
      rw [← conj_cInner u v, cInner_self_eq_ofReal_cNormSq v, cInner_self_eq_ofReal_cNormSq u,
          mul_assoc (ofReal α) μ (conj (cInner u v)),
          mul_assoc (ofReal α) (conj μ) (cInner u v)]
      dsimp [μ]
      rw [mul_conj, conj_mul_self, ofReal_mul, ofReal_sub, ofReal_mul]
      dsimp [α]; poly_ring_r
    rw [hw_eq] at hw_nn
    have h0 : le (α * 0) (α * (α * cNormSq v - normSq μ)) := by rwa [mul_zero]
    exact (le_iff_sub_nonneg _ _).mpr (le_of_mul_le_mul_left_pos hu_pos h0)
  · have hu0 : ∀ i : Fin D, u i = 0 := (cNormSq_eq_zero_iff u).mp hu_zero.symm
    have hinner0 : cInner u v = 0 := by
      unfold cInner
      exact finSum_eq_zero (fun i => by rw [hu0 i]; ext <;> simp <;> poly_ring_r)
    rw [hinner0, normSq_zero_c, ← hu_zero, zero_mul]
    exact le_refl 0

theorem normSq_add_le_two_mul (z w : ComplexPair R) :
    le (normSq (z + w)) (natCast 2 * (normSq z + normSq w)) := by
  rw [le_iff_sub_nonneg, ← normSq_parallelogram z w,
      show (normSq (z + w) + normSq (z - w)) - normSq (z + w) = normSq (z - w) by poly_ring_r]
  exact normSq_nonneg (z - w)

theorem cFrobNormSq_nonneg {m n : Nat} (A : Mat m n (ComplexPair R)) :
    le 0 (cFrobNormSq A) :=
  finSum_nonneg (fun _ => finSum_nonneg (fun _ => normSq_nonneg _))

/-- Quadratic Frobenius triangle bound: `‖A - C‖_F² ≤ 2 (‖A - B‖_F² + ‖B - C‖_F²)`. -/
theorem cFrobNormSq_sub_triangle_sq {m n : Nat} (A B C : Mat m n (ComplexPair R)) :
    le (cFrobNormSq (matSub A C))
       (natCast 2 * (cFrobNormSq (matSub A B) + cFrobNormSq (matSub B C))) := by
  unfold cFrobNormSq matSub
  have hpt : ∀ i j, le (normSq (A i j - C i j))
      (natCast 2 * (normSq (A i j - B i j) + normSq (B i j - C i j))) := fun i j => by
    rw [show A i j - C i j = (A i j - B i j) + (B i j - C i j) by ext <;> simp <;> poly_ring_r]
    exact normSq_add_le_two_mul _ _
  have hsum : le (finSum (fun i => finSum (fun j => normSq (A i j - C i j))))
      (finSum (fun i => finSum (fun j =>
        natCast 2 * (normSq (A i j - B i j) + normSq (B i j - C i j))))) := by
    rw [le_iff_sub_nonneg, ← finSum_sub]
    refine finSum_nonneg (fun i => ?_)
    rw [← finSum_sub]
    exact finSum_nonneg (fun j => (le_iff_sub_nonneg _ _).mp (hpt i j))
  refine le_trans hsum (Or.inr ?_)
  simp only [finSum_mul_left, finSum_add]

/-- **Projective Infidelity Triangle Stability (`fidelity_loss_triangle_bound`)**:
    For unit vectors `u, v, w`, `1 - |⟨u | w⟩|² ≤ 2 ((1 - |⟨u | v⟩|²) + (1 - |⟨v | w⟩|²))`. -/
theorem fidelity_loss_triangle_bound {D : Nat} {u v w : CState D R}
    (hu : cNormSq u = 1) (hv : cNormSq v = 1) (hw : cNormSq w = 1) :
    le (1 - normSq (cInner u w))
       (natCast 2 * ((1 - normSq (cInner u v)) + (1 - normSq (cInner v w)))) := by
  have htri := cFrobNormSq_sub_triangle_sq (cProjKet u) (cProjKet v) (cProjKet w)
  rw [cFrobNormSq_projKet_sub_unit hu hw, cFrobNormSq_projKet_sub_unit hu hv,
      cFrobNormSq_projKet_sub_unit hv hw,
      show natCast 2 * (natCast 2 * (1 - normSq (cInner u v)) +
            natCast 2 * (1 - normSq (cInner v w))) =
           natCast 2 * (natCast 2 * ((1 - normSq (cInner u v)) +
            (1 - normSq (cInner v w)))) by poly_ring_r] at htri
  exact le_of_mul_le_mul_left_pos (natCast_pos (by decide)) htri

end OrderedIdentities
end ComplexHilbertGeometry

/-! #### Exact & Smoothed State Description Complexity (`StateKt`) and `InStateGapH` -/

section StateKtAndGapH

open CommRingOps ComplexPair LinearOrderedCommRing

/-- Exact `StateKt` synthesis bound: `∃ p : P, descLen p ≤ k ∧ S p = ψ`. -/
def HasStateKtLe {P : Type} {D : Nat} {R : Type}
    (descLen : P → Nat) (S : StateSynthesizer P D R) (k : Nat) (ψ : CState D R) : Prop :=
  ∃ p : P, descLen p ≤ k ∧ S p = ψ

/-- Squared-overlap pure-state fidelity proximity `fidMin ≤ |⟨ψ | φ⟩|²`. -/
def HasFidelityAtLeast {D : Nat} {R : Type} [LinearOrderedCommRing R]
    (fidMin : R) (ψ φ : CState D R) : Prop :=
  le fidMin (normSq (cInner ψ φ))

/-- Smoothed state description complexity (`arXiv:2510.07859`, `2610.18799`):
    some program of length `≤ k` synthesizes a state achieving fidelity `≥ fidMin` with `ψ`. -/
def HasSmoothStateKtLe {P : Type} {D : Nat} {R : Type} [LinearOrderedCommRing R]
    (descLen : P → Nat) (S : StateSynthesizer P D R) (fidMin : R) (k : Nat)
    (ψ : CState D R) : Prop :=
  ∃ p : P, descLen p ≤ k ∧ HasFidelityAtLeast fidMin (S p) ψ

/-- `YES`-promise of `GapH`: unit state `ψ` admitting exact synthesis of description length `≤ k_yes`. -/
def InStateGapHYes {P : Type} {D : Nat} {R : Type} [CommRingOps R]
    (descLen : P → Nat) (S : StateSynthesizer P D R) (k_yes : Nat) (ψ : CState D R) : Prop :=
  cNormSq ψ = 1 ∧ HasStateKtLe descLen S k_yes ψ

/-- `NO`-promise of `GapH`: unit state `ψ` having NO `fidMin`-approximate synthesis of length `≤ k_no`. -/
def InStateGapHNo {P : Type} {D : Nat} {R : Type} [LinearOrderedCommRing R]
    (descLen : P → Nat) (S : StateSynthesizer P D R) (fidMin : R) (k_no : Nat)
    (ψ : CState D R) : Prop :=
  cNormSq ψ = 1 ∧ ¬ HasSmoothStateKtLe descLen S fidMin k_no ψ

/-- Combined `GapH` promise predicate (`YES ∪ NO`). -/
def InStateGapH {P : Type} {D : Nat} {R : Type} [LinearOrderedCommRing R]
    (descLen : P → Nat) (S : StateSynthesizer P D R) (fidMin : R) (k_yes k_no : Nat)
    (ψ : CState D R) : Prop :=
  InStateGapHYes descLen S k_yes ψ ∨ InStateGapHNo descLen S fidMin k_no ψ

theorem HasStateKtLe_mono {P : Type} {D : Nat} {R : Type} {descLen : P → Nat}
    {S : StateSynthesizer P D R} {k1 k2 : Nat} (hk : k1 ≤ k2) {ψ : CState D R}
    (h : HasStateKtLe descLen S k1 ψ) : HasStateKtLe descLen S k2 ψ :=
  let ⟨p, hp, heq⟩ := h; ⟨p, Nat.le_trans hp hk, heq⟩

variable {R : Type} [LinearOrderedCommRing R]

theorem HasFidelityAtLeast_symm {D : Nat} (fidMin : R) (ψ φ : CState D R) :
    HasFidelityAtLeast fidMin ψ φ ↔ HasFidelityAtLeast fidMin φ ψ := by
  unfold HasFidelityAtLeast; rw [normSq_cInner_comm]

theorem HasFidelityAtLeast_refl_unit {D : Nat} {fidMin : R} (hfid : le fidMin 1)
    {ψ : CState D R} (hψ : cNormSq ψ = 1) : HasFidelityAtLeast fidMin ψ ψ := by
  unfold HasFidelityAtLeast; rwa [normSq_cInner_self_unit hψ]

theorem HasFidelityAtLeast_mono {D : Nat} {fid1 fid2 : R} (h : le fid1 fid2)
    {ψ φ : CState D R} (hf : HasFidelityAtLeast fid2 ψ φ) : HasFidelityAtLeast fid1 ψ φ :=
  le_trans h hf

theorem HasFidelityAtLeast_unitary_iff {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (fidMin : R) (ψ φ : CState D R) :
    HasFidelityAtLeast fidMin (cMatVec U ψ) (cMatVec U φ) ↔ HasFidelityAtLeast fidMin ψ φ := by
  unfold HasFidelityAtLeast; rw [cInner_cMatVec_unitary hU]

/-- Physical upper threshold: NO pair of unit states can satisfy `HasFidelityAtLeast fidMin` when `1 < fidMin`. -/
theorem no_fidelity_gt_one_unit {D : Nat} {fidMin : R} (hgt : 1 < fidMin)
    {u v : CState D R} (hu : cNormSq u = 1) (hv : cNormSq v = 1) :
    ¬ HasFidelityAtLeast fidMin u v :=
  fun hf => not_lt_of_le_ord (le_trans hf (cInner_normSq_le_one_of_unit hu hv)) hgt

theorem HasSmoothStateKtLe_mono_k {P : Type} {D : Nat} {descLen : P → Nat}
    {S : StateSynthesizer P D R} {fidMin : R} {k1 k2 : Nat} (hk : k1 ≤ k2) {ψ : CState D R}
    (h : HasSmoothStateKtLe descLen S fidMin k1 ψ) : HasSmoothStateKtLe descLen S fidMin k2 ψ :=
  let ⟨p, hp, hf⟩ := h; ⟨p, Nat.le_trans hp hk, hf⟩

theorem HasSmoothStateKtLe_mono_fid {P : Type} {D : Nat} {descLen : P → Nat}
    {S : StateSynthesizer P D R} {fid1 fid2 : R} (hfid : le fid1 fid2) {k : Nat}
    {ψ : CState D R} (h : HasSmoothStateKtLe descLen S fid2 k ψ) :
    HasSmoothStateKtLe descLen S fid1 k ψ :=
  let ⟨p, hp, hf⟩ := h; ⟨p, hp, HasFidelityAtLeast_mono hfid hf⟩

/-- Exact synthesis of a unit state implies `fidMin`-smoothed synthesis whenever `fidMin ≤ 1`. -/
theorem HasStateKtLe.toSmooth {P : Type} {D : Nat} {descLen : P → Nat}
    {S : StateSynthesizer P D R} {fidMin : R} (hfid : le fidMin 1) {k : Nat}
    {ψ : CState D R} (hψ : cNormSq ψ = 1) (h : HasStateKtLe descLen S k ψ) :
    HasSmoothStateKtLe descLen S fidMin k ψ := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, hp, HasFidelityAtLeast_refl_unit hfid hψ⟩

/-- **Smoothed `StateKt` Triangle Stability (`HasSmoothStateKtLe_stability`)**:
    If `S` outputs unit states, `ψ` has `(1 - ε₁)`-smoothed `StateKt ≤ k`, and `φ` has fidelity
    `≥ 1 - ε₂` with `ψ`, then `φ` has `(1 - 2(ε₁ + ε₂))`-smoothed `StateKt ≤ k`. -/
theorem HasSmoothStateKtLe_stability {P : Type} {D : Nat} {descLen : P → Nat}
    {S : StateSynthesizer P D R} (hS_unit : ∀ p : P, cNormSq (S p) = 1)
    {ε1 ε2 : R} {k : Nat} {ψ φ : CState D R}
    (hψ : cNormSq ψ = 1) (hφ : cNormSq φ = 1)
    (hsmooth : HasSmoothStateKtLe descLen S (1 - ε1) k ψ)
    (hclose : HasFidelityAtLeast (1 - ε2) ψ φ) :
    HasSmoothStateKtLe descLen S (1 - natCast 2 * (ε1 + ε2)) k φ := by
  obtain ⟨p, hp, hfp⟩ := hsmooth
  refine ⟨p, hp, ?_⟩
  unfold HasFidelityAtLeast at hfp hclose ⊢
  have htri := fidelity_loss_triangle_bound (hS_unit p) hψ hφ
  have loss1 : le (1 - normSq (cInner (S p) ψ)) ε1 := by
    rw [le_iff_sub_nonneg, show ε1 - (1 - normSq (cInner (S p) ψ)) =
        normSq (cInner (S p) ψ) - (1 - ε1) by poly_ring_r]
    exact (le_iff_sub_nonneg _ _).mp hfp
  have loss2 : le (1 - normSq (cInner ψ φ)) ε2 := by
    rw [le_iff_sub_nonneg, show ε2 - (1 - normSq (cInner ψ φ)) =
        normSq (cInner ψ φ) - (1 - ε2) by poly_ring_r]
    exact (le_iff_sub_nonneg _ _).mp hclose
  have hsum := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) (add_le_add_ord loss1 loss2)
  have htot := le_trans htri hsum
  rw [le_iff_sub_nonneg] at htot ⊢
  rwa [show normSq (cInner (S p) φ) - (1 - natCast 2 * (ε1 + ε2)) =
       natCast 2 * (ε1 + ε2) - (1 - normSq (cInner (S p) φ)) by poly_ring_r]

/-- **`InStateGapH` Promise Disjointness (`stateGapH_yes_no_disjoint`)**:
    Whenever `k_yes ≤ k_no` (in particular `k_yes < k_no`) and `fidMin ≤ 1`,
    `InStateGapHYes` and `InStateGapHNo` are strictly disjoint (`YES ∩ NO = ∅`). -/
theorem stateGapH_yes_no_disjoint {P : Type} {D : Nat} {descLen : P → Nat}
    {S : StateSynthesizer P D R} {fidMin : R} {k_yes k_no : Nat}
    (hk : k_yes ≤ k_no) (hfid : le fidMin 1) {ψ : CState D R}
    (hyes : InStateGapHYes descLen S k_yes ψ)
    (hno : InStateGapHNo descLen S fidMin k_no ψ) : False :=
  hno.2 ((HasStateKtLe_mono hk hyes.2).toSmooth hfid hyes.1)

end StateKtAndGapH

/-! ### Part 2: `EFI` Pairs, Single-Copy `1-PRS`, & `GapH` Distinguisher Equivalence Core -/

/-- Reduced system density matrix `ρ_S = Tr_E(|ψ⟩⟨ψ|)` of a bipartite pure state `ψ ∈ H_S ⊗ H_E`. -/
def reducedSysState {dS dE : Nat} {R : Type} [CommRingOps R]
    (ψ : Fin (dS * dE) → R) : Mat dS dS R :=
  partialTraceCat (projKet ψ)

/-- Quantum purity `Tr(ρ²)` of a density operator `ρ`. -/
def statePurity {d : Nat} {R : Type} [CommRingOps R] (ρ : Mat d d R) : R :=
  matTrace (matMul ρ ρ)

/-- Lift a real matrix `Mat m n R` into `Mat m n (ComplexPair R)`. -/
def matOfRealC {m n : Nat} {R : Type} [CommRingOps R] (A : Mat m n R) :
    Mat m n (ComplexPair R) :=
  fun i j => ComplexPair.ofReal (A i j)

section EFIPairFoundations

open CommRingOps ComplexPair LinearOrderedCommRing

section EFIRing
variable {R : Type} [CommRingOps R]

theorem matTrace_reducedSysState {dS dE : Nat} (ψ : Fin (dS * dE) → R) :
    matTrace (reducedSysState ψ) = ketDot ψ ψ := by
  unfold reducedSysState; rw [matTrace_partialTraceCat, matTrace_projKet]

theorem reducedSysState_symm {dS dE : Nat} (ψ : Fin (dS * dE) → R) :
    transpose (reducedSysState ψ) = reducedSysState ψ := by
  funext i j; unfold transpose reducedSysState partialTraceCat projKet outerKet
  exact finSum_congr (fun τ => mul_comm _ _)

theorem reducedSysState_vecKron_unit {dS dE : Nat} (u : Fin dS → R) (τ : Fin dE → R)
    (hτ : ketDot τ τ = 1) : reducedSysState (vecKron u τ) = projKet u := by
  unfold reducedSysState
  rw [← matKron_projKet, partialTraceCat_matKron, matTrace_projKet, hτ]
  funext i j; exact one_mul _

/-- Local Born-rule expectation on a purification equals expectation on its `reducedSysState`. -/
theorem purification_local_measurement_eq_marginal {dS dE : Nat}
    (M : Mat dS dS R) (ψ : Fin (dS * dE) → R) :
    ketDot ψ (matVec (matKron M (matId dE)) ψ) = matTrace (matMul M (reducedSysState ψ)) := by
  rw [← matTrace_mul_projKet, trace_matKron_id_right]; rfl

theorem statePurity_eq_frobNormSq_of_symm {d : Nat} {ρ : Mat d d R} (hSymm : transpose ρ = ρ) :
    statePurity ρ = frobNormSq ρ := by
  unfold statePurity matTrace matMul frobNormSq
  refine finSum_congr (fun i => finSum_congr (fun j => ?_))
  rw [show ρ j i = (transpose ρ) i j from rfl, hSymm]

theorem statePurity_projKet_unit {d : Nat} {u : Fin d → R} (hu : ketDot u u = 1) :
    statePurity (projKet u) = 1 := by
  unfold statePurity matTrace matMul projKet outerKet
  have hrow : ∀ i : Fin d, finSum (fun j : Fin d => (u i * u j) * (u j * u i)) =
      (u i * u i) * ketDot u u := fun i => by
    unfold ketDot ringVecDot; rw [← finSum_mul_left]
    exact finSum_congr (fun j => by poly_ring_r)
  rw [finSum_congr hrow, hu]
  rw [finSum_congr (fun i => mul_one (u i * u i))]; exact hu

end EFIRing

/-- **`EFIPair` (Efficiently Samplable, Statistically Far, Computationally Indistinguishable)**:
    Bipartite purifications `ψ₀, ψ₁ ∈ H_S ⊗ H_E` whose system marginals `ρ₀, ρ₁` satisfy
    Frobenius separation `Δ_stat ≤ ‖ρ₀ - ρ₁‖_F²` (`0 < Δ_stat`) while every observable `O : Obs`
    in the bounded distinguisher family has Born bias `|Tr(O ρ₀) - Tr(O ρ₁)| ≤ ε_comp`. -/
structure EFIPair (Obs : Type) (dS dE : Nat) (R : Type) [LinearOrderedCommRing R] where
  ψ₀ : Fin (dS * dE) → R
  ψ₁ : Fin (dS * dE) → R
  unit₀ : ketDot ψ₀ ψ₀ = 1
  unit₁ : ketDot ψ₁ ψ₁ = 1
  Δ_stat : R
  ε_comp : R
  evalObs : Obs → Mat dS dS R
  stat_separated :
    0 < Δ_stat ∧ le Δ_stat (frobNormSq (matSub (reducedSysState ψ₀) (reducedSysState ψ₁)))
  comp_indist : ∀ O : Obs,
    absLe (matTrace (matMul (evalObs O) (reducedSysState ψ₀)) -
           matTrace (matMul (evalObs O) (reducedSysState ψ₁))) ε_comp

section EFIOrdered
variable {R : Type} [LinearOrderedCommRing R]

/-- **Information-Theoretic Distinguisher Obstruction (`efi_requires_restricted_observables`)**:
    If the observable family `Obs` contains the optimal Helstrom/Frobenius difference operator
    `ρ₀ - ρ₁` itself and `ε_comp < Δ_stat`, no `EFIPair` can exist. Thus `EFIPair` is strictly
    computational (requiring bounded measurement complexity). -/
theorem efi_requires_restricted_observables {Obs : Type} {dS dE : Nat}
    (P : EFIPair Obs dS dE R) (O_opt : Obs)
    (hopt : P.evalObs O_opt = matSub (reducedSysState P.ψ₀) (reducedSysState P.ψ₁))
    (hgap : P.ε_comp < P.Δ_stat) : False := by
  let D_mat := matSub (reducedSysState P.ψ₀) (reducedSysState P.ψ₁)
  have hD_symm : transpose D_mat = D_mat := by
    funext i j
    change (transpose (reducedSysState P.ψ₀)) i j - (transpose (reducedSysState P.ψ₁)) i j =
           reducedSysState P.ψ₀ i j - reducedSysState P.ψ₁ i j
    rw [reducedSysState_symm P.ψ₀, reducedSysState_symm P.ψ₁]
  have hbias := (P.comp_indist O_opt).2
  rw [hopt] at hbias
  have htr : matTrace (matMul D_mat (reducedSysState P.ψ₀)) -
      matTrace (matMul D_mat (reducedSysState P.ψ₁)) = frobNormSq D_mat := by
    unfold matTrace
    rw [← finSum_sub, ← statePurity_eq_frobNormSq_of_symm hD_symm]
    unfold statePurity matTrace
    exact finSum_congr (fun i => by
      have h := congrFun (congrFun (matMul_sub_right D_mat
        (reducedSysState P.ψ₀) (reducedSysState P.ψ₁)) i) i
      exact h.symm)
  rw [htr] at hbias
  exact not_lt_of_le_ord (le_trans P.stat_separated.2 hbias) hgap

/-- Exact single-copy pure-state overlap `<φ | (c · I_D) | φ> = c` for any unit complex state `φ`. -/
theorem maximally_mixed_pure_state_fidelity {D : Nat} (c : R)
    {φ : CState D R} (hφ : cNormSq φ = 1) :
    cQuadForm φ (matOfRealC (matScale c (matId D))) φ = ofReal c := by
  unfold cQuadForm cMatVec matOfRealC matScale matId
  have hvec : (fun i : Fin D => finSum (fun j : Fin D =>
      ofReal (c * if i = j then 1 else 0) * φ j)) = (fun i : Fin D => ofReal c * φ i) := by
    funext i
    rw [finSum_congr (g := fun j => if i = j then ofReal c * φ i else 0) (fun j => by
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, mul_one]
      · simp only [h, ↓reduceIte, mul_zero, ofReal_zero, zero_mul])]
    exact finSum_single_right i _
  rw [hvec, cInner_scale_right, cInner_self_eq_ofReal_cNormSq, hφ, ofReal_one, mul_one]

end EFIOrdered

/-! #### Explicit `2 × 2` `DyadicQ` Non-Vacuity Witnesses (`|00⟩` & `|+0⟩` vs Bell `(|00⟩ + |11⟩)/√2`) -/

/-- 2-qubit product circuit `[]` preparing `|00⟩` from `Syntax.evalCircuitMat`. -/
def efiProdCircuit : CircuitCode 2 := []

/-- 2-qubit circuit `[H₀, CNOT_{0→1}]` preparing Bell state `(|00⟩ + |11⟩)/√2` from `|00⟩`. -/
def efiBellCircuit : CircuitCode 2 := [.hadamard 0, .cnot 0 1 (by decide)]

/-- 2-qubit circuit `[H₀]` preparing `|+0⟩ = (|00⟩ + |10⟩)/√2` from `|00⟩`. -/
def efiPlusProdCircuit : CircuitCode 2 := [.hadamard 0]

def psiProd00 : Fin (2 * 2) → DyadicQ := fun idx => evalCircuitMat efiProdCircuit idx 0
def psiBell00 : Fin (2 * 2) → DyadicQ := fun idx => evalCircuitMat efiBellCircuit idx 0
def psiPlus00 : Fin (2 * 2) → DyadicQ := fun idx => evalCircuitMat efiPlusProdCircuit idx 0

def rhoProd0 : Mat 2 2 DyadicQ := reducedSysState psiProd00
def rhoBell1 : Mat 2 2 DyadicQ := reducedSysState psiBell00
def rhoPlus0 : Mat 2 2 DyadicQ := reducedSysState psiPlus00

/-- Classical computational-basis (`Z`-diagonal) observables `diag(d₀, d₁)` on `n` dimensions. -/
def diagObsMat {n : Nat} {R : Type} [Zero R] (d : Fin n → R) : Mat n n R :=
  fun i j => if i = j then d i else 0

theorem matTrace_mul_diagObsMat {n : Nat} {R : Type} [CommRingOps R]
    (d : Fin n → R) (A : Mat n n R) :
    matTrace (matMul (diagObsMat d) A) = finSum (fun i : Fin n => d i * A i i) := by
  unfold matTrace matMul diagObsMat
  refine finSum_congr (fun i => ?_)
  rw [finSum_congr (g := fun l : Fin n => if i = l then d i * A i i else 0) (fun l => by
    by_cases h : i = l
    · subst h; simp
    · simp [h, CommRingOps.zero_mul])]
  exact finSum_single_right i _

/-- Concrete `DyadicQ` marginals, purities (`1` vs `1/2`), and Frobenius separation (`1/2`). -/
theorem dyadic_efi_marginals_and_purity :
    ketDot psiProd00 psiProd00 = 1 ∧
    ketDot psiBell00 psiBell00 = 1 ∧
    ketDot psiPlus00 psiPlus00 = 1 ∧
    rhoProd0 = projKet (stdKet (0 : Fin 2) : Fin 2 → DyadicQ) ∧
    rhoBell1 = matScale (DyadicQ.mk Dyadic.half) (matId 2) ∧
    statePurity rhoProd0 = 1 ∧
    statePurity rhoBell1 = DyadicQ.mk Dyadic.half ∧
    frobNormSq (matSub rhoProd0 rhoBell1) = DyadicQ.mk Dyadic.half ∧
    frobNormSq (matSub rhoPlus0 rhoBell1) = DyadicQ.mk Dyadic.half := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide

/-- Rank-1 `StateKt = 0` witness for the pure `|0⟩` marginal (`rhoProd0`), synthesized by `Unit`. -/
theorem rhoProd0_rank1_stateKt_zero :
    HasStateKtLe (fun _ : Unit => 0)
      (fun _ : Unit => fun i : Fin 2 =>
        ComplexPair.ofReal ((stdKet (0 : Fin 2) : Fin 2 → DyadicQ) i))
      0 (fun i : Fin 2 => ComplexPair.ofReal ((stdKet (0 : Fin 2) : Fin 2 → DyadicQ) i)) :=
  ⟨(), Nat.le_refl 0, rfl⟩

/-- **`bell_marginal_not_high_fidelity_any_pure_state`**:
    Whereas `rhoProd0 = |0⟩⟨0|` is pure (`Tr(ρ₀²) = 1`, `StateKt = 0`), the Bell marginal
    `rhoBell1 = I₂ / 2` has exact single-copy overlap `⟨φ | rhoBell1 | φ⟩ = 1/2` with **every**
    unit pure state `φ : CState 2 DyadicQ` (real or complex, of any description complexity),
    so NO unit pure state achieves fidelity `fidMin > 1/2` (in particular `fidMin = 1`). -/
theorem bell_marginal_not_high_fidelity_any_pure_state :
    (∀ φ : CState 2 DyadicQ, cNormSq φ = 1 →
      cQuadForm φ (matOfRealC rhoBell1) φ = ComplexPair.ofReal (DyadicQ.mk Dyadic.half)) ∧
    (∀ (fidMin : DyadicQ) (φ : CState 2 DyadicQ),
      DyadicQ.mk Dyadic.half < fidMin → cNormSq φ = 1 →
      ¬ LinearOrderedCommRing.le fidMin (cQuadForm φ (matOfRealC rhoBell1) φ).re) := by
  have hbell : rhoBell1 = matScale (DyadicQ.mk Dyadic.half) (matId 2) :=
    dyadic_efi_marginals_and_purity.2.2.2.2.1
  have hexact : ∀ φ : CState 2 DyadicQ, cNormSq φ = 1 →
      cQuadForm φ (matOfRealC rhoBell1) φ = ComplexPair.ofReal (DyadicQ.mk Dyadic.half) := by
    intro φ hφ; rw [hbell]; exact maximally_mixed_pure_state_fidelity (DyadicQ.mk Dyadic.half) hφ
  refine ⟨hexact, fun fidMin φ hgt hφ hle => ?_⟩
  rw [hexact φ hφ, ComplexPair.ofReal_re] at hle
  exact not_lt_of_le_ord hle hgt

/-- **Explicit Zero-Error `DyadicQ` `EFIPair` Witness (`dyadic_plus_vs_bell_efiPair`)**:
    `psiPlus00 = |+0⟩` (1-gate circuit `[H₀]`, pure marginal `|+⟩⟨+|`, purity `1`) vs.
    `psiBell00 = (|00⟩ + |11⟩)/√2` (2-gate circuit `[H₀, CNOT_{0→1}]`, mixed marginal `I₂/2`,
    purity `1/2`) has Frobenius separation `Δ_stat = 1/2 > 0` yet **exact zero bias (`ε_comp = 0`)**
    under **every** classical computational-basis (`Z`-diagonal) observable `diag(d₀, d₁)`. -/
def dyadic_plus_vs_bell_efiPair : EFIPair (Fin 2 → DyadicQ) 2 2 DyadicQ where
  ψ₀ := psiPlus00
  ψ₁ := psiBell00
  unit₀ := dyadic_efi_marginals_and_purity.2.2.1
  unit₁ := dyadic_efi_marginals_and_purity.2.1
  Δ_stat := DyadicQ.mk Dyadic.half
  ε_comp := 0
  evalObs := diagObsMat
  stat_separated := ⟨by decide, Or.inr dyadic_efi_marginals_and_purity.2.2.2.2.2.2.2.2.symm⟩
  comp_indist := fun d => by
    change absLe (matTrace (matMul (diagObsMat d) rhoPlus0) -
                  matTrace (matMul (diagObsMat d) rhoBell1)) 0
    have hdiag : ∀ i : Fin 2, rhoPlus0 i i = rhoBell1 i i := by intro i; revert i; decide
    have heq : matTrace (matMul (diagObsMat d) rhoPlus0) =
               matTrace (matMul (diagObsMat d) rhoBell1) := by
      rw [matTrace_mul_diagObsMat, matTrace_mul_diagObsMat]
      exact finSum_congr (fun i => by rw [hdiag i])
    rw [heq, CommRingOps.sub_self]; exact absLe_refl_zero

end EFIPairFoundations

/-! #### Single-Copy `1-PRS` Security & `GapH` Distinguisher Equivalence Core -/

section GapHBreaksOnePRS

open CommRingOps LinearOrderedCommRing

/-- Unnormalized acceptance count `∑_{i < N} [dec(ens i) = true]` in `R`. -/
def prsAcceptCount {N : Nat} {α : Type} {R : Type} [Zero R] [One R] [Add R]
    (dec : α → Bool) (ens : Fin N → α) : R :=
  finSum (fun i : Fin N => if dec (ens i) then (1 : R) else 0)

/-- Unnormalized rejection count `∑_{i < N} [dec(ens i) = false]` in `R`. -/
def prsRejectCount {N : Nat} {α : Type} {R : Type} [Zero R] [One R] [Add R]
    (dec : α → Bool) (ens : Fin N → α) : R :=
  finSum (fun i : Fin N => if dec (ens i) then (0 : R) else 1)

/-- Division-free cross-scaled 1-copy distinguishing advantage:
    `M · Acc(G) - K · Acc(H) = (K · M) · (Pr_k[dec(G_k) = 1] - Pr_m[dec(H_m) = 1])`. -/
def prsScaledAdvantage {K M : Nat} {α : Type} {R : Type} [CommRingOps R]
    (dec : α → Bool) (G : Fin K → α) (H : Fin M → α) : R :=
  natCast M * prsAcceptCount dec G - natCast K * prsAcceptCount dec H

/-- Single-copy `GapH` decider contract: accepts all `InStateGapHYes` states and rejects all `InStateGapHNo` states. -/
def SolvesStateGapH {P : Type} {D : Nat} {R : Type} [LinearOrderedCommRing R]
    (descLen : P → Nat) (S : StateSynthesizer P D R) (fidMin : R) (k_yes k_no : Nat)
    (dec : CState D R → Bool) : Prop :=
  (∀ ψ : CState D R, InStateGapHYes descLen S k_yes ψ → dec ψ = true) ∧
  (∀ ψ : CState D R, InStateGapHNo descLen S fidMin k_no ψ → dec ψ = false)

section PRSHelpers
variable {R : Type} [CommRingOps R]

theorem finSum_const_one_r (N : Nat) : finSum (fun _ : Fin N => (1 : R)) = natCast N := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum]; rw [ih, natCast_succ]

theorem prsAcceptCount_add_rejectCount {N : Nat} {α : Type} (dec : α → Bool) (ens : Fin N → α) :
    (prsAcceptCount dec ens : R) + prsRejectCount dec ens = natCast N := by
  unfold prsAcceptCount prsRejectCount
  rw [← finSum_add, finSum_congr (g := fun _ => (1 : R))
    (fun i => by cases dec (ens i) <;> simp [zero_add, add_zero])]
  exact finSum_const_one_r N

theorem prsAcceptCount_eq_all_true {N : Nat} {α : Type} (dec : α → Bool) (ens : Fin N → α)
    (hall : ∀ i : Fin N, dec (ens i) = true) : (prsAcceptCount dec ens : R) = natCast N := by
  unfold prsAcceptCount
  rw [finSum_congr (g := fun _ => (1 : R)) (fun i => by rw [hall i]; simp)]
  exact finSum_const_one_r N

end PRSHelpers

section GapHBreaks1PRSProofs
variable {R : Type} [LinearOrderedCommRing R]

/-- **`gapH_decider_breaks_1prs` (`GapH` Distinguisher Breaks Every Short-Key `1-PRS`)**:
    Suppose `G : Fin K → CState D R` is a keyed unit-state family where every `G k` has exact
    synthesis of description length `≤ k_yes`, and `H : Fin M → CState D R` is a reference
    ensemble with a certified `NO`-indicator `isNo : Fin M → Bool` covering fraction `≥ 1 - δ`
    (`(1 - δ) · M ≤ ∑_m [isNo m]`). Then any single-copy `GapH` decider `dec`:
    1. Accepts `100%` of `G` (`prsAcceptCount dec G = K`),
    2. Accepts at most `δ · M` of `H` (`prsAcceptCount dec H ≤ δ · M`), and
    3. Breaks `1-PRS` security with scaled advantage `prsScaledAdvantage dec G H ≥ (1 - δ) · K · M`. -/
theorem gapH_decider_breaks_1prs {P : Type} {D K M : Nat}
    {descLen : P → Nat} {S : StateSynthesizer P D R} {fidMin δ : R} {k_yes k_no : Nat}
    (G : Fin K → CState D R) (H : Fin M → CState D R)
    (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (hG_short : ∀ k : Fin K, HasStateKtLe descLen S k_yes (G k))
    (isNo : Fin M → Bool)
    (hisNo_sound : ∀ m : Fin M, isNo m = true → InStateGapHNo descLen S fidMin k_no (H m))
    (hisNo_dense : le ((1 - δ) * natCast M)
                      (finSum (fun m : Fin M => if isNo m then (1 : R) else 0)))
    {dec : CState D R → Bool}
    (hdec : SolvesStateGapH descLen S fidMin k_yes k_no dec) :
    (prsAcceptCount dec G : R) = natCast K ∧
    le (prsAcceptCount dec H) (δ * natCast M) ∧
    le ((1 - δ) * natCast K * natCast M) (prsScaledAdvantage dec G H) := by
  have hG_acc : (prsAcceptCount dec G : R) = natCast K :=
    prsAcceptCount_eq_all_true dec G (fun k => hdec.1 (G k) ⟨hG_unit k, hG_short k⟩)
  have hpt : ∀ m : Fin M, le ((if dec (H m) then (1 : R) else 0) +
      (if isNo m then (1 : R) else 0)) 1 := fun m => by
    cases hno : isNo m with
    | true =>
        rw [hdec.2 (H m) (hisNo_sound m hno)]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact le_refl 1
    | false =>
        cases dec (H m) <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        · exact Or.inl zero_lt_one
        · exact le_refl 1
  have hsum_le : le ((prsAcceptCount dec H : R) +
      finSum (fun m : Fin M => if isNo m then (1 : R) else 0)) (natCast M) := by
    unfold prsAcceptCount
    rw [← finSum_add, ← finSum_const_one_r M, le_iff_sub_nonneg, ← finSum_sub]
    exact finSum_nonneg (fun m => (le_iff_sub_nonneg _ _).mp (hpt m))
  have hH_acc : le (prsAcceptCount dec H) (δ * natCast M) := by
    rw [le_iff_sub_nonneg, show δ * natCast M - prsAcceptCount dec H =
        (natCast M - ((prsAcceptCount dec H : R) +
          finSum (fun m : Fin M => if isNo m then (1 : R) else 0))) +
        (finSum (fun m : Fin M => if isNo m then (1 : R) else 0) -
          (1 - δ) * natCast M) by poly_ring_r]
    exact add_nonneg ((le_iff_sub_nonneg _ _).mp hsum_le)
                     ((le_iff_sub_nonneg _ _).mp hisNo_dense)
  refine ⟨hG_acc, hH_acc, ?_⟩
  unfold prsScaledAdvantage
  rw [hG_acc, le_iff_sub_nonneg,
      show (natCast M * natCast K - natCast K * prsAcceptCount dec H) -
           (1 - δ) * natCast K * natCast M =
           natCast K * (δ * natCast M - prsAcceptCount dec H) by poly_ring_r]
  exact mul_nonneg (natCast_nonneg K) ((le_iff_sub_nonneg _ _).mp hH_acc)

/-- **Converse Equivalence Core (`secure_1prs_implies_gapH_hardness`)**:
    If a short-key `1-PRS` `(G, H)` is `ε_prs`-secure against a distinguisher class `𝒟`
    (`prsScaledAdvantage dec G H ≤ ε_prs · K · M` for all `dec ∈ 𝒟`) with `ε_prs < 1 - δ`
    and `K > 0, M > 0`, then NO distinguisher in `𝒟` can decide `GapH`. -/
theorem secure_1prs_implies_gapH_hardness {P : Type} {D K M : Nat}
    {descLen : P → Nat} {S : StateSynthesizer P D R} {fidMin δ ε_prs : R} {k_yes k_no : Nat}
    (hK : 0 < K) (hM : 0 < M)
    (G : Fin K → CState D R) (H : Fin M → CState D R)
    (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (hG_short : ∀ k : Fin K, HasStateKtLe descLen S k_yes (G k))
    (isNo : Fin M → Bool)
    (hisNo_sound : ∀ m : Fin M, isNo m = true → InStateGapHNo descLen S fidMin k_no (H m))
    (hisNo_dense : le ((1 - δ) * natCast M)
                      (finSum (fun m : Fin M => if isNo m then (1 : R) else 0)))
    (hgap : ε_prs < 1 - δ)
    {dec : CState D R → Bool}
    (hsec : le (prsScaledAdvantage dec G H) (ε_prs * natCast K * natCast M)) :
    ¬ SolvesStateGapH descLen S fidMin k_yes k_no dec := by
  intro hsol
  have hbrk := (gapH_decider_breaks_1prs G H hG_unit hG_short isNo hisNo_sound hisNo_dense hsol).2.2
  have hle := le_trans hbrk hsec
  have hKM_pos : (0 : R) < natCast K * natCast M := mul_pos (natCast_pos hK) (natCast_pos hM)
  have hlt : ε_prs * natCast K * natCast M < (1 - δ) * natCast K * natCast M := by
    rw [← sub_pos_iff, show (1 - δ) * natCast K * natCast M - ε_prs * natCast K * natCast M =
        ((1 - δ) - ε_prs) * (natCast K * natCast M) by poly_ring_r]
    exact mul_pos ((sub_pos_iff _ _).mpr hgap) hKM_pos
  exact not_lt_of_le_ord hle hlt

end GapHBreaks1PRSProofs
end GapHBreaksOnePRS

/-! ### Part 3: Kretschmer's Schism (`arXiv:2103.09320`): `CAPP` / `PP` Breaks Every Bounded-Key `PRS` -/

/-- **Exact Complex Projective 1-Design Ensemble** (`∑_{s < M} |φ_s⟩⟨φ_s| = (M / D) I_D`).
    Strictly weaker than `ComplexProj2Design` (`to1Design`), capturing computational-basis,
    Pauli, Clifford, and Haar 1-design ensembles uniformly. -/
structure ComplexProj1Design (M D : Nat) (R : Type) [CommRingOps R] where
  φ : Fin M → CState D R
  c1 : R
  unit_norm : ∀ s : Fin M, cNormSq (φ s) = 1
  c1_norm : c1 * CommRingOps.natCast D = CommRingOps.natCast M
  one_design : ∀ i j : Fin D,
    finSum (fun s : Fin M => φ s i * ComplexPair.conj (φ s j)) =
      ComplexPair.ofReal (if i = j then c1 else 0)

/-- Forgetful projection from any `ComplexProj2Design` (`MetaCAPP.lean`) to `ComplexProj1Design`. -/
def ComplexProj2Design.to1Design {M D : Nat} {R : Type} [CommRingOps R]
    (E : ComplexProj2Design M D R) : ComplexProj1Design M D R where
  φ := E.φ
  c1 := E.c1
  unit_norm := E.unit_norm
  c1_norm := E.c1_norm
  one_design := E.one_design

/-- Summed key squared-overlap observable `prsMembershipScore G φ = ∑_{k < K} |⟨G_k | φ⟩|²`.
    Dividing by `K` yields `2 · Pr_{k ← Fin K}[SwapTest(G_k, φ) = 1] - 1`. -/
def prsMembershipScore {K D : Nat} {R : Type} [CommRingOps R]
    (G : Fin K → CState D R) (φ : CState D R) : R :=
  finSum (fun k : Fin K => ComplexPair.normSq (cInner (G k) φ))

/-- Constructive 1-call `CAPP` threshold distinguisher (`4 · est(φ) ≥ 3`, i.e., `est(φ) ≥ 3/4`). -/
def cappPrsDecider {D : Nat} {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]
    {μ : CState D R → R} {ε : R} (O : CAPPOracle (CState D R) μ ε) (φ : CState D R) : Bool :=
  !decide (CommRingOps.natCast 4 * O.estimate φ < CommRingOps.natCast 3)

section KretschmerSchism

open CommRingOps ComplexPair LinearOrderedCommRing

section SchismRing
variable {R : Type} [CommRingOps R]

/-- Any `D`-element orthonormal computational basis forms an exact `ComplexProj1Design D D R` (`c₁ = 1`). -/
def compBasis1Design (D : Nat) : ComplexProj1Design D D R where
  φ := fun s i => if i = s then 1 else 0
  c1 := 1
  unit_norm := fun s => by
    unfold cNormSq
    rw [finSum_congr (g := fun i : Fin D => if i = s then (1 : R) else 0) (fun i => by
      by_cases h : i = s
      · subst h; simp [normSq_one_c]
      · simp [h, normSq_zero_c])]
    exact finSum_single s 1
  c1_norm := one_mul (natCast D)
  one_design := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ofReal_one]
      rw [finSum_congr (g := fun s : Fin D => if s = i then (1 : ComplexPair R) else 0) (fun s => by
        by_cases hs : i = s
        · subst hs; simp only [↓reduceIte]; ext <;> simp <;> poly_ring_r
        · have hs' : s ≠ i := fun e => hs e.symm
          simp only [hs, hs', ↓reduceIte]; ext <;> simp <;> poly_ring_r)]
      exact finSum_single i 1
    · simp only [hij, ↓reduceIte, ofReal_zero]
      refine finSum_eq_zero (fun s => ?_)
      by_cases hi : i = s
      · subst hi
        have hji : j ≠ i := Ne.symm hij
        simp only [↓reduceIte, hji]; ext <;> simp <;> poly_ring_r
      · simp only [hi, ↓reduceIte]; ext <;> simp <;> poly_ring_r

/-- Exact 1-design overlap identity `D · ∑_{s < M} |⟨E_s | ψ⟩|² = M · ‖ψ‖²` for `ComplexProj1Design`. -/
theorem one_design_c1_overlap_norm_sum {M D : Nat} (E : ComplexProj1Design M D R)
    (ψ : CState D R) :
    natCast D * finSum (fun s : Fin M => normSq (cInner (E.φ s) ψ)) = natCast M * cNormSq ψ := by
  apply ofReal_injective
  rw [ofReal_mul, ofReal_mul, ofReal_finSum, ← cInner_self_eq_ofReal_cNormSq]
  have h1 : finSum (fun s : Fin M => ofReal (normSq (cInner (E.φ s) ψ))) =
      finSum (fun s : Fin M => cInner ψ (E.φ s) * cInner (E.φ s) ψ) :=
    finSum_congr (fun s => by rw [← conj_cInner (E.φ s) ψ, conj_mul_self])
  rw [h1]; unfold cInner
  rw [finSum_swap_bilinear (fun i => conj (ψ i)) ψ E.φ (fun s j => conj (E.φ s j))]
  have h1d : ∀ i j : Fin D,
      (conj (ψ i) * ψ j) * finSum (fun s : Fin M => E.φ s i * conj (E.φ s j)) =
      (conj (ψ i) * ψ j) * (if i = j then ofReal E.c1 else 0) := fun i j => by
    rw [E.one_design i j]; by_cases h : i = j <;> simp [h, ofReal_zero]
  rw [finSum_congr (fun i => finSum_congr (h1d i)), finSum_bilinear_diag,
      ← mul_assoc, ← ofReal_mul, mul_comm (natCast D) E.c1, E.c1_norm]

/-- **`prsMembershipScore_exact_mean_on_1design`**:
    For any keyed unit-state family `G : Fin K → CState D R` and any exact 1-design
    `E : ComplexProj1Design M D R`, `D · ∑_{m < M} prsMembershipScore G (E_m) = K · M`
    (so the exact ensemble mean over any 1-design is `K / D`). -/
theorem prsMembershipScore_exact_mean_on_1design {K M D : Nat}
    (G : Fin K → CState D R) (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (E : ComplexProj1Design M D R) :
    natCast D * finSum (fun m : Fin M => prsMembershipScore G (E.φ m)) =
      natCast K * natCast M := by
  unfold prsMembershipScore
  rw [finSum_comm, ← finSum_mul_left]
  have hterm : ∀ k : Fin K,
      natCast D * finSum (fun m : Fin M => normSq (cInner (G k) (E.φ m))) = natCast M := fun k => by
    rw [finSum_congr (fun m => normSq_cInner_comm (G k) (E.φ m)),
        one_design_c1_overlap_norm_sum E (G k), hG_unit k, mul_one]
  rw [finSum_congr hterm,
      finSum_congr (g := fun _ : Fin K => (1 : R) * natCast M) (fun _ => (one_mul (natCast M)).symm),
      finSum_mul_right, finSum_const_one_r K]

/-- Direct corollary for any `ComplexProj2Design` (`MetaCAPP.lean`) via `to1Design`. -/
theorem prsMembershipScore_exact_mean_on_2design {K M D : Nat}
    (G : Fin K → CState D R) (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (E : ComplexProj2Design M D R) :
    natCast D * finSum (fun m : Fin M => prsMembershipScore G (E.φ m)) =
      natCast K * natCast M :=
  prsMembershipScore_exact_mean_on_1design G hG_unit E.to1Design

/-- **Classical-Oracle (`NP`) Blindness to Quantum Input States (`classical_oracle_query_state_blind`)**:
    Any classical oracle algorithm `A : (Q_cl → Bool) → Bool` whose oracle queries are purely
    classical strings `q : Q_cl` (independent of the quantum state `φ : CState D R`) achieves
    exact `0` scaled distinguishing advantage (`prsScaledAdvantage = 0`) for every oracle `L`. -/
theorem classical_oracle_query_state_blind {Q_cl : Type} {K M D : Nat}
    (A : (Q_cl → Bool) → Bool) (L : Q_cl → Bool)
    (G : Fin K → CState D R) (H : Fin M → CState D R) :
    (prsScaledAdvantage (fun _ : CState D R => A L) G H : R) = 0 := by
  unfold prsScaledAdvantage prsAcceptCount
  cases A L with
  | true =>
      simp only [↓reduceIte, finSum_const_one_r]
      poly_ring_r
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, finSum_zero, mul_zero, sub_self]

end SchismRing

section SchismOrdered
variable {R : Type} [LinearOrderedCommRing R]

theorem finSum_nonneg_single_le {N : Nat} (f : Fin N → R)
    (hnn : ∀ i : Fin N, le 0 (f i)) (i0 : Fin N) :
    le (f i0) (finSum f) := by
  have hpt : ∀ i : Fin N, le (if i = i0 then f i0 else 0) (f i) := fun i => by
    by_cases h : i = i0
    · subst h; simp only [↓reduceIte]; exact le_refl _
    · simp only [h, ↓reduceIte]; exact hnn i
  rw [← finSum_single i0 (f i0), le_iff_sub_nonneg, ← finSum_sub]
  exact finSum_nonneg (fun i => (le_iff_sub_nonneg _ _).mp (hpt i))

theorem prsMembershipScore_nonneg {K D : Nat} (G : Fin K → CState D R) (φ : CState D R) :
    le 0 (prsMembershipScore G φ) :=
  finSum_nonneg (fun k => normSq_nonneg (cInner (G k) φ))

/-- **`prsMembershipScore_ge_one_on_family`**:
    Every key state `G k₀` (`cNormSq (G k₀) = 1`) has `1 ≤ prsMembershipScore G (G k₀)` because
    the `k = k₀` term equals `|⟨G k₀ | G k₀⟩|² = 1` and all remaining `K - 1` terms are `≥ 0`. -/
theorem prsMembershipScore_ge_one_on_family {K D : Nat}
    (G : Fin K → CState D R) (k0 : Fin K) (hk0 : cNormSq (G k0) = 1) :
    le 1 (prsMembershipScore G (G k0)) := by
  have h := finSum_nonneg_single_le (fun k : Fin K => normSq (cInner (G k) (G k0)))
    (fun k => normSq_nonneg _) k0
  rwa [normSq_cInner_self_unit hk0] at h

/-- **Why `PromiseBQP` (`PromiseGapOracle`) Cannot Run the Uniform-Key Swap Test Alone**:
    If `p` is the physical uniform-key Swap-Test acceptance probability
    (`2 · K · p = K + prsMembershipScore G φ`), then for any `K ≥ 4` and any input state `φ`
    with `prsMembershipScore G φ ≤ 1` (including BOTH orthonormal `PRS` states `G k₀` where
    `score = 1` AND 1-design states where mean `score = K / D ≤ 1`), `p` lies strictly inside
    `OffPromiseZone` `(1/3, 2/3)`, so `¬ InPromiseGap p`. -/
theorem swapTest_uniform_key_in_offPromiseZone {K D : Nat} (hK4 : 4 ≤ K)
    (G : Fin K → CState D R) (φ : CState D R) (hscore_le : le (prsMembershipScore G φ) 1)
    {p : R} (hp : natCast 2 * natCast K * p = natCast K + prsMembershipScore G φ) :
    OffPromiseZone p ∧ ¬ InPromiseGap p := by
  have h2K_pos : (0 : R) < natCast 2 * natCast K :=
    mul_pos (natCast_pos (by decide)) (natCast_pos (by omega))
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 4 := ⟨K - 4, by omega⟩
  have hlo : 1 < natCast 3 * p := by
    apply lt_of_mul_lt_mul_left_pos h2K_pos
    rw [show (natCast 2 * natCast (r + 4)) * (natCast 3 * p) =
        natCast 3 * (natCast 2 * natCast (r + 4) * p) by poly_ring_r, hp, ← sub_pos_iff,
        show natCast 3 * (natCast (r + 4) + prsMembershipScore G φ) -
             (natCast 2 * natCast (r + 4)) * 1 =
             (natCast r + natCast 4) + natCast 3 * prsMembershipScore G φ by
          rw [natCast_add r 4]; poly_ring_r]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (natCast_nonneg r) (natCast_pos (by decide)))
      (mul_nonneg (natCast_nonneg 3) (prsMembershipScore_nonneg G φ))
  have hhi : natCast 3 * p < natCast 2 := by
    apply lt_of_mul_lt_mul_left_pos h2K_pos
    rw [show (natCast 2 * natCast (r + 4)) * (natCast 3 * p) =
        natCast 3 * (natCast 2 * natCast (r + 4) * p) by poly_ring_r, hp, ← sub_pos_iff,
        show (natCast 2 * natCast (r + 4)) * natCast 2 -
             natCast 3 * (natCast (r + 4) + prsMembershipScore G φ) =
             (natCast r + 1) + natCast 3 * (1 - prsMembershipScore G φ) by
          rw [natCast_add r 4]; poly_ring_r]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (natCast_nonneg r) zero_lt_one)
      (mul_nonneg (natCast_nonneg 3) ((le_iff_sub_nonneg _ _).mp hscore_le))
  exact ⟨⟨hlo, hhi⟩, offPromise_not_inPromiseGap ⟨hlo, hhi⟩⟩
where
  add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : le 0 b) : 0 < a + b := by
    rw [add_comm]; exact add_pos_of_nonneg_of_pos hb ha

/--Continuous `CAPP` estimator scaled gap on `(G, E)` (`≥ K · M · ((D - K) - 2 · D · ε)`). -/
theorem capp_prs_continuous_scaled_gap {K M D : Nat} {ε : R}
    (G : Fin K → CState D R) (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (E : ComplexProj1Design M D R)
    (O : CAPPOracle (CState D R) (prsMembershipScore G) ε) :
    le (natCast K * natCast M * ((natCast D - natCast K) - natCast 2 * natCast D * ε))
       (natCast D * (natCast M * finSum (fun k : Fin K => O.estimate (G k)) -
                     natCast K * finSum (fun m : Fin M => O.estimate (E.φ m)))) := by
  have hG_pt : ∀ k : Fin K, le (1 - ε) (O.estimate (G k)) := fun k => by
    have h1 := prsMembershipScore_ge_one_on_family G k (hG_unit k)
    have hacc := (O.accurate_all (G k)).1
    rw [le_iff_sub_nonneg, show O.estimate (G k) - (1 - ε) =
        (prsMembershipScore G (G k) - 1) + ((O.estimate (G k) - prsMembershipScore G (G k)) - -ε)
        by poly_ring_r]
    exact add_nonneg ((le_iff_sub_nonneg _ _).mp h1) ((le_iff_sub_nonneg _ _).mp hacc)
  have hG_sum : le (natCast K * (1 - ε)) (finSum (fun k : Fin K => O.estimate (G k))) := by
    rw [← finSum_const_one_r K, ← finSum_mul_right, le_iff_sub_nonneg, ← finSum_sub]
    exact finSum_nonneg (fun k => by rw [one_mul]; exact (le_iff_sub_nonneg _ _).mp (hG_pt k))
  have hE_pt : ∀ m : Fin M, le (O.estimate (E.φ m)) (prsMembershipScore G (E.φ m) + ε) := fun m => by
    have hacc := (O.accurate_all (E.φ m)).2
    rw [le_iff_sub_nonneg, show (prsMembershipScore G (E.φ m) + ε) - O.estimate (E.φ m) =
        ε - (O.estimate (E.φ m) - prsMembershipScore G (E.φ m)) by poly_ring_r]
    exact (le_iff_sub_nonneg _ _).mp hacc
  have hE_sum : le (finSum (fun m : Fin M => O.estimate (E.φ m)))
      (finSum (fun m : Fin M => prsMembershipScore G (E.φ m)) + natCast M * ε) := by
    rw [← finSum_const_one_r M, ← finSum_mul_right, ← finSum_add, le_iff_sub_nonneg, ← finSum_sub]
    exact finSum_nonneg (fun m => by rw [one_mul]; exact (le_iff_sub_nonneg _ _).mp (hE_pt m))
  have hDE_sum := mul_le_mul_of_nonneg_left_ord (natCast_nonneg D) hE_sum
  rw [left_distrib, prsMembershipScore_exact_mean_on_1design G hG_unit E] at hDE_sum
  have hDG_sum := mul_le_mul_of_nonneg_left_ord
    (mul_nonneg (natCast_nonneg D) (natCast_nonneg M)) hG_sum
  have hKE_sum := mul_le_mul_of_nonneg_left_ord (natCast_nonneg K) hDE_sum
  rw [le_iff_sub_nonneg,
      show natCast D * (natCast M * finSum (fun k : Fin K => O.estimate (G k)) -
             natCast K * finSum (fun m : Fin M => O.estimate (E.φ m))) -
           natCast K * natCast M * ((natCast D - natCast K) - natCast 2 * natCast D * ε) =
           ((natCast D * natCast M) * finSum (fun k : Fin K => O.estimate (G k)) -
            (natCast D * natCast M) * (natCast K * (1 - ε))) +
           (natCast K * (natCast K * natCast M + natCast D * (natCast M * ε)) -
            natCast K * (natCast D * finSum (fun m : Fin M => O.estimate (E.φ m)))) by poly_ring_r]
  exact add_nonneg ((le_iff_sub_nonneg _ _).mp hDG_sum) ((le_iff_sub_nonneg _ _).mp hKE_sum)

end SchismOrdered

section SchismBooleanDecider
variable {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]

theorem cappPrsDecider_eq_true_iff {D : Nat} {μ : CState D R → R} {ε : R}
    (O : CAPPOracle (CState D R) μ ε) (φ : CState D R) :
    cappPrsDecider O φ = true ↔ le (natCast 3) (natCast 4 * O.estimate φ) := by
  unfold cappPrsDecider
  rcases lt_trichotomy (natCast 4 * O.estimate φ) (natCast 3) with hlt | heq | hgt
  · simp only [decide_eq_true hlt, Bool.not_true, Bool.false_eq_true, false_iff]
    exact not_le_of_lt_ord hlt
  · have hnl : ¬ (natCast 4 * O.estimate φ < natCast 3) := by rw [heq]; exact lt_irrefl _
    simp only [decide_eq_false hnl, Bool.not_false, true_iff]
    exact Or.inr heq.symm
  · have hnl : ¬ (natCast 4 * O.estimate φ < natCast 3) := lt_asymm hgt
    simp only [decide_eq_false hnl, Bool.not_false, true_iff]
    exact Or.inl hgt

/-- **`capp_breaks_bounded_key_prs` (Kretschmer's Schism Core — `CAPP` Breaks Every Bounded-Key `PRS`)**:
    Let `G : Fin K → CState D R` be any keyed unit-state family (`2 * K ≤ D`), let `E` be any
    exact 1-design `ComplexProj1Design M D R`, and let `O` be a `CAPPOracle` for
    `prsMembershipScore G` with `4 * ε < 1`. Then the 1-call threshold decider `cappPrsDecider O`:
    1. Accepts **every** `PRS` state `G k₀` (`prsAcceptCount = K`, `100%` completeness),
    2. Satisfies `(3 - 4ε) · Acc(E) ≤ 2 · M` and `(1 - 4ε) · M ≤ (3 - 4ε) · Rej(E)`, breaking
       `1-PRS` security with `(1 - 4ε) · K · M ≤ (3 - 4ε) · prsScaledAdvantage`,
    3. Rejects **at least half** of `E` (`2 · Acc(E) ≤ M` and `Acc(E) ≤ Rej(E)`, with
       `2 · prsScaledAdvantage ≥ K · M`) whenever `4 * K ≤ D` (e.g. `(n - 2)`-bit key `K ≤ D/4`),
    4. Achieves continuous scaled distinguishing gap `≥ K · M · ((D - K) - 2 · D · ε)`. -/
theorem capp_breaks_bounded_key_prs {K M D : Nat} {ε : R}
    (G : Fin K → CState D R) (hG_unit : ∀ k : Fin K, cNormSq (G k) = 1)
    (E : ComplexProj1Design M D R)
    (O : CAPPOracle (CState D R) (prsMembershipScore G) ε)
    (hKD : 2 * K ≤ D) (hε : natCast 4 * ε < 1) :
    (∀ k0 : Fin K, cappPrsDecider O (G k0) = true) ∧
    (prsAcceptCount (cappPrsDecider O) G : R) = natCast K ∧
    le ((natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ)
       (natCast 2 * natCast M) ∧
    le ((1 - natCast 4 * ε) * natCast M)
       ((natCast 3 - natCast 4 * ε) * prsRejectCount (cappPrsDecider O) E.φ) ∧
    le ((1 - natCast 4 * ε) * natCast K * natCast M)
       ((natCast 3 - natCast 4 * ε) * prsScaledAdvantage (cappPrsDecider O) G E.φ) ∧
    (4 * K ≤ D →
      le (natCast 2 * prsAcceptCount (R := R) (cappPrsDecider O) E.φ) (natCast M) ∧
      le (prsAcceptCount (R := R) (cappPrsDecider O) E.φ)
         (prsRejectCount (R := R) (cappPrsDecider O) E.φ) ∧
      le ((natCast K : R) * natCast M)
         (natCast 2 * prsScaledAdvantage (cappPrsDecider O) G E.φ)) ∧
    le (natCast K * natCast M * ((natCast D - natCast K) - natCast 2 * natCast D * ε))
       (natCast D * (natCast M * finSum (fun k : Fin K => O.estimate (G k)) -
                     natCast K * finSum (fun m : Fin M => O.estimate (E.φ m)))) := by
  have hyes : ∀ k0 : Fin K, cappPrsDecider O (G k0) = true := fun k0 => by
    rw [cappPrsDecider_eq_true_iff]
    have h1 := prsMembershipScore_ge_one_on_family G k0 (hG_unit k0)
    have hacc := (O.accurate_all (G k0)).1
    have hgt : natCast 3 < natCast 4 * O.estimate (G k0) := by
      rw [← sub_pos_iff, show natCast 4 * O.estimate (G k0) - natCast 3 =
          (1 - natCast 4 * ε) + natCast 4 * (prsMembershipScore G (G k0) - 1) +
            natCast 4 * ((O.estimate (G k0) - prsMembershipScore G (G k0)) - -ε) by poly_ring_r]
      exact add_pos_of_pos_of_nonneg_local
        (add_pos_of_pos_of_nonneg_local ((sub_pos_iff _ _).mpr hε)
          (mul_nonneg (natCast_nonneg 4) ((le_iff_sub_nonneg _ _).mp h1)))
        (mul_nonneg (natCast_nonneg 4) ((le_iff_sub_nonneg _ _).mp hacc))
    exact Or.inl hgt
  have hG_acc : (prsAcceptCount (cappPrsDecider O) G : R) = natCast K :=
    prsAcceptCount_eq_all_true (cappPrsDecider O) G hyes
  -- Universal Markov bound on `E`: `D * (3 - 4ε) * Acc(E) ≤ 4 * K * M`
  have h34_pos : (0 : R) < natCast 3 - natCast 4 * ε := by
    rw [show natCast 3 - natCast 4 * ε = natCast 2 + (1 - natCast 4 * ε) by poly_ring_r]
    exact add_pos (natCast_pos (by decide)) ((sub_pos_iff _ _).mpr hε)
  have hmarkov_pt : ∀ m : Fin M,
      le ((natCast 3 - natCast 4 * ε) * (if cappPrsDecider O (E.φ m) then (1 : R) else 0))
         (natCast 4 * prsMembershipScore G (E.φ m)) := fun m => by
    cases hdec : cappPrsDecider O (E.φ m) with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
        exact mul_nonneg (natCast_nonneg 4) (prsMembershipScore_nonneg G (E.φ m))
    | true =>
        simp only [↓reduceIte, mul_one]
        have hge := (cappPrsDecider_eq_true_iff O (E.φ m)).mp hdec
        have hhi := (O.accurate_all (E.φ m)).2
        rw [le_iff_sub_nonneg, show natCast 4 * prsMembershipScore G (E.φ m) -
            (natCast 3 - natCast 4 * ε) =
            (natCast 4 * O.estimate (E.φ m) - natCast 3) +
              natCast 4 * (ε - (O.estimate (E.φ m) - prsMembershipScore G (E.φ m))) by poly_ring_r]
        exact add_nonneg ((le_iff_sub_nonneg _ _).mp hge)
          (mul_nonneg (natCast_nonneg 4) ((le_iff_sub_nonneg _ _).mp hhi))
  have hmarkov_sum : le ((natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ)
      (natCast 4 * finSum (fun m : Fin M => prsMembershipScore G (E.φ m))) := by
    unfold prsAcceptCount
    rw [← finSum_mul_left, ← finSum_mul_left, le_iff_sub_nonneg, ← finSum_sub]
    exact finSum_nonneg (fun m => (le_iff_sub_nonneg _ _).mp (hmarkov_pt m))
  have hmarkov_D := mul_le_mul_of_nonneg_left_ord (natCast_nonneg D) hmarkov_sum
  rw [show natCast D * (natCast 4 * finSum (fun m : Fin M => prsMembershipScore G (E.φ m))) =
      natCast 4 * (natCast D * finSum (fun m : Fin M => prsMembershipScore G (E.φ m))) by poly_ring_r,
      prsMembershipScore_exact_mean_on_1design G hG_unit E] at hmarkov_D
  -- Specialize to `2 * K ≤ D` (`D = 2 * K + r` or `D = 0 ⟹ K = 0`)
  have hacc_2M : le ((natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ)
      (natCast 2 * natCast M) := by
    rcases Nat.eq_zero_or_pos D with rfl | hD_pos
    · -- When `D = 0`: if `M = 0`, both sides are `0`; if `M > 0`, `E.c1 * 0 = M` contradicts `M > 0`
      rcases Nat.eq_zero_or_pos M with rfl | hM_pos
      · unfold prsAcceptCount finSum; simp only [natCast_zero, mul_zero]; exact le_refl 0
      · have hc := E.c1_norm
        rw [natCast_zero, mul_zero] at hc
        exact absurd hc (ne_of_lt (natCast_pos hM_pos))
    · obtain ⟨r, hr⟩ : ∃ r, D = 2 * K + r := ⟨D - 2 * K, by omega⟩
      apply le_of_mul_le_mul_left_pos (natCast_pos hD_pos)
      refine le_trans hmarkov_D ?_
      rw [hr, natCast_add, natCast_mul, show (natCast 2 : R) * natCast K = natCast 2 * natCast K from rfl,
          le_iff_sub_nonneg,
          show (natCast 2 * natCast K + natCast r) * (natCast 2 * natCast M) -
               natCast 4 * (natCast K * natCast M) =
               natCast 2 * natCast r * natCast M by poly_ring_r]
      exact mul_nonneg (mul_nonneg (natCast_nonneg 2) (natCast_nonneg r)) (natCast_nonneg M)
  have hsum_AR := prsAcceptCount_add_rejectCount (R := R) (cappPrsDecider O) E.φ
  have hrej_bound : le ((1 - natCast 4 * ε) * natCast M)
      ((natCast 3 - natCast 4 * ε) * prsRejectCount (cappPrsDecider O) E.φ) := by
    rw [le_iff_sub_nonneg,
        show (natCast 3 - natCast 4 * ε) * prsRejectCount (cappPrsDecider O) E.φ -
             (1 - natCast 4 * ε) * natCast M =
             (natCast 3 - natCast 4 * ε) *
               ((prsAcceptCount (cappPrsDecider O) E.φ : R) +
                prsRejectCount (cappPrsDecider O) E.φ - natCast M) +
             (natCast 2 * natCast M -
              (natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ) by poly_ring_r,
        hsum_AR, sub_self, mul_zero, zero_add]
    exact (le_iff_sub_nonneg _ _).mp hacc_2M
  have hadv_bound : le ((1 - natCast 4 * ε) * natCast K * natCast M)
      ((natCast 3 - natCast 4 * ε) * prsScaledAdvantage (cappPrsDecider O) G E.φ) := by
    unfold prsScaledAdvantage
    rw [hG_acc, le_iff_sub_nonneg,
        show (natCast 3 - natCast 4 * ε) *
               (natCast M * natCast K - natCast K * prsAcceptCount (cappPrsDecider O) E.φ) -
             (1 - natCast 4 * ε) * natCast K * natCast M =
             natCast K * (natCast 2 * natCast M -
               (natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ) by poly_ring_r]
    exact mul_nonneg (natCast_nonneg K) ((le_iff_sub_nonneg _ _).mp hacc_2M)
  have hhalf_clause : 4 * K ≤ D →
      le (natCast 2 * prsAcceptCount (R := R) (cappPrsDecider O) E.φ) (natCast M) ∧
      le (prsAcceptCount (R := R) (cappPrsDecider O) E.φ)
         (prsRejectCount (R := R) (cappPrsDecider O) E.φ) ∧
      le ((natCast K : R) * natCast M)
         (natCast 2 * prsScaledAdvantage (cappPrsDecider O) G E.φ) := fun h4K => by
    have hacc_M : le ((natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ)
        (natCast M) := by
      rcases Nat.eq_zero_or_pos D with rfl | hD_pos
      · rcases Nat.eq_zero_or_pos M with rfl | hM_pos
        · unfold prsAcceptCount finSum; simp only [natCast_zero, mul_zero]; exact le_refl 0
        · have hc := E.c1_norm; rw [natCast_zero, mul_zero] at hc
          exact absurd hc (ne_of_lt (natCast_pos hM_pos))
      · obtain ⟨r, hr⟩ : ∃ r, D = 4 * K + r := ⟨D - 4 * K, by omega⟩
        apply le_of_mul_le_mul_left_pos (natCast_pos hD_pos)
        refine le_trans hmarkov_D ?_
        rw [hr, natCast_add, natCast_mul, le_iff_sub_nonneg,
            show (natCast 4 * natCast K + natCast r) * natCast M -
                 natCast 4 * (natCast K * natCast M) = natCast r * natCast M by poly_ring_r]
        exact mul_nonneg (natCast_nonneg r) (natCast_nonneg M)
    have hacc_nn : le (0 : R) (prsAcceptCount (cappPrsDecider O) E.φ) :=
      finSum_nonneg (fun m => by
        cases cappPrsDecider O (E.φ m)
        · exact le_refl 0
        · exact Or.inl zero_lt_one)
    have h2_le_34 : le (natCast 2 * prsAcceptCount (cappPrsDecider O) E.φ)
        ((natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ) := by
      rw [le_iff_sub_nonneg,
          show (natCast 3 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ -
               natCast 2 * prsAcceptCount (cappPrsDecider O) E.φ =
               (1 - natCast 4 * ε) * prsAcceptCount (cappPrsDecider O) E.φ by poly_ring_r]
      exact mul_nonneg (Or.inl ((sub_pos_iff _ _).mpr hε)) hacc_nn
    have h2acc_M : le (natCast 2 * prsAcceptCount (R := R) (cappPrsDecider O) E.φ) (natCast M) :=
      le_trans h2_le_34 hacc_M
    have hacc_le_rej : le (prsAcceptCount (R := R) (cappPrsDecider O) E.φ)
        (prsRejectCount (R := R) (cappPrsDecider O) E.φ) := by
      rw [le_iff_sub_nonneg,
          show prsRejectCount (cappPrsDecider O) E.φ - prsAcceptCount (cappPrsDecider O) E.φ =
               ((prsAcceptCount (cappPrsDecider O) E.φ : R) +
                prsRejectCount (cappPrsDecider O) E.φ - natCast M) +
               (natCast M - natCast 2 * prsAcceptCount (cappPrsDecider O) E.φ) by poly_ring_r,
          hsum_AR, sub_self, zero_add]
      exact (le_iff_sub_nonneg _ _).mp h2acc_M
    have hadv_half : le ((natCast K : R) * natCast M)
        (natCast 2 * prsScaledAdvantage (cappPrsDecider O) G E.φ) := by
      unfold prsScaledAdvantage
      rw [hG_acc, le_iff_sub_nonneg,
          show natCast 2 * (natCast M * natCast K -
                 natCast K * prsAcceptCount (cappPrsDecider O) E.φ) - natCast K * natCast M =
               natCast K * (natCast M - natCast 2 * prsAcceptCount (cappPrsDecider O) E.φ)
          by poly_ring_r]
      exact mul_nonneg (natCast_nonneg K) ((le_iff_sub_nonneg _ _).mp h2acc_M)
    exact ⟨h2acc_M, hacc_le_rej, hadv_half⟩
  exact ⟨hyes, hG_acc, hacc_2M, hrej_bound, hadv_bound, hhalf_clause,
         capp_prs_continuous_scaled_gap G hG_unit E O⟩
where
  add_pos_of_pos_of_nonneg_local {a b : R} (ha : 0 < a) (hb : le 0 b) : 0 < a + b := by
    rw [add_comm]; exact add_pos_of_nonneg_of_pos hb ha

end SchismBooleanDecider

/-- Concrete `DyadicQ` non-vacuity check for `capp_breaks_bounded_key_prs` (`D = 4, K = 1, M = 4`):
    1-key 2-qubit Bell family vs. 4-state computational-basis 1-design, exact `CAPPOracle` (`ε = 0`),
    accepting `1 / 1` of `G` and rejecting `3 / 4` (`≥ 1/2`) of the 1-design. -/
theorem dyadic_capp_breaks_prs_witness :
    let bellKey : Fin 1 → CState 4 DyadicQ :=
      fun _ idx => ComplexPair.ofReal (psiBell00 idx)
    let E4 := compBasis1Design (R := DyadicQ) 4
    let O_exact : CAPPOracle (CState 4 DyadicQ) (prsMembershipScore bellKey) 0 :=
      ⟨prsMembershipScore bellKey, fun φ => by rw [CommRingOps.sub_self]; exact absLe_refl_zero⟩
    prsAcceptCount (R := DyadicQ) (cappPrsDecider O_exact) bellKey = 1 ∧
    prsAcceptCount (R := DyadicQ) (cappPrsDecider O_exact) E4.φ = 0 ∧
    prsRejectCount (R := DyadicQ) (cappPrsDecider O_exact) E4.φ = CommRingOps.natCast 4 := by
  decide

end KretschmerSchism

/-! ### Part 4: Aaronson–Kuperberg Boolean-Oracle Synthesis (`openai/math` Family 283) -/

section AaronsonKuperbergOracleSynthesis

open CommRingOps ComplexPair LinearOrderedCommRing

/-! #### Constructive Finite Pigeonhole, Prefix-Free Cylinders, & Ladner Bitstring Coding -/

/-- `100%` Choice-free constructive pigeonhole principle `Fin A ↪ Fin B ⟹ A ≤ B`. -/
theorem fin_card_le_of_inj :
    ∀ {A B : Nat} (f : Fin A → Fin B), (∀ i j : Fin A, f i = f j → i = j) → A ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => (f 0).elim0
  | A + 1, B + 1, f, hinj => by
      let lastVal := f (Fin.last A)
      let g : Fin A → Fin B := fun i =>
        if h : (f i.castSucc).val = B then
          have hne : f (Fin.last A) ≠ f i.castSucc :=
            fun e => Fin.castSucc_ne_last i (hinj _ _ e.symm)
          have hlt : lastVal.val < B := by
            have := lastVal.isLt
            have hv : lastVal.val ≠ B := fun hv => hne (Fin.ext (hv.trans h.symm))
            omega
          ⟨lastVal.val, hlt⟩
        else
          ⟨(f i.castSucc).val, by have := (f i.castSucc).isLt; omega⟩
      have hginj : ∀ i j : Fin A, g i = g j → i = j := fun i j hij => by
        dsimp only [g] at hij
        by_cases hi : (f i.castSucc).val = B
        · by_cases hj : (f j.castSucc).val = B
          · exact Fin.castSucc_inj.mp (hinj _ _ (Fin.ext (hi.trans hj.symm)))
          · simp only [hi, hj, ↓reduceDIte] at hij
            have hv := congrArg (Fin.val (n := B)) hij
            exact absurd (hinj _ _ (Fin.ext hv)).symm (Fin.castSucc_ne_last j)
        · by_cases hj : (f j.castSucc).val = B
          · simp only [hi, hj, ↓reduceDIte] at hij
            have hv := congrArg (Fin.val (n := B)) hij
            exact absurd (hinj _ _ (Fin.ext hv)) (Fin.castSucc_ne_last i)
          · simp only [hi, hj, ↓reduceDIte] at hij
            have hv := congrArg (Fin.val (n := B)) hij
            exact Fin.castSucc_inj.mp (hinj _ _ (Fin.ext hv))
      exact Nat.succ_le_succ (fin_card_le_of_inj g hginj)

/-- Injectivity into `Q`-entry Boolean truth tables forces `N ≤ 2 ^ Q` (via `Syntax.basisIndex`). -/
theorem bool_table_card_le_two_pow {N Q : Nat} (O_for : Fin N → (Fin Q → Bool))
    (hinj : ∀ i j : Fin N, O_for i = O_for j → i = j) : N ≤ 2 ^ Q :=
  fin_card_le_of_inj (fun i => basisIndex (O_for i))
    (fun i j h => hinj i j (basisIndex_injective h))

/-- Constructive floor base-2 logarithm `⌊log₂ N⌋` (`natLog2Floor 0 = 0`, `natLog2Floor 1 = 0`). -/
def natLog2Floor (n : Nat) : Nat :=
  if n < 2 then 0 else 1 + natLog2Floor (n / 2)
termination_by n
decreasing_by omega

theorem two_pow_natLog2Floor_le : ∀ {n : Nat}, 1 ≤ n → 2 ^ natLog2Floor n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      unfold natLog2Floor
      by_cases hlt : n < 2
      · simp [hlt, hn]
      · simp only [hlt, ↓reduceIte]
        have hdiv : 1 ≤ n / 2 := by omega
        have hrec := ih (n / 2) (by omega) hdiv
        rw [Nat.pow_add, Nat.pow_one]
        have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        omega

theorem lt_two_pow_succ_natLog2Floor : ∀ n : Nat, n < 2 ^ (natLog2Floor n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold natLog2Floor
      by_cases hlt : n < 2
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hrec := ih (n / 2) (by omega)
        rw [show 1 + natLog2Floor (n / 2) + 1 = (natLog2Floor (n / 2) + 1) + 1 by omega,
            Nat.pow_succ]
        omega

/-- Boolean list prefix check `isBoolPrefix p₁ p₂ = true ↔ p₁ <+: p₂`. -/
def isBoolPrefix : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => (a == b) && isBoolPrefix xs ys

/-- Zero-pad/truncate a Boolean list `p` to a fixed `L`-bit table `Fin L → Bool`. -/
def padBoolListTo (L : Nat) (p : List Bool) : Fin L → Bool :=
  fun idx => p.getD idx.val false

private theorem isBoolPrefix_of_getD_eq :
    ∀ (p1 p2 : List Bool) (L : Nat),
      p1.length ≤ p2.length → p2.length ≤ L →
      (∀ k : Fin L, p1.getD k.val false = p2.getD k.val false) →
      isBoolPrefix p1 p2 = true
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, h12, _, _ => absurd h12 (by simp)
  | a :: xs, b :: ys, 0, _, h2L, _ => absurd h2L (by simp)
  | a :: xs, b :: ys, L + 1, h12, h2L, heq => by
      simp only [isBoolPrefix]
      have h0 := heq ⟨0, Nat.succ_pos L⟩
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
      subst h0
      simp only [beq_self_eq_true, Bool.true_and]
      exact isBoolPrefix_of_getD_eq xs ys L (by simp at h12; omega) (by simp at h2L; omega)
        (fun k => by
          have hk := heq k.succ
          simpa [List.getD, List.getElem?_cons_succ] using hk)

/-- **5-Line Constructive Kraft Cylinder Bound (`prefixFree_short_code_card_le`)**:
    Any pairwise prefix-incomparable family `short : Fin C → List Bool` of codewords of length
    `≤ L` injects into `Fin L → Bool` via `padBoolListTo L`, forcing `C ≤ 2 ^ L`. -/
theorem prefixFree_short_code_card_le {C L : Nat} (short : Fin C → List Bool)
    (hpf : ∀ a b : Fin C, a ≠ b → isBoolPrefix (short a) (short b) = false)
    (hlen : ∀ a : Fin C, (short a).length ≤ L) : C ≤ 2 ^ L := by
  refine bool_table_card_le_two_pow (fun a => padBoolListTo L (short a)) (fun a b heq => ?_)
  by_cases hab : a = b
  · exact hab
  · have hpt : ∀ k : Fin L, (short a).getD k.val false = (short b).getD k.val false :=
      fun k => congrFun heq k
    rcases Nat.le_total (short a).length (short b).length with hle | hge
    · have hp := isBoolPrefix_of_getD_eq (short a) (short b) L hle (hlen b) hpt
      rw [hpf a b hab] at hp; cases hp
    · have hp := isBoolPrefix_of_getD_eq (short b) (short a) L hge (hlen a) (fun k => (hpt k).symm)
      rw [hpf b a (Ne.symm hab)] at hp; cases hp

/-- Canonical Ladner bijection `List Bool → Nat` (`[] ↦ 0`, `0w ↦ 2·idx(w)+1`, `1w ↦ 2·idx(w)+2`). -/
def bitstringIndex : List Bool → Nat
  | [] => 0
  | false :: xs => 2 * bitstringIndex xs + 1
  | true :: xs => 2 * bitstringIndex xs + 2

theorem bitstringIndex_injective (p1 : List Bool) : ∀ (p2 : List Bool),
    bitstringIndex p1 = bitstringIndex p2 → p1 = p2 := by
  induction p1 with
  | nil =>
      intro p2 h; dsimp only [bitstringIndex] at h
      cases p2 with
      | nil => rfl
      | cons b ys => cases b <;> (dsimp only [bitstringIndex] at h; omega)
  | cons a xs ih =>
      intro p2 h
      cases p2 with
      | nil => cases a <;> (dsimp only [bitstringIndex] at h; omega)
      | cons b ys =>
          cases a <;> cases b <;> dsimp only [bitstringIndex] at h
          · rw [ih ys (by omega)]
          · omega
          · omega
          · rw [ih ys (by omega)]

theorem bitstringIndex_lt_two_pow : ∀ p : List Bool, bitstringIndex p + 1 < 2 ^ (p.length + 1)
  | [] => by decide
  | false :: xs => by
      have ih := bitstringIndex_lt_two_pow xs
      simp only [bitstringIndex, List.length_cons]
      rw [Nat.pow_succ]; omega
  | true :: xs => by
      have ih := bitstringIndex_lt_two_pow xs
      simp only [bitstringIndex, List.length_cons]
      rw [Nat.pow_succ]; omega

/-- Any injective family `short : Fin C → List Bool` of plain strings of length `< k` satisfies `C + 1 ≤ 2 ^ k`. -/
theorem plain_short_code_card_le {C k : Nat} (short : Fin C → List Bool)
    (hinj : ∀ a b : Fin C, short a = short b → a = b)
    (hlen : ∀ a : Fin C, (short a).length < k) : C + 1 ≤ 2 ^ k := by
  rcases C with _ | C'
  · exact Nat.one_le_two_pow
  · have hk_pos : 1 ≤ k := by have := hlen 0; omega
    have h2k : 2 ≤ 2 ^ k := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
      rw [Nat.pow_succ]; have := @Nat.one_le_two_pow r; omega
    have hbound : ∀ a : Fin (C' + 1), bitstringIndex (short a) < 2 ^ k - 1 := fun a => by
      have h1 := bitstringIndex_lt_two_pow (short a)
      have h2 : 2 ^ ((short a).length + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide) (hlen a)
      omega
    have hle := fin_card_le_of_inj (fun a : Fin (C' + 1) => ⟨bitstringIndex (short a), hbound a⟩)
      (fun a b h => hinj a b (bitstringIndex_injective _ _ (congrArg Fin.val h)))
    omega

/-- Constructive `Nat` count of `true` entries of `pred : Fin N → Bool`. -/
def oracleBoolCount : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, pred =>
      oracleBoolCount (fun i : Fin N => pred i.castSucc) +
        (if pred (Fin.last N) then 1 else 0)

theorem oracleBoolCount_add_neg : ∀ {N : Nat} (pred : Fin N → Bool),
    oracleBoolCount pred + oracleBoolCount (fun i => !pred i) = N
  | 0, _ => rfl
  | N + 1, pred => by
      simp only [oracleBoolCount]
      have ih := oracleBoolCount_add_neg (fun i : Fin N => pred i.castSucc)
      by_cases hlast : pred (Fin.last N) = true
      · simp [hlast]; omega
      · have hfls : pred (Fin.last N) = false := Bool.eq_false_iff.mpr hlast
        simp [hfls]; omega

theorem oracleBoolCount_const_true : ∀ N : Nat, oracleBoolCount (fun _ : Fin N => true) = N
  | 0 => rfl
  | N + 1 => by
      simp only [oracleBoolCount, ↓reduceIte]
      rw [oracleBoolCount_const_true N]

theorem oracleBoolCount_mono : ∀ {N : Nat} (p q : Fin N → Bool),
    (∀ i : Fin N, p i = true → q i = true) → oracleBoolCount p ≤ oracleBoolCount q
  | 0, _, _, _ => Nat.le_refl 0
  | N + 1, p, q, himp => by
      simp only [oracleBoolCount]
      have ih := oracleBoolCount_mono (fun i => p i.castSucc) (fun i => q i.castSucc)
        (fun i hp => himp i.castSucc hp)
      cases hp : p (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans ih (Nat.le_add_right _ _)
      · rw [himp (Fin.last N) hp]; simp only [↓reduceIte]; omega

/-- Constructive order-preserving embedding `Fin (oracleBoolCount pred) ↪ {i : Fin N // pred i = true}`. -/
def extractTrueFin : {N : Nat} → (pred : Fin N → Bool) →
    Fin (oracleBoolCount pred) → {i : Fin N // pred i = true}
  | 0, _, idx => idx.elim0
  | N + 1, pred, idx =>
      let initCnt := oracleBoolCount (fun i : Fin N => pred i.castSucc)
      if hlt : idx.val < initCnt then
        let sub := extractTrueFin (fun i : Fin N => pred i.castSucc) ⟨idx.val, hlt⟩
        ⟨sub.1.castSucc, sub.2⟩
      else
        have hlast : pred (Fin.last N) = true := by
          have hisLt := idx.isLt
          change idx.val < initCnt + (if pred (Fin.last N) = true then 1 else 0) at hisLt
          by_cases hp : pred (Fin.last N) = true
          · exact hp
          · simp [hp] at hisLt
            exact absurd hisLt hlt
        ⟨Fin.last N, hlast⟩

theorem extractTrueFin_injective : ∀ {N : Nat} (pred : Fin N → Bool)
    (a b : Fin (oracleBoolCount pred)),
    (extractTrueFin pred a).1 = (extractTrueFin pred b).1 → a = b
  | 0, _, a, _, _ => a.elim0
  | N + 1, pred, a, b, heq => by
      dsimp only [extractTrueFin] at heq
      by_cases ha : a.val < oracleBoolCount (fun i : Fin N => pred i.castSucc)
      · by_cases hb : b.val < oracleBoolCount (fun i : Fin N => pred i.castSucc)
        · simp only [ha, hb, ↓reduceDIte] at heq
          have hsub := extractTrueFin_injective (fun i : Fin N => pred i.castSucc)
            ⟨a.val, ha⟩ ⟨b.val, hb⟩ (Fin.castSucc_inj.mp heq)
          exact Fin.ext (congrArg (Fin.val (n := oracleBoolCount (fun i => pred i.castSucc))) hsub)
        · simp only [ha, hb, ↓reduceDIte] at heq
          exact absurd heq (Fin.castSucc_ne_last _)
      · by_cases hb : b.val < oracleBoolCount (fun i : Fin N => pred i.castSucc)
        · simp only [ha, hb, ↓reduceDIte] at heq
          exact absurd heq.symm (Fin.castSucc_ne_last _)
        · have ha_lt := a.isLt; have hb_lt := b.isLt
          change a.val < oracleBoolCount (fun i : Fin N => pred i.castSucc) +
            (if pred (Fin.last N) = true then 1 else 0) at ha_lt
          change b.val < oracleBoolCount (fun i : Fin N => pred i.castSucc) +
            (if pred (Fin.last N) = true then 1 else 0) at hb_lt
          by_cases hp : pred (Fin.last N) = true
          · simp only [hp, ↓reduceIte] at ha_lt hb_lt
            exact Fin.ext (by omega)
          · simp [hp] at ha_lt
            exact absurd ha_lt ha

/-! #### Main Aaronson–Kuperberg Oracle Separation & State-to-Oracle `Kt` Absorption Theorems -/

/-- **`separated_states_require_distinct_oracles` (`openai/math` Family 283 Core)**:
    Let `synthFromOracle : (Fin Q → Bool) → CState D R` be any fixed Boolean-oracle state
    synthesis map, and let `Close : R → CState D R → CState D R → Prop` satisfy the symmetric
    `2 * ε` triangle law (`Close ε u x ∧ Close ε u y ⟹ Close (2 * ε) x y`).
    If `ψ : Fin N → CState D R` is pairwise `(2 * ε)`-separated (`∀ i ≠ j, ¬ Close (2 * ε) (ψ i) (ψ j)`)
    and `O_for : Fin N → (Fin Q → Bool)` `ε`-approximates each `ψ i`
    (`∀ i, Close ε (synthFromOracle (O_for i)) (ψ i)`), then:
    1. `O_for` is **strictly injective** (`O_for i = O_for j → i = j`), and
    2. **`N ≤ 2 ^ Q`**. -/
theorem separated_states_require_distinct_oracles {D Q N : Nat}
    {R : Type} [CommRingOps R]
    (synthFromOracle : (Fin Q → Bool) → CState D R)
    (Close : R → CState D R → CState D R → Prop) (ε : R)
    (htri : ∀ u x y : CState D R, Close ε u x → Close ε u y → Close (natCast 2 * ε) x y)
    (ψ : Fin N → CState D R)
    (hsep : ∀ i j : Fin N, i ≠ j → ¬ Close (natCast 2 * ε) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, Close ε (synthFromOracle (O_for i)) (ψ i)) :
    (∀ i j : Fin N, O_for i = O_for j → i = j) ∧ N ≤ 2 ^ Q := by
  have hinj : ∀ i j : Fin N, O_for i = O_for j → i = j := fun i j heq => by
    by_cases hij : i = j
    · exact hij
    · have hi := happrox i
      have hj := happrox j
      rw [← heq] at hj
      exact absurd (htri (synthFromOracle (O_for i)) (ψ i) (ψ j) hi hj) (hsep i j hij)
  exact ⟨hinj, bool_table_card_le_two_pow O_for hinj⟩

/-- Concrete `L₁` complex amplitude proximity `∑_k (|re(u_k - v_k)| + |im(u_k - v_k)|) ≤ ε`. -/
def StateCloseL1 {D : Nat} {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]
    (ε : R) (u v : CState D R) : Prop :=
  le (finSum (fun k : Fin D => absR (u k - v k).re + absR (u k - v k).im)) ε

theorem StateCloseL1_triangle_two {D : Nat} {R : Type} [LinearOrderedCommRing R]
    [DecidableRel (α := R) (· < ·)] (ε : R) (u x y : CState D R)
    (hux : StateCloseL1 ε u x) (huy : StateCloseL1 ε u y) :
    StateCloseL1 (natCast 2 * ε) x y := by
  unfold StateCloseL1 at hux huy ⊢
  have hneg_abs : ∀ z : R, absR (-z) = absR z := fun z => by
    unfold absR
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hp : 0 < -z := (neg_pos_iff z).mpr hz
      simp [lt_asymm hz, hp]
    · simp [lt_irrefl, neg_zero]
    · have hn : ¬ (0 < -z) := lt_asymm ((neg_neg_iff z).mpr hz)
      simp [hz, hn, neg_neg]
  have hpt : ∀ k : Fin D, le (absR (x k - y k).re + absR (x k - y k).im)
      ((absR (u k - x k).re + absR (u k - x k).im) +
       (absR (u k - y k).re + absR (u k - y k).im)) := fun k => by
    have hre : le (absR (x k - y k).re) (absR (u k - x k).re + absR (u k - y k).re) := by
      rw [show (x k - y k).re = -(u k - x k).re + (u k - y k).re by simp; poly_ring_r,
          ← hneg_abs (u k - x k).re]
      exact absR_add_le _ _
    have him : le (absR (x k - y k).im) (absR (u k - x k).im + absR (u k - y k).im) := by
      rw [show (x k - y k).im = -(u k - x k).im + (u k - y k).im by simp; poly_ring_r,
          ← hneg_abs (u k - x k).im]
      exact absR_add_le _ _
    have hsum := add_le_add_ord hre him
    rwa [show (absR (u k - x k).re + absR (u k - y k).re) +
              (absR (u k - x k).im + absR (u k - y k).im) =
              (absR (u k - x k).re + absR (u k - x k).im) +
              (absR (u k - y k).re + absR (u k - y k).im) by poly_ring_r] at hsum
  have hsum_all : le (finSum (fun k : Fin D => absR (x k - y k).re + absR (x k - y k).im))
      (finSum (fun k : Fin D => absR (u k - x k).re + absR (u k - x k).im) +
       finSum (fun k : Fin D => absR (u k - y k).re + absR (u k - y k).im)) := by
    rw [← finSum_add, le_iff_sub_nonneg, ← finSum_sub]
    exact finSum_nonneg (fun k => (le_iff_sub_nonneg _ _).mp (hpt k))
  refine le_trans hsum_all ?_
  rw [show natCast 2 * ε = ε + ε by poly_ring_r]
  exact add_le_add_ord hux huy

/-- **Phase-Invariant Projective Fidelity Specialization (`separated_states_require_distinct_oracles_fidelity`)**:
    If `ψ : Fin N → CState D R` are unit states with pairwise squared-overlap `< 1 - 4δ`
    (`¬ HasFidelityAtLeast (1 - 4δ) (ψ i) (ψ j)` for `i ≠ j`), and `synthFromOracle (O_for i)`
    are unit states achieving `HasFidelityAtLeast (1 - δ) (synthFromOracle (O_for i)) (ψ i)`,
    then `O_for` is strictly injective and `N ≤ 2 ^ Q`. -/
theorem separated_states_require_distinct_oracles_fidelity {D Q N : Nat}
    {R : Type} [LinearOrderedCommRing R]
    (synthFromOracle : (Fin Q → Bool) → CState D R) (δ : R)
    (hS_unit : ∀ O : Fin Q → Bool, cNormSq (synthFromOracle O) = 1)
    (ψ : Fin N → CState D R) (hψ_unit : ∀ i : Fin N, cNormSq (ψ i) = 1)
    (hsep : ∀ i j : Fin N, i ≠ j → ¬ HasFidelityAtLeast (1 - natCast 4 * δ) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, HasFidelityAtLeast (1 - δ) (synthFromOracle (O_for i)) (ψ i)) :
    (∀ i j : Fin N, O_for i = O_for j → i = j) ∧ N ≤ 2 ^ Q := by
  have hinj : ∀ i j : Fin N, O_for i = O_for j → i = j := fun i j heq => by
    by_cases hij : i = j
    · exact hij
    · have hi := happrox i
      have hj := happrox j
      rw [← heq] at hj
      have hi_symm := (HasFidelityAtLeast_symm (1 - δ) _ _).mp hi
      have htri := fidelity_loss_triangle_bound (hψ_unit i) (hS_unit (O_for i)) (hψ_unit j)
      unfold HasFidelityAtLeast at hi_symm hj
      have l1 : le (1 - normSq (cInner (ψ i) (synthFromOracle (O_for i)))) δ := by
        rw [le_iff_sub_nonneg, show δ - (1 - normSq (cInner (ψ i) (synthFromOracle (O_for i)))) =
            normSq (cInner (ψ i) (synthFromOracle (O_for i))) - (1 - δ) by poly_ring_r]
        exact (le_iff_sub_nonneg _ _).mp hi_symm
      have l2 : le (1 - normSq (cInner (synthFromOracle (O_for i)) (ψ j))) δ := by
        rw [le_iff_sub_nonneg, show δ - (1 - normSq (cInner (synthFromOracle (O_for i)) (ψ j))) =
            normSq (cInner (synthFromOracle (O_for i)) (ψ j)) - (1 - δ) by poly_ring_r]
        exact (le_iff_sub_nonneg _ _).mp hj
      have hbd := le_trans htri (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) (add_le_add_ord l1 l2))
      have hfid : HasFidelityAtLeast (1 - natCast 4 * δ) (ψ i) (ψ j) := by
        unfold HasFidelityAtLeast
        rw [le_iff_sub_nonneg, show normSq (cInner (ψ i) (ψ j)) - (1 - natCast 4 * δ) =
            natCast 2 * (δ + δ) - (1 - normSq (cInner (ψ i) (ψ j))) by poly_ring_r]
        exact (le_iff_sub_nonneg _ _).mp hbd
      exact absurd hfid (hsep i j hij)
  exact ⟨hinj, bool_table_card_le_two_pow O_for hinj⟩

/-- **Prefix-Free Classical Description Length Lower Bound (`aaronson_kuperberg_prefixFree_incompressibility`)**:
    Under the hypotheses of `separated_states_require_distinct_oracles` with `1 ≤ N`, for any
    prefix-free classical decoder `decode : List Bool → Option (Fin Q → Bool)` and program
    assignment `progOf : Fin N → List Bool` (`decode (progOf i) = some (O_for i)` and pairwise
    prefix-incomparable), **at least half** of the `N` oracle tables require prefix-free
    classical description length `≥ ⌊log₂ N⌋` (and a fortiori `≥ ⌊log₂ N⌋ - 1`). -/
theorem aaronson_kuperberg_prefixFree_incompressibility {D Q N : Nat}
    {R : Type} [CommRingOps R]
    (hN : 1 ≤ N)
    (synthFromOracle : (Fin Q → Bool) → CState D R)
    (Close : R → CState D R → CState D R → Prop) (ε : R)
    (htri : ∀ u x y : CState D R, Close ε u x → Close ε u y → Close (natCast 2 * ε) x y)
    (ψ : Fin N → CState D R)
    (hsep : ∀ i j : Fin N, i ≠ j → ¬ Close (natCast 2 * ε) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, Close ε (synthFromOracle (O_for i)) (ψ i))
    (decode : List Bool → Option (Fin Q → Bool))
    (progOf : Fin N → List Bool)
    (hdec : ∀ i : Fin N, decode (progOf i) = some (O_for i))
    (hpf : ∀ a b : Fin N, progOf a ≠ progOf b → isBoolPrefix (progOf a) (progOf b) = false) :
    N ≤ 2 * oracleBoolCount (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) ∧
    N ≤ 2 * oracleBoolCount (fun i : Fin N => decide (natLog2Floor N - 1 ≤ (progOf i).length)) := by
  have ⟨hinj_O, _⟩ := separated_states_require_distinct_oracles synthFromOracle Close ε htri ψ hsep O_for happrox
  have hinj_prog : ∀ i j : Fin N, progOf i = progOf j → i = j := fun i j hp => by
    have hd : some (O_for i) = some (O_for j) := by rw [← hdec i, ← hdec j, hp]
    exact hinj_O i j (Option.some.inj hd)
  have hpart : oracleBoolCount (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) +
      oracleBoolCount (fun i : Fin N => !decide (natLog2Floor N ≤ (progOf i).length)) = N :=
    oracleBoolCount_add_neg _
  have h2_short : 2 * oracleBoolCount
      (fun i : Fin N => !decide (natLog2Floor N ≤ (progOf i).length)) ≤ N := by
    rcases Nat.eq_zero_or_pos (natLog2Floor N) with hm0 | hm_pos
    · have hall : oracleBoolCount
          (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) = N := by
        rw [show (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) =
            (fun _ : Fin N => true) by funext i; rw [hm0]; simp]
        exact oracleBoolCount_const_true N
      omega
    · let shortPred : Fin N → Bool :=
        fun i => !decide (natLog2Floor N ≤ (progOf i).length)
      let emb := extractTrueFin shortPred
      let shortCode : Fin (oracleBoolCount shortPred) → List Bool := fun u => progOf (emb u).1
      have hsc_pf : ∀ u v : Fin (oracleBoolCount shortPred), u ≠ v →
          isBoolPrefix (shortCode u) (shortCode v) = false := fun u v huv => by
        refine hpf (emb u).1 (emb v).1 (fun heq => huv ?_)
        exact extractTrueFin_injective shortPred u v (hinj_prog _ _ heq)
      have hsc_len : ∀ u : Fin (oracleBoolCount shortPred),
          (shortCode u).length ≤ natLog2Floor N - 1 := fun u => by
        have hu := (emb u).2
        dsimp only [shortPred] at hu
        have hlt : ¬ (natLog2Floor N ≤ (progOf (emb u).1).length) := by
          intro hge; rw [decide_eq_true hge] at hu; cases hu
        dsimp only [shortCode]; omega
      have hcard : oracleBoolCount (fun i : Fin N => !decide (natLog2Floor N ≤ (progOf i).length)) ≤
          2 ^ (natLog2Floor N - 1) := prefixFree_short_code_card_le shortCode hsc_pf hsc_len
      have h2m : 2 ^ natLog2Floor N ≤ N := two_pow_natLog2Floor_le hN
      have hpow : 2 * 2 ^ (natLog2Floor N - 1) = 2 ^ natLog2Floor N := by
        obtain ⟨r, hr⟩ : ∃ r, natLog2Floor N = r + 1 := ⟨natLog2Floor N - 1, by omega⟩
        rw [hr, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
      omega
  have hlong_ge : N ≤ 2 * oracleBoolCount
      (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) := by omega
  have hmono : oracleBoolCount (fun i : Fin N => decide (natLog2Floor N ≤ (progOf i).length)) ≤
      oracleBoolCount (fun i : Fin N => decide (natLog2Floor N - 1 ≤ (progOf i).length)) :=
    oracleBoolCount_mono _ _ (fun i hi => by
      have hge := of_decide_eq_true hi
      exact decide_eq_true (by omega))
  exact ⟨hlong_ge, by omega⟩

/-- **Plain (Non-Prefix-Free) Classical Description Length Lower Bound (`aaronson_kuperberg_plain_incompressibility`)**:
    Even WITHOUT prefix-freeness, for any classical decoder `decode : List Bool → Option (Fin Q → Bool)`
    and `progOf : Fin N → List Bool` (`decode (progOf i) = some (O_for i)`), at least half of the
    `N` oracle tables (`N ≤ 2 * count`, and strictly `N + 2 ≤ 2 * count` for `N ≥ 2`) require
    plain classical description length `≥ ⌊log₂ N⌋ - 1`. -/
theorem aaronson_kuperberg_plain_incompressibility {D Q N : Nat}
    {R : Type} [CommRingOps R]
    (hN : 1 ≤ N)
    (synthFromOracle : (Fin Q → Bool) → CState D R)
    (Close : R → CState D R → CState D R → Prop) (ε : R)
    (htri : ∀ u x y : CState D R, Close ε u x → Close ε u y → Close (natCast 2 * ε) x y)
    (ψ : Fin N → CState D R)
    (hsep : ∀ i j : Fin N, i ≠ j → ¬ Close (natCast 2 * ε) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, Close ε (synthFromOracle (O_for i)) (ψ i))
    (decode : List Bool → Option (Fin Q → Bool))
    (progOf : Fin N → List Bool)
    (hdec : ∀ i : Fin N, decode (progOf i) = some (O_for i)) :
    N ≤ 2 * oracleBoolCount (fun i : Fin N => decide (natLog2Floor N - 1 ≤ (progOf i).length)) ∧
    (2 ≤ N → N + 2 ≤ 2 * oracleBoolCount
      (fun i : Fin N => decide (natLog2Floor N - 1 ≤ (progOf i).length))) := by
  have ⟨hinj_O, _⟩ := separated_states_require_distinct_oracles synthFromOracle Close ε htri ψ hsep O_for happrox
  have hinj_prog : ∀ i j : Fin N, progOf i = progOf j → i = j := fun i j hp => by
    have hd : some (O_for i) = some (O_for j) := by rw [← hdec i, ← hdec j, hp]
    exact hinj_O i j (Option.some.inj hd)
  have hpart : oracleBoolCount
      (fun i : Fin N => decide (natLog2Floor N - 1 ≤ (progOf i).length)) +
      oracleBoolCount (fun i : Fin N => !decide (natLog2Floor N - 1 ≤ (progOf i).length)) = N :=
    oracleBoolCount_add_neg _
  rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hN2
  · have hm0 : natLog2Floor 1 - 1 = 0 := by unfold natLog2Floor; simp
    have h1 : oracleBoolCount
        (fun i : Fin 1 => decide (natLog2Floor 1 - 1 ≤ (progOf i).length)) = 1 := by
      rw [show (fun i : Fin 1 => decide (natLog2Floor 1 - 1 ≤ (progOf i).length)) =
          (fun _ : Fin 1 => true) by funext i; rw [hm0]; simp]
      exact oracleBoolCount_const_true 1
    exact ⟨by omega, fun h => absurd h (by decide)⟩
  · have hm_pos : 1 ≤ natLog2Floor N := by
      rcases Nat.eq_zero_or_pos (natLog2Floor N) with hm0 | hp
      · have hlt := lt_two_pow_succ_natLog2Floor N
        rw [hm0] at hlt; omega
      · exact hp
    let shortPred : Fin N → Bool :=
      fun i => !decide (natLog2Floor N - 1 ≤ (progOf i).length)
    let emb := extractTrueFin shortPred
    let shortCode : Fin (oracleBoolCount shortPred) → List Bool := fun u => progOf (emb u).1
    have hsc_inj : ∀ u v : Fin (oracleBoolCount shortPred), shortCode u = shortCode v → u = v :=
      fun u v heq => extractTrueFin_injective shortPred u v (hinj_prog _ _ heq)
    have hsc_len : ∀ u : Fin (oracleBoolCount shortPred),
        (shortCode u).length < natLog2Floor N - 1 := fun u => by
      have hu := (emb u).2
      dsimp only [shortPred] at hu
      have hlt : ¬ (natLog2Floor N - 1 ≤ (progOf (emb u).1).length) := by
        intro hge; rw [decide_eq_true hge] at hu; cases hu
      dsimp only [shortCode]; omega
    have hcard : oracleBoolCount
        (fun i : Fin N => !decide (natLog2Floor N - 1 ≤ (progOf i).length)) + 1 ≤
        2 ^ (natLog2Floor N - 1) := plain_short_code_card_le shortCode hsc_inj hsc_len
    have h2m : 2 ^ natLog2Floor N ≤ N := two_pow_natLog2Floor_le hN
    have hpow : 2 * 2 ^ (natLog2Floor N - 1) = 2 ^ natLog2Floor N := by
      obtain ⟨r, hr⟩ : ∃ r, natLog2Floor N = r + 1 := ⟨natLog2Floor N - 1, by omega⟩
      rw [hr, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    exact ⟨by omega, fun _ => by omega⟩

end AaronsonKuperbergOracleSynthesis

end PvPCore
