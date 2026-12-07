/-
  PvPCore/QuantumNaturalProofs.lean
  Quantum Natural Proofs Barrier (Li & Parham, arXiv:2610.06826), Archimedean Lipschitz
  Stabilizer-Magic Trap, and Bruhat–Tits 2-Adic (`sde`) Evasion on `O(3, Z[1/sqrt(2)])`.

  1. Abstract Unitary & State Natural Promise Properties (`arXiv:2610.06826` Defs. 2.2 & 7.1,
     Thm. 2.1, Prop. 7.1, & Prop. 7.2):
     - Finite-keyed ensembles `KeyedFamily K X := Fin K → X` and empirical acceptance counts
       `acceptCount`.
     - Promise properties `(P_yes, P_no)` (`DisjointPromise`, `IsGaugeInvariant`), rational
       ensemble largeness (`IsLargeOnEnsemble`, `HasYesWitnessesOnEnsemble`), finite-precision
       `trunc`-constructivity with `ε`-ball robustness (`IsConstructiveOnTrunc`), and `ε`-usefulness
       (`IsUsefulAgainst`).
     - `unitary_natural_proofs_barrier` (Prop. 7.1 & Thm. 2.1): zero acceptance on `C`, exact
       cross-multiplied distinguishing advantage `K * M_yes`, and refutation of `δ`-pseudorandom
       finite-precision matrix/amplitude descriptions (`IsTruncPRSecure`) when `M * δ < M_yes`.
     - Specializations to pure-state amplitude lists (`state_pral_natural_proofs_barrier`),
       fixed-magic-rung Clifford+magic circuits (`magic_rung_natural_barrier`), and the two-step
       relaxed-net unitary synthesis decomposition (`relaxed_net_two_step_lInf_bound`, Prop. 7.2).

  2. Archimedean Lipschitz Stability Traps Degree-4 Stabilizer Magic / Entanglement Witnesses:
     - Constructive `absLe` product & finite-sum calculus over any `LinearOrderedCommRing R`,
       proving `ortho_entries_bounded_by_one` (`|U_{i,j}| ≤ 1` for every orthogonal matrix `U`).
     - Entrywise `ℓ_∞` proximity `lInfClose`, `ipr4Sum` (`= motifM4`), `sq_diff_lipschitz_bound`,
       `pow4_diff_lipschitz_bound`, and `ipr4Sum_lipschitz_on_bounded` (`|ipr4Sum U - ipr4Sum V| ≤ 4 D² ε`).
     - `ipr4_threshold_is_constructive_on_trunc` & `ipr4_threshold_trapped_by_natural_barrier`:
       any `ipr4Sum` / `deficitM4` threshold test with promise gap `> 8 D² ε` is automatically
       `trunc`-constructive and therefore trapped by `unitary_natural_proofs_barrier`.

  3. Bruhat–Tits 2-Adic Fuel Gauge `sde` vs. Archimedean Metric Density and Exact-NO Quantization
     (`O(2)` vs. `O(3)`):
     - Quotient-lifted valuation `sdeQ : DyadicQ → Nat` and matrix gauge `maxEntrySde`.
     - `dyadic_O2_sde_bounded_by_one`: `O(2, DyadicQ)` has `maxEntrySde U ≤ 1` everywhere.
     - `rot3Dyadic` (`H_{01} · H_{12} ∈ SO(3, DyadicQ)`): Cayley–Hamilton law
       `2 M³ + M² - M - 2 I₃ = 0`, Chebyshev trace parity `sdeQ (matTrace (rot3Pow k)) = 2 * k`,
       `rot3Pow_orthogonal`, `rot3Pow_sde_strict_growth` (`maxEntrySde (rot3Pow k) = 2 * k`),
       `rot3Pow_injective`, and `unbounded_sde_on_O3_dyadic` (plus 2-qubit `O(4, DyadicQ)` lift).
     - `dyadic_identity_perturbation_unbounded_sde`, computable `τ`-bit floor rounder `roundDyadic`,
       `sde_not_tau_invariant_on_O3`, and constructive Dirichlet pigeonhole `evasionWitnessO3`:
       `O(3, Z[1/sqrt(2)])` accumulates at `I_3` in `ℓ_∞` with arbitrarily high `sde`.
     - Candid separation between complexity-theoretic natural-proofs barriers and Diophantine
       finite-precision indistinguishability: whereas `unitary_natural_proofs_barrier` (Part 1) is
       a complexity-theoretic counting barrier against `P/poly`-style admissible PRU/PRAL
       distinguishers, the `O(3, DyadicQ)` `sde` theorems prove an information-theoretic /
       Diophantine finite-precision quantization indistinguishability (collision under `τ`-bit
       truncation against arbitrary classifiers `D`, independent of circuit size).
       Specifically, `sde_evades_unitary_natural_proofs_on_O3` refutes `IsConstructiveOnTrunc`
       (where `rejects_close_no` imposes `2^{-τ}`-ball rejection around `P_no`), while
       `sde_evades_exact_no_quantized_classifiers_on_O3` and its unconditional instantiation
       `sde_evades_exact_no_on_quantizeO3AtPrecision` on the concrete `τ`-bit midpoint-rounded
       fixed-point ADC `quantizeO3AtPrecision` drop `rejects_close_no` completely and refute
       `IsExactConstructiveOnTrunc` via bit-for-bit quantization collision `trunc U = trunc I_3`
       for arbitrary `D`.

  All proofs in this module are 100% constructive (`Classical.choice`-free) with zero `sorryAx`.
-/

import PvPCore.PositivMonotone
import PvPCore.Syntax
import PvPCore.MetaCAPP

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ### Part 1: Unitary & State Natural Promise Properties (`arXiv:2610.06826`) -/

section AbstractNaturalProofs

/-- Finite-keyed family of `K` objects in `X` (circuits, unitaries, or pure state vectors). -/
abbrev KeyedFamily (K : Nat) (X : Type) := Fin K → X

/-- Empirical count of keys in `E : KeyedFamily M X` accepted by a Boolean decider `D : X → Bool`. -/
def acceptCount {X : Type} {M : Nat} (D : X → Bool) (E : KeyedFamily M X) : Nat :=
  finSum (fun i : Fin M => if D (E i) then 1 else 0)

theorem acceptCount_le_card {X : Type} {M : Nat} (D : X → Bool) (E : KeyedFamily M X) :
    acceptCount D E ≤ M := by
  calc acceptCount D E
      ≤ finSum (fun _ : Fin M => (1 : Nat)) :=
        finSum_nat_le (fun i => by cases D (E i) <;> decide)
    _ = M := by rw [finSum_nat_const, Nat.mul_one]

theorem acceptCount_eq_zero_of_forall_false {X : Type} {M : Nat}
    (D : X → Bool) (E : KeyedFamily M X) (h : ∀ i : Fin M, D (E i) = false) :
    acceptCount D E = 0 := by
  unfold acceptCount
  rw [finSum_nat_congr (g := fun _ => 0) (fun i => by rw [h i]; rfl)]
  exact finSum_nat_zero

theorem acceptCount_eq_card_of_forall_true {X : Type} {M : Nat}
    (D : X → Bool) (E : KeyedFamily M X) (h : ∀ i : Fin M, D (E i) = true) :
    acceptCount D E = M := by
  unfold acceptCount
  rw [finSum_nat_congr (g := fun _ => 1) (fun i => by rw [h i]; rfl),
      finSum_nat_const, Nat.mul_one]

theorem acceptCount_mono {X : Type} {M : Nat}
    (D1 D2 : X → Bool) (E : KeyedFamily M X)
    (h : ∀ i : Fin M, D1 (E i) = true → D2 (E i) = true) :
    acceptCount D1 E ≤ acceptCount D2 E := by
  apply finSum_nat_le
  intro i
  cases h1 : D1 (E i) with
  | false => exact Nat.zero_le _
  | true =>
      rw [h i h1]
      exact Nat.le_refl 1

theorem acceptCount_comp {X Desc : Type} {M : Nat}
    (D : Desc → Bool) (trunc : X → Desc) (E : KeyedFamily M X) :
    acceptCount (fun x => D (trunc x)) E = acceptCount D (fun i => trunc (E i)) := rfl

theorem acceptCount_add_neg {X : Type} {M : Nat} (D : X → Bool) (E : KeyedFamily M X) :
    acceptCount D E + acceptCount (fun x => !(D x)) E = M := by
  unfold acceptCount
  rw [← finSum_nat_add]
  calc finSum (fun i : Fin M => (if D (E i) then 1 else 0) + (if !(D (E i)) then 1 else 0))
      = finSum (fun _ : Fin M => 1) :=
        finSum_nat_congr (fun i => by cases D (E i) <;> rfl)
    _ = M := by rw [finSum_nat_const, Nat.mul_one]

/-- Disjointness of a promise property `(P_yes, P_no)` on `X`. -/
def DisjointPromise {X : Type} (P_yes P_no : X → Prop) : Prop :=
  ∀ x : X, P_yes x → P_no x → False

/-- Invariance of a property `P : X → Prop` under a global-phase / symmetry action `act`. -/
def IsGaugeInvariant {Phase X : Type} (act : Phase → X → X) (P : X → Prop) : Prop :=
  ∀ (φ : Phase) (x : X), P x → P (act φ x)

/-- Rational density largeness (`acceptCount D HaarProxy / M ≥ num / denom`) on a reference
    ensemble `HaarProxy : KeyedFamily M X`, cleared of denominators. -/
def IsLargeOnEnsemble {X : Type} {M : Nat}
    (D : X → Bool) (HaarProxy : KeyedFamily M X) (num denom : Nat) : Prop :=
  num * M ≤ acceptCount D HaarProxy * denom

/-- Constructive YES-set witness indicator certifying that at least `M_yes` elements of `E`
    belong to `P_yes` (avoiding `Classical.propDecidable` on `P_yes`). -/
def HasYesWitnessesOnEnsemble {X : Type} {M : Nat}
    (P_yes : X → Prop) (E : KeyedFamily M X) (isYes : Fin M → Bool) (M_yes : Nat) : Prop :=
  (∀ i : Fin M, isYes i = true → P_yes (E i)) ∧
  M_yes ≤ finSum (fun i : Fin M => if isYes i then 1 else 0)

/-- **`IsConstructiveOnTrunc` (`arXiv:2610.06826` Def. 2.2(1) & Def. 7.1(1) + `ε`-robustness)**:
    A classical decider `D : Desc → Bool` inspects only the finite-precision rounded description
    `trunc U`, accepts every `U` in `P_yes`, and rejects every `U` that is `ε`-close (`Close ε U V`)
    to a NO-instance `V` (`P_no V`). -/
structure IsConstructiveOnTrunc {X Desc R : Type}
    (Close : R → X → X → Prop) (ε : R)
    (P_yes P_no : X → Prop) (trunc : X → Desc) (D : Desc → Bool) : Prop where
  accepts_yes : ∀ U : X, P_yes U → D (trunc U) = true
  rejects_close_no : ∀ U V : X, Close ε U V → P_no V → D (trunc U) = false

/-- **`IsExactConstructiveOnTrunc` (Standard Exact-NO Truncated Constructivity)**:
    A decider `D : Desc → Bool` inspects only the finite-precision presentation `trunc U`,
    accepts every `U` in `P_yes`, and rejects every exact NO-instance `V` in `P_no`, with zero
    `Close ε` neighborhood-robustness requirement around `P_no`. -/
structure IsExactConstructiveOnTrunc {X Desc : Type}
    (P_yes P_no : X → Prop) (trunc : X → Desc) (D : Desc → Bool) : Prop where
  accepts_yes : ∀ U : X, P_yes U → D (trunc U) = true
  rejects_exact_no : ∀ V : X, P_no V → D (trunc V) = false

/-- Forgetful projection from `ε`-neighborhood-robust constructivity to exact-NO constructivity
    whenever `Close ε` is reflexive. -/
theorem IsConstructiveOnTrunc.toExact {X Desc R : Type}
    {Close : R → X → X → Prop} {ε : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    (hrefl : ∀ x : X, Close ε x x)
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D) :
    IsExactConstructiveOnTrunc P_yes P_no trunc D :=
  ⟨hc.accepts_yes, fun V hV => hc.rejects_close_no V V (hrefl V) hV⟩

/-- Margin-widening constructor: if `D ∘ trunc` accepts `P_yes` and rejects an outer NO-set
    `P_no_outer` that absorbs `ε`-perturbations of `P_no`, then `D` is `IsConstructiveOnTrunc`. -/
theorem isConstructiveOnTrunc_of_margin {X Desc R : Type}
    {Close : R → X → X → Prop} {ε : R}
    {P_yes P_no P_no_outer : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    (hyes : ∀ U : X, P_yes U → D (trunc U) = true)
    (hno_outer : ∀ U : X, P_no_outer U → D (trunc U) = false)
    (hmargin : ∀ U V : X, Close ε U V → P_no V → P_no_outer U) :
    IsConstructiveOnTrunc Close ε P_yes P_no trunc D :=
  ⟨hyes, fun U V hcl hno => hno_outer U (hmargin U V hcl hno)⟩

/-- Reflexive `Close ε` plus `IsConstructiveOnTrunc` forces `DisjointPromise P_yes P_no`. -/
theorem disjoint_of_constructive_refl {X Desc R : Type}
    {Close : R → X → X → Prop} {ε : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    (hrefl : ∀ x : X, Close ε x x)
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D) :
    DisjointPromise P_yes P_no := by
  intro x hy hn
  have ht := hc.accepts_yes x hy
  have hf := hc.rejects_close_no x x (hrefl x) hn
  rw [ht] at hf
  cases hf

theorem acceptCount_ge_of_yes_witnesses {X Desc R : Type} {M M_yes : Nat}
    {Close : R → X → X → Prop} {ε : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    {E : KeyedFamily M X} {isYes : Fin M → Bool}
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D)
    (hw : HasYesWitnessesOnEnsemble P_yes E isYes M_yes) :
    M_yes ≤ acceptCount (fun x => D (trunc x)) E := by
  refine Nat.le_trans hw.2 (finSum_nat_le (fun i => ?_))
  cases hy : isYes i with
  | false => exact Nat.zero_le _
  | true =>
      simp only [hc.accepts_yes (E i) (hw.1 i hy)]
      exact Nat.le_refl 1

/-- **`IsUsefulAgainst` (`arXiv:2610.06826` Def. 2.2(3) & Def. 7.1)**:
    Every member `C k` of a keyed family `C : KeyedFamily K X` is `ε`-close to some `V` in `P_no`
    (equivalently, when `Close 0` is equality, every `ε`-approximable target of `C` lies in `P_no`). -/
def IsUsefulAgainst {X R : Type} {K : Nat}
    (Close : R → X → X → Prop) (ε : R) (P_no : X → Prop) (C : KeyedFamily K X) : Prop :=
  ∀ k : Fin K, ∃ V : X, Close ε (C k) V ∧ P_no V

/-- **`IsTruncPRSecure` (`arXiv:2610.06826` Def. 2.3 PRAL & Def. 7.2 PR Matrix Descriptions)**:
    A keyed family `C : KeyedFamily K X` is `δ`-pseudorandom against admissible classical
    `Desc`-distinguishers `Adm : (Desc → Bool) → Prop` relative to reference ensemble
    `E : KeyedFamily M X` if every `A` satisfying `Adm A` has cross-multiplied acceptance
    discrepancy at most `K * M * δ` in `R`. -/
def IsTruncPRSecure {X Desc R : Type} [LinearOrderedCommRing R] {K M : Nat}
    (Adm : (Desc → Bool) → Prop) (trunc : X → Desc)
    (E : KeyedFamily M X) (C : KeyedFamily K X) (δ : R) : Prop :=
  ∀ A : Desc → Bool, Adm A →
    absLe
      (natCast K * natCast (acceptCount (fun x => A (trunc x)) E) -
       natCast M * natCast (acceptCount (fun x => A (trunc x)) C))
      (natCast K * natCast M * δ)

/-- **`unitary_natural_proofs_barrier` (`arXiv:2610.06826`, Proposition 7.1 & Theorem 2.1)**:
    Suppose `(P_yes, P_no)` has a `trunc`-constructive decider `D` (`IsConstructiveOnTrunc`) that
    is `ε`-useful against a keyed family `C : KeyedFamily K X` (`IsUsefulAgainst`), and `D ∘ trunc`
    accepts `M_yes` out of `M` reference elements in `E` (or at least `M_yes`). Then:
    1. `D ∘ trunc` accepts **0 out of `K`** elements of `C` (`acceptCount (D ∘ trunc) C = 0`),
    2. When `acceptCount (D ∘ trunc) E = M_yes`, the exact integer distinguishing discrepancy is
       `|(K : Int) * acceptCount_E - (M : Int) * acceptCount_C| = K * M_yes`,
    3. Whenever `M_yes ≤ acceptCount (D ∘ trunc) E`, `0 < K`, `Adm D`, and `M * δ < M_yes` in `R`,
       `C` **cannot** be `δ`-pseudorandom on `trunc`-descriptions (`¬ IsTruncPRSecure Adm trunc E C δ`). -/
theorem unitary_natural_proofs_barrier {X Desc R : Type} [LinearOrderedCommRing R]
    {K M : Nat} {Close : R → X → X → Prop} {ε : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    (E : KeyedFamily M X) (C : KeyedFamily K X)
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D)
    (hu : IsUsefulAgainst Close ε P_no C) :
    acceptCount (fun x => D (trunc x)) C = 0 ∧
    (∀ M_yes : Nat, acceptCount (fun x => D (trunc x)) E = M_yes →
      ((K : Int) * (acceptCount (fun x => D (trunc x)) E : Int) -
       (M : Int) * (acceptCount (fun x => D (trunc x)) C : Int)).natAbs = K * M_yes) ∧
    (∀ (M_yes : Nat) (Adm : (Desc → Bool) → Prop) (δ : R),
      M_yes ≤ acceptCount (fun x => D (trunc x)) E →
      0 < K →
      Adm D →
      natCast M * δ < natCast M_yes →
      ¬ IsTruncPRSecure Adm trunc E C δ) := by
  have hzero : acceptCount (fun x => D (trunc x)) C = 0 := by
    apply acceptCount_eq_zero_of_forall_false
    intro k
    obtain ⟨V, hcl, hno⟩ := hu k
    exact hc.rejects_close_no (C k) V hcl hno
  refine ⟨hzero, ?_, ?_⟩
  · intro M_yes heq
    rw [hzero, heq]
    have hsimp : ((K : Int) * (M_yes : Int) - (M : Int) * ((0 : Nat) : Int)) =
        ((K * M_yes : Nat) : Int) := by
      rw [Int.natCast_mul]
      omega
    rw [hsimp, Int.natAbs_natCast]
  · intro M_yes Adm δ hlarge hK hAdm hδ hsec
    have hbound := (hsec D hAdm).2
    rw [hzero, natCast_zero, mul_zero, sub_zero] at hbound
    have hK_pos : (0 : R) < natCast K := natCast_pos hK
    have hae_bound : le (natCast (acceptCount (fun x => D (trunc x)) E)) (natCast M * δ) := by
      apply le_of_mul_le_mul_left_pos hK_pos
      rwa [← mul_assoc]
    have hmono : le (natCast M_yes : R) (natCast (acceptCount (fun x => D (trunc x)) E)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlarge
      rw [hd, natCast_add]
      rw [le_iff_sub_nonneg, show (natCast M_yes + natCast d : R) - natCast M_yes = natCast d by
        poly_ring_r]
      exact natCast_nonneg d
    have hle : le (natCast M_yes) (natCast M * δ) := le_trans hmono hae_bound
    exact not_lt_of_le_ord hle hδ

/-- Rational-fraction corollary of `unitary_natural_proofs_barrier`: if `IsLargeOnEnsemble`
    holds with density `≥ num / denom` (`0 < M`, `0 < denom`) and `denom * δ < num`, then
    `IsTruncPRSecure Adm trunc E C δ` is refuted. -/
theorem unitary_natural_proofs_barrier_of_large {X Desc R : Type} [LinearOrderedCommRing R]
    {K M num denom : Nat} {Close : R → X → X → Prop} {ε δ : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    {Adm : (Desc → Bool) → Prop}
    (E : KeyedFamily M X) (C : KeyedFamily K X)
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D)
    (hu : IsUsefulAgainst Close ε P_no C)
    (hlarge : IsLargeOnEnsemble (fun x => D (trunc x)) E num denom)
    (hK : 0 < K) (hM : 0 < M) (hdenom : 0 < denom)
    (hAdm : Adm D) (hδ : natCast denom * δ < natCast num) :
    ¬ IsTruncPRSecure Adm trunc E C δ := by
  intro hsec
  obtain ⟨hzero, _, _⟩ := unitary_natural_proofs_barrier E C hc hu
  have hbound := (hsec D hAdm).2
  rw [hzero, natCast_zero, mul_zero, sub_zero] at hbound
  have hK_pos : (0 : R) < natCast K := natCast_pos hK
  have hM_pos : (0 : R) < natCast M := natCast_pos hM
  have hden_pos : (0 : R) < natCast denom := natCast_pos hdenom
  have hae : le (natCast (acceptCount (fun x => D (trunc x)) E)) (natCast M * δ) := by
    apply le_of_mul_le_mul_left_pos hK_pos
    rwa [← mul_assoc]
  have hae_den : le (natCast (acceptCount (fun x => D (trunc x)) E * denom))
      (natCast M * (natCast denom * δ)) := by
    rw [natCast_mul]
    have hm := mul_le_mul_of_nonneg_left_ord (natCast_nonneg denom) hae
    rwa [show (natCast denom : R) * natCast (acceptCount (fun x => D (trunc x)) E) =
           natCast (acceptCount (fun x => D (trunc x)) E) * natCast denom by poly_ring_r,
         show natCast denom * (natCast M * δ) = natCast M * (natCast denom * δ) by
           poly_ring_r] at hm
  have hnum_le : le (natCast (num * M) : R)
      (natCast (acceptCount (fun x => D (trunc x)) E * denom)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlarge
    rw [hd, natCast_add, le_iff_sub_nonneg,
        show (natCast (num * M) + natCast d : R) - natCast (num * M) = natCast d by poly_ring_r]
    exact natCast_nonneg d
  have hcomb : le (natCast M * natCast num) (natCast M * (natCast denom * δ)) := by
    rw [show (natCast M * natCast num : R) = natCast (num * M) by rw [natCast_mul]; poly_ring_r]
    exact le_trans hnum_le hae_den
  have hle : le (natCast num) (natCast denom * δ) := le_of_mul_le_mul_left_pos hM_pos hcomb
  exact not_lt_of_le_ord hle hδ

/-! #### Pure-State Amplitude-List (`PRAL`) Specialization (`arXiv:2610.06826` Def. 2.2 & Thm. 2.1) -/

/-- Global-phase scaling action `φ • ψ` on complex state vectors `Fin D → ComplexPair R`. -/
def scaleStatePhase {R : Type} [CommRingOps R] {D : Nat}
    (φ : ComplexPair R) (ψ : Fin D → ComplexPair R) : Fin D → ComplexPair R :=
  fun i => φ * ψ i

theorem cNormSq_scaleStatePhase_of_unit {R : Type} [CommRingOps R] {D : Nat}
    {φ : ComplexPair R} (hφ : ComplexPair.normSq φ = 1) (ψ : Fin D → ComplexPair R) :
    cNormSq (scaleStatePhase φ ψ) = cNormSq ψ := by
  unfold scaleStatePhase
  rw [cNormSq_scale, hφ, one_mul]

/-- **`state_pral_natural_proofs_barrier` (`arXiv:2610.06826` Theorem 2.1)**:
    Specialization of the natural-proofs barrier to pure quantum states `Fin D → ComplexPair R`
    equipped with amplitude-list truncation `alTrunc : (Fin D → ComplexPair R) → AmplitudeList`. -/
theorem state_pral_natural_proofs_barrier {AmplitudeList R : Type} [LinearOrderedCommRing R]
    {D K M M_yes : Nat}
    {StateClose : R → (Fin D → ComplexPair R) → (Fin D → ComplexPair R) → Prop} {ε δ : R}
    {P_yes P_no : (Fin D → ComplexPair R) → Prop}
    {alTrunc : (Fin D → ComplexPair R) → AmplitudeList}
    {F : AmplitudeList → Bool} {Adm : (AmplitudeList → Bool) → Prop}
    (HaarStates : KeyedFamily M (Fin D → ComplexPair R))
    (PRALStates : KeyedFamily K (Fin D → ComplexPair R))
    (hc : IsConstructiveOnTrunc StateClose ε P_yes P_no alTrunc F)
    (hu : IsUsefulAgainst StateClose ε P_no PRALStates)
    (hlarge : M_yes ≤ acceptCount (fun ψ => F (alTrunc ψ)) HaarStates)
    (hK : 0 < K) (hAdm : Adm F) (hδ : natCast M * δ < natCast M_yes)
    (hsec : IsTruncPRSecure Adm alTrunc HaarStates PRALStates δ) : False :=
  (unitary_natural_proofs_barrier HaarStates PRALStates hc hu).2.2 M_yes Adm δ hlarge hK hAdm hδ hsec

/-! #### Fixed-Magic-Hierarchy / `t`-Magic-Gate Barrier (`arXiv:2610.06826` Thm. 1.1 & Cor. 1.1.1) -/

/-- Two-sorted circuit step separating free stabilizer/Clifford operations (`CliffordOp`) from
    magic/non-Clifford resource gates (`MagicOp`, e.g., `T`-gates or bounded-depth magic layers). -/
inductive MagicCircuitStep (CliffordOp MagicOp : Type) where
  | clifford (g : CliffordOp)
  | magic (m : MagicOp)

/-- Total non-Clifford (`T`-gate / magic layer) count of a `MagicCircuitStep` program. -/
def magicCount {CliffordOp MagicOp : Type} : List (MagicCircuitStep CliffordOp MagicOp) → Nat
  | [] => 0
  | .clifford _ :: rest => magicCount rest
  | .magic _ :: rest => 1 + magicCount rest

theorem magicCount_append {CliffordOp MagicOp : Type}
    (c1 c2 : List (MagicCircuitStep CliffordOp MagicOp)) :
    magicCount (c1 ++ c2) = magicCount c1 + magicCount c2 := by
  induction c1 with
  | nil => simp [magicCount]
  | cons step rest ih =>
      cases step with
      | clifford _ => simp [magicCount, ih]
      | magic _ => simp [magicCount, ih, Nat.add_assoc]

theorem magicCount_le_length {CliffordOp MagicOp : Type}
    (c : List (MagicCircuitStep CliffordOp MagicOp)) :
    magicCount c ≤ c.length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons step rest ih =>
      cases step <;> simp only [magicCount, List.length_cons] <;> omega

/-- **`magic_rung_natural_barrier` (`arXiv:2610.06826` Theorem 1.1 / Theorem 2.1 / Prop. 7.1)**:
    Suppose at a FIXED magic budget `t : Nat` (e.g., at most `t` `T`-gates, or level `t = 8d + 20`
    of the Magic Hierarchy) and circuit size bound `s : Nat`, there exists a keyed family of
    circuits `C_prog : Fin K → List (MagicCircuitStep CliffordOp MagicOp)` (`0 < K`) with
    `(C_prog k).length ≤ s` and `magicCount (C_prog k) ≤ t` whose evaluated states/unitaries
    `fun k => evalProg (C_prog k)` form a `δ`-secure pseudorandom family (`M * δ < M_yes`).
    Then NO admissible `trunc`-constructive promise property `(P_yes, P_no)` with `M_yes` YES
    witnesses in `E` can prove `ε`-approximate lower bounds even against `(s, t)`-bounded circuits. -/
theorem magic_rung_natural_barrier {CliffordOp MagicOp X Desc R : Type}
    [LinearOrderedCommRing R] {K M M_yes : Nat}
    {Close : R → X → X → Prop} {ε δ : R}
    {P_yes P_no : X → Prop} {trunc : X → Desc} {D : Desc → Bool}
    {Adm : (Desc → Bool) → Prop}
    (evalProg : List (MagicCircuitStep CliffordOp MagicOp) → X)
    (s t : Nat)
    (E : KeyedFamily M X)
    (C_prog : Fin K → List (MagicCircuitStep CliffordOp MagicOp))
    (hsize : ∀ k : Fin K, (C_prog k).length ≤ s)
    (hmagic : ∀ k : Fin K, magicCount (C_prog k) ≤ t)
    (hsec : IsTruncPRSecure Adm trunc E (fun k => evalProg (C_prog k)) δ)
    (hc : IsConstructiveOnTrunc Close ε P_yes P_no trunc D)
    (hlarge : M_yes ≤ acceptCount (fun x => D (trunc x)) E)
    (hK : 0 < K) (hAdm : Adm D) (hδ : natCast M * δ < natCast M_yes)
    (hlower_bound :
      ∀ prog : List (MagicCircuitStep CliffordOp MagicOp),
        prog.length ≤ s → magicCount prog ≤ t →
        ∃ V : X, Close ε (evalProg prog) V ∧ P_no V) :
    False := by
  have hu : IsUsefulAgainst Close ε P_no (fun k => evalProg (C_prog k)) :=
    fun k => hlower_bound (C_prog k) (hsize k) (hmagic k)
  exact (unitary_natural_proofs_barrier E (fun k => evalProg (C_prog k)) hc hu).2.2
    M_yes Adm δ hlarge hK hAdm hδ hsec

/-- Exact algebraic matrix decomposition behind Brakerski–Yuen / Li–Parham Proposition 7.2
    (`arXiv:2610.06826` §7.3, relaxed-net two-step unitary synthesis):
    whenever `Uinv * U = I_D`, `V1 * V2 - W = (V1 - Uinv) * V2 + Uinv * (V2 - U * W)`. -/
theorem relaxed_net_two_step_decomp {D : Nat} {R : Type} [CommRingOps R]
    (U Uinv V1 V2 W : Mat D D R) (hU : matMul Uinv U = matId D) :
    matSub (matMul V1 V2) W =
      matAdd (matMul (matSub V1 Uinv) V2) (matMul Uinv (matSub V2 (matMul U W))) := by
  have hcancel : matMul Uinv (matMul U W) = W := by
    rw [← matMul_assoc, hU, matMul_id_left]
  funext i j
  dsimp only [matSub, matAdd, matMul]
  have h1 : finSum (fun l : Fin D => (V1 i l - Uinv i l) * V2 l j) =
      finSum (fun l : Fin D => V1 i l * V2 l j) - finSum (fun l : Fin D => Uinv i l * V2 l j) := by
    rw [← finSum_sub]
    exact finSum_congr (fun l => sub_mul _ _ _)
  have h2 : finSum (fun l : Fin D => Uinv i l * (V2 l j - finSum (fun m : Fin D => U l m * W m j))) =
      finSum (fun l : Fin D => Uinv i l * V2 l j) -
        finSum (fun l : Fin D => Uinv i l * finSum (fun m : Fin D => U l m * W m j)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun l => mul_sub _ _ _)
  have h3 : finSum (fun l : Fin D => Uinv i l * finSum (fun m : Fin D => U l m * W m j)) = W i j :=
    congrFun (congrFun hcancel i) j
  rw [h1, h2, h3]
  poly_ring_r

end AbstractNaturalProofs

/-! ### Part 2: Archimedean Lipschitz Stability Traps Degree-4 Stabilizer Magic Witnesses -/

section ArchimedeanLipschitzTrap

variable {R : Type} [LinearOrderedCommRing R]

/-- Constructive product rule for `absLe`: `|x| ≤ a` and `|y| ≤ b` imply `|x * y| ≤ a * b`. -/
theorem absLe_mul {x y a b : R} (hx : absLe x a) (hy : absLe y b) :
    absLe (x * y) (a * b) := by
  have ha : le 0 a := nonneg_of_absLe hx
  have hb : le 0 b := nonneg_of_absLe hy
  rcases lt_trichotomy x 0 with hxn | hx0 | hxp
  · have hnx_pos : 0 < -x := (neg_pos_iff x).mpr hxn
    have hnx : absLe (-x) a := absLe_neg hx
    have hmul : absLe ((-x) * y) ((-x) * b) := absLe_mul_nonneg_left (Or.inl hnx_pos) hy
    have hbd : le ((-x) * b) (a * b) := mul_le_mul_of_nonneg_right_ord hnx.2 hb
    have hneg_prod : absLe (-(x * y)) (a * b) := by
      rw [← neg_mul]
      exact absLe_mono hmul hbd
    have hres := absLe_neg hneg_prod
    rwa [neg_neg] at hres
  · rw [hx0, zero_mul]
    exact absLe_mono absLe_refl_zero (mul_nonneg ha hb)
  · have hmul : absLe (x * y) (x * b) := absLe_mul_nonneg_left (Or.inl hxp) hy
    exact absLe_mono hmul (mul_le_mul_of_nonneg_right_ord hx.2 hb)

/-- Constructive square-root bound at `1`: `x * x ≤ 1` implies `|x| ≤ 1` in any `LinearOrderedCommRing`. -/
theorem absLe_one_of_sq_le_one {x : R} (hsq : le (x * x) 1) : absLe x 1 := by
  have upper : ∀ z : R, le (z * z) 1 → le z 1 := by
    intro z hz
    rcases lt_trichotomy z 1 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exfalso
      have hzm1 : 0 < z - 1 := (sub_pos_iff z 1).mpr hgt
      have hzp1 : 0 < z + 1 := add_pos (lt_trans zero_lt_one hgt) zero_lt_one
      have hprod : 0 < z * z - 1 := by
        rw [show z * z - 1 = (z - 1) * (z + 1) by poly_ring_r]
        exact mul_pos hzm1 hzp1
      exact not_lt_of_le_ord hz ((sub_pos_iff (z * z) 1).mp hprod)
  refine ⟨?_, upper x hsq⟩
  have hnx : le (-x) 1 := upper (-x) (by rwa [neg_mul_neg])
  rw [le_iff_sub_nonneg, show x - -1 = 1 - -x by poly_ring_r]
  exact sub_nonneg_of_le hnx

/-- Triangle inequality for `finSum` under `absLe`: `∀ i, |f i| ≤ b` implies `|∑ i, f i| ≤ n * b`. -/
theorem finSum_absLe :
    ∀ {n : Nat} (f : Fin n → R) (b : R),
      le 0 b → (∀ i : Fin n, absLe (f i) b) → absLe (finSum f) (natCast n * b)
  | 0, _, b, _, _ => by
      simp only [finSum, natCast_zero, zero_mul]
      exact absLe_refl_zero
  | n + 1, f, b, hb, hf => by
      simp only [finSum]
      have ih := finSum_absLe (fun i : Fin n => f i.castSucc) b hb (fun i => hf i.castSucc)
      have hsum := absLe_add ih (hf (Fin.last n))
      rwa [show natCast n * b + b = natCast (n + 1) * b by rw [natCast_succ]; poly_ring_r] at hsum

private theorem finSum_elem_le_nonneg :
    ∀ {n : Nat} (f : Fin n → R), (∀ i : Fin n, le 0 (f i)) → ∀ i : Fin n, le (f i) (finSum f)
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, hf, i => by
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ i
      · have hpre : le 0 (finSum (fun k : Fin n => f k.castSucc)) :=
          finSum_nonneg (fun k => hf k.castSucc)
        have h := add_le_add_ord hpre (le_refl (f (Fin.last n)))
        rwa [zero_add] at h
      · intro j
        have hij := finSum_elem_le_nonneg (fun k : Fin n => f k.castSucc)
          (fun k => hf k.castSucc) j
        have h := add_le_add_ord hij (hf (Fin.last n))
        rwa [add_zero] at h

/-- Every row-orthogonal matrix `U` (`U * U^T = I_D`) over a `LinearOrderedCommRing` automatically
    has all entries bounded in `[-1, 1]` (`absLe (U i j) 1`). -/
theorem ortho_entries_bounded_by_one {D : Nat} {U : Mat D D R}
    (hUUt : matMul U (transpose U) = matId D) (i j : Fin D) :
    absLe (U i j) 1 := by
  have hdiag : finSum (fun l : Fin D => U i l * U i l) = 1 := by
    have h := congrFun (congrFun hUUt i) i
    simpa [matMul, transpose, matId] using h
  have hsq_le : le (U i j * U i j) 1 := by
    rw [← hdiag]
    exact finSum_elem_le_nonneg (fun l => U i l * U i l) (fun l => mul_self_nonneg (U i l)) j
  exact absLe_one_of_sq_le_one hsq_le

/-- Every column-orthogonal matrix `U` (`U^T * U = I_D`) has all entries in `[-1, 1]`. -/
theorem col_ortho_entries_bounded_by_one {D : Nat} {U : Mat D D R}
    (hUtU : matMul (transpose U) U = matId D) (i j : Fin D) :
    absLe (U i j) 1 := by
  have h : matMul (transpose U) (transpose (transpose U)) = matId D := hUtU
  exact ortho_entries_bounded_by_one h j i

/-- Entrywise `ℓ_∞` proximity on `m × n` matrices: `∀ i j, |U i j - V i j| ≤ ε`. -/
def lInfClose {m n : Nat} {R : Type} [LinearOrderedCommRing R]
    (ε : R) (U V : Mat m n R) : Prop :=
  ∀ (i : Fin m) (j : Fin n), absLe (U i j - V i j) ε

theorem lInfClose_refl {m n : Nat} {ε : R} (hε : le 0 ε) (U : Mat m n R) :
    lInfClose ε U U := by
  intro i j
  rw [sub_self]
  exact absLe_mono absLe_refl_zero hε

theorem lInfClose_symm {m n : Nat} {ε : R} {U V : Mat m n R}
    (h : lInfClose ε U V) : lInfClose ε V U :=
  fun i j => (absLe_sub_comm (U i j) (V i j) ε).mp (h i j)

theorem lInfClose_triangle {m n : Nat} {ε1 ε2 : R} {U V W : Mat m n R}
    (h1 : lInfClose ε1 U V) (h2 : lInfClose ε2 V W) :
    lInfClose (ε1 + ε2) U W := by
  intro i j
  rw [show U i j - W i j = (U i j - V i j) + (V i j - W i j) by poly_ring_r]
  exact absLe_add (h1 i j) (h2 i j)

theorem lInfClose_mono {m n : Nat} {ε1 ε2 : R} {U V : Mat m n R}
    (h : lInfClose ε1 U V) (hle : le ε1 ε2) : lInfClose ε2 U V :=
  fun i j => absLe_mono (h i j) hle

/-- Left multiplication by any matrix `Q : Mat m D R` with entries in `[-1, 1]` amplifies
    `lInfClose` error by at most `D`. -/
theorem lInfClose_mul_bounded_left {m D n : Nat} {δ : R}
    {Q : Mat m D R} {A B : Mat D n R}
    (hδ : le 0 δ)
    (hQ : ∀ (i : Fin m) (l : Fin D), absLe (Q i l) 1)
    (hAB : lInfClose δ A B) :
    lInfClose (natCast D * δ) (matMul Q A) (matMul Q B) := by
  intro i j
  dsimp only [matMul]
  rw [← finSum_sub]
  have hterm : ∀ l : Fin D, absLe (Q i l * A l j - Q i l * B l j) δ := by
    intro l
    rw [← mul_sub]
    have hm := absLe_mul (hQ i l) (hAB l j)
    rwa [one_mul] at hm
  exact finSum_absLe _ δ hδ hterm

/-- Right multiplication by any matrix `Q : Mat D n R` with entries in `[-1, 1]` amplifies
    `lInfClose` error by at most `D`. -/
theorem lInfClose_mul_bounded_right {m D n : Nat} {δ : R}
    {A B : Mat m D R} {Q : Mat D n R}
    (hδ : le 0 δ)
    (hAB : lInfClose δ A B)
    (hQ : ∀ (l : Fin D) (j : Fin n), absLe (Q l j) 1) :
    lInfClose (natCast D * δ) (matMul A Q) (matMul B Q) := by
  intro i j
  dsimp only [matMul]
  rw [← finSum_sub]
  have hterm : ∀ l : Fin D, absLe (A i l * Q l j - B i l * Q l j) δ := by
    intro l
    rw [← sub_mul]
    have hm := absLe_mul (hAB i l) (hQ l j)
    rwa [mul_one] at hm
  exact finSum_absLe _ δ hδ hterm

/-- **`relaxed_net_two_step_lInf_bound` (`arXiv:2610.06826` Prop. 7.2 two-step synthesis bound)**:
    If `U` is orthogonal (`U^T * U = I_D`), `V2` has entries in `[-1, 1]` (e.g., `V2` orthogonal),
    `lInfClose ε V1 (transpose U)`, and `lInfClose ε V2 (matMul U W)` (`le 0 ε`), then the
    two-step product `V1 * V2` approximates the arbitrary target `W` within `2 * D * ε` in `ℓ_∞`. -/
theorem relaxed_net_two_step_lInf_bound {D : Nat} {U V1 V2 W : Mat D D R} {ε : R}
    (hε : le 0 ε)
    (hU : matMul (transpose U) U = matId D)
    (hV2_bd : ∀ i j : Fin D, absLe (V2 i j) 1)
    (h1 : lInfClose ε V1 (transpose U))
    (h2 : lInfClose ε V2 (matMul U W)) :
    lInfClose (natCast 2 * natCast D * ε) (matMul V1 V2) W := by
  have hUt_bd : ∀ i l : Fin D, absLe (transpose U i l) 1 :=
    fun i l => col_ortho_entries_bounded_by_one hU l i
  have ht1 := lInfClose_mul_bounded_right hε h1 hV2_bd
  have ht2 := lInfClose_mul_bounded_left hε hUt_bd h2
  have hcancel : matMul (transpose U) (matMul U W) = W := by
    rw [← matMul_assoc, hU, matMul_id_left]
  rw [hcancel] at ht2
  have hsum := lInfClose_triangle ht1 ht2
  rwa [show natCast D * ε + natCast D * ε = natCast 2 * natCast D * ε by poly_ring_r] at hsum

/-- Fourth-moment entrywise inverse participation / Rényi-2 stabilizer magic proxy
    `ipr4Sum U = ∑_{i, j} (U i j)^4` (agreeing definitionally with `motifM4` in `PositivMonotone`). -/
def ipr4Sum {D : Nat} {S : Type} [CommRingOps S] (U : Mat D D S) : S :=
  finSum (fun i : Fin D => finSum (fun j : Fin D => (U i j * U i j) * (U i j * U i j)))

theorem ipr4Sum_eq_motifM4 {D : Nat} {S : Type} [CommRingOps S] (U : Mat D D S) :
    ipr4Sum U = motifM4 U := rfl

theorem deficitM4_eq_sub_ipr4Sum {D : Nat} {S : Type} [CommRingOps S] (U : Mat D D S) :
    deficitM4 U = natCast D - ipr4Sum U := rfl

/-- **`sq_diff_lipschitz_bound`**:
    For `|u| ≤ B`, `|v| ≤ B`, and `|u - v| ≤ ε`, `|u² - v²| ≤ 2 * B * ε`. -/
theorem sq_diff_lipschitz_bound {u v B ε : R}
    (hu : absLe u B) (hv : absLe v B) (hdiff : absLe (u - v) ε) :
    absLe (u * u - v * v) (natCast 2 * B * ε) := by
  have hsum : absLe (u + v) (natCast 2 * B) := by
    rw [show natCast 2 * B = B + B by poly_ring_r]
    exact absLe_add hu hv
  rw [show u * u - v * v = (u + v) * (u - v) by poly_ring_r]
  exact absLe_mul hsum hdiff

/-- **`pow4_diff_lipschitz_bound`**:
    For `|u| ≤ 1`, `|v| ≤ 1`, and `|u - v| ≤ ε`, `|u⁴ - v⁴| ≤ 4 * ε`. -/
theorem pow4_diff_lipschitz_bound {u v ε : R}
    (hu : absLe u 1) (hv : absLe v 1) (hdiff : absLe (u - v) ε) :
    absLe ((u * u) * (u * u) - (v * v) * (v * v)) (natCast 4 * ε) := by
  have hu2 : absLe (u * u) 1 := by
    have h := absLe_mul hu hu; rwa [one_mul] at h
  have hv2 : absLe (v * v) 1 := by
    have h := absLe_mul hv hv; rwa [one_mul] at h
  have hsq : absLe (u * u - v * v) (natCast 2 * ε) := by
    have h := sq_diff_lipschitz_bound hu hv hdiff
    rwa [show natCast 2 * (1 : R) * ε = natCast 2 * ε by poly_ring_r] at h
  have h4 := sq_diff_lipschitz_bound hu2 hv2 hsq
  rwa [show natCast 2 * (1 : R) * (natCast 2 * ε) = natCast 4 * ε by poly_ring_r] at h4

/-- **`ipr4Sum_lipschitz_on_bounded`**:
    If all entries of `U, V : Mat D D R` lie in `[-1, 1]` and `lInfClose ε U V` holds (`le 0 ε`),
    then `|ipr4Sum U - ipr4Sum V| ≤ 4 * D² * ε` (and `|deficitM4 U - deficitM4 V| ≤ 4 * D² * ε`). -/
theorem ipr4Sum_lipschitz_on_bounded {D : Nat} {U V : Mat D D R} {ε : R}
    (hU : ∀ i j : Fin D, absLe (U i j) 1)
    (hV : ∀ i j : Fin D, absLe (V i j) 1)
    (hε : le 0 ε)
    (hclose : lInfClose ε U V) :
    absLe (ipr4Sum U - ipr4Sum V) (natCast 4 * (natCast D * natCast D) * ε) ∧
    absLe (deficitM4 U - deficitM4 V) (natCast 4 * (natCast D * natCast D) * ε) := by
  have h4ε : le 0 (natCast 4 * ε) := mul_nonneg (natCast_nonneg 4) hε
  have hD4ε : le 0 (natCast D * (natCast 4 * ε)) := mul_nonneg (natCast_nonneg D) h4ε
  have hrow : ∀ i : Fin D,
      absLe
        (finSum (fun j : Fin D => (U i j * U i j) * (U i j * U i j)) -
         finSum (fun j : Fin D => (V i j * V i j) * (V i j * V i j)))
        (natCast D * (natCast 4 * ε)) := by
    intro i
    rw [← finSum_sub]
    exact finSum_absLe _ (natCast 4 * ε) h4ε
      (fun j => pow4_diff_lipschitz_bound (hU i j) (hV i j) (hclose i j))
  have hipr : absLe (ipr4Sum U - ipr4Sum V) (natCast 4 * (natCast D * natCast D) * ε) := by
    unfold ipr4Sum
    rw [← finSum_sub]
    have htotal := finSum_absLe _ (natCast D * (natCast 4 * ε)) hD4ε hrow
    rwa [show natCast D * (natCast D * (natCast 4 * ε)) =
          natCast 4 * (natCast D * natCast D) * ε by poly_ring_r] at htotal
  refine ⟨hipr, ?_⟩
  rw [deficitM4_eq_sub_ipr4Sum, deficitM4_eq_sub_ipr4Sum,
      show (natCast D - ipr4Sum U) - (natCast D - ipr4Sum V) = -(ipr4Sum U - ipr4Sum V) by
        poly_ring_r]
  exact absLe_neg hipr

/-- Orthogonal specialization of `ipr4Sum_lipschitz_on_bounded` with zero entry-bound hypotheses. -/
theorem ipr4Sum_lipschitz_on_orthogonal {D : Nat} {U V : Mat D D R} {ε : R}
    (hU : IsOrthogonalMat U) (hV : IsOrthogonalMat V)
    (hε : le 0 ε) (hclose : lInfClose ε U V) :
    absLe (ipr4Sum U - ipr4Sum V) (natCast 4 * (natCast D * natCast D) * ε) :=
  (ipr4Sum_lipschitz_on_bounded
    (ortho_entries_bounded_by_one hU.2)
    (ortho_entries_bounded_by_one hV.2) hε hclose).1

/-- Midpoint threshold decider for `ipr4Sum` on rounded `[-1, 1]` matrices over a ring with
    decidable strict order (`DyadicQ`, `Int`, `ZPhi`): accepts high-magic matrices (`ipr4Sum ≤ α_yes`,
    e.g., Haar-typical unitaries) and rejects low-magic matrices (`ipr4Sum ≥ α_no`, e.g., Clifford
    signed-permutation matrices where `ipr4Sum = D`). -/
def ipr4MidpointDecider {D : Nat} [DecidableRel (α := R) (· < ·)]
    (α_yes α_no : R) (M_trunc : Mat D D R) : Bool :=
  decide (natCast 2 * ipr4Sum M_trunc < α_yes + α_no)

/-- **`ipr4_threshold_is_constructive_on_trunc`**:
    Whenever a finite-precision rounder `trunc : Mat D D R → Mat D D R` keeps bounded entries in
    `[-1, 1]` with error `ε_trunc`, implementation error is `ε_impl` with `ε_trunc + ε_impl ≤ ε`
    (`0 ≤ ε_trunc`, `0 ≤ ε_impl`), and the `ipr4Sum` promise gap satisfies
    `8 * D² * ε < α_no - α_yes`, `ipr4MidpointDecider α_yes α_no` is `IsConstructiveOnTrunc`. -/
theorem ipr4_threshold_is_constructive_on_trunc {D : Nat}
    [DecidableRel (α := R) (· < ·)]
    {trunc : Mat D D R → Mat D D R}
    {ε_trunc ε_impl ε α_yes α_no : R}
    (hεt0 : le 0 ε_trunc) (hεi0 : le 0 ε_impl)
    (hsum_le : le (ε_trunc + ε_impl) ε)
    (htrunc_close : ∀ U : Mat D D R, (∀ i j, absLe (U i j) 1) → lInfClose ε_trunc U (trunc U))
    (htrunc_bounded : ∀ U : Mat D D R, (∀ i j, absLe (U i j) 1) → ∀ i j, absLe (trunc U i j) 1)
    (hgap : natCast 8 * (natCast D * natCast D) * ε < α_no - α_yes) :
    let P_yes : Mat D D R → Prop := fun U => (∀ i j, absLe (U i j) 1) ∧ le (ipr4Sum U) α_yes
    let P_no : Mat D D R → Prop := fun V => (∀ i j, absLe (V i j) 1) ∧ le α_no (ipr4Sum V)
    let BoundedClose : R → Mat D D R → Mat D D R → Prop :=
      fun η U V => (∀ i j, absLe (U i j) 1) ∧ lInfClose η U V
    IsConstructiveOnTrunc BoundedClose ε_impl P_yes P_no trunc (ipr4MidpointDecider α_yes α_no) := by
  intro P_yes P_no BoundedClose
  have hε0 : le 0 ε := le_trans (add_nonneg hεt0 hεi0) hsum_le
  have hεt_le : le ε_trunc ε := by
    refine le_trans ?_ hsum_le
    have h := add_le_add_ord (le_refl ε_trunc) hεi0
    rwa [add_zero] at h
  refine ⟨?_, ?_⟩
  · intro U ⟨hUb, hUyes⟩
    unfold ipr4MidpointDecider
    apply decide_eq_true
    have hcl : lInfClose ε U (trunc U) := lInfClose_mono (htrunc_close U hUb) hεt_le
    have hlip := (ipr4Sum_lipschitz_on_bounded (htrunc_bounded U hUb) hUb hε0
      (lInfClose_symm hcl)).1
    have hhi : le (ipr4Sum (trunc U)) (α_yes + natCast 4 * (natCast D * natCast D) * ε) := by
      have h1 : le (ipr4Sum (trunc U)) (ipr4Sum U + natCast 4 * (natCast D * natCast D) * ε) := by
        rw [le_iff_sub_nonneg,
            show (ipr4Sum U + natCast 4 * (natCast D * natCast D) * ε) - ipr4Sum (trunc U) =
              natCast 4 * (natCast D * natCast D) * ε - (ipr4Sum (trunc U) - ipr4Sum U) by
              poly_ring_r]
        exact sub_nonneg_of_le hlip.2
      exact le_trans h1 (add_le_add_ord hUyes (le_refl _))
    have hmul2 := mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hhi
    have hst : natCast 2 * (α_yes + natCast 4 * (natCast D * natCast D) * ε) < α_yes + α_no := by
      rw [← sub_pos_iff,
          show (α_yes + α_no) - natCast 2 * (α_yes + natCast 4 * (natCast D * natCast D) * ε) =
            (α_no - α_yes) - natCast 8 * (natCast D * natCast D) * ε by poly_ring_r]
      exact (sub_pos_iff _ _).mpr hgap
    exact lt_of_le_of_lt hmul2 hst
  · intro U V ⟨hUb, hUV⟩ ⟨hVb, hVno⟩
    unfold ipr4MidpointDecider
    apply decide_eq_false
    have hV_trunc : lInfClose ε V (trunc U) :=
      lInfClose_mono (lInfClose_triangle (lInfClose_symm hUV) (htrunc_close U hUb))
        (by rwa [add_comm ε_impl ε_trunc])
    have hlip := (ipr4Sum_lipschitz_on_bounded (htrunc_bounded U hUb) hVb hε0
      (lInfClose_symm hV_trunc)).1
    have hlo : le (α_no - natCast 4 * (natCast D * natCast D) * ε) (ipr4Sum (trunc U)) := by
      refine le_trans (sub_le_sub_right_ord hVno _) ?_
      rw [le_iff_sub_nonneg,
          show ipr4Sum (trunc U) - (ipr4Sum V - natCast 4 * (natCast D * natCast D) * ε) =
            (ipr4Sum (trunc U) - ipr4Sum V) - -(natCast 4 * (natCast D * natCast D) * ε) by
            poly_ring_r]
      exact sub_nonneg_of_le hlip.1
    have hst : α_yes + α_no < natCast 2 * (α_no - natCast 4 * (natCast D * natCast D) * ε) := by
      rw [← sub_pos_iff,
          show natCast 2 * (α_no - natCast 4 * (natCast D * natCast D) * ε) - (α_yes + α_no) =
            (α_no - α_yes) - natCast 8 * (natCast D * natCast D) * ε by poly_ring_r]
      exact (sub_pos_iff _ _).mpr hgap
    exact not_lt_of_le_ord
      (Or.inl (lt_of_lt_of_le hst (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hlo)))

/-- **`ipr4_threshold_trapped_by_natural_barrier`**:
    Any degree-4 `ipr4Sum` stabilizer-magic threshold property with promise gap `> 8 * D² * ε`
    that is large on `E` and `ε_impl`-useful against `C` is directly trapped by
    `unitary_natural_proofs_barrier` (refuting `δ`-PRU security of `C`). -/
theorem ipr4_threshold_trapped_by_natural_barrier {D K M M_yes : Nat}
    [DecidableRel (α := R) (· < ·)]
    {trunc : Mat D D R → Mat D D R}
    {Adm : ((Mat D D R → Bool)) → Prop}
    {ε_trunc ε_impl ε α_yes α_no δ : R}
    (E : KeyedFamily M (Mat D D R)) (C : KeyedFamily K (Mat D D R))
    (hεt0 : le 0 ε_trunc) (hεi0 : le 0 ε_impl)
    (hsum_le : le (ε_trunc + ε_impl) ε)
    (htrunc_close : ∀ U : Mat D D R, (∀ i j, absLe (U i j) 1) → lInfClose ε_trunc U (trunc U))
    (htrunc_bounded : ∀ U : Mat D D R, (∀ i j, absLe (U i j) 1) → ∀ i j, absLe (trunc U i j) 1)
    (hgap : natCast 8 * (natCast D * natCast D) * ε < α_no - α_yes)
    (hu : IsUsefulAgainst
      (fun η U V => (∀ i j, absLe (U i j) 1) ∧ lInfClose η U V)
      ε_impl (fun V => (∀ i j, absLe (V i j) 1) ∧ le α_no (ipr4Sum V)) C)
    (hlarge : M_yes ≤ acceptCount (fun U => ipr4MidpointDecider α_yes α_no (trunc U)) E)
    (hK : 0 < K)
    (hAdm : Adm (ipr4MidpointDecider α_yes α_no))
    (hδ : natCast M * δ < natCast M_yes) :
    ¬ IsTruncPRSecure Adm trunc E C δ := by
  have hc := ipr4_threshold_is_constructive_on_trunc hεt0 hεi0 hsum_le
    htrunc_close htrunc_bounded hgap
  exact (unitary_natural_proofs_barrier E C hc hu).2.2 M_yes Adm δ hlarge hK hAdm hδ

end ArchimedeanLipschitzTrap

/-! ### Part 3: How the Bruhat–Tits 2-Adic Fuel Gauge `sde` Evades Unitary Natural Proofs -/

section BruhatTits2AdicEvasion

/-- Well-defined `sqrt(2)`-adic smallest denominator exponent lifted to `DyadicQ = Z[1/sqrt(2)]`. -/
def sdeQ : DyadicQ → Nat :=
  Quotient.lift Dyadic.sde (fun _ _ h => Dyadic.sde_congr h)

@[simp] theorem sdeQ_mk (x : Dyadic) : sdeQ (DyadicQ.mk x) = Dyadic.sde x := rfl
@[simp] theorem sdeQ_zero : sdeQ 0 = 0 := rfl
@[simp] theorem sdeQ_one : sdeQ 1 = 0 := rfl

theorem sdeQ_neg (q : DyadicQ) : sdeQ (-q) = sdeQ q := by
  induction q using DyadicQ.ind
  exact Dyadic.sde_neg _

theorem sdeQ_add_le_max (p q : DyadicQ) : sdeQ (p + q) ≤ max (sdeQ p) (sdeQ q) := by
  induction p using DyadicQ.ind
  induction q using DyadicQ.ind
  exact Dyadic.sde_add_le_max _ _

theorem sdeQ_sub_le_max (p q : DyadicQ) : sdeQ (p - q) ≤ max (sdeQ p) (sdeQ q) := by
  induction p using DyadicQ.ind
  induction q using DyadicQ.ind
  exact Dyadic.sde_sub_le_max _ _

theorem sdeQ_mul_le_add (p q : DyadicQ) : sdeQ (p * q) ≤ sdeQ p + sdeQ q := by
  induction p using DyadicQ.ind
  induction q using DyadicQ.ind
  exact Dyadic.sde_mul_le_add _ _

theorem sdeQ_finSum_le :
    ∀ {n : Nat} (f : Fin n → DyadicQ) (B : Nat),
      (∀ i : Fin n, sdeQ (f i) ≤ B) → sdeQ (finSum f) ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, B, hf => by
      simp only [finSum]
      exact Nat.le_trans (sdeQ_add_le_max _ _)
        (Nat.max_le.mpr ⟨sdeQ_finSum_le (fun i => f i.castSucc) B (fun i => hf i.castSucc),
          hf (Fin.last n)⟩)

/-- Structural maximum over `Fin n`. -/
def finMax : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (finMax (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem le_finMax :
    ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finMax f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
      simp only [finMax]
      refine Fin.lastCases ?_ ?_ i
      · exact Nat.le_max_right _ _
      · intro j
        exact Nat.le_trans (le_finMax (fun k : Fin n => f k.castSucc) j) (Nat.le_max_left _ _)

theorem finMax_le_iff :
    ∀ {n : Nat} (f : Fin n → Nat) (B : Nat), finMax f ≤ B ↔ ∀ i : Fin n, f i ≤ B
  | 0, _, B => ⟨fun _ i => Fin.elim0 i, fun _ => Nat.zero_le B⟩
  | n + 1, f, B => by
      simp only [finMax, Nat.max_le, finMax_le_iff]
      constructor
      · rintro ⟨hpre, hlast⟩ i
        refine Fin.lastCases hlast (fun j => hpre j) i
      · intro hall
        exact ⟨fun j => hall j.castSucc, hall (Fin.last n)⟩

/-- Maximum entrywise `sdeQ` (`1 × 1` minor valuation) of an `m × n` `DyadicQ` matrix. -/
def maxEntrySde {m n : Nat} (U : Mat m n DyadicQ) : Nat :=
  finMax (fun i : Fin m => finMax (fun j : Fin n => sdeQ (U i j)))

theorem sdeQ_entry_le_maxEntrySde {m n : Nat} (U : Mat m n DyadicQ) (i : Fin m) (j : Fin n) :
    sdeQ (U i j) ≤ maxEntrySde U :=
  Nat.le_trans (le_finMax (fun l : Fin n => sdeQ (U i l)) j)
    (le_finMax (fun r : Fin m => finMax (fun l : Fin n => sdeQ (U r l))) i)

theorem maxEntrySde_le_iff {m n : Nat} (U : Mat m n DyadicQ) (B : Nat) :
    maxEntrySde U ≤ B ↔ ∀ (i : Fin m) (j : Fin n), sdeQ (U i j) ≤ B := by
  unfold maxEntrySde
  rw [finMax_le_iff]
  exact ⟨fun h i j => (finMax_le_iff _ B).mp (h i) j,
         fun h i => (finMax_le_iff _ B).mpr (h i)⟩

theorem maxEntrySde_matId (n : Nat) : maxEntrySde (matId n : Mat n n DyadicQ) = 0 := by
  apply Nat.le_zero.mp
  rw [maxEntrySde_le_iff]
  intro i j
  simp only [matId]
  split <;> simp

theorem maxEntrySde_matMul_le_add {m k n : Nat}
    (A : Mat m k DyadicQ) (B : Mat k n DyadicQ) :
    maxEntrySde (matMul A B) ≤ maxEntrySde A + maxEntrySde B := by
  rw [maxEntrySde_le_iff]
  intro i j
  dsimp only [matMul]
  apply sdeQ_finSum_le
  intro l
  exact Nat.le_trans (sdeQ_mul_le_add _ _)
    (Nat.add_le_add (sdeQ_entry_le_maxEntrySde A i l) (sdeQ_entry_le_maxEntrySde B l j))

theorem sdeQ_matTrace_le_maxEntrySde {n : Nat} (U : Mat n n DyadicQ) :
    sdeQ (matTrace U) ≤ maxEntrySde U :=
  sdeQ_finSum_le (fun i : Fin n => U i i) (maxEntrySde U)
    (fun i => sdeQ_entry_le_maxEntrySde U i i)

/-! #### Contrast 1: `O(2, DyadicQ)` Finiteness Forces `maxEntrySde U ≤ 1` Everywhere -/

private theorem octagonUnitVecs_sde_le_one :
    ∀ p ∈ octagonDyadics, Dyadic.sde p.1 ≤ 1 ∧ Dyadic.sde p.2 ≤ 1 := by
  decide

/-- **`dyadic_O2_sde_bounded_by_one`**:
    Every `2 × 2` orthogonal matrix `U ∈ O(2, DyadicQ)` (`U^T U = I_2`) is trapped inside the
    finite 16-element dihedral/octagonal group with `maxEntrySde U ≤ 1`. -/
theorem dyadic_O2_sde_bounded_by_one (U : Mat 2 2 DyadicQ)
    (hUtU : matMul (transpose U) U = matId 2) :
    maxEntrySde U ≤ 1 := by
  have hcol : ∀ j : Fin 2, U 0 j * U 0 j + U 1 j * U 1 j = 1 := by
    intro j
    have h := congrFun (congrFun hUtU j) j
    simpa [matMul, transpose, matId, finSum, Fin.last, zero_add] using h
  have hentry : ∀ (i j : Fin 2), sdeQ (U i j) ≤ 1 := by
    intro i j
    have hmem := (dyadic_unit_circle_finite_octagon (U 0 j) (U 1 j)).mp (hcol j)
    unfold octagonUnitVecs at hmem
    rw [List.mem_map] at hmem
    obtain ⟨p, hp_in, hp_eq⟩ := hmem
    have hs := octagonUnitVecs_sde_le_one p hp_in
    have h0 : U 0 j = DyadicQ.mk p.1 := (Prod.mk.inj hp_eq).1.symm
    have h1 : U 1 j = DyadicQ.mk p.2 := (Prod.mk.inj hp_eq).2.symm
    refine Fin.cases ?_ ?_ i
    · rw [h0, sdeQ_mk]; exact hs.1
    · intro i'
      refine Fin.cases ?_ (fun x => Fin.elim0 x) i'
      change sdeQ (U 1 j) ≤ 1
      rw [h1, sdeQ_mk]; exact hs.2
  exact (maxEntrySde_le_iff U 1).mpr hentry

/-! #### Contrast 2: `O(3, DyadicQ)` Generator `rot3Dyadic` (`H_{01} · H_{12}`) & Exact `2k` `sde` Growth -/

/-- Explicit `3 × 3` special orthogonal generator `rot3Dyadic = H_{01} · H_{12}` over `Dyadic`:
    `[[1/sqrt(2), 1/2, 1/2], [1/sqrt(2), -1/2, -1/2], [0, 1/sqrt(2), -1/sqrt(2)]]`. -/
def rot3Dyadic : Mat 3 3 Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.invSqrt2
  | 0, 1 => Dyadic.half
  | 0, 2 => Dyadic.half
  | 1, 0 => Dyadic.invSqrt2
  | 1, 1 => Dyadic.neg Dyadic.half
  | 1, 2 => Dyadic.neg Dyadic.half
  | 2, 0 => Dyadic.zero
  | 2, 1 => Dyadic.invSqrt2
  | _, _ => Dyadic.neg Dyadic.invSqrt2

/-- Quotient image `rot3DyadicQ ∈ SO(3, DyadicQ)`. -/
def rot3DyadicQ : Mat 3 3 DyadicQ := DyadicQ.matMk rot3Dyadic

/-- `k`-th matrix power `rot3Pow k = (rot3DyadicQ)^k` in `Mat 3 3 DyadicQ`. -/
def rot3Pow (k : Nat) : Mat 3 3 DyadicQ := matPow rot3DyadicQ k

private theorem rot3Dyadic_ortho_left :
    MatEquiv (matMul (transpose rot3Dyadic) rot3Dyadic) (matId 3) := by
  decide

private theorem rot3Dyadic_ortho_right :
    MatEquiv (matMul rot3Dyadic (transpose rot3Dyadic)) (matId 3) := by
  decide

theorem rot3DyadicQ_orthogonal : IsOrthogonalMat rot3DyadicQ := by
  unfold rot3DyadicQ IsOrthogonalMat
  rw [← DyadicQ.matMk_transpose, ← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matMul,
      ← DyadicQ.matMk_matId]
  exact ⟨(DyadicQ.matMk_eq_iff _ _).mpr rot3Dyadic_ortho_left,
         (DyadicQ.matMk_eq_iff _ _).mpr rot3Dyadic_ortho_right⟩

theorem maxEntrySde_rot3DyadicQ : maxEntrySde rot3DyadicQ = 2 := by
  apply Nat.le_antisymm
  · rw [maxEntrySde_le_iff]
    intro i j
    revert i j
    decide
  · have h01 : sdeQ (rot3DyadicQ 0 1) = 2 := by decide
    rw [← h01]
    exact sdeQ_entry_le_maxEntrySde rot3DyadicQ 0 1

/-- **`rot3Pow_orthogonal`**:
    Every power `rot3Pow k` (`k : Nat`) is an exact `3 × 3` orthogonal matrix in `O(3, DyadicQ)`. -/
theorem rot3Pow_orthogonal (k : Nat) :
    matMul (transpose (rot3Pow k)) (rot3Pow k) = matId 3 ∧
    matMul (rot3Pow k) (transpose (rot3Pow k)) = matId 3 := by
  induction k with
  | zero =>
      unfold rot3Pow matPow
      rw [transpose_matId, matMul_id_left]
      exact ⟨rfl, rfl⟩
  | succ k ih =>
      obtain ⟨hL, hR⟩ := rot3DyadicQ_orthogonal
      change matMul (transpose (matMul (rot3Pow k) rot3DyadicQ))
               (matMul (rot3Pow k) rot3DyadicQ) = matId 3 ∧
             matMul (matMul (rot3Pow k) rot3DyadicQ)
               (transpose (matMul (rot3Pow k) rot3DyadicQ)) = matId 3
      rw [transpose_matMul]
      constructor
      · calc matMul (matMul (transpose rot3DyadicQ) (transpose (rot3Pow k)))
               (matMul (rot3Pow k) rot3DyadicQ)
            = matMul (transpose rot3DyadicQ)
                (matMul (matMul (transpose (rot3Pow k)) (rot3Pow k)) rot3DyadicQ) := by
                rw [matMul_assoc, ← matMul_assoc (transpose (rot3Pow k))]
          _ = matId 3 := by rw [ih.1, matMul_id_left, hL]
      · calc matMul (matMul (rot3Pow k) rot3DyadicQ)
               (matMul (transpose rot3DyadicQ) (transpose (rot3Pow k)))
            = matMul (rot3Pow k)
                (matMul (matMul rot3DyadicQ (transpose rot3DyadicQ)) (transpose (rot3Pow k))) := by
                rw [matMul_assoc, ← matMul_assoc rot3DyadicQ]
          _ = matId 3 := by rw [hR, matMul_id_left, ih.2]

theorem maxEntrySde_rot3Pow_le (k : Nat) : maxEntrySde (rot3Pow k) ≤ 2 * k := by
  induction k with
  | zero =>
      unfold rot3Pow matPow
      rw [maxEntrySde_matId]
      exact Nat.zero_le _
  | succ k ih =>
      calc maxEntrySde (matMul (rot3Pow k) rot3DyadicQ)
          ≤ maxEntrySde (rot3Pow k) + maxEntrySde rot3DyadicQ := maxEntrySde_matMul_le_add _ _
        _ ≤ 2 * k + 2 := by rw [maxEntrySde_rot3DyadicQ]; exact Nat.add_le_add_right ih 2
        _ = 2 * (k + 1) := by omega

private theorem rot3Dyadic_cayley_hamilton_equiv :
    let M := rot3Dyadic
    let M2 := matMul M M
    let M3 := matMul M2 M
    let two : Dyadic := Dyadic.ofInt 2
    MatEquiv
      (matSub (matSub (matAdd (matScale two M3) M2) M) (matScale two (matId 3)))
      (matZero 3 3) := by
  decide

/-- Exact Cayley–Hamilton identity for `rot3DyadicQ ∈ SO(3, DyadicQ)` (`tr = -1/2`, `det = 1`):
    `2 M³ + M² - M - 2 I₃ = 0`. -/
theorem rot3DyadicQ_cayley_hamilton :
    let M := rot3DyadicQ
    let M2 := matMul M M
    let M3 := matMul M2 M
    matSub (matSub (matAdd (matScale (intCast 2) M3) M2) M)
      (matScale (intCast 2) (matId 3)) = matZero 3 3 := by
  funext i j
  revert i j
  decide

private theorem matTrace_add_ring {n : Nat} {S : Type} [CommRingOps S] (A B : Mat n n S) :
    matTrace (matAdd A B) = matTrace A + matTrace B :=
  finSum_add _ _

private theorem matTrace_sub_ring {n : Nat} {S : Type} [CommRingOps S] (A B : Mat n n S) :
    matTrace (matSub A B) = matTrace A - matTrace B :=
  finSum_sub _ _

private theorem matTrace_scale_ring {n : Nat} {S : Type} [CommRingOps S] (c : S) (A : Mat n n S) :
    matTrace (matScale c A) = c * matTrace A :=
  finSum_mul_left c _

private theorem matMul_add_right_ring {m k n : Nat} {S : Type} [CommRingOps S]
    (P : Mat m k S) (A B : Mat k n S) :
    matMul P (matAdd A B) = matAdd (matMul P A) (matMul P B) := by
  funext i j; unfold matMul matAdd
  rw [← finSum_add]
  exact finSum_congr (fun l => left_distrib _ _ _)

private theorem matMul_sub_right_ring {m k n : Nat} {S : Type} [CommRingOps S]
    (P : Mat m k S) (A B : Mat k n S) :
    matMul P (matSub A B) = matSub (matMul P A) (matMul P B) := by
  funext i j; unfold matMul matSub
  rw [← finSum_sub]
  exact finSum_congr (fun l => mul_sub _ _ _)

private theorem matMul_scale_right_ring {m k n : Nat} {S : Type} [CommRingOps S]
    (P : Mat m k S) (c : S) (A : Mat k n S) :
    matMul P (matScale c A) = matScale c (matMul P A) := by
  funext i j; unfold matMul matScale
  rw [← finSum_mul_left]
  exact finSum_congr (fun l => by poly_ring_r)

/-- Third-order trace recurrence `2 * tr(M^{k+3}) + tr(M^{k+2}) - tr(M^{k+1}) - 2 * tr(M^k) = 0`. -/
theorem matTrace_rot3Pow_recurrence (k : Nat) :
    intCast 2 * matTrace (rot3Pow (k + 3)) + matTrace (rot3Pow (k + 2)) -
      matTrace (rot3Pow (k + 1)) - intCast 2 * matTrace (rot3Pow k) = 0 := by
  let P := rot3Pow k
  let M := rot3DyadicQ
  let CH := matSub (matSub (matAdd (matScale (intCast 2) (matMul (matMul M M) M))
    (matMul M M)) M) (matScale (intCast 2) (matId 3))
  have hCH0 : CH = matZero 3 3 := rot3DyadicQ_cayley_hamilton
  have hmul0 : matTrace (matMul P CH) = 0 := by
    rw [hCH0]
    unfold matTrace matMul matZero
    exact finSum_eq_zero (fun _ => finSum_eq_zero (fun _ => mul_zero _))
  have hp1 : matMul P M = rot3Pow (k + 1) := rfl
  have hp2 : matMul P (matMul M M) = rot3Pow (k + 2) :=
    (matMul_assoc P M M).symm
  have hp3 : matMul P (matMul (matMul M M) M) = rot3Pow (k + 3) := by
    change matMul P (matMul (matMul M M) M) = matMul (rot3Pow (k + 2)) M
    rw [← hp2, ← matMul_assoc P (matMul M M) M]
  have hexp : matMul P CH =
      matSub (matSub (matAdd (matScale (intCast 2) (rot3Pow (k + 3))) (rot3Pow (k + 2)))
        (rot3Pow (k + 1))) (matScale (intCast 2) P) := by
    dsimp only [CH]
    rw [matMul_sub_right_ring, matMul_sub_right_ring, matMul_add_right_ring,
        matMul_scale_right_ring, matMul_scale_right_ring,
        hp3, hp2, hp1, matMul_id_right]
  rw [hexp, matTrace_sub_ring, matTrace_sub_ring, matTrace_add_ring,
      matTrace_scale_ring, matTrace_scale_ring] at hmul0
  exact hmul0

/-- Scaled Chebyshev sequence `chebRot3 k = 2^k * (2 cos(k θ))` at `cos θ = -3/4`:
    `c_0 = 2`, `c_1 = -3`, `c_{k+2} = -3 * c_{k+1} - 4 * c_k`. -/
def chebRot3 : Nat → Int
  | 0 => 2
  | 1 => -3
  | k + 2 => -3 * chebRot3 (k + 1) - 4 * chebRot3 k

/-- Every term `chebRot3 k` for `k ≥ 1` is an odd integer (`chebRot3 k % 2 = 1`). -/
theorem chebRot3_odd_of_pos : ∀ k : Nat, 1 ≤ k → chebRot3 k % 2 = 1
  | 0, hk => absurd hk (by decide)
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := chebRot3_odd_of_pos (k + 1) (by omega)
      unfold chebRot3
      omega

private theorem mk_rat_add (a b : Int) (k : Nat) :
    DyadicQ.mk ⟨a, 0, k⟩ + DyadicQ.mk ⟨b, 0, k⟩ = DyadicQ.mk ⟨a + b, 0, k⟩ := by
  rw [← DyadicQ.mk_add]
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  refine Dyadic.equiv_trans (Dyadic.add_spec _ _) ?_
  constructor <;> dsimp only <;> rw [Dyadic.pow2Int_add] <;> poly_ring_r

private theorem mk_rat_sub (a b : Int) (k : Nat) :
    DyadicQ.mk ⟨a, 0, k⟩ - DyadicQ.mk ⟨b, 0, k⟩ = DyadicQ.mk ⟨a - b, 0, k⟩ := by
  rw [← DyadicQ.mk_sub]
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  refine Dyadic.equiv_trans (Dyadic.add_spec _ _) ?_
  constructor <;> dsimp only [Dyadic.neg] <;> rw [Dyadic.pow2Int_add] <;> poly_ring_r

private theorem mk_rat_shift (a : Int) (k d : Nat) :
    DyadicQ.mk ⟨a, 0, k⟩ = DyadicQ.mk ⟨a * Dyadic.pow2Int d, 0, k + d⟩ := by
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  constructor <;> dsimp only <;> rw [Dyadic.pow2Int_add] <;> poly_ring_r

private theorem mk_rat_two_mul_succ (a : Int) (k : Nat) :
    intCast 2 * DyadicQ.mk ⟨a, 0, k + 1⟩ = DyadicQ.mk ⟨a, 0, k⟩ := by
  have htwo : (intCast 2 : DyadicQ) = DyadicQ.mk ⟨2, 0, 0⟩ := by decide
  rw [htwo, ← DyadicQ.mk_mul]
  apply (DyadicQ.mk_eq_mk_iff _ _).mpr
  have hp : Dyadic.pow2Int (0 + (k + 1)) = Dyadic.pow2Int k * 2 := by
    rw [Nat.zero_add, Dyadic.pow2Int_succ]
  constructor <;> dsimp [Dyadic.mul] <;> rw [hp] <;> poly_ring_r

/-- Exact rational-dyadic closed form for `matTrace (rot3Pow k)` for ALL `k : Nat`:
    `matTrace (rot3Pow k) = (2^k + chebRot3 k) / 2^k`. -/
theorem matTrace_rot3Pow_closed_form (k : Nat) :
    matTrace (rot3Pow k) = DyadicQ.mk ⟨Dyadic.pow2Int k + chebRot3 k, 0, k⟩ := by
  suffices htriple : ∀ n : Nat,
      matTrace (rot3Pow n) = DyadicQ.mk ⟨Dyadic.pow2Int n + chebRot3 n, 0, n⟩ ∧
      matTrace (rot3Pow (n + 1)) =
        DyadicQ.mk ⟨Dyadic.pow2Int (n + 1) + chebRot3 (n + 1), 0, n + 1⟩ ∧
      matTrace (rot3Pow (n + 2)) =
        DyadicQ.mk ⟨Dyadic.pow2Int (n + 2) + chebRot3 (n + 2), 0, n + 2⟩ from
    (htriple k).1
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ n ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      refine ⟨ih1, ih2, ?_⟩
      have hrec := matTrace_rot3Pow_recurrence n
      rw [ih0, ih1, ih2] at hrec
      let target : Dyadic := ⟨Dyadic.pow2Int (n + 3) + chebRot3 (n + 3), 0, n + 3⟩
      have hpred :
          intCast 2 * DyadicQ.mk target +
            DyadicQ.mk ⟨Dyadic.pow2Int (n + 2) + chebRot3 (n + 2), 0, n + 2⟩ -
            DyadicQ.mk ⟨Dyadic.pow2Int (n + 1) + chebRot3 (n + 1), 0, n + 1⟩ -
            intCast 2 * DyadicQ.mk ⟨Dyadic.pow2Int n + chebRot3 n, 0, n⟩ = 0 := by
        have ht3 : intCast 2 * DyadicQ.mk target =
            DyadicQ.mk ⟨Dyadic.pow2Int (n + 3) + chebRot3 (n + 3), 0, n + 2⟩ :=
          mk_rat_two_mul_succ _ (n + 2)
        have ht1 : DyadicQ.mk ⟨Dyadic.pow2Int (n + 1) + chebRot3 (n + 1), 0, n + 1⟩ =
            DyadicQ.mk ⟨(Dyadic.pow2Int (n + 1) + chebRot3 (n + 1)) * 2, 0, n + 2⟩ :=
          mk_rat_shift _ (n + 1) 1
        have ht0 : intCast 2 * DyadicQ.mk ⟨Dyadic.pow2Int n + chebRot3 n, 0, n⟩ =
            DyadicQ.mk ⟨8 * (Dyadic.pow2Int n + chebRot3 n), 0, n + 2⟩ := by
          have hs0 := mk_rat_shift (Dyadic.pow2Int n + chebRot3 n) n 3
          have hp3 : Dyadic.pow2Int 3 = 8 := rfl
          rw [hs0, hp3,
              show (Dyadic.pow2Int n + chebRot3 n) * 8 = 8 * (Dyadic.pow2Int n + chebRot3 n) by
                omega]
          exact mk_rat_two_mul_succ _ (n + 2)
        rw [ht3, ht1, ht0, mk_rat_add, mk_rat_sub, mk_rat_sub]
        have hp1 : Dyadic.pow2Int (n + 1) = Dyadic.pow2Int n * 2 := Dyadic.pow2Int_add n 1
        have hp2 : Dyadic.pow2Int (n + 2) = Dyadic.pow2Int n * 4 := Dyadic.pow2Int_add n 2
        have hp3 : Dyadic.pow2Int (n + 3) = Dyadic.pow2Int n * 8 := Dyadic.pow2Int_add n 3
        have hc2 : chebRot3 (n + 2) = -3 * chebRot3 (n + 1) - 4 * chebRot3 n := rfl
        have hc3 : chebRot3 (n + 3) = -3 * chebRot3 (n + 2) - 4 * chebRot3 (n + 1) := rfl
        have hnum0 :
            Dyadic.pow2Int (n + 3) + chebRot3 (n + 3) +
              (Dyadic.pow2Int (n + 2) + chebRot3 (n + 2)) -
              (Dyadic.pow2Int (n + 1) + chebRot3 (n + 1)) * 2 -
              8 * (Dyadic.pow2Int n + chebRot3 n) = 0 := by omega
        rw [hnum0, ← DyadicQ.mk_zero]
        exact (DyadicQ.mk_eq_mk_iff _ _).mpr ⟨by simp [Dyadic.zero], by simp [Dyadic.zero]⟩
      have hdiff : intCast 2 * (matTrace (rot3Pow (n + 3)) - DyadicQ.mk target) = 0 := by
        calc intCast 2 * (matTrace (rot3Pow (n + 3)) - DyadicQ.mk target)
            = (intCast 2 * matTrace (rot3Pow (n + 3)) +
                DyadicQ.mk ⟨Dyadic.pow2Int (n + 2) + chebRot3 (n + 2), 0, n + 2⟩ -
                DyadicQ.mk ⟨Dyadic.pow2Int (n + 1) + chebRot3 (n + 1), 0, n + 1⟩ -
                intCast 2 * DyadicQ.mk ⟨Dyadic.pow2Int n + chebRot3 n, 0, n⟩) -
              (intCast 2 * DyadicQ.mk target +
                DyadicQ.mk ⟨Dyadic.pow2Int (n + 2) + chebRot3 (n + 2), 0, n + 2⟩ -
                DyadicQ.mk ⟨Dyadic.pow2Int (n + 1) + chebRot3 (n + 1), 0, n + 1⟩ -
                intCast 2 * DyadicQ.mk ⟨Dyadic.pow2Int n + chebRot3 n, 0, n⟩) := by poly_ring_r
          _ = 0 := by rw [hrec, hpred, sub_self]
      have h2ne : (intCast 2 : DyadicQ) ≠ 0 := by decide
      have hsub0 : matTrace (rot3Pow (n + 3)) - DyadicQ.mk target = 0 :=
        (LinearOrderedCommRing.mul_eq_zero hdiff).resolve_left h2ne
      exact (sub_eq_zero_iff _ _).mp hsub0

/-- Exact `sdeQ` of the trace of `rot3Pow k`: `sdeQ (matTrace (rot3Pow k)) = 2 * k` for ALL `k`. -/
theorem sdeQ_matTrace_rot3Pow (k : Nat) :
    sdeQ (matTrace (rot3Pow k)) = 2 * k := by
  rw [matTrace_rot3Pow_closed_form k, sdeQ_mk]
  cases k with
  | zero => decide
  | succ m =>
      let r : Dyadic := ⟨Dyadic.pow2Int (m + 1) + chebRot3 (m + 1), 0, m + 1⟩
      have hodd_a : r.a % 2 = 1 := by
        dsimp only [r]
        have hp : Dyadic.pow2Int (m + 1) = Dyadic.pow2Int m * 2 := Dyadic.pow2Int_succ m
        have hc : chebRot3 (m + 1) % 2 = 1 := chebRot3_odd_of_pos (m + 1) (by omega)
        rw [hp]
        omega
      have hred : Dyadic.IsReduced r := by
        right
        intro ⟨ha, _⟩
        rw [hodd_a] at ha
        omega
      have hreq : Dyadic.reduce r = r := Dyadic.reduce_eq_self_of_isReduced hred
      change Dyadic.sde r = 2 * (m + 1)
      unfold Dyadic.sde
      rw [hreq]
      have hk_ne : r.k ≠ 0 := by dsimp [r]; omega
      have ha_ne : r.a % 2 ≠ 0 := by rw [hodd_a]; decide
      simp only [hk_ne, ha_ne, ↓reduceIte]
      rfl

/-- **`rot3Pow_sde_strict_growth`**:
    For every `k : Nat`, `maxEntrySde (rot3Pow k) = 2 * k` (hence `≥ 2 * k` and strictly
    growing `maxEntrySde (rot3Pow k) < maxEntrySde (rot3Pow (k + 1))`). -/
theorem rot3Pow_sde_strict_growth (k : Nat) :
    maxEntrySde (rot3Pow k) = 2 * k ∧
    2 * k ≤ maxEntrySde (rot3Pow k) ∧
    maxEntrySde (rot3Pow k) < maxEntrySde (rot3Pow (k + 1)) := by
  have heq : ∀ n : Nat, maxEntrySde (rot3Pow n) = 2 * n := fun n =>
    Nat.le_antisymm (maxEntrySde_rot3Pow_le n)
      (by rw [← sdeQ_matTrace_rot3Pow n]; exact sdeQ_matTrace_le_maxEntrySde (rot3Pow n))
  rw [heq k, heq (k + 1)]
  exact ⟨rfl, Nat.le_refl _, by omega⟩

/-- `rot3Pow` is injective (`rot3DyadicQ` has infinite order in `SO(3, DyadicQ)`). -/
theorem rot3Pow_injective {i j : Nat} (h : rot3Pow i = rot3Pow j) : i = j := by
  have hs := congrArg maxEntrySde h
  rw [(rot3Pow_sde_strict_growth i).1, (rot3Pow_sde_strict_growth j).1] at hs
  omega

/-- **`unbounded_sde_on_O3_dyadic`**:
    For every valuation bound `B : Nat`, there exists an exact `3 × 3` orthogonal matrix in
    `O(3, DyadicQ)` whose entrywise `sde` exceeds `B`. -/
theorem unbounded_sde_on_O3_dyadic (B : Nat) :
    ∃ U : Mat 3 3 DyadicQ, IsOrthogonalMat U ∧ B < maxEntrySde U :=
  ⟨rot3Pow (B + 1), rot3Pow_orthogonal (B + 1), by
    rw [(rot3Pow_sde_strict_growth (B + 1)).1]; omega⟩

/-- Two-qubit (`4 × 4`) block embedding `rot3Pow k ⊕ [1] ∈ O(4, DyadicQ)` with `maxEntrySde = 2k`. -/
def rot4Pow (k : Nat) : Mat 4 4 DyadicQ :=
  matDirectSum (rot3Pow k) (matId 1)

private theorem matDirectSum_castAdd_castAdd {d e : Nat} {S : Type} [Zero S]
    (A : Mat d d S) (B : Mat e e S) (i j : Fin d) :
    matDirectSum A B (Fin.castAdd e i) (Fin.castAdd e j) = A i j := by
  simp only [matDirectSum, blockMat, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte]

private theorem matDirectSum_castAdd_natAdd {d e : Nat} {S : Type} [Zero S]
    (A : Mat d d S) (B : Mat e e S) (i : Fin d) (j : Fin e) :
    matDirectSum A B (Fin.castAdd e i) (Fin.natAdd d j) = 0 := by
  have hnj : ¬ (Fin.natAdd d j).val < d := by simp [Fin.natAdd]
  simp only [matDirectSum, blockMat, Fin.val_castAdd, i.isLt, hnj, ↓reduceDIte, matZero]

private theorem matDirectSum_natAdd_castAdd {d e : Nat} {S : Type} [Zero S]
    (A : Mat d d S) (B : Mat e e S) (i : Fin e) (j : Fin d) :
    matDirectSum A B (Fin.natAdd d i) (Fin.castAdd e j) = 0 := by
  have hni : ¬ (Fin.natAdd d i).val < d := by simp [Fin.natAdd]
  simp only [matDirectSum, blockMat, hni, Fin.val_castAdd, j.isLt, ↓reduceDIte, matZero]

private theorem matDirectSum_natAdd_natAdd {d e : Nat} {S : Type} [Zero S]
    (A : Mat d d S) (B : Mat e e S) (i j : Fin e) :
    matDirectSum A B (Fin.natAdd d i) (Fin.natAdd d j) = B i j := by
  have hni : ¬ (Fin.natAdd d i).val < d := by simp [Fin.natAdd]
  have hnj : ¬ (Fin.natAdd d j).val < d := by simp [Fin.natAdd]
  have hi_eq : (⟨(Fin.natAdd d i).val - d, by have := (Fin.natAdd d i).isLt; omega⟩ : Fin e) = i := by
    ext; simp [Fin.natAdd]
  have hj_eq : (⟨(Fin.natAdd d j).val - d, by have := (Fin.natAdd d j).isLt; omega⟩ : Fin e) = j := by
    ext; simp [Fin.natAdd]
  simp only [matDirectSum, blockMat, hni, hnj, ↓reduceDIte, hi_eq, hj_eq]

private theorem matDirectSum_mul {d e : Nat} {S : Type} [CommRingOps S]
    (A1 A2 : Mat d d S) (B1 B2 : Mat e e S) :
    matMul (matDirectSum A1 B1) (matDirectSum A2 B2) =
      matDirectSum (matMul A1 A2) (matMul B1 B2) := by
  funext i j
  change finSum (fun l : Fin (d + e) => _) = _
  rw [finSum_split]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · let i' : Fin d := ⟨i.val, hi⟩
    let j' : Fin d := ⟨j.val, hj⟩
    have hieq : i = Fin.castAdd e i' := by ext; rfl
    have hjeq : j = Fin.castAdd e j' := by ext; rfl
    rw [hieq, hjeq, matDirectSum_castAdd_castAdd]
    have h1 : finSum (fun a : Fin d =>
        matDirectSum A1 B1 (Fin.castAdd e i') (Fin.castAdd e a) *
        matDirectSum A2 B2 (Fin.castAdd e a) (Fin.castAdd e j')) = matMul A1 A2 i' j' :=
      finSum_congr (fun a => by rw [matDirectSum_castAdd_castAdd, matDirectSum_castAdd_castAdd])
    have h2 : finSum (fun b : Fin e =>
        matDirectSum A1 B1 (Fin.castAdd e i') (Fin.natAdd d b) *
        matDirectSum A2 B2 (Fin.natAdd d b) (Fin.castAdd e j')) = 0 :=
      finSum_eq_zero (fun b => by rw [matDirectSum_castAdd_natAdd, zero_mul])
    rw [h1, h2, add_zero]
  · let i' : Fin d := ⟨i.val, hi⟩
    let j' : Fin e := ⟨j.val - d, by have := j.isLt; omega⟩
    have hieq : i = Fin.castAdd e i' := by ext; rfl
    have hjeq : j = Fin.natAdd d j' := by ext; dsimp [Fin.natAdd, j']; omega
    rw [hieq, hjeq, matDirectSum_castAdd_natAdd]
    have h1 : finSum (fun a : Fin d =>
        matDirectSum A1 B1 (Fin.castAdd e i') (Fin.castAdd e a) *
        matDirectSum A2 B2 (Fin.castAdd e a) (Fin.natAdd d j')) = 0 :=
      finSum_eq_zero (fun a => by rw [matDirectSum_castAdd_natAdd, mul_zero])
    have h2 : finSum (fun b : Fin e =>
        matDirectSum A1 B1 (Fin.castAdd e i') (Fin.natAdd d b) *
        matDirectSum A2 B2 (Fin.natAdd d b) (Fin.natAdd d j')) = 0 :=
      finSum_eq_zero (fun b => by rw [matDirectSum_castAdd_natAdd, zero_mul])
    rw [h1, h2, add_zero]
  · let i' : Fin e := ⟨i.val - d, by have := i.isLt; omega⟩
    let j' : Fin d := ⟨j.val, hj⟩
    have hieq : i = Fin.natAdd d i' := by ext; dsimp [Fin.natAdd, i']; omega
    have hjeq : j = Fin.castAdd e j' := by ext; rfl
    rw [hieq, hjeq, matDirectSum_natAdd_castAdd]
    have h1 : finSum (fun a : Fin d =>
        matDirectSum A1 B1 (Fin.natAdd d i') (Fin.castAdd e a) *
        matDirectSum A2 B2 (Fin.castAdd e a) (Fin.castAdd e j')) = 0 :=
      finSum_eq_zero (fun a => by rw [matDirectSum_natAdd_castAdd, zero_mul])
    have h2 : finSum (fun b : Fin e =>
        matDirectSum A1 B1 (Fin.natAdd d i') (Fin.natAdd d b) *
        matDirectSum A2 B2 (Fin.natAdd d b) (Fin.castAdd e j')) = 0 :=
      finSum_eq_zero (fun b => by rw [matDirectSum_natAdd_castAdd, mul_zero])
    rw [h1, h2, add_zero]
  · let i' : Fin e := ⟨i.val - d, by have := i.isLt; omega⟩
    let j' : Fin e := ⟨j.val - d, by have := j.isLt; omega⟩
    have hieq : i = Fin.natAdd d i' := by ext; dsimp [Fin.natAdd, i']; omega
    have hjeq : j = Fin.natAdd d j' := by ext; dsimp [Fin.natAdd, j']; omega
    rw [hieq, hjeq, matDirectSum_natAdd_natAdd]
    have h1 : finSum (fun a : Fin d =>
        matDirectSum A1 B1 (Fin.natAdd d i') (Fin.castAdd e a) *
        matDirectSum A2 B2 (Fin.castAdd e a) (Fin.natAdd d j')) = 0 :=
      finSum_eq_zero (fun a => by rw [matDirectSum_natAdd_castAdd, zero_mul])
    have h2 : finSum (fun b : Fin e =>
        matDirectSum A1 B1 (Fin.natAdd d i') (Fin.natAdd d b) *
        matDirectSum A2 B2 (Fin.natAdd d b) (Fin.natAdd d j')) = matMul B1 B2 i' j' :=
      finSum_congr (fun b => by rw [matDirectSum_natAdd_natAdd, matDirectSum_natAdd_natAdd])
    rw [h1, h2, zero_add]

theorem rot4Pow_orthogonal_and_sde (k : Nat) :
    IsOrthogonalMat (rot4Pow k) ∧ 2 * k ≤ maxEntrySde (rot4Pow k) := by
  obtain ⟨hL, hR⟩ := rot3Pow_orthogonal k
  have ht : transpose (rot4Pow k) = matDirectSum (transpose (rot3Pow k)) (matId 1) := by
    funext i j
    unfold rot4Pow transpose
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · let i' : Fin 3 := ⟨i.val, hi⟩; let j' : Fin 3 := ⟨j.val, hj⟩
      have hieq : i = Fin.castAdd 1 i' := by ext; rfl
      have hjeq : j = Fin.castAdd 1 j' := by ext; rfl
      rw [hieq, hjeq, matDirectSum_castAdd_castAdd, matDirectSum_castAdd_castAdd]
    · let i' : Fin 3 := ⟨i.val, hi⟩; let j' : Fin 1 := ⟨j.val - 3, by have := j.isLt; omega⟩
      have hieq : i = Fin.castAdd 1 i' := by ext; rfl
      have hjeq : j = Fin.natAdd 3 j' := by ext; dsimp [Fin.natAdd, j']; omega
      rw [hieq, hjeq, matDirectSum_natAdd_castAdd, matDirectSum_castAdd_natAdd]
    · let i' : Fin 1 := ⟨i.val - 3, by have := i.isLt; omega⟩; let j' : Fin 3 := ⟨j.val, hj⟩
      have hieq : i = Fin.natAdd 3 i' := by ext; dsimp [Fin.natAdd, i']; omega
      have hjeq : j = Fin.castAdd 1 j' := by ext; rfl
      rw [hieq, hjeq, matDirectSum_castAdd_natAdd, matDirectSum_natAdd_castAdd]
    · let i' : Fin 1 := ⟨i.val - 3, by have := i.isLt; omega⟩
      let j' : Fin 1 := ⟨j.val - 3, by have := j.isLt; omega⟩
      have hieq : i = Fin.natAdd 3 i' := by ext; dsimp [Fin.natAdd, i']; omega
      have hjeq : j = Fin.natAdd 3 j' := by ext; dsimp [Fin.natAdd, j']; omega
      rw [hieq, hjeq, matDirectSum_natAdd_natAdd, matDirectSum_natAdd_natAdd]
      have hij : i' = j' := by ext; have := i'.isLt; have := j'.isLt; omega
      rw [hij]
  have hid4 : matDirectSum (matId 3 : Mat 3 3 DyadicQ) (matId 1) = matId 4 := by
    funext i j; revert i j; decide
  have horth : IsOrthogonalMat (rot4Pow k) := by
    unfold IsOrthogonalMat
    rw [ht]
    unfold rot4Pow
    rw [matDirectSum_mul, matDirectSum_mul, hL, hR, matMul_id_left, hid4]
    exact ⟨rfl, rfl⟩
  refine ⟨horth, ?_⟩
  rw [← (rot3Pow_sde_strict_growth k).1, maxEntrySde_le_iff]
  intro i j
  have heq : rot3Pow k i j = rot4Pow k (Fin.castAdd 1 i) (Fin.castAdd 1 j) :=
    (matDirectSum_castAdd_castAdd (rot3Pow k) (matId 1) i j).symm
  rw [heq]
  exact sdeQ_entry_le_maxEntrySde (rot4Pow k) _ _

/-! #### Contrast 3: Identity Perturbation Discontinuity, Computable `τ`-Bit Rounding, & `O(3)` Evasion -/

private theorem dyadic_nonneg_of_nonneg_ab {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : Nat) :
    LinearOrderedCommRing.le 0 (DyadicQ.mk ⟨a, b, k⟩) := by
  if ha0 : a = 0 then
    if hb0 : b = 0 then
      right
      have heq : (⟨a, b, k⟩ : Dyadic) ≈ Dyadic.zero := by
        constructor <;> simp [Dyadic.zero, ha0, hb0]
      exact ((DyadicQ.mk_eq_mk_iff _ _).mpr heq).symm
    else
      left
      have hsub : DyadicQ.mk ⟨a, b, k⟩ - 0 = DyadicQ.mk ⟨a, b, k⟩ := sub_zero _
      change DyadicQ.isPos (DyadicQ.mk ⟨a, b, k⟩ - 0)
      rw [hsub]
      change 0 < Dyadic.sgnSq a + 2 * Dyadic.sgnSq b
      unfold Dyadic.sgnSq
      simp only [ha, hb, ↓reduceIte]
      have hb_pos : 0 < b := by omega
      have hb2 : 0 < b * b := Int.mul_pos hb_pos hb_pos
      subst ha0; omega
  else
    left
    have hsub : DyadicQ.mk ⟨a, b, k⟩ - 0 = DyadicQ.mk ⟨a, b, k⟩ := sub_zero _
    change DyadicQ.isPos (DyadicQ.mk ⟨a, b, k⟩ - 0)
    rw [hsub]
    change 0 < Dyadic.sgnSq a + 2 * Dyadic.sgnSq b
    unfold Dyadic.sgnSq
    simp only [ha, hb, ↓reduceIte]
    have ha_pos : 0 < a := by omega
    have ha2 : 0 < a * a := Int.mul_pos ha_pos ha_pos
    have hb2 : 0 ≤ b * b := Int.mul_nonneg hb hb
    omega

/-- **`dyadic_identity_perturbation_unbounded_sde`**:
    For every precision `k : Nat`, perturbing the `(0, 0)` entry of `I_2` by `2^{-(k+1)}` produces
    a matrix `U_k : Mat 2 2 DyadicQ` satisfying `lInfClose (2^{-k}) (matId 2) U_k` while jumping
    from `maxEntrySde (matId 2) = 0` to `maxEntrySde U_k = 2 * (k + 1)`. -/
theorem dyadic_identity_perturbation_unbounded_sde (k : Nat) :
    let U_k : Mat 2 2 DyadicQ := fun i j =>
      matId 2 i j + (if i = 0 ∧ j = 0 then DyadicQ.mk ⟨1, 0, k + 1⟩ else 0)
    lInfClose (DyadicQ.mk ⟨1, 0, k⟩) (matId 2) U_k ∧
    maxEntrySde (matId 2) = 0 ∧
    maxEntrySde U_k = 2 * (k + 1) := by
  intro U_k
  have hpow : Dyadic.pow2Int (k + 1) = Dyadic.pow2Int k * 2 := Dyadic.pow2Int_succ k
  have h0_le_eps : le 0 (DyadicQ.mk ⟨1, 0, k⟩) :=
    dyadic_nonneg_of_nonneg_ab (by decide) (by decide) k
  have hhalf_le : le (DyadicQ.mk ⟨1, 0, k + 1⟩) (DyadicQ.mk ⟨1, 0, k⟩) := by
    rw [le_iff_sub_nonneg]
    have hdiff : DyadicQ.mk ⟨1, 0, k⟩ - DyadicQ.mk ⟨1, 0, k + 1⟩ =
        DyadicQ.mk ⟨1, 0, k + 1⟩ := by
      rw [← DyadicQ.mk_sub]
      apply (DyadicQ.mk_eq_mk_iff _ _).mpr
      constructor <;> dsimp only [Dyadic.sub, Dyadic.add, Dyadic.neg]
      · have hle : k ≤ k + 1 := Nat.le_succ k
        have hsub1 : k + 1 - k = 1 := by omega
        simp only [hle, hsub1, ↓reduceIte]
        rfl
      · have hle : k ≤ k + 1 := Nat.le_succ k
        simp only [hle, ↓reduceIte]
        poly_ring_r
    rw [hdiff]
    exact dyadic_nonneg_of_nonneg_ab (by decide) (by decide) (k + 1)
  have hclose : lInfClose (DyadicQ.mk ⟨1, 0, k⟩) (matId 2) U_k := by
    intro i j
    dsimp only [U_k]
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show matId 2 0 0 - (matId 2 0 0 + DyadicQ.mk ⟨1, 0, k + 1⟩) =
            -DyadicQ.mk ⟨1, 0, k + 1⟩ by poly_ring_r]
      apply absLe_neg
      refine absLe_mono ?_ hhalf_le
      refine ⟨?_, le_refl _⟩
      have h0 : le 0 (DyadicQ.mk ⟨1, 0, k + 1⟩) :=
        dyadic_nonneg_of_nonneg_ab (by decide) (by decide) (k + 1)
      have h2 := add_le_add_ord h0 h0
      rw [add_zero] at h2
      rw [le_iff_sub_nonneg, show DyadicQ.mk ⟨1, 0, k + 1⟩ - -DyadicQ.mk ⟨1, 0, k + 1⟩ =
            DyadicQ.mk ⟨1, 0, k + 1⟩ + DyadicQ.mk ⟨1, 0, k + 1⟩ by poly_ring_r]
      exact h2
    · simp only [hij, ↓reduceIte, add_zero, sub_self]
      exact absLe_mono absLe_refl_zero h0_le_eps
  have hsde00 : sdeQ (U_k 0 0) = 2 * (k + 1) := by
    have heq00 : U_k 0 0 = DyadicQ.mk ⟨Dyadic.pow2Int (k + 1) + 1, 0, k + 1⟩ := by
      change (1 : DyadicQ) + DyadicQ.mk ⟨1, 0, k + 1⟩ = _
      have h1_shift : (1 : DyadicQ) = DyadicQ.mk ⟨Dyadic.pow2Int (k + 1), 0, k + 1⟩ := by
        change DyadicQ.mk ⟨1, 0, 0⟩ = _
        simpa [Nat.zero_add] using mk_rat_shift 1 0 (k + 1)
      rw [h1_shift, mk_rat_add]
    rw [heq00, sdeQ_mk]
    let r : Dyadic := ⟨Dyadic.pow2Int (k + 1) + 1, 0, k + 1⟩
    have hodd : r.a % 2 = 1 := by
      dsimp only [r]; rw [hpow]; omega
    have hred : Dyadic.reduce r = r :=
      Dyadic.reduce_eq_self_of_isReduced (Or.inr (fun ⟨ha, _⟩ => by rw [hodd] at ha; omega))
    change Dyadic.sde r = 2 * (k + 1)
    unfold Dyadic.sde
    rw [hred]
    have hk_ne : r.k ≠ 0 := by dsimp [r]; omega
    have ha_ne : r.a % 2 ≠ 0 := by rw [hodd]; decide
    simp only [hk_ne, ha_ne, ↓reduceIte]
    rfl
  refine ⟨hclose, maxEntrySde_matId 2, Nat.le_antisymm ?_ ?_⟩
  · rw [maxEntrySde_le_iff]
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩; rw [hsde00]; exact Nat.le_refl _
    · have h01 : U_k i j = matId 2 i j := by
        dsimp only [U_k]; simp [hij, add_zero]
      rw [h01]
      dsimp only [matId]
      split <;> simp
  · rw [← hsde00]
    exact sdeQ_entry_le_maxEntrySde U_k 0 0

/-- Self-contained constructive integer square root `⌊sqrt(n)⌋` on `Nat`. -/
def natSqrt : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let s := natSqrt n
      if (s + 1) * (s + 1) ≤ n + 1 then s + 1 else s

theorem natSqrt_spec (n : Nat) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
      simp only [natSqrt]
      split
      · rename_i hle
        have heq : (natSqrt n + 1) * (natSqrt n + 1) = n + 1 := by omega
        refine ⟨hle, ?_⟩
        calc n + 1 = (natSqrt n + 1) * (natSqrt n + 1) := heq.symm
          _ < (natSqrt n + 1 + 1) * (natSqrt n + 1 + 1) := by
              have hexp : (natSqrt n + 1 + 1) * (natSqrt n + 1 + 1) =
                  (natSqrt n + 1) * (natSqrt n + 1) + 2 * (natSqrt n + 1) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              omega
      · rename_i hnle
        exact ⟨Nat.le_trans ih.1 (Nat.le_succ n), by omega⟩

/-- Constructive integer floor `⌊v * sqrt(2)⌋` for `v : Int`. -/
def intFloorSqrt2 (v : Int) : Int :=
  if 0 ≤ v then
    let u := v.toNat
    (natSqrt (2 * u * u) : Int)
  else
    let u := (-v).toNat
    (-((natSqrt (2 * u * u) + 1 : Nat) : Int))

theorem intFloorSqrt2_spec (v : Int) :
    le 0 (DyadicQ.mk ⟨-intFloorSqrt2 v, v, 0⟩) ∧
    le (DyadicQ.mk ⟨-intFloorSqrt2 v, v, 0⟩) 1 := by
  have nonneg_case : ∀ u : Nat,
      le 0 (DyadicQ.mk ⟨-(natSqrt (2 * u * u) : Int), (u : Int), 0⟩) ∧
      0 < DyadicQ.mk ⟨((natSqrt (2 * u * u) + 1 : Nat) : Int), -(u : Int), 0⟩ := by
    intro u
    let s := natSqrt (2 * u * u)
    obtain ⟨hlo, hhi⟩ := natSqrt_spec (2 * u * u)
    have hlo_int : (s : Int) * (s : Int) ≤ 2 * ((u : Int) * (u : Int)) := by
      have hcast : ((s * s : Nat) : Int) ≤ ((2 * u * u : Nat) : Int) := Int.ofNat_le.mpr hlo
      simpa [Int.natCast_mul, Int.mul_assoc] using hcast
    have hhi_int : 2 * ((u : Int) * (u : Int)) < ((s + 1 : Nat) : Int) * ((s + 1 : Nat) : Int) := by
      have hcast : ((2 * u * u : Nat) : Int) < (((s + 1) * (s + 1) : Nat) : Int) :=
        Int.ofNat_lt.mpr hhi
      simpa [Int.natCast_mul, Int.mul_assoc] using hcast
    refine ⟨?_, ?_⟩
    · by_cases heq : (s : Int) * (s : Int) = 2 * ((u : Int) * (u : Int))
      · obtain ⟨hs0, hu0⟩ := int_sq_eq_two_sq heq
        right
        apply ((DyadicQ.mk_eq_mk_iff _ _).mpr ?_).symm
        constructor
        · change -(s : Int) * 1 = 0 * 1
          rw [hs0]; rfl
        · change (u : Int) * 1 = 0 * 1
          rw [hu0]
      · left
        have hsub0 : DyadicQ.mk ⟨-(s : Int), (u : Int), 0⟩ - 0 =
            DyadicQ.mk ⟨-(s : Int), (u : Int), 0⟩ := sub_zero _
        change DyadicQ.isPos (DyadicQ.mk ⟨-(s : Int), (u : Int), 0⟩ - 0)
        rw [hsub0]
        change 0 < Dyadic.sgnSq (-(s : Int)) + 2 * Dyadic.sgnSq (u : Int)
        unfold Dyadic.sgnSq
        by_cases hsz : s = 0
        · have hu_ne : u ≠ 0 := fun hu0 => heq (by rw [hsz, hu0]; rfl)
          have hup : 0 < (u : Int) := by omega
          have hu2 : 0 < (u : Int) * (u : Int) := Int.mul_pos hup hup
          simp only [hsz, Int.natCast_zero, Int.neg_zero, Int.le_refl, Int.natCast_nonneg, ↓reduceIte]
          omega
        · have hns : ¬ (0 ≤ -(s : Int)) := by dsimp only [s] at hsz ⊢; omega
          simp only [hns, Int.natCast_nonneg, ↓reduceIte, Int.neg_mul_neg]
          omega
    · have hsub0 : DyadicQ.mk ⟨((s + 1 : Nat) : Int), -(u : Int), 0⟩ - 0 =
          DyadicQ.mk ⟨((s + 1 : Nat) : Int), -(u : Int), 0⟩ := sub_zero _
      change DyadicQ.isPos (DyadicQ.mk ⟨((s + 1 : Nat) : Int), -(u : Int), 0⟩ - 0)
      rw [hsub0]
      change 0 < Dyadic.sgnSq ((s + 1 : Nat) : Int) + 2 * Dyadic.sgnSq (-(u : Int))
      unfold Dyadic.sgnSq
      simp only [Int.natCast_nonneg, ↓reduceIte]
      by_cases huz : u = 0
      · subst huz
        have hp : 0 < ((s + 1 : Nat) : Int) := by omega
        have hp2 := Int.mul_pos hp hp
        simp only [Int.natCast_zero, Int.neg_zero, Int.le_refl, ↓reduceIte]
        omega
      · have hnu : ¬ (0 ≤ -(u : Int)) := by omega
        simp only [hnu, ↓reduceIte, Int.neg_mul_neg]
        omega
  unfold intFloorSqrt2
  by_cases hv : 0 ≤ v
  · simp only [hv, ↓reduceIte]
    have hv_eq : ((v.toNat : Nat) : Int) = v := Int.toNat_of_nonneg hv
    obtain ⟨h1, h2⟩ := nonneg_case v.toNat
    rw [hv_eq] at h1 h2
    refine ⟨h1, Or.inl ?_⟩
    rw [← sub_pos_iff]
    have hdiff : (1 : DyadicQ) - DyadicQ.mk ⟨-(natSqrt (2 * v.toNat * v.toNat) : Int), v, 0⟩ =
        DyadicQ.mk ⟨((natSqrt (2 * v.toNat * v.toNat) + 1 : Nat) : Int), -v, 0⟩ := by
      rw [← DyadicQ.mk_one, ← DyadicQ.mk_sub]
      apply (DyadicQ.mk_eq_mk_iff _ _).mpr
      constructor <;> dsimp [Dyadic.sub, Dyadic.add, Dyadic.neg, Dyadic.one, Dyadic.pow2Int_zero] <;>
        omega
    rwa [hdiff]
  · simp only [hv, ↓reduceIte]
    have hnv : 0 ≤ -v := by omega
    have hv_eq : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg hnv
    obtain ⟨h1, h2⟩ := nonneg_case (-v).toNat
    have hv_neg : -((-v).toNat : Int) = v := by omega
    rw [hv_neg] at h2
    have hnn : -(-((natSqrt (2 * (-v).toNat * (-v).toNat) + 1 : Nat) : Int)) =
        ((natSqrt (2 * (-v).toNat * (-v).toNat) + 1 : Nat) : Int) := Int.neg_neg _
    rw [hnn]
    refine ⟨Or.inl h2, ?_⟩
    rw [le_iff_sub_nonneg]
    have hdiff : (1 : DyadicQ) -
        DyadicQ.mk ⟨((natSqrt (2 * (-v).toNat * (-v).toNat) + 1 : Nat) : Int), v, 0⟩ =
        DyadicQ.mk ⟨-(natSqrt (2 * (-v).toNat * (-v).toNat) : Int), (-v).toNat, 0⟩ := by
      rw [← DyadicQ.mk_one, ← DyadicQ.mk_sub]
      apply (DyadicQ.mk_eq_mk_iff _ _).mpr
      constructor <;> dsimp [Dyadic.sub, Dyadic.add, Dyadic.neg, Dyadic.one, Dyadic.pow2Int_zero] <;>
        omega
    rwa [hdiff]

/-- Canonical integer numerator of the `τ`-bit dyadic floor of `q : DyadicQ`. -/
def roundDyadicInt (τ : Nat) (q : DyadicQ) : Int :=
  let (ra, rb, rk) := DyadicQ.toQ q
  let u := ra * Dyadic.pow2Int τ
  let v := rb * Dyadic.pow2Int τ
  (u + intFloorSqrt2 v) / Dyadic.pow2Int rk

/-- Computable `τ`-bit dyadic floor rounder `roundDyadic τ : DyadicQ → DyadicQ`,
    mapping `q` to `m / 2^τ` (`⟨m, 0, τ⟩`). -/
def roundDyadic (τ : Nat) (q : DyadicQ) : DyadicQ :=
  DyadicQ.mk ⟨roundDyadicInt τ q, 0, τ⟩

/-- Entrywise `τ`-bit matrix truncation `mat_τ(U)` (`arXiv:2610.06826` Def. 7.1). -/
def roundMat {m n : Nat} (τ : Nat) (U : Mat m n DyadicQ) : Mat m n DyadicQ :=
  fun i j => roundDyadic τ (U i j)

private theorem reduceLoop_k_le (a b : Int) (k : Nat) :
    (Dyadic.reduceLoop a b k).k ≤ k := by
  induction k generalizing a b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      simp only [Dyadic.reduceLoop]
      split
      · exact Nat.le_trans (ih _ _) (Nat.le_succ k)
      · exact Nat.le_refl (k + 1)

theorem sdeQ_roundDyadic_le (τ : Nat) (q : DyadicQ) :
    sdeQ (roundDyadic τ q) ≤ 2 * τ := by
  unfold roundDyadic
  rw [sdeQ_mk]
  unfold Dyadic.sde Dyadic.reduce
  dsimp only
  split
  · simp [Dyadic.zero]
  · have hkle : (Dyadic.reduceLoop (roundDyadicInt τ q) 0 τ).k ≤ τ :=
      reduceLoop_k_le _ 0 τ
    split
    · exact Nat.zero_le _
    · split <;> omega

theorem maxEntrySde_roundMat_le {m n : Nat} (τ : Nat) (U : Mat m n DyadicQ) :
    maxEntrySde (roundMat τ U) ≤ 2 * τ :=
  (maxEntrySde_le_iff _ _).mpr (fun i j => sdeQ_roundDyadic_le τ (U i j))

/-- **`sde_not_tau_invariant_on_O3`**:
    For any `τ`-bit matrix rounder `trunc : Mat 3 3 DyadicQ → Mat 3 3 DyadicQ` whose outputs
    have `maxEntrySde ≤ 2 * τ` (in particular `roundMat τ`), the exact `O(3, DyadicQ)` unitary
    `U = rot3Pow (τ + 1)` has `maxEntrySde U = 2 * (τ + 1) > 2 * τ ≥ maxEntrySde (trunc U)`,
    so `maxEntrySde (trunc U) ≠ maxEntrySde U`. -/
theorem sde_not_tau_invariant_on_O3 (τ : Nat)
    (trunc : Mat 3 3 DyadicQ → Mat 3 3 DyadicQ)
    (htrunc : ∀ M : Mat 3 3 DyadicQ, maxEntrySde (trunc M) ≤ 2 * τ) :
    ∃ U : Mat 3 3 DyadicQ,
      IsOrthogonalMat U ∧
      maxEntrySde (trunc U) ≤ 2 * τ ∧
      2 * (τ + 1) ≤ maxEntrySde U ∧
      maxEntrySde (trunc U) < maxEntrySde U := by
  refine ⟨rot3Pow (τ + 1), rot3Pow_orthogonal (τ + 1), htrunc _, ?_, ?_⟩
  · rw [(rot3Pow_sde_strict_growth (τ + 1)).1]; exact Nat.le_refl _
  · have h1 := htrunc (rot3Pow (τ + 1))
    rw [(rot3Pow_sde_strict_growth (τ + 1)).1]
    omega

/-- Exact floor bracket `0 ≤ q - roundDyadic τ q ≤ 2^{-τ}` for every `q : DyadicQ`. -/
theorem roundDyadic_floor_bracket (τ : Nat) (q : DyadicQ) :
    le 0 (q - roundDyadic τ q) ∧
    le (q - roundDyadic τ q) (DyadicQ.mk ⟨1, 0, τ⟩) ∧
    absLe (q - roundDyadic τ q) (DyadicQ.mk ⟨1, 0, τ⟩) := by
  have hmk_toQ : DyadicQ.mk ⟨(DyadicQ.toQ q).1, (DyadicQ.toQ q).2.1, (DyadicQ.toQ q).2.2⟩ = q := by
    induction q using DyadicQ.ind with
    | h x =>
        change DyadicQ.mk ⟨(Dyadic.reduce x).a, (Dyadic.reduce x).b, (Dyadic.reduce x).k⟩ =
          DyadicQ.mk x
        exact (DyadicQ.mk_eq_mk_iff _ _).mpr (Dyadic.reduce_equiv x)
  let ra := (DyadicQ.toQ q).1
  let rb := (DyadicQ.toQ q).2.1
  let rk := (DyadicQ.toQ q).2.2
  let u := ra * Dyadic.pow2Int τ
  let v := rb * Dyadic.pow2Int τ
  let fl := intFloorSqrt2 v
  let Qk := Dyadic.pow2Int rk
  let m := (u + fl) / Qk
  have hQk_pos : 0 < Qk := Dyadic.pow2Int_pos rk
  have hdiv : Qk * m + (u + fl) % Qk = u + fl := Int.mul_ediv_add_emod (u + fl) Qk
  have hrem0 : 0 ≤ (u + fl) % Qk := Int.emod_nonneg (u + fl) (Int.ne_of_gt hQk_pos)
  have hrem_lt : (u + fl) % Qk < Qk := Int.emod_lt_of_pos (u + fl) hQk_pos
  obtain ⟨hfl0, hfl1⟩ := intFloorSqrt2_spec v
  have hscale_pos : (0 : DyadicQ) < DyadicQ.mk ⟨1, 0, rk + τ⟩ := by
    have hsub : DyadicQ.mk ⟨1, 0, rk + τ⟩ - 0 = DyadicQ.mk ⟨1, 0, rk + τ⟩ := sub_zero _
    change DyadicQ.isPos (DyadicQ.mk ⟨1, 0, rk + τ⟩ - 0)
    rw [hsub]
    change (0 : Int) < Dyadic.sgnSq 1 + 2 * Dyadic.sgnSq 0
    decide
  have hdiff_eq : q - roundDyadic τ q =
      DyadicQ.mk ⟨1, 0, rk + τ⟩ *
        (DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩ + DyadicQ.mk ⟨-fl, v, 0⟩) := by
    have hgen : ∀ (a b fl0 m0 : Int) (k0 : Nat),
        DyadicQ.mk ⟨a, b, k0⟩ - DyadicQ.mk ⟨m0, 0, τ⟩ =
          DyadicQ.mk ⟨1, 0, k0 + τ⟩ *
            (DyadicQ.mk ⟨(a * Dyadic.pow2Int τ + fl0) - Dyadic.pow2Int k0 * m0, 0, 0⟩ +
             DyadicQ.mk ⟨-fl0, b * Dyadic.pow2Int τ, 0⟩) := by
      intro a b fl0 m0 k0
      rw [← DyadicQ.mk_add, ← DyadicQ.mk_mul, ← DyadicQ.mk_sub]
      apply (DyadicQ.mk_eq_mk_iff _ _).mpr
      refine Dyadic.equiv_trans (Dyadic.add_spec _ _) ?_
      constructor <;> simp only [Dyadic.mul, Dyadic.add, Dyadic.neg, Nat.le_refl, ↓reduceIte,
        Nat.sub_self, Dyadic.pow2Int_zero, Nat.add_zero, Dyadic.pow2Int_add] <;> poly_ring_r
    calc q - roundDyadic τ q
        = DyadicQ.mk ⟨ra, rb, rk⟩ - DyadicQ.mk ⟨m, 0, τ⟩ :=
            congrArg (· - roundDyadic τ q) hmk_toQ.symm
      _ = _ := hgen ra rb fl m rk
  have hlo : le 0 (q - roundDyadic τ q) := by
    rw [hdiff_eq]
    apply mul_nonneg (Or.inl hscale_pos)
    apply add_nonneg _ hfl0
    exact dyadic_nonneg_of_nonneg_ab (by omega) (by decide) 0
  have hhi_diff : DyadicQ.mk ⟨1, 0, τ⟩ - (q - roundDyadic τ q) =
      DyadicQ.mk ⟨1, 0, rk + τ⟩ *
        (DyadicQ.mk ⟨Qk * (m + 1) - (u + fl + 1), 0, 0⟩ +
         (1 - DyadicQ.mk ⟨-fl, v, 0⟩)) := by
    have h1_tau : DyadicQ.mk ⟨1, 0, τ⟩ = DyadicQ.mk ⟨1, 0, rk + τ⟩ * DyadicQ.mk ⟨Qk, 0, 0⟩ := by
      rw [← DyadicQ.mk_mul]
      apply (DyadicQ.mk_eq_mk_iff _ _).mpr
      constructor <;> dsimp only [Dyadic.mul, Nat.add_zero, Qk] <;>
        simp only [Dyadic.pow2Int_add] <;> poly_ring_r
    have hk0_eq :
        DyadicQ.mk ⟨Qk, 0, 0⟩ -
          (DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩ + DyadicQ.mk ⟨-fl, v, 0⟩) =
        DyadicQ.mk ⟨Qk * (m + 1) - (u + fl + 1), 0, 0⟩ +
          (1 - DyadicQ.mk ⟨-fl, v, 0⟩) := by
      have hid : DyadicQ.mk ⟨Qk, 0, 0⟩ - DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩ =
          DyadicQ.mk ⟨Qk * (m + 1) - (u + fl + 1), 0, 0⟩ + 1 := by
        change DyadicQ.mk ⟨Qk, 0, 0⟩ - DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩ =
          DyadicQ.mk ⟨Qk * (m + 1) - (u + fl + 1), 0, 0⟩ + DyadicQ.mk ⟨1, 0, 0⟩
        rw [mk_rat_sub, mk_rat_add]
        congr 1; congr 1
        poly_ring_r
      calc DyadicQ.mk ⟨Qk, 0, 0⟩ -
             (DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩ + DyadicQ.mk ⟨-fl, v, 0⟩)
          = (DyadicQ.mk ⟨Qk, 0, 0⟩ - DyadicQ.mk ⟨(u + fl) - Qk * m, 0, 0⟩) -
              DyadicQ.mk ⟨-fl, v, 0⟩ := by poly_ring_r
        _ = (DyadicQ.mk ⟨Qk * (m + 1) - (u + fl + 1), 0, 0⟩ + 1) -
              DyadicQ.mk ⟨-fl, v, 0⟩ := by rw [hid]
        _ = _ := by poly_ring_r
    rw [h1_tau, hdiff_eq, ← mul_sub, hk0_eq]
  have hhi : le (q - roundDyadic τ q) (DyadicQ.mk ⟨1, 0, τ⟩) := by
    rw [le_iff_sub_nonneg, hhi_diff]
    apply mul_nonneg (Or.inl hscale_pos)
    apply add_nonneg
    · exact dyadic_nonneg_of_nonneg_ab (by
        have hmul1 : Qk * (m + 1) = Qk * m + Qk := by
          rw [Int.mul_add, Int.mul_one]
        omega) (by decide) 0
    · exact sub_nonneg_of_le hfl1
  refine ⟨hlo, hhi, ?_, hhi⟩
  have hneg_eps : le (-DyadicQ.mk ⟨1, 0, τ⟩) 0 := by
    rw [le_iff_sub_nonneg, show (0 : DyadicQ) - -DyadicQ.mk ⟨1, 0, τ⟩ =
          DyadicQ.mk ⟨1, 0, τ⟩ by poly_ring_r]
    exact dyadic_nonneg_of_nonneg_ab (by decide) (by decide) τ
  exact le_trans hneg_eps hlo

theorem lInfClose_roundMat {m n : Nat} (τ : Nat) (U : Mat m n DyadicQ) :
    lInfClose (DyadicQ.mk ⟨1, 0, τ⟩) U (roundMat τ U) :=
  fun i j => (roundDyadic_floor_bracket τ (U i j)).2.2

/-- Integer bound on `roundDyadicInt τ q` whenever `absLe q 1`:
    `-(2^τ + 1) ≤ roundDyadicInt τ q ≤ 2^τ` (`2 * 2^τ + 2` finite states). -/
theorem roundDyadicInt_bounds_of_absLe_one (τ : Nat) {q : DyadicQ} (hq : absLe q 1) :
    -(Dyadic.pow2Int τ + 1) ≤ roundDyadicInt τ q ∧ roundDyadicInt τ q ≤ Dyadic.pow2Int τ := by
  obtain ⟨hlo, hhi, _⟩ := roundDyadic_floor_bracket τ q
  let m := roundDyadicInt τ q
  have h1_shift : (1 : DyadicQ) = DyadicQ.mk ⟨Dyadic.pow2Int τ, 0, τ⟩ := by
    change DyadicQ.mk ⟨1, 0, 0⟩ = _
    simpa [Nat.zero_add] using mk_rat_shift 1 0 τ
  have h_int_nonneg : ∀ a : Int, le 0 (DyadicQ.mk ⟨a, 0, τ⟩) → 0 ≤ a := by
    intro a ha
    rcases ha with hpos | heq
    · have hsub : DyadicQ.mk ⟨a, 0, τ⟩ - 0 = DyadicQ.mk ⟨a, 0, τ⟩ := sub_zero _
      change DyadicQ.isPos (DyadicQ.mk ⟨a, 0, τ⟩ - 0) at hpos
      rw [hsub] at hpos
      change 0 < Dyadic.sgnSq a + 2 * Dyadic.sgnSq 0 at hpos
      unfold Dyadic.sgnSq at hpos
      by_cases ha0 : 0 ≤ a
      · exact ha0
      · simp only [ha0, Int.le_refl, ↓reduceIte] at hpos
        have ha2 : 0 < a * a := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
        omega
    · have eq0 : (⟨0, 0, 0⟩ : Dyadic) ≈ ⟨a, 0, τ⟩ := (DyadicQ.mk_eq_mk_iff _ _).mp heq
      have h1 := eq0.1
      dsimp [Dyadic.pow2Int_zero] at h1
      omega
  constructor
  · have hm1 : le (-1) (DyadicQ.mk ⟨m + 1, 0, τ⟩) := by
      have hq_le : le q (DyadicQ.mk ⟨m + 1, 0, τ⟩) := by
        have hsum := add_le_add_ord hhi (le_refl (roundDyadic τ q))
        rw [sub_add_cancel] at hsum
        have hrhs : DyadicQ.mk ⟨1, 0, τ⟩ + roundDyadic τ q = DyadicQ.mk ⟨m + 1, 0, τ⟩ := by
          unfold roundDyadic
          change DyadicQ.mk ⟨1, 0, τ⟩ + DyadicQ.mk ⟨m, 0, τ⟩ = _
          rw [mk_rat_add, show (1 : Int) + m = m + 1 by omega]
        rwa [hrhs] at hsum
      exact le_trans hq.1 hq_le
    have hdiff : le 0 (DyadicQ.mk ⟨m + 1 + Dyadic.pow2Int τ, 0, τ⟩) := by
      have h := (le_iff_sub_nonneg _ _).mp hm1
      rwa [show DyadicQ.mk ⟨m + 1, 0, τ⟩ - -1 = DyadicQ.mk ⟨m + 1, 0, τ⟩ + 1 by poly_ring_r,
           h1_shift, mk_rat_add] at h
    have ha := h_int_nonneg _ hdiff
    omega
  · have hm_le_1 : le (roundDyadic τ q) 1 := by
      have hm_le_q : le (roundDyadic τ q) q := by
        rw [le_iff_sub_nonneg]; exact hlo
      exact le_trans hm_le_q hq.2
    have hdiff : le 0 (DyadicQ.mk ⟨Dyadic.pow2Int τ - m, 0, τ⟩) := by
      have h := (le_iff_sub_nonneg _ _).mp hm_le_1
      have hrnd : roundDyadic τ q = DyadicQ.mk ⟨m, 0, τ⟩ := rfl
      rwa [hrnd, h1_shift, mk_rat_sub] at h
    have ha := h_int_nonneg _ hdiff
    omega

/-! #### Constructive Dirichlet Pigeonhole & Computable `O(3, DyadicQ)` Evasion Witness -/

private def findMatchFin : {n : Nat} → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
      if p (Fin.last n) then some (Fin.last n)
      else match findMatchFin (fun i : Fin n => p i.castSucc) with
        | some i => some i.castSucc
        | none => none

private theorem findMatchFin_some :
    ∀ {n : Nat} {p : Fin n → Bool} {i : Fin n},
      findMatchFin p = some i → p i = true
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, p, i, h => by
      unfold findMatchFin at h
      by_cases hl : p (Fin.last n) = true
      · simp only [hl, ↓reduceIte, Option.some.injEq] at h
        subst h; exact hl
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : findMatchFin (fun j : Fin n => p j.castSucc) with
        | none => rw [hm] at h; cases h
        | some j =>
            rw [hm] at h
            injection h with hj
            subst hj
            exact findMatchFin_some (p := fun j : Fin n => p j.castSucc) hm

private theorem findMatchFin_none :
    ∀ {n : Nat} {p : Fin n → Bool},
      findMatchFin p = none → ∀ i : Fin n, p i = false
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
      unfold findMatchFin at h
      by_cases hl : p (Fin.last n) = true
      · simp only [hl, ↓reduceIte] at h; cases h
      · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : findMatchFin (fun j : Fin n => p j.castSucc) with
        | some j => rw [hm] at h; cases h
        | none =>
            refine Fin.lastCases ?_ (fun j =>
              findMatchFin_none (p := fun j' : Fin n => p j'.castSucc) hm j) i
            cases hp : p (Fin.last n)
            · rfl
            · exact absurd hp hl

private def compressSkipFin {B : Nat} (c y : Fin (B + 1)) (hne : y ≠ c) : Fin B :=
  if hlt : y.val < c.val then ⟨y.val, by omega⟩
  else ⟨y.val - 1, by have := y.isLt; have := Fin.val_ne_of_ne hne; omega⟩

private theorem compressSkipFin_inj {B : Nat} {c y1 y2 : Fin (B + 1)}
    (h1 : y1 ≠ c) (h2 : y2 ≠ c)
    (heq : compressSkipFin c y1 h1 = compressSkipFin c y2 h2) : y1 = y2 := by
  have hv := congrArg Fin.val heq
  unfold compressSkipFin at hv
  have hn1 := Fin.val_ne_of_ne h1
  have hn2 := Fin.val_ne_of_ne h2
  by_cases hlt1 : y1.val < c.val <;> by_cases hlt2 : y2.val < c.val <;>
    simp only [hlt1, hlt2, ↓reduceDIte] at hv <;>
    exact Fin.ext (by omega)

/-- Computable constructive Dirichlet pigeonhole: given any `f : Fin (B + 1) → Fin B`,
    computes an explicit pair `(i, j)` with `i.val < j.val` and `f i = f j` (`0` `Classical.choice`). -/
def finPigeonholePair : {B : Nat} → (f : Fin (B + 1) → Fin B) → Fin (B + 1) × Fin (B + 1)
  | 0, f => Fin.elim0 (f 0)
  | B + 1, f =>
      let c := f (Fin.last (B + 1))
      let m := findMatchFin (fun i : Fin (B + 1) => decide (f i.castSucc = c))
      if hsome : m.isSome then
        ((m.get hsome).castSucc, Fin.last (B + 1))
      else
        have hne : ∀ i : Fin (B + 1), f i.castSucc ≠ c := fun i heq => by
          cases hm : m with
          | some _ => rw [hm] at hsome; exact absurd rfl hsome
          | none =>
              have hf := findMatchFin_none hm i
              simp [heq] at hf
        let g : Fin (B + 1) → Fin B := fun i => compressSkipFin c (f i.castSucc) (hne i)
        let p := finPigeonholePair g
        (p.1.castSucc, p.2.castSucc)

theorem finPigeonholePair_spec :
    ∀ {B : Nat} (f : Fin (B + 1) → Fin B),
      let p := finPigeonholePair f
      p.1.val < p.2.val ∧ f p.1 = f p.2
  | 0, f => Fin.elim0 (f 0)
  | B + 1, f => by
      dsimp only [finPigeonholePair]
      split
      · rename_i hsome
        have hm_eq : findMatchFin (fun i : Fin (B + 1) => decide (f i.castSucc = f (Fin.last (B + 1)))) =
            some ((findMatchFin (fun i : Fin (B + 1) => decide (f i.castSucc = f (Fin.last (B + 1))))).get hsome) :=
          (Option.some_get hsome).symm
        have hdec := findMatchFin_some
          (p := fun i : Fin (B + 1) => decide (f i.castSucc = f (Fin.last (B + 1)))) hm_eq
        exact ⟨((findMatchFin _).get hsome).isLt, of_decide_eq_true hdec⟩
      · rename_i hnsome
        let c := f (Fin.last (B + 1))
        let hne : ∀ i : Fin (B + 1), f i.castSucc ≠ c := fun i heq => by
          cases hm : findMatchFin (fun j : Fin (B + 1) => decide (f j.castSucc = c)) with
          | some _ => exact absurd (by rw [hm]; rfl) hnsome
          | none =>
              have hf := findMatchFin_none (p := fun j : Fin (B + 1) => decide (f j.castSucc = c)) hm i
              simp [heq] at hf
        let g : Fin (B + 1) → Fin B := fun i => compressSkipFin c (f i.castSucc) (hne i)
        obtain ⟨hlt_ij, hgeq⟩ := finPigeonholePair_spec g
        exact ⟨hlt_ij, compressSkipFin_inj _ _ hgeq⟩

private def packFinPair {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by
    calc a.val * B + b.val
        < a.val * B + B := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ A * B := Nat.mul_le_mul_right B a.isLt⟩

private theorem packFinPair_inj {A B : Nat} {a1 a2 : Fin A} {b1 b2 : Fin B}
    (h : packFinPair a1 b1 = packFinPair a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hv : a1.val * B + b1.val = a2.val * B + b2.val := congrArg Fin.val h
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) b1.isLt
  have ha : a1.val = a2.val := by
    have hd1 : (a1.val * B + b1.val) / B = a1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b1.isLt, Nat.add_zero]
    have hd2 : (a2.val * B + b2.val) / B = a2.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt b2.isLt, Nat.add_zero]
    rw [← hd1, hv, hd2]
  rw [ha] at hv
  exact ⟨Fin.ext ha, Fin.ext (Nat.add_left_cancel hv)⟩

/-- Pack an entry of `roundMat τ U` (`U ∈ O(3, DyadicQ)`) into `Fin (2 * 2^τ + 2)`. -/
def packOrthoRoundEntry (τ : Nat) (q : DyadicQ) (hq : absLe q 1) : Fin (2 * 2 ^ τ + 2) :=
  let m := roundDyadicInt τ q
  let shift := m + (Dyadic.pow2Int τ + 1)
  have hb := roundDyadicInt_bounds_of_absLe_one τ hq
  ⟨shift.toNat, by
    have hp : Dyadic.pow2Int τ = ((2 ^ τ : Nat) : Int) := rfl
    omega⟩

theorem packOrthoRoundEntry_eq_imp {τ : Nat} {q1 q2 : DyadicQ}
    (hq1 : absLe q1 1) (hq2 : absLe q2 1)
    (h : packOrthoRoundEntry τ q1 hq1 = packOrthoRoundEntry τ q2 hq2) :
    roundDyadic τ q1 = roundDyadic τ q2 := by
  have hv := congrArg Fin.val h
  dsimp only [packOrthoRoundEntry] at hv
  have hb1 := roundDyadicInt_bounds_of_absLe_one τ hq1
  have hb2 := roundDyadicInt_bounds_of_absLe_one τ hq2
  have hm_eq : roundDyadicInt τ q1 = roundDyadicInt τ q2 := by omega
  unfold roundDyadic
  rw [hm_eq]

/-- Pack all `9` rounded entries of `U ∈ O(3, DyadicQ)` into a single `Fin ((2 * 2^τ + 2)^9)`. -/
def packOrthoRoundMat3 (τ : Nat) (U : Mat 3 3 DyadicQ)
    (hU : ∀ i j : Fin 3, absLe (U i j) 1) :
    Fin ((2 * 2 ^ τ + 2) ^ 9) :=
  let B := 2 * 2 ^ τ + 2
  let e := fun (i j : Fin 3) => packOrthoRoundEntry τ (U i j) (hU i j)
  let p2 := packFinPair (e 0 0) (e 0 1)
  let p3 := packFinPair p2 (e 0 2)
  let p4 := packFinPair p3 (e 1 0)
  let p5 := packFinPair p4 (e 1 1)
  let p6 := packFinPair p5 (e 1 2)
  let p7 := packFinPair p6 (e 2 0)
  let p8 := packFinPair p7 (e 2 1)
  let p9 := packFinPair p8 (e 2 2)
  ⟨p9.val, by
    have hp : B * B * B * B * B * B * B * B * B = B ^ 9 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [← hp]
    exact p9.isLt⟩

theorem packOrthoRoundMat3_eq_imp_roundMat_eq {τ : Nat} {U V : Mat 3 3 DyadicQ}
    (hU : ∀ i j : Fin 3, absLe (U i j) 1)
    (hV : ∀ i j : Fin 3, absLe (V i j) 1)
    (h : packOrthoRoundMat3 τ U hU = packOrthoRoundMat3 τ V hV) :
    roundMat τ U = roundMat τ V := by
  have hv := congrArg Fin.val h
  dsimp only [packOrthoRoundMat3] at hv
  obtain ⟨h8, e22⟩ := packFinPair_inj (Fin.ext hv)
  obtain ⟨h7, e21⟩ := packFinPair_inj h8
  obtain ⟨h6, e20⟩ := packFinPair_inj h7
  obtain ⟨h5, e12⟩ := packFinPair_inj h6
  obtain ⟨h4, e11⟩ := packFinPair_inj h5
  obtain ⟨h3, e10⟩ := packFinPair_inj h4
  obtain ⟨h2, e02⟩ := packFinPair_inj h3
  obtain ⟨e00, e01⟩ := packFinPair_inj h2
  funext i j
  unfold roundMat
  refine Fin.cases ?_ (fun i1 => Fin.cases ?_ (fun i2 => Fin.cases ?_ (fun x => Fin.elim0 x) i2) i1) i <;>
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun x => Fin.elim0 x) j2) j1) j
  · exact packOrthoRoundEntry_eq_imp _ _ e00
  · exact packOrthoRoundEntry_eq_imp _ _ e01
  · exact packOrthoRoundEntry_eq_imp _ _ e02
  · exact packOrthoRoundEntry_eq_imp _ _ e10
  · exact packOrthoRoundEntry_eq_imp _ _ e11
  · exact packOrthoRoundEntry_eq_imp _ _ e12
  · exact packOrthoRoundEntry_eq_imp _ _ e20
  · exact packOrthoRoundEntry_eq_imp _ _ e21
  · exact packOrthoRoundEntry_eq_imp _ _ e22

private theorem rot3Pow_add (a b : Nat) :
    rot3Pow (a + b) = matMul (rot3Pow a) (rot3Pow b) := by
  induction b with
  | zero =>
      rw [Nat.add_zero]
      exact (matMul_id_right (rot3Pow a)).symm
  | succ b ih =>
      calc rot3Pow (a + (b + 1))
          = matMul (rot3Pow (a + b)) rot3DyadicQ := rfl
        _ = matMul (matMul (rot3Pow a) (rot3Pow b)) rot3DyadicQ := by rw [ih]
        _ = matMul (rot3Pow a) (rot3Pow (b + 1)) := matMul_assoc _ _ _

private theorem transpose_rot3Pow_mul_of_le {a b : Nat} (hab : a ≤ b) :
    matMul (transpose (rot3Pow a)) (rot3Pow b) = rot3Pow (b - a) := by
  have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  conv => lhs; rw [hb, rot3Pow_add a (b - a)]
  rw [← matMul_assoc, (rot3Pow_orthogonal a).1, matMul_id_left]

/-- **Computable `O(3, DyadicQ)` Natural-Proofs Evasion Witness (`evasionWitnessO3`)**:
    Given any `ℓ_∞` precision exponent `τ : Nat` (`2^{-τ}`) and any `sde` target `2 * S`,
    computes an explicit orthogonal power `rot3Pow ((j - i) * S) ∈ O(3, DyadicQ)` via
    constructive Dirichlet pigeonhole at internal rounding precision `τ + 3` (`6 / 2^{τ+3} ≤ 2^{-τ}`). -/
def evasionWitnessO3 (τ S : Nat) : Mat 3 3 DyadicQ :=
  let τ' := τ + 3
  let B := (2 * 2 ^ τ' + 2) ^ 9
  let seq : Fin (B + 1) → Fin B := fun m =>
    packOrthoRoundMat3 τ' (rot3Pow (m.val * S))
      (ortho_entries_bounded_by_one (rot3Pow_orthogonal (m.val * S)).2)
  let p := finPigeonholePair seq
  rot3Pow ((p.2.val - p.1.val) * S)

/-- **`evasionWitnessO3_spec`**:
    For every `τ, S : Nat`, `U := evasionWitnessO3 τ S` is an exact `3 × 3` orthogonal matrix in
    `O(3, DyadicQ)` that is `2^{-τ}`-close in `ℓ_∞` to `I_3` (`maxEntrySde (matId 3) = 0`) while
    achieving `maxEntrySde U ≥ 2 * S`. -/
theorem evasionWitnessO3_spec (τ S : Nat) :
    let U := evasionWitnessO3 τ S
    IsOrthogonalMat U ∧
    lInfClose (DyadicQ.mk ⟨1, 0, τ⟩) U (matId 3) ∧
    2 * S ≤ maxEntrySde U := by
  intro U
  let τ' := τ + 3
  let B := (2 * 2 ^ τ' + 2) ^ 9
  let seq : Fin (B + 1) → Fin B := fun m =>
    packOrthoRoundMat3 τ' (rot3Pow (m.val * S))
      (ortho_entries_bounded_by_one (rot3Pow_orthogonal (m.val * S)).2)
  let p := finPigeonholePair seq
  obtain ⟨hlt, hp_eq⟩ := finPigeonholePair_spec seq
  have hround_eq : roundMat τ' (rot3Pow (p.1.val * S)) = roundMat τ' (rot3Pow (p.2.val * S)) :=
    packOrthoRoundMat3_eq_imp_roundMat_eq _ _ hp_eq
  have hcl1 := lInfClose_roundMat τ' (rot3Pow (p.1.val * S))
  have hcl2 := lInfClose_roundMat τ' (rot3Pow (p.2.val * S))
  rw [← hround_eq] at hcl2
  have hcl_pair : lInfClose (DyadicQ.mk ⟨1, 0, τ'⟩ + DyadicQ.mk ⟨1, 0, τ'⟩)
      (rot3Pow (p.2.val * S)) (rot3Pow (p.1.val * S)) :=
    lInfClose_triangle hcl2 (lInfClose_symm hcl1)
  have hδ0 : le 0 (DyadicQ.mk ⟨1, 0, τ'⟩ + DyadicQ.mk ⟨1, 0, τ'⟩) :=
    add_nonneg (dyadic_nonneg_of_nonneg_ab (by decide) (by decide) τ')
               (dyadic_nonneg_of_nonneg_ab (by decide) (by decide) τ')
  have hQ_bd : ∀ i l : Fin 3, absLe (transpose (rot3Pow (p.1.val * S)) i l) 1 :=
    fun i l => ortho_entries_bounded_by_one (rot3Pow_orthogonal (p.1.val * S)).2 l i
  have hmul_cl := lInfClose_mul_bounded_left hδ0 hQ_bd hcl_pair
  have hle_mul : p.1.val * S ≤ p.2.val * S := Nat.mul_le_mul_right S (Nat.le_of_lt hlt)
  have hdiff_mul : p.2.val * S - p.1.val * S = (p.2.val - p.1.val) * S :=
    (Nat.sub_mul p.2.val p.1.val S).symm
  have hlhs_eq : matMul (transpose (rot3Pow (p.1.val * S))) (rot3Pow (p.2.val * S)) = U := by
    rw [transpose_rot3Pow_mul_of_le hle_mul, hdiff_mul]
    rfl
  have hrhs_eq : matMul (transpose (rot3Pow (p.1.val * S))) (rot3Pow (p.1.val * S)) = matId 3 :=
    (rot3Pow_orthogonal (p.1.val * S)).1
  rw [hlhs_eq, hrhs_eq] at hmul_cl
  have h6_le_8 : le (natCast 3 * (DyadicQ.mk ⟨1, 0, τ'⟩ + DyadicQ.mk ⟨1, 0, τ'⟩))
      (DyadicQ.mk ⟨1, 0, τ⟩) := by
    have h6 : natCast 3 * (DyadicQ.mk ⟨1, 0, τ'⟩ + DyadicQ.mk ⟨1, 0, τ'⟩) =
        DyadicQ.mk ⟨6, 0, τ + 3⟩ := by
      rw [mk_rat_add]
      change natCast 3 * DyadicQ.mk ⟨2, 0, τ + 3⟩ = _
      have hexp3 : natCast 3 * DyadicQ.mk ⟨2, 0, τ + 3⟩ =
          DyadicQ.mk ⟨2, 0, τ + 3⟩ + DyadicQ.mk ⟨2, 0, τ + 3⟩ + DyadicQ.mk ⟨2, 0, τ + 3⟩ := by
        poly_ring_r
      rw [hexp3, mk_rat_add, mk_rat_add]
      rfl
    rw [h6, le_iff_sub_nonneg]
    have h1_shift : DyadicQ.mk ⟨1, 0, τ⟩ = DyadicQ.mk ⟨8, 0, τ + 3⟩ :=
      mk_rat_shift 1 τ 3
    rw [h1_shift, mk_rat_sub]
    exact dyadic_nonneg_of_nonneg_ab (by decide) (by decide) (τ + 3)
  refine ⟨rot3Pow_orthogonal ((p.2.val - p.1.val) * S), lInfClose_mono hmul_cl h6_le_8, ?_⟩
  change 2 * S ≤ maxEntrySde (rot3Pow ((p.2.val - p.1.val) * S))
  rw [(rot3Pow_sde_strict_growth ((p.2.val - p.1.val) * S)).1]
  have hd_pos : 1 ≤ p.2.val - p.1.val := Nat.sub_pos_of_lt hlt
  have hS_le : S ≤ (p.2.val - p.1.val) * S := by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right S hd_pos
  exact Nat.mul_le_mul_left 2 hS_le

/-- **`sde_evades_unitary_natural_proofs_on_O3`** (Information-Theoretic / Diophantine Metric-Density
    Indistinguishability on `O(3, DyadicQ)`):
    Scope contrast: while `unitary_natural_proofs_barrier` (Part 1) is a complexity-theoretic
    counting barrier against `P/poly`-style admissible PRU/PRAL distinguishers, this theorem proves
    an unconditional information-theoretic / Diophantine finite-precision indistinguishability on
    `O(3, DyadicQ)` against arbitrary classifiers `D : Desc → Bool`, independent of circuit size.
    Here `IsConstructiveOnTrunc.rejects_close_no` imposes `2^{-τ}`-neighborhood rejection
    (`lInfClose (2^{-τ}) U V → P_no V → D (trunc U) = false`) around `P_no`, which is refuted by
    the 2-adic vs. Archimedean accumulation witness `evasionWitnessO3 τ S` approaching `I_3` in
    `ℓ_∞` with `maxEntrySde ≥ 2 * S`. For exact-NO finite-precision quantization collision with
    zero `Close ε` neighborhood assumption on `D`, see
    `sde_evades_exact_no_quantized_classifiers_on_O3` and
    `sde_evades_exact_no_on_quantizeO3AtPrecision` below. -/
theorem sde_evades_unitary_natural_proofs_on_O3 {Desc : Type} (τ S : Nat)
    (trunc : Mat 3 3 DyadicQ → Desc) (D : Desc → Bool) :
    let P_yes : Mat 3 3 DyadicQ → Prop :=
      fun U => IsOrthogonalMat U ∧ 2 * S ≤ maxEntrySde U
    let P_no : Mat 3 3 DyadicQ → Prop :=
      fun V => IsOrthogonalMat V ∧ maxEntrySde V = 0
    ¬ IsConstructiveOnTrunc lInfClose (DyadicQ.mk ⟨1, 0, τ⟩) P_yes P_no trunc D := by
  intro P_yes P_no hc
  let U := evasionWitnessO3 τ S
  obtain ⟨hU_orth, hU_cl, hU_sde⟩ := evasionWitnessO3_spec τ S
  have hyes : D (trunc U) = true := hc.accepts_yes U ⟨hU_orth, hU_sde⟩
  have hId_no : P_no (matId 3) :=
    ⟨⟨by rw [transpose_matId, matMul_id_left], by rw [transpose_matId, matMul_id_left]⟩,
     maxEntrySde_matId 3⟩
  have hno : D (trunc U) = false := hc.rejects_close_no U (matId 3) hU_cl hId_no
  rw [hyes] at hno
  cases hno

/-! #### Exact-NO Quantized Classifier Evasion and Concrete `τ`-Bit Fixed-Point ADC on `O(3)` -/

/-- **`sde_evades_exact_no_quantized_classifiers_on_O3`**:
    Without any `rejects_close_no` neighborhood assumption on `D`, let `trunc : Mat 3 3 DyadicQ → Desc`
    be any finite-precision presentation whose quantization cell around `I_3` contains the
    `2^{-τ}`-ball (`hQuant : ∀ U, lInfClose (2^{-τ}) U (matId 3) → trunc U = trunc (matId 3)`).
    Then no classifier `D : Desc → Bool` satisfies `IsExactConstructiveOnTrunc P_yes P_no trunc D`:
    the explicit orthogonal matrix `U = evasionWitnessO3 τ S` satisfies `P_yes U`
    (`maxEntrySde U ≥ 2 * S`) while colliding bit-for-bit (`trunc U = trunc (matId 3)`) with the
    exact NO-instance `I_3` (`maxEntrySde (matId 3) = 0`). -/
theorem sde_evades_exact_no_quantized_classifiers_on_O3 {Desc : Type} (τ S : Nat)
    (trunc : Mat 3 3 DyadicQ → Desc)
    (hQuant : ∀ U : Mat 3 3 DyadicQ,
      lInfClose (DyadicQ.mk ⟨1, 0, τ⟩) U (matId 3) → trunc U = trunc (matId 3))
    (D : Desc → Bool) :
    let P_yes : Mat 3 3 DyadicQ → Prop :=
      fun U => IsOrthogonalMat U ∧ 2 * S ≤ maxEntrySde U
    let P_no : Mat 3 3 DyadicQ → Prop :=
      fun V => IsOrthogonalMat V ∧ maxEntrySde V = 0
    ¬ IsExactConstructiveOnTrunc P_yes P_no trunc D := by
  intro P_yes P_no hc
  let U := evasionWitnessO3 τ S
  obtain ⟨hU_orth, hU_cl, hU_sde⟩ := evasionWitnessO3_spec τ S
  have hyes : D (trunc U) = true := hc.accepts_yes U ⟨hU_orth, hU_sde⟩
  have hId_no : P_no (matId 3) :=
    ⟨⟨by rw [transpose_matId, matMul_id_left], by rw [transpose_matId, matMul_id_left]⟩,
     maxEntrySde_matId 3⟩
  have hno : D (trunc (matId 3)) = false := hc.rejects_exact_no (matId 3) hId_no
  rw [hQuant U hU_cl] at hyes
  rw [hyes] at hno
  cases hno

/-- Midpoint-rounded `τ`-bit fixed-point integer numerator `⌊2^τ · q + 1/2⌋` on `DyadicQ`, mapping
    each dyadic grid point `k / 2^τ` to `k` (`-1 ↦ -2^τ`, `0 ↦ 0`, `1 ↦ 2^τ`). -/
def quantizeEntryNearestInt (τ : Nat) (q : DyadicQ) : Int :=
  roundDyadicInt τ (q + DyadicQ.mk ⟨1, 0, τ + 1⟩)

/-- Concrete entrywise `τ`-bit midpoint-rounded fixed-point matrix quantizer
    `Mat 3 3 DyadicQ → Mat 3 3 Int`. -/
def quantizeO3AtPrecision (τ : Nat) (U : Mat 3 3 DyadicQ) : Mat 3 3 Int :=
  fun i j => quantizeEntryNearestInt τ (U i j)

private theorem nonneg_num_of_dyadic_nonneg (a : Int) (k : Nat)
    (ha : le 0 (DyadicQ.mk ⟨a, 0, k⟩)) : 0 ≤ a := by
  rcases ha with hpos | heq
  · have hsub : DyadicQ.mk ⟨a, 0, k⟩ - 0 = DyadicQ.mk ⟨a, 0, k⟩ := sub_zero _
    change DyadicQ.isPos (DyadicQ.mk ⟨a, 0, k⟩ - 0) at hpos
    rw [hsub] at hpos
    change 0 < Dyadic.sgnSq a + 2 * Dyadic.sgnSq 0 at hpos
    unfold Dyadic.sgnSq at hpos
    by_cases ha0 : 0 ≤ a
    · exact ha0
    · simp only [ha0, Int.le_refl, ↓reduceIte] at hpos
      have ha2 : 0 < a * a := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      omega
  · have eq0 : (⟨0, 0, 0⟩ : Dyadic) ≈ ⟨a, 0, k⟩ := (DyadicQ.mk_eq_mk_iff _ _).mp heq
    have h1 := eq0.1
    dsimp [Dyadic.pow2Int_zero] at h1
    omega

/-- Any `q : DyadicQ` within `2^{-(τ + 2)}` (`1/4` of an LSB `2^{-τ}`) of a `τ`-bit grid point
    `k / 2^τ` quantizes to the exact grid numerator `k`. -/
theorem quantizeEntryNearestInt_grid_cell (τ : Nat) (k : Int) (q : DyadicQ)
    (hcl : absLe (q - DyadicQ.mk ⟨k, 0, τ⟩) (DyadicQ.mk ⟨1, 0, τ + 2⟩)) :
    quantizeEntryNearestInt τ q = k := by
  let x := q + DyadicQ.mk ⟨1, 0, τ + 1⟩
  let m := roundDyadicInt τ x
  change m = k
  obtain ⟨hlo, hhi, _⟩ := roundDyadic_floor_bracket τ x
  have hrnd : roundDyadic τ x = DyadicQ.mk ⟨m, 0, τ⟩ := rfl
  rw [hrnd] at hlo hhi
  have hsh_m : DyadicQ.mk ⟨m, 0, τ⟩ = DyadicQ.mk ⟨m * 4, 0, τ + 2⟩ := mk_rat_shift m τ 2
  have hsh_k : DyadicQ.mk ⟨k, 0, τ⟩ = DyadicQ.mk ⟨k * 4, 0, τ + 2⟩ := mk_rat_shift k τ 2
  have hsh_1 : DyadicQ.mk ⟨1, 0, τ⟩ = DyadicQ.mk ⟨4, 0, τ + 2⟩ := mk_rat_shift 1 τ 2
  have hsh_h : DyadicQ.mk ⟨1, 0, τ + 1⟩ = DyadicQ.mk ⟨2, 0, τ + 1 + 1⟩ := mk_rat_shift 1 (τ + 1) 1
  have hcl_lo : le 0 ((q - DyadicQ.mk ⟨k, 0, τ⟩) + DyadicQ.mk ⟨1, 0, τ + 2⟩) := by
    have h := (le_iff_sub_nonneg _ _).mp hcl.1
    rwa [show (q - DyadicQ.mk ⟨k, 0, τ⟩) - -DyadicQ.mk ⟨1, 0, τ + 2⟩ =
          (q - DyadicQ.mk ⟨k, 0, τ⟩) + DyadicQ.mk ⟨1, 0, τ + 2⟩ by poly_ring_r] at h
  have hcl_hi : le 0 (DyadicQ.mk ⟨1, 0, τ + 2⟩ - (q - DyadicQ.mk ⟨k, 0, τ⟩)) :=
    (le_iff_sub_nonneg _ _).mp hcl.2
  have hhi' : le 0 (DyadicQ.mk ⟨1, 0, τ⟩ - ((q + DyadicQ.mk ⟨1, 0, τ + 1⟩) - DyadicQ.mk ⟨m, 0, τ⟩)) :=
    (le_iff_sub_nonneg _ _).mp hhi
  have hlo' : le 0 ((q + DyadicQ.mk ⟨1, 0, τ + 1⟩) - DyadicQ.mk ⟨m, 0, τ⟩) := hlo
  have hsum1 := add_nonneg hcl_lo hhi'
  rw [show ((q - DyadicQ.mk ⟨k, 0, τ⟩) + DyadicQ.mk ⟨1, 0, τ + 2⟩) +
        (DyadicQ.mk ⟨1, 0, τ⟩ - ((q + DyadicQ.mk ⟨1, 0, τ + 1⟩) - DyadicQ.mk ⟨m, 0, τ⟩)) =
      ((DyadicQ.mk ⟨m, 0, τ⟩ - DyadicQ.mk ⟨k, 0, τ⟩) + DyadicQ.mk ⟨1, 0, τ⟩ +
        DyadicQ.mk ⟨1, 0, τ + 2⟩) - DyadicQ.mk ⟨1, 0, τ + 1⟩ by poly_ring_r] at hsum1
  rw [hsh_m, hsh_k, hsh_1, hsh_h, mk_rat_sub, mk_rat_add, mk_rat_add, mk_rat_sub] at hsum1
  have hge1 : 0 ≤ (m * 4 - k * 4 + 4 + 1) - 2 := nonneg_num_of_dyadic_nonneg _ (τ + 2) hsum1
  have hsum2 := add_nonneg hcl_hi hlo'
  rw [show (DyadicQ.mk ⟨1, 0, τ + 2⟩ - (q - DyadicQ.mk ⟨k, 0, τ⟩)) +
        ((q + DyadicQ.mk ⟨1, 0, τ + 1⟩) - DyadicQ.mk ⟨m, 0, τ⟩) =
      (DyadicQ.mk ⟨k, 0, τ⟩ - DyadicQ.mk ⟨m, 0, τ⟩) + DyadicQ.mk ⟨1, 0, τ + 2⟩ +
        DyadicQ.mk ⟨1, 0, τ + 1⟩ by poly_ring_r] at hsum2
  rw [hsh_m, hsh_k, hsh_h, mk_rat_sub, mk_rat_add, mk_rat_add] at hsum2
  have hge2 : 0 ≤ (k * 4 - m * 4) + 1 + 2 := nonneg_num_of_dyadic_nonneg _ (τ + 2) hsum2
  omega

/-- Exact `τ`-bit grid fidelity: `quantizeEntryNearestInt τ` recovers every `τ`-bit fixed-point
    numerator `k : Int` without loss (`k / 2^τ ↦ k`). -/
theorem quantizeEntryNearestInt_on_grid (τ : Nat) (k : Int) :
    quantizeEntryNearestInt τ (DyadicQ.mk ⟨k, 0, τ⟩) = k := by
  apply quantizeEntryNearestInt_grid_cell τ k
  rw [sub_self]
  exact absLe_mono absLe_refl_zero (dyadic_nonneg_of_nonneg_ab (by decide) (by decide) (τ + 2))

/-- Constructive cell-collision theorem for `quantizeO3AtPrecision τ` around `I_3`:
    every `U` within `2^{-(τ + 2)}` of `matId 3` in `ℓ_∞` has the exact same `τ`-bit fixed-point
    quantized matrix as `matId 3`. -/
theorem quantizeO3AtPrecision_id_cell (τ : Nat) (U : Mat 3 3 DyadicQ)
    (hcl : lInfClose (DyadicQ.mk ⟨1, 0, τ + 2⟩) U (matId 3)) :
    quantizeO3AtPrecision τ U = quantizeO3AtPrecision τ (matId 3) := by
  funext i j
  unfold quantizeO3AtPrecision
  have hij_cl := hcl i j
  dsimp only [matId] at hij_cl ⊢
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hij_cl ⊢
    have h1 : (1 : DyadicQ) = DyadicQ.mk ⟨Dyadic.pow2Int τ, 0, τ⟩ := by
      change DyadicQ.mk ⟨1, 0, 0⟩ = _
      simpa [Nat.zero_add, Int.one_mul] using mk_rat_shift 1 0 τ
    rw [h1] at hij_cl ⊢
    rw [quantizeEntryNearestInt_grid_cell τ (Dyadic.pow2Int τ) (U i i) hij_cl,
        quantizeEntryNearestInt_on_grid]
  · simp only [hij, ↓reduceIte] at hij_cl ⊢
    have h0 : (0 : DyadicQ) = DyadicQ.mk ⟨0, 0, τ⟩ := by
      change DyadicQ.mk ⟨0, 0, 0⟩ = _
      simpa [Nat.zero_add, Int.zero_mul] using mk_rat_shift 0 0 τ
    rw [h0] at hij_cl ⊢
    rw [quantizeEntryNearestInt_grid_cell τ 0 (U i j) hij_cl,
        quantizeEntryNearestInt_on_grid]

/-- **`sde_evades_exact_no_on_quantizeO3AtPrecision`** (Information-Theoretic / Diophantine
    Finite-Precision Quantization Indistinguishability on `O(3, DyadicQ)`):
    Scope contrast: whereas `unitary_natural_proofs_barrier` (Part 1) is a complexity-theoretic
    counting barrier against `P/poly`-style admissible PRU distinguishers, this theorem is an
    unconditional information-theoretic / Diophantine quantization-collision theorem independent of
    circuit size. Instantiating `sde_evades_exact_no_quantized_classifiers_on_O3` on the concrete
    `τ`-bit midpoint-rounded fixed-point matrix reader `quantizeO3AtPrecision τ`: for every
    precision `τ : Nat`, every `sde` threshold `2 * S`, and every arbitrary Boolean classifier
    `D : Mat 3 3 Int → Bool` (regardless of computational power or circuit size), the high-`sde`
    witness `evasionWitnessO3 (τ + 2) S ∈ P_yes` collides bit-for-bit with `I_3 ∈ P_no` under
    `τ`-bit truncation (`quantizeO3AtPrecision τ U = quantizeO3AtPrecision τ I_3`), refuting
    `IsExactConstructiveOnTrunc` with zero `Close ε` neighborhood assumption on `D`. -/
theorem sde_evades_exact_no_on_quantizeO3AtPrecision (τ S : Nat)
    (D : Mat 3 3 Int → Bool) :
    let P_yes : Mat 3 3 DyadicQ → Prop :=
      fun U => IsOrthogonalMat U ∧ 2 * S ≤ maxEntrySde U
    let P_no : Mat 3 3 DyadicQ → Prop :=
      fun V => IsOrthogonalMat V ∧ maxEntrySde V = 0
    ¬ IsExactConstructiveOnTrunc P_yes P_no (quantizeO3AtPrecision τ) D :=
  sde_evades_exact_no_quantized_classifiers_on_O3 (τ + 2) S
    (quantizeO3AtPrecision τ) (quantizeO3AtPrecision_id_cell τ) D

end BruhatTits2AdicEvasion

end PvPCore
