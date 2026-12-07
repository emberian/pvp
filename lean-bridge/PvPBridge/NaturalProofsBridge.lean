/-
  PvPBridge/NaturalProofsBridge.lean
  Diagonal phase-oracle embedding `phaseEmbed : BooleanFunction n → Matrix (Fin (2^n)) (Fin (2^n)) ℤ`
  (`D_f = diag((-1)^{f(x)})`), exact orthogonality, XOR-group homomorphism, and `ipr4Sum`/`deficitM4`
  stabilizer flatness, welded to both `PvPCore.unitary_natural_proofs_barrier` (`acceptCount` = `ncard`
  over `allPhaseOracles n`) and `CslibFrontier`'s asymptotic Razborov–Rudich barrier
  `Cslib.Circuits.Boolean.NaturalProof.{IsLarge, IsNatural, IsUseful}` and
  `Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural`.
-/

import PvPCore.QuantumNaturalProofs
import PvPBridge.DyadicCrtBQL
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof

open scoped Matrix BigOperators Finset

namespace PvPBridge

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP
open Cslib.Crypto.PRG (IsCircuitTest IsExponentiallySecure truthTableGenerator)
open Filter

/-! ### Part 1: Diagonal Phase-Oracle Embedding `D_f = diag((-1)^{f(x)})` -/

section PhaseOracleEmbedding

/-- Multiplicative `±1` phase encoding `(-1)^b ∈ ℤ` of a Boolean value `b : Bool`. -/
def boolPhaseSign (b : Bool) : ℤ :=
  if b then -1 else 1

@[simp] theorem boolPhaseSign_false : boolPhaseSign false = 1 := rfl
@[simp] theorem boolPhaseSign_true : boolPhaseSign true = -1 := rfl

theorem boolPhaseSign_sq (b : Bool) : boolPhaseSign b * boolPhaseSign b = 1 := by
  cases b <;> rfl

theorem boolPhaseSign_pow4 (b : Bool) :
    (boolPhaseSign b * boolPhaseSign b) * (boolPhaseSign b * boolPhaseSign b) = 1 := by
  rw [boolPhaseSign_sq, mul_one]

theorem boolPhaseSign_xor (a b : Bool) :
    boolPhaseSign (a ^^ b) = boolPhaseSign a * boolPhaseSign b := by
  cases a <;> cases b <;> rfl

theorem boolPhaseSign_injective : Function.Injective boolPhaseSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

/-- Diagonal phase-oracle matrix `D_f = diag((-1)^{f(x)}) ∈ Matrix (Fin (2^n)) (Fin (2^n)) ℤ`,
    indexed in `Cslib`'s canonical little-endian truth-table order `BitString.equivFin n`. -/
def phaseEmbed {n : ℕ} (f : BooleanFunction n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ :=
  Matrix.diagonal (fun i : Fin (2 ^ n) => boolPhaseSign (truthTable n f i))

/-- Extract the truth table `BitString (2^n)` back from the diagonal of a `2^n × 2^n` `ℤ`-matrix
    by testing negativity (`entry < 0`, mapping `-1 ↦ true` and `1 ↦ false`). -/
def diagTruthTable {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) : BitString (2 ^ n) :=
  fun i => decide (U i i < 0)

@[simp] theorem phaseEmbed_apply_same {n : ℕ} (f : BooleanFunction n) (i : Fin (2 ^ n)) :
    phaseEmbed f i i = boolPhaseSign (f ((BitString.equivFin n).symm i)) := by
  simp [phaseEmbed]

theorem phaseEmbed_apply_ne {n : ℕ} (f : BooleanFunction n) {i j : Fin (2 ^ n)} (h : i ≠ j) :
    phaseEmbed f i j = 0 :=
  Matrix.diagonal_apply_ne _ h

@[simp] theorem diagTruthTable_phaseEmbed {n : ℕ} (f : BooleanFunction n) :
    diagTruthTable (phaseEmbed f) = truthTable n f := by
  funext i
  unfold diagTruthTable
  rw [phaseEmbed_apply_same, truthTable_apply]
  cases f ((BitString.equivFin n).symm i) <;> simp [boolPhaseSign]

/-- **`phaseEmbed_injective`**: distinct Boolean functions induce distinct diagonal phase unitaries. -/
theorem phaseEmbed_injective {n : ℕ} : Function.Injective (@phaseEmbed n) := by
  intro f g h
  apply (truthTable n).injective
  rw [← diagTruthTable_phaseEmbed f, ← diagTruthTable_phaseEmbed g, h]

@[simp] theorem phaseEmbed_transpose {n : ℕ} (f : BooleanFunction n) :
    (phaseEmbed f)ᵀ = phaseEmbed f := by
  unfold phaseEmbed
  exact Matrix.diagonal_transpose _

/-- **`phaseEmbed_orthogonal`**: every phase oracle `D_f` is involutive and orthogonal
    (`D_f * D_f = 1` and `D_fᵀ * D_f = 1`). -/
theorem phaseEmbed_orthogonal {n : ℕ} (f : BooleanFunction n) :
    phaseEmbed f * phaseEmbed f = 1 ∧ (phaseEmbed f)ᵀ * phaseEmbed f = 1 := by
  have hsq : phaseEmbed f * phaseEmbed f = 1 := by
    unfold phaseEmbed
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin (2 ^ n) =>
        boolPhaseSign (truthTable n f i) * boolPhaseSign (truthTable n f i)) = fun _ => 1 :=
      funext fun i => boolPhaseSign_sq _
    rw [h1, Matrix.diagonal_one]
  exact ⟨hsq, by rw [phaseEmbed_transpose, hsq]⟩

/-- **`phaseEmbed_mul_eq_xor`**: matrix multiplication of phase unitaries implements pointwise
    XOR of Boolean functions (`D_f * D_g = D_{f ⊕ g}`). -/
theorem phaseEmbed_mul_eq_xor {n : ℕ} (f g : BooleanFunction n) :
    phaseEmbed f * phaseEmbed g = phaseEmbed (fun x => f x ^^ g x) := by
  unfold phaseEmbed
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [truthTable_apply, truthTable_apply, truthTable_apply, ← boolPhaseSign_xor]

@[simp] theorem phaseEmbed_false {n : ℕ} :
    phaseEmbed (fun _ : BitString n => false) = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) := by
  unfold phaseEmbed
  have h1 : (fun i : Fin (2 ^ n) => boolPhaseSign (truthTable n (fun _ => false) i)) =
      fun _ => 1 := funext fun _ => rfl
  rw [h1, Matrix.diagonal_one]

/-! #### Exact Alignment with `PvPCore.finSum`, `PvPCore.ipr4Sum`, and `PvPCore.deficitM4` -/

/-- Polymorphic bridge between `PvPCore.finSum` and Mathlib's `Finset.univ.sum` (`∑ i : Fin M, _`). -/
theorem pvp_finSum_eq_univ_sum {R : Type} [AddCommMonoid R] :
    ∀ {M : ℕ} (g : Fin M → R), PvPCore.finSum g = ∑ i : Fin M, g i
  | 0, _ => rfl
  | M + 1, g => by
      rw [PvPCore.finSum, Fin.sum_univ_castSucc, pvp_finSum_eq_univ_sum]

private theorem pvp_natCast_int (m : ℕ) :
    (PvPCore.CommRingOps.natCast m : ℤ) = (m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [PvPCore.CommRingOps.natCast_succ, ih]
      push_cast
      rfl

/-- Every classical diagonal phase unitary `D_f` — regardless of the Boolean circuit complexity
    of `f` — lies on the signed-permutation stabilizer vertex `ipr4Sum (D_f) = 2^n`
    (`deficitM4 (D_f) = 0`), explaining why purely entrywise degree-4 magic witnesses are blind
    to classical oracle hardness while Razborov–Rudich natural proofs govern `{D_f}`. -/
theorem phaseEmbed_ipr4Sum_and_deficitM4 {n : ℕ} (f : BooleanFunction n) :
    PvPCore.ipr4Sum (phaseEmbed f) = (2 ^ n : ℤ) ∧
    PvPCore.deficitM4 (phaseEmbed f) = 0 := by
  have hipr : PvPCore.ipr4Sum (phaseEmbed f) = (2 ^ n : ℤ) := by
    unfold PvPCore.ipr4Sum
    rw [pvp_finSum_eq_univ_sum]
    have hrow : ∀ i : Fin (2 ^ n),
        PvPCore.finSum (fun j : Fin (2 ^ n) =>
          (phaseEmbed f i j * phaseEmbed f i j) * (phaseEmbed f i j * phaseEmbed f i j)) = 1 := by
      intro i
      rw [pvp_finSum_eq_univ_sum, Finset.sum_eq_single i]
      · rw [phaseEmbed_apply_same, boolPhaseSign_pow4]
      · intro j _ hji
        rw [phaseEmbed_apply_ne f hji.symm]
        ring
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hrow]
    simp
  refine ⟨hipr, ?_⟩
  change (PvPCore.CommRingOps.natCast (2 ^ n) : ℤ) - PvPCore.ipr4Sum (phaseEmbed f) = 0
  rw [pvp_natCast_int, hipr]
  simp

end PhaseOracleEmbedding

/-! ### Part 2: Finite-`n` Bridge from `PvPCore.unitary_natural_proofs_barrier` to `{D_f}` -/

section ConcretePvPCoreBridge

/-- Canonical enumeration of all `2^(2^n)` diagonal phase unitaries `{D_f}` as a
    `PvPCore.KeyedFamily (2 ^ 2 ^ n) (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)`. -/
def allPhaseOracles (n : ℕ) :
    PvPCore.KeyedFamily (2 ^ 2 ^ n) (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :=
  fun idx => phaseEmbed ((truthTable n).symm ((BitString.equivFin (2 ^ n)).symm idx))

/-- Exact cardinality bridge: `PvPCore.acceptCount` of `truthTableTest C ∘ diagTruthTable` across
    `allPhaseOracles n` equals `C.ncard` (matching `Cslib.Circuits.Boolean.card_filter_truthTableTest`). -/
theorem acceptCount_allPhaseOracles_eq_ncard {n : ℕ} (C : Set (BooleanFunction n)) :
    PvPCore.acceptCount
      (fun U => truthTableTest C (diagTruthTable U))
      (allPhaseOracles n) = C.ncard := by
  unfold PvPCore.acceptCount allPhaseOracles
  rw [pvp_finSum_eq_univ_sum]
  simp_rw [diagTruthTable_phaseEmbed, Equiv.apply_symm_apply]
  rw [← card_filter_truthTableTest C]
  have hbij :
      (∑ idx : Fin (2 ^ 2 ^ n),
        if truthTableTest C ((BitString.equivFin (2 ^ n)).symm idx) = true then (1 : ℕ) else 0) =
      ∑ T : BitString (2 ^ n), if truthTableTest C T = true then (1 : ℕ) else 0 :=
    Fintype.sum_equiv (BitString.equivFin (2 ^ n)).symm _ _ fun _ => rfl
  rw [hbij, Finset.sum_boole, Nat.cast_id]

/-- **Direct Concrete Bridge (`pvpcore_barrier_on_phase_oracles`)**:
    Instantiating `PvPCore.unitary_natural_proofs_barrier` (at exact proximity `ε = 0`, `R = ℤ`) on
    the diagonal phase-oracle ensemble `allPhaseOracles n` and any keyed Boolean family
    `F : Fin K → BooleanFunction n` (`0 < K`) whose members lie outside `C` (`∀ k, F k ∉ C`) yields
    `acceptCount = 0` on `phaseEmbed ∘ F` and exact cross-multiplied Razborov–Rudich advantage
    `K * C.ncard`. -/
theorem pvpcore_barrier_on_phase_oracles {n K : ℕ}
    (F : Fin K → BooleanFunction n) (C : Set (BooleanFunction n))
    (hdisj : ∀ k : Fin K, F k ∉ C) :
    let C_phase : PvPCore.KeyedFamily K (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :=
      fun k => phaseEmbed (F k)
    PvPCore.acceptCount (fun U => truthTableTest C (diagTruthTable U)) C_phase = 0 ∧
    ((K : ℤ) * (PvPCore.acceptCount (fun U => truthTableTest C (diagTruthTable U))
        (allPhaseOracles n) : ℤ) -
     ((2 ^ 2 ^ n : ℕ) : ℤ) *
       (PvPCore.acceptCount (fun U => truthTableTest C (diagTruthTable U)) C_phase : ℤ)).natAbs =
      K * C.ncard := by
  intro C_phase
  let P_yes : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ → Prop :=
    fun U => (truthTable n).symm (diagTruthTable U) ∈ C
  let P_no : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ → Prop :=
    fun U => (truthTable n).symm (diagTruthTable U) ∉ C
  let Close0 : ℤ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ →
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ → Prop :=
    fun _ U V => U = V
  have hc : PvPCore.IsConstructiveOnTrunc Close0 (0 : ℤ)
      P_yes P_no diagTruthTable (truthTableTest C) := by
    refine ⟨?_, ?_⟩
    · intro U hU
      exact truthTableTest_eq_true_iff.mpr hU
    · intro U V hUV hV
      subst hUV
      exact Bool.eq_false_iff.mpr (fun ht => hV (truthTableTest_eq_true_iff.mp ht))
  have hu : PvPCore.IsUsefulAgainst Close0 (0 : ℤ) P_no C_phase := by
    intro k
    refine ⟨phaseEmbed (F k), rfl, ?_⟩
    dsimp only [P_no]
    rw [diagTruthTable_phaseEmbed, Equiv.symm_apply_apply]
    exact hdisj k
  obtain ⟨hzero, hadv, _⟩ :=
    PvPCore.unitary_natural_proofs_barrier (allPhaseOracles n) C_phase hc hu
  exact ⟨hzero, hadv C.ncard (acceptCount_allPhaseOracles_eq_ncard C)⟩

end ConcretePvPCoreBridge

/-! ### Part 3: Asymptotic Pullback Bridge to `Cslib.Circuits.Boolean.NaturalProof` -/

section AsymptoticPullbackBridge

/-- Pullback of an `n`-indexed unitary property `P_unitary` along `phaseEmbed` to a Boolean
    function property `∀ n, Set (BooleanFunction n)`. -/
def phasePullback
    (P_unitary : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ))
    (n : ℕ) : Set (BooleanFunction n) :=
  {f : BooleanFunction n | phaseEmbed f ∈ P_unitary n}

@[simp] theorem mem_phasePullback_iff
    {P_unitary : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)}
    {n : ℕ} {f : BooleanFunction n} :
    f ∈ phasePullback P_unitary n ↔ phaseEmbed f ∈ P_unitary n := Iff.rfl

theorem phasePullback_disjoint
    {P_yes P_no : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)}
    (hdisj : ∀ n : ℕ, PvPCore.DisjointPromise (fun U => U ∈ P_yes n) (fun U => U ∈ P_no n))
    (n : ℕ) :
    Disjoint (phasePullback P_yes n) (phasePullback P_no n) :=
  Set.disjoint_left.mpr fun f hy hn => hdisj n (phaseEmbed f) hy hn

/-- The cardinality of `phasePullback P_unitary n` equals the cardinality of `P_unitary n`
    intersected with the diagonal phase subgroup `Set.range (@phaseEmbed n)`. -/
theorem phasePullback_ncard_eq
    (P_unitary : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)) (n : ℕ) :
    (phasePullback P_unitary n).ncard =
      (P_unitary n ∩ Set.range (@phaseEmbed n)).ncard := by
  rw [← Set.ncard_image_of_injective (phasePullback P_unitary n) phaseEmbed_injective]
  congr 1
  ext U
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf, ⟨f, rfl⟩⟩
  · rintro ⟨hU, ⟨f, rfl⟩⟩
    exact ⟨f, hU, rfl⟩

/-- **`phasePullback_isLarge_iff`**:
    `NaturalProof.IsLarge (phasePullback P_unitary)` holds iff `P_unitary n` contains at least a
    `2 ^ (-c * n)` fraction of all `2 ^ (2 ^ n)` diagonal phase unitaries `Set.range phaseEmbed`. -/
theorem phasePullback_isLarge_iff
    (P_unitary : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)) :
    NaturalProof.IsLarge (phasePullback P_unitary) ↔
      ∃ c : ℕ, ∀ᶠ n in atTop,
        2 ^ 2 ^ n ≤ 2 ^ (c * n) * (P_unitary n ∩ Set.range (@phaseEmbed n)).ncard := by
  unfold NaturalProof.IsLarge
  simp_rw [phasePullback_ncard_eq]

/-- **`phasePullback_isUseful_PPoly_iff`**:
    `NaturalProof.IsUseful PPoly (phasePullback P_yes)` holds iff for every polynomially bounded
    gate budget `s`, eventually every Boolean function `f` with `phaseEmbed f ∈ P_yes n` requires
    strictly more than `s n` De Morgan gates. -/
theorem phasePullback_isUseful_PPoly_iff
    (P_yes : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)) :
    NaturalProof.IsUseful PPoly (phasePullback P_yes) ↔
      ∀ s : ℕ → ℕ, PolynomiallyBounded s →
        ∀ᶠ n in atTop, ∀ f : BooleanFunction n,
          phaseEmbed f ∈ P_yes n → s n < complexity interpretation (single f) :=
  isUseful_PPoly_iff

/-- Promise-form usefulness transfer: if `(P_yes, P_no)` is a disjoint unitary promise property
    and every `s(n)`-gate Boolean function's phase unitary `phaseEmbed f` eventually lands in
    `P_no n`, then `phasePullback P_yes` is `IsUseful PPoly`. -/
theorem phasePullback_isUseful_of_promise
    {P_yes P_no : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)}
    (hdisj : ∀ n : ℕ, PvPCore.DisjointPromise (fun U => U ∈ P_yes n) (fun U => U ∈ P_no n))
    (hno : ∀ s : ℕ → ℕ, PolynomiallyBounded s →
      ∀ᶠ n in atTop, ∀ f : BooleanFunction n,
        complexity interpretation (single f) ≤ s n → phaseEmbed f ∈ P_no n) :
    NaturalProof.IsUseful PPoly (phasePullback P_yes) := by
  rw [phasePullback_isUseful_PPoly_iff]
  intro s hs
  filter_upwards [hno s hs] with n hn f hyes
  exact Nat.lt_of_not_ge fun hle => hdisj n (phaseEmbed f) hyes (hn f hle)

/-- Constructivity + largeness transfer: if `P_yes` is large on `{D_f}` and has a diagonal
    matrix recognizer `D_mat` of De Morgan circuit complexity `≤ cost (2 ^ n)` for a polynomially
    bounded `cost`, then `phasePullback P_yes` is `PPoly`-natural (`NaturalProof.IsNatural PPoly`). -/
theorem phasePullback_isNatural_PPoly_of_diag_recognizer
    {P_yes : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)}
    {cost : ℕ → ℕ} (hcost : PolynomiallyBounded cost)
    (hlarge : ∃ c : ℕ, ∀ᶠ n in atTop,
      2 ^ 2 ^ n ≤ 2 ^ (c * n) * (P_yes n ∩ Set.range (@phaseEmbed n)).ncard)
    (D_mat : ∀ n : ℕ, BooleanFunction (2 ^ n))
    (hrec : ∀ (n : ℕ) (f : BooleanFunction n),
      D_mat n (diagTruthTable (phaseEmbed f)) = true ↔ phaseEmbed f ∈ P_yes n)
    (hsize : ∀ n : ℕ, complexity interpretation (single (D_mat n)) ≤ cost (2 ^ n)) :
    NaturalProof.IsNatural PPoly (phasePullback P_yes) := by
  refine ⟨phasePullback P_yes, fun _ => Set.Subset.rfl,
    (phasePullback_isLarge_iff P_yes).mpr hlarge, ?_⟩
  apply truthTableLanguage_mem_PPoly_of_complexity_le _ hcost
  intro n
  have heq : truthTableTest (phasePullback P_yes n) = D_mat n := by
    funext T
    obtain ⟨f, rfl⟩ := (truthTable n).surjective T
    have hd : diagTruthTable (phaseEmbed f) = truthTable n f := diagTruthTable_phaseEmbed f
    rw [Bool.eq_iff_iff, truthTableTest_truthTable_eq_true_iff, mem_phasePullback_iff,
        ← hrec n f, hd]
  rw [heq]
  exact hsize n

/-- **Flagship Dual-Layer Unitary-to-Classical Natural Proofs Barrier
    (`unitary_phase_pullback_natural_barrier`)**:
    Suppose `(P_yes, P_no)` is a disjoint unitary promise property on `2^n × 2^n` integer matrices
    whose restriction to diagonal phase unitaries `{D_f}` is large and `P/poly`-recognizable from
    diagonal matrix descriptions (`D_mat`), while every polynomial-size Boolean function's phase
    unitary `D_f` eventually lies in `P_no n`. Then under any exponentially secure polynomial-size
    PRF family `F` (`IsExponentiallySecure F`), `not_isUseful_PPoly_of_isNatural` yields a
    contradiction (`False`)! -/
theorem unitary_phase_pullback_natural_barrier
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {F : ∀ n, Key n → BooleanFunction n} {s cost : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, complexity interpretation (single (F n key)) ≤ s n)
    (hsecure : IsExponentiallySecure F)
    {P_yes P_no : ∀ n : ℕ, Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ)}
    (hdisj : ∀ n : ℕ, PvPCore.DisjointPromise (fun U => U ∈ P_yes n) (fun U => U ∈ P_no n))
    (hcost : PolynomiallyBounded cost)
    (hlarge : ∃ c : ℕ, ∀ᶠ n in atTop,
      2 ^ 2 ^ n ≤ 2 ^ (c * n) * (P_yes n ∩ Set.range (@phaseEmbed n)).ncard)
    (D_mat : ∀ n : ℕ, BooleanFunction (2 ^ n))
    (hrec : ∀ (n : ℕ) (f : BooleanFunction n),
      D_mat n (diagTruthTable (phaseEmbed f)) = true ↔ phaseEmbed f ∈ P_yes n)
    (hsize : ∀ n : ℕ, complexity interpretation (single (D_mat n)) ≤ cost (2 ^ n))
    (huseful_no : ∀ q : ℕ → ℕ, PolynomiallyBounded q →
      ∀ᶠ n in atTop, ∀ f : BooleanFunction n,
        complexity interpretation (single f) ≤ q n → phaseEmbed f ∈ P_no n) :
    False := by
  have hnat : NaturalProof.IsNatural PPoly (phasePullback P_yes) :=
    phasePullback_isNatural_PPoly_of_diag_recognizer hcost hlarge D_mat hrec hsize
  have huse : NaturalProof.IsUseful PPoly (phasePullback P_yes) :=
    phasePullback_isUseful_of_promise hdisj huseful_no
  exact not_isUseful_PPoly_of_isNatural hs hF hsecure hnat huse

end AsymptoticPullbackBridge

end PvPBridge
