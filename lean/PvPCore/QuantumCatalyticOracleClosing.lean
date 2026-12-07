/-
  PvPCore/QuantumCatalyticOracleClosing.lean
  Constructive, `Classical.choice`-free, zero-`sorryAx` end-to-end closure of the relativized
  quantum catalytic oracle separation `CL^O ⊈ QCL^O`:

  - Part 1: Actual `T`-Query Mixed-Oracle Quantum Circuit (`MixedOracleQAlg`) over `ComplexPair R`
            querying `(U_{O_ans}, U_Π)` -> Exact Symbolic Matching-Indicator Polynomial Expansion
            (`SymMatchingPoly`) with `deg ≤ 2T` and `b ≥ 1`, Exact Deduplication & Contradiction
            Pruning (`dedupSymMonomial_eval_eq`), 3-Peel Exact Bipartite-Matching Bijection
            (`cleanMonomial_matching_count_eq`), Denominator-Cleared Falling-Factorial Reduction
            (`mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0`), and Unconditional
            `EQP^O` Query Lower Bound (`no_T_query_mixed_eqp_alg_solves_oracleSlice`: `M + 1 ≤ 2T`).
  - Part 2: `BFM+25` §4 Relativized `QCL^O ⊆ EQP^O` Equal-Halting-Time & Worst-Case Runtime Bounds:
            Exact Kraus Scalar-Rigidity from Pure-State or Single-EPR Catalyst Restoration
            (`qcl_kraus_scalar_of_pure_restoration`, `qcl_kraus_scalar_of_epr_restoration`),
            Catalyst-Independence of Halting-Time Distributions (`qcl_step_halt_prob_catalyst_independent`,
            `BFM+25` Theorem 8), Nilpotent-Krylov Orthogonal-Slice Linear Independence & Worst-Case
            Halting Bound `T_exact ≤ D_s` (`qcl_worst_case_runtime_le_clean_dim`, `BFM+25` Theorem 9),
            Exact Unitary Deferred-Measurement Compilation into `MixedOracleQAlg`
            (`compileOracleQCLToMixedAlg`), and Unconditional End-to-End `CL^O ⊈ QCL^O` Separation
            on `OracleSlice (2^(4n) - 2^n) (2^n)` (`cl_separates_from_qcl_on_oracleSlice`).
  - Part 3: Operational Stepwise Reversible `CL^O` Machine (`clStepwiseOracleMachine`) with Constant
            Clean Register `Fin 16`, One Oracle Call per Step, Explicit Inverse Step, First-Halting
            Time `≤ 2M + 5`, Average Halting Time `≤ 3`, and Exact Catalyst Restoration, against
            Every Exact `OracleQCLMachine` of the Same Clean Dimension
            (`stepwise_cl_vs_qcl_same_clean_dim_separation`).
-/

import PvPCore.HeavyTailQCL
import PvPCore.AdaptiveBQCLCollapse

namespace PvPCore

open CommRingOps LinearOrderedCommRing ComplexPair

/-! ### Part 0: Complex Integral-Domain Linear Algebra, List Sums, & Matching Combinatorics -/

section OracleClosingPrelims

/-! #### ComplexPair Integral-Domain & Norm-Positivity Lemmas -/

section ComplexDomain

variable {R : Type} [LinearOrderedCommRing R]

theorem qco_normSq_nonneg (z : ComplexPair R) : le 0 (normSq z) :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem qco_normSq_eq_zero_iff (z : ComplexPair R) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : z.re = 0 := by
      rcases lt_trichotomy z.re 0 with hlt | heq | hgt
      · exfalso
        have hpos : 0 < z.re * z.re := mul_self_pos (ne_of_lt hlt)
        have htot : 0 < normSq z := by
          unfold normSq
          rw [add_comm]
          exact add_pos_of_nonneg_of_pos (mul_self_nonneg z.im) hpos
        rw [h] at htot; exact lt_irrefl 0 htot
      · exact heq
      · exfalso
        have hpos : 0 < z.re * z.re := mul_self_pos (ne_of_lt hgt).symm
        have htot : 0 < normSq z := by
          unfold normSq
          rw [add_comm]
          exact add_pos_of_nonneg_of_pos (mul_self_nonneg z.im) hpos
        rw [h] at htot; exact lt_irrefl 0 htot
    have him : z.im = 0 := by
      unfold normSq at h
      rw [hre, mul_zero, zero_add] at h
      exact (LinearOrderedCommRing.mul_eq_zero h).elim id id
    exact ComplexPair.ext hre him
  · intro h
    rw [h]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]

theorem qco_cNormSq_nonneg {D : Nat} (v : Fin D → ComplexPair R) : le 0 (cNormSq v) := by
  unfold cNormSq
  induction D with
  | zero => exact le_refl 0
  | succ D ih =>
      simp only [finSum]
      exact add_nonneg (ih (fun i => v i.castSucc)) (qco_normSq_nonneg (v (Fin.last D)))

theorem qco_cNormSq_eq_zero_iff {D : Nat} (v : Fin D → ComplexPair R) :
    cNormSq v = 0 ↔ ∀ i : Fin D, v i = 0 := by
  constructor
  · intro h
    induction D with
    | zero => intro i; exact Fin.elim0 i
    | succ D ih =>
        unfold cNormSq at h
        simp only [finSum] at h
        have hpre_nn : le 0 (cNormSq (fun i : Fin D => v i.castSucc)) := qco_cNormSq_nonneg _
        have hlast_nn : le 0 (normSq (v (Fin.last D))) := qco_normSq_nonneg _
        have hpre0 : cNormSq (fun i : Fin D => v i.castSucc) = 0 := by
          rcases hpre_nn with hpos | hz
          · exfalso
            have htot : 0 < cNormSq (fun i : Fin D => v i.castSucc) + normSq (v (Fin.last D)) := by
              rw [add_comm]; exact add_pos_of_nonneg_of_pos hlast_nn hpos
            unfold cNormSq at htot; rw [h] at htot; exact lt_irrefl 0 htot
          · exact hz.symm
        have hlast0 : normSq (v (Fin.last D)) = 0 := by
          unfold cNormSq at hpre0
          rw [hpre0, zero_add] at h
          exact h
        have ih' := ih (fun i : Fin D => v i.castSucc) hpre0
        intro i
        exact Fin.lastCases ((qco_normSq_eq_zero_iff _).mp hlast0) ih' i
  · intro h
    unfold cNormSq
    exact finSum_eq_zero (fun i => (qco_normSq_eq_zero_iff _).mpr (h i))

theorem qco_complex_mul_eq_zero {z w : ComplexPair R} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  have hn : normSq (z * w) = 0 := (qco_normSq_eq_zero_iff _).mpr h
  rw [normSq_mul] at hn
  rcases LinearOrderedCommRing.mul_eq_zero hn with hz | hw
  · exact Or.inl ((qco_normSq_eq_zero_iff z).mp hz)
  · exact Or.inr ((qco_normSq_eq_zero_iff w).mp hw)

theorem qco_complex_mul_ne_zero {z w : ComplexPair R} (hz : z ≠ 0) (hw : w ≠ 0) : z * w ≠ 0 :=
  fun h => (qco_complex_mul_eq_zero h).elim hz hw

theorem qco_complex_eq_zero_or_ne_zero (z : ComplexPair R) : z = 0 ∨ z ≠ 0 := by
  rcases lt_trichotomy z.re 0 with hrl | hre | hrg
  · exact Or.inr (fun h => ne_of_lt hrl (congrArg ComplexPair.re h))
  · rcases lt_trichotomy z.im 0 with hil | him | hig
    · exact Or.inr (fun h => ne_of_lt hil (congrArg ComplexPair.im h))
    · exact Or.inl (ComplexPair.ext hre him)
    · exact Or.inr (fun h => ne_of_lt hig (congrArg ComplexPair.im h).symm)
  · exact Or.inr (fun h => ne_of_lt hrg (congrArg ComplexPair.re h).symm)

theorem qco_forall_eq_zero_or_exists_ne_zero_complex :
    ∀ {n : Nat} (f : Fin n → ComplexPair R),
      (∀ i : Fin n, f i = 0) ∨ (∃ i : Fin n, f i ≠ 0)
  | 0, _ => Or.inl (fun i => Fin.elim0 i)
  | n + 1, f => by
      rcases qco_complex_eq_zero_or_ne_zero (f (Fin.last n)) with hlast | hlast
      · rcases qco_forall_eq_zero_or_exists_ne_zero_complex (fun i : Fin n => f i.castSucc) with
          hpre | ⟨i0, hi0⟩
        · exact Or.inl (fun i => Fin.lastCases hlast hpre i)
        · exact Or.inr ⟨i0.castSucc, hi0⟩
      · exact Or.inr ⟨Fin.last n, hlast⟩

theorem qco_complex_one_ne_zero : (1 : ComplexPair R) ≠ 0 := fun h =>
  ne_of_lt zero_lt_one (congrArg ComplexPair.re h).symm

/-- Constructive fraction-free Bareiss kernel theorem over `ComplexPair R` (`100%` Choice-free):
    every `r × (r + 1)` complex matrix has a nonzero right-kernel vector. -/
theorem exists_nonzero_kernel_complex :
    ∀ (r : Nat) (A : Mat r (r + 1) (ComplexPair R)),
      ∃ x : Fin (r + 1) → ComplexPair R,
        (∃ p : Fin (r + 1), x p ≠ 0) ∧
        (∀ i : Fin r, finSum (fun p : Fin (r + 1) => A i p * x p) = 0)
  | 0, _ => ⟨fun _ => 1, ⟨0, qco_complex_one_ne_zero⟩, fun i => Fin.elim0 i⟩
  | r + 1, A => by
      rcases qco_forall_eq_zero_or_exists_ne_zero_complex (fun q => A (Fin.last r) q) with
        hlast | ⟨q0, hq0⟩
      · obtain ⟨y, ⟨p0, hp0⟩, hy⟩ :=
          exists_nonzero_kernel_complex r (fun i p => A i.castSucc p.castSucc)
        refine ⟨htSnoc (0 : ComplexPair R) y, ⟨p0.castSucc, by rw [htSnoc_castSucc]; exact hp0⟩, ?_⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact finSum_eq_zero (fun q => by
            show A (Fin.last r) q * _ = 0
            rw [hlast q, zero_mul])
        · show finSum (fun p : Fin (r + 1) =>
              A j.castSucc p.castSucc * htSnoc (0 : ComplexPair R) y p.castSucc) +
            A j.castSucc (Fin.last (r + 1)) * htSnoc (0 : ComplexPair R) y (Fin.last (r + 1)) = 0
          simp only [htSnoc_castSucc, htSnoc_last, mul_zero, add_zero]
          exact hy j
      · let σ : Fin (r + 2) → Fin (r + 2) := swapFin q0 (Fin.last (r + 1))
        let A1 : Mat (r + 1) (r + 2) (ComplexPair R) := fun i q => A i (σ q)
        let a0 : ComplexPair R := A1 (Fin.last r) (Fin.last (r + 1))
        have ha0 : a0 ≠ 0 := by
          show A (Fin.last r) (σ (Fin.last (r + 1))) ≠ 0
          rw [show σ (Fin.last (r + 1)) = q0 from swapFin_right _ _]
          exact hq0
        let B : Mat r (r + 1) (ComplexPair R) := fun i p =>
          a0 * A1 i.castSucc p.castSucc -
            A1 (Fin.last r) p.castSucc * A1 i.castSucc (Fin.last (r + 1))
        obtain ⟨y, ⟨p0, hp0⟩, hy⟩ := exists_nonzero_kernel_complex r B
        let x1 : Fin (r + 2) → ComplexPair R := htSnoc
          (-finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p))
          (fun p => a0 * y p)
        have hx1 : ∀ i : Fin (r + 1), finSum (fun q : Fin (r + 2) => A1 i q * x1 q) = 0 := by
          intro i
          show finSum (fun p : Fin (r + 1) => A1 i p.castSucc * x1 p.castSucc) +
            A1 i (Fin.last (r + 1)) * x1 (Fin.last (r + 1)) = 0
          simp only [x1, htSnoc_castSucc, htSnoc_last]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [finSum_congr (g := fun p : Fin (r + 1) =>
                a0 * (A1 (Fin.last r) p.castSucc * y p)) (fun p => mul_left_comm _ _ _),
              finSum_mul_left]
            show a0 * _ + a0 * _ = 0
            rw [mul_neg, add_neg]
          · rw [← hy j, mul_neg, ← finSum_mul_left, ← sub_eq_add_neg, ← finSum_sub]
            exact finSum_congr (fun p => by
              show A1 j.castSucc p.castSucc * (a0 * y p) -
                A1 j.castSucc (Fin.last (r + 1)) * (A1 (Fin.last r) p.castSucc * y p) =
                (a0 * A1 j.castSucc p.castSucc -
                  A1 (Fin.last r) p.castSucc * A1 j.castSucc (Fin.last (r + 1))) * y p
              poly_ring_r)
        refine ⟨fun q => x1 (σ q), ⟨σ p0.castSucc, ?_⟩, fun i => ?_⟩
        · show x1 (σ (σ p0.castSucc)) ≠ 0
          rw [show σ (σ p0.castSucc) = p0.castSucc from swapFin_involutive _ _ _]
          simp only [x1, htSnoc_castSucc]
          exact qco_complex_mul_ne_zero ha0 hp0
        · rw [← finSum_swap q0 (Fin.last (r + 1))]
          refine (finSum_congr (fun k => ?_)).trans (hx1 i)
          show A i (σ k) * x1 (σ (σ k)) = A i (σ k) * x1 k
          rw [show σ (σ k) = k from swapFin_involutive _ _ _]

/-- Dimension bound over `ComplexPair R`: `m` linearly independent vectors in `ℂ(R)^N` satisfy `m ≤ N`. -/
theorem complex_linIndep_card_le {m N : Nat}
    (v : Fin m → Fin N → ComplexPair R)
    (hind : ∀ c : Fin m → ComplexPair R,
      (∀ r : Fin N, finSum (fun i : Fin m => c i * v i r) = 0) →
      ∀ i : Fin m, c i = 0) :
    m ≤ N := by
  by_cases hle : m ≤ N
  · exact hle
  · exfalso
    have hlt : N + 1 ≤ m := by omega
    let A : Mat N (N + 1) (ComplexPair R) := fun r p => v ⟨p.val, by omega⟩ r
    obtain ⟨x, ⟨p0, hp0⟩, hx⟩ := exists_nonzero_kernel_complex N A
    let c : Fin m → ComplexPair R := fun i =>
      if h : i.val < N + 1 then x ⟨i.val, h⟩ else 0
    have hc_zero : ∀ r : Fin N, finSum (fun i : Fin m => c i * v i r) = 0 := by
      intro r
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
      have hsplit : finSum (fun i : Fin m => c i * v i r) =
          finSum (fun p : Fin (N + 1) => c ⟨p.val, by omega⟩ * v ⟨p.val, by omega⟩ r) +
          finSum (fun q : Fin d => c ⟨(N + 1) + q.val, by omega⟩ * v ⟨(N + 1) + q.val, by omega⟩ r) := by
        subst hd
        exact finSum_split (fun i : Fin (N + 1 + d) => c i * v i r)
      rw [hsplit]
      have h1 : finSum (fun p : Fin (N + 1) => c ⟨p.val, by omega⟩ * v ⟨p.val, by omega⟩ r) = 0 := by
        rw [finSum_congr (g := fun p : Fin (N + 1) => A r p * x p) (fun p => by
          have hp : (⟨p.val, p.isLt⟩ : Fin (N + 1)) = p := Fin.eta p p.isLt
          simp only [c, p.isLt, ↓reduceDIte, hp, A, mul_comm])]
        exact hx r
      have h2 : finSum (fun q : Fin d =>
          c ⟨(N + 1) + q.val, by omega⟩ * v ⟨(N + 1) + q.val, by omega⟩ r) = 0 := by
        apply finSum_eq_zero
        intro q
        have hnot : ¬ ((N + 1) + q.val < N + 1) := by omega
        simp only [c, hnot, ↓reduceDIte, zero_mul]
      rw [h1, h2, add_zero]
    have hzero_p0 := hind c hc_zero ⟨p0.val, by omega⟩
    simp only [c, p0.isLt, ↓reduceDIte] at hzero_p0
    exact hp0 hzero_p0

end ComplexDomain

/-! #### Ring-Level `ComplexPair`, Matrix-Vector, & Permutation-Unitary Lemmas -/

section ComplexRingHelpers

variable {R : Type} [CommRingOps R]

theorem qco_normSq_sub (z w : ComplexPair R) :
    normSq z - normSq w = ((z - w) * conj (z + w)).re := by
  simp only [normSq, mul_re, sub_re, sub_im, conj_re, conj_im, add_re, add_im]
  poly_ring_r

theorem qco_cMatVec_mul {D : Nat} (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i
  unfold cMatVec matMul
  calc finSum (fun k => finSum (fun l => A i l * B l k) * v k)
      = finSum (fun k => finSum (fun l => A i l * (B l k * v k))) :=
        finSum_congr (fun k => by rw [← finSum_mul_right]; exact finSum_congr (fun l => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * v k))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * v k)) :=
        finSum_congr (fun l => finSum_mul_left _ _)

theorem qco_cMatVec_id {D : Nat} (v : Fin D → ComplexPair R) :
    cMatVec (matId D : Mat D D (ComplexPair R)) v = v := by
  funext i
  unfold cMatVec matId
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

theorem qco_cMatVec_add {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i + v i) = fun i => cMatVec A u i + cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_add]
  exact finSum_congr (fun j => left_distrib _ _ _)

theorem qco_cMatVec_sub {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i - v i) = fun i => cMatVec A u i - cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_sub]
  exact finSum_congr (fun j => mul_sub _ _ _)

theorem qco_cMatVec_scale {D : Nat} (A : Mat D D (ComplexPair R))
    (α : ComplexPair R) (v : Fin D → ComplexPair R) :
    cMatVec A (fun i => α * v i) = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_left_comm _ _ _)

theorem qco_cMatVec_zero {D : Nat} (A : Mat D D (ComplexPair R)) :
    cMatVec A (fun _ : Fin D => (0 : ComplexPair R)) = fun _ => 0 := by
  funext i; unfold cMatVec; exact finSum_eq_zero (fun _ => mul_zero _)

/-- Permutation matrix of an involution `p` over `ComplexPair R`. -/
def qcoInvPermMat {D : Nat} (p : Fin D → Fin D) : Mat D D (ComplexPair R) :=
  fun r c => if r = p c then 1 else 0

theorem qcoInvPermMat_cAdjoint {D : Nat} (p : Fin D → Fin D) (hinv : ∀ i, p (p i) = i) :
    cAdjoint (qcoInvPermMat (R := R) p) = qcoInvPermMat p := by
  funext r c
  simp only [cAdjoint, qcoInvPermMat]
  have hiff : c = p r ↔ r = p c :=
    ⟨fun h => by rw [h, hinv], fun h => by rw [h, hinv]⟩
  by_cases h : r = p c
  · have h' : c = p r := hiff.mpr h
    have hl : (if c = p r then (1 : ComplexPair R) else 0) = 1 := by
      split
      · rfl
      · exact absurd h' ‹_›
    have hr : (if r = p c then (1 : ComplexPair R) else 0) = 1 := by
      split
      · rfl
      · exact absurd h ‹_›
    rw [hl, hr]
    ext <;> simp <;> poly_ring_r
  · have h' : ¬ (c = p r) := fun hc => h (hiff.mp hc)
    have hl : (if c = p r then (1 : ComplexPair R) else 0) = 0 := by
      split
      · exact absurd ‹_› h'
      · rfl
    have hr : (if r = p c then (1 : ComplexPair R) else 0) = 0 := by
      split
      · exact absurd ‹_› h
      · rfl
    rw [hl, hr]
    ext <;> simp <;> poly_ring_r

theorem qcoInvPermMat_sq {D : Nat} (p : Fin D → Fin D) (hinv : ∀ i, p (p i) = i) :
    matMul (qcoInvPermMat (R := R) p) (qcoInvPermMat p) = matId D := by
  funext r c
  simp only [matMul, qcoInvPermMat, matId]
  rw [finSum_eq_single (p r) (fun l hl => by
    have hne : r ≠ p l := fun h => hl (by rw [h, hinv])
    simp [hne, zero_mul])]
  rw [hinv r]
  simp only [↓reduceIte, one_mul]
  have hiff : p r = p c ↔ r = c :=
    ⟨fun h => by have := congrArg p h; rwa [hinv, hinv] at this, fun h => by rw [h]⟩
  by_cases hrc : r = c
  · subst hrc
    have hl : (if p r = p r then (1 : ComplexPair R) else 0) = 1 := by
      split
      · rfl
      · exact absurd rfl ‹_›
    have hr : (if r = r then (1 : ComplexPair R) else 0) = 1 := by
      split
      · rfl
      · exact absurd rfl ‹_›
    rw [hl, hr]
  · have hne : p r ≠ p c := fun h => hrc (hiff.mp h)
    have hl : (if p r = p c then (1 : ComplexPair R) else 0) = 0 := by
      split
      · exact absurd ‹_› hne
      · rfl
    have hr : (if r = c then (1 : ComplexPair R) else 0) = 0 := by
      split
      · exact absurd ‹_› hrc
      · rfl
    rw [hl, hr]

theorem qcoInvPermMat_unitary {D : Nat} (p : Fin D → Fin D) (hinv : ∀ i, p (p i) = i) :
    IsUnitaryMat (qcoInvPermMat (R := R) p) := by
  unfold IsUnitaryMat
  rw [qcoInvPermMat_cAdjoint p hinv]
  exact ⟨qcoInvPermMat_sq p hinv, qcoInvPermMat_sq p hinv⟩

theorem qcoInvPermMat_cMatVec {D : Nat} (p : Fin D → Fin D) (hinv : ∀ i, p (p i) = i)
    (v : Fin D → ComplexPair R) (r : Fin D) :
    cMatVec (qcoInvPermMat p) v r = v (p r) := by
  unfold cMatVec qcoInvPermMat
  rw [finSum_eq_single (p r) (fun c hc => by
    have hne : r ≠ p c := fun h => hc (by rw [h, hinv])
    simp [hne, zero_mul])]
  rw [hinv r]; simp [one_mul]

end ComplexRingHelpers

/-! #### List Sums, Constructive Deduplication, & Matching Enumeration Lemmas -/

/-- Structural list sum over any `[Zero R] [Add R]`. -/
def qcoListSum {α R : Type} [Zero R] [Add R] : List α → (α → R) → R
  | [], _ => 0
  | a :: as, f => f a + qcoListSum as f

section ListSumLemmas

variable {R : Type} [CommRingOps R]

theorem qcoListSum_nil {α : Type} (f : α → R) : qcoListSum [] f = 0 := rfl
theorem qcoListSum_cons {α : Type} (a : α) (as : List α) (f : α → R) :
    qcoListSum (a :: as) f = f a + qcoListSum as f := rfl

theorem qcoListSum_congr {α : Type} :
    ∀ {l : List α} {f g : α → R}, (∀ a ∈ l, f a = g a) → qcoListSum l f = qcoListSum l g
  | [], _, _, _ => rfl
  | a :: as, f, g, h => by
      simp only [qcoListSum]
      rw [h a List.mem_cons_self,
        qcoListSum_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem qcoListSum_eq_zero {α : Type} :
    ∀ {l : List α} {f : α → R}, (∀ a ∈ l, f a = 0) → qcoListSum l f = 0
  | [], _, _ => rfl
  | a :: as, f, h => by
      simp only [qcoListSum]
      rw [h a List.mem_cons_self, qcoListSum_eq_zero (fun x hx => h x (List.mem_cons_of_mem a hx)),
        add_zero]

theorem qcoListSum_append {α : Type} :
    ∀ (l1 l2 : List α) (f : α → R),
      qcoListSum (l1 ++ l2) f = qcoListSum l1 f + qcoListSum l2 f
  | [], l2, f => by simp [qcoListSum, zero_add]
  | a :: as, l2, f => by
      simp only [List.cons_append, qcoListSum]
      rw [qcoListSum_append as l2 f, add_assoc]

theorem qcoListSum_add {α : Type} :
    ∀ (l : List α) (f g : α → R),
      qcoListSum l (fun a => f a + g a) = qcoListSum l f + qcoListSum l g
  | [], _, _ => by simp [qcoListSum, add_zero]
  | a :: as, f, g => by
      simp only [qcoListSum]
      rw [qcoListSum_add as f g, add_add_add_comm]

theorem qcoListSum_neg {α : Type} :
    ∀ (l : List α) (f : α → R),
      qcoListSum l (fun a => -f a) = -qcoListSum l f
  | [], _ => neg_zero.symm
  | a :: as, f => by
      simp only [qcoListSum]
      rw [qcoListSum_neg as f, neg_add_distrib]

theorem qcoListSum_sub {α : Type} (l : List α) (f g : α → R) :
    qcoListSum l (fun a => f a - g a) = qcoListSum l f - qcoListSum l g := by
  rw [qcoListSum_congr (fun a _ => sub_eq_add_neg (f a) (g a)),
      qcoListSum_add, qcoListSum_neg, sub_eq_add_neg]

theorem qcoListSum_mul_left {α : Type} (c : R) :
    ∀ (l : List α) (f : α → R),
      qcoListSum l (fun a => c * f a) = c * qcoListSum l f
  | [], _ => (mul_zero c).symm
  | a :: as, f => by
      simp only [qcoListSum]
      rw [qcoListSum_mul_left c as f, left_distrib]

theorem qcoListSum_mul_right {α : Type} (c : R) :
    ∀ (l : List α) (f : α → R),
      qcoListSum l (fun a => f a * c) = qcoListSum l f * c
  | [], _ => (zero_mul c).symm
  | a :: as, f => by
      simp only [qcoListSum]
      rw [qcoListSum_mul_right c as f, right_distrib]

theorem qcoListSum_const {α : Type} (c : R) :
    ∀ (l : List α), qcoListSum l (fun _ => c) = natCast l.length * c
  | [] => by simp [qcoListSum, natCast_zero, zero_mul]
  | a :: as => by
      simp only [qcoListSum, List.length_cons, natCast_succ, right_distrib, one_mul]
      rw [qcoListSum_const c as, add_comm]

theorem qcoListSum_indicator {α : Type} (c : R) (p : α → Bool) :
    ∀ (l : List α),
      qcoListSum l (fun a => if p a then c else 0) = c * natCast (l.filter p).length
  | [] => by simp [qcoListSum, natCast_zero, mul_zero]
  | a :: as => by
      simp only [qcoListSum, List.filter]
      cases hpa : p a with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          exact qcoListSum_indicator c p as
      | true =>
          simp only [↓reduceIte, List.length_cons, natCast_succ, left_distrib, mul_one]
          rw [qcoListSum_indicator c p as, add_comm]

theorem qcoListSum_comm {α β : Type} :
    ∀ (la : List α) (lb : List β) (f : α → β → R),
      qcoListSum la (fun a => qcoListSum lb (fun b => f a b)) =
        qcoListSum lb (fun b => qcoListSum la (fun a => f a b))
  | [], lb, _ => (qcoListSum_eq_zero (fun _ _ => rfl)).symm
  | a :: as, lb, f => by
      simp only [qcoListSum]
      rw [qcoListSum_comm as lb f, ← qcoListSum_add]

theorem qcoListSum_map {α β : Type} (g : α → β) (f : β → R) :
    ∀ (l : List α), qcoListSum (l.map g) f = qcoListSum l (fun a => f (g a))
  | [] => rfl
  | a :: as => by simp only [List.map_cons, qcoListSum]; rw [qcoListSum_map g f as]

theorem qcoListSum_flatMap {α β : Type} (g : α → List β) (f : β → R) :
    ∀ (l : List α), qcoListSum (l.flatMap g) f = qcoListSum l (fun a => qcoListSum (g a) f)
  | [] => rfl
  | a :: as => by
      simp only [List.flatMap_cons, qcoListSum_append, qcoListSum]
      rw [qcoListSum_flatMap g f as]

theorem qcoListSum_re_complex {α : Type} :
    ∀ (l : List α) (f : α → ComplexPair R),
      (qcoListSum l f).re = qcoListSum l (fun a => (f a).re)
  | [], _ => rfl
  | a :: as, f => by
      simp only [qcoListSum, ComplexPair.add_re]
      rw [qcoListSum_re_complex as f]

theorem qcoListSum_conj_complex {α : Type} :
    ∀ (l : List α) (f : α → ComplexPair R),
      conj (qcoListSum l f) = qcoListSum l (fun a => conj (f a))
  | [], _ => by ext <;> simp [qcoListSum] <;> poly_ring_r
  | a :: as, f => by
      simp only [qcoListSum, conj_add]
      rw [qcoListSum_conj_complex as f]

end ListSumLemmas

/-- Constructive `Classical.choice`-free list deduplication. -/
def qcoDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then qcoDedup as else a :: qcoDedup as

theorem mem_qcoDedup {α : Type} [DecidableEq α] (x : α) :
    ∀ l : List α, x ∈ qcoDedup l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: as => by
      simp only [qcoDedup]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, mem_qcoDedup x as, List.mem_cons]
        exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ ha) id⟩
      · simp only [ha, ↓reduceIte, List.mem_cons, mem_qcoDedup x as]

theorem qcoDedup_nodup {α : Type} [DecidableEq α] : ∀ l : List α, (qcoDedup l).Nodup
  | [] => List.Pairwise.nil
  | a :: as => by
      simp only [qcoDedup]
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte]; exact qcoDedup_nodup as
      · simp only [ha, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => ha ((mem_qcoDedup a as).mp hm), qcoDedup_nodup as⟩

theorem qcoDedup_length_le {α : Type} [DecidableEq α] :
    ∀ l : List α, (qcoDedup l).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: as => by
      simp only [qcoDedup]
      have ih := qcoDedup_length_le as
      by_cases ha : a ∈ as
      · simp only [ha, ↓reduceIte, List.length_cons]; omega
      · simp only [ha, ↓reduceIte, List.length_cons]; omega

theorem qcoDedup_pos_of_pos {α : Type} [DecidableEq α] :
    ∀ {l : List α}, 0 < l.length → 0 < (qcoDedup l).length
  | [], h => absurd h (Nat.lt_irrefl 0)
  | a :: as, _ => by
      have hmem : a ∈ qcoDedup (a :: as) := (mem_qcoDedup a (a :: as)).mpr List.mem_cons_self
      cases hd : qcoDedup (a :: as) with
      | nil => rw [hd] at hmem; cases hmem
      | cons _ _ => simp

theorem qco_list_all_dedup {α : Type} [DecidableEq α] (p : α → Bool) (l : List α) :
    (qcoDedup l).all p = l.all p := by
  cases h : l.all p with
  | true =>
      apply List.all_eq_true.mpr
      intro x hx
      exact List.all_eq_true.mp h x ((mem_qcoDedup x l).mp hx)
  | false =>
      cases h' : (qcoDedup l).all p with
      | false => rfl
      | true =>
          exfalso
          have : l.all p = true := List.all_eq_true.mpr (fun x hx =>
            List.all_eq_true.mp h' x ((mem_qcoDedup x l).mpr hx))
          rw [this] at h; cases h

/-- Constructive `DecidableEq` for partial matchings `Fin N0 → Option (Fin M)`. -/
instance instDecidableEqMatching {N0 M : Nat} : DecidableEq (Fin N0 → Option (Fin M)) := fun m1 m2 =>
  if h : (List.finRange N0).all (fun u => decide (m1 u = m2 u)) = true then
    isTrue (funext fun u => of_decide_eq_true (List.all_eq_true.mp h u (List.mem_finRange u)))
  else
    isFalse (fun heq => by
      apply h
      apply List.all_eq_true.mpr
      intro u _
      rw [heq]; exact decide_eq_true rfl)

/-- Splitting a `Nat` finite sum over `Fin (n + 1)` at any vertex `p : Fin (n + 1)`. -/
theorem qco_finSumNat_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Nat) :
    htFinSumNat f = f p + htFinSumNat (fun i : Fin n => f (htSuccAbove p i)) := by
  have h1 : htFinSumNat (fun i : Fin n => f (htSuccAbove p i)) =
      htFinSumNat (fun u : Fin (n + 1) => if u = p then 0 else f u) := by
    calc htFinSumNat (fun i : Fin n => f (htSuccAbove p i))
        = htFinSumNat (fun i : Fin n =>
            htFinSumNat (fun u : Fin (n + 1) =>
              if u = htSuccAbove p i then f (htSuccAbove p i) else 0)) := by
            apply htFinSumNat_congr
            intro i; exact (htFinSumNat_single (htSuccAbove p i) (f (htSuccAbove p i))).symm
      _ = htFinSumNat (fun u : Fin (n + 1) =>
            htFinSumNat (fun i : Fin n =>
              if u = htSuccAbove p i then f (htSuccAbove p i) else 0)) :=
            htFinSumNat_comm _
      _ = htFinSumNat (fun u : Fin (n + 1) => if u = p then 0 else f u) := by
            apply htFinSumNat_congr
            intro u
            by_cases hup : u = p
            · subst hup; simp only [↓reduceIte]
              apply htFinSumNat_eq_zero
              intro i
              have hne : u ≠ htSuccAbove u i := (htSuccAbove_ne u i).symm
              simp [hne]
            · simp only [hup, ↓reduceIte]
              let i0 := htPredAbove p u hup
              rw [htFinSumNat_congr (g := fun i : Fin n => if i = i0 then f u else 0) (fun i => by
                by_cases hi : i = i0
                · subst hi
                  have heq : htSuccAbove p i0 = u := htSuccAbove_predAbove p u hup
                  simp only [heq, ↓reduceIte]
                · have hne : u ≠ htSuccAbove p i := fun h =>
                    hi (htSuccAbove_injective p ((htSuccAbove_predAbove p u hup).trans h)).symm
                  simp [hne, hi])]
              exact htFinSumNat_single i0 (f u)
  rw [h1, ← htFinSumNat_single p (f p), ← htFinSumNat_add]
  apply htFinSumNat_congr
  intro u
  by_cases h : u = p <;> simp [h]

private theorem qco_nodup_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
      have hc := List.nodup_cons.mp h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, qco_nodup_map hinj hc.2⟩
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
      exact hc.1 (hinj hfx ▸ hx)

private theorem qco_nodup_append {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l2, h1, h2, hdisj => by
      have hc := List.nodup_cons.mp h1
      simp only [List.cons_append, List.nodup_cons, List.mem_append]
      exact ⟨fun hm => hm.elim hc.1 (hdisj a List.mem_cons_self),
        qco_nodup_append hc.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩

private theorem qco_nodup_flatMap {α β : Type} (g : α → List β) :
    ∀ {l : List α},
      l.Nodup →
      (∀ a ∈ l, (g a).Nodup) →
      (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ g a, x ∉ g b) →
      (l.flatMap g).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | a :: as, hnd, hge, hdisj => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply qco_nodup_append (hge a List.mem_cons_self)
      · exact qco_nodup_flatMap g hc.2
          (fun b hb => hge b (List.mem_cons_of_mem a hb))
          (fun b hb c hc' hne => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc') hne)
      · intro x hx hmem
        obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hmem
        have hne : a ≠ b := fun heq => hc.1 (heq ▸ hb)
        exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne x hx hxb

theorem allMatchings_nodup : ∀ (N0 M k : Nat), (allMatchings N0 M k).Nodup
  | 0, _, 0 => by simp [allMatchings]
  | 0, _, _ + 1 => by simp [allMatchings]
  | _ + 1, _, 0 => by simp [allMatchings]
  | _ + 1, 0, _ + 1 => by simp [allMatchings]
  | N0 + 1, M + 1, k + 1 => by
      simp only [allMatchings]
      have hinjNone : Function.Injective (extendMatchNone (N0 := N0) (M := M + 1)) := by
        intro m1 m2 h
        funext i
        have hi := congrFun h i.castSucc
        simpa [extendMatchNone, htSnoc_castSucc] using hi
      have hinjSome : ∀ s0 : Fin (M + 1),
          Function.Injective (extendMatchSome (N0 := N0) (M := M) s0) := by
        intro s0 m1 m2 h
        funext i
        have hi := congrFun h i.castSucc
        simp only [extendMatchSome, htSnoc_castSucc] at hi
        cases h1 : m1 i with
        | none =>
            cases h2 : m2 i with
            | none => rfl
            | some t2 => simp [h1, h2] at hi
        | some t1 =>
            cases h2 : m2 i with
            | none => simp [h1, h2] at hi
            | some t2 =>
                simp only [h1, h2, Option.map_some] at hi
                exact congrArg some (htSuccAbove_injective s0 (Option.some.inj hi))
      apply qco_nodup_append
      · exact qco_nodup_map hinjNone (allMatchings_nodup N0 (M + 1) (k + 1))
      · apply qco_nodup_flatMap _ (List.nodup_finRange (M + 1))
        · intro s0 _
          exact qco_nodup_map (hinjSome s0) (allMatchings_nodup N0 M k)
        · intro s1 _ s2 _ hne m hm1 hm2
          obtain ⟨m1, _, rfl⟩ := List.mem_map.mp hm1
          obtain ⟨m2, _, hEq⟩ := List.mem_map.mp hm2
          have hlast := congrFun hEq (Fin.last N0)
          simp only [extendMatchSome, htSnoc_last] at hlast
          exact hne (Option.some.inj hlast).symm
      · intro m hm1 hm2
        obtain ⟨m1, _, rfl⟩ := List.mem_map.mp hm1
        obtain ⟨s0, _, hm2'⟩ := List.mem_flatMap.mp hm2
        obtain ⟨m2, _, hEq⟩ := List.mem_map.mp hm2'
        have hlast := congrFun hEq (Fin.last N0)
        simp only [extendMatchNone, extendMatchSome, htSnoc_last] at hlast
        cases hlast

theorem qco_fallingNat_pos_of_le : ∀ {n r : Nat}, r ≤ n → 0 < fallingNat n r
  | _, 0, _ => Nat.zero_lt_one
  | n, r + 1, h => by
      rw [fallingNat_succ_right]
      exact Nat.mul_pos (qco_fallingNat_pos_of_le (by omega)) (by omega)

theorem qco_numMatchings_pos_of_le {N0 M k : Nat} (hkN : k ≤ N0) (hkM : k ≤ M) :
    0 < numMatchings N0 M k := by
  unfold numMatchings
  have hM : 0 < fallingNat M k := qco_fallingNat_pos_of_le hkM
  have hN : 0 < fallingNat N0 k := qco_fallingNat_pos_of_le hkN
  have hC : 0 < htChoose N0 k := by
    have hmul := htChoose_mul_fact N0 k
    cases hc : htChoose N0 k with
    | zero => rw [hc, Nat.zero_mul] at hmul; omega
    | succ _ => exact Nat.zero_lt_succ _
  exact Nat.mul_pos hC hM

theorem qco_natCast_pos_of_pos {R : Type} [LinearOrderedCommRing R] :
    ∀ {n : Nat}, 0 < n → (0 : R) < natCast n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by rw [natCast_one]; exact zero_lt_one
  | n + 2, _ => by
      rw [natCast_succ]
      exact add_pos (qco_natCast_pos_of_pos (Nat.zero_lt_succ n)) zero_lt_one

theorem qco_natCast_ne_zero_of_pos {R : Type} [LinearOrderedCommRing R]
    {n : Nat} (h : 0 < n) : (natCast n : R) ≠ 0 :=
  (ne_of_lt (qco_natCast_pos_of_pos h)).symm

/-- Constructive inverse matching lookup via `htFindTrueFin` (`100%` Choice-free). -/
def matchInvFromMap {N0 M : Nat} (m : Fin N0 → Option (Fin M)) (s : Fin M) : Option (Fin N0) :=
  htFindTrueFin (fun u : Fin N0 => decide (m u = some s))

/-- Injectivity predicate on the `some`-domain of a partial matching. -/
def IsMatchingInj {N0 M : Nat} (m : Fin N0 → Option (Fin M)) : Prop :=
  ∀ u1 u2 s, m u1 = some s → m u2 = some s → u1 = u2

/-- Constructive `Decidable` instance for `IsMatchingInj` (`100%` Choice-free). -/
instance instDecidableIsMatchingInj {N0 M : Nat} (m : Fin N0 → Option (Fin M)) :
    Decidable (IsMatchingInj m) :=
  if h : (List.finRange N0).all (fun u1 => (List.finRange N0).all (fun u2 =>
      match m u1, m u2 with
      | some s1, some s2 => decide (s1 = s2 → u1 = u2)
      | _, _ => true)) = true then
    isTrue (fun u1 u2 s h1 h2 => by
      have h1' := List.all_eq_true.mp h u1 (List.mem_finRange u1)
      have h2' := List.all_eq_true.mp h1' u2 (List.mem_finRange u2)
      rw [h1, h2] at h2'
      exact of_decide_eq_true h2' rfl)
  else
    isFalse (fun hinj => by
      apply h
      apply List.all_eq_true.mpr; intro u1 _
      apply List.all_eq_true.mpr; intro u2 _
      cases h1 : m u1 with
      | none => rfl
      | some s1 =>
          cases h2 : m u2 with
          | none => rfl
          | some s2 =>
              exact decide_eq_true (fun hs => hinj u1 u2 s2 (hs ▸ h1) h2))

/-- Constructive `OracleSlice N0 M` assembled from any injective partial matching `m` and secret bit `b`. -/
def oracleSliceOfMatching {N0 M : Nat} (b : Bool) (m : Fin N0 → Option (Fin M))
    (hinj : IsMatchingInj m) : OracleSlice N0 M where
  a_bit := b
  matchMap := m
  invMatch := matchInvFromMap m
  match_inv := by
    intro u s hmu
    unfold matchInvFromMap
    cases hf : htFindTrueFin (fun u' : Fin N0 => decide (m u' = some s)) with
    | none =>
        have hfalse := htFindTrueFin_none hf u
        rw [hmu] at hfalse
        simp at hfalse
    | some u' =>
        have htrue := htFindTrueFin_some hf
        have hmu' : m u' = some s := of_decide_eq_true htrue
        rw [hinj u' u s hmu' hmu]
  inv_match := by
    intro s u hinv
    exact of_decide_eq_true (htFindTrueFin_some hinv)

theorem oracleSlice_invMatch_none_iff {N0 M : Nat} (O : OracleSlice N0 M) (s : Fin M) :
    O.invMatch s = none ↔
      (List.finRange N0).any (fun u => decide (O.matchMap u = some s)) = false := by
  constructor
  · intro hnone
    cases hany : (List.finRange N0).any (fun u => decide (O.matchMap u = some s)) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨u, _, hdec⟩ := List.any_eq_true.mp hany
        have hmu : O.matchMap u = some s := of_decide_eq_true hdec
        have hsome := O.match_inv u s hmu
        rw [hnone] at hsome; cases hsome
  · intro hfalse
    cases hinv : O.invMatch s with
    | none => rfl
    | some u =>
        exfalso
        have hmu := O.inv_match s u hinv
        have htrue : (List.finRange N0).any (fun u' => decide (O.matchMap u' = some s)) = true :=
          List.any_eq_true.mpr ⟨u, List.mem_finRange u, decide_eq_true hmu⟩
        rw [hfalse] at htrue; cases htrue

end OracleClosingPrelims

/-! ### Part 1: Actual `T`-Query Mixed-Oracle Quantum Circuit & Symbolic Matching Polynomial Method -/

section MixedOracleCircuit

/-- Canonical encoding of the oracle query address `U ⊔ S = Fin N0 ⊕ Fin M` into `Fin (N0 + M)`. -/
def encodeQuery {N0 M : Nat} : Fin N0 ⊕ Fin M → Fin (N0 + M)
  | Sum.inl u => Fin.castAdd M u
  | Sum.inr s => Fin.natAdd N0 s

/-- Canonical inverse decoding `Fin (N0 + M) → Fin N0 ⊕ Fin M`. -/
def decodeQuery {N0 M : Nat} (q : Fin (N0 + M)) : Fin N0 ⊕ Fin M :=
  if h : q.val < N0 then Sum.inl ⟨q.val, h⟩ else Sum.inr ⟨q.val - N0, by omega⟩

@[simp] theorem decodeQuery_encodeQuery {N0 M : Nat} (τ : Fin N0 ⊕ Fin M) :
    decodeQuery (encodeQuery τ) = τ := by
  cases τ with
  | inl u =>
      simp only [encodeQuery, decodeQuery, Fin.val_castAdd, u.isLt, ↓reduceDIte]
  | inr s =>
      have hnot : ¬ (N0 + s.val < N0) := by omega
      simp only [encodeQuery, decodeQuery, Fin.val_natAdd, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; simp

@[simp] theorem encodeQuery_decodeQuery {N0 M : Nat} (q : Fin (N0 + M)) :
    encodeQuery (decodeQuery q) = q := by
  unfold decodeQuery
  split
  · rename_i h; apply Fin.ext; simp [encodeQuery]
  · rename_i h; apply Fin.ext; simp [encodeQuery]; omega

/-- Basis state encoder `(w, τ, z) ↦ Fin (D_work * ((N0 + M) * 4))` with 2-qubit answer register `Fin 4`. -/
def encodeBasis {N0 M D_work : Nat} (w : Fin D_work) (τ : Fin N0 ⊕ Fin M) (z : Fin 4) :
    Fin (D_work * ((N0 + M) * 4)) :=
  encodePair (w, encodePair (encodeQuery τ, z))

/-- Basis state decoder `Fin (D_work * ((N0 + M) * 4)) → Fin D_work × (Fin N0 ⊕ Fin M) × Fin 4`. -/
def decodeBasis {N0 M D_work : Nat} (idx : Fin (D_work * ((N0 + M) * 4))) :
    Fin D_work × (Fin N0 ⊕ Fin M) × Fin 4 :=
  let wqz := splitIdx idx
  let qz := splitIdx wqz.2
  (wqz.1, decodeQuery qz.1, qz.2)

@[simp] theorem decodeBasis_encodeBasis {N0 M D_work : Nat}
    (w : Fin D_work) (τ : Fin N0 ⊕ Fin M) (z : Fin 4) :
    decodeBasis (encodeBasis w τ z) = (w, τ, z) := by
  simp [decodeBasis, encodeBasis]

@[simp] theorem encodeBasis_decodeBasis {N0 M D_work : Nat}
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    encodeBasis (decodeBasis idx).1 (decodeBasis idx).2.1 (decodeBasis idx).2.2 = idx := by
  simp only [decodeBasis, encodeBasis, encodeQuery_decodeQuery]
  rw [show ((splitIdx (splitIdx idx).2).1, (splitIdx (splitIdx idx).2).2) = splitIdx (splitIdx idx).2 from rfl,
      encodePair_splitIdx,
      show ((splitIdx idx).1, (splitIdx idx).2) = splitIdx idx from rfl,
      encodePair_splitIdx]

/-- 2-qubit XOR answer code: `false ↦ (1, 0) = 2`, `true ↦ (1, 1) = 3`, while `⊥ ↦ (0, 0) = 0` (identity). -/
def ansCode (b : Bool) : Fin 4 := if b then 3 else 2

theorem xor4_involutive (z c : Fin 4) : (z ^^^ c) ^^^ c = z := by
  revert z c; decide

/-- Underlying involution of `U_{O_ans}(O)`: acts as identity on `B' ∪ S`, XORs `ansCode O.a_bit` on `U \ B'`. -/
def oracleAnsPerm {N0 M D_work : Nat} (O : OracleSlice N0 M)
    (idx : Fin (D_work * ((N0 + M) * 4))) : Fin (D_work * ((N0 + M) * 4)) :=
  encodeBasis (decodeBasis idx).1 (decodeBasis idx).2.1
    (match O.oAns (decodeBasis idx).2.1 with
     | none => (decodeBasis idx).2.2
     | some b => (decodeBasis idx).2.2 ^^^ ansCode b)

theorem oracleAnsPerm_involutive {N0 M D_work : Nat} (O : OracleSlice N0 M)
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    oracleAnsPerm O (oracleAnsPerm O idx) = idx := by
  unfold oracleAnsPerm
  simp only [decodeBasis_encodeBasis]
  cases ha : O.oAns (decodeBasis idx).2.1 with
  | none => exact encodeBasis_decodeBasis idx
  | some b =>
      simp only [xor4_involutive]
      exact encodeBasis_decodeBasis idx

/-- Underlying involution of `U_Π(O)`: `|(w, τ, z)⟩ ↦ |(w, O.oPi τ, z)⟩`. -/
def oraclePiPerm {N0 M D_work : Nat} (O : OracleSlice N0 M)
    (idx : Fin (D_work * ((N0 + M) * 4))) : Fin (D_work * ((N0 + M) * 4)) :=
  encodeBasis (decodeBasis idx).1 (O.oPi (decodeBasis idx).2.1) (decodeBasis idx).2.2

theorem oraclePiPerm_involutive {N0 M D_work : Nat} (O : OracleSlice N0 M)
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    oraclePiPerm O (oraclePiPerm O idx) = idx := by
  unfold oraclePiPerm
  simp only [decodeBasis_encodeBasis, OracleSlice.oPi_involutive]
  exact encodeBasis_decodeBasis idx

/-- Exact unitary oracle matrix `U_{O_ans}(O)` over `ComplexPair R`. -/
def oracleAnsMat {N0 M D_work : Nat} {R : Type} [CommRingOps R] (O : OracleSlice N0 M) :
    Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R) :=
  qcoInvPermMat (oracleAnsPerm O)

/-- Exact unitary involution oracle matrix `U_Π(O)` over `ComplexPair R`. -/
def oraclePiMat {N0 M D_work : Nat} {R : Type} [CommRingOps R] (O : OracleSlice N0 M) :
    Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R) :=
  qcoInvPermMat (oraclePiPerm O)

/-- Dispatch between `U_{O_ans}(O)` (`false`) and `U_Π(O)` (`true`). -/
def oracleMat {N0 M D_work : Nat} {R : Type} [CommRingOps R]
    (isPi : Bool) (O : OracleSlice N0 M) :
    Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R) :=
  if isPi then oraclePiMat O else oracleAnsMat O

theorem oracleAnsMat_unitary {N0 M D_work : Nat} {R : Type} [CommRingOps R]
    (O : OracleSlice N0 M) : IsUnitaryMat (oracleAnsMat (D_work := D_work) (R := R) O) :=
  qcoInvPermMat_unitary (oracleAnsPerm O) (oracleAnsPerm_involutive O)

theorem oraclePiMat_unitary {N0 M D_work : Nat} {R : Type} [CommRingOps R]
    (O : OracleSlice N0 M) : IsUnitaryMat (oraclePiMat (D_work := D_work) (R := R) O) :=
  qcoInvPermMat_unitary (oraclePiPerm O) (oraclePiPerm_involutive O)

theorem oracleMat_unitary {N0 M D_work : Nat} {R : Type} [CommRingOps R]
    (isPi : Bool) (O : OracleSlice N0 M) :
    IsUnitaryMat (oracleMat (D_work := D_work) (R := R) isPi O) := by
  cases isPi
  · exact oracleAnsMat_unitary O
  · exact oraclePiMat_unitary O

/-- General `T`-query mixed-oracle quantum circuit over `ComplexPair R`:
    arbitrary initial state `initState`, arbitrary sequence `whichOracle : Fin T → Bool`
    interleaving `U_{O_ans}` and `U_Π`, arbitrary fixed operators `V_step : Fin T → Mat`,
    and final computational-basis acceptance projector `isAcc`. -/
structure MixedOracleQAlg (N0 M D_work T : Nat) (R : Type) [CommRingOps R] where
  initState : Fin (D_work * ((N0 + M) * 4)) → ComplexPair R
  whichOracle : Fin T → Bool
  V_step : Fin T → Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)
  isAcc : Fin (D_work * ((N0 + M) * 4)) → Bool

/-- Unitarity predicate on all fixed circuit layers `V_step t`. -/
def MixedOracleQAlg.IsUnitary {N0 M D_work T : Nat} {R : Type} [CommRingOps R]
    (A : MixedOracleQAlg N0 M D_work T R) : Prop :=
  ∀ t : Fin T, IsUnitaryMat (A.V_step t)

/-- State vector after the first `t ≤ T` mixed oracle queries. -/
def MixedOracleQAlg.stateAt {N0 M D_work T : Nat} {R : Type} [CommRingOps R]
    (A : MixedOracleQAlg N0 M D_work T R) (O : OracleSlice N0 M) :
    (t : Nat) → t ≤ T → Fin (D_work * ((N0 + M) * 4)) → ComplexPair R
  | 0, _ => A.initState
  | t + 1, ht =>
      let prev := A.stateAt O t (Nat.le_of_succ_le ht)
      let stepIdx : Fin T := ⟨t, ht⟩
      cMatVec (A.V_step stepIdx) (cMatVec (oracleMat (A.whichOracle stepIdx) O) prev)

/-- Final state vector after all `T` queries. -/
def MixedOracleQAlg.finalState {N0 M D_work T : Nat} {R : Type} [CommRingOps R]
    (A : MixedOracleQAlg N0 M D_work T R) (O : OracleSlice N0 M) :
    Fin (D_work * ((N0 + M) * 4)) → ComplexPair R :=
  A.stateAt O T (Nat.le_refl T)

/-- Exact Born-rule acceptance probability `∑_{isAcc idx} |ψ_T(O)[idx]|² ∈ R`. -/
def MixedOracleQAlg.acceptProb {N0 M D_work T : Nat} {R : Type} [CommRingOps R]
    (A : MixedOracleQAlg N0 M D_work T R) (O : OracleSlice N0 M) : R :=
  finSum (fun idx => if A.isAcc idx then normSq (A.finalState O idx) else 0)

end MixedOracleCircuit

/-! ### Part 1B: Symbolic Matching-Indicator Polynomials & `T`-Step Induction -/

section SymMatchingPolyExpansion

/-- Boolean evaluation of a matching-indicator monomial `∏ X_{u,s} · ∏ F_u · ∏ G_s`
    on any partial matching `m : Fin N0 → Option (Fin M)`. -/
def evalMonomialBool {N0 M : Nat}
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) : Bool :=
  xs.all (fun p => decide (m p.1 = some p.2)) &&
  fs.all (fun u => decide (m u = none)) &&
  gs.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s))))

theorem evalMonomialBool_nil {N0 M : Nat} (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool ([] : List (Fin N0 × Fin M)) [] [] m = true := rfl

theorem evalMonomialBool_append {N0 M : Nat}
    (xs1 xs2 : List (Fin N0 × Fin M)) (fs1 fs2 : List (Fin N0)) (gs1 gs2 : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool (xs1 ++ xs2) (fs1 ++ fs2) (gs1 ++ gs2) m =
      (evalMonomialBool xs1 fs1 gs1 m && evalMonomialBool xs2 fs2 gs2 m) := by
  simp only [evalMonomialBool, List.all_append]
  cases xs1.all (fun p => decide (m p.1 = some p.2)) <;>
    cases xs2.all (fun p => decide (m p.1 = some p.2)) <;>
    cases fs1.all (fun u => decide (m u = none)) <;>
    cases fs2.all (fun u => decide (m u = none)) <;>
    cases gs1.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s)))) <;>
    cases gs2.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s)))) <;>
    rfl

theorem evalMonomialBool_cons_x {N0 M : Nat} (u : Fin N0) (s : Fin M)
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool ((u, s) :: xs) fs gs m =
      (decide (m u = some s) && evalMonomialBool xs fs gs m) := by
  simp only [evalMonomialBool, List.all_cons]
  cases decide (m u = some s) <;>
    cases xs.all (fun p => decide (m p.1 = some p.2)) <;>
    cases fs.all (fun u => decide (m u = none)) <;>
    cases gs.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s)))) <;>
    rfl

theorem evalMonomialBool_cons_f {N0 M : Nat} (u : Fin N0)
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool xs (u :: fs) gs m =
      (decide (m u = none) && evalMonomialBool xs fs gs m) := by
  simp only [evalMonomialBool, List.all_cons]
  cases decide (m u = none) <;>
    cases xs.all (fun p => decide (m p.1 = some p.2)) <;>
    cases fs.all (fun u => decide (m u = none)) <;>
    cases gs.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s)))) <;>
    rfl

theorem evalMonomialBool_cons_g {N0 M : Nat} (s : Fin M)
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool xs fs (s :: gs) m =
      (!((List.finRange N0).any (fun u => decide (m u = some s))) && evalMonomialBool xs fs gs m) := by
  simp only [evalMonomialBool, List.all_cons]
  cases (List.finRange N0).any (fun u => decide (m u = some s)) <;>
    cases xs.all (fun p => decide (m p.1 = some p.2)) <;>
    cases fs.all (fun u => decide (m u = none)) <;>
    cases gs.all (fun s => !((List.finRange N0).any (fun u => decide (m u = some s)))) <;>
    rfl

/-- Symbolic matching-indicator monomial with coefficient in any ring `A`. -/
structure SymMonomial (N0 M : Nat) (A : Type) where
  coeff : A
  xs : List (Fin N0 × Fin M)
  fs : List (Fin N0)
  gs : List (Fin M)

/-- Total literal degree `|xs| + |fs| + |gs|` of a symbolic monomial. -/
def SymMonomial.deg {N0 M : Nat} {A : Type} (mon : SymMonomial N0 M A) : Nat :=
  mon.xs.length + mon.fs.length + mon.gs.length

/-- Symbolic matching-indicator polynomial: finite list of symbolic monomials. -/
abbrev SymMatchingPoly (N0 M : Nat) (A : Type) := List (SymMonomial N0 M A)

/-- Degree bound `∀ t ∈ P, t.deg ≤ d`. -/
def SymPolyDegLe {N0 M : Nat} {A : Type} (d : Nat) (P : SymMatchingPoly N0 M A) : Prop :=
  ∀ t ∈ P, t.deg ≤ d

/-- `b ≥ 1` invariant: every monomial carries at least one `F_u` unmatched-`U` literal. -/
def SymPolyHasF {N0 M : Nat} {A : Type} (P : SymMatchingPoly N0 M A) : Prop :=
  ∀ t ∈ P, 0 < t.fs.length

/-- Evaluate a symbolic monomial on a partial matching `m`. -/
def evalSymMonomial {N0 M : Nat} {A : Type} [Zero A]
    (mon : SymMonomial N0 M A) (m : Fin N0 → Option (Fin M)) : A :=
  if evalMonomialBool mon.xs mon.fs mon.gs m then mon.coeff else 0

/-- Evaluate a symbolic matching polynomial on a partial matching `m`. -/
def evalSymPoly {N0 M : Nat} {A : Type} [Zero A] [Add A]
    (P : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) : A :=
  qcoListSum P (fun mon => evalSymMonomial mon m)

section SymPolyOps

variable {N0 M : Nat} {A : Type} [CommRingOps A]

def symConst (c : A) : SymMatchingPoly N0 M A := [⟨c, [], [], []⟩]
def symAdd (P Q : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A := P ++ Q
def symNeg (P : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.map (fun t => ⟨-t.coeff, t.xs, t.fs, t.gs⟩)
def symSub (P Q : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A := symAdd P (symNeg Q)
def symScale (α : A) (P : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.map (fun t => ⟨α * t.coeff, t.xs, t.fs, t.gs⟩)
def symMulX (u : Fin N0) (s : Fin M) (P : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.map (fun t => ⟨t.coeff, (u, s) :: t.xs, t.fs, t.gs⟩)
def symMulF (u : Fin N0) (P : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.map (fun t => ⟨t.coeff, t.xs, u :: t.fs, t.gs⟩)
def symMulG (s : Fin M) (P : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.map (fun t => ⟨t.coeff, t.xs, t.fs, s :: t.gs⟩)
def symMul (P Q : SymMatchingPoly N0 M A) : SymMatchingPoly N0 M A :=
  P.flatMap (fun t1 => Q.map (fun t2 =>
    ⟨t1.coeff * t2.coeff, t1.xs ++ t2.xs, t1.fs ++ t2.fs, t1.gs ++ t2.gs⟩))
def symFinSum : {K : Nat} → (Fin K → SymMatchingPoly N0 M A) → SymMatchingPoly N0 M A
  | 0, _ => []
  | K + 1, F => symAdd (symFinSum (fun i : Fin K => F i.castSucc)) (F (Fin.last K))

theorem evalSymPoly_const (c : A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symConst c) m = c := by
  simp [evalSymPoly, symConst, qcoListSum, evalSymMonomial, evalMonomialBool_nil, add_zero]

theorem evalSymPoly_add (P Q : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symAdd P Q) m = evalSymPoly P m + evalSymPoly Q m :=
  qcoListSum_append P Q _

theorem evalSymPoly_neg (P : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symNeg P) m = -(evalSymPoly P m) := by
  unfold evalSymPoly symNeg
  rw [qcoListSum_map, ← qcoListSum_neg]
  apply qcoListSum_congr
  intro t _
  unfold evalSymMonomial
  cases evalMonomialBool t.xs t.fs t.gs m <;> simp [neg_zero]

theorem evalSymPoly_sub (P Q : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symSub P Q) m = evalSymPoly P m - evalSymPoly Q m := by
  rw [symSub, evalSymPoly_add, evalSymPoly_neg, sub_eq_add_neg]

theorem evalSymPoly_scale (α : A) (P : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symScale α P) m = α * evalSymPoly P m := by
  unfold evalSymPoly symScale
  rw [qcoListSum_map, ← qcoListSum_mul_left]
  apply qcoListSum_congr
  intro t _
  unfold evalSymMonomial
  cases evalMonomialBool t.xs t.fs t.gs m <;> simp [mul_zero]

theorem evalSymPoly_mulX (u : Fin N0) (s : Fin M) (P : SymMatchingPoly N0 M A)
    (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symMulX u s P) m = if m u = some s then evalSymPoly P m else 0 := by
  unfold evalSymPoly symMulX
  rw [qcoListSum_map]
  by_cases h : m u = some s
  · simp only [h, ↓reduceIte]
    apply qcoListSum_congr
    intro t _
    simp [evalSymMonomial, evalMonomialBool_cons_x, h]
  · simp only [h, ↓reduceIte]
    apply qcoListSum_eq_zero
    intro t _
    simp [evalSymMonomial, evalMonomialBool_cons_x, h]

theorem evalSymPoly_mulF (u : Fin N0) (P : SymMatchingPoly N0 M A)
    (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symMulF u P) m = if m u = none then evalSymPoly P m else 0 := by
  unfold evalSymPoly symMulF
  rw [qcoListSum_map]
  by_cases h : m u = none
  · simp only [h, ↓reduceIte]
    apply qcoListSum_congr
    intro t _
    simp [evalSymMonomial, evalMonomialBool_cons_f, h]
  · simp only [h, ↓reduceIte]
    apply qcoListSum_eq_zero
    intro t _
    simp [evalSymMonomial, evalMonomialBool_cons_f, h]

theorem evalSymPoly_mulG (s : Fin M) (P : SymMatchingPoly N0 M A)
    (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symMulG s P) m =
      if (List.finRange N0).any (fun u => decide (m u = some s)) = false then evalSymPoly P m else 0 := by
  unfold evalSymPoly symMulG
  rw [qcoListSum_map]
  cases hany : (List.finRange N0).any (fun u => decide (m u = some s)) with
  | false =>
      simp only [↓reduceIte]
      apply qcoListSum_congr
      intro t _
      simp [evalSymMonomial, evalMonomialBool_cons_g, hany]
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      apply qcoListSum_eq_zero
      intro t _
      simp [evalSymMonomial, evalMonomialBool_cons_g, hany]

theorem evalSymPoly_mul (P Q : SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symMul P Q) m = evalSymPoly P m * evalSymPoly Q m := by
  unfold evalSymPoly symMul
  rw [qcoListSum_flatMap, ← qcoListSum_mul_right]
  apply qcoListSum_congr
  intro t1 _
  rw [qcoListSum_map, ← qcoListSum_mul_left]
  apply qcoListSum_congr
  intro t2 _
  unfold evalSymMonomial
  rw [evalMonomialBool_append]
  cases evalMonomialBool t1.xs t1.fs t1.gs m <;>
    cases evalMonomialBool t2.xs t2.fs t2.gs m <;>
    simp [mul_zero, zero_mul]

theorem evalSymPoly_finSum :
    ∀ {K : Nat} (F : Fin K → SymMatchingPoly N0 M A) (m : Fin N0 → Option (Fin M)),
      evalSymPoly (symFinSum F) m = finSum (fun i : Fin K => evalSymPoly (F i) m)
  | 0, _, _ => rfl
  | K + 1, F, m => by
      simp only [symFinSum, finSum, evalSymPoly_add]
      rw [evalSymPoly_finSum (fun i : Fin K => F i.castSucc) m]

-- Degree & `b ≥ 1` invariant preservation lemmas
omit [CommRingOps A] in
theorem symPolyDegLe_mono {d1 d2 : Nat} (h : d1 ≤ d2) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d1 P) : SymPolyDegLe d2 P :=
  fun t ht => Nat.le_trans (hp t ht) h

omit [CommRingOps A] in
theorem symPolyDegLe_nil (d : Nat) : SymPolyDegLe d ([] : SymMatchingPoly N0 M A) :=
  fun _ h => by cases h

omit [CommRingOps A] in
theorem symPolyHasF_nil : SymPolyHasF ([] : SymMatchingPoly N0 M A) :=
  fun _ h => by cases h

omit [CommRingOps A] in
theorem symPolyDegLe_const (c : A) : SymPolyDegLe 0 (symConst (N0 := N0) (M := M) c) := by
  intro t ht
  simp only [symConst, List.mem_singleton] at ht
  subst ht; exact Nat.le_refl 0

omit [CommRingOps A] in
theorem symPolyDegLe_add {d : Nat} {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) (hq : SymPolyDegLe d Q) : SymPolyDegLe d (symAdd P Q) :=
  fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

omit [CommRingOps A] in
theorem symPolyHasF_add {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) (hq : SymPolyHasF Q) : SymPolyHasF (symAdd P Q) :=
  fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t)

theorem symPolyDegLe_neg {d : Nat} {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) : SymPolyDegLe d (symNeg P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

theorem symPolyHasF_neg {P : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) : SymPolyHasF (symNeg P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

theorem symPolyDegLe_sub {d : Nat} {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) (hq : SymPolyDegLe d Q) : SymPolyDegLe d (symSub P Q) :=
  symPolyDegLe_add hp (symPolyDegLe_neg hq)

theorem symPolyHasF_sub {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) (hq : SymPolyHasF Q) : SymPolyHasF (symSub P Q) :=
  symPolyHasF_add hp (symPolyHasF_neg hq)

theorem symPolyDegLe_scale {d : Nat} (α : A) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) : SymPolyDegLe d (symScale α P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

theorem symPolyHasF_scale (α : A) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) : SymPolyHasF (symScale α P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

omit [CommRingOps A] in
theorem symPolyDegLe_mulX {d : Nat} (u : Fin N0) (s : Fin M) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) : SymPolyDegLe (d + 1) (symMulX u s P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  have h0 := hp t0 ht0
  simp only [SymMonomial.deg, List.length_cons] at h0 ⊢; omega

omit [CommRingOps A] in
theorem symPolyHasF_mulX (u : Fin N0) (s : Fin M) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) : SymPolyHasF (symMulX u s P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

omit [CommRingOps A] in
theorem symPolyDegLe_mulF {d : Nat} (u : Fin N0) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) : SymPolyDegLe (d + 1) (symMulF u P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  have h0 := hp t0 ht0
  simp only [SymMonomial.deg, List.length_cons] at h0 ⊢; omega

omit [CommRingOps A] in
theorem symPolyHasF_mulF (u : Fin N0) (P : SymMatchingPoly N0 M A) :
    SymPolyHasF (symMulF u P) := by
  intro t ht
  obtain ⟨t0, _, rfl⟩ := List.mem_map.mp ht
  simp

omit [CommRingOps A] in
theorem symPolyDegLe_mulG {d : Nat} (s : Fin M) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d P) : SymPolyDegLe (d + 1) (symMulG s P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  have h0 := hp t0 ht0
  simp only [SymMonomial.deg, List.length_cons] at h0 ⊢; omega

omit [CommRingOps A] in
theorem symPolyHasF_mulG (s : Fin M) {P : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) : SymPolyHasF (symMulG s P) := by
  intro t ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
  exact hp t0 ht0

theorem symPolyDegLe_mul {d1 d2 : Nat} {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyDegLe d1 P) (hq : SymPolyDegLe d2 Q) :
    SymPolyDegLe (d1 + d2) (symMul P Q) := by
  intro t ht
  obtain ⟨t1, ht1, hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨t2, ht2, rfl⟩ := List.mem_map.mp hm
  have h1 := hp t1 ht1
  have h2 := hq t2 ht2
  simp only [SymMonomial.deg, List.length_append] at h1 h2 ⊢; omega

theorem symPolyHasF_mul_left {P Q : SymMatchingPoly N0 M A}
    (hp : SymPolyHasF P) : SymPolyHasF (symMul P Q) := by
  intro t ht
  obtain ⟨t1, ht1, hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨t2, _, rfl⟩ := List.mem_map.mp hm
  have h1 := hp t1 ht1
  simp only [List.length_append]; omega

omit [CommRingOps A] in
theorem symPolyDegLe_finSum {d : Nat} :
    ∀ {K : Nat} {F : Fin K → SymMatchingPoly N0 M A},
      (∀ i, SymPolyDegLe d (F i)) → SymPolyDegLe d (symFinSum F)
  | 0, _, _ => symPolyDegLe_nil d
  | K + 1, _, h =>
      symPolyDegLe_add
        (symPolyDegLe_finSum (fun i : Fin K => h i.castSucc))
        (h (Fin.last K))

omit [CommRingOps A] in
theorem symPolyHasF_finSum :
    ∀ {K : Nat} {F : Fin K → SymMatchingPoly N0 M A},
      (∀ i, SymPolyHasF (F i)) → SymPolyHasF (symFinSum F)
  | 0, _, _ => symPolyHasF_nil
  | K + 1, _, h =>
      symPolyHasF_add
        (symPolyHasF_finSum (fun i : Fin K => h i.castSucc))
        (h (Fin.last K))

end SymPolyOps

section ComplexSymPolyOps

variable {N0 M : Nat} {R : Type} [CommRingOps R]

def symConj (P : SymMatchingPoly N0 M (ComplexPair R)) :
    SymMatchingPoly N0 M (ComplexPair R) :=
  P.map (fun t => ⟨conj t.coeff, t.xs, t.fs, t.gs⟩)

def symRe (P : SymMatchingPoly N0 M (ComplexPair R)) : SymMatchingPoly N0 M R :=
  P.map (fun t => ⟨t.coeff.re, t.xs, t.fs, t.gs⟩)

theorem evalSymPoly_conj (P : SymMatchingPoly N0 M (ComplexPair R))
    (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symConj P) m = conj (evalSymPoly P m) := by
  unfold evalSymPoly symConj
  rw [qcoListSum_map, qcoListSum_conj_complex]
  apply qcoListSum_congr
  intro t _
  unfold evalSymMonomial
  cases evalMonomialBool t.xs t.fs t.gs m
  · simp; ext <;> simp <;> poly_ring_r
  · rfl

theorem evalSymPoly_re (P : SymMatchingPoly N0 M (ComplexPair R))
    (m : Fin N0 → Option (Fin M)) :
    evalSymPoly (symRe P) m = (evalSymPoly P m).re := by
  unfold evalSymPoly symRe
  rw [qcoListSum_map, qcoListSum_re_complex]
  apply qcoListSum_congr
  intro t _
  unfold evalSymMonomial
  cases evalMonomialBool t.xs t.fs t.gs m <;> rfl

theorem symPolyDegLe_conj {d : Nat} {P : SymMatchingPoly N0 M (ComplexPair R)}
    (hp : SymPolyDegLe d P) : SymPolyDegLe d (symConj P) := by
  intro t ht; obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hp t0 ht0

omit [CommRingOps R] in
theorem symPolyDegLe_re {d : Nat} {P : SymMatchingPoly N0 M (ComplexPair R)}
    (hp : SymPolyDegLe d P) : SymPolyDegLe d (symRe P) := by
  intro t ht; obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hp t0 ht0

omit [CommRingOps R] in
theorem symPolyHasF_re {P : SymMatchingPoly N0 M (ComplexPair R)}
    (hp : SymPolyHasF P) : SymPolyHasF (symRe P) := by
  intro t ht; obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hp t0 ht0

end ComplexSymPolyOps

/-! #### Symbolic Oracle Step Operators (`U_{O_ans}`, `U_Π`, and Fixed Linear Step `V`) -/

section SymbolicCircuitExpansion

variable {N0 M D_work : Nat} {R : Type} [CommRingOps R]

/-- Symbolic action of `U_{O_ans}` with fixed answer bit `b` on a polynomial state vector `P`:
    - On `τ = Sum.inr s`: identity `P(w, inr s, z)`.
    - On `τ = Sum.inl u`: `P(w, inl u, z) + F_u · (P(w, inl u, z ⊕ ansCode b) - P(w, inl u, z))`. -/
def symApplyAns (b : Bool)
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (idx : Fin (D_work * ((N0 + M) * 4))) : SymMatchingPoly N0 M (ComplexPair R) :=
  match (decodeBasis idx).2.1 with
  | Sum.inr _ => P idx
  | Sum.inl u =>
      symAdd (P idx)
        (symMulF u (symSub (P (encodeBasis (decodeBasis idx).1 (Sum.inl u) ((decodeBasis idx).2.2 ^^^ ansCode b))) (P idx)))

/-- Symbolic difference action of `U_{O_ans}(a_bit = true) - U_{O_ans}(a_bit = false)`:
    every newly generated term carries an explicit `F_u` factor (`b ≥ 1`). -/
def symApplyAnsDiff
    (P1 P0 D : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (idx : Fin (D_work * ((N0 + M) * 4))) : SymMatchingPoly N0 M (ComplexPair R) :=
  match (decodeBasis idx).2.1 with
  | Sum.inr _ => D idx
  | Sum.inl u =>
      symAdd (D idx)
        (symMulF u
          (symSub
            (symSub (P1 (encodeBasis (decodeBasis idx).1 (Sum.inl u) ((decodeBasis idx).2.2 ^^^ ansCode true))) (P1 idx))
            (symSub (P0 (encodeBasis (decodeBasis idx).1 (Sum.inl u) ((decodeBasis idx).2.2 ^^^ ansCode false))) (P0 idx))))

/-- Symbolic action of `U_Π` on a polynomial state vector `P` (independent of `a_bit`). -/
def symApplyPi
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (idx : Fin (D_work * ((N0 + M) * 4))) : SymMatchingPoly N0 M (ComplexPair R) :=
  match (decodeBasis idx).2.1 with
  | Sum.inl u =>
      symAdd (symMulF u (P idx))
        (symFinSum (fun s : Fin M => symMulX u s (P (encodeBasis (decodeBasis idx).1 (Sum.inr s) (decodeBasis idx).2.2))))
  | Sum.inr s =>
      symAdd (symMulG s (P idx))
        (symFinSum (fun u : Fin N0 => symMulX u s (P (encodeBasis (decodeBasis idx).1 (Sum.inl u) (decodeBasis idx).2.2))))

/-- Symbolic action of any fixed linear operator `V : Mat D_tot D_tot (ComplexPair R)`. -/
def symApplyMat
    (V : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R))
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (idx : Fin (D_work * ((N0 + M) * 4))) : SymMatchingPoly N0 M (ComplexPair R) :=
  symFinSum (fun j => symScale (V idx j) (P j))

theorem evalSymPoly_symApplyAns (b : Bool)
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (O : OracleSlice N0 M) (hb : O.a_bit = b) (idx : Fin (D_work * ((N0 + M) * 4))) :
    evalSymPoly (symApplyAns b P idx) O.matchMap =
      cMatVec (oracleAnsMat O) (fun j => evalSymPoly (P j) O.matchMap) idx := by
  rw [oracleAnsMat, qcoInvPermMat_cMatVec _ (oracleAnsPerm_involutive O)]
  unfold symApplyAns oracleAnsPerm
  cases hτ : (decodeBasis idx).2.1 with
  | inr s =>
      have hidx : encodeBasis (decodeBasis idx).1 (Sum.inr s) (decodeBasis idx).2.2 = idx := by
        have h := encodeBasis_decodeBasis idx
        rwa [hτ] at h
      simp [OracleSlice.oAns, hidx]
  | inl u =>
      have hidx : encodeBasis (decodeBasis idx).1 (Sum.inl u) (decodeBasis idx).2.2 = idx := by
        have h := encodeBasis_decodeBasis idx
        rwa [hτ] at h
      rw [evalSymPoly_add, evalSymPoly_mulF, evalSymPoly_sub]
      simp only [OracleSlice.oAns]
      cases hm : O.matchMap u with
      | none =>
          simp only [↓reduceIte, hb]
          poly_ring_r
      | some s =>
          simp only [reduceCtorEq, ↓reduceIte, add_zero, hidx]

theorem evalSymPoly_symApplyAnsDiff
    (P1 P0 D : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (m : Fin N0 → Option (Fin M))
    (hD : ∀ idx, evalSymPoly (D idx) m = evalSymPoly (P1 idx) m - evalSymPoly (P0 idx) m)
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    evalSymPoly (symApplyAnsDiff P1 P0 D idx) m =
      evalSymPoly (symApplyAns true P1 idx) m - evalSymPoly (symApplyAns false P0 idx) m := by
  unfold symApplyAnsDiff symApplyAns
  cases hτ : (decodeBasis idx).2.1 with
  | inr s => exact hD idx
  | inl u =>
      simp only [evalSymPoly_add, evalSymPoly_mulF, evalSymPoly_sub, hD idx]
      by_cases hm : m u = none <;> simp only [hm, ↓reduceIte] <;> poly_ring_r

theorem evalSymPoly_symApplyPi
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (O : OracleSlice N0 M) (idx : Fin (D_work * ((N0 + M) * 4))) :
    evalSymPoly (symApplyPi P idx) O.matchMap =
      cMatVec (oraclePiMat O) (fun j => evalSymPoly (P j) O.matchMap) idx := by
  rw [oraclePiMat, qcoInvPermMat_cMatVec _ (oraclePiPerm_involutive O)]
  unfold symApplyPi oraclePiPerm
  cases hτ : (decodeBasis idx).2.1 with
  | inl u =>
      have hidx : encodeBasis (decodeBasis idx).1 (Sum.inl u) (decodeBasis idx).2.2 = idx := by
        have h := encodeBasis_decodeBasis idx
        rwa [hτ] at h
      rw [evalSymPoly_add, evalSymPoly_mulF, evalSymPoly_finSum]
      simp only [OracleSlice.oPi]
      cases hm : O.matchMap u with
      | none =>
          simp only [↓reduceIte, hidx]
          have hz : finSum (fun s : Fin M => evalSymPoly
              (symMulX u s (P (encodeBasis (decodeBasis idx).1 (Sum.inr s) (decodeBasis idx).2.2)))
              O.matchMap) = 0 := by
            apply finSum_eq_zero; intro s
            rw [evalSymPoly_mulX, hm]; simp
          rw [hz, add_zero]
      | some s0 =>
          simp only [reduceCtorEq, ↓reduceIte, zero_add]
          rw [finSum_eq_single s0 (fun s hs => by
            rw [evalSymPoly_mulX, hm]
            have hne : (some s0 : Option (Fin M)) ≠ some s := fun h => hs (Option.some.inj h).symm
            simp [hne])]
          rw [evalSymPoly_mulX, hm]; simp
  | inr s =>
      have hidx : encodeBasis (decodeBasis idx).1 (Sum.inr s) (decodeBasis idx).2.2 = idx := by
        have h := encodeBasis_decodeBasis idx
        rwa [hτ] at h
      rw [evalSymPoly_add, evalSymPoly_mulG, evalSymPoly_finSum]
      simp only [OracleSlice.oPi]
      cases hinv : O.invMatch s with
      | none =>
          have hany := (oracleSlice_invMatch_none_iff O s).mp hinv
          simp only [hany, ↓reduceIte, hidx]
          have hz : finSum (fun u : Fin N0 => evalSymPoly
              (symMulX u s (P (encodeBasis (decodeBasis idx).1 (Sum.inl u) (decodeBasis idx).2.2)))
              O.matchMap) = 0 := by
            apply finSum_eq_zero; intro u
            rw [evalSymPoly_mulX]
            have hne : O.matchMap u ≠ some s := fun h => by
              have hsome := O.match_inv u s h
              rw [hinv] at hsome; cases hsome
            simp [hne]
          rw [hz, add_zero]
      | some u0 =>
          have hmu0 := O.inv_match s u0 hinv
          have hany_true : (List.finRange N0).any (fun u => decide (O.matchMap u = some s)) = true :=
            List.any_eq_true.mpr ⟨u0, List.mem_finRange u0, decide_eq_true hmu0⟩
          simp only [hany_true, Bool.true_eq_false, ↓reduceIte, zero_add]
          rw [finSum_eq_single u0 (fun u hu => by
            rw [evalSymPoly_mulX]
            have hne : O.matchMap u ≠ some s := fun h => by
              have hsome := O.match_inv u s h
              rw [hinv] at hsome
              exact hu (Option.some.inj hsome).symm
            simp [hne])]
          rw [evalSymPoly_mulX, hmu0]; simp

theorem evalSymPoly_symApplyMat
    (V : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R))
    (P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
    (m : Fin N0 → Option (Fin M)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    evalSymPoly (symApplyMat V P idx) m =
      cMatVec V (fun j => evalSymPoly (P j) m) idx := by
  unfold symApplyMat cMatVec
  rw [evalSymPoly_finSum]
  exact finSum_congr (fun j => evalSymPoly_scale (V idx j) (P j) m)

theorem symPolyDegLe_symApplyAns {d : Nat} (b : Bool)
    {P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP : ∀ idx, SymPolyDegLe d (P idx)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyDegLe (d + 1) (symApplyAns b P idx) := by
  unfold symApplyAns
  cases (decodeBasis idx).2.1 with
  | inr _ => exact symPolyDegLe_mono (Nat.le_succ d) (hP idx)
  | inl u =>
      exact symPolyDegLe_add
        (symPolyDegLe_mono (Nat.le_succ d) (hP idx))
        (symPolyDegLe_mulF u (symPolyDegLe_sub (hP _) (hP idx)))

theorem symPolyDegLe_symApplyAnsDiff {d : Nat}
    {P1 P0 D : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP1 : ∀ idx, SymPolyDegLe d (P1 idx))
    (hP0 : ∀ idx, SymPolyDegLe d (P0 idx))
    (hD : ∀ idx, SymPolyDegLe d (D idx))
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyDegLe (d + 1) (symApplyAnsDiff P1 P0 D idx) := by
  unfold symApplyAnsDiff
  cases (decodeBasis idx).2.1 with
  | inr _ => exact symPolyDegLe_mono (Nat.le_succ d) (hD idx)
  | inl u =>
      exact symPolyDegLe_add
        (symPolyDegLe_mono (Nat.le_succ d) (hD idx))
        (symPolyDegLe_mulF u (symPolyDegLe_sub (symPolyDegLe_sub (hP1 _) (hP1 _))
          (symPolyDegLe_sub (hP0 _) (hP0 _))))

theorem symPolyHasF_symApplyAnsDiff
    {P1 P0 D : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hD : ∀ idx, SymPolyHasF (D idx))
    (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyHasF (symApplyAnsDiff P1 P0 D idx) := by
  unfold symApplyAnsDiff
  cases (decodeBasis idx).2.1 with
  | inr _ => exact hD idx
  | inl u => exact symPolyHasF_add (hD idx) (symPolyHasF_mulF u _)

omit [CommRingOps R] in
theorem symPolyDegLe_symApplyPi {d : Nat}
    {P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP : ∀ idx, SymPolyDegLe d (P idx)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyDegLe (d + 1) (symApplyPi P idx) := by
  unfold symApplyPi
  cases (decodeBasis idx).2.1 with
  | inl u =>
      exact symPolyDegLe_add (symPolyDegLe_mulF u (hP idx))
        (symPolyDegLe_finSum (fun s => symPolyDegLe_mulX u s (hP _)))
  | inr s =>
      exact symPolyDegLe_add (symPolyDegLe_mulG s (hP idx))
        (symPolyDegLe_finSum (fun u => symPolyDegLe_mulX u s (hP _)))

omit [CommRingOps R] in
theorem symPolyHasF_symApplyPi
    {P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP : ∀ idx, SymPolyHasF (P idx)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyHasF (symApplyPi P idx) := by
  unfold symApplyPi
  cases (decodeBasis idx).2.1 with
  | inl u =>
      exact symPolyHasF_add (symPolyHasF_mulF u _)
        (symPolyHasF_finSum (fun s => symPolyHasF_mulX u s (hP _)))
  | inr s =>
      exact symPolyHasF_add (symPolyHasF_mulG s (hP idx))
        (symPolyHasF_finSum (fun u => symPolyHasF_mulX u s (hP _)))

theorem symPolyDegLe_symApplyMat {d : Nat}
    (V : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R))
    {P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP : ∀ idx, SymPolyDegLe d (P idx)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyDegLe d (symApplyMat V P idx) :=
  symPolyDegLe_finSum (fun j => symPolyDegLe_scale (V idx j) (hP j))

theorem symPolyHasF_symApplyMat
    (V : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R))
    {P : Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)}
    (hP : ∀ idx, SymPolyHasF (P idx)) (idx : Fin (D_work * ((N0 + M) * 4))) :
    SymPolyHasF (symApplyMat V P idx) :=
  symPolyHasF_finSum (fun j => symPolyHasF_scale (V idx j) (hP j))

/-- Constructive triple `(P1_t, P0_t, D_t)` representing the `t`-step state vectors under
    `a_bit = true`, `a_bit = false`, and their exact difference `P1_t - P0_t` with `b ≥ 1`. -/
def mixedAlgStatePolyTriple {T : Nat} (A : MixedOracleQAlg N0 M D_work T R) :
    (t : Nat) → t ≤ T →
      (Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)) ×
      (Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R)) ×
      (Fin (D_work * ((N0 + M) * 4)) → SymMatchingPoly N0 M (ComplexPair R))
  | 0, _ =>
      (fun idx => symConst (A.initState idx),
       fun idx => symConst (A.initState idx),
       fun _ => [])
  | t + 1, ht =>
      let prev := mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)
      let P1 := prev.1
      let P0 := prev.2.1
      let D := prev.2.2
      let stepIdx : Fin T := ⟨t, ht⟩
      let V := A.V_step stepIdx
      if A.whichOracle stepIdx then
        (symApplyMat V (symApplyPi P1),
         symApplyMat V (symApplyPi P0),
         symApplyMat V (symApplyPi D))
      else
        (symApplyMat V (symApplyAns true P1),
         symApplyMat V (symApplyAns false P0),
         symApplyMat V (symApplyAnsDiff P1 P0 D))

theorem mixedAlgStatePolyTriple_spec {T : Nat} (A : MixedOracleQAlg N0 M D_work T R) :
    ∀ (t : Nat) (ht : t ≤ T),
      let tr := mixedAlgStatePolyTriple A t ht
      (∀ idx, SymPolyDegLe t (tr.1 idx)) ∧
      (∀ idx, SymPolyDegLe t (tr.2.1 idx)) ∧
      (∀ idx, SymPolyDegLe t (tr.2.2 idx)) ∧
      (∀ idx, SymPolyHasF (tr.2.2 idx)) ∧
      (∀ (m : Fin N0 → Option (Fin M)) (hinj : IsMatchingInj m) (idx : Fin (D_work * ((N0 + M) * 4))),
        evalSymPoly (tr.1 idx) m = A.stateAt (oracleSliceOfMatching true m hinj) t ht idx ∧
        evalSymPoly (tr.2.1 idx) m = A.stateAt (oracleSliceOfMatching false m hinj) t ht idx ∧
        evalSymPoly (tr.2.2 idx) m =
          A.stateAt (oracleSliceOfMatching true m hinj) t ht idx -
            A.stateAt (oracleSliceOfMatching false m hinj) t ht idx)
  | 0, ht => by
      refine ⟨fun idx => symPolyDegLe_const _, fun idx => symPolyDegLe_const _,
        fun _ => symPolyDegLe_nil 0, fun _ => symPolyHasF_nil, fun m _ idx => ?_⟩
      simp only [mixedAlgStatePolyTriple, MixedOracleQAlg.stateAt, evalSymPoly_const]
      refine ⟨trivial, trivial, ?_⟩
      show (0 : ComplexPair R) = A.initState idx - A.initState idx
      exact (sub_self _).symm
  | t + 1, ht => by
      have ih := mixedAlgStatePolyTriple_spec A t (Nat.le_of_succ_le ht)
      rcases ih with ⟨hdeg1, hdeg0, hdegD, hF, heval⟩
      simp only [mixedAlgStatePolyTriple]
      cases hwo : A.whichOracle ⟨t, ht⟩ with
      | true =>
          simp only [↓reduceIte]
          refine ⟨fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyPi hdeg1) idx,
            fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyPi hdeg0) idx,
            fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyPi hdegD) idx,
            fun idx => symPolyHasF_symApplyMat _ (symPolyHasF_symApplyPi hF) idx,
            fun m hinj idx => ?_⟩
          let O1 := oracleSliceOfMatching true m hinj
          let O0 := oracleSliceOfMatching false m hinj
          have he1 : (fun j => evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1 j) O1.matchMap) =
              A.stateAt O1 t (Nat.le_of_succ_le ht) :=
            funext (fun j => (heval m hinj j).1)
          have he0 : (fun j => evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1 j) O0.matchMap) =
              A.stateAt O0 t (Nat.le_of_succ_le ht) :=
            funext (fun j => (heval m hinj j).2.1)
          have heD : (fun j => evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.2 j) O1.matchMap) =
              fun j => A.stateAt O1 t (Nat.le_of_succ_le ht) j - A.stateAt O0 t (Nat.le_of_succ_le ht) j :=
            funext (fun j => (heval m hinj j).2.2)
          have hPi_eq : oraclePiMat (D_work := D_work) (R := R) O0 = oraclePiMat O1 := by
            funext r c; rfl
          have hstep1 : evalSymPoly (symApplyMat (A.V_step ⟨t, ht⟩)
              (symApplyPi (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1) idx) m =
              A.stateAt O1 (t + 1) ht idx := by
            rw [evalSymPoly_symApplyMat]
            simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, ↓reduceIte]
            have hfun : (fun j => evalSymPoly (symApplyPi (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1 j) m) =
                cMatVec (oraclePiMat O1) (A.stateAt O1 t (Nat.le_of_succ_le ht)) := by
              funext j
              rw [show m = O1.matchMap from rfl, evalSymPoly_symApplyPi _ O1 j, he1]
            rw [hfun]
          have hstep0 : evalSymPoly (symApplyMat (A.V_step ⟨t, ht⟩)
              (symApplyPi (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1) idx) m =
              A.stateAt O0 (t + 1) ht idx := by
            rw [evalSymPoly_symApplyMat]
            simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, ↓reduceIte]
            have hfun : (fun j => evalSymPoly (symApplyPi (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1 j) m) =
                cMatVec (oraclePiMat O0) (A.stateAt O0 t (Nat.le_of_succ_le ht)) := by
              funext j
              rw [show m = O0.matchMap from rfl, evalSymPoly_symApplyPi _ O0 j, he0]
            rw [hfun]
          refine ⟨hstep1, hstep0, ?_⟩
          rw [evalSymPoly_symApplyMat]
          have hfunD : (fun j => evalSymPoly (symApplyPi (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.2 j) m) =
              fun j => cMatVec (oraclePiMat O1) (A.stateAt O1 t (Nat.le_of_succ_le ht)) j -
                cMatVec (oraclePiMat O0) (A.stateAt O0 t (Nat.le_of_succ_le ht)) j := by
            funext j
            rw [show m = O1.matchMap from rfl, evalSymPoly_symApplyPi _ O1 j, heD, qco_cMatVec_sub, hPi_eq]
          rw [hfunD, qco_cMatVec_sub]
          simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, ↓reduceIte]
          rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyAns true hdeg1) idx,
            fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyAns false hdeg0) idx,
            fun idx => symPolyDegLe_symApplyMat _ (symPolyDegLe_symApplyAnsDiff hdeg1 hdeg0 hdegD) idx,
            fun idx => symPolyHasF_symApplyMat _ (symPolyHasF_symApplyAnsDiff hF) idx,
            fun m hinj idx => ?_⟩
          let O1 := oracleSliceOfMatching true m hinj
          let O0 := oracleSliceOfMatching false m hinj
          have he1 : (fun j => evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1 j) O1.matchMap) =
              A.stateAt O1 t (Nat.le_of_succ_le ht) :=
            funext (fun j => (heval m hinj j).1)
          have he0 : (fun j => evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1 j) O0.matchMap) =
              A.stateAt O0 t (Nat.le_of_succ_le ht) :=
            funext (fun j => (heval m hinj j).2.1)
          have hstep1 : evalSymPoly (symApplyMat (A.V_step ⟨t, ht⟩)
              (symApplyAns true (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1) idx) m =
              A.stateAt O1 (t + 1) ht idx := by
            rw [evalSymPoly_symApplyMat]
            simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, Bool.false_eq_true, ↓reduceIte]
            have hfun : (fun j => evalSymPoly (symApplyAns true (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1 j) m) =
                cMatVec (oracleAnsMat O1) (A.stateAt O1 t (Nat.le_of_succ_le ht)) := by
              funext j
              rw [show m = O1.matchMap from rfl, evalSymPoly_symApplyAns true _ O1 rfl j, he1]
            rw [hfun]
          have hstep0 : evalSymPoly (symApplyMat (A.V_step ⟨t, ht⟩)
              (symApplyAns false (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1) idx) m =
              A.stateAt O0 (t + 1) ht idx := by
            rw [evalSymPoly_symApplyMat]
            simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, Bool.false_eq_true, ↓reduceIte]
            have hfun : (fun j => evalSymPoly (symApplyAns false (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1 j) m) =
                cMatVec (oracleAnsMat O0) (A.stateAt O0 t (Nat.le_of_succ_le ht)) := by
              funext j
              rw [show m = O0.matchMap from rfl, evalSymPoly_symApplyAns false _ O0 rfl j, he0]
            rw [hfun]
          refine ⟨hstep1, hstep0, ?_⟩
          rw [evalSymPoly_symApplyMat]
          have hD_pt : ∀ j, evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.2 j) m =
              evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1 j) m -
                evalSymPoly ((mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1 j) m := by
            intro j
            rw [(heval m hinj j).1, (heval m hinj j).2.1, (heval m hinj j).2.2]
          have hfunD : (fun j => evalSymPoly
              (symApplyAnsDiff
                (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).1
                (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.1
                (mixedAlgStatePolyTriple A t (Nat.le_of_succ_le ht)).2.2 j) m) =
              fun j => cMatVec (oracleAnsMat O1) (A.stateAt O1 t (Nat.le_of_succ_le ht)) j -
                cMatVec (oracleAnsMat O0) (A.stateAt O0 t (Nat.le_of_succ_le ht)) j := by
            funext j
            rw [evalSymPoly_symApplyAnsDiff _ _ _ m hD_pt j,
              show m = O1.matchMap from rfl, evalSymPoly_symApplyAns true _ O1 rfl j,
              show O1.matchMap = O0.matchMap from rfl, evalSymPoly_symApplyAns false _ O0 rfl j,
              show O0.matchMap = O1.matchMap from rfl, he1,
              show O1.matchMap = O0.matchMap from rfl, he0]
          rw [hfunD, qco_cMatVec_sub]
          simp only [MixedOracleQAlg.stateAt, hwo, oracleMat, Bool.false_eq_true, ↓reduceIte]
          rfl

/-- Explicit real-valued symbolic matching polynomial for
    `A.acceptProb (O with a_bit = true) - A.acceptProb (O with a_bit = false)`,
    assembled via `|ψ_1|² - |ψ_0|² = Re((ψ_1 - ψ_0) · conj(ψ_1 + ψ_0))`. -/
def mixedAlgDiffSymPoly {T : Nat} (A : MixedOracleQAlg N0 M D_work T R) :
    SymMatchingPoly N0 M R :=
  let tr := mixedAlgStatePolyTriple A T (Nat.le_refl T)
  symFinSum (fun idx =>
    if A.isAcc idx then
      symRe (symMul (tr.2.2 idx) (symConj (symAdd (tr.1 idx) (tr.2.1 idx))))
    else [])

/-- **Exact `2T`-Degree, `b ≥ 1` Symbolic Difference Polynomial of Any `T`-Query Circuit**:
    for every `MixedOracleQAlg`, `mixedAlgDiffSymPoly A` has degree `≤ 2T`, every monomial
    carries `≥ 1` literal `F_u`, and it evaluates identically to `acceptProb(true) - acceptProb(false)`. -/
theorem mixedAlgDiffSymPoly_spec {T : Nat} (A : MixedOracleQAlg N0 M D_work T R) :
    SymPolyDegLe (2 * T) (mixedAlgDiffSymPoly A) ∧
    SymPolyHasF (mixedAlgDiffSymPoly A) ∧
    ∀ (m : Fin N0 → Option (Fin M)) (hinj : IsMatchingInj m),
      evalSymPoly (mixedAlgDiffSymPoly A) m =
        A.acceptProb (oracleSliceOfMatching true m hinj) -
          A.acceptProb (oracleSliceOfMatching false m hinj) := by
  have htr := mixedAlgStatePolyTriple_spec A T (Nat.le_refl T)
  rcases htr with ⟨hdeg1, hdeg0, hdegD, hF, heval⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold mixedAlgDiffSymPoly
    apply symPolyDegLe_finSum
    intro idx
    by_cases hacc : A.isAcc idx = true
    · simp only [hacc, ↓reduceIte]
      have h2T : T + T = 2 * T := by omega
      rw [← h2T]
      exact symPolyDegLe_re (symPolyDegLe_mul (hdegD idx)
        (symPolyDegLe_conj (symPolyDegLe_add (hdeg1 idx) (hdeg0 idx))))
    · simp only [hacc]
      exact symPolyDegLe_nil (2 * T)
  · unfold mixedAlgDiffSymPoly
    apply symPolyHasF_finSum
    intro idx
    by_cases hacc : A.isAcc idx = true
    · simp only [hacc, ↓reduceIte]
      exact symPolyHasF_re (symPolyHasF_mul_left (hF idx))
    · simp only [hacc]
      exact symPolyHasF_nil
  · intro m hinj
    unfold mixedAlgDiffSymPoly MixedOracleQAlg.acceptProb MixedOracleQAlg.finalState
    rw [evalSymPoly_finSum, ← finSum_sub]
    apply finSum_congr
    intro idx
    by_cases hacc : A.isAcc idx = true
    · simp only [hacc, ↓reduceIte]
      rw [evalSymPoly_re, evalSymPoly_mul, evalSymPoly_conj, evalSymPoly_add,
        (heval m hinj idx).1, (heval m hinj idx).2.1, (heval m hinj idx).2.2,
        ← qco_normSq_sub]
    · simp only [hacc]
      show (0 : R) = 0 - 0
      exact (sub_self 0).symm

end SymbolicCircuitExpansion

end SymMatchingPolyExpansion

/-! ### Part 1C: Exact Deduplication, Contradiction Pruning, & 3-Peel Matching Bijection -/

section MonomialCountingAndLowerBound

/-- Deduplicated, contradiction-free symbolic matching monomial:
    `a = xs.length` vertex-disjoint forced edges, `b = fs.length` distinct forbidden `U`-vertices
    disjoint from `xs.map fst`, and `c = gs.length` distinct forbidden `S`-vertices disjoint from
    `xs.map snd`. -/
structure CleanMonomial (N0 M : Nat) (R : Type) where
  coeff : R
  xs : List (Fin N0 × Fin M)
  fs : List (Fin N0)
  gs : List (Fin M)
  xs_fst_nodup : (xs.map Prod.fst).Nodup
  xs_snd_nodup : (xs.map Prod.snd).Nodup
  fs_nodup : fs.Nodup
  gs_nodup : gs.Nodup
  fs_disj : ∀ u ∈ fs, u ∉ xs.map Prod.fst
  gs_disj : ∀ s ∈ gs, s ∉ xs.map Prod.snd

def CleanMonomial.toSym {N0 M : Nat} {R : Type} (cm : CleanMonomial N0 M R) :
    SymMonomial N0 M R :=
  ⟨cm.coeff, cm.xs, cm.fs, cm.gs⟩

def CleanMonomial.deg {N0 M : Nat} {R : Type} (cm : CleanMonomial N0 M R) : Nat :=
  cm.xs.length + cm.fs.length + cm.gs.length

/-- Constructive `DecidableEq`-based list membership checker (avoids `Fin.instLawfulEqOrd`). -/
def qcoMemBool {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => decide (a = x) || qcoMemBool a xs

theorem qcoMemBool_eq_true_iff {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, qcoMemBool a l = true ↔ a ∈ l
  | [] => by simp [qcoMemBool]
  | x :: xs => by
      simp only [qcoMemBool, Bool.or_eq_true, decide_eq_true_eq, qcoMemBool_eq_true_iff a xs, List.mem_cons]

theorem qcoMemBool_eq_false_iff {α : Type} [DecidableEq α] (a : α) (l : List α) :
    qcoMemBool a l = false ↔ a ∉ l := by
  constructor
  · intro hf hmem
    have ht := (qcoMemBool_eq_true_iff a l).mpr hmem
    rw [hf] at ht; cases ht
  · intro hn
    cases hb : qcoMemBool a l with
    | false => rfl
    | true => exact absurd ((qcoMemBool_eq_true_iff a l).mp hb) hn

theorem qcoNotMemBool_eq_true_iff {α : Type} [DecidableEq α] (a : α) (l : List α) :
    (!qcoMemBool a l) = true ↔ a ∉ l := by
  cases hb : qcoMemBool a l with
  | false =>
      simp only [Bool.not_false, true_iff]
      exact (qcoMemBool_eq_false_iff a l).mp hb
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      exact fun hn => hn ((qcoMemBool_eq_true_iff a l).mp hb)

/-- Constructive boolean checker for `List.Nodup` (`100%` Choice-free). -/
def qcoCheckNodup {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: as => !qcoMemBool a as && qcoCheckNodup as

theorem qcoCheckNodup_eq_true_iff {α : Type} [DecidableEq α] :
    ∀ l : List α, qcoCheckNodup l = true ↔ l.Nodup
  | [] => by simp [qcoCheckNodup]
  | a :: as => by
      simp only [qcoCheckNodup, Bool.and_eq_true, Bool.not_eq_true',
        qcoMemBool_eq_false_iff a as, qcoCheckNodup_eq_true_iff as, List.nodup_cons]

/-- Constructive witness of a duplicate index whenever `qcoCheckNodup l = false`. -/
private theorem qco_exists_dup_of_checkNodup_false {α : Type} [DecidableEq α] :
    ∀ {l : List α}, qcoCheckNodup l = false →
      ∃ (l1 l2 l3 : List α) (a : α), l = l1 ++ a :: l2 ++ a :: l3
  | [], h => by simp [qcoCheckNodup] at h
  | a :: as, h => by
      simp only [qcoCheckNodup, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      cases hmem : qcoMemBool a as with
      | true =>
          obtain ⟨l2, l3, rfl⟩ := List.append_of_mem ((qcoMemBool_eq_true_iff a as).mp hmem)
          exact ⟨[], l2, l3, a, by simp⟩
      | false =>
          have htail : qcoCheckNodup as = false := h.resolve_left (by rw [hmem]; intro hc; cases hc)
          obtain ⟨l1, l2, l3, b, hEq⟩ := qco_exists_dup_of_checkNodup_false htail
          exact ⟨a :: l1, l2, l3, b, by simp [hEq]⟩

/-- Constructive deduplication and contradiction pruning of any `SymMonomial N0 M R`. -/
def pruneSymMonomial {N0 M : Nat} {R : Type} (mon : SymMonomial N0 M R) :
    Option (CleanMonomial N0 M R) :=
  let xs' := qcoDedup mon.xs
  let fs' := qcoDedup mon.fs
  let gs' := qcoDedup mon.gs
  if h1 : qcoCheckNodup (xs'.map Prod.fst) = true then
    if h2 : qcoCheckNodup (xs'.map Prod.snd) = true then
      if h3 : fs'.all (fun u => !qcoMemBool u (xs'.map Prod.fst)) = true then
        if h4 : gs'.all (fun s => !qcoMemBool s (xs'.map Prod.snd)) = true then
          some {
            coeff := mon.coeff
            xs := xs'
            fs := fs'
            gs := gs'
            xs_fst_nodup := (qcoCheckNodup_eq_true_iff _).mp h1
            xs_snd_nodup := (qcoCheckNodup_eq_true_iff _).mp h2
            fs_nodup := qcoDedup_nodup mon.fs
            gs_nodup := qcoDedup_nodup mon.gs
            fs_disj := fun u hu => (qcoNotMemBool_eq_true_iff u _).mp (List.all_eq_true.mp h3 u hu)
            gs_disj := fun s hs => (qcoNotMemBool_eq_true_iff s _).mp (List.all_eq_true.mp h4 s hs)
          }
        else none
      else none
    else none
  else none

/-- Exact deduplication invariance of `evalMonomialBool`: duplicates collapse via idempotence `b && b = b`. -/
theorem dedupSymMonomial_eval_eq {N0 M : Nat}
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool (qcoDedup xs) (qcoDedup fs) (qcoDedup gs) m =
      evalMonomialBool xs fs gs m := by
  unfold evalMonomialBool
  rw [qco_list_all_dedup, qco_list_all_dedup, qco_list_all_dedup]

private theorem qco_exists_distinct_snd_of_fst_dup {N0 M : Nat} :
    ∀ {xs : List (Fin N0 × Fin M)},
      xs.Nodup →
      qcoCheckNodup (xs.map Prod.fst) = false →
      ∃ u s1 s2, s1 ≠ s2 ∧ (u, s1) ∈ xs ∧ (u, s2) ∈ xs
  | [], _, h => by simp [qcoCheckNodup] at h
  | (u, s1) :: tl, hnd, h => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.map_cons, qcoCheckNodup, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      cases hmem : qcoMemBool u (tl.map Prod.fst) with
      | true =>
          obtain ⟨⟨u2, s2⟩, hm, hu2⟩ := List.mem_map.mp ((qcoMemBool_eq_true_iff u _).mp hmem)
          dsimp only at hu2; subst hu2
          have hne : s1 ≠ s2 := fun hEq => hc.1 (hEq ▸ hm)
          exact ⟨u2, s1, s2, hne, List.mem_cons_self, List.mem_cons_of_mem _ hm⟩
      | false =>
          have htl : qcoCheckNodup (tl.map Prod.fst) = false := h.resolve_left (by rw [hmem]; intro hx; cases hx)
          obtain ⟨u', s1', s2', hne, h1, h2⟩ := qco_exists_distinct_snd_of_fst_dup hc.2 htl
          exact ⟨u', s1', s2', hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem qco_exists_distinct_fst_of_snd_dup {N0 M : Nat} :
    ∀ {xs : List (Fin N0 × Fin M)},
      xs.Nodup →
      qcoCheckNodup (xs.map Prod.snd) = false →
      ∃ u1 u2 s, u1 ≠ u2 ∧ (u1, s) ∈ xs ∧ (u2, s) ∈ xs
  | [], _, h => by simp [qcoCheckNodup] at h
  | (u1, s) :: tl, hnd, h => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.map_cons, qcoCheckNodup, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
      cases hmem : qcoMemBool s (tl.map Prod.snd) with
      | true =>
          obtain ⟨⟨u2, s2⟩, hm, hs2⟩ := List.mem_map.mp ((qcoMemBool_eq_true_iff s _).mp hmem)
          dsimp only at hs2; subst hs2
          have hne : u1 ≠ u2 := fun hEq => hc.1 (hEq ▸ hm)
          exact ⟨u1, u2, s2, hne, List.mem_cons_self, List.mem_cons_of_mem _ hm⟩
      | false =>
          have htl : qcoCheckNodup (tl.map Prod.snd) = false := h.resolve_left (by rw [hmem]; intro hx; cases hx)
          obtain ⟨u1', u2', s', hne, h1, h2⟩ := qco_exists_distinct_fst_of_snd_dup hc.2 htl
          exact ⟨u1', u2', s', hne, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- **Exact Contradiction-Pruning & Deduplication Correctness (`pruneSymMonomial_spec`)**:
    - Pruned (`none`) monomials evaluate to `0` on every injective partial matching `m`.
    - Surviving (`some cm`) monomials agree identically with `mon` on every `m`, satisfy
      `cm.deg ≤ mon.deg`, and preserve `0 < mon.fs.length → 0 < cm.fs.length`. -/
theorem pruneSymMonomial_spec {N0 M : Nat} {R : Type} [Zero R] (mon : SymMonomial N0 M R) :
    match pruneSymMonomial mon with
    | none => ∀ (m : Fin N0 → Option (Fin M)), IsMatchingInj m → evalSymMonomial mon m = 0
    | some cm =>
        (∀ m : Fin N0 → Option (Fin M), evalSymMonomial cm.toSym m = evalSymMonomial mon m) ∧
        cm.deg ≤ mon.deg ∧
        (0 < mon.fs.length → 0 < cm.fs.length) := by
  unfold pruneSymMonomial
  by_cases h1 : qcoCheckNodup ((qcoDedup mon.xs).map Prod.fst) = true
  · by_cases h2 : qcoCheckNodup ((qcoDedup mon.xs).map Prod.snd) = true
    · by_cases h3 : (qcoDedup mon.fs).all (fun u => !qcoMemBool u ((qcoDedup mon.xs).map Prod.fst)) = true
      · by_cases h4 : (qcoDedup mon.gs).all (fun s => !qcoMemBool s ((qcoDedup mon.xs).map Prod.snd)) = true
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          refine ⟨fun m => ?_, ?_, ?_⟩
          · unfold evalSymMonomial CleanMonomial.toSym
            rw [dedupSymMonomial_eval_eq]
          · unfold CleanMonomial.deg SymMonomial.deg
            dsimp only
            have hx := qcoDedup_length_le mon.xs
            have hf := qcoDedup_length_le mon.fs
            have hg := qcoDedup_length_le mon.gs
            omega
          · exact qcoDedup_pos_of_pos
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          intro m _
          unfold evalSymMonomial
          rw [← dedupSymMonomial_eval_eq]
          cases hbool : evalMonomialBool (qcoDedup mon.xs) (qcoDedup mon.fs) (qcoDedup mon.gs) m with
          | false => rfl
          | true =>
              exfalso
              apply h4
              apply List.all_eq_true.mpr
              intro s hs
              apply (qcoNotMemBool_eq_true_iff s _).mpr
              intro hmem
              obtain ⟨⟨u, s'⟩, hxmem, hs'⟩ := List.mem_map.mp hmem
              dsimp only at hs'; subst hs'
              simp only [evalMonomialBool, Bool.and_eq_true] at hbool
              have hmu : m u = some s' :=
                of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u, s') hxmem)
              have hnot : (List.finRange N0).any (fun u' => decide (m u' = some s')) = false := by
                have hg := List.all_eq_true.mp hbool.2 s' hs
                simpa using hg
              have htrue : (List.finRange N0).any (fun u' => decide (m u' = some s')) = true :=
                List.any_eq_true.mpr ⟨u, List.mem_finRange u, decide_eq_true hmu⟩
              rw [hnot] at htrue; cases htrue
      · simp only [h1, h2, h3, ↓reduceDIte]
        intro m _
        unfold evalSymMonomial
        rw [← dedupSymMonomial_eval_eq]
        cases hbool : evalMonomialBool (qcoDedup mon.xs) (qcoDedup mon.fs) (qcoDedup mon.gs) m with
        | false => rfl
        | true =>
            exfalso
            apply h3
            apply List.all_eq_true.mpr
            intro u hu
            apply (qcoNotMemBool_eq_true_iff u _).mpr
            intro hmem
            obtain ⟨⟨u', s⟩, hxmem, hu'⟩ := List.mem_map.mp hmem
            dsimp only at hu'; subst hu'
            simp only [evalMonomialBool, Bool.and_eq_true] at hbool
            have hmu_some : m u' = some s :=
              of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u', s) hxmem)
            have hmu_none : m u' = none :=
              of_decide_eq_true (List.all_eq_true.mp hbool.1.2 u' hu)
            rw [hmu_none] at hmu_some; cases hmu_some
    · simp only [h1, h2, ↓reduceDIte]
      intro m hinj
      unfold evalSymMonomial
      rw [← dedupSymMonomial_eval_eq]
      cases hbool : evalMonomialBool (qcoDedup mon.xs) (qcoDedup mon.fs) (qcoDedup mon.gs) m with
      | false => rfl
      | true =>
          exfalso
          have h2f : qcoCheckNodup ((qcoDedup mon.xs).map Prod.snd) = false :=
            Bool.eq_false_iff.mpr h2
          obtain ⟨u1, u2, s, hne, hm1, hm2⟩ :=
            qco_exists_distinct_fst_of_snd_dup (qcoDedup_nodup mon.xs) h2f
          simp only [evalMonomialBool, Bool.and_eq_true] at hbool
          have hmu1 : m u1 = some s := of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u1, s) hm1)
          have hmu2 : m u2 = some s := of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u2, s) hm2)
          exact hne (hinj u1 u2 s hmu1 hmu2)
  · simp only [h1]
    intro m _
    unfold evalSymMonomial
    rw [← dedupSymMonomial_eval_eq]
    cases hbool : evalMonomialBool (qcoDedup mon.xs) (qcoDedup mon.fs) (qcoDedup mon.gs) m with
    | false => rfl
    | true =>
        exfalso
        have h1f : qcoCheckNodup ((qcoDedup mon.xs).map Prod.fst) = false :=
          Bool.eq_false_iff.mpr h1
        obtain ⟨u, s1, s2, hne, hm1, hm2⟩ :=
          qco_exists_distinct_snd_of_fst_dup (qcoDedup_nodup mon.xs) h1f
        simp only [evalMonomialBool, Bool.and_eq_true] at hbool
        have hmu1 : m u = some s1 := of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u, s1) hm1)
        have hmu2 : m u = some s2 := of_decide_eq_true (List.all_eq_true.mp hbool.1.1 (u, s2) hm2)
        rw [hmu1] at hmu2
        exact hne (Option.some.inj hmu2)

/-! #### 3-Peel Exact Bipartite-Matching Bijection (`cleanMonomial_matching_count_eq`) -/

private theorem qco_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
      have hc := List.nodup_cons.mp h
      simp only [List.filter]
      cases p a with
      | false => exact qco_nodup_filter p hc.2
      | true =>
          simp only [List.nodup_cons]
          exact ⟨fun hm => hc.1 (List.mem_filter.mp hm).1, qco_nodup_filter p hc.2⟩

/-- Lift a `List (Fin (n + 1))` avoiding `p` along `htPredAbove p : {q ≠ p} → Fin n`. -/
def qcoCompressFinList {n : Nat} (p : Fin (n + 1)) :
    (l : List (Fin (n + 1))) → (∀ x ∈ l, x ≠ p) → List (Fin n)
  | [], _ => []
  | a :: as, h =>
      htPredAbove p a (h a List.mem_cons_self) ::
        qcoCompressFinList p as (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem qcoCompressFinList_length {n : Nat} (p : Fin (n + 1)) :
    ∀ (l : List (Fin (n + 1))) (h : ∀ x ∈ l, x ≠ p),
      (qcoCompressFinList p l h).length = l.length
  | [], _ => rfl
  | a :: as, h => by simp [qcoCompressFinList, qcoCompressFinList_length p as]

theorem mem_qcoCompressFinList {n : Nat} (p : Fin (n + 1)) :
    ∀ (l : List (Fin (n + 1))) (h : ∀ x ∈ l, x ≠ p) (y : Fin n),
      y ∈ qcoCompressFinList p l h ↔ htSuccAbove p y ∈ l
  | [], _, _ => by simp [qcoCompressFinList]
  | a :: as, h, y => by
      simp only [qcoCompressFinList, List.mem_cons, mem_qcoCompressFinList p as _ y]
      constructor
      · rintro (rfl | htl)
        · left; exact htSuccAbove_predAbove p a (h a List.mem_cons_self)
        · exact Or.inr htl
      · rintro (heq | htl)
        · left
          apply htSuccAbove_injective p
          rw [htSuccAbove_predAbove p a (h a List.mem_cons_self), heq]
        · exact Or.inr htl

theorem qcoCompressFinList_nodup {n : Nat} (p : Fin (n + 1)) :
    ∀ (l : List (Fin (n + 1))) (h : ∀ x ∈ l, x ≠ p),
      l.Nodup → (qcoCompressFinList p l h).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, h, hnd => by
      have hc := List.nodup_cons.mp hnd
      simp only [qcoCompressFinList, List.nodup_cons, mem_qcoCompressFinList,
        htSuccAbove_predAbove]
      exact ⟨hc.1, qcoCompressFinList_nodup p as _ hc.2⟩

/-- Compress a list of pairs `(u, s)` avoiding `u0` and `s0` into `Fin N0 × Fin M`. -/
def qcoCompressPairList {N0 M : Nat} (u0 : Fin (N0 + 1)) (s0 : Fin (M + 1)) :
    (l : List (Fin (N0 + 1) × Fin (M + 1))) →
    (∀ p ∈ l, p.1 ≠ u0 ∧ p.2 ≠ s0) → List (Fin N0 × Fin M)
  | [], _ => []
  | (u, s) :: tl, h =>
      (htPredAbove u0 u (h (u, s) List.mem_cons_self).1,
       htPredAbove s0 s (h (u, s) List.mem_cons_self).2) ::
        qcoCompressPairList u0 s0 tl (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem qcoCompressPairList_length {N0 M : Nat} (u0 : Fin (N0 + 1)) (s0 : Fin (M + 1)) :
    ∀ (l : List (Fin (N0 + 1) × Fin (M + 1))) (h : ∀ p ∈ l, p.1 ≠ u0 ∧ p.2 ≠ s0),
      (qcoCompressPairList u0 s0 l h).length = l.length
  | [], _ => rfl
  | _ :: tl, h => by simp [qcoCompressPairList, qcoCompressPairList_length u0 s0 tl]

theorem mem_qcoCompressPairList {N0 M : Nat} (u0 : Fin (N0 + 1)) (s0 : Fin (M + 1)) :
    ∀ (l : List (Fin (N0 + 1) × Fin (M + 1))) (h : ∀ p ∈ l, p.1 ≠ u0 ∧ p.2 ≠ s0)
      (q : Fin N0 × Fin M),
      q ∈ qcoCompressPairList u0 s0 l h ↔ (htSuccAbove u0 q.1, htSuccAbove s0 q.2) ∈ l
  | [], _, _ => by simp [qcoCompressPairList]
  | (u, s) :: tl, h, (i, j) => by
      simp only [qcoCompressPairList, List.mem_cons, mem_qcoCompressPairList u0 s0 tl _ (i, j)]
      constructor
      · rintro (hEq | htl)
        · left
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          dsimp only at h1 h2
          rw [h1, h2, htSuccAbove_predAbove, htSuccAbove_predAbove]
        · exact Or.inr htl
      · rintro (hEq | htl)
        · left
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          dsimp only at h1 h2
          have hi : i = htPredAbove u0 u (h (u, s) List.mem_cons_self).1 :=
            htSuccAbove_injective u0 (by rw [htSuccAbove_predAbove, h1])
          have hj : j = htPredAbove s0 s (h (u, s) List.mem_cons_self).2 :=
            htSuccAbove_injective s0 (by rw [htSuccAbove_predAbove, h2])
          exact Prod.ext hi hj
        · exact Or.inr htl

theorem qcoCompressPairList_map_fst {N0 M : Nat} (u0 : Fin (N0 + 1)) (s0 : Fin (M + 1)) :
    ∀ (l : List (Fin (N0 + 1) × Fin (M + 1))) (h : ∀ p ∈ l, p.1 ≠ u0 ∧ p.2 ≠ s0),
      (qcoCompressPairList u0 s0 l h).map Prod.fst =
        qcoCompressFinList u0 (l.map Prod.fst)
          (fun u hu => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
            exact (h p hp).1)
  | [], _ => rfl
  | (u, s) :: tl, h => by
      simp only [qcoCompressPairList, List.map_cons, qcoCompressFinList]
      exact congrArg _ (qcoCompressPairList_map_fst u0 s0 tl _)

theorem qcoCompressPairList_map_snd {N0 M : Nat} (u0 : Fin (N0 + 1)) (s0 : Fin (M + 1)) :
    ∀ (l : List (Fin (N0 + 1) × Fin (M + 1))) (h : ∀ p ∈ l, p.1 ≠ u0 ∧ p.2 ≠ s0),
      (qcoCompressPairList u0 s0 l h).map Prod.snd =
        qcoCompressFinList s0 (l.map Prod.snd)
          (fun s hs => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
            exact (h p hp).2)
  | [], _ => rfl
  | (u, s) :: tl, h => by
      simp only [qcoCompressPairList, List.map_cons, qcoCompressFinList]
      exact congrArg _ (qcoCompressPairList_map_snd u0 s0 tl _)

private theorem qco_evalMonomialBool_iff {N0 M : Nat}
    (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (m : Fin N0 → Option (Fin M)) :
    evalMonomialBool xs fs gs m = true ↔
      (∀ p ∈ xs, m p.1 = some p.2) ∧
      (∀ u ∈ fs, m u = none) ∧
      (∀ s ∈ gs, ∀ u : Fin N0, m u ≠ some s) := by
  simp only [evalMonomialBool, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx, hf⟩, hg⟩
    refine ⟨hx, hf, fun s hs u hmu => ?_⟩
    have hnot : (List.finRange N0).any (fun u' => decide (m u' = some s)) = false := by
      simpa using hg s hs
    have htrue : (List.finRange N0).any (fun u' => decide (m u' = some s)) = true :=
      List.any_eq_true.mpr ⟨u, List.mem_finRange u, decide_eq_true hmu⟩
    rw [hnot] at htrue; cases htrue
  · rintro ⟨hx, hf, hg⟩
    refine ⟨⟨hx, hf⟩, fun s hs => ?_⟩
    have hfalse : (List.finRange N0).any (fun u => decide (m u = some s)) = false := by
      cases hany : (List.finRange N0).any (fun u => decide (m u = some s)) with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨u, _, hdec⟩ := List.any_eq_true.mp hany
          exact hg s hs u (of_decide_eq_true hdec)
    simp [hfalse]

/-- **Peel 3 (base `xs = [], fs = []`)**: removing forbidden `S`-vertex `s0 :: gs` reduces `M + 1 → M`. -/
private theorem qco_peel_G_aux :
    ∀ (len N0 M k : Nat) (gs : List (Fin M)),
      gs.length = len →
      gs.Nodup →
      ((allMatchings N0 M k).filter (evalMonomialBool [] [] gs)).length =
        monomialMatchingCount N0 M 0 0 gs.length k := by
  intro len
  induction len with
  | zero =>
      intro N0 M k gs hlen _
      cases gs with
      | nil =>
          have hall : (allMatchings N0 M k).filter (evalMonomialBool [] [] []) = allMatchings N0 M k := by
            apply List.filter_eq_self.mpr
            intro _ _; rfl
          rw [hall, allMatchings_length]
          unfold monomialMatchingCount
          simp
      | cons _ _ => cases hlen
  | succ len' ih =>
      intro N0 M k gs hlen hnd
      cases gs with
      | nil => cases hlen
      | cons s0 gs' =>
          have hlen' : gs'.length = len' := Nat.succ.inj hlen
          cases M with
          | zero => exact Fin.elim0 s0
          | succ M' =>
              have hcons := List.nodup_cons.mp hnd
              have hne_gs : ∀ s ∈ gs', s ≠ s0 := fun s hs hEq => hcons.1 (hEq ▸ hs)
              let gs'' := qcoCompressFinList s0 gs' hne_gs
              have hnd'' : gs''.Nodup := qcoCompressFinList_nodup s0 gs' hne_gs hcons.2
              have hlen'' : gs''.length = len' := by
                rw [qcoCompressFinList_length]; exact hlen'
              let L1 := (allMatchings N0 (M' + 1) k).filter (evalMonomialBool [] [] (s0 :: gs'))
              let L2 := (allMatchings N0 M' k).filter (evalMonomialBool [] [] gs'')
              let fwd : (Fin N0 → Option (Fin (M' + 1))) → (Fin N0 → Option (Fin M')) := fun m u =>
                match m u with
                | none => none
                | some s => if h : s = s0 then none else some (htPredAbove s0 s h)
              let bwd : (Fin N0 → Option (Fin M')) → (Fin N0 → Option (Fin (M' + 1))) := fun m' u =>
                (m' u).map (htSuccAbove s0)
              have hbij : L1.length = L2.length := by
                apply htList_length_eq_of_bijection
                  (qco_nodup_filter _ (allMatchings_nodup N0 (M' + 1) k))
                  (qco_nodup_filter _ (allMatchings_nodup N0 M' k))
                  fwd bwd
                · intro m hm
                  have hmem := List.mem_filter.mp hm
                  have hval := allMatchings_valid N0 (M' + 1) k m hmem.1
                  have hsat := (qco_evalMonomialBool_iff [] [] (s0 :: gs') m).mp hmem.2
                  have hno_s0 : ∀ u, m u ≠ some s0 := hsat.2.2 s0 List.mem_cons_self
                  have hfb : bwd (fwd m) = m := by
                    funext u
                    simp only [bwd, fwd]
                    cases hmu : m u with
                    | none => rfl
                    | some s =>
                        have hne : s ≠ s0 := fun h => hno_s0 u (h ▸ hmu)
                        simp [hne, htSuccAbove_predAbove]
                  refine ⟨List.mem_filter.mpr ⟨mem_allMatchings_of_valid N0 M' k (fwd m) ?_, ?_⟩, hfb⟩
                  · refine ⟨fun u1 u2 t h1 h2 => ?_, ?_⟩
                    · simp only [fwd] at h1 h2
                      cases hm1 : m u1 with
                      | none => simp [hm1] at h1
                      | some s1 =>
                          cases hm2 : m u2 with
                          | none => simp [hm2] at h2
                          | some s2 =>
                              have hne1 : s1 ≠ s0 := fun h => hno_s0 u1 (h ▸ hm1)
                              have hne2 : s2 ≠ s0 := fun h => hno_s0 u2 (h ▸ hm2)
                              simp only [hm1, hm2, hne1, hne2, ↓reduceDIte] at h1 h2
                              have hp : htPredAbove s0 s1 hne1 = htPredAbove s0 s2 hne2 :=
                                (Option.some.inj h1).trans (Option.some.inj h2).symm
                              have hs : s1 = s2 := by
                                have := congrArg (htSuccAbove s0) hp
                                rwa [htSuccAbove_predAbove, htSuccAbove_predAbove] at this
                              exact hval.1 u1 u2 s2 (hs ▸ hm1) hm2
                    · have hsame : ∀ u, (fwd m u).isSome = (m u).isSome := by
                        intro u; simp only [fwd]
                        cases hmu : m u with
                        | none => rfl
                        | some s =>
                            have hne : s ≠ s0 := fun h => hno_s0 u (h ▸ hmu)
                            simp [hne]
                      unfold htCountFin
                      rw [htFinSumNat_congr (g := fun u => if (m u).isSome then 1 else 0)
                        (fun u => by simp only [hsame u])]
                      exact hval.2
                  · apply (qco_evalMonomialBool_iff [] [] gs'' (fwd m)).mpr
                    refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun t ht u hft => ?_⟩
                    have ht_mem : htSuccAbove s0 t ∈ gs' := (mem_qcoCompressFinList s0 gs' hne_gs t).mp ht
                    simp only [fwd] at hft
                    cases hmu : m u with
                    | none => simp [hmu] at hft
                    | some s =>
                        have hne : s ≠ s0 := fun h => hno_s0 u (h ▸ hmu)
                        simp only [hmu, hne, ↓reduceDIte] at hft
                        have hs : s = htSuccAbove s0 t := by
                          have := congrArg (htSuccAbove s0) (Option.some.inj hft)
                          rwa [htSuccAbove_predAbove] at this
                        exact hsat.2.2 (htSuccAbove s0 t) (List.mem_cons_of_mem s0 ht_mem) u (hs ▸ hmu)
                · intro m' hm'
                  have hmem := List.mem_filter.mp hm'
                  have hval := allMatchings_valid N0 M' k m' hmem.1
                  have hsat := (qco_evalMonomialBool_iff [] [] gs'' m').mp hmem.2
                  have hbf : fwd (bwd m') = m' := by
                    funext u
                    simp only [fwd, bwd]
                    cases hm'u : m' u with
                    | none => rfl
                    | some t =>
                        simp only [Option.map_some, htSuccAbove_ne s0 t, ↓reduceDIte, htPredAbove_succAbove]
                  refine ⟨List.mem_filter.mpr ⟨mem_allMatchings_of_valid N0 (M' + 1) k (bwd m') ?_, ?_⟩, hbf⟩
                  · refine ⟨fun u1 u2 s h1 h2 => ?_, ?_⟩
                    · simp only [bwd] at h1 h2
                      cases hm1 : m' u1 with
                      | none => simp [hm1] at h1
                      | some t1 =>
                          cases hm2 : m' u2 with
                          | none => simp [hm2] at h2
                          | some t2 =>
                              simp only [hm1, hm2, Option.map_some] at h1 h2
                              have ht : t1 = t2 := htSuccAbove_injective s0
                                ((Option.some.inj h1).trans (Option.some.inj h2).symm)
                              exact hval.1 u1 u2 t2 (ht ▸ hm1) hm2
                    · unfold htCountFin
                      rw [htFinSumNat_congr (g := fun u => if (m' u).isSome then 1 else 0)
                        (fun u => by simp [bwd])]
                      exact hval.2
                  · apply (qco_evalMonomialBool_iff [] [] (s0 :: gs') (bwd m')).mpr
                    refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), fun s hs u hbu => ?_⟩
                    simp only [bwd] at hbu
                    cases hm'u : m' u with
                    | none => simp [hm'u] at hbu
                    | some t =>
                        simp only [hm'u, Option.map_some] at hbu
                        have hs_eq : htSuccAbove s0 t = s := Option.some.inj hbu
                        rcases List.mem_cons.mp hs with rfl | hgs'
                        · exact htSuccAbove_ne _ t hs_eq
                        · have ht_mem : t ∈ gs'' :=
                            (mem_qcoCompressFinList s0 gs' hne_gs t).mpr (hs_eq ▸ hgs')
                          exact hsat.2.2 t ht_mem u hm'u
              rw [show ((allMatchings N0 (M' + 1) k).filter (evalMonomialBool [] [] (s0 :: gs'))).length =
                  L1.length from rfl, hbij, ih N0 M' k gs'' hlen'' hnd'']
              simp only [monomialMatchingCount, gs'', qcoCompressFinList_length, List.length_cons]
              congr 2; omega

private theorem qco_peel_G (N0 M k : Nat) (gs : List (Fin M)) (hnd : gs.Nodup) :
    ((allMatchings N0 M k).filter (evalMonomialBool [] [] gs)).length =
      monomialMatchingCount N0 M 0 0 gs.length k :=
  qco_peel_G_aux gs.length N0 M k gs rfl hnd

/-- **Peel 2 (`xs = []`)**: removing forbidden `U`-vertex `u0 :: fs` reduces `N0 + 1 → N0`. -/
private theorem qco_peel_F_aux :
    ∀ (len N0 M k : Nat) (fs : List (Fin N0)) (gs : List (Fin M)),
      fs.length = len →
      fs.Nodup → gs.Nodup →
      ((allMatchings N0 M k).filter (evalMonomialBool [] fs gs)).length =
        monomialMatchingCount N0 M 0 fs.length gs.length k := by
  intro len
  induction len with
  | zero =>
      intro N0 M k fs gs hlen _ hgs
      cases fs with
      | nil => exact qco_peel_G N0 M k gs hgs
      | cons _ _ => cases hlen
  | succ len' ih =>
      intro N0 M k fs gs hlen hfs hgs
      cases fs with
      | nil => cases hlen
      | cons u0 fs' =>
          have hlen' : fs'.length = len' := Nat.succ.inj hlen
          cases N0 with
          | zero => exact Fin.elim0 u0
          | succ N0' =>
              have hcons := List.nodup_cons.mp hfs
              have hne_fs : ∀ u ∈ fs', u ≠ u0 := fun u hu hEq => hcons.1 (hEq ▸ hu)
              let fs'' := qcoCompressFinList u0 fs' hne_fs
              have hnd'' : fs''.Nodup := qcoCompressFinList_nodup u0 fs' hne_fs hcons.2
              have hlen'' : fs''.length = len' := by
                rw [qcoCompressFinList_length]; exact hlen'
              let L1 := (allMatchings (N0' + 1) M k).filter (evalMonomialBool [] (u0 :: fs') gs)
              let L2 := (allMatchings N0' M k).filter (evalMonomialBool [] fs'' gs)
              let fwd : (Fin (N0' + 1) → Option (Fin M)) → (Fin N0' → Option (Fin M)) :=
                fun m i => m (htSuccAbove u0 i)
              let bwd : (Fin N0' → Option (Fin M)) → (Fin (N0' + 1) → Option (Fin M)) :=
                fun m' u => if h : u = u0 then none else m' (htPredAbove u0 u h)
              have hbij : L1.length = L2.length := by
                apply htList_length_eq_of_bijection
                  (qco_nodup_filter _ (allMatchings_nodup (N0' + 1) M k))
                  (qco_nodup_filter _ (allMatchings_nodup N0' M k))
                  fwd bwd
                · intro m hm
                  have hmem := List.mem_filter.mp hm
                  have hval := allMatchings_valid (N0' + 1) M k m hmem.1
                  have hsat := (qco_evalMonomialBool_iff [] (u0 :: fs') gs m).mp hmem.2
                  have hmu0 : m u0 = none := hsat.2.1 u0 List.mem_cons_self
                  have hfb : bwd (fwd m) = m := by
                    funext u
                    simp only [bwd, fwd]
                    by_cases h : u = u0
                    · subst h; simp [hmu0]
                    · simp [h, htSuccAbove_predAbove]
                  refine ⟨List.mem_filter.mpr ⟨mem_allMatchings_of_valid N0' M k (fwd m) ?_, ?_⟩, hfb⟩
                  · refine ⟨fun i1 i2 s h1 h2 => htSuccAbove_injective u0 (hval.1 _ _ s h1 h2), ?_⟩
                    have hsplit := qco_finSumNat_split_at u0 (fun u => if (m u).isSome then 1 else 0)
                    have hcnt := hval.2
                    unfold htCountFin at hcnt ⊢
                    rw [hsplit, hmu0] at hcnt
                    simpa [fwd] using hcnt
                  · apply (qco_evalMonomialBool_iff [] fs'' gs (fwd m)).mpr
                    refine ⟨(fun _ h => by cases h), fun i hi => ?_, fun s hs i => ?_⟩
                    · exact hsat.2.1 (htSuccAbove u0 i)
                        (List.mem_cons_of_mem u0 ((mem_qcoCompressFinList u0 fs' hne_fs i).mp hi))
                    · exact hsat.2.2 s hs (htSuccAbove u0 i)
                · intro m' hm'
                  have hmem := List.mem_filter.mp hm'
                  have hval := allMatchings_valid N0' M k m' hmem.1
                  have hsat := (qco_evalMonomialBool_iff [] fs'' gs m').mp hmem.2
                  have hbf : fwd (bwd m') = m' := by
                    funext i
                    simp only [fwd, bwd, htSuccAbove_ne u0 i, ↓reduceDIte, htPredAbove_succAbove]
                  refine ⟨List.mem_filter.mpr ⟨mem_allMatchings_of_valid (N0' + 1) M k (bwd m') ?_, ?_⟩, hbf⟩
                  · refine ⟨fun u1 u2 s h1 h2 => ?_, ?_⟩
                    · simp only [bwd] at h1 h2
                      by_cases hu1 : u1 = u0
                      · simp [hu1] at h1
                      · by_cases hu2 : u2 = u0
                        · simp [hu2] at h2
                        · simp only [hu1, hu2, ↓reduceDIte] at h1 h2
                          have hp := hval.1 _ _ s h1 h2
                          have := congrArg (htSuccAbove u0) hp
                          rwa [htSuccAbove_predAbove, htSuccAbove_predAbove] at this
                    · unfold htCountFin
                      rw [qco_finSumNat_split_at u0]
                      simp only [bwd, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                        Nat.zero_add, htSuccAbove_ne u0, htPredAbove_succAbove]
                      exact hval.2
                  · apply (qco_evalMonomialBool_iff [] (u0 :: fs') gs (bwd m')).mpr
                    refine ⟨(fun _ h => by cases h), fun u hu => ?_, fun s hs u => ?_⟩
                    · rcases List.mem_cons.mp hu with rfl | hfs'
                      · simp [bwd]
                      · have hne : u ≠ u0 := hne_fs u hfs'
                        simp only [bwd, hne, ↓reduceDIte]
                        have hi : htPredAbove u0 u hne ∈ fs'' :=
                          (mem_qcoCompressFinList u0 fs' hne_fs _).mpr
                            (by rw [htSuccAbove_predAbove]; exact hfs')
                        exact hsat.2.1 _ hi
                    · simp only [bwd]
                      by_cases h : u = u0
                      · simp [h]
                      · simp only [h, ↓reduceDIte]
                        exact hsat.2.2 s hs (htPredAbove u0 u h)
              rw [show ((allMatchings (N0' + 1) M k).filter (evalMonomialBool [] (u0 :: fs') gs)).length =
                  L1.length from rfl, hbij, ih N0' M k fs'' gs hlen'' hnd'' hgs]
              simp only [monomialMatchingCount, fs'', qcoCompressFinList_length, List.length_cons]
              congr 2; omega

private theorem qco_peel_F (N0 M k : Nat) (fs : List (Fin N0)) (gs : List (Fin M))
    (hfs : fs.Nodup) (hgs : gs.Nodup) :
    ((allMatchings N0 M k).filter (evalMonomialBool [] fs gs)).length =
      monomialMatchingCount N0 M 0 fs.length gs.length k :=
  qco_peel_F_aux fs.length N0 M k fs gs rfl hfs hgs

/-- **Peel 1 (general `xs`, `fs`, `gs`)**: removing forced pair `(u0, s0) :: xs'` reduces
    `(N0 + 1, M + 1, k + 1) → (N0, M, k)` (and gives `0` when `k = 0`). -/
private theorem qco_peel_X_aux :
    ∀ (len N0 M k : Nat) (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M)),
      xs.length = len →
      (xs.map Prod.fst).Nodup →
      (xs.map Prod.snd).Nodup →
      fs.Nodup →
      gs.Nodup →
      (∀ u ∈ fs, u ∉ xs.map Prod.fst) →
      (∀ s ∈ gs, s ∉ xs.map Prod.snd) →
      ((allMatchings N0 M k).filter (evalMonomialBool xs fs gs)).length =
        monomialMatchingCount N0 M xs.length fs.length gs.length k := by
  intro len
  induction len with
  | zero =>
      intro N0 M k xs fs gs hlen _ _ hfs hgs _ _
      cases xs with
      | nil => exact qco_peel_F N0 M k fs gs hfs hgs
      | cons _ _ => cases hlen
  | succ len' ih =>
      intro N0 M k xs fs gs hlen hx1 hx2 hfs hgs hfd hgd
      cases xs with
      | nil => cases hlen
      | cons p0 xs' =>
          have hlen' : xs'.length = len' := Nat.succ.inj hlen
          rcases p0 with ⟨u0, s0⟩
          cases N0 with
          | zero => exact Fin.elim0 u0
          | succ N0' =>
              cases M with
              | zero => exact Fin.elim0 s0
              | succ M' =>
                  cases k with
                  | zero =>
                      have hnil : (allMatchings (N0' + 1) (M' + 1) 0).filter
                          (evalMonomialBool ((u0, s0) :: xs') fs gs) = [] := by
                        simp [allMatchings, evalMonomialBool]
                      rw [hnil]
                      simp [monomialMatchingCount]
                  | succ k' =>
                      have hx1c : u0 ∉ xs'.map Prod.fst ∧ (xs'.map Prod.fst).Nodup :=
                        List.nodup_cons.mp hx1
                      have hx2c : s0 ∉ xs'.map Prod.snd ∧ (xs'.map Prod.snd).Nodup :=
                        List.nodup_cons.mp hx2
                      have hne_xs : ∀ p ∈ xs', p.1 ≠ u0 ∧ p.2 ≠ s0 := fun p hp =>
                        ⟨fun h => hx1c.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩),
                         fun h => hx2c.1 (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
                      have hne_fs : ∀ u ∈ fs, u ≠ u0 := fun u hu hEq =>
                        hfd u hu (hEq ▸ List.mem_cons_self)
                      have hne_gs : ∀ s ∈ gs, s ≠ s0 := fun s hs hEq =>
                        hgd s hs (hEq ▸ List.mem_cons_self)
                      let xs'' := qcoCompressPairList u0 s0 xs' hne_xs
                      let fs'' := qcoCompressFinList u0 fs hne_fs
                      let gs'' := qcoCompressFinList s0 gs hne_gs
                      have hlen'' : xs''.length = len' := by
                        rw [qcoCompressPairList_length]; exact hlen'
                      have hx1'' : (xs''.map Prod.fst).Nodup := by
                        rw [qcoCompressPairList_map_fst]
                        exact qcoCompressFinList_nodup u0 _ _ hx1c.2
                      have hx2'' : (xs''.map Prod.snd).Nodup := by
                        rw [qcoCompressPairList_map_snd]
                        exact qcoCompressFinList_nodup s0 _ _ hx2c.2
                      have hfs'' : fs''.Nodup := qcoCompressFinList_nodup u0 fs hne_fs hfs
                      have hgs'' : gs''.Nodup := qcoCompressFinList_nodup s0 gs hne_gs hgs
                      have hfd'' : ∀ i ∈ fs'', i ∉ xs''.map Prod.fst := by
                        intro i hi hmem
                        rw [qcoCompressPairList_map_fst, mem_qcoCompressFinList] at hmem
                        have hfu : htSuccAbove u0 i ∈ fs := (mem_qcoCompressFinList u0 fs hne_fs i).mp hi
                        exact hfd _ hfu (List.mem_cons_of_mem u0 hmem)
                      have hgd'' : ∀ j ∈ gs'', j ∉ xs''.map Prod.snd := by
                        intro j hj hmem
                        rw [qcoCompressPairList_map_snd, mem_qcoCompressFinList] at hmem
                        have hgs_m : htSuccAbove s0 j ∈ gs := (mem_qcoCompressFinList s0 gs hne_gs j).mp hj
                        exact hgd _ hgs_m (List.mem_cons_of_mem s0 hmem)
                      let L1 := (allMatchings (N0' + 1) (M' + 1) (k' + 1)).filter
                        (evalMonomialBool ((u0, s0) :: xs') fs gs)
                      let L2 := (allMatchings N0' M' k').filter (evalMonomialBool xs'' fs'' gs'')
                      let fwd : (Fin (N0' + 1) → Option (Fin (M' + 1))) → (Fin N0' → Option (Fin M')) :=
                        fun m i =>
                          match m (htSuccAbove u0 i) with
                          | none => none
                          | some s => if h : s = s0 then none else some (htPredAbove s0 s h)
                      let bwd : (Fin N0' → Option (Fin M')) → (Fin (N0' + 1) → Option (Fin (M' + 1))) :=
                        fun m' u =>
                          if h : u = u0 then some s0
                          else (m' (htPredAbove u0 u h)).map (htSuccAbove s0)
                      have hbij : L1.length = L2.length := by
                        apply htList_length_eq_of_bijection
                          (qco_nodup_filter _ (allMatchings_nodup (N0' + 1) (M' + 1) (k' + 1)))
                          (qco_nodup_filter _ (allMatchings_nodup N0' M' k'))
                          fwd bwd
                        · intro m hm
                          have hmem := List.mem_filter.mp hm
                          have hval := allMatchings_valid (N0' + 1) (M' + 1) (k' + 1) m hmem.1
                          have hsat := (qco_evalMonomialBool_iff ((u0, s0) :: xs') fs gs m).mp hmem.2
                          have hmu0 : m u0 = some s0 := hsat.1 (u0, s0) List.mem_cons_self
                          have hne_img : ∀ i : Fin N0', m (htSuccAbove u0 i) ≠ some s0 := fun i h =>
                            htSuccAbove_ne u0 i (hval.1 (htSuccAbove u0 i) u0 s0 h hmu0)
                          have hfb : bwd (fwd m) = m := by
                            funext u
                            simp only [bwd, fwd]
                            by_cases hu : u = u0
                            · subst hu; simp [hmu0]
                            · simp only [hu, ↓reduceDIte, htSuccAbove_predAbove]
                              cases hmu : m u with
                              | none => rfl
                              | some s =>
                                  have hsne : s ≠ s0 := fun h => hu (hval.1 u u0 s0 (h ▸ hmu) hmu0)
                                  simp [hsne, htSuccAbove_predAbove]
                          refine ⟨List.mem_filter.mpr ⟨mem_allMatchings_of_valid N0' M' k' (fwd m) ?_, ?_⟩, hfb⟩
                          · refine ⟨fun i1 i2 t h1 h2 => ?_, ?_⟩
                            · simp only [fwd] at h1 h2
                              cases hm1 : m (htSuccAbove u0 i1) with
                              | none => simp [hm1] at h1
                              | some s1 =>
                                  cases hm2 : m (htSuccAbove u0 i2) with
                                  | none => simp [hm2] at h2
                                  | some s2 =>
                                      have hs1 : s1 ≠ s0 := fun h => hne_img i1 (h ▸ hm1)
                                      have hs2 : s2 ≠ s0 := fun h => hne_img i2 (h ▸ hm2)
                                      simp only [hm1, hm2, hs1, hs2, ↓reduceDIte] at h1 h2
                                      have hp : htPredAbove s0 s1 hs1 = htPredAbove s0 s2 hs2 :=
                                        (Option.some.inj h1).trans (Option.some.inj h2).symm
                                      have hs : s1 = s2 := by
                                        have := congrArg (htSuccAbove s0) hp
                                        rwa [htSuccAbove_predAbove, htSuccAbove_predAbove] at this
                                      exact htSuccAbove_injective u0 (hval.1 _ _ s2 (hs ▸ hm1) hm2)
                            · have hsame : ∀ i : Fin N0',
                                  (fwd m i).isSome = (m (htSuccAbove u0 i)).isSome := by
                                intro i; simp only [fwd]
                                cases hm' : m (htSuccAbove u0 i) with
                                | none => rfl
                                | some s =>
                                    have hs : s ≠ s0 := fun h => hne_img i (h ▸ hm')
                                    simp [hs]
                              have hsplit := qco_finSumNat_split_at u0
                                (fun u => if (m u).isSome then 1 else 0)
                              have hcnt := hval.2
                              unfold htCountFin at hcnt ⊢
                              rw [hsplit, hmu0] at hcnt
                              simp only [Option.isSome_some, ↓reduceIte] at hcnt
                              rw [htFinSumNat_congr (g := fun i => if (m (htSuccAbove u0 i)).isSome then 1 else 0)
                                (fun i => by simp only [hsame i])]
                              omega
                          · apply (qco_evalMonomialBool_iff xs'' fs'' gs'' (fwd m)).mpr
                            refine ⟨fun q hq => ?_, fun i hi => ?_, fun t ht i hfi => ?_⟩
                            · have hq' := (mem_qcoCompressPairList u0 s0 xs' hne_xs q).mp hq
                              have hmq := hsat.1 _ (List.mem_cons_of_mem _ hq')
                              simp only [fwd, hmq, htSuccAbove_ne s0 q.2, ↓reduceDIte, htPredAbove_succAbove]
                            · have hu' := (mem_qcoCompressFinList u0 fs hne_fs i).mp hi
                              have hmu' := hsat.2.1 _ hu'
                              simp only [fwd, hmu']
                            · have hs' := (mem_qcoCompressFinList s0 gs hne_gs t).mp ht
                              simp only [fwd] at hfi
                              cases hm' : m (htSuccAbove u0 i) with
                              | none => simp [hm'] at hfi
                              | some s =>
                                  have hsne : s ≠ s0 := fun h => hne_img i (h ▸ hm')
                                  simp only [hm', hsne, ↓reduceDIte] at hfi
                                  have hs_eq : s = htSuccAbove s0 t := by
                                    have := congrArg (htSuccAbove s0) (Option.some.inj hfi)
                                    rwa [htSuccAbove_predAbove] at this
                                  exact hsat.2.2 _ hs' (htSuccAbove u0 i) (hs_eq ▸ hm')
                        · intro m' hm'
                          have hmem := List.mem_filter.mp hm'
                          have hval := allMatchings_valid N0' M' k' m' hmem.1
                          have hsat := (qco_evalMonomialBool_iff xs'' fs'' gs'' m').mp hmem.2
                          have hbf : fwd (bwd m') = m' := by
                            funext i
                            simp only [fwd, bwd, htSuccAbove_ne u0 i, ↓reduceDIte, htPredAbove_succAbove]
                            cases hm'i : m' i with
                            | none => rfl
                            | some t =>
                                simp only [Option.map_some, htSuccAbove_ne s0 t, ↓reduceDIte,
                                  htPredAbove_succAbove]
                          refine ⟨List.mem_filter.mpr
                            ⟨mem_allMatchings_of_valid (N0' + 1) (M' + 1) (k' + 1) (bwd m') ?_, ?_⟩, hbf⟩
                          · refine ⟨fun u1 u2 s h1 h2 => ?_, ?_⟩
                            · simp only [bwd] at h1 h2
                              by_cases hu1 : u1 = u0
                              · by_cases hu2 : u2 = u0
                                · rw [hu1, hu2]
                                · simp only [hu1, hu2, ↓reduceDIte] at h1 h2
                                  cases hm2 : m' (htPredAbove u0 u2 hu2) with
                                  | none => simp [hm2] at h2
                                  | some t2 =>
                                      simp only [hm2, Option.map_some] at h2
                                      exact absurd ((Option.some.inj h2).trans (Option.some.inj h1).symm)
                                        (htSuccAbove_ne s0 t2)
                              · by_cases hu2 : u2 = u0
                                · simp only [hu1, hu2, ↓reduceDIte] at h1 h2
                                  cases hm1 : m' (htPredAbove u0 u1 hu1) with
                                  | none => simp [hm1] at h1
                                  | some t1 =>
                                      simp only [hm1, Option.map_some] at h1
                                      exact absurd ((Option.some.inj h1).trans (Option.some.inj h2).symm)
                                        (htSuccAbove_ne s0 t1)
                                · simp only [hu1, hu2, ↓reduceDIte] at h1 h2
                                  cases hm1 : m' (htPredAbove u0 u1 hu1) with
                                  | none => simp [hm1] at h1
                                  | some t1 =>
                                      cases hm2 : m' (htPredAbove u0 u2 hu2) with
                                      | none => simp [hm2] at h2
                                      | some t2 =>
                                          simp only [hm1, hm2, Option.map_some] at h1 h2
                                          have ht : t1 = t2 := htSuccAbove_injective s0
                                            ((Option.some.inj h1).trans (Option.some.inj h2).symm)
                                          have hp := hval.1 _ _ t2 (ht ▸ hm1) hm2
                                          have := congrArg (htSuccAbove u0) hp
                                          rwa [htSuccAbove_predAbove, htSuccAbove_predAbove] at this
                            · have hval2 := hval.2
                              unfold htCountFin at hval2 ⊢
                              rw [qco_finSumNat_split_at u0]
                              simp only [bwd, ↓reduceDIte, Option.isSome_some, ↓reduceIte,
                                htSuccAbove_ne u0, htPredAbove_succAbove, Option.isSome_map]
                              rw [hval2]; omega
                          · apply (qco_evalMonomialBool_iff ((u0, s0) :: xs') fs gs (bwd m')).mpr
                            refine ⟨fun p hp => ?_, fun u hu => ?_, fun s hs u hbu => ?_⟩
                            · rcases List.mem_cons.mp hp with rfl | hxs'
                              · simp [bwd]
                              · have hne := hne_xs p hxs'
                                simp only [bwd, hne.1, ↓reduceDIte]
                                have hq : (htPredAbove u0 p.1 hne.1, htPredAbove s0 p.2 hne.2) ∈ xs'' :=
                                  (mem_qcoCompressPairList u0 s0 xs' hne_xs _).mpr
                                    (by rw [htSuccAbove_predAbove, htSuccAbove_predAbove]; exact hxs')
                                rw [hsat.1 _ hq]
                                simp [htSuccAbove_predAbove]
                            · have hne := hne_fs u hu
                              simp only [bwd, hne, ↓reduceDIte]
                              have hi : htPredAbove u0 u hne ∈ fs'' :=
                                (mem_qcoCompressFinList u0 fs hne_fs _).mpr
                                  (by rw [htSuccAbove_predAbove]; exact hu)
                              rw [hsat.2.1 _ hi]; rfl
                            · have hsne := hne_gs s hs
                              simp only [bwd] at hbu
                              by_cases hu : u = u0
                              · simp only [hu, ↓reduceDIte] at hbu
                                exact hsne (Option.some.inj hbu).symm
                              · simp only [hu, ↓reduceDIte] at hbu
                                cases hm'u : m' (htPredAbove u0 u hu) with
                                | none => simp [hm'u] at hbu
                                | some t =>
                                    simp only [hm'u, Option.map_some] at hbu
                                    have ht_mem : t ∈ gs'' :=
                                      (mem_qcoCompressFinList s0 gs hne_gs t).mpr
                                        ((Option.some.inj hbu) ▸ hs)
                                    exact hsat.2.2 t ht_mem (htPredAbove u0 u hu) hm'u
                      rw [show ((allMatchings (N0' + 1) (M' + 1) (k' + 1)).filter
                          (evalMonomialBool ((u0, s0) :: xs') fs gs)).length = L1.length from rfl,
                        hbij, ih N0' M' k' xs'' fs'' gs'' hlen'' hx1'' hx2'' hfs'' hgs'' hfd'' hgd'']
                      simp only [monomialMatchingCount, xs'', fs'', gs'',
                        qcoCompressPairList_length, qcoCompressFinList_length, List.length_cons]
                      have hiff : xs'.length + 1 ≤ k' + 1 ↔ xs'.length ≤ k' :=
                        ⟨Nat.le_of_succ_le_succ, Nat.succ_le_succ⟩
                      by_cases hk : xs'.length ≤ k'
                      · have hk1 : xs'.length + 1 ≤ k' + 1 := hiff.mpr hk
                        simp only [hk, hk1, ↓reduceIte]
                        congr 1 <;> omega
                      · have hk1 : ¬ (xs'.length + 1 ≤ k' + 1) := fun h => hk (hiff.mp h)
                        simp only [hk, hk1, ↓reduceIte]

private theorem qco_peel_X (N0 M k : Nat) (xs : List (Fin N0 × Fin M)) (fs : List (Fin N0)) (gs : List (Fin M))
    (hx1 : (xs.map Prod.fst).Nodup) (hx2 : (xs.map Prod.snd).Nodup)
    (hfs : fs.Nodup) (hgs : gs.Nodup)
    (hfd : ∀ u ∈ fs, u ∉ xs.map Prod.fst) (hgd : ∀ s ∈ gs, s ∉ xs.map Prod.snd) :
    ((allMatchings N0 M k).filter (evalMonomialBool xs fs gs)).length =
      monomialMatchingCount N0 M xs.length fs.length gs.length k :=
  qco_peel_X_aux xs.length N0 M k xs fs gs rfl hx1 hx2 hfs hgs hfd hgd

/-- **Exact Clean-Monomial Matching Count Theorem (`cleanMonomial_matching_count_eq`)**:
    for every deduplicated, contradiction-free monomial `cm` and every matching size `k`,
    the number of size-`k` partial matchings satisfying `cm` equals
    `monomialMatchingCount N0 M cm.xs.length cm.fs.length cm.gs.length k` identically. -/
theorem cleanMonomial_matching_count_eq {N0 M : Nat} {R : Type}
    (cm : CleanMonomial N0 M R) (k : Nat) :
    ((allMatchings N0 M k).filter (evalMonomialBool cm.xs cm.fs cm.gs)).length =
      monomialMatchingCount N0 M cm.xs.length cm.fs.length cm.gs.length k :=
  qco_peel_X N0 M k cm.xs cm.fs cm.gs
    cm.xs_fst_nodup cm.xs_snd_nodup cm.fs_nodup cm.gs_nodup cm.fs_disj cm.gs_disj

/-- Convert a single `b ≥ 1` symbolic monomial into an optional denominator-cleared `DiffMonomialTerm R`. -/
def compileMonToDiffTerm {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R]
    (mon : SymMonomial N0 M R) (hF : 0 < mon.fs.length) : Option (DiffMonomialTerm R) :=
  match hpr : pruneSymMonomial mon with
  | none => none
  | some cm =>
      have hspec := pruneSymMonomial_spec mon
      have hcm_F : 0 < cm.fs.length := by
        rw [hpr] at hspec
        exact hspec.2.2 hF
      let a := cm.xs.length
      let b := cm.fs.length
      let c := cm.gs.length
      let w : R := cm.coeff *
        natCast (fallingNat (N0 - (a + b)) (d - (a + b)) *
                 fallingNat (M - (a + c)) (d - (a + c)))
      some ⟨w, a, b, c, hcm_F⟩

private theorem compileMonToDiffTerm_none {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R]
    (mon : SymMonomial N0 M R) (hF : 0 < mon.fs.length)
    (hnone : compileMonToDiffTerm d mon hF = none) :
    ∀ (m : Fin N0 → Option (Fin M)), IsMatchingInj m → evalSymMonomial mon m = 0 := by
  unfold compileMonToDiffTerm at hnone
  have hspec := pruneSymMonomial_spec mon
  split at hnone
  · rename_i hpr
    rw [hpr] at hspec
    exact hspec
  · cases hnone

private theorem compileMonToDiffTerm_some {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R]
    (mon : SymMonomial N0 M R) (hdeg : mon.deg ≤ d) (hF : 0 < mon.fs.length)
    (t : DiffMonomialTerm R) (hsome : compileMonToDiffTerm d mon hF = some t) :
    t.a + t.b + t.c ≤ d ∧
    ∀ (k : Nat), k ≤ N0 → k ≤ M →
      natCast (numMatchings N0 M k) * (t.weight * evalUniPoly (monomialPoly N0 M t.a t.b t.c) (natCast k)) =
        natCast (fallingNat N0 d * fallingNat M d) *
          qcoListSum (allMatchings N0 M k) (fun m => evalSymMonomial mon m) := by
  unfold compileMonToDiffTerm at hsome
  have hspec := pruneSymMonomial_spec mon
  split at hsome
  · cases hsome
  · rename_i cm hpr
    rw [hpr] at hspec
    have ht : t = ⟨cm.coeff *
          natCast (fallingNat (N0 - (cm.xs.length + cm.fs.length)) (d - (cm.xs.length + cm.fs.length)) *
                   fallingNat (M - (cm.xs.length + cm.gs.length)) (d - (cm.xs.length + cm.gs.length))),
          cm.xs.length, cm.fs.length, cm.gs.length, hspec.2.2 hF⟩ := (Option.some.inj hsome).symm
    subst ht
    let a := cm.xs.length
    let b := cm.fs.length
    let c := cm.gs.length
    have hcm_deg : a + b + c ≤ d := Nat.le_trans hspec.2.1 hdeg
    refine ⟨hcm_deg, fun k hkN hkM => ?_⟩
    have hsum_mon : qcoListSum (allMatchings N0 M k) (fun m => evalSymMonomial mon m) =
        cm.coeff * natCast (monomialMatchingCount N0 M a b c k) := by
      rw [qcoListSum_congr (fun m _ => (hspec.1 m).symm)]
      unfold evalSymMonomial CleanMonomial.toSym
      rw [qcoListSum_indicator cm.coeff (evalMonomialBool cm.xs cm.fs cm.gs),
        cleanMonomial_matching_count_eq cm k]
    rw [hsum_mon]
    have hN_fac : fallingNat N0 d =
        fallingNat N0 (a + b) * fallingNat (N0 - (a + b)) (d - (a + b)) := by
      have hd : a + b + (d - (a + b)) = d := by omega
      rw [← fallingNat_add N0 (a + b) (d - (a + b)), hd]
    have hM_fac : fallingNat M d =
        fallingNat M (a + c) * fallingNat (M - (a + c)) (d - (a + c)) := by
      have hd : a + c + (d - (a + c)) = d := by omega
      rw [← fallingNat_add M (a + c) (d - (a + c)), hd]
    have hring := matching_monomial_falling_factorial_ring (R := R) N0 M a b c k hkN hkM
    rw [evalUniPoly_monomialPoly]
    rw [fallingRing_natCast N0 (a + b), fallingRing_natCast M (a + c)] at hring
    calc natCast (numMatchings N0 M k) *
          (cm.coeff *
            natCast (fallingNat (N0 - (a + b)) (d - (a + b)) *
              fallingNat (M - (a + c)) (d - (a + c))) *
            (fallingRing (natCast k) a *
              fallingRing (natCast N0 - natCast k) b *
              fallingRing (natCast M - natCast k) c))
        = cm.coeff *
            natCast (fallingNat (N0 - (a + b)) (d - (a + b)) *
              fallingNat (M - (a + c)) (d - (a + c))) *
            (natCast (numMatchings N0 M k) *
              (fallingRing (natCast k) a *
                fallingRing (natCast N0 - natCast k) b *
                fallingRing (natCast M - natCast k) c)) := by poly_ring_r
      _ = cm.coeff *
            natCast (fallingNat (N0 - (a + b)) (d - (a + b)) *
              fallingNat (M - (a + c)) (d - (a + c))) *
            (natCast (monomialMatchingCount N0 M a b c k) *
              (natCast (fallingNat N0 (a + b)) * natCast (fallingNat M (a + c)))) := by
          rw [← hring]
      _ = (natCast (fallingNat N0 (a + b)) * natCast (fallingNat (N0 - (a + b)) (d - (a + b)))) *
            (natCast (fallingNat M (a + c)) * natCast (fallingNat (M - (a + c)) (d - (a + c)))) *
            (cm.coeff * natCast (monomialMatchingCount N0 M a b c k)) := by
          rw [natCast_mul]; poly_ring_r
      _ = natCast (fallingNat N0 d * fallingNat M d) *
            (cm.coeff * natCast (monomialMatchingCount N0 M a b c k)) := by
          rw [← natCast_mul, ← natCast_mul, ← hN_fac, ← hM_fac, ← natCast_mul]

/-- Denominator-cleared compilation of a `SymMatchingPoly N0 M R` (with `deg ≤ d` and `b ≥ 1`)
    into `List (DiffMonomialTerm R)` over any `[CommRingOps R]` (zero divisions). -/
def compileToDiffTerms {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R] :
    (P : SymMatchingPoly N0 M R) → SymPolyHasF P → List (DiffMonomialTerm R)
  | [], _ => []
  | mon :: rest, hF =>
      let tail := compileToDiffTerms d rest (fun t ht => hF t (List.mem_cons_of_mem mon ht))
      match compileMonToDiffTerm d mon (hF mon List.mem_cons_self) with
      | none => tail
      | some term => term :: tail

theorem compileToDiffTerms_deg_le {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R] :
    ∀ (P : SymMatchingPoly N0 M R), SymPolyDegLe d P → (hF : SymPolyHasF P) →
      ∀ (t : DiffMonomialTerm R),
      t ∈ compileToDiffTerms d P hF → t.a + t.b + t.c ≤ d
  | [], _, _, _, ht => by cases ht
  | mon :: rest, hdeg, hF, t, ht => by
      simp only [compileToDiffTerms] at ht
      cases hcm : compileMonToDiffTerm d mon (hF mon List.mem_cons_self) with
      | none =>
          rw [hcm] at ht
          exact compileToDiffTerms_deg_le d rest
            (fun m hm => hdeg m (List.mem_cons_of_mem mon hm))
            (fun m hm => hF m (List.mem_cons_of_mem mon hm)) t ht
      | some term =>
          rw [hcm] at ht
          rcases List.mem_cons.mp ht with rfl | htl
          · exact (compileMonToDiffTerm_some d mon (hdeg mon List.mem_cons_self)
              (hF mon List.mem_cons_self) t hcm).1
          · exact compileToDiffTerms_deg_le d rest
              (fun m hm => hdeg m (List.mem_cons_of_mem mon hm))
              (fun m hm => hF m (List.mem_cons_of_mem mon hm)) t htl

theorem compileToDiffTerms_eval_eq {N0 M : Nat} (d : Nat) {R : Type} [CommRingOps R] :
    ∀ (P : SymMatchingPoly N0 M R), SymPolyDegLe d P → (hF : SymPolyHasF P) →
      ∀ (k : Nat), k ≤ N0 → k ≤ M →
      natCast (numMatchings N0 M k) *
          evalUniPoly (diffPolyFromTerms N0 M (compileToDiffTerms d P hF))
            (natCast k) =
        natCast (fallingNat N0 d * fallingNat M d) *
          qcoListSum (allMatchings N0 M k) (fun m => evalSymPoly P m)
  | [], _, _, k, _, _ => by
      simp only [compileToDiffTerms, diffPolyFromTerms, evalUniPoly, mul_zero]
      have hz : qcoListSum (allMatchings N0 M k)
          (fun m => evalSymPoly ([] : SymMatchingPoly N0 M R) m) = 0 :=
        qcoListSum_eq_zero (fun _ _ => rfl)
      rw [hz, mul_zero]
  | mon :: rest, hdeg, hF, k, hkN, hkM => by
      have hdeg_rest : SymPolyDegLe d rest := fun t ht => hdeg t (List.mem_cons_of_mem mon ht)
      have hF_rest : SymPolyHasF rest := fun t ht => hF t (List.mem_cons_of_mem mon ht)
      have ih := compileToDiffTerms_eval_eq d rest hdeg_rest hF_rest k hkN hkM
      have hsum_split :
          qcoListSum (allMatchings N0 M k) (fun m => evalSymPoly (mon :: rest) m) =
            qcoListSum (allMatchings N0 M k) (fun m => evalSymMonomial mon m) +
            qcoListSum (allMatchings N0 M k) (fun m => evalSymPoly rest m) :=
        qcoListSum_add (allMatchings N0 M k)
          (fun m => evalSymMonomial mon m) (fun m => evalSymPoly rest m)
      rw [hsum_split, left_distrib]
      simp only [compileToDiffTerms]
      cases hcm : compileMonToDiffTerm d mon (hF mon List.mem_cons_self) with
      | none =>
          have hmon0 : qcoListSum (allMatchings N0 M k) (fun m => evalSymMonomial mon m) = 0 :=
            qcoListSum_eq_zero (fun m hm =>
              compileMonToDiffTerm_none d mon (hF mon List.mem_cons_self) hcm m
                (allMatchings_valid N0 M k m hm).1)
          rw [hmon0, mul_zero, zero_add]
          exact ih
      | some term =>
          simp only [diffPolyFromTerms, evalUniPoly_add, evalUniPoly_scale, left_distrib]
          rw [ih, (compileMonToDiffTerm_some d mon (hdeg mon List.mem_cons_self)
            (hF mon List.mem_cons_self) term hcm).2 k hkN hkM]

/-- **Part 1 Core Bridge (`mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0`)**:
    For any `T`-query mixed-oracle quantum circuit `A : MixedOracleQAlg N0 M D_work T R`,
    there exists an explicit univariate polynomial `D = diffPolyFromTerms N0 M terms` of
    degree `≤ 2T` (`D.length ≤ 2T + 1`) that vanishes identically at `x = N0` (`D(N0) = 0`)
    and equals the denominator-cleared size-`k` matching expectation of
    `A.acceptProb(a_bit = true) - A.acceptProb(a_bit = false)` for every `k ≤ M ≤ N0`. -/
theorem mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0
    {R : Type} [CommRingOps R] {N0 M D_work T : Nat} (hMN : M ≤ N0)
    (A : MixedOracleQAlg N0 M D_work T R) :
    ∃ terms : List (DiffMonomialTerm R),
      (∀ t ∈ terms, t.a + t.b + t.c ≤ 2 * T) ∧
      (diffPolyFromTerms N0 M terms).length ≤ 2 * T + 1 ∧
      evalUniPoly (diffPolyFromTerms N0 M terms) (natCast N0) = 0 ∧
      ∀ (k : Nat), k ≤ M →
        natCast (numMatchings N0 M k) *
            evalUniPoly (diffPolyFromTerms N0 M terms) (natCast k) =
          natCast (fallingNat N0 (2 * T) * fallingNat M (2 * T)) *
            qcoListSum (allMatchings N0 M k) (fun m =>
              if h : IsMatchingInj m then
                A.acceptProb (oracleSliceOfMatching true m h) -
                  A.acceptProb (oracleSliceOfMatching false m h)
              else 0) := by
  have hspec := mixedAlgDiffSymPoly_spec A
  let terms := compileToDiffTerms (2 * T) (mixedAlgDiffSymPoly A) hspec.2.1
  have hdeg : ∀ t ∈ terms, t.a + t.b + t.c ≤ 2 * T :=
    compileToDiffTerms_deg_le (2 * T) (mixedAlgDiffSymPoly A) hspec.1 hspec.2.1
  refine ⟨terms, hdeg,
    diffPolyFromTerms_length_le N0 M (2 * T) terms hdeg,
    diffPolyFromTerms_vanishes_at_N0 N0 M terms,
    fun k hkM => ?_⟩
  have heq := compileToDiffTerms_eval_eq (2 * T) (mixedAlgDiffSymPoly A)
    hspec.1 hspec.2.1 k (Nat.le_trans hkM hMN) hkM
  rw [heq]
  congr 1
  apply qcoListSum_congr
  intro m hm
  have hinj : IsMatchingInj m := (allMatchings_valid N0 M k m hm).1
  simp only [hinj, ↓reduceDIte]
  exact hspec.2.2 m hinj

/-- **Flagship Part 1 Theorem (`no_T_query_mixed_eqp_alg_solves_oracleSlice`)**:
    Over any `[LinearOrderedCommRing R]`, for any `M < N0` and any `T`-query mixed-oracle
    quantum algorithm `A : MixedOracleQAlg N0 M D_work T R` querying `(U_{O_ans}, U_Π)` with
    nonzero unit normalization `C_unit ≠ 0`, if `A` decides `O.a_bit` exactly (`acceptProb = C_unit`
    when `O.a_bit = true`, `acceptProb = 0` when `O.a_bit = false`) across all valid
    `O : OracleSlice N0 M`, then unconditionally:
      `M + 1 ≤ 2 * T`. -/
theorem no_T_query_mixed_eqp_alg_solves_oracleSlice
    {R : Type} [LinearOrderedCommRing R] {N0 M D_work T : Nat}
    (hMN : M < N0) (A : MixedOracleQAlg N0 M D_work T R) (C_unit : R) (hC : C_unit ≠ 0)
    (hTrue : ∀ O : OracleSlice N0 M, O.a_bit = true → A.acceptProb O = C_unit)
    (hFalse : ∀ O : OracleSlice N0 M, O.a_bit = false → A.acceptProb O = 0) :
    M + 1 ≤ 2 * T := by
  by_cases hle : M + 1 ≤ 2 * T
  · exact hle
  · exfalso
    have h2TM : 2 * T ≤ M := by omega
    have h2TN : 2 * T ≤ N0 := by omega
    obtain ⟨terms, hdeg, _, _, hmatch⟩ :=
      mixed_quantum_alg_diff_expectation_is_poly_vanishing_at_N0 (Nat.le_of_lt hMN) A
    let D_nat := fallingNat N0 (2 * T) * fallingNat M (2 * T)
    have hD_pos : 0 < D_nat :=
      Nat.mul_pos (qco_fallingNat_pos_of_le h2TN) (qco_fallingNat_pos_of_le h2TM)
    have hC_scale : (natCast D_nat : R) * C_unit ≠ 0 :=
      LinearOrderedCommRing.mul_ne_zero (qco_natCast_ne_zero_of_pos hD_pos) hC
    have hexact : ∀ k, k ≤ M →
        evalUniPoly (diffPolyFromTerms N0 M terms) (natCast k) = natCast D_nat * C_unit := by
      intro k hkM
      have hk := hmatch k hkM
      have hsum_const : qcoListSum (allMatchings N0 M k) (fun m =>
          if h : IsMatchingInj m then
            A.acceptProb (oracleSliceOfMatching true m h) -
              A.acceptProb (oracleSliceOfMatching false m h)
          else 0) = natCast (numMatchings N0 M k) * C_unit := by
        rw [qcoListSum_congr (g := fun _ => C_unit) (fun m hm => by
          have hinj : IsMatchingInj m := (allMatchings_valid N0 M k m hm).1
          simp only [hinj, ↓reduceDIte]
          rw [hTrue (oracleSliceOfMatching true m hinj) rfl,
              hFalse (oracleSliceOfMatching false m hinj) rfl, sub_zero]),
          qcoListSum_const, allMatchings_length]
      rw [hsum_const] at hk
      have hsub : (natCast (numMatchings N0 M k) : R) *
          (evalUniPoly (diffPolyFromTerms N0 M terms) (natCast k) - natCast D_nat * C_unit) = 0 := by
        rw [mul_sub, hk]; poly_ring_r
      have hnum_ne : (natCast (numMatchings N0 M k) : R) ≠ 0 :=
        qco_natCast_ne_zero_of_pos (qco_numMatchings_pos_of_le (by omega) hkM)
      exact (sub_eq_zero_iff _ _).mp ((LinearOrderedCommRing.mul_eq_zero hsub).resolve_left hnum_ne)
    have hbound := eqp_oracle_terms_lower_bound N0 M T terms (natCast D_nat * C_unit)
      hC_scale hdeg hexact
    omega

/-- Alias for `no_T_query_mixed_eqp_alg_solves_oracleSlice`. -/
theorem no_T_query_mixed_quantum_alg_decides_oracle_slice
    {R : Type} [LinearOrderedCommRing R] {N0 M D_work T : Nat}
    (hMN : M < N0) (A : MixedOracleQAlg N0 M D_work T R) (C_unit : R) (hC : C_unit ≠ 0)
    (hTrue : ∀ O : OracleSlice N0 M, O.a_bit = true → A.acceptProb O = C_unit)
    (hFalse : ∀ O : OracleSlice N0 M, O.a_bit = false → A.acceptProb O = 0) :
    M + 1 ≤ 2 * T :=
  no_T_query_mixed_eqp_alg_solves_oracleSlice hMN A C_unit hC hTrue hFalse

end MonomialCountingAndLowerBound

/-! ### Part 2: `BFM+25` §4 Relativized `QCL^O ⊆ EQP^O` Equal-Halting-Time & Worst-Case Runtime -/

/-! #### Part 2A: Exact Kraus Scalar-Rigidity (Pure-State & Single-EPR Equivalence) -/

section KrausScalarRigidity

/-- Vectorization `vec(A) ∈ ℂ(R)^{D^2}` of a `D × D` complex matrix. -/
def cVecMat {D : Nat} {R : Type} (A : Mat D D (ComplexPair R)) :
    Fin (D * D) → ComplexPair R :=
  fun idx => A (splitIdx idx).1 (splitIdx idx).2

section KrausRigidityAlgebra

variable {R : Type} [CommRingOps R]

private theorem qco_conj_zero : conj (0 : ComplexPair R) = 0 := by
  ext <;> simp <;> poly_ring_r

private theorem qco_conj_one : conj (1 : ComplexPair R) = 1 := by
  ext <;> simp <;> poly_ring_r

theorem qco_cInner_add_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i + w i) = cInner u v + cInner u w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => left_distrib _ _ _)

theorem qco_cInner_sub_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i - w i) = cInner u v - cInner u w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun i => mul_sub _ _ _)

theorem qco_cInner_add_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i + v i) w = cInner u w + cInner v w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => by rw [conj_add, right_distrib])

theorem qco_cInner_sub_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i - v i) w = cInner u w - cInner v w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun i => by rw [conj_sub, sub_mul])

theorem qco_cInner_zero_right {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u (fun _ => 0) = 0 :=
  finSum_eq_zero (fun _ => mul_zero _)

theorem qco_cInner_zero_left {D : Nat} (v : Fin D → ComplexPair R) :
    cInner (fun _ => 0) v = 0 :=
  finSum_eq_zero (fun _ => by rw [qco_conj_zero, zero_mul])

theorem qco_cInner_finSum_right {D K : Nat} (u : Fin D → ComplexPair R)
    (v : Fin K → Fin D → ComplexPair R) :
    cInner u (fun i => finSum (fun k => v k i)) = finSum (fun k => cInner u (v k)) := by
  unfold cInner
  calc finSum (fun i => conj (u i) * finSum (fun k => v k i))
      = finSum (fun i => finSum (fun k => conj (u i) * v k i)) :=
          finSum_congr (fun i => (finSum_mul_left _ _).symm)
    _ = finSum (fun k => finSum (fun i => conj (u i) * v k i)) := finSum_comm _

theorem qco_cInner_stdKet_left {D : Nat} (k : Fin D) (v : Fin D → ComplexPair R) :
    cInner (stdKet k) v = v k := by
  unfold cInner stdKet
  rw [finSum_eq_single k (fun i hi => by simp [hi, qco_conj_zero, zero_mul])]
  simp [qco_conj_one, one_mul]

theorem qco_cInner_stdKet_right {D : Nat} (u : Fin D → ComplexPair R) (k : Fin D) :
    cInner u (stdKet k) = conj (u k) := by
  unfold cInner stdKet
  rw [finSum_eq_single k (fun i hi => by simp [hi, mul_zero])]
  simp [mul_one]

theorem qco_cMatVec_stdKet {D : Nat} (A : Mat D D (ComplexPair R)) (j : Fin D) :
    cMatVec A (stdKet j) = fun i => A i j := by
  funext i; unfold cMatVec stdKet
  rw [finSum_eq_single j (fun l hl => by simp [hl, mul_zero])]
  simp [mul_one]

theorem qco_cInner_cMatVec_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (u v : Fin D → ComplexPair R) :
    cInner (cMatVec U u) (cMatVec U v) = cInner u v := by
  have h1 : cInner (cMatVec U u) (cMatVec U v) = cInner (cMatVec (cAdjoint U) (cMatVec U u)) v := by
    have := cQuadForm_eq_adjoint_left (cMatVec U u) U v
    unfold cQuadForm at this
    exact this
  rw [h1, ← qco_cMatVec_mul, hU.1, qco_cMatVec_id]

theorem qco_cInner_vecKron {dS dC : Nat}
    (u1 u2 : Fin dS → ComplexPair R) (v1 v2 : Fin dC → ComplexPair R) :
    cInner (vecKron u1 v1) (vecKron u2 v2) = cInner u1 u2 * cInner v1 v2 := by
  unfold cInner
  rw [finSum_prod_encodePair]
  simp only [vecKron_encodePair, conj_mul]
  calc finSum (fun i => finSum (fun j => conj (u1 i) * conj (v1 j) * (u2 i * v2 j)))
      = finSum (fun i => (conj (u1 i) * u2 i) * finSum (fun j => conj (v1 j) * v2 j)) :=
          finSum_congr (fun i => by
            rw [← finSum_mul_left]
            exact finSum_congr (fun j => by poly_ring_r))
    _ = finSum (fun i => conj (u1 i) * u2 i) * finSum (fun j => conj (v1 j) * v2 j) :=
          finSum_mul_right _ _

theorem qco_cNormSq_vecKron {dS dC : Nat}
    (ψ : Fin dS → ComplexPair R) (τ : Fin dC → ComplexPair R) :
    cNormSq (vecKron ψ τ) = cNormSq ψ * cNormSq τ := by
  apply ofReal_injective
  rw [ofReal_mul, ← cInner_self_eq_ofReal_cNormSq, ← cInner_self_eq_ofReal_cNormSq,
      ← cInner_self_eq_ofReal_cNormSq, qco_cInner_vecKron]

theorem qco_cInner_cProjKetCP {D : Nat} (u w : Fin D → ComplexPair R) :
    cInner u (cMatVec (cProjKetCP w) u) = ofReal (normSq (cInner u w)) := by
  unfold cInner cMatVec cProjKetCP cOuterKetCP
  rw [← mul_conj]
  calc finSum (fun i => conj (u i) * finSum (fun j => (w i * conj (w j)) * u j))
      = finSum (fun i => (conj (u i) * w i) * finSum (fun j => conj (w j) * u j)) :=
          finSum_congr (fun i => by
            rw [← finSum_mul_left, ← finSum_mul_left]
            exact finSum_congr (fun j => by poly_ring_r))
    _ = finSum (fun i => conj (u i) * w i) * finSum (fun j => conj (w j) * u j) :=
          finSum_mul_right _ _
    _ = cInner u w * conj (cInner u w) := by
          rw [conj_cInner]; rfl

theorem qco_cInner_matFinSum_cProjKetCP {r D : Nat}
    (u : Fin D → ComplexPair R) (v : Fin r → Fin D → ComplexPair R) :
    cInner u (cMatVec (matFinSum (fun α => cProjKetCP (v α))) u) =
      ofReal (finSum (fun α => normSq (cInner u (v α)))) := by
  have hmv : cMatVec (matFinSum (fun α => cProjKetCP (v α))) u =
      fun i => finSum (fun α => cMatVec (cProjKetCP (v α)) u i) := by
    funext i; unfold cMatVec matFinSum
    calc finSum (fun j => finSum (fun α => cProjKetCP (v α) i j) * u j)
        = finSum (fun j => finSum (fun α => cProjKetCP (v α) i j * u j)) :=
            finSum_congr (fun j => (finSum_mul_right _ _).symm)
      _ = finSum (fun α => finSum (fun j => cProjKetCP (v α) i j * u j)) := finSum_comm _
  rw [hmv, qco_cInner_finSum_right, ofReal_finSum]
  exact finSum_congr (fun α => qco_cInner_cProjKetCP u (v α))

theorem qco_cInner_cVecMat_id {D : Nat} (A : Mat D D (ComplexPair R)) :
    cInner (cVecMat (matId D : Mat D D (ComplexPair R))) (cVecMat A) = matTrace A := by
  unfold cInner cVecMat matId matTrace
  rw [finSum_prod_encodePair]
  refine finSum_congr (fun i => ?_)
  simp only [splitIdx_encodePair]
  rw [finSum_eq_single i (fun j hj => by
    have hne : i ≠ j := fun h => hj h.symm
    simp [hne, qco_conj_zero, zero_mul])]
  simp [qco_conj_one, one_mul]

theorem qco_ofReal_natCast :
    ∀ n : Nat, ofReal (natCast n : R) = (natCast n : ComplexPair R)
  | 0 => rfl
  | n + 1 => by
      simp only [natCast_succ, ofReal_add, ofReal_one, qco_ofReal_natCast n]

theorem qco_matTrace_cProjKetCP {D : Nat} (v : Fin D → ComplexPair R) :
    matTrace (cProjKetCP v) = ofReal (cNormSq v) := by
  unfold matTrace cProjKetCP cOuterKetCP cNormSq
  rw [ofReal_finSum]
  exact finSum_congr (fun i => mul_conj (v i))

theorem qco_matTrace_matFinSum_cProjKetCP {r D : Nat} (v : Fin r → Fin D → ComplexPair R) :
    matTrace (matFinSum (fun α => cProjKetCP (v α))) = ofReal (finSum (fun α => cNormSq (v α))) := by
  rw [matTrace_matFinSum_bp, ofReal_finSum]
  exact finSum_congr (fun α => qco_matTrace_cProjKetCP (v α))

end KrausRigidityAlgebra

section KrausRigidityTheorems

variable {R : Type} [LinearOrderedCommRing R]

/-- **Exact Kraus Scalar-Rigidity from Pure-State Catalyst Restoration (`qcl_kraus_scalar_of_pure_restoration`)**:
    Over any `[LinearOrderedCommRing R]` (zero divisions, zero `Classical.choice`), if a finite
    Kraus family `K : Fin r → Mat D_c D_c (ComplexPair R)` (`0 < D_c`) restores every pure catalyst
    state (`∑_α |K_α τ⟩⟨K_α τ| = C_s · |τ⟩⟨τ|`), then every Kraus operator `K_α` is an exact scalar
    multiple of the identity `I_{D_c}`: `K_α = λ_α • I_{D_c}`. -/
theorem qcl_kraus_scalar_of_pure_restoration {r D_c : Nat} (hDc : 0 < D_c)
    (K : Fin r → Mat D_c D_c (ComplexPair R)) (C_s : R)
    (hPure : ∀ τ : Fin D_c → ComplexPair R,
      matFinSum (fun α => cProjKetCP (cMatVec (K α) τ)) =
        matScale (ofReal C_s) (cProjKetCP τ)) :
    ∀ α : Fin r, K α = matScale (K α ⟨0, hDc⟩ ⟨0, hDc⟩) (matId D_c) := by
  have horth : ∀ (u τ : Fin D_c → ComplexPair R),
      cInner u τ = 0 → ∀ α : Fin r, cInner u (cMatVec (K α) τ) = 0 := by
    intro u τ huτ
    have hq := congrArg (fun M => cInner u (cMatVec M u)) (hPure τ)
    have hscale : cMatVec (matScale (ofReal C_s) (cProjKetCP τ)) u =
        fun i => ofReal C_s * cMatVec (cProjKetCP τ) u i := by
      funext i; unfold cMatVec matScale; rw [← finSum_mul_left]
      exact finSum_congr (fun j => mul_assoc _ _ _)
    rw [qco_cInner_matFinSum_cProjKetCP, hscale, cInner_scale_right, qco_cInner_cProjKetCP,
      huτ, show normSq (0 : ComplexPair R) = 0 from (qco_normSq_eq_zero_iff 0).mpr rfl,
      ofReal_zero, mul_zero] at hq
    have hsum0 : cNormSq (fun α : Fin r => cInner u (cMatVec (K α) τ)) = 0 :=
      ofReal_injective hq
    exact (qco_cNormSq_eq_zero_iff _).mp hsum0
  have hoff : ∀ (α : Fin r) (k j : Fin D_c), k ≠ j → K α k j = 0 := by
    intro α k j hkj
    have huτ : cInner (stdKet k : Fin D_c → ComplexPair R) (stdKet j) = 0 := by
      rw [qco_cInner_stdKet_left]; unfold stdKet; simp [hkj]
    have h0 := horth (stdKet k) (stdKet j) huτ α
    rw [qco_cMatVec_stdKet, qco_cInner_stdKet_left] at h0
    exact h0
  have hdiag : ∀ (α : Fin r) (j k : Fin D_c), K α j j = K α k k := by
    intro α j k
    by_cases hjk : j = k
    · rw [hjk]
    · let τ : Fin D_c → ComplexPair R := fun i => stdKet j i + stdKet k i
      let u : Fin D_c → ComplexPair R := fun i => stdKet j i - stdKet k i
      have huτ : cInner u τ = 0 := by
        simp only [u, τ, qco_cInner_sub_left, qco_cInner_add_right, qco_cInner_stdKet_left]
        unfold stdKet
        have hkj : k ≠ j := Ne.symm hjk
        simp only [↓reduceIte, hjk, hkj]
        poly_ring_r
      have h0 := horth u τ huτ α
      simp only [u, τ, qco_cMatVec_add, qco_cMatVec_stdKet, qco_cInner_sub_left,
        qco_cInner_add_right, qco_cInner_stdKet_left] at h0
      rw [hoff α j k hjk, hoff α k j (Ne.symm hjk)] at h0
      have hdiff : K α j j - K α k k = 0 := by
        rw [← h0]; poly_ring_r
      exact (sub_eq_zero_iff _ _).mp hdiff
  intro α
  funext i j
  simp only [matScale, matId]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]; exact hdiag α i ⟨0, hDc⟩
  · simp only [hij, ↓reduceIte, mul_zero]; exact hoff α i j hij

/-- **Exact Kraus Scalar-Rigidity from Single-EPR Catalyst Restoration (`qcl_kraus_scalar_of_epr_restoration`)**:
    Restoring the single maximally entangled catalyst-reference state `|Ω⟩ = ∑_j |j⟩_C |j⟩_R`
    (`∑_α |vec(K_α)⟩⟨vec(K_α)| = C_s · |vec(I_{D_c})⟩⟨vec(I_{D_c})|`) ALSO forces every Kraus
    operator `K_α = λ_α • I_{D_c}` (and hence restores ALL pure and mixed catalyst states). -/
theorem qcl_kraus_scalar_of_epr_restoration {r D_c : Nat} (hDc : 0 < D_c)
    (K : Fin r → Mat D_c D_c (ComplexPair R)) (C_s : R)
    (hEPR : matFinSum (fun α => cProjKetCP (cVecMat (K α))) =
      matScale (ofReal C_s) (cProjKetCP (cVecMat (matId D_c)))) :
    ∀ α : Fin r, K α = matScale (K α ⟨0, hDc⟩ ⟨0, hDc⟩) (matId D_c) := by
  let idV : Fin (D_c * D_c) → ComplexPair R := cVecMat (matId D_c)
  have hid_norm : cInner idV idV = ofReal (natCast D_c) := by
    dsimp only [idV]
    rw [qco_cInner_cVecMat_id, matTrace_matId_bp, qco_ofReal_natCast]
  have hDc_ne : (ofReal (natCast D_c) : ComplexPair R) ≠ 0 := by
    intro h
    exact qco_natCast_ne_zero_of_pos hDc (ofReal_injective h)
  have hscal : ∀ α : Fin r, ∀ i j : Fin D_c,
      ofReal (natCast D_c) * K α i j = matTrace (K α) * matId D_c i j := by
    intro α
    let w : Fin (D_c * D_c) → ComplexPair R :=
      fun idx => ofReal (natCast D_c) * cVecMat (K α) idx - matTrace (K α) * idV idx
    have hid_w : cInner idV w = 0 := by
      dsimp only [w]
      rw [qco_cInner_sub_right, cInner_scale_right, cInner_scale_right, hid_norm]
      dsimp only [idV]
      rw [qco_cInner_cVecMat_id]
      poly_ring_r
    have hw_id : cInner w idV = 0 := by
      rw [← conj_cInner, hid_w]; exact qco_conj_zero
    have hq := congrArg (fun M => cInner w (cMatVec M w)) hEPR
    have hscale : cMatVec (matScale (ofReal C_s) (cProjKetCP idV)) w =
        fun idx => ofReal C_s * cMatVec (cProjKetCP idV) w idx := by
      funext idx; unfold cMatVec matScale; rw [← finSum_mul_left]
      exact finSum_congr (fun l => mul_assoc _ _ _)
    rw [qco_cInner_matFinSum_cProjKetCP, hscale, cInner_scale_right, qco_cInner_cProjKetCP,
      hw_id, show normSq (0 : ComplexPair R) = 0 from (qco_normSq_eq_zero_iff 0).mpr rfl,
      ofReal_zero, mul_zero] at hq
    have hall : ∀ β : Fin r, cInner w (cVecMat (K β)) = 0 :=
      (qco_cNormSq_eq_zero_iff _).mp (ofReal_injective hq)
    have hww : cInner w w = 0 := by
      dsimp only [w]
      rw [qco_cInner_sub_right, cInner_scale_right, cInner_scale_right, hall α, hw_id,
        mul_zero, mul_zero, sub_self]
    rw [cInner_self_eq_ofReal_cNormSq] at hww
    have hw0 : ∀ idx : Fin (D_c * D_c), w idx = 0 :=
      (qco_cNormSq_eq_zero_iff w).mp (ofReal_injective hww)
    intro i j
    have hij := hw0 (encodePair (i, j))
    dsimp only [w, idV, cVecMat] at hij
    simp only [splitIdx_encodePair] at hij
    exact (sub_eq_zero_iff _ _).mp hij
  intro α
  funext i j
  simp only [matScale, matId]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have h1 := hscal α i i
    have h2 := hscal α ⟨0, hDc⟩ ⟨0, hDc⟩
    simp only [matId, ↓reduceIte, mul_one] at h1 h2
    have hdiff : ofReal (natCast D_c) * (K α i i - K α ⟨0, hDc⟩ ⟨0, hDc⟩) = 0 := by
      rw [mul_sub, h1, h2, sub_self]
    exact (sub_eq_zero_iff _ _).mp ((qco_complex_mul_eq_zero hdiff).resolve_left hDc_ne)
  · simp only [hij, ↓reduceIte, mul_zero]
    have h1 := hscal α i j
    simp only [matId, hij, ↓reduceIte, mul_zero] at h1
    exact (qco_complex_mul_eq_zero h1).resolve_left hDc_ne

end KrausRigidityTheorems

end KrausScalarRigidity

/-! #### Part 2B: `StepwiseQCLMachine`, `BFM+25` Theorem 8 (Equal Halting Times), & Theorem 9 (`T ≤ D_s`) -/

section StepwiseQCLAndBFM25

/-- Clean-register subspace projector on `H_s ⊗ H_c` induced by a Boolean predicate `p : Fin D_s → Bool`. -/
def cleanMaskVec {D_s D_c : Nat} {R : Type} [Zero R]
    (p : Fin D_s → Bool) (v : Fin (D_s * D_c) → R) : Fin (D_s * D_c) → R :=
  fun idx => if p (splitIdx idx).1 then v idx else 0

/-- Matrix form of the clean-register projector `Π_p ⊗ I_c`. -/
def cleanMaskMat {D_s D_c : Nat} {R : Type} [Zero R] [One R]
    (p : Fin D_s → Bool) : Mat (D_s * D_c) (D_s * D_c) R :=
  fun i j => if i = j ∧ p (splitIdx i).1 = true then 1 else 0

/-- Step-by-step exact quantum catalytic machine on `H_s ⊗ H_c`:
    fixed initial clean state `s0`, time-homogeneous unitary step `U_step` on `H_s ⊗ H_c`,
    clean halting predicate `isHalt`, and clean accepting predicate `isAcc`. -/
structure StepwiseQCLMachine (D_s D_c : Nat) (R : Type) [CommRingOps R] where
  s0 : Fin D_s → ComplexPair R
  U_step : Mat (D_s * D_c) (D_s * D_c) (ComplexPair R)
  U_unitary : IsUnitaryMat U_step
  isHalt : Fin D_s → Bool
  isAcc : Fin D_s → Bool

section StepwiseBasic

variable {D_s D_c : Nat} {R : Type} [CommRingOps R]

theorem cleanMaskVec_encodePair (p : Fin D_s → Bool) (v : Fin (D_s * D_c) → ComplexPair R)
    (i : Fin D_s) (j : Fin D_c) :
    cleanMaskVec p v (encodePair (i, j)) = if p i then v (encodePair (i, j)) else 0 := by
  simp [cleanMaskVec]

theorem cleanMaskVec_eq_cMatVec (p : Fin D_s → Bool) (v : Fin (D_s * D_c) → ComplexPair R) :
    cleanMaskVec p v = cMatVec (cleanMaskMat p) v := by
  funext idx
  unfold cleanMaskVec cMatVec cleanMaskMat
  rw [finSum_eq_single idx (fun j hj => by
    have hne : idx ≠ j := Ne.symm hj
    simp [hne, zero_mul])]
  cases hp : p (splitIdx idx).1 <;> simp [one_mul, zero_mul]

theorem cleanMaskVec_zero (p : Fin D_s → Bool) :
    cleanMaskVec (D_s := D_s) (D_c := D_c) (R := ComplexPair R) p (fun _ => 0) = fun _ => 0 := by
  funext idx; unfold cleanMaskVec; cases p (splitIdx idx).1 <;> rfl

theorem cleanMaskVec_add (p : Fin D_s → Bool) (u v : Fin (D_s * D_c) → ComplexPair R) :
    cleanMaskVec p (fun idx => u idx + v idx) =
      fun idx => cleanMaskVec p u idx + cleanMaskVec p v idx := by
  funext idx; unfold cleanMaskVec; cases p (splitIdx idx).1 <;> simp [add_zero]

theorem cleanMaskVec_scale (p : Fin D_s → Bool) (α : ComplexPair R) (v : Fin (D_s * D_c) → ComplexPair R) :
    cleanMaskVec p (fun idx => α * v idx) = fun idx => α * cleanMaskVec p v idx := by
  funext idx; unfold cleanMaskVec; cases p (splitIdx idx).1 <;> simp [mul_zero]

theorem cInner_cleanMaskVec_split (p : Fin D_s → Bool) (u v : Fin (D_s * D_c) → ComplexPair R) :
    cInner u v =
      cInner (cleanMaskVec p u) (cleanMaskVec p v) +
      cInner (cleanMaskVec (fun i => !p i) u) (cleanMaskVec (fun i => !p i) v) := by
  unfold cInner cleanMaskVec
  rw [← finSum_add]
  apply finSum_congr
  intro idx
  cases hp : p (splitIdx idx).1
  · simp [hp, show conj (0 : ComplexPair R) = 0 from by ext <;> simp <;> poly_ring_r,
      zero_mul, zero_add]
  · simp [hp, show conj (0 : ComplexPair R) = 0 from by ext <;> simp <;> poly_ring_r,
      zero_mul, add_zero]

theorem cNormSq_cleanMaskVec_split (p : Fin D_s → Bool) (v : Fin (D_s * D_c) → ComplexPair R) :
    cNormSq v =
      cNormSq (cleanMaskVec p v) + cNormSq (cleanMaskVec (fun i => !p i) v) := by
  apply ofReal_injective
  rw [ofReal_add, ← cInner_self_eq_ofReal_cNormSq, ← cInner_self_eq_ofReal_cNormSq,
      ← cInner_self_eq_ofReal_cNormSq]
  exact cInner_cleanMaskVec_split p v v

/-- Non-halted (continuing) state vector after `t` transitions on initial catalyst `τ`. -/
def StepwiseQCLMachine.runState (M : StepwiseQCLMachine D_s D_c R) :
    Nat → (Fin D_c → ComplexPair R) → Fin (D_s * D_c) → ComplexPair R
  | 0, τ => cleanMaskVec (fun i => !M.isHalt i) (vecKron M.s0 τ)
  | t + 1, τ => cleanMaskVec (fun i => !M.isHalt i) (cMatVec M.U_step (M.runState t τ))

/-- Newly halted state vector at step `t` on initial catalyst `τ`. -/
def StepwiseQCLMachine.haltState (M : StepwiseQCLMachine D_s D_c R) :
    Nat → (Fin D_c → ComplexPair R) → Fin (D_s * D_c) → ComplexPair R
  | 0, τ => cleanMaskVec M.isHalt (vecKron M.s0 τ)
  | t + 1, τ => cleanMaskVec M.isHalt (cMatVec M.U_step (M.runState t τ))

/-- Single-step continuing contraction operator `A = (Π_run ⊗ I_c) U_step`. -/
def StepwiseQCLMachine.runOp (M : StepwiseQCLMachine D_s D_c R) :
    Mat (D_s * D_c) (D_s * D_c) (ComplexPair R) :=
  matMul (cleanMaskMat (fun i => !M.isHalt i)) M.U_step

theorem StepwiseQCLMachine.runState_succ_eq_runOp (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) :
    M.runState (t + 1) τ = cMatVec M.runOp (M.runState t τ) := by
  simp only [StepwiseQCLMachine.runState, StepwiseQCLMachine.runOp]
  rw [qco_cMatVec_mul, ← cleanMaskVec_eq_cMatVec]

theorem StepwiseQCLMachine.runState_add_eq_matPow (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) :
    ∀ k : Nat, M.runState (t + k) τ = cMatVec (matPow M.runOp k) (M.runState t τ)
  | 0 => by simp [matPow, qco_cMatVec_id]
  | k + 1 => by
      have hcomm : ∀ m : Nat, matMul M.runOp (matPow M.runOp m) = matPow M.runOp (m + 1) := by
        intro m
        induction m with
        | zero => simp [matPow, matMul_id_left, matMul_id_right]
        | succ m ih =>
            show matMul M.runOp (matMul (matPow M.runOp m) M.runOp) =
              matMul (matPow M.runOp (m + 1)) M.runOp
            rw [← matMul_assoc, ih]
      have h1 : t + (k + 1) = (t + k) + 1 := by omega
      rw [h1, M.runState_succ_eq_runOp, M.runState_add_eq_matPow t τ k, ← qco_cMatVec_mul, hcomm k]

theorem StepwiseQCLMachine.runState_linear_zero (M : StepwiseQCLMachine D_s D_c R) :
    ∀ t : Nat, M.runState t (fun _ => 0) = fun _ => 0
  | 0 => by
      funext idx
      simp only [StepwiseQCLMachine.runState, cleanMaskVec, vecKron, mul_zero]
      by_cases h : (!M.isHalt (splitIdx idx).1) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
  | t + 1 => by
      rw [M.runState_succ_eq_runOp, M.runState_linear_zero t, qco_cMatVec_zero]

theorem StepwiseQCLMachine.runState_linear_add (M : StepwiseQCLMachine D_s D_c R)
    (τ1 τ2 : Fin D_c → ComplexPair R) :
    ∀ t : Nat, M.runState t (fun j => τ1 j + τ2 j) =
      fun idx => M.runState t τ1 idx + M.runState t τ2 idx
  | 0 => by
      funext idx
      simp only [StepwiseQCLMachine.runState, cleanMaskVec, vecKron, left_distrib]
      by_cases h : (!M.isHalt (splitIdx idx).1) = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero]
  | t + 1 => by
      rw [M.runState_succ_eq_runOp, M.runState_succ_eq_runOp, M.runState_succ_eq_runOp,
        M.runState_linear_add τ1 τ2 t, qco_cMatVec_add]

theorem StepwiseQCLMachine.runState_linear_scale (M : StepwiseQCLMachine D_s D_c R)
    (α : ComplexPair R) (τ : Fin D_c → ComplexPair R) :
    ∀ t : Nat, M.runState t (fun j => α * τ j) = fun idx => α * M.runState t τ idx
  | 0 => by
      funext idx
      simp only [StepwiseQCLMachine.runState, cleanMaskVec, vecKron]
      by_cases h : (!M.isHalt (splitIdx idx).1) = true
      · simp only [h, ↓reduceIte]; poly_ring_r
      · simp only [h, Bool.false_eq_true, ↓reduceIte, mul_zero]
  | t + 1 => by
      rw [M.runState_succ_eq_runOp, M.runState_succ_eq_runOp,
        M.runState_linear_scale α τ t, qco_cMatVec_scale]

theorem StepwiseQCLMachine.haltState_linear_zero (M : StepwiseQCLMachine D_s D_c R) (t : Nat) :
    M.haltState t (fun _ => 0) = fun _ => 0 := by
  cases t with
  | zero =>
      funext idx
      simp only [StepwiseQCLMachine.haltState, cleanMaskVec, vecKron, mul_zero]
      cases M.isHalt (splitIdx idx).1 <;> rfl
  | succ t =>
      simp only [StepwiseQCLMachine.haltState, M.runState_linear_zero t,
        qco_cMatVec_zero, cleanMaskVec_zero]

theorem StepwiseQCLMachine.haltState_linear_add (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ1 τ2 : Fin D_c → ComplexPair R) :
    M.haltState t (fun j => τ1 j + τ2 j) =
      fun idx => M.haltState t τ1 idx + M.haltState t τ2 idx := by
  cases t with
  | zero =>
      funext idx
      simp only [StepwiseQCLMachine.haltState, cleanMaskVec, vecKron, left_distrib]
      cases M.isHalt (splitIdx idx).1 <;> simp [add_zero]
  | succ t =>
      simp only [StepwiseQCLMachine.haltState, M.runState_linear_add τ1 τ2 t,
        qco_cMatVec_add, cleanMaskVec_add]

theorem StepwiseQCLMachine.haltState_linear_scale (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (α : ComplexPair R) (τ : Fin D_c → ComplexPair R) :
    M.haltState t (fun j => α * τ j) = fun idx => α * M.haltState t τ idx := by
  cases t with
  | zero =>
      funext idx
      simp only [StepwiseQCLMachine.haltState, cleanMaskVec, vecKron]
      cases M.isHalt (splitIdx idx).1
      · simp [mul_zero]
      · simp only [↓reduceIte]; poly_ring_r
  | succ t =>
      simp only [StepwiseQCLMachine.haltState, M.runState_linear_scale α τ t,
        qco_cMatVec_scale, cleanMaskVec_scale]

/-- Linearity expansion of any vector `τ = ∑_j τ_j |j⟩` through `haltState`. -/
private theorem qco_linear_expand_fin {D : Nat} (F : (Fin D_c → ComplexPair R) → Fin D → ComplexPair R)
    (h0 : F (fun _ => 0) = fun _ => 0)
    (hadd : ∀ u v, F (fun j => u j + v j) = fun idx => F u idx + F v idx)
    (hscale : ∀ α u, F (fun j => α * u j) = fun idx => α * F u idx)
    (τ : Fin D_c → ComplexPair R) (idx : Fin D) :
    F τ idx = finSum (fun j : Fin D_c => F (stdKet j) idx * τ j) := by
  have haux : ∀ (n : Nat) (hn : n ≤ D_c) (w : Fin D_c → ComplexPair R),
      (∀ j : Fin D_c, n ≤ j.val → w j = 0) →
      F w idx = finSum (fun j : Fin n => F (stdKet ⟨j.val, by omega⟩) idx * w ⟨j.val, by omega⟩) := by
    intro n
    induction n with
    | zero =>
        intro _ w hw
        have hw0 : w = fun _ => 0 := funext (fun j => hw j (Nat.zero_le _))
        rw [hw0, h0]; rfl
    | succ n ih =>
        intro hn w hw
        let k : Fin D_c := ⟨n, hn⟩
        let wPrev : Fin D_c → ComplexPair R := fun j => if j = k then 0 else w j
        let wLast : Fin D_c → ComplexPair R := fun j => w k * stdKet k j
        have hw_eq : w = fun j => wPrev j + wLast j := by
          funext j
          dsimp only [wPrev, wLast, stdKet]
          by_cases hjk : j = k
          · subst hjk; simp [mul_one, zero_add]
          · simp [hjk, mul_zero, add_zero]
        have hwPrev_zero : ∀ j : Fin D_c, n ≤ j.val → wPrev j = 0 := by
          intro j hj
          dsimp only [wPrev]
          by_cases hjk : j = k
          · simp [hjk]
          · have hgt : n + 1 ≤ j.val := by
              have : j.val ≠ n := fun hv => hjk (Fin.ext hv)
              omega
            simp only [hjk, ↓reduceIte]
            exact hw j hgt
        have hlast : F wLast idx = w k * F (stdKet k) idx := congrFun (hscale (w k) (stdKet k)) idx
        rw [hw_eq, congrFun (hadd wPrev wLast) idx, ih (Nat.le_of_succ_le hn) wPrev hwPrev_zero, hlast]
        simp only [finSum]
        congr 1
        · apply finSum_congr; intro j
          have hne : (⟨j.val, by omega⟩ : Fin D_c) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp only [k] at this; omega
          simp [wPrev, wLast, stdKet, hne, mul_zero, add_zero]
        · have hk_eq : (⟨(Fin.last n).val, by omega⟩ : Fin D_c) = k := Fin.ext rfl
          rw [hk_eq]
          simp only [wPrev, wLast, stdKet, ↓reduceIte, mul_one, zero_add]
          exact mul_comm _ _
  have htop := haux D_c (Nat.le_refl D_c) τ (fun j hj => absurd j.isLt (Nat.not_lt_of_ge hj))
  exact htop

/-- Step-`t`, clean-outcome-`i` Kraus operator `K_{t, i} : H_c → H_c` extracted from `M.haltState`. -/
def StepwiseQCLMachine.haltKraus (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (i : Fin D_s) : Mat D_c D_c (ComplexPair R) :=
  fun j' j => M.haltState t (stdKet j) (encodePair (i, j'))

theorem StepwiseQCLMachine.haltState_eq_haltKraus (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) (i : Fin D_s) (j' : Fin D_c) :
    M.haltState t τ (encodePair (i, j')) = cMatVec (M.haltKraus t i) τ j' := by
  rw [qco_linear_expand_fin (M.haltState t) (M.haltState_linear_zero t)
    (M.haltState_linear_add t) (M.haltState_linear_scale t) τ (encodePair (i, j'))]
  rfl

/-- Exact norm-squared conservation law at every step `t`:
    `‖runState t τ‖² + ∑_{r ≤ t} ‖haltState r τ‖² = ‖s0 ⊗ τ‖²`. -/
theorem stepwise_norm_conservation (M : StepwiseQCLMachine D_s D_c R)
    (τ : Fin D_c → ComplexPair R) :
    ∀ t : Nat,
      cNormSq (M.runState t τ) +
        finSum (fun r : Fin (t + 1) => cNormSq (M.haltState r.val τ)) =
      cNormSq (vecKron M.s0 τ)
  | 0 => by
      simp only [finSum, zero_add]
      rw [add_comm]
      exact (cNormSq_cleanMaskVec_split M.isHalt (vecKron M.s0 τ)).symm
  | t + 1 => by
      have ih := stepwise_norm_conservation M τ t
      have hsplit := cNormSq_cleanMaskVec_split M.isHalt (cMatVec M.U_step (M.runState t τ))
      rw [cNormSq_cMatVec_of_unitary M.U_unitary] at hsplit
      simp only [finSum]
      show cNormSq (M.runState (t + 1) τ) +
          (finSum (fun r : Fin (t + 1) => cNormSq (M.haltState r.val τ)) +
            cNormSq (M.haltState (t + 1) τ)) = cNormSq (vecKron M.s0 τ)
      rw [← ih, hsplit]
      show cNormSq (M.runState (t + 1) τ) +
          (finSum (fun r : Fin (t + 1) => cNormSq (M.haltState r.val τ)) +
            cNormSq (M.haltState (t + 1) τ)) =
        (cNormSq (M.haltState (t + 1) τ) + cNormSq (M.runState (t + 1) τ)) +
          finSum (fun r : Fin (t + 1) => cNormSq (M.haltState r.val τ))
      poly_ring_r

/-- Pure-catalyst halting probability at step `t`. -/
def StepwiseQCLMachine.stepHaltProb (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) : R :=
  cNormSq (M.haltState t τ)

/-- Mixed-catalyst halting probability at step `t`: `∑_i Tr(K_{t, i} ρ K_{t, i}†)`. -/
def StepwiseQCLMachine.stepHaltProbMixed (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (ρ : Mat D_c D_c (ComplexPair R)) : ComplexPair R :=
  finSum (fun i : Fin D_s =>
    matTrace (matMul (matMul (M.haltKraus t i) ρ) (cAdjoint (M.haltKraus t i))))

/-- Acceptance probability contributed by paths halting at step `t`. -/
def StepwiseQCLMachine.stepAccProb (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) : R :=
  cNormSq (cleanMaskVec M.isAcc (M.haltState t τ))

/-- Total acceptance probability accumulated through step `T_bound`. -/
def StepwiseQCLMachine.totalAccProb (M : StepwiseQCLMachine D_s D_c R)
    (T_bound : Nat) (τ : Fin D_c → ComplexPair R) : R :=
  finSum (fun r : Fin (T_bound + 1) => M.stepAccProb r.val τ)

/-- Exact pure-state catalyst restoration by step `T_bound`. -/
def StepwiseQCLMachine.RestoresCatalystPure (M : StepwiseQCLMachine D_s D_c R)
    (T_bound : Nat) : Prop :=
  ∀ τ : Fin D_c → ComplexPair R,
    matFinSum (fun ti : Fin ((T_bound + 1) * D_s) =>
      cProjKetCP (cMatVec (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2) τ)) =
      matScale (ofReal (cNormSq M.s0)) (cProjKetCP τ)

/-- Exact single-EPR catalyst restoration by step `T_bound`. -/
def StepwiseQCLMachine.RestoresCatalystEPR (M : StepwiseQCLMachine D_s D_c R)
    (T_bound : Nat) : Prop :=
  matFinSum (fun ti : Fin ((T_bound + 1) * D_s) =>
    cProjKetCP (cVecMat (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2))) =
    matScale (ofReal (cNormSq M.s0)) (cProjKetCP (cVecMat (matId D_c)))

/-- Extracted clean halting amplitude vector at step `t` (independent of catalyst under restoration). -/
def StepwiseQCLMachine.cleanHaltVec (M : StepwiseQCLMachine D_s D_c R)
    (hDc : 0 < D_c) (t : Nat) : Fin D_s → ComplexPair R :=
  fun i => M.haltKraus t i ⟨0, hDc⟩ ⟨0, hDc⟩

theorem StepwiseQCLMachine.cNormSq_haltState_eq_sum_kraus (M : StepwiseQCLMachine D_s D_c R)
    (t : Nat) (τ : Fin D_c → ComplexPair R) :
    cNormSq (M.haltState t τ) = finSum (fun i : Fin D_s => cNormSq (cMatVec (M.haltKraus t i) τ)) := by
  unfold cNormSq
  rw [finSum_prod_encodePair]
  exact finSum_congr (fun i => finSum_congr (fun j' => by rw [M.haltState_eq_haltKraus]))

end StepwiseBasic

section BFM25Theorems

variable {D_s D_c : Nat} {R : Type} [LinearOrderedCommRing R]

private theorem qco_cMatVec_matScale_id {D : Nat} {R : Type} [CommRingOps R]
    (α : ComplexPair R) (τ : Fin D → ComplexPair R) :
    cMatVec (matScale α (matId D)) τ = fun j => α * τ j := by
  funext j
  unfold cMatVec matScale
  rw [finSum_congr (g := fun l => α * (matId D j l * τ l)) (fun l => mul_assoc _ _ _),
      finSum_mul_left]
  exact congrArg (α * ·) (congrFun (qco_cMatVec_id τ) j)

/-- Single-EPR restoration implies exact scalar Kraus factorization AND pure-state restoration. -/
theorem StepwiseQCLMachine.restoresPure_of_restoresEPR
    (M : StepwiseQCLMachine D_s D_c R) (hDc : 0 < D_c) (T_bound : Nat)
    (hEPR : M.RestoresCatalystEPR T_bound) :
    M.RestoresCatalystPure T_bound := by
  have hsc := qcl_kraus_scalar_of_epr_restoration hDc
    (fun ti : Fin ((T_bound + 1) * D_s) => M.haltKraus (splitIdx ti).1.val (splitIdx ti).2)
    (cNormSq M.s0) hEPR
  have htr := congrArg matTrace hEPR
  rw [qco_matTrace_matFinSum_cProjKetCP, matTrace_scale_bp, qco_matTrace_cProjKetCP] at htr
  have hid_c : cNormSq (cVecMat (matId D_c : Mat D_c D_c (ComplexPair R))) = natCast D_c := by
    apply ofReal_injective
    rw [← cInner_self_eq_ofReal_cNormSq, qco_cInner_cVecMat_id, matTrace_matId_bp, qco_ofReal_natCast]
  have hlam_norm : ∀ ti : Fin ((T_bound + 1) * D_s),
      cNormSq (cVecMat (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2)) =
        normSq (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩) * natCast D_c := by
    intro ti
    let α := M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩
    calc cNormSq (cVecMat (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2))
        = cNormSq (cVecMat (matScale α (matId D_c))) :=
            congrArg (fun X => cNormSq (cVecMat X)) (hsc ti)
      _ = cNormSq (fun idx => α * cVecMat (matId D_c) idx) := rfl
      _ = normSq α * natCast D_c := by rw [cNormSq_scale, hid_c]
  rw [finSum_congr hlam_norm, finSum_mul_right, hid_c, ← ofReal_mul] at htr
  have hsum_eq : finSum (fun ti : Fin ((T_bound + 1) * D_s) =>
      normSq (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩)) = cNormSq M.s0 := by
    have h1 := ofReal_injective htr
    have hsub : (finSum (fun ti : Fin ((T_bound + 1) * D_s) =>
        normSq (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩)) - cNormSq M.s0) *
        natCast D_c = 0 := by
      rw [sub_mul, h1, mul_comm, sub_self]
    exact (sub_eq_zero_iff _ _).mp
      ((LinearOrderedCommRing.mul_eq_zero hsub).resolve_right (qco_natCast_ne_zero_of_pos hDc))
  intro τ
  funext j1 j2
  simp only [matFinSum, matScale]
  have hterm : ∀ ti : Fin ((T_bound + 1) * D_s),
      cProjKetCP (cMatVec (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2) τ) j1 j2 =
        ofReal (normSq (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩)) *
          cProjKetCP τ j1 j2 := by
    intro ti
    let α := M.haltKraus (splitIdx ti).1.val (splitIdx ti).2 ⟨0, hDc⟩ ⟨0, hDc⟩
    have hmv : cMatVec (M.haltKraus (splitIdx ti).1.val (splitIdx ti).2) τ = fun j => α * τ j := by
      rw [hsc ti, qco_cMatVec_matScale_id]
    rw [hmv]
    simp only [cProjKetCP, cOuterKetCP, conj_mul, ← mul_conj]
    poly_ring_r
  rw [finSum_congr hterm, finSum_mul_right, ← ofReal_finSum, hsum_eq]

/-- **BFM+25 Theorem 8 (`qcl_step_halt_prob_catalyst_independent`)**:
    For any exact quantum catalytic machine `M : StepwiseQCLMachine D_s D_c R` (`0 < D_c`)
    restoring the catalyst by step `T_bound`:
    1. Every halting Kraus operator is scalar: `K_{t, i} = λ_{t, i} • I_{D_c}` for all `t ≤ T_bound`.
    2. Every halting state factors cleanly as `haltState t τ = cleanHaltVec t ⊗ τ` (independent of `τ`).
    3. The mixed-state halting-time distribution `stepHaltProbMixed t ρ = |cleanHaltVec t|² · Tr(ρ)` is
       **strictly independent of `ρ`** for all unit-trace catalyst states `ρ`.
    4. The pure-state halting probability `stepHaltProb t τ` and acceptance probability `stepAccProb t τ`
       are strictly independent of normalized `τ` (`cNormSq τ = 1`).
    5. The machine halts completely by step `T_bound`: `runState T_bound τ = 0` for all `τ`. -/
theorem qcl_step_halt_prob_catalyst_independent
    (M : StepwiseQCLMachine D_s D_c R) (hDc : 0 < D_c) (T_bound : Nat)
    (hRest : M.RestoresCatalystPure T_bound) :
    (∀ (t : Nat), t ≤ T_bound → ∀ i : Fin D_s,
      M.haltKraus t i = matScale (M.cleanHaltVec hDc t i) (matId D_c)) ∧
    (∀ (t : Nat), t ≤ T_bound → ∀ τ : Fin D_c → ComplexPair R,
      M.haltState t τ = vecKron (M.cleanHaltVec hDc t) τ) ∧
    (∀ (t : Nat), t ≤ T_bound → ∀ ρ : Mat D_c D_c (ComplexPair R),
      M.stepHaltProbMixed t ρ = ofReal (cNormSq (M.cleanHaltVec hDc t)) * matTrace ρ) ∧
    (∀ (t : Nat), t ≤ T_bound → ∀ τ : Fin D_c → ComplexPair R,
      M.stepHaltProb t τ = cNormSq (M.cleanHaltVec hDc t) * cNormSq τ) ∧
    (∀ τ : Fin D_c → ComplexPair R, M.runState T_bound τ = fun _ => 0) := by
  have hsc := qcl_kraus_scalar_of_pure_restoration hDc
    (fun ti : Fin ((T_bound + 1) * D_s) => M.haltKraus (splitIdx ti).1.val (splitIdx ti).2)
    (cNormSq M.s0) hRest
  have h1 : ∀ (t : Nat), t ≤ T_bound → ∀ i : Fin D_s,
      M.haltKraus t i = matScale (M.cleanHaltVec hDc t i) (matId D_c) := by
    intro t ht i
    have hti := hsc (encodePair (⟨t, Nat.lt_succ_of_le ht⟩, i))
    simpa [StepwiseQCLMachine.cleanHaltVec] using hti
  have h2 : ∀ (t : Nat), t ≤ T_bound → ∀ τ : Fin D_c → ComplexPair R,
      M.haltState t τ = vecKron (M.cleanHaltVec hDc t) τ := by
    intro t ht τ
    apply vec_prod_ext; intro i j'
    rw [M.haltState_eq_haltKraus, h1 t ht i, vecKron_encodePair, qco_cMatVec_matScale_id]
  have h3 : ∀ (t : Nat), t ≤ T_bound → ∀ ρ : Mat D_c D_c (ComplexPair R),
      M.stepHaltProbMixed t ρ = ofReal (cNormSq (M.cleanHaltVec hDc t)) * matTrace ρ := by
    intro t ht ρ
    unfold StepwiseQCLMachine.stepHaltProbMixed cNormSq
    rw [ofReal_finSum, ← finSum_mul_right]
    apply finSum_congr; intro i
    rw [h1 t ht i, cAdjoint_matScale_cp, cAdjoint_matId_cp,
      matMul_scale_left, matMul_scale_right, matMul_id_left, matMul_id_right,
      matTrace_scale_bp, matTrace_scale_bp, ← mul_assoc, mul_comm (conj _), mul_conj]
  have h4 : ∀ (t : Nat), t ≤ T_bound → ∀ τ : Fin D_c → ComplexPair R,
      M.stepHaltProb t τ = cNormSq (M.cleanHaltVec hDc t) * cNormSq τ := by
    intro t ht τ
    unfold StepwiseQCLMachine.stepHaltProb
    rw [h2 t ht τ, qco_cNormSq_vecKron]
  have h5 : ∀ τ : Fin D_c → ComplexPair R, M.runState T_bound τ = fun _ => 0 := by
    intro τ
    have htr := congrArg matTrace (hRest τ)
    rw [qco_matTrace_matFinSum_cProjKetCP, matTrace_scale_bp, qco_matTrace_cProjKetCP,
      ← ofReal_mul] at htr
    have hsum : finSum (fun r : Fin (T_bound + 1) => cNormSq (M.haltState r.val τ)) =
        cNormSq (vecKron M.s0 τ) := by
      have h1' := ofReal_injective htr
      rw [finSum_prod_encodePair] at h1'
      rw [qco_cNormSq_vecKron, ← h1']
      apply finSum_congr; intro r
      rw [M.cNormSq_haltState_eq_sum_kraus]
      exact finSum_congr (fun i => by simp)
    have hcons := stepwise_norm_conservation M τ T_bound
    rw [hsum] at hcons
    have hr0 : cNormSq (M.runState T_bound τ) = 0 := by
      have hsub : cNormSq (M.runState T_bound τ) + cNormSq (vecKron M.s0 τ) -
          cNormSq (vecKron M.s0 τ) = 0 := by rw [hcons, sub_self]
      rwa [add_sub_cancel] at hsub
    exact funext ((qco_cNormSq_eq_zero_iff _).mp hr0)
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact survival probability after step `t`: `p_run(t) = ‖s0‖² - ∑_{r ≤ t} ‖cleanHaltVec r‖²`. -/
def StepwiseQCLMachine.survProb (M : StepwiseQCLMachine D_s D_c R)
    (hDc : 0 < D_c) (t : Nat) : R :=
  cNormSq M.s0 - finSum (fun r : Fin (t + 1) => cNormSq (M.cleanHaltVec hDc r.val))

/-- Exact catalyst-basis orthogonality of running states at every step `t ≤ T_bound`:
    `⟨runState t |j⟩ | runState t |k⟩⟩ = δ_{j, k} · survProb t`. -/
theorem StepwiseQCLMachine.runState_catalyst_orth
    (M : StepwiseQCLMachine D_s D_c R) (hDc : 0 < D_c) (T_bound : Nat)
    (hRest : M.RestoresCatalystPure T_bound) :
    ∀ (t : Nat), t ≤ T_bound → ∀ j k : Fin D_c,
      cInner (M.runState t (stdKet j)) (M.runState t (stdKet k)) =
        if j = k then ofReal (M.survProb hDc t) else 0 := by
  have hT8 := qcl_step_halt_prob_catalyst_independent M hDc T_bound hRest
  have hstd_inner : ∀ j k : Fin D_c,
      cInner (stdKet j : Fin D_c → ComplexPair R) (stdKet k) = if j = k then 1 else 0 := by
    intro j k
    rw [qco_cInner_stdKet_left]; unfold stdKet
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  intro t
  induction t with
  | zero =>
      intro ht j k
      have hsp := cInner_cleanMaskVec_split M.isHalt (vecKron M.s0 (stdKet j)) (vecKron M.s0 (stdKet k))
      change cInner (vecKron M.s0 (stdKet j)) (vecKron M.s0 (stdKet k)) =
        cInner (M.haltState 0 (stdKet j)) (M.haltState 0 (stdKet k)) +
        cInner (M.runState 0 (stdKet j)) (M.runState 0 (stdKet k)) at hsp
      rw [hT8.2.1 0 ht (stdKet j), hT8.2.1 0 ht (stdKet k),
        qco_cInner_vecKron, qco_cInner_vecKron,
        cInner_self_eq_ofReal_cNormSq, cInner_self_eq_ofReal_cNormSq, hstd_inner j k] at hsp
      have hsurv : M.survProb hDc 0 = cNormSq M.s0 - cNormSq (M.cleanHaltVec hDc 0) := by
        unfold StepwiseQCLMachine.survProb; simp [finSum, zero_add]
      rw [hsurv]
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, mul_one] at hsp ⊢
        rw [ofReal_sub]
        have := congrArg (fun z => z - ofReal (cNormSq (M.cleanHaltVec hDc 0))) hsp
        rw [add_comm, add_sub_cancel] at this
        exact this.symm
      · simp only [hjk, ↓reduceIte, mul_zero, zero_add] at hsp ⊢
        exact hsp.symm
  | succ t ih =>
      intro ht j k
      have hih := ih (Nat.le_of_succ_le ht) j k
      have hsp := cInner_cleanMaskVec_split M.isHalt
        (cMatVec M.U_step (M.runState t (stdKet j)))
        (cMatVec M.U_step (M.runState t (stdKet k)))
      rw [qco_cInner_cMatVec_unitary M.U_unitary] at hsp
      change cInner (M.runState t (stdKet j)) (M.runState t (stdKet k)) =
        cInner (M.haltState (t + 1) (stdKet j)) (M.haltState (t + 1) (stdKet k)) +
        cInner (M.runState (t + 1) (stdKet j)) (M.runState (t + 1) (stdKet k)) at hsp
      rw [hih, hT8.2.1 (t + 1) ht (stdKet j), hT8.2.1 (t + 1) ht (stdKet k),
        qco_cInner_vecKron, cInner_self_eq_ofReal_cNormSq, hstd_inner j k] at hsp
      have hsurv : M.survProb hDc (t + 1) = M.survProb hDc t - cNormSq (M.cleanHaltVec hDc (t + 1)) := by
        unfold StepwiseQCLMachine.survProb
        rw [finSum]
        simp only [Fin.val_last, Fin.val_castSucc]
        poly_ring_r
      rw [hsurv]
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, mul_one] at hsp ⊢
        rw [ofReal_sub]
        have := congrArg (fun z => z - ofReal (cNormSq (M.cleanHaltVec hDc (t + 1)))) hsp
        rw [add_comm, add_sub_cancel] at this
        exact this.symm
      · simp only [hjk, ↓reduceIte, mul_zero, zero_add] at hsp ⊢
        exact hsp.symm

/-- Constructive `Classical.choice`-free first-zero locator on `Nat → R`. -/
private theorem qco_first_zero_nat (f : Nat → R) :
    ∀ T : Nat, f T = 0 → f 0 = 0 ∨ ∃ t < T, f t ≠ 0 ∧ f (t + 1) = 0
  | 0, h => Or.inl h
  | T + 1, h => by
      rcases lt_trichotomy (f T) 0 with hlt | heq | hgt
      · exact Or.inr ⟨T, Nat.lt_succ_self T, ne_of_lt hlt, h⟩
      · rcases qco_first_zero_nat f T heq with h0 | ⟨t, ht, hne, hz⟩
        · exact Or.inl h0
        · exact Or.inr ⟨t, Nat.lt_succ_of_lt ht, hne, hz⟩
      · exact Or.inr ⟨T, Nat.lt_succ_self T, (ne_of_lt hgt).symm, h⟩

/-- Constructive `Classical.choice`-free smallest nonzero row index in a `T × D_c` complex array. -/
private theorem qco_exists_min_nonzero_time {T D_c : Nat}
    (c : Fin T → Fin D_c → ComplexPair R)
    (hex : ∃ (t : Fin T) (j : Fin D_c), c t j ≠ 0) :
    ∃ t0 : Fin T, (∃ j : Fin D_c, c t0 j ≠ 0) ∧
      ∀ (t : Fin T), t.val < t0.val → ∀ j : Fin D_c, c t j = 0 := by
  induction T with
  | zero => rcases hex with ⟨t, _⟩; exact Fin.elim0 t
  | succ T ih =>
      rcases (show (∀ (t : Fin T) (j : Fin D_c), c t.castSucc j = 0) ∨
          (∃ (t : Fin T) (j : Fin D_c), c t.castSucc j ≠ 0) by
        rcases qco_forall_eq_zero_or_exists_ne_zero_complex
            (fun idx : Fin (T * D_c) => c (splitIdx idx).1.castSucc (splitIdx idx).2) with
          hall | ⟨idx, hne⟩
        · left; intro t j; have := hall (encodePair (t, j)); simpa using this
        · right; exact ⟨(splitIdx idx).1, (splitIdx idx).2, hne⟩) with hpre | hex_pre
      · rcases hex with ⟨t, j, hne⟩
        refine ⟨Fin.last T, ?_, fun t' ht' j' => ?_⟩
        · revert hne
          refine Fin.lastCases (fun hne => ⟨j, hne⟩) (fun t' hne => absurd (hpre t' j) hne) t
        · have htlt : t'.val < T := ht'
          have hEq : t' = (⟨t'.val, htlt⟩ : Fin T).castSucc := Fin.ext rfl
          rw [hEq]; exact hpre ⟨t'.val, htlt⟩ j'
      · obtain ⟨t0, ht0_ne, ht0_min⟩ := ih (fun t j => c t.castSucc j) hex_pre
        refine ⟨t0.castSucc, ht0_ne, fun t' ht' j' => ?_⟩
        have htlt : t'.val < T := Nat.lt_trans ht' t0.isLt
        have hEq : t' = (⟨t'.val, htlt⟩ : Fin T).castSucc := Fin.ext rfl
        rw [hEq]; exact ht0_min ⟨t'.val, htlt⟩ ht' j'

/-- **BFM+25 Theorem 9 (`qcl_worst_case_runtime_le_clean_dim`)**:
    For any exact quantum catalytic machine `M : StepwiseQCLMachine D_s D_c R` (`0 < D_c`)
    restoring the catalyst in any finite time `T_bound` (even `T_bound = 2^{D_c}`), the
    exact halting time `t*` satisfies **`t* ≤ D_s`**, hence:
    1. `∀ t ≥ D_s, ∀ τ, M.runState t τ = 0` (universal worst-case halting by step `D_s`),
    2. `∀ t > D_s, ∀ τ, M.haltState t τ = 0`,
    3. `∀ τ, M.totalAccProb T_bound τ = M.totalAccProb D_s τ` (independent of `T_bound`). -/
theorem qcl_worst_case_runtime_le_clean_dim
    (M : StepwiseQCLMachine D_s D_c R) (hDc : 0 < D_c) (T_bound : Nat)
    (hRest : M.RestoresCatalystPure T_bound) :
    (∀ t : Nat, D_s ≤ t → ∀ τ : Fin D_c → ComplexPair R, M.runState t τ = fun _ => 0) ∧
    (∀ t : Nat, D_s < t → ∀ τ : Fin D_c → ComplexPair R, M.haltState t τ = fun _ => 0) ∧
    (∀ τ : Fin D_c → ComplexPair R, M.totalAccProb T_bound τ = M.totalAccProb D_s τ) := by
  have hT8 := qcl_step_halt_prob_catalyst_independent M hDc T_bound hRest
  have horth := M.runState_catalyst_orth hDc T_bound hRest
  let j0 : Fin D_c := ⟨0, hDc⟩
  -- `survProb T_bound = 0` since `runState T_bound (stdKet j0) = 0`
  have hsurvT : M.survProb hDc T_bound = 0 := by
    have h0 := horth T_bound (Nat.le_refl T_bound) j0 j0
    rw [hT8.2.2.2.2 (stdKet j0), qco_cInner_zero_left] at h0
    simp only [↓reduceIte] at h0
    exact (ofReal_injective h0).symm
  -- Helper: once `runState t0 (stdKet j) = 0` for all `j`, `runState t τ = 0` for all `t ≥ t0` and `τ`.
  have hzero_after : ∀ t0 : Nat,
      (∀ j : Fin D_c, M.runState t0 (stdKet j) = fun _ => 0) →
      ∀ t : Nat, t0 ≤ t → ∀ τ : Fin D_c → ComplexPair R, M.runState t τ = fun _ => 0 := by
    intro t0 hz0 t ht τ
    have hrun_t0 : M.runState t0 τ = fun _ => 0 := by
      funext idx
      rw [qco_linear_expand_fin (M.runState t0) (M.runState_linear_zero t0)
        (fun u v => M.runState_linear_add u v t0) (fun α u => M.runState_linear_scale α u t0) τ idx]
      exact finSum_eq_zero (fun j => by rw [hz0 j]; exact zero_mul _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [M.runState_add_eq_matPow t0 τ d, hrun_t0, qco_cMatVec_zero]
  -- Prove `∀ τ, M.runState D_s τ = 0` via Nilpotent-Krylov Orthogonal-Slice Linear Independence.
  have hrun_Ds : ∀ t : Nat, D_s ≤ t → ∀ τ : Fin D_c → ComplexPair R, M.runState t τ = fun _ => 0 := by
    rcases qco_first_zero_nat (M.survProb hDc) T_bound hsurvT with h0 | ⟨tPrev, htPrev, hne, hzero⟩
    · -- Already halted at step 0 (`t* = 0 ≤ D_s`)
      have hz0 : ∀ j : Fin D_c, M.runState 0 (stdKet j) = fun _ => 0 := by
        intro j
        have ho := horth 0 (Nat.zero_le T_bound) j j
        rw [h0, cInner_self_eq_ofReal_cNormSq] at ho
        simp only [↓reduceIte] at ho
        exact funext ((qco_cNormSq_eq_zero_iff _).mp (ofReal_injective ho))
      intro t _ τ
      exact hzero_after 0 hz0 t (Nat.zero_le t) τ
    · -- Exact halting time `tStar = tPrev + 1 ≤ T_bound`: show `tStar * D_c ≤ D_s * D_c`, hence `tStar ≤ D_s`.
      let tStar := tPrev + 1
      have htStar_le : tStar ≤ T_bound := htPrev
      have hzStar : ∀ j : Fin D_c, M.runState tStar (stdKet j) = fun _ => 0 := by
        intro j
        have ho := horth tStar htStar_le j j
        rw [hzero, cInner_self_eq_ofReal_cNormSq] at ho
        simp only [↓reduceIte] at ho
        exact funext ((qco_cNormSq_eq_zero_iff _).mp (ofReal_injective ho))
      let vecs : Fin (tStar * D_c) → Fin (D_s * D_c) → ComplexPair R :=
        fun tj => M.runState (splitIdx tj).1.val (stdKet (splitIdx tj).2)
      have hind : ∀ c : Fin (tStar * D_c) → ComplexPair R,
          (∀ r : Fin (D_s * D_c), finSum (fun tj => c tj * vecs tj r) = 0) →
          ∀ tj : Fin (tStar * D_c), c tj = 0 := by
        intro c hc
        rcases qco_forall_eq_zero_or_exists_ne_zero_complex c with hall | ⟨tjBad, hbad⟩
        · exact hall
        · exfalso
          let c2 : Fin tStar → Fin D_c → ComplexPair R := fun t j => c (encodePair (t, j))
          have hex2 : ∃ (t : Fin tStar) (j : Fin D_c), c2 t j ≠ 0 :=
            ⟨(splitIdx tjBad).1, (splitIdx tjBad).2, by
              dsimp only [c2]
              rw [show ((splitIdx tjBad).1, (splitIdx tjBad).2) = splitIdx tjBad from rfl,
                encodePair_splitIdx]
              exact hbad⟩
          obtain ⟨t0, ⟨jBad, hjBad⟩, ht0_min⟩ := qco_exists_min_nonzero_time c2 hex2
          let kShift := tPrev - t0.val
          have ht0_add : t0.val + kShift = tPrev := by have := t0.isLt; omega
          -- Apply `matPow M.runOp kShift` to the zero linear combination `∑_{t, j} c_{t,j} runState t |j⟩ = 0`.
          have hshifted : ∀ r : Fin (D_s * D_c),
              finSum (fun t : Fin tStar => finSum (fun j : Fin D_c =>
                c2 t j * M.runState (t.val + kShift) (stdKet j) r)) = 0 := by
            intro r
            have h0 : cMatVec (matPow M.runOp kShift) (fun idx => finSum (fun tj => c tj * vecs tj idx)) r = 0 := by
              rw [show (fun idx => finSum (fun tj => c tj * vecs tj idx)) = (fun _ => 0) from funext hc,
                qco_cMatVec_zero]
            have hlin : cMatVec (matPow M.runOp kShift) (fun idx => finSum (fun tj => c tj * vecs tj idx)) r =
                finSum (fun tj => c tj * cMatVec (matPow M.runOp kShift) (vecs tj) r) := by
              unfold cMatVec
              calc finSum (fun l => matPow M.runOp kShift r l * finSum (fun tj => c tj * vecs tj l))
                  = finSum (fun l => finSum (fun tj => matPow M.runOp kShift r l * (c tj * vecs tj l))) :=
                      finSum_congr (fun l => (finSum_mul_left _ _).symm)
                _ = finSum (fun tj => finSum (fun l => matPow M.runOp kShift r l * (c tj * vecs tj l))) :=
                      finSum_comm _
                _ = finSum (fun tj => c tj * finSum (fun l => matPow M.runOp kShift r l * vecs tj l)) :=
                      finSum_congr (fun tj => by
                        rw [← finSum_mul_left]; exact finSum_congr (fun l => by poly_ring_r))
            rw [hlin, finSum_prod_encodePair] at h0
            rw [← h0]
            apply finSum_congr; intro t
            apply finSum_congr; intro j
            simp only [c2, vecs, splitIdx_encodePair, M.runState_add_eq_matPow]
          -- Only `t = t0` survives.
          have hslice0 : ∀ r : Fin (D_s * D_c),
              finSum (fun j : Fin D_c => c2 t0 j * M.runState tPrev (stdKet j) r) = 0 := by
            intro r
            have hs := hshifted r
            rw [finSum_eq_single t0 (fun t hne => by
              by_cases hlt : t.val < t0.val
              · exact finSum_eq_zero (fun j => by rw [ht0_min t hlt j, zero_mul])
              · have hge : tStar ≤ t.val + kShift := by
                  have hne_val : t.val ≠ t0.val := fun hv => hne (Fin.ext hv)
                  have := t0.isLt
                  omega
                exact finSum_eq_zero (fun j => by
                  rw [hzero_after tStar hzStar (t.val + kShift) hge (stdKet j), mul_zero]))] at hs
            rwa [ht0_add] at hs
          -- Take inner product with `runState tPrev (stdKet jBad)`
          have hdot : cInner (M.runState tPrev (stdKet jBad))
              (fun r => finSum (fun j : Fin D_c => c2 t0 j * M.runState tPrev (stdKet j) r)) = 0 := by
            rw [show (fun r => finSum (fun j : Fin D_c => c2 t0 j * M.runState tPrev (stdKet j) r)) =
                (fun _ => 0) from funext hslice0, qco_cInner_zero_right]
          rw [qco_cInner_finSum_right] at hdot
          have hdot_eval : finSum (fun j : Fin D_c =>
              cInner (M.runState tPrev (stdKet jBad)) (fun r => c2 t0 j * M.runState tPrev (stdKet j) r)) =
              c2 t0 jBad * ofReal (M.survProb hDc tPrev) := by
            rw [finSum_eq_single jBad (fun j hj => by
              rw [cInner_scale_right, horth tPrev (Nat.le_of_lt htPrev) jBad j]
              have hne' : jBad ≠ j := Ne.symm hj
              simp [hne', mul_zero])]
            rw [cInner_scale_right, horth tPrev (Nat.le_of_lt htPrev) jBad jBad]
            simp only [↓reduceIte]
          rw [hdot_eval] at hdot
          have hsurv_ne : ofReal (M.survProb hDc tPrev) ≠ (0 : ComplexPair R) :=
            fun h => hne (ofReal_injective h)
          exact hjBad ((qco_complex_mul_eq_zero hdot).resolve_right hsurv_ne)
      have hcard : tStar * D_c ≤ D_s * D_c := complex_linIndep_card_le vecs hind
      have htStar_le_Ds : tStar ≤ D_s := Nat.le_of_mul_le_mul_right hcard hDc
      intro t ht τ
      exact hzero_after tStar hzStar t (Nat.le_trans htStar_le_Ds ht) τ
  have hhalt_Ds : ∀ t : Nat, D_s < t → ∀ τ : Fin D_c → ComplexPair R, M.haltState t τ = fun _ => 0 := by
    intro t ht τ
    cases t with
    | zero => exact absurd ht (Nat.not_lt_zero _)
    | succ t' =>
        simp only [StepwiseQCLMachine.haltState, hrun_Ds t' (by omega) τ,
          qco_cMatVec_zero, cleanMaskVec_zero]
  -- Helper: if `haltState t τ = 0` for all `t > T1`, then `totalAccProb T2 τ = totalAccProb T1 τ` for `T1 ≤ T2`.
  have htot_eq : ∀ (T1 T2 : Nat) (τ : Fin D_c → ComplexPair R),
      T1 ≤ T2 → (∀ t, T1 < t → M.haltState t τ = fun _ => 0) →
      M.totalAccProb T2 τ = M.totalAccProb T1 τ := by
    intro T1 T2 τ hle hz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => rfl
    | succ d ih =>
        unfold StepwiseQCLMachine.totalAccProb
        show finSum (fun r : Fin ((T1 + d + 1) + 1) => M.stepAccProb r.val τ) = M.totalAccProb T1 τ
        rw [finSum]
        simp only [Fin.val_last, Fin.val_castSucc]
        have hlast : M.stepAccProb (T1 + d + 1) τ = 0 := by
          unfold StepwiseQCLMachine.stepAccProb
          rw [hz (T1 + d + 1) (by omega), cleanMaskVec_zero]
          exact (qco_cNormSq_eq_zero_iff _).mpr (fun _ => rfl)
        rw [hlast, add_zero]
        exact ih (Nat.le_add_right T1 d)
  refine ⟨hrun_Ds, hhalt_Ds, fun τ => ?_⟩
  by_cases hle : D_s ≤ T_bound
  · exact htot_eq D_s T_bound τ hle (fun t ht => hhalt_Ds t ht τ)
  · have hle' : T_bound ≤ D_s := by omega
    have hhalt_Tb : ∀ t, T_bound < t → M.haltState t τ = fun _ => 0 := by
      intro t ht
      cases t with
      | zero => exact absurd ht (Nat.not_lt_zero _)
      | succ t' =>
          have hrun_t' : M.runState t' τ = fun _ => 0 :=
            hzero_after T_bound (fun j => hT8.2.2.2.2 (stdKet j)) t' (by omega) τ
          simp only [StepwiseQCLMachine.haltState, hrun_t', qco_cMatVec_zero, cleanMaskVec_zero]
    exact (htot_eq T_bound D_s τ hle' hhalt_Tb).symm

/-- Alias `qcl_kac_worst_case_halting_bound` for `qcl_worst_case_runtime_le_clean_dim`. -/
theorem qcl_kac_worst_case_halting_bound
    (M : StepwiseQCLMachine D_s D_c R) (hDc : 0 < D_c) (T_bound : Nat)
    (hRest : M.RestoresCatalystPure T_bound) :
    (∀ t : Nat, D_s ≤ t → ∀ τ : Fin D_c → ComplexPair R, M.runState t τ = fun _ => 0) ∧
    (∀ t : Nat, D_s < t → ∀ τ : Fin D_c → ComplexPair R, M.haltState t τ = fun _ => 0) ∧
    (∀ τ : Fin D_c → ComplexPair R, M.totalAccProb T_bound τ = M.totalAccProb D_s τ) :=
  qcl_worst_case_runtime_le_clean_dim M hDc T_bound hRest

end BFM25Theorems

end StepwiseQCLAndBFM25

/-! #### Part 2C: Relativized `OracleQCLMachine` & Exact Unitary Deferred-Measurement Compilation -/

section OracleQCLCompiler

/-- Dimension transport for vectors along an exact dimension equality `h : m = n`. -/
def qcoVecCast {R : Type} {m n : Nat} (h : m = n) (v : Fin m → R) : Fin n → R :=
  fun i => v (Fin.cast h.symm i)

theorem qcoVecCast_refl {R : Type} {n : Nat} (v : Fin n → R) : qcoVecCast rfl v = v := rfl

theorem qcoVecCast_symm {R : Type} {m n : Nat} (h : m = n) (v : Fin m → R) :
    qcoVecCast h.symm (qcoVecCast h v) = v := by subst h; rfl

theorem qcoVecCast_cMatVec {R : Type} [CommRingOps R] {m n : Nat} (h : m = n)
    (A : Mat m m (ComplexPair R)) (v : Fin m → ComplexPair R) :
    qcoVecCast h (cMatVec A v) = cMatVec (matCast h A) (qcoVecCast h v) := by subst h; rfl

theorem qco_cNormSq_vecCast {R : Type} [CommRingOps R] {m n : Nat} (h : m = n)
    (v : Fin m → ComplexPair R) :
    cNormSq (qcoVecCast h v) = cNormSq v := by subst h; rfl

theorem qco_matCast_unitary {R : Type} [CommRingOps R] {m n : Nat} (h : m = n)
    {A : Mat m m (ComplexPair R)} (hA : IsUnitaryMat A) :
    IsUnitaryMat (matCast h A) := by subst h; exact hA

theorem qco_matCast_cAdjoint {R : Type} [CommRingOps R] {m n : Nat} (h : m = n)
    (A : Mat m m (ComplexPair R)) :
    cAdjoint (matCast h A) = matCast h (cAdjoint A) := by subst h; rfl

/-- Extract the `b`-th `D`-dimensional block slice of a `(B * D)`-dimensional vector. -/
def qcoBlockSlice {R : Type} {B D : Nat} (v : Fin (B * D) → R) (b : Fin B) : Fin D → R :=
  fun i => v (encodePair (b, i))

/-- Embed a `D`-dimensional vector into block `b0 : Fin B` (with `0` in all other blocks). -/
def qcoEmbedBlock {R : Type} [Zero R] {B D : Nat} (b0 : Fin B) (v : Fin D → R) : Fin (B * D) → R :=
  fun idx => if (splitIdx idx).1 = b0 then v (splitIdx idx).2 else 0

/-- Block-diagonal complex matrix `⊕_{b : Fin B} F b` on `Fin (B * D)`. -/
def qcoBlockDiag {R : Type} [Zero R] {B D : Nat} (F : Fin B → Mat D D R) : Mat (B * D) (B * D) R :=
  fun r c => if (splitIdx r).1 = (splitIdx c).1 then F (splitIdx r).1 (splitIdx r).2 (splitIdx c).2 else 0

section BlockDiagLemmas

variable {R : Type} [CommRingOps R]

theorem qcoBlockSlice_embedBlock {B D : Nat} (b0 b : Fin B) (v : Fin D → ComplexPair R) :
    qcoBlockSlice (qcoEmbedBlock b0 v) b = if b = b0 then v else fun _ => 0 := by
  funext i
  simp only [qcoBlockSlice, qcoEmbedBlock, splitIdx_encodePair]
  by_cases h : b = b0
  · subst h; simp
  · simp [h]

theorem qcoBlockDiag_encodePair {B D : Nat} (F : Fin B → Mat D D (ComplexPair R))
    (b1 b2 : Fin B) (i1 i2 : Fin D) :
    qcoBlockDiag F (encodePair (b1, i1)) (encodePair (b2, i2)) =
      if b1 = b2 then F b1 i1 i2 else 0 := by
  simp [qcoBlockDiag]

theorem qcoBlockDiag_cAdjoint {B D : Nat} (F : Fin B → Mat D D (ComplexPair R)) :
    cAdjoint (qcoBlockDiag F) = qcoBlockDiag (fun b => cAdjoint (F b)) := by
  apply mat_prod_ext; intro b1 i1 b2 i2
  simp only [cAdjoint, qcoBlockDiag_encodePair]
  by_cases h : b1 = b2
  · subst h; simp
  · have h' : b2 ≠ b1 := Ne.symm h
    simp only [h, h', ↓reduceIte]
    ext <;> simp <;> poly_ring_r

theorem qcoBlockDiag_mul {B D : Nat} (F G : Fin B → Mat D D (ComplexPair R)) :
    matMul (qcoBlockDiag F) (qcoBlockDiag G) = qcoBlockDiag (fun b => matMul (F b) (G b)) := by
  apply mat_prod_ext; intro b1 i1 b2 i2
  simp only [matMul, qcoBlockDiag_encodePair]
  rw [finSum_prod_encodePair]
  simp only [qcoBlockDiag_encodePair]
  rw [finSum_eq_single b1 (fun b hb => finSum_eq_zero (fun l => by
    have hne : b1 ≠ b := Ne.symm hb
    simp [hne, zero_mul]))]
  simp only [↓reduceIte]
  by_cases h : b1 = b2
  · subst h; simp
  · simp only [h, ↓reduceIte, mul_zero]; exact finSum_zero

theorem qcoBlockDiag_id (B D : Nat) :
    qcoBlockDiag (fun _ : Fin B => (matId D : Mat D D (ComplexPair R))) = matId (B * D) := by
  apply mat_prod_ext; intro b1 i1 b2 i2
  simp only [qcoBlockDiag_encodePair, matId]
  by_cases hb : b1 = b2
  · subst hb
    by_cases hi : i1 = i2
    · subst hi; simp
    · have hne : encodePair (b1, i1) ≠ encodePair (b1, i2) := fun h =>
        hi (congrArg Prod.snd (encodePair_inj h))
      simp [hi, hne]
  · have hne : encodePair (b1, i1) ≠ encodePair (b2, i2) := fun h =>
      hb (congrArg Prod.fst (encodePair_inj h))
    simp [hb, hne]

theorem qcoBlockDiag_unitary {B D : Nat} {F : Fin B → Mat D D (ComplexPair R)}
    (hF : ∀ b : Fin B, IsUnitaryMat (F b)) : IsUnitaryMat (qcoBlockDiag F) := by
  refine ⟨?_, ?_⟩
  · rw [qcoBlockDiag_cAdjoint, qcoBlockDiag_mul]
    rw [show (fun b => matMul (cAdjoint (F b)) (F b)) = (fun _ => matId D) from
      funext (fun b => (hF b).1)]
    exact qcoBlockDiag_id B D
  · rw [qcoBlockDiag_cAdjoint, qcoBlockDiag_mul]
    rw [show (fun b => matMul (F b) (cAdjoint (F b))) = (fun _ => matId D) from
      funext (fun b => (hF b).2)]
    exact qcoBlockDiag_id B D

theorem qcoBlockSlice_blockDiag_cMatVec {B D : Nat}
    (F : Fin B → Mat D D (ComplexPair R)) (v : Fin (B * D) → ComplexPair R) (b : Fin B) :
    qcoBlockSlice (cMatVec (qcoBlockDiag F) v) b = cMatVec (F b) (qcoBlockSlice v b) := by
  funext i
  simp only [qcoBlockSlice, cMatVec]
  rw [finSum_prod_encodePair]
  simp only [qcoBlockDiag_encodePair]
  rw [finSum_eq_single b (fun b' hb' => finSum_eq_zero (fun j => by
    have hne : b ≠ b' := Ne.symm hb'
    simp [hne, zero_mul]))]
  simp

/-- Exact associativity commutation of `oracleMat`: extending workspace `D_work ↦ B * D_work`
    acts block-diagonally as `I_B ⊗ oracleMat isPi O`. -/
theorem qco_matCast_oracleMat_eq_blockDiag {N0 M D_work B : Nat}
    (isPi : Bool) (O : OracleSlice N0 M) :
    matCast (Nat.mul_assoc B D_work ((N0 + M) * 4))
      (oracleMat (D_work := B * D_work) (R := R) isPi O) =
    qcoBlockDiag (fun _ : Fin B => oracleMat (D_work := D_work) (R := R) isPi O) := by
  let h_assoc := Nat.mul_assoc B D_work ((N0 + M) * 4)
  have hcast_eq : ∀ (b : Fin B) (idx : Fin (D_work * ((N0 + M) * 4))),
      Fin.cast h_assoc.symm (encodePair (b, idx)) =
        encodePair (encodePair (b, (splitIdx idx).1), (splitIdx idx).2) := by
    intro b idx
    have hD : 0 < D_work * ((N0 + M) * 4) := pos_right_of_fin_mul (encodePair (b, idx))
    have hQ : 0 < (N0 + M) * 4 := pos_right_of_fin_mul idx
    apply Fin.ext
    simp only [Fin.val_cast, encodePair, splitIdx, decodePair]
    have hdiv := Nat.div_add_mod idx.val ((N0 + M) * 4)
    have hmul : (b.val * D_work + idx.val / ((N0 + M) * 4)) * ((N0 + M) * 4) =
        b.val * (D_work * ((N0 + M) * 4)) + (idx.val / ((N0 + M) * 4)) * ((N0 + M) * 4) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hmul, Nat.add_assoc, show (idx.val / ((N0 + M) * 4)) * ((N0 + M) * 4) +
      idx.val % ((N0 + M) * 4) = idx.val by rw [Nat.mul_comm]; exact hdiv]
  have hdecode : ∀ (b : Fin B) (idx : Fin (D_work * ((N0 + M) * 4))),
      decodeBasis (Fin.cast h_assoc.symm (encodePair (b, idx))) =
        (encodePair (b, (decodeBasis idx).1), (decodeBasis idx).2.1, (decodeBasis idx).2.2) := by
    intro b idx
    rw [hcast_eq b idx]
    simp [decodeBasis]
  have hperm : ∀ (b : Fin B) (idx : Fin (D_work * ((N0 + M) * 4))),
      (if isPi then oraclePiPerm O else oracleAnsPerm O) (Fin.cast h_assoc.symm (encodePair (b, idx))) =
        Fin.cast h_assoc.symm (encodePair (b, (if isPi then oraclePiPerm O else oracleAnsPerm O) idx)) := by
    intro b idx
    cases isPi with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, oracleAnsPerm, hdecode b idx]
        rw [hcast_eq b]
        simp [encodeBasis]
    | true =>
        simp only [↓reduceIte, oraclePiPerm, hdecode b idx]
        rw [hcast_eq b]
        simp [encodeBasis]
  apply mat_prod_ext; intro b1 i1 b2 i2
  have hor_eq : ∀ (Dw : Nat), oracleMat (D_work := Dw) (R := R) isPi O =
      qcoInvPermMat (if isPi then oraclePiPerm O else oracleAnsPerm O) := by
    intro Dw; cases isPi <;> rfl
  rw [hor_eq (B * D_work), hor_eq D_work]
  simp only [matCast, qcoBlockDiag_encodePair, qcoInvPermMat]
  rw [hperm b2 i2]
  have hinj_cast : ∀ x y : Fin (B * (D_work * ((N0 + M) * 4))),
      Fin.cast h_assoc.symm x = Fin.cast h_assoc.symm y ↔ x = y := by
    intro x y
    constructor
    · intro h; apply Fin.ext; simpa using congrArg Fin.val h
    · intro h; rw [h]
  simp only [hinj_cast]
  generalize (if isPi = true then oraclePiPerm O else oracleAnsPerm O) i2 = j2
  by_cases hb : b1 = b2
  · subst hb
    simp only [↓reduceIte]
    have hiff : encodePair (b1, i1) = encodePair (b1, j2) ↔ i1 = j2 :=
      ⟨fun h => congrArg Prod.snd (encodePair_inj h), fun h => by rw [h]⟩
    by_cases hi : i1 = j2
    · rw [hi]; simp only [↓reduceIte]
    · have hl : encodePair (b1, i1) ≠ encodePair (b1, j2) := fun h => hi (hiff.mp h)
      simp only [hl, hi, ↓reduceIte]
  · simp only [hb, ↓reduceIte]
    have hne : encodePair (b1, i1) ≠ encodePair (b2, j2) :=
      fun h => hb (congrArg Prod.fst (encodePair_inj h))
    simp only [hne, ↓reduceIte]

end BlockDiagLemmas

/-- A fixed `q_step`-query mixed-oracle unitary step block on `Fin (D_work * ((N0 + M) * 4))`:
    `U(O) = V_post_{q-1} · U_{o_{q-1}}(O) · ... · V_post_0 · U_{o_0}(O) · V_pre`. -/
structure StepOracleBlock (N0 M D_work q_step : Nat) (R : Type) [CommRingOps R] where
  V_pre : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)
  V_pre_unitary : IsUnitaryMat V_pre
  whichOracle : Fin q_step → Bool
  V_post : Fin q_step → Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)
  V_post_unitary : ∀ j : Fin q_step, IsUnitaryMat (V_post j)

def StepOracleBlock.evalPrefix {N0 M D_work q_step : Nat} {R : Type} [CommRingOps R]
    (B : StepOracleBlock N0 M D_work q_step R) (O : OracleSlice N0 M) :
    (j : Nat) → j ≤ q_step →
      Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)
  | 0, _ => B.V_pre
  | j + 1, hj =>
      matMul (B.V_post ⟨j, hj⟩)
        (matMul (oracleMat (B.whichOracle ⟨j, hj⟩) O) (B.evalPrefix O j (Nat.le_of_succ_le hj)))

def StepOracleBlock.evalMat {N0 M D_work q_step : Nat} {R : Type} [CommRingOps R]
    (B : StepOracleBlock N0 M D_work q_step R) (O : OracleSlice N0 M) :
    Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R) :=
  B.evalPrefix O q_step (Nat.le_refl q_step)

theorem StepOracleBlock.evalPrefix_unitary {N0 M D_work q_step : Nat} {R : Type} [CommRingOps R]
    (B : StepOracleBlock N0 M D_work q_step R) (O : OracleSlice N0 M) :
    ∀ (j : Nat) (hj : j ≤ q_step), IsUnitaryMat (B.evalPrefix O j hj)
  | 0, _ => B.V_pre_unitary
  | j + 1, hj =>
      isUnitaryMat_mul (B.V_post_unitary ⟨j, hj⟩)
        (isUnitaryMat_mul (oracleMat_unitary _ O)
          (B.evalPrefix_unitary O j (Nat.le_of_succ_le hj)))

theorem StepOracleBlock.evalMat_unitary {N0 M D_work q_step : Nat} {R : Type} [CommRingOps R]
    (B : StepOracleBlock N0 M D_work q_step R) (O : OracleSlice N0 M) :
    IsUnitaryMat (B.evalMat O) :=
  B.evalPrefix_unitary O q_step (Nat.le_refl q_step)

/-- Relativized time-homogeneous quantum catalytic oracle machine (`QCL^O`) with clean workspace
    dimension `D_s`, catalyst dimension `D_c`, oracle-register factorization
    `D_s * D_c = D_work * ((N0 + M) * 4)`, and `q_step` mixed queries to `(U_{O_ans}, U_Π)` per step. -/
structure OracleQCLMachine (N0 M D_s D_c D_work q_step : Nat) (R : Type) [CommRingOps R] where
  hdim : D_s * D_c = D_work * ((N0 + M) * 4)
  s0 : Fin D_s → ComplexPair R
  stepBlock : StepOracleBlock N0 M D_work q_step R
  isHalt : Fin D_s → Bool
  isAcc : Fin D_s → Bool

/-- Instantiate an `OracleQCLMachine` on a concrete `O : OracleSlice N0 M` to obtain a `StepwiseQCLMachine`. -/
def OracleQCLMachine.instantiate {N0 M D_s D_c D_work q_step : Nat} {R : Type} [CommRingOps R]
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (O : OracleSlice N0 M) :
    StepwiseQCLMachine D_s D_c R where
  s0 := Q.s0
  U_step := matCast Q.hdim.symm (Q.stepBlock.evalMat O)
  U_unitary := qco_matCast_unitary Q.hdim.symm (Q.stepBlock.evalMat_unitary O)
  isHalt := Q.isHalt
  isAcc := Q.isAcc

section DeferredMeasurementCompilation

variable {N0 M D_s D_c D_work q_step T : Nat} {R : Type} [CommRingOps R]

/-- Block index `encodePair (c, f)` inside `Fin ((T + 1) * 2)`. -/
private def dmBlk (c : Fin (T + 1)) (f : Fin 2) : Fin ((T + 1) * 2) := encodePair (c, f)

private def dmActiveBlk (T : Nat) : Fin ((T + 1) * 2) :=
  encodePair (⟨0, Nat.zero_lt_succ T⟩, (0 : Fin 2))

/-- Lift a base operator `W` to act on the active block `(0, 0)` and as identity on all frozen blocks. -/
private def dmLiftActive (T : Nat)
    (W : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)) :
    Mat (((T + 1) * 2) * (D_work * ((N0 + M) * 4)))
        (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) (ComplexPair R) :=
  qcoBlockDiag (fun blk => if blk = dmActiveBlk T then W else matId _)

private theorem dmLiftActive_unitary (T : Nat)
    {W : Mat (D_work * ((N0 + M) * 4)) (D_work * ((N0 + M) * 4)) (ComplexPair R)}
    (hW : IsUnitaryMat W) : IsUnitaryMat (dmLiftActive T W) := by
  apply qcoBlockDiag_unitary; intro blk
  by_cases h : blk = dmActiveBlk T
  · simp only [h, ↓reduceIte]; exact hW
  · simp only [h, ↓reduceIte]; exact isUnitaryMat_id _

/-- Involution permutation freezing halted states at step `r < T` from active block `(0, 0)`
    into frozen block `(r + 1, isAcc sClean)` while keeping running states in `(0, 0)`. -/
private def dmFreezePerm (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (r : Fin T)
    (idx : Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4)))) :
    Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) :=
  if Q.isHalt (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 then
    if (splitIdx idx).1 = dmActiveBlk T then
      encodePair (encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩,
        if Q.isAcc (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 then 1 else 0), (splitIdx idx).2)
    else if (splitIdx idx).1 = encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩,
        if Q.isAcc (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 then 1 else 0) then
      encodePair (dmActiveBlk T, (splitIdx idx).2)
    else idx
  else idx

private theorem dmFreezePerm_involutive (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (r : Fin T)
    (idx : Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4)))) :
    dmFreezePerm Q r (dmFreezePerm Q r idx) = idx := by
  have hne : ∀ ft : Fin 2,
      encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ft) ≠ dmActiveBlk T := by
    intro ft h
    have h1 := congrArg (fun p => p.1.val) (encodePair_inj h)
    dsimp only [dmActiveBlk] at h1
    omega
  by_cases hh : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 = true
  · by_cases h1 : (splitIdx idx).1 = dmActiveBlk T
    · have hstep : dmFreezePerm Q r idx =
          encodePair (encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩,
            if Q.isAcc (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 then 1 else 0),
            (splitIdx idx).2) := by
        unfold dmFreezePerm; simp only [hh, h1, ↓reduceIte]
      rw [hstep]
      unfold dmFreezePerm
      simp only [splitIdx_encodePair, hh, hne, ↓reduceIte]
      rw [← h1, show ((splitIdx idx).1, (splitIdx idx).2) = splitIdx idx from rfl, encodePair_splitIdx]
    · by_cases h2 : (splitIdx idx).1 = encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩,
          if Q.isAcc (splitIdx (Fin.cast Q.hdim.symm (splitIdx idx).2)).1 then 1 else 0)
      · have hstep : dmFreezePerm Q r idx = encodePair (dmActiveBlk T, (splitIdx idx).2) := by
          unfold dmFreezePerm
          simp only [hh, ↓reduceIte]
          simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
        rw [hstep]
        unfold dmFreezePerm
        simp only [splitIdx_encodePair, hh, ↓reduceIte]
        rw [← h2, show ((splitIdx idx).1, (splitIdx idx).2) = splitIdx idx from rfl, encodePair_splitIdx]
      · have hstep : dmFreezePerm Q r idx = idx := by
          unfold dmFreezePerm
          simp only [hh, ↓reduceIte]
          simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte]
        rw [hstep, hstep]
  · have hstep : dmFreezePerm Q r idx = idx := by
      unfold dmFreezePerm
      simp only [hh, Bool.false_eq_true, ↓reduceIte]
    rw [hstep, hstep]

private def dmFreezeMat (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (r : Fin T) :
    Mat (((T + 1) * 2) * (D_work * ((N0 + M) * 4)))
        (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) (ComplexPair R) :=
  qcoInvPermMat (dmFreezePerm Q r)

private theorem dmFreezeMat_unitary (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (r : Fin T) :
    IsUnitaryMat (dmFreezeMat Q r) :=
  qcoInvPermMat_unitary (dmFreezePerm Q r) (dmFreezePerm_involutive Q r)

private theorem dmFreezeMat_slices (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (r : Fin T)
    (v : Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) → ComplexPair R)
    (htgt0 : qcoBlockSlice v (encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, (0 : Fin 2))) = fun _ => 0)
    (htgt1 : qcoBlockSlice v (encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, (1 : Fin 2))) = fun _ => 0) :
    let v' := cMatVec (dmFreezeMat Q r) v
    let cTarget : Fin (T + 1) := ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
    (qcoBlockSlice v' (dmActiveBlk T) =
      qcoVecCast Q.hdim (cleanMaskVec (fun i => !Q.isHalt i)
        (qcoVecCast Q.hdim.symm (qcoBlockSlice v (dmActiveBlk T))))) ∧
    (qcoBlockSlice v' (encodePair (cTarget, (1 : Fin 2))) =
      qcoVecCast Q.hdim (cleanMaskVec Q.isAcc (cleanMaskVec Q.isHalt
        (qcoVecCast Q.hdim.symm (qcoBlockSlice v (dmActiveBlk T)))))) ∧
    (∀ (c : Fin (T + 1)) (f : Fin 2), c ≠ cTarget → encodePair (c, f) ≠ dmActiveBlk T →
      qcoBlockSlice v' (encodePair (c, f)) = qcoBlockSlice v (encodePair (c, f))) := by
  intro v' cTarget
  have hne : ∀ f : Fin 2, encodePair (cTarget, f) ≠ dmActiveBlk T := by
    intro f h
    have h1 := congrArg (fun p => p.1.val) (encodePair_inj h)
    dsimp only [cTarget, dmActiveBlk] at h1
    omega
  refine ⟨?_, ?_, ?_⟩
  · funext base
    simp only [v', qcoBlockSlice, dmFreezeMat,
      qcoInvPermMat_cMatVec _ (dmFreezePerm_involutive Q r),
      dmFreezePerm, splitIdx_encodePair, qcoVecCast, cleanMaskVec]
    by_cases hh : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
    · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
      · simp only [ha, ↓reduceIte]
        exact congrFun htgt1 base
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact congrFun htgt0 base
    · have hhf : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = false :=
        Bool.eq_false_iff.mpr hh
      simp only [hhf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      have hcast : Fin.cast Q.hdim.symm.symm (Fin.cast Q.hdim.symm base) = base := by
        apply Fin.ext; simp
      rw [hcast]
  · funext base
    simp only [v', qcoBlockSlice, dmFreezeMat,
      qcoInvPermMat_cMatVec _ (dmFreezePerm_involutive Q r),
      dmFreezePerm, splitIdx_encodePair, qcoVecCast, cleanMaskVec]
    have hne1 : encodePair (cTarget, (1 : Fin 2)) ≠ dmActiveBlk T := hne 1
    by_cases hh : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
    · by_cases ha : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
      · simp only [hh, ha, ↓reduceIte, hne1, cTarget]
        have hcast : Fin.cast Q.hdim.symm.symm (Fin.cast Q.hdim.symm base) = base := by
          apply Fin.ext; simp
        rw [hcast]
      · have haf : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = false :=
          Bool.eq_false_iff.mpr ha
        have hne01 : encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, (1 : Fin 2)) ≠
            encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, (0 : Fin 2)) := by
          intro h
          have h2 := congrArg (fun p => p.2.val) (encodePair_inj h)
          dsimp only at h2
          omega
        simp only [hh, haf, Bool.false_eq_true, ↓reduceIte, hne1, cTarget, hne01]
        exact congrFun htgt1 base
    · have hhf : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = false :=
        Bool.eq_false_iff.mpr hh
      simp only [hhf, Bool.false_eq_true, ↓reduceIte]
      have hacc : (if Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true then (0 : ComplexPair R) else 0) = 0 := by
        by_cases ha : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true <;> simp [ha]
      rw [hacc]
      exact congrFun htgt1 base
  · intro c f hc hact
    funext base
    simp only [v', qcoBlockSlice, dmFreezeMat,
      qcoInvPermMat_cMatVec _ (dmFreezePerm_involutive Q r),
      dmFreezePerm, splitIdx_encodePair]
    have hnet : ∀ ft : Fin 2, encodePair (c, f) ≠ encodePair (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ft) :=
      fun ft h => hc (congrArg Prod.fst (encodePair_inj h))
    by_cases hh : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
    · simp only [hh, ↓reduceIte, hact, hnet]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

/-- Initial block-factored state of the deferred-measurement compiler. -/
private def dmInitBlk (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R) (hDc : 0 < D_c) :
    (T : Nat) → Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) → ComplexPair R
  | 0 => qcoEmbedBlock (dmActiveBlk 0) (qcoVecCast Q.hdim (vecKron Q.s0 (stdKet ⟨0, hDc⟩)))
  | T' + 1 =>
      cMatVec (dmLiftActive (T' + 1) Q.stepBlock.V_pre)
        (cMatVec (dmFreezeMat Q ⟨0, Nat.zero_lt_succ T'⟩)
          (qcoEmbedBlock (dmActiveBlk (T' + 1)) (qcoVecCast Q.hdim (vecKron Q.s0 (stdKet ⟨0, hDc⟩)))))

/-- **Exact Unitary Deferred-Measurement Compiler (`compileOracleQCLToMixedAlg`)**:
    Compiles any `OracleQCLMachine N0 M D_s D_c D_work q_step R` (`0 < D_c`, `0 < q_step`)
    with uniform step horizon `T` into an explicit `(T * q_step)`-query **unitary**
    `MixedOracleQAlg N0 M (((T + 1) * 2) * D_work) (T * q_step) R` whose Born-rule acceptance
    probability equals `(Q.instantiate O).totalAccProb T (stdKet 0)` on every `O : OracleSlice N0 M`. -/
def compileOracleQCLToMixedAlg
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R)
    (hDc : 0 < D_c) (hq : 0 < q_step) (T : Nat) :
    MixedOracleQAlg N0 M (((T + 1) * 2) * D_work) (T * q_step) R :=
  let h_assoc := Nat.mul_assoc ((T + 1) * 2) D_work ((N0 + M) * 4)
  { initState := qcoVecCast h_assoc.symm (dmInitBlk Q hDc T)
    whichOracle := fun s => Q.stepBlock.whichOracle (decodePair hq s).2
    V_step := fun s =>
      let rj := decodePair hq s
      let r := rj.1
      let j := rj.2
      let M_blk : Mat (((T + 1) * 2) * (D_work * ((N0 + M) * 4)))
                      (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) (ComplexPair R) :=
        if j.val + 1 < q_step then
          dmLiftActive T (Q.stepBlock.V_post j)
        else if hr : r.val + 1 < T then
          matMul (dmLiftActive T Q.stepBlock.V_pre)
            (matMul (dmFreezeMat Q ⟨r.val + 1, hr⟩) (dmLiftActive T (Q.stepBlock.V_post j)))
        else
          dmLiftActive T (Q.stepBlock.V_post j)
      matCast h_assoc.symm M_blk
    isAcc := fun idx =>
      let blkBase := splitIdx (Fin.cast h_assoc idx)
      let cf := splitIdx blkBase.1
      let sClean : Fin D_s := (splitIdx (Fin.cast Q.hdim.symm blkBase.2)).1
      if cf.1.val = 0 then
        decide (cf.2.val = 0) && Q.isHalt sClean && Q.isAcc sClean
      else
        decide (cf.2.val = 1) }

/-- The compiled deferred-measurement circuit is **100% unitary** (`IsUnitary`). -/
theorem compileOracleQCLToMixedAlg_unitary
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R)
    (hDc : 0 < D_c) (hq : 0 < q_step) (T : Nat) :
    (compileOracleQCLToMixedAlg Q hDc hq T).IsUnitary := by
  intro s
  unfold compileOracleQCLToMixedAlg
  dsimp only
  apply qco_matCast_unitary
  by_cases hj : (decodePair hq s).2.val + 1 < q_step
  · simp only [hj, ↓reduceIte]
    exact dmLiftActive_unitary T (Q.stepBlock.V_post_unitary _)
  · simp only [hj, ↓reduceIte]
    by_cases hr : (decodePair hq s).1.val + 1 < T
    · simp only [hr, ↓reduceDIte]
      exact isUnitaryMat_mul (dmLiftActive_unitary T Q.stepBlock.V_pre_unitary)
        (isUnitaryMat_mul (dmFreezeMat_unitary Q _) (dmLiftActive_unitary T (Q.stepBlock.V_post_unitary _)))
    · simp only [hr, ↓reduceDIte]
      exact dmLiftActive_unitary T (Q.stepBlock.V_post_unitary _)

/-- Exact deferred-measurement soundness (`compileOracleQCLToMixedAlg_acceptProb_eq`):
    for every `O : OracleSlice N0 M` and every step horizon `T`, the compiled `(T * q_step)`-query
    unitary `MixedOracleQAlg` achieves the EXACT same acceptance probability as
    `(Q.instantiate O).totalAccProb T (stdKet 0)`. -/
theorem compileOracleQCLToMixedAlg_acceptProb_eq
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R)
    (hDc : 0 < D_c) (hq : 0 < q_step) (T : Nat) (O : OracleSlice N0 M) :
    (compileOracleQCLToMixedAlg Q hDc hq T).acceptProb O =
      (Q.instantiate O).totalAccProb T (stdKet ⟨0, hDc⟩) := by
  let A := compileOracleQCLToMixedAlg Q hDc hq T
  let instM := Q.instantiate O
  let j0 : Fin D_c := ⟨0, hDc⟩
  let h_assoc := Nat.mul_assoc ((T + 1) * 2) D_work ((N0 + M) * 4)
  -- Express `A.acceptProb O` in block-factored coordinates `Ψ_final := qcoVecCast h_assoc (A.finalState O)`.
  have hacc_blocks : ∀ (v : Fin ((((T + 1) * 2) * D_work) * ((N0 + M) * 4)) → ComplexPair R),
      finSum (fun idx => if A.isAcc idx then normSq (v idx) else 0) =
      finSum (fun c : Fin (T + 1) =>
        if c.val = 0 then
          cNormSq (cleanMaskVec Q.isAcc (cleanMaskVec Q.isHalt
            (qcoVecCast Q.hdim.symm (qcoBlockSlice (qcoVecCast h_assoc v) (dmActiveBlk T)))))
        else
          cNormSq (qcoBlockSlice (qcoVecCast h_assoc v) (encodePair (c, (1 : Fin 2))))) := by
    intro v
    let u := qcoVecCast h_assoc v
    have hreidx : finSum (fun idx => if A.isAcc idx then normSq (v idx) else 0) =
        finSum (fun idx : Fin (((T + 1) * 2) * (D_work * ((N0 + M) * 4))) =>
          if A.isAcc (Fin.cast h_assoc.symm idx) then normSq (u idx) else 0) := by
      have hcast_sum : ∀ {m n : Nat} (h : m = n) (f : Fin m → R),
          finSum f = finSum (fun i : Fin n => f (Fin.cast h.symm i)) := by
        intro m n h f; subst h; rfl
      exact hcast_sum h_assoc _
    rw [hreidx, finSum_prod_encodePair, finSum_prod_encodePair]
    apply finSum_congr; intro c
    -- Sum over `f : Fin 2` (`0` and `1`)
    have hf2 : ∀ g : Fin 2 → R, finSum g = g 0 + g 1 := by
      intro g; simp only [finSum, zero_add]; rfl
    rw [hf2]
    have hisAcc_eq : ∀ (f : Fin 2) (base : Fin (D_work * ((N0 + M) * 4))),
        A.isAcc (Fin.cast h_assoc.symm (encodePair (encodePair (c, f), base))) =
          if c.val = 0 then
            decide (f.val = 0) && Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 &&
              Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1
          else
            decide (f.val = 1) := by
      intro f base
      simp only [A, compileOracleQCLToMixedAlg]
      have hcc : Fin.cast h_assoc (Fin.cast h_assoc.symm (encodePair (encodePair (c, f), base))) =
          encodePair (encodePair (c, f), base) := by apply Fin.ext; simp
      rw [hcc, splitIdx_encodePair, splitIdx_encodePair]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte]
      have hc_eq : c = ⟨0, Nat.zero_lt_succ T⟩ := Fin.ext hc0
      have hterm1 : finSum (fun base =>
          if A.isAcc (Fin.cast h_assoc.symm (encodePair (encodePair (c, (1 : Fin 2)), base))) then
            normSq (u (encodePair (encodePair (c, (1 : Fin 2)), base))) else 0) = 0 := by
        apply finSum_eq_zero; intro base
        rw [hisAcc_eq 1 base]; simp [hc0]
      rw [hterm1, add_zero]
      have hterm0 : finSum (fun base =>
          if A.isAcc (Fin.cast h_assoc.symm (encodePair (encodePair (c, (0 : Fin 2)), base))) then
            normSq (u (encodePair (encodePair (c, (0 : Fin 2)), base))) else 0) =
          cNormSq (cleanMaskVec Q.isAcc (cleanMaskVec Q.isHalt
            (qcoVecCast Q.hdim.symm (qcoBlockSlice u (dmActiveBlk T))))) := by
        rw [← qco_cNormSq_vecCast Q.hdim]
        unfold cNormSq
        apply finSum_congr; intro base
        rw [hisAcc_eq 0 base]
        simp only [↓reduceIte, Fin.val_zero, decide_true, Bool.true_and,
          qcoVecCast, cleanMaskVec, qcoBlockSlice, dmActiveBlk, hc_eq]
        have hcast2 : Fin.cast Q.hdim.symm.symm (Fin.cast Q.hdim.symm base) = base := by
          apply Fin.ext; simp
        by_cases hh : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
        · by_cases ha : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true
          · simp [hh, ha, hcast2]
          · have haf : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = false := Bool.eq_false_iff.mpr ha
            simp [hh, haf, show normSq (0 : ComplexPair R) = 0 from by simp [normSq, mul_zero, add_zero]]
        · have hhf : Q.isHalt (splitIdx (Fin.cast Q.hdim.symm base)).1 = false := Bool.eq_false_iff.mpr hh
          by_cases ha : Q.isAcc (splitIdx (Fin.cast Q.hdim.symm base)).1 = true <;>
            simp [hhf, ha, show normSq (0 : ComplexPair R) = 0 from by simp [normSq, mul_zero, add_zero]]
      exact hterm0
    · simp only [hc0, ↓reduceIte]
      have hterm0 : finSum (fun base =>
          if A.isAcc (Fin.cast h_assoc.symm (encodePair (encodePair (c, (0 : Fin 2)), base))) then
            normSq (u (encodePair (encodePair (c, (0 : Fin 2)), base))) else 0) = 0 := by
        apply finSum_eq_zero; intro base
        rw [hisAcc_eq 0 base]; simp [hc0]
      rw [hterm0, zero_add]
      unfold cNormSq qcoBlockSlice
      apply finSum_congr; intro base
      rw [hisAcc_eq 1 base]; simp [hc0]; rfl
  unfold MixedOracleQAlg.acceptProb MixedOracleQAlg.finalState
  change finSum (fun idx => if A.isAcc idx then normSq ((A.stateAt O (T * q_step) (Nat.le_refl _)) idx) else 0) =
    instM.totalAccProb T (stdKet j0)
  rw [hacc_blocks]
  cases T with
  | zero =>
      -- `T = 0`: zero queries, `finalState = initState`, single `c = 0` term.
      simp only [StepwiseQCLMachine.totalAccProb, StepwiseQCLMachine.stepAccProb,
        StepwiseQCLMachine.haltState, finSum, zero_add]
      have hfin : qcoVecCast h_assoc (A.stateAt O (0 * q_step) (Nat.le_refl _)) =
          qcoEmbedBlock (dmActiveBlk 0) (qcoVecCast Q.hdim (vecKron Q.s0 (stdKet j0))) := by
        have hcast0 : ∀ (n : Nat) (hn : n ≤ 0 * q_step), n = 0 → A.stateAt O n hn = A.initState := by
          intro n hn heq; subst heq; rfl
        rw [hcast0 (0 * q_step) (Nat.le_refl _) (Nat.zero_mul q_step)]
        simp only [A, compileOracleQCLToMixedAlg, dmInitBlk, qcoVecCast_symm]
        rfl
      rw [hfin, qcoBlockSlice_embedBlock]
      simp only [↓reduceIte, qcoVecCast_symm]
      rfl
  | succ T' =>
      -- `T = T' + 1 ≥ 1`: track the exact block invariant across all `r ≤ T' + 1` rounds.
      have hne_active_of_pos : ∀ (c : Fin (T' + 2)) (f : Fin 2), 1 ≤ c.val →
          encodePair (c, f) ≠ dmActiveBlk (T' + 1) := by
        intro c f hc h
        have h1 := congrArg (fun p => p.1.val) (encodePair_inj h)
        dsimp only [dmActiveBlk] at h1
        omega
      let Ψ : (s : Nat) → s ≤ (T' + 1) * q_step →
          Fin ((((T' + 1) + 1) * 2) * (D_work * ((N0 + M) * 4))) → ComplexPair R :=
        fun s hs => qcoVecCast h_assoc (A.stateAt O s hs)
      -- Helper: single query step in block coordinates
      have hstep_blk : ∀ (s : Nat) (hs : s + 1 ≤ (T' + 1) * q_step),
          Ψ (s + 1) hs =
            let rj := decodePair hq ⟨s, hs⟩
            let r := rj.1
            let j := rj.2
            let M_blk : Mat ((((T' + 1) + 1) * 2) * (D_work * ((N0 + M) * 4)))
                            ((((T' + 1) + 1) * 2) * (D_work * ((N0 + M) * 4))) (ComplexPair R) :=
              if j.val + 1 < q_step then
                dmLiftActive (T' + 1) (Q.stepBlock.V_post j)
              else if hr : r.val + 1 < T' + 1 then
                matMul (dmLiftActive (T' + 1) Q.stepBlock.V_pre)
                  (matMul (dmFreezeMat Q ⟨r.val + 1, hr⟩) (dmLiftActive (T' + 1) (Q.stepBlock.V_post j)))
              else
                dmLiftActive (T' + 1) (Q.stepBlock.V_post j)
            cMatVec M_blk
              (cMatVec (qcoBlockDiag (fun _ => oracleMat (Q.stepBlock.whichOracle j) O))
                (Ψ s (Nat.le_of_succ_le hs))) := by
        intro s hs
        dsimp only [Ψ]
        simp only [MixedOracleQAlg.stateAt]
        rw [qcoVecCast_cMatVec, qcoVecCast_cMatVec]
        simp only [A, compileOracleQCLToMixedAlg]
        have hmc : ∀ (X : Mat ((((T' + 1) + 1) * 2) * (D_work * ((N0 + M) * 4)))
                              ((((T' + 1) + 1) * 2) * (D_work * ((N0 + M) * 4))) (ComplexPair R)),
            matCast h_assoc (matCast h_assoc.symm X) = X := by
          intro X; funext a b; simp [matCast]
        rw [hmc, qco_matCast_oracleMat_eq_blockDiag]
      have hcast_Ψ : ∀ (s1 s2 : Nat) (h1 : s1 ≤ (T' + 1) * q_step) (h2 : s2 ≤ (T' + 1) * q_step),
          s1 = s2 → Ψ s1 h1 = Ψ s2 h2 := by
        intro s1 s2 h1 h2 heq; subst heq; rfl
      -- Outer invariant across all rounds `r ≤ T' + 1`
      have hround_inv : ∀ (r : Nat) (hr : r ≤ T' + 1),
          (∀ (hlt : r < T' + 1),
            qcoBlockSlice (Ψ (r * q_step) (Nat.mul_le_mul_right q_step hr)) (dmActiveBlk (T' + 1)) =
              cMatVec Q.stepBlock.V_pre (qcoVecCast Q.hdim (instM.runState r (stdKet j0)))) ∧
          (∀ (heq : r = T' + 1),
            qcoBlockSlice (Ψ (r * q_step) (Nat.mul_le_mul_right q_step hr)) (dmActiveBlk (T' + 1)) =
              qcoVecCast Q.hdim (cMatVec instM.U_step (instM.runState T' (stdKet j0)))) ∧
          (∀ (c : Fin (T' + 2)), 1 ≤ c.val → c.val ≤ r + 1 → c.val ≤ T' + 1 →
            cNormSq (qcoBlockSlice (Ψ (r * q_step) (Nat.mul_le_mul_right q_step hr))
              (encodePair (c, (1 : Fin 2)))) = instM.stepAccProb (c.val - 1) (stdKet j0)) ∧
          (∀ (c : Fin (T' + 2)) (f : Fin 2), r + 1 < c.val →
            qcoBlockSlice (Ψ (r * q_step) (Nat.mul_le_mul_right q_step hr))
              (encodePair (c, f)) = fun _ => 0) := by
        intro r
        induction r with
        | zero =>
            intro _
            let v0 := qcoEmbedBlock (dmActiveBlk (T' + 1))
              (qcoVecCast Q.hdim (vecKron Q.s0 (stdKet j0)))
            have hΨ0 : Ψ 0 (Nat.zero_le _) =
                cMatVec (dmLiftActive (T' + 1) Q.stepBlock.V_pre)
                  (cMatVec (dmFreezeMat Q ⟨0, Nat.zero_lt_succ T'⟩) v0) := by
              dsimp only [Ψ, A, MixedOracleQAlg.stateAt, compileOracleQCLToMixedAlg, dmInitBlk, v0]
              exact qcoVecCast_symm h_assoc.symm _
            let c1 : Fin (T' + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ T')⟩
            have hc1_ge : 1 ≤ c1.val := Nat.le_refl 1
            have htgt0 : qcoBlockSlice v0 (encodePair (c1, (0 : Fin 2))) = fun _ => 0 := by
              rw [qcoBlockSlice_embedBlock]
              simp only [hne_active_of_pos c1 0 hc1_ge, ↓reduceIte]
            have htgt1 : qcoBlockSlice v0 (encodePair (c1, (1 : Fin 2))) = fun _ => 0 := by
              rw [qcoBlockSlice_embedBlock]
              simp only [hne_active_of_pos c1 1 hc1_ge, ↓reduceIte]
            have hfr := dmFreezeMat_slices (T := T' + 1) Q ⟨0, Nat.zero_lt_succ T'⟩ v0 htgt0 htgt1
            have hv0_act : qcoBlockSlice v0 (dmActiveBlk (T' + 1)) =
                qcoVecCast Q.hdim (vecKron Q.s0 (stdKet j0)) := by
              rw [qcoBlockSlice_embedBlock]; simp
            have hΨ0m : Ψ (0 * q_step) (Nat.mul_le_mul_right q_step (Nat.zero_le (T' + 1))) =
                Ψ 0 (Nat.zero_le _) :=
              hcast_Ψ (0 * q_step) 0 _ (Nat.zero_le _) (Nat.zero_mul q_step)
            refine ⟨fun _ => ?_, fun heq => absurd heq (by omega), fun c h1 hle _ => ?_, fun c f hgt => ?_⟩
            · rw [hΨ0m, hΨ0]
              unfold dmLiftActive
              rw [qcoBlockSlice_blockDiag_cMatVec]
              simp only [↓reduceIte]
              rw [hfr.1, hv0_act, qcoVecCast_symm]
              rfl
            · have hc1 : c = c1 := Fin.ext (by show c.val = 1; omega)
              rw [hΨ0m, hΨ0, hc1]
              unfold dmLiftActive
              rw [qcoBlockSlice_blockDiag_cMatVec]
              have hne := hne_active_of_pos c1 1 hc1_ge
              simp only [hne, ↓reduceIte, qco_cMatVec_id]
              rw [hfr.2.1, hv0_act, qcoVecCast_symm, qco_cNormSq_vecCast]
              rfl
            · rw [hΨ0m, hΨ0]
              unfold dmLiftActive
              rw [qcoBlockSlice_blockDiag_cMatVec]
              have hne_act := hne_active_of_pos c f (by omega)
              have hne_c1 : c ≠ c1 := fun h => by
                have hv := congrArg Fin.val h; dsimp only [c1] at hv; omega
              simp only [hne_act, ↓reduceIte, qco_cMatVec_id]
              rw [hfr.2.2 c f hne_c1 hne_act]
              rw [qcoBlockSlice_embedBlock]; simp [hne_act]
        | succ r ih =>
            intro hr1
            have hr_lt : r < T' + 1 := by omega
            have ih' := ih (Nat.le_of_succ_le hr1)
            -- Sub-step induction over `j < q_step` (`s = r * q_step + j`)
            have hinner : ∀ (j : Nat) (hj : j < q_step),
                let hs : r * q_step + j ≤ (T' + 1) * q_step := by
                  have hmul : (r + 1) * q_step ≤ (T' + 1) * q_step := Nat.mul_le_mul_right q_step hr1
                  rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                (qcoBlockSlice (Ψ (r * q_step + j) hs) (dmActiveBlk (T' + 1)) =
                  cMatVec (Q.stepBlock.evalPrefix O j (Nat.le_of_lt hj))
                    (qcoVecCast Q.hdim (instM.runState r (stdKet j0)))) ∧
                (∀ (c : Fin (T' + 2)), 1 ≤ c.val → c.val ≤ r + 1 → c.val ≤ T' + 1 →
                  cNormSq (qcoBlockSlice (Ψ (r * q_step + j) hs) (encodePair (c, (1 : Fin 2)))) =
                    instM.stepAccProb (c.val - 1) (stdKet j0)) ∧
                (∀ (c : Fin (T' + 2)) (f : Fin 2), r + 1 < c.val →
                  qcoBlockSlice (Ψ (r * q_step + j) hs) (encodePair (c, f)) = fun _ => 0) := by
              intro j
              induction j with
              | zero =>
                  intro _
                  simpa only [Nat.add_zero, StepOracleBlock.evalPrefix] using
                    ⟨ih'.1 hr_lt, ih'.2.2.1, ih'.2.2.2⟩
              | succ j' ihj =>
                  intro hj
                  have hj'_lt : j' < q_step := Nat.lt_of_succ_lt hj
                  have ihj' := ihj hj'_lt
                  have hstep_lt : r * q_step + j' + 1 ≤ (T' + 1) * q_step := by
                    have hmul : (r + 1) * q_step ≤ (T' + 1) * q_step := Nat.mul_le_mul_right q_step hr1
                    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
                  have hdec : decodePair hq ⟨r * q_step + j', hstep_lt⟩ = (⟨r, hr_lt⟩, ⟨j', hj'_lt⟩) := by
                    have h1 : (⟨r * q_step + j', hstep_lt⟩ : Fin ((T' + 1) * q_step)) =
                        encodePair (⟨r, hr_lt⟩, ⟨j', hj'_lt⟩) := rfl
                    rw [h1, decodePair_encodePair]
                  have hst := hstep_blk (r * q_step + j') hstep_lt
                  rw [hdec] at hst
                  simp only [hj, ↓reduceIte] at hst
                  refine ⟨?_, fun c h1 hle hT => ?_, fun c f hgt => ?_⟩
                  · rw [show Ψ (r * q_step + (j' + 1)) _ = Ψ (r * q_step + j' + 1) hstep_lt from rfl, hst]
                    unfold dmLiftActive
                    rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
                    simp only [↓reduceIte, ihj'.1, StepOracleBlock.evalPrefix, qco_cMatVec_mul]
                  · rw [show Ψ (r * q_step + (j' + 1)) _ = Ψ (r * q_step + j' + 1) hstep_lt from rfl, hst]
                    unfold dmLiftActive
                    rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
                    have hne := hne_active_of_pos c 1 h1
                    simp only [hne, ↓reduceIte, qco_cMatVec_id,
                      cNormSq_cMatVec_of_unitary (oracleMat_unitary _ O), ihj'.2.1 c h1 hle hT]
                  · rw [show Ψ (r * q_step + (j' + 1)) _ = Ψ (r * q_step + j' + 1) hstep_lt from rfl, hst]
                    unfold dmLiftActive
                    rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
                    have hne := hne_active_of_pos c f (by omega)
                    simp only [hne, ↓reduceIte, ihj'.2.2 c f hgt, qco_cMatVec_zero]
            -- Final sub-step `jLast = q_step - 1`
            let jLast := q_step - 1
            have hjLast_lt : jLast < q_step := by omega
            have hjLast_eq : jLast + 1 = q_step := by omega
            have hinnerLast := hinner jLast hjLast_lt
            have hs_eq : r * q_step + jLast + 1 = (r + 1) * q_step := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have hstep_end : r * q_step + jLast + 1 ≤ (T' + 1) * q_step := by
              rw [hs_eq]; exact Nat.mul_le_mul_right q_step hr1
            have hdec : decodePair hq ⟨r * q_step + jLast, hstep_end⟩ = (⟨r, hr_lt⟩, ⟨jLast, hjLast_lt⟩) := by
              have h1 : (⟨r * q_step + jLast, hstep_end⟩ : Fin ((T' + 1) * q_step)) =
                  encodePair (⟨r, hr_lt⟩, ⟨jLast, hjLast_lt⟩) := rfl
              rw [h1, decodePair_encodePair]
            have hst := hstep_blk (r * q_step + jLast) hstep_end
            rw [hdec] at hst
            have hnot_lt : ¬ (jLast + 1 < q_step) := by omega
            simp only [hnot_lt, ↓reduceIte] at hst
            let vMid := cMatVec (dmLiftActive (T' + 1) (Q.stepBlock.V_post ⟨jLast, hjLast_lt⟩))
              (cMatVec (qcoBlockDiag (fun _ => oracleMat (Q.stepBlock.whichOracle ⟨jLast, hjLast_lt⟩) O))
                (Ψ (r * q_step + jLast) (Nat.le_of_succ_le hstep_end)))
            have hvMid_act : qcoBlockSlice vMid (dmActiveBlk (T' + 1)) =
                qcoVecCast Q.hdim (cMatVec instM.U_step (instM.runState r (stdKet j0))) := by
              dsimp only [vMid, dmLiftActive]
              rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
              simp only [↓reduceIte, hinnerLast.1]
              have hpref : matMul (Q.stepBlock.V_post ⟨jLast, hjLast_lt⟩)
                  (matMul (oracleMat (Q.stepBlock.whichOracle ⟨jLast, hjLast_lt⟩) O)
                    (Q.stepBlock.evalPrefix O jLast (Nat.le_of_lt hjLast_lt))) =
                  Q.stepBlock.evalMat O := by
                unfold StepOracleBlock.evalMat
                have hcast_pref : ∀ (n1 n2 : Nat) (h1 : n1 ≤ q_step) (h2 : n2 ≤ q_step), n1 = n2 →
                    Q.stepBlock.evalPrefix O n1 h1 = Q.stepBlock.evalPrefix O n2 h2 := by
                  intro n1 n2 h1 h2 heq; subst heq; rfl
                rw [← hcast_pref (jLast + 1) q_step (by omega) (Nat.le_refl q_step) hjLast_eq]
                rfl
              rw [← qco_cMatVec_mul, ← qco_cMatVec_mul, matMul_assoc, hpref]
              dsimp only [instM, OracleQCLMachine.instantiate]
              rw [qcoVecCast_cMatVec]
              have hmc : matCast Q.hdim (matCast Q.hdim.symm (Q.stepBlock.evalMat O)) =
                  Q.stepBlock.evalMat O := by funext a b; simp [matCast]
              rw [hmc]
            have hvMid_frozen : ∀ (c : Fin (T' + 2)), 1 ≤ c.val → c.val ≤ r + 1 → c.val ≤ T' + 1 →
                cNormSq (qcoBlockSlice vMid (encodePair (c, (1 : Fin 2)))) =
                  instM.stepAccProb (c.val - 1) (stdKet j0) := by
              intro c h1 hle hT
              dsimp only [vMid, dmLiftActive]
              rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
              have hne := hne_active_of_pos c 1 h1
              simp only [hne, ↓reduceIte, qco_cMatVec_id,
                cNormSq_cMatVec_of_unitary (oracleMat_unitary _ O), hinnerLast.2.1 c h1 hle hT]
            have hvMid_zero : ∀ (c : Fin (T' + 2)) (f : Fin 2), r + 1 < c.val →
                qcoBlockSlice vMid (encodePair (c, f)) = fun _ => 0 := by
              intro c f hgt
              dsimp only [vMid, dmLiftActive]
              rw [qcoBlockSlice_blockDiag_cMatVec, qcoBlockSlice_blockDiag_cMatVec]
              have hne := hne_active_of_pos c f (by omega)
              simp only [hne, ↓reduceIte, hinnerLast.2.2 c f hgt, qco_cMatVec_zero]
            have hΨ_eq : Ψ ((r + 1) * q_step) (Nat.mul_le_mul_right q_step hr1) =
                Ψ (r * q_step + jLast + 1) hstep_end :=
              hcast_Ψ _ _ _ _ hs_eq.symm
            rw [hΨ_eq, hst]
            by_cases hr_next : r + 1 < T' + 1
            · -- Intermediate round `r + 1 < T' + 1`: freeze step `r + 1` and apply `V_pre`
              simp only [hr_next, ↓reduceDIte]
              have hΨ_mid : cMatVec (matMul (dmLiftActive (T' + 1) Q.stepBlock.V_pre)
                  (matMul (dmFreezeMat Q ⟨r + 1, hr_next⟩)
                    (dmLiftActive (T' + 1) (Q.stepBlock.V_post ⟨jLast, hjLast_lt⟩))))
                  (cMatVec (qcoBlockDiag (fun _ => oracleMat (Q.stepBlock.whichOracle ⟨jLast, hjLast_lt⟩) O))
                    (Ψ (r * q_step + jLast) (Nat.le_of_succ_le hstep_end))) =
                  cMatVec (dmLiftActive (T' + 1) Q.stepBlock.V_pre)
                    (cMatVec (dmFreezeMat Q ⟨r + 1, hr_next⟩) vMid) := by
                rw [qco_cMatVec_mul, qco_cMatVec_mul]
              rw [hΨ_mid]
              let cTgt : Fin (T' + 2) := ⟨r + 2, Nat.succ_lt_succ hr_next⟩
              have hcTgt_gt : r + 1 < cTgt.val := Nat.lt_succ_self (r + 1)
              have hfr := dmFreezeMat_slices Q ⟨r + 1, hr_next⟩ vMid
                (hvMid_zero cTgt 0 hcTgt_gt)
                (hvMid_zero cTgt 1 hcTgt_gt)
              refine ⟨fun _ => ?_, fun heq => absurd heq (by omega), fun c h1 hle hT => ?_, fun c f hgt => ?_⟩
              · unfold dmLiftActive
                rw [qcoBlockSlice_blockDiag_cMatVec]
                simp only [↓reduceIte, hfr.1, hvMid_act, qcoVecCast_symm]
                rfl
              · unfold dmLiftActive
                rw [qcoBlockSlice_blockDiag_cMatVec]
                have hne_act := hne_active_of_pos c 1 h1
                simp only [hne_act, ↓reduceIte, qco_cMatVec_id]
                by_cases hct : c = cTgt
                · rw [hct, hfr.2.1, hvMid_act, qcoVecCast_symm, qco_cNormSq_vecCast]
                  rfl
                · have hle_prev : c.val ≤ r + 1 := by
                    have hne_v : c.val ≠ r + 2 := fun hv => hct (Fin.ext hv)
                    omega
                  rw [hfr.2.2 c 1 hct hne_act]
                  exact hvMid_frozen c h1 hle_prev hT
              · unfold dmLiftActive
                rw [qcoBlockSlice_blockDiag_cMatVec]
                have hne_act := hne_active_of_pos c f (by omega)
                have hne_ct : c ≠ cTgt := fun h => by
                  have hv := congrArg Fin.val h; dsimp only [cTgt] at hv; omega
                simp only [hne_act, ↓reduceIte, qco_cMatVec_id, hfr.2.2 c f hne_ct hne_act]
                exact hvMid_zero c f (by omega)
            · -- Final round `r + 1 = T' + 1`: `vMid` is the final state.
              simp only [hr_next, ↓reduceDIte]
              have hr_eq : r = T' := by omega
              refine ⟨fun hlt => hlt.elim, fun _ => ?_, fun c h1 hle hT => ?_, fun c f hgt => ?_⟩
              · rw [hvMid_act, hr_eq]
              · exact hvMid_frozen c h1 (by omega) hT
              · exact hvMid_zero c f (by omega)
      -- Conclude at `r = T' + 1`.
      have hfinal := hround_inv (T' + 1) (Nat.le_refl (T' + 1))
      have hact_fin : qcoBlockSlice (qcoVecCast h_assoc (A.stateAt O ((T' + 1) * q_step) (Nat.le_refl _)))
          (dmActiveBlk (T' + 1)) =
          qcoVecCast Q.hdim (cMatVec instM.U_step (instM.runState T' (stdKet j0))) :=
        hfinal.2.1 rfl
      have hfrz_fin : ∀ (m : Fin (T' + 1)),
          cNormSq (qcoBlockSlice (qcoVecCast h_assoc (A.stateAt O ((T' + 1) * q_step) (Nat.le_refl _)))
            (encodePair (m.succ, (1 : Fin 2)))) = instM.stepAccProb m.val (stdKet j0) := by
        intro m
        have hm := hfinal.2.2.1 m.succ (Nat.succ_le_succ (Nat.zero_le m.val))
          (Nat.le_succ_of_le (Nat.succ_le_of_lt m.isLt)) (Nat.succ_le_of_lt m.isLt)
        simpa using hm
      -- Split `finSum` over `c : Fin (T' + 2)` into `c = 0` plus `c = m.succ` (`m : Fin (T' + 1)`).
      have hsum_succ : ∀ {n : Nat} (g : Fin (n + 1) → R),
          finSum g = g ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun m : Fin n => g m.succ) := by
        intro n
        induction n with
        | zero => intro g; simp [finSum, zero_add, add_zero]
        | succ n ih =>
            intro g
            change finSum (fun i : Fin (n + 1) => g i.castSucc) + g (Fin.last (n + 1)) =
              g ⟨0, Nat.zero_lt_succ (n + 1)⟩ +
                (finSum (fun m : Fin n => g m.castSucc.succ) + g (Fin.last n).succ)
            rw [ih (fun i : Fin (n + 1) => g i.castSucc), add_assoc]
            rfl
      rw [hsum_succ]
      have htail : finSum (fun m : Fin (T' + 1) =>
          if m.succ.val = 0 then
            cNormSq (cleanMaskVec Q.isAcc (cleanMaskVec Q.isHalt
              (qcoVecCast Q.hdim.symm (qcoBlockSlice (qcoVecCast h_assoc
                (A.stateAt O ((T' + 1) * q_step) (Nat.le_refl _))) (dmActiveBlk (T' + 1))))))
          else
            cNormSq (qcoBlockSlice (qcoVecCast h_assoc
              (A.stateAt O ((T' + 1) * q_step) (Nat.le_refl _))) (encodePair (m.succ, (1 : Fin 2))))) =
          finSum (fun m : Fin (T' + 1) => instM.stepAccProb m.val (stdKet j0)) := by
        apply finSum_congr; intro m
        have hne : m.succ.val ≠ 0 := Nat.succ_ne_zero m.val
        simp only [hne, ↓reduceIte]
        exact hfrz_fin m
      rw [htail]
      simp only [↓reduceIte, hact_fin, qcoVecCast_symm]
      rw [add_comm]
      change finSum (fun m : Fin (T' + 1) => instM.stepAccProb m.val (stdKet j0)) +
          instM.stepAccProb (T' + 1) (stdKet j0) =
        finSum (fun m : Fin (T' + 1) => instM.stepAccProb m.castSucc.val (stdKet j0)) +
          instM.stepAccProb (Fin.last (T' + 1)).val (stdKet j0)
      rfl

end DeferredMeasurementCompilation

end OracleQCLCompiler

/-! #### Part 2D: Unconditional End-to-End `CL^O ⊈ QCL^O` Separation -/

section EndToEndCLvsQCLSeparation

/-- **Unconditional Relativized `QCL^O` Clean-Space Lower Bound (`oracle_qcl_clean_dim_lower_bound`)**:
    Over any `[LinearOrderedCommRing R]` (`100%` `Classical.choice`-free, zero `sorryAx`),
    for any `M < N0`, any catalyst dimension `D_c > 0`, and any relativized `OracleQCLMachine`
    `Q` (making `q_step` mixed queries to `(U_{O_ans}, U_Π)` per step, with `cNormSq Q.s0 ≠ 0`),
    if on every `O : OracleSlice N0 M` there exists SOME arbitrary finite halting time `T_bound`
    at which `Q.instantiate O` restores the catalyst (pure-state OR single-EPR) and decides
    `O.a_bit` with exact `0` error, then unconditionally:
      **`M + 1 ≤ 2 * (D_s * q_step)`**. -/
theorem oracle_qcl_clean_dim_lower_bound
    {R : Type} [LinearOrderedCommRing R] {N0 M D_s D_c D_work q_step : Nat}
    (hMN : M < N0) (hDc : 0 < D_c)
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R)
    (hC : cNormSq Q.s0 ≠ 0)
    (hDecide : ∀ O : OracleSlice N0 M,
      ∃ T_bound : Nat,
        (Q.instantiate O).RestoresCatalystPure T_bound ∧
        (O.a_bit = true → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
        (O.a_bit = false → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0)) :
    M + 1 ≤ 2 * (D_s * q_step) := by
  -- First reduce every oracle's arbitrary `T_bound` to the UNIFORM horizon `D_s` via `BFM+25` Theorem 9.
  have hUnifTrue : ∀ O : OracleSlice N0 M, O.a_bit = true →
      (Q.instantiate O).totalAccProb D_s (stdKet ⟨0, hDc⟩) = cNormSq Q.s0 := by
    intro O hb
    obtain ⟨T_bound, hRest, hT, _⟩ := hDecide O
    have hT9 := qcl_worst_case_runtime_le_clean_dim (Q.instantiate O) hDc T_bound hRest
    rw [← hT9.2.2 (stdKet ⟨0, hDc⟩)]
    exact hT hb
  have hUnifFalse : ∀ O : OracleSlice N0 M, O.a_bit = false →
      (Q.instantiate O).totalAccProb D_s (stdKet ⟨0, hDc⟩) = 0 := by
    intro O hb
    obtain ⟨T_bound, hRest, _, hF⟩ := hDecide O
    have hT9 := qcl_worst_case_runtime_le_clean_dim (Q.instantiate O) hDc T_bound hRest
    rw [← hT9.2.2 (stdKet ⟨0, hDc⟩)]
    exact hF hb
  cases q_step with
  | zero =>
      -- Zero queries per step: `Q.stepBlock.evalMat O = Q.stepBlock.V_pre` is independent of `O`.
      exfalso
      let m0 : Fin N0 → Option (Fin M) := fun _ => none
      have hinj0 : IsMatchingInj m0 := fun _ _ _ h _ => by cases h
      let O1 := oracleSliceOfMatching true m0 hinj0
      let O0 := oracleSliceOfMatching false m0 hinj0
      have hInstEq : Q.instantiate O1 = Q.instantiate O0 := rfl
      have h1 := hUnifTrue O1 rfl
      have h0 := hUnifFalse O0 rfl
      rw [hInstEq, h0] at h1
      exact hC h1.symm
  | succ q' =>
      let A := compileOracleQCLToMixedAlg Q hDc (Nat.zero_lt_succ q') D_s
      have hATrue : ∀ O : OracleSlice N0 M, O.a_bit = true → A.acceptProb O = cNormSq Q.s0 := by
        intro O hb
        rw [compileOracleQCLToMixedAlg_acceptProb_eq Q hDc (Nat.zero_lt_succ q') D_s O]
        exact hUnifTrue O hb
      have hAFalse : ∀ O : OracleSlice N0 M, O.a_bit = false → A.acceptProb O = 0 := by
        intro O hb
        rw [compileOracleQCLToMixedAlg_acceptProb_eq Q hDc (Nat.zero_lt_succ q') D_s O]
        exact hUnifFalse O hb
      exact no_T_query_mixed_eqp_alg_solves_oracleSlice hMN A (cNormSq Q.s0) hC hATrue hAFalse

/-- Single-EPR version of `oracle_qcl_clean_dim_lower_bound`: restoring just the single maximally
    entangled state `|Ω⟩_{CR}` yields the exact same unconditional `M + 1 ≤ 2 * (D_s * q_step)` bound. -/
theorem oracle_qcl_clean_dim_lower_bound_epr
    {R : Type} [LinearOrderedCommRing R] {N0 M D_s D_c D_work q_step : Nat}
    (hMN : M < N0) (hDc : 0 < D_c)
    (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R)
    (hC : cNormSq Q.s0 ≠ 0)
    (hDecide : ∀ O : OracleSlice N0 M,
      ∃ T_bound : Nat,
        (Q.instantiate O).RestoresCatalystEPR T_bound ∧
        (O.a_bit = true → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
        (O.a_bit = false → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0)) :
    M + 1 ≤ 2 * (D_s * q_step) :=
  oracle_qcl_clean_dim_lower_bound hMN hDc Q hC (fun O => by
    obtain ⟨T_bound, hEPR, hT, hF⟩ := hDecide O
    exact ⟨T_bound, (Q.instantiate O).restoresPure_of_restoresEPR hDc T_bound hEPR, hT, hF⟩)

/-- Arithmetic witness: `2^n < 2^(4n) - 2^n` for every `n ≥ 1`. -/
theorem oracleSlice_size_lt (n : Nat) (hn : 1 ≤ n) :
    2 ^ n < 2 ^ (4 * n) - 2 ^ n := by
  have h4n : 2 ^ (4 * n) = 2 ^ n * 2 ^ (3 * n) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3n : 8 ≤ 2 ^ (3 * n) := by
    have hle : 3 ≤ 3 * n := by omega
    exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hle)
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hprod : 2 ^ n * 8 ≤ 2 ^ n * 2 ^ (3 * n) := Nat.mul_le_mul_left (2 ^ n) h3n
  rw [← h4n] at hprod
  omega

/-- **Flagship End-to-End Unconditional Separation (`cl_separates_from_qcl_on_oracleSlice`)**:
    For every `n ≥ 1`, on the explicit `4n`-bit catalytic involution oracle family
    `OracleSlice (2^(4n) - 2^n) (2^n)`:
    1. **`CL^O` Upper Bound**: `clOracleAlg` decides `O.a_bit` with exact `0` error AND restores
       every catalytic tape `τ ∈ Fin N0 ⊕ Fin M` identically.
    2. **`QCL^O` Lower Bound**: NO exact `OracleQCLMachine` with clean dimension `D_s`, arbitrary
       catalyst dimension `D_c > 0`, `q_step` mixed queries to `(U_{O_ans}, U_Π)` per step,
       arbitrary finite halting times `T_bound(O)`, and `2 * (D_s * q_step) ≤ 2^n` can decide
       `OracleSlice (2^(4n) - 2^n) (2^n)` with exact catalyst restoration (pure-state or single-EPR)
       over any `[LinearOrderedCommRing R]`. -/
theorem cl_separates_from_qcl_on_oracleSlice (n : Nat) (hn : 1 ≤ n) :
    let N0 := 2 ^ (4 * n) - 2 ^ n
    let M := 2 ^ n
    let hMN : M < N0 := oracleSlice_size_lt n hn
    (∀ (O : OracleSlice N0 M) (tau : Fin N0 ⊕ Fin M),
      clOracleAlg hMN O tau = (O.a_bit, tau)) ∧
    (∀ {R : Type} [LinearOrderedCommRing R] {D_s D_c D_work q_step : Nat}
      (hDc : 0 < D_c) (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R),
      cNormSq Q.s0 ≠ 0 →
      2 * (D_s * q_step) ≤ M →
      ¬ (∀ O : OracleSlice N0 M,
        ∃ T_bound : Nat,
          (Q.instantiate O).RestoresCatalystPure T_bound ∧
          (O.a_bit = true → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
          (O.a_bit = false → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0))) := by
  intro N0 M hMN
  refine ⟨fun O tau => cl_oracle_alg_correct_and_restores hMN O tau, ?_⟩
  intro R _ D_s D_c D_work q_step hDc Q hC hSmall hDecide
  have hLB := oracle_qcl_clean_dim_lower_bound hMN hDc Q hC hDecide
  omega

end EndToEndCLvsQCLSeparation

/-! ### Part 3: Operational Constant-Clean-Space Stepwise Reversible `CL^O` Machine

`clOracleAlg` above is a one-shot function. Below it is replaced by an operational machine
`clStepwiseOracleMachine` with clean register `Fin 16`, catalyst `Fin (N0 + M)`, one oracle call
per step, and a reversible step with explicit inverse. The clean register holds one of eight
controller phases and a half-step bit; the half-step bit turns the partial successor injection of
the controller into a total bijection of `Fin 16 × Fin (N0 + M)`. Matched catalysts are compressed
through `Π` into `Fin 2 × Fin M`, which frees an in-catalyst sweep counter `r : Fin (M + 1)` and an
in-catalyst answer slot; the packed record occupies the first `4M(M+1)` catalyst indices. -/

section StepwiseCLOracle

/-- A single classical oracle call: `O_ans` or `Π` at a point of `Fin N0 ⊕ Fin M`. -/
inductive CLOQuery (N0 M : Nat) where
  | ans (x : Fin N0 ⊕ Fin M)
  | pi (x : Fin N0 ⊕ Fin M)

/-- Reply of one oracle call: `inl (O_ans x)` or `inr (Π x)`. -/
abbrev CLOReply (N0 M : Nat) : Type := Option Bool ⊕ (Fin N0 ⊕ Fin M)

def CLOQuery.answer {N0 M : Nat} (O : OracleSlice N0 M) : CLOQuery N0 M → CLOReply N0 M
  | .ans x => Sum.inl (O.oAns x)
  | .pi x => Sum.inr (O.oPi x)

/-- A transition that makes at most one oracle call: `ask` chooses the (optional) query from the
    current configuration alone, `cont` computes the result from the configuration and the reply.
    Neither may inspect `O` in any other way. -/
def cloOneQuery {X Y : Type} {N0 M : Nat} (ask : X → Option (CLOQuery N0 M))
    (cont : X → Option (CLOReply N0 M) → Y) (O : OracleSlice N0 M) (x : X) : Y :=
  cont x ((ask x).map (CLOQuery.answer O))

/-- Operational stepwise reversible classical catalytic oracle machine with clean register `Fin D_s`
    and catalytic register `Fin D_c`, uniform in the oracle `O : OracleSlice N0 M`. One step and one
    inverse step each make at most one call to `O.oAns` or `O.oPi`, and for every oracle the step is a
    bijection of `Fin D_s × Fin D_c` with the explicit inverse step. -/
structure StepwiseCLOracleMachine (D_s D_c N0 M : Nat) where
  s0 : Fin D_s
  isHalted : Fin D_s → Bool
  readAns : Fin D_s → Bool
  ask : Fin D_s × Fin D_c → Option (CLOQuery N0 M)
  cont : Fin D_s × Fin D_c → Option (CLOReply N0 M) → Fin D_s × Fin D_c
  askInv : Fin D_s × Fin D_c → Option (CLOQuery N0 M)
  contInv : Fin D_s × Fin D_c → Option (CLOReply N0 M) → Fin D_s × Fin D_c
  inv_step : ∀ (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c),
    cloOneQuery askInv contInv O (cloOneQuery ask cont O st) = st
  step_inv : ∀ (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c),
    cloOneQuery ask cont O (cloOneQuery askInv contInv O st) = st

namespace StepwiseCLOracleMachine

variable {D_s D_c N0 M : Nat} (Mc : StepwiseCLOracleMachine D_s D_c N0 M)

def step (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c) : Fin D_s × Fin D_c :=
  cloOneQuery Mc.ask Mc.cont O st

def stepInv (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c) : Fin D_s × Fin D_c :=
  cloOneQuery Mc.askInv Mc.contInv O st

theorem stepInv_step (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c) :
    Mc.stepInv O (Mc.step O st) = st := Mc.inv_step O st

theorem step_stepInv (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c) :
    Mc.step O (Mc.stepInv O st) = st := Mc.step_inv O st

/-- `t`-step run. -/
def run (Mc : StepwiseCLOracleMachine D_s D_c N0 M) (O : OracleSlice N0 M) :
    Nat → Fin D_s × Fin D_c → Fin D_s × Fin D_c
  | 0, st => st
  | t + 1, st => Mc.step O (run Mc O t st)

theorem run_add (O : OracleSlice N0 M) (st : Fin D_s × Fin D_c) (k l : Nat) :
    Mc.run O (k + l) st = Mc.run O l (Mc.run O k st) := by
  induction l with
  | zero => rfl
  | succ l ih =>
      show Mc.step O (Mc.run O (k + l) st) = Mc.step O (Mc.run O l (Mc.run O k st))
      rw [ih]

/-- Started on `(s0, τ)`, the machine is first halted at time `T`, outputs `b`, and the catalyst
    is exactly `τ` again. -/
def HaltsRestoring (O : OracleSlice N0 M) (τ : Fin D_c) (T : Nat) (b : Bool) : Prop :=
  (Mc.run O T (Mc.s0, τ)).2 = τ ∧
  Mc.isHalted (Mc.run O T (Mc.s0, τ)).1 = true ∧
  Mc.readAns (Mc.run O T (Mc.s0, τ)).1 = b ∧
  ∀ t, t < T → Mc.isHalted (Mc.run O t (Mc.s0, τ)).1 = false

end StepwiseCLOracleMachine

/-! #### The constant-clean-space controller -/

/-- Controller phases: start, compress, forward sweep, backward sweep, uncompress carrying the
    answer, halted carrying the answer. -/
inductive SclPhase where
  | start
  | comp
  | fwd
  | bwd
  | unc (a : Bool)
  | halt (a : Bool)
  deriving DecidableEq

def SclPhase.idx : SclPhase → Fin 8
  | .start => 0
  | .comp => 1
  | .fwd => 2
  | .bwd => 3
  | .unc false => 4
  | .unc true => 5
  | .halt false => 6
  | .halt true => 7

def SclPhase.ofIdx (i : Fin 8) : SclPhase :=
  match i.val with
  | 0 => .start
  | 1 => .comp
  | 2 => .fwd
  | 3 => .bwd
  | 4 => .unc false
  | 5 => .unc true
  | 6 => .halt false
  | _ => .halt true

theorem SclPhase.ofIdx_idx (p : SclPhase) : SclPhase.ofIdx p.idx = p := by
  cases p with
  | unc a => cases a <;> rfl
  | halt a => cases a <;> rfl
  | _ => rfl

theorem SclPhase.idx_ofIdx (i : Fin 8) : (SclPhase.ofIdx i).idx = i := by
  revert i; decide

def SclPhase.isHalt : SclPhase → Bool
  | .halt _ => true
  | _ => false

theorem scl_dite_pos {c : Prop} [Decidable c] {α : Type} {t : c → α} {e : ¬ c → α}
    (h : c) : dite c t e = t h := by
  split
  · rfl
  · contradiction

theorem scl_ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

theorem scl_ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

theorem scl_dite_neg {c : Prop} [Decidable c] {α : Type} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : dite c t e = e h := by
  split
  · contradiction
  · rfl

variable {N0 M : Nat}

/-- Decoding of the catalyst `Fin (N0 + M)` as `Fin N0 ⊕ Fin M`. -/
def sclDec (τ : Fin (N0 + M)) : Fin N0 ⊕ Fin M :=
  if h : τ.val < N0 then Sum.inl ⟨τ.val, h⟩ else Sum.inr ⟨τ.val - N0, by have := τ.isLt; omega⟩

def sclEnc : Fin N0 ⊕ Fin M → Fin (N0 + M)
  | Sum.inl u => ⟨u.val, by have := u.isLt; omega⟩
  | Sum.inr s => ⟨N0 + s.val, by have := s.isLt; omega⟩

theorem sclDec_enc (x : Fin N0 ⊕ Fin M) : sclDec (sclEnc x) = x := by
  cases x with
  | inl u => simp [sclEnc, sclDec, u.isLt]
  | inr s =>
      unfold sclEnc sclDec
      rw [scl_dite_neg (show ¬ (N0 + s.val < N0) by omega)]
      exact congrArg Sum.inr (Fin.ext (show N0 + s.val - N0 = s.val by omega))

theorem sclEnc_dec (τ : Fin (N0 + M)) : sclEnc (sclDec τ) = τ := by
  unfold sclDec
  by_cases h : τ.val < N0
  · rw [scl_dite_pos h]; rfl
  · rw [scl_dite_neg h]
    exact Fin.ext (show N0 + (τ.val - N0) = τ.val by omega)

/-- Packed-region dimension: `(tag, answer, s, r) ∈ Fin 2 × Fin 2 × Fin M × Fin (M + 1)`. -/
abbrev sclPackDim (M : Nat) : Nat := 2 * 2 * M * (M + 1)

def sclPack (hPack : sclPackDim M ≤ N0 + M) (c a : Fin 2) (s : Fin M) (r : Fin (M + 1)) :
    Fin (N0 + M) :=
  ⟨(encodePair (encodePair (encodePair (c, a), s), r)).val,
    Nat.lt_of_lt_of_le (encodePair (encodePair (encodePair (c, a), s), r)).isLt hPack⟩

def sclUnpack (τ : Fin (N0 + M)) : Option (Fin 2 × Fin 2 × Fin M × Fin (M + 1)) :=
  if h : τ.val < sclPackDim M then
    some ((splitIdx (splitIdx (splitIdx (⟨τ.val, h⟩ : Fin (sclPackDim M))).1).1).1,
      (splitIdx (splitIdx (splitIdx (⟨τ.val, h⟩ : Fin (sclPackDim M))).1).1).2,
      (splitIdx (splitIdx (⟨τ.val, h⟩ : Fin (sclPackDim M))).1).2,
      (splitIdx (⟨τ.val, h⟩ : Fin (sclPackDim M))).2)
  else none

theorem sclUnpack_pack (hPack : sclPackDim M ≤ N0 + M) (c a : Fin 2) (s : Fin M) (r : Fin (M + 1)) :
    sclUnpack (sclPack hPack c a s r) = some (c, a, s, r) := by
  unfold sclUnpack sclPack
  rw [scl_dite_pos (encodePair (encodePair (encodePair (c, a), s), r)).isLt]
  simp only [Fin.eta, splitIdx_encodePair]

theorem sclPack_of_unpack (hPack : sclPackDim M ≤ N0 + M) {τ : Fin (N0 + M)}
    {c a : Fin 2} {s : Fin M} {r : Fin (M + 1)} (h : sclUnpack τ = some (c, a, s, r)) :
    sclPack hPack c a s r = τ := by
  unfold sclUnpack at h
  by_cases hl : τ.val < sclPackDim M
  · rw [scl_dite_pos hl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hc, ha, hs, hr⟩ := h
    subst hc ha hs hr
    apply Fin.ext
    show (encodePair (encodePair (encodePair (_, _), _), _)).val = τ.val
    have heta : ∀ {α β : Type} (p : α × β), (p.1, p.2) = p := fun _ => rfl
    simp only [heta, encodePair_splitIdx]
  · rw [scl_dite_neg hl] at h; cases h

def sclB2F (b : Bool) : Fin 2 := if b then 1 else 0
def sclF2B (a : Fin 2) : Bool := decide (a.val = 1)

theorem sclF2B_B2F (b : Bool) : sclF2B (sclB2F b) = b := by cases b <;> rfl
theorem sclB2F_F2B (a : Fin 2) : sclB2F (sclF2B a) = a := by revert a; decide

/-- Sweep query at the probe point `inl r` (no call when `r ≥ N0`). -/
def sclSweepAsk (r : Nat) : Option (CLOQuery N0 M) :=
  if h : r < N0 then some (.ans (Sum.inl ⟨r, h⟩)) else none

/-- Answer value carried by a reply (`none` for a missing reply or a `⊥` answer). -/
def sclHit : Option (CLOReply N0 M) → Option Bool
  | some (Sum.inl (some b)) => some b
  | _ => none

def sclSweepQ (O : OracleSlice N0 M) (r : Nat) : Option Bool :=
  if h : r < N0 then O.oAns (Sum.inl ⟨r, h⟩) else none

theorem sclHit_sweep (O : OracleSlice N0 M) (r : Nat) :
    sclHit ((sclSweepAsk (N0 := N0) (M := M) r).map (CLOQuery.answer O)) = sclSweepQ O r := by
  unfold sclSweepAsk sclSweepQ
  by_cases h : r < N0
  · rw [scl_dite_pos h, scl_dite_pos h]
    simp only [Option.map, CLOQuery.answer]
    cases O.oAns (Sum.inl ⟨r, h⟩) <;> rfl
  · rw [scl_dite_neg h, scl_dite_neg h]; rfl

/-! ##### Successor relation -/

def sclSuccAsk : SclPhase × Fin (N0 + M) → Option (CLOQuery N0 M)
  | (.start, τ) => some (.ans (sclDec τ))
  | (.comp, τ) => some (.pi (sclDec τ))
  | (.fwd, τ) =>
      match sclUnpack τ with
      | some (_, _, _, r) => sclSweepAsk r.val
      | none => none
  | (.bwd, τ) =>
      match sclUnpack τ with
      | some (c, _, s, r) =>
          if r.val = 0 then (if c.val = 0 then none else some (.pi (Sum.inr s)))
          else sclSweepAsk (r.val - 1)
      | none => none
  | (.unc _, τ) => some (.ans (sclDec τ))
  | (.halt _, _) => none

def sclSuccCont (hPack : sclPackDim M ≤ N0 + M) :
    SclPhase × Fin (N0 + M) → Option (CLOReply N0 M) → Option (SclPhase × Fin (N0 + M))
  | (.start, τ), rep =>
      match rep with
      | some (Sum.inl (some a)) => some (.halt a, τ)
      | some (Sum.inl none) =>
          match sclDec τ with
          | Sum.inr s => some (.fwd, sclPack hPack 0 0 s 0)
          | Sum.inl _ => some (.comp, τ)
      | _ => none
  | (.comp, τ), rep =>
      match sclDec τ, rep with
      | Sum.inl _, some (Sum.inr (Sum.inr s)) => some (.fwd, sclPack hPack 1 0 s 0)
      | _, _ => none
  | (.fwd, τ), rep =>
      match sclUnpack τ with
      | some (c, a, s, r) =>
          if a.val = 0 then
            match sclHit rep with
            | some b => some (.bwd, sclPack hPack c (sclB2F b) s r)
            | none =>
                if h : r.val < M then some (.fwd, sclPack hPack c 0 s ⟨r.val + 1, by omega⟩)
                else none
          else none
      | none => none
  | (.bwd, τ), rep =>
      match sclUnpack τ with
      | some (c, a, s, r) =>
          if r.val = 0 then
            if c.val = 0 then some (.halt (sclF2B a), sclEnc (Sum.inr s))
            else
              match rep with
              | some (Sum.inr (Sum.inl u)) => some (.unc (sclF2B a), sclEnc (Sum.inl u))
              | _ => none
          else
            match sclHit rep with
            | none => some (.bwd, sclPack hPack c a s ⟨r.val - 1, by have := r.isLt; omega⟩)
            | some _ => none
      | none => none
  | (.unc a, τ), rep =>
      match sclDec τ, rep with
      | Sum.inl _, some (Sum.inl none) => some (.halt a, τ)
      | _, _ => none
  | (.halt _, _), _ => none

def sclSucc (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M) :
    SclPhase × Fin (N0 + M) → Option (SclPhase × Fin (N0 + M)) :=
  cloOneQuery sclSuccAsk (sclSuccCont hPack) O

/-! ##### Predecessor relation -/

def sclPredAsk : SclPhase × Fin (N0 + M) → Option (CLOQuery N0 M)
  | (.start, _) => none
  | (.comp, τ) => some (.ans (sclDec τ))
  | (.fwd, τ) =>
      match sclUnpack τ with
      | some (c, _, s, r) =>
          if r.val = 0 then (if c.val = 0 then none else some (.pi (Sum.inr s)))
          else sclSweepAsk (r.val - 1)
      | none => none
  | (.bwd, τ) =>
      match sclUnpack τ with
      | some (_, _, _, r) => sclSweepAsk r.val
      | none => none
  | (.unc _, τ) => some (.pi (sclDec τ))
  | (.halt _, τ) => some (.ans (sclDec τ))

def sclPredCont (hPack : sclPackDim M ≤ N0 + M) :
    SclPhase × Fin (N0 + M) → Option (CLOReply N0 M) → Option (SclPhase × Fin (N0 + M))
  | (.start, _), _ => none
  | (.comp, τ), rep =>
      match sclDec τ, rep with
      | Sum.inl _, some (Sum.inl none) => some (.start, τ)
      | _, _ => none
  | (.fwd, τ), rep =>
      match sclUnpack τ with
      | some (c, a, s, r) =>
          if a.val = 0 then
            if r.val = 0 then
              if c.val = 0 then some (.start, sclEnc (Sum.inr s))
              else
                match rep with
                | some (Sum.inr (Sum.inl u)) => some (.comp, sclEnc (Sum.inl u))
                | _ => none
            else
              match sclHit rep with
              | none => some (.fwd, sclPack hPack c 0 s ⟨r.val - 1, by have := r.isLt; omega⟩)
              | some _ => none
          else none
      | none => none
  | (.bwd, τ), rep =>
      match sclUnpack τ with
      | some (c, a, s, r) =>
          match sclHit rep with
          | some b => if sclB2F b = a then some (.fwd, sclPack hPack c 0 s r) else none
          | none =>
              if h : r.val < M then some (.bwd, sclPack hPack c a s ⟨r.val + 1, by omega⟩)
              else none
      | none => none
  | (.unc a, τ), rep =>
      match sclDec τ, rep with
      | Sum.inl _, some (Sum.inr (Sum.inr s)) => some (.bwd, sclPack hPack 1 (sclB2F a) s 0)
      | _, _ => none
  | (.halt a, τ), rep =>
      match rep with
      | some (Sum.inl (some a')) => if a' = a then some (.start, τ) else none
      | some (Sum.inl none) =>
          match sclDec τ with
          | Sum.inr s => some (.bwd, sclPack hPack 0 (sclB2F a) s 0)
          | Sum.inl _ => some (.unc a, τ)
      | _ => none

def sclPred (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M) :
    SclPhase × Fin (N0 + M) → Option (SclPhase × Fin (N0 + M)) :=
  cloOneQuery sclPredAsk (sclPredCont hPack) O

theorem scl_fin2_of_ne {c : Fin 2} (h : ¬ c.val = 0) : c = 1 := Fin.ext (by have := c.isLt; show c.val = 1; omega)
theorem scl_fin2_of_eq {c : Fin 2} (h : c.val = 0) : c = 0 := Fin.ext h

theorem scl_oPi_oPi (O : OracleSlice N0 M) {x y : Fin N0 ⊕ Fin M} (h : O.oPi x = y) : O.oPi y = x := by
  rw [← h]; exact O.oPi_involutive x

theorem sclSucc_pred (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (x y : SclPhase × Fin (N0 + M)) (h : sclSucc hPack O x = some y) :
    sclPred hPack O y = some x := by
  rcases x with ⟨p, τ⟩
  cases p with
  | start =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases ha : O.oAns z with
      | some a =>
          rw [ha] at h; cases h
          simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclDec_enc, ha]
      | none =>
          rw [ha] at h
          cases z with
          | inr s =>
              cases h
              simp [sclPred, cloOneQuery, sclPredCont, sclUnpack_pack]
          | inl u =>
              cases h
              simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclDec_enc, ha]
  | comp =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases z with
      | inr s => cases h
      | inl u =>
          cases hp : O.oPi (Sum.inl u) with
          | inl _ => rw [hp] at h; cases h
          | inr s =>
              rw [hp] at h; cases h
              simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclUnpack_pack,
                scl_oPi_oPi O hp]
  | fwd =>
      simp only [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont] at h
      cases hu : sclUnpack τ with
      | none => rw [hu] at h; cases h
      | some q =>
          obtain ⟨c, a, s, r⟩ := q
          have hτ := sclPack_of_unpack hPack hu
          subst hτ
          simp only [sclUnpack_pack, sclHit_sweep] at h
          by_cases ha : a.val = 0
          · have ha0 := scl_fin2_of_eq ha
            subst ha0
            simp only [ha, ↓reduceIte] at h
            cases hq : sclSweepQ O r.val with
            | some b =>
                rw [hq] at h; cases h
                simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, sclUnpack_pack, sclHit_sweep, hq]
            | none =>
                rw [hq] at h
                by_cases hr : r.val < M
                · rw [scl_dite_pos hr] at h; cases h
                  have hr1 : r.val + 1 - 1 = r.val := by omega
                  simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, sclUnpack_pack, sclHit_sweep,
                    hr1, hq]
                · rw [scl_dite_neg hr] at h; cases h
          · simp only [ha, ↓reduceIte] at h; cases h
  | bwd =>
      simp only [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont] at h
      cases hu : sclUnpack τ with
      | none => rw [hu] at h; cases h
      | some q =>
          obtain ⟨c, a, s, r⟩ := q
          have hτ := sclPack_of_unpack hPack hu
          subst hτ
          simp only [sclUnpack_pack] at h
          by_cases hr : r.val = 0
          · have hr0 : r = 0 := Fin.ext hr
            subst hr0
            by_cases hc : c.val = 0
            · have hc0 := scl_fin2_of_eq hc
              subst hc0
              simp only [hr, hc, ↓reduceIte] at h; cases h
              simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclDec_enc,
                OracleSlice.oAns, sclB2F_F2B]
            · have hc1 := scl_fin2_of_ne hc
              subst hc1
              simp only [hr, hc, ↓reduceIte, Option.map_some, CLOQuery.answer] at h
              cases hp : O.oPi (Sum.inr s) with
              | inr _ => rw [hp] at h; cases h
              | inl u =>
                  rw [hp] at h; cases h
                  simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclDec_enc,
                    scl_oPi_oPi O hp, sclB2F_F2B]
          · simp only [hr, ↓reduceIte, sclHit_sweep] at h
            cases hq : sclSweepQ O (r.val - 1) with
            | some _ => rw [hq] at h; cases h
            | none =>
                rw [hq] at h; cases h
                have hlt : r.val - 1 < M := by have := r.isLt; omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, sclUnpack_pack, sclHit_sweep, hq,
                  hlt, hr1]
  | unc a =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases z with
      | inr s => cases h
      | inl u =>
          cases ha : O.oAns (Sum.inl u) with
          | some _ => rw [ha] at h; cases h
          | none =>
              rw [ha] at h; cases h
              simp [sclPred, cloOneQuery, sclPredAsk, sclPredCont, CLOQuery.answer, sclDec_enc, ha]
  | halt a => simp [sclSucc, cloOneQuery, sclSuccCont] at h

theorem sclPred_succ (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (x y : SclPhase × Fin (N0 + M)) (h : sclPred hPack O y = some x) :
    sclSucc hPack O x = some y := by
  rcases y with ⟨p, τ⟩
  cases p with
  | start => simp [sclPred, cloOneQuery, sclPredCont] at h
  | comp =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclPred, cloOneQuery, sclPredAsk, sclPredCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases z with
      | inr s => cases h
      | inl u =>
          cases ha : O.oAns (Sum.inl u) with
          | some _ => rw [ha] at h; cases h
          | none =>
              rw [ha] at h; cases h
              simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]
  | fwd =>
      simp only [sclPred, cloOneQuery, sclPredAsk, sclPredCont] at h
      cases hu : sclUnpack τ with
      | none => rw [hu] at h; cases h
      | some q =>
          obtain ⟨c, a, s, r⟩ := q
          have hτ := sclPack_of_unpack hPack hu
          subst hτ
          simp only [sclUnpack_pack] at h
          by_cases ha : a.val = 0
          · have ha0 := scl_fin2_of_eq ha
            subst ha0
            by_cases hr : r.val = 0
            · have hr0 : r = 0 := Fin.ext hr
              subst hr0
              by_cases hc : c.val = 0
              · have hc0 := scl_fin2_of_eq hc
                subst hc0
                simp only [ha, hr, ↓reduceIte] at h; cases h
                simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc,
                  OracleSlice.oAns]
              · have hc1 := scl_fin2_of_ne hc
                subst hc1
                simp only [ha, hr, hc, ↓reduceIte, Option.map_some, CLOQuery.answer] at h
                cases hp : O.oPi (Sum.inr s) with
                | inr _ => rw [hp] at h; cases h
                | inl u =>
                    rw [hp] at h; cases h
                    simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc,
                      scl_oPi_oPi O hp]
            · simp only [ha, hr, ↓reduceIte, sclHit_sweep] at h
              cases hq : sclSweepQ O (r.val - 1) with
              | some _ => rw [hq] at h; cases h
              | none =>
                  rw [hq] at h; cases h
                  have hlt : r.val - 1 < M := by have := r.isLt; omega
                  have hr1 : r.val - 1 + 1 = r.val := by omega
                  simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep,
                    hq, hlt, hr1]
          · simp only [ha, ↓reduceIte] at h; cases h
  | bwd =>
      simp only [sclPred, cloOneQuery, sclPredAsk, sclPredCont] at h
      cases hu : sclUnpack τ with
      | none => rw [hu] at h; cases h
      | some q =>
          obtain ⟨c, a, s, r⟩ := q
          have hτ := sclPack_of_unpack hPack hu
          subst hτ
          simp only [sclUnpack_pack, sclHit_sweep] at h
          cases hq : sclSweepQ O r.val with
          | some b =>
              rw [hq] at h
              simp only at h
              split at h
              · rename_i hb
                cases h
                subst hb
                simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep, hq]
              · cases h
          | none =>
              rw [hq] at h
              by_cases hr : r.val < M
              · rw [scl_dite_pos hr] at h; cases h
                have hr1 : r.val + 1 - 1 = r.val := by omega
                simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep,
                  hr1, hq]
              · rw [scl_dite_neg hr] at h; cases h
  | unc a =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclPred, cloOneQuery, sclPredAsk, sclPredCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases z with
      | inr s => cases h
      | inl u =>
          cases hp : O.oPi (Sum.inl u) with
          | inl _ => rw [hp] at h; cases h
          | inr s =>
              rw [hp] at h; cases h
              simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclUnpack_pack,
                scl_oPi_oPi O hp, sclF2B_B2F]
  | halt a =>
      obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
      simp only [sclPred, cloOneQuery, sclPredAsk, sclPredCont, Option.map_some, CLOQuery.answer,
        sclDec_enc] at h
      cases ha : O.oAns z with
      | some a' =>
          rw [ha] at h
          simp only at h
          split at h
          · rename_i haa
            cases h
            subst haa
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]
          · cases h
      | none =>
          rw [ha] at h
          cases z with
          | inr s =>
              cases h
              simp [sclSucc, cloOneQuery, sclSuccCont, sclUnpack_pack, sclF2B_B2F]
          | inl u =>
              cases h
              simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]

/-! ##### Half-step pairing and the reversible step on `Fin 16 × Fin (N0 + M)` -/

/-- Half-step involution pairing `(x, false)` with `(succ x, true)`; unpaired states are fixed. -/
def sclIota (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M) :
    (SclPhase × Fin (N0 + M)) × Bool → (SclPhase × Fin (N0 + M)) × Bool
  | (x, false) =>
      match sclSucc hPack O x with
      | some y => (y, true)
      | none => (x, false)
  | (y, true) =>
      match sclPred hPack O y with
      | some x => (x, false)
      | none => (y, true)

theorem sclIota_invol (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (z : (SclPhase × Fin (N0 + M)) × Bool) : sclIota hPack O (sclIota hPack O z) = z := by
  rcases z with ⟨x, b⟩
  cases b
  · cases hs : sclSucc hPack O x with
    | some y => simp [sclIota, hs, sclSucc_pred hPack O x y hs]
    | none => simp [sclIota, hs]
  · cases hp : sclPred hPack O x with
    | some w => simp [sclIota, hp, sclPred_succ hPack O w x hp]
    | none => simp [sclIota, hp]

/-- Clean control register `Fin (8 * 2)`: controller phase and half-step bit. -/
def sclCtrlEnc (p : SclPhase) (b : Bool) : Fin (8 * 2) :=
  encodePair (p.idx, if b then 1 else 0)

def sclCtrlDec (c : Fin (8 * 2)) : SclPhase × Bool :=
  (SclPhase.ofIdx (splitIdx c).1, decide ((splitIdx c).2.val = 1))

theorem sclCtrlDec_enc (p : SclPhase) (b : Bool) : sclCtrlDec (sclCtrlEnc p b) = (p, b) := by
  unfold sclCtrlDec sclCtrlEnc
  rw [splitIdx_encodePair, SclPhase.ofIdx_idx]
  cases b <;> rfl

theorem sclCtrlEnc_dec (c : Fin (8 * 2)) :
    sclCtrlEnc (sclCtrlDec c).1 (sclCtrlDec c).2 = c := by
  unfold sclCtrlDec sclCtrlEnc
  have hb : ∀ i : Fin 2, (if decide (i.val = 1) = true then (1 : Fin 2) else 0) = i := by decide
  simp only [SclPhase.idx_ofIdx, hb]
  exact encodePair_splitIdx c

def sclDecZ (st : Fin (8 * 2) × Fin (N0 + M)) : (SclPhase × Fin (N0 + M)) × Bool :=
  (((sclCtrlDec st.1).1, st.2), (sclCtrlDec st.1).2)

def sclEncZ (z : (SclPhase × Fin (N0 + M)) × Bool) : Fin (8 * 2) × Fin (N0 + M) :=
  (sclCtrlEnc z.1.1 z.2, z.1.2)

theorem sclDecZ_encZ (z : (SclPhase × Fin (N0 + M)) × Bool) : sclDecZ (sclEncZ z) = z := by
  unfold sclDecZ sclEncZ; rw [sclCtrlDec_enc]

theorem sclEncZ_decZ (st : Fin (8 * 2) × Fin (N0 + M)) : sclEncZ (sclDecZ st) = st := by
  unfold sclDecZ sclEncZ; rw [sclCtrlEnc_dec]

def sclFlip (z : (SclPhase × Fin (N0 + M)) × Bool) : (SclPhase × Fin (N0 + M)) × Bool :=
  (z.1, !z.2)

/-- Query of one machine step: the successor query on half-step bit `false`, the predecessor query
    on half-step bit `true`. -/
def sclAsk (st : Fin (8 * 2) × Fin (N0 + M)) : Option (CLOQuery N0 M) :=
  if (sclCtrlDec st.1).2 then sclPredAsk ((sclCtrlDec st.1).1, st.2)
  else sclSuccAsk ((sclCtrlDec st.1).1, st.2)

def sclCont (hPack : sclPackDim M ≤ N0 + M) (st : Fin (8 * 2) × Fin (N0 + M))
    (rep : Option (CLOReply N0 M)) : Fin (8 * 2) × Fin (N0 + M) :=
  if (sclCtrlDec st.1).2 then
    match sclPredCont hPack ((sclCtrlDec st.1).1, st.2) rep with
    | some x => (sclCtrlEnc x.1 true, x.2)
    | none => (sclCtrlEnc (sclCtrlDec st.1).1 false, st.2)
  else
    match sclSuccCont hPack ((sclCtrlDec st.1).1, st.2) rep with
    | some y => (sclCtrlEnc y.1 false, y.2)
    | none => (sclCtrlEnc (sclCtrlDec st.1).1 true, st.2)

def sclAskInv (st : Fin (8 * 2) × Fin (N0 + M)) : Option (CLOQuery N0 M) :=
  if (sclCtrlDec st.1).2 then sclSuccAsk ((sclCtrlDec st.1).1, st.2)
  else sclPredAsk ((sclCtrlDec st.1).1, st.2)

def sclContInv (hPack : sclPackDim M ≤ N0 + M) (st : Fin (8 * 2) × Fin (N0 + M))
    (rep : Option (CLOReply N0 M)) : Fin (8 * 2) × Fin (N0 + M) :=
  if (sclCtrlDec st.1).2 then
    match sclSuccCont hPack ((sclCtrlDec st.1).1, st.2) rep with
    | some y => (sclCtrlEnc y.1 true, y.2)
    | none => (sclCtrlEnc (sclCtrlDec st.1).1 false, st.2)
  else
    match sclPredCont hPack ((sclCtrlDec st.1).1, st.2) rep with
    | some x => (sclCtrlEnc x.1 false, x.2)
    | none => (sclCtrlEnc (sclCtrlDec st.1).1 true, st.2)

theorem scl_step_eq (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (st : Fin (8 * 2) × Fin (N0 + M)) :
    cloOneQuery sclAsk (sclCont hPack) O st = sclEncZ (sclFlip (sclIota hPack O (sclDecZ st))) := by
  rcases st with ⟨c, τ⟩
  obtain ⟨⟨p, b⟩, rfl⟩ : ∃ z, c = sclCtrlEnc z.1 z.2 := ⟨sclCtrlDec c, (sclCtrlEnc_dec c).symm⟩
  cases b
  · simp only [cloOneQuery, sclAsk, sclCont, sclDecZ, sclCtrlDec_enc, Bool.false_eq_true, ↓reduceIte,
      sclIota]
    show _ = sclEncZ (sclFlip (match sclSucc hPack O (p, τ) with
      | some y => (y, true) | none => ((p, τ), false)))
    unfold sclSucc cloOneQuery
    cases sclSuccCont hPack (p, τ) (Option.map (CLOQuery.answer O) (sclSuccAsk (p, τ))) <;> rfl
  · simp only [cloOneQuery, sclAsk, sclCont, sclDecZ, sclCtrlDec_enc, ↓reduceIte, sclIota]
    show _ = sclEncZ (sclFlip (match sclPred hPack O (p, τ) with
      | some x => (x, false) | none => ((p, τ), true)))
    unfold sclPred cloOneQuery
    cases sclPredCont hPack (p, τ) (Option.map (CLOQuery.answer O) (sclPredAsk (p, τ))) <;> rfl

theorem scl_stepInv_eq (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (st : Fin (8 * 2) × Fin (N0 + M)) :
    cloOneQuery sclAskInv (sclContInv hPack) O st = sclEncZ (sclIota hPack O (sclFlip (sclDecZ st))) := by
  rcases st with ⟨c, τ⟩
  obtain ⟨⟨p, b⟩, rfl⟩ : ∃ z, c = sclCtrlEnc z.1 z.2 := ⟨sclCtrlDec c, (sclCtrlEnc_dec c).symm⟩
  cases b
  · simp only [cloOneQuery, sclAskInv, sclContInv, sclDecZ, sclFlip, sclCtrlDec_enc,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, sclIota]
    show _ = sclEncZ (match sclPred hPack O (p, τ) with
      | some x => (x, false) | none => ((p, τ), true))
    unfold sclPred cloOneQuery
    cases sclPredCont hPack (p, τ) (Option.map (CLOQuery.answer O) (sclPredAsk (p, τ))) <;> rfl
  · simp only [cloOneQuery, sclAskInv, sclContInv, sclDecZ, sclFlip, sclCtrlDec_enc, ↓reduceIte,
      Bool.not_true, sclIota]
    show _ = sclEncZ (match sclSucc hPack O (p, τ) with
      | some y => (y, true) | none => ((p, τ), false))
    unfold sclSucc cloOneQuery
    cases sclSuccCont hPack (p, τ) (Option.map (CLOQuery.answer O) (sclSuccAsk (p, τ))) <;> rfl

theorem sclFlip_flip (z : (SclPhase × Fin (N0 + M)) × Bool) : sclFlip (sclFlip z) = z := by
  rcases z with ⟨x, b⟩; cases b <;> rfl

/-- **Constant-clean-space stepwise reversible `CL^O` machine (`clStepwiseOracleMachine`)**.
    Clean register `Fin 16` (eight controller phases times one half-step bit), independent of `N0`
    and `M`; catalyst `Fin (N0 + M)`; every step and inverse step makes at most one oracle call. -/
def clStepwiseOracleMachine (hPack : sclPackDim M ≤ N0 + M) :
    StepwiseCLOracleMachine 16 (N0 + M) N0 M where
  s0 := sclCtrlEnc .start false
  isHalted c := (sclCtrlDec c).1.isHalt
  readAns c := decide ((sclCtrlDec c).1 = .halt true)
  ask := sclAsk
  cont := sclCont hPack
  askInv := sclAskInv
  contInv := sclContInv hPack
  inv_step O st := by
    rw [scl_step_eq, scl_stepInv_eq, sclDecZ_encZ, sclFlip_flip, sclIota_invol, sclEncZ_decZ]
  step_inv O st := by
    rw [scl_stepInv_eq, scl_step_eq, sclDecZ_encZ, sclIota_invol, sclFlip_flip, sclEncZ_decZ]

/-! ##### Trajectories, halting times, and catalyst restoration -/

/-- Lift of a controller configuration with half-step bit `false` to the machine register. -/
def sclLift (x : SclPhase × Fin (N0 + M)) : Fin 16 × Fin (N0 + M) := (sclCtrlEnc x.1 false, x.2)

theorem scl_step_lift (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    {x y : SclPhase × Fin (N0 + M)} (h : sclSucc hPack O x = some y) :
    (clStepwiseOracleMachine hPack).step O (sclLift x) = sclLift y := by
  show cloOneQuery sclAsk (sclCont hPack) O (sclLift x) = sclLift y
  rw [scl_step_eq]
  have hd : sclDecZ (sclLift x) = (x, false) := by
    unfold sclDecZ sclLift; rw [sclCtrlDec_enc]
  rw [hd]
  simp only [sclIota, h]
  rfl

theorem scl_succ_not_halt (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    {x y : SclPhase × Fin (N0 + M)} (h : sclSucc hPack O x = some y) : x.1.isHalt = false := by
  rcases x with ⟨p, τ⟩
  cases p with
  | halt a => simp [sclSucc, cloOneQuery, sclSuccCont] at h
  | _ => rfl

/-- `k`-step controller reachability without passing through a halted clean state. -/
def SclReach (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M) (k : Nat)
    (x y : SclPhase × Fin (N0 + M)) : Prop :=
  (clStepwiseOracleMachine hPack).run O k (sclLift x) = sclLift y ∧
  ∀ t, t < k → (clStepwiseOracleMachine hPack).isHalted
    ((clStepwiseOracleMachine hPack).run O t (sclLift x)).1 = false

theorem sclReach_zero (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (x : SclPhase × Fin (N0 + M)) : SclReach hPack O 0 x x :=
  ⟨rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

theorem sclReach_one (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    {x y : SclPhase × Fin (N0 + M)} (h : sclSucc hPack O x = some y) : SclReach hPack O 1 x y := by
  refine ⟨scl_step_lift hPack O h, fun t ht => ?_⟩
  have ht0 : t = 0 := by omega
  subst ht0
  show (sclCtrlDec (sclCtrlEnc x.1 false)).1.isHalt = false
  rw [sclCtrlDec_enc]
  exact scl_succ_not_halt hPack O h

theorem sclReach_trans (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    {k l : Nat} {x y z : SclPhase × Fin (N0 + M)}
    (h1 : SclReach hPack O k x y) (h2 : SclReach hPack O l y z) : SclReach hPack O (k + l) x z := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [StepwiseCLOracleMachine.run_add, h1.1, h2.1]
  · by_cases htk : t < k
    · exact h1.2 t htk
    · obtain ⟨t', rfl⟩ : ∃ t', t = k + t' := ⟨t - k, by omega⟩
      rw [StepwiseCLOracleMachine.run_add, h1.1]
      exact h2.2 t' (by omega)

theorem sclReach_cast (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    {k k' : Nat} {x y : SclPhase × Fin (N0 + M)} (hk : k = k') (h : SclReach hPack O k x y) :
    SclReach hPack O k' x y := hk ▸ h

/-! ##### First unmatched sweep point -/

/-- First index `< n` at which `f` is `true` (`n` if there is none). -/
def sclFirstTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if sclFirstTrue f n < n then sclFirstTrue f n else if f n then n else n + 1

theorem sclFirstTrue_spec (f : Nat → Bool) : ∀ n : Nat,
    sclFirstTrue f n ≤ n ∧ (∀ r, r < sclFirstTrue f n → f r = false) ∧
      (sclFirstTrue f n < n → f (sclFirstTrue f n) = true)
  | 0 => ⟨Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => by
      obtain ⟨h1, h2, h3⟩ := sclFirstTrue_spec f n
      have hdef : sclFirstTrue f (n + 1) =
          if sclFirstTrue f n < n then sclFirstTrue f n else if f n then n else n + 1 := rfl
      rw [hdef]
      by_cases hlt : sclFirstTrue f n < n
      · rw [scl_ite_pos hlt]
        exact ⟨by omega, h2, fun _ => h3 hlt⟩
      · rw [scl_ite_neg hlt]
        cases hf : f n
        · have hv : (if false = true then n else n + 1) = n + 1 := rfl
          rw [hv]
          refine ⟨Nat.le_refl _, fun r hr => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
          by_cases hrn : r < n
          · exact h2 r (by omega)
          · have : r = n := by omega
            subst this; exact hf
        · have hv : (if true = true then n else n + 1) = n := rfl
          rw [hv]
          exact ⟨by omega, fun r hr => h2 r (by omega), fun _ => hf⟩

theorem sclFirstTrue_lt (f : Nat → Bool) (n r : Nat) (hr : r < n) (hfr : f r = true) :
    sclFirstTrue f n < n := by
  obtain ⟨h1, h2, _⟩ := sclFirstTrue_spec f n
  by_cases hlt : sclFirstTrue f n < n
  · exact hlt
  · have := h2 r (by omega)
    rw [hfr] at this; exact Bool.noConfusion this

theorem scl_oAns_some_eq (O : OracleSlice N0 M) (x : Fin N0 ⊕ Fin M) (b : Bool)
    (h : O.oAns x = some b) : b = O.a_bit := by
  cases x with
  | inr _ => simp [OracleSlice.oAns] at h
  | inl u =>
      simp only [OracleSlice.oAns] at h
      cases hm : O.matchMap u with
      | none => rw [hm] at h; exact (Option.some.inj h).symm
      | some _ => rw [hm] at h; simp at h

theorem scl_oPi_of_oAns_none (O : OracleSlice N0 M) (u : Fin N0)
    (h : O.oAns (Sum.inl u) = none) : ∃ s, O.oPi (Sum.inl u) = Sum.inr s := by
  simp only [OracleSlice.oAns] at h
  cases hm : O.matchMap u with
  | none => rw [hm] at h; cases h
  | some s => exact ⟨s, by simp [OracleSlice.oPi, hm]⟩

/-- First unmatched sweep point `r* = min {r ≤ M : O_ans (inl r) ≠ ⊥}`. -/
def sclFirst (O : OracleSlice N0 M) : Nat :=
  sclFirstTrue (fun r => (sclSweepQ O r).isSome) (M + 1)

theorem sclFirst_le (hMN : M < N0) (O : OracleSlice N0 M) : sclFirst O ≤ M := by
  obtain ⟨r, hr⟩ := O.exists_unmatched_in_prefix hMN
  have h := sclFirstTrue_lt (fun r => (sclSweepQ O r).isSome) (M + 1) r.val r.isLt (by
    show (sclSweepQ O r.val).isSome = true
    unfold sclSweepQ
    rw [scl_dite_pos (show r.val < N0 by omega), hr]; rfl)
  unfold sclFirst; omega

theorem sclFirst_hit (hMN : M < N0) (O : OracleSlice N0 M) :
    sclSweepQ O (sclFirst O) = some O.a_bit := by
  have hle := sclFirst_le hMN O
  have hs := (sclFirstTrue_spec (fun r => (sclSweepQ O r).isSome) (M + 1)).2.2
    (by unfold sclFirst at hle; omega)
  change (sclSweepQ O (sclFirst O)).isSome = true at hs
  cases hq : sclSweepQ O (sclFirst O) with
  | none => rw [hq] at hs; exact Bool.noConfusion hs
  | some b =>
      have hb : b = O.a_bit := by
        unfold sclSweepQ at hq
        by_cases hlt : sclFirst O < N0
        · rw [scl_dite_pos hlt] at hq; exact scl_oAns_some_eq O _ b hq
        · rw [scl_dite_neg hlt] at hq; cases hq
      rw [hb]

theorem sclFirst_miss (O : OracleSlice N0 M) (r : Nat) (hr : r < sclFirst O) :
    sclSweepQ O r = none := by
  have h := (sclFirstTrue_spec (fun r => (sclSweepQ O r).isSome) (M + 1)).2.1 r hr
  change (sclSweepQ O r).isSome = false at h
  cases hq : sclSweepQ O r with
  | none => rfl
  | some _ => rw [hq] at h; exact Bool.noConfusion h

/-! ##### The three sweep segments -/

theorem scl_fwd_sweep (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (c : Fin 2) (s : Fin M) : ∀ j (hj : j ≤ sclFirst O),
      SclReach hPack O j (.fwd, sclPack hPack c 0 s ⟨0, Nat.zero_lt_succ M⟩)
        (.fwd, sclPack hPack c 0 s ⟨j, by have := sclFirst_le hMN O; omega⟩)
  | 0, _ => sclReach_zero hPack O _
  | j + 1, hj => by
      have hle := sclFirst_le hMN O
      refine sclReach_trans hPack O (scl_fwd_sweep hMN hPack O c s j (by omega)) (sclReach_one hPack O ?_)
      have hmiss := sclFirst_miss O j (by omega)
      have hjM : j < M := by omega
      simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep, hmiss, hjM]

theorem scl_turn (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (c : Fin 2) (s : Fin M) :
    sclSucc hPack O (.fwd, sclPack hPack c 0 s ⟨sclFirst O, by have := sclFirst_le hMN O; omega⟩) =
      some (.bwd, sclPack hPack c (sclB2F O.a_bit) s
        ⟨sclFirst O, by have := sclFirst_le hMN O; omega⟩) := by
  have hhit := sclFirst_hit hMN O
  simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep, hhit]

theorem scl_bwd_sweep (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (c a : Fin 2) (s : Fin M) : ∀ j (hj : j ≤ sclFirst O),
      SclReach hPack O j (.bwd, sclPack hPack c a s ⟨j, by have := sclFirst_le hMN O; omega⟩)
        (.bwd, sclPack hPack c a s ⟨0, Nat.zero_lt_succ M⟩)
  | 0, _ => sclReach_zero hPack O _
  | j + 1, hj => by
      have hle := sclFirst_le hMN O
      have hstep : sclSucc hPack O (.bwd, sclPack hPack c a s ⟨j + 1, by omega⟩) =
          some (.bwd, sclPack hPack c a s ⟨j, by omega⟩) := by
        have hmiss := sclFirst_miss O j (by omega)
        simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, sclHit_sweep, hmiss]
      exact sclReach_cast hPack O (Nat.add_comm 1 j)
        (sclReach_trans hPack O (sclReach_one hPack O hstep) (scl_bwd_sweep hMN hPack O c a s j (by omega)))

/-- Halting time on catalyst `τ`: `1` if `O_ans(τ) ≠ ⊥`; `2 r* + 3` if `τ ∈ S`; `2 r* + 5` if `τ`
    is a matched point of `U` (one extra step each to compress and to uncompress through `Π`). -/
def sclHaltTime (O : OracleSlice N0 M) (τ : Fin (N0 + M)) : Nat :=
  match O.oAns (sclDec τ) with
  | some _ => 1
  | none =>
      match sclDec τ with
      | Sum.inl _ => 2 * sclFirst O + 5
      | Sum.inr _ => 2 * sclFirst O + 3

theorem scl_reach_halt (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M) (O : OracleSlice N0 M)
    (τ : Fin (N0 + M)) : SclReach hPack O (sclHaltTime O τ) (.start, τ) (.halt O.a_bit, τ) := by
  have hle := sclFirst_le hMN O
  obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
  unfold sclHaltTime
  rw [sclDec_enc]
  cases ha : O.oAns z with
  | some a =>
      have hab := scl_oAns_some_eq O z a ha
      subst hab
      apply sclReach_one
      simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]
  | none =>
      simp only
      have hz0 : (0 : Fin (M + 1)) = ⟨0, Nat.zero_lt_succ M⟩ := Fin.ext (Nat.zero_mod _)
      cases z with
      | inr s =>
          show SclReach hPack O (2 * sclFirst O + 3) _ _
          have h1 : sclSucc hPack O (.start, sclEnc (Sum.inr s)) =
              some (.fwd, sclPack hPack 0 0 s ⟨0, Nat.zero_lt_succ M⟩) := by
            rw [← hz0]
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc,
              OracleSlice.oAns]
          have h5 : sclSucc hPack O (.bwd, sclPack hPack 0 (sclB2F O.a_bit) s ⟨0, Nat.zero_lt_succ M⟩) =
              some (.halt O.a_bit, sclEnc (Sum.inr s)) := by
            simp [sclSucc, cloOneQuery, sclSuccCont, sclUnpack_pack, sclF2B_B2F]
          have hr := sclReach_trans hPack O (sclReach_trans hPack O (sclReach_trans hPack O
            (sclReach_trans hPack O (sclReach_one hPack O h1) (scl_fwd_sweep hMN hPack O 0 s (sclFirst O) (Nat.le_refl _)))
            (sclReach_one hPack O (scl_turn hMN hPack O 0 s)))
            (scl_bwd_sweep hMN hPack O 0 (sclB2F O.a_bit) s (sclFirst O) (Nat.le_refl _)))
            (sclReach_one hPack O h5)
          exact sclReach_cast hPack O (by omega) hr
      | inl u =>
          show SclReach hPack O (2 * sclFirst O + 5) _ _
          obtain ⟨s, hp⟩ := scl_oPi_of_oAns_none O u ha
          have h1 : sclSucc hPack O (.start, sclEnc (Sum.inl u)) = some (.comp, sclEnc (Sum.inl u)) := by
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]
          have h2 : sclSucc hPack O (.comp, sclEnc (Sum.inl u)) =
              some (.fwd, sclPack hPack 1 0 s ⟨0, Nat.zero_lt_succ M⟩) := by
            rw [← hz0]
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, hp]
          have h5 : sclSucc hPack O (.bwd, sclPack hPack 1 (sclB2F O.a_bit) s ⟨0, Nat.zero_lt_succ M⟩) =
              some (.unc O.a_bit, sclEnc (Sum.inl u)) := by
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, sclUnpack_pack, CLOQuery.answer,
              scl_oPi_oPi O hp, sclF2B_B2F]
          have h6 : sclSucc hPack O (.unc O.a_bit, sclEnc (Sum.inl u)) =
              some (.halt O.a_bit, sclEnc (Sum.inl u)) := by
            simp [sclSucc, cloOneQuery, sclSuccAsk, sclSuccCont, CLOQuery.answer, sclDec_enc, ha]
          have hr := sclReach_trans hPack O (sclReach_trans hPack O (sclReach_trans hPack O
            (sclReach_trans hPack O (sclReach_trans hPack O
            (sclReach_trans hPack O (sclReach_one hPack O h1) (sclReach_one hPack O h2))
            (scl_fwd_sweep hMN hPack O 1 s (sclFirst O) (Nat.le_refl _)))
            (sclReach_one hPack O (scl_turn hMN hPack O 1 s)))
            (scl_bwd_sweep hMN hPack O 1 (sclB2F O.a_bit) s (sclFirst O) (Nat.le_refl _)))
            (sclReach_one hPack O h5)) (sclReach_one hPack O h6)
          exact sclReach_cast hPack O (by omega) hr

theorem sclHaltTime_le (hMN : M < N0) (O : OracleSlice N0 M) (τ : Fin (N0 + M)) :
    sclHaltTime O τ ≤ 2 * M + 5 := by
  have := sclFirst_le hMN O
  unfold sclHaltTime
  cases O.oAns (sclDec τ) with
  | some _ => simp only; omega
  | none => cases sclDec τ <;> simp only <;> omega

/-- Halted clean state carrying the answer `b`. -/
def sclHaltCtrl (b : Bool) : Fin 16 := sclCtrlEnc (.halt b) false

/-- **Exact correctness and catalyst restoration of `clStepwiseOracleMachine`**: from `(s0, τ)` the
    machine reaches `(sclHaltCtrl O.a_bit, τ)` at time `sclHaltTime O τ ≤ 2M + 5`, is halted there for
    the first time, and reads out `O.a_bit`. -/
theorem clStepwiseOracleMachine_correct (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M)
    (O : OracleSlice N0 M) (τ : Fin (N0 + M)) :
    (clStepwiseOracleMachine hPack).run O (sclHaltTime O τ) ((clStepwiseOracleMachine hPack).s0, τ) =
        (sclHaltCtrl O.a_bit, τ) ∧
      (clStepwiseOracleMachine hPack).HaltsRestoring O τ (sclHaltTime O τ) O.a_bit ∧
      sclHaltTime O τ ≤ 2 * M + 5 := by
  have hR := scl_reach_halt hMN hPack O τ
  have hrun : (clStepwiseOracleMachine hPack).run O (sclHaltTime O τ)
      ((clStepwiseOracleMachine hPack).s0, τ) = (sclHaltCtrl O.a_bit, τ) := hR.1
  refine ⟨hrun, ⟨?_, ?_, ?_, hR.2⟩, sclHaltTime_le hMN O τ⟩
  · rw [hrun]
  · rw [hrun]
    show (sclCtrlDec (sclCtrlEnc (.halt O.a_bit) false)).1.isHalt = true
    rw [sclCtrlDec_enc]; rfl
  · rw [hrun]
    show decide ((sclCtrlDec (sclCtrlEnc (.halt O.a_bit) false)).1 = .halt true) = O.a_bit
    rw [sclCtrlDec_enc]
    cases O.a_bit <;> decide

/-! ##### Average halting time -/

/-- Injective compression of the `⊥`-configurations into `Fin (2 * M)`:
    `inr s ↦ (0, s)` and matched `inl u ↦ (1, φ(u))`. -/
def sclCompress (O : OracleSlice N0 M) (τ : Fin (N0 + M)) : Option (Fin (2 * M)) :=
  match sclDec τ with
  | Sum.inr s => some (encodePair ((0 : Fin 2), s))
  | Sum.inl u =>
      match O.matchMap u with
      | some s => some (encodePair ((1 : Fin 2), s))
      | none => none

theorem sclCompress_inr (O : OracleSlice N0 M) (s : Fin M) :
    sclCompress O (sclEnc (Sum.inr s)) = some (encodePair ((0 : Fin 2), s)) := by
  simp [sclCompress, sclDec_enc]

theorem sclCompress_inl (O : OracleSlice N0 M) (u : Fin N0) :
    sclCompress O (sclEnc (Sum.inl u)) = (O.matchMap u).map (fun s => encodePair ((1 : Fin 2), s)) := by
  simp only [sclCompress, sclDec_enc]
  cases O.matchMap u <;> rfl

theorem sclCompress_inj (O : OracleSlice N0 M) {τ1 τ2 : Fin (N0 + M)} {k : Fin (2 * M)}
    (h1 : sclCompress O τ1 = some k) (h2 : sclCompress O τ2 = some k) : τ1 = τ2 := by
  obtain ⟨z1, rfl⟩ : ∃ z, τ1 = sclEnc z := ⟨sclDec τ1, (sclEnc_dec τ1).symm⟩
  obtain ⟨z2, rfl⟩ : ∃ z, τ2 = sclEnc z := ⟨sclDec τ2, (sclEnc_dec τ2).symm⟩
  have key : ∀ z : Fin N0 ⊕ Fin M, sclCompress O (sclEnc z) = some k →
      (∃ s, z = Sum.inr s ∧ k = encodePair ((0 : Fin 2), s)) ∨
      (∃ u s, z = Sum.inl u ∧ O.matchMap u = some s ∧ k = encodePair ((1 : Fin 2), s)) := by
    intro z hz
    cases z with
    | inr s =>
        rw [sclCompress_inr] at hz
        exact Or.inl ⟨s, rfl, (Option.some.inj hz).symm⟩
    | inl u =>
        rw [sclCompress_inl] at hz
        cases hm : O.matchMap u with
        | none => rw [hm] at hz; cases hz
        | some s =>
            rw [hm] at hz
            exact Or.inr ⟨u, s, rfl, hm, (Option.some.inj hz).symm⟩
  rcases key z1 h1 with ⟨s1, rfl, hk1⟩ | ⟨u1, s1, rfl, hm1, hk1⟩ <;>
    rcases key z2 h2 with ⟨s2, rfl, hk2⟩ | ⟨u2, s2, rfl, hm2, hk2⟩
  · have hs : s1 = s2 := congrArg Prod.snd (encodePair_inj (hk1.symm.trans hk2))
    rw [hs]
  · have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst (encodePair_inj (hk1.symm.trans hk2))
    exact absurd h01 (by decide)
  · have h10 : (1 : Fin 2) = 0 := congrArg Prod.fst (encodePair_inj (hk1.symm.trans hk2))
    exact absurd h10 (by decide)
  · have hs : s1 = s2 := congrArg Prod.snd (encodePair_inj (hk1.symm.trans hk2))
    subst hs
    have hu := (O.match_inv u1 s1 hm1).symm.trans (O.match_inv u2 s1 hm2)
    rw [Option.some.inj hu]

theorem sclHaltTime_le_compress (hMN : M < N0) (O : OracleSlice N0 M) (τ : Fin (N0 + M)) :
    sclHaltTime O τ ≤ 1 + (2 * M + 4) * (if (sclCompress O τ).isSome then 1 else 0) := by
  have hle := sclFirst_le hMN O
  obtain ⟨z, rfl⟩ : ∃ z, τ = sclEnc z := ⟨sclDec τ, (sclEnc_dec τ).symm⟩
  unfold sclHaltTime sclCompress
  rw [sclDec_enc]
  cases z with
  | inr s => simp [OracleSlice.oAns]; omega
  | inl u =>
      cases hm : O.matchMap u with
      | none => simp [OracleSlice.oAns, hm]
      | some s => simp [OracleSlice.oAns, hm]; omega

/-- **Average halting time**: `∑_τ T(τ) ≤ (N0 + M) + (2M + 4) · 2M`. -/
theorem sclHaltTime_sum_le (hMN : M < N0) (O : OracleSlice N0 M) :
    htFinSumNat (fun τ => sclHaltTime O τ) ≤ (N0 + M) + (2 * M + 4) * (2 * M) := by
  let len : Fin (N0 + M) → Nat := fun τ => if (sclCompress O τ).isSome then 1 else 0
  have hsome : ∀ τ (t : Fin (len τ)), (sclCompress O τ).isSome = true := by
    intro τ t
    have ht := t.isLt
    by_cases h : (sclCompress O τ).isSome = true
    · exact h
    · have h0 : len τ = 0 := by show (if _ then 1 else 0) = 0; rw [scl_ite_neg h]
      omega
  let emit : (τ : Fin (N0 + M)) → Fin (len τ) → Fin (2 * M) :=
    fun τ t => (sclCompress O τ).get (hsome τ t)
  have hlen1 : ∀ τ, len τ ≤ 1 := by
    intro τ; show (if _ then 1 else 0) ≤ 1
    by_cases h : (sclCompress O τ).isSome = true
    · rw [scl_ite_pos h]; exact Nat.le_refl 1
    · rw [scl_ite_neg h]; omega
  have hcnt : htFinSumNat len ≤ 2 * M := by
    apply htDisjoint_segments_sum_le len emit
    intro τ1 τ2 t1 t2 heq
    have hc1 : sclCompress O τ1 = some (emit τ1 t1) := (Option.some_get (hsome τ1 t1)).symm
    have hc2 : sclCompress O τ2 = some (emit τ2 t2) := (Option.some_get (hsome τ2 t2)).symm
    rw [heq] at hc1
    have hτ := sclCompress_inj O hc1 hc2
    refine ⟨hτ, ?_⟩
    have := t1.isLt; have := t2.isLt; have := hlen1 τ1; have := hlen1 τ2
    omega
  calc htFinSumNat (fun τ => sclHaltTime O τ)
      ≤ htFinSumNat (fun τ => 1 + (2 * M + 4) * len τ) :=
        htFinSumNat_le (fun τ => sclHaltTime_le_compress hMN O τ)
    _ = (N0 + M) * 1 + (2 * M + 4) * htFinSumNat len := by
        rw [htFinSumNat_add, htFinSumNat_const, htFinSumNat_mul_left]
    _ ≤ (N0 + M) + (2 * M + 4) * (2 * M) := by
        rw [Nat.mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcnt) _

/-- Under the packing hypothesis the average halting time is at most `3`. -/
theorem sclHaltTime_sum_le_three (hMN : M < N0) (hPack : sclPackDim M ≤ N0 + M)
    (O : OracleSlice N0 M) : htFinSumNat (fun τ => sclHaltTime O τ) ≤ 3 * (N0 + M) := by
  have h := sclHaltTime_sum_le hMN O
  have e1 : (2 * M + 4) * (2 * M) = 4 * (M * M) + 8 * M := by
    rw [Nat.add_mul, Nat.mul_mul_mul_comm, Nat.mul_comm 4 (2 * M), Nat.mul_assoc]; omega
  have e2 : sclPackDim M = 4 * (M * M) + 4 * M := by
    show 2 * 2 * M * (M + 1) = _
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-! ##### Arithmetic on the `4n`-bit slice -/

theorem scl_slice_arith (n : Nat) (hn : 5 ≤ n) :
    sclPackDim (2 ^ n) ≤ (2 ^ (4 * n) - 2 ^ n) + 2 ^ n ∧ 2 * (16 * 1) ≤ 2 ^ n := by
  have h32 : 32 ≤ 2 ^ n := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨?_, by omega⟩
  have hle : 2 ^ n ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.sub_add_cancel hle]
  have h4 : 2 ^ (4 * n) = (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [h4]
  generalize 2 ^ n = X at h32 ⊢
  have hP : 32 * X ≤ X * X := Nat.mul_le_mul_right X h32
  have h8 : 8 * (X * X) ≤ (X * X) * (X * X) := Nat.mul_le_mul_right (X * X) (by omega)
  show 2 * 2 * X * (X + 1) ≤ _
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  omega

/-! ##### Same-clean-dimension separation -/

/-- **Same-clean-dimension `CL^O` versus `QCL^O` separation
    (`stepwise_cl_vs_qcl_same_clean_dim_separation`)**. For every `n ≥ 5`, on the slice
    `OracleSlice (2^(4n) - 2^n) (2^n)` with `M = 2^n`:
    1. `clStepwiseOracleMachine` has clean register `Fin 16` and catalyst `Fin (N0 + M)`, and its
       step is a bijection with explicit inverse step, each making at most one oracle call;
    2. on every oracle and every catalyst `τ` it first halts at time `T(τ) ≤ 2M + 5` in
       `(sclHaltCtrl O.a_bit, τ)`, reading out `O.a_bit` with `τ` restored exactly, and `T(τ) = 1`
       whenever `O_ans(τ) ≠ ⊥`;
    3. `∑_τ T(τ) ≤ 3 (N0 + M)`;
    4. no exact `OracleQCLMachine` with the same clean dimension `16`, one oracle query per step,
       arbitrary catalyst dimension `D_c > 0` and arbitrary halting times decides `O.a_bit` with
       pure-state catalyst restoration over any `[LinearOrderedCommRing R]`. -/
theorem stepwise_cl_vs_qcl_same_clean_dim_separation (n : Nat) (hn : 5 ≤ n) :
    let N0 := 2 ^ (4 * n) - 2 ^ n
    let M := 2 ^ n
    let hPack : sclPackDim M ≤ N0 + M := (scl_slice_arith n hn).1
    let Mc := clStepwiseOracleMachine hPack
    (∀ (O : OracleSlice N0 M) (st : Fin 16 × Fin (N0 + M)),
      Mc.stepInv O (Mc.step O st) = st ∧ Mc.step O (Mc.stepInv O st) = st) ∧
    (∀ (O : OracleSlice N0 M) (τ : Fin (N0 + M)),
      Mc.run O (sclHaltTime O τ) (Mc.s0, τ) = (sclHaltCtrl O.a_bit, τ) ∧
      Mc.HaltsRestoring O τ (sclHaltTime O τ) O.a_bit ∧
      sclHaltTime O τ ≤ 2 * M + 5 ∧
      (∀ b, O.oAns (sclDec τ) = some b → sclHaltTime O τ = 1)) ∧
    (∀ O : OracleSlice N0 M, htFinSumNat (fun τ => sclHaltTime O τ) ≤ 3 * (N0 + M)) ∧
    (∀ {R : Type} [LinearOrderedCommRing R] {D_c D_work : Nat}
      (hDc : 0 < D_c) (Q : OracleQCLMachine N0 M 16 D_c D_work 1 R),
      cNormSq Q.s0 ≠ 0 →
      ¬ (∀ O : OracleSlice N0 M,
        ∃ T_bound : Nat,
          (Q.instantiate O).RestoresCatalystPure T_bound ∧
          (O.a_bit = true → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
          (O.a_bit = false → (Q.instantiate O).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0))) := by
  intro N0 M hPack Mc
  have hMN : M < N0 := oracleSlice_size_lt n (by omega)
  refine ⟨fun O st => ⟨Mc.stepInv_step O st, Mc.step_stepInv O st⟩, fun O τ => ?_,
    fun O => sclHaltTime_sum_le_three hMN hPack O, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := clStepwiseOracleMachine_correct hMN hPack O τ
    refine ⟨h1, h2, h3, fun b hb => ?_⟩
    unfold sclHaltTime; rw [hb]
  · intro R _ D_c D_work hDc Q hC hDecide
    exact (cl_separates_from_qcl_on_oracleSlice n (by omega)).2 hDc Q hC (scl_slice_arith n hn).2 hDecide

end StepwiseCLOracle

end PvPCore
