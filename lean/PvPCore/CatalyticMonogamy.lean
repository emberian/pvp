/-
  PvPCore/CatalyticMonogamy.lean
  1. Gram rank bounds over any linearly ordered commutative ring `R` (`Int`, `Z[phi]`, `Q`, `R`):
     - fraction-free kernel (`exists_nonzero_kernel_ordered_ring`): every `r × (r + 1)` matrix
       over `R` has a nonzero kernel vector, built by division-free (Bareiss-style) elimination;
     - Gram obstruction (`no_r_by_m_pos_diag_gram_ordered_ring`): for `r < m` no `r × m` matrix
       `J` has `Jᵀ J` diagonal with positive diagonal, i.e. `m` pairwise orthogonal nonzero
       vectors do not fit in `R^r`; the `gram_rank_bound*` corollaries instantiate the row count
       `2 (2^s - 1)` (the real dimension of `CP^{2^s - 1}`) against various column counts;
     - formal Hessian factorization (`sum_sq_hessian_eq_two_gram`): for degree-`≤ 2` jets `f_α`
       vanishing at `0`, the Hessian at `0` of `Σ_α f_α²` is `2 Jᵀ J`
       (`no_pos_diag_hessian_sum_sq` combines the two).
  2. BCKLS counting core: forward determinism, first-hit halting and catalyst restoration make
     the halting trajectories `(tau, t) ↦ step^t (s0, tau)` jointly injective
     (`bckls_trajectory_injective`), so `∑_tau (T tau + 1) ≤ S * C`, together with the Markov
     tail bound and the existence of a catalyst with `T tau < S`.
  3. Specht zero-sum decoupling for classical permutations; the exact `s = 1, c = 1`
     CH-commutator AND gadget over `Z[1/sqrt 2]`, its recursion to AND and OR trees of every
     height (`chAndTree_correct`, `chOrTree_correct`), and the matching classical impossibility:
     no program of `S_4` gates and bit-flip queries on two classical wires computes
     `X^{x_1 ∧ x_2} ⊗ I` (`no_s4_classical_2wire_catalytic_and`).
-/

import PvPCore.Dyadic
import PvPCore.Catalytic

namespace PvPCore

/-! ### Part 0: Ordered-Ring Sums and Index Swaps -/

section OrderedSums

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- Zero test in a linearly ordered ring, from trichotomy (no decidability instance needed). -/
theorem eq_zero_or_ne_zero (a : R) : a = 0 ∨ a ≠ 0 := by
  rcases LinearOrderedCommRing.lt_trichotomy a 0 with h | h | h
  · exact Or.inr (LinearOrderedCommRing.ne_of_lt h)
  · exact Or.inl h
  · exact Or.inr (LinearOrderedCommRing.ne_of_lt h).symm

/-- A vector over a linearly ordered ring is identically zero or has a nonzero entry. -/
theorem forall_eq_zero_or_exists_ne_zero {n : Nat} (f : Fin n → R) :
    (∀ q, f q = 0) ∨ ∃ q, f q ≠ 0 := by
  induction n with
  | zero => exact Or.inl (fun q => Fin.elim0 q)
  | succ n ih =>
      rcases eq_zero_or_ne_zero (f (Fin.last n)) with hl | hl
      · rcases ih (fun q => f q.castSucc) with h | ⟨q, hq⟩
        · exact Or.inl (fun q => Fin.lastCases (motive := fun q => f q = 0) hl h q)
        · exact Or.inr ⟨q.castSucc, hq⟩
      · exact Or.inr ⟨Fin.last n, hl⟩

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, le 0 (f i)) : le 0 (finSum f) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_pos_of_nonneg {n : Nat} {f : Fin n → R} (hnn : ∀ i, le 0 (f i))
    (k : Fin n) (hk : 0 < f k) : 0 < finSum f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      show 0 < finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)
      refine Fin.lastCases (motive := fun k => 0 < f k → _) ?_ ?_ k hk
      · intro hl
        exact add_pos_of_nonneg_of_pos (finSum_nonneg (fun i => hnn i.castSucc)) hl
      · intro j hj
        rw [add_comm]
        exact add_pos_of_nonneg_of_pos (hnn (Fin.last n)) (ih (fun i => hnn i.castSucc) j hj)

/-- `0 < a + a → 0 < a`. -/
theorem pos_of_add_self_pos {a : R} (h : 0 < a + a) : 0 < a := by
  rcases LinearOrderedCommRing.lt_trichotomy a 0 with ha | ha | ha
  · have hn := add_pos ((neg_pos_iff a).mpr ha) ((neg_pos_iff a).mpr ha)
    rw [← neg_add_distrib] at hn
    exact absurd h (lt_asymm ((neg_pos_iff _).mp hn))
  · rw [ha, add_zero] at h; exact absurd h (lt_irrefl 0)
  · exact ha

/-- `a + a = 0 → a = 0`. -/
theorem eq_zero_of_add_self_eq_zero {a : R} (h : a + a = 0) : a = 0 := by
  rcases LinearOrderedCommRing.lt_trichotomy a 0 with ha | ha | ha
  · have hn := add_pos ((neg_pos_iff a).mpr ha) ((neg_pos_iff a).mpr ha)
    rw [← neg_add_distrib, h, neg_zero] at hn
    exact absurd hn (lt_irrefl 0)
  · exact ha
  · have hp := add_pos ha ha
    rw [h] at hp
    exact absurd hp (lt_irrefl 0)

end OrderedSums

/-- Transposition swapping indices `a` and `b` in `Fin n`. -/
def swapFin {n : Nat} (a b : Fin n) (k : Fin n) : Fin n :=
  if k = a then b else if k = b then a else k

theorem swapFin_involutive {n : Nat} (a b k : Fin n) :
    swapFin a b (swapFin a b k) = k := by
  unfold swapFin
  by_cases hka : k = a
  · subst hka
    by_cases hab : k = b
    · subst hab; simp
    · have hba : b ≠ k := fun h => hab h.symm
      simp [hba]
  · by_cases hkb : k = b
    · subst hkb; simp [hka]
    · simp [hka, hkb]

theorem swapFin_right {n : Nat} (a b : Fin n) :
    swapFin a b b = a := by
  unfold swapFin
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba]

open CommRingOps in
/-- Reindexing a sum by a transposition leaves it unchanged. -/
theorem finSum_swap {R : Type} [CommRingOps R] {n : Nat} (a b : Fin n) (f : Fin n → R) :
    finSum (fun k : Fin n => f (swapFin a b k)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    exact finSum_congr (fun k => by unfold swapFin; by_cases h : k = a <;> simp [h])
  · rw [← sub_eq_zero_iff, ← finSum_sub,
      finSum_congr (g := fun k : Fin n =>
        (if k = a then f b - f a else 0) + (if k = b then f a - f b else 0)) ?_,
      finSum_add, finSum_single, finSum_single]
    · poly_ring_r
    · intro k
      unfold swapFin
      by_cases hka : k = a
      · subst hka
        simp [hab, add_zero]
      · by_cases hkb : k = b
        · subst hkb
          simp [hka, zero_add]
        · simp [hka, hkb, sub_self, add_zero]

/-! ### Part 1: Gram Rank Bounds over Linearly Ordered Rings -/

private def extendVec {R : Type} {n : Nat} (v : Fin n → R) (lastVal : R) : Fin (n + 1) → R :=
  fun q => if h : q.val < n then v ⟨q.val, h⟩ else lastVal

private theorem extendVec_castSucc {R : Type} {n : Nat} (v : Fin n → R) (lastVal : R) (p : Fin n) :
    extendVec v lastVal p.castSucc = v p := by
  simp [extendVec, p.isLt]

private theorem extendVec_last {R : Type} {n : Nat} (v : Fin n → R) (lastVal : R) :
    extendVec v lastVal (Fin.last n) = lastVal := by
  simp [extendVec]

section GramRank

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

/-- Fraction-free kernel lemma: over any linearly ordered commutative ring, every `r × (r + 1)`
    matrix `A` has a nonzero kernel vector. The vector is built by Bareiss-style elimination:
    pick a nonzero pivot in the last row, swap it into the last column, form the
    division-free Schur complement `a₀ A_{ip} - A_{rp} A_{i,last}` and recurse. Only the
    absence of zero divisors and the trichotomy zero test are used. -/
theorem exists_nonzero_kernel_ordered_ring :
    ∀ (r : Nat) (A : Mat r (r + 1) R),
      ∃ x : Fin (r + 1) → R,
        (∃ p : Fin (r + 1), x p ≠ 0) ∧
        (∀ i : Fin r, finSum (fun p : Fin (r + 1) => A i p * x p) = 0)
  | 0, _ => ⟨fun _ => 1, ⟨0, (ne_of_lt zero_lt_one).symm⟩, fun i => Fin.elim0 i⟩
  | r + 1, A => by
      rcases forall_eq_zero_or_exists_ne_zero (fun q => A (Fin.last r) q) with hlast | ⟨q0, hq0⟩
      · -- Zero last row: a kernel vector of the top-left block, padded with `0`.
        obtain ⟨y, ⟨p0, hp0⟩, hy⟩ :=
          exists_nonzero_kernel_ordered_ring r (fun i p => A i.castSucc p.castSucc)
        refine ⟨extendVec y 0, ⟨p0.castSucc, by rw [extendVec_castSucc]; exact hp0⟩, ?_⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact finSum_eq_zero (fun q => by
            show A (Fin.last r) q * _ = 0
            rw [hlast q, zero_mul])
        · show finSum (fun p : Fin (r + 1) => A j.castSucc p.castSucc * extendVec y 0 p.castSucc) +
            A j.castSucc (Fin.last (r + 1)) * extendVec y 0 (Fin.last (r + 1)) = 0
          simp only [extendVec_castSucc, extendVec_last]
          rw [mul_zero, add_zero]
          exact hy j
      · -- Nonzero pivot `A last q0`: swap column `q0` with the last column and eliminate.
        let σ : Fin (r + 2) → Fin (r + 2) := swapFin q0 (Fin.last (r + 1))
        let A1 : Mat (r + 1) (r + 2) R := fun i q => A i (σ q)
        let a0 : R := A1 (Fin.last r) (Fin.last (r + 1))
        have ha0 : a0 ≠ 0 := by
          show A (Fin.last r) (σ (Fin.last (r + 1))) ≠ 0
          rw [show σ (Fin.last (r + 1)) = q0 from swapFin_right _ _]
          exact hq0
        let B : Mat r (r + 1) R := fun i p =>
          a0 * A1 i.castSucc p.castSucc -
            A1 (Fin.last r) p.castSucc * A1 i.castSucc (Fin.last (r + 1))
        obtain ⟨y, ⟨p0, hp0⟩, hy⟩ := exists_nonzero_kernel_ordered_ring r B
        let x1 : Fin (r + 2) → R := extendVec (fun p => a0 * y p)
          (-finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p))
        have hx1 : ∀ i : Fin (r + 1), finSum (fun q : Fin (r + 2) => A1 i q * x1 q) = 0 := by
          intro i
          show finSum (fun p : Fin (r + 1) => A1 i p.castSucc * x1 p.castSucc) +
            A1 i (Fin.last (r + 1)) * x1 (Fin.last (r + 1)) = 0
          simp only [x1, extendVec_castSucc, extendVec_last]
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [finSum_congr (g := fun p : Fin (r + 1) =>
                a0 * (A1 (Fin.last r) p.castSucc * y p)) (fun p => mul_left_comm _ _ _),
              finSum_mul_left]
            show a0 * _ + a0 * _ = 0
            rw [mul_neg, add_neg]
          · rw [← hy j, mul_neg, ← finSum_mul_left, ← sub_eq_add_neg, ← finSum_sub]
            exact finSum_congr (fun p => by show _ = (a0 * _ - _ * _) * _; poly_ring_r)
        refine ⟨fun q => x1 (σ q), ⟨σ p0.castSucc, ?_⟩, fun i => ?_⟩
        · show x1 (σ (σ p0.castSucc)) ≠ 0
          rw [show σ (σ p0.castSucc) = p0.castSucc from swapFin_involutive _ _ _]
          simp only [x1, extendVec_castSucc]
          exact mul_ne_zero ha0 hp0
        · rw [← finSum_swap q0 (Fin.last (r + 1))]
          refine (finSum_congr (fun k => ?_)).trans (hx1 i)
          show A i (σ k) * x1 (σ (σ k)) = A i (σ k) * x1 k
          rw [show σ (σ k) = k from swapFin_involutive _ _ _]

/-- Integer instance of `exists_nonzero_kernel_ordered_ring`. -/
theorem exists_nonzero_kernel_int (r : Nat) (A : Mat r (r + 1) Int) :
    ∃ x : Fin (r + 1) → Int,
      (∃ p : Fin (r + 1), x p ≠ 0) ∧
      (∀ i : Fin r, finSum (fun p : Fin (r + 1) => A i p * x p) = 0) :=
  exists_nonzero_kernel_ordered_ring r A

/-- Quadratic-form identity `xᵀ (Jᵀ J) x = Σ_i (J x)_i²` over any commutative ring. -/
theorem quadForm_gram_eq_sum_sq {R : Type} [CommRingOps R] {r m : Nat} (J : Mat r m R)
    (x : Fin m → R) :
    finSum (fun p : Fin m =>
      finSum (fun q : Fin m => x p * (matMul (transpose J) J p q * x q))) =
    finSum (fun i : Fin r =>
      finSum (fun p : Fin m => J i p * x p) * finSum (fun p : Fin m => J i p * x p)) := by
  calc finSum (fun p : Fin m =>
        finSum (fun q : Fin m => x p * (matMul (transpose J) J p q * x q)))
      = finSum (fun p : Fin m => finSum (fun q : Fin m =>
          finSum (fun i : Fin r => (J i p * x p) * (J i q * x q)))) :=
        finSum_congr (fun p => finSum_congr (fun q => by
          simp only [matMul, transpose]
          rw [← finSum_mul_right, ← finSum_mul_left]
          exact finSum_congr (fun i => by poly_ring_r)))
    _ = finSum (fun p : Fin m => finSum (fun i : Fin r =>
          finSum (fun q : Fin m => (J i p * x p) * (J i q * x q)))) :=
        finSum_congr (fun p => finSum_comm _)
    _ = finSum (fun i : Fin r => finSum (fun p : Fin m =>
          finSum (fun q : Fin m => (J i p * x p) * (J i q * x q)))) := finSum_comm _
    _ = _ := finSum_congr (fun i => by
          rw [← finSum_mul_right]
          exact finSum_congr (fun p => finSum_mul_left _ _))

/-- Gram rank bound with positive diagonal, over any linearly ordered commutative ring:
    for `r < m` no `r × m` matrix `J` has `Jᵀ J = diag(d_0, ..., d_{m-1})` with all `d_p > 0`.
    Equivalently, `m` pairwise orthogonal nonzero vectors (the columns of `J`) do not fit
    in `R^r`. Proof: a nonzero kernel vector `x` of the first `r + 1` columns gives
    `0 = Σ_i (J x)_i² = Σ_p d_p x_p² > 0`. -/
theorem no_r_by_m_pos_diag_gram_ordered_ring
    {r m : Nat} (hrm : r < m) (J : Mat r m R) (d : Fin m → R)
    (hd : ∀ p : Fin m, 0 < d p)
    (hgram : ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then d p else 0) :
    False := by
  let emb : Fin (r + 1) → Fin m := fun p => ⟨p.val, by omega⟩
  have hemb : ∀ p q : Fin (r + 1), emb p = emb q → p = q := fun p q h =>
    Fin.ext (show (emb p).val = (emb q).val from congrArg Fin.val h)
  let J' : Mat r (r + 1) R := fun i p => J i (emb p)
  obtain ⟨x, ⟨p0, hp0⟩, hker⟩ := exists_nonzero_kernel_ordered_ring r J'
  have hdiag : ∀ p : Fin (r + 1),
      finSum (fun q : Fin (r + 1) => x p * (matMul (transpose J') J' p q * x q)) =
        d (emb p) * (x p * x p) := by
    intro p
    rw [finSum_eq_single p (fun q hq => ?_)]
    · show x p * (matMul (transpose J) J (emb p) (emb p) * x p) = _
      rw [hgram, ite_eq_left rfl]
      poly_ring_r
    · show x p * (matMul (transpose J) J (emb p) (emb q) * x q) = 0
      rw [hgram, ite_eq_right (fun h => hq (hemb p q h).symm), zero_mul, mul_zero]
  have hzero : finSum (fun i : Fin r =>
      finSum (fun p => J' i p * x p) * finSum (fun p => J' i p * x p)) = 0 :=
    finSum_eq_zero (fun i => by rw [hker i, zero_mul])
  have hpos : 0 < finSum (fun p : Fin (r + 1) => d (emb p) * (x p * x p)) :=
    finSum_pos_of_nonneg (fun p => mul_nonneg (Or.inl (hd _))
        ((eq_zero_or_ne_zero (x p)).elim (fun h => Or.inr (by rw [h, mul_zero]))
          (fun h => Or.inl (mul_self_pos h)))) p0
      (mul_pos (hd _) (mul_self_pos hp0))
  rw [← finSum_congr hdiag, quadForm_gram_eq_sum_sq, hzero] at hpos
  exact lt_irrefl 0 hpos

/-- Scalar case of `no_r_by_m_pos_diag_gram_ordered_ring`: for `r < m` no `r × m` matrix has
    `Jᵀ J = c • I_m` with `c > 0`. -/
theorem no_r_by_m_scalar_gram_ordered_ring
    {r m : Nat} (hrm : r < m) (J : Mat r m R) (c : R) (hc : 0 < c)
    (hgram : ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then c else 0) :
    False :=
  no_r_by_m_pos_diag_gram_ordered_ring hrm J (fun _ => c) (fun _ => hc) hgram

/-- Integer instance of `no_r_by_m_pos_diag_gram_ordered_ring`. -/
theorem no_r_by_m_pos_diag_gram_int
    {r m : Nat} (hrm : r < m) (J : Mat r m Int) (d : Fin m → Int)
    (hd : ∀ p : Fin m, 0 < d p)
    (hgram : ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then d p else 0) :
    False :=
  no_r_by_m_pos_diag_gram_ordered_ring hrm J d hd hgram

/-- No two orthogonal nonzero integer vectors of equal norm in `Z^1`. -/
theorem no_one_by_two_orthogonal_gram_int
    (J : Mat 1 2 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 2, matMul (transpose J) J p q = if p = q then c else 0) :
    False :=
  no_r_by_m_scalar_gram_ordered_ring (by decide) J c hc hgram

/-- No three orthogonal nonzero integer vectors of equal norm in `Z^2`. -/
theorem no_two_by_three_orthogonal_gram_int
    (J : Mat 2 3 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 3, matMul (transpose J) J p q = if p = q then c else 0) :
    False :=
  no_r_by_m_scalar_gram_ordered_ring (by decide) J c hc hgram

/-- No four orthogonal nonzero integer vectors of equal norm in `Z^2`. -/
theorem no_two_by_four_orthogonal_gram_int
    (J : Mat 2 4 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 4, matMul (transpose J) J p q = if p = q then c else 0) :
    False :=
  no_r_by_m_scalar_gram_ordered_ring (by decide) J c hc hgram

/-- Rank bound on a `2 (2^s - 1) × 2^(h+1)` Gram matrix: if `2^(h+1)` pairwise orthogonal
    vectors of equal positive norm lie in `R^{2 (2^s - 1)}`, then `h + 1 ≤ s`.
    The row count `2 (2^s - 1)` is the real dimension of `CP^{2^s - 1}`, the space of pure
    states on `s` qubits, so this bounds the tangent rank of a state-output family at a
    point. It is a statement about matrices only: no circuit, catalyst or Boolean function
    appears, and Boolean OR trees are computed at `s = 1, c = 1` (`chOrTree_correct`). -/
theorem gram_rank_bound
    (h s : Nat)
    (J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) R) (c : R) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 ^ (h + 1)),
      matMul (transpose J) J p q = if p = q then c else 0) :
    h + 1 ≤ s := by
  by_cases hs : h + 1 ≤ s
  · exact hs
  · exfalso
    have hpow : 2 ^ s ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hlt : 2 * (2 ^ s - 1) < 2 ^ (h + 1) := by
      rw [Nat.pow_succ]
      omega
    exact no_r_by_m_scalar_gram_ordered_ring hlt J c hc hgram

/-- `gram_rank_bound` is tight: for `h + 1 ≤ s` the Gram shape `Jᵀ J = I_{2^(h+1)}` is
    satisfied by the `0/1` matrix `J i p = [i = p]` over any commutative ring. This shows the
    shape is satisfiable by some matrix; no circuit is claimed to realize it. -/
theorem gram_rank_bound_tight {R : Type} [CommRingOps R] (h s : Nat) (hs : h + 1 ≤ s) :
    ∃ J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) R,
      ∀ p q : Fin (2 ^ (h + 1)),
        matMul (transpose J) J p q = if p = q then (1 : R) else 0 := by
  have hpow : 2 ^ (h + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hge2 : 2 ≤ 2 ^ (h + 1) := by
    have hpos : 1 ≤ 2 ^ h := Nat.two_pow_pos h
    rw [Nat.pow_succ]
    omega
  let J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) R := fun i p => if i.val = p.val then 1 else 0
  refine ⟨J, fun p q => ?_⟩
  let idxP : Fin (2 * (2 ^ s - 1)) := ⟨p.val, by omega⟩
  show finSum (fun i => J i p * J i q) = _
  rw [finSum_eq_single idxP (fun i hi => ?_)]
  · show (if p.val = p.val then (1 : R) else 0) * (if p.val = q.val then 1 else 0) = _
    rw [ite_eq_left rfl, one_mul]
    by_cases hpq : p = q
    · rw [ite_eq_left (congrArg Fin.val hpq), ite_eq_left hpq]
    · rw [ite_eq_right (fun hv => hpq (Fin.ext hv)), ite_eq_right hpq]
  · show (if i.val = p.val then (1 : R) else 0) * _ = 0
    rw [ite_eq_right (fun hv => hi (Fin.ext hv)), zero_mul]

/-- Rank bound with `2^s - 1` rows (real amplitude coordinates on `s` qubits) and `2^h`
    columns: `2^h` pairwise orthogonal vectors of equal positive norm in `R^{2^s - 1}` force
    `h + 1 ≤ s`. A statement about matrices only. -/
theorem gram_rank_bound_real_amplitudes
    (h s : Nat)
    (J : Mat (2 ^ s - 1) (2 ^ h) R) (c : R) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 ^ h),
      matMul (transpose J) J p q = if p = q then c else 0) :
    h + 1 ≤ s := by
  by_cases hs : h + 1 ≤ s
  · exact hs
  · exfalso
    have hpow : 2 ^ s ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    exact no_r_by_m_scalar_gram_ordered_ring (by omega) J c hc hgram

/-- Rank bound with `2 (2^s - 1)` rows and `2 d (2^b - 1)` columns (the real dimension of
    `(CP^{2^b - 1})^d`): `2 d (2^b - 1)` pairwise orthogonal vectors of equal positive norm in
    `R^{2 (2^s - 1)}` force `d (2^b - 1) ≤ 2^s - 1`. A statement about matrices only. -/
theorem gram_rank_bound_product
    (d b s : Nat)
    (J : Mat (2 * (2 ^ s - 1)) (2 * d * (2 ^ b - 1)) R) (c : R) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 * d * (2 ^ b - 1)),
      matMul (transpose J) J p q = if p = q then c else 0) :
    d * (2 ^ b - 1) ≤ 2 ^ s - 1 := by
  by_cases hge : d * (2 ^ b - 1) ≤ 2 ^ s - 1
  · exact hge
  · exfalso
    have hlt : 2 * (2 ^ s - 1) < 2 * d * (2 ^ b - 1) := by
      rw [Nat.mul_assoc 2 d (2 ^ b - 1)]
      omega
    exact no_r_by_m_scalar_gram_ordered_ring hlt J c hc hgram

/-- For `m ≤ r` the identity Gram shape `Jᵀ J = I_m` is realized by the `0/1` matrix
    `J i p = [i = p]`. -/
theorem exists_r_by_m_identity_gram {r m : Nat} (hmr : m ≤ r) :
    ∃ J : Mat r m R,
      ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then (1 : R) else 0 := by
  let J : Mat r m R := fun i p => if i.val = p.val then 1 else 0
  refine ⟨J, fun p q => ?_⟩
  let idxP : Fin r := ⟨p.val, by omega⟩
  show finSum (fun i => J i p * J i q) = _
  rw [finSum_eq_single idxP (fun i hi => ?_)]
  · show (if p.val = p.val then (1 : R) else 0) * (if p.val = q.val then 1 else 0) = _
    rw [ite_eq_left rfl, one_mul]
    by_cases hpq : p = q
    · rw [ite_eq_left (congrArg Fin.val hpq), ite_eq_left hpq]
    · rw [ite_eq_right (fun hv => hpq (Fin.ext hv)), ite_eq_right hpq]
  · show (if i.val = p.val then (1 : R) else 0) * _ = 0
    rw [ite_eq_right (fun hv => hi (Fin.ext hv)), zero_mul]

/-- Non-degenerate form of the projective Hessian rank bound. For `s ≥ 1` the natural-number
    row count `2 (2^s - 1)` is not truncated: it is at least `2` and agrees with the integer
    `2 · 2^s - 2`, the real dimension of `CP^{2^s - 1}`. With that dimension fixed:
    - for `2 (2^s - 1) < m` no `2 (2^s - 1) × m` matrix over an ordered ring has a positive
      diagonal Gram matrix, and
    - for `m ≤ 2 (2^s - 1)` the identity Gram shape `Jᵀ J = I_m` is realized,
    so the threshold `m = 2 (2^s - 1)` is exact. -/
theorem projective_hessian_rank_bound_pos_clean (s m : Nat) (hs : 1 ≤ s) :
    0 < 2 * (2 ^ s - 1) ∧ 2 ≤ 2 * (2 ^ s - 1) ∧
    ((2 * (2 ^ s - 1) : Nat) : Int) = 2 * ((2 ^ s : Nat) : Int) - 2 ∧
    (2 * (2 ^ s - 1) < m →
      ∀ (J : Mat (2 * (2 ^ s - 1)) m R) (d : Fin m → R), (∀ p : Fin m, 0 < d p) →
        ¬ ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then d p else 0) ∧
    (m ≤ 2 * (2 ^ s - 1) →
      ∃ J : Mat (2 * (2 ^ s - 1)) m R,
        ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then (1 : R) else 0) := by
  have h2 : 2 ≤ 2 ^ s := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hs
    simpa using h
  refine ⟨by omega, by omega, by omega, ?_, exists_r_by_m_identity_gram⟩
  intro hlt J d hd hgram
  exact no_r_by_m_pos_diag_gram_ordered_ring hlt J d hd hgram

end GramRank

/-! ### Part 1B: Formal Hessian of a Sum of Squares -/

/-- Degree-`≤ 2` jet at `0` of a function of `m` variables over `R`, i.e. the coefficients of
    `const + Σ_p lin p · x_p + Σ_{p,q} quad p q · x_p x_q`. -/
structure QuadJet (R : Type) (m : Nat) where
  const : R
  lin : Fin m → R
  quad : Fin m → Fin m → R

namespace QuadJet

variable {R : Type} [CommRingOps R] {m : Nat}

instance : Zero (QuadJet R m) := ⟨⟨0, fun _ => 0, fun _ _ => 0⟩⟩

instance : Add (QuadJet R m) :=
  ⟨fun f g => ⟨f.const + g.const, fun p => f.lin p + g.lin p,
    fun p q => f.quad p q + g.quad p q⟩⟩

/-- Product of jets, truncated at degree `2`. -/
instance : Mul (QuadJet R m) :=
  ⟨fun f g => ⟨f.const * g.const, fun p => f.const * g.lin p + f.lin p * g.const,
    fun p q => f.const * g.quad p q + f.lin p * g.lin q + f.quad p q * g.const⟩⟩

/-- Hessian at `0`: `∂²f/∂x_p∂x_q (0) = quad p q + quad q p`. -/
def hessian (f : QuadJet R m) : Mat m m R := fun p q => f.quad p q + f.quad q p

/-- Jacobian at `0` of a family of jets: row `α` is the linear part of `fs α`. -/
def jacobian {r : Nat} (fs : Fin r → QuadJet R m) : Mat r m R := fun α p => (fs α).lin p

theorem quad_finSum {r : Nat} (F : Fin r → QuadJet R m) (p q : Fin m) :
    (finSum F).quad p q = finSum (fun α => (F α).quad p q) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show (finSum (fun α : Fin r => F α.castSucc)).quad p q + (F (Fin.last r)).quad p q = _
      rw [ih]
      rfl

end QuadJet

open CommRingOps QuadJet in
/-- Hessian factorization `H_F(0) = 2 Jᵀ J` for a sum of squares vanishing at `0`: for jets
    `f_1, ..., f_r` in `m` variables with `f_α(0) = 0`, the degree-`≤ 2` jet of
    `F = Σ_α f_α · f_α` has Hessian `2 Jᵀ J`, where `J` is the `r × m` Jacobian of the `f_α`
    at `0`. This is the algebraic identity behind the Hessian rank bound
    `rank H_F(0) ≤ 2 r` for `F = Σ |ψ_α|²` (real and imaginary parts as separate `f_α`). It is
    stated for formal jets over any commutative ring; it does not model analytic derivatives,
    a parametrized quantum state, or a circuit. -/
theorem sum_sq_hessian_eq_two_gram {R : Type} [CommRingOps R] {r m : Nat}
    (fs : Fin r → QuadJet R m) (h0 : ∀ α, (fs α).const = 0) (p q : Fin m) :
    hessian (finSum (fun α => fs α * fs α)) p q =
      natCast 2 * matMul (transpose (jacobian fs)) (jacobian fs) p q := by
  show (finSum (fun α => fs α * fs α)).quad p q + (finSum (fun α => fs α * fs α)).quad q p = _
  rw [quad_finSum, quad_finSum, ← finSum_add]
  show _ = natCast 2 * finSum (fun α => (fs α).lin p * (fs α).lin q)
  rw [← finSum_mul_left]
  refine finSum_congr (fun α => ?_)
  show (fs α).const * (fs α).quad p q + (fs α).lin p * (fs α).lin q +
      (fs α).quad p q * (fs α).const +
    ((fs α).const * (fs α).quad q p + (fs α).lin q * (fs α).lin p +
      (fs α).quad q p * (fs α).const) = _
  rw [h0 α]
  poly_ring_r

open CommRingOps LinearOrderedCommRing QuadJet in
/-- Hessian rank bound: over a linearly ordered commutative ring, for `r < m` the Hessian at
    `0` of a sum of `r` squares of jets vanishing at `0` is never `diag(d_0, ..., d_{m-1})` with
    all `d_p > 0`. Combines `sum_sq_hessian_eq_two_gram` with
    `no_r_by_m_pos_diag_gram_ordered_ring`. -/
theorem no_pos_diag_hessian_sum_sq {R : Type} [LinearOrderedCommRing R] {r m : Nat}
    (hrm : r < m) (fs : Fin r → QuadJet R m) (h0 : ∀ α, (fs α).const = 0)
    (d : Fin m → R) (hd : ∀ p, 0 < d p)
    (hH : ∀ p q, hessian (finSum (fun α => fs α * fs α)) p q = if p = q then d p else 0) :
    False := by
  let G := matMul (transpose (jacobian fs)) (jacobian fs)
  have h2 : ∀ p q, G p q + G p q = if p = q then d p else 0 := fun p q => by
    rw [← hH, sum_sq_hessian_eq_two_gram fs h0]
    poly_ring_r
  refine no_r_by_m_pos_diag_gram_ordered_ring hrm (jacobian fs) (fun p => G p p)
    (fun p => pos_of_add_self_pos (by rw [h2, ite_eq_left rfl]; exact hd p)) (fun p q => ?_)
  by_cases hpq : p = q
  · subst hpq; rw [ite_eq_left rfl]
  · rw [ite_eq_right hpq]
    exact eq_zero_of_add_self_eq_zero (by rw [h2, ite_eq_right hpq])

/-! ### Part 2: BCKLS Counting Core

The combinatorial core of the BCKLS argument that catalytic logspace computations halt fast on
average over the catalyst. A machine is a deterministic `step` on `Fin S × Fin C`
(work state × catalyst), not assumed reversible, with a first-hit halting time `T tau` at which
the catalyst is restored. No input, space bound, running-time bound or Las Vegas algorithm is
formalized, so the class containment `PromiseCL ⊆ PromiseZPP` itself is not stated here. -/

/-- `t`-fold deterministic iteration of a transition function `step : α → α`. -/
def iter {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => step (iter step t x)

theorem iter_add {α : Type} (step : α → α) (t1 t2 : Nat) (x : α) :
    iter step (t1 + t2) x = iter step t2 (iter step t1 x) := by
  induction t2 with
  | zero => rfl
  | succ k ih =>
      show step (iter step (t1 + k) x) = step (iter step k (iter step t1 x))
      rw [ih]

/-- BCKLS joint trajectory injectivity:
    for any deterministic transition function `step` on `Fin S × Fin C` (not assumed
    reversible) with a first-halting stopping time `T tau` restoring the catalyst `tau`
    at halting (`(iter step (T tau) (s0, tau)).2 = tau`), the map
    `(tau, t) ↦ iter step t (s0, tau)` on `0 ≤ t ≤ T tau` is injective. -/
theorem bckls_trajectory_injective
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau)
    {tau1 tau2 : Fin C} {t1 t2 : Nat}
    (ht1 : t1 ≤ T tau1) (ht2 : t2 ≤ T tau2)
    (heq : iter step t1 (s0, tau1) = iter step t2 (s0, tau2)) :
    tau1 = tau2 ∧ t1 = t2 := by
  let r1 := T tau1 - t1
  let r2 := T tau2 - t2
  have hr : r1 = r2 := by
    by_cases hlt1 : r1 < r2
    · exfalso
      have hstep := congrArg (iter step r1) heq
      rw [← iter_add, ← iter_add] at hstep
      have h1 : t1 + r1 = T tau1 := by omega
      have h2 : t2 + r1 < T tau2 := by omega
      rw [h1] at hstep
      have hH : isHalting (iter step (t2 + r1) (s0, tau2)) := hstep ▸ h_halt tau1
      exact h_first tau2 (t2 + r1) h2 hH
    · by_cases hlt2 : r2 < r1
      · exfalso
        have hstep := congrArg (iter step r2) heq
        rw [← iter_add, ← iter_add] at hstep
        have h1 : t1 + r2 < T tau1 := by omega
        have h2 : t2 + r2 = T tau2 := by omega
        rw [h2] at hstep
        have hH : isHalting (iter step (t1 + r2) (s0, tau1)) := hstep.symm ▸ h_halt tau2
        exact h_first tau1 (t1 + r2) h1 hH
      · omega
  have hstep := congrArg (iter step r1) heq
  rw [← iter_add, ← iter_add] at hstep
  have h1 : t1 + r1 = T tau1 := by omega
  have h2 : t2 + r1 = T tau2 := by omega
  rw [h1, h2] at hstep
  have htau : tau1 = tau2 := by
    have h2nd := congrArg Prod.snd hstep
    rw [h_restore tau1, h_restore tau2] at h2nd
    exact h2nd
  refine ⟨htau, ?_⟩
  subst htau
  omega

/-- Pairwise Trajectory Disjointness: distinct initial catalysts `tau1 ≠ tau2`
    never share any configuration prior to or at halting. -/
theorem bckls_trajectories_disjoint
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau)
    {tau1 tau2 : Fin C} (hne : tau1 ≠ tau2) {t1 t2 : Nat}
    (ht1 : t1 ≤ T tau1) (ht2 : t2 ≤ T tau2) :
    iter step t1 (s0, tau1) ≠ iter step t2 (s0, tau2) := fun heq =>
  hne (bckls_trajectory_injective step isHalting s0 T h_halt h_first h_restore ht1 ht2 heq).1

/-- Within-Trajectory Acyclicity: for each catalyst `tau`, the `T tau + 1` states
    visited at times `0, 1, ..., T tau` are pairwise distinct. -/
theorem bckls_trajectory_nodup
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau)
    (tau : Fin C) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (ht1 : t1 ≤ T tau) (ht2 : t2 ≤ T tau) :
    iter step t1 (s0, tau) ≠ iter step t2 (s0, tau) := fun heq =>
  hne (bckls_trajectory_injective step isHalting s0 T h_halt h_first h_restore ht1 ht2 heq).2

private theorem finSum_nat_indicator_le_one :
    ∀ {n : Nat} (p : Fin n → Prop) [DecidablePred p],
      (∀ i j : Fin n, p i → p j → i = j) →
      finSum (fun i : Fin n => if p i then 1 else 0) ≤ 1
  | 0, _, _, _ => Nat.zero_le 1
  | n + 1, p, _, huniq => by
      simp only [finSum]
      by_cases hlast : p (Fin.last n)
      · have hzero : finSum (fun i : Fin n => if p i.castSucc then 1 else 0) = 0 := by
          have hall : (fun i : Fin n => if p i.castSucc then 1 else 0) = (fun _ => 0) := by
            funext i
            have hnot : ¬ p i.castSucc := fun hi =>
              Fin.castSucc_ne_last i (huniq i.castSucc (Fin.last n) hi hlast)
            simp [hnot]
          rw [hall]
          exact finSum_nat_zero
        simp [hlast, hzero]
      · have ih := finSum_nat_indicator_le_one (fun i : Fin n => p i.castSucc)
          (fun i j hi hj => Fin.castSucc_inj.mp (huniq i.castSucc j.castSucc hi hj))
        simp [hlast, ih]

private theorem exists_pos_of_finSum_nat_pos :
    ∀ {n : Nat} (f : Fin n → Nat), 0 < finSum f → ∃ i : Fin n, 0 < f i
  | 0, _, h => by simp [finSum] at h
  | n + 1, f, h => by
      simp only [finSum] at h
      by_cases hlast : 0 < f (Fin.last n)
      · exact ⟨Fin.last n, hlast⟩
      · have hpre : 0 < finSum (fun i : Fin n => f i.castSucc) := by omega
        let ⟨i0, hi0⟩ := exists_pos_of_finSum_nat_pos (fun i : Fin n => f i.castSucc) hpre
        exact ⟨i0.castSucc, hi0⟩

/-- BCKLS Total Visited States Bound:
    the disjoint halting trajectories across all `tau : Fin C` visit at most `S * C`
    configurations in total: `∑_{tau : Fin C} (T tau + 1) ≤ S * C`. -/
theorem bckls_total_visited_states_le
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau) :
    finSum (fun tau : Fin C => T tau + 1) ≤ S * C := by
  cases C with
  | zero =>
      simp [finSum]
  | succ C' =>
      have hC : 0 < C' + 1 := Nat.zero_lt_succ C'
      let hitsAt (cfg : Fin (S * (C' + 1))) (tau : Fin (C' + 1)) : Nat :=
        finSum (fun t : Fin (T tau + 1) =>
          if cfg = encodePair (iter step t.val (s0, tau)) then 1 else 0)
      -- Step 1: Double-count `T tau + 1` via indicator sum over `Fin (S * (C' + 1))`.
      have hrow : ∀ tau : Fin (C' + 1),
          T tau + 1 = finSum (fun cfg : Fin (S * (C' + 1)) => hitsAt cfg tau) := by
        intro tau
        calc T tau + 1
            = (T tau + 1) * 1 := (Nat.mul_one _).symm
          _ = finSum (fun _ : Fin (T tau + 1) => (1 : Nat)) :=
                (finSum_nat_const (T tau + 1) 1).symm
          _ = finSum (fun t : Fin (T tau + 1) =>
                finSum (fun cfg : Fin (S * (C' + 1)) =>
                  if cfg = encodePair (iter step t.val (s0, tau)) then 1 else 0)) := by
                apply finSum_nat_congr
                intro t
                exact (finSum_nat_single (encodePair (iter step t.val (s0, tau))) 1).symm
          _ = finSum (fun cfg : Fin (S * (C' + 1)) => hitsAt cfg tau) :=
                finSum_nat_comm _
      -- Step 2: Each configuration `cfg` is visited at most once across ALL `(tau, t)`.
      have hcfg_le : ∀ cfg : Fin (S * (C' + 1)),
          finSum (fun tau : Fin (C' + 1) => hitsAt cfg tau) ≤ 1 := by
        intro cfg
        have htau_le : ∀ tau : Fin (C' + 1),
            hitsAt cfg tau ≤ if 0 < hitsAt cfg tau then 1 else 0 := by
          intro tau
          have h1 : hitsAt cfg tau ≤ 1 := by
            apply finSum_nat_indicator_le_one
            intro t1 t2 ht1 ht2
            have henc : encodePair (iter step t1.val (s0, tau)) =
                encodePair (iter step t2.val (s0, tau)) := ht1.symm.trans ht2
            have heq := encodePair_injective hC henc
            have hres := bckls_trajectory_injective step isHalting s0 T
              h_halt h_first h_restore (Nat.le_of_lt_succ t1.isLt) (Nat.le_of_lt_succ t2.isLt) heq
            exact Fin.ext hres.2
          by_cases hpos : 0 < hitsAt cfg tau
          · simp [hpos, h1]
          · have hz : hitsAt cfg tau = 0 := by omega
            simp [hz]
        calc finSum (fun tau : Fin (C' + 1) => hitsAt cfg tau)
            ≤ finSum (fun tau : Fin (C' + 1) => if 0 < hitsAt cfg tau then 1 else 0) :=
              finSum_nat_le htau_le
          _ ≤ 1 := by
              apply finSum_nat_indicator_le_one
              intro tau1 tau2 hpos1 hpos2
              obtain ⟨t1, ht1_pos⟩ := exists_pos_of_finSum_nat_pos _ hpos1
              obtain ⟨t2, ht2_pos⟩ := exists_pos_of_finSum_nat_pos _ hpos2
              have heq1 : cfg = encodePair (iter step t1.val (s0, tau1)) := by
                by_cases h : cfg = encodePair (iter step t1.val (s0, tau1))
                · exact h
                · simp [h] at ht1_pos
              have heq2 : cfg = encodePair (iter step t2.val (s0, tau2)) := by
                by_cases h : cfg = encodePair (iter step t2.val (s0, tau2))
                · exact h
                · simp [h] at ht2_pos
              have heq := encodePair_injective hC (heq1.symm.trans heq2)
              exact (bckls_trajectory_injective step isHalting s0 T
                h_halt h_first h_restore
                (Nat.le_of_lt_succ t1.isLt) (Nat.le_of_lt_succ t2.isLt) heq).1
      -- Step 3: Swap summations and bound by `S * (C' + 1)`.
      calc finSum (fun tau : Fin (C' + 1) => T tau + 1)
          = finSum (fun tau : Fin (C' + 1) =>
              finSum (fun cfg : Fin (S * (C' + 1)) => hitsAt cfg tau)) :=
            finSum_nat_congr hrow
        _ = finSum (fun cfg : Fin (S * (C' + 1)) =>
              finSum (fun tau : Fin (C' + 1) => hitsAt cfg tau)) :=
            finSum_nat_comm _
        _ ≤ finSum (fun _ : Fin (S * (C' + 1)) => (1 : Nat)) :=
            finSum_nat_le hcfg_le
        _ = S * (C' + 1) * 1 := finSum_nat_const _ 1
        _ = S * (C' + 1) := Nat.mul_one _

/-- Sharp BCKLS Expected Halting Time Bound (`finSum T + C ≤ S * C`, hence `E_tau[T] ≤ S - 1 < S`). -/
theorem bckls_sum_halting_time_add_C_le
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau) :
    finSum T + C ≤ S * C := by
  have h := bckls_total_visited_states_le step isHalting s0 T h_halt h_first h_restore
  rw [finSum_nat_add, finSum_nat_const, Nat.mul_one] at h
  exact h

/-- BCKLS average halting time:
    for any catalytic machine halting at `(out, tau)` on every catalyst `tau : Fin C`,
    `∑_{tau : Fin C} T tau ≤ S * C` (i.e., `E_tau[T(tau)] ≤ S`). -/
theorem bckls_expected_halting_time_le
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 out : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_out : ∀ tau : Fin C, iter step (T tau) (s0, tau) = (out, tau)) :
    finSum T ≤ S * C := by
  have h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau := fun tau => by
    rw [h_out tau]
  have h := bckls_sum_halting_time_add_C_le step isHalting s0 T h_halt h_first h_restore
  omega

/-- BCKLS Markov tail bound (counting core):
    for every threshold `k : Nat`, the number of catalysts with `T tau ≥ k` satisfies
    `k * count(T ≥ k) ≤ S * C`. At `k = 2 * S` this says at most half of all catalysts take
    `≥ 2 * S` steps (`bckls_markov_2S_le`). -/
theorem bckls_markov_slow_catalysts_le
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 out : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_out : ∀ tau : Fin C, iter step (T tau) (s0, tau) = (out, tau))
    (k : Nat) :
    k * (List.finRange C).countP (fun tau => decide (k ≤ T tau)) ≤ S * C := by
  rw [← finSum_indicator_eq_countP, ← finSum_nat_mul_left]
  have hle : finSum (fun tau : Fin C => k * (if decide (k ≤ T tau) then 1 else 0)) ≤ finSum T := by
    apply finSum_nat_le
    intro tau
    by_cases hk : k ≤ T tau
    · simp [hk]
    · simp [hk]
  exact Nat.le_trans hle (bckls_expected_halting_time_le step isHalting s0 out T h_halt h_first h_out)

/-- BCKLS counting core at threshold `2 S`: for `S > 0`, at most half of all `C` catalysts
    take `≥ 2 * S` steps (`2 * count(T ≥ 2 * S) ≤ C`). This is the counting fact behind
    running the machine on a uniformly random catalyst for `2 S` steps; the randomized
    simulation itself is not formalized. -/
theorem bckls_markov_2S_le
    {S C : Nat} (hS : 0 < S)
    (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 out : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_out : ∀ tau : Fin C, iter step (T tau) (s0, tau) = (out, tau)) :
    2 * (List.finRange C).countP (fun tau => decide (2 * S ≤ T tau)) ≤ C := by
  have hm := bckls_markov_slow_catalysts_le step isHalting s0 out T h_halt h_first h_out (2 * S)
  have hre : S * (2 * (List.finRange C).countP (fun tau => decide (2 * S ≤ T tau))) ≤ S * C := by
    have hcomm : S * (2 * (List.finRange C).countP (fun tau => decide (2 * S ≤ T tau))) =
        (2 * S) * (List.finRange C).countP (fun tau => decide (2 * S ≤ T tau)) := by ac_rfl
    rw [hcomm]
    exact hm
  exact Nat.le_of_mul_le_mul_left hre hS

/-- Existence of a Fast Catalyst (`T tau < S`): whenever `C > 0`, at least one catalyst
    halts strictly before `S` steps. -/
theorem bckls_exists_fast_catalyst
    {S C : Nat} (hC : 0 < C)
    (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 out : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (iter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (iter step t (s0, tau)))
    (h_out : ∀ tau : Fin C, iter step (T tau) (s0, tau) = (out, tau)) :
    ∃ tau : Fin C, T tau < S := by
  have h_restore : ∀ tau : Fin C, (iter step (T tau) (s0, tau)).2 = tau := fun tau => by
    rw [h_out tau]
  have hsum := bckls_sum_halting_time_add_C_le step isHalting s0 T h_halt h_first h_restore
  have hnotall : ¬ ∀ tau : Fin C, S ≤ T tau := by
    intro hall
    have hge : S * C ≤ finSum T := by
      calc S * C = C * S := Nat.mul_comm S C
        _ = finSum (fun _ : Fin C => S) := (finSum_nat_const C S).symm
        _ ≤ finSum T := finSum_nat_le hall
    omega
  -- Search `Fin C` from the last index down.
  have rec_find : ∀ {n : Nat} (f : Fin n → Nat), (¬ ∀ i : Fin n, S ≤ f i) → ∃ i : Fin n, f i < S := by
    intro n
    induction n with
    | zero => intro f h; exact False.elim (h (fun i => Fin.elim0 i))
    | succ k ih =>
        intro f h
        by_cases hlast : f (Fin.last k) < S
        · exact ⟨Fin.last k, hlast⟩
        · have hge : S ≤ f (Fin.last k) := by omega
          have hnot : ¬ ∀ i : Fin k, S ≤ f i.castSucc := by
            intro hall
            apply h
            intro i
            exact Fin.lastCases hge hall i
          obtain ⟨i0, hi0⟩ := ih (fun i : Fin k => f i.castSucc) hnot
          exact ⟨i0.castSucc, hi0⟩
  exact rec_find T hnotall

/-! ### Part 3A: Specht Zero-Sum Decoupling (`Theorem B1 & B2`) -/

/-- Theorem B2 (`specht_decoupling_iff_const`):
    an integer vector `d : Fin C → Int` is orthogonal to every zero-sum Specht vector
    `w : Fin C → Int` (`∑_tau w tau = 0`) if and only if `d` is constant across `Fin C`. -/
theorem specht_decoupling_iff_const {C : Nat} (d : Fin C → Int) :
    (∀ w : Fin C → Int, finSum w = 0 → finSum (fun tau : Fin C => d tau * w tau) = 0) ↔
    (∀ tau1 tau2 : Fin C, d tau1 = d tau2) := by
  constructor
  · intro horth tau1 tau2
    by_cases heq : tau1 = tau2
    · subst heq; rfl
    · let w : Fin C → Int := fun tau =>
        (if tau = tau1 then (1 : Int) else 0) - (if tau = tau2 then (1 : Int) else 0)
      have hw : finSum w = 0 := by
        dsimp only [w]
        rw [finSum_sub, finSum_single, finSum_single]
        omega
      have hdot := horth w hw
      have hexp : finSum (fun tau : Fin C => d tau * w tau) = d tau1 - d tau2 := by
        have hsplit : (fun tau : Fin C => d tau * w tau) =
            (fun tau : Fin C =>
              (if tau = tau1 then d tau1 else 0) - (if tau = tau2 then d tau2 else 0)) := by
          funext tau
          dsimp only [w]
          rw [Int.mul_sub]
          congr 1
          · by_cases h1 : tau = tau1
            · subst h1; simp
            · simp [h1]
          · by_cases h2 : tau = tau2
            · subst h2; simp
            · simp [h2]
        rw [hsplit, finSum_sub, finSum_single, finSum_single]
      omega
  · intro hconst w hw
    cases C with
    | zero => rfl
    | succ C' =>
        let tau0 : Fin (C' + 1) := ⟨0, Nat.zero_lt_succ C'⟩
        have hcongr : (fun tau : Fin (C' + 1) => d tau * w tau) =
            (fun tau : Fin (C' + 1) => d tau0 * w tau) := by
          funext tau
          rw [hconst tau tau0]
        rw [hcongr, finSum_mul_left, hw, Int.mul_zero]

/-- Exact integer permutation matrix of `P : Perm N`. -/
def permMatInt {N : Nat} (P : Perm N) : Mat N N Int :=
  fun y x => if P.toFun x = y then 1 else 0

/-- Exact integer permutation matrix of `P : PermProd S C`. -/
def permMatProdInt {S C : Nat} (hC : 0 < C) (P : PermProd S C) : Mat (S * C) (S * C) Int :=
  permMatInt (P.toPerm hC)

/-- Clean-qubit Pauli observable `Z_0 ⊗ I_C` over `Int` on `Fin (2 * C)`. -/
def z0ObsInt (C : Nat) : Mat (2 * C) (2 * C) Int :=
  fun i j => if i = j then (if i.val < C then 1 else -1) else 0

/-- Classical Heisenberg readout sign `d(b, tau) = (-1)^{(P (b, tau)).1}` in `{+1, -1}`. -/
def permZ0Sign {C : Nat} (P : PermProd 2 C) (b : Fin 2) (tau : Fin C) : Int :=
  if (P.toFun (b, tau)).1 = 0 then 1 else -1

/-- Theorem B1 (`perm_heisenberg_z0_diagonal`):
    for every classical permutation `P : PermProd 2 C` (`C > 0`), the Heisenberg-evolved
    observable `M^T (Z_0 ⊗ I_C) M` is strictly diagonal in the computational basis with
    diagonal entries `(-1)^{(P (b, tau)).1}`. -/
theorem perm_heisenberg_z0_diagonal {C : Nat} (hC : 0 < C) (P : PermProd 2 C) :
    let M := permMatProdInt hC P
    ∀ i j : Fin (2 * C),
      matMul (transpose M) (matMul (z0ObsInt C) M) i j =
        if i = j then
          let p := decodePair hC i
          permZ0Sign P p.1 p.2
        else 0 := by
  intro M i j
  let Q := P.toPerm hC
  have hZM : ∀ k : Fin (2 * C),
      matMul (z0ObsInt C) M k j =
        if k = Q.toFun j then (if (Q.toFun j).val < C then 1 else -1) else 0 := by
    intro k
    simp only [matMul, z0ObsInt, M, permMatProdInt, permMatInt]
    have hfun : (fun l : Fin (2 * C) =>
        (if k = l then (if k.val < C then (1 : Int) else -1) else 0) *
        (if Q.toFun j = l then 1 else 0)) =
        (fun l : Fin (2 * C) =>
          if k = l then (if Q.toFun j = k then (if k.val < C then 1 else -1) else 0) else 0) := by
      funext l
      by_cases hkl : k = l
      · subst hkl
        by_cases hqk : Q.toFun j = k <;> simp [hqk]
      · simp [hkl]
    rw [hfun, finSum_single_right]
    by_cases hkq : k = Q.toFun j
    · subst hkq; simp
    · have hqk : Q.toFun j ≠ k := fun h => hkq h.symm
      simp [hkq, hqk]
  change finSum (fun k : Fin (2 * C) => M k i * matMul (z0ObsInt C) M k j) = _
  have houter : (fun k : Fin (2 * C) => M k i * matMul (z0ObsInt C) M k j) =
      (fun k : Fin (2 * C) =>
        if k = Q.toFun j then
          (if Q.toFun i = Q.toFun j then (if (Q.toFun j).val < C then (1 : Int) else -1) else 0)
        else 0) := by
    funext k
    rw [hZM k]
    simp only [M, permMatProdInt, permMatInt]
    by_cases hkq : k = Q.toFun j
    · subst hkq
      by_cases hqi : Q.toFun i = Q.toFun j <;> simp [Q, hqi]
    · simp [hkq]
  rw [houter, finSum_single]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hval : ((Q.toFun i).val < C) ↔ ((P.toFun (decodePair hC i)).1 = 0) := by
      dsimp only [Q, PermProd.toPerm, encodePair]
      rcases P.toFun (decodePair hC i) with ⟨b, t⟩
      have hb := b.isLt
      have ht := t.isLt
      constructor
      · intro hlt
        ext
        have : b.val = 0 := by
          by_cases hb0 : b.val = 0
          · exact hb0
          · have hb1 : b.val = 1 := by omega
            rw [hb1, Nat.one_mul] at hlt
            omega
        exact this
      · intro hb0
        have hbval : b.val = 0 := congrArg Fin.val hb0
        rw [hbval, Nat.zero_mul, Nat.zero_add]
        exact ht
    unfold permZ0Sign
    by_cases hlt : (Q.toFun i).val < C
    · have hb0 := hval.mp hlt
      simp [hlt, hb0]
    · have hbne : (P.toFun (decodePair hC i)).1 ≠ 0 := fun h0 => hlt (hval.mpr h0)
      simp [hlt, hbne]
  · have hqne : Q.toFun i ≠ Q.toFun j := fun h => hij (Q.injective h)
    simp [hij, hqne]

/-- Matrix-Level Specht Cross-Coupling Theorem (Theorem B2 for `PermProd 2 C`):
    for any classical permutation `P : PermProd 2 C` (`C > 0`), the unnormalized Specht
    cross-coupling `⟨0, u_C | M^T (Z_0 ⊗ I_C) M | 0, w⟩` vanishes for every zero-sum
    Specht vector `w` if and only if the clean readout bit `(P (0, tau)).1` is constant in `tau`. -/
theorem perm_specht_decoupling_iff_output_const {C : Nat} (hC : 0 < C) (P : PermProd 2 C) :
    let M := permMatProdInt hC P
    (∀ w : Fin C → Int, finSum w = 0 →
      finSum (fun tau : Fin C =>
        finSum (fun tau' : Fin C =>
          matMul (transpose M) (matMul (z0ObsInt C) M)
            (encodePair (0, tau)) (encodePair (0, tau')) * w tau')) = 0) ↔
    (∀ tau1 tau2 : Fin C, (P.toFun (0, tau1)).1 = (P.toFun (0, tau2)).1) := by
  intro M
  have hcollapse : ∀ w : Fin C → Int,
      finSum (fun tau : Fin C =>
        finSum (fun tau' : Fin C =>
          matMul (transpose M) (matMul (z0ObsInt C) M)
            (encodePair (0, tau)) (encodePair (0, tau')) * w tau')) =
      finSum (fun tau : Fin C => permZ0Sign P 0 tau * w tau) := by
    intro w
    apply finSum_congr
    intro tau
    have hinner : (fun tau' : Fin C =>
        matMul (transpose M) (matMul (z0ObsInt C) M)
          (encodePair (0, tau)) (encodePair (0, tau')) * w tau') =
        (fun tau' : Fin C => if tau = tau' then permZ0Sign P 0 tau * w tau else 0) := by
      funext tau'
      rw [perm_heisenberg_z0_diagonal hC P]
      by_cases htt : tau = tau'
      · subst htt
        simp [decodePair_encodePair hC]
      · have hne : encodePair ((0 : Fin 2), tau) ≠ encodePair ((0 : Fin 2), tau') := fun h =>
          htt (congrArg Prod.snd (encodePair_injective hC h))
        simp [htt, hne]
    rw [hinner]
    exact finSum_single_right tau _
  have hiff1 : (∀ w : Fin C → Int, finSum w = 0 →
      finSum (fun tau : Fin C => permZ0Sign P 0 tau * w tau) = 0) ↔
      (∀ tau1 tau2 : Fin C, permZ0Sign P 0 tau1 = permZ0Sign P 0 tau2) :=
    specht_decoupling_iff_const (fun tau => permZ0Sign P 0 tau)
  have hiff2 : (∀ tau1 tau2 : Fin C, permZ0Sign P 0 tau1 = permZ0Sign P 0 tau2) ↔
      (∀ tau1 tau2 : Fin C, (P.toFun (0, tau1)).1 = (P.toFun (0, tau2)).1) := by
    constructor
    · intro h tau1 tau2
      have hs := h tau1 tau2
      unfold permZ0Sign at hs
      match h1 : (P.toFun (0, tau1)).1, h2 : (P.toFun (0, tau2)).1 with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => simp [h1, h2] at hs
      | ⟨1, _⟩, ⟨0, _⟩ => simp [h1, h2] at hs
    · intro h tau1 tau2
      unfold permZ0Sign
      rw [h tau1 tau2]
  constructor
  · intro h
    apply hiff2.mp
    apply hiff1.mp
    intro w hw
    rw [← hcollapse w]
    exact h w hw
  · intro h w hw
    rw [hcollapse w]
    exact (hiff1.mpr (hiff2.mpr h)) w hw

/-- Every strictly catalytic classical permutation (`IsStrictlyCatalytic P f`) has exact zero
    Specht cross-coupling at readout. -/
theorem strictlyCatalytic_specht_decoupled {C : Nat} (hC : 0 < C)
    (P : PermProd 2 C) (f : Fin 2) (hcat : IsStrictlyCatalytic P f) :
    let M := permMatProdInt hC P
    ∀ w : Fin C → Int, finSum w = 0 →
      finSum (fun tau : Fin C =>
        finSum (fun tau' : Fin C =>
          matMul (transpose M) (matMul (z0ObsInt C) M)
            (encodePair (0, tau)) (encodePair (0, tau')) * w tau')) = 0 := by
  exact (perm_specht_decoupling_iff_output_const hC P).mpr (fun tau1 tau2 => by
    rw [hcat.2 tau1, hcat.2 tau2])

/-! ### Part 3B: Exact `s = 1, c = 1` Quantum Catalytic `AND` Gadget (`ch_commutator_s1_c1`) -/

/-- Exact Kronecker product `A ⊗ B` of two `2 × 2` `Dyadic` matrices (wire 0 = MSB, wire 1 = LSB). -/
def kron2 (A B : Mat 2 2 Dyadic) : Mat 4 4 Dyadic := fun i j =>
  A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
  B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Controlled-Hadamard `CH(0 → 1) = I_2 ⊕ H` in `O(4, Z[1/sqrt(2)])`
    (clean wire 0 controls Hadamard on catalyst wire 1). -/
def chGate01 : Mat 4 4 Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.one
  | 1, 1 => Dyadic.one
  | 2, 2 => Dyadic.invSqrt2
  | 2, 3 => Dyadic.invSqrt2
  | 3, 2 => Dyadic.invSqrt2
  | 3, 3 => Dyadic.neg Dyadic.invSqrt2
  | _, _ => Dyadic.zero

/-- `4 × 4` two-qubit SWAP gate exchanging wire 0 and wire 1. -/
def swap4 : Mat 4 4 Dyadic := fun i j =>
  let target : Nat :=
    match j.val with
    | 1 => 2
    | 2 => 1
    | k => k
  if i.val = target then Dyadic.one else Dyadic.zero

/-- Conjugated controlled-Hadamard `W = (H ⊗ I_2) · CH(0 → 1) · (H ⊗ I_2) = |+><+| ⊗ I + |-><-| ⊗ H`. -/
def wGateCH : Mat 4 4 Dyadic :=
  let h0 := kron2 hadamard2 (matId 2)
  matMul (matMul h0 chGate01) h0

/-- Orthogonal matrix commutator `[A, B] = A · B · A^T · B^T` on `Mat 4 4 Dyadic`. -/
def matComm4 (A B : Mat 4 4 Dyadic) : Mat 4 4 Dyadic :=
  matMul (matMul (matMul A B) (transpose A)) (transpose B)

/-- Exact `s = 1, c = 1` quantum catalytic commutator in `O(4, Z[1/sqrt(2)])`:
    `chCommutatorS1C1 U1 U2 = [I_2 ⊗ U1, W (I_2 ⊗ U2) W^T]`. -/
def chCommutatorS1C1 (U1 U2 : Mat 2 2 Dyadic) : Mat 4 4 Dyadic :=
  let A := kron2 (matId 2) U1
  let B := matMul (matMul wGateCH (kron2 (matId 2) U2)) (transpose wGateCH)
  matComm4 A B

/-- Boolean-controlled Pauli `X` gate `X^b` (`I_2` for `false`, `X` for `true`). -/
def pauliXBool (b : Bool) : Mat 2 2 Dyadic :=
  if b then pauliX2 else matId 2

theorem chGate01_orthogonal :
    MatEquiv (matMul (transpose chGate01) chGate01) (matId 4) := by
  decide

theorem swap4_orthogonal :
    matMul (transpose swap4) swap4 = matId 4 := by
  funext i j
  revert i j
  decide

theorem wGateCH_orthogonal :
    MatEquiv (matMul (transpose wGateCH) wGateCH) (matId 4) := by
  decide

theorem wGateCH_symm :
    MatEquiv (transpose wGateCH) wGateCH := by
  decide

/-- Exact `s = 1, c = 1` catalytic AND gadget: for all `(x1, x2) ∈ Bool × Bool`,
    `[I_2 ⊗ X^{x1}, W (I_2 ⊗ X^{x2}) Wᵀ] ≈ X^{x1 && x2} ⊗ I_2` with phase `+1`. Both queries
    act on wire 1 (the catalyst), the result lands on the clean wire 0, and the catalyst
    wire is returned unchanged for every catalyst state. -/
theorem ch_commutator_s1_c1_and_exact (x1 x2 : Bool) :
    MatEquiv (chCommutatorS1C1 (pauliXBool x1) (pauliXBool x2))
             (kron2 (pauliXBool (x1 && x2)) (matId 2)) := by
  cases x1 <;> cases x2 <;> decide

/-- Exact catalytic restoration predicate on `s = 1, c = 1` (`Mat 4 4 Dyadic`):
    both `2 × 2` blocks `M_0, M_1` of `U (|0⟩ ⊗ I_2)` are scalar multiples of `I_2`. -/
def IsScalarCatalytic4 (U : Mat 4 4 Dyadic) : Prop :=
  (U 0 0 ≈ U 1 1) ∧ (U 0 1 ≈ Dyadic.zero) ∧ (U 1 0 ≈ Dyadic.zero) ∧
  (U 2 0 ≈ U 3 1) ∧ (U 2 1 ≈ Dyadic.zero) ∧ (U 3 0 ≈ Dyadic.zero)

instance (U : Mat 4 4 Dyadic) : Decidable (IsScalarCatalytic4 U) := by
  unfold IsScalarCatalytic4
  infer_instance

/-- The 4 real Pauli operators `{I, X, Z, XZ}` generating the real Pauli group on 1 qubit. -/
inductive RealPauli where
  | I
  | X
  | Z
  | XZ
  deriving DecidableEq, Repr

def RealPauli.toMat : RealPauli → Mat 2 2 Dyadic
  | .I => matId 2
  | .X => pauliX2
  | .Z => pauliZ2
  | .XZ => matMul pauliX2 pauliZ2

/-- `chCommutatorS1C1 p1 p2` is scalar-catalytic for each of the 16 pairs `(p1, p2)` of
    single-qubit real Paulis `{I, X, Z, XZ}` (the Pauli group is 2-step nilpotent). -/
theorem ch_commutator_s1_c1_restores_all_real_paulis (p1 p2 : RealPauli) :
    IsScalarCatalytic4 (chCommutatorS1C1 p1.toMat p2.toMat) := by
  cases p1 <;> cases p2 <;> decide

/-- `chCommutatorS1C1` is not scalar-catalytic once one argument is the Hadamard `H`. -/
theorem ch_commutator_s1_c1_shatters_on_hadamard :
    ¬ IsScalarCatalytic4 (chCommutatorS1C1 hadamard2 pauliX2) ∧
    ¬ IsScalarCatalytic4 (chCommutatorS1C1 pauliX2 hadamard2) := by
  decide

/-! ### Part 3C: AND and OR Trees of Every Height at `s = 1, c = 1` -/

theorem matComm4_congr {A1 A2 B1 B2 : Mat 4 4 Dyadic}
    (hA : MatEquiv A1 A2) (hB : MatEquiv B1 B2) :
    MatEquiv (matComm4 A1 B1) (matComm4 A2 B2) :=
  matMul_dyadic_congr
    (matMul_dyadic_congr (matMul_dyadic_congr hA hB) (transpose_dyadic_congr hA))
    (transpose_dyadic_congr hB)

private theorem swap4_conj_kron2_pauliXBool (b : Bool) :
    MatEquiv (matMul (matMul swap4 (kron2 (pauliXBool b) (matId 2))) swap4)
             (kron2 (matId 2) (pauliXBool b)) := by
  cases b <;> decide

/-- First half `0, ..., 2^h - 1` of a vector indexed by `Fin (2^(h+1))`. -/
def leftHalf {α : Type} {h : Nat} (v : Fin (2 ^ (h + 1)) → α) : Fin (2 ^ h) → α :=
  fun i => v ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Second half `2^h, ..., 2^(h+1) - 1` of a vector indexed by `Fin (2^(h+1))`. -/
def rightHalf {α : Type} {h : Nat} (v : Fin (2 ^ (h + 1)) → α) : Fin (2 ^ h) → α :=
  fun i => v ⟨2 ^ h + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

/-- Boolean conjunction over the `2^h` leaves of a complete binary tree of height `h`. -/
def treeAnd : (h : Nat) → (Fin (2 ^ h) → Bool) → Bool
  | 0, leaves => leaves ⟨0, Nat.zero_lt_one⟩
  | h + 1, leaves => treeAnd h (leftHalf leaves) && treeAnd h (rightHalf leaves)

/-- Boolean disjunction over the `2^h` leaves of a complete binary tree of height `h`. -/
def treeOr : (h : Nat) → (Fin (2 ^ h) → Bool) → Bool
  | 0, leaves => leaves ⟨0, Nat.zero_lt_one⟩
  | h + 1, leaves => treeOr h (leftHalf leaves) || treeOr h (rightHalf leaves)

/-- `treeAnd h leaves = true` iff every leaf `i : Fin (2 ^ h)` is `true`. -/
theorem treeAnd_eq_true_iff :
    ∀ (h : Nat) (leaves : Fin (2 ^ h) → Bool),
      treeAnd h leaves = true ↔ ∀ i : Fin (2 ^ h), leaves i = true
  | 0, leaves => by
      constructor
      · intro h0 i
        have hi : i = ⟨0, Nat.zero_lt_one⟩ := by ext; omega
        simpa [treeAnd, hi] using h0
      · intro hall
        exact hall ⟨0, Nat.zero_lt_one⟩
  | h + 1, leaves => by
      simp only [treeAnd, Bool.and_eq_true]
      rw [treeAnd_eq_true_iff h (leftHalf leaves), treeAnd_eq_true_iff h (rightHalf leaves)]
      constructor
      · rintro ⟨hL, hR⟩ i
        by_cases hlt : i.val < 2 ^ h
        · exact hL ⟨i.val, hlt⟩
        · have hi' : i.val - 2 ^ h < 2 ^ h := by
            have hlt2 : i.val < 2 ^ h * 2 := by simpa [Nat.pow_succ] using i.isLt
            omega
          have heq : (⟨2 ^ h + (i.val - 2 ^ h), by have := i.isLt; omega⟩ :
              Fin (2 ^ (h + 1))) = i := by
            ext; dsimp only; omega
          simpa [rightHalf, heq] using hR ⟨i.val - 2 ^ h, hi'⟩
      · intro hall
        exact ⟨fun i => hall _, fun i => hall _⟩

/-- De Morgan for trees: `OR(x) = ¬ AND(¬x)`. -/
theorem treeOr_eq_not_treeAnd_not :
    ∀ (h : Nat) (leaves : Fin (2 ^ h) → Bool),
      treeOr h leaves = !treeAnd h (fun i => !leaves i)
  | 0, leaves => by simp [treeOr, treeAnd]
  | h + 1, leaves => by
      show (treeOr h (leftHalf leaves) || treeOr h (rightHalf leaves)) =
        !(treeAnd h (fun i => !leftHalf leaves i) && treeAnd h (fun i => !rightHalf leaves i))
      rw [treeOr_eq_not_treeAnd_not h, treeOr_eq_not_treeAnd_not h, Bool.not_and]

/-- Recursive CH-commutator circuit on `s = 1` clean and `c = 1` catalyst qubit with leaf
    gates `g : Fin (2^h) → Mat 4 4 Dyadic`: height `0` is the leaf gate; height `h + 1` is
    `[S L S, W (S R S) Wᵀ]` with `S` the SWAP, `W = wGateCH` and `L`, `R` the two subtrees. -/
def chTree : (h : Nat) → (Fin (2 ^ h) → Mat 4 4 Dyadic) → Mat 4 4 Dyadic
  | 0, g => g ⟨0, Nat.zero_lt_one⟩
  | h + 1, g =>
      let A := matMul (matMul swap4 (chTree h (leftHalf g))) swap4
      let B := matMul (matMul wGateCH (matMul (matMul swap4 (chTree h (rightHalf g))) swap4))
        (transpose wGateCH)
      matComm4 A B

/-- If every leaf gate of `chTree h g` is `X^{b_i} ⊗ I_2`, the circuit is
    `X^{AND_i b_i} ⊗ I_2` (exactly, modulo `≈`). -/
theorem chTree_correct :
    ∀ (h : Nat) (g : Fin (2 ^ h) → Mat 4 4 Dyadic) (b : Fin (2 ^ h) → Bool),
      (∀ i, MatEquiv (g i) (kron2 (pauliXBool (b i)) (matId 2))) →
      MatEquiv (chTree h g) (kron2 (pauliXBool (treeAnd h b)) (matId 2))
  | 0, _, _, hg => hg _
  | h + 1, g, b, hg => by
      have ihL := chTree_correct h (leftHalf g) (leftHalf b) (fun i => hg _)
      have ihR := chTree_correct h (rightHalf g) (rightHalf b) (fun i => hg _)
      have hA : MatEquiv (matMul (matMul swap4 (chTree h (leftHalf g))) swap4)
          (kron2 (matId 2) (pauliXBool (treeAnd h (leftHalf b)))) :=
        MatEquiv.trans
          (matMul_dyadic_congr (matMul_dyadic_congr (MatEquiv.refl swap4) ihL)
            (MatEquiv.refl swap4))
          (swap4_conj_kron2_pauliXBool _)
      have hRswap : MatEquiv (matMul (matMul swap4 (chTree h (rightHalf g))) swap4)
          (kron2 (matId 2) (pauliXBool (treeAnd h (rightHalf b)))) :=
        MatEquiv.trans
          (matMul_dyadic_congr (matMul_dyadic_congr (MatEquiv.refl swap4) ihR)
            (MatEquiv.refl swap4))
          (swap4_conj_kron2_pauliXBool _)
      have hB : MatEquiv
          (matMul (matMul wGateCH (matMul (matMul swap4 (chTree h (rightHalf g))) swap4))
            (transpose wGateCH))
          (matMul (matMul wGateCH (kron2 (matId 2) (pauliXBool (treeAnd h (rightHalf b)))))
            (transpose wGateCH)) :=
        matMul_dyadic_congr
          (matMul_dyadic_congr (MatEquiv.refl wGateCH) hRswap)
          (MatEquiv.refl (transpose wGateCH))
      exact MatEquiv.trans (matComm4_congr hA hB)
        (ch_commutator_s1_c1_and_exact (treeAnd h (leftHalf b)) (treeAnd h (rightHalf b)))

/-- The `s = 1, c = 1` AND-tree circuit: `chTree` with the query `X^{x_i} ⊗ I_2` at leaf `i`.
    It makes `4^h` queries. -/
def chAndTree (h : Nat) (leaves : Fin (2 ^ h) → Bool) : Mat 4 4 Dyadic :=
  chTree h (fun i => kron2 (pauliXBool (leaves i)) (matId 2))

/-- For every height `h` and leaf assignment, the two-qubit circuit `chAndTree h leaves`
    equals `X^{treeAnd h leaves} ⊗ I_2`: the AND of `2^h` bits lands on the clean wire 0 and
    the catalyst wire 1 is restored, with `s = 1, c = 1` independent of `h`. -/
theorem chAndTree_correct (h : Nat) (leaves : Fin (2 ^ h) → Bool) :
    MatEquiv (chAndTree h leaves) (kron2 (pauliXBool (treeAnd h leaves)) (matId 2)) :=
  chTree_correct h _ leaves (fun _ => MatEquiv.refl _)

/-- `X ⊗ I_2` on two qubits. -/
def pauliX0 : Mat 4 4 Dyadic := kron2 pauliX2 (matId 2)

private theorem pauliX0_mul_kron2_pauliXBool (b : Bool) :
    MatEquiv (matMul pauliX0 (kron2 (pauliXBool b) (matId 2))) (kron2 (pauliXBool (!b)) (matId 2)) := by
  cases b <;> decide

/-- The `s = 1, c = 1` OR-tree circuit, by De Morgan `X^{OR(x)} = X · X^{AND(¬x)}`: the
    `chTree` with leaf gate `X · X^{x_i}` (one query and one fixed gate), followed by `X ⊗ I_2`. -/
def chOrTree (h : Nat) (leaves : Fin (2 ^ h) → Bool) : Mat 4 4 Dyadic :=
  matMul pauliX0 (chTree h (fun i => matMul pauliX0 (kron2 (pauliXBool (leaves i)) (matId 2))))

/-- For every height `h` and leaf assignment, `chOrTree h leaves` equals
    `X^{treeOr h leaves} ⊗ I_2` on the same `s = 1, c = 1` wires as `chAndTree`. Boolean OR
    trees therefore need no more clean space than AND trees. -/
theorem chOrTree_correct (h : Nat) (leaves : Fin (2 ^ h) → Bool) :
    MatEquiv (chOrTree h leaves) (kron2 (pauliXBool (treeOr h leaves)) (matId 2)) := by
  have hc := chTree_correct h _ (fun i => !leaves i)
    (fun i => pauliX0_mul_kron2_pauliXBool (leaves i))
  rw [treeOr_eq_not_treeAnd_not]
  exact MatEquiv.trans (matMul_dyadic_congr (MatEquiv.refl pauliX0) hc)
    (pauliX0_mul_kron2_pauliXBool _)

private theorem kron2_pauliXBool_orthogonal (b : Bool) :
    MatEquiv (matMul (transpose (kron2 (pauliXBool b) (matId 2)))
                     (kron2 (pauliXBool b) (matId 2)))
             (matId 4) := by
  cases b <;> decide

private theorem kron2_pauliXBool_scalar_catalytic (b : Bool) :
    IsScalarCatalytic4 (kron2 (pauliXBool b) (matId 2)) := by
  cases b <;> decide

theorem isScalarCatalytic4_of_equiv {U V : Mat 4 4 Dyadic}
    (hUV : MatEquiv U V) (hV : IsScalarCatalytic4 V) : IsScalarCatalytic4 U := by
  rcases hV with ⟨h00, h01, h10, h20, h21, h30⟩
  exact ⟨Dyadic.equiv_trans (hUV 0 0) (Dyadic.equiv_trans h00 (Dyadic.equiv_symm (hUV 1 1))),
         Dyadic.equiv_trans (hUV 0 1) h01,
         Dyadic.equiv_trans (hUV 1 0) h10,
         Dyadic.equiv_trans (hUV 2 0) (Dyadic.equiv_trans h20 (Dyadic.equiv_symm (hUV 3 1))),
         Dyadic.equiv_trans (hUV 2 1) h21,
         Dyadic.equiv_trans (hUV 3 0) h30⟩

/-- Every recursive `chAndTree h leaves` circuit is exactly orthogonal over `Dyadic`. -/
theorem chAndTree_orthogonal (h : Nat) (leaves : Fin (2 ^ h) → Bool) :
    MatEquiv (matMul (transpose (chAndTree h leaves)) (chAndTree h leaves)) (matId 4) := by
  have hc := chAndTree_correct h leaves
  exact MatEquiv.trans
    (matMul_dyadic_congr (transpose_dyadic_congr hc) hc)
    (kron2_pauliXBool_orthogonal (treeAnd h leaves))

/-- Every recursive `chAndTree h leaves` circuit satisfies exact scalar catalytic restoration
    across all `2^h` leaves in constant `s = 1, c = 1` space. -/
theorem chAndTree_restores_catalyst (h : Nat) (leaves : Fin (2 ^ h) → Bool) :
    IsScalarCatalytic4 (chAndTree h leaves) :=
  isScalarCatalytic4_of_equiv (chAndTree_correct h leaves)
    (kron2_pauliXBool_scalar_catalytic (treeAnd h leaves))


/-- Every recursive `chOrTree h leaves` circuit satisfies exact scalar catalytic restoration. -/
theorem chOrTree_restores_catalyst (h : Nat) (leaves : Fin (2 ^ h) → Bool) :
    IsScalarCatalytic4 (chOrTree h leaves) :=
  isScalarCatalytic4_of_equiv (chOrTree_correct h leaves)
    (kron2_pauliXBool_scalar_catalytic (treeOr h leaves))

/-! ### Part 3D: Two Classical Wires Cannot Compute AND Catalytically

A basis state of two classical wires is `v : Fin 4` with `v = 2 b_0 + b_1` (wire 0 is the high
bit, as in `kron2`), and bitwise `^^^` is addition in `F_2²`. -/

/-- Bit flip on wire `w` of a two-wire state. -/
def flipWire (w : Fin 2) (v : Fin 4) : Fin 4 := v ^^^ (if w = 0 then 2 else 1)

/-- One step of a classical two-wire program: a fixed permutation of the four basis states
    (any element of `S_4`), or the query `X^{x_i}` on wire `w`. -/
inductive Step2 where
  | gate (P : Perm 4)
  | query (i : Fin 2) (w : Fin 2)

/-- Action of a step on input `x = (x_1, x_2)`. -/
def Step2.eval (x : Bool × Bool) : Step2 → Fin 4 → Fin 4
  | .gate P, v => P.toFun v
  | .query i w, v => if (if i = 0 then x.1 else x.2) then flipWire w v else v

/-- Action of a program on input `x`; the list is read like a matrix product, so the head
    step is applied last. -/
def prog2Eval (x : Bool × Bool) : List Step2 → Fin 4 → Fin 4
  | [], v => v
  | s :: ps, v => s.eval x (prog2Eval x ps v)

/-- `F_2²`-sum of a two-wire state family over the four inputs. -/
def inputXor (F : Bool × Bool → Fin 4) : Fin 4 :=
  F (false, false) ^^^ F (false, true) ^^^ F (true, false) ^^^ F (true, true)

private theorem xor4_zero_cases : ∀ a b c : Fin 4,
    (a = b ∧ c = a ^^^ b ^^^ c) ∨ (a = c ∧ b = a ^^^ b ^^^ c) ∨
      (b = c ∧ a = a ^^^ b ^^^ c) ∨
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ a ^^^ b ^^^ c ∧ b ≠ a ^^^ b ^^^ c ∧ c ≠ a ^^^ b ^^^ c) := by
  decide

private theorem xor_four_distinct_aux : ∀ a b c d : Fin 4,
    (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) ∨ a ^^^ b ^^^ c ^^^ d = 0 := by
  decide

private theorem xor_four_distinct {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : a ^^^ b ^^^ c ^^^ d = 0 := by
  rcases xor_four_distinct_aux a b c d with (h | h | h | h | h | h) | h
  · exact absurd h hab
  · exact absurd h hac
  · exact absurd h had
  · exact absurd h hbc
  · exact absurd h hbd
  · exact absurd h hcd
  · exact h

private theorem xor_zero_iff (a b c d : Fin 4) : a ^^^ b ^^^ c ^^^ d = 0 ↔ d = a ^^^ b ^^^ c := by
  revert a b c d
  decide

/-- Every permutation of `F_2²` is affine: it preserves `a + b + c + d = 0`. (Four points
    with zero sum either pair up or are all of `F_2²`.) -/
theorem perm4_preserves_xor_zero (P : Perm 4) {a b c d : Fin 4} (h : a ^^^ b ^^^ c ^^^ d = 0) :
    P.toFun a ^^^ P.toFun b ^^^ P.toFun c ^^^ P.toFun d = 0 := by
  rw [xor_zero_iff] at h
  subst h
  have hpair : ∀ u v : Fin 4, u ^^^ u ^^^ v ^^^ v = 0 ∧ u ^^^ v ^^^ u ^^^ v = 0 ∧
      u ^^^ v ^^^ v ^^^ u = 0 := by decide
  rcases xor4_zero_cases a b c with ⟨hab, hc⟩ | ⟨hac, hb⟩ | ⟨hbc, ha⟩ |
      ⟨hab, hac, hbc, had, hbd, hcd⟩
  · rw [← hc, hab]; exact (hpair _ _).1
  · rw [← hb, hac]; exact (hpair _ _).2.1
  · rw [← ha, hbc]; exact (hpair _ _).2.2
  · exact xor_four_distinct (fun e => hab (P.injective e)) (fun e => hac (P.injective e))
      (fun e => had (P.injective e)) (fun e => hbc (P.injective e))
      (fun e => hbd (P.injective e)) (fun e => hcd (P.injective e))

private theorem query_preserves_xor_zero : ∀ (i w : Fin 2) (a b c : Fin 4),
    (Step2.query i w).eval (false, false) a ^^^ (Step2.query i w).eval (false, true) b ^^^
      (Step2.query i w).eval (true, false) c ^^^
      (Step2.query i w).eval (true, true) (a ^^^ b ^^^ c) = 0 := by
  decide

/-- Invariant of classical two-wire programs: for every start state `v`, the `F_2²`-sum over
    the four inputs of the final state is `0`. Gates are affine (`perm4_preserves_xor_zero`)
    and queries add `x_i e_w`, whose sum over the four inputs vanishes. -/
theorem prog2_inputXor_eq_zero (prog : List Step2) (v : Fin 4) :
    inputXor (fun x => prog2Eval x prog v) = 0 := by
  induction prog with
  | nil => show v ^^^ v ^^^ v ^^^ v = 0; revert v; decide
  | cons s ps ih =>
      cases s with
      | gate P => exact perm4_preserves_xor_zero P ih
      | query i w =>
          have hd : prog2Eval (true, true) ps v = prog2Eval (false, false) ps v ^^^
              prog2Eval (false, true) ps v ^^^ prog2Eval (true, false) ps v :=
            (xor_zero_iff _ _ _ _).mp ih
          show (Step2.query i w).eval (false, false) (prog2Eval (false, false) ps v) ^^^
            (Step2.query i w).eval (false, true) (prog2Eval (false, true) ps v) ^^^
            (Step2.query i w).eval (true, false) (prog2Eval (true, false) ps v) ^^^
            (Step2.query i w).eval (true, true) (prog2Eval (true, true) ps v) = 0
          rw [hd]
          exact query_preserves_xor_zero i w _ _ _

/-- Two classical wires cannot compute AND catalytically: no program of `S_4` gates and
    bit-flip queries (on either wire) maps the start state `v` to `X^{x_1 ∧ x_2} ⊗ I_2 · v`
    (wire 0 flipped iff `x_1 ∧ x_2`, catalyst wire 1 restored) on all four inputs, for any
    `v` and any length. The obstruction is `prog2_inputXor_eq_zero`: the target's `F_2²`-sum
    over inputs is `e_0 ≠ 0`. This is the width-4 case of Barrington's theorem: `S_4` is
    solvable (`S_4 = AGL(2, F_2)`), whereas three classical wires suffice for AND trees, since
    `S_8 ⊇ A_5` admits Barrington's width-5 commutator programs (not formalized here). Together
    with `chAndTree_correct` it separates two quantum wires from two classical wires at the
    same `4^h` query count. -/
theorem no_s4_classical_2wire_catalytic_and (prog : List Step2) (v : Fin 4) :
    ¬ ∀ x1 x2 : Bool, prog2Eval (x1, x2) prog v = if x1 && x2 then flipWire 0 v else v := by
  intro h
  have hinv := prog2_inputXor_eq_zero prog v
  simp only [inputXor, h] at hinv
  clear h
  revert hinv
  revert v
  decide

/-- The two-wire model is not degenerate: the program `[X^{x_2} on wire 0, X^{x_1} on wire 0]`
    computes `X^{x_1 ⊕ x_2} ⊗ I_2`. -/
theorem classical_2wire_xor (x1 x2 : Bool) (v : Fin 4) :
    prog2Eval (x1, x2) [.query 1 0, .query 0 0] v = if xor x1 x2 then flipWire 0 v else v := by
  revert x1 x2 v
  decide

end PvPCore
