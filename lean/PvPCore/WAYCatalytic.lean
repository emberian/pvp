/-
  PvPCore/WAYCatalytic.lean
  Wigner-Araki-Yanase (WAY) conservation obstructions, Johan Åberg's (PRL 2014) entangled
  marginal catalysis lock and extremal-eigenstate freezing, quantitative battery-drain bounds
  with tight finite-L ladder saturation, and the dual-rail decoherence-free subspace (DFS)
  degenerate escape hatch.

  100% Classical.choice-free operator, partial-trace, and PSD Gram-factorization foundation
  over any `CommRingOps R`, `LinearOrderedCommRing R`, and `DyadicQ = Z[1/sqrt(2)]`.
-/

import PvPCore.PositivMonotone
import PvPCore.ExactSpaceCollapse

namespace PvPCore

/-! ### Part 1: Bipartite Indexing, Kronecker Product, Partial Trace, & Additive Charges -/

theorem pos_right_of_fin_mul {dS dC : Nat} (idx : Fin (dS * dC)) : 0 < dC := by
  rcases Nat.eq_zero_or_pos dC with rfl | hpos
  · exact absurd idx.isLt (Nat.not_lt_zero _)
  · exact hpos
def splitIdx {dS dC : Nat} (idx : Fin (dS * dC)) : Fin dS × Fin dC :=
  decodePair (pos_right_of_fin_mul idx) idx
@[simp] theorem splitIdx_encodePair {dS dC : Nat} (p : Fin dS × Fin dC) : splitIdx (encodePair p) = p :=
  decodePair_encodePair (pos_right_of_fin_mul (encodePair p)) p
@[simp] theorem encodePair_splitIdx {dS dC : Nat} (idx : Fin (dS * dC)) : encodePair (splitIdx idx) = idx :=
  encodePair_decodePair (pos_right_of_fin_mul idx) idx
theorem encodePair_inj {dS dC : Nat} {p q : Fin dS × Fin dC} (h : encodePair p = encodePair q) : p = q := by
  have h' := congrArg splitIdx h; rwa [splitIdx_encodePair, splitIdx_encodePair] at h'

/-- Explicitly product-indexed bipartite operator `(Fin dS × Fin dC) → (Fin dS × Fin dC) → R`. -/
abbrev BipartiteMat (dS dC : Nat) (R : Type) := (Fin dS × Fin dC) → (Fin dS × Fin dC) → R
def toBipartiteMat {dS dC : Nat} {R : Type} (M : Mat (dS * dC) (dS * dC) R) : BipartiteMat dS dC R :=
  fun p q => M (encodePair p) (encodePair q)
def ofBipartiteMat {dS dC : Nat} {R : Type} (B : BipartiteMat dS dC R) : Mat (dS * dC) (dS * dC) R :=
  fun row col => B (splitIdx row) (splitIdx col)
@[simp] theorem toBipartiteMat_ofBipartiteMat {dS dC : Nat} {R : Type} (B : BipartiteMat dS dC R) :
    toBipartiteMat (ofBipartiteMat B) = B := by funext p q; simp [toBipartiteMat, ofBipartiteMat]
@[simp] theorem ofBipartiteMat_toBipartiteMat {dS dC : Nat} {R : Type} (M : Mat (dS * dC) (dS * dC) R) :
    ofBipartiteMat (toBipartiteMat M) = M := by funext r c; simp [toBipartiteMat, ofBipartiteMat]
theorem vec_prod_ext {dS dC : Nat} {R : Type} {u v : Fin (dS * dC) → R}
    (h : ∀ (i : Fin dS) (τ : Fin dC), u (encodePair (i, τ)) = v (encodePair (i, τ))) : u = v := by
  funext idx; rw [← encodePair_splitIdx idx]; exact h (splitIdx idx).1 (splitIdx idx).2
theorem mat_prod_ext {mS nS mC nC : Nat} {R : Type} {M N : Mat (mS * mC) (nS * nC) R}
    (h : ∀ (i : Fin mS) (τ1 : Fin mC) (j : Fin nS) (τ2 : Fin nC),
      M (encodePair (i, τ1)) (encodePair (j, τ2)) = N (encodePair (i, τ1)) (encodePair (j, τ2))) : M = N := by
  funext r c; rw [← encodePair_splitIdx r, ← encodePair_splitIdx c]
  exact h (splitIdx r).1 (splitIdx r).2 (splitIdx c).1 (splitIdx c).2

section KroneckerAndPartialTrace

open CommRingOps

variable {R : Type} [CommRingOps R]

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin n → R) :
    finSum (fun i : Fin m => f (Fin.cast h i)) = finSum f := by subst h; rfl

/-- Product Fubini decomposition: summing over `Fin (dS * dC)` equals nested `finSum` over
    `Fin dS` and `Fin dC` along `encodePair`, for ALL `dS, dC : Nat` (including `0`). -/
theorem finSum_prod_encodePair {dS dC : Nat} (f : Fin (dS * dC) → R) :
    finSum f = finSum (fun i : Fin dS => finSum (fun τ : Fin dC => f (encodePair (i, τ)))) := by
  induction dS with
  | zero => rw [← finSum_cast (Nat.zero_mul dC).symm f]; rfl
  | succ dS ih => rw [← finSum_cast (Nat.succ_mul dS dC).symm f, finSum_split, ih]; simp only [finSum]; congr 1

/-- Rectangular Kronecker (tensor) product `A ⊗ B` of matrices over any `CommRingOps R`. -/
def matKron {mS nS mC nC : Nat} (A : Mat mS nS R) (B : Mat mC nC R) : Mat (mS * mC) (nS * nC) R :=
  fun row col => A (splitIdx row).1 (splitIdx col).1 * B (splitIdx row).2 (splitIdx col).2

@[simp] theorem matKron_encodePair {mS nS mC nC : Nat} (A : Mat mS nS R) (B : Mat mC nC R)
    (i : Fin mS) (τ1 : Fin mC) (j : Fin nS) (τ2 : Fin nC) :
    matKron A B (encodePair (i, τ1)) (encodePair (j, τ2)) = A i j * B τ1 τ2 := by simp [matKron]

/-- Tensor product `ψ ⊗ τ` of vectors, basis kets, bilinear inner product, and rank-1 projectors. -/
def vecKron {dS dC : Nat} (ψ : Fin dS → R) (τ : Fin dC → R) : Fin (dS * dC) → R :=
  fun idx => ψ (splitIdx idx).1 * τ (splitIdx idx).2

@[simp] theorem vecKron_encodePair {dS dC : Nat} (ψ : Fin dS → R) (τ : Fin dC → R)
    (i : Fin dS) (t : Fin dC) : vecKron ψ τ (encodePair (i, t)) = ψ i * τ t := by simp [vecKron]

def stdKet {n : Nat} (k : Fin n) : Fin n → R := fun i => if i = k then 1 else 0
def ketAdd {n : Nat} (u v : Fin n → R) : Fin n → R := fun i => u i + v i
def ketScale {n : Nat} (c : R) (u : Fin n → R) : Fin n → R := fun i => c * u i
def ketDot {n : Nat} (u v : Fin n → R) : R := finSum (fun i : Fin n => u i * v i)
def outerKet {m n : Nat} (u : Fin m → R) (v : Fin n → R) : Mat m n R := fun i j => u i * v j
def projKet {n : Nat} (ψ : Fin n → R) : Mat n n R := outerKet ψ ψ
def matFinSum {m n k : Nat} (F : Fin k → Mat m n R) : Mat m n R := fun i j => finSum (fun l => F l i j)
def frobNormSq {m n : Nat} (A : Mat m n R) : R := finSum (fun i => finSum (fun j => A i j * A i j))

/-- Mixed-product law `(A ⊗ B)(C ⊗ D) = (A C) ⊗ (B D)`. -/
theorem matKron_mul {aS bS cS aC bC cC : Nat}
    (A : Mat aS bS R) (B : Mat aC bC R) (C : Mat bS cS R) (D : Mat bC cC R) :
    matMul (matKron A B) (matKron C D) = matKron (matMul A C) (matMul B D) := by
  apply mat_prod_ext; intro i τ1 j τ2
  simp only [matMul, matKron_encodePair]; rw [finSum_prod_encodePair]; simp only [matKron_encodePair]
  calc finSum (fun l => finSum (fun t => (A i l * B τ1 t) * (C l j * D t τ2)))
      = finSum (fun l => (A i l * C l j) * finSum (fun t => B τ1 t * D t τ2)) :=
        finSum_congr (fun l => by rw [← finSum_mul_left]; exact finSum_congr (fun t => by poly_ring_r))
    _ = finSum (fun l => A i l * C l j) * finSum (fun t => B τ1 t * D t τ2) := finSum_mul_right _ _

theorem transpose_matKron {mS nS mC nC : Nat} (A : Mat mS nS R) (B : Mat mC nC R) :
    transpose (matKron A B) = matKron (transpose A) (transpose B) := by
  apply mat_prod_ext; intro i τ1 j τ2; simp [transpose, matKron_encodePair]

theorem matKron_id (dS dC : Nat) :
    matKron (matId dS (R := R)) (matId dC (R := R)) = matId (dS * dC) := by
  apply mat_prod_ext; intro i τ1 j τ2; simp only [matKron_encodePair, matId]
  by_cases hi : i = j
  · subst hi; by_cases hτ : τ1 = τ2
    · subst hτ; simp [one_mul]
    · simp [hτ, show encodePair (i, τ1) ≠ encodePair (i, τ2) from fun h => hτ (congrArg Prod.snd (encodePair_inj h)), mul_zero]
  · simp [hi, show encodePair (i, τ1) ≠ encodePair (j, τ2) from fun h => hi (congrArg Prod.fst (encodePair_inj h)), zero_mul]

theorem matTrace_matKron {dS dC : Nat} (A : Mat dS dS R) (B : Mat dC dC R) :
    matTrace (matKron A B) = matTrace A * matTrace B := by
  unfold matTrace; rw [finSum_prod_encodePair]; simp only [matKron_encodePair]
  rw [finSum_congr (fun i => finSum_mul_left (A i i) (fun τ => B τ τ)), finSum_mul_right]

theorem matKron_outerKet {mS nS mC nC : Nat}
    (u1 : Fin mS → R) (u2 : Fin nS → R) (v1 : Fin mC → R) (v2 : Fin nC → R) :
    matKron (outerKet u1 u2) (outerKet v1 v2) = outerKet (vecKron u1 v1) (vecKron u2 v2) := by
  apply mat_prod_ext; intro i τ1 j τ2; simp only [matKron_encodePair, outerKet, vecKron_encodePair]; poly_ring_r

theorem matKron_projKet {dS dC : Nat} (ψ : Fin dS → R) (τ : Fin dC → R) :
    matKron (projKet ψ) (projKet τ) = projKet (vecKron ψ τ) := matKron_outerKet ψ ψ τ τ

theorem matVec_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS R) (B : Mat mC nC R) (ψ : Fin nS → R) (τ : Fin nC → R) :
    matVec (matKron A B) (vecKron ψ τ) = vecKron (matVec A ψ) (matVec B τ) := by
  apply vec_prod_ext; intro i t1
  simp only [matVec, vecKron_encodePair]; rw [finSum_prod_encodePair]; simp only [matKron_encodePair, vecKron_encodePair]
  calc finSum (fun j => finSum (fun t2 => (A i j * B t1 t2) * (ψ j * τ t2)))
      = finSum (fun j => (A i j * ψ j) * finSum (fun t2 => B t1 t2 * τ t2)) :=
        finSum_congr (fun j => by rw [← finSum_mul_left]; exact finSum_congr (fun t2 => by poly_ring_r))
    _ = finSum (fun j => A i j * ψ j) * finSum (fun t2 => B t1 t2 * τ t2) := finSum_mul_right _ _

theorem ketDot_vecKron {dS dC : Nat} (u1 u2 : Fin dS → R) (v1 v2 : Fin dC → R) :
    ketDot (vecKron u1 v1) (vecKron u2 v2) = ketDot u1 u2 * ketDot v1 v2 := by
  unfold ketDot; rw [finSum_prod_encodePair]; simp only [vecKron_encodePair]
  calc finSum (fun i => finSum (fun τ => (u1 i * v1 τ) * (u2 i * v2 τ)))
      = finSum (fun i => (u1 i * u2 i) * finSum (fun τ => v1 τ * v2 τ)) :=
        finSum_congr (fun i => by rw [← finSum_mul_left]; exact finSum_congr (fun τ => by poly_ring_r))
    _ = finSum (fun i => u1 i * u2 i) * finSum (fun τ => v1 τ * v2 τ) := finSum_mul_right _ _

/-- Partial traces `partialTraceCat` (`Tr_C`) and `partialTraceSys` (`Tr_S`). -/
def partialTraceCat {dS dC : Nat} (ρ : Mat (dS * dC) (dS * dC) R) : Mat dS dS R :=
  fun i j => finSum (fun τ : Fin dC => ρ (encodePair (i, τ)) (encodePair (j, τ)))

def partialTraceSys {dS dC : Nat} (ρ : Mat (dS * dC) (dS * dC) R) : Mat dC dC R :=
  fun τ1 τ2 => finSum (fun i : Fin dS => ρ (encodePair (i, τ1)) (encodePair (i, τ2)))

theorem matTrace_partialTraceCat {dS dC : Nat} (ρ : Mat (dS * dC) (dS * dC) R) :
    matTrace (partialTraceCat ρ) = matTrace ρ := (finSum_prod_encodePair (fun idx => ρ idx idx)).symm

theorem matTrace_partialTraceSys {dS dC : Nat} (ρ : Mat (dS * dC) (dS * dC) R) :
    matTrace (partialTraceSys ρ) = matTrace ρ := by
  unfold matTrace partialTraceSys; rw [finSum_comm]; exact (finSum_prod_encodePair (fun idx => ρ idx idx)).symm

theorem partialTraceCat_matKron {dS dC : Nat} (ρS : Mat dS dS R) (σC : Mat dC dC R) :
    partialTraceCat (matKron ρS σC) = matScale (matTrace σC) ρS := by
  funext i j; unfold partialTraceCat matScale matTrace; simp only [matKron_encodePair]; rw [finSum_mul_left, mul_comm]

theorem partialTraceSys_matKron {dS dC : Nat} (ρS : Mat dS dS R) (σC : Mat dC dC R) :
    partialTraceSys (matKron ρS σC) = matScale (matTrace ρS) σC := by
  funext τ1 τ2; unfold partialTraceSys matScale matTrace; simp only [matKron_encodePair]
  exact finSum_mul_right (fun i => ρS i i) (σC τ1 τ2)

private theorem matScale_one_way {m n : Nat} (A : Mat m n R) : matScale (1 : R) A = A :=
  funext (fun i => funext (fun j => one_mul (A i j)))

private theorem matTrace_add_way {n : Nat} (A B : Mat n n R) :
    matTrace (matAdd A B) = matTrace A + matTrace B := finSum_add (fun i => A i i) (fun i => B i i)

private theorem matTrace_sub_way {n : Nat} (A B : Mat n n R) :
    matTrace (matSub A B) = matTrace A - matTrace B := finSum_sub (fun i => A i i) (fun i => B i i)

/-- Partial-trace duality on `S`: `Tr((QS ⊗ I_C) · ρ) = Tr(QS · Tr_C(ρ))`. -/
theorem trace_matKron_id_right {dS dC : Nat}
    (QS : Mat dS dS R) (ρ : Mat (dS * dC) (dS * dC) R) :
    matTrace (matMul (matKron QS (matId dC)) ρ) = matTrace (matMul QS (partialTraceCat ρ)) := by
  unfold matTrace matMul partialTraceCat; rw [finSum_prod_encodePair]
  refine finSum_congr (fun i => ?_)
  calc finSum (fun τ1 => finSum (fun col => matKron QS (matId dC) (encodePair (i, τ1)) col * ρ col (encodePair (i, τ1))))
      = finSum (fun τ1 => finSum (fun j => QS i j * ρ (encodePair (j, τ1)) (encodePair (i, τ1)))) :=
        finSum_congr (fun τ1 => by
          rw [finSum_prod_encodePair]
          refine finSum_congr (fun j => ?_)
          rw [finSum_eq_single τ1 (fun τ2 hne => by simp [matKron_encodePair, matId, Ne.symm hne, mul_zero, zero_mul])]
          simp [matKron_encodePair, matId, mul_one])
    _ = finSum (fun j => QS i j * finSum (fun τ1 => ρ (encodePair (j, τ1)) (encodePair (i, τ1)))) := by
        rw [finSum_comm]; exact finSum_congr (fun j => finSum_mul_left _ _)

/-- Partial-trace duality on `C`: `Tr((I_S ⊗ QC) · ρ) = Tr(QC · Tr_S(ρ))`. -/
theorem trace_matKron_id_left {dS dC : Nat}
    (QC : Mat dC dC R) (ρ : Mat (dS * dC) (dS * dC) R) :
    matTrace (matMul (matKron (matId dS) QC) ρ) = matTrace (matMul QC (partialTraceSys ρ)) := by
  unfold matTrace matMul partialTraceSys; rw [finSum_prod_encodePair, finSum_comm]
  refine finSum_congr (fun τ1 => ?_)
  calc finSum (fun i => finSum (fun col => matKron (matId dS) QC (encodePair (i, τ1)) col * ρ col (encodePair (i, τ1))))
      = finSum (fun i => finSum (fun τ2 => QC τ1 τ2 * ρ (encodePair (i, τ2)) (encodePair (i, τ1)))) :=
        finSum_congr (fun i => by
          rw [finSum_prod_encodePair, finSum_eq_single i (fun j hne =>
            finSum_eq_zero (fun τ2 => by simp [matKron_encodePair, matId, Ne.symm hne, zero_mul]))]
          exact finSum_congr (fun τ2 => by simp [matKron_encodePair, matId, one_mul]))
    _ = finSum (fun τ2 => QC τ1 τ2 * finSum (fun i => ρ (encodePair (i, τ2)) (encodePair (i, τ1)))) := by
        rw [finSum_comm]; exact finSum_congr (fun τ2 => finSum_mul_left _ _)

/-- Additive total bipartite charge `Q_tot = QS ⊗ I_C + I_S ⊗ QC`. -/
def additiveCharge {dS dC : Nat} (QS : Mat dS dS R) (QC : Mat dC dC R) : Mat (dS * dC) (dS * dC) R :=
  matAdd (matKron QS (matId dC)) (matKron (matId dS) QC)

/-- **Fundamental Partial-Trace Expectation Law (`trace_additiveCharge_decomp`)**:
    `Tr((QS ⊗ I_C + I_S ⊗ QC) · ρ) = Tr(QS · Tr_C(ρ)) + Tr(QC · Tr_S(ρ))`. -/
theorem trace_additiveCharge_decomp {dS dC : Nat}
    (QS : Mat dS dS R) (QC : Mat dC dC R) (ρ : Mat (dS * dC) (dS * dC) R) :
    matTrace (matMul (additiveCharge QS QC) ρ) =
      matTrace (matMul QS (partialTraceCat ρ)) + matTrace (matMul QC (partialTraceSys ρ)) := by
  unfold additiveCharge; rw [matMul_add_left, matTrace_add_way, trace_matKron_id_right, trace_matKron_id_left]

/-- **Unitary / Isometry Charge Conservation (`conserved_charge_trace_invariant`)**:
    If `W^T * W = I` and `W * Q_tot = Q_tot * W`, then `Tr(Q_tot · (W ρ W^T)) = Tr(Q_tot · ρ)`. -/
theorem conserved_charge_trace_invariant {N : Nat} (W Q_tot ρ : Mat N N R)
    (hW : matMul (transpose W) W = matId N) (hComm : matMul W Q_tot = matMul Q_tot W) :
    matTrace (matMul Q_tot (matMul (matMul W ρ) (transpose W))) = matTrace (matMul Q_tot ρ) := by
  rw [← matMul_assoc Q_tot (matMul W ρ) (transpose W), matTrace_mul_comm _ (transpose W),
      ← matMul_assoc Q_tot W ρ, ← matMul_assoc (transpose W) (matMul Q_tot W) ρ,
      ← hComm, ← matMul_assoc (transpose W) W Q_tot, hW, matMul_id_left]

/-! ### Part 2: Theorem 1 — Exact Product-State WAY Obstruction -/

theorem matTrace_projKet {n : Nat} (ψ : Fin n → R) : matTrace (projKet ψ) = ketDot ψ ψ := rfl

theorem matTrace_mul_projKet {n : Nat} (Q : Mat n n R) (ψ : Fin n → R) :
    matTrace (matMul Q (projKet ψ)) = ketDot ψ (matVec Q ψ) := by
  unfold matTrace matMul projKet outerKet ketDot matVec
  refine finSum_congr (fun i => ?_)
  rw [← finSum_mul_left]; exact finSum_congr (fun j => by poly_ring_r)

theorem conj_projKet {m n : Nat} (W : Mat m n R) (v : Fin n → R) :
    matMul (matMul W (projKet v)) (transpose W) = projKet (matVec W v) := by
  funext i j; unfold matMul projKet outerKet transpose matVec
  calc finSum (fun b => finSum (fun a => W i a * (v a * v b)) * W j b)
      = finSum (fun b => finSum (fun a => W i a * v a) * (W j b * v b)) :=
        finSum_congr (fun b => by rw [← finSum_mul_right, ← finSum_mul_right]; exact finSum_congr (fun a => by poly_ring_r))
    _ = finSum (fun a => W i a * v a) * finSum (fun b => W j b * v b) := finSum_mul_left _ _

theorem ketDot_matVec_isometry {m n : Nat} (W : Mat m n R) (v : Fin n → R)
    (hW : matMul (transpose W) W = matId n) : ketDot (matVec W v) (matVec W v) = ketDot v v := by
  rw [← matTrace_projKet (matVec W v), ← conj_projKet W v, matMul_assoc W (projKet v) (transpose W),
      matTrace_mul_comm W _, matMul_assoc (projKet v) (transpose W) W, hW, matMul_id_right, matTrace_projKet]

theorem ketDot_matVec_pullback {m n : Nat} (U : Mat m n R) (Q : Mat m m R) (ψ : Fin n → R) :
    ketDot (matVec U ψ) (matVec Q (matVec U ψ)) =
      ketDot ψ (matVec (matMul (transpose U) (matMul Q U)) ψ) := by
  rw [← matTrace_mul_projKet Q (matVec U ψ), ← conj_projKet U ψ,
      ← matMul_assoc Q (matMul U (projKet ψ)) (transpose U), matTrace_mul_comm _ (transpose U),
      ← matMul_assoc Q U (projKet ψ), ← matMul_assoc (transpose U) (matMul Q U) (projKet ψ), matTrace_mul_projKet]

/-- **Single-State Product WAY Expectation Lock (`way_product_state_expectation_eq`)**:
    Over ANY `CommRingOps R`, if `W^T W = I`, `[W, QS ⊗ I_C + I_S ⊗ QC] = 0`, `⟨τ | τ⟩ = 1`,
    and `W (ψ ⊗ τ) = ψ' ⊗ τ` for a SINGLE input state `ψ`, then `⟨ψ' | QS | ψ'⟩ = ⟨ψ | QS | ψ⟩`! -/
theorem way_product_state_expectation_eq {dS dC : Nat}
    (QS : Mat dS dS R) (QC : Mat dC dC R) (W : Mat (dS * dC) (dS * dC) R)
    (ψ ψ' : Fin dS → R) (τ : Fin dC → R)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS QC) = matMul (additiveCharge QS QC) W)
    (hτ : ketDot τ τ = 1) (hAct : matVec W (vecKron ψ τ) = vecKron ψ' τ) :
    ketDot ψ' (matVec QS ψ') = ketDot ψ (matVec QS ψ) := by
  have hnorm_eq : ketDot ψ' ψ' = ketDot ψ ψ := by
    have h1 := ketDot_matVec_isometry W (vecKron ψ τ) hW
    rwa [hAct, ketDot_vecKron, ketDot_vecKron, hτ, mul_one, mul_one] at h1
  let ρ := projKet (vecKron ψ τ)
  have hinv := conserved_charge_trace_invariant W (additiveCharge QS QC) ρ hW hComm
  have hρ_eq : ρ = matKron (projKet ψ) (projKet τ) := (matKron_projKet ψ τ).symm
  have hρ'_eq : matMul (matMul W ρ) (transpose W) = matKron (projKet ψ') (projKet τ) := by
    dsimp only [ρ]; rw [conj_projKet, hAct, ← matKron_projKet]
  rw [trace_additiveCharge_decomp, trace_additiveCharge_decomp, hρ'_eq, hρ_eq,
      partialTraceCat_matKron, partialTraceCat_matKron, partialTraceSys_matKron, partialTraceSys_matKron,
      matTrace_projKet τ, hτ, matScale_one_way, matScale_one_way,
      matTrace_projKet ψ, matTrace_projKet ψ', hnorm_eq] at hinv
  have hcancel := add_right_cancel hinv
  rwa [matTrace_mul_projKet, matTrace_mul_projKet] at hcancel

theorem matVec_stdKet {m n : Nat} (A : Mat m n R) (k : Fin n) : matVec A (stdKet k) = fun i => A i k := by
  funext i; unfold matVec stdKet
  rw [finSum_eq_single k (fun j hne => by simp [hne, mul_zero])]; simp [mul_one]

theorem matVec_ketAdd {m n : Nat} (A : Mat m n R) (u v : Fin n → R) :
    matVec A (ketAdd u v) = ketAdd (matVec A u) (matVec A v) := by
  funext i; unfold matVec ketAdd; rw [← finSum_add]; exact finSum_congr (fun j => left_distrib _ _ _)

theorem vecKron_ketAdd_left {dS dC : Nat} (u v : Fin dS → R) (τ : Fin dC → R) :
    vecKron (ketAdd u v) τ = ketAdd (vecKron u τ) (vecKron v τ) := by
  apply vec_prod_ext; intro i t; simp only [vecKron_encodePair, ketAdd]; exact right_distrib _ _ _

theorem ketDot_ketAdd_bilinear {n : Nat} (M : Mat n n R) (u v : Fin n → R) :
    ketDot (ketAdd u v) (matVec M (ketAdd u v)) =
      ketDot u (matVec M u) + ketDot u (matVec M v) + ketDot v (matVec M u) + ketDot v (matVec M v) := by
  rw [matVec_ketAdd]; unfold ketDot ketAdd
  calc finSum (fun i => (u i + v i) * (matVec M u i + matVec M v i))
      = finSum (fun i => (u i * matVec M u i + u i * matVec M v i) +
          (v i * matVec M u i + v i * matVec M v i)) := finSum_congr (fun _ => by poly_ring_r)
    _ = _ := by rw [finSum_add, finSum_add, finSum_add]; poly_ring_r

end KroneckerAndPartialTrace

section WAYPolarization

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem symm_eq_zero_of_basis_and_pair_quad {n : Nat} (M : Mat n n R)
    (hSymm : transpose M = M)
    (hBasis : ∀ i : Fin n, ketDot (stdKet i) (matVec M (stdKet i)) = 0)
    (hPair : ∀ i j : Fin n,
      ketDot (ketAdd (stdKet i) (stdKet j)) (matVec M (ketAdd (stdKet i) (stdKet j))) = 0) :
    M = matZero n n := by
  funext i j; change M i j = 0
  have hp := hPair i j
  rw [ketDot_ketAdd_bilinear, hBasis i, hBasis j] at hp
  have hij1 : ketDot (stdKet i) (matVec M (stdKet j)) = M i j := by
    rw [matVec_stdKet]; unfold ketDot stdKet
    rw [finSum_eq_single i (fun k hne => by simp [hne, zero_mul])]; simp [one_mul]
  have hij2 : ketDot (stdKet j) (matVec M (stdKet i)) = M i j := by
    rw [matVec_stdKet]; unfold ketDot stdKet
    rw [finSum_eq_single j (fun k hne => by simp [hne, zero_mul])]
    simp only [↓reduceIte, one_mul]; exact congrFun (congrFun hSymm i) j
  rw [hij1, hij2] at hp
  have h2 : M i j + M i j = 0 := by rw [← hp]; poly_ring_r
  exact eq_zero_of_add_self_eq_zero h2

/-- **Theorem 1A — Exact Product-State WAY Pullback Lock (`way_product_catalysis_pullback_eq`)**:
    Over ANY `LinearOrderedCommRing R`, if `QS` is symmetric, `W^T W = I`,
    `[W, QS ⊗ I_C + I_S ⊗ QC] = 0`, `⟨τ | τ⟩ = 1`, and `W (|i⟩ ⊗ τ) = (U |i⟩) ⊗ τ` for every
    system basis state `|i⟩`, then `U^T * QS * U = QS`! -/
theorem way_product_catalysis_pullback_eq {dS dC : Nat}
    (QS U : Mat dS dS R) (QC : Mat dC dC R)
    (W : Mat (dS * dC) (dS * dC) R) (τ : Fin dC → R)
    (hSymm : transpose QS = QS) (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS QC) = matMul (additiveCharge QS QC) W)
    (hτ : ketDot τ τ = 1)
    (hBasisAct : ∀ i : Fin dS, matVec W (vecKron (stdKet i) τ) = vecKron (matVec U (stdKet i)) τ) :
    matMul (transpose U) (matMul QS U) = QS := by
  let D := matSub (matMul (transpose U) (matMul QS U)) QS
  have hDSymm : transpose D = D := by
    funext i j; dsimp only [D, matSub, transpose]
    have ht : transpose (matMul (transpose U) (matMul QS U)) = matMul (transpose U) (matMul QS U) := by
      rw [transpose_matMul, transpose_matMul, transpose_transpose, hSymm, matMul_assoc]
    change (transpose (matMul (transpose U) (matMul QS U))) i j - (transpose QS) i j = _
    rw [congrFun (congrFun ht i) j, congrFun (congrFun hSymm i) j]
  have hQuadEq : ∀ ψ : Fin dS → R,
      matVec W (vecKron ψ τ) = vecKron (matVec U ψ) τ → ketDot ψ (matVec D ψ) = 0 := by
    intro ψ hAct
    have heq := way_product_state_expectation_eq QS QC W ψ (matVec U ψ) τ hW hComm hτ hAct
    rw [ketDot_matVec_pullback U QS ψ] at heq
    unfold ketDot matVec; dsimp only [D, matSub]
    have hsub : (fun i : Fin dS => ψ i * finSum (fun j : Fin dS =>
          (matMul (transpose U) (matMul QS U) i j - QS i j) * ψ j)) =
        (fun i : Fin dS => ψ i * finSum (fun j : Fin dS => matMul (transpose U) (matMul QS U) i j * ψ j) -
          ψ i * finSum (fun j : Fin dS => QS i j * ψ j)) := by
      funext i; rw [← mul_sub, ← finSum_sub]; congr 1; exact finSum_congr (fun j => sub_mul _ _ _)
    rw [hsub, finSum_sub]; exact (sub_eq_zero_iff _ _).mpr heq
  have hZero : D = matZero dS dS := by
    refine symm_eq_zero_of_basis_and_pair_quad D hDSymm (fun i => hQuadEq _ (hBasisAct i)) ?_
    intro i j; apply hQuadEq
    rw [vecKron_ketAdd_left, matVec_ketAdd, hBasisAct i, hBasisAct j, ← vecKron_ketAdd_left, ← matVec_ketAdd]
  funext i j; exact (sub_eq_zero_iff _ _).mp (congrFun (congrFun hZero i) j)

/-- **Theorem 1B — Exact Product-State WAY Commutation Law (`way_product_catalysis_commutes`)**:
    Under the hypotheses of `way_product_catalysis_pullback_eq`, if `U * U^T = I_S`,
    then `[U, QS] = 0` (`U * QS = QS * U`) identically! -/
theorem way_product_catalysis_commutes {dS dC : Nat}
    (QS U : Mat dS dS R) (QC : Mat dC dC R)
    (W : Mat (dS * dC) (dS * dC) R) (τ : Fin dC → R)
    (hSymm : transpose QS = QS) (hU : matMul U (transpose U) = matId dS)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS QC) = matMul (additiveCharge QS QC) W)
    (hτ : ketDot τ τ = 1)
    (hBasisAct : ∀ i : Fin dS, matVec W (vecKron (stdKet i) τ) = vecKron (matVec U (stdKet i)) τ) :
    matMul U QS = matMul QS U := by
  have hpull := way_product_catalysis_pullback_eq QS U QC W τ hSymm hW hComm hτ hBasisAct
  calc matMul U QS = matMul U (matMul (transpose U) (matMul QS U)) := by rw [hpull]
    _ = matMul (matMul U (transpose U)) (matMul QS U) := (matMul_assoc U (transpose U) _).symm
    _ = matMul QS U := by rw [hU, matMul_id_left]

end WAYPolarization

/-! #### Concrete `DyadicQ` Corollaries: Hadamard Under Conserved `Z` -/

def pauliZ2R {R : Type} [CommRingOps R] : Mat 2 2 R :=
  fun i j => match i.val, j.val with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0
def pauliX2R {R : Type} [CommRingOps R] : Mat 2 2 R := fun i j => if i.val + j.val = 1 then 1 else 0
abbrev pauliZ2Q : Mat 2 2 DyadicQ := DyadicQ.matMk pauliZ2
abbrev hadamard2Q : Mat 2 2 DyadicQ := DyadicQ.matMk hadamard2
theorem pauliZ2Q_eq_pauliZ2R : pauliZ2Q = (pauliZ2R : Mat 2 2 DyadicQ) := by funext i j; revert i j; decide
theorem pauliZ2R_symm {R : Type} [CommRingOps R] : transpose (pauliZ2R : Mat 2 2 R) = pauliZ2R := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
theorem hadamard2Q_symm : transpose hadamard2Q = hadamard2Q := by rw [← DyadicQ.matMk_transpose, hadamard2_symm]
theorem hadamard2Q_mul_self : matMul hadamard2Q hadamard2Q = matId 2 := by
  rw [← DyadicQ.matMk_matMul, ← DyadicQ.matMk_matId, DyadicQ.matMk_eq_iff]; exact hadamard2_sq
theorem hadamard2Q_orthogonal :
    matMul (transpose hadamard2Q) hadamard2Q = matId 2 ∧ matMul hadamard2Q (transpose hadamard2Q) = matId 2 := by
  rw [hadamard2Q_symm]; exact ⟨hadamard2Q_mul_self, hadamard2Q_mul_self⟩

/-- **Concrete WAY Obstruction on Single Input `|0⟩` (`no_exact_catalytic_hadamard_any_finite_catalyst`)**:
    Over `DyadicQ`, for `QS = pauliZ2Q = diag(1, -1)` and `U = hadamard2Q`, there exists NO
    catalyst dimension `dC`, NO charge `QC : Mat dC dC DyadicQ`, NO unit state `τ` (`⟨τ | τ⟩ = 1`),
    and NO charge-conserving orthogonal/isometric `W` mapping `(|0⟩ ⊗ τ) ↦ ((H |0⟩) ⊗ τ)`! -/
theorem no_exact_catalytic_hadamard_any_finite_catalyst
    (dC : Nat) (QC : Mat dC dC DyadicQ)
    (W : Mat (2 * dC) (2 * dC) DyadicQ) (τ : Fin dC → DyadicQ)
    (hW : matMul (transpose W) W = matId (2 * dC))
    (hComm : matMul W (additiveCharge pauliZ2Q QC) = matMul (additiveCharge pauliZ2Q QC) W)
    (hτ : ketDot τ τ = 1)
    (hAct0 : matVec W (vecKron (stdKet (0 : Fin 2)) τ) =
      vecKron (matVec hadamard2Q (stdKet (0 : Fin 2))) τ) : False := by
  have heq := way_product_state_expectation_eq pauliZ2Q QC W
    (stdKet (0 : Fin 2)) (matVec hadamard2Q (stdKet (0 : Fin 2))) τ hW hComm hτ hAct0
  have hL : ketDot (matVec hadamard2Q (stdKet (0 : Fin 2)))
      (matVec pauliZ2Q (matVec hadamard2Q (stdKet (0 : Fin 2)))) = 0 := by decide
  have hR : ketDot (stdKet (0 : Fin 2)) (matVec pauliZ2Q (stdKet (0 : Fin 2))) = 1 := by decide
  rw [hL, hR] at heq; exact absurd heq (by decide)

/-- Operator-level corollary (`no_exact_catalytic_hadamard_under_conserved_Z`). -/
theorem no_exact_catalytic_hadamard_under_conserved_Z
    (dC : Nat) (QC : Mat dC dC DyadicQ)
    (W : Mat (2 * dC) (2 * dC) DyadicQ) (τ : Fin dC → DyadicQ)
    (hW : matMul (transpose W) W = matId (2 * dC))
    (hComm : matMul W (additiveCharge pauliZ2Q QC) = matMul (additiveCharge pauliZ2Q QC) W)
    (hτ : ketDot τ τ = 1)
    (hBasisAct : ∀ i : Fin 2,
      matVec W (vecKron (stdKet i) τ) = vecKron (matVec hadamard2Q (stdKet i)) τ) : False :=
  no_exact_catalytic_hadamard_any_finite_catalyst dC QC W τ hW hComm hτ (hBasisAct 0)

/-! ### Part 3: Theorem 2 — Johan Åberg (`PRL 2014`) Entangled Marginal Catalysis Lock -/

section AbergMarginalLock

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Kraus / Gram square-root reshaper: `Tr_C(F F^T) = M M^T` (`M = partialTraceFactor F`) unconditionally! -/
def partialTraceFactor {dS dC K : Nat} (F : Mat (dS * dC) K R) : Mat dS (dC * K) R :=
  fun i u => let (τ, k) := splitIdx u; F (encodePair (i, τ)) k

theorem gram_eq_sum_rank1 {d K : Nat} (M : Mat d K R) :
    matMul M (transpose M) = matFinSum (fun k : Fin K => projKet (fun i => M i k)) := rfl

/-- **Unconditional Partial-Trace PSD Factorization (`partialTraceCat_gram`)**. -/
theorem partialTraceCat_gram {dS dC K : Nat} (F : Mat (dS * dC) K R) :
    partialTraceCat (matMul F (transpose F)) =
      matMul (partialTraceFactor F) (transpose (partialTraceFactor F)) := by
  funext i j; unfold partialTraceCat matMul transpose; rw [finSum_prod_encodePair]
  exact finSum_congr (fun τ => finSum_congr (fun k => by simp [partialTraceFactor]))

theorem conj_kron_gram_eq {dS rS dC rC : Nat}
    (W : Mat (dS * dC) (dS * dC) R) (AS : Mat dS rS R) (BC : Mat dC rC R) :
    let F := matMul W (matKron AS BC)
    matMul (matMul W (matKron (matMul AS (transpose AS)) (matMul BC (transpose BC)))) (transpose W) =
      matMul F (transpose F) := by
  intro F; dsimp only [F]
  rw [← matKron_mul, ← transpose_matKron, transpose_matMul,
      ← matMul_assoc W (matKron AS BC) _, matMul_assoc (matMul W (matKron AS BC)) _ (transpose W)]

/-- **Unconditional PSD of Reduced Evolved Bipartite States (`partialTraceCat_conj_kron_gram`)**:
    For ANY `P_S = AS AS^T` and `P_C = BC BC^T` and ANY `W`, `Tr_C(W (P_S ⊗ P_C) W^T)` is
    unconditionally `M M^T` = an explicit sum of `dC * (rS * rC)` rank-1 squares `M_u M_u^T`! -/
theorem partialTraceCat_conj_kron_gram {dS rS dC rC : Nat}
    (W : Mat (dS * dC) (dS * dC) R) (AS : Mat dS rS R) (BC : Mat dC rC R) :
    let M := partialTraceFactor (matMul W (matKron AS BC))
    let ρ'S := partialTraceCat (matMul (matMul W (matKron (matMul AS (transpose AS)) (matMul BC (transpose BC)))) (transpose W))
    ρ'S = matMul M (transpose M) ∧ ρ'S = matFinSum (fun u => projKet (fun i => M i u)) := by
  intro M ρ'S
  have h1 : ρ'S = matMul M (transpose M) := by dsimp only [ρ'S, M]; rw [conj_kron_gram_eq, partialTraceCat_gram]
  exact ⟨h1, h1.trans (gram_eq_sum_rank1 M)⟩

theorem projKet_eq_gram {d : Nat} (ψ : Fin d → R) :
    projKet ψ = matMul (fun i (_ : Fin 1) => ψ i) (transpose (fun i (_ : Fin 1) => ψ i)) := by
  funext i j; simp [projKet, outerKet, matMul, transpose, finSum, zero_add]

/-- General conserved-charge balance: `Tr(QS ρ'_S) - Tr(QS ρ_S) = Tr(QC (σ_C - σ'_C))`. -/
theorem conserved_charge_marginal_balance {dS dC : Nat}
    (QS : Mat dS dS R) (QC : Mat dC dC R) (W ρ : Mat (dS * dC) (dS * dC) R)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS QC) = matMul (additiveCharge QS QC) W) :
    let ρ' := matMul (matMul W ρ) (transpose W)
    matTrace (matMul QS (partialTraceCat ρ')) - matTrace (matMul QS (partialTraceCat ρ)) =
      matTrace (matMul QC (matSub (partialTraceSys ρ) (partialTraceSys ρ'))) := by
  intro ρ'
  have hinv := conserved_charge_trace_invariant W (additiveCharge QS QC) ρ hW hComm
  change matTrace (matMul (additiveCharge QS QC) ρ') = matTrace (matMul (additiveCharge QS QC) ρ) at hinv
  rw [trace_additiveCharge_decomp, trace_additiveCharge_decomp] at hinv
  rw [matMul_sub_right, matTrace_sub_way]
  calc matTrace (matMul QS (partialTraceCat ρ')) - matTrace (matMul QS (partialTraceCat ρ))
      = (matTrace (matMul QS (partialTraceCat ρ')) + matTrace (matMul QC (partialTraceSys ρ'))) -
          matTrace (matMul QS (partialTraceCat ρ)) - matTrace (matMul QC (partialTraceSys ρ')) := by poly_ring_r
    _ = (matTrace (matMul QS (partialTraceCat ρ)) + matTrace (matMul QC (partialTraceSys ρ))) -
          matTrace (matMul QS (partialTraceCat ρ)) - matTrace (matMul QC (partialTraceSys ρ')) := by rw [hinv]
    _ = matTrace (matMul QC (partialTraceSys ρ)) - matTrace (matMul QC (partialTraceSys ρ')) := by poly_ring_r

/-- **Theorem 2A — Johan Åberg (`PRL 2014`) Entangled Marginal Catalysis Lock
    (`aberg_marginal_catalysis_locks_first_moment`)**:
    Over ANY `CommRingOps R` and in EVERY finite catalyst dimension `dC`, even allowing arbitrary
    system-catalyst entanglement in `ρ' = W (ρ_S ⊗ σ_C) W^T`, if `Tr(ρ_S) = 1`, `Tr(σ_C) = 1`,
    and `Tr_S(ρ') = σ_C` (**exact marginal catalyst restoration**), then
    `Tr(QS · Tr_C(ρ')) = Tr(QS · ρ_S)` (`Tr(QC · σ_C)` cancels identically!). -/
theorem aberg_marginal_catalysis_locks_first_moment {dS dC : Nat}
    (QS : Mat dS dS R) (QC : Mat dC dC R) (W : Mat (dS * dC) (dS * dC) R)
    (ρS : Mat dS dS R) (σC : Mat dC dC R)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS QC) = matMul (additiveCharge QS QC) W)
    (hTrS : matTrace ρS = 1) (hTrC : matTrace σC = 1)
    (hRestore : partialTraceSys (matMul (matMul W (matKron ρS σC)) (transpose W)) = σC) :
    matTrace (matMul QS (partialTraceCat (matMul (matMul W (matKron ρS σC)) (transpose W)))) =
      matTrace (matMul QS ρS) := by
  have hbal := conserved_charge_marginal_balance QS QC W (matKron ρS σC) hW hComm
  dsimp only at hbal
  rw [partialTraceCat_matKron, hTrC, matScale_one_way,
      partialTraceSys_matKron, hTrS, matScale_one_way, hRestore] at hbal
  have hsub0 : matSub σC σC = matZero dC dC := funext (fun _ => funext (fun _ => sub_self _))
  rw [hsub0, matMul_zero_right, show matTrace (matZero dC dC : Mat dC dC R) = 0 from finSum_zero] at hbal
  exact (sub_eq_zero_iff _ _).mp hbal

end AbergMarginalLock

section AbergExtremalFreezing

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem finSum_sq_eq_zero_iff {n : Nat} (v : Fin n → R) :
    finSum (fun k : Fin n => v k * v k) = 0 ↔ ∀ k : Fin n, v k = 0 := by
  constructor
  · intro hsum k
    rcases eq_zero_or_ne_zero (v k) with hk0 | hkne
    · exact hk0
    · exfalso
      have hpos := finSum_pos_of_nonneg (fun j => mul_self_nonneg (v j)) k (mul_self_pos hkne)
      rw [hsum] at hpos; exact lt_irrefl 0 hpos
  · intro hv; exact finSum_eq_zero (fun k => by rw [hv k, zero_mul])

theorem gram_diag_zero_vanish {d K : Nat} (M : Mat d K R) (i : Fin d)
    (h0 : matMul M (transpose M) i i = 0) :
    (∀ k : Fin K, M i k = 0) ∧
    (∀ j : Fin d, matMul M (transpose M) i j = 0 ∧ matMul M (transpose M) j i = 0) := by
  have hrow : ∀ k : Fin K, M i k = 0 := (finSum_sq_eq_zero_iff (fun k => M i k)).mp h0
  refine ⟨hrow, fun j => ⟨?_, ?_⟩⟩
  · exact finSum_eq_zero (fun k => by show M i k * M j k = 0; rw [hrow k, zero_mul])
  · exact finSum_eq_zero (fun k => by show M j k * M i k = 0; rw [hrow k, mul_zero])

/-- **Theorem 2B — Extremal Eigenstate Freezing (`aberg_extremal_eigenstate_frozen`)**:
    Over ANY `LinearOrderedCommRing R`, if `ρ'_S = M M^T` (`M : Mat 2 K R`), `Tr(ρ'_S) = 1`,
    and `Tr(Z · ρ'_S) = 1`, then `2 * ρ'_{1,1} = 0 ⟹ ρ'_{1,1} = 0 ⟹ ∀ k, M_{1,k} = 0`,
    forcing `ρ'_{0,1} = ρ'_{1,0} = 0` and **`ρ'_S = |0⟩⟨0|` IDENTICALLY**! -/
theorem aberg_extremal_eigenstate_frozen {K : Nat} (M : Mat 2 K R)
    (hTr : matTrace (matMul M (transpose M)) = 1)
    (hZ : matTrace (matMul pauliZ2R (matMul M (transpose M))) = 1) :
    matMul M (transpose M) = projKet (stdKet (0 : Fin 2)) := by
  let ρ := matMul M (transpose M)
  have hSum : ρ 0 0 + ρ 1 1 = 1 := by rw [← zero_add (ρ 0 0)]; exact hTr
  have hDiff : ρ 0 0 - ρ 1 1 = 1 := by
    have hexp : matTrace (matMul pauliZ2R ρ) = ρ 0 0 - ρ 1 1 := by
      change (0 + ((0 + 1 * ρ 0 0) + 0 * ρ 1 0)) + ((0 + 0 * ρ 0 1) + (-1) * ρ 1 1) = _; poly_ring_r
    rwa [hexp] at hZ
  have hρ11 : ρ 1 1 = 0 := eq_zero_of_add_self_eq_zero (by
    rw [show ρ 1 1 + ρ 1 1 = (ρ 0 0 + ρ 1 1) - (ρ 0 0 - ρ 1 1) by poly_ring_r, hSum, hDiff, sub_self])
  have hρ00 : ρ 0 0 = 1 := by rw [hρ11, add_zero] at hSum; exact hSum
  obtain ⟨_, hOff⟩ := gram_diag_zero_vanish M 1 hρ11
  funext ⟨iv, hi⟩ ⟨jv, hj⟩
  rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;>
    rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl
  · show ρ 0 0 = 1 * 1; rw [hρ00, mul_one]
  · show matMul M (transpose M) 0 1 = 1 * 0; rw [(hOff 0).2, mul_zero]
  · show matMul M (transpose M) 1 0 = 0 * 1; rw [(hOff 0).1, zero_mul]
  · show ρ 1 1 = 0 * 0; rw [hρ11, mul_zero]

/-- Arbitrary-dimension generalization (`aberg_unique_max_eigenstate_frozen`):
    if `qS : Fin dS → R` attains a strict unique maximum at `i0 : Fin dS`, `ρ'_S = M M^T`,
    `Tr(ρ'_S) = 1`, and `Tr(diag(qS) · ρ'_S) = qS i0`, then `ρ'_S = |i0⟩⟨i0|` identically! -/
theorem aberg_unique_max_eigenstate_frozen {dS K : Nat}
    (qS : Fin dS → R) (i0 : Fin dS) (M : Mat dS K R)
    (hMax : ∀ i : Fin dS, i ≠ i0 → qS i < qS i0)
    (hTr : matTrace (matMul M (transpose M)) = 1)
    (hExp : matTrace (matMul (diagMat qS) (matMul M (transpose M))) = qS i0) :
    matMul M (transpose M) = projKet (stdKet i0) := by
  let ρ := matMul M (transpose M)
  have hDiagNonneg : ∀ i : Fin dS, le 0 (ρ i i) :=
    fun i => finSum_nonneg (fun k => mul_self_nonneg (M i k))
  have hExpSum : matTrace (matMul (diagMat qS) ρ) = finSum (fun i : Fin dS => qS i * ρ i i) := by
    unfold matTrace matMul diagMat; refine finSum_congr (fun i => ?_)
    rw [finSum_eq_single i (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp
  have hGapZero : finSum (fun i : Fin dS => (qS i0 - qS i) * ρ i i) = 0 := by
    calc finSum (fun i : Fin dS => (qS i0 - qS i) * ρ i i)
        = qS i0 * finSum (fun i : Fin dS => ρ i i) - finSum (fun i : Fin dS => qS i * ρ i i) := by
          rw [finSum_congr (fun i => sub_mul (qS i0) (qS i) (ρ i i)), finSum_sub, finSum_mul_left]
      _ = qS i0 * 1 - qS i0 := by
          change qS i0 * matTrace ρ - finSum (fun i : Fin dS => qS i * ρ i i) = _
          rw [hTr, ← hExpSum, hExp]
      _ = 0 := by poly_ring_r
  have hGapTermNonneg : ∀ i : Fin dS, le 0 ((qS i0 - qS i) * ρ i i) := fun i => by
    by_cases hi : i = i0
    · rw [hi, sub_self, zero_mul]; exact le_refl 0
    · exact mul_nonneg (Or.inl ((sub_pos_iff (qS i0) (qS i)).mpr (hMax i hi))) (hDiagNonneg i)
  have hOtherDiagZero : ∀ i : Fin dS, i ≠ i0 → ρ i i = 0 := fun i hi => by
    rcases eq_zero_or_ne_zero (ρ i i) with h0 | hne
    · exact h0
    · exfalso
      have hpos_ρ : 0 < ρ i i := (hDiagNonneg i).resolve_right (fun h => hne h.symm)
      have hpos_sum := finSum_pos_of_nonneg hGapTermNonneg i
        (mul_pos ((sub_pos_iff (qS i0) (qS i)).mpr (hMax i hi)) hpos_ρ)
      rw [hGapZero] at hpos_sum; exact lt_irrefl 0 hpos_sum
  have hDiag_i0 : matMul M (transpose M) i0 i0 = 1 :=
    (finSum_eq_single i0 hOtherDiagZero).symm.trans hTr
  funext i j; unfold projKet outerKet stdKet
  by_cases hi : i = i0
  · subst i; by_cases hj : j = i0
    · subst j; simp [hDiag_i0, one_mul]
    · have hj0 := (gram_diag_zero_vanish M j (hOtherDiagZero j hj)).2 i0
      simp [hj, hj0.2, mul_zero]
  · have hi0 := (gram_diag_zero_vanish M i (hOtherDiagZero i hi)).2 j
    simp [hi, hi0.1, zero_mul]

end AbergExtremalFreezing

def projKet0Q : Mat 2 2 DyadicQ := projKet (stdKet (0 : Fin 2))
def projPlusQ : Mat 2 2 DyadicQ := projKet (matVec hadamard2Q (stdKet (0 : Fin 2)))

/-- **Theorem 2C — No Marginal Catalytic Hadamard (`aberg_no_marginal_catalytic_hadamard`)**:
    Under `[W, Z_S ⊗ I_C + I_S ⊗ QC] = 0` and exact marginal catalyst restoration `σ'_C = σ_C`
    on ANY finite-dimensional PSD catalyst `σ_C = B B^T` (`Tr(σ_C) = 1`), starting from `|0⟩⟨0|`
    leaves the reduced system state **100% frozen in `|0⟩⟨0|`** (`‖ρ'_S - |+⟩⟨+|‖_F^2 = 1`,
    Born overlap `⟨+ | ρ'_S | +⟩ = 1/2 < 2/3` — impossible even at bounded error `2/3`)! -/
theorem aberg_no_marginal_catalytic_hadamard
    (dC rC : Nat) (B : Mat dC rC DyadicQ) (QC : Mat dC dC DyadicQ)
    (W : Mat (2 * dC) (2 * dC) DyadicQ)
    (hW : matMul (transpose W) W = matId (2 * dC))
    (hComm : matMul W (additiveCharge pauliZ2Q QC) = matMul (additiveCharge pauliZ2Q QC) W)
    (hTrC : matTrace (matMul B (transpose B)) = 1)
    (hRestore : partialTraceSys
      (matMul (matMul W (matKron projKet0Q (matMul B (transpose B)))) (transpose W)) =
      matMul B (transpose B)) :
    let σC := matMul B (transpose B)
    let ρ'S := partialTraceCat (matMul (matMul W (matKron projKet0Q σC)) (transpose W))
    ρ'S = projKet0Q ∧
    frobNormSq (matSub ρ'S projPlusQ) = 1 ∧
    matTrace (matMul projPlusQ ρ'S) = DyadicQ.mk Dyadic.half ∧
    CommRingOps.intCast 3 * matTrace (matMul projPlusQ ρ'S) < CommRingOps.intCast 2 := by
  intro σC ρ'S
  let AS : Mat 2 1 DyadicQ := fun i _ => stdKet (0 : Fin 2) i
  have hKet0Gram : projKet0Q = matMul AS (transpose AS) := projKet_eq_gram (stdKet (0 : Fin 2))
  have hLock := aberg_marginal_catalysis_locks_first_moment pauliZ2Q QC W projKet0Q σC
    hW hComm (by decide) hTrC hRestore
  change matTrace (matMul pauliZ2Q ρ'S) = matTrace (matMul pauliZ2Q projKet0Q) at hLock
  rw [(by decide : matTrace (matMul pauliZ2Q projKet0Q) = 1), pauliZ2Q_eq_pauliZ2R] at hLock
  let M := partialTraceFactor (matMul W (matKron AS B))
  have hPsd : ρ'S = matMul M (transpose M) := by
    dsimp only [ρ'S, σC, M]; rw [hKet0Gram]; exact (partialTraceCat_conj_kron_gram W AS B).1
  have hTrRho' : matTrace (matMul M (transpose M)) = 1 := by
    rw [← hPsd, matTrace_partialTraceCat]
    have htrSys := matTrace_partialTraceSys (matMul (matMul W (matKron projKet0Q σC)) (transpose W))
    rw [hRestore, hTrC] at htrSys; exact htrSys.symm
  rw [hPsd] at hLock
  have hFrozen : ρ'S = projKet0Q := hPsd.trans (aberg_extremal_eigenstate_frozen M hTrRho' hLock)
  refine ⟨hFrozen, by rw [hFrozen]; decide, by rw [hFrozen]; decide, ?_⟩
  rw [hFrozen, (by decide : matTrace (matMul projPlusQ projKet0Q) = DyadicQ.mk Dyadic.half)]; decide

/-! ### Part 4: Quantitative Battery-Drain Bound, Åberg Finite-`L` Ladder, & Dual-Rail DFS -/

section OrderedIneqHelpers

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

private theorem le_iff_sub_nonneg_way {a b : R} : le a b ↔ le 0 (b - a) := by
  constructor
  · rintro (hlt | rfl)
    · exact Or.inl ((sub_pos_iff b a).mpr hlt)
    · exact Or.inr (sub_self a).symm
  · rintro (hpos | h0)
    · exact Or.inl ((sub_pos_iff b a).mp hpos)
    · exact Or.inr ((sub_eq_zero_iff b a).mp h0.symm).symm

private theorem add_le_add_way {a b c d : R} (h1 : le a b) (h2 : le c d) : le (a + c) (b + d) := by
  rw [le_iff_sub_nonneg_way] at h1 h2 ⊢
  rw [show (b + d) - (a + c) = (b - a) + (d - c) by poly_ring_r]; exact add_nonneg h1 h2

private theorem mul_le_mul_of_nonneg_right_way {a b c : R} (hab : le a b) (hc : le 0 c) :
    le (a * c) (b * c) := by
  rw [le_iff_sub_nonneg_way] at hab ⊢; rw [← sub_mul]; exact mul_nonneg hab hc

private theorem finSum_le_way {n : Nat} {f g : Fin n → R} (h : ∀ i, le (f i) (g i)) :
    le (finSum f) (finSum g) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_le_add_way (ih (fun i => h i.castSucc)) (h (Fin.last n))

end OrderedIneqHelpers

section BatteryDrain

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]

/-- Constructive absolute value `|x|` over any decidably-ordered `LinearOrderedCommRing R`. -/
def absR (x : R) : R := if 0 < x then x else -x

theorem absR_nonneg (x : R) : le 0 (absR x) := by
  unfold absR; split
  · exact Or.inl ‹0 < x›
  · rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl ((neg_pos_iff x).mpr hlt)
    · exact Or.inr neg_zero.symm
    · exact absurd hgt ‹¬ 0 < x›
theorem absR_of_nonneg {x : R} (hx : le 0 x) : absR x = x := by
  unfold absR; rcases hx with hp | rfl
  · simp [hp]
  · simp [lt_irrefl, neg_zero]
theorem le_absR_pair (x : R) : le x (absR x) ∧ le (-x) (absR x) := by
  unfold absR; rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp only [lt_asymm hlt, ↓reduceIte]; exact ⟨Or.inl (lt_trans hlt ((neg_pos_iff x).mpr hlt)), le_refl (-x)⟩
  · simp only [lt_irrefl (0 : R), ↓reduceIte, neg_zero]; exact ⟨le_refl 0, le_refl 0⟩
  · simp only [hgt, ↓reduceIte]; exact ⟨le_refl x, Or.inl (lt_trans ((neg_neg_iff x).mpr hgt) hgt)⟩
theorem absR_add_le (x y : R) : le (absR (x + y)) (absR x + absR y) := by
  unfold absR; split
  · exact add_le_add_way (le_absR_pair x).1 (le_absR_pair y).1
  · rw [neg_add_distrib]; exact add_le_add_way (le_absR_pair x).2 (le_absR_pair y).2
theorem finSum_absR_le {n : Nat} (f : Fin n → R) : le (absR (finSum f)) (finSum (fun i => absR (f i))) := by
  induction n with
  | zero => change le (absR 0) 0; simp only [absR, lt_irrefl, ↓reduceIte, neg_zero]; exact le_refl 0
  | succ n ih => exact le_trans (absR_add_le _ _) (add_le_add_way (ih (fun i => f i.castSucc)) (le_refl _))
theorem absR_mul (x y : R) : absR (x * y) = absR x * absR y := by
  unfold absR; rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : ¬ (0 < x) := lt_asymm hx; have hpx : 0 < -x := (neg_pos_iff x).mpr hx
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [hnx, lt_asymm hy, show 0 < x * y by rw [← neg_mul_neg]; exact mul_pos hpx ((neg_pos_iff y).mpr hy), neg_mul_neg]
    · simp [hnx, lt_irrefl, mul_zero, neg_zero]
    · simp [hnx, hy, lt_asymm (show x * y < 0 by rw [← neg_pos_iff, ← neg_mul]; exact mul_pos hpx hy), neg_mul]
  · simp [lt_irrefl, zero_mul, neg_zero]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [hx, lt_asymm hy, lt_asymm (show x * y < 0 by rw [← neg_pos_iff, ← mul_neg]; exact mul_pos hx ((neg_pos_iff y).mpr hy)), mul_neg]
    · simp [hx, lt_irrefl, mul_zero, neg_zero]
    · simp [hx, hy, mul_pos hx hy]
theorem absR_neg (x : R) : absR (-x) = absR x := by
  rw [neg_eq_neg_one_mul x, absR_mul]
  have h1 : absR (-1 : R) = 1 := by unfold absR; simp [lt_asymm ((neg_neg_iff (1 : R)).mpr zero_lt_one), neg_neg]
  rw [h1, one_mul]

/-- **Theorem 3A — Quantitative WAY Battery-Drain Inequality (`way_battery_drain_bound`)**:
    Over ANY decidably-ordered `LinearOrderedCommRing R`, for ANY diagonal catalyst charge
    `QC = diagMat qC` bounded by `∀ τ, |qC(τ)| ≤ C_max` (e.g. `c` additive Pauli-`Z` modes with
    `C_max = c`), every charge-conserving evolution `ρ' = W ρ W^T` satisfies:
    `|Tr(QS ρ'_S) - Tr(QS ρ_S)| = |Tr(QC (σ_C - σ'_C))| ≤ C_max * ∑_τ |σ_C(τ,τ) - σ'_C(τ,τ)|`! -/
theorem way_battery_drain_bound {dS dC : Nat}
    (QS : Mat dS dS R) (qC : Fin dC → R) (C_max : R) (W ρ : Mat (dS * dC) (dS * dC) R)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS (diagMat qC)) = matMul (additiveCharge QS (diagMat qC)) W)
    (hBound : ∀ τ : Fin dC, le (absR (qC τ)) C_max) :
    let ρ' := matMul (matMul W ρ) (transpose W)
    let σC := partialTraceSys ρ; let σ'C := partialTraceSys ρ'
    absR (matTrace (matMul QS (partialTraceCat ρ')) - matTrace (matMul QS (partialTraceCat ρ))) =
      absR (matTrace (matMul (diagMat qC) (matSub σC σ'C))) ∧
    le (absR (matTrace (matMul QS (partialTraceCat ρ')) - matTrace (matMul QS (partialTraceCat ρ))))
      (C_max * finSum (fun τ : Fin dC => absR (σC τ τ - σ'C τ τ))) := by
  intro ρ' σC σ'C
  have hbal := conserved_charge_marginal_balance QS (diagMat qC) W ρ hW hComm
  have hdiag : matTrace (matMul (diagMat qC) (matSub σC σ'C)) =
      finSum (fun τ : Fin dC => qC τ * (σC τ τ - σ'C τ τ)) := by
    unfold matTrace matMul diagMat matSub; refine finSum_congr (fun τ => ?_)
    rw [finSum_eq_single τ (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp
  refine ⟨congrArg absR hbal, ?_⟩
  rw [hbal, hdiag]; refine le_trans (finSum_absR_le _) ?_; rw [← finSum_mul_left]
  exact finSum_le_way (fun τ => by rw [absR_mul]; exact mul_le_mul_of_nonneg_right_way (hBound τ) (absR_nonneg _))

/-- Corollary (`way_battery_min_l1_drift`): expectation shift `|Δ⟨QS⟩| ≥ Δ > 0` requires `C_max * ‖σ_C - σ'_C‖_1 ≥ Δ`. -/
theorem way_battery_min_l1_drift {dS dC : Nat}
    (QS : Mat dS dS R) (qC : Fin dC → R) (C_max Δ : R) (W ρ : Mat (dS * dC) (dS * dC) R)
    (hW : matMul (transpose W) W = matId (dS * dC))
    (hComm : matMul W (additiveCharge QS (diagMat qC)) = matMul (additiveCharge QS (diagMat qC)) W)
    (hBound : ∀ τ : Fin dC, le (absR (qC τ)) C_max)
    (hShift : le Δ (absR (matTrace (matMul QS (partialTraceCat (matMul (matMul W ρ) (transpose W)))) -
      matTrace (matMul QS (partialTraceCat ρ)))))
    (hSmallDrift : C_max * finSum (fun τ => absR (partialTraceSys ρ τ τ -
      partialTraceSys (matMul (matMul W ρ) (transpose W)) τ τ)) < Δ) : False :=
  lt_irrefl Δ (lt_of_le_of_lt (le_trans hShift (way_battery_drain_bound QS qC C_max W ρ hW hComm hBound).2) hSmallDrift)
end BatteryDrain

/-! #### Åberg's Finite `L`-Rung Shift Unitary & Charge-Conserving Block Ladder (`L ≥ 2`) -/

def cyclicRungPerm (L : Nat) : Perm L where
  toFun := fun τ => ⟨if τ.val + 1 < L then τ.val + 1 else 0, by have := τ.isLt; split <;> omega⟩
  invFun := fun τ => ⟨if τ.val = 0 then L - 1 else τ.val - 1, by have := τ.isLt; split <;> omega⟩
  left_inv := fun ⟨_, _⟩ => by apply Fin.ext; dsimp only; split <;> split <;> omega
  right_inv := fun ⟨_, _⟩ => by apply Fin.ext; dsimp only; split <;> split <;> omega
def chargeSector {L : Nat} (p : Fin 2 × Fin L) : Nat := if p.1.val = 0 then p.2.val + 1 else p.2.val

section AbergFiniteLadder
open CommRingOps
variable {R : Type} [CommRingOps R]
def cyclicShiftMat (L : Nat) : Mat L L R := fun y x => if (cyclicRungPerm L).toFun x = y then 1 else 0
theorem cyclicShiftMat_orthogonal (L : Nat) :
    matMul (transpose (cyclicShiftMat (R := R) L)) (cyclicShiftMat L) = matId L := by
  funext x y; unfold matMul transpose cyclicShiftMat matId
  rw [finSum_eq_single ((cyclicRungPerm L).toFun x) (fun l hne => by simp [hne.symm, zero_mul])]
  by_cases h : x = y
  · subst h; simp [one_mul]
  · simp [h, show (cyclicRungPerm L).toFun y ≠ (cyclicRungPerm L).toFun x from fun heq => h ((cyclicRungPerm L).injective heq.symm), mul_zero]
def abergLadderCharge (L : Nat) : Fin L → R := fun τ => intCast (2 * (τ.val : Int))

private theorem additiveCharge_ladder_diag {L : Nat} (p q : Fin 2 × Fin L) :
    additiveCharge pauliZ2R (diagMat (abergLadderCharge (R := R) L)) (encodePair p) (encodePair q) =
    if p = q then intCast (2 * (chargeSector p : Int) - 1) else 0 := by
  rcases p with ⟨⟨bi, hbi⟩, ⟨ti, hti⟩⟩; rcases q with ⟨⟨bj, hbj⟩, ⟨tj, htj⟩⟩
  simp only [additiveCharge, matAdd, matKron_encodePair, matId, diagMat, abergLadderCharge, chargeSector]
  by_cases hb : bi = bj
  · subst hb; by_cases ht : ti = tj
    · subst ht; rcases (show bi = 0 ∨ bi = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, pauliZ2R]
        rw [show (2 * ((ti + 1 : Nat) : Int) - 1) = 1 + 2 * (ti : Int) by omega, intCast_add]; poly_ring_r
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, pauliZ2R]
        rw [show (2 * (ti : Int) - 1) = -1 + 2 * (ti : Int) by omega, intCast_add]; poly_ring_r
    · have hneF : (⟨ti, hti⟩ : Fin L) ≠ ⟨tj, htj⟩ := fun h => ht (congrArg Fin.val h)
      have hneP : ((⟨bi, hbi⟩, ⟨ti, hti⟩) : Fin 2 × Fin L) ≠ (⟨bi, hbj⟩, ⟨tj, htj⟩) :=
        fun h => ht (congrArg (fun x => x.2.val) h)
      simp [hneF, hneP, mul_zero, add_zero]
  · have hneB : (⟨bi, hbi⟩ : Fin 2) ≠ ⟨bj, hbj⟩ := fun h => hb (congrArg Fin.val h)
    have hneP : ((⟨bi, hbi⟩, ⟨ti, hti⟩) : Fin 2 × Fin L) ≠ (⟨bj, hbj⟩, ⟨tj, htj⟩) :=
      fun h => hb (congrArg (fun x => x.1.val) h)
    rcases (show bi = 0 ∨ bi = 1 by omega) with rfl | rfl <;>
      rcases (show bj = 0 ∨ bj = 1 by omega) with rfl | rfl
    · exact absurd rfl hb
    · simp only [hneB, hneP, ↓reduceIte, pauliZ2R, zero_mul, add_zero]
    · simp only [hneB, hneP, ↓reduceIte, pauliZ2R, zero_mul, add_zero]
    · exact absurd rfl hb

/-- Coupled qubit-flip + cyclic-shift unitary `pauliX2R ⊗ cyclicShiftMat L` conserves total
    charge `Z_S ⊗ I_L + I_2 ⊗ diag(2τ)` **identically on every interior rung `0 ≤ τ < L - 1`**! -/
theorem cyclicShift_conserves_charge_away_from_boundary {L : Nat}
    (τ : Fin L) (hInt : τ.val + 1 < L) :
    let W_cyc : Mat (2 * L) (2 * L) R := matKron pauliX2R (cyclicShiftMat L)
    let Q_tot := additiveCharge pauliZ2R (diagMat (abergLadderCharge (R := R) L))
    matVec (matMul Q_tot W_cyc) (vecKron (stdKet (0 : Fin 2)) (stdKet τ)) =
      matVec (matMul W_cyc Q_tot) (vecKron (stdKet (0 : Fin 2)) (stdKet τ)) := by
  intro W_cyc Q_tot
  let τ' : Fin L := ⟨τ.val + 1, hInt⟩
  have hShiftKet : matVec (cyclicShiftMat (R := R) L) (stdKet τ) = stdKet τ' := by
    rw [matVec_stdKet]; funext y; unfold cyclicShiftMat stdKet
    have hEq : (cyclicRungPerm L).toFun τ = τ' := by apply Fin.ext; simp [cyclicRungPerm, hInt, τ']
    rw [hEq]; by_cases hy : y = τ'
    · subst y; simp
    · simp [hy, Ne.symm hy]
  have hXKet0 : matVec (pauliX2R (R := R)) (stdKet (0 : Fin 2)) = stdKet (1 : Fin 2) := by
    funext ⟨i, hi⟩; rw [matVec_stdKet]; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  have hKronStd : ∀ (b : Fin 2) (t : Fin L), vecKron (stdKet (R := R) b) (stdKet t) = stdKet (encodePair (b, t)) := by
    intro b t; apply vec_prod_ext; intro i s; simp only [vecKron_encodePair, stdKet]
    by_cases hi : i = b
    · subst hi; by_cases hs : s = t
      · subst hs; simp [one_mul]
      · simp [hs, show encodePair (i, s) ≠ encodePair (i, t) from fun h => hs (congrArg Prod.snd (encodePair_inj h)), mul_zero]
    · simp [hi, show encodePair (i, s) ≠ encodePair (b, t) from fun h => hi (congrArg Prod.fst (encodePair_inj h)), zero_mul]
  have hQKet : ∀ (b : Fin 2) (t : Fin L), matVec Q_tot (vecKron (stdKet b) (stdKet t)) =
      ketScale (intCast (2 * (chargeSector (b, t) : Int) - 1)) (vecKron (stdKet b) (stdKet t)) := by
    intro b t; rw [hKronStd b t, matVec_stdKet]; apply vec_prod_ext; intro i s
    dsimp only [Q_tot, ketScale]; rw [additiveCharge_ladder_diag]; unfold stdKet
    by_cases hp : (i, s) = (b, t)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp [mul_one]
    · simp [hp, show encodePair (i, s) ≠ encodePair (b, t) from fun h => hp (encodePair_inj h), mul_zero]
  have hMulVec : ∀ (A B : Mat (2 * L) (2 * L) R) (v : Fin (2 * L) → R), matVec (matMul A B) v = matVec A (matVec B v) := by
    intro A B v; funext r; unfold matVec matMul
    calc finSum (fun c => finSum (fun k => A r k * B k c) * v c)
        = finSum (fun c => finSum (fun k => A r k * (B k c * v c))) :=
          finSum_congr (fun c => by rw [← finSum_mul_right]; exact finSum_congr (fun k => mul_assoc _ _ _))
      _ = finSum (fun k => A r k * finSum (fun c => B k c * v c)) := by
          rw [finSum_comm]; exact finSum_congr (fun k => finSum_mul_left _ _)
  have hVecScale : ∀ (M : Mat (2 * L) (2 * L) R) (c : R) (v : Fin (2 * L) → R), matVec M (ketScale c v) = ketScale c (matVec M v) := by
    intro M c v; funext r; unfold matVec ketScale; rw [← finSum_mul_left]; exact finSum_congr (fun _ => mul_left_comm _ _ _)
  rw [hMulVec, hMulVec]; dsimp only [W_cyc]
  rw [matVec_matKron, hXKet0, hShiftKet, hQKet 1 τ', hQKet 0 τ, hVecScale, matVec_matKron, hXKet0, hShiftKet]; rfl

/-- Strictly charge-conserving Åberg block-ladder unitary `abergLadderUnitary L V`. -/
def abergLadderUnitary (L : Nat) (V : Mat 2 2 R) : Mat (2 * L) (2 * L) R :=
  fun row col =>
    let p := splitIdx row; let q := splitIdx col; let k := chargeSector q
    if chargeSector p = k then if 1 ≤ k ∧ k < L then V p.1 q.1 else if p = q then 1 else 0 else 0

/-- **Exact Global Charge Commutation (`abergLadderUnitary_commutes_charge`)**:
    For EVERY `L : Nat` and EVERY `V : Mat 2 2 R`, `[abergLadderUnitary L V, Q_tot] = 0`! -/
theorem abergLadderUnitary_commutes_charge (L : Nat) (V : Mat 2 2 R) :
    let W := abergLadderUnitary L V
    let Q := additiveCharge pauliZ2R (diagMat (abergLadderCharge (R := R) L))
    matMul W Q = matMul Q W := by
  intro W Q; apply mat_prod_ext; intro bi ti bj tj
  simp only [matMul]; rw [finSum_prod_encodePair, finSum_prod_encodePair]
  have hLHS : finSum (fun b : Fin 2 => finSum (fun t : Fin L =>
        W (encodePair (bi, ti)) (encodePair (b, t)) * Q (encodePair (b, t)) (encodePair (bj, tj)))) =
      W (encodePair (bi, ti)) (encodePair (bj, tj)) * intCast (2 * (chargeSector (bj, tj) : Int) - 1) := by
    dsimp only [Q]
    rw [finSum_eq_single bj (fun b hne => finSum_eq_zero (fun t => by
          rw [additiveCharge_ladder_diag]; simp [show (b, t) ≠ (bj, tj) from fun h => hne (congrArg Prod.fst h), mul_zero])),
        finSum_eq_single tj (fun t hne => by
          rw [additiveCharge_ladder_diag]; simp [show (bj, t) ≠ (bj, tj) from fun h => hne (congrArg Prod.snd h), mul_zero]),
        additiveCharge_ladder_diag]; simp
  have hRHS : finSum (fun b : Fin 2 => finSum (fun t : Fin L =>
        Q (encodePair (bi, ti)) (encodePair (b, t)) * W (encodePair (b, t)) (encodePair (bj, tj)))) =
      intCast (2 * (chargeSector (bi, ti) : Int) - 1) * W (encodePair (bi, ti)) (encodePair (bj, tj)) := by
    dsimp only [Q]
    rw [finSum_eq_single bi (fun b hne => finSum_eq_zero (fun t => by
          rw [additiveCharge_ladder_diag]; simp [show (bi, ti) ≠ (b, t) from fun h => hne (congrArg Prod.fst h).symm, zero_mul])),
        finSum_eq_single ti (fun t hne => by
          rw [additiveCharge_ladder_diag]; simp [show (bi, ti) ≠ (bi, t) from fun h => hne (congrArg Prod.snd h).symm, zero_mul]),
        additiveCharge_ladder_diag]; simp
  rw [hLHS, hRHS]; dsimp only [W, abergLadderUnitary]; simp only [splitIdx_encodePair]
  by_cases hsec : chargeSector (bi, ti) = chargeSector (bj, tj)
  · rw [hsec, mul_comm]
  · simp [hsec, zero_mul, mul_zero]

/-- **Exact Orthogonality of `abergLadderUnitary` (`abergLadderUnitary_orthogonal`)**:
    Whenever `V^T V = I_2`, `abergLadderUnitary L V` is orthogonal on `2 * L` for ALL `L : Nat`! -/
theorem abergLadderUnitary_orthogonal (L : Nat) (V : Mat 2 2 R)
    (hV : matMul (transpose V) V = matId 2) :
    matMul (transpose (abergLadderUnitary L V)) (abergLadderUnitary L V) = matId (2 * L) := by
  apply mat_prod_ext; intro bi ti bj tj
  simp only [matMul, transpose]; rw [finSum_prod_encodePair]; simp only [abergLadderUnitary, splitIdx_encodePair]
  by_cases hsec : chargeSector (bi, ti) = chargeSector (bj, tj)
  · by_cases hint : 1 ≤ chargeSector (bj, tj) ∧ chargeSector (bj, tj) < L
    · have hInner : ∀ b : Fin 2,
          finSum (fun t : Fin L =>
            (if chargeSector (b, t) = chargeSector (bi, ti) then
              if 1 ≤ chargeSector (bi, ti) ∧ chargeSector (bi, ti) < L then V b bi
              else if (b, t) = (bi, ti) then 1 else 0 else 0) *
            (if chargeSector (b, t) = chargeSector (bj, tj) then
              if 1 ≤ chargeSector (bj, tj) ∧ chargeSector (bj, tj) < L then V b bj
              else if (b, t) = (bj, tj) then 1 else 0 else 0)) = V b bi * V b bj := by
        intro ⟨bv, hbv⟩
        rcases (show bv = 0 ∨ bv = 1 by omega) with rfl | rfl
        · let t0 : Fin L := ⟨chargeSector (bj, tj) - 1, by have := hint.2; omega⟩
          rw [finSum_eq_single t0 (fun ⟨tv, htv⟩ hne => ?_)]
          · have hc0 : chargeSector ((0 : Fin 2), t0) = chargeSector (bj, tj) := by
              change (chargeSector (bj, tj) - 1) + 1 = chargeSector (bj, tj)
              have h1 := hint.1; omega
            simp [hsec, hc0, hint]
          · have hne' : chargeSector ((0 : Fin 2), ⟨tv, htv⟩) ≠ chargeSector (bj, tj) := by
              intro hc; apply hne; apply Fin.ext; simp [chargeSector, t0] at hc ⊢; omega
            simp [hsec, hne', mul_zero]
        · let t1 : Fin L := ⟨chargeSector (bj, tj), hint.2⟩
          rw [finSum_eq_single t1 (fun ⟨tv, htv⟩ hne => ?_)]
          · have hc1 : chargeSector ((1 : Fin 2), t1) = chargeSector (bj, tj) := rfl
            simp [hsec, hc1, hint]
          · have hne' : chargeSector ((1 : Fin 2), ⟨tv, htv⟩) ≠ chargeSector (bj, tj) :=
              fun hc => hne (Fin.ext hc)
            simp [hsec, hne', mul_zero]
      rw [finSum_congr hInner]
      change (matMul (transpose V) V) bi bj = matId (2 * L) (encodePair (bi, ti)) (encodePair (bj, tj))
      rw [hV]; simp only [matId]
      by_cases hb : bi = bj
      · subst hb
        have ht : ti = tj := by
          rcases bi with ⟨bv, hbv⟩
          rcases (show bv = 0 ∨ bv = 1 by omega) with rfl | rfl <;>
            (apply Fin.ext; simp [chargeSector] at hsec; omega)
        subst ht; simp
      · simp [hb, show encodePair (bi, ti) ≠ encodePair (bj, tj) from fun h => hb (congrArg Prod.fst (encodePair_inj h))]
    · have hint' : ¬ (1 ≤ chargeSector (bi, ti) ∧ chargeSector (bi, ti) < L) := by rwa [hsec]
      have hTerm : ∀ (b : Fin 2) (t : Fin L),
          (if chargeSector (b, t) = chargeSector (bi, ti) then
            if 1 ≤ chargeSector (bi, ti) ∧ chargeSector (bi, ti) < L then V b bi
            else if (b, t) = (bi, ti) then 1 else 0 else 0) *
          (if chargeSector (b, t) = chargeSector (bj, tj) then
            if 1 ≤ chargeSector (bj, tj) ∧ chargeSector (bj, tj) < L then V b bj
            else if (b, t) = (bj, tj) then 1 else 0 else 0) =
          if b = bi ∧ t = ti then (if (bi, ti) = (bj, tj) then 1 else 0) else 0 := by
        intro b t
        simp only [hint, hint', ↓reduceIte]
        by_cases hbt : (b, t) = (bi, ti)
        · rcases Prod.mk.inj hbt with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, hsec, one_mul]
        · have hn : ¬ (b = bi ∧ t = ti) := fun ⟨hb, ht⟩ => hbt (Prod.ext hb ht)
          by_cases hc : chargeSector (b, t) = chargeSector (bi, ti) <;>
            simp [hc, hbt, hn, zero_mul]
      rw [finSum_congr (fun b => finSum_congr (fun t => hTerm b t)),
          finSum_eq_single bi (fun b hne => finSum_eq_zero (fun t => by simp [hne])),
          finSum_eq_single ti (fun t hne => by simp [hne])]
      simp only [and_self, ↓reduceIte, matId]
      by_cases hpq : (bi, ti) = (bj, tj)
      · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp
      · simp [hpq, show encodePair (bi, ti) ≠ encodePair (bj, tj) from fun h => hpq (encodePair_inj h)]
  · rw [finSum_eq_zero (fun b => finSum_eq_zero (fun t => ?_))]
    · simp [matId, show encodePair (bi, ti) ≠ encodePair (bj, tj) from
        fun h => hsec (congrArg chargeSector (encodePair_inj h))]
    · by_cases hc : chargeSector (b, t) = chargeSector (bi, ti)
      · simp [show chargeSector (b, t) ≠ chargeSector (bj, tj) from fun h => hsec (hc.symm.trans h), mul_zero]
      · simp [hc, zero_mul]

end AbergFiniteLadder

section AbergLadderDrift

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R] [DecidableRel (α := R) (· < ·)]

/-- **Master Finite-`L` Ladder Drift Law (`aberg_ladder_general_drift`)**:
    For ANY `L ≥ 2`, ANY `w ≥ 0`, and ANY `V : Mat 2 2 R` with unit first column
    `V 0 0 ^ 2 + V 1 0 ^ 2 = 1` (let `p := V 1 0 ^ 2 ≥ 0`), evolving `|0⟩⟨0| ⊗ (w I_L)` under
    `W = abergLadderUnitary L V` leaves all interior rungs `0 < τ < L - 1` invariant (`σ'_C(τ,τ) = w`),
    shifts boundaries to `(1 - p)w` and `(1 + p)w`, and produces exact `ℓ_1` trace-norm drift `2 * p * w`!
    - For `V = pauliX2R` (`p = 1`, `w = 1/L`): exact **`2/L` trace-norm (`1/L` TVD) drift**!
    - For `V = hadamard2Q` (`p = 1/2`, `w = 1/L`): exact **`1/L` trace-norm drift**! -/
theorem aberg_ladder_general_drift {L : Nat} (hL : 2 ≤ L) (V : Mat 2 2 R)
    (hColUnit : V 0 0 * V 0 0 + V 1 0 * V 1 0 = 1) (w : R) (hw : le 0 w) :
    let p := V 1 0 * V 1 0
    let σC : Mat L L R := matScale w (matId L)
    let W : Mat (2 * L) (2 * L) R := abergLadderUnitary L V
    let ρ' := matMul (matMul W (matKron (projKet (stdKet (0 : Fin 2))) σC)) (transpose W)
    let σ'C := partialTraceSys ρ'
    (∀ τ : Fin L, σ'C τ τ =
      if τ.val = 0 then (1 - p) * w else if τ.val + 1 < L then w else (1 + p) * w) ∧
    finSum (fun τ : Fin L => absR (σC τ τ - σ'C τ τ)) = natCast 2 * p * w := by
  intro p σC W ρ' σ'C
  have hp_nonneg : le 0 p := mul_self_nonneg (V 1 0)
  have hpw_abs : absR (p * w) = p * w := absR_of_nonneg (mul_nonneg hp_nonneg hw)
  have h1mp : V 0 0 * V 0 0 = 1 - p := by dsimp only [p]; rw [← hColUnit]; poly_ring_r
  have hCol0 : ∀ (τ m : Fin L), W (encodePair (0, τ)) (encodePair (0, m)) =
      if τ = m then (if m.val + 1 < L then V 0 0 else 1) else 0 := by
    intro ⟨tv, htv⟩ ⟨mv, hmv⟩; simp only [W, abergLadderUnitary, splitIdx_encodePair, chargeSector]
    have hge1 : 1 ≤ mv + 1 := by omega
    simp only [Fin.val_zero, ↓reduceIte, hge1, true_and]
    by_cases ht : tv = mv
    · subst ht; by_cases hm : tv + 1 < L <;> simp [hm]
    · simp [ht, show (⟨tv, htv⟩ : Fin L) ≠ ⟨mv, hmv⟩ from fun h => ht (congrArg Fin.val h)]
  have hCol1 : ∀ (τ m : Fin L), W (encodePair (1, τ)) (encodePair (0, m)) =
      if τ.val = m.val + 1 ∧ m.val + 1 < L then V 1 0 else 0 := by
    intro ⟨tv, htv⟩ ⟨mv, hmv⟩; simp only [W, abergLadderUnitary, splitIdx_encodePair, chargeSector]
    have hge1 : 1 ≤ mv + 1 := by omega
    simp only [Fin.val_zero, Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hge1, true_and]
    by_cases ht : tv = mv + 1
    · simp [ht, show mv + 1 < L by omega]
    · simp [ht]
  have hDiag : ∀ τ : Fin L, σ'C τ τ =
      if τ.val = 0 then (1 - p) * w else if τ.val + 1 < L then w else (1 + p) * w := by
    intro τ; dsimp only [σ'C, ρ', partialTraceSys]
    have hEntry : ∀ b : Fin 2, matMul (matMul W (matKron (projKet (stdKet (0 : Fin 2))) σC)) (transpose W)
        (encodePair (b, τ)) (encodePair (b, τ)) =
        w * finSum (fun m : Fin L => W (encodePair (b, τ)) (encodePair (0, m)) * W (encodePair (b, τ)) (encodePair (0, m))) := by
      intro b; simp only [matMul, transpose]
      rw [finSum_prod_encodePair, finSum_eq_single (0 : Fin 2) (fun b2 hne => finSum_eq_zero (fun m2 => by
            rw [finSum_eq_zero (fun c1 => by
              rw [ ← encodePair_splitIdx c1, matKron_encodePair]
              simp [projKet, outerKet, stdKet, hne, mul_zero, zero_mul]), zero_mul])),
          ← finSum_mul_left]
      refine finSum_congr (fun m2 => ?_)
      rw [finSum_prod_encodePair, finSum_eq_single (0 : Fin 2) (fun b1 hne => finSum_eq_zero (fun m1 => by
            simp [matKron_encodePair, projKet, outerKet, stdKet, hne, zero_mul, mul_zero])),
          finSum_eq_single m2 (fun m1 hne => by simp [matKron_encodePair, σC, matScale, matId, hne, mul_zero])]
      simp only [matKron_encodePair, projKet, outerKet, stdKet, σC, matScale, matId, ↓reduceIte]; poly_ring_r
    rw [finSum_congr hEntry, finSum_succ, show finSum (fun i : Fin 1 =>
        w * finSum (fun m : Fin L =>
          W (encodePair (i.succ, τ)) (encodePair (0, m)) *
            W (encodePair (i.succ, τ)) (encodePair (0, m)))) =
      w * finSum (fun m : Fin L =>
        W (encodePair (1, τ)) (encodePair (0, m)) *
          W (encodePair (1, τ)) (encodePair (0, m))) by simp [finSum, zero_add]]
    have h0sum : finSum (fun m : Fin L =>
        W (encodePair (0, τ)) (encodePair (0, m)) * W (encodePair (0, τ)) (encodePair (0, m))) =
        if τ.val + 1 < L then 1 - p else 1 := by
      rw [finSum_eq_single τ (fun m hne => by rw [hCol0]; simp [Ne.symm hne, zero_mul]), hCol0]
      by_cases hτInt : τ.val + 1 < L
      · simp [hτInt, h1mp]
      · simp [hτInt, one_mul]
    rw [h0sum]
    by_cases hτ0 : τ.val = 0
    · have hτInt : τ.val + 1 < L := by omega
      have h1sum : finSum (fun m : Fin L =>
          W (encodePair (1, τ)) (encodePair (0, m)) * W (encodePair (1, τ)) (encodePair (0, m))) = 0 :=
        finSum_eq_zero (fun m => by
          rw [hCol1, ite_eq_right (fun ⟨h1, _⟩ => by omega), zero_mul])
      rw [ite_eq_left hτInt, ite_eq_left hτ0, h1sum]; poly_ring_r
    · let mPrev : Fin L := ⟨τ.val - 1, by omega⟩
      have h1sum : finSum (fun m : Fin L =>
          W (encodePair (1, τ)) (encodePair (0, m)) * W (encodePair (1, τ)) (encodePair (0, m))) = p := by
        rw [finSum_eq_single mPrev (fun m hne => ?_), hCol1]
        · have hm : mPrev.val + 1 < L := by dsimp [mPrev]; omega
          have heq : τ.val = mPrev.val + 1 := by dsimp [mPrev]; omega
          simp [hm, heq]; rfl
        · rw [hCol1]
          have hne' : ¬ (τ.val = m.val + 1 ∧ m.val + 1 < L) :=
            fun ⟨h1, _⟩ => hne (Fin.ext (by dsimp [mPrev]; omega))
          simp [hne', zero_mul]
      rw [h1sum]; simp only [hτ0, ↓reduceIte]
      by_cases hτInt : τ.val + 1 < L <;> simp only [hτInt, ↓reduceIte] <;> poly_ring_r
  refine ⟨hDiag, ?_⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  rw [show finSum (fun τ : Fin (L' + 2) => absR (σC τ τ - σ'C τ τ)) =
      finSum (fun τ : Fin (L' + 1) => absR (σC τ.castSucc τ.castSucc - σ'C τ.castSucc τ.castSucc)) +
      absR (σC (Fin.last (L' + 1)) (Fin.last (L' + 1)) -
        σ'C (Fin.last (L' + 1)) (Fin.last (L' + 1))) from rfl, finSum_succ]
  change (absR (σC 0 0 - σ'C 0 0) +
      finSum (fun i : Fin L' => absR (σC i.succ.castSucc i.succ.castSucc - σ'C i.succ.castSucc i.succ.castSucc))) +
    absR (σC (Fin.last (L' + 1)) (Fin.last (L' + 1)) - σ'C (Fin.last (L' + 1)) (Fin.last (L' + 1))) = _
  have hTerm0 : absR (σC 0 0 - σ'C 0 0) = p * w := by
    rw [hDiag 0]; simp only [Fin.val_zero, ↓reduceIte, σC, matScale, matId, mul_one]
    rw [show w - (1 - p) * w = p * w by poly_ring_r, hpw_abs]
  have hTermMid : finSum (fun i : Fin L' =>
      absR (σC i.succ.castSucc i.succ.castSucc - σ'C i.succ.castSucc i.succ.castSucc)) = 0 :=
    finSum_eq_zero (fun i => by
      rw [hDiag i.succ.castSucc]
      have hne0 : i.succ.castSucc.val ≠ 0 := by simp
      have hlt : i.succ.castSucc.val + 1 < L' + 2 := by have := i.isLt; simp
      simp only [hne0, hlt, ↓reduceIte, σC, matScale, matId, mul_one, sub_self]
      simp [absR, lt_irrefl, neg_zero])
  have hTermLast : absR (σC (Fin.last (L' + 1)) (Fin.last (L' + 1)) -
      σ'C (Fin.last (L' + 1)) (Fin.last (L' + 1))) = p * w := by
    rw [hDiag (Fin.last (L' + 1))]
    have hne0 : (Fin.last (L' + 1)).val ≠ 0 := by simp
    have hnlt : ¬ ((Fin.last (L' + 1)).val + 1 < L' + 2) := by simp
    simp only [hne0, hnlt, ↓reduceIte, σC, matScale, matId, mul_one]
    rw [show w - (1 + p) * w = -(p * w) by poly_ring_r, absR_neg, hpw_abs]
  rw [hTerm0, hTermMid, hTermLast]; show (p * w + 0) + p * w = ((0 + 1) + 1) * p * w; poly_ring_r

/-- Specialization to ladder flip `V = pauliX2R` (`p = 1`): exact **`2/L` trace-norm (`1/L` TVD) drift**! -/
theorem aberg_ladder_uniform_drift_exact {L : Nat} (hL : 2 ≤ L) (w : R) (hw : le 0 w) :
    let σC : Mat L L R := matScale w (matId L)
    let W : Mat (2 * L) (2 * L) R := abergLadderUnitary L pauliX2R
    let σ'C := partialTraceSys (matMul (matMul W (matKron (projKet (stdKet (0 : Fin 2))) σC)) (transpose W))
    finSum (fun τ : Fin L => absR (σC τ τ - σ'C τ τ)) = natCast 2 * w := by
  have h := (aberg_ladder_general_drift hL (pauliX2R (R := R))
    (by show (0 : R) * 0 + 1 * 1 = 1; poly_ring_r) w hw).2
  dsimp only at h ⊢
  rw [h]; show natCast 2 * ((1 : R) * 1) * w = natCast 2 * w; poly_ring_r

/-- Centered `L`-rung symmetric-spin ladder charge `q_sym(τ) = 2τ - (L - 1)` (`|q_sym(τ)| ≤ L - 1`). -/
def abergCenteredCharge {R : Type} [CommRingOps R] (L : Nat) : Fin L → R :=
  fun τ => CommRingOps.intCast (2 * (τ.val : Int) - ((L - 1 : Nat) : Int))

omit [DecidableRel (α := R) (· < ·)] in
private theorem natCast_nonneg_way (n : Nat) : le (0 : R) (natCast n) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact add_nonneg ih (Or.inl zero_lt_one)

private theorem absR_intCast_way (z : Int) : absR (intCast z : R) = natCast z.natAbs := by
  match z with
  | Int.ofNat n => exact absR_of_nonneg (natCast_nonneg_way n)
  | Int.negSucc n =>
      show absR (-(natCast (n + 1) : R)) = natCast (n + 1)
      rw [absR_neg, absR_of_nonneg (natCast_nonneg_way (n + 1))]

/-- **Exact Battery-Drain Saturation (`way_battery_drain_tight_aberg_ladder`)**:
    For EVERY `L ≥ 2`, EVERY orthogonal `V : Mat 2 2 R`, and `C_max = L - 1` (`c = L - 1`
    additive spin modes), `abergLadderUnitary L V` on `|0⟩⟨0| ⊗ (w I_L)` (`w ≥ 0`) saturates
    `way_battery_drain_bound` with **EXACT EQUALITY**:
    `|Tr(Z_S ρ'_S) - Tr(Z_S ρ_S)| = (L - 1) * ∑_τ |σ_C(τ,τ) - σ'_C(τ,τ)|`! -/
theorem way_battery_drain_tight_aberg_ladder {L : Nat} (hL : 2 ≤ L) (V : Mat 2 2 R)
    (hV : matMul (transpose V) V = matId 2) (w : R) (hw : le 0 w) :
    let qC := abergCenteredCharge (R := R) L; let W := abergLadderUnitary L V
    let ρ := matKron (projKet (stdKet (0 : Fin 2))) (matScale w (matId L))
    let ρ' := matMul (matMul W ρ) (transpose W)
    (∀ τ : Fin L, le (absR (qC τ)) (natCast (L - 1))) ∧
    absR (matTrace (matMul pauliZ2R (partialTraceCat ρ')) - matTrace (matMul pauliZ2R (partialTraceCat ρ))) =
      natCast (L - 1) * finSum (fun τ : Fin L => absR (partialTraceSys ρ τ τ - partialTraceSys ρ' τ τ)) := by
  intro qC W ρ ρ'
  have hBound : ∀ τ : Fin L, le (absR (qC τ)) (natCast (L - 1)) := fun τ => by
    dsimp only [qC, abergCenteredCharge]; rw [absR_intCast_way]
    let m := (2 * (τ.val : Int) - ((L - 1 : Nat) : Int)).natAbs
    change le (natCast m) (natCast (L - 1))
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m ≤ L - 1 by dsimp [m]; have := τ.isLt; omega)
    rw [hk, natCast_add, le_iff_sub_nonneg_way, add_comm (natCast m), add_sub_cancel]; exact natCast_nonneg_way k
  have hComm : matMul W (additiveCharge pauliZ2R (diagMat qC)) = matMul (additiveCharge pauliZ2R (diagMat qC)) W := by
    let c : R := intCast ((L - 1 : Nat) : Int)
    have hShift : additiveCharge pauliZ2R (diagMat qC) =
        matSub (additiveCharge pauliZ2R (diagMat (abergLadderCharge (R := R) L))) (matScale c (matId (2 * L))) := by
      apply mat_prod_ext; intro bi ti bj tj
      simp only [additiveCharge, matSub, matAdd, matKron_encodePair, diagMat, qC, abergCenteredCharge,
        abergLadderCharge, matScale, matId, intCast_sub, intCast_ofNat, c]
      by_cases hb : bi = bj
      · subst hb; by_cases ht : ti = tj
        · subst ht; simp; poly_ring_r
        · simp [ht, show encodePair (bi, ti) ≠ encodePair (bi, tj) from fun h => ht (congrArg Prod.snd (encodePair_inj h)), mul_zero, sub_zero]
      · simp [hb, show encodePair (bi, ti) ≠ encodePair (bj, tj) from fun h => hb (congrArg Prod.fst (encodePair_inj h)), zero_mul, mul_zero, sub_zero]
    rw [hShift, matMul_sub_right, matMul_sub_left, abergLadderUnitary_commutes_charge L V,
        matMul_scale_right, matMul_scale_left, matMul_id_right, matMul_id_left]
  have hColUnit : V 0 0 * V 0 0 + V 1 0 * V 1 0 = 1 := by
    have h00 := congrFun (congrFun hV 0) 0; change (0 + V 0 0 * V 0 0) + V 1 0 * V 1 0 = 1 at h00; rwa [zero_add] at h00
  obtain ⟨hDiag, hDrift⟩ := aberg_ladder_general_drift hL V hColUnit w hw
  have hEq := (way_battery_drain_bound pauliZ2R qC (natCast (L - 1)) W ρ
    (abergLadderUnitary_orthogonal L V hV) hComm hBound).1
  refine ⟨hBound, hEq.trans ?_⟩
  let σC := matScale w (matId L); let σ'C := partialTraceSys ρ'; let p := V 1 0 * V 1 0
  have hSys : partialTraceSys ρ = σC := by
    dsimp only [ρ, σC]; rw [partialTraceSys_matKron]
    rw [show matTrace (projKet (stdKet (0 : Fin 2) : Fin 2 → R)) = 1 by change (0 + 1 * 1) + 0 * 0 = 1; poly_ring_r, matScale_one_way]
  rw [hSys]
  have hTrSub : matTrace (matMul (diagMat qC) (matSub σC σ'C)) = -(natCast (L - 1) * (natCast 2 * p * w)) := by
    rw [show matTrace (matMul (diagMat qC) (matSub σC σ'C)) = finSum (fun τ => qC τ * (σC τ τ - σ'C τ τ)) from by
      unfold matTrace matMul diagMat matSub; refine finSum_congr (fun τ => ?_)
      rw [finSum_eq_single τ (fun l hne => by simp [Ne.symm hne, zero_mul])]; simp]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
    rw [show finSum (fun τ : Fin (L' + 2) => qC τ * (σC τ τ - σ'C τ τ)) =
        finSum (fun τ : Fin (L' + 1) => qC τ.castSucc * (σC τ.castSucc τ.castSucc - σ'C τ.castSucc τ.castSucc)) +
        qC (Fin.last (L' + 1)) * (σC (Fin.last (L' + 1)) (Fin.last (L' + 1)) - σ'C (Fin.last (L' + 1)) (Fin.last (L' + 1))) from rfl,
        finSum_succ]
    change (qC 0 * (σC 0 0 - σ'C 0 0) +
        finSum (fun i : Fin L' => qC i.succ.castSucc * (σC i.succ.castSucc i.succ.castSucc - σ'C i.succ.castSucc i.succ.castSucc))) +
      qC (Fin.last (L' + 1)) * (σC (Fin.last (L' + 1)) (Fin.last (L' + 1)) - σ'C (Fin.last (L' + 1)) (Fin.last (L' + 1))) = _
    have hMid : finSum (fun i : Fin L' => qC i.succ.castSucc * (σC i.succ.castSucc i.succ.castSucc - σ'C i.succ.castSucc i.succ.castSucc)) = 0 :=
      finSum_eq_zero (fun i => by
        dsimp only [σ'C, ρ', W, ρ]; rw [hDiag i.succ.castSucc]
        have hlt : i.succ.castSucc.val + 1 < L' + 2 := by have := i.isLt; simp
        have hne0 : i.succ.castSucc.val ≠ 0 := by simp
        rw [ite_eq_right hne0, ite_eq_left hlt]
        simp [σC, matScale, matId, mul_one, sub_self, mul_zero])
    have hq0 : qC 0 = -natCast (L' + 1) := by
      dsimp only [qC, abergCenteredCharge]; simp only [Fin.val_zero]
      rw [show (2 * ((0 : Nat) : Int) - ((L' + 2 - 1 : Nat) : Int)) = -((L' + 1 : Nat) : Int) by omega, intCast_neg, intCast_ofNat]
    have hqL : qC (Fin.last (L' + 1)) = natCast (L' + 1) := by
      dsimp only [qC, abergCenteredCharge]; simp only [Fin.val_last]
      rw [show (2 * ((L' + 1 : Nat) : Int) - ((L' + 2 - 1 : Nat) : Int)) = ((L' + 1 : Nat) : Int) by omega, intCast_ofNat]
    rw [hMid, hq0, hqL]; dsimp only [σ'C, ρ', W, ρ]; rw [hDiag 0, hDiag (Fin.last (L' + 1))]
    simp only [Fin.val_zero, Fin.val_last, show (L' + 1 : Nat) ≠ 0 by omega, show ¬ (L' + 1 + 1 < L' + 2) by omega,
      ↓reduceIte, σC, matScale, matId, mul_one]
    show (-natCast (L' + 1) * (w - (1 - p) * w) + 0) + natCast (L' + 1) * (w - (1 + p) * w) =
      -(natCast (L' + 1) * (((0 + 1) + 1) * p * w)); poly_ring_r
  rw [hTrSub, absR_neg, absR_of_nonneg (mul_nonneg (natCast_nonneg_way _)
    (mul_nonneg (mul_nonneg (natCast_nonneg_way 2) (mul_self_nonneg _)) hw)), ← hDrift]

end AbergLadderDrift

/-- Specialization to Hadamard ladder `V = hadamard2Q` (`p = 1/2`): exact **`1/L` trace-norm drift**! -/
theorem aberg_hadamard_ladder_drift_exact {L : Nat} (hL : 2 ≤ L) (w : DyadicQ)
    (hw : LinearOrderedCommRing.le 0 w) :
    let σC : Mat L L DyadicQ := matScale w (matId L)
    let W : Mat (2 * L) (2 * L) DyadicQ := abergLadderUnitary L hadamard2Q
    let σ'C := partialTraceSys (matMul (matMul W (matKron projKet0Q σC)) (transpose W))
    finSum (fun τ : Fin L => absR (σC τ τ - σ'C τ τ)) = w := by
  have h := (aberg_ladder_general_drift hL hadamard2Q (by decide) w hw).2
  change _ = w
  have h2p : CommRingOps.natCast 2 * (hadamard2Q 1 0 * hadamard2Q 1 0) = 1 := by decide
  calc finSum (fun τ : Fin L => absR (matScale w (matId L) τ τ -
          partialTraceSys (matMul (matMul (abergLadderUnitary L hadamard2Q)
            (matKron projKet0Q (matScale w (matId L))))
            (transpose (abergLadderUnitary L hadamard2Q))) τ τ))
      = CommRingOps.natCast 2 * (hadamard2Q 1 0 * hadamard2Q 1 0) * w := h
    _ = 1 * w := by rw [h2p]
    _ = w := CommRingOps.one_mul w

/-! #### Theorem 4 — Dual-Rail Degenerate Escape Hatch (`dual_rail_dfs_exact_hadamard`) -/

/-- `4 × 4` dual-rail beam-splitter / logical Hadamard `uDualH4` over `Dyadic`:
    acts as `hadamard2` on `span{|01⟩, |10⟩}` (indices `1, 2`) and as `I` on `|00⟩, |11⟩`. -/
def uDualH4 : Mat 4 4 Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.one
  | 3, 3 => Dyadic.one
  | 1, 1 => Dyadic.invSqrt2
  | 1, 2 => Dyadic.invSqrt2
  | 2, 1 => Dyadic.invSqrt2
  | 2, 2 => Dyadic.neg Dyadic.invSqrt2
  | _, _ => Dyadic.zero

abbrev uDualH4Q : Mat 4 4 DyadicQ := DyadicQ.matMk uDualH4
def dualKet0L : Fin 4 → DyadicQ := stdKet (1 : Fin 4)
def dualKetPlusL : Fin 4 → DyadicQ := fun k =>
  match k.val with | 1 => DyadicQ.mk Dyadic.invSqrt2 | 2 => DyadicQ.mk Dyadic.invSqrt2 | _ => 0
def dualLogicalZ4Q : Mat 4 4 DyadicQ := fun i j =>
  match i.val, j.val with | 1, 1 => 1 | 2, 2 => -1 | _, _ => 0

/-- **Theorem 4 — Dual-Rail Degenerate Escape Hatch (`dual_rail_dfs_exact_hadamard`)**:
    On a 2-qubit (`4`-dim) system with total additive charge `QS_2 = Z ⊗ I + I ⊗ Z = diag(2, 0, 0, -2)`,
    `uDualH4Q` is symmetric and orthogonal, commutes **identically** with `Z ⊗ I + I ⊗ Z`, and maps
    `|0_L⟩ = |01⟩ ↦ |+_L⟩ = (|01⟩ + |10⟩)/√2` (shifting logical `⟨Z_L⟩` from `1` to `0`) with
    **ZERO catalyst and ZERO error**! -/
theorem dual_rail_dfs_exact_hadamard :
    transpose uDualH4Q = uDualH4Q ∧
    matMul (transpose uDualH4Q) uDualH4Q = matId 4 ∧
    matMul uDualH4Q (transpose uDualH4Q) = matId 4 ∧
    matMul uDualH4Q (additiveCharge pauliZ2Q pauliZ2Q) =
      matMul (additiveCharge pauliZ2Q pauliZ2Q) uDualH4Q ∧
    matVec uDualH4Q dualKet0L = dualKetPlusL ∧
    ketDot dualKet0L (matVec dualLogicalZ4Q dualKet0L) = 1 ∧
    ketDot dualKetPlusL (matVec dualLogicalZ4Q dualKetPlusL) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · funext i; revert i; decide

end PvPCore
