/-
  PvPCore/ThermodynamicCatalyticInversion.lean
  Constructive mechanization (no `Classical.choice`, `sorryAx`, or `Lean.ofReduceBool`) of:
    1. `BQSkinCL` — Dephasing as Computational Liberation & Simultaneous Dominance over
       both `CL^O` and exact coherent `QCL^O`:
         * Thermal `Z`-pinching / MASA projection superoperator `tci_bulkPinch` on
           `H_skin ⊗ H_bulk` (`idempotent`, `trace-preserving`, explicit Kraus CPTP form,
           fixes every bulk-diagonal state `∑_τ p_τ ρ_S(τ) ⊗ |τ⟩⟨τ|`).
         * Operational stepwise machine `TciStepwiseBQSkinCLMachine`: one fixed step unitary, a
           measured skin halting flag, and per-step bulk dephasing. Halted branches are frozen while
           slower branches continue; at a single uniform horizon every bulk-diagonal mixture is
           restored (`tci_stepwise_bqskincl_uniform_horizon_restores`). A purely unitary step that
           fixes halted states cannot reach them (`tci_unitary_halt_fixing_blocks_halting`).
         * Clocked skin controllers with branch-dependent halting times
           (`tci_clockedSkin_uniform_horizon`), contrasted with exact coherent `QCL`
           catalyst-independent halting (`qcl_step_halt_prob_catalyst_independent`, concrete
           `T(0) = 2 ≠ 3 = T(1)` witness in `tci_coherent_vs_dephased_variable_time_dichotomy`).
         * Constructive Classical Catalytic Query Collapse (`tci_classical_catalytic_query_collapse`,
           both worst-case and `htArgminFin` pigeonhole total-query collapse).
         * Exact 1-query quantum skin Deutsch–Jozsa / Bernstein–Vazirani speedup vs. constructive
           `2^(m-1)`-query adversary lower bound for any `CL` machine of arbitrary bulk size
           (`tci_skin_hadamard_parity_separation`).
         * Simultaneous dominance (`tci_bqskincl_strictly_dominates_both_cl_and_qcl`): on the product
           oracle `O_match × f_skin`, the operational `BQSkinCL` machine
           (`tci_productBQSkinCL_correct`, skin dimension `2^m · 12`, sweep counter compressed into
           the bulk catalyst by `tci_sweepMachine`) solves the joint XOR task with zero error and
           exact bulk restoration at uniform horizon `2M + 3` with average halting time at most `3`,
           while both `CL` and exact coherent `QCL` with the same skin dimension fail.
    2. Exact 4-Pass Streaming `IP_2(x, y)` Catalytic Upper Bound (`tci_four_pass_catalytic_ip2_exact`):
         * 1 clean bit + `N` classical catalytic bits, 4 reversible CNOT/Toffoli passes, exact
           `τ_final = τ_0` restoration and exact `acc_final = ip2(x, y)` for all `N, x, y, τ_0`.
    3. First-Principles Nayak–Salzman (JACM 2006) + Cleve–van Dam–Nielsen–Tapp (PRL 1998)
       Entanglement-Assisted Quantum Lower Bound & Arbitrary Irreversible 4-Pass CPTP Lower Bound:
         * Pure quadratic-form / Cauchy–Schwarz operator domination
           `ρ ⪯ d_M • (I_{d_M} ⊗ Tr_M(ρ))` (`tci_psd_le_dim_mul_id_kron_partialTrace`,
           `tci_gram_le_dim_mul_id_kron_partialTrace`), zero SVD, over any `LinearOrderedCommRing R`.
         * Multi-round interactive entanglement-assisted superdense bound
           `∑_x Tr(E_x ρ_Bob(x)) ≤ D_{A→B}^2 · Tr(ρ_0)` (`tci_multiround_quantum_comm_sum_prob_le`).
         * CvDNT98 phase kickback + 5-round reduction (`tci_cvdnt_ip2_phase_kickback`,
           `tci_cvdnt_four_pass_ip2_lower_bound`, `tci_four_pass_quantum_ip2_space_lower_bound`):
           `(1 - 2ε)^2 · 2^N ≤ D_q^6 = 2^(6 S_q)` even with unbounded prior EPR entanglement.
         * Arbitrary irreversible 4-pass CPTP bilinear rank bound via fraction-free Gram–Schmidt
           (`tci_irreversible_4pass_cptp_exact_lower_bound`, `tci_irreversible_4pass_cptp_lower_bound`):
           `(1 - 2ε)^2 · 2^N ≤ L^3 + 1` (`2^(6 S_q) + 1` for `L = 4^{S_q}`).
    4. 3+1D Holographic Thermodynamic Catalytic Inversion (`tci_3d_holographic_catalytic_inversion`):
         * Above explicit radius threshold, 3D volumetric `CL_{3+1D}(R)` (`N(R) = c_vol R^3`)
           solves 4-pass `IP_2` exactly while every 2D surface-cooled quantum `BQCL_{3+1D}(R)`
           machine (`η S_q ≤ C_surf R^2`, unitary+EPR or arbitrary irreversible CPTP) provably fails.
-/

import PvPCore.QuantumCatalyticOracleClosing
import PvPCore.CubicPhase

namespace PvPCore

open CommRingOps LinearOrderedCommRing ComplexPair

/-! ### Part 0: Complex Hermitian / PSD / Loewner Algebra, Cauchy–Schwarz, & Walsh Orthogonality -/

section TciAlgebraPrelims

section ComplexLinearAlgebra

variable {R : Type} [CommRingOps R]

private theorem tci_ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem tci_dite_pos {c : Prop} [Decidable c] {α : Type} {t : c → α} {e : ¬ c → α}
    (h : c) : dite c t e = t h := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem tci_dite_neg {c : Prop} [Decidable c] {α : Type} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : dite c t e = e h := by
  split
  · exact absurd ‹_› h
  · rfl

private theorem tci_ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

/-- Rectangular complex matrix-vector product `(A v)_i = ∑_j A_{i, j} v_j`. -/
def tci_cMatVecRect {m n : Nat} (A : Mat m n (ComplexPair R))
    (v : Fin n → ComplexPair R) : Fin m → ComplexPair R :=
  fun i => finSum (fun j : Fin n => A i j * v j)

theorem tci_cMatVecRect_sq_eq {D : Nat} (A : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    tci_cMatVecRect A v = cMatVec A v := rfl

theorem tci_cMatVecRect_mul {m k n : Nat} (A : Mat m k (ComplexPair R))
    (B : Mat k n (ComplexPair R)) (v : Fin n → ComplexPair R) :
    tci_cMatVecRect (matMul A B) v = tci_cMatVecRect A (tci_cMatVecRect B v) := by
  funext i
  simp only [tci_cMatVecRect, matMul]
  calc finSum (fun j => finSum (fun l => A i l * B l j) * v j)
      = finSum (fun j => finSum (fun l => A i l * (B l j * v j))) :=
        finSum_congr (fun j => by
          rw [← finSum_mul_right]
          exact finSum_congr (fun l => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun j => A i l * (B l j * v j))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun j => B l j * v j)) :=
        finSum_congr (fun l => finSum_mul_left _ _)

theorem tci_cInner_cMatVecRect_left {m n : Nat} (u : Fin m → ComplexPair R)
    (A : Mat m n (ComplexPair R)) (v : Fin n → ComplexPair R) :
    cInner u (tci_cMatVecRect A v) = cInner (tci_cMatVecRect (cAdjoint A) u) v := by
  unfold cInner tci_cMatVecRect cAdjoint
  calc finSum (fun i => conj (u i) * finSum (fun j => A i j * v j))
      = finSum (fun i => finSum (fun j => conj (u i) * (A i j * v j))) :=
        finSum_congr (fun i => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun i => conj (u i) * (A i j * v j))) := finSum_comm _
    _ = finSum (fun j => finSum (fun i => conj (conj (A i j) * u i)) * v j) :=
        finSum_congr (fun j => by
          rw [← finSum_mul_right]
          exact finSum_congr (fun i => by rw [conj_mul, conj_conj]; poly_ring_r))
    _ = finSum (fun j => conj (finSum (fun i => conj (A i j) * u i)) * v j) :=
        finSum_congr (fun j => by rw [conj_finSum])

theorem tci_cAdjoint_matSub {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matSub A B) = matSub (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_sub (A j i) (B j i)))

theorem tci_cAdjoint_matZero {m n : Nat} :
    cAdjoint (matZero m n : Mat m n (ComplexPair R)) = matZero n m := by
  funext i j
  simp only [cAdjoint, matZero]
  ext <;> simp <;> poly_ring_r

theorem tci_cAdjoint_matFinSum {m n k : Nat} (F : Fin k → Mat m n (ComplexPair R)) :
    cAdjoint (matFinSum F) = matFinSum (fun l => cAdjoint (F l)) := by
  funext i j
  simp only [cAdjoint, matFinSum]
  exact conj_finSum _

theorem tci_cAdjoint_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS (ComplexPair R)) (B : Mat mC nC (ComplexPair R)) :
    cAdjoint (matKron A B) = matKron (cAdjoint A) (cAdjoint B) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [cAdjoint, matKron_encodePair, conj_mul]

theorem tci_cAdjoint_partialTraceSys {dS dC : Nat}
    (A : Mat (dS * dC) (dS * dC) (ComplexPair R)) :
    cAdjoint (partialTraceSys A) = partialTraceSys (cAdjoint A) := by
  funext t1 t2
  simp only [cAdjoint, partialTraceSys]
  exact conj_finSum _

theorem tci_cAdjoint_partialTraceCat {dS dC : Nat}
    (A : Mat (dS * dC) (dS * dC) (ComplexPair R)) :
    cAdjoint (partialTraceCat A) = partialTraceCat (cAdjoint A) := by
  funext i j
  simp only [cAdjoint, partialTraceCat]
  exact conj_finSum _

theorem tci_cAdjoint_matCast {m n : Nat} (h : m = n) (A : Mat m m (ComplexPair R)) :
    cAdjoint (matCast h A) = matCast h (cAdjoint A) := by subst h; rfl

theorem tci_cInner_add_left {D : Nat} (u1 u2 v : Fin D → ComplexPair R) :
    cInner (fun i => u1 i + u2 i) v = cInner u1 v + cInner u2 v := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => by rw [conj_add, right_distrib])

theorem tci_cInner_add_right {D : Nat} (u v1 v2 : Fin D → ComplexPair R) :
    cInner u (fun i => v1 i + v2 i) = cInner u v1 + cInner u v2 := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => left_distrib _ _ _)

theorem tci_cInner_sub_left {D : Nat} (u1 u2 v : Fin D → ComplexPair R) :
    cInner (fun i => u1 i - u2 i) v = cInner u1 v - cInner u2 v := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun i => by rw [conj_sub, sub_mul])

theorem tci_cInner_sub_right {D : Nat} (u v1 v2 : Fin D → ComplexPair R) :
    cInner u (fun i => v1 i - v2 i) = cInner u v1 - cInner u v2 := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun i => mul_sub _ _ _)

theorem tci_cMatVec_add_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matAdd A B) v = fun i => cMatVec A v i + cMatVec B v i := by
  funext i; unfold cMatVec matAdd; rw [← finSum_add]
  exact finSum_congr (fun j => right_distrib _ _ _)

theorem tci_cMatVec_sub_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matSub A B) v = fun i => cMatVec A v i - cMatVec B v i := by
  funext i; unfold cMatVec matSub; rw [← finSum_sub]
  exact finSum_congr (fun j => sub_mul _ _ _)

theorem tci_cMatVec_scale_mat {D : Nat} (α : ComplexPair R) (A : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matScale α A) v = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec matScale; rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc _ _ _)

theorem tci_cMatVec_matFinSum {D k : Nat} (F : Fin k → Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matFinSum F) v = fun i => finSum (fun l => cMatVec (F l) v i) := by
  funext i; unfold cMatVec matFinSum
  calc finSum (fun j => finSum (fun l => F l i j) * v j)
      = finSum (fun j => finSum (fun l => F l i j * v j)) :=
        finSum_congr (fun j => (finSum_mul_right _ _).symm)
    _ = finSum (fun l => finSum (fun j => F l i j * v j)) := finSum_comm _

theorem tci_cQuadForm_add_mat {D : Nat} (u v : Fin D → ComplexPair R)
    (A B : Mat D D (ComplexPair R)) :
    cQuadForm u (matAdd A B) v = cQuadForm u A v + cQuadForm u B v := by
  unfold cQuadForm; rw [tci_cMatVec_add_mat, tci_cInner_add_right]

theorem tci_cQuadForm_sub_mat {D : Nat} (u v : Fin D → ComplexPair R)
    (A B : Mat D D (ComplexPair R)) :
    cQuadForm u (matSub A B) v = cQuadForm u A v - cQuadForm u B v := by
  unfold cQuadForm; rw [tci_cMatVec_sub_mat, tci_cInner_sub_right]

theorem tci_cQuadForm_scale_mat {D : Nat} (α : ComplexPair R)
    (u v : Fin D → ComplexPair R) (A : Mat D D (ComplexPair R)) :
    cQuadForm u (matScale α A) v = α * cQuadForm u A v := by
  unfold cQuadForm; rw [tci_cMatVec_scale_mat, cInner_scale_right]

theorem tci_cQuadForm_matFinSum {D k : Nat} (u v : Fin D → ComplexPair R)
    (F : Fin k → Mat D D (ComplexPair R)) :
    cQuadForm u (matFinSum F) v = finSum (fun l => cQuadForm u (F l) v) := by
  unfold cQuadForm cInner
  rw [tci_cMatVec_matFinSum]
  calc finSum (fun i => conj (u i) * finSum (fun l => cMatVec (F l) v i))
      = finSum (fun i => finSum (fun l => conj (u i) * cMatVec (F l) v i)) :=
        finSum_congr (fun i => (finSum_mul_left _ _).symm)
    _ = finSum (fun l => finSum (fun i => conj (u i) * cMatVec (F l) v i)) := finSum_comm _

theorem tci_cQuadForm_conj_rect {m n : Nat} (w : Fin m → ComplexPair R)
    (K : Mat m n (ComplexPair R)) (A : Mat n n (ComplexPair R)) :
    cQuadForm w (matMul (matMul K A) (cAdjoint K)) w =
      cQuadForm (tci_cMatVecRect (cAdjoint K) w) A (tci_cMatVecRect (cAdjoint K) w) := by
  unfold cQuadForm
  rw [← tci_cMatVecRect_sq_eq, tci_cMatVecRect_mul, tci_cMatVecRect_mul,
      tci_cInner_cMatVecRect_left, tci_cMatVecRect_sq_eq]

theorem tci_cQuadForm_gram {k n : Nat} (w : Fin n → ComplexPair R)
    (G : Mat k n (ComplexPair R)) :
    cQuadForm w (matMul (cAdjoint G) G) w = ofReal (cNormSq (tci_cMatVecRect G w)) := by
  unfold cQuadForm
  rw [← tci_cMatVecRect_sq_eq, tci_cMatVecRect_mul, tci_cInner_cMatVecRect_left,
      cAdjoint_cAdjoint_cp, cInner_self_eq_ofReal_cNormSq]

theorem tci_cQuadForm_partialTraceSys {dS dC : Nat}
    (w : Fin dC → ComplexPair R) (A : Mat (dS * dC) (dS * dC) (ComplexPair R)) :
    cQuadForm w (partialTraceSys A) w =
      finSum (fun i : Fin dS => cQuadForm (vecKron (stdKet i) w) A (vecKron (stdKet i) w)) := by
  have hterm : ∀ i : Fin dS,
      cQuadForm (vecKron (stdKet i) w) A (vecKron (stdKet i) w) =
        finSum (fun t1 : Fin dC => conj (w t1) *
          finSum (fun t2 : Fin dC => A (encodePair (i, t1)) (encodePair (i, t2)) * w t2)) := by
    intro i
    unfold cQuadForm cInner cMatVec
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single i (fun i1 hne =>
      finSum_eq_zero (fun t1 => by
        simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, zero_mul]
        have hz : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
        rw [hz, zero_mul]))]
    apply finSum_congr; intro t1
    simp only [vecKron_encodePair, stdKet, ↓reduceIte, one_mul]
    congr 1
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single i (fun i2 hne =>
      finSum_eq_zero (fun t2 => by
        simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, zero_mul, mul_zero]))]
    exact finSum_congr (fun t2 => by simp only [vecKron_encodePair, stdKet, ↓reduceIte, one_mul])
  rw [finSum_congr hterm]
  unfold cQuadForm cInner cMatVec partialTraceSys
  calc finSum (fun t1 => conj (w t1) * finSum (fun t2 =>
          finSum (fun i => A (encodePair (i, t1)) (encodePair (i, t2))) * w t2))
      = finSum (fun t1 => conj (w t1) * finSum (fun i =>
          finSum (fun t2 => A (encodePair (i, t1)) (encodePair (i, t2)) * w t2))) :=
        finSum_congr (fun t1 => by
          congr 1
          rw [finSum_congr (fun t2 => (finSum_mul_right _ _).symm), finSum_comm])
    _ = finSum (fun t1 => finSum (fun i => conj (w t1) *
          finSum (fun t2 => A (encodePair (i, t1)) (encodePair (i, t2)) * w t2))) :=
        finSum_congr (fun t1 => (finSum_mul_left _ _).symm)
    _ = finSum (fun i => finSum (fun t1 => conj (w t1) *
          finSum (fun t2 => A (encodePair (i, t1)) (encodePair (i, t2)) * w t2))) :=
        finSum_comm _

theorem tci_cQuadForm_partialTraceCat {dS dC : Nat}
    (w : Fin dS → ComplexPair R) (A : Mat (dS * dC) (dS * dC) (ComplexPair R)) :
    cQuadForm w (partialTraceCat A) w =
      finSum (fun τ : Fin dC => cQuadForm (vecKron w (stdKet τ)) A (vecKron w (stdKet τ))) := by
  have hterm : ∀ τ : Fin dC,
      cQuadForm (vecKron w (stdKet τ)) A (vecKron w (stdKet τ)) =
        finSum (fun i1 : Fin dS => conj (w i1) *
          finSum (fun i2 : Fin dS => A (encodePair (i1, τ)) (encodePair (i2, τ)) * w i2)) := by
    intro τ
    unfold cQuadForm cInner cMatVec
    rw [finSum_prod_encodePair]
    apply finSum_congr; intro i1
    rw [finSum_eq_single τ (fun t1 hne => by
      simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, mul_zero]
      have hz : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
      rw [hz, zero_mul])]
    simp only [vecKron_encodePair, stdKet, ↓reduceIte, mul_one]
    congr 1
    rw [finSum_prod_encodePair]
    apply finSum_congr; intro i2
    rw [finSum_eq_single τ (fun t2 hne => by
      simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, mul_zero])]
    simp only [vecKron_encodePair, stdKet, ↓reduceIte, mul_one]
  rw [finSum_congr hterm]
  unfold cQuadForm cInner cMatVec partialTraceCat
  calc finSum (fun i1 => conj (w i1) * finSum (fun i2 =>
          finSum (fun τ => A (encodePair (i1, τ)) (encodePair (i2, τ))) * w i2))
      = finSum (fun i1 => conj (w i1) * finSum (fun τ =>
          finSum (fun i2 => A (encodePair (i1, τ)) (encodePair (i2, τ)) * w i2))) :=
        finSum_congr (fun i1 => by
          congr 1
          rw [finSum_congr (fun i2 => (finSum_mul_right _ _).symm), finSum_comm])
    _ = finSum (fun i1 => finSum (fun τ => conj (w i1) *
          finSum (fun i2 => A (encodePair (i1, τ)) (encodePair (i2, τ)) * w i2))) :=
        finSum_congr (fun i1 => (finSum_mul_left _ _).symm)
    _ = finSum (fun τ => finSum (fun i1 => conj (w i1) *
          finSum (fun i2 => A (encodePair (i1, τ)) (encodePair (i2, τ)) * w i2))) :=
        finSum_comm _

theorem tci_cQuadForm_id_kron {dM dB : Nat}
    (w : Fin (dM * dB) → ComplexPair R) (X : Mat dB dB (ComplexPair R)) :
    cQuadForm w (matKron (matId dM) X) w =
      finSum (fun m : Fin dM =>
        cQuadForm (fun b : Fin dB => w (encodePair (m, b))) X
          (fun b : Fin dB => w (encodePair (m, b)))) := by
  unfold cQuadForm cInner cMatVec
  rw [finSum_prod_encodePair]
  apply finSum_congr; intro m
  apply finSum_congr; intro b1
  congr 1
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single m (fun m2 hne =>
    finSum_eq_zero (fun b2 => by
      simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
  exact finSum_congr (fun b2 => by simp only [matKron_encodePair, matId, ↓reduceIte, one_mul])

theorem tci_cQuadForm_matCast {m n : Nat} (h : m = n)
    (w : Fin n → ComplexPair R) (A : Mat m m (ComplexPair R)) :
    cQuadForm w (matCast h A) w =
      cQuadForm (fun i : Fin m => w (Fin.cast h i)) A (fun i : Fin m => w (Fin.cast h i)) := by
  subst h; rfl

theorem tci_re_finSum {n : Nat} (f : Fin n → ComplexPair R) :
    (finSum f).re = finSum (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, add_re, ih]

theorem tci_im_finSum {n : Nat} (f : Fin n → ComplexPair R) :
    (finSum f).im = finSum (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, add_im, ih]

/-- Hermitian predicate `A† = A` over `ComplexPair R`. -/
def tci_IsHermitian {n : Nat} (A : Mat n n (ComplexPair R)) : Prop :=
  cAdjoint A = A

/-- Gram-PSD factorization `A = G† G` over `ComplexPair R`. -/
def tci_IsGramPSD {n : Nat} (A : Mat n n (ComplexPair R)) : Prop :=
  ∃ (k : Nat) (G : Mat k n (ComplexPair R)), A = matMul (cAdjoint G) G

theorem tci_isHermitian_of_gram {n : Nat} {A : Mat n n (ComplexPair R)}
    (h : tci_IsGramPSD A) : tci_IsHermitian A := by
  obtain ⟨k, G, rfl⟩ := h
  unfold tci_IsHermitian
  rw [cAdjoint_matMul_cp, cAdjoint_cAdjoint_cp]

theorem tci_isGramPSD_cProjKetCP {n : Nat} (v : Fin n → ComplexPair R) :
    tci_IsGramPSD (cProjKetCP v) := by
  refine ⟨1, fun _ j => conj (v j), ?_⟩
  funext i j
  simp only [cProjKetCP, cOuterKetCP, matMul, cAdjoint, finSum, zero_add, conj_conj]

theorem tci_isGramPSD_matId (n : Nat) :
    tci_IsGramPSD (matId n : Mat n n (ComplexPair R)) :=
  ⟨n, matId n, by rw [cAdjoint_matId_cp, matMul_id_left]⟩

theorem tci_isGramPSD_kron {m n : Nat} {A : Mat m m (ComplexPair R)} {B : Mat n n (ComplexPair R)}
    (hA : tci_IsGramPSD A) (hB : tci_IsGramPSD B) :
    tci_IsGramPSD (matKron A B) := by
  obtain ⟨kA, GA, rfl⟩ := hA
  obtain ⟨kB, GB, rfl⟩ := hB
  refine ⟨kA * kB, matKron GA GB, ?_⟩
  rw [tci_cAdjoint_matKron, matKron_mul]

/-- Trace pairing with a Gram-PSD operator `E = G† G` equals a sum of quadratic forms:
    `Tr((G† G) D) = ∑_{r : Fin k} ⟨g_r, D g_r⟩` where `g_r(j) = conj (G r j)`. -/
theorem tci_trace_mul_gram_eq_sum_cQuadForm {k n : Nat}
    (G : Mat k n (ComplexPair R)) (D : Mat n n (ComplexPair R)) :
    matTrace (matMul (matMul (cAdjoint G) G) D) =
      finSum (fun r : Fin k =>
        cQuadForm (fun j => conj (G r j)) D (fun j => conj (G r j))) := by
  unfold matTrace matMul cAdjoint cQuadForm cInner cMatVec
  calc finSum (fun i => finSum (fun j =>
          finSum (fun r => conj (G r i) * G r j) * D j i))
      = finSum (fun i => finSum (fun j => finSum (fun r =>
          conj (G r i) * (G r j * D j i)))) :=
        finSum_congr (fun i => finSum_congr (fun j => by
          rw [← finSum_mul_right]
          exact finSum_congr (fun r => mul_assoc _ _ _)))
    _ = finSum (fun i => finSum (fun r => finSum (fun j =>
          conj (G r i) * (G r j * D j i)))) :=
        finSum_congr (fun i => finSum_comm _)
    _ = finSum (fun r => finSum (fun i => finSum (fun j =>
          conj (G r i) * (G r j * D j i)))) := finSum_comm _
    _ = finSum (fun r => finSum (fun j => finSum (fun i =>
          conj (conj (G r j)) * (D j i * conj (G r i))))) :=
        finSum_congr (fun r => by
          rw [finSum_comm]
          exact finSum_congr (fun j => finSum_congr (fun i => by
            rw [conj_conj]; poly_ring_r)))
    _ = finSum (fun r => finSum (fun j =>
          conj (conj (G r j)) * finSum (fun i => D j i * conj (G r i)))) :=
        finSum_congr (fun r => finSum_congr (fun j => finSum_mul_left _ _))

/-- Quadratic form of a Hermitian matrix satisfies `conj ⟨u, A v⟩ = ⟨v, A u⟩`. -/
theorem tci_conj_cQuadForm_hermitian {n : Nat} {A : Mat n n (ComplexPair R)}
    (hH : tci_IsHermitian A) (u v : Fin n → ComplexPair R) :
    conj (cQuadForm u A v) = cQuadForm v A u := by
  symm
  unfold cQuadForm
  rw [← tci_cMatVecRect_sq_eq, tci_cInner_cMatVecRect_left, hH, tci_cMatVecRect_sq_eq,
      ← conj_cInner]

end ComplexLinearAlgebra

section OrderedPSDAndLoewner

variable {R : Type} [LinearOrderedCommRing R]

/-- Hermitian positive-semidefinite predicate over any `LinearOrderedCommRing R`:
    `A† = A` and `∀ w, 0 ≤ Re ⟨w, A w⟩`. -/
def tci_IsPSD {n : Nat} (A : Mat n n (ComplexPair R)) : Prop :=
  tci_IsHermitian A ∧ ∀ w : Fin n → ComplexPair R, le 0 (cQuadForm w A w).re

/-- Loewner partial order `A ⪯ B` defined as `B - A` is PSD. -/
def tci_LoewnerLe {n : Nat} (A B : Mat n n (ComplexPair R)) : Prop :=
  tci_IsPSD (matSub B A)

theorem tci_hermitian_quadForm_im_zero {n : Nat} {A : Mat n n (ComplexPair R)}
    (hH : tci_IsHermitian A) (w : Fin n → ComplexPair R) :
    (cQuadForm w A w).im = 0 := by
  have hc := congrArg ComplexPair.im (tci_conj_cQuadForm_hermitian hH w w)
  simp only [conj_im] at hc
  have h2 : natCast 2 * (cQuadForm w A w).im = 0 := by
    rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
    calc (cQuadForm w A w).im + (cQuadForm w A w).im
        = -(cQuadForm w A w).im + (cQuadForm w A w).im := by rw [hc]
      _ = 0 := neg_add _
  exact (LinearOrderedCommRing.mul_eq_zero h2).resolve_left (ne_of_lt zero_lt_two_bp).symm

theorem tci_isPSD_of_gram {n : Nat} {A : Mat n n (ComplexPair R)}
    (h : tci_IsGramPSD A) : tci_IsPSD A := by
  refine ⟨tci_isHermitian_of_gram h, fun w => ?_⟩
  obtain ⟨k, G, rfl⟩ := h
  rw [tci_cQuadForm_gram, ofReal_re]
  exact qco_cNormSq_nonneg _

theorem tci_isPSD_zero (n : Nat) :
    tci_IsPSD (matZero n n : Mat n n (ComplexPair R)) := by
  refine ⟨tci_cAdjoint_matZero, fun w => ?_⟩
  have h0 : cQuadForm w (matZero n n) w = 0 := by
    unfold cQuadForm cInner cMatVec matZero
    exact finSum_eq_zero (fun i => by rw [finSum_eq_zero (fun j => zero_mul _), mul_zero])
  rw [h0, zero_re]; exact le_refl 0

theorem tci_isPSD_matId (n : Nat) :
    tci_IsPSD (matId n : Mat n n (ComplexPair R)) :=
  tci_isPSD_of_gram (tci_isGramPSD_matId n)

theorem tci_isPSD_add {n : Nat} {A B : Mat n n (ComplexPair R)}
    (hA : tci_IsPSD A) (hB : tci_IsPSD B) : tci_IsPSD (matAdd A B) := by
  refine ⟨by unfold tci_IsHermitian; rw [cAdjoint_matAdd_cp, hA.1, hB.1], fun w => ?_⟩
  rw [tci_cQuadForm_add_mat, add_re]
  exact add_nonneg (hA.2 w) (hB.2 w)

theorem tci_isPSD_scale_nonneg {n : Nat} {c : R} (hc : le 0 c)
    {A : Mat n n (ComplexPair R)} (hA : tci_IsPSD A) :
    tci_IsPSD (matScale (ofReal c) A) := by
  refine ⟨by unfold tci_IsHermitian; rw [cAdjoint_matScale_cp, conj_ofReal, hA.1], fun w => ?_⟩
  rw [tci_cQuadForm_scale_mat, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hc (hA.2 w)

theorem tci_isPSD_matFinSum {n k : Nat} {F : Fin k → Mat n n (ComplexPair R)}
    (hF : ∀ l : Fin k, tci_IsPSD (F l)) : tci_IsPSD (matFinSum F) := by
  refine ⟨?_, fun w => ?_⟩
  · unfold tci_IsHermitian
    rw [tci_cAdjoint_matFinSum]
    funext i j; simp only [matFinSum]
    exact finSum_congr (fun l => congrFun (congrFun (hF l).1 i) j)
  · rw [tci_cQuadForm_matFinSum, tci_re_finSum]
    have hle := finSum_le_bp (f := fun _ : Fin k => (0 : R)) (fun l => (hF l).2 w)
    rwa [finSum_zero] at hle

theorem tci_isPSD_conj_rect {m n : Nat} (K : Mat m n (ComplexPair R))
    {A : Mat n n (ComplexPair R)} (hA : tci_IsPSD A) :
    tci_IsPSD (matMul (matMul K A) (cAdjoint K)) := by
  refine ⟨?_, fun w => ?_⟩
  · unfold tci_IsHermitian
    rw [cAdjoint_matMul_cp, cAdjoint_matMul_cp, cAdjoint_cAdjoint_cp, hA.1, matMul_assoc]
  · rw [tci_cQuadForm_conj_rect]
    exact hA.2 _

theorem tci_isPSD_kraus {m n r : Nat} (K : Fin r → Mat m n (ComplexPair R))
    {A : Mat n n (ComplexPair R)} (hA : tci_IsPSD A) :
    tci_IsPSD (matFinSum (fun l => matMul (matMul (K l) A) (cAdjoint (K l)))) :=
  tci_isPSD_matFinSum (fun l => tci_isPSD_conj_rect (K l) hA)

theorem tci_isPSD_partialTraceSys {dS dC : Nat}
    {A : Mat (dS * dC) (dS * dC) (ComplexPair R)} (hA : tci_IsPSD A) :
    tci_IsPSD (partialTraceSys A) := by
  refine ⟨by unfold tci_IsHermitian; rw [tci_cAdjoint_partialTraceSys, hA.1], fun w => ?_⟩
  rw [tci_cQuadForm_partialTraceSys, tci_re_finSum]
  have hle := finSum_le_bp (f := fun _ : Fin dS => (0 : R)) (fun i => hA.2 (vecKron (stdKet i) w))
  rwa [finSum_zero] at hle

theorem tci_isPSD_partialTraceCat {dS dC : Nat}
    {A : Mat (dS * dC) (dS * dC) (ComplexPair R)} (hA : tci_IsPSD A) :
    tci_IsPSD (partialTraceCat A) := by
  refine ⟨by unfold tci_IsHermitian; rw [tci_cAdjoint_partialTraceCat, hA.1], fun w => ?_⟩
  rw [tci_cQuadForm_partialTraceCat, tci_re_finSum]
  have hle := finSum_le_bp (f := fun _ : Fin dC => (0 : R)) (fun τ => hA.2 (vecKron w (stdKet τ)))
  rwa [finSum_zero] at hle

theorem tci_isPSD_id_kron {dM dB : Nat} {X : Mat dB dB (ComplexPair R)}
    (hX : tci_IsPSD X) : tci_IsPSD (matKron (matId dM) X) := by
  refine ⟨by unfold tci_IsHermitian; rw [tci_cAdjoint_matKron, cAdjoint_matId_cp, hX.1], fun w => ?_⟩
  rw [tci_cQuadForm_id_kron, tci_re_finSum]
  have hle := finSum_le_bp (f := fun _ : Fin dM => (0 : R))
    (fun m => hX.2 (fun b => w (encodePair (m, b))))
  rwa [finSum_zero] at hle

theorem tci_isPSD_matCast {m n : Nat} (h : m = n) {A : Mat m m (ComplexPair R)}
    (hA : tci_IsPSD A) : tci_IsPSD (matCast h A) := by
  subst h; exact hA

theorem tci_loewnerLe_refl {n : Nat} (A : Mat n n (ComplexPair R)) : tci_LoewnerLe A A := by
  have h0 : matSub A A = matZero n n := funext (fun i => funext (fun j => sub_self (A i j)))
  unfold tci_LoewnerLe; rw [h0]; exact tci_isPSD_zero n

theorem tci_loewnerLe_trans {n : Nat} {A B C : Mat n n (ComplexPair R)}
    (hAB : tci_LoewnerLe A B) (hBC : tci_LoewnerLe B C) : tci_LoewnerLe A C := by
  have heq : matSub C A = matAdd (matSub C B) (matSub B A) := by
    funext i j; simp only [matSub, matAdd]; poly_ring_r
  unfold tci_LoewnerLe; rw [heq]; exact tci_isPSD_add hBC hAB

theorem tci_loewnerLe_scale_nonneg {n : Nat} {c : R} (hc : le 0 c)
    {A B : Mat n n (ComplexPair R)} (hAB : tci_LoewnerLe A B) :
    tci_LoewnerLe (matScale (ofReal c) A) (matScale (ofReal c) B) := by
  have heq : matSub (matScale (ofReal c) B) (matScale (ofReal c) A) =
      matScale (ofReal c) (matSub B A) := by
    funext i j; simp only [matSub, matScale]; exact (mul_sub _ _ _).symm
  unfold tci_LoewnerLe; rw [heq]; exact tci_isPSD_scale_nonneg hc hAB

theorem tci_loewnerLe_id_kron {dM dB : Nat} {A B : Mat dB dB (ComplexPair R)}
    (hAB : tci_LoewnerLe A B) :
    tci_LoewnerLe (matKron (matId dM) A) (matKron (matId dM) B) := by
  have heq : matSub (matKron (matId dM) B) (matKron (matId dM) A) =
      matKron (matId dM) (matSub B A) := by
    apply mat_prod_ext; intro m1 b1 m2 b2
    simp only [matSub, matKron_encodePair]; exact (mul_sub _ _ _).symm
  unfold tci_LoewnerLe; rw [heq]; exact tci_isPSD_id_kron hAB

theorem tci_loewnerLe_partialTraceSys {dS dC : Nat}
    {A B : Mat (dS * dC) (dS * dC) (ComplexPair R)} (hAB : tci_LoewnerLe A B) :
    tci_LoewnerLe (partialTraceSys A) (partialTraceSys B) := by
  have heq : matSub (partialTraceSys B) (partialTraceSys A) = partialTraceSys (matSub B A) := by
    funext t1 t2; simp only [matSub, partialTraceSys]; exact (finSum_sub _ _).symm
  unfold tci_LoewnerLe; rw [heq]; exact tci_isPSD_partialTraceSys hAB

theorem tci_loewnerLe_kraus {m n r : Nat} (K : Fin r → Mat m n (ComplexPair R))
    {A B : Mat n n (ComplexPair R)} (hAB : tci_LoewnerLe A B) :
    tci_LoewnerLe
      (matFinSum (fun l => matMul (matMul (K l) A) (cAdjoint (K l))))
      (matFinSum (fun l => matMul (matMul (K l) B) (cAdjoint (K l)))) := by
  have heq : matSub (matFinSum (fun l => matMul (matMul (K l) B) (cAdjoint (K l))))
      (matFinSum (fun l => matMul (matMul (K l) A) (cAdjoint (K l)))) =
      matFinSum (fun l => matMul (matMul (K l) (matSub B A)) (cAdjoint (K l))) := by
    funext i j; simp only [matSub, matFinSum]; rw [← finSum_sub]
    exact finSum_congr (fun l => by rw [matMul_sub_right, matMul_sub_left]; rfl)
  unfold tci_LoewnerLe; rw [heq]; exact tci_isPSD_kraus K hAB

/-- Trace monotonicity against any Gram-PSD POVM effect `E = G† G`:
    `A ⪯ B → Re Tr(E A) ≤ Re Tr(E B)`. -/
theorem tci_trace_mul_gram_mono {n : Nat} {E A B : Mat n n (ComplexPair R)}
    (hE : tci_IsGramPSD E) (hAB : tci_LoewnerLe A B) :
    le (matTrace (matMul E A)).re (matTrace (matMul E B)).re := by
  obtain ⟨k, G, rfl⟩ := hE
  rw [le_iff_sub_nonneg_bp, ← sub_re, ← matTrace_sub_bp, ← matMul_sub_right]
  rw [tci_trace_mul_gram_eq_sum_cQuadForm, tci_re_finSum]
  have hle := finSum_le_bp (f := fun _ : Fin k => (0 : R))
    (fun r => hAB.2 (fun j => conj (G r j)))
  rwa [finSum_zero] at hle

/-! #### Real & Complex Cauchy–Schwarz over any `LinearOrderedCommRing R` -/

theorem tci_real_cauchy_schwarz {n : Nat} (a b : Fin n → R) :
    le (finSum (fun i => a i * b i) * finSum (fun i => a i * b i))
      (finSum (fun i => a i * a i) * finSum (fun i => b i * b i)) := by
  rw [le_iff_sub_nonneg_bp]
  apply nonneg_of_two_mul_nonneg
  rw [← lagrange_identity a b]
  have hle := finSum_le_bp (f := fun _ : Fin n => (0 : R)) (fun i => by
    have hinner := finSum_le_bp (f := fun _ : Fin n => (0 : R))
      (fun j => mul_self_nonneg (a i * b j - a j * b i))
    rwa [finSum_zero] at hinner)
  rwa [finSum_zero] at hle

theorem tci_real_sum_sq_le_card {n : Nat} (a : Fin n → R) :
    le (finSum a * finSum a) (natCast n * finSum (fun i => a i * a i)) := by
  have hcs := tci_real_cauchy_schwarz a (fun _ : Fin n => (1 : R))
  rw [finSum_congr (fun i => mul_one (a i)),
      finSum_congr (fun _ => mul_one (1 : R)), finSum_one n,
      mul_comm (finSum fun i => a i * a i)] at hcs
  exact hcs

/-- Complex Cauchy–Schwarz: `|⟨u, v⟩|^2 ≤ ‖u‖^2 · ‖v‖^2` over any `LinearOrderedCommRing R`. -/
theorem tci_complex_cauchy_schwarz {n : Nat} (u v : Fin n → ComplexPair R) :
    le (normSq (cInner u v)) (cNormSq u * cNormSq v) := by
  -- Lagrange identity for complex sequences:
  -- `2 (‖u‖² ‖v‖² - |⟨u, v⟩|²) = ∑_{i, j} |u_i v_j - u_j v_i|² ≥ 0`
  rw [le_iff_sub_nonneg_bp]
  apply nonneg_of_two_mul_nonneg
  have hident : finSum (fun i : Fin n => finSum (fun j : Fin n =>
      normSq (u i * v j - u j * v i))) =
      natCast 2 * (cNormSq u * cNormSq v - normSq (cInner u v)) := by
    have hexp : ∀ i j : Fin n,
        normSq (u i * v j - u j * v i) =
          (normSq (u i) * normSq (v j) + normSq (u j) * normSq (v i)) -
            natCast 2 * ((conj (u i) * v i).re * (conj (u j) * v j).re +
                         (conj (u i) * v i).im * (conj (u j) * v j).im) := by
      intro i j
      simp only [normSq, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
      rw [natCast_two_eq_one_add_one]
      poly_ring_r
    rw [finSum_congr (fun i => finSum_congr (fun j => hexp i j)),
        finSum_congr (fun i => finSum_sub _ _), finSum_sub,
        finSum_congr (fun i => finSum_add _ _), finSum_add]
    have h1 : finSum (fun i => finSum (fun j => normSq (u i) * normSq (v j))) =
        cNormSq u * cNormSq v := by
      unfold cNormSq
      rw [finSum_congr (fun i => finSum_mul_left (normSq (u i)) (fun j => normSq (v j))),
          finSum_mul_right]
    have h2 : finSum (fun i => finSum (fun j => normSq (u j) * normSq (v i))) =
        cNormSq u * cNormSq v := by
      unfold cNormSq
      rw [finSum_comm,
          finSum_congr (fun j => finSum_mul_left (normSq (u j)) (fun i => normSq (v i))),
          finSum_mul_right]
    have h3 : finSum (fun i => finSum (fun j =>
          natCast 2 * ((conj (u i) * v i).re * (conj (u j) * v j).re +
                       (conj (u i) * v i).im * (conj (u j) * v j).im))) =
        natCast 2 * normSq (cInner u v) := by
      rw [finSum_congr (fun i => finSum_mul_left (natCast 2) _), finSum_mul_left]
      congr 1
      rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
      have hre : finSum (fun i => finSum (fun j => (conj (u i) * v i).re * (conj (u j) * v j).re)) =
          (cInner u v).re * (cInner u v).re := by
        unfold cInner; rw [tci_re_finSum]
        rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
      have him : finSum (fun i => finSum (fun j => (conj (u i) * v i).im * (conj (u j) * v j).im)) =
          (cInner u v).im * (cInner u v).im := by
        unfold cInner; rw [tci_im_finSum]
        rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_right]
      rw [hre, him]; rfl
    rw [h1, h2, h3, natCast_two_eq_one_add_one]; poly_ring_r
  rw [← hident]
  have hle := finSum_le_bp (f := fun _ : Fin n => (0 : R)) (fun i => by
    have hinner := finSum_le_bp (f := fun _ : Fin n => (0 : R))
      (fun j => qco_normSq_nonneg (u i * v j - u j * v i))
    rwa [finSum_zero] at hinner)
  rwa [finSum_zero] at hle

end OrderedPSDAndLoewner

/-! #### Walsh–Hadamard Orthogonality over any `CommRingOps R` -/

section WalshOrthogonality

variable {R : Type} [CommRingOps R]

theorem tci_bitVecDot_bsnoc {n : Nat} (x y : Fin n → Bool) (a b : Bool) :
    bitVecDot (bsnoc x a) (bsnoc y b) = xor (bitVecDot x y) (a && b) := by
  unfold bitVecDot
  simp only [finXor]
  congr 1
  · apply finXor_congr; intro i; simp [bsnoc_castSucc]
  · simp [bsnoc_last]

theorem tci_walsh_orthogonality_cube :
    ∀ (n : Nat) (x z : Fin n → Bool),
      cubeSum (fun y : Fin n → Bool =>
        (phaseR (bitVecDot x y) * phaseR (bitVecDot y z) : R)) =
      if x = z then natCast (2 ^ n) else 0
  | 0, x, z => by
      have hxz : x = z := funext (fun k => k.elim0)
      subst hxz
      simp only [cubeSum, ↓reduceIte, Nat.pow_zero, natCast_one]
      have hd : bitVecDot x (fun k : Fin 0 => k.elim0) = false := rfl
      rw [bitVecDot_comm (fun k => k.elim0) x, hd, phaseR_false, one_mul]
  | n + 1, x, z => by
      let x' : Fin n → Bool := fun i => x i.castSucc
      let z' : Fin n → Bool := fun i => z i.castSucc
      have hx : x = bsnoc x' (x (Fin.last n)) := (bsnoc_eta x).symm
      have hz : z = bsnoc z' (z (Fin.last n)) := (bsnoc_eta z).symm
      simp only [cubeSum]
      have hsplit : ∀ b : Bool,
          cubeSum (fun y : Fin n → Bool =>
            (phaseR (bitVecDot x (bsnoc y b)) * phaseR (bitVecDot (bsnoc y b) z) : R)) =
          phaseR (xor (x (Fin.last n) && b) (b && z (Fin.last n))) *
            cubeSum (fun y : Fin n → Bool =>
              (phaseR (bitVecDot x' y) * phaseR (bitVecDot y z') : R)) := by
        intro b
        rw [← cubeSum_mul_left]
        congr 1; funext y
        have hd1 : bitVecDot x (bsnoc y b) = xor (bitVecDot x' y) (x (Fin.last n) && b) := by
          rw [hx, tci_bitVecDot_bsnoc, bsnoc_last]
        have hd2 : bitVecDot (bsnoc y b) z = xor (bitVecDot y z') (b && z (Fin.last n)) := by
          rw [hz, tci_bitVecDot_bsnoc, bsnoc_last]
        rw [hd1, hd2, phaseR_xor, phaseR_xor, phaseR_xor]
        poly_ring_r
      rw [hsplit false, hsplit true, ← right_distrib, tci_walsh_orthogonality_cube n x' z']
      have hf : (phaseR (xor (x (Fin.last n) && false) (false && z (Fin.last n))) : R) = 1 := by
        simp [phaseR_false]
      rw [hf]
      cases hxl : x (Fin.last n) <;> cases hzl : z (Fin.last n)
      · -- false, false
        have ht : (phaseR (xor (false && true) (true && false)) : R) = 1 := rfl
        rw [ht]
        by_cases hpre : x' = z'
        · have heq : x = z := by rw [hx, hz, hpre, hxl, hzl]
          simp only [hpre, heq, ↓reduceIte]
          rw [Nat.pow_succ, natCast_mul, natCast_two_eq_one_add_one, mul_comm]
        · have hne : x ≠ z := fun h => hpre (funext (fun i => congrFun h i.castSucc))
          simp only [hpre, hne, ↓reduceIte, mul_zero]
      · -- false, true
        have ht : (phaseR (xor (false && true) (true && true)) : R) = -1 := rfl
        have hne : x ≠ z := fun h => by
          have hl := congrFun h (Fin.last n); rw [hxl, hzl] at hl; exact Bool.noConfusion hl
        rw [ht, add_neg, zero_mul]
        simp only [hne, ↓reduceIte]
      · -- true, false
        have ht : (phaseR (xor (true && true) (true && false)) : R) = -1 := rfl
        have hne : x ≠ z := fun h => by
          have hl := congrFun h (Fin.last n); rw [hxl, hzl] at hl; exact Bool.noConfusion hl
        rw [ht, add_neg, zero_mul]
        simp only [hne, ↓reduceIte]
      · -- true, true
        have ht : (phaseR (xor (true && true) (true && true)) : R) = 1 := rfl
        rw [ht]
        by_cases hpre : x' = z'
        · have heq : x = z := by rw [hx, hz, hpre, hxl, hzl]
          simp only [hpre, heq, ↓reduceIte]
          rw [Nat.pow_succ, natCast_mul, natCast_two_eq_one_add_one, mul_comm]
        · have hne : x ≠ z := fun h => hpre (funext (fun i => congrFun h i.castSucc))
          simp only [hpre, hne, ↓reduceIte, mul_zero]

theorem tci_walshMat_symm (n : Nat) :
    transpose (walshMat n (R := R)) = walshMat n := by
  funext i j; simp only [transpose, walshMat, bitVecDot_comm]

/-- Exact Walsh–Hadamard orthogonality identity over any `CommRingOps R`:
    `W_n · W_n = 2^n · I_{2^n}`. -/
theorem tci_walshMat_mul_self (n : Nat) :
    matMul (walshMat n (R := R)) (walshMat n (R := R)) =
      matScale (natCast (2 ^ n)) (matId (2 ^ n)) := by
  funext i j
  simp only [matMul, walshMat, matScale, matId]
  rw [← cubeSum_eq_finSum (fun y => (phaseR (bitVecDot (decodeBits i) y) *
        phaseR (bitVecDot y (decodeBits j)) : R))]
  rw [tci_walsh_orthogonality_cube n (decodeBits i) (decodeBits j)]
  by_cases hij : i = j
  · subst hij; simp [mul_one]
  · have hne : decodeBits i ≠ decodeBits j := fun h =>
      hij (by rw [← encodeBits_decodeBits i, ← encodeBits_decodeBits j, h])
    simp [hij, hne, mul_zero]

end WalshOrthogonality

end TciAlgebraPrelims

/-! ### Part 1: `BQSkinCL` — Dephasing as Computational Liberation & Simultaneous Dominance over `CL` and `QCL` -/

section Part1BQSkinCL

/-! #### 1A. Thermal `Z`-Pinching / MASA Superoperator `tci_bulkPinch` -/

section BulkPinch

variable {R : Type} [CommRingOps R]

/-- Thermal `Z`-pinching / MASA projection superoperator on `H_skin ⊗ H_bulk` (`Fin dSkin × Fin dBulk`):
    zeroes all off-diagonal bulk blocks `τ ≠ τ'` while leaving every skin coherence inside each
    classical bulk sector `τ` completely untouched. -/
def tci_bulkPinch {dSkin dBulk : Nat}
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R) :=
  fun r c => if (splitIdx r).2 = (splitIdx c).2 then ρ r c else 0

theorem tci_bulkPinch_encodePair {dSkin dBulk : Nat}
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R))
    (i j : Fin dSkin) (τ1 τ2 : Fin dBulk) :
    tci_bulkPinch ρ (encodePair (i, τ1)) (encodePair (j, τ2)) =
      if τ1 = τ2 then ρ (encodePair (i, τ1)) (encodePair (j, τ2)) else 0 := by
  simp only [tci_bulkPinch, splitIdx_encodePair]

theorem tci_bulkPinch_idempotent {dSkin dBulk : Nat}
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    tci_bulkPinch (tci_bulkPinch ρ) = tci_bulkPinch ρ := by
  funext r c
  simp only [tci_bulkPinch]
  split <;> rfl

theorem tci_bulkPinch_trace_eq {dSkin dBulk : Nat}
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    matTrace (tci_bulkPinch ρ) = matTrace ρ := by
  unfold matTrace tci_bulkPinch
  exact finSum_congr (fun idx => by simp)

/-- Explicit Kraus-CPTP representation of `tci_bulkPinch`:
    `tci_bulkPinch ρ = ∑_{τ : Fin dBulk} (I_skin ⊗ |τ⟩⟨τ|) ρ (I_skin ⊗ |τ⟩⟨τ|)†`. -/
theorem tci_bulkPinch_eq_kraus {dSkin dBulk : Nat}
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    tci_bulkPinch ρ =
      matFinSum (fun τ : Fin dBulk =>
        let P := matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))
        matMul (matMul P ρ) (cAdjoint P)) := by
  apply mat_prod_ext; intro i τ1 j τ2
  rw [tci_bulkPinch_encodePair]
  simp only [matFinSum]
  have hterm : ∀ τ : Fin dBulk,
      matMul (matMul (matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))) ρ)
        (cAdjoint (matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))))
        (encodePair (i, τ1)) (encodePair (j, τ2)) =
      if τ = τ1 ∧ τ = τ2 then ρ (encodePair (i, τ1)) (encodePair (j, τ2)) else 0 := by
    intro τ
    have hP : ∀ (a b : Fin dSkin) (t1 t2 : Fin dBulk),
        matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))
          (encodePair (a, t1)) (encodePair (b, t2)) =
        if a = b ∧ t1 = τ ∧ t2 = τ then 1 else 0 := by
      intro a b t1 t2
      simp only [matKron_encodePair, matId, cProjKetCP, cOuterKetCP, stdKet]
      have hc1 : conj (1 : ComplexPair R) = 1 := by ext <;> simp <;> poly_ring_r
      have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
      by_cases hab : a = b
      · by_cases ht1 : t1 = τ
        · by_cases ht2 : t2 = τ
          · rw [tci_ite_pos hab, tci_ite_pos ht1, tci_ite_pos ht2,
                tci_ite_pos ⟨hab, ht1, ht2⟩, hc1, one_mul, one_mul]
          · rw [tci_ite_pos hab, tci_ite_pos ht1, tci_ite_neg ht2,
                tci_ite_neg (fun h => ht2 h.2.2), hc0, mul_zero, mul_zero]
        · rw [tci_ite_pos hab, tci_ite_neg ht1, zero_mul, mul_zero]
          exact (tci_ite_neg (p := a = b ∧ t1 = τ ∧ t2 = τ) (fun h => ht1 h.2.1)).symm
      · rw [tci_ite_neg hab, zero_mul]
        exact (tci_ite_neg (p := a = b ∧ t1 = τ ∧ t2 = τ) (fun h => hab h.1)).symm
    have hPadj : cAdjoint (matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))) =
        matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R)) := by
      apply mat_prod_ext; intro a t1 b t2
      simp only [cAdjoint, hP]
      by_cases h1 : b = a ∧ t2 = τ ∧ t1 = τ
      · have h2 : a = b ∧ t1 = τ ∧ t2 = τ := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
        rw [tci_ite_pos h1, tci_ite_pos h2]
        ext <;> simp <;> poly_ring_r
      · have h2 : ¬ (a = b ∧ t1 = τ ∧ t2 = τ) := fun h => h1 ⟨h.1.symm, h.2.2, h.2.1⟩
        rw [tci_ite_neg h1, tci_ite_neg h2]
        ext <;> simp <;> poly_ring_r
    rw [hPadj]
    simp only [matMul]
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single j (fun b hne =>
      finSum_eq_zero (fun t2' => by
        rw [hP b j t2' τ2, tci_ite_neg (fun h => hne h.1), mul_zero]))]
    rw [finSum_eq_single τ (fun t2' hne => by
      rw [hP j j t2' τ2, tci_ite_neg (fun h => hne h.2.1), mul_zero])]
    rw [hP j j τ τ2]
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single i (fun a hne =>
      finSum_eq_zero (fun t1' => by
        rw [hP i a τ1 t1', tci_ite_neg (fun h => hne h.1.symm), zero_mul]))]
    rw [finSum_eq_single τ (fun t1' hne => by
      rw [hP i i τ1 t1', tci_ite_neg (fun h => hne h.2.2), zero_mul])]
    rw [hP i i τ1 τ]
    by_cases h1 : τ = τ1
    · by_cases h2 : τ = τ2
      · subst h1 h2
        rw [tci_ite_pos ⟨rfl, rfl, rfl⟩, tci_ite_pos ⟨rfl, rfl, rfl⟩,
            tci_ite_pos ⟨rfl, rfl⟩, one_mul, mul_one]
      · have hL : (if j = j ∧ τ = τ ∧ τ2 = τ then (1 : ComplexPair R) else 0) = 0 :=
          tci_ite_neg (fun h => h2 h.2.2.symm)
        have hR : (if τ = τ1 ∧ τ = τ2 then ρ (encodePair (i, τ1)) (encodePair (j, τ2)) else 0) = 0 :=
          tci_ite_neg (fun h => h2 h.2)
        rw [hL, hR, mul_zero]
    · have hL : (if i = i ∧ τ1 = τ ∧ τ = τ then (1 : ComplexPair R) else 0) = 0 :=
        tci_ite_neg (fun h => h1 h.2.1.symm)
      have hR : (if τ = τ1 ∧ τ = τ2 then ρ (encodePair (i, τ1)) (encodePair (j, τ2)) else 0) = 0 :=
        tci_ite_neg (fun h => h1 h.1)
      rw [hL, hR, zero_mul, zero_mul]
  rw [finSum_congr hterm]
  by_cases h12 : τ1 = τ2
  · subst h12
    simp only [↓reduceIte, and_self]
    exact (finSum_single τ1 _).symm
  · simp only [h12, ↓reduceIte]
    symm
    exact finSum_eq_zero (fun τ => by
      have hn : ¬ (τ = τ1 ∧ τ = τ2) := fun h => h12 (h.1.symm.trans h.2)
      simp only [hn, ↓reduceIte])

/-- Bulk-diagonal classical-quantum state `∑_{τ : Fin dBulk} p_τ · ρ_S(τ) ⊗ |τ⟩⟨τ|`. -/
def tci_bulkDiagState {dSkin dBulk : Nat}
    (p : Fin dBulk → ComplexPair R)
    (ρS : Fin dBulk → Mat dSkin dSkin (ComplexPair R)) :
    Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R) :=
  matFinSum (fun τ : Fin dBulk =>
    matScale (p τ) (matKron (ρS τ) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))))

/-- Every bulk-diagonal state `∑_τ p_τ ρ_S(τ) ⊗ |τ⟩⟨τ|` is an exact fixed point of `tci_bulkPinch`. -/
theorem tci_bulkPinch_preserves_diagonal_states {dSkin dBulk : Nat}
    (p : Fin dBulk → ComplexPair R)
    (ρS : Fin dBulk → Mat dSkin dSkin (ComplexPair R)) :
    tci_bulkPinch (tci_bulkDiagState p ρS) = tci_bulkDiagState p ρS := by
  apply mat_prod_ext; intro i τ1 j τ2
  rw [tci_bulkPinch_encodePair]
  by_cases h12 : τ1 = τ2
  · simp [h12]
  · simp only [h12, ↓reduceIte]
    unfold tci_bulkDiagState matFinSum matScale
    symm
    apply finSum_eq_zero; intro τ
    simp only [matKron_encodePair, cProjKetCP, cOuterKetCP, stdKet]
    by_cases ht1 : τ1 = τ
    · subst ht1
      have ht2 : τ2 ≠ τ1 := Ne.symm h12
      simp only [ht2, ↓reduceIte, show conj (0 : ComplexPair R) = 0 from by ext <;> simp <;> poly_ring_r,
        mul_zero]
    · simp only [ht1, ↓reduceIte, zero_mul, mul_zero]

/-- Exact bulk marginal of any bulk-diagonal state:
    `Tr_skin(∑_τ p_τ ρ_S(τ) ⊗ |τ⟩⟨τ|) = ∑_τ (p_τ · Tr(ρ_S(τ))) |τ⟩⟨τ|`. -/
theorem tci_partialTraceSys_bulkDiagState {dSkin dBulk : Nat}
    (p : Fin dBulk → ComplexPair R)
    (ρS : Fin dBulk → Mat dSkin dSkin (ComplexPair R)) :
    partialTraceSys (tci_bulkDiagState p ρS) =
      matFinSum (fun τ : Fin dBulk =>
        matScale (p τ * matTrace (ρS τ)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))) := by
  funext τ1 τ2
  unfold partialTraceSys tci_bulkDiagState matFinSum matScale matTrace
  rw [finSum_comm]
  apply finSum_congr; intro τ
  simp only [matKron_encodePair]
  rw [finSum_congr (fun i => by
    show p τ * (ρS τ i i * cProjKetCP (stdKet τ) τ1 τ2) =
      (p τ * cProjKetCP (stdKet τ) τ1 τ2) * ρS τ i i
    poly_ring_r), finSum_mul_left]
  poly_ring_r

end BulkPinch

theorem tci_bulkPinch_isPSD {R : Type} [LinearOrderedCommRing R] {dSkin dBulk : Nat}
    {ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)} (hρ : tci_IsPSD ρ) :
    tci_IsPSD (tci_bulkPinch ρ) := by
  rw [tci_bulkPinch_eq_kraus]
  exact tci_isPSD_kraus
    (fun τ : Fin dBulk => matKron (matId dSkin) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R)))
    hρ

/-! #### 1B. Operational Stepwise `BQSkinCL` Machine with Per-Step Bulk Dephasing -/

section StepwiseBQSkinCL

variable {R : Type} [CommRingOps R]

private theorem tci_conj_zero : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r

private theorem tci_conj_one : conj (1 : ComplexPair R) = 1 := by ext <;> simp <;> poly_ring_r

private theorem tci_conj_ite {c : Prop} [Decidable c] (x : ComplexPair R) :
    conj (if c then x else 0) = if c then conj x else 0 := by
  by_cases h : c
  · rw [tci_ite_pos h, tci_ite_pos h]
  · rw [tci_ite_neg h, tci_ite_neg h, tci_conj_zero]

theorem tci_cMatVec_matMul {D : Nat} (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i; unfold cMatVec matMul
  calc finSum (fun j => finSum (fun k => A i k * B k j) * v j)
      = finSum (fun j => finSum (fun k => A i k * (B k j * v j))) :=
        finSum_congr (fun j => by rw [← finSum_mul_right]; exact finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * v j))) := finSum_comm _
    _ = finSum (fun k => A i k * finSum (fun j => B k j * v j)) :=
        finSum_congr (fun k => finSum_mul_left _ _)

theorem tci_cMatVec_matId {D : Nat} (v : Fin D → ComplexPair R) : cMatVec (matId D) v = v := by
  funext i; unfold cMatVec matId
  rw [finSum_eq_single i (fun j hj => by rw [tci_ite_neg (Ne.symm hj), zero_mul])]
  rw [tci_ite_pos rfl, one_mul]

theorem tci_cMatVec_zero {D : Nat} (U : Mat D D (ComplexPair R)) :
    cMatVec U (fun _ => (0 : ComplexPair R)) = fun _ => 0 := by
  funext i; unfold cMatVec; exact finSum_eq_zero (fun j => mul_zero _)

theorem tci_cMatVec_stdKet {D : Nat} (U : Mat D D (ComplexPair R)) (j : Fin D) :
    cMatVec U (stdKet j) = fun i => U i j := by
  funext i; unfold cMatVec stdKet
  rw [finSum_eq_single j (fun k hk => by rw [tci_ite_neg hk, mul_zero]), tci_ite_pos rfl, mul_one]

theorem tci_cProjKetCP_zero {D : Nat} :
    cProjKetCP (fun _ : Fin D => (0 : ComplexPair R)) = fun _ _ => 0 := by
  funext i j; unfold cProjKetCP cOuterKetCP; exact zero_mul _

theorem tci_stdKet_encodePair {dS dC : Nat} (a : Fin dS) (b : Fin dC) :
    (stdKet (encodePair (a, b)) : Fin (dS * dC) → ComplexPair R) = vecKron (stdKet a) (stdKet b) := by
  apply vec_prod_ext; intro i t
  rw [vecKron_encodePair]; unfold stdKet
  by_cases hi : i = a
  · by_cases ht : t = b
    · subst hi ht; rw [tci_ite_pos rfl, tci_ite_pos rfl, tci_ite_pos rfl, one_mul]
    · have hne : encodePair (i, t) ≠ encodePair (a, b) :=
        fun h => ht (congrArg Prod.snd (encodePair_inj h))
      rw [tci_ite_neg hne, tci_ite_neg ht, mul_zero]
  · have hne : encodePair (i, t) ≠ encodePair (a, b) :=
      fun h => hi (congrArg Prod.fst (encodePair_inj h))
    rw [tci_ite_neg hne, tci_ite_neg hi, zero_mul]

theorem tci_matTrace_cProjKetCP_stdKet {D : Nat} (j : Fin D) :
    matTrace (cProjKetCP (stdKet j : Fin D → ComplexPair R)) = 1 := by
  unfold matTrace cProjKetCP cOuterKetCP stdKet
  rw [finSum_eq_single j (fun k hk => by rw [tci_ite_neg hk, zero_mul])]
  rw [tci_ite_pos rfl, tci_conj_one, one_mul]

/-- Halting-flag projector on `H_skin ⊗ H_bulk`: the diagonal `0/1` matrix keeping exactly the
    basis states `|s, τ⟩` whose skin index satisfies `isHalted s = b`. -/
def tci_haltMask {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) (b : Bool) :
    Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R) :=
  fun r c => if r = c ∧ isHalted (splitIdx r).1 = b then 1 else 0

theorem tci_haltMask_cMatVec {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) (b : Bool)
    (v : Fin (dSkin * dBulk) → ComplexPair R) :
    cMatVec (tci_haltMask isHalted b) v =
      fun i => if isHalted (splitIdx i).1 = b then v i else 0 := by
  funext i
  unfold cMatVec tci_haltMask
  rw [finSum_eq_single i (fun j hj => by
    rw [tci_ite_neg (p := i = j ∧ isHalted (splitIdx i).1 = b) (fun h => hj h.1.symm), zero_mul])]
  by_cases h : isHalted (splitIdx i).1 = b
  · rw [tci_ite_pos (p := i = i ∧ isHalted (splitIdx i).1 = b) ⟨rfl, h⟩, tci_ite_pos h, one_mul]
  · rw [tci_ite_neg (p := i = i ∧ isHalted (splitIdx i).1 = b) (fun h' => h h'.2),
      tci_ite_neg h, zero_mul]

theorem tci_haltMask_cAdjoint {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) (b : Bool) :
    cAdjoint (tci_haltMask (dBulk := dBulk) (R := R) isHalted b) = tci_haltMask isHalted b := by
  funext r c
  unfold cAdjoint tci_haltMask
  by_cases hrc : r = c
  · subst hrc
    by_cases h : isHalted (splitIdx r).1 = b
    · rw [tci_ite_pos (p := r = r ∧ isHalted (splitIdx r).1 = b) ⟨rfl, h⟩, tci_conj_one]
    · rw [tci_ite_neg (p := r = r ∧ isHalted (splitIdx r).1 = b) (fun h' => h h'.2), tci_conj_zero]
  · rw [tci_ite_neg (p := c = r ∧ isHalted (splitIdx c).1 = b) (fun h' => hrc h'.1.symm),
      tci_ite_neg (p := r = c ∧ isHalted (splitIdx r).1 = b) (fun h' => hrc h'.1), tci_conj_zero]

theorem tci_haltMask_mul_self {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) (b : Bool) :
    matMul (tci_haltMask (dBulk := dBulk) (R := R) isHalted b) (tci_haltMask isHalted b) =
      tci_haltMask isHalted b := by
  funext r c
  have hcol := congrFun (tci_haltMask_cMatVec (dBulk := dBulk) (R := R) isHalted b
    (fun i => tci_haltMask isHalted b i c)) r
  unfold cMatVec at hcol
  unfold matMul
  rw [hcol]
  unfold tci_haltMask
  by_cases h : isHalted (splitIdx r).1 = b
  · rw [tci_ite_pos h]
  · rw [tci_ite_neg h, tci_ite_neg (p := r = c ∧ isHalted (splitIdx r).1 = b) (fun h' => h h'.2)]

theorem tci_haltMask_add {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) :
    matAdd (tci_haltMask (dBulk := dBulk) (R := R) isHalted true) (tci_haltMask isHalted false) =
      matId (dSkin * dBulk) := by
  funext r c
  unfold matAdd tci_haltMask matId
  by_cases hrc : r = c
  · subst hrc
    cases h : isHalted (splitIdx r).1
    · rw [tci_ite_neg (p := r = r ∧ false = true) (fun h' => Bool.noConfusion h'.2),
        tci_ite_pos (p := r = r ∧ false = false) ⟨rfl, rfl⟩, tci_ite_pos rfl, zero_add]
    · rw [tci_ite_pos (p := r = r ∧ true = true) ⟨rfl, rfl⟩,
        tci_ite_neg (p := r = r ∧ true = false) (fun h' => Bool.noConfusion h'.2),
        tci_ite_pos rfl, add_zero]
  · rw [tci_ite_neg (p := r = c ∧ isHalted (splitIdx r).1 = true) (fun h' => hrc h'.1),
      tci_ite_neg (p := r = c ∧ isHalted (splitIdx r).1 = false) (fun h' => hrc h'.1),
      tci_ite_neg hrc, zero_add]

theorem tci_haltMask_vecKron {dSkin dBulk : Nat} (isHalted : Fin dSkin → Bool) (b : Bool)
    (ψ : Fin dSkin → ComplexPair R) (τ : Fin dBulk) :
    cMatVec (tci_haltMask isHalted b) (vecKron ψ (stdKet τ)) =
      vecKron (fun s => if isHalted s = b then ψ s else 0) (stdKet τ) := by
  rw [tci_haltMask_cMatVec]
  funext i
  unfold vecKron
  dsimp only
  by_cases h : isHalted (splitIdx i).1 = b
  · rw [tci_ite_pos h, tci_ite_pos h]
  · rw [tci_ite_neg h, tci_ite_neg h, zero_mul]

theorem tci_bulkPinch_proj_vecKron_stdKet {dSkin dBulk : Nat}
    (ψ : Fin dSkin → ComplexPair R) (τ : Fin dBulk) :
    tci_bulkPinch (cProjKetCP (vecKron ψ (stdKet τ))) = cProjKetCP (vecKron ψ (stdKet τ)) := by
  apply mat_prod_ext; intro i t1 j t2
  rw [tci_bulkPinch_encodePair]
  by_cases h12 : t1 = t2
  · rw [tci_ite_pos h12]
  · rw [tci_ite_neg h12]
    unfold cProjKetCP cOuterKetCP
    rw [vecKron_encodePair, vecKron_encodePair]
    unfold stdKet
    by_cases h1 : t1 = τ
    · have h2 : t2 ≠ τ := fun h => h12 (h1.trans h.symm)
      rw [tci_ite_neg h2, mul_zero, tci_conj_zero, mul_zero]
    · rw [tci_ite_neg h1, mul_zero, zero_mul]

/-- Operational stepwise `BQSkinCL` machine on `H_skin ⊗ H_bulk`: one fixed global unitary
    `stepU`, a skin halting flag `isHalted`, and a skin acceptance flag `accepts`.

    One global step (`stepCPTP`) measures the skin halting flag: branches whose flag is set are left
    untouched, all other branches are advanced by `stepU`, and the bulk register is then
    `Z`-dephased by `tci_bulkPinch`. The halting flag is measured instead of being encoded as a fixed
    subspace of `stepU`, because a unitary fixing every halted basis state leaves the non-halted
    subspace invariant, so no branch could ever halt (`tci_unitary_halt_fixing_blocks_halting`). -/
structure TciStepwiseBQSkinCLMachine (dSkin dBulk : Nat) (R : Type) [CommRingOps R] where
  stepU : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)
  stepU_unitary : IsUnitaryMat stepU
  isHalted : Fin dSkin → Bool
  accepts : Fin dSkin → Bool

namespace TciStepwiseBQSkinCLMachine

variable {dSkin dBulk : Nat}

/-- One operational global step: halting-flag measurement with Kraus operators
    `{Π_halt, stepU · Π_run}`, followed by per-step bulk `Z`-dephasing. -/
def stepCPTP (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R) :=
  tci_bulkPinch (matAdd
    (matMul (matMul (tci_haltMask M.isHalted true) ρ) (cAdjoint (tci_haltMask M.isHalted true)))
    (matMul (matMul (matMul M.stepU (tci_haltMask M.isHalted false)) ρ)
      (cAdjoint (matMul M.stepU (tci_haltMask M.isHalted false)))))

/-- Fixed-horizon execution: `T` uniform applications of `stepCPTP` (the horizon does not depend
    on the bulk configuration). -/
def runCPTP (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) :
    Nat → Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R) →
      Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)
  | 0, ρ => ρ
  | t + 1, ρ => M.stepCPTP (M.runCPTP t ρ)

/-- Probability mass on halted skin configurations. -/
def haltMass (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) : ComplexPair R :=
  finSum (fun i : Fin (dSkin * dBulk) => if M.isHalted (splitIdx i).1 then ρ i i else 0)

/-- Probability mass on halted and accepting skin configurations. -/
def acceptMass (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) : ComplexPair R :=
  finSum (fun i : Fin (dSkin * dBulk) =>
    if (M.isHalted (splitIdx i).1 && M.accepts (splitIdx i).1) then ρ i i else 0)

theorem stepCPTP_cProjKetCP (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (v : Fin (dSkin * dBulk) → ComplexPair R) :
    M.stepCPTP (cProjKetCP v) =
      tci_bulkPinch (matAdd (cProjKetCP (cMatVec (tci_haltMask M.isHalted true) v))
        (cProjKetCP (cMatVec M.stepU (cMatVec (tci_haltMask M.isHalted false) v)))) := by
  unfold stepCPTP
  rw [cConj_cProjKetCP, cConj_cProjKetCP, tci_cMatVec_matMul]

/-- Running branches advance by `stepU`: if the skin vector `ψ` carries no halted amplitude and
    `stepU (ψ ⊗ |τ⟩) = ψ' ⊗ |τ'⟩`, one operational step maps `|ψ⟩⟨ψ| ⊗ |τ⟩⟨τ|` to
    `|ψ'⟩⟨ψ'| ⊗ |τ'⟩⟨τ'|`. -/
theorem stepCPTP_running (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ψ ψ' : Fin dSkin → ComplexPair R) (τ τ' : Fin dBulk)
    (hRun : ∀ s, M.isHalted s = true → ψ s = 0)
    (hU : cMatVec M.stepU (vecKron ψ (stdKet τ)) = vecKron ψ' (stdKet τ')) :
    M.stepCPTP (cProjKetCP (vecKron ψ (stdKet τ))) = cProjKetCP (vecKron ψ' (stdKet τ')) := by
  rw [stepCPTP_cProjKetCP, tci_haltMask_vecKron, tci_haltMask_vecKron]
  have h1 : (fun s => if M.isHalted s = true then ψ s else 0) = fun _ => 0 := by
    funext s
    by_cases h : M.isHalted s = true
    · rw [tci_ite_pos h, hRun s h]
    · rw [tci_ite_neg h]
  have h2 : (fun s => if M.isHalted s = false then ψ s else 0) = ψ := by
    funext s
    cases h : M.isHalted s
    · rw [tci_ite_pos rfl]
    · rw [tci_ite_neg (Bool.noConfusion), hRun s h]
  have hz : vecKron (fun _ : Fin dSkin => (0 : ComplexPair R)) (stdKet τ) = fun _ => 0 := by
    funext i; unfold vecKron; exact zero_mul _
  rw [h1, h2, hU, hz, tci_cProjKetCP_zero]
  have hadd : matAdd (fun _ _ => (0 : ComplexPair R)) (cProjKetCP (vecKron ψ' (stdKet τ'))) =
      cProjKetCP (vecKron ψ' (stdKet τ')) := by
    funext r c; unfold matAdd; exact zero_add _
  rw [hadd, tci_bulkPinch_proj_vecKron_stdKet]

/-- Halting idempotence of the operational step: a product state whose skin vector is supported on
    halted configurations is an exact fixed point of `stepCPTP`. -/
theorem stepCPTP_halted (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ψ : Fin dSkin → ComplexPair R) (τ : Fin dBulk)
    (hHalt : ∀ s, M.isHalted s = false → ψ s = 0) :
    M.stepCPTP (cProjKetCP (vecKron ψ (stdKet τ))) = cProjKetCP (vecKron ψ (stdKet τ)) := by
  rw [stepCPTP_cProjKetCP, tci_haltMask_vecKron, tci_haltMask_vecKron]
  have h1 : (fun s => if M.isHalted s = true then ψ s else 0) = ψ := by
    funext s
    cases h : M.isHalted s
    · rw [tci_ite_neg (Bool.noConfusion), hHalt s h]
    · rw [tci_ite_pos rfl]
  have h2 : (fun s => if M.isHalted s = false then ψ s else 0) = fun _ => 0 := by
    funext s
    by_cases h : M.isHalted s = false
    · rw [tci_ite_pos h, hHalt s h]
    · rw [tci_ite_neg h]
  have hz : vecKron (fun _ : Fin dSkin => (0 : ComplexPair R)) (stdKet τ) = fun _ => 0 := by
    funext i; unfold vecKron; exact zero_mul _
  rw [h1, h2, hz, tci_cMatVec_zero, tci_cProjKetCP_zero]
  have hadd : matAdd (cProjKetCP (vecKron ψ (stdKet τ))) (fun _ _ => (0 : ComplexPair R)) =
      cProjKetCP (vecKron ψ (stdKet τ)) := by
    funext r c; unfold matAdd; exact add_zero _
  rw [hadd, tci_bulkPinch_proj_vecKron_stdKet]

/-- `stepCPTP` is trace preserving: `Π_halt† Π_halt + (stepU Π_run)† (stepU Π_run) = I`. -/
theorem stepCPTP_trace (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    matTrace (M.stepCPTP ρ) = matTrace ρ := by
  unfold stepCPTP
  rw [tci_bulkPinch_trace_eq]
  have hsand : ∀ A : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R),
      matTrace (matMul (matMul A ρ) (cAdjoint A)) = matTrace (matMul (matMul (cAdjoint A) A) ρ) := by
    intro A
    rw [matTrace_mul_comm, ← matMul_assoc]
  have hTrAdd : ∀ X Y : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R),
      matTrace (matAdd X Y) = matTrace X + matTrace Y := by
    intro X Y; unfold matTrace matAdd; exact finSum_add _ _
  rw [hTrAdd, hsand, hsand]
  have hK : matMul (cAdjoint (matMul M.stepU (tci_haltMask M.isHalted false)))
      (matMul M.stepU (tci_haltMask M.isHalted false)) = tci_haltMask M.isHalted false := by
    rw [cAdjoint_matMul_cp, matMul_assoc, ← matMul_assoc (cAdjoint M.stepU), M.stepU_unitary.1,
      matMul_id_left, tci_haltMask_cAdjoint, tci_haltMask_mul_self]
  rw [hK, tci_haltMask_cAdjoint, tci_haltMask_mul_self, ← hTrAdd, ← matMul_add_left,
    tci_haltMask_add, matMul_id_left]

theorem runCPTP_trace (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) :
    ∀ (t : Nat) (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)),
      matTrace (M.runCPTP t ρ) = matTrace ρ
  | 0, _ => rfl
  | t + 1, ρ => by
      show matTrace (M.stepCPTP (M.runCPTP t ρ)) = matTrace ρ
      rw [stepCPTP_trace, runCPTP_trace M t ρ]

theorem stepCPTP_mixture (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) {k : Nat}
    (p : Fin k → ComplexPair R) (X : Fin k → Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    M.stepCPTP (matFinSum (fun l => matScale (p l) (X l))) =
      matFinSum (fun l => matScale (p l) (M.stepCPTP (X l))) := by
  have hsand : ∀ A : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R),
      matMul (matMul A (matFinSum (fun l => matScale (p l) (X l)))) (cAdjoint A) =
        matFinSum (fun l => matScale (p l) (matMul (matMul A (X l)) (cAdjoint A))) := by
    intro A
    rw [matMul_matFinSum_right, matMul_matFinSum_left]
    funext r c; unfold matFinSum
    exact finSum_congr (fun l => by dsimp only; rw [matMul_scale_right, matMul_scale_left])
  unfold stepCPTP
  rw [hsand, hsand]
  funext r c
  unfold tci_bulkPinch matAdd matFinSum matScale
  by_cases h : (splitIdx r).2 = (splitIdx c).2
  · rw [tci_ite_pos h, ← finSum_add]
    exact finSum_congr (fun l => by dsimp only; rw [tci_ite_pos h]; poly_ring_r)
  · rw [tci_ite_neg h]
    exact (finSum_eq_zero (fun l => by dsimp only; rw [tci_ite_neg h, mul_zero])).symm

theorem runCPTP_mixture (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) {k : Nat}
    (p : Fin k → ComplexPair R) (X : Fin k → Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    ∀ t : Nat, M.runCPTP t (matFinSum (fun l => matScale (p l) (X l))) =
      matFinSum (fun l => matScale (p l) (M.runCPTP t (X l)))
  | 0 => rfl
  | t + 1 => by
      show M.stepCPTP (M.runCPTP t _) = _
      rw [runCPTP_mixture M p X t, stepCPTP_mixture]
      rfl

theorem runCPTP_add (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) (a : Nat)
    (ρ : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) :
    ∀ k : Nat, M.runCPTP (a + k) ρ = M.runCPTP k (M.runCPTP a ρ)
  | 0 => rfl
  | k + 1 => by
      show M.stepCPTP (M.runCPTP (a + k) ρ) = M.stepCPTP (M.runCPTP k (M.runCPTP a ρ))
      rw [runCPTP_add M a ρ k]

theorem runCPTP_fixed (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (X : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) (hX : M.stepCPTP X = X) :
    ∀ k : Nat, M.runCPTP k X = X
  | 0 => rfl
  | k + 1 => by
      show M.stepCPTP (M.runCPTP k X) = X
      rw [runCPTP_fixed M X hX k, hX]

theorem haltMass_of_halted (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ψ : Fin dSkin → ComplexPair R) (τ : Fin dBulk)
    (hHalt : ∀ s, M.isHalted s = false → ψ s = 0) :
    M.haltMass (cProjKetCP (vecKron ψ (stdKet τ))) = matTrace (cProjKetCP (vecKron ψ (stdKet τ))) := by
  unfold haltMass matTrace
  apply finSum_congr; intro i
  cases h : M.isHalted (splitIdx i).1
  · show (0 : ComplexPair R) = _
    unfold cProjKetCP cOuterKetCP vecKron
    rw [hHalt _ h, zero_mul, zero_mul]
  · rfl

theorem haltMass_of_running (M : TciStepwiseBQSkinCLMachine dSkin dBulk R)
    (ψ : Fin dSkin → ComplexPair R) (τ : Fin dBulk)
    (hRun : ∀ s, M.isHalted s = true → ψ s = 0) :
    M.haltMass (cProjKetCP (vecKron ψ (stdKet τ))) = 0 := by
  unfold haltMass
  apply finSum_eq_zero; intro i
  cases h : M.isHalted (splitIdx i).1
  · rfl
  · show cProjKetCP _ i i = 0
    unfold cProjKetCP cOuterKetCP vecKron
    rw [hRun _ h, zero_mul, zero_mul]

end TciStepwiseBQSkinCLMachine

/-- A unitary that fixes every halted basis state `|s, τ⟩` maps every vector with no halted
    amplitude to a vector with no halted amplitude. Hence halting cannot be modelled by a purely
    unitary step that freezes halted branches; `TciStepwiseBQSkinCLMachine.stepCPTP` measures the
    halting flag instead. -/
theorem tci_unitary_halt_fixing_blocks_halting {dSkin dBulk : Nat}
    (U : Mat (dSkin * dBulk) (dSkin * dBulk) (ComplexPair R)) (hU : IsUnitaryMat U)
    (isHalted : Fin dSkin → Bool)
    (hFix : ∀ s τ, isHalted s = true →
      cMatVec U (stdKet (encodePair (s, τ))) = stdKet (encodePair (s, τ)))
    (v : Fin (dSkin * dBulk) → ComplexPair R)
    (hv : ∀ s τ, isHalted s = true → v (encodePair (s, τ)) = 0) :
    ∀ s τ, isHalted s = true → cMatVec U v (encodePair (s, τ)) = 0 := by
  intro s τ hs
  let e : Fin (dSkin * dBulk) := encodePair (s, τ)
  -- Row `e` of `U` is the standard basis row: `U e j = conj (U† e j)` and `U† |e⟩ = |e⟩`.
  have hAdjFix : ∀ j, cAdjoint U j e = stdKet e j := by
    intro j
    have h1 : cMatVec (cAdjoint U) (cMatVec U (stdKet e)) = stdKet e := by
      rw [← tci_cMatVec_matMul, hU.1, tci_cMatVec_matId]
    rw [hFix s τ hs, tci_cMatVec_stdKet] at h1
    exact congrFun h1 j
  have hRow : ∀ j, U e j = if j = e then 1 else 0 := by
    intro j
    have h := hAdjFix j
    unfold cAdjoint at h
    rw [← conj_conj (U e j), h]
    unfold stdKet
    by_cases hj : j = e
    · rw [tci_ite_pos hj, tci_conj_one]
    · rw [tci_ite_neg hj, tci_conj_zero]
  show finSum (fun j => U e j * v j) = 0
  rw [finSum_eq_single e (fun j hj => by rw [hRow j, tci_ite_neg hj, zero_mul]),
    hRow e, tci_ite_pos rfl, one_mul]
  exact hv s τ hs

/-- **Uniform-horizon restoration for the operational stepwise `BQSkinCL` machine
    (`tci_stepwise_bqskincl_uniform_horizon_restores`)**.
    Suppose that for every classical bulk configuration `τ`, running the machine from
    `|s0⟩⟨s0| ⊗ |τ⟩⟨τ|` for a branch-dependent number of steps `T_branch τ ≤ T_max` reaches a
    product state `|ψ_τ⟩⟨ψ_τ| ⊗ |τ⟩⟨τ|` whose skin vector is supported on halted configurations
    accepting with answer `ans`. Then at the single uniform horizon `T_max`, for every bulk-diagonal
    initial state `ρ0 = ∑_τ p_τ |s0⟩⟨s0| ⊗ |τ⟩⟨τ|`:
    the final state is `∑_τ p_τ |ψ_τ⟩⟨ψ_τ| ⊗ |τ⟩⟨τ|`, it is bulk-diagonal, its bulk marginal equals
    the initial bulk marginal `∑_τ p_τ |τ⟩⟨τ|`, all trace lies on halted configurations, and the
    accepting mass is the full trace when `ans = true` and `0` when `ans = false`. -/
theorem tci_stepwise_bqskincl_uniform_horizon_restores {dSkin dBulk : Nat}
    (M : TciStepwiseBQSkinCLMachine dSkin dBulk R) (s0 : Fin dSkin)
    (ψHalt : Fin dBulk → Fin dSkin → ComplexPair R) (T_branch : Fin dBulk → Nat)
    (T_max : Nat) (ans : Bool)
    (hT : ∀ τ, T_branch τ ≤ T_max)
    (hReach : ∀ τ : Fin dBulk,
      M.runCPTP (T_branch τ)
          (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))) =
        matKron (cProjKetCP (ψHalt τ)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R)))
    (hHalted : ∀ τ s, M.isHalted s = false → ψHalt τ s = 0)
    (hAns : ∀ τ s, M.accepts s = !ans → ψHalt τ s = 0)
    (p : Fin dBulk → ComplexPair R) :
    let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0 : Fin dSkin → ComplexPair R))
    let ρT := M.runCPTP T_max ρ0
    ρT = tci_bulkDiagState p (fun τ => cProjKetCP (ψHalt τ)) ∧
    tci_bulkPinch ρT = ρT ∧
    partialTraceSys ρT = partialTraceSys ρ0 ∧
    M.haltMass ρT = matTrace ρ0 ∧
    M.acceptMass ρT = (if ans then matTrace ρ0 else 0) := by
  intro ρ0 ρT
  -- Each branch stays frozen from its own halting time up to the uniform horizon.
  have hBranch : ∀ τ : Fin dBulk,
      M.runCPTP T_max
          (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))) =
        matKron (cProjKetCP (ψHalt τ)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R)) := by
    intro τ
    have hsplit : T_branch τ + (T_max - T_branch τ) = T_max := Nat.add_sub_cancel' (hT τ)
    rw [← hsplit, TciStepwiseBQSkinCLMachine.runCPTP_add, hReach τ]
    apply TciStepwiseBQSkinCLMachine.runCPTP_fixed
    rw [matKron_cProjKetCP]
    exact TciStepwiseBQSkinCLMachine.stepCPTP_halted M (ψHalt τ) τ (hHalted τ)
  have hFinal : ρT = tci_bulkDiagState p (fun τ => cProjKetCP (ψHalt τ)) := by
    show M.runCPTP T_max (matFinSum (fun τ => matScale (p τ)
        (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ : Fin dBulk → ComplexPair R))))) = _
    rw [TciStepwiseBQSkinCLMachine.runCPTP_mixture]
    unfold tci_bulkDiagState
    funext r c; unfold matFinSum
    exact finSum_congr (fun τ => by dsimp only; rw [hBranch τ])
  -- Each halted skin vector has unit norm, by trace preservation.
  have hNorm : ∀ τ, matTrace (cProjKetCP (ψHalt τ)) = 1 := by
    intro τ
    have h := congrArg matTrace (hReach τ)
    rw [TciStepwiseBQSkinCLMachine.runCPTP_trace, matTrace_matKron, matTrace_matKron,
      tci_matTrace_cProjKetCP_stdKet, tci_matTrace_cProjKetCP_stdKet, mul_one, mul_one] at h
    exact h.symm
  have hTr : matTrace ρT = matTrace ρ0 := TciStepwiseBQSkinCLMachine.runCPTP_trace M T_max ρ0
  -- Diagonal entries of the final state vanish wherever the halted skin vector vanishes.
  have hDiag : ∀ (s : Fin dSkin) (t : Fin dBulk), ψHalt t s = 0 →
      ρT (encodePair (s, t)) (encodePair (s, t)) = 0 := by
    intro s t h0
    rw [hFinal]
    unfold tci_bulkDiagState matFinSum matScale
    apply finSum_eq_zero; intro τ
    dsimp only
    rw [matKron_encodePair]
    unfold cProjKetCP cOuterKetCP stdKet
    by_cases ht : t = τ
    · subst ht; rw [h0, zero_mul, zero_mul, mul_zero]
    · rw [tci_ite_neg ht, zero_mul, mul_zero, mul_zero]
  have hTrDouble : matTrace ρT =
      finSum (fun s : Fin dSkin => finSum (fun t : Fin dBulk =>
        ρT (encodePair (s, t)) (encodePair (s, t)))) := by
    unfold matTrace; rw [finSum_prod_encodePair]
  refine ⟨hFinal, by rw [hFinal]; exact tci_bulkPinch_preserves_diagonal_states _ _, ?_, ?_, ?_⟩
  · rw [hFinal, tci_partialTraceSys_bulkDiagState, tci_partialTraceSys_bulkDiagState]
    funext τ1 τ2; unfold matFinSum
    exact finSum_congr (fun τ => by dsimp only; rw [hNorm τ, tci_matTrace_cProjKetCP_stdKet])
  · rw [← hTr, hTrDouble]
    unfold TciStepwiseBQSkinCLMachine.haltMass
    rw [finSum_prod_encodePair]
    apply finSum_congr; intro s; apply finSum_congr; intro t
    rw [splitIdx_encodePair]
    cases h : M.isHalted s
    · rw [hDiag s t (hHalted t s h)]; rfl
    · rfl
  · unfold TciStepwiseBQSkinCLMachine.acceptMass
    rw [finSum_prod_encodePair]
    cases ans
    · show _ = (0 : ComplexPair R)
      apply finSum_eq_zero; intro s; apply finSum_eq_zero; intro t
      rw [splitIdx_encodePair]
      cases hh : M.isHalted s
      · rfl
      · cases ha : M.accepts s
        · rfl
        · exact hDiag s t (hAns t s ha)
    · show _ = matTrace ρ0
      rw [← hTr, hTrDouble]
      apply finSum_congr; intro s; apply finSum_congr; intro t
      rw [splitIdx_encodePair]
      cases hh : M.isHalted s
      · rw [hDiag s t (hHalted t s hh)]; rfl
      · cases ha : M.accepts s
        · rw [hDiag s t (hAns t s ha)]; rfl
        · rfl

/-! #### 1C. Clocked Skin Controllers: Reversible Variable-Time Query Schedules -/

/-- Bulk-controlled permutation unitary on `H_A ⊗ H_B`:
    `|a, b⟩ ↦ (V_b |a⟩) ⊗ |g b⟩` for a bijection `g` of the control register. -/
def tci_permCtrl {dA dB : Nat} (g : Fin dB → Fin dB) (V : Fin dB → Mat dA dA (ComplexPair R)) :
    Mat (dA * dB) (dA * dB) (ComplexPair R) :=
  fun r c => if (splitIdx r).2 = g (splitIdx c).2 then V (splitIdx c).2 (splitIdx r).1 (splitIdx c).1 else 0

theorem tci_permCtrl_encodePair {dA dB : Nat} (g : Fin dB → Fin dB)
    (V : Fin dB → Mat dA dA (ComplexPair R)) (a1 a2 : Fin dA) (b1 b2 : Fin dB) :
    tci_permCtrl g V (encodePair (a1, b1)) (encodePair (a2, b2)) =
      if b1 = g b2 then V b2 a1 a2 else 0 := by
  simp only [tci_permCtrl, splitIdx_encodePair]

theorem tci_permCtrl_cMatVec {dA dB : Nat} (g : Fin dB → Fin dB)
    (V : Fin dB → Mat dA dA (ComplexPair R)) (ψ : Fin dA → ComplexPair R) (b : Fin dB) :
    cMatVec (tci_permCtrl g V) (vecKron ψ (stdKet b)) =
      vecKron (cMatVec (V b) ψ) (stdKet (g b)) := by
  apply vec_prod_ext; intro a1 b1
  unfold cMatVec
  rw [finSum_prod_encodePair, vecKron_encodePair]
  simp only [tci_permCtrl_encodePair, vecKron_encodePair]
  rw [finSum_congr (fun a2 => finSum_eq_single b (fun b2 hb2 => by
    unfold stdKet; rw [tci_ite_neg hb2, mul_zero, mul_zero]))]
  unfold stdKet
  by_cases h : b1 = g b
  · rw [tci_ite_pos h, mul_one]
    exact finSum_congr (fun a2 => by rw [tci_ite_pos h, tci_ite_pos rfl, mul_one])
  · rw [tci_ite_neg h, mul_zero]
    exact finSum_eq_zero (fun a2 => by rw [tci_ite_neg h, zero_mul])

theorem tci_permCtrl_unitary {dA dB : Nat} (g ginv : Fin dB → Fin dB)
    (hgl : ∀ b, ginv (g b) = b) (hgr : ∀ b, g (ginv b) = b)
    (V : Fin dB → Mat dA dA (ComplexPair R)) (hV : ∀ b, IsUnitaryMat (V b)) :
    IsUnitaryMat (tci_permCtrl g V) := by
  have hginj : ∀ b1 b2, g b1 = g b2 → b1 = b2 := fun b1 b2 h => by rw [← hgl b1, h, hgl]
  have hId : ∀ (a1 a2 : Fin dA) (b1 b2 : Fin dB),
      (matId (dA * dB) : Mat (dA * dB) (dA * dB) (ComplexPair R)) (encodePair (a1, b1)) (encodePair (a2, b2)) =
        if b1 = b2 then (matId dA : Mat dA dA (ComplexPair R)) a1 a2 else 0 := by
    intro a1 a2 b1 b2
    unfold matId
    by_cases hb : b1 = b2
    · subst hb; rw [tci_ite_pos rfl]
      by_cases ha : a1 = a2
      · subst ha; rw [tci_ite_pos rfl, tci_ite_pos rfl]
      · have hne : encodePair (a1, b1) ≠ encodePair (a2, b1) :=
          fun h => ha (congrArg Prod.fst (encodePair_inj h))
        rw [tci_ite_neg hne, tci_ite_neg ha]
    · have hne : encodePair (a1, b1) ≠ encodePair (a2, b2) :=
        fun h => hb (congrArg Prod.snd (encodePair_inj h))
      rw [tci_ite_neg hne, tci_ite_neg hb]
  constructor
  · apply mat_prod_ext; intro a1 b1 a2 b2
    rw [hId]
    unfold matMul cAdjoint
    rw [finSum_prod_encodePair]
    simp only [tci_permCtrl_encodePair]
    rw [finSum_congr (fun a => finSum_eq_single (g b1) (fun b hb => by
      rw [tci_ite_neg hb, tci_conj_zero, zero_mul]))]
    by_cases hb : b1 = b2
    · subst hb
      rw [tci_ite_pos rfl, ← (hV b1).1]
      unfold matMul cAdjoint
      exact finSum_congr (fun a => by rw [tci_ite_pos rfl, tci_ite_pos rfl])
    · have hg : g b1 ≠ g b2 := fun h => hb (hginj _ _ h)
      rw [tci_ite_neg hb]
      exact finSum_eq_zero (fun a => by rw [tci_ite_neg hg, mul_zero])
  · apply mat_prod_ext; intro a1 b1 a2 b2
    rw [hId]
    unfold matMul cAdjoint
    rw [finSum_prod_encodePair]
    simp only [tci_permCtrl_encodePair]
    rw [finSum_congr (fun a => finSum_eq_single (ginv b1) (fun b hb => by
      have hne : b1 ≠ g b := fun h => hb (by rw [h, hgl])
      rw [tci_ite_neg hne, zero_mul]))]
    by_cases hb : b1 = b2
    · subst hb
      rw [tci_ite_pos rfl, ← (hV (ginv b1)).2]
      unfold matMul cAdjoint
      exact finSum_congr (fun a => by rw [hgr, tci_ite_pos rfl, tci_ite_pos rfl])
    · rw [tci_ite_neg hb]
      exact finSum_eq_zero (fun a => by
        rw [hgr, tci_ite_neg (Ne.symm hb), tci_conj_zero, mul_zero])

/-- Cyclic clock successor and predecessor on `Fin K`. -/
def tci_clkSucc {K : Nat} (k : Fin K) : Fin K :=
  if h : k.val + 1 < K then ⟨k.val + 1, h⟩ else ⟨0, by have := k.isLt; omega⟩

def tci_clkPred {K : Nat} (k : Fin K) : Fin K :=
  if h : k.val = 0 then ⟨K - 1, by have := k.isLt; omega⟩ else ⟨k.val - 1, by have := k.isLt; omega⟩

theorem tci_clkPred_succ {K : Nat} (k : Fin K) : tci_clkPred (tci_clkSucc k) = k := by
  have hk := k.isLt
  by_cases h : k.val + 1 < K
  · have hs : tci_clkSucc k = ⟨k.val + 1, h⟩ := by simp only [tci_clkSucc, h, ↓reduceDIte]
    have hne : (⟨k.val + 1, h⟩ : Fin K).val ≠ 0 := Nat.succ_ne_zero _
    rw [hs]; simp only [tci_clkPred, hne, ↓reduceDIte]; exact Fin.ext (by simp)
  · have hs : tci_clkSucc k = ⟨0, by omega⟩ := by simp only [tci_clkSucc, h, ↓reduceDIte]
    rw [hs]; simp only [tci_clkPred, ↓reduceDIte]; exact Fin.ext (by simp; omega)

theorem tci_clkSucc_pred {K : Nat} (k : Fin K) : tci_clkSucc (tci_clkPred k) = k := by
  have hk := k.isLt
  by_cases h : k.val = 0
  · have hs : tci_clkPred k = ⟨K - 1, by omega⟩ := by simp only [tci_clkPred, h, ↓reduceDIte]
    have hlt : ¬ ((⟨K - 1, by omega⟩ : Fin K).val + 1 < K) := by simp; omega
    rw [hs]; simp only [tci_clkSucc, hlt, ↓reduceDIte]; exact Fin.ext (by simp; omega)
  · have hs : tci_clkPred k = ⟨k.val - 1, by omega⟩ := by simp only [tci_clkPred, h, ↓reduceDIte]
    have hlt : (⟨k.val - 1, by omega⟩ : Fin K).val + 1 < K := by simp; omega
    rw [hs]; simp only [tci_clkSucc, hlt, ↓reduceDIte]; exact Fin.ext (by simp; omega)

theorem tci_clkSucc_of_lt {K : Nat} (t : Nat) (ht : t < K) (ht1 : t + 1 < K) :
    tci_clkSucc (⟨t, ht⟩ : Fin K) = ⟨t + 1, ht1⟩ := by
  simp only [tci_clkSucc, ht1, ↓reduceDIte]

/-- Status register code: `0` running, `1` halted with answer `false`, `2` halted with answer `true`. -/
def tci_statusCode : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

/-- Reversible controller step on `clock ⊗ status`: advance the clock and add the query result
    code at the current clock value to the status register (mod `3`). -/
def tci_ctrlStep {K : Nat} (q : Fin K → Option Bool) (c : Fin (K * 3)) : Fin (K * 3) :=
  encodePair (tci_clkSucc (splitIdx c).1, (splitIdx c).2 + tci_statusCode (q (splitIdx c).1))

def tci_ctrlStepInv {K : Nat} (q : Fin K → Option Bool) (c : Fin (K * 3)) : Fin (K * 3) :=
  encodePair (tci_clkPred (splitIdx c).1,
    (splitIdx c).2 - tci_statusCode (q (tci_clkPred (splitIdx c).1)))

theorem tci_ctrlStepInv_step {K : Nat} (q : Fin K → Option Bool) (c : Fin (K * 3)) :
    tci_ctrlStepInv q (tci_ctrlStep q c) = c := by
  have h3 : ∀ a b : Fin 3, a + b - b = a := by decide
  unfold tci_ctrlStepInv tci_ctrlStep
  rw [splitIdx_encodePair]
  simp only [tci_clkPred_succ]
  rw [h3]; exact encodePair_splitIdx c

theorem tci_ctrlStep_stepInv {K : Nat} (q : Fin K → Option Bool) (c : Fin (K * 3)) :
    tci_ctrlStep q (tci_ctrlStepInv q c) = c := by
  have h3 : ∀ a b : Fin 3, a - b + b = a := by decide
  unfold tci_ctrlStepInv tci_ctrlStep
  rw [splitIdx_encodePair]
  simp only [tci_clkSucc_pred]
  rw [h3]; exact encodePair_splitIdx c

/-- Clocked skin controller as an operational stepwise `BQSkinCL` machine.
    Skin `= work ⊗ (clock ⊗ status)` with `work = Fin dW`, `clock = Fin K`, `status = Fin 3`.
    At clock `0` the work unitary `Uw` is applied; at every clock value `k` the controller reads the
    bulk-dependent query result `q τ k` and adds its code to the status register. A branch halts
    as soon as its status becomes nonzero, so the halting time depends on the bulk configuration
    `τ`. Acceptance is `(status = 2) xor wAcc(work)`. -/
def tci_clockedSkinMachine {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool) :
    TciStepwiseBQSkinCLMachine (dW * (K * 3)) dBulk R where
  stepU := tci_permCtrl (fun τ => τ) (fun τ => tci_permCtrl (tci_ctrlStep (q τ))
    (fun c => if (splitIdx c).1.val = 0 then Uw else matId dW))
  stepU_unitary := tci_permCtrl_unitary _ (fun τ => τ) (fun _ => rfl) (fun _ => rfl) _
    (fun τ => tci_permCtrl_unitary _ (tci_ctrlStepInv (q τ)) (tci_ctrlStepInv_step (q τ))
      (tci_ctrlStep_stepInv (q τ)) _ (fun c => by
        by_cases h : (splitIdx c).1.val = 0
        · rw [tci_ite_pos h]; exact hUw
        · rw [tci_ite_neg h]; exact isUnitaryMat_id dW))
  isHalted s := decide ((splitIdx (splitIdx s).2).2 ≠ 0)
  accepts s := xor (decide ((splitIdx (splitIdx s).2).2 = 2)) (wAcc (splitIdx s).1)

/-- Skin vector `w ⊗ |k, st⟩` of the clocked controller. -/
def tci_clkSkinVec {dW K : Nat} (w : Fin dW → ComplexPair R) (k : Fin K) (st : Fin 3) :
    Fin (dW * (K * 3)) → ComplexPair R :=
  vecKron w (stdKet (encodePair (k, st)))

theorem tci_clockedSkin_stepU {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (w : Fin dW → ComplexPair R) (k : Fin K) (st : Fin 3) (τ : Fin dBulk) :
    cMatVec (tci_clockedSkinMachine Uw hUw wAcc q).stepU (vecKron (tci_clkSkinVec w k st) (stdKet τ)) =
      vecKron (tci_clkSkinVec (cMatVec (if k.val = 0 then Uw else matId dW) w) (tci_clkSucc k)
        (st + tci_statusCode (q τ k))) (stdKet τ) := by
  show cMatVec (tci_permCtrl (fun τ => τ) _) _ = _
  rw [tci_permCtrl_cMatVec]
  unfold tci_clkSkinVec
  rw [tci_permCtrl_cMatVec]
  simp only [tci_ctrlStep, splitIdx_encodePair]

theorem tci_clockedSkin_running_support {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (w : Fin dW → ComplexPair R) (k : Fin K) :
    ∀ s, (tci_clockedSkinMachine Uw hUw wAcc q).isHalted s = true → tci_clkSkinVec w k 0 s = 0 := by
  intro s hs
  have hs' : (splitIdx (splitIdx s).2).2 ≠ 0 := of_decide_eq_true hs
  unfold tci_clkSkinVec vecKron stdKet
  have hne : (splitIdx s).2 ≠ encodePair (k, 0) := fun h => hs' (by rw [h, splitIdx_encodePair])
  rw [tci_ite_neg hne, mul_zero]

theorem tci_clockedSkin_halted_support {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (w : Fin dW → ComplexPair R) (k : Fin K) (b : Bool) :
    ∀ s, (tci_clockedSkinMachine Uw hUw wAcc q).isHalted s = false →
      tci_clkSkinVec w k (tci_statusCode (some b)) s = 0 := by
  intro s hs
  unfold tci_clkSkinVec vecKron stdKet
  by_cases hc : (splitIdx s).2 = encodePair (k, tci_statusCode (some b))
  · exfalso
    have h1 : (splitIdx (splitIdx s).2).2 ≠ 0 := by
      rw [hc, splitIdx_encodePair]; show tci_statusCode (some b) ≠ 0; cases b <;> decide
    have h2 : (tci_clockedSkinMachine Uw hUw wAcc q).isHalted s = true := decide_eq_true h1
    rw [hs] at h2; exact Bool.noConfusion h2
  · rw [tci_ite_neg hc, mul_zero]

theorem tci_clockedSkin_step {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (w : Fin dW → ComplexPair R) (k : Fin K) (τ : Fin dBulk) :
    (tci_clockedSkinMachine Uw hUw wAcc q).stepCPTP
        (cProjKetCP (vecKron (tci_clkSkinVec w k 0) (stdKet τ))) =
      cProjKetCP (vecKron (tci_clkSkinVec (cMatVec (if k.val = 0 then Uw else matId dW) w)
        (tci_clkSucc k) (tci_statusCode (q τ k))) (stdKet τ)) := by
  apply TciStepwiseBQSkinCLMachine.stepCPTP_running
  · exact tci_clockedSkin_running_support Uw hUw wAcc q w k
  · rw [tci_clockedSkin_stepU]
    have h0 : ∀ a : Fin 3, 0 + a = a := by decide
    rw [h0]

/-- Branch trajectory of the clocked controller: if the first nonempty query result on branch `τ`
    occurs at clock `tStar` with value `b` and `tStar + 1 < K`, then after `t ≤ tStar` steps the
    branch is still running at clock `t`, and after exactly `tStar + 1` steps it has halted with
    status code `b` and work vector `Uw w0`. -/
theorem tci_clockedSkin_trajectory {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (τ : Fin dBulk) (w0 : Fin dW → ComplexPair R) (tStar : Nat) (b : Bool) (hK : tStar + 1 < K)
    (hNone : ∀ k : Fin K, k.val < tStar → q τ k = none)
    (hHit : ∀ k : Fin K, k.val = tStar → q τ k = some b) :
    (∀ (t : Nat) (ht : t ≤ tStar),
      (tci_clockedSkinMachine Uw hUw wAcc q).runCPTP t
          (cProjKetCP (vecKron (tci_clkSkinVec w0 ⟨0, by omega⟩ 0) (stdKet τ))) =
        cProjKetCP (vecKron (tci_clkSkinVec (if t = 0 then w0 else cMatVec Uw w0)
          ⟨t, by omega⟩ 0) (stdKet τ))) ∧
    (tci_clockedSkinMachine Uw hUw wAcc q).runCPTP (tStar + 1)
        (cProjKetCP (vecKron (tci_clkSkinVec w0 ⟨0, by omega⟩ 0) (stdKet τ))) =
      cProjKetCP (vecKron (tci_clkSkinVec (cMatVec Uw w0) ⟨tStar + 1, hK⟩
        (tci_statusCode (some b))) (stdKet τ)) := by
  have hWork : ∀ t : Nat,
      cMatVec (if t = 0 then Uw else matId dW) (if t = 0 then w0 else cMatVec Uw w0) = cMatVec Uw w0 := by
    intro t
    by_cases h : t = 0
    · rw [tci_ite_pos h, tci_ite_pos h]
    · rw [tci_ite_neg h, tci_ite_neg h, tci_cMatVec_matId]
  have hMid : ∀ (t : Nat) (ht : t ≤ tStar),
      (tci_clockedSkinMachine Uw hUw wAcc q).runCPTP t
          (cProjKetCP (vecKron (tci_clkSkinVec w0 ⟨0, by omega⟩ 0) (stdKet τ))) =
        cProjKetCP (vecKron (tci_clkSkinVec (if t = 0 then w0 else cMatVec Uw w0)
          ⟨t, by omega⟩ 0) (stdKet τ)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        show (tci_clockedSkinMachine Uw hUw wAcc q).stepCPTP
          ((tci_clockedSkinMachine Uw hUw wAcc q).runCPTP t _) = _
        rw [ih (by omega), tci_clockedSkin_step, hWork,
          tci_clkSucc_of_lt t (by omega) (by omega), hNone ⟨t, by omega⟩ (by simp; omega)]
        rw [tci_ite_neg (Nat.succ_ne_zero t)]
        rfl
  refine ⟨hMid, ?_⟩
  show (tci_clockedSkinMachine Uw hUw wAcc q).stepCPTP
    ((tci_clockedSkinMachine Uw hUw wAcc q).runCPTP tStar _) = _
  rw [hMid tStar (Nat.le_refl _), tci_clockedSkin_step, hWork,
    tci_clkSucc_of_lt tStar (by omega) hK, hHit ⟨tStar, by omega⟩ rfl]

/-- Uniform-horizon correctness of a clocked skin controller. Every branch `τ` has a first hit at
    clock `tStar τ` with common value `b`, and `tStar τ + 1 ≤ T_max < K`. If the work vector
    `Uw |a0⟩` is supported on `wAcc = wAns`, then at the uniform horizon `T_max` every bulk-diagonal
    mixture is restored, all mass is halted, and the accepting mass equals the trace when
    `b xor wAns = true` and `0` otherwise. -/
theorem tci_clockedSkin_uniform_horizon {dW K dBulk : Nat} (Uw : Mat dW dW (ComplexPair R))
    (hUw : IsUnitaryMat Uw) (wAcc : Fin dW → Bool) (q : Fin dBulk → Fin K → Option Bool)
    (a0 : Fin dW) (wAns : Bool) (hW : ∀ a, wAcc a = !wAns → cMatVec Uw (stdKet a0) a = 0)
    (b : Bool) (tStar : Fin dBulk → Nat) (T_max : Nat) (hK : T_max < K)
    (hT : ∀ τ, tStar τ + 1 ≤ T_max)
    (hNone : ∀ τ (k : Fin K), k.val < tStar τ → q τ k = none)
    (hHit : ∀ τ (k : Fin K), k.val = tStar τ → q τ k = some b)
    (p : Fin dBulk → ComplexPair R) :
    let Mach := tci_clockedSkinMachine Uw hUw wAcc q
    let s0 : Fin (dW * (K * 3)) := encodePair (a0, encodePair (⟨0, by omega⟩, 0))
    let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0 : Fin (dW * (K * 3)) → ComplexPair R))
    let ρT := Mach.runCPTP T_max ρ0
    ρT = tci_bulkDiagState p (fun τ => cProjKetCP (tci_clkSkinVec (cMatVec Uw (stdKet a0))
      ⟨tStar τ + 1, Nat.lt_of_le_of_lt (hT τ) hK⟩ (tci_statusCode (some b)))) ∧
    tci_bulkPinch ρT = ρT ∧
    partialTraceSys ρT = partialTraceSys ρ0 ∧
    Mach.haltMass ρT = matTrace ρ0 ∧
    Mach.acceptMass ρT = (if xor b wAns then matTrace ρ0 else 0) := by
  intro Mach s0 ρ0 ρT
  have hs0 : (stdKet s0 : Fin (dW * (K * 3)) → ComplexPair R) =
      tci_clkSkinVec (stdKet a0) ⟨0, by omega⟩ 0 := by
    show stdKet (encodePair (a0, _)) = _
    rw [tci_stdKet_encodePair]; rfl
  apply tci_stepwise_bqskincl_uniform_horizon_restores Mach s0
    (fun τ => tci_clkSkinVec (cMatVec Uw (stdKet a0)) ⟨tStar τ + 1, Nat.lt_of_le_of_lt (hT τ) hK⟩
      (tci_statusCode (some b)))
    (fun τ => tStar τ + 1) T_max (xor b wAns) hT
  · intro τ
    rw [matKron_cProjKetCP, matKron_cProjKetCP, hs0]
    exact (tci_clockedSkin_trajectory Uw hUw wAcc q τ (stdKet a0) (tStar τ) b
      (Nat.lt_of_le_of_lt (hT τ) hK) (hNone τ) (hHit τ)).2
  · intro τ s hs
    exact tci_clockedSkin_halted_support Uw hUw wAcc q _ _ b s hs
  · intro τ s hs
    unfold tci_clkSkinVec vecKron
    by_cases hc : (splitIdx s).2 = encodePair (⟨tStar τ + 1, Nat.lt_of_le_of_lt (hT τ) hK⟩,
        tci_statusCode (some b))
    · have hacc : Mach.accepts s = xor b (wAcc (splitIdx s).1) := by
        show xor (decide ((splitIdx (splitIdx s).2).2 = 2)) (wAcc (splitIdx s).1) = _
        rw [hc, splitIdx_encodePair]
        cases b <;> rfl
      rw [hacc] at hs
      have hw : wAcc (splitIdx s).1 = !wAns := by
        cases b <;> cases wAns <;> cases h : wAcc (splitIdx s).1 <;> simp_all
      rw [hW _ hw, zero_mul]
    · unfold stdKet; rw [tci_ite_neg hc, mul_zero]

/-- **Concrete Coherent-vs-Dephased Variable-Time Dichotomy
    (`tci_coherent_vs_dephased_variable_time_dichotomy`)**:
    1. A concrete operational stepwise `BQSkinCL` machine (clocked controller with `dBulk = 2`) whose
       bulk branch `0` halts after `2` steps while branch `1` is still running at step `2` and halts
       after `3` steps; at the uniform horizon `3` it restores every bulk-diagonal state
       `p_0 |0⟩⟨0| + p_1 |1⟩⟨1|` exactly, with all mass halted and accepting.
    2. Contrast with `PvPCore.qcl_step_halt_prob_catalyst_independent`: for an exact coherent
       `StepwiseQCLMachine` restoring pure catalysts, `stepHaltProb t |j1⟩ = stepHaltProb t |j2⟩` at
       every step `t`, which forbids branch-dependent halting times. -/
theorem tci_coherent_vs_dephased_variable_time_dichotomy {R : Type} [LinearOrderedCommRing R] :
    (∃ (Mach : TciStepwiseBQSkinCLMachine (1 * (4 * 3)) 2 R) (s0 : Fin (1 * (4 * 3))),
      let start := fun τ : Fin 2 =>
        matKron (cProjKetCP (stdKet s0 : Fin (1 * (4 * 3)) → ComplexPair R))
          (cProjKetCP (stdKet τ : Fin 2 → ComplexPair R))
      Mach.haltMass (Mach.runCPTP 2 (start 0)) = 1 ∧
      Mach.haltMass (Mach.runCPTP 2 (start 1)) = 0 ∧
      Mach.haltMass (Mach.runCPTP 3 (start 1)) = 1 ∧
      ∀ p : Fin 2 → ComplexPair R,
        let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0 : Fin (1 * (4 * 3)) → ComplexPair R))
        let ρT := Mach.runCPTP 3 ρ0
        tci_bulkPinch ρT = ρT ∧
        partialTraceSys ρT = partialTraceSys ρ0 ∧
        Mach.haltMass ρT = matTrace ρ0 ∧
        Mach.acceptMass ρT = matTrace ρ0) ∧
    (∀ {D_s D_c : Nat}, 0 < D_c → ∀ (M : StepwiseQCLMachine D_s D_c R) (T_bound : Nat),
      M.RestoresCatalystPure T_bound →
      ∀ (t : Nat), t ≤ T_bound → ∀ j1 j2 : Fin D_c,
        M.stepHaltProb t (stdKet j1) = M.stepHaltProb t (stdKet j2)) := by
  let q : Fin 2 → Fin 4 → Option Bool := fun τ k => if k.val = τ.val + 1 then some true else none
  let Uw : Mat 1 1 (ComplexPair R) := matId 1
  have hUw : IsUnitaryMat Uw := isUnitaryMat_id 1
  let Mach := tci_clockedSkinMachine Uw hUw (fun _ => false) q
  have hNone : ∀ (τ : Fin 2) (k : Fin 4), k.val < τ.val + 1 → q τ k = none := by
    intro τ k hk
    show (if k.val = τ.val + 1 then some true else none) = none
    rw [tci_ite_neg (by omega)]
  have hHit : ∀ (τ : Fin 2) (k : Fin 4), k.val = τ.val + 1 → q τ k = some true := by
    intro τ k hk
    show (if k.val = τ.val + 1 then some true else none) = some true
    rw [tci_ite_pos hk]
  have hW : ∀ a : Fin 1, (fun _ => false) a = !false → cMatVec Uw (stdKet (0 : Fin 1)) a = 0 :=
    fun a h => Bool.noConfusion h
  have hs0 : (stdKet (encodePair ((0 : Fin 1), encodePair ((⟨0, by omega⟩ : Fin 4), (0 : Fin 3)))) :
      Fin (1 * (4 * 3)) → ComplexPair R) = tci_clkSkinVec (stdKet 0) ⟨0, by omega⟩ 0 := by
    rw [tci_stdKet_encodePair]; rfl
  have hs0' : ∀ τ : Fin 2,
      matKron (cProjKetCP (stdKet (encodePair ((0 : Fin 1), encodePair ((⟨0, by omega⟩ : Fin 4), (0 : Fin 3)))) :
        Fin (1 * (4 * 3)) → ComplexPair R)) (cProjKetCP (stdKet τ : Fin 2 → ComplexPair R)) =
      cProjKetCP (vecKron (tci_clkSkinVec (stdKet 0) ⟨0, by omega⟩ 0) (stdKet τ)) := by
    intro τ; rw [matKron_cProjKetCP, hs0]
  have hTraj := fun τ : Fin 2 =>
    tci_clockedSkin_trajectory Uw hUw (fun _ => false) q τ (stdKet 0) (τ.val + 1) true
      (by have := τ.isLt; omega) (hNone τ) (hHit τ)
  have hHaltedMass : ∀ (k : Fin 4) (τ : Fin 2),
      Mach.haltMass (cProjKetCP (vecKron (tci_clkSkinVec (cMatVec Uw (stdKet 0)) k
        (tci_statusCode (some true))) (stdKet τ))) = 1 := by
    intro k τ
    rw [TciStepwiseBQSkinCLMachine.haltMass_of_halted _ _ _
      (tci_clockedSkin_halted_support Uw hUw (fun _ => false) q _ k true)]
    unfold tci_clkSkinVec
    rw [tci_cMatVec_matId, ← tci_stdKet_encodePair, ← tci_stdKet_encodePair,
      tci_matTrace_cProjKetCP_stdKet]
  have h02 : Mach.runCPTP 2 (cProjKetCP (vecKron (tci_clkSkinVec (stdKet 0) ⟨0, by omega⟩ 0)
      (stdKet (0 : Fin 2)))) = cProjKetCP (vecKron (tci_clkSkinVec (cMatVec Uw (stdKet 0))
        ⟨2, by omega⟩ (tci_statusCode (some true))) (stdKet (0 : Fin 2))) := (hTraj 0).2
  have h12 : Mach.runCPTP 2 (cProjKetCP (vecKron (tci_clkSkinVec (stdKet 0) ⟨0, by omega⟩ 0)
      (stdKet (1 : Fin 2)))) = cProjKetCP (vecKron (tci_clkSkinVec (cMatVec Uw (stdKet 0))
        ⟨2, by omega⟩ 0) (stdKet (1 : Fin 2))) := (hTraj 1).1 2 (by decide)
  have h13 : Mach.runCPTP 3 (cProjKetCP (vecKron (tci_clkSkinVec (stdKet 0) ⟨0, by omega⟩ 0)
      (stdKet (1 : Fin 2)))) = cProjKetCP (vecKron (tci_clkSkinVec (cMatVec Uw (stdKet 0))
        ⟨3, by omega⟩ (tci_statusCode (some true))) (stdKet (1 : Fin 2))) := (hTraj 1).2
  refine ⟨⟨Mach, encodePair ((0 : Fin 1), encodePair ((⟨0, by omega⟩ : Fin 4), (0 : Fin 3))), ?_⟩,
    ?_⟩
  · refine ⟨?_, ?_, ?_, fun p => ?_⟩
    · dsimp only; rw [hs0' 0, h02]; exact hHaltedMass _ _
    · dsimp only; rw [hs0' 1, h12]
      exact TciStepwiseBQSkinCLMachine.haltMass_of_running _ _ _
        (tci_clockedSkin_running_support Uw hUw (fun _ => false) q _ _)
    · dsimp only; rw [hs0' 1, h13]; exact hHaltedMass _ _
    · obtain ⟨_, hPinch, hMarg, hHaltM, hAccM⟩ := tci_clockedSkin_uniform_horizon Uw hUw
        (fun _ => false) q 0 false hW true (fun τ => τ.val + 1) 3 (by decide)
        (fun τ => by have := τ.isLt; omega) hNone hHit p
      exact ⟨hPinch, hMarg, hHaltM, hAccM⟩
  · intro D_s D_c hDc M T_bound hRest t ht j1 j2
    have hT8 := (qcl_step_halt_prob_catalyst_independent M hDc T_bound hRest).2.2.2.1 t ht
    rw [hT8 (stdKet j1), hT8 (stdKet j2)]
    have hnorm : ∀ j : Fin D_c, cNormSq (stdKet j : Fin D_c → ComplexPair R) = 1 := by
      intro j
      unfold cNormSq stdKet
      rw [finSum_eq_single j (fun k hne => by simp [hne, normSq, mul_zero, add_zero])]
      simp [normSq, one_mul, mul_zero, add_zero]
    rw [hnorm j1, hnorm j2]

end StepwiseBQSkinCL

/-! #### 1D. Constructive Classical Catalytic Query Collapse -/

section ClassicalCatalyticQueryCollapse

/-- Deterministic zero-catalyst oracle decision tree of query depth `≤ d`. -/
inductive TciQueryTree (Q A Out : Type) : Nat → Type where
  | leaf {d : Nat} (out : Out) : TciQueryTree Q A Out d
  | branch {d : Nat} (q : Q) (next : A → TciQueryTree Q A Out d) : TciQueryTree Q A Out (d + 1)

/-- Evaluate a deterministic query tree against an oracle `O : Q → A`. -/
def TciQueryTree.eval {Q A Out : Type} (O : Q → A) : {d : Nat} → TciQueryTree Q A Out d → Out
  | _, .leaf out => out
  | _, .branch q next => (next (O q)).eval O

/-- Adaptive deterministic classical catalytic query machine with clean state `S` and arbitrary
    classical catalyst space `Fin D_bulk`: at each step it either halts outputting `Bool` (leaving
    the current catalyst) or queries `q : Q` and updates `(s, τ)` based on `O q : A`. -/
structure TciClassicalCatQueryMachine (Q A S : Type) (D_bulk : Nat) where
  s0 : S
  action : S × Fin D_bulk → Sum Bool (Q × (A → S × Fin D_bulk))

/-- Bounded-query execution of a classical catalytic query machine (at most `T` oracle queries). -/
def TciClassicalCatQueryMachine.exec {Q A S : Type} {D_bulk : Nat}
    (M : TciClassicalCatQueryMachine Q A S D_bulk) (O : Q → A) :
    Nat → S × Fin D_bulk → Option (Bool × Fin D_bulk)
  | 0, st =>
      match M.action st with
      | Sum.inl b => some (b, st.2)
      | Sum.inr _ => none
  | T + 1, st =>
      match M.action st with
      | Sum.inl b => some (b, st.2)
      | Sum.inr (q, next) => M.exec O T (next (O q))

/-- Compile a classical catalytic query machine with fixed initial state `(s, τ)` and query budget
    `T` into a zero-catalyst `T`-query deterministic decision tree. -/
def tci_compileCatMachineToTreeAux {Q A S : Type} {D_bulk : Nat}
    (M : TciClassicalCatQueryMachine Q A S D_bulk) :
    (T : Nat) → S × Fin D_bulk → TciQueryTree Q A Bool T
  | 0, st =>
      match M.action st with
      | Sum.inl b => .leaf b
      | Sum.inr _ => .leaf false
  | T + 1, st =>
      match M.action st with
      | Sum.inl b => .leaf b
      | Sum.inr (q, next) => .branch q (fun a => tci_compileCatMachineToTreeAux M T (next a))

def tci_compileCatMachineToTree {Q A S : Type} {D_bulk : Nat}
    (M : TciClassicalCatQueryMachine Q A S D_bulk) (τ0 : Fin D_bulk) (T : Nat) :
    TciQueryTree Q A Bool T :=
  tci_compileCatMachineToTreeAux M T (M.s0, τ0)

theorem tci_compileCatMachineToTreeAux_eval {Q A S : Type} {D_bulk : Nat}
    (M : TciClassicalCatQueryMachine Q A S D_bulk) (O : Q → A) :
    ∀ (T : Nat) (st : S × Fin D_bulk) (b : Bool) (τf : Fin D_bulk),
      M.exec O T st = some (b, τf) →
      (tci_compileCatMachineToTreeAux M T st).eval O = b
  | 0, st, b, τf, hexec => by
      simp only [TciClassicalCatQueryMachine.exec, tci_compileCatMachineToTreeAux] at hexec ⊢
      cases hact : M.action st with
      | inl b' =>
          rw [hact] at hexec; cases hexec; rfl
      | inr _ =>
          rw [hact] at hexec; cases hexec
  | T + 1, st, b, τf, hexec => by
      simp only [TciClassicalCatQueryMachine.exec, tci_compileCatMachineToTreeAux] at hexec ⊢
      cases hact : M.action st with
      | inl b' =>
          rw [hact] at hexec; cases hexec; rfl
      | inr qn =>
          rw [hact] at hexec
          exact tci_compileCatMachineToTreeAux_eval M O T (qn.2 (O qn.1)) b τf hexec

/-- Constructive pigeonhole average-to-minimum lemma (`0` `Classical.choice`):
    if `0 < n` and `∑_{i : Fin n} f i ≤ T * n`, then `f (htArgminFin hn f) ≤ T`. -/
theorem tci_argmin_le_of_sum_le {n T : Nat} (hn : 0 < n) (f : Fin n → Nat)
    (hsum : htFinSumNat f ≤ T * n) :
    f (htArgminFin hn f) ≤ T := by
  have hmin : n * f (htArgminFin hn f) ≤ htFinSumNat f := by
    rw [← htFinSumNat_const n (f (htArgminFin hn f))]
    exact htFinSumNat_le (fun i => htArgminFin_le hn f i)
  have hmul : f (htArgminFin hn f) * n ≤ T * n := by
    rw [Nat.mul_comm]; exact Nat.le_trans hmin hsum
  exact Nat.le_of_mul_le_mul_right hmul hn

/-- **Classical Catalytic Query Collapse (`tci_classical_catalytic_query_collapse`)**:
    1. **Worst-case collapse**: if a deterministic classical catalytic query machine `M` with
       arbitrary catalyst space `D_bulk > 0` decides predicate `P` (on promise `Prom`) and restores
       `τ` within `T` queries on every `τ : Fin D_bulk`, then fixing `τ0 = ⟨0, hD⟩` compiles `M`
       into a **zero-catalyst** `T`-query decision tree deciding `P` on `Prom`
    2. **Variable-budget / pigeonhole collapse**: if each catalyst `τ : Fin D_bulk` has its own
       query budget `T_of τ` with total query budget `∑_τ T_of τ ≤ T * D_bulk`, then constructive
       pigeonhole `τ_best = htArgminFin hD T_of` has `T_of τ_best ≤ T` and compiles `M` into a
       **zero-catalyst** `T`-query decision tree deciding `P` on `Prom` -/
theorem tci_classical_catalytic_query_collapse {Q A S : Type} {D_bulk T : Nat}
    (hD : 0 < D_bulk)
    (M : TciClassicalCatQueryMachine Q A S D_bulk)
    (Prom : (Q → A) → Prop) (P : (Q → A) → Bool)
    (T_of : Fin D_bulk → Nat)
    (hAvg : htFinSumNat T_of ≤ T * D_bulk)
    (hDecide : ∀ (O : Q → A), Prom O → ∀ τ : Fin D_bulk,
      M.exec O (T_of τ) (M.s0, τ) = some (P O, τ)) :
    ∃ (tree : TciQueryTree Q A Bool T),
      ∀ (O : Q → A), Prom O → tree.eval O = P O := by
  let τBest : Fin D_bulk := htArgminFin hD T_of
  have hle : T_of τBest ≤ T := tci_argmin_le_of_sum_le hD T_of hAvg
  -- Monotonicity of `exec` in query budget
  have hexec_mono : ∀ (O : Q → A) {t1 t2 : Nat} (st : S × Fin D_bulk) (res : Bool × Fin D_bulk),
      t1 ≤ t2 → M.exec O t1 st = some res → M.exec O t2 st = some res := by
    intro O t1
    induction t1 with
    | zero =>
        intro t2 st res _ h0
        cases t2 with
        | zero => exact h0
        | succ t2' =>
            simp only [TciClassicalCatQueryMachine.exec] at h0 ⊢
            cases hact : M.action st with
            | inl b => rw [hact] at h0; exact h0
            | inr _ => rw [hact] at h0; cases h0
    | succ t1' ih =>
        intro t2 st res hle' h1
        cases t2 with
        | zero => omega
        | succ t2' =>
            simp only [TciClassicalCatQueryMachine.exec] at h1 ⊢
            cases hact : M.action st with
            | inl b => rw [hact] at h1; exact h1
            | inr qn =>
                rw [hact] at h1
                exact ih (qn.2 (O qn.1)) res (Nat.le_of_succ_le_succ hle') h1
  refine ⟨tci_compileCatMachineToTree M τBest T, fun O hProm => ?_⟩
  exact tci_compileCatMachineToTreeAux_eval M O T (M.s0, τBest) (P O) τBest
    (hexec_mono O (M.s0, τBest) (P O, τBest) hle (hDecide O hProm τBest))

/-- Uniform worst-case specialization of `tci_classical_catalytic_query_collapse` (`T_of _ = T`). -/
theorem tci_classical_catalytic_query_collapse_uniform {Q A S : Type} {D_bulk T : Nat}
    (hD : 0 < D_bulk)
    (M : TciClassicalCatQueryMachine Q A S D_bulk)
    (Prom : (Q → A) → Prop) (P : (Q → A) → Bool)
    (hDecide : ∀ (O : Q → A), Prom O → ∀ τ : Fin D_bulk,
      M.exec O T (M.s0, τ) = some (P O, τ)) :
    ∃ (tree : TciQueryTree Q A Bool T),
      ∀ (O : Q → A), Prom O → tree.eval O = P O :=
  tci_classical_catalytic_query_collapse hD M Prom P (fun _ => T)
    (by rw [htFinSumNat_const, Nat.mul_comm]; exact Nat.le_refl _)
    hDecide

end ClassicalCatalyticQueryCollapse

/-! #### 1E. Skin 1-Query Quantum Speedup (Deutsch–Jozsa & Bernstein–Vazirani) vs. `2^(m-1)` `CL` Adversary -/

section SkinQuantumSpeedup

/-- Deutsch–Jozsa constant promise: `f` is identically `false` or identically `true`. -/
def tci_IsConstant {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  (∀ x, f x = false) ∨ (∀ x, f x = true)

/-- Deutsch–Jozsa balanced promise: exact phase sum `∑_{x ∈ {0,1}^m} (-1)^{f(x)} = 0`. -/
def tci_IsBalanced {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  phaseSum f = 0

/-- Combined Deutsch–Jozsa promise: `f` is either constant or balanced. -/
def tci_DJPromise {m : Nat} (f : (Fin m → Bool) → Bool) : Prop :=
  tci_IsConstant f ∨ tci_IsBalanced f

/-- Constructive decision bit for Deutsch–Jozsa: `true` if `phaseSum f ≠ 0` (constant),
    `false` if `phaseSum f = 0` (balanced). -/
def tci_djBit {m : Nat} (f : (Fin m → Bool) → Bool) : Bool :=
  decide (phaseSum f ≠ 0)

theorem tci_phaseSum_const_false : ∀ m : Nat, phaseSum (fun _ : Fin m → Bool => false) = (2 ^ m : Int)
  | 0 => rfl
  | m + 1 => by
      change phaseSum (fun _ : Fin m → Bool => false) +
        phaseSum (fun _ : Fin m → Bool => false) = (2 ^ (m + 1) : Int)
      rw [tci_phaseSum_const_false m, Int.pow_succ]; omega

theorem tci_phaseSum_const_true : ∀ m : Nat, phaseSum (fun _ : Fin m → Bool => true) = -((2 ^ m : Nat) : Int)
  | 0 => rfl
  | m + 1 => by
      change phaseSum (fun _ : Fin m → Bool => true) +
        phaseSum (fun _ : Fin m → Bool => true) = -((2 ^ (m + 1) : Nat) : Int)
      rw [tci_phaseSum_const_true m, Nat.pow_succ]
      omega

theorem tci_djBit_of_const {m : Nat} {f : (Fin m → Bool) → Bool} (hc : tci_IsConstant f) :
    tci_djBit f = true := by
  unfold tci_djBit
  have hposN : 0 < 2 ^ m := Nat.two_pow_pos m
  rcases hc with hf | ht
  · have hfeq : f = fun _ => false := funext hf
    rw [hfeq, tci_phaseSum_const_false]
    have hne : (2 ^ m : Int) ≠ 0 := by
      have hcast : (2 ^ m : Int) = ((2 ^ m : Nat) : Int) := by simp
      rw [hcast]; omega
    simp [hne]
  · have hteq : f = fun _ => true := funext ht
    rw [hteq, tci_phaseSum_const_true]
    have hne : -((2 ^ m : Nat) : Int) ≠ 0 := by omega
    exact decide_eq_true hne

theorem tci_djBit_of_balanced {m : Nat} {f : (Fin m → Bool) → Bool} (hb : tci_IsBalanced f) :
    tci_djBit f = false := by
  unfold tci_djBit tci_IsBalanced at *
  simp [hb]

/-- Concrete balanced function `f_bal(x) = x(last)` for any `m ≥ 1`. -/
def tci_canonicalBalanced {m : Nat} (hm : 1 ≤ m) : (Fin m → Bool) → Bool :=
  fun x => x ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) Nat.zero_lt_one⟩

theorem tci_canonicalBalanced_isBalanced {m : Nat} (hm : 1 ≤ m) :
    tci_IsBalanced (tci_canonicalBalanced hm) := by
  cases m with
  | zero => exact absurd hm (Nat.not_succ_le_zero 0)
  | succ k =>
      unfold tci_IsBalanced tci_canonicalBalanced phaseSum
      simp only [cubeSum, Nat.add_sub_cancel]
      have hf : (fun x : Fin k → Bool => bsign (bsnoc x false ⟨k, Nat.lt_succ_self k⟩)) =
          fun _ => (1 : Int) := funext (fun x => by
            have hl : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hl, bsnoc_last]; rfl)
      have ht : (fun x : Fin k → Bool => bsign (bsnoc x true ⟨k, Nat.lt_succ_self k⟩)) =
          fun _ => (-1 : Int) := funext (fun x => by
            have hl : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hl, bsnoc_last]; rfl)
      rw [hf, ht]
      have hsum : ∀ (v : Nat), cubeSum (fun _ : Fin v → Bool => (1 : Int)) +
          cubeSum (fun _ : Fin v → Bool => (-1 : Int)) = 0 := by
        intro v
        induction v with
        | zero => rfl
        | succ v ih =>
            simp only [cubeSum]
            calc (cubeSum (fun _ : Fin v → Bool => (1 : Int)) + cubeSum (fun _ : Fin v → Bool => (1 : Int))) +
                  (cubeSum (fun _ : Fin v → Bool => (-1 : Int)) + cubeSum (fun _ : Fin v → Bool => (-1 : Int)))
                = (cubeSum (fun _ : Fin v → Bool => (1 : Int)) + cubeSum (fun _ : Fin v → Bool => (-1 : Int))) +
                  (cubeSum (fun _ : Fin v → Bool => (1 : Int)) + cubeSum (fun _ : Fin v → Bool => (-1 : Int))) := by
                  poly_ring_r
              _ = 0 + 0 := by rw [ih]
              _ = 0 := rfl
      exact hsum k

/-- Exact `2^m × 2^m` normalized quantum Hadamard unitary `H^{⊗m} = (1/√2)^m • W_m`
    over `ComplexPair DyadicQ` (`Z[1/√2, i]`). -/
def tci_skinHadamard (m : Nat) : Mat (2 ^ m) (2 ^ m) (ComplexPair DyadicQ) :=
  matScale (ofReal (ringPow DyadicQ.invSqrt2 m)) (walshMat m)

theorem tci_invSqrt2_sq_dyadic : DyadicQ.invSqrt2 * DyadicQ.invSqrt2 = DyadicQ.mk Dyadic.half := by
  decide

theorem tci_two_mul_half_dyadic : (natCast 2 : DyadicQ) * DyadicQ.mk Dyadic.half = 1 := by
  decide

theorem tci_skinHadamard_unitary (m : Nat) : IsUnitaryMat (tci_skinHadamard m) := by
  have hWadj : cAdjoint (walshMat m : Mat (2 ^ m) (2 ^ m) (ComplexPair DyadicQ)) = walshMat m := by
    funext i j
    simp only [cAdjoint, walshMat, bitVecDot_comm]
    cases bitVecDot (decodeBits i) (decodeBits j) <;> (ext <;> simp [phaseR] <;> poly_ring_r)
  have hAdj : cAdjoint (tci_skinHadamard m) = tci_skinHadamard m := by
    unfold tci_skinHadamard
    rw [cAdjoint_matScale_cp, conj_ofReal, hWadj]
  have hsq : matMul (tci_skinHadamard m) (tci_skinHadamard m) = matId (2 ^ m) := by
    unfold tci_skinHadamard
    rw [matMul_scale_left, matMul_scale_right, matScale_mul_bp,
        tci_walshMat_mul_self m, matScale_mul_bp]
    have hcoeff : ofReal (ringPow DyadicQ.invSqrt2 m) * ofReal (ringPow DyadicQ.invSqrt2 m) *
        natCast (2 ^ m) = (1 : ComplexPair DyadicQ) := by
      have hcast : (natCast (2 ^ m) : ComplexPair DyadicQ) = ofReal (natCast (2 ^ m)) :=
        (ofReal_natCast_tci (2 ^ m)).symm
      rw [← ofReal_mul, hcast, ← ofReal_mul]
      have hreal : ringPow DyadicQ.invSqrt2 m * ringPow DyadicQ.invSqrt2 m * natCast (2 ^ m) = 1 := by
        rw [← ringPow_mul_distrib, tci_invSqrt2_sq_dyadic, natCast_pow_eq_ringPow,
            ← ringPow_mul_distrib, mul_comm (DyadicQ.mk Dyadic.half), tci_two_mul_half_dyadic,
            ringPow_one_base]
      rw [hreal]; rfl
    rw [hcoeff, matScale_one_bp]
  exact ⟨by rw [hAdj, hsq], by rw [hAdj, hsq]⟩
where
  ofReal_natCast_tci : ∀ k : Nat, ofReal (natCast k : DyadicQ) = (natCast k : ComplexPair DyadicQ)
    | 0 => rfl
    | k + 1 => by rw [natCast_succ, natCast_succ, ofReal_add, ofReal_natCast_tci k, ofReal_one]

/-- 1-query unitary phase oracle `D_f` on `m` skin qubits over `ComplexPair DyadicQ`. -/
def tci_skinPhaseOracle {m : Nat} (f : (Fin m → Bool) → Bool) :
    Mat (2 ^ m) (2 ^ m) (ComplexPair DyadicQ) :=
  diagPhaseMat f

theorem tci_skinPhaseOracle_unitary {m : Nat} (f : (Fin m → Bool) → Bool) :
    IsUnitaryMat (tci_skinPhaseOracle f) := by
  have hadj : cAdjoint (tci_skinPhaseOracle f) = tci_skinPhaseOracle f := by
    funext i j; simp only [cAdjoint, tci_skinPhaseOracle, diagPhaseMat]
    by_cases h : j = i
    · subst h; simp only [↓reduceIte]
      cases f (decodeBits j) <;> (ext <;> simp [phaseR] <;> poly_ring_r)
    · have h' : i ≠ j := Ne.symm h
      simp only [h, h', ↓reduceIte]; ext <;> simp <;> poly_ring_r
  have hsq : matMul (tci_skinPhaseOracle f) (tci_skinPhaseOracle f) = matId (2 ^ m) := by
    funext i j; simp only [matMul, tci_skinPhaseOracle, diagPhaseMat, matId]
    rw [finSum_eq_single i (fun l hl => by simp [Ne.symm hl, zero_mul])]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      cases f (decodeBits i) <;> (ext <;> simp [phaseR] <;> poly_ring_r)
    · simp [hij, mul_zero]
  exact ⟨by rw [hadj, hsq], by rw [hadj, hsq]⟩

/-- 1-query Deutsch–Jozsa skin unitary `U_DJ(f) = H^{⊗m} · D_f · H^{⊗m}`. -/
def tci_skinDJUnitary {m : Nat} (f : (Fin m → Bool) → Bool) :
    Mat (2 ^ m) (2 ^ m) (ComplexPair DyadicQ) :=
  matMul (matMul (tci_skinHadamard m) (tci_skinPhaseOracle f)) (tci_skinHadamard m)

theorem tci_skinDJUnitary_unitary {m : Nat} (f : (Fin m → Bool) → Bool) :
    IsUnitaryMat (tci_skinDJUnitary f) :=
  isUnitaryMat_mul (isUnitaryMat_mul (tci_skinHadamard_unitary m) (tci_skinPhaseOracle_unitary f))
    (tci_skinHadamard_unitary m)

/-- **Exact 1-Query Quantum Skin Deutsch–Jozsa Amplitude & Born Probability**:
    1. On every `f`, `⟨0^m | U_DJ(f) | 0^m⟩ = (1/2)^m · phaseSum(f)`.
    2. If `f` is **constant**, `|⟨0^m | U_DJ(f) | 0^m⟩|^2 = 1` (accepts with exact probability `1`).
    3. If `f` is **balanced**, `|⟨0^m | U_DJ(f) | 0^m⟩|^2 = 0` (accepts with exact probability `0`). -/
theorem tci_skin_dj_1query_exact {m : Nat} (f : (Fin m → Bool) → Bool) :
    tci_skinDJUnitary f (zeroIdx m) (zeroIdx m) =
      ofReal (ringPow (DyadicQ.mk Dyadic.half) m * intCast (phaseSum f)) ∧
    (tci_IsConstant f → normSq (tci_skinDJUnitary f (zeroIdx m) (zeroIdx m)) = 1) ∧
    (tci_IsBalanced f → normSq (tci_skinDJUnitary f (zeroIdx m) (zeroIdx m)) = 0) := by
  have hcast : ∀ a : Int, (intCast a : ComplexPair DyadicQ) = ofReal (intCast a) := by
    have hnat : ∀ k : Nat, (natCast k : ComplexPair DyadicQ) = ofReal (natCast k) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [natCast_succ, natCast_succ, ofReal_add, ih, ofReal_one]
    intro a
    match a with
    | Int.ofNat n => exact hnat n
    | Int.negSucc n =>
        show -(natCast (n + 1) : ComplexPair DyadicQ) = ofReal (-(natCast (n + 1) : DyadicQ))
        rw [hnat (n + 1)]; ext <;> simp <;> poly_ring_r
  have hamp : tci_skinDJUnitary f (zeroIdx m) (zeroIdx m) =
      ofReal (ringPow (DyadicQ.mk Dyadic.half) m * intCast (phaseSum f)) := by
    unfold tci_skinDJUnitary tci_skinHadamard tci_skinPhaseOracle
    rw [matMul_scale_left, matMul_scale_left, matMul_scale_right, matScale_mul_bp]
    simp only [matScale]
    rw [one_sandwich_walsh_path_sum (R := ComplexPair DyadicQ) f, hcast,
        ← ofReal_mul, ← ofReal_mul, ← ringPow_mul_distrib, tci_invSqrt2_sq_dyadic]
  refine ⟨hamp, fun hc => ?_, fun hb => ?_⟩
  · rw [hamp, normSq_ofReal]
    have hpow2 : ringPow (DyadicQ.mk Dyadic.half) m * (natCast (2 ^ m) : DyadicQ) = 1 := by
      rw [natCast_pow_eq_ringPow, ← ringPow_mul_distrib, mul_comm,
          tci_two_mul_half_dyadic, ringPow_one_base]
    rcases hc with hf | ht
    · have hfeq : f = fun _ => false := funext hf
      rw [hfeq, tci_phaseSum_const_false]
      have h2m : (intCast (2 ^ m : Int) : DyadicQ) = natCast (2 ^ m) := by
        have : (2 ^ m : Int) = ((2 ^ m : Nat) : Int) := by simp
        rw [this]; rfl
      rw [h2m, hpow2, one_mul]
    · have hteq : f = fun _ => true := funext ht
      rw [hteq, tci_phaseSum_const_true, intCast_neg, intCast_ofNat, mul_neg, hpow2, neg_mul_neg, one_mul]
  · rw [hamp, hb, intCast_zero, mul_zero, normSq_ofReal, zero_mul]

/-- **1-Query Bernstein–Vazirani Exact Hidden-Linear-Character Recovery (`tci_skin_bv_1query_exact`)**:
    For any hidden string `s : Fin m → Bool`, `U_DJ(fun x => x · s) |0^m⟩ = |s⟩` identically -/
theorem tci_skin_bv_1query_exact {m : Nat} (s : Fin m → Bool) :
    cMatVec (tci_skinDJUnitary (fun x => bitVecDot s x)) (stdKet (zeroIdx m)) =
      stdKet (encodeBits s) := by
  funext i
  unfold cMatVec tci_skinDJUnitary tci_skinHadamard tci_skinPhaseOracle
  rw [finSum_eq_single (zeroIdx m) (fun j hj => by simp [stdKet, hj, mul_zero])]
  simp only [stdKet, ↓reduceIte, mul_one]
  rw [matMul_scale_left, matMul_scale_left, matMul_scale_right, matScale_mul_bp]
  simp only [matScale]
  have hmid : matMul (matMul (walshMat m (R := ComplexPair DyadicQ))
      (diagPhaseMat (fun x => bitVecDot s x))) (walshMat m) i (zeroIdx m) =
      if decodeBits i = s then natCast (2 ^ m) else 0 := by
    change finSum (fun k : Fin (2 ^ m) =>
      matMul (walshMat m (R := ComplexPair DyadicQ)) (diagPhaseMat (fun x => bitVecDot s x)) i k *
        walshMat m k (zeroIdx m)) = _
    have hterm : ∀ k : Fin (2 ^ m),
        matMul (walshMat m (R := ComplexPair DyadicQ)) (diagPhaseMat (fun x => bitVecDot s x)) i k *
          walshMat m k (zeroIdx m) =
        phaseR (bitVecDot (decodeBits i) (decodeBits k)) * phaseR (bitVecDot (decodeBits k) s) := by
      intro k
      rw [matMul_diagPhaseMat_right, walshMat_zero_right, mul_one, walshMat, bitVecDot_comm s]
    rw [finSum_congr hterm, ← cubeSum_eq_finSum (fun y =>
      (phaseR (bitVecDot (decodeBits i) y) * phaseR (bitVecDot y s) : ComplexPair DyadicQ)),
      tci_walsh_orthogonality_cube m (decodeBits i) s]
  rw [hmid]
  by_cases hi : i = encodeBits s
  · subst hi
    rw [decodeBits_encodeBits]
    simp only [↓reduceIte]
    have hnat : ∀ k : Nat, (natCast k : ComplexPair DyadicQ) = ofReal (natCast k) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [natCast_succ, natCast_succ, ofReal_add, ih, ofReal_one]
    rw [hnat, ← ofReal_mul, ← ofReal_mul, ← ringPow_mul_distrib, tci_invSqrt2_sq_dyadic,
        natCast_pow_eq_ringPow, ← ringPow_mul_distrib, mul_comm (DyadicQ.mk Dyadic.half),
        tci_two_mul_half_dyadic, ringPow_one_base]; rfl
  · have hne : decodeBits i ≠ s := fun h =>
      hi (by rw [← encodeBits_decodeBits i, h])
    simp only [hi, hne, ↓reduceIte, mul_zero]

/-! #### Constructive `2^(m-1)`-Query Adversary Lower Bound for Deterministic / `CL` Trees -/

/-- Trace the list of queries asked by a decision tree when the oracle always answers `false`. -/
def tci_treeZeroPath {Q Out : Type} : {d : Nat} → TciQueryTree Q Bool Out d → List Q
  | _, .leaf _ => []
  | _, .branch q next => q :: tci_treeZeroPath (next false)

theorem tci_treeZeroPath_length_le {Q Out : Type} :
    ∀ {d : Nat} (t : TciQueryTree Q Bool Out d), (tci_treeZeroPath t).length ≤ d
  | _, .leaf _ => Nat.zero_le _
  | _, .branch _ next => Nat.succ_le_succ (tci_treeZeroPath_length_le (next false))

theorem tci_tree_eval_eq_of_zero_on_path {Q Out : Type} :
    ∀ {d : Nat} (t : TciQueryTree Q Bool Out d) (f : Q → Bool),
      (∀ q, q ∈ tci_treeZeroPath t → f q = false) →
      t.eval f = t.eval (fun _ => false)
  | _, .leaf _, _, _ => rfl
  | _, .branch q next, f, hf => by
      simp only [TciQueryTree.eval]
      have hq : f q = false := hf q (List.mem_cons_self ..)
      rw [hq]
      exact tci_tree_eval_eq_of_zero_on_path (next false) f
        (fun q' hmem => hf q' (List.mem_cons_of_mem q hmem))

/-- Canonical enumeration of `Fin n` as a `Nodup` list of length `n`. -/
def tci_finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (tci_finList n).map Fin.castSucc ++ [Fin.last n]

theorem tci_finList_length : ∀ n : Nat, (tci_finList n).length = n
  | 0 => rfl
  | n + 1 => by simp [tci_finList, tci_finList_length n]

theorem tci_mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ tci_finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      simp only [tci_finList, List.mem_append, List.mem_map, List.mem_singleton]
      refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, tci_mem_finList j, rfl⟩) i

theorem tci_finList_nodup : ∀ n : Nat, (tci_finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
      unfold tci_finList
      rw [List.nodup_append]
      refine ⟨List.Pairwise.map Fin.castSucc
                (fun _ _ hne h => hne (Fin.castSucc_inj.mp h)) (tci_finList_nodup n),
              List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_singleton] at hx hy
      obtain ⟨j, _, rfl⟩ := hx
      subst hy
      exact Fin.castSucc_ne_last j

/-- Constructive `Classical.choice`-free Boolean list membership test. -/
def tci_memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: tl => if x = a then true else tci_memBool x tl

theorem tci_memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ l : List α, tci_memBool x l = true ↔ x ∈ l
  | [] => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | a :: tl => by
      simp only [tci_memBool, List.mem_cons]
      by_cases hxa : x = a
      · rw [tci_ite_pos hxa]; exact ⟨fun _ => Or.inl hxa, fun _ => rfl⟩
      · rw [tci_ite_neg hxa]
        exact ⟨fun ht => Or.inr ((tci_memBool_eq_true_iff x tl).mp ht),
               fun h => h.elim (fun h1 => absurd h1 hxa) (fun h2 => (tci_memBool_eq_true_iff x tl).mpr h2)⟩

/-- Constructive length lower bound when filtering out a list `bad` of elements from a `Nodup` list. -/
theorem tci_filter_not_mem_length_ge {α : Type} [DecidableEq α] :
    ∀ (xs bad : List α), xs.Nodup →
      xs.length ≤ (xs.filter (fun x => !(tci_memBool x bad))).length + bad.length
  | xs, [], _ => by
      have hfilt : ∀ zs : List α, zs.filter (fun x => !(tci_memBool x ([] : List α))) = zs := by
        intro zs
        induction zs with
        | nil => rfl
        | cons a tl ih =>
            simp only [List.filter_cons, tci_memBool, Bool.not_false, ↓reduceIte]
            exact congrArg (List.cons a) ih
      rw [hfilt xs]; simp
  | xs, b :: bs, hnd => by
      let xs1 := xs.filter (fun x => !(tci_memBool x bs))
      have hnd1 : xs1.Nodup := hnd.filter _
      have ih := tci_filter_not_mem_length_ge xs bs hnd
      have hfilt_eq : ∀ ys : List α,
          ys.filter (fun x => !(tci_memBool x (b :: bs))) =
          (ys.filter (fun x => !(tci_memBool x bs))).filter (fun x => !(decide (x = b))) := by
        intro ys
        induction ys with
        | nil => rfl
        | cons a tl iht =>
            by_cases hab : a = b
            · cases hbs : tci_memBool a bs
              · have h1 : (!(tci_memBool a (b :: bs))) = false := by
                  simp only [tci_memBool, hab, ↓reduceIte, Bool.not_true]
                have h3 : (!(decide (a = b))) = false := by simp [hab]
                simp only [List.filter_cons, h1, hbs, h3, Bool.not_false, Bool.false_eq_true, ↓reduceIte, iht]
              · have h1 : (!(tci_memBool a (b :: bs))) = false := by
                  simp only [tci_memBool, hab, ↓reduceIte, Bool.not_true]
                simp only [List.filter_cons, h1, hbs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, iht]
            · cases hbs : tci_memBool a bs
              · have h1 : (!(tci_memBool a (b :: bs))) = true := by
                  simp only [tci_memBool, hab, ↓reduceIte, hbs, Bool.not_false]
                have h3 : (!(decide (a = b))) = true := by simp [hab]
                simp only [List.filter_cons, h1, hbs, h3, Bool.not_false, ↓reduceIte, iht]
              · have h1 : (!(tci_memBool a (b :: bs))) = false := by
                  simp only [tci_memBool, hab, ↓reduceIte, hbs, Bool.not_true]
                simp only [List.filter_cons, h1, hbs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, iht]
      rw [hfilt_eq xs]
      have hdrop1 : ∀ (ys : List α), ys.Nodup →
          ys.length ≤ (ys.filter (fun x => !(decide (x = b)))).length + 1 := by
        intro ys hndy
        induction ys with
        | nil => simp
        | cons a tl iht =>
            rcases List.nodup_cons.mp hndy with ⟨hna, hndt⟩
            simp only [List.filter_cons]
            by_cases hab : a = b
            · subst hab
              have hnone : ∀ zs : List α, a ∉ zs → zs.filter (fun x => !(decide (x = a))) = zs := by
                intro zs
                induction zs with
                | nil => intro _; rfl
                | cons c cs ihc =>
                    intro hnc
                    have hca : c ≠ a := fun h => hnc (h ▸ List.mem_cons_self ..)
                    have hna' : a ∉ cs := fun h => hnc (List.mem_cons_of_mem c h)
                    simp only [List.filter_cons, hca, decide_false, Bool.not_false, ↓reduceIte, ihc hna']
              rw [hnone tl hna]; simp
            · simp only [hab, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
              have := iht hndt
              omega
      have h1 := hdrop1 xs1 hnd1
      dsimp only [xs1] at h1
      simp only [List.length_cons]
      omega

/-- Exact cardinality count of `true` entries in `Fin n` matching a `Nodup` sublist `S`. -/
theorem tci_count_in_nodup_list {n : Nat} (S : List (Fin n)) (hnd : S.Nodup) :
    htFinSumNat (fun i : Fin n => if tci_memBool i S then 1 else 0) = S.length := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      htFinSumNat (fun i : Fin n => if tci_memBool i l then 1 else 0) = l.length := by
    intro l
    induction l with
    | nil =>
        intro _
        exact htFinSumNat_eq_zero (fun _ => rfl)
    | cons a tl ih =>
        intro hnd'
        rcases List.nodup_cons.mp hnd' with ⟨hna, hndt⟩
        have hsplit : ∀ i : Fin n,
            (if tci_memBool i (a :: tl) then 1 else 0) =
              (if i = a then 1 else 0) + (if tci_memBool i tl then 1 else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia
            have hhead : tci_memBool i (i :: tl) = true := by
              simp only [tci_memBool, ↓reduceIte]
            have hnt : tci_memBool i tl = false := by
              cases hb : tci_memBool i tl
              · rfl
              · exact absurd ((tci_memBool_eq_true_iff i tl).mp hb) hna
            simp only [hhead, hnt, ↓reduceIte, Bool.false_eq_true]
          · have hhead : tci_memBool i (a :: tl) = tci_memBool i tl := by
              simp only [tci_memBool, hia, ↓reduceIte]
            simp only [hhead, hia, ↓reduceIte, Nat.zero_add]
        rw [htFinSumNat_congr hsplit, htFinSumNat_add, htFinSumNat_single, ih hndt]
        simp [Nat.add_comm]
  exact haux S hnd

theorem tci_phaseSum_eq_sub_twice_true_count {m : Nat} (f : (Fin m → Bool) → Bool) :
    phaseSum f =
      (2 ^ m : Int) - 2 * (htFinSumNat (fun i : Fin (2 ^ m) => if f (decodeBits i) then 1 else 0) : Int) := by
  have hcube : phaseSum f = finSum (fun i : Fin (2 ^ m) => bsign (f (decodeBits i))) :=
    cubeSum_eq_finSum (R := Int) (fun x => bsign (f x))
  rw [hcube]
  have haux : ∀ {n : Nat} (g : Fin n → Bool),
      finSum (fun i : Fin n => bsign (g i)) =
        (n : Int) - 2 * (htFinSumNat (fun i : Fin n => if g i then 1 else 0) : Int) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro g
        simp only [finSum, htFinSumNat]
        rw [ih (fun i => g i.castSucc)]
        cases g (Fin.last n) <;> simp [bsign] <;> omega
  have := haux (fun i : Fin (2 ^ m) => f (decodeBits i))
  simpa using this

/-- **Constructive Adversary Witness (`tci_exists_balanced_agreeing_on_list`)**:
    Given `m ≥ 1` and any list `L` of `≤ 2^(m-1)` queried inputs in `Fin m → Bool`, constructs an
    explicit **balanced** function `f_bal` that vanishes identically on `L` -/
theorem tci_exists_balanced_agreeing_on_list {m : Nat} (hm : 1 ≤ m)
    (L : List (Fin m → Bool)) (hL : L.length ≤ 2 ^ (m - 1)) :
    ∃ f_bal : (Fin m → Bool) → Bool,
      tci_IsBalanced f_bal ∧ ∀ x, x ∈ L → f_bal x = false := by
  let badIdx : List (Fin (2 ^ m)) := L.map encodeBits
  let avail : List (Fin (2 ^ m)) := (tci_finList (2 ^ m)).filter (fun i => !(tci_memBool i badIdx))
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.pow_succ]; omega
  have havail_ge : 2 ^ (m - 1) ≤ avail.length := by
    have hge := tci_filter_not_mem_length_ge (tci_finList (2 ^ m)) badIdx (tci_finList_nodup (2 ^ m))
    rw [tci_finList_length] at hge
    have hbadlen : badIdx.length = L.length := List.length_map ..
    dsimp only [avail]
    omega
  let S : List (Fin (2 ^ m)) := avail.take (2 ^ (m - 1))
  have hS_len : S.length = 2 ^ (m - 1) := by
    dsimp only [S]
    rw [List.length_take]
    exact Nat.min_eq_left havail_ge
  have hS_nd : S.Nodup := ((tci_finList_nodup (2 ^ m)).filter _).take
  let f_bal : (Fin m → Bool) → Bool := fun x => tci_memBool (encodeBits x) S
  refine ⟨f_bal, ?_, fun x hx => ?_⟩
  · unfold tci_IsBalanced
    rw [tci_phaseSum_eq_sub_twice_true_count]
    have hcnt : htFinSumNat (fun i : Fin (2 ^ m) => if f_bal (decodeBits i) then 1 else 0) =
        2 ^ (m - 1) := by
      have hcongr : ∀ i : Fin (2 ^ m),
          (if f_bal (decodeBits i) then 1 else 0) = (if tci_memBool i S then 1 else 0) := by
        intro i
        have hb : f_bal (decodeBits i) = tci_memBool i S := by
          dsimp only [f_bal]; rw [encodeBits_decodeBits]
        simp only [hb]
      rw [htFinSumNat_congr hcongr, tci_count_in_nodup_list S hS_nd, hS_len]
    rw [hcnt]
    have h2m_int : (2 ^ m : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by
      have : (2 ^ m : Nat) = 2 * 2 ^ (m - 1) := by omega
      exact_mod_cast this
    omega
  · dsimp only [f_bal]
    have hnot : encodeBits x ∉ S := by
      intro hmem
      have hav : encodeBits x ∈ avail := List.mem_of_mem_take hmem
      have hflt := (List.mem_filter.mp hav).2
      have hbad : encodeBits x ∈ badIdx := List.mem_map.mpr ⟨x, hx, rfl⟩
      have hmb : tci_memBool (encodeBits x) badIdx = true := (tci_memBool_eq_true_iff _ _).mpr hbad
      rw [hmb] at hflt
      exact Bool.noConfusion hflt
    cases hb : tci_memBool (encodeBits x) S
    · rfl
    · exact absurd ((tci_memBool_eq_true_iff (encodeBits x) S).mp hb) hnot

/-- **Skin Quantum Speedup vs. Classical Catalytic Collapse (`tci_skin_hadamard_parity_separation`)**:
    For every `m ≥ 1` (`D_S = 2^m`):
    1. **1-Query Quantum Skin Upper Bound**: the `m`-qubit unitary `tci_skinDJUnitary f` uses
       **1 phase query** and decides `tci_DJPromise` with exact probability `1` on constant `f`
       and exact probability `0` on balanced `f`
    2. **`CL` Exponential Lower Bound**: no deterministic classical catalytic query machine `M`
       with **arbitrary** bulk catalyst size `D_bulk > 0` and average (or worst-case) query budget
       `T ≤ 2^(m - 1)` can decide `tci_DJPromise` -/
theorem tci_skin_hadamard_parity_separation (m : Nat) (hm : 1 ≤ m) :
    (∀ f : (Fin m → Bool) → Bool,
      IsUnitaryMat (tci_skinDJUnitary f) ∧
      (tci_IsConstant f → normSq (tci_skinDJUnitary f (zeroIdx m) (zeroIdx m)) = 1) ∧
      (tci_IsBalanced f → normSq (tci_skinDJUnitary f (zeroIdx m) (zeroIdx m)) = 0)) ∧
    (∀ {S : Type} {D_bulk T : Nat}, 0 < D_bulk →
      T ≤ 2 ^ (m - 1) →
      ∀ (M : TciClassicalCatQueryMachine (Fin m → Bool) Bool S D_bulk)
        (T_of : Fin D_bulk → Nat),
        htFinSumNat T_of ≤ T * D_bulk →
        ¬ (∀ (f : (Fin m → Bool) → Bool), tci_DJPromise f → ∀ τ : Fin D_bulk,
          M.exec f (T_of τ) (M.s0, τ) = some (tci_djBit f, τ))) := by
  refine ⟨fun f => ⟨tci_skinDJUnitary_unitary f, (tci_skin_dj_1query_exact f).2.1,
    (tci_skin_dj_1query_exact f).2.2⟩, ?_⟩
  intro S D_bulk T hD hTle M T_of hAvg hDecide
  obtain ⟨tree, htree⟩ :=
    tci_classical_catalytic_query_collapse hD M tci_DJPromise tci_djBit T_of hAvg hDecide
  let L := tci_treeZeroPath tree
  have hL : L.length ≤ 2 ^ (m - 1) := Nat.le_trans (tci_treeZeroPath_length_le tree) hTle
  obtain ⟨f_bal, hbal, hzero⟩ := tci_exists_balanced_agreeing_on_list hm L hL
  have hConstProm : tci_DJPromise (fun _ : Fin m → Bool => false) :=
    Or.inl (Or.inl (fun _ => rfl))
  have hBalProm : tci_DJPromise f_bal := Or.inr hbal
  have heq : tree.eval f_bal = tree.eval (fun _ => false) :=
    tci_tree_eval_eq_of_zero_on_path tree f_bal hzero
  rw [htree f_bal hBalProm, htree (fun _ => false) hConstProm,
      tci_djBit_of_balanced hbal, tci_djBit_of_const (Or.inl (fun _ => rfl))] at heq
  exact Bool.noConfusion heq

end SkinQuantumSpeedup

/-! #### 1F. Simultaneous dominance: `BQSkinCL` Strictly Dominates both `CL` and Exact Coherent `QCL` -/

section GrandUnificationBQSkinCL

/-- Product oracle `O_joint = (O_match, f_skin)` pairing the matching involution slice
    `OracleSlice N0 M` with a Deutsch–Jozsa skin oracle `f_skin : (Fin m → Bool) → Bool`. -/
structure TciProductOracle (N0 M m : Nat) where
  matchOracle : OracleSlice N0 M
  skinOracle : (Fin m → Bool) → Bool

/-- Unified query type for the product oracle `(O_match, f_skin)`. -/
abbrev TciProductQuery (N0 M m : Nat) :=
  Sum (Sum (Fin N0 ⊕ Fin M) (Fin N0 ⊕ Fin M)) (Fin m → Bool)

/-- Unified answer type for the product oracle `(O_match, f_skin)`. -/
abbrev TciProductAnswer (N0 M : Nat) :=
  Sum (Sum (Option Bool) (Fin N0 ⊕ Fin M)) Bool

/-- Oracle dispatch function for `TciProductOracle N0 M m`. -/
def TciProductOracle.query {N0 M m : Nat} (O : TciProductOracle N0 M m) :
    TciProductQuery N0 M m → TciProductAnswer N0 M
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (O.matchOracle.oAns x))
  | Sum.inl (Sum.inr x) => Sum.inl (Sum.inr (O.matchOracle.oPi x))
  | Sum.inr x => Sum.inr (O.skinOracle x)

/-- Joint promise: the skin oracle satisfies the Deutsch–Jozsa constant-vs-balanced promise. -/
def tci_jointPromise {N0 M m : Nat} (O : TciProductOracle N0 M m) : Prop :=
  tci_DJPromise O.skinOracle

/-- Joint XOR decision bit: `O.matchOracle.a_bit ⊕ tci_djBit(O.skinOracle)`. -/
def tci_jointBit {N0 M m : Nat} (O : TciProductOracle N0 M m) : Bool :=
  xor O.matchOracle.a_bit (tci_djBit O.skinOracle)

theorem tci_normSq_eq_zero {R : Type} [LinearOrderedCommRing R] (z : ComplexPair R)
    (hz : normSq z = 0) : z = 0 := by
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

/-- A unitary column with a unit-modulus entry at row `k` vanishes at every other row. -/
theorem tci_unitary_col_concentrated {R : Type} [LinearOrderedCommRing R] {D : Nat}
    {U : Mat D D (ComplexPair R)} (hU : IsUnitaryMat U) (k j : Fin D)
    (hk : normSq (U k j) = 1) : ∀ d, d ≠ k → U d j = 0 := by
  have hpt : ∀ z : ComplexPair R, (conj z * z).re = normSq z := fun z => by
    show _ = z.re * z.re + z.im * z.im
    simp; poly_ring_r
  have hcol : finSum (fun d => normSq (U d j)) = 1 := by
    have h := congrFun (congrFun hU.1 j) j
    unfold matMul cAdjoint matId at h
    rw [tci_ite_pos rfl] at h
    have hre := congrArg ComplexPair.re h
    rw [tci_re_finSum] at hre
    rw [← finSum_congr (fun d => hpt (U d j)), hre]
    rfl
  let rest : R := finSum (fun d => if d = k then 0 else normSq (U d j))
  have hsplit : finSum (fun d => normSq (U d j)) =
      finSum (fun d => if d = k then normSq (U k j) else 0) + rest := by
    rw [← finSum_add]
    exact finSum_congr (fun d => by
      by_cases h : d = k
      · subst h; rw [tci_ite_pos rfl, tci_ite_pos rfl, add_zero]
      · rw [tci_ite_neg h, tci_ite_neg h, zero_add])
  rw [hcol, finSum_single, hk] at hsplit
  have hrest : rest = 0 := by
    have e : rest = (1 + rest) + -1 := by poly_ring_r
    rw [e, ← hsplit]; poly_ring_r
  have hall := (finSum_eq_zero_iff_forall_eq_zero_of_nonneg (fun d => by
    by_cases h : d = k
    · rw [tci_ite_pos h]; exact le_refl 0
    · rw [tci_ite_neg h]; exact normSq_nonneg _)).1 hrest
  intro d hd
  have h0 := hall d
  rw [tci_ite_neg hd] at h0
  exact tci_normSq_eq_zero _ h0

/-- Support of the Deutsch–Jozsa output `U_DJ(f) |0^m⟩` under the promise: it is concentrated on
    `|0^m⟩` for constant `f` and orthogonal to `|0^m⟩` for balanced `f`. -/
theorem tci_skinDJ_support {m : Nat} (f : (Fin m → Bool) → Bool) (hP : tci_DJPromise f) :
    ∀ a : Fin (2 ^ m), decide (a = zeroIdx m) = !(tci_djBit f) →
      cMatVec (tci_skinDJUnitary f) (stdKet (zeroIdx m)) a = 0 := by
  intro a ha
  rw [tci_cMatVec_stdKet]
  show tci_skinDJUnitary f a (zeroIdx m) = 0
  rcases hP with hc | hb
  · rw [tci_djBit_of_const hc] at ha
    exact tci_unitary_col_concentrated (tci_skinDJUnitary_unitary f) (zeroIdx m) (zeroIdx m)
      ((tci_skin_dj_1query_exact f).2.1 hc) a (of_decide_eq_false ha)
  · rw [tci_djBit_of_balanced hb] at ha
    have heq : a = zeroIdx m := of_decide_eq_true ha
    subst heq
    exact tci_normSq_eq_zero _ ((tci_skin_dj_1query_exact f).2.2 hb)

/-- Decoding of the bulk register `Fin (N0 + M)` as `Fin N0 ⊕ Fin M`. -/
def tci_bulkDecode {N0 M : Nat} (τ : Fin (N0 + M)) : Fin N0 ⊕ Fin M :=
  if h : τ.val < N0 then Sum.inl ⟨τ.val, h⟩ else Sum.inr ⟨τ.val - N0, by have := τ.isLt; omega⟩

/-- First index `< n` at which `f` is `true` (`n` if there is none). -/
def tci_firstTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if tci_firstTrue f n < n then tci_firstTrue f n else if f n then n else n + 1

theorem tci_firstTrue_spec (f : Nat → Bool) : ∀ n : Nat,
    tci_firstTrue f n ≤ n ∧ (∀ r, r < tci_firstTrue f n → f r = false) ∧
      (tci_firstTrue f n < n → f (tci_firstTrue f n) = true)
  | 0 => ⟨Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => by
      obtain ⟨h1, h2, h3⟩ := tci_firstTrue_spec f n
      have hdef : tci_firstTrue f (n + 1) =
          if tci_firstTrue f n < n then tci_firstTrue f n else if f n then n else n + 1 := rfl
      rw [hdef]
      by_cases hlt : tci_firstTrue f n < n
      · rw [tci_ite_pos hlt]
        exact ⟨by omega, h2, fun _ => h3 hlt⟩
      · rw [tci_ite_neg hlt]
        have heq : tci_firstTrue f n = n := by omega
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

theorem tci_firstTrue_lt (f : Nat → Bool) (n r : Nat) (hr : r < n) (hfr : f r = true) :
    tci_firstTrue f n < n := by
  obtain ⟨h1, h2, _⟩ := tci_firstTrue_spec f n
  by_cases hlt : tci_firstTrue f n < n
  · exact hlt
  · have heq : tci_firstTrue f n = n := by omega
    have := h2 r (by omega)
    rw [hfr] at this; exact Bool.noConfusion this

theorem tci_oAns_some_eq {N0 M : Nat} (O : OracleSlice N0 M) (x : Fin N0 ⊕ Fin M) (b : Bool)
    (h : O.oAns x = some b) : b = O.a_bit := by
  cases x with
  | inr _ => simp [OracleSlice.oAns] at h
  | inl u =>
      simp only [OracleSlice.oAns] at h
      cases hm : O.matchMap u with
      | none => rw [hm] at h; exact (Option.some.inj h).symm
      | some _ => rw [hm] at h; simp at h

/-! ##### In-bulk reversible sweep controller

The controller below has a constant number of classical skin states. The sweep counter is stored
inside the bulk catalyst: every matched bulk configuration (`O_ans(τ) = ⊥`) is compressed through
the matching into a pair `(c, s) : Fin 2 × Fin M`, which frees an in-bulk counter
`r : Fin (M + 1)`; the triple is packed into the first `2M(M+1)` bulk indices. -/

/-- Encoding `Fin N0 ⊕ Fin M → Fin (N0 + M)`, inverse to `tci_bulkDecode`. -/
def tci_bulkEncode {N0 M : Nat} : Fin N0 ⊕ Fin M → Fin (N0 + M)
  | Sum.inl u => ⟨u.val, by have := u.isLt; omega⟩
  | Sum.inr s => ⟨N0 + s.val, by have := s.isLt; omega⟩

theorem tci_bulkDecode_encode {N0 M : Nat} (x : Fin N0 ⊕ Fin M) :
    tci_bulkDecode (tci_bulkEncode x) = x := by
  cases x with
  | inl u =>
      unfold tci_bulkEncode tci_bulkDecode
      rw [tci_dite_pos u.isLt]
  | inr s =>
      unfold tci_bulkEncode tci_bulkDecode
      rw [tci_dite_neg (show ¬ (N0 + s.val < N0) by omega)]
      exact congrArg Sum.inr (Fin.ext (show N0 + s.val - N0 = s.val by omega))

theorem tci_bulkEncode_decode {N0 M : Nat} (τ : Fin (N0 + M)) :
    tci_bulkEncode (tci_bulkDecode τ) = τ := by
  unfold tci_bulkDecode
  by_cases h : τ.val < N0
  · rw [tci_dite_pos h]; rfl
  · rw [tci_dite_neg h]
    exact Fin.ext (show N0 + (τ.val - N0) = τ.val by omega)

/-- Packed-counter region: the first `2M(M+1)` bulk indices. -/
def tci_packBulk {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (i : Fin ((2 * M) * (M + 1))) : Fin (N0 + M) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hPack⟩

def tci_unpackBulk {N0 M : Nat} (τ : Fin (N0 + M)) : Option (Fin ((2 * M) * (M + 1))) :=
  if h : τ.val < (2 * M) * (M + 1) then some ⟨τ.val, h⟩ else none

theorem tci_unpackBulk_pack {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (i : Fin ((2 * M) * (M + 1))) : tci_unpackBulk (tci_packBulk hPack i) = some i := by
  unfold tci_unpackBulk tci_packBulk
  rw [tci_dite_pos i.isLt]

theorem tci_packBulk_of_unpack {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    {τ : Fin (N0 + M)} {i : Fin ((2 * M) * (M + 1))} (h : tci_unpackBulk τ = some i) :
    tci_packBulk hPack i = τ := by
  unfold tci_unpackBulk at h
  by_cases hl : τ.val < (2 * M) * (M + 1)
  · rw [tci_dite_pos hl] at h
    have h' := Option.some.inj h
    subst h'; rfl
  · rw [tci_dite_neg hl] at h; cases h

/-- Packed bulk index `(c, s, r)` with `cs = (c, s) : Fin (2 * M)` and in-bulk counter `r`. -/
def tci_sweepPack {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (cs : Fin (2 * M)) (r : Fin (M + 1)) : Fin (N0 + M) :=
  tci_packBulk hPack (encodePair (cs, r))

theorem tci_unpackBulk_sweepPack {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (cs : Fin (2 * M)) (r : Fin (M + 1)) :
    tci_unpackBulk (tci_sweepPack hPack cs r) = some (encodePair (cs, r)) :=
  tci_unpackBulk_pack hPack _

/-- Answer oracle on the sweep point `r` (`⊥` outside `Fin N0`). -/
def tci_sweepQuery {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat) : Option Bool :=
  if h : r < N0 then O.oAns (Sum.inl ⟨r, h⟩) else none

/-- Sweep predicate: the sweep point `r` is unmatched (`O_ans (inl r) ≠ ⊥`). -/
def tci_sweepHit {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat) : Bool :=
  (tci_sweepQuery O r).isSome

theorem tci_sweepQuery_some_eq {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat) (b : Bool)
    (h : tci_sweepQuery O r = some b) : b = O.a_bit := by
  unfold tci_sweepQuery at h
  by_cases hr : r < N0
  · rw [tci_dite_pos hr] at h; exact tci_oAns_some_eq O _ b h
  · rw [tci_dite_neg hr] at h; cases h

theorem tci_sweepQuery_of_hit {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat)
    (h : tci_sweepHit O r = true) : tci_sweepQuery O r = some O.a_bit := by
  unfold tci_sweepHit at h
  cases hq : tci_sweepQuery O r with
  | none => rw [hq] at h; exact Bool.noConfusion h
  | some b => rw [tci_sweepQuery_some_eq O r b hq]

theorem tci_sweepQuery_of_miss {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat)
    (h : tci_sweepHit O r = false) : tci_sweepQuery O r = none := by
  unfold tci_sweepHit at h
  cases hq : tci_sweepQuery O r with
  | none => rfl
  | some b => rw [hq] at h; exact Bool.noConfusion h

/-- First unmatched sweep point `r* = min {r ≤ M : O_ans (inl r) ≠ ⊥}`. -/
def tci_sweepFirst {N0 M : Nat} (O : OracleSlice N0 M) : Nat :=
  tci_firstTrue (tci_sweepHit O) (M + 1)

theorem tci_sweepFirst_le {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M) :
    tci_sweepFirst O ≤ M := by
  obtain ⟨r, hr⟩ := O.exists_unmatched_in_prefix hMN
  have h := tci_firstTrue_lt (tci_sweepHit O) (M + 1) r.val r.isLt (by
    unfold tci_sweepHit tci_sweepQuery
    rw [tci_dite_pos (show r.val < N0 by omega), hr]; rfl)
  unfold tci_sweepFirst; omega

theorem tci_sweepFirst_hit {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M) :
    tci_sweepQuery O (tci_sweepFirst O) = some O.a_bit := by
  have hle := tci_sweepFirst_le hMN O
  exact tci_sweepQuery_of_hit O _ ((tci_firstTrue_spec _ _).2.2 (by unfold tci_sweepFirst at hle; omega))

theorem tci_sweepFirst_miss {N0 M : Nat} (O : OracleSlice N0 M) (r : Nat) (hr : r < tci_sweepFirst O) :
    tci_sweepQuery O r = none :=
  tci_sweepQuery_of_miss O r ((tci_firstTrue_spec _ _).2.1 r hr)

/-- In-place compression of a matched bulk configuration: `inr s ↦ (0, s)` and
    `inl u ↦ (1, φ(u))` for matched `u`; unmatched configurations have no image. -/
def tci_compress {N0 M : Nat} (O : OracleSlice N0 M) (τ : Fin (N0 + M)) : Option (Fin (2 * M)) :=
  match tci_bulkDecode τ with
  | Sum.inr s => some (encodePair ((0 : Fin 2), s))
  | Sum.inl u =>
      match O.matchMap u with
      | some s => some (encodePair ((1 : Fin 2), s))
      | none => none

/-- Uncompression `(0, s) ↦ inr s` and `(1, s) ↦ inl φ⁻¹(s)`. -/
def tci_uncompress {N0 M : Nat} (O : OracleSlice N0 M) (cs : Fin (2 * M)) : Option (Fin (N0 + M)) :=
  if (splitIdx cs).1.val = 0 then some (tci_bulkEncode (Sum.inr (splitIdx cs).2))
  else
    match O.invMatch (splitIdx cs).2 with
    | some u => some (tci_bulkEncode (Sum.inl u))
    | none => none

theorem tci_compress_iff {N0 M : Nat} (O : OracleSlice N0 M) (τ : Fin (N0 + M)) (cs : Fin (2 * M)) :
    tci_compress O τ = some cs ↔ tci_uncompress O cs = some τ := by
  constructor
  · intro h
    unfold tci_compress at h
    have hτ : τ = tci_bulkEncode (tci_bulkDecode τ) := (tci_bulkEncode_decode τ).symm
    generalize tci_bulkDecode τ = x at h hτ
    subst hτ
    cases x with
    | inr s =>
        have hcs := (Option.some.inj h).symm
        subst hcs
        unfold tci_uncompress
        rw [splitIdx_encodePair]; rfl
    | inl u =>
        cases hm : O.matchMap u with
        | none => simp only [hm] at h; cases h
        | some s =>
            simp only [hm, Option.some.injEq] at h
            subst h
            unfold tci_uncompress
            rw [splitIdx_encodePair, tci_ite_neg (show (1 : Fin 2).val ≠ 0 by decide)]
            simp only [O.match_inv u s hm]
  · intro h
    unfold tci_uncompress at h
    have hcs : cs = encodePair ((splitIdx cs).1, (splitIdx cs).2) := (encodePair_splitIdx cs).symm
    generalize (splitIdx cs).1 = c at h hcs
    generalize (splitIdx cs).2 = s at h hcs
    subst hcs
    by_cases hc : c.val = 0
    · rw [tci_ite_pos hc] at h
      have hτ := (Option.some.inj h)
      subst hτ
      unfold tci_compress
      rw [tci_bulkDecode_encode]
      have hc0 : c = 0 := Fin.ext hc
      subst hc0; rfl
    · rw [tci_ite_neg hc] at h
      cases hi : O.invMatch s with
      | none => rw [hi] at h; simp at h
      | some u =>
          rw [hi] at h
          have hτ := (Option.some.inj h)
          subst hτ
          unfold tci_compress
          rw [tci_bulkDecode_encode]
          have hc1 : c = 1 := Fin.ext (by have := c.isLt; show c.val = 1; omega)
          subst hc1
          simp only [O.inv_match s u hi]

theorem tci_compress_none {N0 M : Nat} (O : OracleSlice N0 M) (τ : Fin (N0 + M))
    (h : tci_compress O τ = none) : O.oAns (tci_bulkDecode τ) = some O.a_bit := by
  unfold tci_compress at h
  generalize tci_bulkDecode τ = x at h ⊢
  cases x with
  | inr s => cases h
  | inl u =>
      cases hm : O.matchMap u with
      | none => simp only [OracleSlice.oAns, hm]
      | some s => simp only [hm] at h; cases h

/-- Controller phases: start, forward sweep, backward sweep carrying the answer, halted. -/
inductive TciSweepPhase where
  | start
  | fwd
  | bwd (a : Bool)
  | halt (a : Bool)
  deriving DecidableEq

def TciSweepPhase.idx : TciSweepPhase → Fin 6
  | .start => 0
  | .fwd => 1
  | .bwd false => 2
  | .bwd true => 3
  | .halt false => 4
  | .halt true => 5

def TciSweepPhase.ofIdx (i : Fin 6) : TciSweepPhase :=
  match i.val with
  | 0 => .start
  | 1 => .fwd
  | 2 => .bwd false
  | 3 => .bwd true
  | 4 => .halt false
  | _ => .halt true

theorem TciSweepPhase.ofIdx_idx (p : TciSweepPhase) : TciSweepPhase.ofIdx p.idx = p := by
  cases p with
  | start => rfl
  | fwd => rfl
  | bwd a => cases a <;> rfl
  | halt a => cases a <;> rfl

theorem TciSweepPhase.idx_ofIdx (i : Fin 6) : (TciSweepPhase.ofIdx i).idx = i := by
  revert i; decide

def TciSweepPhase.isHalt : TciSweepPhase → Bool
  | .halt _ => true
  | _ => false

/-- Successor relation of the in-bulk sweep controller on `(phase, bulk)`. -/
def tci_sweepSucc {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M) :
    TciSweepPhase × Fin (N0 + M) → Option (TciSweepPhase × Fin (N0 + M))
  | (.start, τ) =>
      match tci_compress O τ with
      | some cs => some (.fwd, tci_sweepPack hPack cs 0)
      | none =>
          match O.oAns (tci_bulkDecode τ) with
          | some a => some (.halt a, τ)
          | none => none
  | (.fwd, τ) =>
      match tci_unpackBulk τ with
      | none => none
      | some i =>
          match tci_sweepQuery O (splitIdx i).2.val with
          | some a => some (.bwd a, τ)
          | none =>
              if h : (splitIdx i).2.val < M then
                some (.fwd, tci_sweepPack hPack (splitIdx i).1 ⟨(splitIdx i).2.val + 1, by omega⟩)
              else none
  | (.bwd a, τ) =>
      match tci_unpackBulk τ with
      | none => none
      | some i =>
          if (splitIdx i).2.val = 0 then
            match tci_uncompress O (splitIdx i).1 with
            | some τ0 => some (.halt a, τ0)
            | none => none
          else
            match tci_sweepQuery O ((splitIdx i).2.val - 1) with
            | none => some (.bwd a, tci_sweepPack hPack (splitIdx i).1
                ⟨(splitIdx i).2.val - 1, by have := (splitIdx i).2.isLt; omega⟩)
            | some _ => none
  | (.halt _, _) => none

/-- Predecessor relation of the in-bulk sweep controller (inverse of `tci_sweepSucc`). -/
def tci_sweepPred {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M) :
    TciSweepPhase × Fin (N0 + M) → Option (TciSweepPhase × Fin (N0 + M))
  | (.start, _) => none
  | (.fwd, τ) =>
      match tci_unpackBulk τ with
      | none => none
      | some i =>
          if (splitIdx i).2.val = 0 then
            match tci_uncompress O (splitIdx i).1 with
            | some τ0 => some (.start, τ0)
            | none => none
          else
            match tci_sweepQuery O ((splitIdx i).2.val - 1) with
            | none => some (.fwd, tci_sweepPack hPack (splitIdx i).1
                ⟨(splitIdx i).2.val - 1, by have := (splitIdx i).2.isLt; omega⟩)
            | some _ => none
  | (.bwd a, τ) =>
      match tci_unpackBulk τ with
      | none => none
      | some i =>
          match tci_sweepQuery O (splitIdx i).2.val with
          | some a' => if a' = a then some (.fwd, τ) else none
          | none =>
              if h : (splitIdx i).2.val < M then
                some (.bwd a, tci_sweepPack hPack (splitIdx i).1 ⟨(splitIdx i).2.val + 1, by omega⟩)
              else none
  | (.halt a, τ) =>
      match tci_compress O τ with
      | some cs => some (.bwd a, tci_sweepPack hPack cs 0)
      | none =>
          match O.oAns (tci_bulkDecode τ) with
          | some a' => if a' = a then some (.start, τ) else none
          | none => none

theorem tci_sweepSucc_pred {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (x y : TciSweepPhase × Fin (N0 + M)) (h : tci_sweepSucc hPack O x = some y) :
    tci_sweepPred hPack O y = some x := by
  rcases x with ⟨ph, τ⟩
  cases ph with
  | start =>
      simp only [tci_sweepSucc] at h
      cases hc : tci_compress O τ with
      | some cs =>
          simp only [hc, Option.some.injEq] at h
          subst h
          have hu := (tci_compress_iff O τ cs).1 hc
          simp [tci_sweepPred, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hu]
      | none =>
          simp only [hc] at h
          cases ho : O.oAns (tci_bulkDecode τ) with
          | none => simp only [ho] at h; cases h
          | some a =>
              simp only [ho, Option.some.injEq] at h
              subst h
              simp [tci_sweepPred, hc, ho]
  | fwd =>
      simp only [tci_sweepSucc] at h
      cases hu : tci_unpackBulk τ with
      | none => simp only [hu] at h; cases h
      | some i =>
          have hτ := tci_packBulk_of_unpack hPack hu
          subst hτ
          obtain ⟨⟨cs, r⟩, rfl⟩ : ∃ p, i = encodePair p := ⟨splitIdx i, (encodePair_splitIdx i).symm⟩
          simp only [tci_unpackBulk_pack, splitIdx_encodePair] at h
          cases hq : tci_sweepQuery O r.val with
          | some a =>
              simp only [hq, Option.some.injEq] at h
              subst h
              simp [tci_sweepPred, tci_unpackBulk_pack, splitIdx_encodePair, hq]
          | none =>
              simp only [hq] at h
              by_cases hr : r.val < M
              · simp only [hr, ↓reduceDIte, Option.some.injEq] at h
                subst h
                simp [tci_sweepPred, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hq]
              · simp only [hr, ↓reduceDIte] at h; cases h
  | bwd a =>
      simp only [tci_sweepSucc] at h
      cases hu : tci_unpackBulk τ with
      | none => simp only [hu] at h; cases h
      | some i =>
          have hτ := tci_packBulk_of_unpack hPack hu
          subst hτ
          obtain ⟨⟨cs, r⟩, rfl⟩ : ∃ p, i = encodePair p := ⟨splitIdx i, (encodePair_splitIdx i).symm⟩
          simp only [tci_unpackBulk_pack, splitIdx_encodePair] at h
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceIte] at h
            cases hun : tci_uncompress O cs with
            | none => simp only [hun] at h; cases h
            | some τ0 =>
                simp only [hun, Option.some.injEq] at h
                subst h
                have hc := (tci_compress_iff O τ0 cs).2 hun
                have hr : r = 0 := Fin.ext hr0
                subst hr
                simp [tci_sweepPred, hc, tci_sweepPack]
          · simp only [hr0, ↓reduceIte] at h
            cases hq : tci_sweepQuery O (r.val - 1) with
            | some _ => simp only [hq] at h; cases h
            | none =>
                simp only [hq, Option.some.injEq] at h
                subst h
                have hlt : r.val - 1 < M := by have := r.isLt; omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                simp [tci_sweepPred, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hq, hlt,
                  hr1]
  | halt a => simp [tci_sweepSucc] at h

theorem tci_sweepPred_succ {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (x y : TciSweepPhase × Fin (N0 + M)) (h : tci_sweepPred hPack O y = some x) :
    tci_sweepSucc hPack O x = some y := by
  rcases y with ⟨ph, τ⟩
  cases ph with
  | start => simp [tci_sweepPred] at h
  | fwd =>
      simp only [tci_sweepPred] at h
      cases hu : tci_unpackBulk τ with
      | none => simp only [hu] at h; cases h
      | some i =>
          have hτ := tci_packBulk_of_unpack hPack hu
          subst hτ
          obtain ⟨⟨cs, r⟩, rfl⟩ : ∃ p, i = encodePair p := ⟨splitIdx i, (encodePair_splitIdx i).symm⟩
          simp only [tci_unpackBulk_pack, splitIdx_encodePair] at h
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceIte] at h
            cases hun : tci_uncompress O cs with
            | none => simp only [hun] at h; cases h
            | some τ0 =>
                simp only [hun, Option.some.injEq] at h
                subst h
                have hc := (tci_compress_iff O τ0 cs).2 hun
                have hr : r = 0 := Fin.ext hr0
                subst hr
                simp [tci_sweepSucc, hc, tci_sweepPack]
          · simp only [hr0, ↓reduceIte] at h
            cases hq : tci_sweepQuery O (r.val - 1) with
            | some _ => simp only [hq] at h; cases h
            | none =>
                simp only [hq, Option.some.injEq] at h
                subst h
                have hlt : r.val - 1 < M := by have := r.isLt; omega
                have hr1 : r.val - 1 + 1 = r.val := by omega
                simp [tci_sweepSucc, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hq, hlt,
                  hr1]
  | bwd a =>
      simp only [tci_sweepPred] at h
      cases hu : tci_unpackBulk τ with
      | none => simp only [hu] at h; cases h
      | some i =>
          have hτ := tci_packBulk_of_unpack hPack hu
          subst hτ
          obtain ⟨⟨cs, r⟩, rfl⟩ : ∃ p, i = encodePair p := ⟨splitIdx i, (encodePair_splitIdx i).symm⟩
          simp only [tci_unpackBulk_pack, splitIdx_encodePair] at h
          cases hq : tci_sweepQuery O r.val with
          | some a' =>
              simp only [hq] at h
              by_cases ha : a' = a
              · subst ha
                simp only [↓reduceIte, Option.some.injEq] at h
                subst h
                simp [tci_sweepSucc, tci_unpackBulk_pack, splitIdx_encodePair, hq]
              · simp only [ha, ↓reduceIte] at h; cases h
          | none =>
              simp only [hq] at h
              by_cases hr : r.val < M
              · simp only [hr, ↓reduceDIte, Option.some.injEq] at h
                subst h
                simp [tci_sweepSucc, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hq]
              · simp only [hr, ↓reduceDIte] at h; cases h
  | halt a =>
      simp only [tci_sweepPred] at h
      cases hc : tci_compress O τ with
      | some cs =>
          simp only [hc, Option.some.injEq] at h
          subst h
          have hu := (tci_compress_iff O τ cs).1 hc
          simp [tci_sweepSucc, tci_sweepPack, tci_unpackBulk_pack, splitIdx_encodePair, hu]
      | none =>
          simp only [hc] at h
          cases ho : O.oAns (tci_bulkDecode τ) with
          | none => simp only [ho] at h; cases h
          | some a' =>
              simp only [ho] at h
              by_cases ha : a' = a
              · subst ha
                simp only [↓reduceIte, Option.some.injEq] at h
                subst h
                simp [tci_sweepSucc, hc, ho]
              · simp only [ha, ↓reduceIte] at h; cases h

theorem tci_sweepSucc_ne_start {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (x y : TciSweepPhase × Fin (N0 + M))
    (h : tci_sweepSucc hPack O x = some y) : y.1 ≠ .start := by
  intro hy
  have hp := tci_sweepSucc_pred hPack O x y h
  rcases y with ⟨p, τ⟩
  simp only at hy
  subst hy
  simp [tci_sweepPred] at hp

/-- Half-step involution pairing `(x, false)` with `(succ x, true)`; unpaired states are fixed. -/
def tci_sweepIota {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M) :
    (TciSweepPhase × Fin (N0 + M)) × Bool → (TciSweepPhase × Fin (N0 + M)) × Bool
  | (x, false) =>
      match tci_sweepSucc hPack O x with
      | some y => (y, true)
      | none => (x, false)
  | (y, true) =>
      match tci_sweepPred hPack O y with
      | some x => (x, false)
      | none => (y, true)

theorem tci_sweepIota_invol {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (z : (TciSweepPhase × Fin (N0 + M)) × Bool) :
    tci_sweepIota hPack O (tci_sweepIota hPack O z) = z := by
  rcases z with ⟨x, b⟩
  cases b
  · cases hs : tci_sweepSucc hPack O x with
    | some y => simp [tci_sweepIota, hs, tci_sweepSucc_pred hPack O x y hs]
    | none => simp [tci_sweepIota, hs]
  · cases hp : tci_sweepPred hPack O x with
    | some w => simp [tci_sweepIota, hp, tci_sweepPred_succ hPack O w x hp]
    | none => simp [tci_sweepIota, hp]

/-- One reversible controller step: the half-step involution followed by the flip of the
    half-step bit. On a chain state `(x, false)` with `succ x = y` it gives `(y, false)`. -/
def tci_sweepStep {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (z : (TciSweepPhase × Fin (N0 + M)) × Bool) : (TciSweepPhase × Fin (N0 + M)) × Bool :=
  ((tci_sweepIota hPack O z).1, !(tci_sweepIota hPack O z).2)

def tci_sweepStepInv {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (z : (TciSweepPhase × Fin (N0 + M)) × Bool) : (TciSweepPhase × Fin (N0 + M)) × Bool :=
  tci_sweepIota hPack O (z.1, !z.2)

theorem tci_sweepStep_inv {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (z : (TciSweepPhase × Fin (N0 + M)) × Bool) :
    tci_sweepStep hPack O (tci_sweepStepInv hPack O z) = z := by
  unfold tci_sweepStep tci_sweepStepInv
  rw [tci_sweepIota_invol]
  cases z with
  | mk x b => cases b <;> rfl

theorem tci_sweepStepInv_step {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (z : (TciSweepPhase × Fin (N0 + M)) × Bool) :
    tci_sweepStepInv hPack O (tci_sweepStep hPack O z) = z := by
  unfold tci_sweepStep tci_sweepStepInv
  simp only [Bool.not_not]
  exact tci_sweepIota_invol hPack O z

theorem tci_sweepStep_of_succ {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (x y : TciSweepPhase × Fin (N0 + M))
    (h : tci_sweepSucc hPack O x = some y) : tci_sweepStep hPack O (x, false) = (y, false) := by
  simp [tci_sweepStep, tci_sweepIota, h]

/-- Classical skin control register `Fin (6 * 2)`: controller phase and half-step bit. -/
def tci_sweepCtrlDec (c : Fin (6 * 2)) : TciSweepPhase × Bool :=
  (TciSweepPhase.ofIdx (splitIdx c).1, decide ((splitIdx c).2.val = 1))

def tci_sweepCtrlEnc (p : TciSweepPhase) (b : Bool) : Fin (6 * 2) :=
  encodePair (p.idx, if b then 1 else 0)

theorem tci_sweepCtrlDec_enc (p : TciSweepPhase) (b : Bool) :
    tci_sweepCtrlDec (tci_sweepCtrlEnc p b) = (p, b) := by
  unfold tci_sweepCtrlDec tci_sweepCtrlEnc
  rw [splitIdx_encodePair, TciSweepPhase.ofIdx_idx]
  cases b <;> rfl

theorem tci_sweepCtrlEnc_dec (c : Fin (6 * 2)) :
    tci_sweepCtrlEnc (tci_sweepCtrlDec c).1 (tci_sweepCtrlDec c).2 = c := by
  unfold tci_sweepCtrlDec tci_sweepCtrlEnc
  have hb : ∀ i : Fin 2, (if decide (i.val = 1) = true then (1 : Fin 2) else 0) = i := by decide
  simp only [TciSweepPhase.idx_ofIdx, hb]
  exact encodePair_splitIdx c

/-- Permutation of the classical configuration `Fin (6 * 2) × Fin (N0 + M)`. -/
def tci_sweepG {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (cb : Fin (6 * 2) × Fin (N0 + M)) : Fin (6 * 2) × Fin (N0 + M) :=
  let z := tci_sweepStep hPack O (((tci_sweepCtrlDec cb.1).1, cb.2), (tci_sweepCtrlDec cb.1).2)
  (tci_sweepCtrlEnc z.1.1 z.2, z.1.2)

def tci_sweepGinv {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (cb : Fin (6 * 2) × Fin (N0 + M)) : Fin (6 * 2) × Fin (N0 + M) :=
  let z := tci_sweepStepInv hPack O (((tci_sweepCtrlDec cb.1).1, cb.2), (tci_sweepCtrlDec cb.1).2)
  (tci_sweepCtrlEnc z.1.1 z.2, z.1.2)

theorem tci_sweepG_inv {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (cb : Fin (6 * 2) × Fin (N0 + M)) : tci_sweepG hPack O (tci_sweepGinv hPack O cb) = cb := by
  unfold tci_sweepG tci_sweepGinv
  have heta : ∀ z : (TciSweepPhase × Fin (N0 + M)) × Bool, ((z.1.1, z.1.2), z.2) = z := fun _ => rfl
  have heta2 : ∀ z : Fin (6 * 2) × Fin (N0 + M), (z.1, z.2) = z := fun _ => rfl
  simp only [tci_sweepCtrlDec_enc, heta, tci_sweepStep_inv, tci_sweepCtrlEnc_dec, heta2]

theorem tci_sweepGinv_G {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (cb : Fin (6 * 2) × Fin (N0 + M)) : tci_sweepGinv hPack O (tci_sweepG hPack O cb) = cb := by
  unfold tci_sweepG tci_sweepGinv
  have heta : ∀ z : (TciSweepPhase × Fin (N0 + M)) × Bool, ((z.1.1, z.1.2), z.2) = z := fun _ => rfl
  have heta2 : ∀ z : Fin (6 * 2) × Fin (N0 + M), (z.1, z.2) = z := fun _ => rfl
  simp only [tci_sweepCtrlDec_enc, heta, tci_sweepStepInv_step, tci_sweepCtrlEnc_dec, heta2]

/-- Configuration-controlled permutation unitary on `(H_W ⊗ H_C) ⊗ H_B`:
    `|w, c, b⟩ ↦ (V_{c,b} |w⟩) ⊗ |g (c, b)⟩` for a bijection `g` of `Fin C × Fin B`. -/
def tci_permCtrl2 {R : Type} [CommRingOps R] {W C B : Nat} (g : Fin C × Fin B → Fin C × Fin B)
    (V : Fin C → Fin B → Mat W W (ComplexPair R)) : Mat ((W * C) * B) ((W * C) * B) (ComplexPair R) :=
  fun r c =>
    if ((splitIdx (splitIdx r).1).2, (splitIdx r).2) = g ((splitIdx (splitIdx c).1).2, (splitIdx c).2)
    then V (splitIdx (splitIdx c).1).2 (splitIdx c).2 (splitIdx (splitIdx r).1).1 (splitIdx (splitIdx c).1).1
    else 0

theorem tci_permCtrl2_encodePair {R : Type} [CommRingOps R] {W C B : Nat}
    (g : Fin C × Fin B → Fin C × Fin B) (V : Fin C → Fin B → Mat W W (ComplexPair R))
    (w1 w2 : Fin W) (c1 c2 : Fin C) (b1 b2 : Fin B) :
    tci_permCtrl2 g V (encodePair (encodePair (w1, c1), b1)) (encodePair (encodePair (w2, c2), b2)) =
      if (c1, b1) = g (c2, b2) then V c2 b2 w1 w2 else 0 := by
  simp only [tci_permCtrl2, splitIdx_encodePair]

private theorem tci_finSum_triple {R : Type} [CommRingOps R] {W C B : Nat}
    (f : Fin ((W * C) * B) → R) :
    finSum f = finSum (fun w : Fin W => finSum (fun c : Fin C => finSum (fun b : Fin B =>
      f (encodePair (encodePair (w, c), b))))) := by
  rw [finSum_prod_encodePair, finSum_prod_encodePair]

theorem tci_permCtrl2_cMatVec {R : Type} [CommRingOps R] {W C B : Nat}
    (g : Fin C × Fin B → Fin C × Fin B) (V : Fin C → Fin B → Mat W W (ComplexPair R))
    (ψ : Fin W → ComplexPair R) (c : Fin C) (b : Fin B) :
    cMatVec (tci_permCtrl2 g V) (vecKron (vecKron ψ (stdKet c)) (stdKet b)) =
      vecKron (vecKron (cMatVec (V c b) ψ) (stdKet (g (c, b)).1)) (stdKet (g (c, b)).2) := by
  apply vec_prod_ext; intro s1 b1
  obtain ⟨⟨w1, c1⟩, rfl⟩ : ∃ p, s1 = encodePair p := ⟨splitIdx s1, (encodePair_splitIdx s1).symm⟩
  · unfold cMatVec
    rw [tci_finSum_triple]
    simp only [tci_permCtrl2_encodePair, vecKron_encodePair]
    rw [finSum_congr (fun w2 => finSum_eq_single c (fun c2 hc2 => finSum_eq_zero (fun b2 => by
      unfold stdKet; rw [tci_ite_neg hc2, mul_zero, zero_mul, mul_zero])))]
    rw [finSum_congr (fun w2 => finSum_eq_single b (fun b2 hb2 => by
      unfold stdKet; rw [tci_ite_neg hb2, mul_zero, mul_zero]))]
    unfold stdKet
    by_cases hg : (c1, b1) = g (c, b)
    · have h1 : c1 = (g (c, b)).1 := congrArg Prod.fst hg
      have h2 : b1 = (g (c, b)).2 := congrArg Prod.snd hg
      rw [tci_ite_pos h1, tci_ite_pos h2, mul_one, mul_one]
      exact finSum_congr (fun w2 => by rw [tci_ite_pos hg, tci_ite_pos rfl, tci_ite_pos rfl,
        mul_one, mul_one])
    · rw [finSum_eq_zero (fun w2 => by rw [tci_ite_neg hg, zero_mul])]
      by_cases h1 : c1 = (g (c, b)).1
      · have h2 : b1 ≠ (g (c, b)).2 := fun h2 => hg (by rw [h1, h2])
        rw [tci_ite_neg h2, mul_zero]
      · rw [tci_ite_neg h1, mul_zero, zero_mul]

theorem tci_permCtrl2_unitary {R : Type} [CommRingOps R] {W C B : Nat}
    (g ginv : Fin C × Fin B → Fin C × Fin B)
    (hgl : ∀ x, ginv (g x) = x) (hgr : ∀ x, g (ginv x) = x)
    (V : Fin C → Fin B → Mat W W (ComplexPair R)) (hV : ∀ c b, IsUnitaryMat (V c b)) :
    IsUnitaryMat (tci_permCtrl2 g V) := by
  have hginj : ∀ x y, g x = g y → x = y := fun x y h => by rw [← hgl x, h, hgl]
  have hId : ∀ (w1 w2 : Fin W) (c1 c2 : Fin C) (b1 b2 : Fin B),
      (matId ((W * C) * B) : Mat ((W * C) * B) ((W * C) * B) (ComplexPair R))
        (encodePair (encodePair (w1, c1), b1)) (encodePair (encodePair (w2, c2), b2)) =
        if (c1, b1) = (c2, b2) then (matId W : Mat W W (ComplexPair R)) w1 w2 else 0 := by
    intro w1 w2 c1 c2 b1 b2
    unfold matId
    by_cases hcb : (c1, b1) = (c2, b2)
    · have hc : c1 = c2 := congrArg Prod.fst hcb
      have hb : b1 = b2 := congrArg Prod.snd hcb
      subst hc hb
      rw [tci_ite_pos rfl]
      by_cases hw : w1 = w2
      · subst hw; rw [tci_ite_pos rfl, tci_ite_pos rfl]
      · have hne : encodePair (encodePair (w1, c1), b1) ≠ encodePair (encodePair (w2, c1), b1) :=
          fun h => hw (congrArg Prod.fst (encodePair_inj (congrArg Prod.fst (encodePair_inj h))))
        rw [tci_ite_neg hne, tci_ite_neg hw]
    · have hne : encodePair (encodePair (w1, c1), b1) ≠ encodePair (encodePair (w2, c2), b2) := by
        intro h
        have h1 := encodePair_inj h
        have h2 := encodePair_inj (congrArg Prod.fst h1)
        have hc : c1 = c2 := congrArg Prod.snd h2
        have hb : b1 = b2 := congrArg Prod.snd h1
        exact hcb (by rw [hc, hb])
      rw [tci_ite_neg hne, tci_ite_neg hcb]
  have hext : ∀ (X Y : Mat ((W * C) * B) ((W * C) * B) (ComplexPair R)),
      (∀ w1 w2 c1 c2 b1 b2, X (encodePair (encodePair (w1, c1), b1))
        (encodePair (encodePair (w2, c2), b2)) = Y (encodePair (encodePair (w1, c1), b1))
        (encodePair (encodePair (w2, c2), b2))) → X = Y := by
    intro X Y h
    funext r c
    obtain ⟨⟨s1, b1⟩, rfl⟩ : ∃ p, r = encodePair p := ⟨splitIdx r, (encodePair_splitIdx r).symm⟩
    obtain ⟨⟨s2, b2⟩, rfl⟩ : ∃ p, c = encodePair p := ⟨splitIdx c, (encodePair_splitIdx c).symm⟩
    obtain ⟨⟨w1, c1⟩, rfl⟩ : ∃ p, s1 = encodePair p := ⟨splitIdx s1, (encodePair_splitIdx s1).symm⟩
    obtain ⟨⟨w2, c2⟩, rfl⟩ : ∃ p, s2 = encodePair p := ⟨splitIdx s2, (encodePair_splitIdx s2).symm⟩
    exact h _ _ _ _ _ _
  constructor
  · apply hext; intro w1 w2 c1 c2 b1 b2
    rw [hId]
    unfold matMul cAdjoint
    rw [tci_finSum_triple]
    simp only [tci_permCtrl2_encodePair]
    rw [finSum_congr (fun w => finSum_eq_single (g (c1, b1)).1 (fun c hc => finSum_eq_zero (fun b => by
      have hne : (c, b) ≠ g (c1, b1) := fun h => hc (congrArg Prod.fst h)
      rw [tci_ite_neg hne, tci_conj_zero, zero_mul])))]
    rw [finSum_congr (fun w => finSum_eq_single (g (c1, b1)).2 (fun b hb => by
      have hne : ((g (c1, b1)).1, b) ≠ g (c1, b1) := fun h => hb (congrArg Prod.snd h)
      rw [tci_ite_neg hne, tci_conj_zero, zero_mul]))]
    by_cases hcb : (c1, b1) = (c2, b2)
    · have hc : c1 = c2 := congrArg Prod.fst hcb
      have hb : b1 = b2 := congrArg Prod.snd hcb
      subst hc hb
      rw [tci_ite_pos rfl, ← (hV c1 b1).1]
      unfold matMul cAdjoint
      exact finSum_congr (fun w => by rw [tci_ite_pos rfl, tci_ite_pos rfl])
    · have hg : ((g (c1, b1)).1, (g (c1, b1)).2) ≠ g (c2, b2) := fun h => hcb (hginj _ _ h)
      rw [tci_ite_neg hcb]
      exact finSum_eq_zero (fun w => by rw [tci_ite_neg hg, mul_zero])
  · apply hext; intro w1 w2 c1 c2 b1 b2
    rw [hId]
    unfold matMul cAdjoint
    rw [tci_finSum_triple]
    simp only [tci_permCtrl2_encodePair]
    rw [finSum_congr (fun w => finSum_eq_single (ginv (c1, b1)).1 (fun c hc => finSum_eq_zero (fun b => by
      have hne : (c1, b1) ≠ g (c, b) := fun h => hc (by rw [h, hgl])
      rw [tci_ite_neg hne, zero_mul])))]
    rw [finSum_congr (fun w => finSum_eq_single (ginv (c1, b1)).2 (fun b hb => by
      have hne : (c1, b1) ≠ g ((ginv (c1, b1)).1, b) := fun h => hb (by
        have := congrArg ginv h; rw [hgl] at this; exact (congrArg Prod.snd this).symm)
      rw [tci_ite_neg hne, zero_mul]))]
    have hgg : g ((ginv (c1, b1)).1, (ginv (c1, b1)).2) = (c1, b1) := hgr (c1, b1)
    by_cases hcb : (c1, b1) = (c2, b2)
    · have hc : c1 = c2 := congrArg Prod.fst hcb
      have hb : b1 = b2 := congrArg Prod.snd hcb
      subst hc hb
      rw [tci_ite_pos rfl, ← (hV (ginv (c1, b1)).1 (ginv (c1, b1)).2).2]
      unfold matMul cAdjoint
      exact finSum_congr (fun w => by rw [hgg, tci_ite_pos rfl, tci_ite_pos rfl])
    · rw [tci_ite_neg hcb]
      exact finSum_eq_zero (fun w => by
        rw [hgg, tci_ite_neg (p := (c2, b2) = (c1, b1)) (fun h => hcb h.symm), tci_conj_zero,
          mul_zero])

/-- In-bulk sweep controller as an operational stepwise `BQSkinCL` machine with skin
    `work ⊗ control`, `control = Fin (6 * 2)` (phase and half-step bit). The work unitary `Uw` is
    applied in phase `start`; the classical part of each step is the permutation `tci_sweepG` of
    `control × bulk`. A branch is halted in the phases `halt a`; acceptance is
    `(phase = halt true) xor wAcc(work)`. -/
def tci_sweepMachine {R : Type} [CommRingOps R] {N0 M W : Nat}
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool) :
    TciStepwiseBQSkinCLMachine (W * (6 * 2)) (N0 + M) R where
  stepU := tci_permCtrl2 (tci_sweepG hPack O)
    (fun c _ => if (tci_sweepCtrlDec c).1 = .start then Uw else matId W)
  stepU_unitary := tci_permCtrl2_unitary _ (tci_sweepGinv hPack O) (tci_sweepGinv_G hPack O)
    (tci_sweepG_inv hPack O) _ (fun c _ => by
      by_cases h : (tci_sweepCtrlDec c).1 = .start
      · rw [tci_ite_pos h]; exact hUw
      · rw [tci_ite_neg h]; exact isUnitaryMat_id W)
  isHalted s := (tci_sweepCtrlDec (splitIdx s).2).1.isHalt
  accepts s := xor (decide ((tci_sweepCtrlDec (splitIdx s).2).1 = .halt true)) (wAcc (splitIdx s).1)

/-- Skin vector `w ⊗ |phase p, half-step 0⟩`. -/
def tci_sweepSkinVec {R : Type} [CommRingOps R] {W : Nat} (w : Fin W → ComplexPair R)
    (p : TciSweepPhase) : Fin (W * (6 * 2)) → ComplexPair R :=
  vecKron w (stdKet (tci_sweepCtrlEnc p false))

theorem tci_sweepMachine_stepU {R : Type} [CommRingOps R] {N0 M W : Nat}
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (w : Fin W → ComplexPair R) (x y : TciSweepPhase × Fin (N0 + M))
    (h : tci_sweepSucc hPack O x = some y) :
    cMatVec (tci_sweepMachine hPack O Uw hUw wAcc).stepU
        (vecKron (tci_sweepSkinVec w x.1) (stdKet x.2)) =
      vecKron (tci_sweepSkinVec (cMatVec (if x.1 = .start then Uw else matId W) w) y.1)
        (stdKet y.2) := by
  show cMatVec (tci_permCtrl2 _ _) _ = _
  unfold tci_sweepSkinVec
  rw [tci_permCtrl2_cMatVec]
  have hG : tci_sweepG hPack O (tci_sweepCtrlEnc x.1 false, x.2) = (tci_sweepCtrlEnc y.1 false, y.2) := by
    unfold tci_sweepG
    simp only [tci_sweepCtrlDec_enc]
    rw [tci_sweepStep_of_succ hPack O x y h]
  rw [hG, tci_sweepCtrlDec_enc]

theorem tci_sweepMachine_running_support {R : Type} [CommRingOps R] {N0 M W : Nat}
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (w : Fin W → ComplexPair R) (p : TciSweepPhase) (hp : p.isHalt = false) :
    ∀ s, (tci_sweepMachine hPack O Uw hUw wAcc).isHalted s = true → tci_sweepSkinVec w p s = 0 := by
  intro s hs
  unfold tci_sweepSkinVec vecKron stdKet
  have hne : (splitIdx s).2 ≠ tci_sweepCtrlEnc p false := fun h => by
    have hs' : (tci_sweepCtrlDec (splitIdx s).2).1.isHalt = true := hs
    rw [h, tci_sweepCtrlDec_enc] at hs'
    rw [hp] at hs'; exact Bool.noConfusion hs'
  rw [tci_ite_neg hne, mul_zero]

theorem tci_sweepMachine_halted_support {R : Type} [CommRingOps R] {N0 M W : Nat}
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (w : Fin W → ComplexPair R) (a : Bool) :
    ∀ s, (tci_sweepMachine hPack O Uw hUw wAcc).isHalted s = false →
      tci_sweepSkinVec w (.halt a) s = 0 := by
  intro s hs
  unfold tci_sweepSkinVec vecKron stdKet
  have hne : (splitIdx s).2 ≠ tci_sweepCtrlEnc (.halt a) false := fun h => by
    have hs' : (tci_sweepCtrlDec (splitIdx s).2).1.isHalt = false := hs
    rw [h, tci_sweepCtrlDec_enc] at hs'
    exact Bool.noConfusion hs'
  rw [tci_ite_neg hne, mul_zero]

/-- Chain execution: along a successor chain `f 0 → f 1 → ⋯ → f T` starting in phase `start`, the
    operational machine follows the chain exactly; the work register carries `Uw w0` after the
    first step. -/
theorem tci_sweepMachine_chain {R : Type} [CommRingOps R] {N0 M W : Nat}
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (w0 : Fin W → ComplexPair R) (f : Nat → TciSweepPhase × Fin (N0 + M)) (T : Nat)
    (h0 : (f 0).1 = .start)
    (hstep : ∀ t, t < T → tci_sweepSucc hPack O (f t) = some (f (t + 1))) :
    ∀ t, t ≤ T →
      (tci_sweepMachine hPack O Uw hUw wAcc).runCPTP t
          (cProjKetCP (vecKron (tci_sweepSkinVec w0 (f 0).1) (stdKet (f 0).2))) =
        cProjKetCP (vecKron (tci_sweepSkinVec (if t = 0 then w0 else cMatVec Uw w0) (f t).1)
          (stdKet (f t).2)) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      show (tci_sweepMachine hPack O Uw hUw wAcc).stepCPTP
        ((tci_sweepMachine hPack O Uw hUw wAcc).runCPTP t _) = _
      rw [ih (by omega)]
      have hs := hstep t (by omega)
      have hnh : (f t).1.isHalt = false := by
        cases hp : (f t).1 with
        | halt a =>
            rcases hf : f t with ⟨p, τ⟩
            rw [hf] at hs hp; simp only at hp; subst hp
            simp [tci_sweepSucc] at hs
        | _ => rfl
      apply TciStepwiseBQSkinCLMachine.stepCPTP_running
      · exact tci_sweepMachine_running_support hPack O Uw hUw wAcc _ _ hnh
      · rw [tci_sweepMachine_stepU hPack O Uw hUw wAcc _ (f t) (f (t + 1)) hs]
        congr 2
        rw [tci_ite_neg (Nat.succ_ne_zero t)]
        by_cases ht0 : t = 0
        · subst ht0; rw [tci_ite_pos h0, tci_ite_pos rfl]
        · have hns : (f t).1 ≠ .start := by
            have := tci_sweepSucc_ne_start hPack O (f (t - 1)) (f t)
              (by have := hstep (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at this)
            exact this
          rw [tci_ite_neg hns, tci_ite_neg ht0, tci_cMatVec_matId]

/-- Halting time of the in-bulk sweep controller on bulk branch `τ`: `1` if `τ` is unmatched
    (answered directly), and `2 r* + 3` if `τ` is matched (compress, forward sweep to the first
    unmatched point `r*`, backward sweep, uncompress). -/
def tci_sweepHaltTime {N0 M : Nat} (O : OracleSlice N0 M) (τ : Fin (N0 + M)) : Nat :=
  match tci_compress O τ with
  | none => 1
  | some _ => 2 * tci_sweepFirst O + 3

theorem tci_sweepHaltTime_le {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M)
    (τ : Fin (N0 + M)) : tci_sweepHaltTime O τ ≤ 2 * M + 3 := by
  have := tci_sweepFirst_le hMN O
  unfold tci_sweepHaltTime
  cases tci_compress O τ <;> simp only <;> omega

/-- Packed index with counter `min n M`. -/
def tci_sweepPackN {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (cs : Fin (2 * M))
    (n : Nat) : Fin (N0 + M) :=
  tci_sweepPack hPack cs ⟨min n M, by omega⟩

theorem tci_unpackBulk_sweepPackN {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (cs : Fin (2 * M)) (n : Nat) (hn : n ≤ M) :
    tci_unpackBulk (tci_sweepPackN hPack cs n) = some (encodePair (cs, ⟨n, by omega⟩)) := by
  unfold tci_sweepPackN
  rw [tci_unpackBulk_sweepPack]
  have hm : min n M = n := Nat.min_eq_left hn
  have hfin : (⟨min n M, by omega⟩ : Fin (M + 1)) = ⟨n, by omega⟩ := Fin.ext hm
  rw [hfin]

theorem tci_sweepPackN_eq {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (cs : Fin (2 * M)) (n : Nat) (hn : n < M + 1) :
    tci_sweepPack hPack cs ⟨n, hn⟩ = tci_sweepPackN hPack cs n := by
  unfold tci_sweepPackN
  have hm : min n M = n := Nat.min_eq_left (by omega)
  congr 1; exact Fin.ext hm.symm

/-- Branch trajectory of the in-bulk sweep controller. -/
def tci_sweepTraj {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (τ : Fin (N0 + M)) (t : Nat) : TciSweepPhase × Fin (N0 + M) :=
  match tci_compress O τ with
  | none => if t = 0 then (.start, τ) else (.halt O.a_bit, τ)
  | some cs =>
      if t = 0 then (.start, τ)
      else if t ≤ tci_sweepFirst O + 1 then (.fwd, tci_sweepPackN hPack cs (t - 1))
      else if t ≤ 2 * tci_sweepFirst O + 2 then
        (.bwd O.a_bit, tci_sweepPackN hPack cs (2 * tci_sweepFirst O + 2 - t))
      else (.halt O.a_bit, τ)

theorem tci_sweepTraj_step {N0 M : Nat} (hMN : M < N0) (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (τ : Fin (N0 + M)) :
    ∀ t, t < tci_sweepHaltTime O τ →
      tci_sweepSucc hPack O (tci_sweepTraj hPack O τ t) = some (tci_sweepTraj hPack O τ (t + 1)) := by
  intro t ht
  have hle := tci_sweepFirst_le hMN O
  have hhit := tci_sweepFirst_hit hMN O
  unfold tci_sweepHaltTime at ht
  unfold tci_sweepTraj
  cases hc : tci_compress O τ with
  | none =>
      simp only [hc] at ht
      have h0 : t = 0 := by omega
      subst h0
      simp [tci_sweepSucc, hc, tci_compress_none O τ hc]
  | some cs =>
      simp only [hc] at ht
      simp only
      generalize hr : tci_sweepFirst O = r at hle hhit ht
      have hmiss : ∀ j, j < r → tci_sweepQuery O j = none := fun j hj =>
        tci_sweepFirst_miss O j (by omega)
      by_cases h0 : t = 0
      · subst h0
        rw [tci_ite_pos rfl, tci_ite_neg (Nat.succ_ne_zero 0), tci_ite_pos (by omega)]
        simp only [tci_sweepSucc, hc]
        rw [show 0 + 1 - 1 = 0 from rfl, ← tci_sweepPackN_eq hPack cs 0 (by omega)]
        rfl
      · rw [tci_ite_neg h0, tci_ite_neg (Nat.succ_ne_zero t)]
        by_cases h1 : t ≤ r
        · -- forward advance
          rw [tci_ite_pos (show t ≤ r + 1 by omega), tci_ite_pos (show t + 1 ≤ r + 1 by omega)]
          simp only [tci_sweepSucc, tci_unpackBulk_sweepPackN hPack cs (t - 1) (by omega),
            splitIdx_encodePair, hmiss (t - 1) (by omega)]
          rw [tci_dite_pos (show t - 1 < M by omega)]
          rw [tci_sweepPackN_eq hPack cs (t - 1 + 1) (by omega), show t - 1 + 1 = t + 1 - 1 by omega]
        · by_cases h2 : t = r + 1
          · -- turn
            subst h2
            rw [tci_ite_pos (Nat.le_refl _), tci_ite_neg (show ¬ (r + 1 + 1 ≤ r + 1) by omega),
              tci_ite_pos (show r + 1 + 1 ≤ 2 * r + 2 by omega)]
            rw [show r + 1 - 1 = r by omega, show 2 * r + 2 - (r + 1 + 1) = r by omega]
            simp only [tci_sweepSucc, tci_unpackBulk_sweepPackN hPack cs r hle,
              splitIdx_encodePair, hhit]
          · by_cases h3 : t ≤ 2 * r + 1
            · -- backward step
              rw [tci_ite_neg (show ¬ (t ≤ r + 1) by omega), tci_ite_pos (show t ≤ 2 * r + 2 by omega),
                tci_ite_neg (show ¬ (t + 1 ≤ r + 1) by omega),
                tci_ite_pos (show t + 1 ≤ 2 * r + 2 by omega)]
              simp only [tci_sweepSucc,
                tci_unpackBulk_sweepPackN hPack cs (2 * r + 2 - t) (by omega), splitIdx_encodePair]
              rw [tci_ite_neg (show ¬ (2 * r + 2 - t = 0) by omega)]
              simp only [hmiss (2 * r + 2 - t - 1) (by omega)]
              rw [tci_sweepPackN_eq hPack cs (2 * r + 2 - t - 1) (by omega),
                show 2 * r + 2 - t - 1 = 2 * r + 2 - (t + 1) by omega]
            · -- uncompress and halt
              have h4 : t = 2 * r + 2 := by omega
              subst h4
              rw [tci_ite_neg (show ¬ (2 * r + 2 ≤ r + 1) by omega), tci_ite_pos (Nat.le_refl _),
                tci_ite_neg (show ¬ (2 * r + 2 + 1 ≤ r + 1) by omega),
                tci_ite_neg (show ¬ (2 * r + 2 + 1 ≤ 2 * r + 2) by omega)]
              rw [Nat.sub_self]
              simp only [tci_sweepSucc, tci_unpackBulk_sweepPackN hPack cs 0 (Nat.zero_le _),
                splitIdx_encodePair, ↓reduceIte, (tci_compress_iff O τ cs).1 hc]

theorem tci_sweepTraj_zero {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (τ : Fin (N0 + M)) : tci_sweepTraj hPack O τ 0 = (.start, τ) := by
  unfold tci_sweepTraj
  cases tci_compress O τ <;> rfl

theorem tci_sweepTraj_last {N0 M : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : OracleSlice N0 M) (τ : Fin (N0 + M)) :
    tci_sweepTraj hPack O τ (tci_sweepHaltTime O τ) = (.halt O.a_bit, τ) := by
  unfold tci_sweepTraj tci_sweepHaltTime
  cases tci_compress O τ with
  | none => rfl
  | some cs =>
      simp only
      rw [tci_ite_neg (Nat.succ_ne_zero _), tci_ite_neg (by omega), tci_ite_neg (by omega)]

/-- Every branch reaches the halted product state `Uw w0 ⊗ |halt a_bit⟩ ⊗ |τ⟩` at its own time
    `tci_sweepHaltTime τ`, with the bulk configuration `τ` restored. -/
theorem tci_sweepMachine_reach {R : Type} [CommRingOps R] {N0 M W : Nat} (hMN : M < N0)
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (w0 : Fin W → ComplexPair R) (τ : Fin (N0 + M)) :
    (tci_sweepMachine hPack O Uw hUw wAcc).runCPTP (tci_sweepHaltTime O τ)
        (cProjKetCP (vecKron (tci_sweepSkinVec w0 .start) (stdKet τ))) =
      cProjKetCP (vecKron (tci_sweepSkinVec (cMatVec Uw w0) (.halt O.a_bit)) (stdKet τ)) := by
  have h := tci_sweepMachine_chain hPack O Uw hUw wAcc w0 (tci_sweepTraj hPack O τ)
    (tci_sweepHaltTime O τ) (by rw [tci_sweepTraj_zero]) (tci_sweepTraj_step hMN hPack O τ)
    (tci_sweepHaltTime O τ) (Nat.le_refl _)
  rw [tci_sweepTraj_zero, tci_sweepTraj_last] at h
  have hT : tci_sweepHaltTime O τ ≠ 0 := by
    unfold tci_sweepHaltTime; cases tci_compress O τ <;> simp only <;> omega
  rw [tci_ite_neg hT] at h
  exact h

/-- **Uniform-horizon correctness of the in-bulk sweep controller (`tci_sweepMachine_correct`)**.
    The skin is `Fin W ⊗ Fin (6 * 2)`, independent of `M`. Every branch `τ` halts at
    `tci_sweepHaltTime τ ≤ 2M + 3` in `Uw|a0⟩ ⊗ |halt a_bit⟩ ⊗ |τ⟩`; at the uniform horizon
    `2M + 3` every bulk-diagonal mixture is restored with all mass halted, and the accepting mass is
    the trace exactly when `a_bit xor wAns = true`. -/
theorem tci_sweepMachine_correct {R : Type} [CommRingOps R] {N0 M W : Nat} (hMN : M < N0)
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : OracleSlice N0 M)
    (Uw : Mat W W (ComplexPair R)) (hUw : IsUnitaryMat Uw) (wAcc : Fin W → Bool)
    (a0 : Fin W) (wAns : Bool) (hW : ∀ a, wAcc a = !wAns → cMatVec Uw (stdKet a0) a = 0) :
    let Mach := tci_sweepMachine hPack O Uw hUw wAcc
    let s0 : Fin (W * (6 * 2)) := encodePair (a0, tci_sweepCtrlEnc .start false)
    let ψH := tci_sweepSkinVec (cMatVec Uw (stdKet a0)) (.halt O.a_bit)
    (∀ τ : Fin (N0 + M), tci_sweepHaltTime O τ ≤ 2 * M + 3 ∧
      Mach.runCPTP (tci_sweepHaltTime O τ)
          (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ : Fin (N0 + M) → ComplexPair R))) =
        matKron (cProjKetCP ψH) (cProjKetCP (stdKet τ : Fin (N0 + M) → ComplexPair R))) ∧
    ∀ p : Fin (N0 + M) → ComplexPair R,
      let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0 : Fin (W * (6 * 2)) → ComplexPair R))
      let ρT := Mach.runCPTP (2 * M + 3) ρ0
      ρT = tci_bulkDiagState p (fun _ => cProjKetCP ψH) ∧
      tci_bulkPinch ρT = ρT ∧
      partialTraceSys ρT = partialTraceSys ρ0 ∧
      Mach.haltMass ρT = matTrace ρ0 ∧
      Mach.acceptMass ρT = (if xor O.a_bit wAns then matTrace ρ0 else 0) := by
  intro Mach s0 ψH
  have hs0 : (stdKet s0 : Fin (W * (6 * 2)) → ComplexPair R) =
      tci_sweepSkinVec (stdKet a0) .start := by
    show stdKet (encodePair (a0, _)) = _
    rw [tci_stdKet_encodePair]; rfl
  have hReach : ∀ τ : Fin (N0 + M),
      Mach.runCPTP (tci_sweepHaltTime O τ)
          (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ : Fin (N0 + M) → ComplexPair R))) =
        matKron (cProjKetCP ψH) (cProjKetCP (stdKet τ : Fin (N0 + M) → ComplexPair R)) := by
    intro τ
    rw [matKron_cProjKetCP, matKron_cProjKetCP, hs0]
    exact tci_sweepMachine_reach hMN hPack O Uw hUw wAcc (stdKet a0) τ
  have hAns : ∀ (τ : Fin (N0 + M)) s, Mach.accepts s = !(xor O.a_bit wAns) → ψH s = 0 := by
    intro τ s hs
    show tci_sweepSkinVec _ _ s = 0
    unfold tci_sweepSkinVec vecKron
    by_cases hc : (splitIdx s).2 = tci_sweepCtrlEnc (.halt O.a_bit) false
    · have hacc : Mach.accepts s = xor O.a_bit (wAcc (splitIdx s).1) := by
        show xor (decide ((tci_sweepCtrlDec (splitIdx s).2).1 = .halt true)) (wAcc (splitIdx s).1) = _
        rw [hc, tci_sweepCtrlDec_enc]
        cases O.a_bit <;> rfl
      rw [hacc] at hs
      have hw : wAcc (splitIdx s).1 = !wAns := by
        cases ha : O.a_bit <;> cases wAns <;> cases h : wAcc (splitIdx s).1 <;> simp_all
      rw [hW _ hw, zero_mul]
    · unfold stdKet; rw [tci_ite_neg hc, mul_zero]
  refine ⟨fun τ => ⟨tci_sweepHaltTime_le hMN O τ, hReach τ⟩, fun p => ?_⟩
  exact tci_stepwise_bqskincl_uniform_horizon_restores Mach s0 (fun _ => ψH) (tci_sweepHaltTime O)
    (2 * M + 3) (xor O.a_bit wAns) (tci_sweepHaltTime_le hMN O) hReach
    (fun _ => tci_sweepMachine_halted_support hPack O Uw hUw wAcc _ _) hAns p

/-- Average halting time of the in-bulk sweep controller: at most `2M` bulk configurations are
    matched, so `∑_τ T(τ) ≤ (N0 + M) + (2M + 2) · 2M`. -/
theorem tci_sweepHaltTime_sum_le {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M) :
    htFinSumNat (fun τ => tci_sweepHaltTime O τ) ≤ (N0 + M) + (2 * M + 2) * (2 * M) := by
  let len : Fin (N0 + M) → Nat := fun τ => if (tci_compress O τ).isSome then 1 else 0
  have hsome : ∀ τ (t : Fin (len τ)), (tci_compress O τ).isSome = true := by
    intro τ t
    have ht := t.isLt
    by_cases h : (tci_compress O τ).isSome = true
    · exact h
    · have h0 : len τ = 0 := by show (if _ then 1 else 0) = 0; rw [tci_ite_neg h]
      omega
  let emit : (τ : Fin (N0 + M)) → Fin (len τ) → Fin (2 * M) :=
    fun τ t => (tci_compress O τ).get (hsome τ t)
  have hlen1 : ∀ τ, len τ ≤ 1 := by
    intro τ; show (if _ then 1 else 0) ≤ 1
    by_cases h : (tci_compress O τ).isSome = true
    · rw [tci_ite_pos h]; exact Nat.le_refl 1
    · rw [tci_ite_neg h]; omega
  have hcnt : htFinSumNat len ≤ 2 * M := by
    apply htDisjoint_segments_sum_le len emit
    intro τ1 τ2 t1 t2 heq
    have hc1 : tci_compress O τ1 = some (emit τ1 t1) := (Option.some_get (hsome τ1 t1)).symm
    have hc2 : tci_compress O τ2 = some (emit τ2 t2) := (Option.some_get (hsome τ2 t2)).symm
    have hu1 := (tci_compress_iff O τ1 _).1 hc1
    have hu2 := (tci_compress_iff O τ2 _).1 hc2
    rw [heq, hu2] at hu1
    refine ⟨(Option.some.inj hu1).symm, ?_⟩
    have := t1.isLt; have := t2.isLt; have := hlen1 τ1; have := hlen1 τ2
    omega
  have hle := tci_sweepFirst_le hMN O
  have hpt : ∀ τ, tci_sweepHaltTime O τ ≤ 1 + (2 * M + 2) * len τ := by
    intro τ
    show _ ≤ 1 + (2 * M + 2) * (if (tci_compress O τ).isSome then 1 else 0)
    unfold tci_sweepHaltTime
    cases tci_compress O τ with
    | none => simp only; omega
    | some _ =>
        simp only [Option.isSome_some, ↓reduceIte, Nat.mul_one]
        omega
  calc htFinSumNat (fun τ => tci_sweepHaltTime O τ)
      ≤ htFinSumNat (fun τ => 1 + (2 * M + 2) * len τ) := htFinSumNat_le hpt
    _ = (N0 + M) * 1 + (2 * M + 2) * htFinSumNat len := by
        rw [htFinSumNat_add, htFinSumNat_const, htFinSumNat_mul_left]
    _ ≤ (N0 + M) + (2 * M + 2) * (2 * M) := by
        rw [Nat.mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcnt) _

/-- Explicit operational stepwise `BQSkinCL` machine for the product oracle `(O_match, f_skin)`:
    the in-bulk sweep controller with work register `2^m` (the Deutsch–Jozsa skin qubits, acted
    on once by `U_DJ(f_skin)` in phase `start`). The skin has dimension `2^m · 12`, independent of
    `M`; the sweep counter lives in the bulk catalyst `Fin (N0 + M)`. -/
def tci_productBQSkinCLMachine {N0 M m : Nat} (hPack : (2 * M) * (M + 1) ≤ N0 + M)
    (O : TciProductOracle N0 M m) : TciStepwiseBQSkinCLMachine (2 ^ m * (6 * 2)) (N0 + M) DyadicQ :=
  tci_sweepMachine hPack O.matchOracle (tci_skinDJUnitary O.skinOracle) (tci_skinDJUnitary_unitary _)
    (fun a => decide (a = zeroIdx m))

/-- Initial skin basis index `|0^m⟩ ⊗ |start, half-step 0⟩` of the product controller. -/
def tci_productStart (m : Nat) : Fin (2 ^ m * (6 * 2)) :=
  encodePair (zeroIdx m, tci_sweepCtrlEnc .start false)

/-- Halted skin vector `U_DJ(f_skin)|0^m⟩ ⊗ |halt a_bit⟩`, common to all bulk branches. -/
def tci_productHaltSkin {N0 M m : Nat} (O : TciProductOracle N0 M m) :
    Fin (2 ^ m * (6 * 2)) → ComplexPair DyadicQ :=
  tci_sweepSkinVec (cMatVec (tci_skinDJUnitary O.skinOracle) (stdKet (zeroIdx m)))
    (.halt O.matchOracle.a_bit)

/-- **Operational correctness of the product-oracle `BQSkinCL` machine
    (`tci_productBQSkinCL_correct`)**: under the Deutsch–Jozsa promise, the step unitary is unitary;
    every bulk branch `τ` halts at its own time `tci_sweepHaltTime τ ≤ 2M + 3` in the product state
    `U_DJ|0^m⟩ ⊗ |halt a_bit⟩ ⊗ |τ⟩`; and at the uniform horizon `2M + 3` every bulk-diagonal
    mixture is mapped to a bulk-diagonal state with the same bulk marginal, all mass halted, and
    accepting mass equal to the trace exactly when `tci_jointBit O = true`. -/
theorem tci_productBQSkinCL_correct {N0 M m : Nat} (hMN : M < N0)
    (hPack : (2 * M) * (M + 1) ≤ N0 + M) (O : TciProductOracle N0 M m) (hP : tci_jointPromise O) :
    let Mach := tci_productBQSkinCLMachine hPack O
    let s0 := tci_productStart m
    IsUnitaryMat Mach.stepU ∧
    (∀ τ : Fin (N0 + M), tci_sweepHaltTime O.matchOracle τ ≤ 2 * M + 3 ∧
      Mach.runCPTP (tci_sweepHaltTime O.matchOracle τ)
          (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ))) =
        matKron (cProjKetCP (tci_productHaltSkin O)) (cProjKetCP (stdKet τ))) ∧
    ∀ p : Fin (N0 + M) → ComplexPair DyadicQ,
      let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0))
      let ρT := Mach.runCPTP (2 * M + 3) ρ0
      ρT = tci_bulkDiagState p (fun _ => cProjKetCP (tci_productHaltSkin O)) ∧
      tci_bulkPinch ρT = ρT ∧
      partialTraceSys ρT = partialTraceSys ρ0 ∧
      Mach.haltMass ρT = matTrace ρ0 ∧
      Mach.acceptMass ρT = (if tci_jointBit O then matTrace ρ0 else 0) := by
  intro Mach s0
  have h := tci_sweepMachine_correct hMN hPack O.matchOracle (tci_skinDJUnitary O.skinOracle)
    (tci_skinDJUnitary_unitary _) (fun a => decide (a = zeroIdx m)) (zeroIdx m)
    (tci_djBit O.skinOracle) (tci_skinDJ_support O.skinOracle hP)
  exact ⟨Mach.stepU_unitary, h.1, h.2⟩

/-- Packing and averaging arithmetic for `N0 = 2^(4n) - 2^n`, `M = 2^n`, `n ≥ 1`:
    `2M(M+1) ≤ N0 + M` and `(2M + 2) · 2M ≤ 2 (N0 + M)`. -/
theorem tci_sweep_arith (n : Nat) (hn : 1 ≤ n) :
    (2 * 2 ^ n) * (2 ^ n + 1) ≤ (2 ^ (4 * n) - 2 ^ n) + 2 ^ n ∧
    (2 * 2 ^ n + 2) * (2 * 2 ^ n) ≤ 2 * ((2 ^ (4 * n) - 2 ^ n) + 2 ^ n) := by
  have hK : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) hn
    simpa using this
  generalize hKdef : 2 ^ n = K at hK
  have h4 : 2 ^ (4 * n) = (K * K) * (K * K) := by
    rw [show 4 * n = (n + n) + (n + n) by omega, Nat.pow_add, Nat.pow_add, hKdef]
  rw [h4]
  have hA : 4 ≤ K * K := Nat.mul_le_mul hK hK
  generalize hAdef : K * K = A at hA
  have hAA : 4 * A ≤ A * A := Nat.mul_le_mul_right A hA
  have hKA : K ≤ A := by rw [← hAdef]; exact Nat.le_mul_of_pos_left K (by omega)
  have hsub : A * A - K + K = A * A := Nat.sub_add_cancel (by omega)
  rw [hsub]
  have e1 : (2 * K) * (K + 1) = 2 * A + 2 * K := by
    rw [← hAdef, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have e2 : (2 * K + 2) * (2 * K) = 4 * A + 4 * K := by
    rw [← hAdef, Nat.add_mul, show 2 * K * (2 * K) = 4 * (K * K) by
      rw [Nat.mul_assoc, Nat.mul_left_comm K 2 K, ← Nat.mul_assoc]]
    omega
  rw [e1, e2]
  constructor <;> omega


/-- Depth-padding helper: any query tree of depth `≤ d` embeds into depth `≤ d + 1`. -/
def tci_treePad {Q A Out : Type} : {d : Nat} → TciQueryTree Q A Out d → TciQueryTree Q A Out (d + 1)
  | _, .leaf out => .leaf out
  | _, .branch q next => .branch q (fun a => tci_treePad (next a))

theorem tci_treePad_eval {Q A Out : Type} (O : Q → A) :
    ∀ {d : Nat} (t : TciQueryTree Q A Out d), (tci_treePad t).eval O = t.eval O
  | _, .leaf _ => rfl
  | _, .branch q next => tci_treePad_eval O (next (O q))

/-- Specialize a product-oracle decision tree by hardwiring a fixed `OracleSlice N0 M`,
    producing a pure skin-oracle decision tree of depth `≤ d`. -/
def tci_restrictProdTree {N0 M m : Nat} (O_m : OracleSlice N0 M) :
    {d : Nat} → TciQueryTree (TciProductQuery N0 M m) (TciProductAnswer N0 M) Bool d →
      TciQueryTree (Fin m → Bool) Bool Bool d
  | _, .leaf b => .leaf b
  | _, .branch (Sum.inl (Sum.inl x)) next =>
      tci_treePad (tci_restrictProdTree O_m (next (Sum.inl (Sum.inl (O_m.oAns x)))))
  | _, .branch (Sum.inl (Sum.inr x)) next =>
      tci_treePad (tci_restrictProdTree O_m (next (Sum.inl (Sum.inr (O_m.oPi x)))))
  | _, .branch (Sum.inr x) next =>
      .branch x (fun b => tci_restrictProdTree O_m (next (Sum.inr b)))

theorem tci_restrictProdTree_eval {N0 M m : Nat} (O_m : OracleSlice N0 M)
    (f : (Fin m → Bool) → Bool) :
    ∀ {d : Nat} (t : TciQueryTree (TciProductQuery N0 M m) (TciProductAnswer N0 M) Bool d),
      (tci_restrictProdTree O_m t).eval f = t.eval (TciProductOracle.mk O_m f).query
  | _, .leaf _ => rfl
  | _, .branch (Sum.inl (Sum.inl x)) next => by
      simp only [tci_restrictProdTree, tci_treePad_eval, TciQueryTree.eval, TciProductOracle.query]
      exact tci_restrictProdTree_eval O_m f (next (Sum.inl (Sum.inl (O_m.oAns x))))
  | _, .branch (Sum.inl (Sum.inr x)) next => by
      simp only [tci_restrictProdTree, tci_treePad_eval, TciQueryTree.eval, TciProductOracle.query]
      exact tci_restrictProdTree_eval O_m f (next (Sum.inl (Sum.inr (O_m.oPi x))))
  | _, .branch (Sum.inr x) next => by
      simp only [tci_restrictProdTree, TciQueryTree.eval, TciProductOracle.query]
      exact tci_restrictProdTree_eval O_m f (next (Sum.inr (f x)))

/-- **Simultaneous dominance (`tci_bqskincl_strictly_dominates_both_cl_and_qcl`)**:
    For every `n ≥ 1` and `m ≥ 2` (`N0 = 2^(4n) - 2^n`, `M = 2^n`, skin dimension `2^m · 12`):
    1. **`BQSkinCL` upper bound**: the operational stepwise machine `tci_productBQSkinCLMachine`
       (one fixed step unitary, per-step halting-flag measurement and bulk `Z`-dephasing; the skin
       Deutsch–Jozsa unitary is applied once, in phase `start`; the sweep counter is stored in the
       bulk catalyst) halts on each bulk branch `τ` at its own time `tci_sweepHaltTime τ ≤ 2M + 3`.
       At the uniform horizon `2M + 3` it maps every bulk-diagonal mixture to a bulk-diagonal state
       with the same bulk marginal, all mass halted, and accepting mass equal to the trace exactly
       when `tci_jointBit O = true`.
    2. **Average halting time**: `∑_τ T(τ) ≤ 3 (N0 + M)` over all `N0 + M` bulk configurations.
    3. **Classical `CL` failure**: no deterministic classical catalytic machine `M_cl` of
       arbitrary bulk catalyst size `D_bulk > 0` making `T ≤ 2^(m-1)` queries (average or
       worst-case) decides `tci_jointBit` on `tci_jointPromise`.
    4. **Exact coherent `QCL` failure**: no exact coherent `OracleQCLMachine` of arbitrary
       catalyst dimension `D_c > 0`, arbitrary halting times `T_bound(O)`, and
       `2 * (D_s * q_step) ≤ 2^n` decides `tci_jointBit`, already on the fixed balanced skin slice
       `f_skin = tci_canonicalBalanced`, over any `[LinearOrderedCommRing R]`.
    5. **Same-dimension `QCL` failure**: in particular, whenever `2 · (2^m · 12) ≤ 2^n`, no such
       machine with the skin dimension of part 1 (`D_s = 2^m · 12`, `q_step = 1`) and arbitrary
       catalyst dimension `D_c > 0` decides `tci_jointBit`. -/
theorem tci_bqskincl_strictly_dominates_both_cl_and_qcl (n m : Nat) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    let N0 := 2 ^ (4 * n) - 2 ^ n
    let M := 2 ^ n
    let hPack : (2 * M) * (M + 1) ≤ N0 + M := (tci_sweep_arith n hn).1
    -- (1) operational `BQSkinCL` machine with skin `2^m * 12` decides the joint task at uniform horizon `2M + 3`
    (∀ (O : TciProductOracle N0 M m), tci_jointPromise O →
      let Mach := tci_productBQSkinCLMachine hPack O
      let s0 := tci_productStart m
      IsUnitaryMat Mach.stepU ∧
      (∀ τ : Fin (N0 + M), tci_sweepHaltTime O.matchOracle τ ≤ 2 * M + 3 ∧
        Mach.runCPTP (tci_sweepHaltTime O.matchOracle τ)
            (matKron (cProjKetCP (stdKet s0)) (cProjKetCP (stdKet τ))) =
          matKron (cProjKetCP (tci_productHaltSkin O)) (cProjKetCP (stdKet τ))) ∧
      ∀ p : Fin (N0 + M) → ComplexPair DyadicQ,
        let ρ0 := tci_bulkDiagState p (fun _ => cProjKetCP (stdKet s0))
        let ρT := Mach.runCPTP (2 * M + 3) ρ0
        ρT = tci_bulkDiagState p (fun _ => cProjKetCP (tci_productHaltSkin O)) ∧
        tci_bulkPinch ρT = ρT ∧
        partialTraceSys ρT = partialTraceSys ρ0 ∧
        Mach.haltMass ρT = matTrace ρ0 ∧
        Mach.acceptMass ρT = (if tci_jointBit O then matTrace ρ0 else 0)) ∧
    -- (2) average halting time over all bulk configurations is at most `3`
    (∀ O_m : OracleSlice N0 M, htFinSumNat (fun τ => tci_sweepHaltTime O_m τ) ≤ 3 * (N0 + M)) ∧
    -- (3) Classical `CL` of arbitrary catalyst size `D_bulk > 0` fails whenever `T ≤ 2^(m-1)`
    (∀ {S : Type} {D_bulk T : Nat}, 0 < D_bulk →
      T ≤ 2 ^ (m - 1) →
      ∀ (M_cl : TciClassicalCatQueryMachine (TciProductQuery N0 M m) (TciProductAnswer N0 M) S D_bulk)
        (T_of : Fin D_bulk → Nat),
        htFinSumNat T_of ≤ T * D_bulk →
        ¬ (∀ (O : TciProductOracle N0 M m), tci_jointPromise O → ∀ τ : Fin D_bulk,
          M_cl.exec O.query (T_of τ) (M_cl.s0, τ) = some (tci_jointBit O, τ))) ∧
    -- (4) Exact coherent `QCL` of arbitrary catalyst size `D_c > 0` fails whenever `2 * (D_s * q_step) ≤ 2^n`
    (∀ {R : Type} [LinearOrderedCommRing R] {D_s D_c D_work q_step : Nat}
      (hDc : 0 < D_c) (Q : OracleQCLMachine N0 M D_s D_c D_work q_step R),
      cNormSq Q.s0 ≠ 0 →
      2 * (D_s * q_step) ≤ M →
      ¬ (∀ O_m : OracleSlice N0 M,
        let O_j : TciProductOracle N0 M m := ⟨O_m, tci_canonicalBalanced (by omega)⟩
        ∃ T_bound : Nat,
          (Q.instantiate O_m).RestoresCatalystPure T_bound ∧
          (tci_jointBit O_j = true → (Q.instantiate O_m).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
          (tci_jointBit O_j = false → (Q.instantiate O_m).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0))) ∧
    -- (5) the same holds for the skin dimension of part (1): `D_s = 2^m * 12`, `q_step = 1`
    (∀ {R : Type} [LinearOrderedCommRing R] {D_c D_work : Nat}
      (hDc : 0 < D_c) (Q : OracleQCLMachine N0 M (2 ^ m * (6 * 2)) D_c D_work 1 R),
      cNormSq Q.s0 ≠ 0 →
      2 * (2 ^ m * (6 * 2)) ≤ M →
      ¬ (∀ O_m : OracleSlice N0 M,
        let O_j : TciProductOracle N0 M m := ⟨O_m, tci_canonicalBalanced (by omega)⟩
        ∃ T_bound : Nat,
          (Q.instantiate O_m).RestoresCatalystPure T_bound ∧
          (tci_jointBit O_j = true → (Q.instantiate O_m).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = cNormSq Q.s0) ∧
          (tci_jointBit O_j = false → (Q.instantiate O_m).totalAccProb T_bound (stdKet ⟨0, hDc⟩) = 0))) := by
  intro N0 M hPack
  have hMN : M < N0 := oracleSlice_size_lt n hn
  have hm1 : 1 ≤ m := by omega
  have hbal := tci_canonicalBalanced_isBalanced hm1
  have hjb : ∀ O_m : OracleSlice N0 M,
      tci_jointBit (TciProductOracle.mk O_m (tci_canonicalBalanced hm1)) = O_m.a_bit := by
    intro O_m
    unfold tci_jointBit
    rw [tci_djBit_of_balanced hbal, Bool.xor_false]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) operational stepwise `BQSkinCL` machine at uniform horizon `2M + 3`
    intro O hProm
    exact tci_productBQSkinCL_correct hMN hPack O hProm
  · -- (2) average halting time
    intro O_m
    have h := tci_sweepHaltTime_sum_le hMN O_m
    have ha : (2 * M + 2) * (2 * M) ≤ 2 * (N0 + M) := (tci_sweep_arith n hn).2
    exact Nat.le_trans h (by omega)
  · -- (3) Classical `CL` failure via restriction to fixed empty matching `O_empty` with `a_bit = false`
    intro S D_bulk T hD hTle M_cl T_of hAvg hDecide
    let O_empty : OracleSlice N0 M :=
      { a_bit := false
        matchMap := fun _ => none
        invMatch := fun _ => none
        match_inv := fun _ _ h => by cases h
        inv_match := fun _ _ h => by cases h }
    -- Extract the best catalyst `τBest` (`T_of τBest ≤ T`) via constructive pigeonhole, compile
    -- `M_cl` to a zero-catalyst `T`-query tree, and hardwire `O_empty` to obtain a skin tree
    let τBest : Fin D_bulk := htArgminFin hD T_of
    have hle : T_of τBest ≤ T := tci_argmin_le_of_sum_le hD T_of hAvg
    let treeProd : TciQueryTree (TciProductQuery N0 M m) (TciProductAnswer N0 M) Bool T :=
      tci_compileCatMachineToTree M_cl τBest T
    let treeSkin : TciQueryTree (Fin m → Bool) Bool Bool T :=
      tci_restrictProdTree O_empty treeProd
    have htreeSkin : ∀ f : (Fin m → Bool) → Bool, tci_DJPromise f →
        treeSkin.eval f = tci_djBit f := by
      intro f hf
      have hdec := hDecide ⟨O_empty, f⟩ hf τBest
      have hjb : tci_jointBit (TciProductOracle.mk O_empty f) = tci_djBit f := by
        unfold tci_jointBit; simp [O_empty]
      rw [hjb] at hdec
      -- Monotonicity of `exec` from `T_of τBest` to `T`
      have hexec_mono : ∀ {t1 t2 : Nat} (st : S × Fin D_bulk) (res : Bool × Fin D_bulk),
          t1 ≤ t2 → M_cl.exec (TciProductOracle.mk O_empty f).query t1 st = some res →
          M_cl.exec (TciProductOracle.mk O_empty f).query t2 st = some res := by
        intro t1
        induction t1 with
        | zero =>
            intro t2 st res _ h0
            cases t2 with
            | zero => exact h0
            | succ t2' =>
                simp only [TciClassicalCatQueryMachine.exec] at h0 ⊢
                cases hact : M_cl.action st with
                | inl b => rw [hact] at h0; exact h0
                | inr _ => rw [hact] at h0; cases h0
        | succ t1' ih =>
            intro t2 st res hle' h1
            cases t2 with
            | zero => omega
            | succ t2' =>
                simp only [TciClassicalCatQueryMachine.exec] at h1 ⊢
                cases hact : M_cl.action st with
                | inl b => rw [hact] at h1; exact h1
                | inr qn =>
                    rw [hact] at h1
                    exact ih (qn.2 ((TciProductOracle.mk O_empty f).query qn.1)) res
                      (Nat.le_of_succ_le_succ hle') h1
      have hdecT := hexec_mono (M_cl.s0, τBest) (tci_djBit f, τBest) hle hdec
      have hevalProd := tci_compileCatMachineToTreeAux_eval M_cl
        (TciProductOracle.mk O_empty f).query T (M_cl.s0, τBest) (tci_djBit f) τBest hdecT
      dsimp only [treeSkin, treeProd, tci_compileCatMachineToTree]
      rw [tci_restrictProdTree_eval]
      exact hevalProd
    let L := tci_treeZeroPath treeSkin
    have hL : L.length ≤ 2 ^ (m - 1) := Nat.le_trans (tci_treeZeroPath_length_le treeSkin) hTle
    obtain ⟨f_bal, hbal, hzero⟩ := tci_exists_balanced_agreeing_on_list hm1 L hL
    have heq : treeSkin.eval f_bal = treeSkin.eval (fun _ => false) :=
      tci_tree_eval_eq_of_zero_on_path treeSkin f_bal hzero
    rw [htreeSkin f_bal (Or.inr hbal), htreeSkin (fun _ => false) (Or.inl (Or.inl (fun _ => rfl))),
        tci_djBit_of_balanced hbal, tci_djBit_of_const (Or.inl (fun _ => rfl))] at heq
    exact Bool.noConfusion heq
  · -- (4) Exact coherent `QCL` failure on balanced skin slice where `tci_jointBit = O_m.a_bit`
    intro R _ D_s D_c D_work q_step hDc Q hC hSmall hDecide
    apply (cl_separates_from_qcl_on_oracleSlice n hn).2 hDc Q hC hSmall
    intro O_m
    have hdec := hDecide O_m
    dsimp only at hdec
    rw [hjb O_m] at hdec
    exact hdec
  · -- (5) specialization of (4) to `D_s = 2^m * 12`, `q_step = 1`
    intro R _ D_c D_work hDc Q hC hSmall hDecide
    apply (cl_separates_from_qcl_on_oracleSlice n hn).2 hDc Q hC (by rw [Nat.mul_one]; exact hSmall)
    intro O_m
    have hdec := hDecide O_m
    dsimp only at hdec
    rw [hjb O_m] at hdec
    exact hdec

end GrandUnificationBQSkinCL

end Part1BQSkinCL

/-! ### Part 2: Exact 4-Pass Streaming `IP_2(x, y)` Catalytic Upper Bound -/

section Part2FourPassCatalyticIP2

/-- Inner product modulo 2 on `N` bits: `ip2(x, y) = ⨁_{i : Fin N} (x i && y i)`. -/
def tci_ip2 {N : Nat} (x y : Fin N → Bool) : Bool :=
  finXor (fun i : Fin N => x i && y i)

theorem tci_ip2_eq_bitVecDot {N : Nat} (x y : Fin N → Bool) :
    tci_ip2 x y = bitVecDot x y := rfl

theorem tci_ip2_xor_left :
    ∀ {N : Nat} (a b y : Fin N → Bool),
      tci_ip2 (fun i => xor (a i) (b i)) y = xor (tci_ip2 a y) (tci_ip2 b y)
  | 0, _, _, _ => rfl
  | N + 1, a, b, y => by
      unfold tci_ip2
      simp only [finXor]
      have ih := tci_ip2_xor_left (fun i : Fin N => a i.castSucc)
        (fun i : Fin N => b i.castSucc) (fun i : Fin N => y i.castSucc)
      unfold tci_ip2 at ih
      rw [ih]
      cases finXor (fun i : Fin N => a i.castSucc && y i.castSucc) <;>
      cases finXor (fun i : Fin N => b i.castSucc && y i.castSucc) <;>
      cases a (Fin.last N) <;> cases b (Fin.last N) <;> cases y (Fin.last N) <;> rfl

/-- Single-bit reversible CNOT streaming gate on `(τ : Fin N → Bool, acc : Bool)`:
    updates `τ i ↦ τ i ⊕ b`, leaving all other catalytic bits and `acc` untouched. -/
def tci_cnotBit {N : Nat} (b : Bool) (i : Fin N) (st : (Fin N → Bool) × Bool) :
    (Fin N → Bool) × Bool :=
  (fun j => if j = i then xor (st.1 j) b else st.1 j, st.2)

/-- Single-bit reversible Toffoli streaming gate on `(τ : Fin N → Bool, acc : Bool)`:
    updates `acc ↦ acc ⊕ (τ i && b)`, leaving the entire catalytic tape `τ` untouched. -/
def tci_toffoliBit {N : Nat} (b : Bool) (i : Fin N) (st : (Fin N → Bool) × Bool) :
    (Fin N → Bool) × Bool :=
  (st.1, xor st.2 (st.1 i && b))

theorem tci_cnotBit_involutive {N : Nat} (b : Bool) (i : Fin N) (st : (Fin N → Bool) × Bool) :
    tci_cnotBit b i (tci_cnotBit b i st) = st := by
  rcases st with ⟨τ, acc⟩
  unfold tci_cnotBit
  apply Prod.ext
  · funext j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; cases τ j <;> cases b <;> rfl
    · simp only [hji, ↓reduceIte]
  · rfl

theorem tci_toffoliBit_involutive {N : Nat} (b : Bool) (i : Fin N) (st : (Fin N → Bool) × Bool) :
    tci_toffoliBit b i (tci_toffoliBit b i st) = st := by
  rcases st with ⟨τ, acc⟩
  unfold tci_toffoliBit
  apply Prod.ext
  · rfl
  · cases acc <;> cases (τ i && b) <;> rfl

/-- Prefix execution of a CNOT streaming pass over indices `0, ..., k - 1` of `x`. -/
def tci_passCNOTPrefix {N : Nat} (x : Fin N → Bool) :
    (k : Nat) → k ≤ N → ((Fin N → Bool) × Bool) → ((Fin N → Bool) × Bool)
  | 0, _, st => st
  | k + 1, hk, st =>
      tci_cnotBit (x ⟨k, hk⟩) ⟨k, hk⟩ (tci_passCNOTPrefix x k (Nat.le_of_succ_le hk) st)

/-- Full CNOT streaming pass (Pass 1 & Pass 3, reading `x`): `τ_i ↦ τ_i ⊕ x_i`. -/
def tci_passCNOT {N : Nat} (x : Fin N → Bool) (st : (Fin N → Bool) × Bool) :
    (Fin N → Bool) × Bool :=
  tci_passCNOTPrefix x N (Nat.le_refl N) st

theorem tci_passCNOTPrefix_eval {N : Nat} (x : Fin N → Bool) :
    ∀ (k : Nat) (hk : k ≤ N) (τ : Fin N → Bool) (acc : Bool),
      tci_passCNOTPrefix x k hk (τ, acc) =
        (fun j => if j.val < k then xor (τ j) (x j) else τ j, acc)
  | 0, _, τ, acc => by
      simp only [tci_passCNOTPrefix]
      apply Prod.ext
      · funext j; simp only [Nat.not_lt_zero, ↓reduceIte]
      · rfl
  | k + 1, hk, τ, acc => by
      simp only [tci_passCNOTPrefix, tci_passCNOTPrefix_eval x k (Nat.le_of_succ_le hk) τ acc,
        tci_cnotBit]
      apply Prod.ext
      · funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk
          have hlt1 : ¬ (k < k) := Nat.lt_irrefl k
          have hlt2 : k < k + 1 := Nat.lt_succ_self k
          simp only [↓reduceIte, hlt1, hlt2]
        · have hne : j.val ≠ k := fun hv => hjk (Fin.ext hv)
          dsimp only
          rw [tci_ite_neg hjk]
          by_cases hlt : j.val < k
          · rw [tci_ite_pos hlt, tci_ite_pos (Nat.lt_succ_of_lt hlt)]
          · have hlt2 : ¬ (j.val < k + 1) := by omega
            rw [tci_ite_neg hlt, tci_ite_neg hlt2]
      · rfl

theorem tci_passCNOT_eval {N : Nat} (x τ : Fin N → Bool) (acc : Bool) :
    tci_passCNOT x (τ, acc) = (fun i => xor (τ i) (x i), acc) := by
  unfold tci_passCNOT
  rw [tci_passCNOTPrefix_eval]
  apply Prod.ext
  · funext i; simp only [i.isLt, ↓reduceIte]
  · rfl

theorem tci_passCNOT_involutive {N : Nat} (x : Fin N → Bool) (st : (Fin N → Bool) × Bool) :
    tci_passCNOT x (tci_passCNOT x st) = st := by
  rcases st with ⟨τ, acc⟩
  rw [tci_passCNOT_eval, tci_passCNOT_eval]
  apply Prod.ext
  · funext i; dsimp only; cases τ i <;> cases x i <;> rfl
  · rfl

/-- Prefix execution of a Toffoli streaming pass over indices `0, ..., k - 1` of `y`. -/
def tci_passToffoliPrefix {N : Nat} (y : Fin N → Bool) :
    (k : Nat) → k ≤ N → ((Fin N → Bool) × Bool) → ((Fin N → Bool) × Bool)
  | 0, _, st => st
  | k + 1, hk, st =>
      tci_toffoliBit (y ⟨k, hk⟩) ⟨k, hk⟩ (tci_passToffoliPrefix y k (Nat.le_of_succ_le hk) st)

/-- Full Toffoli streaming pass (Pass 2 & Pass 4, reading `y`): `acc ↦ acc ⊕ ip2(τ, y)`. -/
def tci_passToffoli {N : Nat} (y : Fin N → Bool) (st : (Fin N → Bool) × Bool) :
    (Fin N → Bool) × Bool :=
  tci_passToffoliPrefix y N (Nat.le_refl N) st

theorem tci_passToffoliPrefix_eval {N : Nat} (y : Fin N → Bool) :
    ∀ (k : Nat) (hk : k ≤ N) (τ : Fin N → Bool) (acc : Bool),
      tci_passToffoliPrefix y k hk (τ, acc) =
        (τ, xor acc (finXor (fun i : Fin k => τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ &&
          y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
  | 0, _, _, acc => by
      simp only [tci_passToffoliPrefix, finXor, Bool.xor_false]
  | k + 1, hk, τ, acc => by
      simp only [tci_passToffoliPrefix,
        tci_passToffoliPrefix_eval y k (Nat.le_of_succ_le hk) τ acc, tci_toffoliBit, finXor]
      apply Prod.ext
      · rfl
      · dsimp only
        rw [Bool.xor_assoc]
        simp only [Fin.val_castSucc, Fin.val_last]

theorem tci_passToffoli_eval {N : Nat} (y τ : Fin N → Bool) (acc : Bool) :
    tci_passToffoli y (τ, acc) = (τ, xor acc (tci_ip2 τ y)) := by
  unfold tci_passToffoli
  rw [tci_passToffoliPrefix_eval]
  rfl

theorem tci_passToffoli_involutive {N : Nat} (y : Fin N → Bool) (st : (Fin N → Bool) × Bool) :
    tci_passToffoli y (tci_passToffoli y st) = st := by
  rcases st with ⟨τ, acc⟩
  rw [tci_passToffoli_eval, tci_passToffoli_eval]
  apply Prod.ext
  · rfl
  · dsimp only; cases acc <;> cases tci_ip2 τ y <;> rfl

/-- Explicit 4-pass streaming catalytic `IP_2(x, y)` machine using **1 clean bit** `acc` and
    `N` arbitrary unknown classical catalytic bits `τ_0`:
    - Pass 1 (reads `x`): `τ_i ← τ_{0,i} ⊕ x_i`
    - Pass 2 (reads `y`): `acc ← acc ⊕ (τ_i ∧ y_i)`
    - Pass 3 (reads `x`): `τ_i ← τ_i ⊕ x_i`
    - Pass 4 (reads `y`): `acc ← acc ⊕ (τ_i ∧ y_i)`. -/
def tci_fourPassCatIP2 {N : Nat} (x y : Fin N → Bool) (st : (Fin N → Bool) × Bool) :
    (Fin N → Bool) × Bool :=
  tci_passToffoli y (tci_passCNOT x (tci_passToffoli y (tci_passCNOT x st)))

/-- **Exact 4-Pass Catalytic Streaming `IP_2` Theorem (`tci_four_pass_catalytic_ip2_exact`)**:
    For all `N : Nat`, all `x, y : Fin N → Bool`, all initial unknown catalysts `τ_0 : Fin N → Bool`,
    and any initial accumulator `acc_0 : Bool`:
    1. Every single gate (`tci_cnotBit`, `tci_toffoliBit`), every pass (`tci_passCNOT`,
       `tci_passToffoli`), and the composite 4-pass machine `tci_fourPassCatIP2 x y` is an
       involutive bijection on `(Fin N → Bool) × Bool`
    2. After Pass 3 and after Pass 4, the catalyst is restored identically: `τ_after3 = τ_0` and
       `τ_final = τ_0`
    3. After Pass 4, `acc_final = xor acc_0 (tci_ip2 x y)` — in particular, starting from clean
       `acc_0 = false`, `tci_fourPassCatIP2 x y (τ_0, false) = (τ_0, tci_ip2 x y)` with exact
       zero error -/
theorem tci_four_pass_catalytic_ip2_exact {N : Nat} (x y τ0 : Fin N → Bool) (acc0 : Bool) :
    let st1 := tci_passCNOT x (τ0, acc0)
    let st2 := tci_passToffoli y st1
    let st3 := tci_passCNOT x st2
    let st4 := tci_passToffoli y st3
    (∀ st, tci_passCNOT x (tci_passCNOT x st) = st) ∧
    (∀ st, tci_passToffoli y (tci_passToffoli y st) = st) ∧
    (∀ st, tci_fourPassCatIP2 x y (tci_fourPassCatIP2 x y st) = st) ∧
    st3.1 = τ0 ∧
    st4 = (τ0, xor acc0 (tci_ip2 x y)) ∧
    tci_fourPassCatIP2 x y (τ0, false) = (τ0, tci_ip2 x y) := by
  intro st1 st2 st3 st4
  have hst3 : st3 = (τ0, xor acc0 (tci_ip2 (fun i => xor (τ0 i) (x i)) y)) := by
    dsimp only [st3, st2, st1]
    rw [tci_passCNOT_eval, tci_passToffoli_eval, tci_passCNOT_eval]
    apply Prod.ext
    · funext i; dsimp only; cases τ0 i <;> cases x i <;> rfl
    · rfl
  have hst4 : st4 = (τ0, xor acc0 (tci_ip2 x y)) := by
    dsimp only [st4]
    rw [hst3, tci_passToffoli_eval, tci_ip2_xor_left]
    apply Prod.ext
    · rfl
    · dsimp only; cases acc0 <;> cases tci_ip2 τ0 y <;> cases tci_ip2 x y <;> rfl
  have h4eval : ∀ (τ : Fin N → Bool) (a : Bool),
      tci_fourPassCatIP2 x y (τ, a) = (τ, xor a (tci_ip2 x y)) := by
    intro τ a
    unfold tci_fourPassCatIP2
    rw [tci_passCNOT_eval, tci_passToffoli_eval, tci_passCNOT_eval, tci_passToffoli_eval]
    have hτ : (fun i => xor (xor (τ i) (x i)) (x i)) = τ := funext (fun i => by
      cases τ i <;> cases x i <;> rfl)
    rw [hτ, tci_ip2_xor_left]
    apply Prod.ext
    · rfl
    · dsimp only; cases a <;> cases tci_ip2 τ y <;> cases tci_ip2 x y <;> rfl
  refine ⟨tci_passCNOT_involutive x, tci_passToffoli_involutive y, fun st => ?_, ?_, hst4, ?_⟩
  · rcases st with ⟨τ, a⟩
    rw [h4eval, h4eval]
    apply Prod.ext
    · rfl
    · dsimp only; cases a <;> cases tci_ip2 x y <;> rfl
  · rw [hst3]
  · rw [h4eval, Bool.false_xor]

end Part2FourPassCatalyticIP2

/-! ### Part 3: First-Principles Nayak–Salzman + CvDNT98 Entanglement-Assisted Quantum Lower Bound & Irreversible 4-Pass CPTP Bound -/

section Part3QuantumLowerBounds

/-! #### Step A: Pure Quadratic-Form Operator Domination `ρ ⪯ d_M • (I_{d_M} ⊗ Tr_M(ρ))` -/

section StepADomination

variable {R : Type} [LinearOrderedCommRing R]

private theorem tci_cQuadForm_finSum_vec {D n : Nat}
    (u : Fin n → Fin D → ComplexPair R) (A : Mat D D (ComplexPair R)) :
    cQuadForm (fun idx => finSum (fun m : Fin n => u m idx)) A
      (fun idx => finSum (fun m : Fin n => u m idx)) =
    finSum (fun m1 : Fin n => finSum (fun m2 : Fin n => cQuadForm (u m1) A (u m2))) := by
  have hmv : cMatVec A (fun idx => finSum (fun m2 : Fin n => u m2 idx)) =
      fun i => finSum (fun m2 : Fin n => cMatVec A (u m2) i) := by
    funext i; unfold cMatVec
    calc finSum (fun j => A i j * finSum (fun m2 => u m2 j))
        = finSum (fun j => finSum (fun m2 => A i j * u m2 j)) :=
          finSum_congr (fun j => (finSum_mul_left _ _).symm)
      _ = finSum (fun m2 => finSum (fun j => A i j * u m2 j)) := finSum_comm _
  unfold cQuadForm
  rw [hmv]
  unfold cInner
  calc finSum (fun i => conj (finSum (fun m1 => u m1 i)) * finSum (fun m2 => cMatVec A (u m2) i))
      = finSum (fun i => finSum (fun m1 => conj (u m1 i)) * finSum (fun m2 => cMatVec A (u m2) i)) :=
        finSum_congr (fun i => by rw [conj_finSum])
    _ = finSum (fun i => finSum (fun m1 => finSum (fun m2 => conj (u m1 i) * cMatVec A (u m2) i))) :=
        finSum_congr (fun i => by
          rw [← finSum_mul_right]
          exact finSum_congr (fun m1 => (finSum_mul_left _ _).symm))
    _ = finSum (fun m1 => finSum (fun i => finSum (fun m2 => conj (u m1 i) * cMatVec A (u m2) i))) :=
        finSum_comm _
    _ = finSum (fun m1 => finSum (fun m2 => finSum (fun i => conj (u m1 i) * cMatVec A (u m2) i))) :=
        finSum_congr (fun m1 => finSum_comm _)

private theorem tci_cQuadForm_sub_vec {D : Nat}
    (u v : Fin D → ComplexPair R) (A : Mat D D (ComplexPair R)) :
    cQuadForm (fun idx => u idx - v idx) A (fun idx => u idx - v idx) =
      cQuadForm u A u + cQuadForm v A v - cQuadForm u A v - cQuadForm v A u := by
  have hmv : cMatVec A (fun idx => u idx - v idx) = fun i => cMatVec A u i - cMatVec A v i := by
    funext i; unfold cMatVec; rw [← finSum_sub]
    exact finSum_congr (fun j => mul_sub _ _ _)
  unfold cQuadForm
  rw [hmv, tci_cInner_sub_left, tci_cInner_sub_right, tci_cInner_sub_right]
  poly_ring_r

/-- **Step A — Pure PSD Operator Domination (`tci_psd_le_dim_mul_id_kron_partialTrace`)**:
    For any Hermitian PSD matrix `ρ` on `Fin dM × Fin dB` over any `[LinearOrderedCommRing R]`
    (zero SVD, zero division, zero `Classical.choice`):
      `ρ ⪯ dM • (I_{dM} ⊗ Tr_M(ρ))`
    Proved directly by expanding the non-negative sum
    `∑_{m1, m2} ⟨u_{m1} - u_{m2}, ρ (u_{m1} - u_{m2})⟩ = 2 dM ∑_m ⟨u_m, ρ u_m⟩ - 2 ⟨w, ρ w⟩ ≥ 0`
    and adding the non-negative off-sector diagonal terms `⟨e_{m'} ⊗ w_m, ρ (e_{m'} ⊗ w_m)⟩ ≥ 0`. -/
theorem tci_psd_le_dim_mul_id_kron_partialTrace {dM dB : Nat}
    (ρ : Mat (dM * dB) (dM * dB) (ComplexPair R)) (hρ : tci_IsPSD ρ) :
    tci_LoewnerLe ρ
      (matScale (ofReal (natCast dM)) (matKron (matId dM) (partialTraceSys ρ))) := by
  have hRHS_psd : tci_IsPSD (matScale (ofReal (natCast dM)) (matKron (matId dM) (partialTraceSys ρ))) :=
    tci_isPSD_scale_nonneg (natCast_nonneg_bp dM) (tci_isPSD_id_kron (tci_isPSD_partialTraceSys hρ))
  refine ⟨by unfold tci_IsHermitian; rw [tci_cAdjoint_matSub, hRHS_psd.1, hρ.1], fun w => ?_⟩
  rw [tci_cQuadForm_sub_mat, sub_re, ← le_iff_sub_nonneg_bp]
  let wSlice : Fin dM → Fin dB → ComplexPair R := fun m b => w (encodePair (m, b))
  let u : Fin dM → Fin (dM * dB) → ComplexPair R := fun m => vecKron (stdKet m) (wSlice m)
  have hw_eq : w = fun idx => finSum (fun m : Fin dM => u m idx) := by
    apply vec_prod_ext; intro m0 b0
    dsimp only [u, wSlice]
    rw [finSum_eq_single m0 (fun m hne => by
      simp only [vecKron_encodePair, stdKet, Ne.symm hne, ↓reduceIte, zero_mul])]
    simp only [vecKron_encodePair, stdKet, ↓reduceIte, one_mul]
  -- Inequality 1: `Re ⟨w, ρ w⟩ ≤ dM * ∑_m Re ⟨u_m, ρ u_m⟩`
  have hineq1 : le (cQuadForm w ρ w).re
      (natCast dM * finSum (fun m : Fin dM => (cQuadForm (u m) ρ (u m)).re)) := by
    rw [le_iff_sub_nonneg_bp]
    apply nonneg_of_two_mul_nonneg
    have hpol : finSum (fun m1 : Fin dM => finSum (fun m2 : Fin dM =>
        (cQuadForm (fun idx => u m1 idx - u m2 idx) ρ (fun idx => u m1 idx - u m2 idx)).re)) =
        natCast 2 * (natCast dM * finSum (fun m : Fin dM => (cQuadForm (u m) ρ (u m)).re) -
          (cQuadForm w ρ w).re) := by
      have hexp : ∀ m1 m2 : Fin dM,
          (cQuadForm (fun idx => u m1 idx - u m2 idx) ρ (fun idx => u m1 idx - u m2 idx)).re =
            (cQuadForm (u m1) ρ (u m1)).re + (cQuadForm (u m2) ρ (u m2)).re -
            (cQuadForm (u m1) ρ (u m2)).re - (cQuadForm (u m2) ρ (u m1)).re := by
        intro m1 m2
        rw [tci_cQuadForm_sub_vec, sub_re, sub_re, add_re]
      rw [finSum_congr (fun m1 => finSum_congr (fun m2 => hexp m1 m2)),
          finSum_congr (fun m1 => finSum_sub _ _), finSum_sub,
          finSum_congr (fun m1 => finSum_sub _ _), finSum_sub,
          finSum_congr (fun m1 => finSum_add _ _), finSum_add]
      have h1 : finSum (fun m1 : Fin dM => finSum (fun _ : Fin dM => (cQuadForm (u m1) ρ (u m1)).re)) =
          natCast dM * finSum (fun m1 : Fin dM => (cQuadForm (u m1) ρ (u m1)).re) := by
        have hconst : ∀ a : R, finSum (fun _ : Fin dM => a) = a * natCast dM := by
          intro a
          rw [finSum_congr (g := fun _ : Fin dM => a * 1) (fun _ => (mul_one a).symm),
              finSum_mul_left, finSum_one dM]
        rw [finSum_congr (fun m1 => hconst _), finSum_mul_right, mul_comm]
      have h2 : finSum (fun _ : Fin dM => finSum (fun m2 : Fin dM => (cQuadForm (u m2) ρ (u m2)).re)) =
          natCast dM * finSum (fun m2 : Fin dM => (cQuadForm (u m2) ρ (u m2)).re) := by
        rw [finSum_comm]
        exact h1
      have h3 : finSum (fun m1 : Fin dM => finSum (fun m2 : Fin dM => (cQuadForm (u m1) ρ (u m2)).re)) =
          (cQuadForm w ρ w).re := by
        symm
        calc (cQuadForm w ρ w).re
            = (cQuadForm (fun idx => finSum (fun m : Fin dM => u m idx)) ρ
                (fun idx => finSum (fun m : Fin dM => u m idx))).re := by rw [← hw_eq]
          _ = (finSum (fun m1 : Fin dM => finSum (fun m2 : Fin dM => cQuadForm (u m1) ρ (u m2)))).re := by
                rw [tci_cQuadForm_finSum_vec]
          _ = finSum (fun m1 : Fin dM => finSum (fun m2 : Fin dM => (cQuadForm (u m1) ρ (u m2)).re)) := by
                rw [tci_re_finSum]; exact finSum_congr (fun m1 => tci_re_finSum _)
      have h4 : finSum (fun m1 : Fin dM => finSum (fun m2 : Fin dM => (cQuadForm (u m2) ρ (u m1)).re)) =
          (cQuadForm w ρ w).re := by
        rw [finSum_comm]; exact h3
      rw [h1, h2, h3, h4, natCast_two_eq_one_add_one]
      poly_ring_r
    rw [← hpol]
    have hnn := finSum_le_bp (f := fun _ : Fin dM => (0 : R)) (fun m1 => by
      have hi := finSum_le_bp (f := fun _ : Fin dM => (0 : R))
        (fun m2 => hρ.2 (fun idx => u m1 idx - u m2 idx))
      rwa [finSum_zero] at hi)
    rwa [finSum_zero] at hnn
  -- Inequality 2: `∑_m Re ⟨u_m, ρ u_m⟩ ≤ Re ⟨w, (I_{dM} ⊗ Tr_M ρ) w⟩`
  have hineq2 : le (finSum (fun m : Fin dM => (cQuadForm (u m) ρ (u m)).re))
      (cQuadForm w (matKron (matId dM) (partialTraceSys ρ)) w).re := by
    rw [tci_cQuadForm_id_kron, tci_re_finSum]
    apply finSum_le_bp; intro m
    rw [tci_cQuadForm_partialTraceSys, tci_re_finSum]
    have hsingle : (cQuadForm (u m) ρ (u m)).re =
        finSum (fun m' : Fin dM => if m' = m then (cQuadForm (u m) ρ (u m)).re else 0) :=
      (finSum_single m _).symm
    rw [hsingle]
    apply finSum_le_bp; intro m'
    by_cases h : m' = m
    · subst h; simp only [↓reduceIte]; exact le_refl _
    · simp only [h, ↓reduceIte]; exact hρ.2 (vecKron (stdKet m') (wSlice m))
  have hineq2' := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp dM) hineq2
  rw [tci_cQuadForm_scale_mat, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact le_trans hineq1 hineq2'

/-- Gram-PSD specialization of Step A (`tci_gram_le_dim_mul_id_kron_partialTrace`). -/
theorem tci_gram_le_dim_mul_id_kron_partialTrace {dM dB : Nat}
    (ρ : Mat (dM * dB) (dM * dB) (ComplexPair R)) (hρ : tci_IsGramPSD ρ) :
    tci_LoewnerLe ρ
      (matScale (ofReal (natCast dM)) (matKron (matId dM) (partialTraceSys ρ))) :=
  tci_psd_le_dim_mul_id_kron_partialTrace ρ (tci_isPSD_of_gram hρ)

end StepADomination

/-! #### Step B: Multi-Round Entanglement-Assisted Quantum Communication Bound (Nayak–Salzman) -/

section StepBMultiRoundComm

section KrausChannels

variable {R : Type} [CommRingOps R]

/-- Apply Kraus map `K : Fin r → Mat dA' dA` on Alice's subsystem `A` (with `I_B` on Bob). -/
def tci_applyKrausLeft {dA dA' dB r : Nat}
    (K : Fin r → Mat dA' dA (ComplexPair R))
    (ρ : Mat (dA * dB) (dA * dB) (ComplexPair R)) :
    Mat (dA' * dB) (dA' * dB) (ComplexPair R) :=
  matFinSum (fun l : Fin r =>
    matMul (matMul (matKron (K l) (matId dB)) ρ) (cAdjoint (matKron (K l) (matId dB))))

/-- Apply Kraus map `L : Fin r → Mat dB' dB` on Bob's subsystem `B` (with `I_A` on Alice). -/
def tci_applyKrausRight {dA dB dB' r : Nat}
    (L : Fin r → Mat dB' dB (ComplexPair R))
    (ρ : Mat (dA * dB) (dA * dB) (ComplexPair R)) :
    Mat (dA * dB') (dA * dB') (ComplexPair R) :=
  matFinSum (fun l : Fin r =>
    matMul (matMul (matKron (matId dA) (L l)) ρ) (cAdjoint (matKron (matId dA) (L l))))

/-- Apply a Kraus map `L : Fin r → Mat dB' dB` directly to a matrix on `B`. -/
def tci_applyKraus {dB dB' r : Nat}
    (L : Fin r → Mat dB' dB (ComplexPair R))
    (Ω : Mat dB dB (ComplexPair R)) : Mat dB' dB' (ComplexPair R) :=
  matFinSum (fun l : Fin r => matMul (matMul (L l) Ω) (cAdjoint (L l)))

/-- Trace preservation of any TP Kraus channel `∑_l L_l† L_l = I`. -/
theorem tci_matTrace_applyKraus_of_TP {dB dB' r : Nat}
    (L : Fin r → Mat dB' dB (ComplexPair R))
    (hTP : matFinSum (fun l => matMul (cAdjoint (L l)) (L l)) = matId dB)
    (Ω : Mat dB dB (ComplexPair R)) :
    matTrace (tci_applyKraus L Ω) = matTrace Ω := by
  unfold tci_applyKraus
  rw [matTrace_matFinSum_bp]
  have hcyc : ∀ l : Fin r,
      matTrace (matMul (matMul (L l) Ω) (cAdjoint (L l))) =
        matTrace (matMul (matMul (cAdjoint (L l)) (L l)) Ω) := by
    intro l
    rw [matTrace_mul_comm _ (cAdjoint (L l)), matMul_assoc]
  rw [finSum_congr hcyc, ← matTrace_matFinSum_bp]
  have hmul : matFinSum (fun l : Fin r => matMul (matMul (cAdjoint (L l)) (L l)) Ω) =
      matMul (matFinSum (fun l => matMul (cAdjoint (L l)) (L l))) Ω := by
    funext i j; unfold matFinSum matMul
    calc finSum (fun l => finSum (fun k => matMul (cAdjoint (L l)) (L l) i k * Ω k j))
        = finSum (fun k => finSum (fun l => matMul (cAdjoint (L l)) (L l) i k * Ω k j)) :=
          finSum_comm _
      _ = finSum (fun k => finSum (fun l => matMul (cAdjoint (L l)) (L l) i k) * Ω k j) :=
          finSum_congr (fun k => finSum_mul_right _ _)
  rw [hmul, hTP, matMul_id_left]

/-- **No-Signaling Lemma (`tci_partialTraceSys_applyKrausLeft_of_TP`)**:
    Applying any trace-preserving Kraus channel on Alice (`A`) leaves Bob's reduced density matrix
    `Tr_A(ρ)` **identically invariant** -/
theorem tci_partialTraceSys_applyKrausLeft_of_TP {dA dA' dB r : Nat}
    (K : Fin r → Mat dA' dA (ComplexPair R))
    (hTP : matFinSum (fun l => matMul (cAdjoint (K l)) (K l)) = matId dA)
    (ρ : Mat (dA * dB) (dA * dB) (ComplexPair R)) :
    partialTraceSys (tci_applyKrausLeft K ρ) = partialTraceSys ρ := by
  funext b1 b2
  unfold partialTraceSys tci_applyKrausLeft matFinSum
  have hterm : ∀ (a' : Fin dA') (l : Fin r),
      matMul (matMul (matKron (K l) (matId dB)) ρ) (cAdjoint (matKron (K l) (matId dB)))
        (encodePair (a', b1)) (encodePair (a', b2)) =
      finSum (fun a1 : Fin dA => finSum (fun a2 : Fin dA =>
        (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2)))) := by
    intro a' l
    rw [tci_cAdjoint_matKron, cAdjoint_matId_cp]
    simp only [matMul]
    rw [finSum_prod_encodePair]
    have hright : ∀ a2 : Fin dA,
        finSum (fun b2' : Fin dB =>
          finSum (fun idx => matKron (K l) (matId dB) (encodePair (a', b1)) idx * ρ idx (encodePair (a2, b2'))) *
          matKron (cAdjoint (K l)) (matId dB) (encodePair (a2, b2')) (encodePair (a', b2))) =
        finSum (fun a1 : Fin dA =>
          (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2))) := by
      intro a2
      rw [finSum_eq_single b2 (fun b2' hne => by
        simp only [matKron_encodePair, matId, hne, ↓reduceIte, mul_zero])]
      simp only [matKron_encodePair, matId, ↓reduceIte, mul_one, cAdjoint]
      rw [finSum_prod_encodePair]
      rw [← finSum_mul_right]
      apply finSum_congr; intro a1
      rw [finSum_eq_single b1 (fun b1' hne => by
        simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, mul_zero, zero_mul])]
      simp only [matKron_encodePair, matId, ↓reduceIte, mul_one]
      poly_ring_r
    rw [finSum_congr hright, finSum_comm]
  rw [finSum_congr (fun a' => finSum_congr (fun l => hterm a' l))]
  calc finSum (fun a' => finSum (fun l => finSum (fun a1 => finSum (fun a2 =>
          (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2))))))
      = finSum (fun a1 => finSum (fun a2 =>
          finSum (fun l => finSum (fun a' => conj (K l a' a2) * K l a' a1)) *
          ρ (encodePair (a1, b1)) (encodePair (a2, b2)))) := by
        rw [finSum_comm]
        calc finSum (fun l => finSum (fun a' => finSum (fun a1 => finSum (fun a2 =>
                (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2))))))
            = finSum (fun l => finSum (fun a1 => finSum (fun a2 => finSum (fun a' =>
                (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2)))))) :=
              finSum_congr (fun l => by
                rw [finSum_comm]
                exact finSum_congr (fun a1 => finSum_comm _))
          _ = finSum (fun a1 => finSum (fun a2 => finSum (fun l => finSum (fun a' =>
                (conj (K l a' a2) * K l a' a1) * ρ (encodePair (a1, b1)) (encodePair (a2, b2)))))) := by
              rw [finSum_comm]
              exact finSum_congr (fun a1 => finSum_comm _)
          _ = _ := finSum_congr (fun a1 => finSum_congr (fun a2 => by
              rw [← finSum_mul_right]
              exact finSum_congr (fun l => finSum_mul_right _ _)))
    _ = finSum (fun a1 => finSum (fun a2 =>
          matId dA a2 a1 * ρ (encodePair (a1, b1)) (encodePair (a2, b2)))) :=
        finSum_congr (fun a1 => finSum_congr (fun a2 => by
          have hEntry := congrFun (congrFun hTP a2) a1
          unfold matFinSum matMul cAdjoint at hEntry
          rw [hEntry]))
    _ = finSum (fun a1 => ρ (encodePair (a1, b1)) (encodePair (a1, b2))) :=
        finSum_congr (fun a1 => by
          rw [finSum_eq_single a1 (fun a2 hne => by simp [matId, hne, zero_mul])]
          simp [matId, one_mul])

/-- Local Bob channel commutes with tracing out Alice (`Tr_A`):
    `Tr_A((I_A ⊗ B)(ρ)) = B(Tr_A(ρ))`. -/
theorem tci_partialTraceSys_applyKrausRight {dA dB dB' r : Nat}
    (L : Fin r → Mat dB' dB (ComplexPair R))
    (ρ : Mat (dA * dB) (dA * dB) (ComplexPair R)) :
    partialTraceSys (tci_applyKrausRight L ρ) = tci_applyKraus L (partialTraceSys ρ) := by
  funext b1' b2'
  unfold partialTraceSys tci_applyKrausRight tci_applyKraus matFinSum
  have hterm : ∀ (a : Fin dA) (l : Fin r),
      matMul (matMul (matKron (matId dA) (L l)) ρ) (cAdjoint (matKron (matId dA) (L l)))
        (encodePair (a, b1')) (encodePair (a, b2')) =
      finSum (fun b1 : Fin dB => finSum (fun b2 : Fin dB =>
        (L l b1' b1 * conj (L l b2' b2)) * ρ (encodePair (a, b1)) (encodePair (a, b2)))) := by
    intro a l
    rw [tci_cAdjoint_matKron, cAdjoint_matId_cp]
    simp only [matMul]
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single a (fun a2 hne =>
      finSum_eq_zero (fun b2 => by
        simp only [matKron_encodePair, matId, hne, ↓reduceIte, zero_mul, mul_zero]))]
    have hstep : ∀ b2 : Fin dB,
        finSum (fun idx => matKron (matId dA) (L l) (encodePair (a, b1')) idx * ρ idx (encodePair (a, b2))) *
          matKron (matId dA) (cAdjoint (L l)) (encodePair (a, b2)) (encodePair (a, b2')) =
        finSum (fun b1 : Fin dB =>
          (L l b1' b1 * conj (L l b2' b2)) * ρ (encodePair (a, b1)) (encodePair (a, b2))) := by
      intro b2
      simp only [matKron_encodePair, matId, ↓reduceIte, one_mul, cAdjoint]
      rw [finSum_prod_encodePair]
      rw [finSum_eq_single a (fun a1 hne =>
        finSum_eq_zero (fun b1 => by
          simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
      rw [← finSum_mul_right]
      exact finSum_congr (fun b1 => by
        simp only [matKron_encodePair, matId, ↓reduceIte, one_mul]; poly_ring_r)
    rw [finSum_congr hstep, finSum_comm]
  rw [finSum_congr (fun a => finSum_congr (fun l => hterm a l)), finSum_comm]
  apply finSum_congr; intro l
  have hmul : matMul (matMul (L l) (fun t1 t2 => finSum (fun a : Fin dA =>
      ρ (encodePair (a, t1)) (encodePair (a, t2))))) (cAdjoint (L l)) b1' b2' =
      finSum (fun b1 : Fin dB => finSum (fun b2 : Fin dB =>
        (L l b1' b1 * conj (L l b2' b2)) * finSum (fun a : Fin dA =>
          ρ (encodePair (a, b1)) (encodePair (a, b2))))) := by
    simp only [matMul, cAdjoint]
    calc finSum (fun b2 => finSum (fun b1 => L l b1' b1 *
            finSum (fun a => ρ (encodePair (a, b1)) (encodePair (a, b2)))) * conj (L l b2' b2))
        = finSum (fun b2 => finSum (fun b1 =>
            (L l b1' b1 * conj (L l b2' b2)) *
              finSum (fun a => ρ (encodePair (a, b1)) (encodePair (a, b2))))) :=
          finSum_congr (fun b2 => by
            rw [← finSum_mul_right]
            exact finSum_congr (fun b1 => by poly_ring_r))
      _ = _ := finSum_comm _
  dsimp only
  rw [hmul]
  calc finSum (fun a => finSum (fun b1 => finSum (fun b2 =>
          (L l b1' b1 * conj (L l b2' b2)) * ρ (encodePair (a, b1)) (encodePair (a, b2)))))
      = finSum (fun b1 => finSum (fun a => finSum (fun b2 =>
          (L l b1' b1 * conj (L l b2' b2)) * ρ (encodePair (a, b1)) (encodePair (a, b2))))) :=
        finSum_comm _
    _ = finSum (fun b1 => finSum (fun b2 => finSum (fun a =>
          (L l b1' b1 * conj (L l b2' b2)) * ρ (encodePair (a, b1)) (encodePair (a, b2))))) :=
        finSum_congr (fun b1 => finSum_comm _)
    _ = _ := finSum_congr (fun b1 => finSum_congr (fun b2 => finSum_mul_left _ _))

/-- Tensor associator identity for partial traces (Alice→Bob shift):
    `Tr_M (Tr_{A'} (castAssoc M)) = Tr_{A' * M} M`. -/
theorem tci_partialTraceSys_castAssoc {dA' dM dB : Nat}
    (M : Mat ((dA' * dM) * dB) ((dA' * dM) * dB) (ComplexPair R)) :
    partialTraceSys (partialTraceSys (matCast (Nat.mul_assoc dA' dM dB) M)) =
      partialTraceSys M := by
  funext b1 b2
  unfold partialTraceSys matCast
  rw [finSum_comm, finSum_prod_encodePair]
  apply finSum_congr; intro a'
  apply finSum_congr; intro m
  have heq : ∀ b : Fin dB,
      Fin.cast (Nat.mul_assoc dA' dM dB).symm (encodePair (a', encodePair (m, b))) =
        encodePair (encodePair (a', m), b) := by
    intro b; apply Fin.ext
    change a'.val * (dM * dB) + (m.val * dB + b.val) = (a'.val * dM + m.val) * dB + b.val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [heq b1, heq b2]

/-- Tensor associator identity for partial traces (Bob→Alice shift):
    `Tr_{A * N} (castAssoc⁻¹ M) = Tr_N (Tr_A M)`. -/
theorem tci_partialTraceSys_castAssoc_symm {dA dN dB' : Nat}
    (M : Mat (dA * (dN * dB')) (dA * (dN * dB')) (ComplexPair R)) :
    partialTraceSys (matCast (Nat.mul_assoc dA dN dB').symm M) =
      partialTraceSys (partialTraceSys M) := by
  funext b1 b2
  unfold partialTraceSys matCast
  rw [finSum_prod_encodePair, finSum_comm]
  apply finSum_congr; intro n
  apply finSum_congr; intro a
  have heq : ∀ b : Fin dB',
      Fin.cast (Nat.mul_assoc dA dN dB').symm.symm (encodePair (encodePair (a, n), b)) =
        encodePair (a, encodePair (n, b)) := by
    intro b; apply Fin.ext
    change (a.val * dN + n.val) * dB' + b.val = a.val * (dN * dB') + (n.val * dB' + b.val)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [heq b1, heq b2]

end KrausChannels

/-- **Interactive Multi-Round Two-Party Quantum Communication Protocol (`TciQuantumCommProtocol`)**:
    Alice receives input `x : Fin K`. Starting from any `x`-independent shared state `ρ_0` on
    `H_{dA} ⊗ H_{dB}` (arbitrary unbounded prior entanglement `dB`), Alice and Bob exchange
    any finite sequence of:
    - `aliceToBob`: Alice applies an `x`-dependent TP Kraus channel `H_{dA} → H_{dA' * dM}` and
      transmits register `M` of dimension `dM` to Bob;
    - `bobToAlice`: Bob applies an `x`-independent TP Kraus channel `H_{dB} → H_{dN * dB'}` and
      transmits register `N` of dimension `dN` to Alice. -/
inductive TciQuantumCommProtocol (R : Type) [CommRingOps R] (K : Nat) :
    (dA dB dB_final : Nat) → Type where
  | stop {dA dB : Nat} : TciQuantumCommProtocol R K dA dB dB
  | aliceToBob {dA dB dA' dM dB_final : Nat}
      (r : Nat)
      (K_alice : Fin K → Fin r → Mat (dA' * dM) dA (ComplexPair R))
      (hTP : ∀ x, matFinSum (fun l => matMul (cAdjoint (K_alice x l)) (K_alice x l)) = matId dA)
      (rest : TciQuantumCommProtocol R K dA' (dM * dB) dB_final) :
      TciQuantumCommProtocol R K dA dB dB_final
  | bobToAlice {dA dB dN dB' dB_final : Nat}
      (r : Nat)
      (K_bob : Fin r → Mat (dN * dB') dB (ComplexPair R))
      (hTP : matFinSum (fun l => matMul (cAdjoint (K_bob l)) (K_bob l)) = matId dB)
      (rest : TciQuantumCommProtocol R K (dA * dN) dB' dB_final) :
      TciQuantumCommProtocol R K dA dB dB_final

/-- Product `D_{A→B} = ∏_{j ∈ A→B} d_{M_j}` of Alice-to-Bob message Hilbert-space dimensions. -/
def tci_protocolAliceDimProd {R : Type} [CommRingOps R] {K dA dB dB_final : Nat} :
    TciQuantumCommProtocol R K dA dB dB_final → Nat
  | .stop => 1
  | .aliceToBob (dM := dM) _ _ _ rest => dM * tci_protocolAliceDimProd rest
  | .bobToAlice _ _ _ rest => tci_protocolAliceDimProd rest

/-- Bob's final reduced density matrix `ρ_Bob^{final}(x)` produced by running protocol `P` on input
    `x : Fin K` from initial joint state `ρ` on `H_{dA} ⊗ H_{dB}`. -/
def tci_protocolFinalState {R : Type} [CommRingOps R] {K dA dB dB_final : Nat} :
    TciQuantumCommProtocol R K dA dB dB_final → Fin K →
      Mat (dA * dB) (dA * dB) (ComplexPair R) → Mat dB_final dB_final (ComplexPair R)
  | .stop, _, ρ => partialTraceSys ρ
  | .aliceToBob (dA' := dA') (dM := dM) (dB := dB) _ Ka _ rest, x, ρ =>
      tci_protocolFinalState rest x (matCast (Nat.mul_assoc dA' dM dB) (tci_applyKrausLeft (Ka x) ρ))
  | .bobToAlice (dA := dA) (dN := dN) (dB' := dB') _ Kb _ rest, x, ρ =>
      tci_protocolFinalState rest x (matCast (Nat.mul_assoc dA dN dB').symm (tci_applyKrausRight Kb ρ))

/-- **Inductive Dominating-Operator Invariant (`tci_protocol_exists_dom_op`)**:
    For any interactive protocol `P`, any `x`-indexed family of PSD joint states `ρ x`, and any
    `x`-independent PSD operator `Ω` dominating `Tr_A(ρ x) ⪯ Ω` for all `x`, there exists an
    `x`-independent PSD operator `Ω_fin` such that:
    1. `∀ x, P.finalState x (ρ x) ⪯ Ω_fin`, and
    2. `Tr(Ω_fin) = D_{A→B}^2 · Tr(Ω)` -/
theorem tci_protocol_exists_dom_op {R : Type} [LinearOrderedCommRing R] {K dA dB dB_final : Nat}
    (P : TciQuantumCommProtocol R K dA dB dB_final) :
    ∀ (ρ : Fin K → Mat (dA * dB) (dA * dB) (ComplexPair R))
      (Ω : Mat dB dB (ComplexPair R)),
      (∀ x, tci_IsPSD (ρ x)) →
      tci_IsPSD Ω →
      (∀ x, tci_LoewnerLe (partialTraceSys (ρ x)) Ω) →
      ∃ Ω_fin : Mat dB_final dB_final (ComplexPair R),
        tci_IsPSD Ω_fin ∧
        (∀ x, tci_LoewnerLe (tci_protocolFinalState P x (ρ x)) Ω_fin) ∧
        matTrace Ω_fin =
          ofReal (natCast (tci_protocolAliceDimProd P * tci_protocolAliceDimProd P)) * matTrace Ω := by
  induction P with
  | stop =>
      intro ρ Ω _ hΩ hdom
      refine ⟨Ω, hΩ, hdom, ?_⟩
      simp only [tci_protocolAliceDimProd, Nat.mul_one, natCast_one, ofReal_one, one_mul]
  | @aliceToBob dA dB dA' dM dB_final r Ka hTP rest ih =>
      intro ρ Ω hρ hΩ hdom
      let ρ' : Fin K → Mat (dA' * (dM * dB)) (dA' * (dM * dB)) (ComplexPair R) :=
        fun x => matCast (Nat.mul_assoc dA' dM dB) (tci_applyKrausLeft (Ka x) (ρ x))
      have hρ' : ∀ x, tci_IsPSD (ρ' x) := fun x =>
        tci_isPSD_matCast _ (tci_isPSD_kraus (fun l => matKron (Ka x l) (matId dB)) (hρ x))
      let Ω' : Mat (dM * dB) (dM * dB) (ComplexPair R) :=
        matScale (ofReal (natCast dM)) (matKron (matId dM) Ω)
      have hΩ' : tci_IsPSD Ω' :=
        tci_isPSD_scale_nonneg (natCast_nonneg_bp dM) (tci_isPSD_id_kron hΩ)
      have hdom' : ∀ x, tci_LoewnerLe (partialTraceSys (ρ' x)) Ω' := by
        intro x
        have hStepA := tci_psd_le_dim_mul_id_kron_partialTrace
          (partialTraceSys (ρ' x)) (tci_isPSD_partialTraceSys (hρ' x))
        have hNoSig : partialTraceSys (partialTraceSys (ρ' x)) = partialTraceSys (ρ x) := by
          dsimp only [ρ']
          rw [tci_partialTraceSys_castAssoc, tci_partialTraceSys_applyKrausLeft_of_TP (Ka x) (hTP x)]
        rw [hNoSig] at hStepA
        exact tci_loewnerLe_trans hStepA
          (tci_loewnerLe_scale_nonneg (natCast_nonneg_bp dM) (tci_loewnerLe_id_kron (hdom x)))
      obtain ⟨Ω_fin, hΩfin, hdomFin, htrFin⟩ := ih ρ' Ω' hρ' hΩ' hdom'
      refine ⟨Ω_fin, hΩfin, hdomFin, ?_⟩
      have htrΩ' : matTrace Ω' = ofReal (natCast (dM * dM)) * matTrace Ω := by
        dsimp only [Ω']
        rw [matTrace_scale_bp, matTrace_matKron, matTrace_matId_bp, ← mul_assoc]
        have hnat : ∀ k : Nat, (natCast k : ComplexPair R) = ofReal (natCast k) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [natCast_succ, natCast_succ, ofReal_add, ihk, ofReal_one]
        rw [hnat dM, ← ofReal_mul, ← natCast_mul]
      rw [htrFin, htrΩ']
      simp only [tci_protocolAliceDimProd]
      have hnat_mul : (ofReal (natCast (tci_protocolAliceDimProd rest * tci_protocolAliceDimProd rest)) : ComplexPair R) *
          ofReal (natCast (dM * dM)) =
          ofReal (natCast ((dM * tci_protocolAliceDimProd rest) * (dM * tci_protocolAliceDimProd rest))) := by
        rw [← ofReal_mul, ← natCast_mul]
        congr 2
        have hcomm : (tci_protocolAliceDimProd rest * tci_protocolAliceDimProd rest) * (dM * dM) =
            (dM * tci_protocolAliceDimProd rest) * (dM * tci_protocolAliceDimProd rest) := by
          have h1 := Nat.mul_comm dM (tci_protocolAliceDimProd rest)
          calc (tci_protocolAliceDimProd rest * tci_protocolAliceDimProd rest) * (dM * dM)
              = tci_protocolAliceDimProd rest * ((tci_protocolAliceDimProd rest * dM) * dM) := by
                  simp only [Nat.mul_assoc]
            _ = tci_protocolAliceDimProd rest * ((dM * tci_protocolAliceDimProd rest) * dM) := by
                  rw [h1]
            _ = (tci_protocolAliceDimProd rest * dM) * (tci_protocolAliceDimProd rest * dM) := by
                  simp only [Nat.mul_assoc]
            _ = (dM * tci_protocolAliceDimProd rest) * (dM * tci_protocolAliceDimProd rest) := by
                  rw [h1]
        rw [hcomm]
      rw [← mul_assoc, hnat_mul]
  | @bobToAlice dA dB dN dB' dB_final r Kb hTP rest ih =>
      intro ρ Ω hρ hΩ hdom
      let ρ' : Fin K → Mat ((dA * dN) * dB') ((dA * dN) * dB') (ComplexPair R) :=
        fun x => matCast (Nat.mul_assoc dA dN dB').symm (tci_applyKrausRight Kb (ρ x))
      have hρ' : ∀ x, tci_IsPSD (ρ' x) := fun x =>
        tci_isPSD_matCast _ (tci_isPSD_kraus (fun l => matKron (matId dA) (Kb l)) (hρ x))
      let Ω' : Mat dB' dB' (ComplexPair R) := partialTraceSys (tci_applyKraus Kb Ω)
      have hΩ' : tci_IsPSD Ω' := tci_isPSD_partialTraceSys (tci_isPSD_kraus Kb hΩ)
      have hdom' : ∀ x, tci_LoewnerLe (partialTraceSys (ρ' x)) Ω' := by
        intro x
        dsimp only [ρ', Ω']
        rw [tci_partialTraceSys_castAssoc_symm, tci_partialTraceSys_applyKrausRight]
        exact tci_loewnerLe_partialTraceSys (tci_loewnerLe_kraus Kb (hdom x))
      obtain ⟨Ω_fin, hΩfin, hdomFin, htrFin⟩ := ih ρ' Ω' hρ' hΩ' hdom'
      refine ⟨Ω_fin, hΩfin, hdomFin, ?_⟩
      have htrΩ' : matTrace Ω' = matTrace Ω := by
        dsimp only [Ω']
        rw [matTrace_partialTraceSys, tci_matTrace_applyKraus_of_TP Kb hTP Ω]
      rw [htrFin, htrΩ']; rfl

/-- **Step B — Multi-Round Entanglement-Assisted Superdense Bound (`tci_multiround_quantum_comm_sum_prob_le`)**:
    For any interactive quantum protocol `P` starting from any `x`-independent PSD shared state `ρ_0`
    (with arbitrary unbounded entanglement dimension `dB`), and any scaled POVM `{E_x}_{x : Fin K}`
    with each `E_x` Gram-PSD and `∑_x E_x = c_povm • I` (`0 ≤ c_povm`):
      `∑_{x : Fin K} Re Tr(E_x · ρ_Bob^{final}(x)) ≤ c_povm · D_{A→B}^2 · Re Tr(ρ_0)`
    (Setting `c_povm = 1` and `Tr(ρ_0) = 1` recovers the standard Nayak–Salzman theorem
    `∑_x Tr(E_x · ρ_Bob^{final}(x)) ≤ D_{A→B}^2`) -/
theorem tci_multiround_quantum_comm_sum_prob_le_scaled {R : Type} [LinearOrderedCommRing R]
    {K dA dB dB_final : Nat}
    (P : TciQuantumCommProtocol R K dA dB dB_final)
    (ρ0 : Mat (dA * dB) (dA * dB) (ComplexPair R)) (hρ0 : tci_IsPSD ρ0)
    (E : Fin K → Mat dB_final dB_final (ComplexPair R))
    (hE_gram : ∀ x : Fin K, tci_IsGramPSD (E x))
    (c_povm : R)
    (hE_sum : matFinSum E = matScale (ofReal c_povm) (matId dB_final)) :
    le (finSum (fun x : Fin K => (matTrace (matMul (E x) (tci_protocolFinalState P x ρ0))).re))
      (c_povm * natCast (tci_protocolAliceDimProd P * tci_protocolAliceDimProd P) * (matTrace ρ0).re) := by
  obtain ⟨Ω_fin, _, hdomFin, htrFin⟩ := tci_protocol_exists_dom_op P (fun _ => ρ0) (partialTraceSys ρ0)
    (fun _ => hρ0) (tci_isPSD_partialTraceSys hρ0) (fun _ => tci_loewnerLe_refl _)
  have hsum_le : le
      (finSum (fun x : Fin K => (matTrace (matMul (E x) (tci_protocolFinalState P x ρ0))).re))
      (finSum (fun x : Fin K => (matTrace (matMul (E x) Ω_fin)).re)) :=
    finSum_le_bp (fun x => tci_trace_mul_gram_mono (hE_gram x) (hdomFin x))
  have hsum_eq : finSum (fun x : Fin K => (matTrace (matMul (E x) Ω_fin)).re) =
      c_povm * natCast (tci_protocolAliceDimProd P * tci_protocolAliceDimProd P) * (matTrace ρ0).re := by
    rw [← tci_re_finSum, ← matTrace_matFinSum_bp]
    have hmul : matFinSum (fun x : Fin K => matMul (E x) Ω_fin) = matMul (matFinSum E) Ω_fin := by
      funext i j; unfold matFinSum matMul
      calc finSum (fun x => finSum (fun k => E x i k * Ω_fin k j))
          = finSum (fun k => finSum (fun x => E x i k * Ω_fin k j)) := finSum_comm _
        _ = finSum (fun k => finSum (fun x => E x i k) * Ω_fin k j) :=
            finSum_congr (fun k => finSum_mul_right _ _)
    rw [hmul, hE_sum, matMul_scale_left, matMul_id_left, matTrace_scale_bp,
        htrFin, matTrace_partialTraceSys, ← mul_assoc, ← ofReal_mul,
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rwa [← hsum_eq]

/-- Unit-POVM (`∑_x E_x = I`), unit-trace (`Tr(ρ_0) = 1`) form of the multi-round Nayak–Salzman bound:
    `∑_x Re Tr(E_x · ρ_Bob^{final}(x)) ≤ D_{A→B}^2` -/
theorem tci_multiround_quantum_comm_sum_prob_le {R : Type} [LinearOrderedCommRing R]
    {K dA dB dB_final : Nat}
    (P : TciQuantumCommProtocol R K dA dB dB_final)
    (ρ0 : Mat (dA * dB) (dA * dB) (ComplexPair R)) (hρ0 : tci_IsPSD ρ0)
    (hTr1 : matTrace ρ0 = 1)
    (E : Fin K → Mat dB_final dB_final (ComplexPair R))
    (hE_gram : ∀ x : Fin K, tci_IsGramPSD (E x))
    (hE_sum : matFinSum E = matId dB_final) :
    le (finSum (fun x : Fin K => (matTrace (matMul (E x) (tci_protocolFinalState P x ρ0))).re))
      (natCast (tci_protocolAliceDimProd P * tci_protocolAliceDimProd P)) := by
  have h := tci_multiround_quantum_comm_sum_prob_le_scaled P ρ0 hρ0 E hE_gram 1
    (by rw [ofReal_one, matScale_one_bp]; exact hE_sum)
  rw [hTr1, one_re, one_mul, mul_one] at h
  exact h

end StepBMultiRoundComm

/-! #### Step C1: Cleve–van Dam–Nielsen–Tapp (PRL 1998) Phase Kickback & 4-Pass `IP_2` Quantum Lower Bound -/

section StepCCvDNT98

section CvDNTDefs

variable {R : Type} [CommRingOps R]

private theorem tci_cProjKetCP_conj {m n : Nat} (M : Mat m n (ComplexPair R))
    (v : Fin n → ComplexPair R) :
    matMul (matMul M (cProjKetCP v)) (cAdjoint M) = cProjKetCP (tci_cMatVecRect M v) := by
  funext i j
  simp only [matMul, cProjKetCP, cOuterKetCP, cAdjoint, tci_cMatVecRect]
  rw [conj_finSum]
  calc finSum (fun b => finSum (fun a => M i a * (v a * conj (v b))) * conj (M j b))
      = finSum (fun b => finSum (fun a => M i a * v a) * conj (M j b * v b)) :=
        finSum_congr (fun b => by
          rw [conj_mul]
          have h1 : finSum (fun a => M i a * (v a * conj (v b))) =
              finSum (fun a => M i a * v a) * conj (v b) := by
            rw [← finSum_mul_right]
            exact finSum_congr (fun a => (mul_assoc _ _ _).symm)
          rw [h1]; poly_ring_r)
    _ = finSum (fun a => M i a * v a) * finSum (fun b => conj (M j b * v b)) :=
        finSum_mul_left _ _

private theorem tci_matCast_cProjKetCP {m n : Nat} (h : m = n) (v : Fin m → ComplexPair R) :
    matCast h (cProjKetCP v) = cProjKetCP (fun i : Fin n => v (Fin.cast h.symm i)) := by
  subst h; rfl

private theorem tci_cNormSq_of_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (v : Fin D → ComplexPair R) :
    cNormSq (cMatVec U v) = cNormSq v :=
  cNormSq_cMatVec_of_unitary hU v

private theorem tci_cInner_cMatVec_unitary_left {D : Nat} {U : Mat D D (ComplexPair R)}
    (u v : Fin D → ComplexPair R) :
    cInner u (cMatVec (cAdjoint U) v) = cInner (cMatVec U u) v := by
  rw [← tci_cMatVecRect_sq_eq, tci_cInner_cMatVecRect_left, cAdjoint_cAdjoint_cp,
      tci_cMatVecRect_sq_eq]

/-- Lift an Alice+Memory operator `U` on `H_{dA} ⊗ H_{Dq}` to `H_{dA} ⊗ (H_{Dq} ⊗ H_{dB})`. -/
def tci_liftAlice {dA Dq dB : Nat} (U : Mat (dA * Dq) (dA * Dq) (ComplexPair R)) :
    Mat (dA * (Dq * dB)) (dA * (Dq * dB)) (ComplexPair R) :=
  matCast (Nat.mul_assoc dA Dq dB) (matKron U (matId dB))

/-- Lift a Memory+Bob operator `V` on `H_{Dq} ⊗ H_{dB}` to `H_{dA} ⊗ (H_{Dq} ⊗ H_{dB})`. -/
def tci_liftBob {dA Dq dB : Nat} (V : Mat (Dq * dB) (Dq * dB) (ComplexPair R)) :
    Mat (dA * (Dq * dB)) (dA * (Dq * dB)) (ComplexPair R) :=
  matKron (matId dA) V

private theorem tci_isUnitaryMat_kron {m n : Nat}
    {A : Mat m m (ComplexPair R)} {B : Mat n n (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matKron A B) := by
  refine ⟨?_, ?_⟩
  · rw [tci_cAdjoint_matKron, matKron_mul, hA.1, hB.1, matKron_id]
  · rw [tci_cAdjoint_matKron, matKron_mul, hA.2, hB.2, matKron_id]

private theorem tci_isUnitaryMat_matCast {m n : Nat} (h : m = n)
    {U : Mat m m (ComplexPair R)} (hU : IsUnitaryMat U) : IsUnitaryMat (matCast h U) := by
  subst h; exact hU

theorem tci_liftAlice_unitary {dA Dq dB : Nat} {U : Mat (dA * Dq) (dA * Dq) (ComplexPair R)}
    (hU : IsUnitaryMat U) : IsUnitaryMat (tci_liftAlice (dB := dB) U) :=
  tci_isUnitaryMat_matCast _ (tci_isUnitaryMat_kron hU (isUnitaryMat_id dB))

theorem tci_liftBob_unitary {dA Dq dB : Nat} {V : Mat (Dq * dB) (Dq * dB) (ComplexPair R)}
    (hV : IsUnitaryMat V) : IsUnitaryMat (tci_liftBob (dA := dA) V) :=
  tci_isUnitaryMat_kron (isUnitaryMat_id dA) hV

theorem tci_cAdjoint_liftAlice {dA Dq dB : Nat} (U : Mat (dA * Dq) (dA * Dq) (ComplexPair R)) :
    cAdjoint (tci_liftAlice (dB := dB) U) = tci_liftAlice (cAdjoint U) := by
  unfold tci_liftAlice
  rw [tci_cAdjoint_matCast, tci_cAdjoint_matKron, cAdjoint_matId_cp]

theorem tci_cAdjoint_liftBob {dA Dq dB : Nat} (V : Mat (Dq * dB) (Dq * dB) (ComplexPair R)) :
    cAdjoint (tci_liftBob (dA := dA) V) = tci_liftBob (cAdjoint V) := by
  unfold tci_liftBob
  rw [tci_cAdjoint_matKron, cAdjoint_matId_cp]

/-- **4-Pass Unitary Entanglement-Assisted Quantum Streaming Protocol for `IP_2(x, y)`**:
    Starts from any prior shared state `ψ0` on `H_{dA} ⊗ H_{Dq} ⊗ H_{dB}` (arbitrary unbounded
    prior EPR entanglement / catalytic space `dA, dB`) and streams `(x, y, x, y)` through a
    quantum memory register of Hilbert dimension `Dq` (`Dq = 2^{S_q}` for `S_q` qubits). -/
structure TciFourPassQuantumIP2Protocol (N dA Dq dB : Nat) (R : Type) [CommRingOps R] where
  ψ0 : Fin (dA * (Dq * dB)) → ComplexPair R
  U1 : (Fin N → Bool) → Mat (dA * Dq) (dA * Dq) (ComplexPair R)
  V2 : (Fin N → Bool) → Mat (Dq * dB) (Dq * dB) (ComplexPair R)
  U3 : (Fin N → Bool) → Mat (dA * Dq) (dA * Dq) (ComplexPair R)
  V4 : (Fin N → Bool) → Mat (Dq * dB) (Dq * dB) (ComplexPair R)
  U1_unitary : ∀ x, IsUnitaryMat (U1 x)
  V2_unitary : ∀ y, IsUnitaryMat (V2 y)
  U3_unitary : ∀ x, IsUnitaryMat (U3 x)
  V4_unitary : ∀ y, IsUnitaryMat (V4 y)
  isAcc : Fin (Dq * dB) → Bool

/-- State after Pass 1 (Alice holds `x`, independent of `y`). -/
def TciFourPassQuantumIP2Protocol.stateAfterPass1 {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x : Fin N → Bool) :
    Fin (dA * (Dq * dB)) → ComplexPair R :=
  cMatVec (tci_liftAlice (P.U1 x)) P.ψ0

/-- Composite passes 2-3-4 unitary `W(x, y) = V4(y) · U3(x) · V2(y)` on `H_{dA} ⊗ H_{Dq} ⊗ H_{dB}`. -/
def TciFourPassQuantumIP2Protocol.passes234 {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x y : Fin N → Bool) :
    Mat (dA * (Dq * dB)) (dA * (Dq * dB)) (ComplexPair R) :=
  matMul (tci_liftBob (P.V4 y)) (matMul (tci_liftAlice (P.U3 x)) (tci_liftBob (P.V2 y)))

/-- Final pure state after all 4 passes on input `(x, y)`. -/
def TciFourPassQuantumIP2Protocol.finalState {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x y : Fin N → Bool) :
    Fin (dA * (Dq * dB)) → ComplexPair R :=
  cMatVec (P.passes234 x y) (P.stateAfterPass1 x)

/-- Unnormalized error weight `‖P_{bad}(x, y) |Ψ_final(x, y)⟩‖^2` on input `(x, y)`:
    equals `Pr[wrong output | x, y] · ‖ψ0‖^2`. -/
def TciFourPassQuantumIP2Protocol.errNormSq {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x y : Fin N → Bool) : R :=
  finSum (fun idx : Fin (dA * (Dq * dB)) =>
    if P.isAcc (splitIdx idx).2 != tci_ip2 x y then normSq (P.finalState x y idx) else 0)

/-- Diagonal phase-kickback unitary `Z_acc = diag((-1)^{isAcc(mb)})` on `H_{Dq} ⊗ H_{dB}`. -/
def tci_phaseKickZ {Dq dB : Nat} (isAcc : Fin (Dq * dB) → Bool) :
    Mat (Dq * dB) (Dq * dB) (ComplexPair R) :=
  fun i j => if i = j then phaseR (isAcc i) else 0

theorem tci_phaseKickZ_unitary {Dq dB : Nat} (isAcc : Fin (Dq * dB) → Bool) :
    IsUnitaryMat (tci_phaseKickZ (R := R) isAcc) := by
  have hadj : cAdjoint (tci_phaseKickZ (R := R) isAcc) = tci_phaseKickZ isAcc := by
    funext i j; simp only [cAdjoint, tci_phaseKickZ]
    by_cases h : j = i
    · subst h; rw [tci_ite_pos rfl]
      cases isAcc j <;> (ext <;> simp [phaseR] <;> poly_ring_r)
    · rw [tci_ite_neg h, tci_ite_neg (Ne.symm h)]
      ext <;> simp <;> poly_ring_r
  have hsq : matMul (tci_phaseKickZ (R := R) isAcc) (tci_phaseKickZ isAcc) = matId (Dq * dB) := by
    funext i j; simp only [matMul, tci_phaseKickZ, matId]
    rw [finSum_eq_single i (fun l hl => by rw [tci_ite_neg (Ne.symm hl), zero_mul])]
    rw [tci_ite_pos rfl]
    by_cases hij : i = j
    · subst hij; rw [tci_ite_pos rfl]
      cases isAcc i <;> (ext <;> simp [phaseR] <;> poly_ring_r)
    · rw [tci_ite_neg hij, tci_ite_neg hij, mul_zero]
  exact ⟨by rw [hadj, hsq], by rw [hadj, hsq]⟩

/-- Kickback branch vector `W(x, y)† Z_acc W(x, y) |ϕ_1(x)⟩` for input `(x, y)`. -/
def TciFourPassQuantumIP2Protocol.kickBranch {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x y : Fin N → Bool) :
    Fin (dA * (Dq * dB)) → ComplexPair R :=
  cMatVec (cAdjoint (P.passes234 x y))
    (cMatVec (tci_liftBob (tci_phaseKickZ P.isAcc)) (P.finalState x y))

/-- Hadamard-projected recovery vector `|ξ_x⟩ = ∑_{y ∈ {0,1}^N} (-1)^{x · y} W(x, y)† Z_acc W(x, y) |ϕ_1(x)⟩`. -/
def TciFourPassQuantumIP2Protocol.hadamardRecoveryVec {N dA Dq dB : Nat} {R : Type} [CommRingOps R]
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x : Fin (2 ^ N)) :
    Fin (dA * (Dq * dB)) → ComplexPair R :=
  fun idx => finSum (fun y : Fin (2 ^ N) =>
    phaseR (bitVecDot (decodeBits x) (decodeBits y)) *
      P.kickBranch (decodeBits x) (decodeBits y) idx)

end CvDNTDefs

section CvDNTProof

variable {R : Type} [LinearOrderedCommRing R]

/-- **Cleve–van Dam–Nielsen–Tapp Exact Phase-Kickback Identity (`tci_cvdnt_ip2_phase_kickback`)**:
    For every `x : Fin (2^N)`:
    1. `⟨ϕ_1(x) | ξ_x⟩ = ofReal (∑_{y : Fin (2^N)} (‖ψ0‖^2 - 2 · errNormSq(x, y)))`
    2. If `errNormSq(x, y) ≤ ε · ‖ψ0‖^2` for all `y` and `0 ≤ 1 - 2ε`, then:
       `(2^N · (1 - 2ε) · ‖ψ0‖^2)^2 ≤ ‖ψ0‖^2 · ‖ξ_x‖^2` -/
theorem tci_cvdnt_ip2_phase_kickback {N dA Dq dB : Nat}
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) (x : Fin (2 ^ N)) :
    cInner (P.stateAfterPass1 (decodeBits x)) (P.hadamardRecoveryVec x) =
      ofReal (finSum (fun y : Fin (2 ^ N) =>
        cNormSq P.ψ0 - natCast 2 * P.errNormSq (decodeBits x) (decodeBits y))) ∧
    (∀ ε : R, le 0 (1 - natCast 2 * ε) →
      (∀ y : Fin (2 ^ N), le (P.errNormSq (decodeBits x) (decodeBits y)) (ε * cNormSq P.ψ0)) →
      le ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
          (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0))
        (cNormSq P.ψ0 * cNormSq (P.hadamardRecoveryVec x))) := by
  let xv := decodeBits x
  have hnorm1 : cNormSq (P.stateAfterPass1 xv) = cNormSq P.ψ0 :=
    tci_cNormSq_of_unitary (tci_liftAlice_unitary (P.U1_unitary xv)) P.ψ0
  have hW_unit : ∀ yv : Fin N → Bool, IsUnitaryMat (P.passes234 xv yv) := fun yv =>
    isUnitaryMat_mul (tci_liftBob_unitary (P.V4_unitary yv))
      (isUnitaryMat_mul (tci_liftAlice_unitary (P.U3_unitary xv))
        (tci_liftBob_unitary (P.V2_unitary yv)))
  have hbranch : ∀ y : Fin (2 ^ N),
      phaseR (bitVecDot xv (decodeBits y)) *
        cInner (P.stateAfterPass1 xv) (P.kickBranch xv (decodeBits y)) =
      ofReal (cNormSq P.ψ0 - natCast 2 * P.errNormSq xv (decodeBits y)) := by
    intro y
    let yv := decodeBits y
    unfold TciFourPassQuantumIP2Protocol.kickBranch
    rw [tci_cInner_cMatVec_unitary_left]
    change phaseR (tci_ip2 xv yv) *
        cInner (P.finalState xv yv) (cMatVec (tci_liftBob (tci_phaseKickZ P.isAcc)) (P.finalState xv yv)) = _
    have hZmv : ∀ idx : Fin (dA * (Dq * dB)),
        cMatVec (tci_liftBob (tci_phaseKickZ (R := R) P.isAcc)) (P.finalState xv yv) idx =
          phaseR (P.isAcc (splitIdx idx).2) * P.finalState xv yv idx := by
      intro idx
      obtain ⟨a, mb, rfl⟩ : ∃ a mb, idx = encodePair (a, mb) :=
        ⟨(splitIdx idx).1, (splitIdx idx).2, (encodePair_splitIdx idx).symm⟩
      simp only [splitIdx_encodePair]
      change finSum (fun col => matKron (matId dA) (tci_phaseKickZ P.isAcc) (encodePair (a, mb)) col *
          P.finalState xv yv col) = phaseR (P.isAcc mb) * P.finalState xv yv (encodePair (a, mb))
      rw [finSum_prod_encodePair]
      rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun mb' => by
        simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
      rw [finSum_eq_single mb (fun mb' hne => by
        simp only [matKron_encodePair, matId, tci_phaseKickZ, Ne.symm hne, ↓reduceIte, mul_zero, zero_mul])]
      simp only [matKron_encodePair, matId, tci_phaseKickZ, ↓reduceIte, one_mul]
    unfold cInner
    rw [← finSum_mul_left]
    have hterm : ∀ idx : Fin (dA * (Dq * dB)),
        phaseR (tci_ip2 xv yv) *
          (conj (P.finalState xv yv idx) *
            cMatVec (tci_liftBob (tci_phaseKickZ P.isAcc)) (P.finalState xv yv) idx) =
        ofReal (normSq (P.finalState xv yv idx) -
          natCast 2 * (if P.isAcc (splitIdx idx).2 != tci_ip2 xv yv then normSq (P.finalState xv yv idx) else 0)) := by
      intro idx
      rw [hZmv idx]
      have hreord : phaseR (tci_ip2 xv yv) * (conj (P.finalState xv yv idx) *
          (phaseR (P.isAcc (splitIdx idx).2) * P.finalState xv yv idx)) =
          (phaseR (tci_ip2 xv yv) * phaseR (P.isAcc (splitIdx idx).2)) *
            ofReal (normSq (P.finalState xv yv idx)) := by
        rw [← conj_mul_self (P.finalState xv yv idx)]; poly_ring_r
      rw [hreord]
      cases h1 : tci_ip2 xv yv <;> cases h2 : P.isAcc (splitIdx idx).2 <;>
        simp only [phaseR, bne_self_eq_false, bne_iff_ne, Bool.false_eq_true,
          ↓reduceIte, mul_zero, sub_zero, one_mul, neg_mul, mul_one,
          natCast_two_eq_one_add_one] <;>
        (ext <;> simp <;> poly_ring_r)
    rw [finSum_congr hterm, ← ofReal_finSum, finSum_sub, finSum_mul_left]
    have hfn : cNormSq (P.finalState xv yv) = cNormSq P.ψ0 := by
      unfold TciFourPassQuantumIP2Protocol.finalState
      rw [tci_cNormSq_of_unitary (hW_unit yv), hnorm1]
    exact congrArg ofReal (by rw [← hfn]; rfl)
  have hinner : cInner (P.stateAfterPass1 xv) (P.hadamardRecoveryVec x) =
      ofReal (finSum (fun y : Fin (2 ^ N) =>
        cNormSq P.ψ0 - natCast 2 * P.errNormSq xv (decodeBits y))) := by
    unfold cInner TciFourPassQuantumIP2Protocol.hadamardRecoveryVec
    calc finSum (fun idx => conj (P.stateAfterPass1 xv idx) *
            finSum (fun y => phaseR (bitVecDot xv (decodeBits y)) * P.kickBranch xv (decodeBits y) idx))
        = finSum (fun idx => finSum (fun y => conj (P.stateAfterPass1 xv idx) *
            (phaseR (bitVecDot xv (decodeBits y)) * P.kickBranch xv (decodeBits y) idx))) :=
          finSum_congr (fun idx => (finSum_mul_left _ _).symm)
      _ = finSum (fun y => finSum (fun idx => phaseR (bitVecDot xv (decodeBits y)) *
            (conj (P.stateAfterPass1 xv idx) * P.kickBranch xv (decodeBits y) idx))) := by
          rw [finSum_comm]
          exact finSum_congr (fun y => finSum_congr (fun idx => by poly_ring_r))
      _ = finSum (fun y => phaseR (bitVecDot xv (decodeBits y)) *
            cInner (P.stateAfterPass1 xv) (P.kickBranch xv (decodeBits y))) :=
          finSum_congr (fun y => finSum_mul_left _ _)
      _ = finSum (fun y => ofReal (cNormSq P.ψ0 - natCast 2 * P.errNormSq xv (decodeBits y))) :=
          finSum_congr hbranch
      _ = _ := (ofReal_finSum _).symm
  refine ⟨hinner, fun ε h1m2 herr => ?_⟩
  have hsum_ge : le (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)
      (finSum (fun y : Fin (2 ^ N) => cNormSq P.ψ0 - natCast 2 * P.errNormSq xv (decodeBits y))) := by
    have hconst : natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0 =
        finSum (fun _ : Fin (2 ^ N) => (1 - natCast 2 * ε) * cNormSq P.ψ0) := by
      rw [finSum_congr (g := fun _ : Fin (2 ^ N) => ((1 - natCast 2 * ε) * cNormSq P.ψ0) * 1)
          (fun _ => (mul_one _).symm), finSum_mul_left, finSum_one (2 ^ N)]
      poly_ring_r
    rw [hconst]
    apply finSum_le_bp; intro y
    have h1 : le (natCast 2 * P.errNormSq xv (decodeBits y)) (natCast 2 * (ε * cNormSq P.ψ0)) :=
      mul_le_mul_of_nonneg_left_bp (Or.inl zero_lt_two_bp) (herr y)
    rw [le_iff_sub_nonneg_bp] at h1 ⊢
    have heq : (cNormSq P.ψ0 - natCast 2 * P.errNormSq xv (decodeBits y)) -
        (1 - natCast 2 * ε) * cNormSq P.ψ0 =
        natCast 2 * (ε * cNormSq P.ψ0) - natCast 2 * P.errNormSq xv (decodeBits y) := by
      poly_ring_r
    rwa [heq]
  have hLHS_nn : le 0 (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) :=
    mul_nonneg (mul_nonneg (natCast_nonneg_bp (2 ^ N)) h1m2) (qco_cNormSq_nonneg P.ψ0)
  have hsq_le : le ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
      (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0))
      (normSq (cInner (P.stateAfterPass1 xv) (P.hadamardRecoveryVec x))) := by
    rw [hinner, normSq_ofReal]
    exact le_trans (mul_le_mul_of_nonneg_right_bp hsum_ge hLHS_nn)
      (mul_le_mul_of_nonneg_left_bp (le_trans hLHS_nn hsum_ge) hsum_ge)
  have hcs := tci_complex_cauchy_schwarz (P.stateAfterPass1 xv) (P.hadamardRecoveryVec x)
  rw [hnorm1] at hcs
  exact le_trans hsq_le hcs

/-! #### 5-Round Interactive Reduction of 4-Pass Unitary `IP_2` to `TciQuantumCommProtocol` (`D_{A→B} = D_q^3`) -/

/-- Pack a `y`-indexed family of `H_{dA} ⊗ (H_{Dq} ⊗ H_{dB})` vectors into Alice-holds-`M` shape
    `H_{dA * Dq} ⊗ H_{2^N * dB}`. -/
def tci_packAlice {N dA Dq dB : Nat}
    (v : Fin (2 ^ N) → Fin (dA * (Dq * dB)) → ComplexPair R) :
    Fin ((dA * Dq) * (2 ^ N * dB)) → ComplexPair R :=
  fun idx =>
    let am := splitIdx (splitIdx idx).1
    let yb := splitIdx (splitIdx idx).2
    v yb.1 (encodePair (am.1, encodePair (am.2, yb.2)))

/-- Pack a `y`-indexed family of `H_{dA} ⊗ (H_{Dq} ⊗ H_{dB})` vectors into Bob-holds-`M` shape
    `H_{dA} ⊗ H_{Dq * (2^N * dB)}`. -/
def tci_packBob {N dA Dq dB : Nat}
    (v : Fin (2 ^ N) → Fin (dA * (Dq * dB)) → ComplexPair R) :
    Fin (dA * (Dq * (2 ^ N * dB))) → ComplexPair R :=
  fun idx =>
    let a := (splitIdx idx).1
    let m := (splitIdx (splitIdx idx).2).1
    let yb := splitIdx (splitIdx (splitIdx idx).2).2
    v yb.1 (encodePair (a, encodePair (m, yb.2)))

/-- Bob's `y`-controlled local unitary on `H_{Dq} ⊗ (H_{2^N} ⊗ H_{dB})`. -/
def tci_ctrlBobMat {N Dq dB : Nat}
    (V : Fin (2 ^ N) → Mat (Dq * dB) (Dq * dB) (ComplexPair R)) :
    Mat (Dq * (2 ^ N * dB)) (Dq * (2 ^ N * dB)) (ComplexPair R) :=
  fun r c =>
    let mr := (splitIdx r).1; let ybr := splitIdx (splitIdx r).2
    let mc := (splitIdx c).1; let ybc := splitIdx (splitIdx c).2
    if ybr.1 = ybc.1 then V ybr.1 (encodePair (mr, ybr.2)) (encodePair (mc, ybc.2)) else 0

theorem tci_ctrlBobMat_unitary {N Dq dB : Nat}
    (V : Fin (2 ^ N) → Mat (Dq * dB) (Dq * dB) (ComplexPair R))
    (hV : ∀ y, IsUnitaryMat (V y)) :
    IsUnitaryMat (tci_ctrlBobMat V) := by
  have hadj : cAdjoint (tci_ctrlBobMat V) = tci_ctrlBobMat (fun y => cAdjoint (V y)) := by
    apply mat_prod_ext; intro m1 yb1 m2 yb2
    obtain ⟨y1, b1, rfl⟩ : ∃ y1 b1, yb1 = encodePair (y1, b1) :=
      ⟨(splitIdx yb1).1, (splitIdx yb1).2, (encodePair_splitIdx yb1).symm⟩
    obtain ⟨y2, b2, rfl⟩ : ∃ y2 b2, yb2 = encodePair (y2, b2) :=
      ⟨(splitIdx yb2).1, (splitIdx yb2).2, (encodePair_splitIdx yb2).symm⟩
    simp only [cAdjoint, tci_ctrlBobMat, splitIdx_encodePair]
    by_cases hy : y1 = y2
    · subst hy; rw [tci_ite_pos rfl, tci_ite_pos rfl]
    · rw [tci_ite_neg (Ne.symm hy), tci_ite_neg hy]; ext <;> simp <;> poly_ring_r
  have hmul : ∀ (A B : Fin (2 ^ N) → Mat (Dq * dB) (Dq * dB) (ComplexPair R)),
      matMul (tci_ctrlBobMat A) (tci_ctrlBobMat B) = tci_ctrlBobMat (fun y => matMul (A y) (B y)) := by
    intro A B
    apply mat_prod_ext; intro m1 yb1 m2 yb2
    obtain ⟨y1, b1, rfl⟩ : ∃ y1 b1, yb1 = encodePair (y1, b1) :=
      ⟨(splitIdx yb1).1, (splitIdx yb1).2, (encodePair_splitIdx yb1).symm⟩
    obtain ⟨y2, b2, rfl⟩ : ∃ y2 b2, yb2 = encodePair (y2, b2) :=
      ⟨(splitIdx yb2).1, (splitIdx yb2).2, (encodePair_splitIdx yb2).symm⟩
    simp only [matMul, tci_ctrlBobMat, splitIdx_encodePair]
    rw [finSum_prod_encodePair]
    have hstep : ∀ mk : Fin Dq,
        finSum (fun ybk : Fin (2 ^ N * dB) =>
          (if y1 = (splitIdx ybk).1 then A y1 (encodePair (m1, b1)) (encodePair (mk, (splitIdx ybk).2)) else 0) *
          (if (splitIdx ybk).1 = y2 then B (splitIdx ybk).1 (encodePair (mk, (splitIdx ybk).2)) (encodePair (m2, b2)) else 0)) =
        if y1 = y2 then finSum (fun bk : Fin dB =>
          A y1 (encodePair (m1, b1)) (encodePair (mk, bk)) *
            B y1 (encodePair (mk, bk)) (encodePair (m2, b2))) else 0 := by
      intro mk
      rw [finSum_prod_encodePair]
      rw [finSum_eq_single y1 (fun yk hne => finSum_eq_zero (fun bk => by
        simp only [splitIdx_encodePair]
        rw [tci_ite_neg (Ne.symm hne), zero_mul]))]
      by_cases hy : y1 = y2
      · subst hy
        rw [tci_ite_pos rfl]
        exact finSum_congr (fun bk => by
          simp only [splitIdx_encodePair, ↓reduceIte])
      · rw [tci_ite_neg hy]
        exact finSum_eq_zero (fun bk => by
          simp only [splitIdx_encodePair, ↓reduceIte]
          rw [tci_ite_neg hy, mul_zero])
    simp only [splitIdx_encodePair]
    rw [finSum_congr hstep]
    by_cases hy : y1 = y2
    · subst hy
      rw [tci_ite_pos rfl, finSum_prod_encodePair]
      exact finSum_congr (fun mk => tci_ite_pos rfl)
    · rw [tci_ite_neg hy]
      exact finSum_eq_zero (fun _ => tci_ite_neg hy)
  have hid : tci_ctrlBobMat (fun _ : Fin (2 ^ N) => matId (Dq * dB) (R := ComplexPair R)) =
      matId (Dq * (2 ^ N * dB)) := by
    apply mat_prod_ext; intro m1 yb1 m2 yb2
    obtain ⟨y1, b1, rfl⟩ : ∃ y1 b1, yb1 = encodePair (y1, b1) :=
      ⟨(splitIdx yb1).1, (splitIdx yb1).2, (encodePair_splitIdx yb1).symm⟩
    obtain ⟨y2, b2, rfl⟩ : ∃ y2 b2, yb2 = encodePair (y2, b2) :=
      ⟨(splitIdx yb2).1, (splitIdx yb2).2, (encodePair_splitIdx yb2).symm⟩
    simp only [tci_ctrlBobMat, matId, splitIdx_encodePair]
    by_cases hy : y1 = y2
    · subst hy
      rw [tci_ite_pos rfl]
      by_cases hm : m1 = m2
      · by_cases hb : b1 = b2
        · subst hm hb; simp
        · have h1 : encodePair (m1, b1) ≠ encodePair (m2, b2) := fun h => hb (congrArg Prod.snd (encodePair_inj h))
          have h2 : encodePair (m1, encodePair (y1, b1)) ≠ encodePair (m2, encodePair (y1, b2)) := fun h =>
            hb (congrArg Prod.snd (encodePair_inj (congrArg Prod.snd (encodePair_inj h))))
          rw [tci_ite_neg h1, tci_ite_neg h2]
      · have h1 : encodePair (m1, b1) ≠ encodePair (m2, b2) := fun h => hm (congrArg Prod.fst (encodePair_inj h))
        have h2 : encodePair (m1, encodePair (y1, b1)) ≠ encodePair (m2, encodePair (y1, b2)) := fun h =>
          hm (congrArg Prod.fst (encodePair_inj h))
        rw [tci_ite_neg h1, tci_ite_neg h2]
    · have h2 : encodePair (m1, encodePair (y1, b1)) ≠ encodePair (m2, encodePair (y2, b2)) := fun h =>
        hy (congrArg Prod.fst (encodePair_inj (congrArg Prod.snd (encodePair_inj h))))
      rw [tci_ite_neg hy, tci_ite_neg h2]
  refine ⟨?_, ?_⟩
  · rw [hadj, hmul]
    have h1 : (fun y => matMul (cAdjoint (V y)) (V y)) = fun _ => matId (Dq * dB) :=
      funext (fun y => (hV y).1)
    rw [h1, hid]
  · rw [hadj, hmul]
    have h2 : (fun y => matMul (V y) (cAdjoint (V y))) = fun _ => matId (Dq * dB) :=
      funext (fun y => (hV y).2)
    rw [h2, hid]

/-- Action of Alice unitary `U` on `tci_packAlice v` shifts cleanly into `tci_packBob`. -/
private theorem tci_stepAlice_pack {N dA Dq dB : Nat}
    (U : Mat (dA * Dq) (dA * Dq) (ComplexPair R))
    (v : Fin (2 ^ N) → Fin (dA * (Dq * dB)) → ComplexPair R) :
    matCast (Nat.mul_assoc dA Dq (2 ^ N * dB))
      (tci_applyKrausLeft (fun _ : Fin 1 => U) (cProjKetCP (tci_packAlice v))) =
    cProjKetCP (tci_packBob (fun y => cMatVec (tci_liftAlice U) (v y))) := by
  have hK1 : tci_applyKrausLeft (fun _ : Fin 1 => U) (cProjKetCP (tci_packAlice v)) =
      cProjKetCP (tci_cMatVecRect (matKron U (matId (2 ^ N * dB))) (tci_packAlice v)) := by
    unfold tci_applyKrausLeft
    have hf1 : ∀ f : Fin 1 → Mat ((dA * Dq) * (2 ^ N * dB)) ((dA * Dq) * (2 ^ N * dB)) (ComplexPair R),
        matFinSum f = f 0 := fun f => funext (fun i => funext (fun j => by simp [matFinSum, finSum, zero_add]))
    rw [hf1, tci_cProjKetCP_conj]
  rw [hK1, tci_matCast_cProjKetCP]
  congr 1
  apply vec_prod_ext; intro a myb
  obtain ⟨m, yb, rfl⟩ : ∃ m yb, myb = encodePair (m, yb) :=
    ⟨(splitIdx myb).1, (splitIdx myb).2, (encodePair_splitIdx myb).symm⟩
  obtain ⟨y, b, rfl⟩ : ∃ y b, yb = encodePair (y, b) :=
    ⟨(splitIdx yb).1, (splitIdx yb).2, (encodePair_splitIdx yb).symm⟩
  have hcast : Fin.cast (Nat.mul_assoc dA Dq (2 ^ N * dB)).symm
      (encodePair (a, encodePair (m, encodePair (y, b)))) =
      encodePair (encodePair (a, m), encodePair (y, b)) := by
    apply Fin.ext
    change a.val * (Dq * (2 ^ N * dB)) + (m.val * (2 ^ N * dB) + (y.val * dB + b.val)) =
      (a.val * Dq + m.val) * (2 ^ N * dB) + (y.val * dB + b.val)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hcast]
  simp only [tci_cMatVecRect, tci_packAlice, tci_packBob, cMatVec, tci_liftAlice, matCast,
    splitIdx_encodePair]
  rw [finSum_prod_encodePair]
  have hinner : ∀ am' : Fin (dA * Dq),
      finSum (fun yb' : Fin (2 ^ N * dB) =>
        matKron U (matId (2 ^ N * dB)) (encodePair (encodePair (a, m), encodePair (y, b)))
          (encodePair (am', yb')) *
        v (splitIdx yb').1 (encodePair ((splitIdx am').1, encodePair ((splitIdx am').2, (splitIdx yb').2)))) =
      U (encodePair (a, m)) am' * v y (encodePair ((splitIdx am').1, encodePair ((splitIdx am').2, b))) := by
    intro am'
    rw [finSum_eq_single (encodePair (y, b)) (fun yb' hne => by
      simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, mul_zero, zero_mul])]
    simp only [matKron_encodePair, matId, ↓reduceIte, mul_one, splitIdx_encodePair]
  rw [finSum_congr (fun am' => by simp only [splitIdx_encodePair]; exact hinner am')]
  have hcast2 : Fin.cast (Nat.mul_assoc dA Dq dB).symm (encodePair (a, encodePair (m, b))) =
      encodePair (encodePair (a, m), b) := by
    apply Fin.ext
    change a.val * (Dq * dB) + (m.val * dB + b.val) = (a.val * Dq + m.val) * dB + b.val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hcast2]
  have hreidx : finSum (fun col : Fin (dA * (Dq * dB)) =>
      matKron U (matId dB) (encodePair (encodePair (a, m), b))
        (Fin.cast (Nat.mul_assoc dA Dq dB).symm col) * v y col) =
      finSum (fun col : Fin ((dA * Dq) * dB) =>
        matKron U (matId dB) (encodePair (encodePair (a, m), b)) col *
          v y (Fin.cast (Nat.mul_assoc dA Dq dB) col)) := by
    have hcast_sum : ∀ {p q : Nat} (h : p = q) (f : Fin p → ComplexPair R),
        finSum f = finSum (fun i : Fin q => f (Fin.cast h.symm i)) := by
      intro p q h f; subst h; rfl
    rw [hcast_sum (Nat.mul_assoc dA Dq dB).symm]
    exact finSum_congr (fun col => by
      have hc : Fin.cast (Nat.mul_assoc dA Dq dB).symm (Fin.cast (Nat.mul_assoc dA Dq dB).symm.symm col) = col := by
        apply Fin.ext; rfl
      rw [hc])
  rw [hreidx]
  symm
  rw [finSum_prod_encodePair]
  apply finSum_congr; intro am'
  rw [finSum_eq_single b (fun b' hne => by
    simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, mul_zero, zero_mul])]
  simp only [matKron_encodePair, matId, ↓reduceIte, mul_one]
  congr 2
  apply Fin.ext
  have ham := encodePair_splitIdx am'
  have hval := congrArg Fin.val ham
  change am'.val * dB + b.val =
    (splitIdx am').1.val * (Dq * dB) + ((splitIdx am').2.val * dB + b.val)
  change (splitIdx am').1.val * Dq + (splitIdx am').2.val = am'.val at hval
  rw [← hval, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- Action of Bob's `y`-controlled unitary `V` on `tci_packBob v` shifts cleanly into `tci_packAlice`. -/
private theorem tci_stepBob_pack {N dA Dq dB : Nat}
    (V : Fin (2 ^ N) → Mat (Dq * dB) (Dq * dB) (ComplexPair R))
    (v : Fin (2 ^ N) → Fin (dA * (Dq * dB)) → ComplexPair R) :
    matCast (Nat.mul_assoc dA Dq (2 ^ N * dB)).symm
      (tci_applyKrausRight (fun _ : Fin 1 => tci_ctrlBobMat V) (cProjKetCP (tci_packBob v))) =
    cProjKetCP (tci_packAlice (fun y => cMatVec (tci_liftBob (V y)) (v y))) := by
  have hK1 : tci_applyKrausRight (fun _ : Fin 1 => tci_ctrlBobMat V) (cProjKetCP (tci_packBob v)) =
      cProjKetCP (tci_cMatVecRect (matKron (matId dA) (tci_ctrlBobMat V)) (tci_packBob v)) := by
    unfold tci_applyKrausRight
    have hf1 : ∀ f : Fin 1 → Mat (dA * (Dq * (2 ^ N * dB))) (dA * (Dq * (2 ^ N * dB))) (ComplexPair R),
        matFinSum f = f 0 := fun f => funext (fun i => funext (fun j => by simp [matFinSum, finSum, zero_add]))
    rw [hf1, tci_cProjKetCP_conj]
  rw [hK1, tci_matCast_cProjKetCP]
  congr 1
  apply vec_prod_ext; intro am yb
  obtain ⟨a, m, rfl⟩ : ∃ a m, am = encodePair (a, m) :=
    ⟨(splitIdx am).1, (splitIdx am).2, (encodePair_splitIdx am).symm⟩
  obtain ⟨y, b, rfl⟩ : ∃ y b, yb = encodePair (y, b) :=
    ⟨(splitIdx yb).1, (splitIdx yb).2, (encodePair_splitIdx yb).symm⟩
  have hcast : Fin.cast (Nat.mul_assoc dA Dq (2 ^ N * dB)).symm.symm
      (encodePair (encodePair (a, m), encodePair (y, b))) =
      encodePair (a, encodePair (m, encodePair (y, b))) := by
    apply Fin.ext
    change (a.val * Dq + m.val) * (2 ^ N * dB) + (y.val * dB + b.val) =
      a.val * (Dq * (2 ^ N * dB)) + (m.val * (2 ^ N * dB) + (y.val * dB + b.val))
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hcast]
  simp only [tci_cMatVecRect, tci_packBob, tci_packAlice, cMatVec, tci_liftBob, splitIdx_encodePair]
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun myb' => by
    simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
  have h1 : finSum (fun myb' : Fin (Dq * (2 ^ N * dB)) =>
      matKron (matId dA) (tci_ctrlBobMat V) (encodePair (a, encodePair (m, encodePair (y, b))))
        (encodePair (a, myb')) *
      v (splitIdx (splitIdx myb').2).1
        (encodePair (a, encodePair ((splitIdx myb').1, (splitIdx (splitIdx myb').2).2)))) =
      finSum (fun mb' : Fin (Dq * dB) =>
        V y (encodePair (m, b)) mb' * v y (encodePair (a, mb'))) := by
    rw [finSum_prod_encodePair, finSum_prod_encodePair]
    apply finSum_congr; intro m'
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single y (fun y' hne => finSum_eq_zero (fun b' => by
      simp only [matKron_encodePair, matId, tci_ctrlBobMat, splitIdx_encodePair, ↓reduceIte, one_mul]
      rw [tci_ite_neg (Ne.symm hne), zero_mul]))]
    apply finSum_congr; intro b'
    simp only [matKron_encodePair, matId, tci_ctrlBobMat, splitIdx_encodePair, ↓reduceIte, one_mul]
  simp only [splitIdx_encodePair]
  rw [h1]
  symm
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun mb' => by
    simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
  exact finSum_congr (fun mb' => by simp only [matKron_encodePair, matId, ↓reduceIte, one_mul])

/-- Explicit 5-round (+ 1 trivial local Bob round with `dN = 1`) interactive quantum protocol
    implementing the Cleve–van Dam–Nielsen–Tapp phase kickback reduction for any 4-pass unitary
    `IP_2` protocol `P`, with exact Alice→Bob dimension product `D_{A→B} = Dq^3` -/
def tci_cvdntCommProtocol {N dA Dq dB : Nat}
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) :
    TciQuantumCommProtocol R (2 ^ N) (dA * Dq) (2 ^ N * dB) (Dq * (2 ^ N * dB)) :=
  let hTP_unit : ∀ {d : Nat} (U : Mat d d (ComplexPair R)), IsUnitaryMat U →
      matFinSum (fun _ : Fin 1 => matMul (cAdjoint U) U) = matId d := fun U hU => by
    funext i j; simp only [matFinSum, finSum, zero_add]; exact congrFun (congrFun hU.1 i) j
  let V4ZV4 : Fin (2 ^ N) → Mat (Dq * dB) (Dq * dB) (ComplexPair R) :=
    fun y => matMul (cAdjoint (P.V4 (decodeBits y))) (matMul (tci_phaseKickZ P.isAcc) (P.V4 (decodeBits y)))
  have hV4ZV4 : ∀ y, IsUnitaryMat (V4ZV4 y) := fun y =>
    isUnitaryMat_mul (isUnitaryMat_cAdjoint (P.V4_unitary _))
      (isUnitaryMat_mul (tci_phaseKickZ_unitary P.isAcc) (P.V4_unitary _))
  -- Final local Bob unitary `V2(y)†` packaged with trivial `dN = 1`
  let L_fin : Fin 1 → Mat (1 * (Dq * (2 ^ N * dB))) (Dq * (2 ^ N * dB)) (ComplexPair R) :=
    fun _ r c => tci_ctrlBobMat (fun y => cAdjoint (P.V2 (decodeBits y))) (splitIdx r).2 c
  have hL_fin_TP : matFinSum (fun l : Fin 1 => matMul (cAdjoint (L_fin l)) (L_fin l)) =
      matId (Dq * (2 ^ N * dB)) := by
    have hU := (tci_ctrlBobMat_unitary (fun y => cAdjoint (P.V2 (decodeBits y)))
      (fun y => isUnitaryMat_cAdjoint (P.V2_unitary _))).1
    funext i j
    simp only [matFinSum, finSum, zero_add, matMul, cAdjoint, L_fin]
    rw [finSum_prod_encodePair]
    have hf1 : ∀ g : Fin 1 → ComplexPair R, finSum g = g 0 := fun g => by simp [finSum, zero_add]
    rw [hf1]
    have hcongr : ∀ k : Fin (Dq * (2 ^ N * dB)),
        conj (tci_ctrlBobMat (fun y => cAdjoint (P.V2 (decodeBits y))) (splitIdx (encodePair ((0 : Fin 1), k))).2 i) *
          tci_ctrlBobMat (fun y => cAdjoint (P.V2 (decodeBits y))) (splitIdx (encodePair ((0 : Fin 1), k))).2 j =
        cAdjoint (tci_ctrlBobMat (fun y => cAdjoint (P.V2 (decodeBits y)))) i k *
          tci_ctrlBobMat (fun y => cAdjoint (P.V2 (decodeBits y))) k j := by
      intro k; simp only [splitIdx_encodePair, cAdjoint]
    rw [finSum_congr hcongr]
    exact congrFun (congrFun hU i) j
  .aliceToBob 1 (fun x _ => P.U1 (decodeBits x)) (fun x => hTP_unit _ (P.U1_unitary _))
    (.bobToAlice 1 (fun _ => tci_ctrlBobMat (fun y => P.V2 (decodeBits y)))
      (hTP_unit _ (tci_ctrlBobMat_unitary _ (fun y => P.V2_unitary _)))
      (.aliceToBob 1 (fun x _ => P.U3 (decodeBits x)) (fun x => hTP_unit _ (P.U3_unitary _))
        (.bobToAlice 1 (fun _ => tci_ctrlBobMat V4ZV4)
          (hTP_unit _ (tci_ctrlBobMat_unitary _ hV4ZV4))
          (.aliceToBob 1 (fun x _ => cAdjoint (P.U3 (decodeBits x)))
            (fun x => hTP_unit _ (isUnitaryMat_cAdjoint (P.U3_unitary _)))
            (.bobToAlice 1 L_fin hL_fin_TP .stop)))))

theorem tci_cvdntCommProtocol_dimProd {N dA Dq dB : Nat}
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R) :
    tci_protocolAliceDimProd (tci_cvdntCommProtocol P) = Dq * (Dq * (Dq * 1)) := rfl

/-- Unnormalized Hadamard Gram factor `G_z : Mat (Dq * dB) (Dq * (2^N * dB))` summing `(-1)^{z · y}` over `y`. -/
def tci_hadamardPOVMFactor {N Dq dB : Nat} (z : Fin (2 ^ N)) :
    Mat (Dq * dB) (Dq * (2 ^ N * dB)) (ComplexPair R) :=
  fun r c =>
    let mr := (splitIdx r).1; let br := (splitIdx r).2
    let mc := (splitIdx c).1; let yc := (splitIdx (splitIdx c).2).1; let bc := (splitIdx (splitIdx c).2).2
    if mr = mc ∧ br = bc then phaseR (bitVecDot (decodeBits z) (decodeBits yc)) else 0

/-- **Entanglement-Assisted 4-Pass Quantum `IP_2` Lower Bound (`tci_cvdnt_four_pass_ip2_lower_bound`)**:
    Over any `[LinearOrderedCommRing R]` (`Classical.choice`-free, no SVD, no external
    axioms), for any 4-pass unitary quantum streaming protocol `P` with memory dimension `Dq`,
    arbitrary unbounded prior shared EPR entanglement / catalytic dimensions `dA, dB`, nonzero
    initial state `ψ0` (`0 < ‖ψ0‖^2`), and per-input error `≤ ε` (`0 ≤ 1 - 2ε`):
      **`(1 - 2ε)^2 · 2^N ≤ Dq^6`** -/
theorem tci_cvdnt_four_pass_ip2_lower_bound {N dA Dq dB : Nat}
    (P : TciFourPassQuantumIP2Protocol N dA Dq dB R)
    (hψ0 : 0 < cNormSq P.ψ0)
    (ε : R) (h1m2 : le 0 (1 - natCast 2 * ε))
    (hErr : ∀ x y : Fin N → Bool, le (P.errNormSq x y) (ε * cNormSq P.ψ0)) :
    le ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N))
      (natCast (Dq ^ 6)) := by
  let Pcomm := tci_cvdntCommProtocol P
  let Φ0 : Fin ((dA * Dq) * (2 ^ N * dB)) → ComplexPair R := tci_packAlice (fun _ => P.ψ0)
  let ρ0 : Mat ((dA * Dq) * (2 ^ N * dB)) ((dA * Dq) * (2 ^ N * dB)) (ComplexPair R) := cProjKetCP Φ0
  have hρ0_psd : tci_IsPSD ρ0 := tci_isPSD_of_gram (tci_isGramPSD_cProjKetCP Φ0)
  have hTrρ0 : (matTrace ρ0).re = natCast (2 ^ N) * cNormSq P.ψ0 := by
    have htr : matTrace ρ0 = ofReal (cNormSq Φ0) := by
      unfold ρ0 matTrace cProjKetCP cOuterKetCP cNormSq
      rw [ofReal_finSum]; exact finSum_congr (fun idx => mul_conj (Φ0 idx))
    rw [htr, ofReal_re]
    unfold cNormSq Φ0 tci_packAlice
    rw [finSum_prod_encodePair]
    have h1 : finSum (fun am : Fin (dA * Dq) => finSum (fun yb : Fin (2 ^ N * dB) =>
        normSq (P.ψ0 (encodePair ((splitIdx am).1, encodePair ((splitIdx am).2, (splitIdx yb).2)))))) =
        natCast (2 ^ N) * cNormSq P.ψ0 := by
      calc finSum (fun am => finSum (fun yb =>
              normSq (P.ψ0 (encodePair ((splitIdx am).1, encodePair ((splitIdx am).2, (splitIdx yb).2))))))
          = finSum (fun a : Fin dA => finSum (fun m : Fin Dq =>
              finSum (fun _ : Fin (2 ^ N) => finSum (fun b : Fin dB =>
                normSq (P.ψ0 (encodePair (a, encodePair (m, b)))))))) := by
            rw [finSum_prod_encodePair]
            exact finSum_congr (fun a => finSum_congr (fun m => by
              rw [finSum_prod_encodePair]
              exact finSum_congr (fun y => finSum_congr (fun b => by simp))))
        _ = finSum (fun _ : Fin (2 ^ N) => finSum (fun a : Fin dA => finSum (fun m : Fin Dq =>
              finSum (fun b : Fin dB => normSq (P.ψ0 (encodePair (a, encodePair (m, b)))))))) := by
            rw [finSum_congr (fun a => finSum_comm _), finSum_comm]
        _ = finSum (fun _ : Fin (2 ^ N) => cNormSq P.ψ0) := by
            apply finSum_congr; intro _
            unfold cNormSq
            rw [finSum_prod_encodePair]
            exact finSum_congr (fun a => (finSum_prod_encodePair (fun τ => normSq (P.ψ0 (encodePair (a, τ))))).symm)
        _ = natCast (2 ^ N) * cNormSq P.ψ0 := by
            rw [finSum_congr (g := fun _ : Fin (2 ^ N) => cNormSq P.ψ0 * 1) (fun _ => (mul_one _).symm),
                finSum_mul_left, finSum_one (2 ^ N), mul_comm]
    simp only [splitIdx_encodePair]
    exact h1
  -- Define Gram-PSD Hadamard POVM `E z = G_z† G_z` summing to `2^N • I`
  let E : Fin (2 ^ N) → Mat (Dq * (2 ^ N * dB)) (Dq * (2 ^ N * dB)) (ComplexPair R) :=
    fun z => matMul (cAdjoint (tci_hadamardPOVMFactor z)) (tci_hadamardPOVMFactor z)
  have hE_gram : ∀ z, tci_IsGramPSD (E z) := fun z => ⟨Dq * dB, tci_hadamardPOVMFactor z, rfl⟩
  have hE_sum : matFinSum E = matScale (ofReal (natCast (2 ^ N))) (matId (Dq * (2 ^ N * dB))) := by
    apply mat_prod_ext; intro m1 yb1 m2 yb2
    obtain ⟨y1, b1, rfl⟩ : ∃ y1 b1, yb1 = encodePair (y1, b1) :=
      ⟨(splitIdx yb1).1, (splitIdx yb1).2, (encodePair_splitIdx yb1).symm⟩
    obtain ⟨y2, b2, rfl⟩ : ∃ y2 b2, yb2 = encodePair (y2, b2) :=
      ⟨(splitIdx yb2).1, (splitIdx yb2).2, (encodePair_splitIdx yb2).symm⟩
    have hEentry : ∀ z : Fin (2 ^ N),
        E z (encodePair (m1, encodePair (y1, b1))) (encodePair (m2, encodePair (y2, b2))) =
        if m1 = m2 ∧ b1 = b2 then
          phaseR (bitVecDot (decodeBits z) (decodeBits y1)) *
            phaseR (bitVecDot (decodeBits z) (decodeBits y2))
        else 0 := by
      intro z
      simp only [E, matMul, cAdjoint, tci_hadamardPOVMFactor, splitIdx_encodePair]
      rw [finSum_prod_encodePair]
      rw [finSum_eq_single m1 (fun mr hne => finSum_eq_zero (fun br => by
        simp only [splitIdx_encodePair]
        rw [tci_ite_neg (fun h => hne h.1)]
        have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
        rw [hc0, zero_mul]))]
      rw [finSum_eq_single b1 (fun br hne => by
        simp only [splitIdx_encodePair]
        rw [tci_ite_neg (fun h => hne h.2)]
        have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
        rw [hc0, zero_mul])]
      simp only [splitIdx_encodePair, and_self, ↓reduceIte]
      have hconjP : conj (phaseR (bitVecDot (decodeBits z) (decodeBits y1)) : ComplexPair R) =
          phaseR (bitVecDot (decodeBits z) (decodeBits y1)) := by
        cases bitVecDot (decodeBits z) (decodeBits y1) <;> (ext <;> simp [phaseR] <;> poly_ring_r)
      rw [hconjP]
      by_cases hmb : m1 = m2 ∧ b1 = b2
      · rw [tci_ite_pos hmb, tci_ite_pos hmb]
      · rw [tci_ite_neg hmb, tci_ite_neg hmb, mul_zero]
    simp only [matFinSum, matScale, matId]
    rw [finSum_congr hEentry]
    by_cases hmb : m1 = m2 ∧ b1 = b2
    · rw [finSum_congr (fun z => tci_ite_pos hmb)]
      have hwalsh : finSum (fun z : Fin (2 ^ N) =>
          (phaseR (bitVecDot (decodeBits z) (decodeBits y1)) *
            phaseR (bitVecDot (decodeBits z) (decodeBits y2)) : ComplexPair R)) =
          if y1 = y2 then ofReal (natCast (2 ^ N)) else 0 := by
        have hnat : ∀ k : Nat, (natCast k : ComplexPair R) = ofReal (natCast k) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [natCast_succ, natCast_succ, ofReal_add, ihk, ofReal_one]
        have hW := congrFun (congrFun (tci_walshMat_mul_self (R := ComplexPair R) N) y1) y2
        simp only [matMul, walshMat, matScale, matId] at hW
        rw [finSum_congr (fun z => by rw [bitVecDot_comm (decodeBits z) (decodeBits y1)]), hW]
        by_cases hy : y1 = y2
        · subst hy; simp only [↓reduceIte, mul_one, hnat]
        · simp only [hy, ↓reduceIte, mul_zero]
      rw [hwalsh]
      rcases hmb with ⟨rfl, rfl⟩
      by_cases hy : y1 = y2
      · subst hy; simp only [↓reduceIte, mul_one]
      · have hne : encodePair (m1, encodePair (y1, b1)) ≠ encodePair (m1, encodePair (y2, b1)) := fun h =>
          hy (congrArg Prod.fst (encodePair_inj (congrArg Prod.snd (encodePair_inj h))))
        rw [tci_ite_neg hy, tci_ite_neg hne, mul_zero]
    · rw [finSum_eq_zero (fun _ => tci_ite_neg hmb)]
      have hne : encodePair (m1, encodePair (y1, b1)) ≠ encodePair (m2, encodePair (y2, b2)) := fun h =>
        hmb ⟨congrArg Prod.fst (encodePair_inj h),
             congrArg Prod.snd (encodePair_inj (congrArg Prod.snd (encodePair_inj h)))⟩
      rw [tci_ite_neg hne, mul_zero]
  -- Evaluate `Pcomm.finalState x ρ0` = `Tr_A(|tci_packBob (kickBranch x)⟩⟨...|)` and its `E x` trace
  have hTraceEx : ∀ x : Fin (2 ^ N),
      (matTrace (matMul (E x) (tci_protocolFinalState Pcomm x ρ0))).re =
        cNormSq (P.hadamardRecoveryVec x) := by
    intro x
    let xv := decodeBits x
    -- Trace the 5 rounds cleanly via `tci_stepAlice_pack` and `tci_stepBob_pack`
    have hfinal_eq : tci_protocolFinalState Pcomm x ρ0 =
        partialTraceSys (cProjKetCP (tci_packBob (fun y => P.kickBranch xv (decodeBits y)))) := by
      dsimp only [Pcomm, tci_cvdntCommProtocol, tci_protocolFinalState, ρ0, Φ0]
      rw [tci_stepAlice_pack, tci_stepBob_pack, tci_stepAlice_pack, tci_stepBob_pack, tci_stepAlice_pack]
      -- Now evaluate the final `bobToAlice` (`dN = 1`) local Bob unitary `V2(y)†`
      let vPre : Fin (2 ^ N) → Fin (dA * (Dq * dB)) → ComplexPair R := fun y =>
        cMatVec (tci_liftAlice (cAdjoint (P.U3 xv)))
          (cMatVec (tci_liftBob (matMul (cAdjoint (P.V4 (decodeBits y)))
            (matMul (tci_phaseKickZ P.isAcc) (P.V4 (decodeBits y)))))
            (cMatVec (tci_liftAlice (P.U3 xv))
              (cMatVec (tci_liftBob (P.V2 (decodeBits y)))
                (cMatVec (tci_liftAlice (P.U1 xv)) P.ψ0))))
      have hkick_eq : ∀ y : Fin (2 ^ N),
          cMatVec (tci_liftBob (cAdjoint (P.V2 (decodeBits y)))) (vPre y) =
            P.kickBranch xv (decodeBits y) := by
        intro y
        unfold TciFourPassQuantumIP2Protocol.kickBranch TciFourPassQuantumIP2Protocol.finalState
          TciFourPassQuantumIP2Protocol.passes234 TciFourPassQuantumIP2Protocol.stateAfterPass1
        dsimp only [vPre]
        rw [cAdjoint_matMul_cp, cAdjoint_matMul_cp, tci_cAdjoint_liftBob, tci_cAdjoint_liftAlice,
            tci_cAdjoint_liftBob]
        have hliftBob_mul : ∀ (A B : Mat (Dq * dB) (Dq * dB) (ComplexPair R)),
            tci_liftBob (dA := dA) (matMul A B) = matMul (tci_liftBob A) (tci_liftBob B) := by
          intro A B; unfold tci_liftBob; rw [matKron_mul, matMul_id_left]
        rw [hliftBob_mul, hliftBob_mul]
        simp only [qco_cMatVec_mul]
      -- Relate `partialTraceSys (castAssoc⁻¹ (applyKrausRight L_fin (cProjKetCP (tci_packBob vPre))))`
      -- to `partialTraceSys (cProjKetCP (tci_packBob (fun y => V2_y† (vPre y))))`
      let V2dagCtrl := tci_ctrlBobMat (fun y : Fin (2 ^ N) => cAdjoint (P.V2 (decodeBits y)))
      let L_fin : Fin 1 → Mat (1 * (Dq * (2 ^ N * dB))) (Dq * (2 ^ N * dB)) (ComplexPair R) :=
        fun _ r c => V2dagCtrl (splitIdx r).2 c
      rw [tci_partialTraceSys_castAssoc_symm, tci_partialTraceSys_applyKrausRight]
      -- Simplify `tci_applyKraus L_fin` (`r = 1`) + `partialTraceSys` over `Fin 1`
      have hf1 : ∀ f : Fin 1 → Mat (1 * (Dq * (2 ^ N * dB))) (1 * (Dq * (2 ^ N * dB))) (ComplexPair R),
          matFinSum f = f 0 := fun f => funext (fun i => funext (fun j => by simp [matFinSum, finSum, zero_add]))
      have htr1 : ∀ M : Mat (1 * (Dq * (2 ^ N * dB))) (1 * (Dq * (2 ^ N * dB))) (ComplexPair R),
          partialTraceSys M = fun i j => M (encodePair ((0 : Fin 1), i)) (encodePair ((0 : Fin 1), j)) := by
        intro M; funext i j; simp only [partialTraceSys, finSum, zero_add]; rfl
      unfold tci_applyKraus
      rw [hf1, htr1]
      have hconj_eq : (fun i j => matMul (matMul (L_fin 0) (partialTraceSys (cProjKetCP (tci_packBob vPre))))
            (cAdjoint (L_fin 0)) (encodePair ((0 : Fin 1), i)) (encodePair ((0 : Fin 1), j))) =
          matMul (matMul V2dagCtrl (partialTraceSys (cProjKetCP (tci_packBob vPre)))) (cAdjoint V2dagCtrl) := by
        funext i j; simp only [matMul, cAdjoint, L_fin, splitIdx_encodePair]
      rw [hconj_eq]
      -- Pull `V2dagCtrl` inside `partialTraceSys` via `tci_partialTraceSys_applyKrausRight`
      have hpull : matMul (matMul V2dagCtrl (partialTraceSys (cProjKetCP (tci_packBob vPre)))) (cAdjoint V2dagCtrl) =
          partialTraceSys (tci_applyKrausRight (fun _ : Fin 1 => V2dagCtrl) (cProjKetCP (tci_packBob vPre))) := by
        rw [tci_partialTraceSys_applyKrausRight]
        unfold tci_applyKraus
        funext i j; simp [matFinSum, finSum, zero_add]
      rw [hpull]
      have hKR : tci_applyKrausRight (fun _ : Fin 1 => V2dagCtrl) (cProjKetCP (tci_packBob vPre)) =
          cProjKetCP (tci_cMatVecRect (matKron (matId dA) V2dagCtrl) (tci_packBob vPre)) := by
        unfold tci_applyKrausRight
        have hf1' : ∀ f : Fin 1 → Mat (dA * (Dq * (2 ^ N * dB))) (dA * (Dq * (2 ^ N * dB))) (ComplexPair R),
            matFinSum f = f 0 := fun f => funext (fun i => funext (fun j => by simp [matFinSum, finSum, zero_add]))
        rw [hf1', tci_cProjKetCP_conj]
      rw [hKR]
      congr 2
      have hvec : tci_cMatVecRect (matKron (matId dA) V2dagCtrl) (tci_packBob vPre) =
          tci_packBob (fun y => cMatVec (tci_liftBob (cAdjoint (P.V2 (decodeBits y)))) (vPre y)) := by
        apply vec_prod_ext; intro a myb
        obtain ⟨m, yb, rfl⟩ : ∃ m yb, myb = encodePair (m, yb) :=
          ⟨(splitIdx myb).1, (splitIdx myb).2, (encodePair_splitIdx myb).symm⟩
        obtain ⟨y, b, rfl⟩ : ∃ y b, yb = encodePair (y, b) :=
          ⟨(splitIdx yb).1, (splitIdx yb).2, (encodePair_splitIdx yb).symm⟩
        simp only [tci_cMatVecRect, tci_packBob, cMatVec, tci_liftBob, V2dagCtrl, splitIdx_encodePair]
        rw [finSum_prod_encodePair]
        rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun myb' => by
          simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
        rw [finSum_prod_encodePair]
        symm
        rw [finSum_prod_encodePair]
        rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun mb' => by
          simp only [matKron_encodePair, matId, Ne.symm hne, ↓reduceIte, zero_mul]))]
        rw [finSum_prod_encodePair]
        apply finSum_congr; intro m'
        symm
        rw [finSum_prod_encodePair]
        rw [finSum_eq_single y (fun y' hne => finSum_eq_zero (fun b' => by
          simp only [matKron_encodePair, matId, tci_ctrlBobMat, splitIdx_encodePair, ↓reduceIte, one_mul]
          rw [tci_ite_neg (Ne.symm hne), zero_mul]))]
        apply finSum_congr; intro b'
        simp only [matKron_encodePair, matId, tci_ctrlBobMat, splitIdx_encodePair, ↓reduceIte, one_mul]
      rw [hvec]
      congr 1; exact funext hkick_eq
    rw [hfinal_eq]
    -- Compute `Tr((G_x† G_x) · Tr_A(|packBob kick⟩⟨packBob kick|)) = cNormSq (hadamardRecoveryVec x)`
    let G := tci_hadamardPOVMFactor (R := R) (Dq := Dq) (dB := dB) x
    let ψB := tci_packBob (fun y : Fin (2 ^ N) => P.kickBranch xv (decodeBits y))
    have hTrVal : matTrace (matMul (matMul (cAdjoint G) G) (partialTraceSys (cProjKetCP ψB))) =
        ofReal (cNormSq (P.hadamardRecoveryVec x)) := by
      rw [tci_trace_mul_gram_eq_sum_cQuadForm]
      have hterm : ∀ r : Fin (Dq * dB),
          cQuadForm (fun j => conj (G r j)) (partialTraceSys (cProjKetCP ψB)) (fun j => conj (G r j)) =
          ofReal (finSum (fun a : Fin dA => normSq (P.hadamardRecoveryVec x (encodePair (a, r))))) := by
        intro r
        rw [tci_cQuadForm_partialTraceSys, ofReal_finSum]
        apply finSum_congr; intro a
        have hq : cQuadForm (vecKron (stdKet a) (fun j => conj (G r j))) (cProjKetCP ψB)
            (vecKron (stdKet a) (fun j => conj (G r j))) =
            ofReal (normSq (finSum (fun j : Fin (Dq * (2 ^ N * dB)) =>
              G r j * ψB (encodePair (a, j))))) := by
          unfold cQuadForm cInner cMatVec cProjKetCP cOuterKetCP
          have hmv : ∀ idx : Fin (dA * (Dq * (2 ^ N * dB))),
              finSum (fun col => (ψB idx * conj (ψB col)) * vecKron (stdKet a) (fun j => conj (G r j)) col) =
              ψB idx * conj (finSum (fun j => G r j * ψB (encodePair (a, j)))) := by
            intro idx
            rw [finSum_prod_encodePair]
            rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun j => by
              simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, zero_mul, mul_zero]))]
            rw [conj_finSum, ← finSum_mul_left]
            exact finSum_congr (fun j => by
              simp only [vecKron_encodePair, stdKet, ↓reduceIte, one_mul, conj_mul]; poly_ring_r)
          rw [finSum_congr (fun idx => by rw [hmv idx])]
          rw [finSum_prod_encodePair]
          rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun j => by
            simp only [vecKron_encodePair, stdKet, hne, ↓reduceIte, zero_mul]
            have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
            rw [hc0, zero_mul]))]
          rw [finSum_congr (fun j => by
            simp only [vecKron_encodePair, stdKet, ↓reduceIte, one_mul, conj_conj]
            show G r j * (ψB (encodePair (a, j)) * conj (finSum (fun j' => G r j' * ψB (encodePair (a, j'))))) =
              (G r j * ψB (encodePair (a, j))) * conj (finSum (fun j' => G r j' * ψB (encodePair (a, j'))))
            exact (mul_assoc _ _ _).symm)]
          rw [finSum_mul_right, mul_conj]
        rw [hq]
        congr 2
        rw [← encodePair_splitIdx r]
        let mr := (splitIdx r).1; let br := (splitIdx r).2
        rw [finSum_prod_encodePair]
        rw [finSum_eq_single mr (fun mc hne => finSum_eq_zero (fun yb => by
          simp only [G, tci_hadamardPOVMFactor, splitIdx_encodePair]
          rw [tci_ite_neg (fun h => hne h.1.symm), zero_mul]))]
        rw [finSum_prod_encodePair]
        apply finSum_congr; intro y
        rw [finSum_eq_single br (fun bc hne => by
          simp only [G, tci_hadamardPOVMFactor, splitIdx_encodePair]
          rw [tci_ite_neg (fun h => hne h.2.symm), zero_mul])]
        simp only [G, tci_hadamardPOVMFactor, ψB, tci_packBob, splitIdx_encodePair]
        rw [tci_ite_pos ⟨rfl, rfl⟩]
      rw [finSum_congr hterm, ← ofReal_finSum, finSum_comm]
      congr 1
      unfold cNormSq
      rw [finSum_prod_encodePair]
    rw [hTrVal, ofReal_re]
  -- Apply Step B (`tci_multiround_quantum_comm_sum_prob_le_scaled`)
  have hUpper := tci_multiround_quantum_comm_sum_prob_le_scaled Pcomm ρ0 hρ0_psd E hE_gram
    (natCast (2 ^ N)) hE_sum
  rw [finSum_congr hTraceEx, hTrρ0, tci_cvdntCommProtocol_dimProd] at hUpper
  have hDimEq : (Dq * (Dq * (Dq * 1))) * (Dq * (Dq * (Dq * 1))) = Dq ^ 6 := by
    simp only [Nat.mul_one, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [hDimEq] at hUpper
  -- Apply Step C1 (`tci_cvdnt_ip2_phase_kickback`) summed over all `x : Fin (2^N)`
  have hLower : le
      (natCast (2 ^ N) * ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
        (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)))
      (cNormSq P.ψ0 * finSum (fun x : Fin (2 ^ N) => cNormSq (P.hadamardRecoveryVec x))) := by
    rw [← finSum_mul_left]
    have hconst : natCast (2 ^ N) * ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
        (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)) =
        finSum (fun _ : Fin (2 ^ N) =>
          (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
          (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)) := by
      rw [finSum_congr (g := fun _ : Fin (2 ^ N) =>
          ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
           (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)) * 1)
          (fun _ => (mul_one _).symm), finSum_mul_left, finSum_one (2 ^ N), mul_comm]
    rw [hconst]
    exact finSum_le_bp (fun x =>
      (tci_cvdnt_ip2_phase_kickback P x).2 ε h1m2 (fun y => hErr (decodeBits x) (decodeBits y)))
  have hComb := le_trans hLower (mul_le_mul_of_nonneg_left_bp (Or.inl hψ0) hUpper)
  -- Cancel the strictly positive common factor `(2^N)^2 · (‖ψ0‖^2)^2 > 0`
  have hPosFactor : (0 : R) <
      (natCast (2 ^ N) * natCast (2 ^ N)) * (cNormSq P.ψ0 * cNormSq P.ψ0) :=
    mul_pos (mul_pos (natCast_pos_bp (Nat.two_pow_pos N)) (natCast_pos_bp (Nat.two_pow_pos N)))
      (mul_pos hψ0 hψ0)
  have hL_fac : natCast (2 ^ N) * ((natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0) *
      (natCast (2 ^ N) * (1 - natCast 2 * ε) * cNormSq P.ψ0)) =
      ((natCast (2 ^ N) * natCast (2 ^ N)) * (cNormSq P.ψ0 * cNormSq P.ψ0)) *
        ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N)) := by poly_ring_r
  have hR_fac : cNormSq P.ψ0 * (natCast (2 ^ N) * natCast (Dq ^ 6) * (natCast (2 ^ N) * cNormSq P.ψ0)) =
      ((natCast (2 ^ N) * natCast (2 ^ N)) * (cNormSq P.ψ0 * cNormSq P.ψ0)) *
        natCast (Dq ^ 6) := by poly_ring_r
  rw [hL_fac, hR_fac] at hComb
  exact le_of_mul_le_mul_pos_left_bp hPosFactor hComb

/-- Qubit-count corollary (`tci_four_pass_quantum_ip2_space_lower_bound`, `Dq = 2^{S_q}`):
    - General error `ε`: `(1 - 2ε)^2 · 2^N ≤ 2^{6 S_q}`.
    - Bounded error `4ε ≤ 1` (`ε ≤ 1/4`): `2^N ≤ 2^{6 S_q + 2}`, hence `N ≤ 6 S_q + 2`
    - Zero error (`ε = 0`): `2^N ≤ 2^{6 S_q}`, hence `N ≤ 6 S_q` -/
theorem tci_four_pass_quantum_ip2_space_lower_bound {N S_q dA dB : Nat}
    (P : TciFourPassQuantumIP2Protocol N dA (2 ^ S_q) dB R)
    (hψ0 : 0 < cNormSq P.ψ0)
    (ε : R) (h1m2 : le 0 (1 - natCast 2 * ε))
    (hErr : ∀ x y : Fin N → Bool, le (P.errNormSq x y) (ε * cNormSq P.ψ0)) :
    le ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N))
      (natCast (2 ^ (6 * S_q))) ∧
    (le (natCast 4 * ε) 1 → N ≤ 6 * S_q + 2) ∧
    (ε = 0 → N ≤ 6 * S_q) := by
  have h6 : (2 ^ S_q) ^ 6 = 2 ^ (6 * S_q) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hMain := tci_cvdnt_four_pass_ip2_lower_bound P hψ0 ε h1m2 hErr
  rw [h6] at hMain
  refine ⟨hMain, fun h4eps => ?_, fun h0 => ?_⟩
  · -- `4ε ≤ 1` ⇒ `1 ≤ 2(1 - 2ε)` ⇒ `1 ≤ 4(1 - 2ε)^2` ⇒ `2^N ≤ 4 · 2^{6 S_q} = 2^{6 S_q + 2}`
    have h2 : le (1 : R) (natCast 2 * (1 - natCast 2 * ε)) := by
      rw [le_iff_sub_nonneg_bp] at h4eps ⊢
      have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      have heq : natCast 2 * (1 - natCast 2 * ε) - 1 = 1 - natCast 4 * ε := by
        rw [h4, natCast_two_eq_one_add_one]; poly_ring_r
      rwa [heq]
    have h4sq : le (1 : R) (natCast 4 * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε))) := by
      have hsq := le_trans (mul_le_mul_of_nonneg_right_bp h2 (Or.inl zero_lt_one))
        (mul_le_mul_of_nonneg_left_bp (le_trans (Or.inl zero_lt_one) h2) h2)
      rw [one_mul] at hsq
      have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      have heq : natCast 2 * (1 - natCast 2 * ε) * (natCast 2 * (1 - natCast 2 * ε)) =
          natCast 4 * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε)) := by rw [h4]; poly_ring_r
      rwa [heq] at hsq
    have h1 := mul_le_mul_of_nonneg_right_bp h4sq (natCast_nonneg_bp (2 ^ N))
    rw [one_mul, mul_assoc] at h1
    have h2' := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 4) hMain
    have h3 : le (natCast (2 ^ N) : R) (natCast (2 ^ (6 * S_q + 2))) := by
      have hpow : (natCast 4 : R) * natCast (2 ^ (6 * S_q)) = natCast (2 ^ (6 * S_q + 2)) := by
        rw [← natCast_mul, Nat.pow_add, Nat.mul_comm]
      rw [← hpow]; exact le_trans h1 h2'
    by_cases hle : N ≤ 6 * S_q + 2
    · exact hle
    · exfalso
      have hlt : 2 ^ (6 * S_q + 2) < 2 ^ N := htTwoPow_lt_of_lt (by omega)
      exact lt_irrefl _ (lt_of_lt_of_le (natCast_lt_natCast_bp (R := R) hlt) h3)
  · rw [h0, mul_zero, sub_zero, one_mul, one_mul] at hMain
    by_cases hle : N ≤ 6 * S_q
    · exact hle
    · exfalso
      have hlt : 2 ^ (6 * S_q) < 2 ^ N := htTwoPow_lt_of_lt (by omega)
      exact lt_irrefl _ (lt_of_lt_of_le (natCast_lt_natCast_bp (R := R) hlt) hMain)

end CvDNTProof

end StepCCvDNT98

/-! #### Step C1b: Matching `N = 6 * S_q - 1` Zero-Error Entanglement-Assisted 4-Pass `IP_2` Protocol & Exponent-`6` Sharpness -/

section StepC1bTightFourPassEprIP2

/-- Exact block-decomposition of `tci_ip2` across `m + n` coordinates. -/
theorem tci_ip2_add {m n : Nat} (x y : Fin (m + n) → Bool) :
    tci_ip2 x y =
      xor (tci_ip2 (fun i : Fin m => x (Fin.castAdd n i)) (fun i : Fin m => y (Fin.castAdd n i)))
          (tci_ip2 (fun j : Fin n => x (Fin.natAdd m j)) (fun j : Fin n => y (Fin.natAdd m j))) := by
  induction n with
  | zero =>
    have hR : tci_ip2 (fun j : Fin 0 => x (Fin.natAdd m j))
        (fun j : Fin 0 => y (Fin.natAdd m j)) = false := rfl
    have hCast : ∀ i : Fin m, Fin.castAdd 0 i = i := fun _ => by apply Fin.ext; rfl
    rw [hR, Bool.xor_false]
    congr 1 <;> (funext i; rw [hCast])
  | succ n ih =>
    unfold tci_ip2
    simp only [finXor]
    have ih' := ih (fun k : Fin (m + n) => x k.castSucc) (fun k : Fin (m + n) => y k.castSucc)
    unfold tci_ip2 at ih'
    dsimp only [] at ih'
    change xor (finXor (fun i : Fin (m + n) => x i.castSucc && y i.castSucc))
        (x (Fin.last (m + n)) && y (Fin.last (m + n))) = _
    rw [ih']
    have hL : ∀ i : Fin m, (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i :=
      fun _ => by apply Fin.ext; rfl
    have hM : ∀ j : Fin n, (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc :=
      fun _ => by apply Fin.ext; rfl
    have hLast : (Fin.last (m + n) : Fin (m + (n + 1))) = Fin.natAdd m (Fin.last n) := by
      apply Fin.ext; rfl
    simp only [hL, hM, hLast]
    let A := finXor (fun i : Fin m => x (Fin.castAdd (n + 1) i) && y (Fin.castAdd (n + 1) i))
    let B := finXor (fun j : Fin n => x (Fin.natAdd m j.castSucc) && y (Fin.natAdd m j.castSucc))
    let C := x (Fin.natAdd m (Fin.last n)) && y (Fin.natAdd m (Fin.last n))
    change xor (xor A B) C = xor A (xor B C)
    cases A <;> cases B <;> cases C <;> rfl

theorem tci_ip2_cast {N1 N2 : Nat} (h : N1 = N2) (x y : Fin N2 → Bool) :
    tci_ip2 (fun i : Fin N1 => x (Fin.cast h i)) (fun i : Fin N1 => y (Fin.cast h i)) =
      tci_ip2 x y := by
  subst h; rfl

theorem tci_ip2_bsnoc {k : Nat} (x y : Fin k → Bool) (bx by_ : Bool) :
    tci_ip2 (bsnoc x bx) (bsnoc y by_) = xor (tci_ip2 x y) (bx && by_) := by
  unfold tci_ip2
  simp only [finXor, bsnoc_castSucc, bsnoc_last]

theorem tci_ip2_vecZero_left : ∀ {k : Nat} (y : Fin k → Bool), tci_ip2 vecZero y = false
  | 0, _ => rfl
  | _ + 1, y => by
    unfold tci_ip2
    simp only [finXor, vecZero, zeroVec, Bool.false_and, Bool.xor_false]
    exact tci_ip2_vecZero_left (fun i => y i.castSucc)

/-- Coordinatewise `F_2` XOR on `Fin (2 ^ k)` via `decodeBits` / `encodeBits`. -/
def tci_bitXorIdx {k : Nat} (a b : Fin (2 ^ k)) : Fin (2 ^ k) :=
  encodeBits (fun i : Fin k => xor (decodeBits a i) (decodeBits b i))

theorem tci_bitXorIdx_cancel_right {k : Nat} (a b : Fin (2 ^ k)) :
    tci_bitXorIdx (tci_bitXorIdx a b) b = a := by
  unfold tci_bitXorIdx
  rw [decodeBits_encodeBits]
  have h : (fun i : Fin k => xor (xor (decodeBits a i) (decodeBits b i)) (decodeBits b i)) =
      decodeBits a := by
    funext i; cases decodeBits a i <;> cases decodeBits b i <;> rfl
  rw [h, encodeBits_decodeBits]

theorem tci_bitXorIdx_cancel_left {k : Nat} (a b : Fin (2 ^ k)) :
    tci_bitXorIdx a (tci_bitXorIdx a b) = b := by
  unfold tci_bitXorIdx
  rw [decodeBits_encodeBits]
  have h : (fun i : Fin k => xor (decodeBits a i) (xor (decodeBits a i) (decodeBits b i))) =
      decodeBits b := by
    funext i; cases decodeBits a i <;> cases decodeBits b i <;> rfl
  rw [h, encodeBits_decodeBits]

theorem tci_bitXorIdx_eq_iff {k : Nat} (u a b : Fin (2 ^ k)) :
    u = tci_bitXorIdx a b ↔ a = tci_bitXorIdx u b := by
  constructor
  · intro h; subst h; exact (tci_bitXorIdx_cancel_right a b).symm
  · intro h; subst h; exact (tci_bitXorIdx_cancel_right u b).symm

theorem tci_bitXorIdx_zero_left {k : Nat} (b : Fin (2 ^ k)) :
    tci_bitXorIdx (zeroIdx k) b = b := by
  unfold tci_bitXorIdx
  rw [decodeBits_zeroIdx]
  have h : (fun i : Fin k => xor (vecZero i) (decodeBits b i)) = decodeBits b := by
    funext i; change xor false (decodeBits b i) = decodeBits b i
    cases decodeBits b i <;> rfl
  rw [h, encodeBits_decodeBits]

/-- Explicit coordinate decomposition of `Fin P` into an active register `Fin K` and a spectator
    register `Fin L`, allowing clean lifting of local/controlled unitaries without `matCast`. -/
structure TciSlotSplit (P K L : Nat) where
  dim_eq : K * L = P
  split : Fin P → Fin K × Fin L
  merge : Fin K × Fin L → Fin P
  left_inv : ∀ p : Fin P, merge (split p) = p
  right_inv : ∀ kl : Fin K × Fin L, split (merge kl) = kl

section SlotSplitAndBellAlgebra

variable {R : Type} [CommRingOps R]

def TciSlotSplit.toPerm {P K L : Nat} (S : TciSlotSplit P K L) : Perm P where
  toFun := fun p => S.merge (splitIdx (Fin.cast S.dim_eq.symm p))
  invFun := fun p => Fin.cast S.dim_eq (encodePair (S.split p))
  left_inv := fun p => by
    rw [S.right_inv, encodePair_splitIdx]
    apply Fin.ext; rfl
  right_inv := fun p => by
    have hc : Fin.cast S.dim_eq.symm (Fin.cast S.dim_eq (encodePair (S.split p))) =
        encodePair (S.split p) := by apply Fin.ext; rfl
    rw [hc, splitIdx_encodePair, S.left_inv]

theorem TciSlotSplit.finSum_eq {P K L : Nat} {α : Type} [CommRingOps α]
    (S : TciSlotSplit P K L) (f : Fin P → α) :
    finSum f = finSum (fun k : Fin K => finSum (fun l : Fin L => f (S.merge (k, l)))) := by
  rw [← finSum_perm S.toPerm f]
  rcases S with ⟨hdim, sp, mg, hli, hri⟩
  subst hdim
  dsimp only [TciSlotSplit.toPerm]
  have hcast : ∀ p : Fin (K * L), Fin.cast (rfl : K * L = K * L) p = p := fun _ => rfl
  simp only [hcast]
  rw [finSum_prod_encodePair]
  exact finSum_congr (fun k => finSum_congr (fun l => by rw [splitIdx_encodePair]))

/-- Lift a family of `K × K` operators `G l` controlled on spectator coordinate `l : Fin L` to `Fin P`. -/
def TciSlotSplit.ctrlLiftMat {P K L : Nat}
    (S : TciSlotSplit P K L) (G : Fin L → Mat K K (ComplexPair R)) :
    Mat P P (ComplexPair R) :=
  fun r c =>
    let sr := S.split r
    let sc := S.split c
    if sr.2 = sc.2 then G sr.2 sr.1 sc.1 else 0

/-- Uncontrolled lift `G ⊗ I_L` on `Fin P`. -/
def TciSlotSplit.liftMat {P K L : Nat}
    (S : TciSlotSplit P K L) (G : Mat K K (ComplexPair R)) :
    Mat P P (ComplexPair R) :=
  S.ctrlLiftMat (fun _ => G)

theorem TciSlotSplit.ctrlLiftMat_unitary {P K L : Nat}
    (S : TciSlotSplit P K L) (G : Fin L → Mat K K (ComplexPair R))
    (hG : ∀ l : Fin L, IsUnitaryMat (G l)) :
    IsUnitaryMat (S.ctrlLiftMat G) := by
  have hadj : cAdjoint (S.ctrlLiftMat G) = S.ctrlLiftMat (fun l => cAdjoint (G l)) := by
    funext r c
    simp only [cAdjoint, TciSlotSplit.ctrlLiftMat]
    by_cases hl : (S.split c).2 = (S.split r).2
    · rw [tci_ite_pos hl, tci_ite_pos hl.symm, hl]
    · rw [tci_ite_neg hl, tci_ite_neg (fun h => hl h.symm)]
      ext <;> simp <;> poly_ring_r
  have hmul : ∀ (A B : Fin L → Mat K K (ComplexPair R)),
      matMul (S.ctrlLiftMat A) (S.ctrlLiftMat B) =
        S.ctrlLiftMat (fun l => matMul (A l) (B l)) := by
    intro A B; funext r c
    simp only [matMul, TciSlotSplit.ctrlLiftMat]
    rw [S.finSum_eq]
    have hInner : ∀ k : Fin K,
        finSum (fun l : Fin L =>
          (if (S.split r).2 = (S.split (S.merge (k, l))).2 then
            A (S.split r).2 (S.split r).1 (S.split (S.merge (k, l))).1 else 0) *
          (if (S.split (S.merge (k, l))).2 = (S.split c).2 then
            B (S.split (S.merge (k, l))).2 (S.split (S.merge (k, l))).1 (S.split c).1 else 0)) =
        if (S.split r).2 = (S.split c).2 then
          A (S.split r).2 (S.split r).1 k * B (S.split r).2 k (S.split c).1 else 0 := by
      intro k
      simp only [S.right_inv]
      rw [finSum_eq_single (S.split r).2 (fun l hne => by
        rw [tci_ite_neg (Ne.symm hne), zero_mul])]
      rw [tci_ite_pos rfl]
      by_cases hrc : (S.split r).2 = (S.split c).2
      · rw [tci_ite_pos hrc, tci_ite_pos hrc]
      · rw [tci_ite_neg hrc, tci_ite_neg hrc, mul_zero]
    rw [finSum_congr hInner]
    by_cases hrc : (S.split r).2 = (S.split c).2
    · rw [tci_ite_pos hrc]; exact finSum_congr (fun _ => tci_ite_pos hrc)
    · rw [tci_ite_neg hrc]; exact finSum_eq_zero (fun _ => tci_ite_neg hrc)
  have hid : S.ctrlLiftMat (fun _ : Fin L => matId K (R := ComplexPair R)) = matId P := by
    funext r c
    simp only [TciSlotSplit.ctrlLiftMat, matId]
    by_cases hrc : r = c
    · subst hrc; simp
    · by_cases hl : (S.split r).2 = (S.split c).2
      · have hk : (S.split r).1 ≠ (S.split c).1 := fun h1 =>
          hrc (by rw [← S.left_inv r, ← S.left_inv c, Prod.ext h1 hl])
        simp [hl, hk, hrc]
      · simp [hl, hrc]
  refine ⟨?_, ?_⟩
  · rw [hadj, hmul]
    have h1 : (fun l => matMul (cAdjoint (G l)) (G l)) = fun _ => matId K :=
      funext (fun l => (hG l).1)
    rw [h1, hid]
  · rw [hadj, hmul]
    have h2 : (fun l => matMul (G l) (cAdjoint (G l))) = fun _ => matId K :=
      funext (fun l => (hG l).2)
    rw [h2, hid]

theorem TciSlotSplit.liftMat_unitary {P K L : Nat}
    (S : TciSlotSplit P K L) {G : Mat K K (ComplexPair R)} (hG : IsUnitaryMat G) :
    IsUnitaryMat (S.liftMat G) :=
  S.ctrlLiftMat_unitary (fun _ => G) (fun _ => hG)

/-- Exact action of `S.ctrlLiftMat G` on any vector `v : Fin P → ComplexPair R`. -/
theorem TciSlotSplit.cMatVec_ctrlLiftMat {P K L : Nat}
    (S : TciSlotSplit P K L) (G : Fin L → Mat K K (ComplexPair R))
    (v : Fin P → ComplexPair R) (r : Fin P) :
    cMatVec (S.ctrlLiftMat G) v r =
      cMatVec (G (S.split r).2) (fun k : Fin K => v (S.merge (k, (S.split r).2))) (S.split r).1 := by
  unfold cMatVec TciSlotSplit.ctrlLiftMat
  rw [S.finSum_eq]
  refine finSum_congr (fun k => ?_)
  simp only [S.right_inv]
  rw [finSum_eq_single (S.split r).2 (fun l hne => by
    rw [tci_ite_neg (Ne.symm hne), zero_mul])]
  rw [tci_ite_pos rfl]

theorem TciSlotSplit.cMatVec_liftMat {P K L : Nat}
    (S : TciSlotSplit P K L) (G : Mat K K (ComplexPair R))
    (v : Fin P → ComplexPair R) (r : Fin P) :
    cMatVec (S.liftMat G) v r =
      cMatVec G (fun k : Fin K => v (S.merge (k, (S.split r).2))) (S.split r).1 :=
  S.cMatVec_ctrlLiftMat (fun _ => G) v r

theorem tci_cMatVec_scale_right {K : Nat} (G : Mat K K (ComplexPair R))
    (u : Fin K → ComplexPair R) (α : ComplexPair R) (k : Fin K) :
    cMatVec G (fun k' => u k' * α) k = cMatVec G u k * α := by
  unfold cMatVec; rw [← finSum_mul_right]
  exact finSum_congr (fun _ => (mul_assoc _ _ _).symm)

theorem tci_cMatVec_liftAlice_slice {dA Dq dB : Nat}
    (U : Mat (dA * Dq) (dA * Dq) (ComplexPair R))
    (v : Fin (dA * (Dq * dB)) → ComplexPair R) (idx : Fin (dA * (Dq * dB))) :
    let a := (splitIdx idx).1
    let m := (splitIdx (splitIdx idx).2).1
    let b := (splitIdx (splitIdx idx).2).2
    cMatVec (tci_liftAlice U) v idx =
      cMatVec U (fun am : Fin (dA * Dq) =>
        v (encodePair ((splitIdx am).1, encodePair ((splitIdx am).2, b))))
        (encodePair (a, m)) := by
  obtain ⟨a, mb, rfl⟩ : ∃ a mb, idx = encodePair (a, mb) :=
    ⟨(splitIdx idx).1, (splitIdx idx).2, (encodePair_splitIdx idx).symm⟩
  obtain ⟨m, b, rfl⟩ : ∃ m b, mb = encodePair (m, b) :=
    ⟨(splitIdx mb).1, (splitIdx mb).2, (encodePair_splitIdx mb).symm⟩
  simp only [splitIdx_encodePair, cMatVec, tci_liftAlice, matCast]
  have hcastL : Fin.cast (Nat.mul_assoc dA Dq dB).symm (encodePair (a, encodePair (m, b))) =
      encodePair (encodePair (a, m), b) := by
    apply Fin.ext
    change a.val * (Dq * dB) + (m.val * dB + b.val) = (a.val * Dq + m.val) * dB + b.val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [hcastL, finSum_prod_encodePair]
  calc finSum (fun a' : Fin dA => finSum (fun mb' : Fin (Dq * dB) =>
          matKron U (matId dB) (encodePair (encodePair (a, m), b))
            (Fin.cast (Nat.mul_assoc dA Dq dB).symm (encodePair (a', mb'))) *
          v (encodePair (a', mb'))))
      = finSum (fun a' : Fin dA => finSum (fun m' : Fin Dq =>
          U (encodePair (a, m)) (encodePair (a', m')) *
            v (encodePair (a', encodePair (m', b))))) := by
        refine finSum_congr (fun a' => ?_)
        rw [finSum_prod_encodePair]
        refine finSum_congr (fun m' => ?_)
        have hcastR : ∀ b' : Fin dB,
            Fin.cast (Nat.mul_assoc dA Dq dB).symm (encodePair (a', encodePair (m', b'))) =
              encodePair (encodePair (a', m'), b') := fun b' => by
          apply Fin.ext
          change a'.val * (Dq * dB) + (m'.val * dB + b'.val) = (a'.val * Dq + m'.val) * dB + b'.val
          rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        simp only [hcastR, matKron_encodePair, matId]
        rw [finSum_eq_single b (fun b' hne => by simp [Ne.symm hne, mul_zero, zero_mul])]
        simp [mul_one]
    _ = _ := by
        rw [finSum_prod_encodePair]
        exact finSum_congr (fun a' => finSum_congr (fun m' => by simp [splitIdx_encodePair]))

theorem tci_cMatVec_liftBob_slice {dA Dq dB : Nat}
    (V : Mat (Dq * dB) (Dq * dB) (ComplexPair R))
    (v : Fin (dA * (Dq * dB)) → ComplexPair R) (idx : Fin (dA * (Dq * dB))) :
    cMatVec (tci_liftBob V) v idx =
      cMatVec V (fun mb' : Fin (Dq * dB) => v (encodePair ((splitIdx idx).1, mb')))
        (splitIdx idx).2 := by
  obtain ⟨a, mb, rfl⟩ : ∃ a mb, idx = encodePair (a, mb) :=
    ⟨(splitIdx idx).1, (splitIdx idx).2, (encodePair_splitIdx idx).symm⟩
  simp only [splitIdx_encodePair, cMatVec, tci_liftBob]
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single a (fun a' hne => finSum_eq_zero (fun mb' => by
    simp [matKron_encodePair, matId, Ne.symm hne, zero_mul]))]
  exact finSum_congr (fun mb' => by simp [matKron_encodePair, matId, one_mul])

theorem tci_liftAlice_mul {dA Dq dB : Nat}
    (A B : Mat (dA * Dq) (dA * Dq) (ComplexPair R)) :
    tci_liftAlice (dB := dB) (matMul A B) =
      matMul (tci_liftAlice A) (tci_liftAlice B) := by
  unfold tci_liftAlice
  rw [← matCast_matMul, matKron_mul, matMul_id_left]

theorem tci_liftBob_mul {dA Dq dB : Nat}
    (A B : Mat (Dq * dB) (Dq * dB) (ComplexPair R)) :
    tci_liftBob (dA := dA) (matMul A B) =
      matMul (tci_liftBob A) (tci_liftBob B) := by
  unfold tci_liftBob
  rw [matKron_mul, matMul_id_left]

/-- Complex computational basis ket `|k_0⟩`. -/
def tci_ket1 {K : Nat} (k0 : Fin K) : Fin K → ComplexPair R :=
  fun k => if k = k0 then 1 else 0

/-- Generalized `2^{S_q}`-dimensional superdense encoding gate `X_a Z_b` on `H_{2^{S_q}}`:
    `|v⟩ ↦ (-1)^{⟨b, v⟩} |a ⊕ v⟩`. -/
def tci_superdenseGate (S_q : Nat) (a b : Fin (2 ^ S_q)) :
    Mat (2 ^ S_q) (2 ^ S_q) (ComplexPair R) :=
  fun u v =>
    if u = tci_bitXorIdx a v then phaseR (bitVecDot (decodeBits b) (decodeBits v)) else 0

theorem tci_superdenseGate_unitary (S_q : Nat) (a b : Fin (2 ^ S_q)) :
    IsUnitaryMat (tci_superdenseGate (R := R) S_q a b) := by
  have hPhaseConj : ∀ p : Bool, conj (phaseR p : ComplexPair R) = phaseR p := fun p => by
    cases p <;> (ext <;> simp [phaseR] <;> poly_ring_r)
  have hPhaseSq : ∀ p : Bool, (phaseR p : ComplexPair R) * phaseR p = 1 := fun p => by
    cases p <;> (ext <;> simp [phaseR] <;> poly_ring_r)
  refine ⟨?_, ?_⟩
  · funext v1 v2
    simp only [matMul, cAdjoint, tci_superdenseGate, matId]
    rw [finSum_eq_single (tci_bitXorIdx a v1) (fun u hne => by
      rw [tci_ite_neg hne]
      have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
      rw [hc0, zero_mul])]
    rw [tci_ite_pos rfl, hPhaseConj]
    by_cases hv : v1 = v2
    · subst hv; rw [tci_ite_pos rfl, tci_ite_pos rfl, hPhaseSq]
    · have hne : tci_bitXorIdx a v1 ≠ tci_bitXorIdx a v2 := fun h => by
        have h1 := congrArg (tci_bitXorIdx a) h
        rw [tci_bitXorIdx_cancel_left, tci_bitXorIdx_cancel_left] at h1
        exact hv h1
      rw [tci_ite_neg hne, tci_ite_neg hv, mul_zero]
  · funext u1 u2
    simp only [matMul, cAdjoint, tci_superdenseGate, matId]
    have hCancelL : ∀ u v : Fin (2 ^ S_q), u = tci_bitXorIdx a v ↔ v = tci_bitXorIdx a u :=
      fun u v => ⟨fun h => by subst h; exact (tci_bitXorIdx_cancel_left a v).symm,
                  fun h => by subst h; exact (tci_bitXorIdx_cancel_left a u).symm⟩
    rw [finSum_eq_single (tci_bitXorIdx a u1) (fun v hne => by
      have hne' : u1 ≠ tci_bitXorIdx a v := fun h => hne ((hCancelL u1 v).mp h)
      rw [tci_ite_neg hne', zero_mul])]
    rw [tci_ite_pos ((hCancelL u1 _).mpr rfl)]
    by_cases hu : u1 = u2
    · subst hu
      rw [tci_ite_pos ((hCancelL u1 _).mpr rfl), tci_ite_pos rfl, hPhaseConj, hPhaseSq]
    · have hne2 : u2 ≠ tci_bitXorIdx a (tci_bitXorIdx a u1) := by
        rw [tci_bitXorIdx_cancel_left]; exact Ne.symm hu
      rw [tci_ite_neg hne2, tci_ite_neg hu]
      have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
      rw [hc0, mul_zero]

/-- Generalized `2^{S_q} × 2^{S_q}` Bell basis unitary `B_D` mapping `|a, b⟩` to
    `2^{-S_q/2} ∑_v (-1)^{⟨b, v⟩} |a ⊕ v, v⟩`. -/
def tci_bellMat (S_q : Nat) (invSqrt2 : R) :
    Mat (2 ^ S_q * 2 ^ S_q) (2 ^ S_q * 2 ^ S_q) (ComplexPair R) :=
  fun uv ab =>
    let u := (splitIdx uv).1; let v := (splitIdx uv).2
    let a := (splitIdx ab).1; let b := (splitIdx ab).2
    if u = tci_bitXorIdx a v then
      ofReal (ringPow invSqrt2 S_q) * phaseR (bitVecDot (decodeBits b) (decodeBits v))
    else 0

def tci_bellPairVec (S_q : Nat) (invSqrt2 : R) (a b u v : Fin (2 ^ S_q)) : ComplexPair R :=
  tci_bellMat S_q invSqrt2 (encodePair (u, v)) (encodePair (a, b))

theorem tci_bellPairVec_zero (S_q : Nat) (invSqrt2 : R) (u v : Fin (2 ^ S_q)) :
    tci_bellPairVec S_q invSqrt2 (zeroIdx S_q) (zeroIdx S_q) u v =
      if u = v then ofReal (ringPow invSqrt2 S_q) else 0 := by
  unfold tci_bellPairVec tci_bellMat
  simp only [splitIdx_encodePair, tci_bitXorIdx_zero_left]
  have hDot0 : bitVecDot (decodeBits (zeroIdx S_q)) (decodeBits v) = false := by
    rw [decodeBits_zeroIdx, ← tci_ip2_eq_bitVecDot, tci_ip2_vecZero_left]
  rw [hDot0]; change (if u = v then ofReal (ringPow invSqrt2 S_q) * 1 else 0) = _
  rw [mul_one]

theorem tci_bellPairVec_zero_comm (S_q : Nat) (invSqrt2 : R) (u v : Fin (2 ^ S_q)) :
    tci_bellPairVec S_q invSqrt2 (zeroIdx S_q) (zeroIdx S_q) u v =
      tci_bellPairVec S_q invSqrt2 (zeroIdx S_q) (zeroIdx S_q) v u := by
  rw [tci_bellPairVec_zero, tci_bellPairVec_zero]
  by_cases huv : u = v
  · subst huv; rfl
  · simp [huv, Ne.symm huv]

theorem tci_pow2_mul_invSqrt2_sq (S_q : Nat) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) :
    natCast (2 ^ S_q) * (ringPow invSqrt2 S_q * ringPow invSqrt2 S_q) = 1 := by
  rw [← ringPow_mul_distrib, ← twoPow_eq S_q, mul_comm (natCast (twoPow S_q))]
  rw [mul_comm _ (natCast (twoPow S_q))]
  exact twoPow_mul_inv2Pow hSqrt2 S_q

theorem tci_bellMat_unitary (S_q : Nat) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) :
    IsUnitaryMat (tci_bellMat S_q invSqrt2) := by
  let s := ringPow invSqrt2 S_q
  have hScaleCancel : ofReal (s * s) * (natCast (2 ^ S_q) : ComplexPair R) = 1 := by
    have hnat : ∀ k : Nat, (natCast k : ComplexPair R) = ofReal (natCast k) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [natCast_succ, natCast_succ, ofReal_add, ih, ofReal_one]
    rw [hnat, ← ofReal_mul, mul_comm (s * s), tci_pow2_mul_invSqrt2_sq S_q invSqrt2 hSqrt2, ofReal_one]
  have hConjTerm : ∀ p : Bool,
      conj (ofReal s * (phaseR p : ComplexPair R)) = ofReal s * phaseR p := fun p => by
    rw [conj_mul, conj_ofReal]
    cases p <;> (ext <;> simp [phaseR] <;> poly_ring_r)
  have hCancelA : ∀ a1 a2 v : Fin (2 ^ S_q),
      tci_bitXorIdx a1 v = tci_bitXorIdx a2 v → a1 = a2 := fun a1 a2 v h => by
    have h1 := congrArg (fun z => tci_bitXorIdx z v) h
    rwa [tci_bitXorIdx_cancel_right, tci_bitXorIdx_cancel_right] at h1
  refine ⟨?_, ?_⟩
  · apply mat_prod_ext; intro a1 b1 a2 b2
    simp only [matMul, cAdjoint, tci_bellMat, splitIdx_encodePair, matId]
    rw [finSum_prod_encodePair]
    have hOuter : ∀ u : Fin (2 ^ S_q),
        finSum (fun v : Fin (2 ^ S_q) =>
          conj (if (splitIdx (encodePair (u, v))).1 = tci_bitXorIdx a1 (splitIdx (encodePair (u, v))).2
            then ofReal s * phaseR (bitVecDot (decodeBits b1) (decodeBits (splitIdx (encodePair (u, v))).2)) else 0) *
          (if (splitIdx (encodePair (u, v))).1 = tci_bitXorIdx a2 (splitIdx (encodePair (u, v))).2
            then ofReal s * phaseR (bitVecDot (decodeBits b2) (decodeBits (splitIdx (encodePair (u, v))).2)) else 0)) =
        finSum (fun v : Fin (2 ^ S_q) =>
          if u = tci_bitXorIdx a1 v ∧ a1 = a2 then
            ofReal (s * s) * (phaseR (bitVecDot (decodeBits b1) (decodeBits v)) *
              phaseR (bitVecDot (decodeBits b2) (decodeBits v)))
          else 0) := by
      intro u; refine finSum_congr (fun v => ?_)
      simp only [splitIdx_encodePair]
      by_cases hu1 : u = tci_bitXorIdx a1 v
      · rw [tci_ite_pos hu1, hConjTerm]
        by_cases ha : a1 = a2
        · subst ha
          rw [tci_ite_pos hu1, tci_ite_pos ⟨hu1, rfl⟩, ofReal_mul]; poly_ring_r
        · have hu2 : u ≠ tci_bitXorIdx a2 v := fun h2 => ha (hCancelA a1 a2 v (hu1.symm.trans h2))
          rw [tci_ite_neg hu2, tci_ite_neg (fun h => ha h.2), mul_zero]
      · rw [tci_ite_neg hu1]
        have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
        rw [hc0, zero_mul, tci_ite_neg (fun h => hu1 h.1)]
    rw [finSum_congr hOuter, finSum_comm]
    by_cases ha : a1 = a2
    · subst ha
      have hCollapseU : ∀ v : Fin (2 ^ S_q),
          finSum (fun u : Fin (2 ^ S_q) =>
            if u = tci_bitXorIdx a1 v ∧ a1 = a1 then
              ofReal (s * s) * (phaseR (bitVecDot (decodeBits b1) (decodeBits v)) *
                phaseR (bitVecDot (decodeBits b2) (decodeBits v)))
            else 0) =
          ofReal (s * s) * (phaseR (bitVecDot (decodeBits b1) (decodeBits v)) *
            phaseR (bitVecDot (decodeBits b2) (decodeBits v))) := fun v => by
        rw [finSum_eq_single (tci_bitXorIdx a1 v) (fun u hne => tci_ite_neg (fun h => hne h.1))]
        exact tci_ite_pos ⟨rfl, rfl⟩
      rw [finSum_congr hCollapseU, finSum_mul_left]
      have hW := congrFun (congrFun (tci_walshMat_mul_self (R := ComplexPair R) S_q) b1) b2
      simp only [matMul, walshMat, matScale, matId] at hW
      have hW' : finSum (fun v : Fin (2 ^ S_q) =>
          (phaseR (bitVecDot (decodeBits b1) (decodeBits v)) *
            phaseR (bitVecDot (decodeBits b2) (decodeBits v)) : ComplexPair R)) =
          if b1 = b2 then natCast (2 ^ S_q) else 0 := by
        rw [finSum_congr (fun v => by rw [bitVecDot_comm (decodeBits b2) (decodeBits v)]), hW]
        by_cases hb : b1 = b2 <;> simp [hb, mul_one, mul_zero]
      rw [hW']
      by_cases hb : b1 = b2
      · subst hb; simp only [↓reduceIte, hScaleCancel]
      · have hne : encodePair (a1, b1) ≠ encodePair (a1, b2) := fun h =>
          hb (congrArg Prod.snd (encodePair_inj h))
        simp [hb, hne, mul_zero]
    · rw [finSum_eq_zero (fun v => finSum_eq_zero (fun u => tci_ite_neg (fun h => ha h.2)))]
      have hne : encodePair (a1, b1) ≠ encodePair (a2, b2) := fun h =>
        ha (congrArg Prod.fst (encodePair_inj h))
      simp [hne]
  · apply mat_prod_ext; intro u1 v1 u2 v2
    simp only [matMul, cAdjoint, tci_bellMat, splitIdx_encodePair, matId]
    rw [finSum_prod_encodePair]
    have hOuter : ∀ a : Fin (2 ^ S_q),
        finSum (fun b : Fin (2 ^ S_q) =>
          (if u1 = tci_bitXorIdx (splitIdx (encodePair (a, b))).1 v1
            then ofReal s * phaseR (bitVecDot (decodeBits (splitIdx (encodePair (a, b))).2) (decodeBits v1)) else 0) *
          conj (if u2 = tci_bitXorIdx (splitIdx (encodePair (a, b))).1 v2
            then ofReal s * phaseR (bitVecDot (decodeBits (splitIdx (encodePair (a, b))).2) (decodeBits v2)) else 0)) =
        if u1 = tci_bitXorIdx a v1 ∧ u2 = tci_bitXorIdx a v2 then
          ofReal (s * s) * finSum (fun b : Fin (2 ^ S_q) =>
            phaseR (bitVecDot (decodeBits b) (decodeBits v1)) *
              phaseR (bitVecDot (decodeBits b) (decodeBits v2)))
        else 0 := by
      intro a; simp only [splitIdx_encodePair]
      by_cases h12 : u1 = tci_bitXorIdx a v1 ∧ u2 = tci_bitXorIdx a v2
      · rw [tci_ite_pos h12, ← finSum_mul_left]
        refine finSum_congr (fun b => ?_)
        rw [tci_ite_pos h12.1, tci_ite_pos h12.2, hConjTerm, ofReal_mul]; poly_ring_r
      · rw [tci_ite_neg h12]
        refine finSum_eq_zero (fun b => ?_)
        by_cases h1 : u1 = tci_bitXorIdx a v1
        · have h2 : ¬ (u2 = tci_bitXorIdx a v2) := fun h2 => h12 ⟨h1, h2⟩
          rw [tci_ite_neg h2]
          have hc0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
          rw [hc0, mul_zero]
        · rw [tci_ite_neg h1, zero_mul]
    rw [finSum_congr hOuter]
    have hW := congrFun (congrFun (tci_walshMat_mul_self (R := ComplexPair R) S_q) v1) v2
    simp only [matMul, walshMat, matScale, matId] at hW
    have hW' : finSum (fun b : Fin (2 ^ S_q) =>
        (phaseR (bitVecDot (decodeBits b) (decodeBits v1)) *
          phaseR (bitVecDot (decodeBits b) (decodeBits v2)) : ComplexPair R)) =
        if v1 = v2 then natCast (2 ^ S_q) else 0 := by
      rw [finSum_congr (fun b => by rw [bitVecDot_comm (decodeBits b) (decodeBits v1)]), hW]
      by_cases hv : v1 = v2 <;> simp [hv, mul_one, mul_zero]
    by_cases hv : v1 = v2
    · subst hv
      rw [finSum_congr (fun a => by rw [hW', tci_ite_pos rfl, hScaleCancel])]
      by_cases hu : u1 = u2
      · subst hu
        rw [finSum_eq_single (tci_bitXorIdx u1 v1) (fun a hne =>
          tci_ite_neg (fun h => hne ((tci_bitXorIdx_eq_iff u1 a v1).mp h.1)))]
        have hself : u1 = tci_bitXorIdx (tci_bitXorIdx u1 v1) v1 :=
          (tci_bitXorIdx_cancel_right u1 v1).symm
        rw [tci_ite_pos ⟨hself, hself⟩, tci_ite_pos rfl]
      · rw [finSum_eq_zero (fun a => tci_ite_neg (fun h => hu (h.1.trans h.2.symm)))]
        have hne : encodePair (u1, v1) ≠ encodePair (u2, v1) := fun h =>
          hu (congrArg Prod.fst (encodePair_inj h))
        simp [hne]
    · rw [finSum_eq_zero (fun a => by rw [hW', tci_ite_neg hv, mul_zero]; split <;> rfl)]
      have hne : encodePair (u1, v1) ≠ encodePair (u2, v2) := fun h =>
        hv (congrArg Prod.snd (encodePair_inj h))
      simp [hne]

theorem tci_superdenseEncode_bellZero (S_q : Nat) (invSqrt2 : R) (a b v : Fin (2 ^ S_q)) :
    cMatVec (tci_superdenseGate S_q a b)
      (fun u => tci_bellPairVec S_q invSqrt2 (zeroIdx S_q) (zeroIdx S_q) u v) =
    fun u => tci_bellPairVec S_q invSqrt2 a b u v := by
  funext u
  unfold cMatVec tci_superdenseGate
  simp only [tci_bellPairVec_zero]
  rw [finSum_eq_single v (fun u' hne => by simp [hne, mul_zero])]
  simp only [↓reduceIte]
  unfold tci_bellPairVec tci_bellMat
  simp only [splitIdx_encodePair]
  by_cases huv : u = tci_bitXorIdx a v
  · rw [tci_ite_pos huv, tci_ite_pos huv, mul_comm]
  · rw [tci_ite_neg huv, tci_ite_neg huv, zero_mul]

private theorem tci_enc_split_eta {A B : Nat} (p : Fin (A * B)) :
    encodePair ((splitIdx p).1, (splitIdx p).2) = p :=
  encodePair_splitIdx p

private theorem tci_prod_eta {α β : Type} (p : α × β) : (p.1, p.2) = p := rfl

theorem tci_bellDecode_bellPairVec (S_q : Nat) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) (a b : Fin (2 ^ S_q)) :
    cMatVec (cAdjoint (tci_bellMat S_q invSqrt2))
      (fun uv => tci_bellPairVec S_q invSqrt2 a b (splitIdx uv).1 (splitIdx uv).2) =
    fun uv => tci_ket1 a (splitIdx uv).1 * tci_ket1 b (splitIdx uv).2 := by
  have hCol : (fun uv : Fin (2 ^ S_q * 2 ^ S_q) =>
      tci_bellPairVec S_q invSqrt2 a b (splitIdx uv).1 (splitIdx uv).2) =
      cMatVec (tci_bellMat S_q invSqrt2) (tci_ket1 (encodePair (a, b))) := by
    funext uv; unfold cMatVec tci_ket1 tci_bellPairVec
    rw [finSum_eq_single (encodePair (a, b)) (fun c hne => by simp [hne, mul_zero])]
    simp [tci_enc_split_eta, mul_one]
  rw [hCol, ← qco_cMatVec_mul, (tci_bellMat_unitary S_q invSqrt2 hSqrt2).1]
  funext uv; unfold cMatVec matId tci_ket1
  rw [finSum_eq_single uv (fun c hne => by simp [Ne.symm hne, zero_mul])]
  simp only [↓reduceIte, one_mul]
  by_cases h1 : (splitIdx uv).1 = a
  · by_cases h2 : (splitIdx uv).2 = b
    · have heq : uv = encodePair (a, b) := by
        rw [← tci_enc_split_eta uv, h1, h2]
      rw [tci_ite_pos h1, tci_ite_pos h2, tci_ite_pos heq, one_mul]
    · have hne : uv ≠ encodePair (a, b) := fun h =>
        h2 (by rw [h, splitIdx_encodePair])
      rw [tci_ite_pos h1, tci_ite_neg h2, tci_ite_neg hne, mul_zero]
  · have hne : uv ≠ encodePair (a, b) := fun h =>
      h1 (by rw [h, splitIdx_encodePair])
    rw [tci_ite_neg h1, tci_ite_neg hne, zero_mul]

/-- Two-qudit SWAP unitary on `H_D ⊗ H_D`. -/
def tci_swapMat (D : Nat) : Mat (D * D) (D * D) (ComplexPair R) :=
  fun r c => if (splitIdx r).1 = (splitIdx c).2 ∧ (splitIdx r).2 = (splitIdx c).1 then 1 else 0

theorem tci_swapMat_unitary (D : Nat) : IsUnitaryMat (tci_swapMat (R := R) D) := by
  have hAdj : cAdjoint (tci_swapMat (R := R) D) = tci_swapMat D := by
    apply mat_prod_ext; intro u1 v1 u2 v2
    simp only [cAdjoint, tci_swapMat, splitIdx_encodePair]
    by_cases h : u2 = v1 ∧ v2 = u1
    · rw [tci_ite_pos h, tci_ite_pos ⟨h.2.symm, h.1.symm⟩]; ext <;> simp <;> poly_ring_r
    · rw [tci_ite_neg h, tci_ite_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩)]
      ext <;> simp <;> poly_ring_r
  have hSq : matMul (tci_swapMat (R := R) D) (tci_swapMat D) = matId (D * D) := by
    apply mat_prod_ext; intro u1 v1 u2 v2
    simp only [matMul, tci_swapMat, splitIdx_encodePair, matId]
    rw [finSum_prod_encodePair]
    rw [finSum_eq_single v1 (fun a hne => finSum_eq_zero (fun b => by
      simp only [splitIdx_encodePair]
      rw [tci_ite_neg (fun h => hne h.2.symm), zero_mul]))]
    rw [finSum_eq_single u1 (fun b hne => by
      simp only [splitIdx_encodePair]
      rw [tci_ite_neg (fun h => hne h.1.symm), zero_mul])]
    simp only [splitIdx_encodePair, and_self, ↓reduceIte, one_mul]
    by_cases h : v1 = v2 ∧ u1 = u2
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hne : encodePair (u1, v1) ≠ encodePair (u2, v2) := fun heq =>
        h ⟨congrArg Prod.snd (encodePair_inj heq), congrArg Prod.fst (encodePair_inj heq)⟩
      rw [tci_ite_neg h, tci_ite_neg hne]
  exact ⟨by rw [hAdj, hSq], by rw [hAdj, hSq]⟩

theorem tci_swapMat_action {D : Nat} (F : Fin D → Fin D → ComplexPair R) (uv : Fin (D * D)) :
    cMatVec (tci_swapMat D) (fun c => F (splitIdx c).1 (splitIdx c).2) uv =
      F (splitIdx uv).2 (splitIdx uv).1 := by
  unfold cMatVec tci_swapMat
  rw [finSum_prod_encodePair]
  rw [finSum_eq_single (splitIdx uv).2 (fun a hne => finSum_eq_zero (fun b => by
    simp only [splitIdx_encodePair]
    rw [tci_ite_neg (fun h => hne h.2.symm), zero_mul]))]
  rw [finSum_eq_single (splitIdx uv).1 (fun b hne => by
    simp only [splitIdx_encodePair]
    rw [tci_ite_neg (fun h => hne h.1.symm), zero_mul])]
  simp [splitIdx_encodePair, one_mul]

/-- Conditional single-qubit bit-flip `X^f` on `Fin 2`. -/
def tci_bitFlip2 (f : Bool) : Mat 2 2 (ComplexPair R) :=
  fun r c =>
    let tgt : Fin 2 := if f then (if c = 0 then 1 else 0) else c
    if r = tgt then 1 else 0

theorem tci_bitFlip2_unitary (f : Bool) : IsUnitaryMat (tci_bitFlip2 (R := R) f) := by
  have hInv : ∀ c : Fin 2,
      (if f then (if (if f then (if c = 0 then (1 : Fin 2) else 0) else c) = 0 then (1 : Fin 2) else 0)
       else (if f then (if c = 0 then (1 : Fin 2) else 0) else c)) = c := by
    revert f; decide
  have hAdj : cAdjoint (tci_bitFlip2 (R := R) f) = tci_bitFlip2 f := by
    funext ⟨r, hr⟩ ⟨c, hc⟩
    rcases f <;>
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
      (ext <;> simp [cAdjoint, tci_bitFlip2, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide] <;> poly_ring_r)
  have hSq : matMul (tci_bitFlip2 (R := R) f) (tci_bitFlip2 f) = matId 2 := by
    funext r c
    unfold matMul tci_bitFlip2 matId
    let tgt : Fin 2 := if f then (if c = 0 then 1 else 0) else c
    rw [finSum_eq_single tgt (fun l hne => by simp [tgt, hne, mul_zero])]
    have hTgt : (if f then (if tgt = 0 then (1 : Fin 2) else 0) else tgt) = c := hInv c
    have hSelf : (if f then (if c = 0 then (1 : Fin 2) else 0) else c) = tgt := rfl
    change (if r = (if f then (if tgt = 0 then (1 : Fin 2) else 0) else tgt) then (1 : ComplexPair R) else 0) *
      (if tgt = (if f then (if c = 0 then (1 : Fin 2) else 0) else c) then 1 else 0) =
      if r = c then 1 else 0
    rw [hTgt, hSelf, tci_ite_pos rfl, mul_one]
  exact ⟨by rw [hAdj, hSq], by rw [hAdj, hSq]⟩

theorem tci_bitFlip2_ket1_zero (f : Bool) (r : Fin 2) :
    cMatVec (tci_bitFlip2 (R := R) f) (tci_ket1 (0 : Fin 2)) r =
      tci_ket1 (if f then (1 : Fin 2) else 0) r := by
  unfold cMatVec tci_bitFlip2 tci_ket1
  rw [finSum_eq_single (0 : Fin 2) (fun c hne => by simp [hne, mul_zero])]
  simp [mul_one]

/-- Register splits on Alice's space `((D * D) * D)` with coordinates `((a2, a3), m)`. -/
def tci_aliceSplitM (D : Nat) : TciSlotSplit ((D * D) * D) D (D * D) where
  dim_eq := Nat.mul_comm D (D * D)
  split := fun p => ((splitIdx p).2, (splitIdx p).1)
  merge := fun kl => encodePair (kl.2, kl.1)
  left_inv := fun p => by simp only [tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, tci_prod_eta]

def tci_aliceSplitMA2 (D : Nat) : TciSlotSplit ((D * D) * D) (D * D) D where
  dim_eq := rfl
  split := fun p =>
    let a := splitIdx (splitIdx p).1
    (encodePair ((splitIdx p).2, a.1), a.2)
  merge := fun kl =>
    let ma2 := splitIdx kl.1
    encodePair (encodePair (ma2.2, kl.2), ma2.1)
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

def tci_aliceSplitMA3 (D : Nat) : TciSlotSplit ((D * D) * D) (D * D) D where
  dim_eq := rfl
  split := fun p =>
    let a := splitIdx (splitIdx p).1
    (encodePair ((splitIdx p).2, a.2), a.1)
  merge := fun kl =>
    let ma3 := splitIdx kl.1
    encodePair (encodePair (kl.2, ma3.2), ma3.1)
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

/-- Register splits on Bob's space `D * (2 * (D * (D * D)))` with coordinates
    `(m, (acc, (b1, (b2, b3))))`. -/
def tci_bobSplitM (D : Nat) :
    TciSlotSplit (D * (2 * (D * (D * D)))) D (2 * (D * (D * D))) where
  dim_eq := rfl
  split := splitIdx
  merge := encodePair
  left_inv := encodePair_splitIdx
  right_inv := splitIdx_encodePair

def tci_bobSplitMB1 (D : Nat) :
    TciSlotSplit (D * (2 * (D * (D * D)))) (D * D) (2 * (D * D)) where
  dim_eq := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  split := fun p =>
    let m := (splitIdx p).1
    let ab := splitIdx (splitIdx p).2
    let b123 := splitIdx ab.2
    (encodePair (m, b123.1), encodePair (ab.1, b123.2))
  merge := fun kl =>
    let mb1 := splitIdx kl.1
    let a23 := splitIdx kl.2
    encodePair (mb1.1, encodePair (a23.1, encodePair (mb1.2, a23.2)))
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

def tci_bobSplitMB2 (D : Nat) :
    TciSlotSplit (D * (2 * (D * (D * D)))) (D * D) (2 * (D * D)) where
  dim_eq := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  split := fun p =>
    let m := (splitIdx p).1
    let ab := splitIdx (splitIdx p).2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    (encodePair (m, b23.1), encodePair (ab.1, encodePair (b123.1, b23.2)))
  merge := fun kl =>
    let mb2 := splitIdx kl.1
    let a13 := splitIdx kl.2
    let b13 := splitIdx a13.2
    encodePair (mb2.1, encodePair (a13.1, encodePair (b13.1, encodePair (mb2.2, b13.2))))
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

def tci_bobSplitMB3 (D : Nat) :
    TciSlotSplit (D * (2 * (D * (D * D)))) (D * D) (2 * (D * D)) where
  dim_eq := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  split := fun p =>
    let m := (splitIdx p).1
    let ab := splitIdx (splitIdx p).2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    (encodePair (m, b23.2), encodePair (ab.1, encodePair (b123.1, b23.1)))
  merge := fun kl =>
    let mb3 := splitIdx kl.1
    let a12 := splitIdx kl.2
    let b12 := splitIdx a12.2
    encodePair (mb3.1, encodePair (a12.1, encodePair (b12.1, encodePair (b12.2, mb3.2))))
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

def tci_bobSplitAcc (D : Nat) :
    TciSlotSplit (D * (2 * (D * (D * D)))) 2 (D * (D * (D * D))) where
  dim_eq := by simp only [Nat.mul_assoc, Nat.mul_comm]
  split := fun p =>
    let m := (splitIdx p).1
    let ab := splitIdx (splitIdx p).2
    (ab.1, encodePair (m, ab.2))
  merge := fun kl =>
    let mb := splitIdx kl.2
    encodePair (mb.1, encodePair (kl.1, mb.2))
  left_inv := fun p => by simp only [splitIdx_encodePair, tci_enc_split_eta]
  right_inv := fun _ => by simp only [splitIdx_encodePair, encodePair_splitIdx, tci_prod_eta]

/-- Slice helpers decomposing a `(6 * S_q - 1)`-bit vector (`1 ≤ S_q`) into 6 pieces of sizes
    `(S_q, S_q, S_q, S_q, S_q, S_q - 1)`. -/
theorem tci_blockDimEq (S_q : Nat) (hSq : 1 ≤ S_q) :
    ((S_q + S_q) + (S_q + S_q)) + (S_q + (S_q - 1)) = 6 * S_q - 1 := by omega

def tci_sub1a {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin S_q → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.castAdd (S_q + (S_q - 1)) (Fin.castAdd (S_q + S_q) (Fin.castAdd S_q i))))

def tci_sub1b {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin S_q → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.castAdd (S_q + (S_q - 1)) (Fin.castAdd (S_q + S_q) (Fin.natAdd S_q i))))

def tci_sub2a {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin S_q → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.castAdd (S_q + (S_q - 1)) (Fin.natAdd (S_q + S_q) (Fin.castAdd S_q i))))

def tci_sub2b {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin S_q → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.castAdd (S_q + (S_q - 1)) (Fin.natAdd (S_q + S_q) (Fin.natAdd S_q i))))

def tci_sub3a {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin S_q → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.natAdd ((S_q + S_q) + (S_q + S_q)) (Fin.castAdd (S_q - 1) i)))

def tci_sub3b {S_q : Nat} (hSq : 1 ≤ S_q) (z : Fin (6 * S_q - 1) → Bool) : Fin (S_q - 1) → Bool :=
  fun i => z (Fin.cast (tci_blockDimEq S_q hSq)
    (Fin.natAdd ((S_q + S_q) + (S_q + S_q)) (Fin.natAdd S_q i)))

theorem tci_ip2_six_block_decomp {S_q : Nat} (hSq : 1 ≤ S_q)
    (x y : Fin (6 * S_q - 1) → Bool) :
    tci_ip2 x y =
      xor (xor (xor (tci_ip2 (tci_sub1a hSq x) (tci_sub1a hSq y))
                    (tci_ip2 (tci_sub1b hSq x) (tci_sub1b hSq y)))
               (xor (tci_ip2 (tci_sub2a hSq x) (tci_sub2a hSq y))
                    (tci_ip2 (tci_sub2b hSq x) (tci_sub2b hSq y))))
          (xor (tci_ip2 (tci_sub3a hSq x) (tci_sub3a hSq y))
               (tci_ip2 (tci_sub3b hSq x) (tci_sub3b hSq y))) := by
  rw [← tci_ip2_cast (tci_blockDimEq S_q hSq) x y,
      tci_ip2_add, tci_ip2_add, tci_ip2_add, tci_ip2_add, tci_ip2_add]
  rfl

/-- Pack `(S_q - 1)` bits `r` and `1` partial-parity bit `p2` into `Fin (2 ^ S_q)` (`1 ≤ S_q`). -/
def tci_pack3bP2 {S_q : Nat} (hSq : 1 ≤ S_q) (r : Fin (S_q - 1) → Bool) (p2 : Bool) :
    Fin (2 ^ S_q) :=
  have hEq : (S_q - 1) + 1 = S_q := by omega
  Fin.cast (congrArg (2 ^ ·) hEq) (encodeBits (bsnoc r p2))

theorem tci_unpack3bP2_prefix {S_q : Nat} (hSq : 1 ≤ S_q)
    (r : Fin (S_q - 1) → Bool) (p2 : Bool) :
    (fun i : Fin (S_q - 1) =>
      decodeBits (tci_pack3bP2 hSq r p2) (Fin.cast (by omega : (S_q - 1) + 1 = S_q) i.castSucc)) = r := by
  obtain ⟨k, rfl⟩ : ∃ k, S_q = k + 1 := ⟨S_q - 1, (Nat.sub_add_cancel hSq).symm⟩
  unfold tci_pack3bP2
  funext i
  have hc1 : Fin.cast (rfl : 2 ^ (k + 1) = 2 ^ (k + 1)) (encodeBits (bsnoc r p2)) =
      encodeBits (bsnoc r p2) := rfl
  have hc2 : Fin.cast (rfl : k + 1 = k + 1) i.castSucc = i.castSucc := rfl
  rw [hc1, hc2, decodeBits_encodeBits, bsnoc_castSucc]

theorem tci_unpack3bP2_last {S_q : Nat} (hSq : 1 ≤ S_q)
    (r : Fin (S_q - 1) → Bool) (p2 : Bool) :
    decodeBits (tci_pack3bP2 hSq r p2)
      (Fin.cast (by omega : (S_q - 1) + 1 = S_q) (Fin.last (S_q - 1))) = p2 := by
  obtain ⟨k, rfl⟩ : ∃ k, S_q = k + 1 := ⟨S_q - 1, (Nat.sub_add_cancel hSq).symm⟩
  unfold tci_pack3bP2
  have hc1 : Fin.cast (rfl : 2 ^ (k + 1) = 2 ^ (k + 1)) (encodeBits (bsnoc r p2)) =
      encodeBits (bsnoc r p2) := rfl
  have hc2 : Fin.cast (by omega : (k + 1 - 1) + 1 = k + 1) (Fin.last (k + 1 - 1)) = Fin.last k := by
    apply Fin.ext; rfl
  rw [hc1, hc2, decodeBits_encodeBits]
  exact bsnoc_last r p2

/-- **Explicit `N = 6 * S_q - 1` Zero-Error Entanglement-Assisted 4-Pass `IP_2` Protocol
    (`tci_fourPassEprIP2Protocol`)**:
    With active quantum memory `Dq = 2^{S_q}` (`1 ≤ S_q`) and 3 pre-shared `S_q`-qubit EPR banks
    (`dA = 2^{2 S_q}`, `dB = 2 · 2^{3 S_q}`):
    - Pass 1 (`x`, Alice): superdense-encodes `(x_1a, x_1b)` (`2 S_q` bits) into `Dq` using Bank 1.
    - Pass 2 (`y`, Bob): Bell-decodes `(x_1a, x_1b)` into Bob's workspace, swaps Bank 2 into `Dq`,
      and superdense-encodes `(y_2a, y_2b)` (`2 S_q` bits) into `Dq`.
    - Pass 3 (`x`, Alice): Bell-decodes `(y_2a, y_2b)`, swaps Bank 3 into `Dq`, computes
      `p_2 = ⟨x_2, y_2⟩`, and superdense-encodes `(x_3a, (x_3b, p_2))` (`2 S_q` bits) into `Dq`.
    - Pass 4 (`y`, Bob): Bell-decodes `(x_3a, (x_3b, p_2))` and CNOTs `p_1 ⊕ p_2 ⊕ p_3 = IP_2(x, y)`
      into Bob's clean output qubit `acc`. -/
def tci_fourPassEprIP2Protocol (S_q : Nat) (hSq : 1 ≤ S_q) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) :
    TciFourPassQuantumIP2Protocol (6 * S_q - 1)
      (2 ^ S_q * 2 ^ S_q) (2 ^ S_q) (2 * (2 ^ S_q * (2 ^ S_q * 2 ^ S_q))) R :=
  let D := 2 ^ S_q
  let z0 := zeroIdx S_q
  let ψ0 : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 z0 z0 mb.1 b123.1 *
      tci_bellPairVec S_q invSqrt2 z0 z0 b23.1 a.1 *
      tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
      tci_ket1 (0 : Fin 2) ab.1
  let U1 : (Fin (6 * S_q - 1) → Bool) → Mat ((D * D) * D) ((D * D) * D) (ComplexPair R) :=
    fun x =>
      (tci_aliceSplitM D).liftMat
        (tci_superdenseGate S_q (encodeBits (tci_sub1a hSq x)) (encodeBits (tci_sub1b hSq x)))
  let V2 : (Fin (6 * S_q - 1) → Bool) →
      Mat (D * (2 * (D * (D * D)))) (D * (2 * (D * (D * D)))) (ComplexPair R) :=
    fun y =>
      matMul
        ((tci_bobSplitM D).liftMat
          (tci_superdenseGate S_q (encodeBits (tci_sub2a hSq y)) (encodeBits (tci_sub2b hSq y))))
        (matMul
          ((tci_bobSplitMB2 D).liftMat (tci_swapMat D))
          ((tci_bobSplitMB1 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2))))
  let p2Fn : (Fin (6 * S_q - 1) → Bool) → Fin (D * D) → Bool := fun x a23 =>
    let a2 := (splitIdx a23).1
    let a3 := (splitIdx a23).2
    xor (tci_ip2 (tci_sub2a hSq x) (decodeBits a3))
        (tci_ip2 (tci_sub2b hSq x) (decodeBits a2))
  let U3 : (Fin (6 * S_q - 1) → Bool) → Mat ((D * D) * D) ((D * D) * D) (ComplexPair R) :=
    fun x =>
      matMul
        ((tci_aliceSplitM D).ctrlLiftMat (fun a23 =>
          tci_superdenseGate S_q (encodeBits (tci_sub3a hSq x))
            (tci_pack3bP2 hSq (tci_sub3b hSq x) (p2Fn x a23))))
        (matMul
          ((tci_aliceSplitMA3 D).liftMat (tci_swapMat D))
          ((tci_aliceSplitMA2 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2))))
  let outBitFn : (Fin (6 * S_q - 1) → Bool) → Fin (D * (D * (D * D))) → Bool := fun y mb123 =>
    let m := (splitIdx mb123).1
    let b123 := splitIdx (splitIdx mb123).2
    let b23 := splitIdx b123.2
    let b1 := b123.1; let b2 := b23.1; let b3 := b23.2
    let p1 := xor (tci_ip2 (decodeBits b2) (tci_sub1a hSq y))
                  (tci_ip2 (decodeBits b1) (tci_sub1b hSq y))
    let p2 := decodeBits b3 (Fin.cast (by omega : (S_q - 1) + 1 = S_q) (Fin.last (S_q - 1)))
    let x3b_dec : Fin (S_q - 1) → Bool := fun i =>
      decodeBits b3 (Fin.cast (by omega : (S_q - 1) + 1 = S_q) i.castSucc)
    let p3 := xor (tci_ip2 (decodeBits m) (tci_sub3a hSq y))
                  (tci_ip2 x3b_dec (tci_sub3b hSq y))
    xor (xor p1 p2) p3
  let V4 : (Fin (6 * S_q - 1) → Bool) →
      Mat (D * (2 * (D * (D * D)))) (D * (2 * (D * (D * D)))) (ComplexPair R) :=
    fun y =>
      matMul
        ((tci_bobSplitAcc D).ctrlLiftMat (fun mb123 => tci_bitFlip2 (outBitFn y mb123)))
        ((tci_bobSplitMB3 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2)))
  { ψ0 := ψ0
    U1 := U1
    V2 := V2
    U3 := U3
    V4 := V4
    U1_unitary := fun _ =>
      (tci_aliceSplitM D).liftMat_unitary (tci_superdenseGate_unitary S_q _ _)
    V2_unitary := fun _ =>
      isUnitaryMat_mul
        ((tci_bobSplitM D).liftMat_unitary (tci_superdenseGate_unitary S_q _ _))
        (isUnitaryMat_mul
          ((tci_bobSplitMB2 D).liftMat_unitary (tci_swapMat_unitary D))
          ((tci_bobSplitMB1 D).liftMat_unitary
            (isUnitaryMat_cAdjoint (tci_bellMat_unitary S_q invSqrt2 hSqrt2))))
    U3_unitary := fun _ =>
      isUnitaryMat_mul
        ((tci_aliceSplitM D).ctrlLiftMat_unitary _ (fun _ => tci_superdenseGate_unitary S_q _ _))
        (isUnitaryMat_mul
          ((tci_aliceSplitMA3 D).liftMat_unitary (tci_swapMat_unitary D))
          ((tci_aliceSplitMA2 D).liftMat_unitary
            (isUnitaryMat_cAdjoint (tci_bellMat_unitary S_q invSqrt2 hSqrt2))))
    V4_unitary := fun _ =>
      isUnitaryMat_mul
        ((tci_bobSplitAcc D).ctrlLiftMat_unitary _ (fun _ => tci_bitFlip2_unitary _))
        ((tci_bobSplitMB3 D).liftMat_unitary
          (isUnitaryMat_cAdjoint (tci_bellMat_unitary S_q invSqrt2 hSqrt2)))
    isAcc := fun mb => decide ((splitIdx (splitIdx mb).2).1 = (1 : Fin 2)) }

/-- **Zero-Error Correctness of `N = 6 * S_q - 1` Entanglement-Assisted 4-Pass `IP_2`
    (`tci_four_pass_epr_ip2_6Sq_minus_1_exact`)**:
    Over any `CommRingOps R` with `invSqrt2^2 + invSqrt2^2 = 1`, for every `1 ≤ S_q`,
    `tci_fourPassEprIP2Protocol S_q hSq invSqrt2 hSqrt2` has unit initial norm (`‖ψ0‖^2 = 1`)
    and computes `IP_2(x, y)` on `N = 6 * S_q - 1` bits with zero error
    (`errNormSq x y = 0` for all `x, y`). -/
theorem tci_four_pass_epr_ip2_6Sq_minus_1_exact (S_q : Nat) (hSq : 1 ≤ S_q) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) :
    let P := tci_fourPassEprIP2Protocol S_q hSq invSqrt2 hSqrt2
    cNormSq P.ψ0 = 1 ∧
    ∀ x y : Fin (6 * S_q - 1) → Bool, P.errNormSq x y = 0 := by
  intro P
  let D := 2 ^ S_q
  let z0 := zeroIdx S_q
  let s := ringPow invSqrt2 S_q
  have hDs2 : natCast D * (s * s) = 1 := tci_pow2_mul_invSqrt2_sq S_q invSqrt2 hSqrt2
  -- Part 1: `cNormSq P.ψ0 = 1`
  have hNorm : cNormSq P.ψ0 = 1 := by
    unfold cNormSq
    rw [finSum_prod_encodePair]
    simp only [finSum_prod_encodePair]
    have hA2 : ∀ a2 : Fin D,
        finSum (fun a3 : Fin D => finSum (fun m : Fin D => finSum (fun acc : Fin 2 =>
          finSum (fun b1 : Fin D => finSum (fun b2 : Fin D => finSum (fun b3 : Fin D =>
            normSq (P.ψ0 (encodePair (encodePair (a2, a3),
              encodePair (m, encodePair (acc, encodePair (b1, encodePair (b2, b3))))))))))))) =
        (s * s) * ((natCast D * (s * s)) * (natCast D * (s * s))) := by
      intro a2
      have hA3 : ∀ a3 : Fin D,
          finSum (fun m : Fin D => finSum (fun acc : Fin 2 =>
            finSum (fun b1 : Fin D => finSum (fun b2 : Fin D => finSum (fun b3 : Fin D =>
              normSq (P.ψ0 (encodePair (encodePair (a2, a3),
                encodePair (m, encodePair (acc, encodePair (b1, encodePair (b2, b3)))))))))))) =
          (s * s) * (s * s) * (natCast D * (s * s)) := by
        intro a3
        have hM : ∀ m : Fin D,
            finSum (fun acc : Fin 2 =>
              finSum (fun b1 : Fin D => finSum (fun b2 : Fin D => finSum (fun b3 : Fin D =>
                normSq (P.ψ0 (encodePair (encodePair (a2, a3),
                  encodePair (m, encodePair (acc, encodePair (b1, encodePair (b2, b3))))))))))) =
            (s * s) * (s * s) * (s * s) := by
          intro m
          have hZeroN : normSq (0 : ComplexPair R) = 0 := by
            simp only [normSq, zero_re, zero_im]; poly_ring_r
          rw [finSum_eq_single (0 : Fin 2) (fun acc hne =>
            finSum_eq_zero (fun b1 => finSum_eq_zero (fun b2 => finSum_eq_zero (fun b3 => by
              dsimp only [P, tci_fourPassEprIP2Protocol, tci_ket1]
              simp only [splitIdx_encodePair, hne, ↓reduceIte, mul_zero, hZeroN]))))]
          rw [finSum_eq_single m (fun b1 hne =>
            finSum_eq_zero (fun b2 => finSum_eq_zero (fun b3 => by
              dsimp only [P, tci_fourPassEprIP2Protocol]
              simp only [splitIdx_encodePair, tci_bellPairVec_zero, Ne.symm hne, ↓reduceIte,
                zero_mul, hZeroN])))]
          rw [finSum_eq_single a2 (fun b2 hne =>
            finSum_eq_zero (fun b3 => by
              dsimp only [P, tci_fourPassEprIP2Protocol]
              simp only [splitIdx_encodePair, tci_bellPairVec_zero, hne, ↓reduceIte,
                mul_zero, zero_mul, hZeroN]))]
          rw [finSum_eq_single a3 (fun b3 hne => by
            dsimp only [P, tci_fourPassEprIP2Protocol]
            simp only [splitIdx_encodePair, tci_bellPairVec_zero, Ne.symm hne, ↓reduceIte,
              mul_zero, zero_mul, hZeroN])]
          dsimp only [P, tci_fourPassEprIP2Protocol, tci_ket1]
          simp only [splitIdx_encodePair, tci_bellPairVec_zero, ↓reduceIte, mul_one]
          rw [normSq_mul, normSq_mul, normSq_ofReal]
        rw [finSum_congr hM, finSum_const]; poly_ring_r
      rw [finSum_congr hA3, finSum_const]; poly_ring_r
    rw [finSum_congr hA2, finSum_const]
    calc natCast D * ((s * s) * ((natCast D * (s * s)) * (natCast D * (s * s))))
        = (natCast D * (s * s)) * (natCast D * (s * s)) * (natCast D * (s * s)) := by poly_ring_r
      _ = 1 := by rw [hDs2]; poly_ring_r
  refine ⟨hNorm, fun x y => ?_⟩
  -- Name the encoded block indices for `x` and `y`
  let x1a := encodeBits (tci_sub1a hSq x)
  let x1b := encodeBits (tci_sub1b hSq x)
  let y2a := encodeBits (tci_sub2a hSq y)
  let y2b := encodeBits (tci_sub2b hSq y)
  let x3a := encodeBits (tci_sub3a hSq x)
  let p2True := xor (tci_ip2 (tci_sub2a hSq x) (tci_sub2a hSq y))
                    (tci_ip2 (tci_sub2b hSq x) (tci_sub2b hSq y))
  let x3bFull := tci_pack3bP2 hSq (tci_sub3b hSq x) p2True
  let ans : Fin 2 := if tci_ip2 x y then 1 else 0
  -- Helper unpacking any global index into `(a2, a3, m, acc, b1, b2, b3)`
  -- Step 1: `P.stateAfterPass1 x`
  let ψ1 : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 x1a x1b mb.1 b123.1 *
      (tci_bellPairVec S_q invSqrt2 z0 z0 b23.1 a.1 *
       tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass1 : P.stateAfterPass1 x = ψ1 := by
    funext idx
    unfold TciFourPassQuantumIP2Protocol.stateAfterPass1
    rw [tci_cMatVec_liftAlice_slice]
    dsimp only [P, tci_fourPassEprIP2Protocol]
    rw [(tci_aliceSplitM D).cMatVec_liftMat]
    dsimp only [tci_aliceSplitM]
    simp only [splitIdx_encodePair]
    have hFactor :
        (fun k : Fin D =>
          (tci_bellPairVec S_q invSqrt2 z0 z0 k (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).1 *
            tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).1 (splitIdx (splitIdx idx).1).1 *
            tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx (splitIdx idx).1).2 (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).2 *
            tci_ket1 (0 : Fin 2) (splitIdx (splitIdx (splitIdx idx).2).2).1)) =
        (fun k : Fin D =>
          tci_bellPairVec S_q invSqrt2 z0 z0 k (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).1 *
          (tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).1 (splitIdx (splitIdx idx).1).1 *
           tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx (splitIdx idx).1).2 (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).2 *
           tci_ket1 (0 : Fin 2) (splitIdx (splitIdx (splitIdx idx).2).2).1)) := by
      funext k; poly_ring_r
    rw [hFactor, tci_cMatVec_scale_right]
    have hEnc := congrFun (tci_superdenseEncode_bellZero (R := R) S_q invSqrt2 x1a x1b
      (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).1) (splitIdx (splitIdx idx).2).1
    dsimp only [x1a, x1b] at hEnc
    rw [hEnc]
  -- Step 2: Apply `tci_liftBob (P.V2 y)` to `ψ1` in 3 sub-steps (`V2_dec`, `V2_swap`, `V2_enc`)
  let ψ2a : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    (tci_ket1 x1a mb.1 * tci_ket1 x1b b123.1) *
      (tci_bellPairVec S_q invSqrt2 z0 z0 b23.1 a.1 *
       tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass2a :
      cMatVec (tci_liftBob ((tci_bobSplitMB1 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2)))) ψ1 = ψ2a := by
    funext idx
    rw [tci_cMatVec_liftBob_slice, (tci_bobSplitMB1 D).cMatVec_liftMat]
    dsimp only [tci_bobSplitMB1, ψ1]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right]
    have hDec := congrFun (tci_bellDecode_bellPairVec S_q invSqrt2 hSqrt2 x1a x1b)
      (encodePair ((splitIdx (splitIdx idx).2).1, (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).1))
    simp only [splitIdx_encodePair] at hDec
    rw [hDec]
  let ψ2b : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 z0 z0 mb.1 a.1 *
      ((tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
       tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass2b :
      cMatVec (tci_liftBob ((tci_bobSplitMB2 D).liftMat (tci_swapMat D))) ψ2a = ψ2b := by
    funext idx
    rw [tci_cMatVec_liftBob_slice, (tci_bobSplitMB2 D).cMatVec_liftMat]
    dsimp only [tci_bobSplitMB2, ψ2a]
    simp only [splitIdx_encodePair]
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    have hFactor :
        (fun k : Fin (D * D) =>
          (tci_ket1 x1a (splitIdx k).1 * tci_ket1 x1b b123.1) *
            (tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx k).2 a.1 *
             tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
             tci_ket1 (0 : Fin 2) ab.1)) =
        (fun k : Fin (D * D) =>
          (tci_ket1 x1a (splitIdx k).1 * tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx k).2 a.1) *
          (tci_ket1 x1b b123.1 * tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 * tci_ket1 (0 : Fin 2) ab.1)) := by
      funext k; poly_ring_r
    rw [hFactor, tci_cMatVec_scale_right]
    rw [tci_swapMat_action (fun u v => tci_ket1 x1a u * tci_bellPairVec S_q invSqrt2 z0 z0 v a.1)]
    simp only [splitIdx_encodePair]; dsimp only [ψ2b]; poly_ring_r
  let ψ2 : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 y2a y2b mb.1 a.1 *
      ((tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
       tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass2 : cMatVec (tci_liftBob (P.V2 y)) ψ1 = ψ2 := by
    dsimp only [P, tci_fourPassEprIP2Protocol]
    rw [tci_liftBob_mul, tci_liftBob_mul, qco_cMatVec_mul, qco_cMatVec_mul, hPass2a, hPass2b]
    funext idx
    rw [tci_cMatVec_liftBob_slice, (tci_bobSplitM D).cMatVec_liftMat]
    dsimp only [tci_bobSplitM, ψ2b]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right]
    have hEnc := congrFun (tci_superdenseEncode_bellZero (R := R) S_q invSqrt2 y2a y2b
      (splitIdx (splitIdx idx).1).1) (splitIdx (splitIdx idx).2).1
    dsimp only [y2a, y2b] at hEnc
    rw [hEnc]
  -- Step 3: Apply `tci_liftAlice (P.U3 x)` to `ψ2` in 3 sub-steps (`U3_dec`, `U3_swap`, `U3_enc`)
  let ψ3a : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    (tci_ket1 y2a mb.1 * tci_ket1 y2b a.1) *
      ((tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
       tci_bellPairVec S_q invSqrt2 z0 z0 a.2 b23.2 *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass3a :
      cMatVec (tci_liftAlice ((tci_aliceSplitMA2 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2)))) ψ2 = ψ3a := by
    funext idx
    rw [tci_cMatVec_liftAlice_slice, (tci_aliceSplitMA2 D).cMatVec_liftMat]
    dsimp only [tci_aliceSplitMA2, ψ2]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right]
    have hDec := congrFun (tci_bellDecode_bellPairVec S_q invSqrt2 hSqrt2 y2a y2b)
      (encodePair ((splitIdx (splitIdx idx).2).1, (splitIdx (splitIdx idx).1).1))
    simp only [splitIdx_encodePair] at hDec
    rw [hDec]
  let ψ3b : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 z0 z0 mb.1 b23.2 *
      ((tci_ket1 y2b a.1 * tci_ket1 y2a a.2) *
       (tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass3b :
      cMatVec (tci_liftAlice ((tci_aliceSplitMA3 D).liftMat (tci_swapMat D))) ψ3a = ψ3b := by
    funext idx
    rw [tci_cMatVec_liftAlice_slice, (tci_aliceSplitMA3 D).cMatVec_liftMat]
    dsimp only [tci_aliceSplitMA3, ψ3a]
    simp only [splitIdx_encodePair]
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    have hFactor :
        (fun k : Fin (D * D) =>
          (tci_ket1 y2a (splitIdx k).1 * tci_ket1 y2b a.1) *
            ((tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
             tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx k).2 b23.2 *
             tci_ket1 (0 : Fin 2) ab.1)) =
        (fun k : Fin (D * D) =>
          (tci_ket1 y2a (splitIdx k).1 * tci_bellPairVec S_q invSqrt2 z0 z0 (splitIdx k).2 b23.2) *
          (tci_ket1 y2b a.1 * (tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) * tci_ket1 (0 : Fin 2) ab.1)) := by
      funext k; poly_ring_r
    rw [hFactor, tci_cMatVec_scale_right]
    rw [tci_swapMat_action (fun u v => tci_ket1 y2a u * tci_bellPairVec S_q invSqrt2 z0 z0 v b23.2)]
    simp only [splitIdx_encodePair]; dsimp only [ψ3b]; poly_ring_r
  let ψ3 : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_bellPairVec S_q invSqrt2 x3a x3bFull mb.1 b23.2 *
      ((tci_ket1 y2b a.1 * tci_ket1 y2a a.2) *
       (tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1) *
       tci_ket1 (0 : Fin 2) ab.1)
  have hPass3 : cMatVec (tci_liftAlice (P.U3 x)) ψ2 = ψ3 := by
    dsimp only [P, tci_fourPassEprIP2Protocol]
    rw [tci_liftAlice_mul, tci_liftAlice_mul, qco_cMatVec_mul, qco_cMatVec_mul, hPass3a, hPass3b]
    funext idx
    rw [tci_cMatVec_liftAlice_slice, (tci_aliceSplitM D).cMatVec_ctrlLiftMat]
    dsimp only [tci_aliceSplitM, ψ3b]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right]
    let a := splitIdx (splitIdx idx).1
    let b23 := splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2
    have hEnc := congrFun
      (tci_superdenseEncode_bellZero (R := R) S_q invSqrt2 x3a
        (tci_pack3bP2 hSq (tci_sub3b hSq x)
          (xor (tci_ip2 (tci_sub2a hSq x) (decodeBits a.2))
               (tci_ip2 (tci_sub2b hSq x) (decodeBits a.1)))) b23.2)
      (splitIdx (splitIdx idx).2).1
    dsimp only [x3a] at hEnc
    rw [hEnc]
    by_cases ha1 : a.1 = y2b
    · by_cases ha2 : a.2 = y2a
      · dsimp only [ψ3, a] at ha1 ha2 ⊢
        rw [ha1, ha2]
        dsimp only [x3bFull, p2True, y2a, y2b]
        simp only [decodeBits_encodeBits]
        rfl
      · dsimp only [ψ3, tci_ket1, a] at ha2 ⊢
        rw [tci_ite_neg ha2]; poly_ring_r
    · dsimp only [ψ3, tci_ket1, a] at ha1 ⊢
      rw [tci_ite_neg ha1]; poly_ring_r
  -- Step 4: Apply `tci_liftBob (P.V4 y)` to `ψ3` in 2 sub-steps (`V4_dec`, `V4_cnot`)
  let ψ4a : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_ket1 (0 : Fin 2) ab.1 *
      ((tci_ket1 y2b a.1 * tci_ket1 y2a a.2) *
       (tci_ket1 x3a mb.1 * tci_ket1 x3bFull b23.2) *
       (tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1))
  have hPass4a :
      cMatVec (tci_liftBob ((tci_bobSplitMB3 D).liftMat (cAdjoint (tci_bellMat S_q invSqrt2)))) ψ3 = ψ4a := by
    funext idx
    rw [tci_cMatVec_liftBob_slice, (tci_bobSplitMB3 D).cMatVec_liftMat]
    dsimp only [tci_bobSplitMB3, ψ3]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right]
    have hDec := congrFun (tci_bellDecode_bellPairVec S_q invSqrt2 hSqrt2 x3a x3bFull)
      (encodePair ((splitIdx (splitIdx idx).2).1,
        (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).2))
    simp only [splitIdx_encodePair] at hDec
    rw [hDec]; dsimp only [ψ4a]; poly_ring_r
  let ψFinal : Fin ((D * D) * (D * (2 * (D * (D * D))))) → ComplexPair R := fun idx =>
    let a := splitIdx (splitIdx idx).1
    let mb := splitIdx (splitIdx idx).2
    let ab := splitIdx mb.2
    let b123 := splitIdx ab.2
    let b23 := splitIdx b123.2
    tci_ket1 ans ab.1 *
      ((tci_ket1 y2b a.1 * tci_ket1 y2a a.2) *
       (tci_ket1 x3a mb.1 * tci_ket1 x3bFull b23.2) *
       (tci_ket1 x1a b23.1 * tci_ket1 x1b b123.1))
  have hFinal : P.finalState x y = ψFinal := by
    unfold TciFourPassQuantumIP2Protocol.finalState TciFourPassQuantumIP2Protocol.passes234
    rw [qco_cMatVec_mul, qco_cMatVec_mul, hPass1, hPass2, hPass3]
    dsimp only [P, tci_fourPassEprIP2Protocol]
    rw [tci_liftBob_mul, qco_cMatVec_mul, hPass4a]
    funext idx
    rw [tci_cMatVec_liftBob_slice, (tci_bobSplitAcc D).cMatVec_ctrlLiftMat]
    dsimp only [tci_bobSplitAcc, ψ4a]
    simp only [splitIdx_encodePair]
    rw [tci_cMatVec_scale_right, tci_bitFlip2_ket1_zero]
    let m0 := (splitIdx (splitIdx idx).2).1
    let b10 := (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).1
    let b20 := (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).1
    let b30 := (splitIdx (splitIdx (splitIdx (splitIdx (splitIdx idx).2).2).2).2).2
    by_cases hm : m0 = x3a
    · by_cases hb3 : b30 = x3bFull
      · by_cases hb2 : b20 = x1a
        · by_cases hb1 : b10 = x1b
          · dsimp only [ψFinal, ans]
            have hBitEq :
                xor (xor (xor (tci_ip2 (decodeBits b20) (tci_sub1a hSq y))
                              (tci_ip2 (decodeBits b10) (tci_sub1b hSq y)))
                         (decodeBits b30 (Fin.cast (by omega : (S_q - 1) + 1 = S_q) (Fin.last (S_q - 1)))))
                    (xor (tci_ip2 (decodeBits m0) (tci_sub3a hSq y))
                         (tci_ip2 (fun i : Fin (S_q - 1) =>
                           decodeBits b30 (Fin.cast (by omega : (S_q - 1) + 1 = S_q) i.castSucc))
                           (tci_sub3b hSq y))) =
                tci_ip2 x y := by
              rw [hm, hb3, hb2, hb1]
              dsimp only [x1a, x1b, x3a, x3bFull, p2True]
              rw [decodeBits_encodeBits, decodeBits_encodeBits, decodeBits_encodeBits,
                  tci_unpack3bP2_last, tci_unpack3bP2_prefix,
                  tci_ip2_six_block_decomp hSq x y]
            dsimp only [b20, b10, b30, m0] at hBitEq
            rw [hBitEq]
          · dsimp only [ψFinal, tci_ket1, b10] at hb1 ⊢
            rw [tci_ite_neg hb1]; poly_ring_r
        · dsimp only [ψFinal, tci_ket1, b20] at hb2 ⊢
          rw [tci_ite_neg hb2]; poly_ring_r
      · dsimp only [ψFinal, tci_ket1, b30] at hb3 ⊢
        rw [tci_ite_neg hb3]; poly_ring_r
    · dsimp only [ψFinal, tci_ket1, m0] at hm ⊢
      rw [tci_ite_neg hm]; poly_ring_r
  -- Evaluate `P.errNormSq x y = 0`
  unfold TciFourPassQuantumIP2Protocol.errNormSq
  rw [hFinal]
  refine finSum_eq_zero (fun idx => ?_)
  have hIsAcc : P.isAcc (splitIdx idx).2 =
      decide ((splitIdx (splitIdx (splitIdx idx).2).2).1 = (1 : Fin 2)) := rfl
  rw [hIsAcc]
  have hDecBool : ∀ b : Bool, decide ((if b then (1 : Fin 2) else 0) = (1 : Fin 2)) = b := by
    decide
  by_cases hAcc : (splitIdx (splitIdx (splitIdx idx).2).2).1 = ans
  · have hMatch : decide ((splitIdx (splitIdx (splitIdx idx).2).2).1 = (1 : Fin 2)) = tci_ip2 x y := by
      rw [hAcc]; exact hDecBool (tci_ip2 x y)
    rw [hMatch, bne_self_eq_false]
    rfl
  · have hΨ0 : ψFinal idx = 0 := by
      dsimp only [ψFinal, tci_ket1]
      rw [tci_ite_neg hAcc, zero_mul]
    have hZeroN : normSq (0 : ComplexPair R) = 0 := by
      simp only [normSq, zero_re, zero_im]; poly_ring_r
    rw [hΨ0, hZeroN]
    split <;> rfl

end SlotSplitAndBellAlgebra

section ExponentSixSharpness

variable {R : Type} [LinearOrderedCommRing R]

/-- **Sharpness of Exponent `6 * S_q` in 4-Pass Entanglement-Assisted Quantum `IP_2`
    (`tci_four_pass_epr_ip2_exponent_6_tight`)**:
    Over any `LinearOrderedCommRing R` with `invSqrt2^2 + invSqrt2^2 = 1`, for every `1 ≤ S_q`
    and active quantum memory dimension `Dq = 2^{S_q}`:
      1. **Upper bound (`N = 6 * S_q - 1`)**: There exists an explicit 4-pass unitary EPR-assisted
         protocol solving `IP_2` on `N = 6 * S_q - 1` bits with unit norm (`‖ψ0‖^2 = 1 > 0`) and
         zero error (`errNormSq x y = 0` for all `x, y`).
      2. **Impossibility (`N ≥ 6 * S_q + 1`)**: For every `N ≥ 6 * S_q + 1` and arbitrary unbounded
         prior entanglement dimensions `dA, dB`, NO 4-pass unitary EPR-assisted protocol with
         `0 < ‖ψ0‖^2` can achieve zero error on `N`-bit `IP_2`. -/
theorem tci_four_pass_epr_ip2_exponent_6_tight
    (S_q : Nat) (hSq : 1 ≤ S_q) (invSqrt2 : R)
    (hSqrt2 : invSqrt2 * invSqrt2 + invSqrt2 * invSqrt2 = 1) :
    (∃ (dA dB : Nat) (P : TciFourPassQuantumIP2Protocol (6 * S_q - 1) dA (2 ^ S_q) dB R),
      cNormSq P.ψ0 = 1 ∧ 0 < cNormSq P.ψ0 ∧
      ∀ x y : Fin (6 * S_q - 1) → Bool, P.errNormSq x y = 0) ∧
    (∀ (N dA dB : Nat), 6 * S_q + 1 ≤ N →
      ∀ (P : TciFourPassQuantumIP2Protocol N dA (2 ^ S_q) dB R),
        0 < cNormSq P.ψ0 →
        ¬ (∀ x y : Fin N → Bool, P.errNormSq x y = 0)) := by
  refine ⟨?_, ?_⟩
  · let P := tci_fourPassEprIP2Protocol S_q hSq invSqrt2 hSqrt2
    have hExact := tci_four_pass_epr_ip2_6Sq_minus_1_exact S_q hSq invSqrt2 hSqrt2
    refine ⟨2 ^ S_q * 2 ^ S_q, 2 * (2 ^ S_q * (2 ^ S_q * 2 ^ S_q)), P, hExact.1, ?_, hExact.2⟩
    rw [hExact.1]; exact zero_lt_one
  · intro N dA dB hN P hψ0 hZeroErr
    have h1m2 : le (0 : R) (1 - natCast 2 * 0) := by
      rw [mul_zero, sub_zero]; exact Or.inl zero_lt_one
    have hErr : ∀ x y : Fin N → Bool, le (P.errNormSq x y) (0 * cNormSq P.ψ0) := fun x y => by
      rw [hZeroErr x y, zero_mul]; exact le_refl 0
    have hLe := (tci_four_pass_quantum_ip2_space_lower_bound P hψ0 0 h1m2 hErr).2.2 rfl
    omega

/-- Concrete `DyadicQ = Z[1/sqrt(2)]` realization of `tci_four_pass_epr_ip2_exponent_6_tight`:
    `6 * S_q - 1` is achievable with zero error while `6 * S_q + 1` is impossible for every `1 ≤ S_q`. -/
theorem tci_four_pass_epr_ip2_exponent_6_tight_dyadicQ (S_q : Nat) (hSq : 1 ≤ S_q) :
    (∃ (dA dB : Nat) (P : TciFourPassQuantumIP2Protocol (6 * S_q - 1) dA (2 ^ S_q) dB DyadicQ),
      cNormSq P.ψ0 = 1 ∧ 0 < cNormSq P.ψ0 ∧
      ∀ x y : Fin (6 * S_q - 1) → Bool, P.errNormSq x y = 0) ∧
    (∀ (N dA dB : Nat), 6 * S_q + 1 ≤ N →
      ∀ (P : TciFourPassQuantumIP2Protocol N dA (2 ^ S_q) dB DyadicQ),
        0 < cNormSq P.ψ0 →
        ¬ (∀ x y : Fin N → Bool, P.errNormSq x y = 0)) :=
  tci_four_pass_epr_ip2_exponent_6_tight S_q hSq DyadicQ.invSqrt2 (by decide)

end ExponentSixSharpness

end StepC1bTightFourPassEprIP2

/-! #### Step C2: Arbitrary Irreversible 4-Pass CPTP Bilinear Rank Lower Bound (Zero Clean-Uncomputation Assumption) -/

section StepC2IrreversibleCPTP

variable {R : Type} [LinearOrderedCommRing R]

/-- Arbitrary irreversible / noisy / measuring 4-pass CPTP streaming machine with Liouville
    state-space dimension `L` (`L = 4^{S_q}` for an `S_q`-qubit quantum memory):
    - Pass 1 (`x`): produces Liouville vector `u1 x : Fin L → R`;
    - Pass 2 (`y`): applies linear Liouville transfer matrix `T2 y : Mat L L R`;
    - Pass 3 (`x`): applies linear Liouville transfer matrix `T3 x : Mat L L R`;
    - Pass 4 (`y`): applies final measurement functional `w4 y : Fin L → R` (combining Pass 4
      channel and final POVM effect), yielding acceptance probability `acceptProb x y`. -/
structure TciFourPassCPTPMachine (N L : Nat) (R : Type) [CommRingOps R] where
  u1 : (Fin N → Bool) → Fin L → R
  T2 : (Fin N → Bool) → Mat L L R
  T3 : (Fin N → Bool) → Mat L L R
  w4 : (Fin N → Bool) → Fin L → R

/-- Exact acceptance probability `P(x, y) = w4(y)^T · T3(x) · T2(y) · u1(x)`. -/
def TciFourPassCPTPMachine.acceptProb {N L : Nat} {R : Type} [CommRingOps R]
    (M : TciFourPassCPTPMachine N L R) (x y : Fin N → Bool) : R :=
  finSum (fun c : Fin L => M.w4 y c *
    finSum (fun b : Fin L => M.T3 x c b *
      finSum (fun a : Fin L => M.T2 y b a * M.u1 x a)))

/-- Sign matrix `M_{x, y} = 2 P(x, y) - 1` of a 4-pass CPTP streaming machine. -/
def TciFourPassCPTPMachine.signMat {N L : Nat} {R : Type} [CommRingOps R]
    (M : TciFourPassCPTPMachine N L R) : Mat (2 ^ N) (2 ^ N) R :=
  fun x y => natCast 2 * M.acceptProb (decodeBits x) (decodeBits y) - 1

/-- **Explicit Rank-`(L^3 + 1)` Bilinear Factorization (`tci_fourPassCPTP_sign_factor`)**:
    For any 4-pass CPTP streaming machine of Liouville dimension `L`, the sign matrix
    `M_{x, y} = 2 P(x, y) - 1` factors identically as `M = A · B^T` with inner dimension
    `L * (L * L) + 1 = L^3 + 1` -/
theorem tci_fourPassCPTP_sign_factor {N L : Nat} (M : TciFourPassCPTPMachine N L R) :
    ∃ (A B : Mat (2 ^ N) (L * (L * L) + 1) R),
      M.signMat = matMul A (transpose B) := by
  let A : Mat (2 ^ N) (L * (L * L) + 1) R := fun x γ =>
    if h : γ.val < L * (L * L) then
      let a := (splitIdx (⟨γ.val, h⟩ : Fin (L * (L * L)))).1
      let bc := splitIdx (splitIdx (⟨γ.val, h⟩ : Fin (L * (L * L)))).2
      natCast 2 * (M.u1 (decodeBits x) a * M.T3 (decodeBits x) bc.2 bc.1)
    else -1
  let B : Mat (2 ^ N) (L * (L * L) + 1) R := fun y γ =>
    if h : γ.val < L * (L * L) then
      let a := (splitIdx (⟨γ.val, h⟩ : Fin (L * (L * L)))).1
      let bc := splitIdx (splitIdx (⟨γ.val, h⟩ : Fin (L * (L * L)))).2
      M.T2 (decodeBits y) bc.1 a * M.w4 (decodeBits y) bc.2
    else 1
  refine ⟨A, B, ?_⟩
  funext x y
  simp only [matMul, transpose, finSum, A, B]
  have hlast_not : ¬ ((Fin.last (L * (L * L))).val < L * (L * L)) := Nat.lt_irrefl _
  simp only [hlast_not, ↓reduceDIte, mul_one]
  have hpre : finSum (fun γ : Fin (L * (L * L)) =>
      (if h : γ.castSucc.val < L * (L * L) then
        natCast 2 * (M.u1 (decodeBits x) (splitIdx ⟨γ.castSucc.val, h⟩).1 *
          M.T3 (decodeBits x) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).2
            (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).1)
      else -1) *
      (if h : γ.castSucc.val < L * (L * L) then
        M.T2 (decodeBits y) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).1
            (splitIdx ⟨γ.castSucc.val, h⟩).1 *
          M.w4 (decodeBits y) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).2
      else 1)) =
      natCast 2 * M.acceptProb (decodeBits x) (decodeBits y) := by
    have hcongr : ∀ γ : Fin (L * (L * L)),
        (if h : γ.castSucc.val < L * (L * L) then
          natCast 2 * (M.u1 (decodeBits x) (splitIdx ⟨γ.castSucc.val, h⟩).1 *
            M.T3 (decodeBits x) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).2
              (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).1)
        else -1) *
        (if h : γ.castSucc.val < L * (L * L) then
          M.T2 (decodeBits y) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).1
              (splitIdx ⟨γ.castSucc.val, h⟩).1 *
            M.w4 (decodeBits y) (splitIdx (splitIdx ⟨γ.castSucc.val, h⟩).2).2
        else 1) =
        natCast 2 * ((M.u1 (decodeBits x) (splitIdx γ).1 *
            M.T3 (decodeBits x) (splitIdx (splitIdx γ).2).2 (splitIdx (splitIdx γ).2).1) *
          (M.T2 (decodeBits y) (splitIdx (splitIdx γ).2).1 (splitIdx γ).1 *
            M.w4 (decodeBits y) (splitIdx (splitIdx γ).2).2)) := by
      intro γ
      simp only [Fin.val_castSucc, γ.isLt, ↓reduceDIte]
      have hη : (⟨γ.val, γ.isLt⟩ : Fin (L * (L * L))) = γ := Fin.eta γ γ.isLt
      rw [hη]; poly_ring_r
    rw [finSum_congr hcongr, finSum_mul_left]
    congr 1
    rw [finSum_prod_encodePair]
    simp only [finSum_prod_encodePair, splitIdx_encodePair]
    unfold TciFourPassCPTPMachine.acceptProb
    calc finSum (fun a : Fin L => finSum (fun b : Fin L => finSum (fun c : Fin L =>
            (M.u1 (decodeBits x) a * M.T3 (decodeBits x) c b) *
            (M.T2 (decodeBits y) b a * M.w4 (decodeBits y) c))))
        = finSum (fun b : Fin L => finSum (fun a : Fin L => finSum (fun c : Fin L =>
            (M.u1 (decodeBits x) a * M.T3 (decodeBits x) c b) *
            (M.T2 (decodeBits y) b a * M.w4 (decodeBits y) c)))) := finSum_comm _
      _ = finSum (fun b : Fin L => finSum (fun c : Fin L => finSum (fun a : Fin L =>
            (M.u1 (decodeBits x) a * M.T3 (decodeBits x) c b) *
            (M.T2 (decodeBits y) b a * M.w4 (decodeBits y) c)))) :=
          finSum_congr (fun b => finSum_comm _)
      _ = finSum (fun c : Fin L => finSum (fun b : Fin L => finSum (fun a : Fin L =>
            M.w4 (decodeBits y) c * (M.T3 (decodeBits x) c b *
              (M.T2 (decodeBits y) b a * M.u1 (decodeBits x) a))))) := by
          rw [finSum_comm]
          exact finSum_congr (fun c => finSum_congr (fun b => finSum_congr (fun a => by poly_ring_r)))
      _ = _ := finSum_congr (fun c => by
          rw [finSum_congr (fun b => finSum_mul_left _ _), finSum_mul_left]
          congr 1
          exact finSum_congr (fun b => finSum_mul_left _ _))
  rw [hpre]
  unfold TciFourPassCPTPMachine.signMat
  rw [sub_eq_add_neg]

/-- **Constructive Fraction-Free Gram–Schmidt Orthogonalization (`tci_fraction_free_gram_schmidt`)**:
    Over any `[LinearOrderedCommRing R]` (zero division, zero `Decidable` on `R`, zero
    `Classical.choice`), for any `A, B : Mat n r R`, there exist a strictly positive scalar
    `0 < c` and matrices `A', B' : Mat n r R` such that:
    1. All columns of `A'` are **pairwise orthogonal**: `∀ i ≠ j, ∑_x A'_{x,i} A'_{x,j} = 0`;
    2. `A' · (B')^T = c • (A · B^T)` identically -/
theorem tci_fraction_free_gram_schmidt {n : Nat} :
    ∀ (r : Nat) (A B : Mat n r R),
      ∃ (c : R) (A' B' : Mat n r R),
        0 < c ∧
        (∀ i j : Fin r, i ≠ j → finSum (fun x : Fin n => A' x i * A' x j) = 0) ∧
        matMul A' (transpose B') = matScale c (matMul A (transpose B))
  | 0, A, B => by
      refine ⟨1, A, B, zero_lt_one, fun i => Fin.elim0 i, ?_⟩
      rw [matScale_one_bp]
  | r + 1, A, B => by
      let A0 : Mat n r R := fun x i => A x i.castSucc
      let B0 : Mat n r R := fun y i => B y i.castSucc
      let a_last : Fin n → R := fun x => A x (Fin.last r)
      let b_last : Fin n → R := fun y => B y (Fin.last r)
      obtain ⟨c0, A0', B0', hc0, horth0, hfac0⟩ := tci_fraction_free_gram_schmidt r A0 B0
      -- Inner induction on `k ≤ r`: orthogonalize `a_last` against columns `0..k-1` of `A0'` one at a time
      have hinner : ∀ (k : Nat) (hk : k ≤ r),
          ∃ (p : R) (a_k : Fin n → R) (B_k : Mat n r R),
            0 < p ∧
            (∀ j : Fin r, j.val < k → finSum (fun x : Fin n => A0' x j * a_k x) = 0) ∧
            matAdd (matMul A0' (transpose B_k)) (outerKet a_k b_last) =
              matScale p (matAdd (matMul A0' (transpose B0')) (matScale c0 (outerKet a_last b_last))) := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨1, fun x => c0 * a_last x, B0', zero_lt_one, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
            rw [matScale_one_bp]
            funext x y; simp only [matAdd, outerKet, matScale]; poly_ring_r
        | succ k ih =>
            intro hk1
            obtain ⟨p, a_k, B_k, hp, horth_k, hfac_k⟩ := ih (Nat.le_of_succ_le hk1)
            let jk : Fin r := ⟨k, hk1⟩
            let d_k : R := finSum (fun x : Fin n => A0' x jk * A0' x jk)
            have hd_nn : le 0 d_k := by
              have hle := finSum_le_bp (f := fun _ : Fin n => (0 : R)) (fun x => mul_self_nonneg (A0' x jk))
              rwa [finSum_zero] at hle
            rcases hd_nn with hd_pos | hd_zero
            · -- `d_k > 0`: project out column `jk` fraction-free
              let α : R := finSum (fun x : Fin n => A0' x jk * a_k x)
              let a_next : Fin n → R := fun x => d_k * a_k x - α * A0' x jk
              let B_next : Mat n r R := fun y j =>
                d_k * B_k y j + if j = jk then α * b_last y else 0
              refine ⟨d_k * p, a_next, B_next, mul_pos hd_pos hp, fun j hj => ?_, ?_⟩
              · by_cases hjk : j = jk
                · subst hjk
                  dsimp only [a_next]
                  rw [finSum_congr (fun x => mul_sub _ _ _), finSum_sub,
                      finSum_congr (fun x => mul_left_comm _ _ _), finSum_mul_left,
                      finSum_congr (fun x => mul_left_comm _ _ _), finSum_mul_left]
                  change d_k * α - α * d_k = 0
                  poly_ring_r
                · have hjlt : j.val < k := by
                    have hne : j.val ≠ k := fun hv => hjk (Fin.ext hv)
                    omega
                  dsimp only [a_next]
                  rw [finSum_congr (fun x => mul_sub _ _ _), finSum_sub,
                      finSum_congr (fun x => mul_left_comm _ _ _), finSum_mul_left,
                      finSum_congr (fun x => mul_left_comm _ _ _), finSum_mul_left,
                      horth_k j hjlt, horth0 j jk hjk, mul_zero, mul_zero, sub_self]
              · funext x y
                have hBk : matMul A0' (transpose B_next) x y =
                    d_k * matMul A0' (transpose B_k) x y + α * A0' x jk * b_last y := by
                  simp only [matMul, transpose, B_next]
                  rw [finSum_congr (fun j => left_distrib _ _ _), finSum_add,
                      finSum_congr (fun j => mul_left_comm _ _ _), finSum_mul_left]
                  congr 1
                  rw [finSum_eq_single jk (fun j hne => by simp only [hne, ↓reduceIte, mul_zero])]
                  simp only [↓reduceIte]; poly_ring_r
                have hfac_xy := congrFun (congrFun hfac_k x) y
                simp only [matAdd, outerKet, matScale] at hfac_xy ⊢
                rw [hBk]
                dsimp only [a_next]
                calc d_k * matMul A0' (transpose B_k) x y + α * A0' x jk * b_last y +
                      (d_k * a_k x - α * A0' x jk) * b_last y
                    = d_k * (matMul A0' (transpose B_k) x y + a_k x * b_last y) := by poly_ring_r
                  _ = d_k * (p * (matMul A0' (transpose B0') x y + c0 * (a_last x * b_last y))) := by
                      rw [hfac_xy]
                  _ = (d_k * p) * (matMul A0' (transpose B0') x y + c0 * (a_last x * b_last y)) := by
                      poly_ring_r
            · -- `d_k = 0`: column `jk` is identically zero, so `a_k` is already orthogonal to it
              have hcol0 : ∀ x : Fin n, A0' x jk = 0 := by
                have hsum0 : finSum (fun x : Fin n => A0' x jk * A0' x jk) = 0 := hd_zero.symm
                have haux : ∀ {m : Nat} (f : Fin m → R),
                    finSum (fun i : Fin m => f i * f i) = 0 → ∀ i : Fin m, f i = 0 := by
                  intro m
                  induction m with
                  | zero => intro _ _ i; exact Fin.elim0 i
                  | succ m ihm =>
                      intro f hf
                      simp only [finSum] at hf
                      have hpre_nn : le 0 (finSum (fun i : Fin m => f i.castSucc * f i.castSucc)) := by
                        have hle := finSum_le_bp (f := fun _ : Fin m => (0 : R)) (fun i => mul_self_nonneg (f i.castSucc))
                        rwa [finSum_zero] at hle
                      have hlast_nn : le 0 (f (Fin.last m) * f (Fin.last m)) := mul_self_nonneg _
                      have hpre0 : finSum (fun i : Fin m => f i.castSucc * f i.castSucc) = 0 := by
                        rcases hpre_nn with hpos | hz
                        · exfalso
                          have htot : 0 < finSum (fun i : Fin m => f i.castSucc * f i.castSucc) +
                              f (Fin.last m) * f (Fin.last m) := by
                            rw [add_comm]; exact add_pos_of_nonneg_of_pos hlast_nn hpos
                          rw [hf] at htot; exact lt_irrefl 0 htot
                        · exact hz.symm
                      have hlast0 : f (Fin.last m) = 0 := by
                        rw [hpre0, zero_add] at hf
                        exact (LinearOrderedCommRing.mul_eq_zero hf).elim id id
                      intro i
                      exact Fin.lastCases hlast0 (ihm (fun j => f j.castSucc) hpre0) i
                exact haux (fun x => A0' x jk) hsum0
              refine ⟨p, a_k, B_k, hp, fun j hj => ?_, hfac_k⟩
              by_cases hjk : j = jk
              · subst hjk; exact finSum_eq_zero (fun x => by rw [hcol0 x, zero_mul])
              · exact horth_k j (by have hne : j.val ≠ k := fun hv => hjk (Fin.ext hv); omega)
      obtain ⟨p, a_orth, B_orth, hp, horth_last, hfac_last⟩ := hinner r (Nat.le_refl r)
      let A' : Mat n (r + 1) R := fun x i => htSnoc (a_orth x) (fun j => A0' x j) i
      let B' : Mat n (r + 1) R := fun y i => htSnoc (b_last y) (fun j => B_orth y j) i
      refine ⟨p * c0, A', B', mul_pos hp hc0, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · refine Fin.lastCases (fun hij => absurd rfl hij) (fun j0 _ => ?_) j
          have hcongr : ∀ x : Fin n, A' x (Fin.last r) * A' x j0.castSucc = A0' x j0 * a_orth x := by
            intro x; simp only [A', htSnoc_last, htSnoc_castSucc]; exact mul_comm _ _
          rw [finSum_congr hcongr]
          exact horth_last j0 j0.isLt
        · refine Fin.lastCases (fun _ => ?_) (fun j0 hij => ?_) j
          · have hcongr : ∀ x : Fin n, A' x i0.castSucc * A' x (Fin.last r) = A0' x i0 * a_orth x := by
              intro x; simp only [A', htSnoc_castSucc, htSnoc_last]
            rw [finSum_congr hcongr]
            exact horth_last i0 i0.isLt
          · have hne0 : i0 ≠ j0 := fun h => hij (congrArg Fin.castSucc h)
            have hcongr : ∀ x : Fin n, A' x i0.castSucc * A' x j0.castSucc = A0' x i0 * A0' x j0 := by
              intro x; simp only [A', htSnoc_castSucc]
            rw [finSum_congr hcongr]
            exact horth0 i0 j0 hne0
      · funext x y
        have hLHS : matMul A' (transpose B') x y =
            matAdd (matMul A0' (transpose B_orth)) (outerKet a_orth b_last) x y := by
          simp only [matMul, transpose, finSum, A', B', htSnoc_castSucc, htSnoc_last, matAdd, outerKet]
        have hRHS : matScale (p * c0) (matMul A (transpose B)) x y =
            matScale p (matAdd (matMul A0' (transpose B0')) (matScale c0 (outerKet a_last b_last))) x y := by
          have h0xy := congrFun (congrFun hfac0 x) y
          simp only [matScale, matMul, transpose, finSum, matAdd, outerKet] at h0xy ⊢
          rw [h0xy]
          dsimp only [A0, B0, a_last, b_last]
          poly_ring_r
        rw [hLHS, hRHS]
        exact congrFun (congrFun hfac_last x) y

/-- **Pairwise-Orthogonal Bilinear Rank Bound for `IP_2` (`tci_ortho_bilinear_rank_ip2_bound`)**:
    For any factorization `M = A · B^T` (`A, B : Mat (2^N) R_rk R`) where `A` has pairwise
    orthogonal columns, if `M` approximates `H = walshMat N` (`M_{x,y}^2 ≤ 1` and
    `H_{x,y} M_{x,y} ≥ 1 - 2ε` with `0 ≤ 1 - 2ε`), then:
      `(1 - 2ε)^2 · 2^N ≤ R_rk` -/
theorem tci_ortho_bilinear_rank_ip2_bound {N R_rk : Nat}
    (A B : Mat (2 ^ N) R_rk R)
    (hOrth : ∀ r1 r2 : Fin R_rk, r1 ≠ r2 → finSum (fun x : Fin (2 ^ N) => A x r1 * A x r2) = 0)
    (c : R) (hc : 0 < c)
    (M : Mat (2 ^ N) (2 ^ N) R)
    (hFac : matMul A (transpose B) = matScale c M)
    (hBound : ∀ x y : Fin (2 ^ N), le (M x y * M x y) 1)
    (ε : R) (h1m2 : le 0 (1 - natCast 2 * ε))
    (hCorr : ∀ x y : Fin (2 ^ N), le (1 - natCast 2 * ε) (walshMat N x y * M x y)) :
    le ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N)) (natCast R_rk) := by
  let H : Mat (2 ^ N) (2 ^ N) R := walshMat N
  -- 1. Frobenius norm squared of `c • M = A B^T` splits cleanly by orthogonality of `A`'s columns
  have hFrobM : frobNormSq (matMul A (transpose B)) =
      finSum (fun r : Fin R_rk =>
        finSum (fun x : Fin (2 ^ N) => A x r * A x r) *
        finSum (fun y : Fin (2 ^ N) => B y r * B y r)) := by
    unfold frobNormSq matMul transpose
    calc finSum (fun x => finSum (fun y =>
            finSum (fun r1 => A x r1 * B y r1) * finSum (fun r2 => A x r2 * B y r2)))
        = finSum (fun r1 => finSum (fun r2 =>
            finSum (fun x => A x r1 * A x r2) * finSum (fun y => B y r1 * B y r2))) := by
          have hexp : ∀ x y : Fin (2 ^ N),
              finSum (fun r1 => A x r1 * B y r1) * finSum (fun r2 => A x r2 * B y r2) =
              finSum (fun r1 => finSum (fun r2 => (A x r1 * A x r2) * (B y r1 * B y r2))) := by
            intro x y
            rw [← finSum_mul_right]
            exact finSum_congr (fun r1 => by
              rw [← finSum_mul_left]
              exact finSum_congr (fun r2 => by poly_ring_r))
          rw [finSum_congr (fun x => finSum_congr (fun y => hexp x y))]
          calc finSum (fun x => finSum (fun y => finSum (fun r1 => finSum (fun r2 =>
                  (A x r1 * A x r2) * (B y r1 * B y r2)))))
              = finSum (fun x => finSum (fun r1 => finSum (fun r2 => finSum (fun y =>
                  (A x r1 * A x r2) * (B y r1 * B y r2))))) :=
                finSum_congr (fun x => by
                  rw [finSum_comm]
                  exact finSum_congr (fun r1 => finSum_comm _))
            _ = finSum (fun r1 => finSum (fun r2 => finSum (fun x => finSum (fun y =>
                  (A x r1 * A x r2) * (B y r1 * B y r2))))) := by
                rw [finSum_comm]
                exact finSum_congr (fun r1 => finSum_comm _)
            _ = _ := finSum_congr (fun r1 => finSum_congr (fun r2 => by
                rw [finSum_congr (fun x => finSum_mul_left _ _), finSum_mul_right]))
      _ = finSum (fun r1 =>
            finSum (fun x => A x r1 * A x r1) * finSum (fun y => B y r1 * B y r1)) :=
          finSum_congr (fun r1 => by
            rw [finSum_eq_single r1 (fun r2 hne => by rw [hOrth r1 r2 (Ne.symm hne), zero_mul])])
  -- 2. For each `r`, `‖H^T a_r‖^2 = 2^N · ‖a_r‖^2`
  have hHaNorm : ∀ r : Fin R_rk,
      finSum (fun y : Fin (2 ^ N) =>
        finSum (fun x : Fin (2 ^ N) => H x y * A x r) *
        finSum (fun x : Fin (2 ^ N) => H x y * A x r)) =
      natCast (2 ^ N) * finSum (fun x : Fin (2 ^ N) => A x r * A x r) := by
    intro r
    have hW := tci_walshMat_mul_self (R := R) N
    calc finSum (fun y => finSum (fun x1 => H x1 y * A x1 r) * finSum (fun x2 => H x2 y * A x2 r))
        = finSum (fun y => finSum (fun x1 => finSum (fun x2 =>
            (H x1 y * H x2 y) * (A x1 r * A x2 r)))) :=
          finSum_congr (fun y => by
            rw [← finSum_mul_right]
            exact finSum_congr (fun x1 => by
              rw [← finSum_mul_left]
              exact finSum_congr (fun x2 => by poly_ring_r)))
      _ = finSum (fun x1 => finSum (fun x2 =>
            finSum (fun y => H x1 y * H x2 y) * (A x1 r * A x2 r))) := by
          rw [finSum_comm]
          rw [finSum_congr (fun x1 => finSum_comm _)]
          exact finSum_congr (fun x1 => finSum_congr (fun x2 => finSum_mul_right _ _))
      _ = finSum (fun x1 => finSum (fun x2 =>
            (if x1 = x2 then natCast (2 ^ N) else 0) * (A x1 r * A x2 r))) :=
          finSum_congr (fun x1 => finSum_congr (fun x2 => by
            have hEntry := congrFun (congrFun hW x1) x2
            simp only [matMul, matScale, matId] at hEntry
            have hsym : ∀ y, H x1 y * H x2 y = walshMat N x1 y * walshMat N y x2 := fun y => by
              dsimp only [H]; rw [show walshMat N (R := R) y x2 = walshMat N x2 y from by
                simp only [walshMat, bitVecDot_comm]]
            rw [finSum_congr hsym, hEntry]
            by_cases h : x1 = x2
            · subst h; simp [mul_one]
            · simp [h, mul_zero]))
      _ = natCast (2 ^ N) * finSum (fun x1 => A x1 r * A x1 r) := by
          rw [← finSum_mul_left]
          exact finSum_congr (fun x1 => by
            rw [finSum_eq_single x1 (fun x2 hne => by simp [Ne.symm hne, zero_mul])]
            simp only [↓reduceIte])
  -- 3. Inner product `⟨H, A B^T⟩_F = ∑_r ⟨H^T a_r, b_r⟩`, bounded by Cauchy–Schwarz
  let s : Fin R_rk → R := fun r =>
    finSum (fun y : Fin (2 ^ N) => finSum (fun x : Fin (2 ^ N) => H x y * A x r) * B y r)
  have hInnerEq : finSum (fun x : Fin (2 ^ N) => finSum (fun y : Fin (2 ^ N) =>
      H x y * matMul A (transpose B) x y)) = finSum s := by
    unfold matMul transpose s
    calc finSum (fun x => finSum (fun y => H x y * finSum (fun r => A x r * B y r)))
        = finSum (fun x => finSum (fun y => finSum (fun r => (H x y * A x r) * B y r))) :=
          finSum_congr (fun x => finSum_congr (fun y => by
            rw [← finSum_mul_left]
            exact finSum_congr (fun r => (mul_assoc _ _ _).symm)))
      _ = finSum (fun x => finSum (fun r => finSum (fun y => (H x y * A x r) * B y r))) :=
          finSum_congr (fun x => finSum_comm _)
      _ = finSum (fun r => finSum (fun y => finSum (fun x => (H x y * A x r) * B y r))) := by
          rw [finSum_comm]; exact finSum_congr (fun r => finSum_comm _)
      _ = _ := finSum_congr (fun r => finSum_congr (fun y => finSum_mul_right _ _))
  have hs_sq_le : ∀ r : Fin R_rk,
      le (s r * s r)
        (natCast (2 ^ N) * (finSum (fun x => A x r * A x r) * finSum (fun y => B y r * B y r))) := by
    intro r
    have hcs := tci_real_cauchy_schwarz
      (fun y : Fin (2 ^ N) => finSum (fun x : Fin (2 ^ N) => H x y * A x r))
      (fun y : Fin (2 ^ N) => B y r)
    rw [hHaNorm r, mul_assoc] at hcs
    exact hcs
  have hInnerSqLe : le (finSum s * finSum s)
      (natCast R_rk * (natCast (2 ^ N) * frobNormSq (matMul A (transpose B)))) := by
    have h1 := tci_real_sum_sq_le_card s
    have h2 : le (finSum (fun r => s r * s r))
        (natCast (2 ^ N) * frobNormSq (matMul A (transpose B))) := by
      rw [hFrobM, ← finSum_mul_left]
      exact finSum_le_bp hs_sq_le
    exact le_trans h1 (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp R_rk) h2)
  -- 4. Lower bound `finSum s ≥ c · (1 - 2ε) · (2^N)^2`, upper bound `‖c M‖_F^2 ≤ c^2 · (2^N)^2`
  have hInnerGe : le (c * (1 - natCast 2 * ε) * (natCast (2 ^ N) * natCast (2 ^ N))) (finSum s) := by
    rw [← hInnerEq, hFac]
    have hconst : c * (1 - natCast 2 * ε) * (natCast (2 ^ N) * natCast (2 ^ N)) =
        finSum (fun _ : Fin (2 ^ N) => finSum (fun _ : Fin (2 ^ N) => c * (1 - natCast 2 * ε))) := by
      have h1 : ∀ a : R, finSum (fun _ : Fin (2 ^ N) => a) = a * natCast (2 ^ N) := fun a => by
        rw [finSum_congr (g := fun _ => a * 1) (fun _ => (mul_one a).symm), finSum_mul_left, finSum_one (2 ^ N)]
      rw [finSum_congr (fun _ => h1 _), h1]; poly_ring_r
    rw [hconst]
    apply finSum_le_bp; intro x
    apply finSum_le_bp; intro y
    simp only [matScale]
    rw [mul_left_comm (H x y) c (M x y)]
    exact mul_le_mul_of_nonneg_left_bp (Or.inl hc) (hCorr x y)
  have hFrobLe : le (frobNormSq (matMul A (transpose B)))
      ((c * c) * (natCast (2 ^ N) * natCast (2 ^ N))) := by
    rw [hFac, frobNormSq_matScale]
    apply mul_le_mul_of_nonneg_left_bp (mul_self_nonneg c)
    unfold frobNormSq
    have hconst : natCast (2 ^ N) * natCast (2 ^ N) =
        finSum (fun _ : Fin (2 ^ N) => finSum (fun _ : Fin (2 ^ N) => (1 : R))) := by
      rw [finSum_congr (fun _ => finSum_one (2 ^ N)),
          finSum_congr (g := fun _ => natCast (2 ^ N) * 1) (fun _ => (mul_one _).symm),
          finSum_mul_left, finSum_one (2 ^ N)]
    rw [hconst]
    exact finSum_le_bp (fun x => finSum_le_bp (fun y => hBound x y))
  have hL_nn : le 0 (c * (1 - natCast 2 * ε) * (natCast (2 ^ N) * natCast (2 ^ N))) :=
    mul_nonneg (mul_nonneg (Or.inl hc) h1m2)
      (mul_nonneg (natCast_nonneg_bp (2 ^ N)) (natCast_nonneg_bp (2 ^ N)))
  have hSqGe := le_trans (mul_le_mul_of_nonneg_right_bp hInnerGe hL_nn)
    (mul_le_mul_of_nonneg_left_bp (le_trans hL_nn hInnerGe) hInnerGe)
  have hTop := le_trans (le_trans hSqGe hInnerSqLe)
    (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp R_rk)
      (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp (2 ^ N)) hFrobLe))
  -- Cancel the strictly positive factor `c^2 · (2^N)^3 > 0`
  have hPos : (0 : R) < (c * c) * (natCast (2 ^ N) * natCast (2 ^ N) * natCast (2 ^ N)) :=
    mul_pos (mul_pos hc hc)
      (mul_pos (mul_pos (natCast_pos_bp (Nat.two_pow_pos N)) (natCast_pos_bp (Nat.two_pow_pos N)))
        (natCast_pos_bp (Nat.two_pow_pos N)))
  have hL_eq : (c * (1 - natCast 2 * ε) * (natCast (2 ^ N) * natCast (2 ^ N))) *
      (c * (1 - natCast 2 * ε) * (natCast (2 ^ N) * natCast (2 ^ N))) =
      ((c * c) * (natCast (2 ^ N) * natCast (2 ^ N) * natCast (2 ^ N))) *
        ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N)) := by poly_ring_r
  have hR_eq : natCast R_rk * (natCast (2 ^ N) * ((c * c) * (natCast (2 ^ N) * natCast (2 ^ N)))) =
      ((c * c) * (natCast (2 ^ N) * natCast (2 ^ N) * natCast (2 ^ N))) * natCast R_rk := by poly_ring_r
  rw [hL_eq, hR_eq] at hTop
  exact le_of_mul_le_mul_pos_left_bp hPos hTop

/-- **Unconditional Bounded-Error Arbitrary Irreversible 4-Pass CPTP Lower Bound
    (`tci_irreversible_4pass_cptp_lower_bound`)**:
    For any arbitrary irreversible / noisy / measuring 4-pass CPTP streaming machine `M` of
    Liouville dimension `L` (zero clean-uncomputation assumption, zero orthogonality assumption,
    zero SVD), if `M` computes `IP_2(x, y)` with error `≤ ε` (i.e., `P(x, y) ∈ [0, 1]` and
    `(-1)^{ip2(x, y)} · (2 P(x, y) - 1) ≥ 1 - 2ε` with `0 ≤ 1 - 2ε`), then:
      **`(1 - 2ε)^2 · 2^N ≤ L^3 + 1`**
    For an `S_q`-qubit streaming memory (`L = 4^{S_q}`), this yields
      **`(1 - 2ε)^2 · 2^N ≤ 2^{6 S_q} + 1`** -/
theorem tci_irreversible_4pass_cptp_lower_bound {N L : Nat}
    (M : TciFourPassCPTPMachine N L R)
    (hProbRange : ∀ x y : Fin N → Bool, le 0 (M.acceptProb x y) ∧ le (M.acceptProb x y) 1)
    (ε : R) (h1m2 : le 0 (1 - natCast 2 * ε))
    (hCorr : ∀ x y : Fin N → Bool,
      le (1 - natCast 2 * ε) (phaseR (tci_ip2 x y) * (natCast 2 * M.acceptProb x y - 1))) :
    le ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N))
      (natCast (L ^ 3 + 1)) := by
  obtain ⟨A, B, hFac⟩ := tci_fourPassCPTP_sign_factor M
  obtain ⟨c, A', B', hc, hOrth, hGS⟩ := tci_fraction_free_gram_schmidt (L * (L * L) + 1) A B
  rw [← hFac] at hGS
  have hBound : ∀ x y : Fin (2 ^ N), le (M.signMat x y * M.signMat x y) 1 := by
    intro x y
    have h0 := (hProbRange (decodeBits x) (decodeBits y)).1
    have h1 := (hProbRange (decodeBits x) (decodeBits y)).2
    have h1mp : le 0 (1 - M.acceptProb (decodeBits x) (decodeBits y)) :=
      le_iff_sub_nonneg_bp.mp h1
    have hprod : le 0 (natCast 4 * (M.acceptProb (decodeBits x) (decodeBits y) *
        (1 - M.acceptProb (decodeBits x) (decodeBits y)))) :=
      mul_nonneg (natCast_nonneg_bp 4) (mul_nonneg h0 h1mp)
    rw [le_iff_sub_nonneg_bp]
    unfold TciFourPassCPTPMachine.signMat
    have h4 : (natCast 4 : R) = natCast 2 * natCast 2 := by rw [← natCast_mul]
    have heq : 1 - (natCast 2 * M.acceptProb (decodeBits x) (decodeBits y) - 1) *
        (natCast 2 * M.acceptProb (decodeBits x) (decodeBits y) - 1) =
        natCast 4 * (M.acceptProb (decodeBits x) (decodeBits y) *
          (1 - M.acceptProb (decodeBits x) (decodeBits y))) := by
      rw [h4, natCast_two_eq_one_add_one]; poly_ring_r
    rwa [heq]
  have hMain := tci_ortho_bilinear_rank_ip2_bound A' B' hOrth c hc M.signMat hGS hBound ε h1m2
    (fun x y => hCorr (decodeBits x) (decodeBits y))
  have hL3 : L * (L * L) + 1 = L ^ 3 + 1 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rwa [hL3] at hMain

/-- **Zero-Error Irreversible 4-Pass CPTP Lower Bound (`tci_irreversible_4pass_cptp_exact_lower_bound`)**:
    For any arbitrary irreversible 4-pass CPTP streaming machine `M` of Liouville dimension `L`
    computing `IP_2(x, y)` with zero error (`M.signMat = walshMat N` or `-walshMat N`),
    direct Bareiss kernel elimination proves unconditionally:
      **`2^N ≤ L^3 + 1`** (and for `L = 4^{S_q}`, **`2^N ≤ 2^{6 S_q} + 1`**) -/
theorem tci_irreversible_4pass_cptp_exact_lower_bound {N L : Nat}
    (M : TciFourPassCPTPMachine N L R)
    (hExact : M.signMat = walshMat N) :
    2 ^ N ≤ L ^ 3 + 1 := by
  obtain ⟨A, B, hFac⟩ := tci_fourPassCPTP_sign_factor M
  rw [hExact] at hFac
  let Rrk := L * (L * L) + 1
  have hL3 : Rrk = L ^ 3 + 1 := by
    dsimp only [Rrk]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [← hL3]
  by_cases hle : 2 ^ N ≤ Rrk
  · exact hle
  · exfalso
    have hlt : Rrk + 1 ≤ 2 ^ N := by omega
    let Kmat : Mat Rrk (Rrk + 1) R := fun γ p => B ⟨p.val, by omega⟩ γ
    obtain ⟨v0, ⟨p0, hp0⟩, hv0⟩ := exists_nonzero_kernel_ordered_ring Rrk Kmat
    let v : Fin (2 ^ N) → R := fun y => if h : y.val < Rrk + 1 then v0 ⟨y.val, h⟩ else 0
    have hBv : ∀ γ : Fin Rrk, finSum (fun y : Fin (2 ^ N) => B y γ * v y) = 0 := by
      intro γ
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
      have hsplit : finSum (fun y : Fin (2 ^ N) => B y γ * v y) =
          finSum (fun p : Fin (Rrk + 1) => B ⟨p.val, by omega⟩ γ * v ⟨p.val, by omega⟩) +
          finSum (fun q : Fin d => B ⟨(Rrk + 1) + q.val, by omega⟩ γ * v ⟨(Rrk + 1) + q.val, by omega⟩) := by
        have hcast_sum : ∀ {m1 m2 : Nat} (h : m1 = m2) (f : Fin m1 → R),
            finSum f = finSum (fun i : Fin m2 => f (Fin.cast h.symm i)) := by
          intro m1 m2 h f; subst h; rfl
        rw [hcast_sum hd, finSum_split]
        rfl
      rw [hsplit]
      have h1 : finSum (fun p : Fin (Rrk + 1) => B ⟨p.val, by omega⟩ γ * v ⟨p.val, by omega⟩) = 0 := by
        rw [finSum_congr (g := fun p : Fin (Rrk + 1) => Kmat γ p * v0 p) (fun p => by
          have hp : (⟨p.val, p.isLt⟩ : Fin (Rrk + 1)) = p := Fin.eta p p.isLt
          simp only [v, p.isLt, ↓reduceDIte, hp, Kmat])]
        exact hv0 γ
      have h2 : finSum (fun q : Fin d =>
          B ⟨(Rrk + 1) + q.val, by omega⟩ γ * v ⟨(Rrk + 1) + q.val, by omega⟩) = 0 := by
        apply finSum_eq_zero; intro q
        have hnot : ¬ ((Rrk + 1) + q.val < Rrk + 1) := by omega
        simp only [v, hnot, ↓reduceDIte, mul_zero]
      rw [h1, h2, add_zero]
    have hWv : ∀ x : Fin (2 ^ N), finSum (fun y : Fin (2 ^ N) => walshMat N x y * v y) = 0 := by
      intro x
      have hcongr : ∀ y : Fin (2 ^ N), walshMat N x y * v y =
          finSum (fun γ : Fin Rrk => A x γ * (B y γ * v y)) := by
        intro y
        have he := congrFun (congrFun hFac x) y
        simp only [matMul, transpose] at he
        rw [he, ← finSum_mul_right]
        exact finSum_congr (fun γ => mul_assoc _ _ _)
      rw [finSum_congr hcongr, finSum_comm]
      exact finSum_eq_zero (fun γ => by rw [finSum_mul_left, hBv γ, mul_zero])
    -- Multiply on the left by `walshMat N` (`W_N^2 = 2^N I`) at row `p0`
    let idx0 : Fin (2 ^ N) := ⟨p0.val, by omega⟩
    have hW2 : finSum (fun x : Fin (2 ^ N) => walshMat N idx0 x *
        finSum (fun y : Fin (2 ^ N) => walshMat N x y * v y)) = 0 :=
      finSum_eq_zero (fun x => by rw [hWv x, mul_zero])
    have hW2_eval : finSum (fun x : Fin (2 ^ N) => walshMat N idx0 x *
        finSum (fun y : Fin (2 ^ N) => walshMat N x y * v y)) =
        natCast (2 ^ N) * v idx0 := by
      calc finSum (fun x => walshMat N idx0 x * finSum (fun y => walshMat N x y * v y))
          = finSum (fun x => finSum (fun y => (walshMat N idx0 x * walshMat N x y) * v y)) :=
            finSum_congr (fun x => by
              rw [← finSum_mul_left]
              exact finSum_congr (fun y => (mul_assoc _ _ _).symm))
        _ = finSum (fun y => matMul (walshMat N (R := R)) (walshMat N) idx0 y * v y) := by
            rw [finSum_comm]; exact finSum_congr (fun y => finSum_mul_right _ _)
        _ = finSum (fun y => matScale (natCast (2 ^ N)) (matId (2 ^ N)) idx0 y * v y) :=
            finSum_congr (fun y => by rw [tci_walshMat_mul_self N])
        _ = natCast (2 ^ N) * v idx0 := by
            rw [finSum_eq_single idx0 (fun y hne => by simp [matScale, matId, Ne.symm hne, mul_zero, zero_mul])]
            simp [matScale, matId, mul_one]
    rw [hW2_eval] at hW2
    have hv0_eq : v idx0 = v0 p0 := by
      simp only [v, idx0, p0.isLt, ↓reduceDIte, Fin.eta]
    rw [hv0_eq] at hW2
    have h2ne : (natCast (2 ^ N) : R) ≠ 0 := (ne_of_lt (natCast_pos_bp (Nat.two_pow_pos N))).symm
    exact hp0 ((LinearOrderedCommRing.mul_eq_zero hW2).resolve_left h2ne)

end StepC2IrreversibleCPTP

end Part3QuantumLowerBounds

/-! ### Part 4: 3+1D Holographic Thermodynamic Catalytic Inversion -/

section Part4HolographicInversion

/-- Explicit 3+1D surface-vs-volume arithmetic threshold lemma:
    when `1 ≤ R`, `0 < η`, `η * S_q ≤ C_surf * R^2` (2D Landauer surface cooling bound), and
    `6 * C_surf + 3 * η < η * c_vol * R` (radius above explicit holographic inversion threshold),
    the 3D Ising volumetric capacity `N(R) = c_vol * R^3` strictly exceeds both `6 * S_q + 2`
    (entanglement-assisted unitary CvDNT98 ceiling) and `6 * S_q + 3` (arbitrary irreversible
    4-pass CPTP ceiling) -/
theorem tci_surface_vs_volume_threshold {R_rad η C_surf c_vol S_q : Nat}
    (hR : 1 ≤ R_rad) (_hη : 0 < η)
    (hCool : η * S_q ≤ C_surf * (R_rad * R_rad))
    (hThresh : 6 * C_surf + 3 * η < η * c_vol * R_rad) :
    6 * S_q + 3 < c_vol * (R_rad * R_rad * R_rad) ∧
    4 * (2 ^ (6 * S_q) + 1) < 2 ^ (c_vol * (R_rad * R_rad * R_rad)) := by
  have hR2 : 1 ≤ R_rad * R_rad := Nat.mul_le_mul hR hR
  have h3η : 3 * η ≤ 3 * η * (R_rad * R_rad) := by
    have h1 := Nat.mul_le_mul_left (3 * η) hR2
    rwa [Nat.mul_one] at h1
  have hLHS : η * (6 * S_q + 3) ≤ (6 * C_surf + 3 * η) * (R_rad * R_rad) := by
    have h6 : η * (6 * S_q) ≤ (6 * C_surf) * (R_rad * R_rad) := by
      calc η * (6 * S_q) = 6 * (η * S_q) := by
            rw [Nat.mul_comm η (6 * S_q), Nat.mul_assoc, Nat.mul_comm S_q η]
        _ ≤ 6 * (C_surf * (R_rad * R_rad)) := Nat.mul_le_mul_left 6 hCool
        _ = (6 * C_surf) * (R_rad * R_rad) := (Nat.mul_assoc 6 C_surf _).symm
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm η 3]
    exact Nat.add_le_add h6 h3η
  have hStrict : (6 * C_surf + 3 * η) * (R_rad * R_rad) <
      η * (c_vol * (R_rad * R_rad * R_rad)) := by
    have hR2pos : 0 < R_rad * R_rad := Nat.lt_of_lt_of_le (Nat.zero_lt_one) hR2
    have hlt := Nat.mul_lt_mul_of_pos_right hThresh hR2pos
    have hEq : (η * c_vol * R_rad) * (R_rad * R_rad) =
        η * (c_vol * (R_rad * R_rad * R_rad)) := by
      simp only [Nat.mul_assoc]
    rwa [hEq] at hlt
  have hMulStrict : η * (6 * S_q + 3) < η * (c_vol * (R_rad * R_rad * R_rad)) :=
    Nat.lt_of_le_of_lt hLHS hStrict
  have hGap : 6 * S_q + 3 < c_vol * (R_rad * R_rad * R_rad) := by
    by_cases hlt : 6 * S_q + 3 < c_vol * (R_rad * R_rad * R_rad)
    · exact hlt
    · exfalso
      have hge : c_vol * (R_rad * R_rad * R_rad) ≤ 6 * S_q + 3 := Nat.le_of_not_lt hlt
      have hmul := Nat.mul_le_mul_left η hge
      exact Nat.not_lt_of_ge hmul hMulStrict
  refine ⟨hGap, ?_⟩
  have h1le : 1 ≤ 2 ^ (6 * S_q) := Nat.two_pow_pos (6 * S_q)
  have h4le : 4 * (2 ^ (6 * S_q) + 1) ≤ 2 ^ (6 * S_q + 3) := by
    rw [Nat.pow_add]
    have h8 : 2 ^ 3 = 8 := rfl
    rw [h8, Nat.mul_add, Nat.mul_one]
    have h8split : 2 ^ (6 * S_q) * 8 = 4 * 2 ^ (6 * S_q) + 4 * 2 ^ (6 * S_q) := by
      rw [Nat.mul_comm _ 8, show (8 : Nat) = 4 + 4 from rfl, Nat.add_mul]
    rw [h8split]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1le) _
  exact Nat.lt_of_le_of_lt h4le (htTwoPow_lt_of_lt hGap)

/-- **3+1D Holographic Thermodynamic Catalytic Inversion
    (`tci_3d_holographic_catalytic_inversion`)**:
    In 3+1D spacetime, inside a spatial ball of radius `R_rad ≥ 1` with:
    - 3D passive Ising volumetric classical catalytic capacity `N(R) = c_vol · R^3` (`c_vol > 0`),
    - 2D surface Landauer cooling ceiling `η · S_q ≤ C_surf · R^2` (`η > 0`) on active fault-tolerant
      quantum memory `S_q`,
    - radius above the explicit algebraic threshold `6 * C_surf + 3 * η < η * c_vol * R_rad`
      (which holds for every `R_rad ≥ 6 * C_surf + 3 * η + 1` whenever `1 ≤ η, 1 ≤ c_vol`):
    1. **`CL_{3+1D}(R)` Volumetric Upper Bound**: `tci_fourPassCatIP2` (1 clean bit + `N(R)` passive
       3D classical catalytic bits) solves 4-pass streaming `IP_2` on all `N(R)` bits with **exact
       zero error** and **exact bitwise catalyst restoration** `τ_final = τ_0`
    2. **Entanglement-Assisted Quantum `BQCL_{3+1D}(R)` Failure**: no 4-pass unitary quantum
       streaming protocol with `S_q` active qubits — even assisted by **unbounded external EPR
       entanglement / catalytic dimension `dA, dB`** — can solve 4-pass `IP_2` on `N(R)` bits with
       error `ε ≤ 1/4` (`4ε ≤ 1`) over any `[LinearOrderedCommRing K]`
    3. **Arbitrary Irreversible CPTP Quantum `BQCL_{3+1D}(R)` Failure**: no arbitrary noisy /
       irreversible / measuring 4-pass CPTP streaming machine with `S_q` active qubits
       (Liouville dimension `L = 4^{S_q}`) can solve 4-pass `IP_2` on `N(R)` bits with error
       `ε ≤ 1/4` (`4ε ≤ 1`) over any `[LinearOrderedCommRing K]`
    4. **Relativistic 2D Surface Landauer Lightcone Coupling** (from `BaryonicPhysicsBounds`):
       for any causal wall-clock horizon `R_rad · T ≤ c · T_phys`, the active quantum qubits obey
       the cleared quadratic cooling tax `η · S_q · T^2 ≤ C_surf · c^2 · T_phys^2` -/
theorem tci_3d_holographic_catalytic_inversion
    {R_rad η C_surf c_vol S_q : Nat}
    (hR : 1 ≤ R_rad) (hη : 0 < η)
    (hCool : η * S_q ≤ C_surf * (R_rad * R_rad))
    (hThresh : 6 * C_surf + 3 * η < η * c_vol * R_rad) :
    let N := c_vol * (R_rad * R_rad * R_rad)
    -- (1) `CL_{3+1D}(R)` solves 4-pass `IP_2` on `N` bits with 1 clean bit, 0 error, & exact restoration
    (∀ (x y τ0 : Fin N → Bool),
      tci_fourPassCatIP2 x y (τ0, false) = (τ0, tci_ip2 x y)) ∧
    -- (2) no entanglement-assisted 4-pass unitary quantum protocol with `S_q` qubits succeeds (`4ε ≤ 1`)
    (∀ {K : Type} [LinearOrderedCommRing K] {dA dB : Nat}
      (P : TciFourPassQuantumIP2Protocol N dA (2 ^ S_q) dB K),
      0 < cNormSq P.ψ0 →
      ∀ ε : K, le 0 (1 - natCast 2 * ε) → le (natCast 4 * ε) 1 →
      ¬ (∀ x y : Fin N → Bool, le (P.errNormSq x y) (ε * cNormSq P.ψ0))) ∧
    -- (3) no arbitrary irreversible 4-pass CPTP quantum machine with `S_q` qubits (`L = 4^{S_q}`) succeeds (`4ε ≤ 1`)
    (∀ {K : Type} [LinearOrderedCommRing K]
      (M : TciFourPassCPTPMachine N (4 ^ S_q) K),
      (∀ x y, le 0 (M.acceptProb x y) ∧ le (M.acceptProb x y) 1) →
      ∀ ε : K, le 0 (1 - natCast 2 * ε) → le (natCast 4 * ε) 1 →
      ¬ (∀ x y : Fin N → Bool,
        le (1 - natCast 2 * ε) (phaseR (tci_ip2 x y) * (natCast 2 * M.acceptProb x y - 1)))) ∧
    -- (4) 2D surface Landauer cooling lightcone quadratic tax (via `BaryonicPhysicsBounds`)
    (∀ {K : Type} [LinearOrderedCommRing K] {T c T_phys : K},
      le 0 T → le (natCast R_rad * T) (c * T_phys) →
      le (natCast η * natCast S_q * ringPow T 2)
        (natCast C_surf * ringPow c 2 * ringPow T_phys 2)) := by
  intro N
  have hSV := tci_surface_vs_volume_threshold hR hη hCool hThresh
  refine ⟨fun x y τ0 => (tci_four_pass_catalytic_ip2_exact x y τ0 false).2.2.2.2.2,
          ?_, ?_, ?_⟩
  · -- (2) Contradict `tci_four_pass_quantum_ip2_space_lower_bound`
    intro K _ dA dB P hψ0 ε h1m2 h4eps hErr
    have hNle := (tci_four_pass_quantum_ip2_space_lower_bound P hψ0 ε h1m2 hErr).2.1 h4eps
    have hGap := hSV.1
    omega
  · -- (3) Contradict `tci_irreversible_4pass_cptp_lower_bound`
    intro K _ M hRange ε h1m2 h4eps hCorr
    have hLB := tci_irreversible_4pass_cptp_lower_bound M hRange ε h1m2 hCorr
    have h4L : (4 ^ S_q) ^ 3 = 2 ^ (6 * S_q) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1; omega
    rw [h4L] at hLB
    -- `4ε ≤ 1` ⇒ `1 ≤ 4(1 - 2ε)^2`, hence `2^N ≤ 4 * (2^(6 * S_q) + 1)`, contradicting `hSV.2`
    have h2 : le (1 : K) (natCast 2 * (1 - natCast 2 * ε)) := by
      rw [le_iff_sub_nonneg_bp] at h4eps ⊢
      have h4 : (natCast 4 : K) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      have heq : natCast 2 * (1 - natCast 2 * ε) - 1 = 1 - natCast 4 * ε := by
        rw [h4, natCast_two_eq_one_add_one]; poly_ring_r
      rwa [heq]
    have h4sq : le (1 : K) (natCast 4 * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε))) := by
      have hsq := le_trans (mul_le_mul_of_nonneg_right_bp h2 (Or.inl zero_lt_one))
        (mul_le_mul_of_nonneg_left_bp (le_trans (Or.inl zero_lt_one) h2) h2)
      rw [one_mul] at hsq
      have h4 : (natCast 4 : K) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      have heq : natCast 2 * (1 - natCast 2 * ε) * (natCast 2 * (1 - natCast 2 * ε)) =
          natCast 4 * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε)) := by rw [h4]; poly_ring_r
      rwa [heq] at hsq
    have h1 := mul_le_mul_of_nonneg_right_bp h4sq (natCast_nonneg_bp (2 ^ N))
    rw [one_mul, mul_assoc] at h1
    have h2' := mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp 4) hLB
    rw [← natCast_mul] at h2'
    have h3 : le (natCast (2 ^ N) : K) (natCast (4 * (2 ^ (6 * S_q) + 1))) := le_trans h1 h2'
    exact lt_irrefl _ (lt_of_lt_of_le (natCast_lt_natCast_bp (R := K) hSV.2) h3)
  · -- (4) Invoke `BaryonicPhysicsBounds.landauer_surface_cooling_quadratic_tax`
    intro K _ T c T_phys hT hCausal
    have hCoolK : le ((natCast η : K) * natCast S_q) (natCast C_surf * ringPow (natCast R_rad) 2) := by
      rw [← natCast_mul, ringPow_succ, ringPow_one, ← natCast_mul, ← natCast_mul]
      exact natCast_le_natCast_bp hCool
    exact landauer_surface_cooling_quadratic_tax
      (natCast_nonneg_bp R_rad) hT (natCast_nonneg_bp C_surf) hCoolK hCausal

end Part4HolographicInversion

end PvPCore


