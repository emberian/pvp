/-
  PvPBridge/AdaptiveBQCLBridge.lean
  End-to-end composed formalization of `BQCL_{EPR,ε} ⊆ DQC_1` (`BFM+25` Open Problem 4) over
  Mathlib `ℂ` / `ℝ`, closing all four stages into a single acceptance-bias theorem with zero
  `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms:

  1. Stage 1 — Exact `DQC_1` Doubled-Catalyst Trace Identity & `ε`-EPR-Catalytic Deviation:
     - Complex CPTP Kraus channels (`ComplexKrausChannel`), identity, composition, segment
       products, bipartite Liouville superoperators `bipartiteLiouvilleMat`, and the complex
       Universal CPTP Choi–Frobenius bound `‖M_Φ‖_F^2 ≤ (D_s D_c)^2`
       (`complex_cptp_liouville_frob_sq_le_dim_sq`).
     - Exact doubled-catalyst trace identity (`doubled_catalyst_liouville_trace_eq_epr_fidelity`):
       `(√D_s / D_c^2) Tr_{D_c^2}(⟨ψ_out^(s)| M_Φ |s_0, s_0⟩) =
         Tr((O_acc^(s) ⊗ |Φ^+⟩⟨Φ^+|_{CR}) (Φ ⊗ Id_R)(|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|_{CR}))`.
     - Schatten-1 trace-norm duality (`epr_catalytic_trace_norm_to_bias_error`): for any
       `ε`-EPR-catalytic channel (`‖(Φ ⊗ Id_R)(...) - η ⊗ |Φ^+⟩⟨Φ^+|‖_1 ≤ ε`), the normalized
       `DQC` trace lies within `± ε` of `2 p_acc(η) - 1`.

  2. Stage 2 — Exact Binomial–Chebyshev Coin Expansion & Complex Unitary Szegedy Walk:
     - Chebyshev polynomial `chebPoly : ℕ → Polynomial ℝ` bridged identically to both
       `PvPCore.chebyshevT` (`chebPoly_eval_eq_pvpChebyshevT`) and `cos (j * θ)`
       (`chebPoly_eval_cos`).
     - Euler-formula proof of the exact Binomial–Chebyshev coin expansion
       (`binomial_chebyshev_coin_expansion`):
       `((1 + cos θ) / 2)^k = (cos (θ / 2))^(2k) = 4^{-k} ∑_{b : Fin (2k) → Bool} cos(|wt(b) - k| θ)
        = 4^{-k} ∑_b T_{|wt(b) - k|}(cos θ)`.
     - Maximally-mixed coin expectation identity (`uniform_coin_walk_expectation_eq_neumann`):
       averaging over uniform `(k, b) ∈ Fin K × (Fin (2K) → Bool)` evaluates
       `(1 / K) ∑_{k < K} (1 - s̃^2)^k = (1 - (1 - s̃^2)^K) / (K s̃^2)` identically.
     - Complex unitary Szegedy walk block-encoding identity
       (`complex_szegedy_walk_block_encoding_chebyshev`) and exact matrix-level coin-walk
       expectation (`uniform_coin_szegedy_walk_eq_truncated_neumann`), showing that averaging
       the 2-ancilla unitary walk block over `(k, b)` equals `(α_A / K) P_K(A†)` identically.

  3. Stage 3 — Complex Matrix SVD, Clock-Block CPTP Inverse, & Exact `D_c^2 = 4^c` Cancellation:
     - Complex matrix SVD `A = U diag(s_i) W†`, `A^{-1} = W diag(s_i^{-1}) U†` constructed for
       every invertible complex matrix via `Matrix.IsHermitian.spectral_theorem`
       (`exists_complex_svd_of_invertible`), plus Halmos 1-ancilla-qubit unitary block-encoding
       (`halmos_unitary_block_encoding_exists`).
     - Exact `(T + 1)`-clock block lower-bidiagonal Liouville matrix `clockTransitionMat` and
       explicit CPTP lower-triangular inverse `clockInvMat` (`clockTransitionMat_mul_inv`,
       `clockInvMat_frob_sq_le`, `clockInvMat_pin_frob_sq_le`).
     - Spectral / SVD truncated-Neumann error decomposition (`truncated_neumann_svd_4c_error_bound`):
       `|E_large| ≤ (√D_s / δ_0) (1 - (δ_0 / α_A)^2)^K` and
       `|E_small| ≤ δ_0 (T + 1) √((T + 2) / 2) D_s^{5/2}` with `D_c^2 = 4^c` canceling identically.

  4. Stage 4 — End-to-End Composed `BQCL_{EPR,ε} ⊆ DQC_1` Acceptance-Bias Theorem:
     - Explicit `D_c`-independent polynomial parameters `dqcDelta0 T Ds` and
       `dqcWalkK T Ds α_A = 2^m` (`dqcDelta0_inv_poly_bound`, `dqcWalkK_poly_bound`), genuine
       probability bounds `dqcHadamardAcceptProb_mem_Icc`, and the unified composed theorem
       `bqcl_epr_eps_in_dqc1_composed_bias_gap` (plus `bqcl_epr_eps_in_dqc1_exists_block_encoding`)
       certifying `p_0 ≥ 1/2 + α_A / (12 K √D_s)` on YES instances (`p_acc ≥ 2/3`) and
       `p_0 ≤ 1/2 - α_A / (12 K √D_s)` on NO instances (`p_acc ≤ 1/3`) for all `ε < 1/12`.
-/

import PvPCore.AdaptiveBQCLCollapse
import PvPBridge.HeavyTailQCLBridge
import PvPBridge.QuantumWilliamsBridge
import PaperLib.Analysis.Matrix.SpectralFunction

open scoped Matrix BigOperators Finset ComplexOrder

namespace PvPBridge

open Finset

/-! ### Auxiliary Real & Complex Inner-Product / Cauchy–Schwarz / Frobenius Helpers -/

section AuxLinearAlgebra

private lemma real_cauchy_schwarz_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i j, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * (a i * b i) * (a j * b j) := by
      intro i j; ring
    have hA : ∑ i ∈ s, ∑ j ∈ s, a i ^ 2 * b j ^ 2 =
        (∑ i ∈ s, a i ^ 2) * (∑ j ∈ s, b j ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hB : ∑ i ∈ s, ∑ j ∈ s, a j ^ 2 * b i ^ 2 =
        (∑ j ∈ s, a j ^ 2) * (∑ i ∈ s, b i ^ 2) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hC : ∑ i ∈ s, ∑ j ∈ s, 2 * (a i * b i) * (a j * b j) =
        2 * ((∑ i ∈ s, a i * b i) * (∑ j ∈ s, a j * b j)) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA, hB, hC, sq]
    ring
  linarith

private lemma real_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (_ha : ∀ i ∈ s, 0 ≤ a i) (_hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have h1 := real_cauchy_schwarz_sq s a b
  have ha_nonneg : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul ha_nonneg]
  exact Real.le_sqrt_of_sq_le h1

private lemma complex_cauchy_schwarz_norm {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, star (u i) * v i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) := by
  calc ‖∑ i ∈ s, star (u i) * v i‖
      ≤ ∑ i ∈ s, ‖star (u i) * v i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖u i‖ * ‖v i‖ :=
        Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖v i‖ ^ 2) :=
        real_cauchy_schwarz s (fun i => ‖u i‖) (fun i => ‖v i‖)
          (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private lemma diag_real_conjTranspose {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma smul_mul_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (U W : Matrix ι ι ℂ) (d : ι → ℂ) :
    c • (U * Matrix.diagonal d * W) = U * Matrix.diagonal (fun i => c * d i) * W := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma algebraMap_real_matrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (M : Matrix ι ι ℂ) :
    algebraMap ℝ (Matrix ι ι ℂ) r * M = (r : ℂ) • M := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  ext i j; simp [Complex.real_smul]

/-- Frobenius norm squared `‖M‖_F^2 = ∑_{i, j} ‖M_{i, j}‖^2` of a complex matrix. -/
noncomputable def frobNormSqC {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

private lemma frobNormSqC_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNormSqC M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobNormSqC_eq_trace_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    ((frobNormSqC M : ℝ) : ℂ) = Matrix.trace (Mᴴ * M) := by
  unfold frobNormSqC Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact (star_mul_self_eq_norm_sq (M i j)).symm

private lemma frobNormSqC_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W D U : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (hU : Uᴴ * U = 1) :
    frobNormSqC (W * D * Uᴴ) = frobNormSqC D := by
  have hC : ((frobNormSqC (W * D * Uᴴ) : ℝ) : ℂ) = ((frobNormSqC D : ℝ) : ℂ) := by
    rw [frobNormSqC_eq_trace_conjTranspose_mul, frobNormSqC_eq_trace_conjTranspose_mul]
    have hconj : (W * D * Uᴴ)ᴴ = U * Dᴴ * Wᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hconj]
    calc Matrix.trace (U * Dᴴ * Wᴴ * (W * D * Uᴴ))
        = Matrix.trace (U * Dᴴ * (Wᴴ * W) * D * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((U * (Dᴴ * D)) * Uᴴ) := by rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (U * (Dᴴ * D))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * U) * (Dᴴ * D)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Dᴴ * D) := by rw [hU, Matrix.one_mul]
  exact Complex.ofReal_injective hC

private lemma matrix_mul_eq_one_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hdetB : B.det * A.det = 1 := by rw [mul_comm]; exact hdet
  have hAdj : A.det • B = A.adjugate := by
    calc A.det • B = (A.det • (1 : Matrix ι ι ℂ)) * B := by rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (A.adjugate * A) * B := by rw [Matrix.adjugate_mul]
      _ = A.adjugate * (A * B) := Matrix.mul_assoc _ _ _
      _ = A.adjugate := by rw [h, Matrix.mul_one]
  have hBA : A.det • (B * A) = A.det • (1 : Matrix ι ι ℂ) := by
    calc A.det • (B * A) = (A.det • B) * A := (Matrix.smul_mul _ _ _).symm
      _ = A.adjugate * A := by rw [hAdj]
      _ = A.det • (1 : Matrix ι ι ℂ) := Matrix.adjugate_mul A
  calc B * A = (B.det * A.det) • (B * A) := by rw [hdetB, one_smul]
    _ = B.det • (A.det • (B * A)) := mul_smul _ _ _
    _ = B.det • (A.det • (1 : Matrix ι ι ℂ)) := by rw [hBA]
    _ = (B.det * A.det) • (1 : Matrix ι ι ℂ) := (mul_smul _ _ _).symm
    _ = 1 := by rw [hdetB, one_smul]

private lemma frobNormSqC_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    frobNormSqC (Matrix.diagonal d) = ∑ i : ι, ‖d i‖ ^ 2 := by
  unfold frobNormSqC
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma unitary_col_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (i : ι) :
    ∑ x : ι, ‖U x i‖ ^ 2 = 1 := by
  have h1 : (Uᴴ * U) i i = 1 := by rw [hU]; simp
  have h2 : ((∑ x : ι, ‖U x i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    calc ∑ x : ι, ((‖U x i‖ ^ 2 : ℝ) : ℂ)
        = ∑ x : ι, star (U x i) * U x i :=
          Finset.sum_congr rfl fun x _ => (star_mul_self_eq_norm_sq _).symm
      _ = (Uᴴ * U) i i := rfl
      _ = 1 := h1
  exact Complex.ofReal_injective (by simpa using h2)

private lemma unitary_mulVec_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    ∑ x : ι, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x : ι, ‖v x‖ ^ 2 := by
  have hC : ((∑ x : ι, ‖(U *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) = ((∑ x : ι, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    calc ∑ x : ι, ((‖(U *ᵥ v) x‖ ^ 2 : ℝ) : ℂ)
        = ∑ x : ι, star ((U *ᵥ v) x) * (U *ᵥ v) x :=
          Finset.sum_congr rfl fun x _ => (star_mul_self_eq_norm_sq _).symm
      _ = dotProduct (star (U *ᵥ v)) (U *ᵥ v) := rfl
      _ = dotProduct (star v ᵥ* Uᴴ) (U *ᵥ v) := by rw [Matrix.star_mulVec]
      _ = dotProduct (star v) ((Uᴴ * U) *ᵥ v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = dotProduct (star v) v := by rw [hU, Matrix.one_mulVec]
      _ = ∑ x : ι, ((‖v x‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun x _ => star_mul_self_eq_norm_sq _
  exact Complex.ofReal_injective hC

private lemma rpow_five_halves_eq (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, show ((5 : ℝ) / 2) = (2 : ℝ) + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hxpos, Real.rpow_two]

end AuxLinearAlgebra

/-! ### Stage 1: Exact `DQC_1` Doubled-Catalyst Trace Identity & `ε`-EPR-Catalytic Deviation -/

section Stage1DoubledCatalystTrace

/-- Finite-rank complex completely positive trace-preserving (CPTP) quantum channel in Kraus form
    `Φ(ρ) = ∑_α K_α ρ K_α†` with `∑_α K_α† K_α = I`. -/
structure ComplexKrausChannel (ι : Type) [Fintype ι] [DecidableEq ι] where
  rank : ℕ
  op : Fin rank → Matrix ι ι ℂ
  isTP : ∑ α : Fin rank, (op α)ᴴ * (op α) = 1

namespace ComplexKrausChannel

/-- Identity CPTP channel (`rank = 1`, `K_0 = I`). -/
def id (ι : Type) [Fintype ι] [DecidableEq ι] : ComplexKrausChannel ι where
  rank := 1
  op := fun _ => 1
  isTP := by simp

/-- Sequential composition `(E2 ∘ E1)(ρ) = ∑_{β, α} (L_β K_α) ρ (L_β K_α)†` of CPTP channels. -/
def comp {ι : Type} [Fintype ι] [DecidableEq ι]
    (E2 E1 : ComplexKrausChannel ι) : ComplexKrausChannel ι where
  rank := E2.rank * E1.rank
  op := fun k => E2.op (finProdFinEquiv.symm k).1 * E1.op (finProdFinEquiv.symm k).2
  isTP := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    calc ∑ α : Fin E1.rank, ∑ β : Fin E2.rank,
            (E2.op β * E1.op α)ᴴ * (E2.op β * E1.op α)
        = ∑ α : Fin E1.rank, (E1.op α)ᴴ * ((∑ β : Fin E2.rank, (E2.op β)ᴴ * E2.op β) * E1.op α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ∑ α : Fin E1.rank, (E1.op α)ᴴ * E1.op α := by
          simp only [E2.isTP, Matrix.one_mul]
      _ = 1 := E1.isTP

/-- Segment composition `E_{b + len} ∘ ⋯ ∘ E_{b + 1}` of a `T`-step CPTP circuit. -/
def segmentAux {T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (steps : Fin T → ComplexKrausChannel ι) (b : ℕ) :
    (len : ℕ) → b + len ≤ T → ComplexKrausChannel ι
  | 0, _ => ComplexKrausChannel.id ι
  | len + 1, h =>
      ComplexKrausChannel.comp (steps ⟨b + len, by omega⟩) (segmentAux steps b len (by omega))

/-- Full composed circuit channel `Φ = E_T ∘ ⋯ ∘ E_1`. -/
def circuit {T : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (steps : Fin T → ComplexKrausChannel ι) : ComplexKrausChannel ι :=
  segmentAux steps 0 T (by omega)

end ComplexKrausChannel

/-- Bipartite Liouville superoperator matrix `M_K = ∑_α K_α ⊗ K_α*` in the doubled ordering
    `(H_{sL} ⊗ H_{sR}) ⊗ (H_{cL} ⊗ H_{cR})`. -/
def bipartiteLiouvilleMat {r Ds Dc : ℕ}
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) :
    Matrix ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc))
           ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩ =>
    ∑ α : Fin r, K α (a1, i1) (b1, j1) * star (K α (a2, i2) (b2, j2))

theorem bipartiteLiouvilleMat_id (Ds Dc : ℕ) :
    bipartiteLiouvilleMat (ComplexKrausChannel.id (Fin Ds × Fin Dc)).op = 1 := by
  ext ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩
  unfold bipartiteLiouvilleMat ComplexKrausChannel.id
  dsimp only
  rw [Fin.sum_univ_one]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a1 = b1 ∧ i1 = j1
  · by_cases h2 : a2 = b2 ∧ i2 = j2
    · simp [h1.1, h1.2, h2.1, h2.2]
    · simp [h1, h2]
  · have hnot : ¬ ((a1 = b1 ∧ a2 = b2) ∧ i1 = j1 ∧ i2 = j2) := fun h => h1 ⟨h.1.1, h.2.1⟩
    simp [h1, hnot]

theorem bipartiteLiouvilleMat_comp {Ds Dc : ℕ}
    (E2 E1 : ComplexKrausChannel (Fin Ds × Fin Dc)) :
    bipartiteLiouvilleMat (E2.comp E1).op =
      bipartiteLiouvilleMat E2.op * bipartiteLiouvilleMat E1.op := by
  ext ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨c1, c2⟩, ⟨k1, k2⟩⟩
  dsimp only [bipartiteLiouvilleMat, ComplexKrausChannel.comp]
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hmul : ∀ (β : Fin E2.rank) (α : Fin E1.rank),
      (E2.op β * E1.op α) (a1, i1) (c1, k1) * star ((E2.op β * E1.op α) (a2, i2) (c2, k2)) =
      ∑ p : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
        (E2.op β (a1, i1) (p.1.1, p.2.1) * star (E2.op β (a2, i2) (p.1.2, p.2.2))) *
        (E1.op α (p.1.1, p.2.1) (c1, k1) * star (E1.op α (p.1.2, p.2.2) (c2, k2))) := by
    intro β α
    let e : ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) ≃ (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc) :=
      { toFun := fun ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩ => ((b1, j1), (b2, j2))
        invFun := fun ⟨⟨b1, j1⟩, ⟨b2, j2⟩⟩ => ((b1, b2), (j1, j2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, star_sum, star_mul', e, Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => by ring
  simp_rw [hmul]
  calc ∑ β : Fin E2.rank, ∑ α : Fin E1.rank, ∑ p : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
          (E2.op β (a1, i1) (p.1.1, p.2.1) * star (E2.op β (a2, i2) (p.1.2, p.2.2))) *
          (E1.op α (p.1.1, p.2.1) (c1, k1) * star (E1.op α (p.1.2, p.2.2) (c2, k2)))
      = ∑ β : Fin E2.rank, ∑ p : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc), ∑ α : Fin E1.rank,
          (E2.op β (a1, i1) (p.1.1, p.2.1) * star (E2.op β (a2, i2) (p.1.2, p.2.2))) *
          (E1.op α (p.1.1, p.2.1) (c1, k1) * star (E1.op α (p.1.2, p.2.2) (c2, k2))) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc), ∑ β : Fin E2.rank, ∑ α : Fin E1.rank,
          (E2.op β (a1, i1) (p.1.1, p.2.1) * star (E2.op β (a2, i2) (p.1.2, p.2.2))) *
          (E1.op α (p.1.1, p.2.1) (c1, k1) * star (E1.op α (p.1.2, p.2.2) (c2, k2))) :=
        Finset.sum_comm
    _ = ∑ p : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
          (∑ β : Fin E2.rank, E2.op β (a1, i1) (p.1.1, p.2.1) * star (E2.op β (a2, i2) (p.1.2, p.2.2))) *
          (∑ α : Fin E1.rank, E1.op α (p.1.1, p.2.1) (c1, k1) * star (E1.op α (p.1.2, p.2.2) (c2, k2))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => (Finset.mul_sum _ _ _).symm

/-- **Complex Universal CPTP Choi–Frobenius Bound (`complex_cptp_liouville_frob_sq_le_dim_sq`)**:
    For EVERY complex CPTP channel `E` on `H_s ⊗ H_c` (`dim = D_s D_c`), its Liouville
    superoperator `M_E = ∑_α K_α ⊗ K_α*` obeys `‖M_E‖_F^2 = ∑_{α, β} |Tr(K_α† K_β)|^2 ≤ (D_s D_c)^2`. -/
theorem complex_cptp_liouville_frob_sq_le_dim_sq {Ds Dc : ℕ}
    (E : ComplexKrausChannel (Fin Ds × Fin Dc)) :
    frobNormSqC (bipartiteLiouvilleMat E.op) ≤ ((Ds * Dc : ℕ) : ℝ) ^ 2 := by
  let e : ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) ≃ (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc) :=
    { toFun := fun ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ => ((a1, i1), (a2, i2))
      invFun := fun ⟨⟨a1, i1⟩, ⟨a2, i2⟩⟩ => ((a1, a2), (i1, i2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hIdentity :
      ((frobNormSqC (bipartiteLiouvilleMat E.op) : ℝ) : ℂ) =
        ∑ α : Fin E.rank, ∑ β : Fin E.rank,
          ((‖Matrix.trace ((E.op α)ᴴ * E.op β)‖ ^ 2 : ℝ) : ℂ) := by
    unfold frobNormSqC
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have hnorm : ∀ (p1 p2 : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)),
        ((‖bipartiteLiouvilleMat E.op p1 p2‖ ^ 2 : ℝ) : ℂ) =
        ∑ α : Fin E.rank, ∑ β : Fin E.rank,
          (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
          (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2)) := by
      intro ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩
      rw [← star_mul_self_eq_norm_sq]
      dsimp only [bipartiteLiouvilleMat, e, Equiv.coe_fn_mk]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [star_mul', star_star]
      ring
    simp_rw [hnorm]
    calc ∑ p1, ∑ p2, ∑ α : Fin E.rank, ∑ β : Fin E.rank,
            (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
            (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2))
        = ∑ p1, ∑ α : Fin E.rank, ∑ p2, ∑ β : Fin E.rank,
            (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
            (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin E.rank, ∑ p1, ∑ p2, ∑ β : Fin E.rank,
            (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
            (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2)) :=
          Finset.sum_comm
      _ = ∑ α : Fin E.rank, ∑ p1, ∑ β : Fin E.rank, ∑ p2,
            (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
            (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin E.rank, ∑ β : Fin E.rank, ∑ p1, ∑ p2,
            (star (E.op α (e p1).1 (e p2).1) * E.op β (e p1).1 (e p2).1) *
            (E.op α (e p1).2 (e p2).2 * star (E.op β (e p1).2 (e p2).2)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin E.rank, ∑ β : Fin E.rank,
            ((‖Matrix.trace ((E.op α)ᴴ * E.op β)‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [← Equiv.sum_comp e.symm]
          simp_rw [← Equiv.sum_comp e.symm, Equiv.apply_symm_apply]
          rw [Fintype.sum_prod_type]
          have hinner_split : ∀ x1 : Fin Ds × Fin Dc, ∀ x2 : Fin Ds × Fin Dc,
              ∑ y : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc),
                (star (E.op α x1 y.1) * E.op β x1 y.1) * (E.op α x2 y.2 * star (E.op β x2 y.2)) =
              ∑ y1 : Fin Ds × Fin Dc, ∑ y2 : Fin Ds × Fin Dc,
                (star (E.op α x1 y1) * E.op β x1 y1) * (E.op α x2 y2 * star (E.op β x2 y2)) :=
            fun _ _ => Fintype.sum_prod_type _
          simp_rw [hinner_split]
          have hfact :
              (∑ x1 : Fin Ds × Fin Dc, ∑ x2 : Fin Ds × Fin Dc,
                ∑ y1 : Fin Ds × Fin Dc, ∑ y2 : Fin Ds × Fin Dc,
                  (star (E.op α x1 y1) * E.op β x1 y1) * (E.op α x2 y2 * star (E.op β x2 y2))) =
              (∑ x1 : Fin Ds × Fin Dc, ∑ y1 : Fin Ds × Fin Dc, star (E.op α x1 y1) * E.op β x1 y1) *
              (∑ x2 : Fin Ds × Fin Dc, ∑ y2 : Fin Ds × Fin Dc, E.op α x2 y2 * star (E.op β x2 y2)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [Finset.mul_sum]
          rw [hfact]
          have htr : Matrix.trace ((E.op α)ᴴ * E.op β) =
              ∑ x : Fin Ds × Fin Dc, ∑ y : Fin Ds × Fin Dc, star (E.op α x y) * E.op β x y := by
            unfold Matrix.trace
            simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
            exact Finset.sum_comm
          have htr_conj : star (Matrix.trace ((E.op α)ᴴ * E.op β)) =
              ∑ x : Fin Ds × Fin Dc, ∑ y : Fin Ds × Fin Dc, E.op α x y * star (E.op β x y) := by
            rw [htr, star_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [star_sum]
            refine Finset.sum_congr rfl fun y _ => by simp [star_mul', mul_comm]
          rw [← htr, ← htr_conj, mul_star_self_eq_norm_sq]
  have hReal : frobNormSqC (bipartiteLiouvilleMat E.op) =
      ∑ α : Fin E.rank, ∑ β : Fin E.rank, ‖Matrix.trace ((E.op α)ᴴ * E.op β)‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [hIdentity, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun α _ => (Complex.ofReal_sum _ _).symm
  rw [hReal]
  have hCS : ∀ α β : Fin E.rank,
      ‖Matrix.trace ((E.op α)ᴴ * E.op β)‖ ^ 2 ≤ frobNormSqC (E.op α) * frobNormSqC (E.op β) := by
    intro α β
    have htr : Matrix.trace ((E.op α)ᴴ * E.op β) =
        ∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), star (E.op α p.1 p.2) * E.op β p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      unfold Matrix.trace
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_comm
    rw [htr]
    have h1 := complex_cauchy_schwarz_norm Finset.univ
      (fun p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc) => E.op α p.1 p.2)
      (fun p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc) => E.op β p.1 p.2)
    have hsq := mul_self_le_mul_self (norm_nonneg _) h1
    have hfa : (∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), ‖E.op α p.1 p.2‖ ^ 2) =
        frobNormSqC (E.op α) := Fintype.sum_prod_type _
    have hfb : (∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), ‖E.op β p.1 p.2‖ ^ 2) =
        frobNormSqC (E.op β) := Fintype.sum_prod_type _
    rw [hfa, hfb] at hsq
    calc ‖∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), star (E.op α p.1 p.2) * E.op β p.1 p.2‖ ^ 2
        = ‖∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), star (E.op α p.1 p.2) * E.op β p.1 p.2‖ *
          ‖∑ p : (Fin Ds × Fin Dc) × (Fin Ds × Fin Dc), star (E.op α p.1 p.2) * E.op β p.1 p.2‖ := sq _
      _ ≤ (Real.sqrt (frobNormSqC (E.op α)) * Real.sqrt (frobNormSqC (E.op β))) *
          (Real.sqrt (frobNormSqC (E.op α)) * Real.sqrt (frobNormSqC (E.op β))) := hsq
      _ = (Real.sqrt (frobNormSqC (E.op α)) * Real.sqrt (frobNormSqC (E.op α))) *
          (Real.sqrt (frobNormSqC (E.op β)) * Real.sqrt (frobNormSqC (E.op β))) := by ring
      _ = frobNormSqC (E.op α) * frobNormSqC (E.op β) := by
          rw [Real.mul_self_sqrt (frobNormSqC_nonneg _), Real.mul_self_sqrt (frobNormSqC_nonneg _)]
  have hSumFrob : ∑ α : Fin E.rank, frobNormSqC (E.op α) = ((Ds * Dc : ℕ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    calc ∑ α : Fin E.rank, ((frobNormSqC (E.op α) : ℝ) : ℂ)
        = ∑ α : Fin E.rank, Matrix.trace ((E.op α)ᴴ * E.op α) :=
          Finset.sum_congr rfl fun α _ => frobNormSqC_eq_trace_conjTranspose_mul (E.op α)
      _ = Matrix.trace (∑ α : Fin E.rank, (E.op α)ᴴ * E.op α) := (Matrix.trace_sum _ _).symm
      _ = Matrix.trace (1 : Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) := by rw [E.isTP]
      _ = (((Ds * Dc : ℕ) : ℝ) : ℂ) := by simp [Matrix.trace_one]
  calc ∑ α : Fin E.rank, ∑ β : Fin E.rank, ‖Matrix.trace ((E.op α)ᴴ * E.op β)‖ ^ 2
      ≤ ∑ α : Fin E.rank, ∑ β : Fin E.rank, frobNormSqC (E.op α) * frobNormSqC (E.op β) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hCS α β
    _ = (∑ α : Fin E.rank, frobNormSqC (E.op α)) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ = ((Ds * Dc : ℕ) : ℝ) ^ 2 := by rw [hSumFrob]

/-- Clean acceptance bias observable `O_acc^(s) = diag(2 · 1_{acc(a)} - 1) = (-Z_1) ⊗ I_{s-1}`. -/
def accObservable {Ds : ℕ} (acc : Fin Ds → Bool) : Matrix (Fin Ds) (Fin Ds) ℂ :=
  Matrix.diagonal (fun a => if acc a then (1 : ℂ) else -1)

theorem accObservable_isHermitian {Ds : ℕ} (acc : Fin Ds → Bool) :
    (accObservable acc).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, accObservable, Matrix.diagonal_apply]
  by_cases h : b = a
  · subst h; simp only [↓reduceIte]; cases acc b <;> simp
  · simp [h, Ne.symm h]

/-- Normalized vectorization `|ψ_out^(s)⟩ = D_s^{-1/2} vec(O)` on `H_{sL} ⊗ H_{sR}`. -/
noncomputable def psiOutVec {Ds : ℕ} (O : Matrix (Fin Ds) (Fin Ds) ℂ) : Fin Ds × Fin Ds → ℂ :=
  fun ⟨a1, a2⟩ => (((Real.sqrt Ds : ℝ) : ℂ)⁻¹) * O a1 a2

theorem psiOutVec_accObservable_norm_sq {Ds : ℕ} (hDs : 0 < Ds) (acc : Fin Ds → Bool) :
    ∑ p : Fin Ds × Fin Ds, ‖psiOutVec (accObservable acc) p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type]
  have hsqrt_pos : 0 < Real.sqrt (Ds : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDs)
  have hterm : ∀ a1 : Fin Ds,
      ∑ a2 : Fin Ds, ‖psiOutVec (accObservable acc) (a1, a2)‖ ^ 2 = ((Ds : ℝ))⁻¹ := by
    intro a1
    rw [Finset.sum_eq_single a1]
    · simp only [psiOutVec, accObservable, Matrix.diagonal_apply, ↓reduceIte, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
      have hsign : ‖if acc a1 then (1 : ℂ) else -1‖ = 1 := by cases acc a1 <;> simp
      rw [hsign, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg Ds)]
    · intro a2 _ hne
      simp [psiOutVec, accObservable, hne.symm]
    · intro ha1; exact absurd (Finset.mem_univ a1) ha1
  simp_rw [hterm]
  simp [hDs.ne']

/-- Doubled-catalyst operator contraction `⟨ψ_out^(s)| M |s_0, s_0⟩` acting on `H_{cL} ⊗ H_{cR}`. -/
def doubledCatalystContract {Ds Dc : ℕ}
    (M : Matrix ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc))
                ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) ℂ)
    (psiOut : Fin Ds × Fin Ds → ℂ) (s0 : Fin Ds) :
    Matrix (Fin Dc × Fin Dc) (Fin Dc × Fin Dc) ℂ :=
  fun ic jc => ∑ p : Fin Ds × Fin Ds, star (psiOut p) * M (p, ic) ((s0, s0), jc)

/-- Maximally entangled EPR projector `|Φ^+⟩⟨Φ^+|_{CR}` on `H_C ⊗ H_R`. -/
noncomputable def eprProj (Dc : ℕ) : Matrix (Fin Dc × Fin Dc) (Fin Dc × Fin Dc) ℂ :=
  fun ⟨i1, r1⟩ ⟨i2, r2⟩ => if i1 = r1 ∧ i2 = r2 then ((Dc : ℂ)⁻¹) else 0

/-- Extension `K ⊗ I_R` of an operator `K` on `H_s ⊗ H_c` to `H_s ⊗ H_c ⊗ H_R`. -/
def kronIdR {Ds Dc : ℕ} (K : Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) :
    Matrix (Fin Ds × (Fin Dc × Fin Dc)) (Fin Ds × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨a1, ⟨i1, r1⟩⟩ ⟨a2, ⟨i2, r2⟩⟩ => if r1 = r2 then K (a1, i1) (a2, i2) else 0

/-- Product operator `O ⊗ |Φ^+⟩⟨Φ^+|_{CR}` on `H_s ⊗ H_c ⊗ H_R`. -/
noncomputable def obsTensorEPR {Ds : ℕ} (O : Matrix (Fin Ds) (Fin Ds) ℂ) (Dc : ℕ) :
    Matrix (Fin Ds × (Fin Dc × Fin Dc)) (Fin Ds × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨a1, p1⟩ ⟨a2, p2⟩ => O a1 a2 * eprProj Dc p1 p2

/-- Initial EPR-catalytic state `|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|_{CR}` on `H_s ⊗ H_c ⊗ H_R`. -/
noncomputable def initStateEPR {Ds : ℕ} (s0 : Fin Ds) (Dc : ℕ) :
    Matrix (Fin Ds × (Fin Dc × Fin Dc)) (Fin Ds × (Fin Dc × Fin Dc)) ℂ :=
  obsTensorEPR (fun a1 a2 => if a1 = s0 ∧ a2 = s0 then 1 else 0) Dc

/-- Output state `(Φ ⊗ Id_R)(|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|_{CR})` of Kraus channel `K`. -/
noncomputable def channelApplyEPR {r Ds Dc : ℕ}
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) (s0 : Fin Ds) :
    Matrix (Fin Ds × (Fin Dc × Fin Dc)) (Fin Ds × (Fin Dc × Fin Dc)) ℂ :=
  ∑ α : Fin r, kronIdR (K α) * initStateEPR s0 Dc * (kronIdR (K α))ᴴ

private lemma channelApplyEPR_apply {r Ds Dc : ℕ}
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) (s0 : Fin Ds)
    (a1 a2 : Fin Ds) (i1 r1 i2 r2 : Fin Dc) :
    channelApplyEPR K s0 (a1, (i1, r1)) (a2, (i2, r2)) =
      ((Dc : ℂ)⁻¹) * ∑ α : Fin r, K α (a1, i1) (s0, r1) * star (K α (a2, i2) (s0, r2)) := by
  unfold channelApplyEPR
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s0]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single r2]
    · rw [Finset.sum_eq_single r2]
      · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s0]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single r1]
          · rw [Finset.sum_eq_single r1]
            · simp only [kronIdR, Matrix.conjTranspose_apply, initStateEPR, obsTensorEPR,
                eprProj, ↓reduceIte, and_self, one_mul]
              ring
            · intro q1 _ hq1
              simp [kronIdR, initStateEPR, obsTensorEPR, eprProj, hq1.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j1 _ hj1
            exact Finset.sum_eq_zero fun q1 _ => by
              by_cases h : r1 = q1
              · subst h; simp [initStateEPR, obsTensorEPR, eprProj, hj1]
              · simp [kronIdR, h]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b1 _ hb1
          exact Finset.sum_eq_zero fun _ _ => by
            simp [initStateEPR, obsTensorEPR, hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q2 _ hq2
        simp [kronIdR, Matrix.conjTranspose_apply, hq2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j2 _ hj2
      exact Finset.sum_eq_zero fun q2 _ => by
        by_cases h : r2 = q2
        · subst h
          have h0 : (kronIdR (K α) * initStateEPR s0 Dc) (a1, (i1, r1)) (s0, (j2, r2)) = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun _ _ => by
              simp [initStateEPR, obsTensorEPR, eprProj, hj2]
          rw [h0, zero_mul]
        · simp [kronIdR, Matrix.conjTranspose_apply, h]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b2 _ hb2
    exact Finset.sum_eq_zero fun p2 _ => by
      have h0 : (kronIdR (K α) * initStateEPR s0 Dc) (a1, (i1, r1)) (b2, p2) = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun _ _ => by
          simp [initStateEPR, obsTensorEPR, hb2]
      rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem channelApplyEPR_isHermitian {r Ds Dc : ℕ}
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ) (s0 : Fin Ds) :
    (channelApplyEPR K s0).IsHermitian := by
  ext ⟨a1, ⟨i1, r1⟩⟩ ⟨a2, ⟨i2, r2⟩⟩
  simp only [Matrix.conjTranspose_apply, channelApplyEPR_apply, star_mul', star_sum, star_star]
  have hinv : star ((Dc : ℂ)⁻¹) = ((Dc : ℂ)⁻¹) := by simp
  rw [hinv]
  congr 1
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

theorem obsTensorEPR_isHermitian {Ds Dc : ℕ} {O : Matrix (Fin Ds) (Fin Ds) ℂ}
    (hO : O.IsHermitian) :
    (obsTensorEPR O Dc).IsHermitian := by
  ext ⟨a1, ⟨i1, r1⟩⟩ ⟨a2, ⟨i2, r2⟩⟩
  simp only [Matrix.conjTranspose_apply, obsTensorEPR, eprProj, star_mul']
  have h1 : star (O a2 a1) = O a1 a2 := by
    have := congrFun (congrFun hO a1) a2
    simpa [Matrix.conjTranspose_apply] using this
  rw [h1]
  by_cases h : i2 = r2 ∧ i1 = r1
  · simp [h.1, h.2]
  · have h' : ¬ (i1 = r1 ∧ i2 = r2) := fun ⟨x, y⟩ => h ⟨y, x⟩
    simp [h, h']

/-- **Stage 1 Main Identity (`doubled_catalyst_liouville_trace_eq_epr_fidelity`)**:
    For ANY Kraus channel `Φ(ρ) = ∑_α K_α ρ K_α†` on `H_s ⊗ H_c` (`D_s, D_c > 0`) and ANY
    Hermitian clean observable `O`, the normalized `DQC` doubled-catalyst trace equals the exact
    weighted EPR entanglement fidelity:
    `(√D_s / D_c^2) Tr_{D_c^2}(⟨ψ_out^(s)| M_Φ |s_0, s_0⟩)
      = Tr((O ⊗ |Φ^+⟩⟨Φ^+|_{CR}) (Φ ⊗ Id_R)(|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|_{CR}))`. -/
theorem doubled_catalyst_liouville_trace_eq_epr_fidelity
    {r Ds Dc : ℕ} (hDs : 0 < Ds) (_hDc : 0 < Dc)
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ)
    (s0 : Fin Ds) (O : Matrix (Fin Ds) (Fin Ds) ℂ) (hO : O.IsHermitian) :
    (((Real.sqrt Ds : ℝ) / ((Dc : ℝ) ^ 2) : ℝ) : ℂ) *
      Matrix.trace (doubledCatalystContract (bipartiteLiouvilleMat K) (psiOutVec O) s0) =
    Matrix.trace (obsTensorEPR O Dc * channelApplyEPR K s0) := by
  have hsqrt_ne : ((Real.sqrt (Ds : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDs)).ne'
  have hHerm : ∀ a1 a2 : Fin Ds, star (O a1 a2) = O a2 a1 := fun a1 a2 => by
    have := congrFun (congrFun hO a2) a1
    simpa [Matrix.conjTranspose_apply] using this
  let S_core : ℂ :=
    ∑ p : Fin Ds × Fin Ds, O p.2 p.1 *
      ∑ ic : Fin Dc × Fin Dc, ∑ α : Fin r,
        K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2))
  have hLHS :
      (((Real.sqrt Ds : ℝ) / ((Dc : ℝ) ^ 2) : ℝ) : ℂ) *
        Matrix.trace (doubledCatalystContract (bipartiteLiouvilleMat K) (psiOutVec O) s0) =
      ((Dc : ℂ) ^ 2)⁻¹ * S_core := by
    unfold Matrix.trace doubledCatalystContract bipartiteLiouvilleMat psiOutVec
    simp only [Matrix.diag]
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_mul_inv,
      mul_comm ((Real.sqrt (Ds : ℝ) : ℝ) : ℂ), mul_assoc, Finset.mul_sum]
    congr 1
    calc ∑ ic : Fin Dc × Fin Dc,
            ((Real.sqrt (Ds : ℝ) : ℝ) : ℂ) *
              ∑ p : Fin Ds × Fin Ds,
                star ((((Real.sqrt (Ds : ℝ) : ℝ) : ℂ)⁻¹) * O p.1 p.2) *
                  ∑ α : Fin r, K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2))
        = ∑ ic : Fin Dc × Fin Dc, ∑ p : Fin Ds × Fin Ds,
            O p.2 p.1 * ∑ α : Fin r, K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2)) := by
          refine Finset.sum_congr rfl fun ic _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [star_mul', hHerm p.1 p.2]
          have hst : star (((Real.sqrt (Ds : ℝ) : ℝ) : ℂ)⁻¹) = (((Real.sqrt (Ds : ℝ) : ℝ) : ℂ)⁻¹) := by simp
          rw [hst]
          calc ((Real.sqrt (Ds : ℝ) : ℝ) : ℂ) *
                  (((((Real.sqrt (Ds : ℝ) : ℝ) : ℂ)⁻¹) * O p.2 p.1) *
                    ∑ α : Fin r, K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2)))
              = (((Real.sqrt (Ds : ℝ) : ℝ) : ℂ) * (((Real.sqrt (Ds : ℝ) : ℝ) : ℂ)⁻¹)) *
                  (O p.2 p.1 * ∑ α : Fin r, K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2))) := by
                ring
            _ = O p.2 p.1 * ∑ α : Fin r, K α (p.1, ic.1) (s0, ic.1) * star (K α (p.2, ic.2) (s0, ic.2)) := by
                rw [mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = S_core := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hRHS : Matrix.trace (obsTensorEPR O Dc * channelApplyEPR K s0) = ((Dc : ℂ) ^ 2)⁻¹ * S_core := by
    unfold Matrix.trace
    simp only [Matrix.diag]
    rw [Fintype.sum_prod_type]
    have hdiag : ∀ a2 : Fin Ds,
        ∑ p2 : Fin Dc × Fin Dc, (obsTensorEPR O Dc * channelApplyEPR K s0) (a2, p2) (a2, p2) =
        ((Dc : ℂ) ^ 2)⁻¹ * ∑ a1 : Fin Ds, O a2 a1 *
          ∑ i2 : Fin Dc, ∑ i1 : Fin Dc, ∑ α : Fin r,
            K α (a1, i1) (s0, i1) * star (K α (a2, i2) (s0, i2)) := by
      intro a2
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i2 : Fin Dc,
          ∑ r2 : Fin Dc, (obsTensorEPR O Dc * channelApplyEPR K s0) (a2, (i2, r2)) (a2, (i2, r2)) =
          ((Dc : ℂ) ^ 2)⁻¹ * ∑ a1 : Fin Ds, O a2 a1 *
            ∑ i1 : Fin Dc, ∑ α : Fin r, K α (a1, i1) (s0, i1) * star (K α (a2, i2) (s0, i2)) := by
        intro i2
        rw [Finset.sum_eq_single i2]
        · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.sum_eq_single i1]
          · simp only [obsTensorEPR, eprProj, ↓reduceIte, and_self, channelApplyEPR_apply]
            ring
          · intro r1 _ hr1; simp [obsTensorEPR, eprProj, hr1.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r2 _ hr2
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun _ _ => by simp [obsTensorEPR, eprProj, hr2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a1 _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hdiag, ← Finset.mul_sum]
    congr 1
    dsimp only [S_core]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hLHS, hRHS]

/-- Schatten-1 trace norm `‖Δ‖_1 = ∑_i |λ_i(Δ)|` of a Hermitian complex matrix `Δ`. -/
noncomputable def hermitianTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian) : ℝ :=
  ∑ i : ι, |hΔ.eigenvalues i|

private lemma isHermitian_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  refine h.trans ?_
  congr 1

/-- Schatten-1 / operator-norm trace duality for Hermitian `Δ` against any observable `M`
    with numerical radius `|⟨v, M v⟩| ≤ ‖v‖_2^2`. -/
theorem norm_trace_mul_le_hermitianTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian)
    (hM : ∀ v : ι → ℂ, ‖∑ x : ι, ∑ y : ι, star (v x) * M x y * v y‖ ≤ ∑ x : ι, ‖v x‖ ^ 2) :
    ‖Matrix.trace (M * Δ)‖ ≤ hermitianTraceNorm hΔ := by
  let U : Matrix ι ι ℂ := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  have hSpec : Δ = U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hΔ
  have hTrace : Matrix.trace (M * Δ) =
      ∑ i : ι, (Uᴴ * M * U) i i * (hΔ.eigenvalues i : ℂ) := by
    conv_lhs => rw [hSpec]
    calc Matrix.trace (M * (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ))
        = Matrix.trace ((M * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (M * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)))) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᴴ * M * U) * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (Uᴴ * M * U) i i * (hΔ.eigenvalues i : ℂ) := by
          unfold Matrix.trace
          simp only [Matrix.diag, Matrix.mul_diagonal]
  rw [hTrace]
  calc ‖∑ i : ι, (Uᴴ * M * U) i i * (hΔ.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖(Uᴴ * M * U) i i * (hΔ.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖(Uᴴ * M * U) i i‖ * |hΔ.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hΔ.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hdiag : (Uᴴ * M * U) i i = ∑ x : ι, ∑ y : ι, star (U x i) * M x y * U y i := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hdiag]
        calc ‖∑ x : ι, ∑ y : ι, star (U x i) * M x y * U y i‖
            ≤ ∑ x : ι, ‖U x i‖ ^ 2 := hM (fun x => U x i)
          _ = 1 := unitary_col_norm_sq hU_mul i
    _ = hermitianTraceNorm hΔ := by simp [hermitianTraceNorm]

/-- Numerical radius bound `|⟨v, (O_acc^(s) ⊗ |Φ^+⟩⟨Φ^+|_{CR}) v⟩| ≤ ‖v‖_2^2`. -/
theorem obsTensorEPR_accObservable_num_radius_le_one {Ds Dc : ℕ} (hDc : 0 < Dc)
    (acc : Fin Ds → Bool) (v : Fin Ds × (Fin Dc × Fin Dc) → ℂ) :
    ‖∑ x : Fin Ds × (Fin Dc × Fin Dc), ∑ y : Fin Ds × (Fin Dc × Fin Dc),
        star (v x) * obsTensorEPR (accObservable acc) Dc x y * v y‖ ≤
      ∑ x : Fin Ds × (Fin Dc × Fin Dc), ‖v x‖ ^ 2 := by
  have hDc_pos : (0 : ℝ) < (Dc : ℝ) := Nat.cast_pos.mpr hDc
  have hquad :
      ∑ x : Fin Ds × (Fin Dc × Fin Dc), ∑ y : Fin Ds × (Fin Dc × Fin Dc),
        star (v x) * obsTensorEPR (accObservable acc) Dc x y * v y =
      ∑ a : Fin Ds,
        (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹ *
          ((‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i1 r1 : Fin Dc,
        ∑ y : Fin Ds × (Fin Dc × Fin Dc),
          star (v (a, (i1, r1))) * obsTensorEPR (accObservable acc) Dc (a, (i1, r1)) y * v y =
        if i1 = r1 then
          (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹) *
            star (v (a, (i1, i1))) * ∑ r2 : Fin Dc, v (a, (r2, r2))
        else 0 := by
      intro i1 r1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type]
        by_cases hir : i1 = r1
        · subst hir
          simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.sum_eq_single i2]
          · simp only [obsTensorEPR, accObservable, Matrix.diagonal_apply, eprProj, ↓reduceIte,
              and_self]
            ring
          · intro r2 _ hr2; simp [obsTensorEPR, eprProj, hr2.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hir, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [obsTensorEPR, eprProj, hir]
      · intro a2 _ ha2
        exact Finset.sum_eq_zero fun _ _ => by
          simp [obsTensorEPR, accObservable, ha2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    calc ∑ i1 : Fin Dc, ∑ r1 : Fin Dc,
            (if i1 = r1 then
              (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹) *
                star (v (a, (i1, i1))) * ∑ r2 : Fin Dc, v (a, (r2, r2))
            else 0)
        = ∑ i1 : Fin Dc,
            (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹) *
              star (v (a, (i1, i1))) * ∑ r2 : Fin Dc, v (a, (r2, r2)) := by
          refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.sum_eq_single i1]
          · simp
          · intro r1 _ hr1; simp [hr1.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹ *
            ((∑ i1 : Fin Dc, star (v (a, (i1, i1)))) * (∑ r2 : Fin Dc, v (a, (r2, r2))))) := by
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i1 _ => by ring
      _ = (if acc a then (1 : ℂ) else -1) * ((Dc : ℂ)⁻¹ *
            ((‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← star_sum, star_mul_self_eq_norm_sq]
  rw [hquad]
  calc ‖∑ a : Fin Ds, (if acc a then (1 : ℂ) else -1) *
            ((Dc : ℂ)⁻¹ * ((‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ∑ a : Fin Ds, ‖(if acc a then (1 : ℂ) else -1) *
            ((Dc : ℂ)⁻¹ * ((‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ a : Fin Ds, (Dc : ℝ)⁻¹ * ‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsign : ‖if acc a then (1 : ℂ) else -1‖ = 1 := by cases acc a <;> simp
        rw [norm_mul, hsign, one_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ a : Fin Ds, ∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hcs := complex_cauchy_schwarz_norm (Finset.univ : Finset (Fin Dc))
          (fun _ => (1 : ℂ)) (fun r => v (a, (r, r)))
        simp only [star_one, one_mul, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
        have hsq := mul_self_le_mul_self (norm_nonneg _) hcs
        have hbound : ‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2 ≤
            (Dc : ℝ) * ∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2 := by
          calc ‖∑ r : Fin Dc, v (a, (r, r))‖ ^ 2
              = ‖∑ r : Fin Dc, v (a, (r, r))‖ * ‖∑ r : Fin Dc, v (a, (r, r))‖ := sq _
            _ ≤ (Real.sqrt (Dc : ℝ) * Real.sqrt (∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2)) *
                (Real.sqrt (Dc : ℝ) * Real.sqrt (∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2)) := hsq
            _ = (Real.sqrt (Dc : ℝ) * Real.sqrt (Dc : ℝ)) *
                (Real.sqrt (∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2) *
                  Real.sqrt (∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2)) := by ring
            _ = (Dc : ℝ) * ∑ r : Fin Dc, ‖v (a, (r, r))‖ ^ 2 := by
                rw [Real.mul_self_sqrt hDc_pos.le,
                  Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hDc_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hDc_pos.ne', one_mul] at hmul
    _ ≤ ∑ x : Fin Ds × (Fin Dc × Fin Dc), ‖v x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (fun r _ => sq_nonneg ‖v (a, (i, r))‖) (Finset.mem_univ i)

/-- Exact ideal EPR observable value:
    `Tr((O_acc^(s) ⊗ |Φ^+⟩⟨Φ^+|_{CR}) (η ⊗ |Φ^+⟩⟨Φ^+|_{CR})) = 2 p_acc(η) - 1`. -/
theorem trace_obsTensorEPR_ideal {Ds Dc : ℕ} (hDc : 0 < Dc)
    (acc : Fin Ds → Bool) (η : Matrix (Fin Ds) (Fin Ds) ℂ)
    (hη_herm : η.IsHermitian) (hη_tr : Matrix.trace η = 1) :
    let p_acc : ℝ := (∑ a : Fin Ds, if acc a then η a a else 0).re
    Matrix.trace (obsTensorEPR (accObservable acc) Dc * obsTensorEPR η Dc) =
      ((2 * p_acc - 1 : ℝ) : ℂ) := by
  intro p_acc
  have hDc_ne : (Dc : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDc.ne'
  have hdiag_real : ∀ a : Fin Ds, η a a = ((η a a).re : ℂ) := fun a => by
    have h := congrFun (congrFun hη_herm a) a
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    exact Complex.ext rfl (by
      have him := congrArg Complex.im h
      simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  have hepr_sq : Matrix.trace (eprProj Dc * eprProj Dc) = 1 := by
    unfold Matrix.trace
    simp only [Matrix.diag]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i1 r1 : Fin Dc,
        (eprProj Dc * eprProj Dc) (i1, r1) (i1, r1) = if i1 = r1 then (Dc : ℂ)⁻¹ else 0 := by
      intro i1 r1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases h : i1 = r1
      · subst h
        simp only [↓reduceIte]
        have h2 : ∀ i2 : Fin Dc,
            ∑ r2 : Fin Dc, eprProj Dc (i1, i1) (i2, r2) * eprProj Dc (i2, r2) (i1, i1) =
              ((Dc : ℂ)⁻¹) ^ 2 := by
          intro i2
          rw [Finset.sum_eq_single i2]
          · simp [eprProj, sq]
          · intro r2 _ hr2; simp [eprProj, hr2.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        simp_rw [h2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
        rw [← mul_assoc, mul_inv_cancel₀ hDc_ne, one_mul]
      · simp only [h, ↓reduceIte]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [eprProj, h]
    simp_rw [h1]
    have h3 : ∀ i1 : Fin Dc, ∑ r1 : Fin Dc, (if i1 = r1 then (Dc : ℂ)⁻¹ else 0) = (Dc : ℂ)⁻¹ := by
      intro i1
      rw [Finset.sum_eq_single i1]
      · simp
      · intro r1 _ hr1; simp [hr1.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [h3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hDc_ne
  have hfact : Matrix.trace (obsTensorEPR (accObservable acc) Dc * obsTensorEPR η Dc) =
      Matrix.trace (accObservable acc * η) * Matrix.trace (eprProj Dc * eprProj Dc) := by
    unfold Matrix.trace
    simp only [Matrix.diag]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    dsimp only [obsTensorEPR]; ring
  rw [hfact, hepr_sq, mul_one]
  have htr_acc : Matrix.trace (accObservable acc * η) =
      2 * (∑ a : Fin Ds, if acc a then η a a else 0) - Matrix.trace η := by
    unfold Matrix.trace accObservable
    simp only [Matrix.diag, Matrix.diagonal_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases acc a
    · simp
    · simp; ring
  rw [htr_acc, hη_tr]
  have hsum_real : (∑ a : Fin Ds, if acc a then η a a else 0) = (p_acc : ℂ) := by
    dsimp only [p_acc]
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    cases acc a
    · simp
    · simp only [↓reduceIte]; exact hdiag_real a
  rw [hsum_real]
  push_cast
  ring

/-- **Stage 1 Corollary (`epr_catalytic_trace_norm_to_bias_error`)**:
    For ANY `ε`-EPR-catalytic Kraus channel `Φ` (`‖(Φ ⊗ Id_R)(|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|) -
    η ⊗ |Φ^+⟩⟨Φ^+|‖_1 ≤ ε`), the normalized `DQC` doubled-catalyst Liouville trace lies within
    `± ε` of `2 p_acc(η) - 1`. -/
theorem epr_catalytic_trace_norm_to_bias_error
    {r Ds Dc : ℕ} (hDs : 0 < Ds) (hDc : 0 < Dc)
    (K : Fin r → Matrix (Fin Ds × Fin Dc) (Fin Ds × Fin Dc) ℂ)
    (s0 : Fin Ds) (acc : Fin Ds → Bool)
    (η : Matrix (Fin Ds) (Fin Ds) ℂ) (hη_herm : η.IsHermitian) (hη_tr : Matrix.trace η = 1)
    (ε : ℝ)
    (hEPR : hermitianTraceNorm
      ((channelApplyEPR_isHermitian K s0).sub (obsTensorEPR_isHermitian hη_herm)) ≤ ε) :
    let p_acc : ℝ := (∑ a : Fin Ds, if acc a then η a a else 0).re
    let μ_ideal : ℂ :=
      (((Real.sqrt Ds : ℝ) / ((Dc : ℝ) ^ 2) : ℝ) : ℂ) *
        Matrix.trace (doubledCatalystContract (bipartiteLiouvilleMat K)
          (psiOutVec (accObservable acc)) s0)
    ‖μ_ideal - ((2 * p_acc - 1 : ℝ) : ℂ)‖ ≤ ε ∧
    |μ_ideal.re - (2 * p_acc - 1)| ≤ ε := by
  intro p_acc μ_ideal
  have hid := doubled_catalyst_liouville_trace_eq_epr_fidelity hDs hDc K s0
    (accObservable acc) (accObservable_isHermitian acc)
  have hideal := trace_obsTensorEPR_ideal hDc acc η hη_herm hη_tr
  have hdiff : μ_ideal - ((2 * p_acc - 1 : ℝ) : ℂ) =
      Matrix.trace (obsTensorEPR (accObservable acc) Dc *
        (channelApplyEPR K s0 - obsTensorEPR η Dc)) := by
    dsimp only [μ_ideal]
    rw [hid, ← hideal, mul_sub, Matrix.trace_sub]
  have hnorm : ‖μ_ideal - ((2 * p_acc - 1 : ℝ) : ℂ)‖ ≤ ε := by
    rw [hdiff]
    exact le_trans
      (norm_trace_mul_le_hermitianTraceNorm (obsTensorEPR (accObservable acc) Dc)
        ((channelApplyEPR_isHermitian K s0).sub (obsTensorEPR_isHermitian hη_herm))
        (obsTensorEPR_accObservable_num_radius_le_one hDc acc))
      hEPR
  refine ⟨hnorm, ?_⟩
  have hre : |μ_ideal.re - (2 * p_acc - 1)| = |(μ_ideal - ((2 * p_acc - 1 : ℝ) : ℂ)).re| := by
    simp
  rw [hre]
  exact le_trans (Complex.abs_re_le_norm _) hnorm

end Stage1DoubledCatalystTrace

/-! ### Stage 2: Exact Binomial–Chebyshev Coin Expansion & Complex Unitary Szegedy Walk -/

section Stage2BinomialChebyshevWalk

/-- Chebyshev polynomial of the first kind `T_j ∈ ℝ[X]` (`T_0 = 1`, `T_1 = X`,
    `T_{j+2} = 2 X T_{j+1} - T_j`). -/
noncomputable def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | j + 2 => 2 * Polynomial.X * chebPoly (j + 1) - chebPoly j

local instance : PvPCore.LinearOrderedCommRing ℝ := realLinearOrderedCommRing

/-- Exact bridge from `chebPoly` to `PvPCore.chebyshevT` over `ℝ`. -/
theorem chebPoly_eval_eq_pvpChebyshevT (x : ℝ) :
    ∀ j : ℕ, (chebPoly j).eval x = PvPCore.chebyshevT x j := by
  have hnat2 : (PvPCore.CommRingOps.natCast 2 : ℝ) = 2 := by
    rw [PvPCore.CommRingOps.natCast_succ, PvPCore.CommRingOps.natCast_succ,
      PvPCore.CommRingOps.natCast_zero]
    norm_num
  suffices h : ∀ j : ℕ,
      (chebPoly j).eval x = PvPCore.chebyshevT x j ∧
      (chebPoly (j + 1)).eval x = PvPCore.chebyshevT x (j + 1) from
    fun j => (h j).1
  intro j
  induction j with
  | zero =>
      exact ⟨by simp [chebPoly, PvPCore.chebyshevT], by simp [chebPoly, PvPCore.chebyshevT]⟩
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (2 * Polynomial.X * chebPoly (k + 1) - chebPoly k).eval x =
        PvPCore.CommRingOps.natCast 2 * x * PvPCore.chebyshevT x (k + 1) - PvPCore.chebyshevT x k
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, hnat2, ih.2, ih.1]

/-- Exact trigonometric identity `T_j(cos θ) = cos (j * θ)` for all `j : ℕ` and `θ : ℝ`. -/
theorem chebPoly_eval_cos (θ : ℝ) :
    ∀ j : ℕ, (chebPoly j).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
  suffices h : ∀ j : ℕ,
      (chebPoly j).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) ∧
      (chebPoly (j + 1)).eval (Real.cos θ) = Real.cos (((j + 1 : ℕ) : ℝ) * θ) from
    fun j => (h j).1
  intro j
  induction j with
  | zero =>
      exact ⟨by simp [chebPoly], by simp [chebPoly]⟩
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, ih.2, ih.1]
      have hadd := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
      have hsub := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
      have ha : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have hs : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [ha] at hadd; rw [hs] at hsub
      linarith

/-- Hamming weight `#{r | b r = true}` of a bitstring `b : Fin m → Bool`. -/
def coinWeight {m : ℕ} (b : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun r : Fin m => b r = true)).card

/-- Binomial walk step counter `j(b) = |wt(b) - k|` on `2k` fair coin flips. -/
def coinWalkSteps {k : ℕ} (b : Fin (2 * k) → Bool) : ℕ :=
  Int.natAbs ((coinWeight b : ℤ) - (k : ℤ))

/-- Prefix extraction of the first `2k` coin bits from the `2K`-qubit mixed coin register. -/
def prefixBits {K : ℕ} (k : Fin K) (b : Fin (2 * K) → Bool) : Fin (2 * k.val) → Bool :=
  fun r => b ⟨r.val, by have := k.isLt; have := r.isLt; omega⟩

/-- Reversible `DQC_1` counter `j(k, b) = |∑_{i < 2k} b_i - k| ∈ {0, …, K - 1}`. -/
def dqcCoinSteps {K : ℕ} (k : Fin K) (b : Fin (2 * K) → Bool) : ℕ :=
  coinWalkSteps (prefixBits k b)

theorem dqcCoinSteps_lt {K : ℕ} (k : Fin K) (b : Fin (2 * K) → Bool) :
    dqcCoinSteps k b < K := by
  unfold dqcCoinSteps coinWalkSteps coinWeight
  have hcard : (Finset.univ.filter (fun r : Fin (2 * k.val) => prefixBits k b r = true)).card ≤
      2 * k.val := by
    calc (Finset.univ.filter (fun r : Fin (2 * k.val) => prefixBits k b r = true)).card
        ≤ (Finset.univ : Finset (Fin (2 * k.val))).card := Finset.card_filter_le _ _
      _ = 2 * k.val := by simp
  have hk := k.isLt
  omega

private lemma prod_add_eq_sum_bool {m : ℕ} (f g : Fin m → ℂ) :
    ∏ r : Fin m, (f r + g r) =
      ∑ b : Fin m → Bool, ∏ r : Fin m, if b r then f r else g r := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Finset.univ_unique, Finset.sum_singleton]
  | succ m ih =>
      rw [Fin.prod_univ_castSucc, ih (fun r => f r.castSucc) (fun r => g r.castSucc)]
      let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
        { toFun := fun b => (fun r => b r.castSucc, b (Fin.last m))
          invFun := fun ⟨b0, bl⟩ => Fin.snoc b0 bl
          left_inv := fun b => by
            funext r; refine Fin.lastCases (by simp) (fun i => by simp) r
          right_inv := fun ⟨b0, bl⟩ => by ext r <;> simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk, Fintype.sum_bool, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring

private lemma sum_sign_bool_eq {k : ℕ} (b : Fin (2 * k) → Bool) :
    ∑ r : Fin (2 * k), (if b r then (1 : ℂ) else -1) =
      2 * (((coinWeight b : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
  have hpart :
      ∑ r : Fin (2 * k), (if b r then (1 : ℂ) else -1) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => b r = true), (1 : ℂ) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * k) => ¬ (b r = true)), (-1 : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * k) => b r = true)]
    congr 1
    · exact Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
    · exact Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
  rw [hpart]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one]
  have hcard :
      (Finset.univ.filter (fun r : Fin (2 * k) => b r = true)).card +
      (Finset.univ.filter (fun r : Fin (2 * k) => ¬ (b r = true))).card = 2 * k := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * k)))
      (fun r : Fin (2 * k) => b r = true) (fun _ => (1 : ℕ))
    simpa using hsum
  unfold coinWeight
  have hcardC :
      ((Finset.univ.filter (fun r : Fin (2 * k) => ¬ (b r = true))).card : ℂ) =
        (2 * (k : ℂ)) - ((Finset.univ.filter (fun r : Fin (2 * k) => b r = true)).card : ℂ) := by
    have h1 : ((Finset.univ.filter (fun r : Fin (2 * k) => b r = true)).card : ℂ) +
        ((Finset.univ.filter (fun r : Fin (2 * k) => ¬ (b r = true))).card : ℂ) = 2 * (k : ℂ) := by
      exact_mod_cast hcard
    linear_combination h1
  rw [hcardC]
  push_cast
  ring

/-- **Stage 2 Core Identity (`binomial_chebyshev_coin_expansion`)**:
    For all `k : ℕ` and `θ : ℝ`, Euler's formula over `ℂ` yields the exact coin-walk Chebyshev
    expansion:
    `((1 + cos θ) / 2)^k = (cos (θ / 2))^(2k) = 4^{-k} ∑_{b : Fin (2k) → Bool} cos(|wt(b) - k| · θ)
      = 4^{-k} ∑_{b : Fin (2k) → Bool} T_{|wt(b) - k|}(cos θ)`. -/
theorem binomial_chebyshev_coin_expansion (k : ℕ) (θ : ℝ) :
    ((1 + Real.cos θ) / 2) ^ k = (Real.cos (θ / 2)) ^ (2 * k) ∧
    (Real.cos (θ / 2)) ^ (2 * k) =
      ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool, Real.cos ((coinWalkSteps b : ℝ) * θ) ∧
    ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool, Real.cos ((coinWalkSteps b : ℝ) * θ) =
      ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool,
        (chebPoly (coinWalkSteps b)).eval (Real.cos θ) := by
  have h1 : ((1 + Real.cos θ) / 2) ^ k = (Real.cos (θ / 2)) ^ (2 * k) := by
    have hcos : Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    rw [hcos, show (1 + (2 * (Real.cos (θ / 2)) ^ 2 - 1)) / 2 = (Real.cos (θ / 2)) ^ 2 by ring,
      ← pow_mul]
  have h2 : (Real.cos (θ / 2)) ^ (2 * k) =
      ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool, Real.cos ((coinWalkSteps b : ℝ) * θ) := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have heuler : (((2 * Real.cos (θ / 2) : ℝ) : ℂ)) ^ (2 * k) =
        ∑ b : Fin (2 * k) → Bool,
          Complex.exp (((((coinWeight b : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      have hbase : (((2 * Real.cos (θ / 2) : ℝ) : ℂ)) =
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have hneg : -(((θ / 2 : ℝ) : ℂ) * Complex.I) = -((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
        rw [hneg]
        ring
      rw [hbase]
      calc (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
              Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) ^ (2 * k)
          = ∏ _r : Fin (2 * k),
              (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
               Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) := by
            simp [Finset.prod_const]
        _ = ∑ b : Fin (2 * k) → Bool,
              ∏ r : Fin (2 * k),
                if b r then Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
                else Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) :=
            prod_add_eq_sum_bool _ _
        _ = ∑ b : Fin (2 * k) → Bool,
              Complex.exp (((((coinWeight b : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hite : ∀ r : Fin (2 * k),
                (if b r then Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
                 else Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) =
                Complex.exp ((if b r then (1 : ℂ) else -1) * (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
              intro r; cases b r <;> simp
            simp_rw [hite]
            rw [← Complex.exp_sum, ← Finset.sum_mul, sum_sign_bool_eq b]
            congr 1
            push_cast
            ring
    have hre := congrArg Complex.re heuler
    have hlhs_re : ((((2 * Real.cos (θ / 2) : ℝ) : ℂ)) ^ (2 * k)).re =
        (4 : ℝ) ^ k * (Real.cos (θ / 2)) ^ (2 * k) := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re, mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hrhs_re :
        (∑ b : Fin (2 * k) → Bool,
          Complex.exp (((((coinWeight b : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I)).re =
        ∑ b : Fin (2 * k) → Bool, Real.cos ((coinWalkSteps b : ℝ) * θ) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.exp_ofReal_mul_I_re]
      unfold coinWalkSteps
      set d : ℤ := (coinWeight b : ℤ) - (k : ℤ)
      rcases le_total 0 d with hd | hd
      · have habs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
        have hcast : (d.natAbs : ℝ) = (d : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), habs]
        rw [hcast]
      · have habs : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd
        have hcast : (d.natAbs : ℝ) = -(d : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), habs, Int.cast_neg]
        rw [hcast, neg_mul, Real.cos_neg]
    rw [hlhs_re, hrhs_re] at hre
    have hmul := congrArg (fun z : ℝ => ((4 : ℝ) ^ k)⁻¹ * z) hre
    simpa only [← mul_assoc, inv_mul_cancel₀ h4pos.ne', one_mul] using hmul
  have h3 :
      ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool, Real.cos ((coinWalkSteps b : ℝ) * θ) =
      ((4 : ℝ) ^ k)⁻¹ * ∑ b : Fin (2 * k) → Bool,
        (chebPoly (coinWalkSteps b)).eval (Real.cos θ) := by
    congr 1
    exact Finset.sum_congr rfl fun b _ => (chebPoly_eval_cos θ (coinWalkSteps b)).symm
  exact ⟨h1, h2, h3⟩

/-- Polynomial-level Binomial–Chebyshev coin identity in `ℝ[X]`:
    `((1 + X) / 2)^k = 4^{-k} ∑_{b : Fin (2k) → Bool} T_{|wt(b) - k|}(X)` identically in `ℝ[X]`,
    deduced from `binomial_chebyshev_coin_expansion` on the infinite interval `[-1, 1]`. -/
theorem binomial_chebyshev_coin_poly_eq (k : ℕ) :
    ((Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) ^ k : Polynomial ℝ) =
      Polynomial.C (((4 : ℝ) ^ k)⁻¹) *
        ∑ b : Fin (2 * k) → Bool, chebPoly (coinWalkSteps b) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono ?_
  intro x hx
  change ((Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) ^ k).eval x =
    (Polynomial.C (((4 : ℝ) ^ k)⁻¹) * ∑ b : Fin (2 * k) → Bool, chebPoly (coinWalkSteps b)).eval x
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  rw [show (∑ b : Fin (2 * k) → Bool, chebPoly (coinWalkSteps b)).eval x =
      ∑ b : Fin (2 * k) → Bool, (chebPoly (coinWalkSteps b)).eval x from
    map_sum (Polynomial.evalRingHom x) _ _]
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  have hexp := binomial_chebyshev_coin_expansion k (Real.arccos x)
  rw [hcos] at hexp
  have hhalf : (1 / 2 : ℝ) * (1 + x) = (1 + x) / 2 := by ring
  rw [hhalf]
  exact hexp.1.trans (hexp.2.1.trans hexp.2.2)

/-- Marginalization over the unused `2K - 2k` tail coin qubits in a uniform `2K`-qubit register. -/
private lemma uniform_prefix_average {K : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (k : Fin K) (f : (Fin (2 * k.val) → Bool) → M) :
    (((4 : ℝ) ^ K)⁻¹) • ∑ b : Fin (2 * K) → Bool, f (prefixBits k b) =
      (((4 : ℝ) ^ k.val)⁻¹) • ∑ b' : Fin (2 * k.val) → Bool, f b' := by
  have hk : 2 * k.val ≤ 2 * K := by have := k.isLt; omega
  let eFin : Fin (2 * K) ≃ Fin (2 * k.val) ⊕ Fin (2 * K - 2 * k.val) :=
    { toFun := fun i =>
        if h : i.val < 2 * k.val then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - 2 * k.val, by omega⟩
      invFun := fun s =>
        match s with
        | Sum.inl r => ⟨r.val, by omega⟩
        | Sum.inr r => ⟨2 * k.val + r.val, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val < 2 * k.val
        · simp [h]
        · ext; simp [h]; omega
      right_inv := fun s => by
        cases s with
        | inl r => simp [r.isLt]
        | inr r =>
            have hnot : ¬ (2 * k.val + r.val < 2 * k.val) := by omega
            simp [hnot] }
  let eBits : (Fin (2 * K) → Bool) ≃ (Fin (2 * k.val) → Bool) × (Fin (2 * K - 2 * k.val) → Bool) :=
    (Equiv.arrowCongr eFin (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hpref : ∀ p : (Fin (2 * k.val) → Bool) × (Fin (2 * K - 2 * k.val) → Bool),
      prefixBits k (eBits.symm p) = p.1 := by
    intro ⟨b1, b2⟩
    funext r
    simp [prefixBits, eBits, eFin, r.isLt]
  rw [← Equiv.sum_comp eBits.symm, Fintype.sum_prod_type]
  simp_rw [hpref, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hpow : ((2 ^ (2 * K - 2 * k.val) : ℕ) : ℝ) = (4 : ℝ) ^ (K - k.val) := by
    rw [show 2 * K - 2 * k.val = 2 * (K - k.val) by omega, pow_mul]
    push_cast; norm_num
  rw [hpow]
  have h4split : (4 : ℝ) ^ K = (4 : ℝ) ^ (K - k.val) * (4 : ℝ) ^ k.val := by
    rw [← pow_add, show K - k.val + k.val = K by have := k.isLt; omega]
  have hne : (4 : ℝ) ^ (K - k.val) ≠ 0 := by positivity
  rw [h4split, mul_inv, mul_comm (((4 : ℝ) ^ (K - k.val))⁻¹), mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

/-- **Stage 2 Uniform Coin-Walk Expectation Identity (`uniform_coin_walk_expectation_eq_neumann`)**:
    Averaging `T_{j(k, b)}(1 - 2 s̃^2)` over uniformly random
    `(k, b) ∈ Fin K × (Fin (2K) → Bool)` (`log_2 K + 2K` maximally mixed `DQC_1` coin qubits)
    evaluates `(1 / K) ∑_{k < K} (1 - s̃^2)^k = (1 - (1 - s̃^2)^K) / (K s̃^2)` **identically**
    on every singular value `s̃ ∈ (0, 1]`. -/
theorem uniform_coin_walk_expectation_eq_neumann
    {K : ℕ} (hK : 0 < K) {sTilde : ℝ} (hs_pos : 0 < sTilde) (hs_le : sTilde ≤ 1) :
    ((K : ℝ) * (4 : ℝ) ^ K)⁻¹ *
      ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
        (chebPoly (dqcCoinSteps k b)).eval (1 - 2 * sTilde ^ 2) =
    (K : ℝ)⁻¹ * ∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val ∧
    (K : ℝ)⁻¹ * ∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val =
      (1 - (1 - sTilde ^ 2) ^ K) / ((K : ℝ) * sTilde ^ 2) := by
  have hs_range : -1 ≤ 1 - 2 * sTilde ^ 2 ∧ 1 - 2 * sTilde ^ 2 ≤ 1 := by
    have hsq1 : sTilde ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ sTilde ^ 2 := sq_nonneg _
    constructor <;> linarith
  have h1 :
      ((K : ℝ) * (4 : ℝ) ^ K)⁻¹ *
        ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
          (chebPoly (dqcCoinSteps k b)).eval (1 - 2 * sTilde ^ 2) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val := by
    rw [mul_inv, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmarg := uniform_prefix_average (M := ℝ) k
      (fun b' => (chebPoly (coinWalkSteps b')).eval (1 - 2 * sTilde ^ 2))
    simp only [smul_eq_mul] at hmarg
    change ((4 : ℝ) ^ K)⁻¹ * ∑ b : Fin (2 * K) → Bool,
        (chebPoly (coinWalkSteps (prefixBits k b))).eval (1 - 2 * sTilde ^ 2) = _
    rw [hmarg]
    have hθ := binomial_chebyshev_coin_expansion k.val (Real.arccos (1 - 2 * sTilde ^ 2))
    rw [Real.cos_arccos hs_range.1 hs_range.2] at hθ
    have harg : (1 + (1 - 2 * sTilde ^ 2)) / 2 = 1 - sTilde ^ 2 := by ring
    rw [harg] at hθ
    exact (hθ.1.trans (hθ.2.1.trans hθ.2.2)).symm
  have h2 :
      (K : ℝ)⁻¹ * ∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val =
        (1 - (1 - sTilde ^ 2) ^ K) / ((K : ℝ) * sTilde ^ 2) := by
    have hgeom : (∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val) * sTilde ^ 2 = 1 - (1 - sTilde ^ 2) ^ K := by
      have hfin : ∑ k : Fin K, (1 - sTilde ^ 2) ^ k.val =
          ∑ k ∈ Finset.range K, (1 - sTilde ^ 2) ^ k := Fin.sum_univ_eq_sum_range _ K
      have h := geom_sum_mul_neg (1 - sTilde ^ 2) K
      have hs2 : 1 - (1 - sTilde ^ 2) = sTilde ^ 2 := by ring
      rw [hs2] at h
      rw [hfin]
      exact h
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hs_ne : sTilde ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
    field_simp [hK_ne, hs_ne]
    linarith
  exact ⟨h1, h2⟩

/-! #### Complex Unitary Szegedy Walk & Exact Matrix-Level Truncated Neumann Identity -/

/-- Ancilla-0 block extraction `⟨a0| M |a0⟩` of an operator on `Fin dA × ι`. -/
def ancillaBlock {dA : ℕ} {ι : Type*} (a0 : Fin dA)
    (M : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) : Matrix ι ι ℂ :=
  fun x y => M (a0, x) (a0, y)

/-- Embedding `|a0⟩⟨a0| ⊗ B` of a matrix `B` on `ι` into `Fin dA × ι`. -/
def embedAncilla {dA : ℕ} {ι : Type*} (a0 : Fin dA) (B : Matrix ι ι ℂ) :
    Matrix (Fin dA × ι) (Fin dA × ι) ℂ :=
  fun ⟨a1, x⟩ ⟨a2, y⟩ => if a1 = a0 ∧ a2 = a0 then B x y else 0

private lemma embedAncilla_mul {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (A B : Matrix ι ι ℂ) :
    embedAncilla a0 A * embedAncilla a0 B = embedAncilla a0 (A * B) := by
  ext ⟨a1, x⟩ ⟨a2, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [embedAncilla]
  by_cases h : a1 = a0 ∧ a2 = a0
  · simp only [h.1, h.2, ↓reduceIte, true_and, and_true]
    rw [Finset.sum_eq_single a0]
    · simp [Matrix.mul_apply]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => by
      by_cases h1 : a1 = a0 ∧ a = a0
      · have h2 : a2 ≠ a0 := fun e => h ⟨h1.1, e⟩
        simp [h1.1, h1.2, h2]
      · simp [h1]

private lemma embedAncilla_add {dA : ℕ} {ι : Type*} (a0 : Fin dA) (A B : Matrix ι ι ℂ) :
    embedAncilla a0 (A + B) = embedAncilla a0 A + embedAncilla a0 B := by
  ext ⟨a1, x⟩ ⟨a2, y⟩; simp only [embedAncilla, Matrix.add_apply]; split_ifs <;> simp

private lemma embedAncilla_sub {dA : ℕ} {ι : Type*} (a0 : Fin dA) (A B : Matrix ι ι ℂ) :
    embedAncilla a0 (A - B) = embedAncilla a0 A - embedAncilla a0 B := by
  ext ⟨a1, x⟩ ⟨a2, y⟩; simp only [embedAncilla, Matrix.sub_apply]; split_ifs <;> simp

private lemma embedAncilla_smul {dA : ℕ} {ι : Type*} (a0 : Fin dA) (c : ℂ) (A : Matrix ι ι ℂ) :
    embedAncilla a0 (c • A) = c • embedAncilla a0 A := by
  ext ⟨a1, x⟩ ⟨a2, y⟩; simp only [embedAncilla, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma proj_mul_proj_eq_embedAncilla {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (M : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) :
    embedAncilla a0 1 * M * embedAncilla a0 1 = embedAncilla a0 (ancillaBlock a0 M) := by
  ext ⟨a1, x⟩ ⟨a2, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [embedAncilla, ancillaBlock]
  by_cases h : a1 = a0 ∧ a2 = a0
  · simp only [h.1, h.2, ↓reduceIte, and_true]
    rw [Finset.sum_eq_single a0]
    · rw [Finset.sum_eq_single y]
      · simp only [Matrix.one_apply_eq, Matrix.mul_apply]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a0]
        · rw [Finset.sum_eq_single x]
          · simp [embedAncilla]
          · intro z _ hz; simp [embedAncilla, Matrix.one_apply_ne hz.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [embedAncilla, ha]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro z _ hz; simp [Matrix.one_apply_ne hz]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun z _ => by
      by_cases ha2 : a = a0 ∧ a2 = a0
      · have ha1 : a1 ≠ a0 := fun e => h ⟨e, ha2.2⟩
        simp only [ha2.1, ha2.2, ↓reduceIte, and_self]
        have hzero : (embedAncilla a0 (1 : Matrix ι ι ℂ) * M) (a1, x) (a0, z) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [embedAncilla, ha1]
        rw [hzero, zero_mul]
      · simp [ha2]

/-- Complex unitary Szegedy walk operator `W = - R_0 (U R_0 U†)` for block-encoding `U`. -/
def szegedyWalkMat {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (U : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) :
    Matrix (Fin dA × ι) (Fin dA × ι) ℂ :=
  let Pi0 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := embedAncilla a0 1
  let R0 := (2 : ℂ) • Pi0 - 1
  let R1 := U * R0 * Uᴴ
  (-(R0 * R1))

theorem szegedyWalkMat_unitary {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (U : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) (hU : Uᴴ * U = 1) :
    (szegedyWalkMat a0 U)ᴴ * szegedyWalkMat a0 U = 1 := by
  have hU' : U * Uᴴ = 1 := matrix_mul_eq_one_comm hU
  let Pi0 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := embedAncilla a0 1
  have hPi0_sq : Pi0 * Pi0 = Pi0 := by rw [embedAncilla_mul, Matrix.one_mul]
  have hPi0_herm : Pi0ᴴ = Pi0 := by
    ext ⟨a1, x⟩ ⟨a2, y⟩
    simp only [Pi0, Matrix.conjTranspose_apply, embedAncilla, Matrix.one_apply]
    by_cases h : a2 = a0 ∧ a1 = a0
    · by_cases hxy : y = x
      · subst hxy; simp [h.1, h.2]
      · simp [h.1, h.2, hxy, Ne.symm hxy]
    · have h' : ¬ (a1 = a0 ∧ a2 = a0) := fun ⟨p, q⟩ => h ⟨q, p⟩
      simp [h, h']
  let R0 := (2 : ℂ) • Pi0 - 1
  have hR0_herm : R0ᴴ = R0 := by
    simp [R0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hPi0_herm]
  have hR0_sq : R0 * R0 = 1 := by
    dsimp only [R0]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hPi0_sq, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  let R1 := U * R0 * Uᴴ
  have hR1_herm : R1ᴴ = R1 := by
    simp [R1, Matrix.conjTranspose_mul, hR0_herm, Matrix.mul_assoc]
  have hR1_sq : R1 * R1 = 1 := by
    calc (U * R0 * Uᴴ) * (U * R0 * Uᴴ)
        = U * (R0 * ((Uᴴ * U) * R0)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (R0 * R0) * Uᴴ := by rw [hU, Matrix.one_mul]
      _ = 1 := by rw [hR0_sq, Matrix.mul_one, hU']
  change (-(R0 * R1))ᴴ * (-(R0 * R1)) = 1
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hR0_herm, hR1_herm,
    neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc R0 R0 R1, hR0_sq, Matrix.one_mul, hR1_sq]

/-- **Complex Unitary Szegedy Walk Block-Encoding Chebyshev Identity
    (`complex_szegedy_walk_block_encoding_chebyshev`)**:
    For ANY unitary block-encoding `U` (`U† U = I`) of `Atilde = ⟨a0| U |a0⟩`, the projected
    walk power satisfies `⟨a0| W^j |a0⟩ = T_j(I - 2 Atilde Atilde†)` identically for all `j : ℕ`. -/
theorem complex_szegedy_walk_block_encoding_chebyshev {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (U : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) (Atilde : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hBlock : ancillaBlock a0 U = Atilde) (j : ℕ) :
    ancillaBlock a0 (szegedyWalkMat a0 U ^ j) =
      Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ)) (chebPoly j) := by
  have hU' : U * Uᴴ = 1 := matrix_mul_eq_one_comm hU
  let Pi0 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := embedAncilla a0 1
  let Pi1 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := U * Pi0 * Uᴴ
  let R0 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := (2 : ℂ) • Pi0 - 1
  let R1 : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := (2 : ℂ) • Pi1 - 1
  let W : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := -(R0 * R1)
  let Winv : Matrix (Fin dA × ι) (Fin dA × ι) ℂ := -(R1 * R0)
  let X : Matrix ι ι ℂ := 1 - (2 : ℂ) • (Atilde * Atildeᴴ)
  have hR1_eq : U * R0 * Uᴴ = R1 := by
    dsimp only [R0, R1, Pi1]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']
  have hW_eq : szegedyWalkMat a0 U = W := by
    unfold szegedyWalkMat; dsimp only [W, R0]; rw [hR1_eq]
  have hPi0_sq : Pi0 * Pi0 = Pi0 := by rw [embedAncilla_mul, Matrix.one_mul]
  have hPi1_sq : Pi1 * Pi1 = Pi1 := by
    calc (U * Pi0 * Uᴴ) * (U * Pi0 * Uᴴ)
        = U * (Pi0 * ((Uᴴ * U) * Pi0)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Pi0 * Uᴴ := by rw [hU, Matrix.one_mul, hPi0_sq]
  have hR0_sq : R0 * R0 = 1 := by
    dsimp only [R0]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hPi0_sq, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    ext i k; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR1_sq : R1 * R1 = 1 := by
    dsimp only [R1]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hPi1_sq, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    ext i k; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hWinvW : Winv * W = 1 := by
    dsimp only [W, Winv]
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc R0 R0 R1, hR0_sq, Matrix.one_mul, hR1_sq]
  have hW_rec : ∀ k : ℕ, W ^ (k + 2) = (W + Winv) * W ^ (k + 1) - W ^ k := by
    intro k
    have h1 : W * W ^ (k + 1) = W ^ (k + 2) := (pow_succ' W (k + 1)).symm
    have h2 : Winv * W ^ (k + 1) = W ^ k := by
      rw [pow_succ', ← Matrix.mul_assoc, hWinvW, Matrix.one_mul]
    rw [add_mul, h1, h2]
    abel
  have hPi0_R0 : Pi0 * R0 = Pi0 := by
    dsimp only [R0]
    rw [Matrix.mul_sub, Matrix.mul_smul, hPi0_sq, Matrix.mul_one]
    ext i k; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hId_add_R0 : 1 + R0 = (2 : ℂ) • Pi0 := by
    dsimp only [R0]; ext i k; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hBlock_conj : ancillaBlock a0 Uᴴ = Atildeᴴ := by
    ext x y
    have h := congrFun (congrFun hBlock y) x
    simpa [ancillaBlock, Matrix.conjTranspose_apply] using congrArg star h
  have hPi0Pi1Pi0 : Pi0 * Pi1 * Pi0 = embedAncilla a0 (Atilde * Atildeᴴ) := by
    calc Pi0 * (U * Pi0 * Uᴴ) * Pi0
        = (Pi0 * U * Pi0) * (Pi0 * Uᴴ * Pi0) := by
          have : Pi0 * (U * (Pi0 * Pi0) * Uᴴ) * Pi0 = (Pi0 * U * Pi0) * (Pi0 * Uᴴ * Pi0) := by
            simp only [Matrix.mul_assoc]
          rwa [hPi0_sq] at this
      _ = embedAncilla a0 Atilde * embedAncilla a0 Atildeᴴ := by
          rw [proj_mul_proj_eq_embedAncilla, proj_mul_proj_eq_embedAncilla, hBlock, hBlock_conj]
      _ = embedAncilla a0 (Atilde * Atildeᴴ) := embedAncilla_mul a0 Atilde Atildeᴴ
  have hNegPi0R1Pi0 : -(Pi0 * R1 * Pi0) = embedAncilla a0 X := by
    dsimp only [R1, X]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hPi0_sq, hPi0Pi1Pi0, embedAncilla_sub, embedAncilla_smul]
    change -(2 • embedAncilla a0 (Atilde * Atildeᴴ) - embedAncilla a0 1) =
      embedAncilla a0 1 - 2 • embedAncilla a0 (Atilde * Atildeᴴ)
    abel
  have hPi0_WW : Pi0 * (W + Winv) = (2 : ℂ) • (embedAncilla a0 X * Pi0) := by
    have hPi0W : Pi0 * W = -(Pi0 * R1) := by
      dsimp only [W]; rw [Matrix.mul_neg, ← Matrix.mul_assoc, hPi0_R0]
    have hPi0Winv : Pi0 * Winv = -(Pi0 * R1 * R0) := by
      dsimp only [Winv]; rw [Matrix.mul_neg, Matrix.mul_assoc]
    calc Pi0 * (W + Winv)
        = -(Pi0 * R1) + -(Pi0 * R1 * R0) := by rw [Matrix.mul_add, hPi0W, hPi0Winv]
      _ = -(Pi0 * R1 * (1 + R0)) := by rw [Matrix.mul_add, Matrix.mul_one, neg_add]
      _ = -(Pi0 * R1 * ((2 : ℂ) • Pi0)) := by rw [hId_add_R0]
      _ = (2 : ℂ) • (-(Pi0 * R1 * Pi0)) := by rw [Matrix.mul_smul, smul_neg]
      _ = (2 : ℂ) • (embedAncilla a0 X * Pi0) := by
          rw [hNegPi0R1Pi0, embedAncilla_mul, Matrix.mul_one]
  suffices hall : ∀ k : ℕ,
      Pi0 * W ^ k * Pi0 = embedAncilla a0 (Polynomial.aeval X (chebPoly k)) ∧
      Pi0 * W ^ (k + 1) * Pi0 = embedAncilla a0 (Polynomial.aeval X (chebPoly (k + 1))) by
    have hres := (hall j).1
    rw [← hW_eq, proj_mul_proj_eq_embedAncilla] at hres
    ext x y
    have hxy := congrFun (congrFun hres (a0, x)) (a0, y)
    simpa [embedAncilla] using hxy
  intro k
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · simp only [pow_zero, Matrix.mul_one, chebPoly, map_one]
        exact hPi0_sq
      · simp only [zero_add, pow_one, chebPoly, Polynomial.aeval_X]
        have hPi0W : Pi0 * W = -(Pi0 * R1) := by
          dsimp only [W]; rw [Matrix.mul_neg, ← Matrix.mul_assoc, hPi0_R0]
        rw [hPi0W, Matrix.neg_mul, hNegPi0R1Pi0]
  | succ m ihm =>
      refine ⟨ihm.2, ?_⟩
      rw [hW_rec m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Pi0 (W + Winv) (W ^ (m + 1)),
        hPi0_WW, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (embedAncilla a0 X) Pi0 _,
        Matrix.mul_assoc (embedAncilla a0 X) (Pi0 * W ^ (m + 1)) Pi0, ihm.2, ihm.1,
        embedAncilla_mul, ← embedAncilla_smul, ← embedAncilla_sub]
      congr 1
      change (2 : ℂ) • (X * Polynomial.aeval X (chebPoly (m + 1))) - Polynomial.aeval X (chebPoly m) =
        Polynomial.aeval X (2 * Polynomial.X * chebPoly (m + 1) - chebPoly m)
      simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
      have h2 : (2 : Matrix ι ι ℂ) * X = (2 : ℂ) • X := by
        ext a b; simp [two_mul]
      rw [h2, Matrix.smul_mul]

/-- Truncated Neumann inverse `P_K(A†) = α_A^{-1} Ã† ∑_{k < K} (I - Ã Ã†)^k` (`Ã = α_A^{-1} A`). -/
noncomputable def truncatedNeumannInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (α_A : ℝ) (K : ℕ) : Matrix ι ι ℂ :=
  let Atilde : Matrix ι ι ℂ := ((α_A : ℂ)⁻¹) • A
  ((α_A : ℂ)⁻¹) • (Atildeᴴ * ∑ k : Fin K, (1 - Atilde * Atildeᴴ) ^ k.val)

/-- Projected 2-ancilla Hadamard-test walk operator `⟨0| U† |0⟩ ⟨0| W^j |0⟩` for step `j`. -/
def walkBlockOp {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) (U : Matrix (Fin dA × ι) (Fin dA × ι) ℂ) (j : ℕ) : Matrix ι ι ℂ :=
  ancillaBlock a0 Uᴴ * ancillaBlock a0 (szegedyWalkMat a0 U ^ j)

/-- **Stage 2 Matrix-Level Coin-Walk-to-Neumann Identity
    (`uniform_coin_szegedy_walk_eq_truncated_neumann`)**:
    For ANY unitary block-encoding `U` of `Ã = α_A^{-1} A` (`α_A > 0`, `K > 0`), averaging
    `walkBlockOp a0 U (dqcCoinSteps k b)` over uniformly random
    `(k, b) ∈ Fin K × (Fin (2K) → Bool)` equals `((α_A / K) : ℂ) • P_K(A†)` **identically**! -/
theorem uniform_coin_szegedy_walk_eq_truncated_neumann
    {dA K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (_hK : 0 < K) (a0 : Fin dA)
    (A : Matrix ι ι ℂ) {α_A : ℝ} (hα : 0 < α_A)
    (U : Matrix (Fin dA × ι) (Fin dA × ι) ℂ)
    (hU : Uᴴ * U = 1) (hBlock : ancillaBlock a0 U = ((α_A : ℂ)⁻¹) • A) :
    ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) : ℂ) •
      ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool, walkBlockOp a0 U (dqcCoinSteps k b) =
    (((α_A / (K : ℝ) : ℝ) : ℂ)) • truncatedNeumannInv A α_A K := by
  let Atilde : Matrix ι ι ℂ := ((α_A : ℂ)⁻¹) • A
  have hBlock_conj : ancillaBlock a0 Uᴴ = Atildeᴴ := by
    ext x y
    have h := congrFun (congrFun hBlock y) x
    simpa [ancillaBlock, Matrix.conjTranspose_apply, Atilde] using congrArg star h
  have hwalk : ∀ k : Fin K, ∀ b : Fin (2 * K) → Bool,
      walkBlockOp a0 U (dqcCoinSteps k b) =
        Atildeᴴ * Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ))
          (chebPoly (dqcCoinSteps k b)) := fun k b => by
    unfold walkBlockOp
    rw [hBlock_conj, complex_szegedy_walk_block_encoding_chebyshev a0 U Atilde hU hBlock]
  simp_rw [hwalk]
  have hRealSmul : ∀ (r : ℝ) (M : Matrix ι ι ℂ), ((r : ℂ)) • M = r • M := fun r M => by
    ext i j; simp [Complex.real_smul]
  have hStep : ∀ k : Fin K,
      (((4 : ℝ) ^ K)⁻¹) •
        ∑ b : Fin (2 * K) → Bool,
          Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ)) (chebPoly (dqcCoinSteps k b)) =
      (1 - Atilde * Atildeᴴ) ^ k.val := by
    intro k
    have hmarg := uniform_prefix_average (M := Matrix ι ι ℂ) k
      (fun b' => Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ)) (chebPoly (coinWalkSteps b')))
    change (((4 : ℝ) ^ K)⁻¹) • ∑ b : Fin (2 * K) → Bool,
      Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ))
        (chebPoly (coinWalkSteps (prefixBits k b))) = _
    rw [hmarg]
    have hpoly := congrArg (Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ)))
      (binomial_chebyshev_coin_poly_eq k.val)
    simp only [map_pow, map_mul, Polynomial.aeval_C, map_add, map_one, Polynomial.aeval_X,
      map_sum] at hpoly
    rw [algebraMap_real_matrix_mul, algebraMap_real_matrix_mul] at hpoly
    have harg : ((1 / 2 : ℝ) : ℂ) • (1 + (1 - (2 : ℂ) • (Atilde * Atildeᴴ))) =
        1 - Atilde * Atildeᴴ := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      push_cast; ring
    rw [harg] at hpoly
    rw [← hRealSmul, hpoly]
  rw [hRealSmul, mul_inv, ← smul_smul, Finset.smul_sum]
  have hinner : ∀ k : Fin K,
      (((4 : ℝ) ^ K)⁻¹) •
        ∑ b : Fin (2 * K) → Bool,
          Atildeᴴ * Polynomial.aeval (1 - (2 : ℂ) • (Atilde * Atildeᴴ)) (chebPoly (dqcCoinSteps k b)) =
      Atildeᴴ * (1 - Atilde * Atildeᴴ) ^ k.val := by
    intro k
    rw [← Finset.mul_sum, ← hRealSmul, ← Matrix.mul_smul, hRealSmul, hStep k]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  unfold truncatedNeumannInv
  dsimp only [Atilde]
  rw [smul_smul]
  have hα_ne : (α_A : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hcoeff : ((α_A / (K : ℝ) : ℝ) : ℂ) * ((α_A : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
    calc (α_A : ℂ) * ((K : ℝ) : ℂ)⁻¹ * (α_A : ℂ)⁻¹
        = ((α_A : ℂ) * (α_A : ℂ)⁻¹) * ((K : ℝ) : ℂ)⁻¹ := by ring
      _ = ((K : ℝ) : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hα_ne, one_mul]
  rw [hcoeff, hRealSmul]

end Stage2BinomialChebyshevWalk

/-! ### Stage 3: Complex Matrix SVD, Clock-Block CPTP Inverse, & Exact `D_c^2 = 4^c` Cancellation -/

section Stage3SVDAnd4cCancellation

/-- **Complex Matrix SVD of Any Invertible Operator (`exists_complex_svd_of_invertible`)**:
    Every invertible complex matrix `A` (`A * Ainv = 1`) obeying `‖A v‖_2 ≤ α_A ‖v‖_2` admits
    unitary matrices `U, W` and strictly positive singular values `0 < s i ≤ α_A` such that
    `A = U diag(s_i) W†`, `A^{-1} = W diag(s_i^{-1}) U†`, and
    `‖A^{-1}‖_F^2 = ∑_i s_i^{-2}`. -/
theorem exists_complex_svd_of_invertible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hInv : A * Ainv = 1)
    {α_A : ℝ} (hα : 0 < α_A)
    (hOp : ∀ v : ι → ℂ, ∑ x : ι, ‖(A *ᵥ v) x‖ ^ 2 ≤ α_A ^ 2 * ∑ x : ι, ‖v x‖ ^ 2) :
    ∃ (U W : Matrix ι ι ℂ) (s : ι → ℝ),
      Uᴴ * U = 1 ∧ Wᴴ * W = 1 ∧
      (∀ i : ι, 0 < s i ∧ s i ≤ α_A) ∧
      A = U * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ ∧
      Ainv = W * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * Uᴴ ∧
      frobNormSqC Ainv = ∑ i : ι, (s i)⁻¹ ^ 2 := by
  have hInv' : Ainv * A = 1 := matrix_mul_eq_one_comm hInv
  have hH : (A * Aᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUhU : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose] at h
  have hUUh : U * Uᴴ = 1 := matrix_mul_eq_one_comm hUhU
  have hSpecH : A * Aᴴ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_spectral_eq hH
  have hDiagH : Uᴴ * (A * Aᴴ) * U = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    conv_lhs => rw [hSpecH]
    calc Uᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
          rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  have heig_eq : ∀ i : ι, hH.eigenvalues i = ∑ x : ι, ‖(Aᴴ *ᵥ fun y => U y i) x‖ ^ 2 := by
    intro i
    have h1 : (Uᴴ * (A * Aᴴ) * U) i i = (hH.eigenvalues i : ℂ) := by
      rw [hDiagH, Matrix.diagonal_apply_eq]
    have h2 : (Uᴴ * (A * Aᴴ) * U) i i = ((∑ x : ι, ‖(Aᴴ *ᵥ fun y => U y i) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      calc (Uᴴ * (A * Aᴴ) * U) i i
          = ((Uᴴ * A) * (Aᴴ * U)) i i := by simp only [Matrix.mul_assoc]
        _ = ∑ x : ι, (Uᴴ * A) i x * (Aᴴ * U) x i := by rw [Matrix.mul_apply]
        _ = ∑ x : ι, star ((Aᴴ * U) x i) * (Aᴴ * U) x i := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hc : (Uᴴ * A) i x = star ((Aᴴ * U) x i) := by
              have := congrFun (congrFun (Matrix.conjTranspose_mul Aᴴ U) i) x
              simpa [Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose] using this.symm
            rw [hc]
        _ = ∑ x : ι, ((‖(Aᴴ *ᵥ fun y => U y i) x‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hmv : (Aᴴ * U) x i = (Aᴴ *ᵥ fun y => U y i) x := by
              simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
            rw [hmv, star_mul_self_eq_norm_sq]
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have heig_pos : ∀ i : ι, 0 < hH.eigenvalues i := by
    intro i
    rw [heig_eq i]
    have hnn : 0 ≤ ∑ x : ι, ‖(Aᴴ *ᵥ fun y => U y i) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases hnn.eq_or_lt with heq | hpos
    · exfalso
      have hzero : ∀ x : ι, (Aᴴ *ᵥ fun y => U y i) x = 0 := fun x => by
        have hle : ‖(Aᴴ *ᵥ fun y => U y i) x‖ ^ 2 ≤ 0 := by
          rw [heq]
          exact Finset.single_le_sum (fun y _ => sq_nonneg ‖(Aᴴ *ᵥ fun z => U z i) y‖) (Finset.mem_univ x)
        have h0 : ‖(Aᴴ *ᵥ fun y => U y i) x‖ = 0 := by nlinarith [norm_nonneg ((Aᴴ *ᵥ fun y => U y i) x)]
        exact norm_eq_zero.mp h0
      have hvec0 : Aᴴ *ᵥ (fun y => U y i) = 0 := funext hzero
      have hAinvH : Ainvᴴ * Aᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hInv, Matrix.conjTranspose_one]
      have hu0 : (fun y => U y i) = 0 := by
        calc (fun y => U y i) = (Ainvᴴ * Aᴴ) *ᵥ (fun y => U y i) := by rw [hAinvH, Matrix.one_mulVec]
          _ = Ainvᴴ *ᵥ (Aᴴ *ᵥ fun y => U y i) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hvec0, Matrix.mulVec_zero]
      have hnorm1 := unitary_col_norm_sq hUhU i
      have hnorm0 : ∑ x : ι, ‖U x i‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hx := congrFun hu0 x
        simp [hx]
      linarith
    · exact hpos
  let s : ι → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hs_pos : ∀ i : ι, 0 < s i := fun i => Real.sqrt_pos.mpr (heig_pos i)
  let Dinv : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹)
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (s i : ℂ))
  let W : Matrix ι ι ℂ := Aᴴ * U * Dinv
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j
    simp only [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hD_mul_Dinv : D * Dinv = 1 := by
    dsimp only [D, Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      have hne : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs_pos i).ne'
      simp [mul_inv_cancel₀ hne]
    · simp [h]
  have hWhW : Wᴴ * W = 1 := by
    calc Wᴴ * W
        = (Dinv * Uᴴ * A) * (Aᴴ * U * Dinv) := by
          dsimp only [W]
          simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinv_herm,
            Matrix.mul_assoc]
      _ = Dinv * (Uᴴ * (A * Aᴴ) * U) * Dinv := by simp only [Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Dinv := by rw [hDiagH]
      _ = 1 := by
          dsimp only [Dinv]
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          simp only [Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h
            have hsq : (hH.eigenvalues i : ℂ) = (s i : ℂ) * (s i : ℂ) := by
              have : hH.eigenvalues i = s i * s i := (Real.mul_self_sqrt (heig_pos i).le).symm
              exact_mod_cast this
            have hne : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs_pos i).ne'
            simp only [↓reduceIte, hsq]
            field_simp [hne]
          · simp [h]
  have hA_svd : A = U * D * Wᴴ := by
    have hWh : Wᴴ = Dinv * Uᴴ * A := by
      dsimp only [W]
      simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinv_herm, Matrix.mul_assoc]
    symm
    calc U * D * Wᴴ = U * (D * Dinv) * Uᴴ * A := by rw [hWh]; simp only [Matrix.mul_assoc]
      _ = (U * Uᴴ) * A := by rw [hD_mul_Dinv, Matrix.mul_one]
      _ = A := by rw [hUUh, Matrix.one_mul]
  have hAinv_svd : Ainv = W * Dinv * Uᴴ := by
    have hmul : A * (W * Dinv * Uᴴ) = 1 := by
      calc A * (W * Dinv * Uᴴ)
          = U * D * (Wᴴ * W) * Dinv * Uᴴ := by rw [hA_svd]; simp only [Matrix.mul_assoc]
        _ = U * (D * Dinv) * Uᴴ := by rw [hWhW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD_mul_Dinv, Matrix.mul_one, hUUh]
    calc Ainv = Ainv * (A * (W * Dinv * Uᴴ)) := by rw [hmul, Matrix.mul_one]
      _ = (Ainv * A) * (W * Dinv * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = W * Dinv * Uᴴ := by rw [hInv', Matrix.one_mul]
  have hs_le : ∀ i : ι, s i ≤ α_A := by
    intro i
    let wi : ι → ℂ := fun y => W y i
    have hAwi : A *ᵥ wi = (s i : ℂ) • (fun x => U x i) := by
      funext x
      have h1 : (A * W) x i = (U * D) x i := by
        calc (A * W) x i = (U * D * (Wᴴ * W)) x i := by rw [hA_svd]; simp only [Matrix.mul_assoc]
          _ = (U * D) x i := by rw [hWhW, Matrix.mul_one]
      have h2 : (A * W) x i = (A *ᵥ wi) x := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, wi]
      rw [← h2, h1, Matrix.mul_diagonal]
      simp [mul_comm]
    have hbound := hOp wi
    rw [hAwi] at hbound
    have hlhs : ∑ x : ι, ‖((s i : ℂ) • (fun x => U x i)) x‖ ^ 2 = (s i) ^ 2 := by
      have : ∀ x : ι, ‖((s i : ℂ) • (fun x => U x i)) x‖ ^ 2 = (s i) ^ 2 * ‖U x i‖ ^ 2 := fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs_pos i).le, mul_pow]
      simp_rw [this, ← Finset.mul_sum, unitary_col_norm_sq hUhU i, mul_one]
    rw [hlhs, unitary_col_norm_sq hWhW i, mul_one] at hbound
    nlinarith [hs_pos i]
  have hfrob : frobNormSqC Ainv = ∑ i : ι, (s i)⁻¹ ^ 2 := by
    rw [hAinv_svd, frobNormSqC_unitary_conj W Dinv U hWhW hUhU, frobNormSqC_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos i).le]
  exact ⟨U, W, s, hUhU, hWhW, fun i => ⟨hs_pos i, hs_le i⟩, hA_svd, hAinv_svd, hfrob⟩

/-- **Halmos 1-Ancilla-Qubit Unitary Block-Encoding (`halmos_unitary_block_encoding_exists`)**:
    Every invertible contraction `Ã = α_A^{-1} A` (`‖A v‖_2 ≤ α_A ‖v‖_2`) admits an exact
    1-clean-ancilla-qubit (`dA = 2`) unitary block-encoding `U_A` with `U_A† U_A = I` and
    `⟨0| U_A |0⟩ = Ã`. -/
theorem halmos_unitary_block_encoding_exists {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv : Matrix ι ι ℂ) (hInv : A * Ainv = 1)
    {α_A : ℝ} (hα : 0 < α_A)
    (hOp : ∀ v : ι → ℂ, ∑ x : ι, ‖(A *ᵥ v) x‖ ^ 2 ≤ α_A ^ 2 * ∑ x : ι, ‖v x‖ ^ 2) :
    ∃ U_A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ,
      U_Aᴴ * U_A = 1 ∧ ancillaBlock (0 : Fin 2) U_A = ((α_A : ℂ)⁻¹) • A := by
  obtain ⟨U, W, s, hUhU, hWhW, hs, hA_svd, _, _⟩ :=
    exists_complex_svd_of_invertible A Ainv hInv hα hOp
  have hUUh : U * Uᴴ = 1 := matrix_mul_eq_one_comm hUhU
  have hWWh : W * Wᴴ = 1 := matrix_mul_eq_one_comm hWhW
  let sTilde : ι → ℝ := fun i => s i / α_A
  let c : ι → ℝ := fun i => Real.sqrt (1 - (sTilde i) ^ 2)
  have hsT_le : ∀ i : ι, (sTilde i) ^ 2 ≤ 1 := fun i => by
    have h1 : 0 < sTilde i := div_pos (hs i).1 hα
    have h2 : sTilde i ≤ 1 := (div_le_one hα).mpr (hs i).2
    nlinarith
  have hc_sq : ∀ i : ι, (sTilde i) ^ 2 + (c i) ^ 2 = 1 := fun i => by
    dsimp only [c]; rw [Real.sq_sqrt (sub_nonneg.mpr (hsT_le i))]; ring
  let Atilde : Matrix ι ι ℂ := ((α_A : ℂ)⁻¹) • A
  have hAtilde_svd : Atilde = U * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Wᴴ := by
    dsimp only [Atilde]
    rw [hA_svd, smul_mul_diag_mul]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, sTilde]
    split_ifs <;> simp [div_eq_inv_mul]
  let B01 : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ
  let B10 : Matrix ι ι ℂ := W * Matrix.diagonal (fun i => (c i : ℂ)) * Wᴴ
  let U_A : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := fun ⟨a1, x⟩ ⟨a2, y⟩ =>
    match a1.val, a2.val with
    | 0, 0 => Atilde x y
    | 0, _ => B01 x y
    | _, 0 => B10 x y
    | _, _ => -(Atildeᴴ x y)
  have hB01_herm : B01ᴴ = B01 := by
    dsimp only [B01]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose,
      Matrix.mul_assoc]
  have hB10_herm : B10ᴴ = B10 := by
    dsimp only [B10]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose,
      Matrix.mul_assoc]
  have hAtilde_conj : Atildeᴴ = W * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Uᴴ := by
    rw [hAtilde_svd]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose,
      Matrix.mul_assoc]
  have h00 : Atildeᴴ * Atilde + B10ᴴ * B10 = 1 := by
    rw [hB10_herm, hAtilde_conj, hAtilde_svd]
    calc (W * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Wᴴ) +
          (W * Matrix.diagonal (fun i => (c i : ℂ)) * Wᴴ) *
            (W * Matrix.diagonal (fun i => (c i : ℂ)) * Wᴴ)
        = W * (Matrix.diagonal (fun i => (sTilde i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (sTilde i : ℂ))) * Wᴴ +
          W * (Matrix.diagonal (fun i => (c i : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (c i : ℂ))) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * 1 * Wᴴ := by
          rw [hUhU, hWhW, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte, ← sq]
            exact_mod_cast hc_sq i
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hWWh]
  have h11 : B01ᴴ * B01 + Atilde * Atildeᴴ = 1 := by
    rw [hB01_herm, hAtilde_conj, hAtilde_svd]
    calc (U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ) +
          (U * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Wᴴ) *
            (W * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (c i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (c i : ℂ))) * Uᴴ +
          U * (Matrix.diagonal (fun i => (sTilde i : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (sTilde i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          rw [hUhU, hWhW, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte, ← sq, add_comm]
            exact_mod_cast hc_sq i
          · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  have h01 : Atildeᴴ * B01 - B10ᴴ * Atildeᴴ = 0 := by
    rw [hB10_herm, hAtilde_conj]
    calc (W * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (c i : ℂ)) * Uᴴ) -
          (W * Matrix.diagonal (fun i => (c i : ℂ)) * Wᴴ) *
            (W * Matrix.diagonal (fun i => (sTilde i : ℂ)) * Uᴴ)
        = W * (Matrix.diagonal (fun i => (sTilde i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (c i : ℂ))) * Uᴴ -
          W * (Matrix.diagonal (fun i => (c i : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (sTilde i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hUhU, hWhW, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          have hcomm : (fun i => (sTilde i : ℂ) * (c i : ℂ)) = (fun i => (c i : ℂ) * (sTilde i : ℂ)) :=
            funext fun i => mul_comm _ _
          rw [hcomm, sub_self]
  have h10 : B01ᴴ * Atilde - Atilde * B10 = 0 := by
    have := congrArg Matrix.conjTranspose h01
    simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB01_herm, hB10_herm] using this
  refine ⟨U_A, ?_, by ext x y; rfl⟩
  ext ⟨a1, x⟩ ⟨a2, y⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases a1 <;> fin_cases a2
  · have := congrFun (congrFun h00 x) y
    simpa [U_A, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  · have := congrFun (congrFun h01 x) y
    simpa [U_A, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sub_eq_add_neg] using this
  · have := congrFun (congrFun h10 x) y
    simpa [U_A, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, sub_eq_add_neg] using this
  · have := congrFun (congrFun h11 x) y
    simpa [U_A, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this

/-- Partial-isometry shift operator `U_shift = |v_out⟩⟨v_in| ⊗ I_{D_c^2}` on
    `κ × (Fin Dc × Fin Dc)`. -/
def shiftOp {κ : Type*} {Dc : ℕ} (vIn vOut : κ → ℂ) :
    Matrix (κ × (Fin Dc × Fin Dc)) (κ × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨p1, c1⟩ ⟨p2, c2⟩ => if c1 = c2 then vOut p1 * star (vIn p2) else 0

/-- Input projection `P_in = |v_in⟩⟨v_in| ⊗ I_{D_c^2}` on `κ × (Fin Dc × Fin Dc)`. -/
def inputProjOp {κ : Type*} {Dc : ℕ} (vIn : κ → ℂ) :
    Matrix (κ × (Fin Dc × Fin Dc)) (κ × (Fin Dc × Fin Dc)) ℂ :=
  shiftOp vIn vIn

/-- Exact SVD spectral expansion of `P_K(A†) - A^{-1}`:
    `P_K(A†) - A^{-1} = - W diag((1 - (s_i / α_A)^2)^K / s_i) U†`. -/
theorem truncatedNeumannInv_sub_inv_svd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ainv U W : Matrix ι ι ℂ) (s : ι → ℝ) {α_A : ℝ} (hα : 0 < α_A)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) (hs : ∀ i, 0 < s i)
    (hA : A = U * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ)
    (hAinv : Ainv = W * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * Uᴴ) (K : ℕ) :
    truncatedNeumannInv A α_A K - Ainv =
      -(W * Matrix.diagonal (fun i =>
        ((((1 - (s i / α_A) ^ 2) ^ K / s i) : ℝ) : ℂ)) * Uᴴ) := by
  let Atilde : Matrix ι ι ℂ := ((α_A : ℂ)⁻¹) • A
  let sT : ι → ℝ := fun i => s i / α_A
  have hAtilde : Atilde = U * Matrix.diagonal (fun i => (sT i : ℂ)) * Wᴴ := by
    dsimp only [Atilde]
    rw [hA, smul_mul_diag_mul]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, sT]
    split_ifs <;> simp [div_eq_inv_mul]
  have hAtildeH : Atildeᴴ = W * Matrix.diagonal (fun i => (sT i : ℂ)) * Uᴴ := by
    rw [hAtilde]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, diag_real_conjTranspose,
      Matrix.mul_assoc]
  have hUUh : U * Uᴴ = 1 := matrix_mul_eq_one_comm hU
  have hAAh : Atilde * Atildeᴴ = U * Matrix.diagonal (fun i => ((sT i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAtildeH, hAtilde]
    calc (U * Matrix.diagonal (fun i => (sT i : ℂ)) * Wᴴ) *
            (W * Matrix.diagonal (fun i => (sT i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (sT i : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (sT i : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((sT i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [hW, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
  have hOneSub : 1 - Atilde * Atildeᴴ =
      U * Matrix.diagonal (fun i => ((1 - sT i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hAAh, ← hUUh]
    calc U * Uᴴ - U * Matrix.diagonal (fun i => ((sT i ^ 2 : ℝ) : ℂ)) * Uᴴ
        = U * (1 - Matrix.diagonal (fun i => ((sT i ^ 2 : ℝ) : ℂ))) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((1 - sT i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases h : i = j <;> simp [h]
  have hPow : ∀ k : ℕ, (1 - Atilde * Atildeᴴ) ^ k =
      U * Matrix.diagonal (fun i => (((1 - sT i ^ 2) ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hUUh]
    | succ k ih =>
        rw [pow_succ, ih, hOneSub]
        calc (U * Matrix.diagonal (fun i => (((1 - sT i ^ 2) ^ k : ℝ) : ℂ)) * Uᴴ) *
                (U * Matrix.diagonal (fun i => ((1 - sT i ^ 2 : ℝ) : ℂ)) * Uᴴ)
            = U * (Matrix.diagonal (fun i => (((1 - sT i ^ 2) ^ k : ℝ) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun i => ((1 - sT i ^ 2 : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => (((1 - sT i ^ 2) ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
              rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              simp only [Matrix.diagonal_apply]; split_ifs <;> simp [pow_succ]
  have hSumDiag :
      ∑ k : Fin K, Matrix.diagonal (fun i => (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hPK : truncatedNeumannInv A α_A K =
      W * Matrix.diagonal (fun i => ((((1 - (sT i) ^ 2) ^ K) : ℝ) : ℂ) * (-((s i : ℂ)⁻¹)) + ((s i : ℂ)⁻¹)) * Uᴴ := by
    unfold truncatedNeumannInv
    dsimp only [Atilde] at hAtildeH hPow ⊢
    simp_rw [hPow]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hSumDiag, hAtildeH]
    calc ((α_A : ℂ)⁻¹) • (W * Matrix.diagonal (fun i => (sT i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i => ∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ)) * Uᴴ))
        = ((α_A : ℂ)⁻¹) • (W * (Matrix.diagonal (fun i => (sT i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ))) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun i =>
            ((α_A : ℂ)⁻¹) * ((sT i : ℂ) * ∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ))) * Uᴴ := by
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, smul_mul_diag_mul]
      _ = W * Matrix.diagonal (fun i =>
            ((((1 - (sT i) ^ 2) ^ K) : ℝ) : ℂ) * (-((s i : ℂ)⁻¹)) + ((s i : ℂ)⁻¹)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have hgeom : (∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ)) * ((sT i : ℂ) ^ 2) =
                1 - (((1 - sT i ^ 2) ^ K : ℝ) : ℂ) := by
              have hfin : ∑ k : Fin K, (1 - sT i ^ 2) ^ k.val =
                  ∑ k ∈ Finset.range K, (1 - sT i ^ 2) ^ k := Fin.sum_univ_eq_sum_range _ K
              have hR : (∑ k : Fin K, (1 - sT i ^ 2) ^ k.val) * (sT i ^ 2) = 1 - (1 - sT i ^ 2) ^ K := by
                have h := geom_sum_mul_neg (1 - sT i ^ 2) K
                have hs2 : 1 - (1 - sT i ^ 2) = sT i ^ 2 := by ring
                rw [hs2] at h; rw [hfin]; exact h
              exact_mod_cast hR
            have hsT_ne : (sT i : ℂ) ≠ 0 := by exact_mod_cast (div_pos (hs i) hα).ne'
            have hs_ne : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs i).ne'
            have hα_ne : (α_A : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
            have hsT_def : (sT i : ℂ) = (s i : ℂ) / (α_A : ℂ) := by
              dsimp only [sT]; push_cast; rfl
            have hsum_eq : ∑ k : Fin K, (((1 - sT i ^ 2) ^ k.val : ℝ) : ℂ) =
                (1 - (((1 - sT i ^ 2) ^ K : ℝ) : ℂ)) / ((sT i : ℂ) ^ 2) :=
              eq_div_of_mul_eq (pow_ne_zero 2 hsT_ne) hgeom
            rw [hsum_eq, hsT_def]
            field_simp [hs_ne, hα_ne]
            ring
          · simp [hij]
  rw [hPK, hAinv, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.neg_mul, ← Matrix.mul_neg]
  congr 2; ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Complex.ofReal_div]
    dsimp only [sT]; ring
  · simp [hij]

/-- **Stage 3 Main Theorem (`truncated_neumann_svd_4c_error_bound`)**:
    Given the SVD `A = U diag(s_i) W†`, `A^{-1} = W diag(s_i^{-1}) U†` of an invertible matrix on
    `κ × (Fin Dc × Fin Dc)` with `0 < s_i ≤ α_A`, `∑_i s_i^{-2} ≤ ((T+1)(T+2)/2) D_s^2 D_c^2`,
    and `‖A^{-1} P_in‖_F^2 ≤ (T + 1) D_s^2 D_c^2`, splitting singular values at any
    `0 < δ_0 ≤ α_A` yields:
    1. `|(√D_s / D_c^2) Tr((P_K(A†) - A^{-1}) U_shift†)| ≤ E_large + E_small`;
    2. `E_large ≤ (√D_s / δ_0) (1 - (δ_0 / α_A)^2)^K`;
    3. `E_small ≤ δ_0 (T + 1) √((T + 2) / 2) D_s^{5/2}` (**with `D_c^2 = 4^c` canceling identically!**). -/
theorem truncated_neumann_svd_4c_error_bound
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T Ds Dc : ℕ} (_hDs : 0 < Ds) (hDc : 0 < Dc)
    (A Ainv U W : Matrix (κ × (Fin Dc × Fin Dc)) (κ × (Fin Dc × Fin Dc)) ℂ)
    (s : κ × (Fin Dc × Fin Dc) → ℝ)
    (vIn vOut : κ → ℂ)
    (hvIn : ∑ p : κ, ‖vIn p‖ ^ 2 = 1) (hvOut : ∑ p : κ, ‖vOut p‖ ^ 2 = 1)
    {α_A δ0 : ℝ} (hα : 0 < α_A) (hδ0_pos : 0 < δ0) (hδ0_le : δ0 ≤ α_A)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (hs : ∀ i, 0 < s i ∧ s i ≤ α_A)
    (hA : A = U * Matrix.diagonal (fun i => (s i : ℂ)) * Wᴴ)
    (hAinv : Ainv = W * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * Uᴴ)
    (hFrobAll : ∑ i, (s i)⁻¹ ^ 2 ≤ (((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2)
    (hFrobIn : frobNormSqC (Ainv * inputProjOp (Dc := Dc) vIn) ≤ ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2)
    (K : ℕ) :
    let modeTerm := fun i =>
      ((((1 - (s i / α_A) ^ 2) ^ K / s i : ℝ) : ℂ)) *
        (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ * W) i i
    let E_large : ℝ :=
      (Real.sqrt Ds / (Dc : ℝ) ^ 2) *
        ‖∑ i ∈ Finset.univ.filter (fun i => δ0 ≤ s i), modeTerm i‖
    let E_small : ℝ :=
      (Real.sqrt Ds / (Dc : ℝ) ^ 2) *
        ‖∑ i ∈ Finset.univ.filter (fun i => ¬ (δ0 ≤ s i)), modeTerm i‖
    ‖(((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
        Matrix.trace ((truncatedNeumannInv A α_A K - Ainv) * (shiftOp (Dc := Dc) vIn vOut)ᴴ)‖ ≤
      E_large + E_small ∧
    E_large ≤ (Real.sqrt Ds / δ0) * (1 - (δ0 / α_A) ^ 2) ^ K ∧
    E_small ≤ δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * ((Ds : ℝ) ^ ((5 : ℝ) / 2)) := by
  intro modeTerm E_large E_small
  have hDc_pos : (0 : ℝ) < (Dc : ℝ) := Nat.cast_pos.mpr hDc
  have hDc2_pos : (0 : ℝ) < (Dc : ℝ) ^ 2 := by positivity
  have hsqrtDs_nn : 0 ≤ Real.sqrt (Ds : ℝ) := Real.sqrt_nonneg _
  have hTrace :
      Matrix.trace ((truncatedNeumannInv A α_A K - Ainv) * (shiftOp (Dc := Dc) vIn vOut)ᴴ) =
        - ∑ i : κ × (Fin Dc × Fin Dc), modeTerm i := by
    rw [truncatedNeumannInv_sub_inv_svd A Ainv U W s hα hU hW (fun i => (hs i).1) hA hAinv K,
      Matrix.neg_mul, Matrix.trace_neg]
    congr 1
    calc Matrix.trace (W * Matrix.diagonal (fun i => ((((1 - (s i / α_A) ^ 2) ^ K / s i) : ℝ) : ℂ)) *
            Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ)
        = Matrix.trace (W * (Matrix.diagonal (fun i => ((((1 - (s i / α_A) ^ 2) ^ K / s i) : ℝ) : ℂ)) *
            (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ))) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun i => ((((1 - (s i / α_A) ^ 2) ^ K / s i) : ℝ) : ℂ)) *
            (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ)) * W) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Matrix.diagonal (fun i => ((((1 - (s i / α_A) ^ 2) ^ K / s i) : ℝ) : ℂ)) *
            (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ * W)) := by simp only [Matrix.mul_assoc]
      _ = ∑ i, modeTerm i := by
          unfold Matrix.trace
          simp only [Matrix.diag, Matrix.diagonal_mul, modeTerm]
  let aCoeff : (κ × (Fin Dc × Fin Dc)) → (Fin Dc × Fin Dc) → ℂ := fun i c =>
    ∑ p : κ, star (vIn p) * U (p, c) i
  let bCoeff : (κ × (Fin Dc × Fin Dc)) → (Fin Dc × Fin Dc) → ℂ := fun i c =>
    ∑ p : κ, star (vOut p) * W (p, c) i
  let αMode : (κ × (Fin Dc × Fin Dc)) → ℝ := fun i => Real.sqrt (∑ c : Fin Dc × Fin Dc, ‖aCoeff i c‖ ^ 2)
  let βMode : (κ × (Fin Dc × Fin Dc)) → ℝ := fun i => Real.sqrt (∑ c : Fin Dc × Fin Dc, ‖bCoeff i c‖ ^ 2)
  have hModeInner : ∀ i, (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ * W) i i =
      ∑ c : Fin Dc × Fin Dc, star (aCoeff i c) * bCoeff i c := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner : ∀ p1 : κ, ∀ c1 : Fin Dc × Fin Dc,
        (Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ) i (p1, c1) * W (p1, c1) i =
        star (aCoeff i c1) * (star (vOut p1) * W (p1, c1) i) := by
      intro p1 c1
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have h1 : ∀ p2 : κ,
          ∑ c2 : Fin Dc × Fin Dc,
            Uᴴ i (p2, c2) * (shiftOp (Dc := Dc) vIn vOut)ᴴ (p2, c2) (p1, c1) =
          (vIn p2 * star (U (p2, c1) i)) * star (vOut p1) := by
        intro p2
        rw [Finset.sum_eq_single c1]
        · simp only [Matrix.conjTranspose_apply, shiftOp, ↓reduceIte, star_mul', star_star]; ring
        · intro c2 _ hc2; simp [Matrix.conjTranspose_apply, shiftOp, hc2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.sum_mul]
      have hstarA : star (aCoeff i c1) = ∑ p2 : κ, vIn p2 * star (U (p2, c1) i) := by
        dsimp only [aCoeff]; rw [star_sum]
        exact Finset.sum_congr rfl fun p2 _ => by simp [star_mul', mul_comm]
      rw [← hstarA]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c1 _ => (Finset.mul_sum _ _ _).symm
  have hModeBound : ∀ i, ‖(Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ * W) i i‖ ≤ αMode i * βMode i := fun i => by
    rw [hModeInner i]
    exact complex_cauchy_schwarz_norm Finset.univ (aCoeff i) (bCoeff i)
  have hUUh : U * Uᴴ = 1 := matrix_mul_eq_one_comm hU
  have hWWh : W * Wᴴ = 1 := matrix_mul_eq_one_comm hW
  have hParsevalU : ∀ c : Fin Dc × Fin Dc, ∑ i, ‖aCoeff i c‖ ^ 2 = 1 := fun c => by
    let vc : κ × (Fin Dc × Fin Dc) → ℂ := fun ⟨p, c'⟩ => if c' = c then vIn p else 0
    have hact : ∀ i, (Uᴴ *ᵥ vc) i = star (aCoeff i c) := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ p : κ, ∑ c' : Fin Dc × Fin Dc,
          Uᴴ i (p, c') * vc (p, c') = star (U (p, c) i) * vIn p := fun p => by
        rw [Finset.sum_eq_single c]
        · simp [vc, Matrix.conjTranspose_apply]
        · intro c' _ hc'; simp [vc, hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      dsimp only [aCoeff]; rw [star_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [star_mul', mul_comm]
    have hUnorm := unitary_mulVec_norm_sq (U := Uᴴ) (by simpa using hUUh) vc
    have hlhs : ∑ i, ‖(Uᴴ *ᵥ vc) i‖ ^ 2 = ∑ i, ‖aCoeff i c‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hact i, norm_star]
    have hrhs : ∑ x, ‖vc x‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ p : κ, ∑ c' : Fin Dc × Fin Dc, ‖vc (p, c')‖ ^ 2 = ‖vIn p‖ ^ 2 := fun p => by
        rw [Finset.sum_eq_single c]
        · simp [vc]
        · intro c' _ hc'; simp [vc, hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2]; exact hvIn
    rw [← hlhs, hUnorm, hrhs]
  have hParsevalW : ∀ c : Fin Dc × Fin Dc, ∑ i, ‖bCoeff i c‖ ^ 2 = 1 := fun c => by
    let vc : κ × (Fin Dc × Fin Dc) → ℂ := fun ⟨p, c'⟩ => if c' = c then vOut p else 0
    have hact : ∀ i, (Wᴴ *ᵥ vc) i = star (bCoeff i c) := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ p : κ, ∑ c' : Fin Dc × Fin Dc,
          Wᴴ i (p, c') * vc (p, c') = star (W (p, c) i) * vOut p := fun p => by
        rw [Finset.sum_eq_single c]
        · simp [vc, Matrix.conjTranspose_apply]
        · intro c' _ hc'; simp [vc, hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      dsimp only [bCoeff]; rw [star_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [star_mul', mul_comm]
    have hWnorm := unitary_mulVec_norm_sq (U := Wᴴ) (by simpa using hWWh) vc
    have hlhs : ∑ i, ‖(Wᴴ *ᵥ vc) i‖ ^ 2 = ∑ i, ‖bCoeff i c‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hact i, norm_star]
    have hrhs : ∑ x, ‖vc x‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ p : κ, ∑ c' : Fin Dc × Fin Dc, ‖vc (p, c')‖ ^ 2 = ‖vOut p‖ ^ 2 := fun p => by
        rw [Finset.sum_eq_single c]
        · simp [vc]
        · intro c' _ hc'; simp [vc, hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2]; exact hvOut
    rw [← hlhs, hWnorm, hrhs]
  have hSumAlphaSq : ∑ i, (αMode i) ^ 2 = (Dc : ℝ) ^ 2 := by
    have hsq : ∀ i, (αMode i) ^ 2 = ∑ c : Fin Dc × Fin Dc, ‖aCoeff i c‖ ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [hParsevalU]
    simp [sq]
  have hSumBetaSq : ∑ i, (βMode i) ^ 2 = (Dc : ℝ) ^ 2 := by
    have hsq : ∀ i, (βMode i) ^ 2 = ∑ c : Fin Dc × Fin Dc, ‖bCoeff i c‖ ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [hParsevalW]
    simp [sq]
  have hBetaLeOne : ∀ i, (βMode i) ^ 2 ≤ 1 := fun i => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ c : Fin Dc × Fin Dc, ‖bCoeff i c‖ ^ 2
        ≤ ∑ c : Fin Dc × Fin Dc, (∑ p : κ, ‖W (p, c) i‖ ^ 2) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hcs := complex_cauchy_schwarz_norm Finset.univ vOut (fun p => W (p, c) i)
          have hsq := mul_self_le_mul_self (norm_nonneg _) hcs
          rw [hvOut, Real.sqrt_one, one_mul] at hsq
          calc ‖bCoeff i c‖ ^ 2 = ‖bCoeff i c‖ * ‖bCoeff i c‖ := sq _
            _ ≤ Real.sqrt (∑ p : κ, ‖W (p, c) i‖ ^ 2) * Real.sqrt (∑ p : κ, ‖W (p, c) i‖ ^ 2) := hsq
            _ = ∑ p : κ, ‖W (p, c) i‖ ^ 2 :=
                Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ x : κ × (Fin Dc × Fin Dc), ‖W x i‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact (Fintype.sum_prod_type (fun x : κ × (Fin Dc × Fin Dc) => ‖W x i‖ ^ 2)).symm
      _ = 1 := unitary_col_norm_sq hW i
  have hWeightedAlpha : ∑ i, (αMode i / s i) ^ 2 = frobNormSqC (Ainv * inputProjOp (Dc := Dc) vIn) := by
    have hP_svd : Ainv * inputProjOp (Dc := Dc) vIn =
        W * (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn)) := by
      rw [hAinv]; simp only [Matrix.mul_assoc]
    have hFrobW : frobNormSqC (Ainv * inputProjOp (Dc := Dc) vIn) =
        frobNormSqC (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn)) := by
      rw [hP_svd]
      have hC : ((frobNormSqC (W * (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))) : ℝ) : ℂ) =
          ((frobNormSqC (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn)) : ℝ) : ℂ) := by
        rw [frobNormSqC_eq_trace_conjTranspose_mul, frobNormSqC_eq_trace_conjTranspose_mul,
          Matrix.conjTranspose_mul]
        calc Matrix.trace ((Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))ᴴ *
                Wᴴ * (W * (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))))
            = Matrix.trace ((Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))ᴴ *
                (Wᴴ * W) * (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))ᴴ *
                (Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn))) := by
              rw [hW, Matrix.mul_one]
      exact Complex.ofReal_injective hC
    rw [hFrobW]
    unfold frobNormSqC
    refine Finset.sum_congr rfl fun i _ => ?_
    have hEntry : ∀ p : κ, ∀ c : Fin Dc × Fin Dc,
        (Matrix.diagonal (fun k => ((s k : ℝ) : ℂ)⁻¹) * (Uᴴ * inputProjOp (Dc := Dc) vIn)) i (p, c) =
          ((s i : ℝ) : ℂ)⁻¹ * (star (aCoeff i c) * star (vIn p)) := by
      intro p c
      rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_prod_type]
      congr 1
      have h1 : ∀ p1 : κ, ∑ c1 : Fin Dc × Fin Dc,
          Uᴴ i (p1, c1) * inputProjOp (Dc := Dc) vIn (p1, c1) (p, c) =
          (star (U (p1, c) i) * vIn p1) * star (vIn p) := fun p1 => by
        rw [Finset.sum_eq_single c]
        · simp [Matrix.conjTranspose_apply, inputProjOp, shiftOp]; ring
        · intro c1 _ hc1; simp [inputProjOp, shiftOp, hc1]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.sum_mul]
      congr 1
      dsimp only [aCoeff]; rw [star_sum]
      exact Finset.sum_congr rfl fun p1 _ => by simp [star_mul', mul_comm]
    rw [Fintype.sum_prod_type]
    simp_rw [hEntry, norm_mul, norm_inv, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (hs i).1.le, mul_pow]
    rw [Finset.sum_comm]
    have hfactor : ∀ c : Fin Dc × Fin Dc,
        ∑ p : κ, (s i)⁻¹ ^ 2 * (‖aCoeff i c‖ ^ 2 * ‖vIn p‖ ^ 2) =
          (s i)⁻¹ ^ 2 * ‖aCoeff i c‖ ^ 2 := fun c => by
      simp_rw [← mul_assoc, ← Finset.mul_sum, hvIn, mul_one]
    simp_rw [hfactor]
    rw [← Finset.mul_sum, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      inv_pow, div_eq_inv_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hTrace, mul_neg, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hsqrtDs_nn hDc2_pos.le)]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : κ × (Fin Dc × Fin Dc) => δ0 ≤ s i) modeTerm).symm
    rw [hsplit]
    calc (Real.sqrt Ds / (Dc : ℝ) ^ 2) *
            ‖(∑ i ∈ Finset.univ.filter (fun i => δ0 ≤ s i), modeTerm i) +
              (∑ i ∈ Finset.univ.filter (fun i => ¬ (δ0 ≤ s i)), modeTerm i)‖
        ≤ (Real.sqrt Ds / (Dc : ℝ) ^ 2) *
            (‖∑ i ∈ Finset.univ.filter (fun i => δ0 ≤ s i), modeTerm i‖ +
              ‖∑ i ∈ Finset.univ.filter (fun i => ¬ (δ0 ≤ s i)), modeTerm i‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (div_nonneg hsqrtDs_nn hDc2_pos.le)
      _ = E_large + E_small := by dsimp only [E_large, E_small]; ring
  · dsimp only [E_large]
    set L := Finset.univ.filter (fun i : κ × (Fin Dc × Fin Dc) => δ0 ≤ s i)
    have hbase_nn : 0 ≤ 1 - (δ0 / α_A) ^ 2 := by
      have : δ0 / α_A ≤ 1 := (div_le_one hα).mpr hδ0_le
      have : 0 < δ0 / α_A := div_pos hδ0_pos hα
      nlinarith
    have hsum_bound : ‖∑ i ∈ L, modeTerm i‖ ≤
        ((1 - (δ0 / α_A) ^ 2) ^ K / δ0) * (Dc : ℝ) ^ 2 := by
      calc ‖∑ i ∈ L, modeTerm i‖
          ≤ ∑ i ∈ L, ‖modeTerm i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ L, ((1 - (δ0 / α_A) ^ 2) ^ K / δ0) * (αMode i * βMode i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_ge : δ0 ≤ s i := (Finset.mem_filter.mp hi).2
            have hsT_pos : 0 < s i / α_A := div_pos (hs i).1 hα
            have hsT_le1 : s i / α_A ≤ 1 := (div_le_one hα).mpr (hs i).2
            have hsT_ge : δ0 / α_A ≤ s i / α_A := div_le_div_of_nonneg_right hi_ge hα.le
            have h1sub_nn : 0 ≤ 1 - (s i / α_A) ^ 2 := by nlinarith
            have h1sub_le : 1 - (s i / α_A) ^ 2 ≤ 1 - (δ0 / α_A) ^ 2 := by
              have : (δ0 / α_A) ^ 2 ≤ (s i / α_A) ^ 2 := by nlinarith [div_pos hδ0_pos hα]
              linarith
            have hpow_le : (1 - (s i / α_A) ^ 2) ^ K ≤ (1 - (δ0 / α_A) ^ 2) ^ K :=
              pow_le_pow_left₀ h1sub_nn h1sub_le K
            have hfac_le : (1 - (s i / α_A) ^ 2) ^ K / s i ≤ (1 - (δ0 / α_A) ^ 2) ^ K / δ0 := by
              calc (1 - (s i / α_A) ^ 2) ^ K / s i
                  ≤ (1 - (δ0 / α_A) ^ 2) ^ K / s i :=
                    div_le_div_of_nonneg_right hpow_le (hs i).1.le
                _ ≤ (1 - (δ0 / α_A) ^ 2) ^ K / δ0 :=
                    div_le_div_of_nonneg_left (pow_nonneg hbase_nn K) hδ0_pos hi_ge
            dsimp only [modeTerm]
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (pow_nonneg h1sub_nn K) (hs i).1.le)]
            exact mul_le_mul hfac_le (hModeBound i) (norm_nonneg _)
              (div_nonneg (pow_nonneg hbase_nn K) hδ0_pos.le)
        _ = ((1 - (δ0 / α_A) ^ 2) ^ K / δ0) * ∑ i ∈ L, αMode i * βMode i :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 - (δ0 / α_A) ^ 2) ^ K / δ0) * (Dc : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg hbase_nn K) hδ0_pos.le)
            have hcs := real_cauchy_schwarz L αMode βMode
              (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
            have hA_le : ∑ i ∈ L, (αMode i) ^ 2 ≤ (Dc : ℝ) ^ 2 := by
              rw [← hSumAlphaSq]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            have hB_le : ∑ i ∈ L, (βMode i) ^ 2 ≤ (Dc : ℝ) ^ 2 := by
              rw [← hSumBetaSq]
              exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
            calc ∑ i ∈ L, αMode i * βMode i
                ≤ Real.sqrt (∑ i ∈ L, (αMode i) ^ 2) * Real.sqrt (∑ i ∈ L, (βMode i) ^ 2) := hcs
              _ ≤ Real.sqrt ((Dc : ℝ) ^ 2) * Real.sqrt ((Dc : ℝ) ^ 2) :=
                  mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le)
                    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              _ = (Dc : ℝ) ^ 2 := Real.mul_self_sqrt hDc2_pos.le
    calc (Real.sqrt Ds / (Dc : ℝ) ^ 2) * ‖∑ i ∈ L, modeTerm i‖
        ≤ (Real.sqrt Ds / (Dc : ℝ) ^ 2) * (((1 - (δ0 / α_A) ^ 2) ^ K / δ0) * (Dc : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bound (div_nonneg hsqrtDs_nn hDc2_pos.le)
      _ = (Real.sqrt Ds / δ0) * (1 - (δ0 / α_A) ^ 2) ^ K := by
          field_simp [hDc2_pos.ne', hδ0_pos.ne']
  · dsimp only [E_small]
    set S := Finset.univ.filter (fun i : κ × (Fin Dc × Fin Dc) => ¬ (δ0 ≤ s i))
    have hBetaS : ∑ i ∈ S, (βMode i) ^ 2 ≤
        δ0 ^ 2 * ((((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) := by
      calc ∑ i ∈ S, (βMode i) ^ 2
          ≤ ∑ i ∈ S, δ0 ^ 2 * (s i)⁻¹ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hlt : s i < δ0 := not_le.mp (Finset.mem_filter.mp hi).2
            have h1 : 1 ≤ δ0 * (s i)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div (hs i).1]; exact hlt.le
            have h2 : 1 ≤ δ0 ^ 2 * (s i)⁻¹ ^ 2 := by
              have : 1 ≤ (δ0 * (s i)⁻¹) ^ 2 := by nlinarith
              rwa [mul_pow] at this
            exact le_trans (hBetaLeOne i) h2
        _ = δ0 ^ 2 * ∑ i ∈ S, (s i)⁻¹ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ δ0 ^ 2 * ∑ i, (s i)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg δ0)
        _ ≤ δ0 ^ 2 * ((((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hFrobAll (sq_nonneg δ0)
    have hAlphaS : ∑ i ∈ S, (αMode i / s i) ^ 2 ≤
        ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
      calc ∑ i ∈ S, (αMode i / s i) ^ 2
          ≤ ∑ i, (αMode i / s i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = frobNormSqC (Ainv * inputProjOp (Dc := Dc) vIn) := hWeightedAlpha
        _ ≤ ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := hFrobIn
    have hSumS : ‖∑ i ∈ S, modeTerm i‖ ≤
        δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
      calc ‖∑ i ∈ S, modeTerm i‖
          ≤ ∑ i ∈ S, ‖modeTerm i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ S, βMode i * (αMode i / s i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hsT_pos : 0 < s i / α_A := div_pos (hs i).1 hα
            have hsT_le1 : s i / α_A ≤ 1 := (div_le_one hα).mpr (hs i).2
            have h1sub_nn : 0 ≤ 1 - (s i / α_A) ^ 2 := by nlinarith
            have h1sub_le1 : 1 - (s i / α_A) ^ 2 ≤ 1 := by nlinarith
            have hpow_le1 : (1 - (s i / α_A) ^ 2) ^ K ≤ 1 := pow_le_one₀ h1sub_nn h1sub_le1
            dsimp only [modeTerm]
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (pow_nonneg h1sub_nn K) (hs i).1.le)]
            calc ((1 - (s i / α_A) ^ 2) ^ K / s i) * ‖(Uᴴ * (shiftOp (Dc := Dc) vIn vOut)ᴴ * W) i i‖
                ≤ (1 / s i) * (αMode i * βMode i) :=
                  mul_le_mul (div_le_div_of_nonneg_right hpow_le1 (hs i).1.le)
                    (hModeBound i) (norm_nonneg _) (div_nonneg zero_le_one (hs i).1.le)
              _ = βMode i * (αMode i / s i) := by ring
        _ ≤ Real.sqrt (∑ i ∈ S, (βMode i) ^ 2) * Real.sqrt (∑ i ∈ S, (αMode i / s i) ^ 2) :=
            real_cauchy_schwarz S βMode (fun i => αMode i / s i)
              (fun _ _ => Real.sqrt_nonneg _)
              (fun i _ => div_nonneg (Real.sqrt_nonneg _) (hs i).1.le)
        _ ≤ Real.sqrt (δ0 ^ 2 * ((((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2)) *
            Real.sqrt (((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hBetaS) (Real.sqrt_le_sqrt hAlphaS)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
            have hprod_nn : 0 ≤ δ0 ^ 2 * ((((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) := by
              positivity
            rw [← Real.sqrt_mul hprod_nn]
            have hrew :
                (δ0 ^ 2 * ((((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2)) *
                (((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) =
                (δ0 * ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) ^ 2 *
                  (((T + 2 : ℕ) : ℝ) / 2) := by
              push_cast; ring
            rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            ring
    calc (Real.sqrt Ds / (Dc : ℝ) ^ 2) * ‖∑ i ∈ S, modeTerm i‖
        ≤ (Real.sqrt Ds / (Dc : ℝ) ^ 2) *
            (δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hSumS (div_nonneg hsqrtDs_nn hDc2_pos.le)
      _ = δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * ((Ds : ℝ) ^ 2 * Real.sqrt Ds) := by
          field_simp [hDc2_pos.ne']
      _ = δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * ((Ds : ℝ) ^ ((5 : ℝ) / 2)) := by
          rw [rpow_five_halves_eq (Ds : ℝ) (Nat.cast_nonneg Ds)]

/-! #### `(T + 1)`-Step Block Lower-Bidiagonal Clock Liouville Matrix `A = I - S` & Exact Inverse -/

/-- `(T + 1)`-step block lower-bidiagonal Liouville transition matrix `A = I - S` on
    `(Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)`. -/
def clockTransitionMat {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc)) :
    Matrix ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))
           ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨⟨t1, p1⟩, c1⟩ ⟨⟨t2, p2⟩, c2⟩ =>
    (if t1 = t2 ∧ p1 = p2 ∧ c1 = c2 then (1 : ℂ) else 0) -
    if h : t1.val = t2.val + 1 then
      bipartiteLiouvilleMat (steps ⟨t2.val, by omega⟩).op (p1, c1) (p2, c2)
    else 0

/-- Explicit block lower-triangular CPTP inverse `A^{-1}` whose `(t1, t2)` block (`t2 ≤ t1`) is
    the segment CPTP Liouville matrix `M_{t1 ← t2} = M_{E_{t1} ∘ ⋯ ∘ E_{t2+1}}`. -/
def clockInvMat {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc)) :
    Matrix ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))
           ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)) ℂ :=
  fun ⟨⟨t1, p1⟩, c1⟩ ⟨⟨t2, p2⟩, c2⟩ =>
    if h : t2.val ≤ t1.val then
      bipartiteLiouvilleMat
        (ComplexKrausChannel.segmentAux steps t2.val (t1.val - t2.val) (by omega)).op
        (p1, c1) (p2, c2)
    else 0

private lemma segmentAux_zero {T : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (steps : Fin T → ComplexKrausChannel α) (i : ℕ) (h : i + 0 ≤ T) :
    ComplexKrausChannel.segmentAux steps i 0 h = ComplexKrausChannel.id α := rfl

private lemma segmentAux_succ {T : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (steps : Fin T → ComplexKrausChannel α) (i n : ℕ) (h : i + (n + 1) ≤ T) :
    ComplexKrausChannel.segmentAux steps i (n + 1) h =
      (steps ⟨i + n, by omega⟩).comp (ComplexKrausChannel.segmentAux steps i n (by omega)) := rfl

private lemma segmentAux_congr_len {T : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (steps : Fin T → ComplexKrausChannel α) (i n1 n2 : ℕ) (hn : n1 = n2)
    (h1 : i + n1 ≤ T) (h2 : i + n2 ≤ T) :
    ComplexKrausChannel.segmentAux steps i n1 h1 =
      ComplexKrausChannel.segmentAux steps i n2 h2 := by
  subst hn; rfl

/-- Exact matrix inverse identity `A * A^{-1} = 1` for the `(T + 1)`-step clock Liouville matrix. -/
theorem clockTransitionMat_mul_inv {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc)) :
    clockTransitionMat steps * clockInvMat steps = 1 := by
  ext ⟨⟨t1, p1⟩, c1⟩ ⟨⟨t2, p2⟩, c2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type (fun tp : Fin (T + 1) × (Fin Ds × Fin Ds) =>
    ∑ c : Fin Dc × Fin Dc,
      clockTransitionMat steps ((t1, p1), c1) (tp, c) *
        clockInvMat steps (tp, c) ((t2, p2), c2))]
  have hsplit :
      ∑ t : Fin (T + 1), ∑ p : Fin Ds × Fin Ds, ∑ c : Fin Dc × Fin Dc,
        clockTransitionMat steps ((t1, p1), c1) ((t, p), c) *
          clockInvMat steps ((t, p), c) ((t2, p2), c2) =
      clockInvMat steps ((t1, p1), c1) ((t2, p2), c2) -
        if ht : 0 < t1.val then
          ∑ p : Fin Ds × Fin Ds, ∑ c : Fin Dc × Fin Dc,
            bipartiteLiouvilleMat (steps ⟨t1.val - 1, by omega⟩).op (p1, c1) (p, c) *
              clockInvMat steps ((⟨t1.val - 1, by omega⟩, p), c) ((t2, p2), c2)
        else 0 := by
    simp only [clockTransitionMat, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single t1]
      · rw [Finset.sum_eq_single p1]
        · rw [Finset.sum_eq_single c1]
          · simp
          · intro c _ hc; simp [hc.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases ht : 0 < t1.val
      · simp only [ht, ↓reduceDIte]
        let tPrev : Fin (T + 1) := ⟨t1.val - 1, by omega⟩
        rw [Finset.sum_eq_single tPrev]
        · have heq : t1.val = tPrev.val + 1 := by dsimp [tPrev]; omega
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
          split_ifs
          rfl
        · intro t _ hne
          have hne' : t1.val ≠ t.val + 1 := fun h => hne (Fin.ext (by dsimp [tPrev]; omega))
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ht, ↓reduceDIte]
        exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            have : t1.val ≠ t.val + 1 := by omega
            simp [this]
  rw [hsplit]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases ht12 : t2.val < t1.val
  · have htpos : 0 < t1.val := by omega
    have hle1 : t2.val ≤ t1.val := by omega
    have hlePrev : t2.val ≤ t1.val - 1 := by omega
    have hne : t1 ≠ t2 := fun e => by subst e; omega
    simp only [htpos, ↓reduceDIte, hne, false_and, ↓reduceIte, clockInvMat, hle1, hlePrev]
    have hsub_eq : t1.val - t2.val = (t1.val - 1 - t2.val) + 1 := by omega
    have hseg :
        bipartiteLiouvilleMat
          (ComplexKrausChannel.segmentAux steps t2.val (t1.val - t2.val) (by omega)).op =
        bipartiteLiouvilleMat (steps ⟨t1.val - 1, by omega⟩).op *
        bipartiteLiouvilleMat
          (ComplexKrausChannel.segmentAux steps t2.val (t1.val - 1 - t2.val) (by omega)).op := by
      have hch :
          ComplexKrausChannel.segmentAux steps t2.val (t1.val - t2.val) (by omega) =
          ComplexKrausChannel.comp (steps ⟨t2.val + (t1.val - 1 - t2.val), by omega⟩)
            (ComplexKrausChannel.segmentAux steps t2.val (t1.val - 1 - t2.val) (by omega)) := by
        rw [segmentAux_congr_len steps t2.val (t1.val - t2.val) ((t1.val - 1 - t2.val) + 1)
          hsub_eq _ (by omega), segmentAux_succ]
      rw [hch, bipartiteLiouvilleMat_comp]
      have hstep : (⟨t2.val + (t1.val - 1 - t2.val), by omega⟩ : Fin T) = ⟨t1.val - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hstep]
    rw [hseg, Matrix.mul_apply, Fintype.sum_prod_type]
    exact sub_self _
  · by_cases heq : t1 = t2
    · subst heq
      have hterm2 :
          (if ht : 0 < t1.val then
            ∑ p : Fin Ds × Fin Ds, ∑ c : Fin Dc × Fin Dc,
              bipartiteLiouvilleMat (steps ⟨t1.val - 1, by omega⟩).op (p1, c1) (p, c) *
                clockInvMat steps ((⟨t1.val - 1, by omega⟩, p), c) ((t1, p2), c2)
          else 0) = 0 := by
        split_ifs with ht
        · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            have : ¬ (t1.val ≤ t1.val - 1) := by omega
            simp [clockInvMat, this]
        · rfl
      rw [hterm2, sub_zero]
      simp only [clockInvMat, le_refl, ↓reduceDIte, true_and]
      have h0 : t1.val - t1.val = 0 := Nat.sub_self _
      have hid :
          bipartiteLiouvilleMat
            (ComplexKrausChannel.segmentAux steps t1.val (t1.val - t1.val) (by omega)).op = 1 := by
        rw [segmentAux_congr_len steps t1.val (t1.val - t1.val) 0 h0 _ (by omega), segmentAux_zero]
        exact bipartiteLiouvilleMat_id Ds Dc
      simp only [hid, Matrix.one_apply, Prod.mk.injEq]
    · have hgt : t1.val < t2.val := by
        have hne : t1.val ≠ t2.val := fun h => heq (Fin.ext h)
        omega
      have h1 : ¬ (t2.val ≤ t1.val) := by omega
      have h2 : ¬ (t2.val ≤ t1.val - 1) := by omega
      simp only [heq, false_and, ↓reduceIte, clockInvMat, h1, h2, ↓reduceDIte]
      split_ifs with ht
      · simp
      · simp

/-- Exact `(T, 0)` clock block of `clockInvMat` equals `bipartiteLiouvilleMat (circuit steps)`. -/
theorem clockInvMat_block_T_0 {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    (p1 p2 : Fin Ds × Fin Ds) (c1 c2 : Fin Dc × Fin Dc) :
    clockInvMat steps ((Fin.last T, p1), c1) ((0, p2), c2) =
      bipartiteLiouvilleMat (ComplexKrausChannel.circuit steps).op (p1, c1) (p2, c2) := by
  simp [clockInvMat, ComplexKrausChannel.circuit]

private lemma sum_lowerTri_ones_real (m : ℕ) :
    ∑ t1 : Fin m, ∑ t2 : Fin m, (if t2.val ≤ t1.val then (1 : ℝ) else 0) =
      ((m * (m + 1) : ℕ) : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ t1 : Fin m, ∑ t2 : Fin (m + 1),
          (if t2.val ≤ t1.castSucc.val then (1 : ℝ) else 0) =
          ∑ t1 : Fin m, ∑ t2 : Fin m, (if t2.val ≤ t1.val then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [Fin.sum_univ_castSucc]
        have hnot : ¬ (m ≤ t1.val) := by have := t1.isLt; omega
        simp [hnot]
      have h2 : ∑ t2 : Fin (m + 1),
          (if t2.val ≤ (Fin.last m).val then (1 : ℝ) else 0) = ((m + 1 : ℕ) : ℝ) := by
        have hall : ∀ t2 : Fin (m + 1),
            (if t2.val ≤ (Fin.last m).val then (1 : ℝ) else 0) = 1 := fun t2 => by
          have := t2.isLt; simp [show t2.val ≤ m by omega]
        simp_rw [hall]; simp
      rw [h1, h2, ih]
      push_cast; ring

/-- Universal CPTP triangular Frobenius bound `‖A^{-1}‖_F^2 ≤ ((T+1)(T+2)/2) D_s^2 D_c^2`. -/
theorem clockInvMat_frob_sq_le {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc)) :
    frobNormSqC (clockInvMat steps) ≤
      (((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
  let eBlock :
      ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)) ≃
      Fin (T + 1) × ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) :=
    { toFun := fun ⟨⟨t, p⟩, c⟩ => (t, (p, c))
      invFun := fun ⟨t, ⟨p, c⟩⟩ => ((t, p), c)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hgroup :
      frobNormSqC (clockInvMat steps) =
      ∑ t1 : Fin (T + 1), ∑ t2 : Fin (T + 1),
        if h : t2.val ≤ t1.val then
          frobNormSqC (bipartiteLiouvilleMat
            (ComplexKrausChannel.segmentAux steps t2.val (t1.val - t2.val) (by omega)).op)
        else 0 := by
    unfold frobNormSqC
    rw [← Equiv.sum_comp eBlock.symm]
    simp_rw [← Equiv.sum_comp eBlock.symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    have hsplit2 : ∀ pc1 : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
        ∑ y : Fin (T + 1) × ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)),
          ‖clockInvMat steps (eBlock.symm (t1, pc1)) (eBlock.symm y)‖ ^ 2 =
        ∑ t2 : Fin (T + 1), ∑ pc2 : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
          ‖clockInvMat steps (eBlock.symm (t1, pc1)) (eBlock.symm (t2, pc2))‖ ^ 2 :=
      fun _ => Fintype.sum_prod_type _
    simp_rw [hsplit2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    by_cases h : t2.val ≤ t1.val
    · simp only [h, ↓reduceDIte, eBlock, Equiv.symm_mk, Equiv.coe_fn_mk, clockInvMat]
    · simp only [h, ↓reduceDIte, eBlock, Equiv.symm_mk, Equiv.coe_fn_mk, clockInvMat,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  rw [hgroup]
  calc ∑ t1 : Fin (T + 1), ∑ t2 : Fin (T + 1),
          (if h : t2.val ≤ t1.val then
            frobNormSqC (bipartiteLiouvilleMat
              (ComplexKrausChannel.segmentAux steps t2.val (t1.val - t2.val) (by omega)).op)
          else 0)
      ≤ ∑ t1 : Fin (T + 1), ∑ t2 : Fin (T + 1),
          (if t2.val ≤ t1.val then (1 : ℝ) else 0) * ((Ds * Dc : ℕ) : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum fun t2 _ => ?_
        by_cases h : t2.val ≤ t1.val
        · simp only [h, ↓reduceDIte, ↓reduceIte, one_mul]
          exact complex_cptp_liouville_frob_sq_le_dim_sq _
        · simp [h]
    _ = (∑ t1 : Fin (T + 1), ∑ t2 : Fin (T + 1), (if t2.val ≤ t1.val then (1 : ℝ) else 0)) *
          ((Ds * Dc : ℕ) : ℝ) ^ 2 := by
        simp_rw [← Finset.sum_mul]
    _ = (((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
        rw [sum_lowerTri_ones_real (T + 1)]
        push_cast; ring

/-- Clock input vector `|0_clock, s_0, s_0⟩` on `Fin (T + 1) × (Fin Ds × Fin Ds)`. -/
def clockVIn {T Ds : ℕ} (s0 : Fin Ds) : Fin (T + 1) × (Fin Ds × Fin Ds) → ℂ :=
  fun ⟨t, p⟩ => if t = 0 ∧ p = (s0, s0) then 1 else 0

/-- Clock output vector `|T_clock, ψ_out^(s)⟩` on `Fin (T + 1) × (Fin Ds × Fin Ds)`. -/
noncomputable def clockVOut {T Ds : ℕ} (O : Matrix (Fin Ds) (Fin Ds) ℂ) :
    Fin (T + 1) × (Fin Ds × Fin Ds) → ℂ :=
  fun ⟨t, p⟩ => if t = Fin.last T then psiOutVec O p else 0

theorem clockVIn_norm_sq {T Ds : ℕ} (s0 : Fin Ds) :
    ∑ p : Fin (T + 1) × (Fin Ds × Fin Ds), ‖clockVIn (T := T) s0 p‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (0, (s0, s0))]
  · simp [clockVIn]
  · intro x _ hx
    have h : ¬ (x.1 = 0 ∧ x.2 = (s0, s0)) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
    simp [clockVIn, h]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem clockVOut_accObservable_norm_sq {T Ds : ℕ} (hDs : 0 < Ds) (acc : Fin Ds → Bool) :
    ∑ p : Fin (T + 1) × (Fin Ds × Fin Ds), ‖clockVOut (T := T) (accObservable acc) p‖ ^ 2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last T)]
  · simp only [clockVOut, ↓reduceIte]
    exact psiOutVec_accObservable_norm_sq hDs acc
  · intro t _ ht
    exact Finset.sum_eq_zero fun _ _ => by simp [clockVOut, ht]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Universal CPTP reachable-column Frobenius bound
    `‖A^{-1} P_in‖_F^2 ≤ (T + 1) D_s^2 D_c^2` for ANY `T`-step CPTP circuit. -/
theorem clockInvMat_pin_frob_sq_le {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc)) (s0 : Fin Ds) :
    frobNormSqC (clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) ≤
      ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
  have hEntry : ∀ (t1 : Fin (T + 1)) (p1 : Fin Ds × Fin Ds) (c1 : Fin Dc × Fin Dc)
      (t2 : Fin (T + 1)) (p2 : Fin Ds × Fin Ds) (c2 : Fin Dc × Fin Dc),
      (clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) ((t1, p1), c1) ((t2, p2), c2) =
        if t2 = 0 ∧ p2 = (s0, s0) then
          clockInvMat steps ((t1, p1), c1) ((0, (s0, s0)), c2)
        else 0 := by
    intro t1 p1 c1 t2 p2 c2
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0, (s0, s0))]
    · rw [Finset.sum_eq_single c2]
      · dsimp only [inputProjOp, shiftOp, clockVIn]
        by_cases h : t2 = 0 ∧ p2 = (s0, s0)
        · simp [h.1, h.2]
        · simp [h]
      · intro c _ hc; simp [inputProjOp, shiftOp, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro tp _ htp
      have hnot : ¬ (tp.1 = 0 ∧ tp.2 = (s0, s0)) := fun ⟨h1, h2⟩ => htp (Prod.ext h1 h2)
      exact Finset.sum_eq_zero fun _ _ => by simp [inputProjOp, shiftOp, clockVIn, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold frobNormSqC
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ (t1 : Fin (T + 1)) (p1 : Fin Ds × Fin Ds) (c1 : Fin Dc × Fin Dc),
      ∑ y : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc),
        ‖(clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) ((t1, p1), c1) y‖ ^ 2 =
      ∑ c2 : Fin Dc × Fin Dc, ‖clockInvMat steps ((t1, p1), c1) ((0, (s0, s0)), c2)‖ ^ 2 := by
    intro t1 p1 c1
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0, (s0, s0))]
    · refine Finset.sum_congr rfl fun c2 _ => by rw [hEntry]; simp
    · intro tp _ htp
      have hnot : ¬ (tp.1 = 0 ∧ tp.2 = (s0, s0)) := fun ⟨h1, h2⟩ => htp (Prod.ext h1 h2)
      exact Finset.sum_eq_zero fun c2 _ => by rw [hEntry]; simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrew :
      ∑ c1 : Fin Dc × Fin Dc, ∑ tp1 : Fin (T + 1) × (Fin Ds × Fin Ds),
        ∑ y : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc),
          ‖(clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) (tp1, c1) y‖ ^ 2 =
      ∑ t1 : Fin (T + 1), ∑ p1 : Fin Ds × Fin Ds, ∑ c1 : Fin Dc × Fin Dc,
        ∑ c2 : Fin Dc × Fin Dc, ‖clockInvMat steps ((t1, p1), c1) ((0, (s0, s0)), c2)‖ ^ 2 := by
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type (fun tp1 : Fin (T + 1) × (Fin Ds × Fin Ds) =>
      ∑ c1 : Fin Dc × Fin Dc,
        ∑ y : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc),
          ‖(clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) (tp1, c1) y‖ ^ 2)]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun p1 _ =>
      Finset.sum_congr rfl fun c1 _ => hinner t1 p1 c1
  rw [hrew]
  calc ∑ t1 : Fin (T + 1), ∑ p1 : Fin Ds × Fin Ds, ∑ c1 : Fin Dc × Fin Dc,
          ∑ c2 : Fin Dc × Fin Dc, ‖clockInvMat steps ((t1, p1), c1) ((0, (s0, s0)), c2)‖ ^ 2
      ≤ ∑ t1 : Fin (T + 1), frobNormSqC (bipartiteLiouvilleMat
          (ComplexKrausChannel.segmentAux steps 0 t1.val (by omega)).op) := by
        refine Finset.sum_le_sum fun t1 _ => ?_
        unfold frobNormSqC
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun p1 _ => Finset.sum_le_sum fun c1 _ => ?_
        conv_rhs => rw [Fintype.sum_prod_type]
        have hstep :
            ∑ c2 : Fin Dc × Fin Dc, ‖clockInvMat steps ((t1, p1), c1) ((0, (s0, s0)), c2)‖ ^ 2 =
            ∑ c2 : Fin Dc × Fin Dc,
              ‖bipartiteLiouvilleMat (ComplexKrausChannel.segmentAux steps 0 t1.val (by omega)).op
                (p1, c1) ((s0, s0), c2)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun c2 _ => ?_
          simp [clockInvMat]
        rw [hstep]
        exact Finset.single_le_sum
          (f := fun p2 : Fin Ds × Fin Ds => ∑ c2 : Fin Dc × Fin Dc,
            ‖bipartiteLiouvilleMat (ComplexKrausChannel.segmentAux steps 0 t1.val (by omega)).op
              (p1, c1) (p2, c2)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ (s0, s0))
    _ ≤ ∑ _t1 : Fin (T + 1), ((Ds * Dc : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum fun t1 _ => complex_cptp_liouville_frob_sq_le_dim_sq _
    _ = ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Exact trace extraction of the `(T, 0)` block:
    `Tr(A^{-1} U_shift†) = Tr_{D_c^2}(⟨ψ_out^(s)| M_Φ |s_0, s_0⟩)`. -/
theorem trace_clockInvMat_shiftOp_eq {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    (O : Matrix (Fin Ds) (Fin Ds) ℂ) (s0 : Fin Ds) :
    Matrix.trace (clockInvMat steps * (shiftOp (Dc := Dc) (clockVIn (T := T) s0) (clockVOut (T := T) O))ᴴ) =
      Matrix.trace (doubledCatalystContract
        (bipartiteLiouvilleMat (ComplexKrausChannel.circuit steps).op) (psiOutVec O) s0) := by
  unfold Matrix.trace doubledCatalystContract
  simp only [Matrix.diag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last T)]
  · refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0, (s0, s0))]
    · rw [Finset.sum_eq_single c1]
      · simp only [Matrix.conjTranspose_apply, shiftOp, clockVIn, clockVOut, ↓reduceIte,
          and_self, star_one, mul_one, clockInvMat_block_T_0]
        ring
      · intro c2 _ hc2; simp [Matrix.conjTranspose_apply, shiftOp, hc2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro tp _ htp
      have hnot : ¬ (tp.1 = 0 ∧ tp.2 = (s0, s0)) := fun ⟨h1, h2⟩ => htp (Prod.ext h1 h2)
      exact Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.conjTranspose_apply, shiftOp, clockVIn, hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t1 _ ht1
    exact Finset.sum_eq_zero fun p1 _ => by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun _ _ => by
        simp [Matrix.conjTranspose_apply, shiftOp, clockVOut, ht1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any operator-norm upper bound `α_A` on `clockTransitionMat steps` automatically satisfies
    `1 ≤ α_A` (verified on any basis state at clock step `T`). -/
theorem clockTransitionMat_op_norm_ge_one {T Ds Dc : ℕ} (hDs : 0 < Ds) (hDc : 0 < Dc)
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    {α_A : ℝ} (hα : 0 < α_A)
    (hOp : ∀ v, ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2 ≤ α_A ^ 2 * ∑ x, ‖v x‖ ^ 2) :
    1 ≤ α_A := by
  let x0 : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc) :=
    ((Fin.last T, (⟨0, hDs⟩, ⟨0, hDs⟩)), (⟨0, hDc⟩, ⟨0, hDc⟩))
  let v : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc) → ℂ := fun x => if x = x0 then 1 else 0
  have hv_norm : ∑ x, ‖v x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x0]
    · simp [v]
    · intro x _ hx; simp [v, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAv_x0 : (clockTransitionMat steps *ᵥ v) x0 = 1 := by
    simp only [Matrix.mulVec, dotProduct, v]
    rw [Finset.sum_eq_single x0]
    · simp only [↓reduceIte, mul_one, clockTransitionMat, x0, Fin.val_last, and_self]
      simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hge : 1 ≤ ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2 := by
    calc (1 : ℝ) = ‖(clockTransitionMat steps *ᵥ v) x0‖ ^ 2 := by rw [hAv_x0]; simp
      _ ≤ ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2 :=
          Finset.single_le_sum (f := fun x => ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ x0)
  have hbound := hOp v
  rw [hv_norm, mul_one] at hbound
  nlinarith

/-- Step-wise operator-norm bound `‖M_t‖_op ≤ α_step` implies `‖A‖_op ≤ 1 + α_step` on the
    `(T + 1)`-step clock transition matrix `A = I - S` (yielding `α_A = 1 + √2` for elementary
    unitaries, projective measurements, and single-qubit resets). -/
theorem clockTransitionMat_op_norm_of_step_bound {T Ds Dc : ℕ}
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    {α_step : ℝ} (hstep_nn : 0 ≤ α_step)
    (hStep : ∀ (t : Fin T) (v : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc) → ℂ),
      ∑ x, ‖(bipartiteLiouvilleMat (steps t).op *ᵥ v) x‖ ^ 2 ≤ α_step ^ 2 * ∑ x, ‖v x‖ ^ 2) :
    ∀ v, ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2 ≤ (1 + α_step) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  intro v
  let Sv : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc) → ℂ := fun ⟨⟨t1, p1⟩, c1⟩ =>
    if h : 0 < t1.val then
      (bipartiteLiouvilleMat (steps ⟨t1.val - 1, by omega⟩).op *ᵥ
        fun pc => v ((⟨t1.val - 1, by omega⟩, pc.1), pc.2)) (p1, c1)
    else 0
  have hAv_eq : ∀ x, (clockTransitionMat steps *ᵥ v) x = v x - Sv x := by
    intro ⟨⟨t1, p1⟩, c1⟩
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type (fun tp : Fin (T + 1) × (Fin Ds × Fin Ds) =>
      ∑ c : Fin Dc × Fin Dc,
        clockTransitionMat steps ((t1, p1), c1) (tp, c) * v (tp, c))]
    have hsub :
        ∑ t : Fin (T + 1), ∑ p : Fin Ds × Fin Ds, ∑ c : Fin Dc × Fin Dc,
          clockTransitionMat steps ((t1, p1), c1) ((t, p), c) * v ((t, p), c) =
        v ((t1, p1), c1) - Sv ((t1, p1), c1) := by
      simp only [clockTransitionMat, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single t1]
        · rw [Finset.sum_eq_single p1]
          · rw [Finset.sum_eq_single c1]
            · simp
            · intro c _ hc; simp [hc.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro p _ hp; exact Finset.sum_eq_zero fun _ _ => by simp [hp.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro t _ ht; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · dsimp only [Sv]
        by_cases ht : 0 < t1.val
        · simp only [ht, ↓reduceDIte]
          let tPrev : Fin (T + 1) := ⟨t1.val - 1, by omega⟩
          rw [Finset.sum_eq_single tPrev]
          · have heq : t1.val = tPrev.val + 1 := by dsimp [tPrev]; omega
            simp only [Matrix.mulVec, dotProduct]
            conv_rhs => rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
            split_ifs
            rfl
          · intro t _ hne
            have hne' : t1.val ≠ t.val + 1 := fun h => hne (Fin.ext (by dsimp [tPrev]; omega))
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ht, ↓reduceDIte]
          exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by
              have : t1.val ≠ t.val + 1 := by omega
              simp [this]
    exact hsub
  have hSv_bound : ∑ x, ‖Sv x‖ ^ 2 ≤ α_step ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
    let eBlock :
        ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)) ≃
        Fin (T + 1) × ((Fin Ds × Fin Ds) × (Fin Dc × Fin Dc)) :=
      { toFun := fun ⟨⟨t, p⟩, c⟩ => (t, (p, c))
        invFun := fun ⟨t, ⟨p, c⟩⟩ => ((t, p), c)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [← Equiv.sum_comp eBlock.symm, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eBlock.symm, Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    have hzero : ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
        ‖Sv (eBlock.symm (0, pc))‖ ^ 2 = 0 := by
      simp [eBlock, Sv]
    rw [hzero, zero_add]
    calc ∑ t : Fin T, ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
            ‖Sv (eBlock.symm (t.succ, pc))‖ ^ 2
        ≤ ∑ t : Fin T, α_step ^ 2 *
            ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc), ‖v (eBlock.symm (t.castSucc, pc))‖ ^ 2 := by
          refine Finset.sum_le_sum fun t _ => ?_
          have htpos : 0 < t.succ.val := Nat.succ_pos _
          have hstep_t := hStep t (fun pc => v ((t.castSucc, pc.1), pc.2))
          have hmatch :
              ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc), ‖Sv (eBlock.symm (t.succ, pc))‖ ^ 2 =
              ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
                ‖(bipartiteLiouvilleMat (steps t).op *ᵥ fun pc => v ((t.castSucc, pc.1), pc.2)) pc‖ ^ 2 := by
            refine Finset.sum_congr rfl fun ⟨p, c⟩ _ => ?_
            dsimp only [eBlock, Equiv.symm_mk, Equiv.coe_fn_mk, Sv]
            simp only [htpos, ↓reduceDIte]
            have hidx : (⟨t.succ.val - 1, by omega⟩ : Fin T) = t := Fin.ext (Nat.add_sub_cancel t.val 1)
            have hcs : (⟨t.succ.val - 1, by omega⟩ : Fin (T + 1)) = t.castSucc :=
              Fin.ext (Nat.add_sub_cancel t.val 1)
            have hv_eq : (fun pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc) =>
                v ((⟨t.succ.val - 1, by omega⟩, pc.1), pc.2)) =
                (fun pc => v ((t.castSucc, pc.1), pc.2)) :=
              funext fun pc => by rw [hcs]
            rw [hidx, hv_eq]
          rw [hmatch]
          exact hstep_t
      _ = α_step ^ 2 * ∑ t : Fin T, ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
            ‖v (eBlock.symm (t.castSucc, pc))‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ α_step ^ 2 * ∑ t : Fin (T + 1), ∑ pc : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc),
            ‖v (eBlock.symm (t, pc))‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [Fin.sum_univ_castSucc]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hCS := real_cauchy_schwarz Finset.univ (fun x => ‖v x‖) (fun x => ‖Sv x‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  have hnorm_v_nn : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt_Sv : Real.sqrt (∑ x, ‖Sv x‖ ^ 2) ≤ α_step * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
    calc Real.sqrt (∑ x, ‖Sv x‖ ^ 2)
        ≤ Real.sqrt (α_step ^ 2 * ∑ x, ‖v x‖ ^ 2) := Real.sqrt_le_sqrt hSv_bound
      _ = α_step * Real.sqrt (∑ x, ‖v x‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hstep_nn]
  calc ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2
      ≤ ∑ x, (‖v x‖ + ‖Sv x‖) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [hAv_eq x]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    _ = (∑ x, ‖v x‖ ^ 2) + 2 * (∑ x, ‖v x‖ * ‖Sv x‖) + (∑ x, ‖Sv x‖ ^ 2) := by
        have hsq : ∀ x, (‖v x‖ + ‖Sv x‖) ^ 2 = ‖v x‖ ^ 2 + 2 * (‖v x‖ * ‖Sv x‖) + ‖Sv x‖ ^ 2 :=
          fun _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ x, ‖v x‖ ^ 2) + 2 * (Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖Sv x‖ ^ 2)) +
          α_step ^ 2 * (∑ x, ‖v x‖ ^ 2) := by
        linarith
    _ ≤ (∑ x, ‖v x‖ ^ 2) +
          2 * (Real.sqrt (∑ x, ‖v x‖ ^ 2) * (α_step * Real.sqrt (∑ x, ‖v x‖ ^ 2))) +
          α_step ^ 2 * (∑ x, ‖v x‖ ^ 2) := by
        have h2 : Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖Sv x‖ ^ 2) ≤
            Real.sqrt (∑ x, ‖v x‖ ^ 2) * (α_step * Real.sqrt (∑ x, ‖v x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_Sv (Real.sqrt_nonneg _)
        linarith
    _ = (1 + α_step) ^ 2 * (∑ x, ‖v x‖ ^ 2) := by
        have hsq : Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2) = ∑ x, ‖v x‖ ^ 2 :=
          Real.mul_self_sqrt hnorm_v_nn
        calc (∑ x, ‖v x‖ ^ 2) +
              2 * (Real.sqrt (∑ x, ‖v x‖ ^ 2) * (α_step * Real.sqrt (∑ x, ‖v x‖ ^ 2))) +
              α_step ^ 2 * (∑ x, ‖v x‖ ^ 2)
            = (∑ x, ‖v x‖ ^ 2) +
              2 * α_step * (Real.sqrt (∑ x, ‖v x‖ ^ 2) * Real.sqrt (∑ x, ‖v x‖ ^ 2)) +
              α_step ^ 2 * (∑ x, ‖v x‖ ^ 2) := by ring
          _ = (1 + α_step) ^ 2 * (∑ x, ‖v x‖ ^ 2) := by rw [hsq]; ring

end Stage3SVDAnd4cCancellation

/-! ### Stage 4: End-to-End Composed `BQCL_{EPR,ε} ⊆ DQC_1` Acceptance-Bias Theorem -/

section Stage4EndToEndCollapse

/-- Explicit `D_c`-independent singular-value cutoff `δ_0(T, D_s)` making `E_small ≤ 1/24`. -/
noncomputable def dqcDelta0 (T Ds : ℕ) : ℝ :=
  (24 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) * ((Ds : ℝ) ^ ((5 : ℝ) / 2)))⁻¹

/-- Explicit `D_c`-independent qubit count `m = ⌈log_2 K_0⌉` for the uniform `k`-register. -/
noncomputable def dqcWalkLogK (T Ds : ℕ) (α_A : ℝ) : ℕ :=
  Nat.clog 2 (max 1 (Nat.ceil ((α_A / dqcDelta0 T Ds) ^ 2 *
    Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds))))

/-- Explicit `D_c`-independent power-of-two truncation order `K(T, D_s, α_A) = 2^m`. -/
noncomputable def dqcWalkK (T Ds : ℕ) (α_A : ℝ) : ℕ :=
  2 ^ dqcWalkLogK T Ds α_A

theorem dqcDelta0_pos (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) : 0 < dqcDelta0 T Ds := by
  unfold dqcDelta0
  have h1 : (0 : ℝ) < (Ds : ℝ) := Nat.cast_pos.mpr hDs
  have h2 : (0 : ℝ) < (Ds : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos h1 _
  have h3 : (0 : ℝ) < Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem dqcDelta0_le_inv24 (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) :
    dqcDelta0 T Ds ≤ (1 : ℝ) / 24 := by
  unfold dqcDelta0
  rw [one_div]
  apply inv_anti₀ (by norm_num : (0 : ℝ) < 24)
  have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
  have hT2 : (1 : ℝ) ≤ Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) := by
    rw [Real.one_le_sqrt]
    have : (2 : ℝ) ≤ ((T + 2 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ T + 2 by omega
    linarith
  have hDs1 : (1 : ℝ) ≤ (Ds : ℝ) := by exact_mod_cast hDs
  have hDs52 : (1 : ℝ) ≤ (Ds : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hDs1 (by norm_num)
  have hprod1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) := by nlinarith
  have hprod2 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) *
      (Ds : ℝ) ^ ((5 : ℝ) / 2) := by nlinarith
  linarith

/-- Explicit polynomial upper bound on `δ_0(T, D_s)^{-1}`, completely independent of `D_c`. -/
theorem dqcDelta0_inv_poly_bound (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) :
    (dqcDelta0 T Ds)⁻¹ ≤ 24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3 := by
  unfold dqcDelta0
  rw [inv_inv, rpow_five_halves_eq (Ds : ℝ) (Nat.cast_nonneg Ds)]
  have hT1 : ((T + 1 : ℕ) : ℝ) ≤ ((T + 2 : ℕ) : ℝ) := by exact_mod_cast show T + 1 ≤ T + 2 by omega
  have hT2 : Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) ≤ ((T + 2 : ℕ) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hge1 : (1 : ℝ) ≤ ((T + 2 : ℕ) : ℝ) := by exact_mod_cast show 1 ≤ T + 2 by omega
    nlinarith
  have hDs_ge1 : (1 : ℝ) ≤ (Ds : ℝ) := by exact_mod_cast hDs
  have hsqrtDs : Real.sqrt (Ds : ℝ) ≤ (Ds : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hDs_le : (Ds : ℝ) ^ 2 * Real.sqrt (Ds : ℝ) ≤ (Ds : ℝ) ^ 3 := by
    have : (Ds : ℝ) ^ 2 * Real.sqrt (Ds : ℝ) ≤ (Ds : ℝ) ^ 2 * (Ds : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrtDs (sq_nonneg _)
    linarith [show (Ds : ℝ) ^ 2 * (Ds : ℝ) = (Ds : ℝ) ^ 3 by ring]
  have hT_le : ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) ≤ ((T + 2 : ℕ) : ℝ) ^ 2 := by
    have := mul_le_mul hT1 hT2 (Real.sqrt_nonneg _) (by positivity)
    linarith [show ((T + 2 : ℕ) : ℝ) * ((T + 2 : ℕ) : ℝ) = ((T + 2 : ℕ) : ℝ) ^ 2 by ring]
  have hprod := mul_le_mul hT_le hDs_le (by positivity) (by positivity)
  nlinarith

theorem dqcWalkK_pos (T Ds : ℕ) (α_A : ℝ) : 0 < dqcWalkK T Ds α_A :=
  Nat.pow_pos (by decide : 0 < 2)

/-- Explicit polynomial upper bound on `K(T, D_s, α_A) = 2^m`, completely independent of `D_c`. -/
theorem dqcWalkK_poly_bound (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) {α_A : ℝ} (_hα : 1 ≤ α_A) :
    (dqcWalkK T Ds α_A : ℝ) ≤
      2 * (24 * α_A ^ 2 * (Ds : ℝ) * (24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3) ^ 3 + 1) := by
  set K0 : ℕ := max 1 (Nat.ceil ((α_A / dqcDelta0 T Ds) ^ 2 *
    Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds)))
  have hK0_ge1 : 1 ≤ K0 := le_max_left 1 _
  have hpow_le : dqcWalkK T Ds α_A ≤ 2 * K0 := by
    unfold dqcWalkK dqcWalkLogK
    change 2 ^ Nat.clog 2 K0 ≤ 2 * K0
    rcases eq_or_lt_of_le hK0_ge1 with h1 | hgt
    · rw [← h1]; simp
    · have hclog_pos : 0 < Nat.clog 2 K0 := Nat.clog_pos (by decide : 1 < 2) hgt
      have hpred : 2 ^ (Nat.clog 2 K0 - 1) < K0 :=
        Nat.pow_pred_clog_lt_self 2 hgt
      have hmul : 2 ^ Nat.clog 2 K0 = 2 * 2 ^ (Nat.clog 2 K0 - 1) := by
        have : Nat.clog 2 K0 = (Nat.clog 2 K0 - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
  have hδ_pos : 0 < dqcDelta0 T Ds := dqcDelta0_pos T hDs
  have hδ_inv_le := dqcDelta0_inv_poly_bound T hDs
  have hDs_ge1 : (1 : ℝ) ≤ (Ds : ℝ) := by exact_mod_cast hDs
  have hsqrtDs_ge1 : (1 : ℝ) ≤ Real.sqrt (Ds : ℝ) := Real.one_le_sqrt.mpr hDs_ge1
  have hsqrtDs_le : Real.sqrt (Ds : ℝ) ≤ (Ds : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hM_ge1 : 1 ≤ 24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds := by
    have hδ_le := dqcDelta0_le_inv24 T hDs
    rw [one_le_div hδ_pos]
    nlinarith
  have hlog_nn : 0 ≤ Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) :=
    Real.log_nonneg hM_ge1
  have hlog_le : Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) ≤
      24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds := by
    have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hM_ge1)
    linarith
  have harg_nn : 0 ≤ (α_A / dqcDelta0 T Ds) ^ 2 *
      Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) := by positivity
  have hK0_real : (K0 : ℝ) ≤
      (α_A / dqcDelta0 T Ds) ^ 2 * Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) + 1 := by
    dsimp only [K0]
    rw [Nat.cast_max]
    apply max_le
    · norm_num; linarith
    · exact (Nat.ceil_lt_add_one harg_nn).le
  have hterm_le :
      (α_A / dqcDelta0 T Ds) ^ 2 * Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) ≤
      24 * α_A ^ 2 * (Ds : ℝ) * (24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3) ^ 3 := by
    calc (α_A / dqcDelta0 T Ds) ^ 2 * Real.log (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds)
        ≤ (α_A / dqcDelta0 T Ds) ^ 2 * (24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) :=
          mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
      _ = 24 * α_A ^ 2 * Real.sqrt (Ds : ℝ) * ((dqcDelta0 T Ds)⁻¹) ^ 3 := by
          rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ 24 * α_A ^ 2 * (Ds : ℝ) * (24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3) ^ 3 := by
          have h1 : 24 * α_A ^ 2 * Real.sqrt (Ds : ℝ) ≤ 24 * α_A ^ 2 * (Ds : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrtDs_le (by positivity)
          have h2 : ((dqcDelta0 T Ds)⁻¹) ^ 3 ≤ (24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3) ^ 3 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hδ_pos.le) hδ_inv_le 3
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpow_real : (dqcWalkK T Ds α_A : ℝ) ≤ 2 * (K0 : ℝ) := by exact_mod_cast hpow_le
  linarith

/-- Large-mode error guarantee for `K = dqcWalkK T Ds α_A`:
    `(√D_s / δ_0) (1 - (δ_0 / α_A)^2)^K ≤ 1/24`. -/
theorem dqcWalkK_large_mode_error_le (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) {α_A : ℝ} (hα : 1 ≤ α_A) :
    (Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) *
      (1 - (dqcDelta0 T Ds / α_A) ^ 2) ^ dqcWalkK T Ds α_A ≤ (1 : ℝ) / 24 := by
  have hδ_pos : 0 < dqcDelta0 T Ds := dqcDelta0_pos T hDs
  have hδ_le : dqcDelta0 T Ds ≤ α_A := le_trans (dqcDelta0_le_inv24 T hDs) (by linarith)
  have hα_pos : 0 < α_A := lt_of_lt_of_le zero_lt_one hα
  set q : ℝ := (dqcDelta0 T Ds / α_A) ^ 2
  set M : ℝ := 24 * Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds
  have hq_pos : 0 < q := sq_pos_of_pos (div_pos hδ_pos hα_pos)
  have hq_le1 : q ≤ 1 := by
    have : dqcDelta0 T Ds / α_A ≤ 1 := (div_le_one hα_pos).mpr hδ_le
    have : 0 < dqcDelta0 T Ds / α_A := div_pos hδ_pos hα_pos
    dsimp only [q]; nlinarith
  have hM_pos : 0 < M := by
    have : 0 < Real.sqrt (Ds : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDs)
    positivity
  have hK_ge : (α_A / dqcDelta0 T Ds) ^ 2 * Real.log M ≤ (dqcWalkK T Ds α_A : ℝ) := by
    have hclog_ge : max 1 (Nat.ceil ((α_A / dqcDelta0 T Ds) ^ 2 * Real.log M)) ≤
        dqcWalkK T Ds α_A :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have hceil_le : Nat.ceil ((α_A / dqcDelta0 T Ds) ^ 2 * Real.log M) ≤ dqcWalkK T Ds α_A :=
      le_trans (le_max_right _ _) hclog_ge
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
  have hKq : Real.log M ≤ (dqcWalkK T Ds α_A : ℝ) * q := by
    have hmul := mul_le_mul_of_nonneg_right hK_ge hq_pos.le
    have hcancel : (α_A / dqcDelta0 T Ds) ^ 2 * Real.log M * q = Real.log M := by
      dsimp only [q]; field_simp [hδ_pos.ne', hα_pos.ne']
    rwa [hcancel] at hmul
  have hexp_bound : (1 - q) ^ dqcWalkK T Ds α_A ≤ M⁻¹ := by
    calc (1 - q) ^ dqcWalkK T Ds α_A
        ≤ (Real.exp (-q)) ^ dqcWalkK T Ds α_A := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp (-q)]
      _ = Real.exp (-((dqcWalkK T Ds α_A : ℝ) * q)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(Real.log M)) := Real.exp_le_exp.mpr (neg_le_neg hKq)
      _ = M⁻¹ := by rw [Real.exp_neg, Real.exp_log hM_pos]
  calc (Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) * (1 - q) ^ dqcWalkK T Ds α_A
      ≤ (Real.sqrt (Ds : ℝ) / dqcDelta0 T Ds) * M⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_bound (div_nonneg (Real.sqrt_nonneg _) hδ_pos.le)
    _ = (1 : ℝ) / 24 := by
        dsimp only [M]
        have hsqrt_ne : Real.sqrt (Ds : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDs)).ne'
        field_simp [hδ_pos.ne', hsqrt_ne]

/-- Small-mode error guarantee for `δ_0 = dqcDelta0 T Ds`:
    `δ_0 (T + 1) √((T + 2)/2) D_s^{5/2} = 1/24`. -/
theorem dqcDelta0_small_mode_error_eq (T : ℕ) {Ds : ℕ} (hDs : 0 < Ds) :
    dqcDelta0 T Ds * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) *
      ((Ds : ℝ) ^ ((5 : ℝ) / 2)) = (1 : ℝ) / 24 := by
  unfold dqcDelta0
  have h1 : (0 : ℝ) < (Ds : ℝ) := Nat.cast_pos.mpr hDs
  have h2 : (0 : ℝ) < (Ds : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos h1 _
  have h3 : (0 : ℝ) < Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have h4 : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos T)
  field_simp [h2.ne', h3.ne', h4.ne']

/-- Binomial–Chebyshev Hadamard-test `DQC` acceptance probability `p_0` for a unitary
    block-encoding `U_A` of `Ã = α_A^{-1} A`, averaging over maximally mixed coin qubits
    `(k, b) ∈ Fin K × (Fin (2K) → Bool)` and maximally mixed doubled catalyst `I_{D_c^2} / D_c^2`. -/
noncomputable def dqcHadamardAcceptProb {T Ds Dc dA : ℕ} (hdA : 0 < dA)
    (U_A : Matrix (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)))
                  (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))) ℂ)
    (acc : Fin Ds → Bool) (s0 : Fin Ds) (K : ℕ) : ℝ :=
  (1 : ℝ) / 2 + (1 : ℝ) / 2 *
    ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) *
      ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
        ((((Dc : ℝ) ^ 2)⁻¹ : ℝ) *
          (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) *
            (shiftOp (Dc := Dc) (clockVIn (T := T) s0) (clockVOut (T := T) (accObservable acc)))ᴴ)).re))

private lemma norm_ancillaBlock_mulVec_le {dA : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a0 : Fin dA) {M : Matrix (Fin dA × ι) (Fin dA × ι) ℂ} (hM : Mᴴ * M = 1) (v : ι → ℂ) :
    ∑ x : ι, ‖(ancillaBlock a0 M *ᵥ v) x‖ ^ 2 ≤ ∑ x : ι, ‖v x‖ ^ 2 := by
  let vExt : Fin dA × ι → ℂ := fun ⟨a, x⟩ => if a = a0 then v x else 0
  have h1 : ∀ x : ι, (M *ᵥ vExt) (a0, x) = (ancillaBlock a0 M *ᵥ v) x := fun x => by
    simp only [Matrix.mulVec, dotProduct, ancillaBlock]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a0]
    · simp [vExt]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [vExt, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm := unitary_mulVec_norm_sq hM vExt
  have hrhs : ∑ ax : Fin dA × ι, ‖vExt ax‖ ^ 2 = ∑ x : ι, ‖v x‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a0]
    · simp [vExt]
    · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [vExt, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ x : ι, ‖(ancillaBlock a0 M *ᵥ v) x‖ ^ 2
      = ∑ x : ι, ‖(M *ᵥ vExt) (a0, x)‖ ^ 2 := Finset.sum_congr rfl fun x _ => by rw [h1 x]
    _ ≤ ∑ a : Fin dA, ∑ x : ι, ‖(M *ᵥ vExt) (a, x)‖ ^ 2 :=
        Finset.single_le_sum (f := fun a : Fin dA => ∑ x : ι, ‖(M *ᵥ vExt) (a, x)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a0)
    _ = ∑ ax : Fin dA × ι, ‖(M *ᵥ vExt) ax‖ ^ 2 :=
        (Fintype.sum_prod_type (fun ax : Fin dA × ι => ‖(M *ᵥ vExt) ax‖ ^ 2)).symm
    _ = ∑ x : ι, ‖v x‖ ^ 2 := by rw [hnorm, hrhs]

private lemma unitary_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) : ∀ j : ℕ, (W ^ j)ᴴ * (W ^ j) = 1
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W ^ j)ᴴ (W ^ j) W,
        unitary_pow hW j, Matrix.one_mul, hW]

/-- `dqcHadamardAcceptProb` is always a valid probability in `[0, 1]` for every unitary `U_A`. -/
theorem dqcHadamardAcceptProb_mem_Icc {T Ds Dc dA K : ℕ}
    (hDs : 0 < Ds) (hDc : 0 < Dc) (hdA : 0 < dA) (hK : 0 < K)
    (U_A : Matrix (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)))
                  (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))) ℂ)
    (hU : U_Aᴴ * U_A = 1) (acc : Fin Ds → Bool) (s0 : Fin Ds) :
    0 ≤ dqcHadamardAcceptProb hdA U_A acc s0 K ∧
    dqcHadamardAcceptProb hdA U_A acc s0 K ≤ 1 := by
  have hU' : U_A * U_Aᴴ = 1 := matrix_mul_eq_one_comm hU
  have hW := szegedyWalkMat_unitary ⟨0, hdA⟩ U_A hU
  let vIn := clockVIn (T := T) s0
  let vOut := clockVOut (T := T) (accObservable acc)
  have hvIn : ∑ p, ‖vIn p‖ ^ 2 = 1 := clockVIn_norm_sq s0
  have hvOut : ∑ p, ‖vOut p‖ ^ 2 = 1 := clockVOut_accObservable_norm_sq hDs acc
  have hDc2_pos : (0 : ℝ) < (Dc : ℝ) ^ 2 := by positivity
  have hterm : ∀ j : ℕ,
      |(((Dc : ℝ) ^ 2)⁻¹) *
        (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A j * (shiftOp (Dc := Dc) vIn vOut)ᴴ)).re| ≤ 1 := by
    intro j
    let B := walkBlockOp ⟨0, hdA⟩ U_A j
    let Mj := szegedyWalkMat ⟨0, hdA⟩ U_A ^ j
    have hMj : Mjᴴ * Mj = 1 := unitary_pow hW j
    have htr : Matrix.trace (B * (shiftOp (Dc := Dc) vIn vOut)ᴴ) =
        ∑ c : Fin Dc × Fin Dc,
          ∑ x : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc),
            star (if x.2 = c then vOut x.1 else 0) *
              (B *ᵥ fun y => if y.2 = c then vIn y.1 else 0) x := by
      unfold Matrix.trace
      simp only [Matrix.diag]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      symm
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c1]
      · symm
        refine Finset.sum_congr rfl fun p1 _ => ?_
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        conv_lhs => rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p2 _ => ?_
        rw [Finset.sum_eq_single c1, Finset.sum_eq_single c1]
        · simp only [Matrix.conjTranspose_apply, shiftOp, ↓reduceIte, star_mul', star_star]; ring
        · intro c2 _ hc2; simp [hc2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro c2 _ hc2; simp [Matrix.conjTranspose_apply, shiftOp, hc2.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c2 _ hc2; exact Finset.sum_eq_zero fun _ _ => by simp [hc2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnorm_tr : ‖Matrix.trace (B * (shiftOp (Dc := Dc) vIn vOut)ᴴ)‖ ≤ (Dc : ℝ) ^ 2 := by
      rw [htr]
      calc ‖∑ c : Fin Dc × Fin Dc, _‖
          ≤ ∑ c : Fin Dc × Fin Dc, ‖∑ x, star (if x.2 = c then vOut x.1 else 0) *
              (B *ᵥ fun y => if y.2 = c then vIn y.1 else 0) x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _c : Fin Dc × Fin Dc, (1 : ℝ) := by
            refine Finset.sum_le_sum fun c _ => ?_
            let vout_c : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc) → ℂ :=
              fun x => if x.2 = c then vOut x.1 else 0
            let vin_c : (Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc) → ℂ :=
              fun y => if y.2 = c then vIn y.1 else 0
            have hcs := complex_cauchy_schwarz_norm Finset.univ vout_c (B *ᵥ vin_c)
            have hnorm_out : ∑ x, ‖vout_c x‖ ^ 2 = 1 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
              · simp [vout_c, hvOut]
              · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [vout_c, hc']
              · intro h; exact absurd (Finset.mem_univ _) h
            have hnorm_in : ∑ y, ‖vin_c y‖ ^ 2 = 1 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
              · simp [vin_c, hvIn]
              · intro c' _ hc'; exact Finset.sum_eq_zero fun _ _ => by simp [vin_c, hc']
              · intro h; exact absurd (Finset.mem_univ _) h
            have hU_dag_unit : (U_Aᴴ)ᴴ * U_Aᴴ = 1 := by
              rw [Matrix.conjTranspose_conjTranspose]; exact hU'
            have hwalk_le : ∑ x, ‖(B *ᵥ vin_c) x‖ ^ 2 ≤ 1 := by
              have hB_def : B = ancillaBlock ⟨0, hdA⟩ U_Aᴴ * ancillaBlock ⟨0, hdA⟩ Mj := rfl
              rw [hB_def, ← Matrix.mulVec_mulVec]
              calc ∑ x, ‖(ancillaBlock ⟨0, hdA⟩ U_Aᴴ *ᵥ (ancillaBlock ⟨0, hdA⟩ Mj *ᵥ vin_c)) x‖ ^ 2
                  ≤ ∑ x, ‖(ancillaBlock ⟨0, hdA⟩ Mj *ᵥ vin_c) x‖ ^ 2 :=
                    norm_ancillaBlock_mulVec_le ⟨0, hdA⟩ hU_dag_unit (ancillaBlock ⟨0, hdA⟩ Mj *ᵥ vin_c)
                _ ≤ ∑ y, ‖vin_c y‖ ^ 2 :=
                    norm_ancillaBlock_mulVec_le ⟨0, hdA⟩ hMj vin_c
                _ = 1 := hnorm_in
            calc ‖∑ x, star (vout_c x) * (B *ᵥ vin_c) x‖
                ≤ Real.sqrt 1 * Real.sqrt (∑ x, ‖(B *ᵥ vin_c) x‖ ^ 2) := by
                  rw [← hnorm_out]; exact hcs
              _ ≤ Real.sqrt 1 * Real.sqrt 1 :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hwalk_le) (Real.sqrt_nonneg _)
              _ = 1 := by simp
        _ = (Dc : ℝ) ^ 2 := by simp [sq]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hDc2_pos.le)]
    calc ((Dc : ℝ) ^ 2)⁻¹ * |(Matrix.trace (B * (shiftOp (Dc := Dc) vIn vOut)ᴴ)).re|
        ≤ ((Dc : ℝ) ^ 2)⁻¹ * ‖Matrix.trace (B * (shiftOp (Dc := Dc) vIn vOut)ᴴ)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hDc2_pos.le)
      _ ≤ ((Dc : ℝ) ^ 2)⁻¹ * (Dc : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_tr (inv_nonneg.mpr hDc2_pos.le)
      _ = 1 := inv_mul_cancel₀ hDc2_pos.ne'
  have havg_abs :
      |(((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) *
        ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
          ((((Dc : ℝ) ^ 2)⁻¹ : ℝ) *
            (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) *
              (shiftOp (Dc := Dc) vIn vOut)ᴴ)).re)| ≤ 1 := by
    have hK4_pos : (0 : ℝ) < (K : ℝ) * (4 : ℝ) ^ K := by positivity
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hK4_pos.le)]
    have hsum_le :
        |∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
          ((((Dc : ℝ) ^ 2)⁻¹ : ℝ) *
            (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) *
              (shiftOp (Dc := Dc) vIn vOut)ᴴ)).re)| ≤ (K : ℝ) * (4 : ℝ) ^ K := by
      calc |∑ k : Fin K, ∑ b : Fin (2 * K) → Bool, _|
          ≤ ∑ k : Fin K, |∑ b : Fin (2 * K) → Bool, _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
              |(((Dc : ℝ) ^ 2)⁻¹) *
                (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) *
                  (shiftOp (Dc := Dc) vIn vOut)ᴴ)).re| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, ∑ _b : Fin (2 * K) → Bool, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => hterm (dqcCoinSteps k b)
        _ = (K : ℝ) * (4 : ℝ) ^ K := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            rw [pow_mul]; push_cast; norm_num
    calc ((K : ℝ) * (4 : ℝ) ^ K)⁻¹ * |∑ k : Fin K, ∑ b : Fin (2 * K) → Bool, _|
        ≤ ((K : ℝ) * (4 : ℝ) ^ K)⁻¹ * ((K : ℝ) * (4 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK4_pos.le)
      _ = 1 := inv_mul_cancel₀ hK4_pos.ne'
  have hbounds := abs_le.mp havg_abs
  unfold dqcHadamardAcceptProb
  constructor <;> linarith

/-- **Stage 4 Flagship End-to-End Composed Theorem (`bqcl_epr_eps_in_dqc1_composed_bias_gap`)**:
    Composes Stages 1, 2, and 3 into ONE unified theorem for `BQCL_{EPR,ε} ⊆ DQC_1`:
    For ANY `T`-step CPTP circuit `Φ = E_T ∘ ⋯ ∘ E_1` on `H_s ⊗ H_c` (`D_s > 0`, arbitrary
    `D_c > 0`), ANY operator-norm bound `α_A > 0` on its `(T + 1)`-step clock transition matrix
    `A = I - S`, ANY unitary block-encoding `U_A` of `Ã = α_A^{-1} A`, and ANY target clean
    density matrix `η` (`η† = η`, `Tr η = 1`) with `ε`-EPR-catalytic trace distance
    `‖(Φ ⊗ Id_R)(|s_0⟩⟨s_0| ⊗ |Φ^+⟩⟨Φ^+|) - η ⊗ |Φ^+⟩⟨Φ^+|‖_1 ≤ ε < 1/12`:
    Setting the **explicit `D_c`-independent polynomial parameters** `δ_0 := dqcDelta0 T Ds` and
    `K := dqcWalkK T Ds α_A = 2^m`, the Binomial–Chebyshev Hadamard-test `DQC` acceptance
    probability `p_0 := dqcHadamardAcceptProb hdA U_A acc s0 K ∈ [0, 1]` satisfies:
    1. `0 < δ_0` with `δ_0⁻¹ ≤ 24 (T + 2)^2 D_s^3` and `0 < K` with
       `K ≤ 2 (24 α_A^2 D_s (24 (T + 2)^2 D_s^3)^3 + 1)` (completely independent of `D_c`!);
    2. **YES soundness**: if `p_acc(η) ≥ 2/3`, then `p_0 ≥ 1/2 + α_A / (12 K √D_s)`;
    3. **NO soundness**: if `p_acc(η) ≤ 1/3`, then `p_0 ≤ 1/2 - α_A / (12 K √D_s)`! -/
theorem bqcl_epr_eps_in_dqc1_composed_bias_gap
    {T Ds Dc dA : ℕ} (hDs : 0 < Ds) (hDc : 0 < Dc) (hdA : 0 < dA)
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    (s0 : Fin Ds) (acc : Fin Ds → Bool)
    {α_A : ℝ} (hα : 0 < α_A)
    (hOp : ∀ v, ∑ x, ‖(clockTransitionMat steps *ᵥ v) x‖ ^ 2 ≤ α_A ^ 2 * ∑ x, ‖v x‖ ^ 2)
    (U_A : Matrix (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)))
                  (Fin dA × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))) ℂ)
    (hU : U_Aᴴ * U_A = 1)
    (hBlock : ancillaBlock ⟨0, hdA⟩ U_A = ((α_A : ℂ)⁻¹) • clockTransitionMat steps)
    (η : Matrix (Fin Ds) (Fin Ds) ℂ) (hη_herm : η.IsHermitian) (hη_tr : Matrix.trace η = 1)
    {ε : ℝ} (hε_lt : ε < (1 : ℝ) / 12)
    (hEPR : hermitianTraceNorm
      ((channelApplyEPR_isHermitian (ComplexKrausChannel.circuit steps).op s0).sub
        (obsTensorEPR_isHermitian hη_herm)) ≤ ε) :
    let δ0 : ℝ := dqcDelta0 T Ds
    let K : ℕ := dqcWalkK T Ds α_A
    let p_acc : ℝ := (∑ a : Fin Ds, if acc a then η a a else 0).re
    let p0 : ℝ := dqcHadamardAcceptProb hdA U_A acc s0 K
    0 < δ0 ∧ δ0⁻¹ ≤ 24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3 ∧
    0 < K ∧ (K : ℝ) ≤ 2 * (24 * α_A ^ 2 * (Ds : ℝ) * (24 * ((T + 2 : ℕ) : ℝ) ^ 2 * (Ds : ℝ) ^ 3) ^ 3 + 1) ∧
    (0 ≤ p0 ∧ p0 ≤ 1) ∧
    ((2 : ℝ) / 3 ≤ p_acc → (1 : ℝ) / 2 + α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ)) ≤ p0) ∧
    (p_acc ≤ (1 : ℝ) / 3 → p0 ≤ (1 : ℝ) / 2 - α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ))) := by
  intro δ0 K p_acc p0
  have hα_ge1 : 1 ≤ α_A := clockTransitionMat_op_norm_ge_one hDs hDc steps hα hOp
  have hδ0_pos : 0 < δ0 := dqcDelta0_pos T hDs
  have hδ0_le_α : δ0 ≤ α_A := le_trans (dqcDelta0_le_inv24 T hDs) (by linarith)
  have hK_pos : 0 < K := dqcWalkK_pos T Ds α_A
  have hsqrtDs_pos : 0 < Real.sqrt (Ds : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hDs)
  have hDc2_pos : (0 : ℝ) < (Dc : ℝ) ^ 2 := by positivity
  obtain ⟨U, W, s, hUhU, hWhW, hs, hA_svd, hAinv_svd, hFrobEq⟩ :=
    exists_complex_svd_of_invertible (clockTransitionMat steps) (clockInvMat steps)
      (clockTransitionMat_mul_inv steps) hα hOp
  have hFrobAll : ∑ i, (s i)⁻¹ ^ 2 ≤
      (((T + 1) * (T + 2) : ℕ) : ℝ) / 2 * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 := by
    rw [← hFrobEq]; exact clockInvMat_frob_sq_le steps
  have hFrobIn : frobNormSqC (clockInvMat steps * inputProjOp (Dc := Dc) (clockVIn (T := T) s0)) ≤
      ((T + 1 : ℕ) : ℝ) * (Ds : ℝ) ^ 2 * (Dc : ℝ) ^ 2 :=
    clockInvMat_pin_frob_sq_le steps s0
  let Ushift := shiftOp (Dc := Dc) (clockVIn (T := T) s0) (clockVOut (T := T) (accObservable acc))
  obtain ⟨hErrSplit, hElarge, hEsmall⟩ :=
    truncated_neumann_svd_4c_error_bound hDs hDc
      (clockTransitionMat steps) (clockInvMat steps) U W s
      (clockVIn (T := T) s0) (clockVOut (T := T) (accObservable acc))
      (clockVIn_norm_sq s0) (clockVOut_accObservable_norm_sq hDs acc)
      hα hδ0_pos hδ0_le_α hUhU hWhW hs hA_svd hAinv_svd hFrobAll hFrobIn K
  have hErr_le_12 :
      ‖(((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
        Matrix.trace ((truncatedNeumannInv (clockTransitionMat steps) α_A K - clockInvMat steps) *
          Ushiftᴴ)‖ ≤ (1 : ℝ) / 12 := by
    have hL : (Real.sqrt Ds / δ0) * (1 - (δ0 / α_A) ^ 2) ^ K ≤ (1 : ℝ) / 24 :=
      dqcWalkK_large_mode_error_le T hDs hα_ge1
    have hS : δ0 * ((T + 1 : ℕ) : ℝ) * Real.sqrt (((T + 2 : ℕ) : ℝ) / 2) *
        ((Ds : ℝ) ^ ((5 : ℝ) / 2)) = (1 : ℝ) / 24 :=
      dqcDelta0_small_mode_error_eq T hDs
    linarith
  let μ_ideal : ℂ :=
    (((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
      Matrix.trace (clockInvMat steps * Ushiftᴴ)
  let μ_walk : ℂ :=
    (((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
      Matrix.trace (truncatedNeumannInv (clockTransitionMat steps) α_A K * Ushiftᴴ)
  have hStage1 := epr_catalytic_trace_norm_to_bias_error hDs hDc
    (ComplexKrausChannel.circuit steps).op s0 acc η hη_herm hη_tr ε hEPR
  have hμ_ideal_eq : μ_ideal =
      (((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
        Matrix.trace (doubledCatalystContract
          (bipartiteLiouvilleMat (ComplexKrausChannel.circuit steps).op)
          (psiOutVec (accObservable acc)) s0) := by
    dsimp only [μ_ideal, Ushift]
    rw [trace_clockInvMat_shiftOp_eq]
  have hIdeal_err : |μ_ideal.re - (2 * p_acc - 1)| ≤ ε := by
    rw [hμ_ideal_eq]; exact hStage1.2
  have hWalk_ideal_err : |μ_walk.re - μ_ideal.re| ≤ (1 : ℝ) / 12 := by
    have hsub : μ_walk - μ_ideal =
        (((Real.sqrt Ds / (Dc : ℝ) ^ 2 : ℝ) : ℂ)) *
          Matrix.trace ((truncatedNeumannInv (clockTransitionMat steps) α_A K - clockInvMat steps) *
            Ushiftᴴ) := by
      dsimp only [μ_walk, μ_ideal]
      rw [Matrix.sub_mul, Matrix.trace_sub, mul_sub]
    have hre : |μ_walk.re - μ_ideal.re| = |(μ_walk - μ_ideal).re| := by simp
    rw [hre, hsub]
    exact le_trans (Complex.abs_re_le_norm _) hErr_le_12
  have hTotal_err : |μ_walk.re - (2 * p_acc - 1)| ≤ ε + (1 : ℝ) / 12 := by
    have htri : |μ_walk.re - (2 * p_acc - 1)| ≤
        |μ_walk.re - μ_ideal.re| + |μ_ideal.re - (2 * p_acc - 1)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (μ_walk.re - μ_ideal.re) (μ_ideal.re - (2 * p_acc - 1))
    linarith
  have hp0_eq : p0 = (1 : ℝ) / 2 + (α_A / (2 * (K : ℝ) * Real.sqrt (Ds : ℝ))) * μ_walk.re := by
    have hAvg := uniform_coin_szegedy_walk_eq_truncated_neumann hK_pos ⟨0, hdA⟩
      (clockTransitionMat steps) hα U_A hU hBlock
    have hTraceAvg :
        ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) : ℂ) *
          ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ) =
        (((α_A / (K : ℝ) : ℝ) : ℂ)) *
          Matrix.trace (truncatedNeumannInv (clockTransitionMat steps) α_A K * Ushiftᴴ) := by
      have h1 :
          ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ) =
          Matrix.trace ((∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b)) * Ushiftᴴ) := by
        rw [Finset.sum_mul, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Matrix.trace_sum]
      rw [h1, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hAvg, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
    have hTraceAvgRe := congrArg Complex.re hTraceAvg
    have hRealMulRe : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by
      simp [Complex.mul_re]
    rw [hRealMulRe, hRealMulRe, Complex.re_sum] at hTraceAvgRe
    have hInnerRe :
        ∑ k : Fin K, (∑ b : Fin (2 * K) → Bool,
            Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ)).re =
        ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ)).re :=
      Finset.sum_congr rfl fun _ _ => Complex.re_sum _ _
    rw [hInnerRe] at hTraceAvgRe
    have hp0_pull :
        ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) *
          ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            ((((Dc : ℝ) ^ 2)⁻¹ : ℝ) *
              (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ)).re)) =
        (((Dc : ℝ) ^ 2)⁻¹) *
          ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) *
            ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
              (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ)).re) := by
      simp_rw [← Finset.mul_sum]; ring
    have hμ_walk_re : μ_walk.re =
        (Real.sqrt (Ds : ℝ) / (Dc : ℝ) ^ 2) *
          (Matrix.trace (truncatedNeumannInv (clockTransitionMat steps) α_A K * Ushiftᴴ)).re := by
      dsimp only [μ_walk]
      rw [hRealMulRe]
    dsimp only [p0, dqcHadamardAcceptProb]
    change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        ((((K : ℝ) * (4 : ℝ) ^ K)⁻¹ : ℝ) *
          ∑ k : Fin K, ∑ b : Fin (2 * K) → Bool,
            ((((Dc : ℝ) ^ 2)⁻¹ : ℝ) *
              (Matrix.trace (walkBlockOp ⟨0, hdA⟩ U_A (dqcCoinSteps k b) * Ushiftᴴ)).re)) = _
    rw [hp0_pull, hTraceAvgRe, hμ_walk_re]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp [hK_ne, hsqrtDs_pos.ne', hDc2_pos.ne']
  have hscale_pos : 0 < α_A / (2 * (K : ℝ) * Real.sqrt (Ds : ℝ)) := by positivity
  refine ⟨hδ0_pos, dqcDelta0_inv_poly_bound T hDs, hK_pos, dqcWalkK_poly_bound T hDs hα_ge1,
    dqcHadamardAcceptProb_mem_Icc hDs hDc hdA hK_pos U_A hU acc s0, ?_, ?_⟩
  · intro hYes
    have hmu_lb : (1 : ℝ) / 6 ≤ μ_walk.re := by
      have h1 := (abs_le.mp hTotal_err).1
      linarith
    rw [hp0_eq]
    have hmul := mul_le_mul_of_nonneg_left hmu_lb hscale_pos.le
    have heq : α_A / (2 * (K : ℝ) * Real.sqrt (Ds : ℝ)) * ((1 : ℝ) / 6) =
        α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ)) := by ring
    linarith
  · intro hNo
    have hmu_ub : μ_walk.re ≤ -((1 : ℝ) / 6) := by
      have h2 := (abs_le.mp hTotal_err).2
      linarith
    rw [hp0_eq]
    have hmul := mul_le_mul_of_nonneg_left hmu_ub hscale_pos.le
    have heq : α_A / (2 * (K : ℝ) * Real.sqrt (Ds : ℝ)) * (-((1 : ℝ) / 6)) =
        -(α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ))) := by ring
    linarith

/-- **Unconditional Existence Corollary (`bqcl_epr_eps_in_dqc1_exists_block_encoding`)**:
    Combining `halmos_unitary_block_encoding_exists` with `bqcl_epr_eps_in_dqc1_composed_bias_gap`,
    EVERY `T`-step `ε`-EPR-catalytic CPTP circuit (`ε < 1/12`) with step-wise Liouville norm
    `≤ α_step` (e.g. `α_step = √2`, `α_A = 1 + √2`) admits an explicit 1-ancilla-qubit (`dA = 2`)
    unitary block-encoding `U_A` whose `D_c`-independent Binomial–Chebyshev `DQC` walk separates
    `YES` (`p_acc ≥ 2/3`) from `NO` (`p_acc ≤ 1/3`) by `± α_A / (12 K √D_s)`. -/
theorem bqcl_epr_eps_in_dqc1_exists_block_encoding
    {T Ds Dc : ℕ} (hDs : 0 < Ds) (hDc : 0 < Dc)
    (steps : Fin T → ComplexKrausChannel (Fin Ds × Fin Dc))
    (s0 : Fin Ds) (acc : Fin Ds → Bool)
    {α_step : ℝ} (hstep_nn : 0 ≤ α_step)
    (hStep : ∀ (t : Fin T) (v : (Fin Ds × Fin Ds) × (Fin Dc × Fin Dc) → ℂ),
      ∑ x, ‖(bipartiteLiouvilleMat (steps t).op *ᵥ v) x‖ ^ 2 ≤ α_step ^ 2 * ∑ x, ‖v x‖ ^ 2)
    (η : Matrix (Fin Ds) (Fin Ds) ℂ) (hη_herm : η.IsHermitian) (hη_tr : Matrix.trace η = 1)
    {ε : ℝ} (hε_lt : ε < (1 : ℝ) / 12)
    (hEPR : hermitianTraceNorm
      ((channelApplyEPR_isHermitian (ComplexKrausChannel.circuit steps).op s0).sub
        (obsTensorEPR_isHermitian hη_herm)) ≤ ε) :
    let α_A : ℝ := 1 + α_step
    let K : ℕ := dqcWalkK T Ds α_A
    let p_acc : ℝ := (∑ a : Fin Ds, if acc a then η a a else 0).re
    ∃ U_A : Matrix (Fin 2 × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc)))
                   (Fin 2 × ((Fin (T + 1) × (Fin Ds × Fin Ds)) × (Fin Dc × Fin Dc))) ℂ,
      U_Aᴴ * U_A = 1 ∧
      ancillaBlock (0 : Fin 2) U_A = ((α_A : ℂ)⁻¹) • clockTransitionMat steps ∧
      let p0 : ℝ := dqcHadamardAcceptProb (by decide : 0 < 2) U_A acc s0 K
      (0 ≤ p0 ∧ p0 ≤ 1) ∧
      ((2 : ℝ) / 3 ≤ p_acc → (1 : ℝ) / 2 + α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ)) ≤ p0) ∧
      (p_acc ≤ (1 : ℝ) / 3 → p0 ≤ (1 : ℝ) / 2 - α_A / (12 * (K : ℝ) * Real.sqrt (Ds : ℝ))) := by
  intro α_A K p_acc
  have hα_pos : 0 < α_A := by dsimp only [α_A]; linarith
  have hOp := clockTransitionMat_op_norm_of_step_bound steps hstep_nn hStep
  obtain ⟨U_A, hU, hBlock⟩ := halmos_unitary_block_encoding_exists
    (clockTransitionMat steps) (clockInvMat steps) (clockTransitionMat_mul_inv steps) hα_pos hOp
  have hMain := bqcl_epr_eps_in_dqc1_composed_bias_gap hDs hDc (by decide : 0 < 2)
    steps s0 acc hα_pos hOp U_A hU hBlock η hη_herm hη_tr hε_lt hEPR
  exact ⟨U_A, hU, hBlock, hMain.2.2.2.2.1, hMain.2.2.2.2.2.1, hMain.2.2.2.2.2.2⟩

end Stage4EndToEndCollapse

end PvPBridge
