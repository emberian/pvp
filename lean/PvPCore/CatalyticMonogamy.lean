/-
  PvPCore/CatalyticMonogamy.lean
  Zero-sorry formalization of three catalytic-space theorem suites:
  1. General Arbitrary-Rank Clean-Space Jacobian/Hessian Monogamy:
     - Exact Integer Kernel Lemma (`exists_nonzero_kernel_int`): every `r × (r + 1)` integer
       matrix has a nonzero integer kernel vector.
     - Arbitrary-rank Gram obstruction (`no_r_by_r_succ_pos_diag_gram_int`,
       `no_r_by_m_pos_diag_gram_int`, `no_r_by_m_scalar_gram_int`): for ALL `r < m`,
       no `r × m` integer Jacobian `J` satisfies `J^T * J = diag(d_0, ..., d_{m-1})`
       with positive diagonal `d_p > 0` (in particular `c • I_m` for `c > 0`).
     - Arbitrary-height `h` Quantum OR tree clean-space lower bound
       (`quantum_or_tree_clean_space_bound`, `real_quantum_or_tree_clean_space_bound`,
       `quantum_or_general_clean_space_bound`): forcing `s >= h + 1` clean qubits for ALL `h`.
  2. BCKLS Disjoint-Trajectory Expected Halting Bound (`PromiseCL ⊆ PromiseZPP`):
     - Forward determinism + first-halting stopping rule + distinct catalyst restoration
       implies joint `(tau, t)` trajectory injectivity (`bckls_trajectory_injective`),
       pairwise trajectory disjointness (`bckls_trajectories_disjoint`),
       within-trajectory acyclicity (`bckls_trajectory_nodup`),
       total visited states `finSum (fun tau => T tau + 1) ≤ S * C`,
       expected halting bound `finSum T ≤ S * C` (and `finSum T + C ≤ S * C`),
       existence of a fast catalyst (`T tau < S`), and the Markov Las Vegas tail bound.
  3. Specht Zero-Sum Decoupling & Exact `s = 1, c = 1` Quantum Catalytic AND Gadget:
     - Exact Specht zero-sum decoupling (`specht_decoupling_iff_const`): orthogonality
       to all zero-sum integer vectors characterizes constant functions on `Fin C`.
     - Diagonal Heisenberg observable `M^T (Z_0 ⊗ I_C) M` for arbitrary classical
       permutations `P : PermProd 2 C` (`perm_heisenberg_z0_diagonal`) and catalytic
       Specht decoupling (`perm_specht_decoupling_iff_output_const`,
       `strictlyCatalytic_specht_decoupled`).
     - Constructive `s = 1, c = 1` quantum catalytic AND commutator (`chCommutatorS1C1`)
       over `Mat 4 4 Dyadic`, machine-verified exact `X^{x1 && x2} ⊗ I_2` across `Bool × Bool`,
       restoration across all 16 real Pauli pairs `{I, X, Z, XZ}^2`, shattering on Hadamard `H`,
       and recursive exact evaluation of arbitrary height-`h` classical binary AND trees in
       constant space `s = 1, c = 1` (`chAndTree_correct`).
-/

import PvPCore.Dyadic
import PvPCore.Catalytic
import PvPCore.SensitivityBounds

namespace PvPCore

/-! ### Part 0: Reusable `finSum` and `Int` Linear-Algebra Helpers -/

private theorem fin_castSucc_ne_last' {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

private theorem int_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  have hnn : 0 ≤ a * a := int_sq_nonneg a
  have hne : a * a ≠ 0 := fun h0 => by
    cases Int.mul_eq_zero.mp h0 with
    | inl h => exact ha h
    | inr h => exact ha h
  omega

theorem finSum_int_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_int_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_int_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_int_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc)]
      omega

theorem finSum_int_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_int_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_int_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_int_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
      simp [finSum, finSum_int_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.castSucc j)]
      rw [← finSum_int_add]

theorem finSum_int_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = 0 := by
          have : (fun i : Fin n => if i.castSucc = Fin.last n then v else 0) = (fun _ => 0) := by
            funext i
            have hne := fin_castSucc_ne_last' i
            simp [hne]
          rw [this, finSum_int_zero]
        simp [hzero]
      · intro j
        have hne : Fin.last n ≠ j.castSucc := (fin_castSucc_ne_last' j).symm
        simp only [hne, ↓reduceIte, Int.add_zero]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else 0) =
            (fun i : Fin n => if i = j then v else 0) := by
          funext i
          simp [Fin.castSucc_inj]
        rw [hcongr]
        exact ih j

theorem finSum_int_single_right {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  have h : (fun i : Fin n => if k = i then v else 0) =
      (fun i : Fin n => if i = k then v else 0) := by
    funext i
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik]
  rw [h]
  exact finSum_int_single k v

theorem finSum_int_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h1 := ih (fun i => h i.castSucc)
      have h2 := h (Fin.last n)
      omega

theorem finSum_int_pos_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (k : Fin n) (hk : 0 < f k) :
    0 < finSum f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k hk
      · intro hlast
        have h1 : 0 ≤ finSum (fun i : Fin n => f i.castSucc) :=
          finSum_int_nonneg (fun i => hnn i.castSucc)
        omega
      · intro j hj
        have h1 : 0 < finSum (fun i : Fin n => f i.castSucc) :=
          ih (fun i => hnn i.castSucc) j hj
        have h2 : 0 ≤ f (Fin.last n) := hnn (Fin.last n)
        omega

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

theorem finSum_int_swap {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    finSum (fun k : Fin n => f (swapFin a b k)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_int_congr
    intro k
    unfold swapFin
    by_cases h : k = a
    · subst h; simp
    · simp [h]
  · have hdiff : finSum (fun k : Fin n => f (swapFin a b k)) - finSum f = 0 := by
      rw [← finSum_int_sub]
      have hpoint : (fun k : Fin n => f (swapFin a b k) - f k) =
          (fun k : Fin n =>
            (if k = a then f b - f a else 0) + (if k = b then f a - f b else 0)) := by
        funext k
        unfold swapFin
        by_cases hka : k = a
        · subst hka
          simp [hab]
        · by_cases hkb : k = b
          · subst hkb
            simp [hka]
          · simp [hka, hkb]
      rw [hpoint, finSum_int_add, finSum_int_single, finSum_int_single]
      omega
    omega

/-- Compatibility bridge: `SensitivityBounds.matMulInt` agrees identically with `matMul` over `Int`. -/
theorem matMulInt_go_eq_finSum :
    ∀ (k : Nat) (f : Fin k → Int), matMulInt.go k f = finSum f
  | 0, _ => rfl
  | k + 1, f => by
      simp only [matMulInt.go, finSum]
      rw [matMulInt_go_eq_finSum k (fun idx => f idx.castSucc)]

theorem matMulInt_eq_matMul {m p n : Nat} (A : Mat m p Int) (B : Mat p n Int) :
    matMulInt A B = matMul A B := by
  funext i j
  exact matMulInt_go_eq_finSum p (fun k => A i k * B k j)

/-! ### Part 1: General Arbitrary-Rank Clean-Space Jacobian/Hessian Monogamy -/

private def extendVec {n : Nat} (v : Fin n → Int) (lastVal : Int) : Fin (n + 1) → Int :=
  fun q => if h : q.val < n then v ⟨q.val, h⟩ else lastVal

private theorem extendVec_castSucc {n : Nat} (v : Fin n → Int) (lastVal : Int) (p : Fin n) :
    extendVec v lastVal p.castSucc = v p := by
  simp [extendVec, p.isLt]

private theorem extendVec_last {n : Nat} (v : Fin n → Int) (lastVal : Int) :
    extendVec v lastVal (Fin.last n) = lastVal := by
  simp [extendVec]

private theorem exists_ne_zero_of_not_forall_eq_zero :
    ∀ {n : Nat} (f : Fin n → Int), (¬ ∀ q : Fin n, f q = 0) → ∃ q : Fin n, f q ≠ 0
  | 0, _, h => False.elim (h (fun q => Fin.elim0 q))
  | n + 1, f, h =>
      if hlast : f (Fin.last n) = 0 then
        have hnot : ¬ ∀ q : Fin n, f q.castSucc = 0 := by
          intro hall
          apply h
          intro q
          exact Fin.lastCases hlast hall q
        let ⟨q0, hq0⟩ := exists_ne_zero_of_not_forall_eq_zero (fun q : Fin n => f q.castSucc) hnot
        ⟨q0.castSucc, hq0⟩
      else
        ⟨Fin.last n, hlast⟩

/-- Exact Integer Kernel Lemma:
    for EVERY `r : Nat` and EVERY `r × (r + 1)` integer matrix `A`, there exists a nonzero
    integer vector `x : Fin (r + 1) → Int` satisfying `A * x = 0`. -/
theorem exists_nonzero_kernel_int :
    ∀ (r : Nat) (A : Mat r (r + 1) Int),
      ∃ x : Fin (r + 1) → Int,
        (∃ p : Fin (r + 1), x p ≠ 0) ∧
        (∀ i : Fin r, finSum (fun p : Fin (r + 1) => A i p * x p) = 0)
  | 0, _ =>
      ⟨fun _ => 1, ⟨⟨0, Nat.zero_lt_one⟩, by decide⟩, fun i => Fin.elim0 i⟩
  | r + 1, A => by
      by_cases hlast : ∀ q : Fin (r + 2), A (Fin.last r) q = 0
      · -- Last row is identically zero: apply IH to top-left `r × (r + 1)` block and pad with `0`.
        let A' : Mat r (r + 1) Int := fun i p => A i.castSucc p.castSucc
        obtain ⟨y, ⟨p0, hp0⟩, hy⟩ := exists_nonzero_kernel_int r A'
        let x : Fin (r + 2) → Int := extendVec y 0
        refine ⟨x, ⟨p0.castSucc, by simpa [x, extendVec_castSucc] using hp0⟩, ?_⟩
        intro i
        refine Fin.lastCases ?_ ?_ i
        · have hzero : (fun q : Fin (r + 2) => A (Fin.last r) q * x q) = (fun _ => 0) := by
            funext q
            rw [hlast q, Int.zero_mul]
          rw [hzero]
          exact finSum_int_zero
        · intro j
          simp only [finSum, x, extendVec_castSucc, extendVec_last, Int.mul_zero, Int.add_zero]
          exact hy j
      · -- Pick a nonzero pivot in the last row and swap it into the last column.
        obtain ⟨q0, hq0⟩ := exists_ne_zero_of_not_forall_eq_zero (fun q => A (Fin.last r) q) hlast
        let σ : Fin (r + 2) → Fin (r + 2) := swapFin q0 (Fin.last (r + 1))
        let A1 : Mat (r + 1) (r + 2) Int := fun i q => A i (σ q)
        let a0 : Int := A1 (Fin.last r) (Fin.last (r + 1))
        have ha0 : a0 ≠ 0 := by
          have hσ : σ (Fin.last (r + 1)) = q0 := swapFin_right q0 (Fin.last (r + 1))
          simpa [a0, A1, hσ] using hq0
        -- Bareiss / Schur elimination of the last column into `B : Mat r (r + 1) Int`.
        let B : Mat r (r + 1) Int := fun i p =>
          a0 * A1 i.castSucc p.castSucc -
            A1 (Fin.last r) p.castSucc * A1 i.castSucc (Fin.last (r + 1))
        obtain ⟨y, ⟨p0, hp0⟩, hy⟩ := exists_nonzero_kernel_int r B
        let xlast : Int := -finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p)
        let x1 : Fin (r + 2) → Int := extendVec (fun p => a0 * y p) xlast
        have hx1_nz : x1 p0.castSucc ≠ 0 := by
          simp only [x1, extendVec_castSucc]
          intro hmul
          cases Int.mul_eq_zero.mp hmul with
          | inl h => exact ha0 h
          | inr h => exact hp0 h
        have hx1_ker : ∀ i : Fin (r + 1), finSum (fun q : Fin (r + 2) => A1 i q * x1 q) = 0 := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · change finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * x1 p.castSucc) +
              A1 (Fin.last r) (Fin.last (r + 1)) * x1 (Fin.last (r + 1)) = 0
            simp only [x1, extendVec_castSucc, extendVec_last]
            have h1 : finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * (a0 * y p)) =
                a0 * finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p) := by
              rw [← finSum_int_mul_left]
              apply finSum_int_congr
              intro p
              ac_rfl
            have h2 : A1 (Fin.last r) (Fin.last (r + 1)) * xlast =
                -(a0 * finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p)) := by
              change a0 * (-finSum (fun p : Fin (r + 1) => A1 (Fin.last r) p.castSucc * y p)) = _
              exact Int.mul_neg a0 _
            rw [h1, h2]
            omega
          · intro j
            change finSum (fun p : Fin (r + 1) => A1 j.castSucc p.castSucc * x1 p.castSucc) +
              A1 j.castSucc (Fin.last (r + 1)) * x1 (Fin.last (r + 1)) = 0
            simp only [x1, extendVec_castSucc, extendVec_last]
            have h1 : finSum (fun p : Fin (r + 1) => A1 j.castSucc p.castSucc * (a0 * y p)) =
                finSum (fun p : Fin (r + 1) => (a0 * A1 j.castSucc p.castSucc) * y p) := by
              apply finSum_int_congr
              intro p
              ac_rfl
            have h2 : A1 j.castSucc (Fin.last (r + 1)) * xlast =
                -finSum (fun p : Fin (r + 1) =>
                  (A1 (Fin.last r) p.castSucc * A1 j.castSucc (Fin.last (r + 1))) * y p) := by
              dsimp only [xlast]
              rw [Int.mul_neg, ← finSum_int_mul_left]
              congr 1
              apply finSum_int_congr
              intro p
              ac_rfl
            rw [h1, h2, ← Int.sub_eq_add_neg, ← finSum_int_sub]
            have h3 : (fun p : Fin (r + 1) =>
                (a0 * A1 j.castSucc p.castSucc) * y p -
                (A1 (Fin.last r) p.castSucc * A1 j.castSucc (Fin.last (r + 1))) * y p) =
                (fun p : Fin (r + 1) => B j p * y p) := by
              funext p
              dsimp only [B]
              rw [Int.sub_mul]
            rw [h3]
            exact hy j
        -- Un-permute columns back to `A`.
        let x : Fin (r + 2) → Int := fun q => x1 (σ q)
        refine ⟨x, ⟨σ p0.castSucc, ?_⟩, ?_⟩
        · dsimp only [x, σ]
          rw [swapFin_involutive]
          exact hx1_nz
        · intro i
          have hswap := finSum_int_swap q0 (Fin.last (r + 1)) (fun q => A i q * x q)
          rw [← hswap]
          have hcongr : (fun k : Fin (r + 2) => A i (σ k) * x (σ k)) =
              (fun k : Fin (r + 2) => A1 i k * x1 k) := by
            funext k
            dsimp only [x, A1, σ]
            rw [swapFin_involutive]
          rw [hcongr]
          exact hx1_ker i

/-- Exact quadratic-form identity `x^T (J^T J) x = ||J x||_2^2` over `Int`. -/
theorem quadForm_gram_eq_sum_sq {r m : Nat} (J : Mat r m Int) (x : Fin m → Int) :
    finSum (fun p : Fin m =>
      finSum (fun q : Fin m => x p * (matMul (transpose J) J p q * x q))) =
    finSum (fun i : Fin r =>
      let v := finSum (fun p : Fin m => J i p * x p)
      v * v) := by
  calc finSum (fun p : Fin m =>
        finSum (fun q : Fin m => x p * (matMul (transpose J) J p q * x q)))
      = finSum (fun p : Fin m =>
          finSum (fun q : Fin m =>
            finSum (fun i : Fin r => (J i p * x p) * (J i q * x q)))) := by
          apply finSum_int_congr; intro p
          apply finSum_int_congr; intro q
          simp only [matMul, transpose]
          rw [← finSum_int_mul_right, ← finSum_int_mul_left]
          apply finSum_int_congr; intro i
          ac_rfl
    _ = finSum (fun p : Fin m =>
          finSum (fun i : Fin r =>
            finSum (fun q : Fin m => (J i p * x p) * (J i q * x q)))) := by
          apply finSum_int_congr; intro p
          exact finSum_int_comm _
    _ = finSum (fun i : Fin r =>
          finSum (fun p : Fin m =>
            finSum (fun q : Fin m => (J i p * x p) * (J i q * x q)))) := by
          exact finSum_int_comm _
    _ = finSum (fun i : Fin r =>
          let v := finSum (fun p : Fin m => J i p * x p)
          v * v) := by
          apply finSum_int_congr; intro i
          have hinner : ∀ p : Fin m,
              finSum (fun q : Fin m => (J i p * x p) * (J i q * x q)) =
              (J i p * x p) * finSum (fun q : Fin m => J i q * x q) := fun p =>
            finSum_int_mul_left (J i p * x p) (fun q => J i q * x q)
          rw [finSum_int_congr hinner, finSum_int_mul_right]

/-- General Arbitrary-Rank Clean-Space Hessian Monogamy (`r × (r + 1)`):
    for ALL `r : Nat`, NO `r × (r + 1)` integer Jacobian `J` can have a strictly positive
    diagonal Gram matrix `J^T * J = diag(d_0, ..., d_r)` (`d_p > 0`). -/
theorem no_r_by_r_succ_pos_diag_gram_int
    (r : Nat) (J : Mat r (r + 1) Int) (d : Fin (r + 1) → Int)
    (hd : ∀ p : Fin (r + 1), 0 < d p)
    (hgram : ∀ p q : Fin (r + 1), matMul (transpose J) J p q = if p = q then d p else 0) :
    False := by
  obtain ⟨x, ⟨p0, hp0⟩, hker⟩ := exists_nonzero_kernel_int r J
  have hzero :
      finSum (fun p : Fin (r + 1) =>
        finSum (fun q : Fin (r + 1) => x p * (matMul (transpose J) J p q * x q))) = 0 := by
    rw [quadForm_gram_eq_sum_sq J x]
    have hall : (fun i : Fin r =>
        let v := finSum (fun p : Fin (r + 1) => J i p * x p)
        v * v) = (fun _ => 0) := by
      funext i
      dsimp only
      rw [hker i, Int.zero_mul]
    rw [hall]
    exact finSum_int_zero
  have hdiag :
      finSum (fun p : Fin (r + 1) =>
        finSum (fun q : Fin (r + 1) => x p * (matMul (transpose J) J p q * x q))) =
      finSum (fun p : Fin (r + 1) => d p * (x p * x p)) := by
    apply finSum_int_congr
    intro p
    have hinner : (fun q : Fin (r + 1) => x p * (matMul (transpose J) J p q * x q)) =
        (fun q : Fin (r + 1) => if p = q then d p * (x p * x p) else 0) := by
      funext q
      rw [hgram p q]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        ac_rfl
      · simp [hpq]
    rw [hinner]
    exact finSum_int_single_right p (d p * (x p * x p))
  have hpos : 0 < finSum (fun p : Fin (r + 1) => d p * (x p * x p)) := by
    apply finSum_int_pos_of_nonneg
    · intro p
      exact Int.mul_nonneg (Int.le_of_lt (hd p)) (int_sq_nonneg (x p))
    · exact Int.mul_pos (hd p0) (int_sq_pos hp0)
  omega

/-- General Rectangular Arbitrary-Rank Hessian Monogamy (`r < m`):
    for ALL `r < m`, NO `r × m` integer Jacobian `J` can have a strictly positive
    diagonal Gram matrix `J^T * J = diag(d_0, ..., d_{m-1})` (`d_p > 0`). -/
theorem no_r_by_m_pos_diag_gram_int
    {r m : Nat} (hrm : r < m) (J : Mat r m Int) (d : Fin m → Int)
    (hd : ∀ p : Fin m, 0 < d p)
    (hgram : ∀ p q : Fin m, matMul (transpose J) J p q = if p = q then d p else 0) :
    False := by
  let emb : Fin (r + 1) → Fin m := fun p => ⟨p.val, by omega⟩
  let J' : Mat r (r + 1) Int := fun i p => J i (emb p)
  let d' : Fin (r + 1) → Int := fun p => d (emb p)
  apply no_r_by_r_succ_pos_diag_gram_int r J' d' (fun p => hd (emb p))
  intro p q
  have h := hgram (emb p) (emb q)
  have hpq : (emb p = emb q) ↔ (p = q) := by
    constructor
    · intro heq
      exact Fin.ext (by simpa [emb] using congrArg Fin.val heq)
    · intro heq
      subst heq
      rfl
  simpa [J', d', matMul, transpose, hpq] using h

/-- Scalar-Multiple Gram Obstruction (`J^T * J = c • I_m`, `c > 0`) for ALL `r < m`,
    using `SensitivityBounds.matMulInt` (directly generalizing the `1x2`, `2x3`, `2x4` cases). -/
theorem no_r_by_m_scalar_gram_int
    {r m : Nat} (hrm : r < m) (J : Mat r m Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin m, matMulInt (transpose J) J p q = if p = q then c else 0) :
    False := by
  apply no_r_by_m_pos_diag_gram_int hrm J (fun _ => c) (fun _ => hc)
  intro p q
  rw [← matMulInt_eq_matMul]
  exact hgram p q

/-- Height-`h` Binary Quantum OR Tree No-Compression Obstruction (Arbitrary `h : Nat`):
    for EVERY tree height `h` (`m = 2^(h+1)` tangent directions) and ANY clean-qubit count `s`
    with `2 * (2^s - 1) < 2^(h + 1)` (equivalently `s ≤ h`), NO catalytic Jacobian of shape
    `(2 * (2^s - 1)) × 2^(h + 1)` can realize `J^T * J = c • I` (`c > 0`). -/
theorem no_quantum_or_tree_jacobian_lt
    (h s : Nat) (hlt : 2 * (2 ^ s - 1) < 2 ^ (h + 1))
    (J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 ^ (h + 1)),
      matMulInt (transpose J) J p q = if p = q then c else 0) :
    False :=
  no_r_by_m_scalar_gram_int hlt J c hc hgram

/-- Arbitrary-Height `h` Quantum OR Clean-Space Lower Bound (`s ≥ h + 1`):
    for EVERY height `h : Nat` and clean-qubit count `s : Nat`, if ANY exact catalytic
    Jacobian `J : Mat (2 * (2^s - 1)) (2^(h + 1)) Int` (arbitrary catalyst `c_cat` and
    arbitrary query count `q`) realizes `J^T * J = c • I_{2^(h+1)}` (`c > 0`),
    then `h + 1 ≤ s` (zero catalytic compression!). -/
theorem quantum_or_tree_clean_space_bound
    (h s : Nat)
    (J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 ^ (h + 1)),
      matMulInt (transpose J) J p q = if p = q then c else 0) :
    h + 1 ≤ s := by
  by_cases hs : h + 1 ≤ s
  · exact hs
  · exfalso
    have hle : s ≤ h := by omega
    have hpow : 2 ^ s ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hle
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hlt : 2 * (2 ^ s - 1) < 2 ^ (h + 1) := by
      rw [Nat.pow_succ]
      omega
    exact no_quantum_or_tree_jacobian_lt h s hlt J c hc hgram

/-- Existential negation form of arbitrary-rank scalar Gram monogamy (`∀ r, ¬ ∃ J, J^T J = c • I`). -/
theorem no_r_by_r_succ_scalar_gram_int (r : Nat) (c : Int) (hc : 0 < c) :
    ¬ ∃ J : Mat r (r + 1) Int,
        ∀ p q : Fin (r + 1), matMulInt (transpose J) J p q = if p = q then c else 0 := by
  rintro ⟨J, hgram⟩
  exact no_r_by_m_scalar_gram_int (Nat.lt_succ_self r) J c hc hgram

/-- Exact Tightness Witness at `s = h + 1`:
    when `s ≥ h + 1`, `2 * (2^s - 1) ≥ 2^(h + 1)`, so an exact integer Jacobian
    `J : Mat (2 * (2^s - 1)) (2^(h + 1)) Int` realizing `J^T * J = 1 • I_{2^(h+1)}` DOES exist
    (proving `quantum_or_tree_clean_space_bound` is non-vacuous and tight to the exact qubit!). -/
theorem quantum_or_tree_jacobian_tight (h s : Nat) (hs : h + 1 ≤ s) :
    ∃ J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) Int,
      ∀ p q : Fin (2 ^ (h + 1)),
        matMulInt (transpose J) J p q = if p = q then (1 : Int) else 0 := by
  have hpow : 2 ^ (h + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hge2 : 2 ≤ 2 ^ (h + 1) := by
    have hpos : 1 ≤ 2 ^ h := Nat.two_pow_pos h
    rw [Nat.pow_succ]
    omega
  have hdim : 2 ^ (h + 1) ≤ 2 * (2 ^ s - 1) := by omega
  let J : Mat (2 * (2 ^ s - 1)) (2 ^ (h + 1)) Int := fun i p =>
    if i.val = p.val then 1 else 0
  refine ⟨J, fun p q => ?_⟩
  rw [matMulInt_eq_matMul]
  simp only [matMul, transpose, J]
  let idxP : Fin (2 * (2 ^ s - 1)) := ⟨p.val, by omega⟩
  have hfun : (fun i : Fin (2 * (2 ^ s - 1)) =>
      (if i.val = p.val then (1 : Int) else 0) * (if i.val = q.val then 1 else 0)) =
      (fun i : Fin (2 * (2 ^ s - 1)) => if i = idxP then (if p = q then 1 else 0) else 0) := by
    funext i
    by_cases hi : i = idxP
    · subst hi
      have hval : idxP.val = p.val := rfl
      by_cases hpq : p = q
      · subst hpq; simp [hval]
      · have hvne : p.val ≠ q.val := fun hv => hpq (Fin.ext hv)
        simp [hval, hpq, hvne]
    · have hvne : i.val ≠ p.val := fun hv => hi (Fin.ext hv)
      simp [hi, hvne]
  rw [hfun, finSum_int_single]

/-- Real `O(2^{s+c})` (`Toffoli + H`) Height-`h` Quantum OR Clean-Space Lower Bound (`s ≥ h + 1`):
    over `ℝ`, `s` clean qubits give `r ≤ 2^s - 1` real amplitude coordinates against `2^h`
    tangent directions of `SO(2)^{2^h}`, again forcing `h + 1 ≤ s`. -/
theorem real_quantum_or_tree_clean_space_bound
    (h s : Nat)
    (J : Mat (2 ^ s - 1) (2 ^ h) Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 ^ h),
      matMulInt (transpose J) J p q = if p = q then c else 0) :
    h + 1 ≤ s := by
  by_cases hs : h + 1 ≤ s
  · exact hs
  · exfalso
    have hle : s ≤ h := by omega
    have hpow : 2 ^ s ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hle
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have hlt : 2 ^ s - 1 < 2 ^ h := by omega
    exact no_r_by_m_scalar_gram_int hlt J c hc hgram

/-- General `d`-ary `b`-qubit Quantum OR Clean-Space Lower Bound:
    realizing the `2 * d * (2^b - 1)`-dimensional Hessian on `SU(2^b)^d` with `s` clean qubits
    (arbitrary non-trivial clean projector of rank `≤ 2^s - 1`) forces `d * (2^b - 1) ≤ 2^s - 1`. -/
theorem quantum_or_general_clean_space_bound
    (d b s : Nat)
    (J : Mat (2 * (2 ^ s - 1)) (2 * d * (2 ^ b - 1)) Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin (2 * d * (2 ^ b - 1)),
      matMulInt (transpose J) J p q = if p = q then c else 0) :
    d * (2 ^ b - 1) ≤ 2 ^ s - 1 := by
  by_cases hge : d * (2 ^ b - 1) ≤ 2 ^ s - 1
  · exact hge
  · exfalso
    have hlt : 2 * (2 ^ s - 1) < 2 * d * (2 ^ b - 1) := by
      have hassoc : 2 * d * (2 ^ b - 1) = 2 * (d * (2 ^ b - 1)) := Nat.mul_assoc 2 d (2 ^ b - 1)
      rw [hassoc]
      omega
    exact no_r_by_m_scalar_gram_int hlt J c hc hgram

/-! ### Part 2: BCKLS Disjoint-Trajectory Expected Halting Bound (`PromiseCL ⊆ PromiseZPP`) -/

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

/-- BCKLS Joint Trajectory Injectivity:
    for ANY deterministic transition function `step` on `Fin S × Fin C` (not assumed
    reversible!) with a first-halting stopping time `T tau` restoring the catalyst `tau`
    at halting (`(iter step (T tau) (s0, tau)).2 = tau`), the map
    `(tau, t) ↦ iter step t (s0, tau)` on `0 ≤ t ≤ T tau` is globally injective! -/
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
    never share ANY configuration prior to or at halting. -/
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
              fin_castSucc_ne_last' i (huniq i.castSucc (Fin.last n) hi hlast)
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

/-- BCKLS Expected Halting Time Bound (`Theorem B3`):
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

/-- BCKLS Las Vegas (`PromiseCL ⊆ PromiseZPP`) Markov Tail Bound:
    for ANY threshold `k : Nat`, the number of slow catalysts with `T tau ≥ k` satisfies
    `k * count(T ≥ k) ≤ S * C` (in particular, at `k = 2 * S`, at most half of all
    catalysts take `≥ 2 * S` steps, so random catalyst sampling halts with probability `≥ 1/2`
    in `< 2 * S` steps with zero error!). -/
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

/-- Concrete `PromiseCL ⊆ PromiseZPP` Halting-Probability Corollary:
    for `S > 0`, at most half of all `C` catalysts take `≥ 2 * S` steps
    (`2 * count(T ≥ 2 * S) ≤ C`), so simulating on a uniform random catalyst halts with
    exact output in `< 2 * S` steps with probability `≥ 1/2`. -/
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
  -- Constructive search on `Fin C` (avoiding `Classical.choice`).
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
        rw [finSum_int_sub, finSum_int_single, finSum_int_single]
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
        rw [hsplit, finSum_int_sub, finSum_int_single, finSum_int_single]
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
        rw [hcongr, finSum_int_mul_left, hw, Int.mul_zero]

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
    for EVERY classical permutation `P : PermProd 2 C` (`C > 0`), the Heisenberg-evolved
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
    rw [hfun, finSum_int_single_right]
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
  rw [houter, finSum_int_single]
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
    apply finSum_int_congr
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
    exact finSum_int_single_right tau _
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

/-- Machine-verified exact `s = 1, c = 1` Quantum Catalytic `AND` Gadget (`ch_commutator_s1_c1`):
    for ALL `(x1, x2) ∈ Bool × Bool`,
    `[I_2 ⊗ X^{x1}, W (I_2 ⊗ X^{x2}) W^T] ≈ X^{x1 && x2} ⊗ I_2` (exact phase `+1`,
    restoring every quantum catalyst `|tau⟩ ∈ ℂ^2` identically!). -/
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

/-- `chCommutatorS1C1` restores arbitrary catalysts across ALL 16 real Pauli pairs `{I, X, Z, XZ}^2`
    (reflecting 2-step nilpotency of the Pauli group). -/
theorem ch_commutator_s1_c1_restores_all_real_paulis (p1 p2 : RealPauli) :
    IsScalarCatalytic4 (chCommutatorS1C1 p1.toMat p2.toMat) := by
  cases p1 <;> cases p2 <;> decide

/-- `chCommutatorS1C1` shatters exact catalytic restoration immediately on Clifford `H`
    (demonstrating the nilpotency ceiling beyond the Pauli group). -/
theorem ch_commutator_s1_c1_shatters_on_hadamard :
    ¬ IsScalarCatalytic4 (chCommutatorS1C1 hadamard2 pauliX2) ∧
    ¬ IsScalarCatalytic4 (chCommutatorS1C1 pauliX2 hadamard2) := by
  decide

/-! ### Part 3C: Arbitrary-Height `h` Classical AND Tree in Constant `s = 1, c = 1` Space -/

theorem matMul_dyadic_congr {m k n : Nat}
    {A1 A2 : Mat m k Dyadic} {B1 B2 : Mat k n Dyadic}
    (hA : MatEquiv A1 A2) (hB : MatEquiv B1 B2) :
    MatEquiv (matMul A1 B1) (matMul A2 B2) := by
  intro i j
  exact finSum_dyadic_congr (fun l => Dyadic.mul_congr (hA i l) (hB l j))

theorem transpose_dyadic_congr {m n : Nat} {A1 A2 : Mat m n Dyadic} (hA : MatEquiv A1 A2) :
    MatEquiv (transpose A1) (transpose A2) :=
  fun i j => hA j i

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

/-- Boolean conjunction over all `2^h` leaves of a complete binary tree of height `h`. -/
def treeAnd : (h : Nat) → (Fin (2 ^ h) → Bool) → Bool
  | 0, leaves => leaves ⟨0, Nat.zero_lt_one⟩
  | h + 1, leaves =>
      let leftLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let rightLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨2 ^ h + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      treeAnd h leftLeaves && treeAnd h rightLeaves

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
      let leftLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let rightLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨2 ^ h + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      simp only [treeAnd, Bool.and_eq_true]
      rw [treeAnd_eq_true_iff h leftLeaves, treeAnd_eq_true_iff h rightLeaves]
      constructor
      · rintro ⟨hL, hR⟩ i
        by_cases hlt : i.val < 2 ^ h
        · exact hL ⟨i.val, hlt⟩
        · have hi' : i.val - 2 ^ h < 2 ^ h := by
            have hlt2 : i.val < 2 ^ h * 2 := by simpa [Nat.pow_succ] using i.isLt
            omega
          have heq : (⟨2 ^ h + (i.val - 2 ^ h), by have := i.isLt; omega⟩ : Fin (2 ^ (h + 1))) = i := by
            ext; dsimp only; omega
          simpa [rightLeaves, heq] using hR ⟨i.val - 2 ^ h, hi'⟩
      · intro hall
        exact ⟨fun i => hall _, fun i => hall _⟩

/-- Recursive `s = 1, c = 1` (2-qubit total!) catalytic binary AND tree evaluator in `O(4, Z[1/sqrt(2)])`:
    evaluates ANY height-`h` binary classical AND tree (`2^h` leaves) in constant `4 × 4` space! -/
def chAndTree : (h : Nat) → (Fin (2 ^ h) → Bool) → Mat 4 4 Dyadic
  | 0, leaves => kron2 (pauliXBool (leaves ⟨0, Nat.zero_lt_one⟩)) (matId 2)
  | h + 1, leaves =>
      let leftLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let rightLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨2 ^ h + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let uL := chAndTree h leftLeaves
      let uR := chAndTree h rightLeaves
      let A := matMul (matMul swap4 uL) swap4
      let B := matMul (matMul wGateCH (matMul (matMul swap4 uR) swap4)) (transpose wGateCH)
      matComm4 A B

/-- Constant-Space Classical Tree Merging Theorem (contrasting `quantum_or_tree_clean_space_bound`!):
    for EVERY height `h : Nat` and EVERY leaf assignment `leaves : Fin (2 ^ h) → Bool`,
    the 2-qubit (`s = 1, c = 1`) circuit `chAndTree h leaves` implements exact phase-free
    `X^{treeAnd h leaves} ⊗ I_2` — `O(1)` space independent of `h`, whereas Quantum OR trees
    rigidly require `s ≥ h + 1` clean qubits! -/
theorem chAndTree_correct :
    ∀ (h : Nat) (leaves : Fin (2 ^ h) → Bool),
      MatEquiv (chAndTree h leaves) (kron2 (pauliXBool (treeAnd h leaves)) (matId 2))
  | 0, leaves => MatEquiv.refl _
  | h + 1, leaves => by
      let leftLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let rightLeaves : Fin (2 ^ h) → Bool := fun i =>
        leaves ⟨2 ^ h + i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      have ihL := chAndTree_correct h leftLeaves
      have ihR := chAndTree_correct h rightLeaves
      have hA : MatEquiv (matMul (matMul swap4 (chAndTree h leftLeaves)) swap4)
          (kron2 (matId 2) (pauliXBool (treeAnd h leftLeaves))) :=
        MatEquiv.trans
          (matMul_dyadic_congr (matMul_dyadic_congr (MatEquiv.refl swap4) ihL) (MatEquiv.refl swap4))
          (swap4_conj_kron2_pauliXBool (treeAnd h leftLeaves))
      have hRswap : MatEquiv (matMul (matMul swap4 (chAndTree h rightLeaves)) swap4)
          (kron2 (matId 2) (pauliXBool (treeAnd h rightLeaves))) :=
        MatEquiv.trans
          (matMul_dyadic_congr (matMul_dyadic_congr (MatEquiv.refl swap4) ihR) (MatEquiv.refl swap4))
          (swap4_conj_kron2_pauliXBool (treeAnd h rightLeaves))
      have hB : MatEquiv
          (matMul (matMul wGateCH (matMul (matMul swap4 (chAndTree h rightLeaves)) swap4)) (transpose wGateCH))
          (matMul (matMul wGateCH (kron2 (matId 2) (pauliXBool (treeAnd h rightLeaves)))) (transpose wGateCH)) :=
        matMul_dyadic_congr
          (matMul_dyadic_congr (MatEquiv.refl wGateCH) hRswap)
          (MatEquiv.refl (transpose wGateCH))
      exact MatEquiv.trans (matComm4_congr hA hB)
        (ch_commutator_s1_c1_and_exact (treeAnd h leftLeaves) (treeAnd h rightLeaves))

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

end PvPCore
