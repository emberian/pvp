/-
  PvPCore/PermutedROBPForrelation.lean
  Permuted ROBP `2`-Forrelation Phase Transition (`L` → `GapP`-Complete / `Scaled-PromiseBQP`-Hard
  at Width `4`) & FGHZ-Type Discrete Lightcone-Quantization Collapse (`Classical.choice`-Free).

  Candid Prior-Art Attribution:
  - Part 1B's `O(n)` Fourier `L_1`-norm bound for width-2 Read-Once Branching Programs builds on
    the classical width-2 ROBP spectral bounds of **Bogdanov–Dvir–Verbin–Yehudayoff (2013)** and
    **Steinke–Vadhan–Wan (2014)**; here we give a self-contained elementary recurrence yielding the
    exact bound `‖f̂‖_1 ≤ n + 1`, an exact `n + 1`-term rank-1 tensor decomposition solving
    `S(P, Q ∘ π)` in `O(n^2 w^2)` (`L` for constant `w`) for ANY permutation `π`, and an exact
    exponential `2`-Forrelation collapse `|Φ(P ∘ π, g)| ≤ (n + 1) · 2^{-n/2}` against ANY `g`.
  - Part 3's constant-depth backward-lightcone quantization collapse directly adapts the
    constant-depth quantum lightcone-quantization technique of **Fenner–Green–Homer–Zhang
    (`quant-ph/0312209`, *Theory of Computing* 2005)** (`EQNC^0 ⊆ P` & `NQNC^0 = coC_=P`).
  - What is genuinely new here is the sharp **Same-Order `L` / Width-2 `L` vs. Single-Permutation
    Width-4 Ring-Copy `GapP`-Complete / `Scaled-PromiseBQP`-Hard phase transition** (Parts 1–2)
    together with applying FGHZ lightcone quantization + exact sign recovery + the non-local
    width-6 `b ⊕ AND_n` counterexample (Part 3) to map the exact constant-gap boundary of
    white-box `2`-Forrelation.

  Main machine-checked theorems:
  1. **Part 1 — Same-Order Width-`(w1, w2)` ROBP Exact Transfer-Matrix Collapse & Width-2 Collapse**:
     - `sameOrder_robp_2forr_eq_transfer_product` & `sameOrder_robp_2forr_eq_start_row_dot`:
       `S(P, Q) = (u_0 ⊗ u'_0)^T (∏_{i=0}^{n-1} M^{(i)}) (v_P ⊗ v_Q)` over any `CommRingOps R`.
     - `width2_robp_fourier_l1_le`: exact `∑_α |W(P, α)| ≤ (n + 1) · 2^n` for every width-2 ROBP.
     - `width2_vs_permuted_robp_exact_eval` & `width2_robp_permuted_2forr_bound`: exact rank-1
       collapse for width-2 vs. arbitrarily permuted width-`w` ROBP, plus
       `|S(P ∘ π, g)| ≤ (n + 1) · 2^n` and `Φ(P ∘ π, g)^2 ≤ (n + 1)^2 · (1/2)^n`.
     - `fourier_l1_bounded_forrelation_approx` & `forrelation_heavy_fourier_parseval_approx`:
       exact `L_1`-tail and Parseval/Cauchy–Schwarz heavy-Fourier approximation bounds.
  2. **Part 2 — Exact Ring-Copy Width-4 ROBP Reduction from Arbitrary Cubic Exponential Sums**:
     - `bentMatchingROBP_eval`, `bentMatching_walsh_sum`, `forrelation_with_permuted_bent`.
     - `robp_width_ge_of_distinct_residuals` & `myhill_nerode_width4_lower_bound`: exact minimal
       ROBP width `= 4` for `p ⊕ (a ∧ b ∧ c)`, `p ⊕ (u ∧ (t ⊕ s))`, and `(y_0 ∧ y_1) ⊕ (y_2 ∧ y_3)`
       (and exact width `= 3` for standalone `u ∧ (t ⊕ s)`).
     - `ringCopyRowROBP_eval` & `ringCopy_2forr_eq_pow2_mul_cubicSum`: exact integer identity
       `S(f_row, b ∘ π) = 2^N · ∑_{z : Fin (2^v)} (-1)^{P(z)}` for every cubic polynomial `P`
       with `N = 4 · D_tot` wires, plus `echo_circuit_reduces_to_width4_ringCopy_2forr`.
  3. **Part 3 — FGHZ-Style Discrete Lightcone-Quantization Gap, Unit-Marginal Factorization,
     Sign Recovery, & Non-Local Width-6 Escape**:
     - `dyadic_marginal_quantization_gap` & `independent_marginal_product_le`:
       `p ∈ 2^{-L} Z ∧ p < 1 → 1 - p ≥ 2^{-L}`, plus exponential product decay.
     - `psiForr_unit_norm`, `forr_marginal_eq_lightcone_restriction`,
       `psi_vanishes_outside_imperfect_set`, `unit_marginals_factor_pure_state`,
       `allZero_prob_eq_subset_marginal_of_unit_outside`, `forr_sign_recovery_identity`.
     - `bentXorAllOnesROBP_eval` (explicit width-6 ROBP) &
       `nonlocal_width6_breaks_quantization_gap`: for `f = b ⊕ AND_{2m}`, `g = b`,
       `S(f, g) = 2^{3m} - 2^{m+1}`, `Φ(f, g) = 1 - 2^{-(2m-1)}`, and
       `1 - p_i(0) = 2^{-(2m-1)}` on every qubit `i : Fin (2 * m)`.
-/

import PvPCore.WhiteBoxForrelation

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ### Section 1: `Fin (w1 * w2)` Pairing Algebra & `ROBP n w` Semantics -/

/-- Row-major pairing `Fin w1 × Fin w2 → Fin (w1 * w2)`. -/
def pairFin {w1 w2 : Nat} (a : Fin w1) (b : Fin w2) : Fin (w1 * w2) :=
  ⟨a.val * w2 + b.val, by
    have ha : a.val + 1 ≤ w1 := a.isLt
    have h1 : (a.val + 1) * w2 ≤ w1 * w2 := Nat.mul_le_mul_right w2 ha
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem pos_of_fin_mul_right {w1 w2 : Nat} (k : Fin (w1 * w2)) : 0 < w2 := by
  by_cases h : w2 = 0
  · subst h; rw [Nat.mul_zero] at k; exact k.elim0
  · omega

/-- Left projection `Fin (w1 * w2) → Fin w1`. -/
def fstFin {w1 w2 : Nat} (k : Fin (w1 * w2)) : Fin w1 :=
  ⟨k.val / w2, by
    have hw2 : 0 < w2 := pos_of_fin_mul_right k
    exact (Nat.div_lt_iff_lt_mul hw2).mpr k.isLt⟩

/-- Right projection `Fin (w1 * w2) → Fin w2`. -/
def sndFin {w1 w2 : Nat} (k : Fin (w1 * w2)) : Fin w2 :=
  ⟨k.val % w2, Nat.mod_lt k.val (pos_of_fin_mul_right k)⟩

theorem fstFin_pairFin {w1 w2 : Nat} (a : Fin w1) (b : Fin w2) :
    fstFin (pairFin a b) = a := by
  ext
  simp only [fstFin, pairFin]
  have hw2 : 0 < w2 := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
  rw [Nat.mul_comm a.val w2, Nat.mul_add_div hw2, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

theorem sndFin_pairFin {w1 w2 : Nat} (a : Fin w1) (b : Fin w2) :
    sndFin (pairFin a b) = b := by
  ext
  simp only [sndFin, pairFin]
  rw [Nat.mul_comm a.val w2, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

theorem pairFin_fstFin_sndFin {w1 w2 : Nat} (k : Fin (w1 * w2)) :
    pairFin (fstFin k) (sndFin k) = k := by
  ext
  simp only [pairFin, fstFin, sndFin]
  rw [Nat.mul_comm (k.val / w2) w2, Nat.div_add_mod]

theorem pairFin_inj {w1 w2 : Nat} {a1 a2 : Fin w1} {b1 b2 : Fin w2}
    (h : pairFin a1 b1 = pairFin a2 b2) : a1 = a2 ∧ b1 = b2 := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg fstFin h; rwa [fstFin_pairFin, fstFin_pairFin] at h1
  · have h2 := congrArg sndFin h; rwa [sndFin_pairFin, sndFin_pairFin] at h2

private theorem finSum_cast {R : Type} [CommRingOps R] {m n : Nat} (h : m = n) (F : Fin m → R) :
    finSum F = finSum (fun k : Fin n => F ⟨k.val, h ▸ k.isLt⟩) := by
  subst h; rfl

/-- Fubini factorization of `finSum` over `Fin (w1 * w2)` into nested `finSum`s. -/
theorem robpFinSum_prod {R : Type} [CommRingOps R] :
    {w1 w2 : Nat} → (F : Fin (w1 * w2) → R) →
    finSum F = finSum (fun a : Fin w1 => finSum (fun b : Fin w2 => F (pairFin a b)))
  | 0, w2, F => by
      rw [finSum_cast (Nat.zero_mul w2) F]
      rfl
  | w1 + 1, w2, F => by
      have heq : (w1 + 1) * w2 = w1 * w2 + w2 := by rw [Nat.add_mul, Nat.one_mul]
      rw [finSum_cast heq F, finSum_split]
      simp only [finSum]
      have h1 : finSum (fun i : Fin (w1 * w2) =>
            F ⟨(Fin.castAdd w2 i).val, by have := (Fin.castAdd w2 i).isLt; omega⟩) =
          finSum (fun a : Fin w1 => finSum (fun b : Fin w2 => F (pairFin a.castSucc b))) := by
        rw [robpFinSum_prod]
        apply finSum_congr; intro a
        apply finSum_congr; intro b
        congr 1
      have h2 : finSum (fun b : Fin w2 =>
            F ⟨(Fin.natAdd (w1 * w2) b).val, by have := (Fin.natAdd (w1 * w2) b).isLt; omega⟩) =
          finSum (fun b : Fin w2 => F (pairFin (Fin.last w1) b)) := by
        apply finSum_congr; intro b
        congr 1
      rw [h1, h2]

/-- Kronecker product `A ⊗ B : Mat (a1 * a2) (b1 * b2) R` over any `CommRingOps R`. -/
def robpMatKron {a1 b1 a2 b2 : Nat} {R : Type} [CommRingOps R]
    (A : Mat a1 b1 R) (B : Mat a2 b2 R) : Mat (a1 * a2) (b1 * b2) R :=
  fun r c => A (fstFin r) (fstFin c) * B (sndFin r) (sndFin c)

theorem robpMatKron_pairFin {a1 b1 a2 b2 : Nat} {R : Type} [CommRingOps R]
    (A : Mat a1 b1 R) (B : Mat a2 b2 R)
    (r1 : Fin a1) (r2 : Fin a2) (c1 : Fin b1) (c2 : Fin b2) :
    robpMatKron A B (pairFin r1 r2) (pairFin c1 c2) = A r1 c1 * B r2 c2 := by
  simp only [robpMatKron, fstFin_pairFin, sndFin_pairFin]

/-- Layered deterministic Read-Once Branching Program (ROBP) on `n` input bits of width `w`. -/
structure ROBP (n w : Nat) where
  start : Fin w
  step : Fin n → Bool → Fin w → Fin w
  accept : Fin w → Bool

/-- Restrict an `(n + 1)`-bit ROBP to its first `n` layers `0, …, n - 1`. -/
def ROBP.dropLast {n w : Nat} (P : ROBP (n + 1) w) : ROBP n w where
  start := P.start
  step := fun i => P.step i.castSucc
  accept := P.accept

/-- Execute `P` starting from an arbitrary state `s : Fin w` on input `x : Fin n → Bool`. -/
def ROBP.runFrom : {n w : Nat} → ROBP n w → Fin w → (Fin n → Bool) → Fin w
  | 0, _, _, s, _ => s
  | _ + 1, _, P, s, x =>
      P.step (Fin.last _) (x (Fin.last _)) (P.dropLast.runFrom s (fun j => x j.castSucc))

/-- Execute `P` from its designated start state `P.start`. -/
def ROBP.run {n w : Nat} (P : ROBP n w) (x : Fin n → Bool) : Fin w :=
  P.runFrom P.start x

/-- Boolean function computed by `P : ROBP n w`. -/
def ROBP.eval {n w : Nat} (P : ROBP n w) (x : Fin n → Bool) : Bool :=
  P.accept (P.run x)

theorem ROBP.runFrom_bsnoc {n w : Nat} (P : ROBP (n + 1) w) (s : Fin w)
    (x : Fin n → Bool) (b : Bool) :
    P.runFrom s (bsnoc x b) = P.step (Fin.last n) b (P.dropLast.runFrom s x) := by
  simp only [ROBP.runFrom, bsnoc_last]
  have hx : (fun j : Fin n => bsnoc x b j.castSucc) = x := funext (bsnoc_castSucc x b)
  rw [hx]

theorem ROBP.run_bsnoc {n w : Nat} (P : ROBP (n + 1) w) (x : Fin n → Bool) (b : Bool) :
    P.run (bsnoc x b) = P.step (Fin.last n) b (P.dropLast.run x) :=
  P.runFrom_bsnoc P.start x b

theorem ROBP.eval_bsnoc {n w : Nat} (P : ROBP (n + 1) w) (x : Fin n → Bool) (b : Bool) :
    P.eval (bsnoc x b) = P.accept (P.step (Fin.last n) b (P.dropLast.run x)) := by
  unfold ROBP.eval
  rw [P.run_bsnoc]

/-- Layer-`i`, bit-`b` transition matrix `A^{(i)}_b ∈ {0, 1}^{w × w}` of `P : ROBP n w`. -/
def ROBP.transMat {n w : Nat} {R : Type} [CommRingOps R]
    (P : ROBP n w) (i : Fin n) (b : Bool) : Mat w w R :=
  fun s t => if P.step i b s = t then 1 else 0

/-- Restrict `P : ROBP (k + m) w` to its first `k` layers `0, …, k - 1`. -/
def ROBP.takePrefix {k m w : Nat} (P : ROBP (k + m) w) : ROBP k w where
  start := P.start
  step := fun i => P.step (Fin.castAdd m i)
  accept := P.accept

/-- Restrict `P : ROBP (k + m) w` to its last `m` layers `k, …, k + m - 1`. -/
def ROBP.dropPrefix {k m w : Nat} (P : ROBP (k + m) w) : ROBP m w where
  start := P.start
  step := fun j => P.step (Fin.natAdd k j)
  accept := P.accept

/-- Prefix-suffix composition law for `ROBP.runFrom` on `appendVec p s`. -/
theorem ROBP.runFrom_appendVec {k w : Nat} :
    {m : Nat} → (P : ROBP (k + m) w) → (st : Fin w) →
    (p : Fin k → Bool) → (s : Fin m → Bool) →
    P.runFrom st (appendVec p s) = P.dropPrefix.runFrom (P.takePrefix.runFrom st p) s
  | 0, P, st, p, s => by
      have hp : appendVec p s = fun i : Fin (k + 0) => p ⟨i.val, i.isLt⟩ := by
        funext i; unfold appendVec; simp
      have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (Q : ROBP n1 w) (x : Fin n1 → Bool),
          Q.runFrom st x =
            ({ start := Q.start
               step := fun i => Q.step ⟨i.val, h ▸ i.isLt⟩
               accept := Q.accept } : ROBP n2 w).runFrom st (fun i => x ⟨i.val, h ▸ i.isLt⟩) := by
        intro n1 n2 h Q x; subst h; rfl
      have ht : P.dropPrefix.runFrom (P.takePrefix.runFrom st p) s = P.takePrefix.runFrom st p := rfl
      rw [ht, hp]
      have heq : k + 0 = k := Nat.add_zero k
      have hP := hcast (k + 0) k heq P (fun i : Fin (k + 0) => p ⟨i.val, i.isLt⟩)
      rw [hP]
      rfl
  | m + 1, P, st, p, s => by
      have hs_eta : s = bsnoc (fun j : Fin m => s j.castSucc) (s (Fin.last m)) := (bsnoc_eta s).symm
      let s0 : Fin m → Bool := fun j => s j.castSucc
      let b : Bool := s (Fin.last m)
      have happ : appendVec p s = bsnoc (appendVec p s0) b := by
        funext idx
        unfold appendVec bsnoc s0 b
        by_cases h1 : idx.val < k + m
        · by_cases hk : idx.val < k
          · simp [h1, hk]
          · simp [h1, hk]
        · have hnk : ¬ (idx.val < k) := by omega
          have hlast : idx.val - k = m := by have := idx.isLt; omega
          simp [h1, hnk]
          congr 1; ext; exact hlast
      rw [happ, P.runFrom_bsnoc st (appendVec p s0) b]
      have hih := ROBP.runFrom_appendVec P.dropLast st p s0
      have hdrop_take : P.dropLast.takePrefix = P.takePrefix := rfl
      have hdrop_drop : P.dropLast.dropPrefix = P.dropPrefix.dropLast := by
        unfold ROBP.dropLast ROBP.dropPrefix
        congr 1
      rw [hih, hdrop_take, hdrop_drop]
      conv => rhs; rw [hs_eta, P.dropPrefix.runFrom_bsnoc]
      rfl

/-! ### Section 2: Part 1A — Same-Order Width-`(w1, w2)` ROBP Exact Transfer-Matrix Collapse -/

/-- Layer-`i` Kronecker `2`-Forrelation transfer matrix
    `M^{(i)} = ∑_{a, b ∈ {0, 1}} (-1)^{a b} A^{(i)}_a ⊗ B^{(i)}_b ∈ Mat (w1 * w2) (w1 * w2) R`. -/
def forrLayerMat {n w1 w2 : Nat} {R : Type} [CommRingOps R]
    (P : ROBP n w1) (Q : ROBP n w2) (i : Fin n) : Mat (w1 * w2) (w1 * w2) R :=
  matAdd
    (matAdd (robpMatKron (P.transMat i false) (Q.transMat i false))
            (robpMatKron (P.transMat i false) (Q.transMat i true)))
    (matSub (robpMatKron (P.transMat i true) (Q.transMat i false))
            (robpMatKron (P.transMat i true) (Q.transMat i true)))

/-- Exact product `∏_{i=0}^{n-1} M^{(i)} ∈ Mat (w1 * w2) (w1 * w2) R` of layer transfer matrices. -/
def forrTransferProd {R : Type} [CommRingOps R] :
    {n w1 w2 : Nat} → ROBP n w1 → ROBP n w2 → Mat (w1 * w2) (w1 * w2) R
  | 0, w1, w2, _, _ => matId (w1 * w2)
  | _ + 1, _, _, P, Q =>
      matMul (forrTransferProd P.dropLast Q.dropLast) (forrLayerMat P Q (Fin.last _))

private theorem bitVecDot_bsnoc {n : Nat} (x y : Fin n → Bool) (a b : Bool) :
    bitVecDot (bsnoc x a) (bsnoc y b) = xor (bitVecDot x y) (a && b) := by
  unfold bitVecDot
  simp only [finXor, bsnoc_last]
  congr 1
  apply finXor_congr; intro j
  rw [bsnoc_castSucc, bsnoc_castSucc]

private theorem forrLayerMat_entry_expand {n w1 w2 : Nat} {R : Type} [CommRingOps R]
    (P : ROBP n w1) (Q : ROBP n w2) (i : Fin n)
    (s1 t1 : Fin w1) (s2 t2 : Fin w2) :
    forrLayerMat (R := R) P Q i (pairFin s1 s2) (pairFin t1 t2) =
      ((if P.step i false s1 = t1 ∧ Q.step i false s2 = t2 then (1 : R) else 0) +
       (if P.step i false s1 = t1 ∧ Q.step i true s2 = t2 then (1 : R) else 0)) +
      ((if P.step i true s1 = t1 ∧ Q.step i false s2 = t2 then (1 : R) else 0) -
       (if P.step i true s1 = t1 ∧ Q.step i true s2 = t2 then (1 : R) else 0)) := by
  unfold forrLayerMat matAdd matSub
  simp only [robpMatKron_pairFin, ROBP.transMat]
  have hite : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p then (1 : R) else 0) * (if q then (1 : R) else 0) =
        if p ∧ q then 1 else 0 := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, one_mul, zero_mul, mul_zero]
  rw [hite, hite, hite, hite]

private theorem cubeSum_finSum_comm {R : Type} [CommRingOps R] {m : Nat} :
    {n : Nat} → (F : (Fin n → Bool) → Fin m → R) →
    cubeSum (fun x => finSum (fun k => F x k)) = finSum (fun k => cubeSum (fun x => F x k))
  | 0, _ => rfl
  | _ + 1, F => by
      simp only [cubeSum]
      rw [cubeSum_finSum_comm (fun x k => F (bsnoc x false) k),
          cubeSum_finSum_comm (fun x k => F (bsnoc x true) k), ← finSum_add]

/-- **Exact Transfer-Matrix Entry Theorem**: for any same-order ROBPs `P : ROBP n w1` and
    `Q : ROBP n w2` over any `CommRingOps R`, the `((s1, s2), (t1, t2))` entry of
    `∏_{i=0}^{n-1} M^{(i)}` equals the exact partial Forrelation sum over all `(x, y)` driving
    `P` from `s1` to `t1` and `Q` from `s2` to `t2`. -/
theorem forrTransferProd_entry {R : Type} [CommRingOps R] :
    {n w1 w2 : Nat} → (P : ROBP n w1) → (Q : ROBP n w2) →
    (s1 t1 : Fin w1) → (s2 t2 : Fin w2) →
    forrTransferProd (R := R) P Q (pairFin s1 s2) (pairFin t1 t2) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        if P.runFrom s1 x = t1 ∧ Q.runFrom s2 y = t2 then
          (phaseR (bitVecDot x y) : R)
        else 0))
  | 0, w1, w2, P, Q, s1, t1, s2, t2 => by
      simp only [forrTransferProd, matId, cubeSum, ROBP.runFrom]
      have hdot : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hdot, phaseR_false]
      by_cases h1 : s1 = t1 <;> by_cases h2 : s2 = t2
      · subst h1; subst h2; simp
      · have hne : pairFin s1 s2 ≠ pairFin t1 t2 := fun h => h2 (pairFin_inj h).2
        simp only [hne, h2, and_false, ↓reduceIte]
      · have hne : pairFin s1 s2 ≠ pairFin t1 t2 := fun h => h1 (pairFin_inj h).1
        simp only [hne, h1, false_and, ↓reduceIte]
      · have hne : pairFin s1 s2 ≠ pairFin t1 t2 := fun h => h1 (pairFin_inj h).1
        simp only [hne, h1, false_and, ↓reduceIte]
  | n + 1, w1, w2, P, Q, s1, t1, s2, t2 => by
      simp only [forrTransferProd, matMul]
      rw [robpFinSum_prod]
      have hih : ∀ (m1 : Fin w1) (m2 : Fin w2),
          forrTransferProd (R := R) P.dropLast Q.dropLast (pairFin s1 s2) (pairFin m1 m2) *
            forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
              (phaseR (bitVecDot x y) : R)
            else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))) := by
        intro m1 m2
        rw [forrTransferProd_entry P.dropLast Q.dropLast s1 m1 s2 m2, ← cubeSum_mul_right]
        congr 1; funext x
        rw [← cubeSum_mul_right]
      simp only [hih]
      have hswap1 : ∀ x : Fin n → Bool,
          finSum (fun m1 : Fin w1 => finSum (fun m2 : Fin w2 =>
            cubeSum (fun y : Fin n → Bool =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2)))) =
          cubeSum (fun y : Fin n → Bool =>
            finSum (fun m1 : Fin w1 => finSum (fun m2 : Fin w2 =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2)))) := by
        intro x
        have hinner : ∀ m1 : Fin w1,
            finSum (fun m2 : Fin w2 => cubeSum (fun y : Fin n → Bool =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))) =
            cubeSum (fun y : Fin n → Bool => finSum (fun m2 : Fin w2 =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))) :=
          fun m1 => (cubeSum_finSum_comm _).symm
        simp only [hinner]
        exact (cubeSum_finSum_comm _).symm
      have houter : finSum (fun m1 : Fin w1 =>
            cubeSum (fun x : Fin n → Bool => finSum (fun m2 : Fin w2 =>
              cubeSum (fun y : Fin n → Bool =>
                (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                  (phaseR (bitVecDot x y) : R)
                else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))))) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            finSum (fun m1 : Fin w1 => finSum (fun m2 : Fin w2 =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))))) := by
        rw [← cubeSum_finSum_comm]
        congr 1; funext x
        exact hswap1 x
      have hstep0 : finSum (fun m1 : Fin w1 => finSum (fun m2 : Fin w2 =>
            cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))))) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            finSum (fun m1 : Fin w1 => finSum (fun m2 : Fin w2 =>
              (if P.dropLast.runFrom s1 x = m1 ∧ Q.dropLast.runFrom s2 y = m2 then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin m1 m2) (pairFin t1 t2))))) := by
        rw [← houter]
        apply finSum_congr; intro m1
        rw [← cubeSum_finSum_comm]
      have hmain : finSum (fun a : Fin w1 => finSum (fun b : Fin w2 =>
            cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
              (if P.dropLast.runFrom s1 x = a ∧ Q.dropLast.runFrom s2 y = b then
                (phaseR (bitVecDot x y) : R)
              else 0) * forrLayerMat (R := R) P Q (Fin.last n) (pairFin a b) (pairFin t1 t2))))) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            phaseR (bitVecDot x y) *
              forrLayerMat (R := R) P Q (Fin.last n)
                (pairFin (P.dropLast.runFrom s1 x) (Q.dropLast.runFrom s2 y))
                (pairFin t1 t2))) := by
        rw [hstep0]
        congr 1; funext x; congr 1; funext y
        let mx := P.dropLast.runFrom s1 x
        let my := Q.dropLast.runFrom s2 y
        rw [finSum_eq_single mx (fun m1 hm1 => by
          apply finSum_eq_zero; intro m2
          have hne : ¬ (mx = m1 ∧ my = m2) := fun h => hm1 h.1.symm
          simp [mx, my, hne, zero_mul])]
        rw [finSum_eq_single my (fun m2 hm2 => by
          have hne : my ≠ m2 := fun h => hm2 h.symm
          simp only [mx, my] at hne ⊢
          simp only [hne, and_false, ↓reduceIte, zero_mul])]
        simp [mx, my]
      have hrhs : cubeSum (fun x : Fin (n + 1) → Bool => cubeSum (fun y : Fin (n + 1) → Bool =>
            if P.runFrom s1 x = t1 ∧ Q.runFrom s2 y = t2 then (phaseR (bitVecDot x y) : R) else 0)) =
          cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
            phaseR (bitVecDot x y) *
              forrLayerMat (R := R) P Q (Fin.last n)
                (pairFin (P.dropLast.runFrom s1 x) (Q.dropLast.runFrom s2 y))
                (pairFin t1 t2))) := by
        simp only [cubeSum, ← cubeSum_add]
        congr 1; funext x; congr 1; funext y
        rw [forrLayerMat_entry_expand, P.runFrom_bsnoc, P.runFrom_bsnoc,
            Q.runFrom_bsnoc, Q.runFrom_bsnoc,
            bitVecDot_bsnoc, bitVecDot_bsnoc, bitVecDot_bsnoc, bitVecDot_bsnoc]
        simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.xor_false]
        rw [phaseR_xor, phaseR_true]
        have hterm : ∀ (p : Prop) [Decidable p] (c : R),
            c * (if p then (1 : R) else 0) = if p then c else 0 := by
          intro p _ c; by_cases hp : p <;> simp [hp, mul_one, mul_zero]
        rw [left_distrib, left_distrib, mul_sub, hterm, hterm, hterm, hterm]
        have hneg : ∀ (p : Prop) [Decidable p] (c : R),
            (if p then c * (-1) else (0 : R)) = -(if p then c else 0) := by
          intro p _ c; by_cases hp : p <;> simp [hp, neg_zero]; poly_ring_r
        rw [hneg, sub_eq_add_neg]
      rw [hmain, ← hrhs]

/-- **Theorem 3.1 (Same-Order Width-`(w1, w2)` ROBP Exact Transfer-Matrix Collapse)**
    over any `CommRingOps R`:
    `S(P, Q) = (u_0 ⊗ u'_0)^T (∏_{i=0}^{n-1} M^{(i)}) (v_P ⊗ v_Q)`. -/
theorem sameOrder_robp_2forr_eq_transfer_product {R : Type} [CommRingOps R] {n w1 w2 : Nat}
    (P : ROBP n w1) (Q : ROBP n w2) :
    (CommRingOps.intCast (phaseSum (forrelationPhase P.eval Q.eval)) : R) =
      finSum (fun r : Fin (w1 * w2) =>
        finSum (fun c : Fin (w1 * w2) =>
          (if r = pairFin P.start Q.start then (1 : R) else 0) *
            forrTransferProd (R := R) P Q r c *
            (phaseR (P.accept (fstFin c)) * phaseR (Q.accept (sndFin c))))) := by
  rw [finSum_eq_single (pairFin P.start Q.start) (fun r hr => by
    apply finSum_eq_zero; intro c; simp [hr, zero_mul])]
  simp only [↓reduceIte, one_mul]
  rw [robpFinSum_prod]
  have hterm : ∀ (t1 : Fin w1) (t2 : Fin w2),
      forrTransferProd (R := R) P Q (pairFin P.start Q.start) (pairFin t1 t2) *
        (phaseR (P.accept (fstFin (pairFin t1 t2))) * phaseR (Q.accept (sndFin (pairFin t1 t2)))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        if P.run x = t1 ∧ Q.run y = t2 then
          (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
        else 0)) := by
    intro t1 t2
    rw [fstFin_pairFin, sndFin_pairFin,
        forrTransferProd_entry P Q P.start t1 Q.start t2, ← cubeSum_mul_right]
    congr 1; funext x; rw [← cubeSum_mul_right]
    congr 1; funext y
    by_cases h : P.run x = t1 ∧ Q.run y = t2
    · rcases h with ⟨h1, h2⟩
      simp only [ROBP.run] at h1 h2
      simp only [h1, h2, and_self, ↓reduceIte, ROBP.eval, ROBP.run]
      rw [phaseR_xor, phaseR_xor]
      poly_ring_r
    · have h' : ¬ (P.runFrom P.start x = t1 ∧ Q.runFrom Q.start y = t2) := h
      simp [h, h', zero_mul]
  simp only [hterm]
  have hcomm : finSum (fun t1 : Fin w1 => finSum (fun t2 : Fin w2 =>
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        if P.run x = t1 ∧ Q.run y = t2 then
          (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
        else 0)))) =
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        finSum (fun t1 : Fin w1 => finSum (fun t2 : Fin w2 =>
          if P.run x = t1 ∧ Q.run y = t2 then
            (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
          else 0)))) := by
    have h1 : ∀ t1 : Fin w1,
        finSum (fun t2 : Fin w2 => cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
          if P.run x = t1 ∧ Q.run y = t2 then
            (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
          else 0))) =
        cubeSum (fun x : Fin n → Bool => finSum (fun t2 : Fin w2 => cubeSum (fun y : Fin n → Bool =>
          if P.run x = t1 ∧ Q.run y = t2 then
            (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
          else 0))) := fun t1 => (cubeSum_finSum_comm _).symm
    simp only [h1]
    rw [← cubeSum_finSum_comm]
    congr 1; funext x
    have h2 : ∀ t1 : Fin w1,
        finSum (fun t2 : Fin w2 => cubeSum (fun y : Fin n → Bool =>
          if P.run x = t1 ∧ Q.run y = t2 then
            (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
          else 0)) =
        cubeSum (fun y : Fin n → Bool => finSum (fun t2 : Fin w2 =>
          if P.run x = t1 ∧ Q.run y = t2 then
            (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
          else 0)) := fun t1 => (cubeSum_finSum_comm _).symm
    simp only [h2]
    exact (cubeSum_finSum_comm _).symm
  rw [hcomm]
  have hcol : ∀ (x y : Fin n → Bool),
      finSum (fun t1 : Fin w1 => finSum (fun t2 : Fin w2 =>
        if P.run x = t1 ∧ Q.run y = t2 then
          (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R)
        else 0)) =
      phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) := by
    intro x y
    rw [finSum_eq_single (P.run x) (fun t1 ht1 => by
      apply finSum_eq_zero; intro t2
      have hne : ¬ (P.run x = t1 ∧ Q.run y = t2) := fun h => ht1 h.1.symm
      simp [hne])]
    rw [finSum_eq_single (Q.run y) (fun t2 ht2 => by
      have hne : Q.run y ≠ t2 := fun h => ht2 h.symm
      simp only [hne, and_false, ↓reduceIte])]
    simp
  simp only [hcol]
  rw [← cubeSum_appendVec (fun x y => (phaseR (xor (xor (P.eval x) (bitVecDot x y)) (Q.eval y)) : R))]
  exact (cubeSum_phaseR_eq_intCast (forrelationPhase P.eval Q.eval)).symm

/-- Direct start-row dot-product form of `sameOrder_robp_2forr_eq_transfer_product`. -/
theorem sameOrder_robp_2forr_eq_start_row_dot {R : Type} [CommRingOps R] {n w1 w2 : Nat}
    (P : ROBP n w1) (Q : ROBP n w2) :
    (CommRingOps.intCast (phaseSum (forrelationPhase P.eval Q.eval)) : R) =
      finSum (fun c : Fin (w1 * w2) =>
        forrTransferProd (R := R) P Q (pairFin P.start Q.start) c *
          (phaseR (P.accept (fstFin c)) * phaseR (Q.accept (sndFin c)))) := by
  rw [sameOrder_robp_2forr_eq_transfer_product P Q]
  rw [finSum_eq_single (pairFin P.start Q.start) (fun r hr => by
    apply finSum_eq_zero; intro c; simp [hr, zero_mul])]
  apply finSum_congr; intro c; simp [one_mul]

/-! ### Section 3: Part 1B — Width-2 ROBP Exact `O(n)` Fourier-`L_1` Bound (BDVY / SVW),
    Rank-1 Permuted Collapse, & Heavy-Fourier Sparse Approximation -/

/-- Unnormalized integer Walsh–Fourier coefficient `W(f, α) = ∑_x (-1)^{f(x) ⊕ x · α}`. -/
def boolWalshInt {n : Nat} (f : (Fin n → Bool) → Bool) (α : Fin n → Bool) : Int :=
  cubeSum (fun x => bsign (xor (f x) (bitVecDot x α)))

/-- Unnormalized Walsh–Fourier transform of an arbitrary integer-valued cube function `F`. -/
def walshIntFn {n : Nat} (F : (Fin n → Bool) → Int) (α : Fin n → Bool) : Int :=
  cubeSum (fun x => F x * bsign (bitVecDot x α))

theorem boolWalshInt_eq_walshIntFn {n : Nat} (f : (Fin n → Bool) → Bool) (α : Fin n → Bool) :
    boolWalshInt f α = walshIntFn (fun x => bsign (f x)) α := by
  unfold boolWalshInt walshIntFn
  congr 1; funext x; exact bsign_xor (f x) (bitVecDot x α)

/-- Exact Fourier-domain formula for `2`-Forrelation:
    `S(f, g) = ∑_{α ∈ F_2^n} W(f, α) · (-1)^{g(α)}`. -/
theorem forrelation_eq_walsh_dot {n : Nat} (f g : (Fin n → Bool) → Bool) :
    phaseSum (forrelationPhase f g) =
      cubeSum (fun α : Fin n → Bool => boolWalshInt f α * bsign (g α)) := by
  unfold phaseSum forrelationPhase
  rw [cubeSum_appendVec (fun x y => bsign (xor (xor (f x) (bitVecDot x y)) (g y))), cubeSum_comm]
  congr 1; funext α
  unfold boolWalshInt
  rw [← cubeSum_mul_right]
  congr 1; funext x
  rw [bsign_xor]

/-- Exact integer Parseval identity: `∑_{α ∈ F_2^n} W(f, α)^2 = 2^{2n}`. -/
theorem walsh_parseval_int {n : Nat} (f : (Fin n → Bool) → Bool) :
    cubeSum (fun α : Fin n → Bool => boolWalshInt f α * boolWalshInt f α) =
      (2 ^ (2 * n) : Int) := by
  have hexp : ∀ α : Fin n → Bool,
      boolWalshInt f α * boolWalshInt f α =
        cubeSum (fun x => cubeSum (fun y =>
          bsign (xor (f x) (f y)) * bsign (bitVecDot (vecXor x y) α))) := by
    intro α
    unfold boolWalshInt
    rw [← cubeSum_mul_left]
    congr 1; funext x
    rw [← cubeSum_mul_right]
    congr 1; funext y
    rw [bitVecDot_xor_left, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
    poly_ring_r
  simp only [hexp]
  rw [cubeSum_comm]
  have hinner : ∀ x : Fin n → Bool,
      cubeSum (fun α : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        bsign (xor (f x) (f y)) * bsign (bitVecDot (vecXor x y) α))) = (2 ^ n : Int) := by
    intro x
    rw [cubeSum_comm]
    have horth : ∀ y : Fin n → Bool,
        cubeSum (fun α : Fin n → Bool => bsign (xor (f x) (f y)) * bsign (bitVecDot (vecXor x y) α)) =
          if y = x then (2 ^ n : Int) else 0 := by
      intro y
      rw [cubeSum_mul_left]
      have hcomm : cubeSum (fun α : Fin n → Bool => bsign (bitVecDot (vecXor x y) α)) =
          phaseSum (fun α => bitVecDot α (vecXor x y)) := by
        unfold phaseSum; congr 1; funext α; rw [bitVecDot_comm]
      rw [hcomm, phaseSum_bitVecDot]
      by_cases hyx : y = x
      · subst hyx
        have hz : vecXor y y = vecZero := by funext i; unfold vecXor vecZero zeroVec; cases y i <;> rfl
        simp [hz, bsign]
      · have hne : vecXor x y ≠ vecZero := fun h => hyx (by
          funext i
          have hi := congrFun h i
          unfold vecXor vecZero zeroVec at hi
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢)
        simp [hyx, hne]
    simp only [horth]
    -- Sum of `if y = x then 2^n else 0` over cube
    have hsingle : ∀ (v : Nat) (x0 : Fin v → Bool) (c : Int),
        cubeSum (fun y : Fin v → Bool => if y = x0 then c else 0) = c := by
      intro v x0 c
      induction v with
      | zero =>
          simp only [cubeSum]
          have heq : (fun k : Fin 0 => k.elim0) = x0 := funext (fun k => k.elim0)
          simp [heq]
      | succ v ih =>
          simp only [cubeSum]
          cases hx : x0 (Fin.last v)
          · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) =
                (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
              funext y
              by_cases hy : y = fun j => x0 j.castSucc
              · subst hy
                have hfull : bsnoc (fun j => x0 j.castSucc) false = x0 := by rw [← hx, bsnoc_eta]
                simp [hfull]
              · have hne : bsnoc y false ≠ x0 := fun h => hy (by
                  funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
                simp [hy, hne]
            have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) = (fun _ => 0) := by
              funext y
              have hne : bsnoc y true ≠ x0 := fun h => by
                have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
              simp [hne]
            rw [h1, h2, ih, cubeSum_zero_const, Int.add_zero]
          · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) = (fun _ => 0) := by
              funext y
              have hne : bsnoc y false ≠ x0 := fun h => by
                have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
              simp [hne]
            have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) =
                (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
              funext y
              by_cases hy : y = fun j => x0 j.castSucc
              · subst hy
                have hfull : bsnoc (fun j => x0 j.castSucc) true = x0 := by rw [← hx, bsnoc_eta]
                simp [hfull]
              · have hne : bsnoc y true ≠ x0 := fun h => hy (by
                  funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
                simp [hy, hne]
            rw [h1, h2, ih, cubeSum_zero_const, Int.zero_add]
    exact hsingle n x (2 ^ n : Int)
  simp only [hinner]
  have hconst : ∀ (v : Nat) (c : Int), cubeSum (fun _ : Fin v → Bool => c) = (2 ^ v : Int) * c := by
    intro v c
    induction v with
    | zero => simp [cubeSum]
    | succ v ih => simp only [cubeSum, ih, Int.pow_succ]; poly_ring_r
  rw [hconst, ← Int.pow_add]
  congr 1; omega

/-- Helper: `cubeSum` of a single delta `if x = x0 then c else 0` equals `c` over any `CommRingOps R`. -/
theorem cubeSum_single {R : Type} [CommRingOps R] :
    {v : Nat} → (x0 : Fin v → Bool) → (c : R) →
    cubeSum (fun y : Fin v → Bool => if y = x0 then c else 0) = c
  | 0, x0, c => by
      simp only [cubeSum]
      have heq : (fun k : Fin 0 => k.elim0) = x0 := funext (fun k => k.elim0)
      simp [heq]
  | v + 1, x0, c => by
      simp only [cubeSum]
      cases hx : x0 (Fin.last v)
      · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) =
            (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
          funext y
          by_cases hy : y = fun j => x0 j.castSucc
          · subst hy
            have hfull : bsnoc (fun j => x0 j.castSucc) false = x0 := by rw [← hx, bsnoc_eta]
            simp [hfull]
          · have hne : bsnoc y false ≠ x0 := fun h => hy (by
              funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
            simp [hy, hne]
        have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) = (fun _ => 0) := by
          funext y
          have hne : bsnoc y true ≠ x0 := fun h => by
            have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
          simp [hne]
        rw [h1, h2, cubeSum_single, cubeSum_zero_const, add_zero]
      · have h1 : (fun y : Fin v → Bool => if bsnoc y false = x0 then c else 0) = (fun _ => 0) := by
          funext y
          have hne : bsnoc y false ≠ x0 := fun h => by
            have hl := congrFun h (Fin.last v); rw [bsnoc_last, hx] at hl; exact Bool.noConfusion hl
          simp [hne]
        have h2 : (fun y : Fin v → Bool => if bsnoc y true = x0 then c else 0) =
            (fun y => if y = (fun j => x0 j.castSucc) then c else 0) := by
          funext y
          by_cases hy : y = fun j => x0 j.castSucc
          · subst hy
            have hfull : bsnoc (fun j => x0 j.castSucc) true = x0 := by rw [← hx, bsnoc_eta]
            simp [hfull]
          · have hne : bsnoc y true ≠ x0 := fun h => hy (by
              funext j; have hj := congrFun h j.castSucc; rwa [bsnoc_castSucc] at hj)
            simp [hy, hne]
        rw [h1, h2, cubeSum_single, cubeSum_zero_const, zero_add]

theorem cubeSum_const_int : (v : Nat) → (c : Int) →
    cubeSum (fun _ : Fin v → Bool => c) = (2 ^ v : Int) * c
  | 0, c => by simp [cubeSum]
  | v + 1, c => by
      simp only [cubeSum, cubeSum_const_int v c, Int.pow_succ]
      poly_ring_r

theorem cubeSum_le_cubeSum_int : {v : Nat} → {f g : (Fin v → Bool) → Int} →
    (∀ x, f x ≤ g x) → cubeSum f ≤ cubeSum g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => Int.add_le_add
      (cubeSum_le_cubeSum_int (fun x => h (bsnoc x false)))
      (cubeSum_le_cubeSum_int (fun x => h (bsnoc x true)))

/-- Integer absolute value `|z| : Int` (`Int.ofNat z.natAbs`). -/
def intAbs (z : Int) : Int := (z.natAbs : Int)

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := Int.natCast_nonneg _
theorem le_intAbs (z : Int) : z ≤ intAbs z := by unfold intAbs; omega
theorem neg_le_intAbs (z : Int) : -z ≤ intAbs z := by unfold intAbs; omega
theorem intAbs_le_iff {z b : Int} : intAbs z ≤ b ↔ -b ≤ z ∧ z ≤ b := by
  unfold intAbs
  cases z with
  | ofNat m =>
      have h : Int.natAbs (Int.ofNat m) = m := rfl
      rw [h]
      have h0 : (0 : Int) ≤ Int.ofNat m := Int.natCast_nonneg m
      constructor
      · intro hmb; exact ⟨by omega, hmb⟩
      · intro ⟨_, hmb⟩; exact hmb
  | negSucc m =>
      have h : Int.natAbs (Int.negSucc m) = m + 1 := rfl
      rw [h]
      have hns : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      rw [hns]
      constructor
      · intro hmb; exact ⟨by omega, by omega⟩
      · intro ⟨h1, _⟩; omega
theorem intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by unfold intAbs; omega
theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  unfold intAbs; rw [Int.natAbs_mul, Int.natCast_mul]
theorem intAbs_bsign (b : Bool) : intAbs (bsign b) = 1 := by cases b <;> rfl
theorem intAbs_cubeSum_le : {v : Nat} → (f : (Fin v → Bool) → Int) →
    intAbs (cubeSum f) ≤ cubeSum (fun x => intAbs (f x))
  | 0, _ => Int.le_refl _
  | _ + 1, f => by
      simp only [cubeSum]
      exact Int.le_trans (intAbs_add_le _ _)
        (Int.add_le_add (intAbs_cubeSum_le _) (intAbs_cubeSum_le _))

/-- Exact integer Cauchy–Schwarz inequality on `cubeSum`:
    `(∑_x a(x) b(x))^2 ≤ (∑_x a(x)^2) (∑_x b(x)^2)`. -/
theorem cubeSum_cauchy_schwarz_int {v : Nat} (a b : (Fin v → Bool) → Int) :
    cubeSum (fun x => a x * b x) * cubeSum (fun x => a x * b x) ≤
      cubeSum (fun x => a x * a x) * cubeSum (fun x => b x * b x) := by
  have hnn : 0 ≤ cubeSum (fun x => cubeSum (fun y =>
      (a x * b y - a y * b x) * (a x * b y - a y * b x))) := by
    have h0 : ∀ x y, 0 ≤ (a x * b y - a y * b x) * (a x * b y - a y * b x) := by
      intro x y
      rcases Int.le_total 0 (a x * b y - a y * b x) with h | h
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -(a x * b y - a y * b x) := by omega
        have hm := Int.mul_nonneg hneg hneg
        rwa [Int.neg_mul_neg] at hm
    have hinner : ∀ x, 0 ≤ cubeSum (fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x)) := by
      intro x
      have h := cubeSum_le_cubeSum_int (f := fun _ => (0 : Int)) (h0 x)
      rwa [cubeSum_zero_const] at h
    have h := cubeSum_le_cubeSum_int (f := fun _ => (0 : Int)) hinner
    rwa [cubeSum_zero_const] at h
  have hexp : cubeSum (fun x => cubeSum (fun y =>
        (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
      2 * (cubeSum (fun x => a x * a x) * cubeSum (fun y => b y * b y) -
           cubeSum (fun x => a x * b x) * cubeSum (fun y => a y * b y)) := by
    have hsq : ∀ x y, (a x * b y - a y * b x) * (a x * b y - a y * b x) =
        ((a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)) -
        2 * ((a x * b x) * (a y * b y)) := by
      intro x y; poly_ring_r
    simp only [hsq, cubeSum_sub, cubeSum_add, cubeSum_mul_left, cubeSum_mul_right]
    poly_ring_r
  rw [hexp] at hnn
  omega

/-- **Exact `L_1`-Tail Sparse-Fourier Approximation Theorem (`fourier_l1_bounded_forrelation_approx`)**:
    for ANY Boolean functions `f, g` and ANY heavy-frequency predicate `H : (Fin n → Bool) → Bool`:
    1. `|S(f, g) - ∑_{α ∈ H} W(f, α) (-1)^{g(α)}| ≤ ∑_{α ∉ H} |W(f, α)|`.
    2. If `∑_α |W(f, α)| ≤ B`, then
       `|S(f, g) - ∑_{α ∈ H} W(f, α) (-1)^{g(α)}| ≤ B - ∑_{α ∈ H} |W(f, α)|`
       and in particular `|S(f, g)| ≤ B`. -/
theorem fourier_l1_bounded_forrelation_approx {n : Nat}
    (f g : (Fin n → Bool) → Bool) (H : (Fin n → Bool) → Bool) (B : Int)
    (hL1 : cubeSum (fun α => intAbs (boolWalshInt f α)) ≤ B) :
    let heavySum := cubeSum (fun α => if H α then boolWalshInt f α * bsign (g α) else 0)
    let heavyL1 := cubeSum (fun α => if H α then intAbs (boolWalshInt f α) else 0)
    intAbs (phaseSum (forrelationPhase f g) - heavySum) ≤
      cubeSum (fun α => if H α then 0 else intAbs (boolWalshInt f α)) ∧
    intAbs (phaseSum (forrelationPhase f g) - heavySum) ≤ B - heavyL1 ∧
    intAbs (phaseSum (forrelationPhase f g)) ≤ B := by
  intro heavySum heavyL1
  have hdiff : phaseSum (forrelationPhase f g) - heavySum =
      cubeSum (fun α => if H α then 0 else boolWalshInt f α * bsign (g α)) := by
    rw [forrelation_eq_walsh_dot]
    dsimp only [heavySum]
    rw [← cubeSum_sub]
    congr 1; funext α
    cases H α <;> simp
  have htail : intAbs (phaseSum (forrelationPhase f g) - heavySum) ≤
      cubeSum (fun α => if H α then 0 else intAbs (boolWalshInt f α)) := by
    rw [hdiff]
    refine Int.le_trans (intAbs_cubeSum_le _) (cubeSum_le_cubeSum_int fun α => ?_)
    cases H α
    · simp only [Bool.false_eq_true, ↓reduceIte, intAbs_mul, intAbs_bsign, Int.mul_one]
      exact Int.le_refl _
    · exact Int.le_refl 0
  have hsplit : heavyL1 + cubeSum (fun α => if H α then 0 else intAbs (boolWalshInt f α)) =
      cubeSum (fun α => intAbs (boolWalshInt f α)) := by
    dsimp only [heavyL1]
    rw [← cubeSum_add]
    congr 1; funext α
    cases H α <;> simp
  have hfull : intAbs (phaseSum (forrelationPhase f g)) ≤ B := by
    rw [forrelation_eq_walsh_dot]
    refine Int.le_trans (intAbs_cubeSum_le _) (Int.le_trans (cubeSum_le_cubeSum_int fun α => ?_) hL1)
    rw [intAbs_mul, intAbs_bsign, Int.mul_one]
    exact Int.le_refl _
  exact ⟨htail, by omega, hfull⟩

/-- **Cauchy–Schwarz / Parseval Heavy-Fourier Approximation Theorem
    (`forrelation_heavy_fourier_parseval_approx`)**:
    for ANY Boolean functions `f, g` and ANY heavy-frequency set `H`,
    `(S(f, g) - ∑_{α ∈ H} W(f, α) (-1)^{g(α)})^2 ≤ 2^n · (2^{2n} - ∑_{α ∈ H} W(f, α)^2)`.
    Dividing by `2^{3n}` gives `(Φ(f, g) - Φ_H(f, g))^2 ≤ 1 - ∑_{α ∈ H} f̂(α)^2`. -/
theorem forrelation_heavy_fourier_parseval_approx {n : Nat}
    (f g : (Fin n → Bool) → Bool) (H : (Fin n → Bool) → Bool) :
    let heavySum := cubeSum (fun α => if H α then boolWalshInt f α * bsign (g α) else 0)
    let heavyL2 := cubeSum (fun α => if H α then boolWalshInt f α * boolWalshInt f α else 0)
    (phaseSum (forrelationPhase f g) - heavySum) * (phaseSum (forrelationPhase f g) - heavySum) ≤
      (2 ^ n : Int) * ((2 ^ (2 * n) : Int) - heavyL2) := by
  intro heavySum heavyL2
  have hdiff : phaseSum (forrelationPhase f g) - heavySum =
      cubeSum (fun α => (if H α then 0 else boolWalshInt f α) * bsign (g α)) := by
    rw [forrelation_eq_walsh_dot]
    dsimp only [heavySum]
    rw [← cubeSum_sub]
    congr 1; funext α
    cases H α <;> simp
  rw [hdiff]
  have hcs := cubeSum_cauchy_schwarz_int
    (fun α => if H α then 0 else boolWalshInt f α) (fun α => bsign (g α))
  have hb : cubeSum (fun α : Fin n → Bool => bsign (g α) * bsign (g α)) = (2 ^ n : Int) := by
    have h1 : (fun α : Fin n → Bool => bsign (g α) * bsign (g α)) = (fun _ => 1) := by
      funext α; cases g α <;> rfl
    rw [h1, cubeSum_const_int, Int.mul_one]
  have ha : cubeSum (fun α => (if H α then 0 else boolWalshInt f α) *
        (if H α then 0 else boolWalshInt f α)) = (2 ^ (2 * n) : Int) - heavyL2 := by
    rw [← walsh_parseval_int f]
    dsimp only [heavyL2]
    have hadd : heavyL2 + cubeSum (fun α => (if H α then 0 else boolWalshInt f α) *
          (if H α then 0 else boolWalshInt f α)) =
        cubeSum (fun α => boolWalshInt f α * boolWalshInt f α) := by
      dsimp only [heavyL2]
      rw [← cubeSum_add]
      congr 1; funext α
      cases H α <;> simp
    omega
  rw [ha, hb] at hcs
  rw [Int.mul_comm (2 ^ n : Int)]
  exact hcs

/-! #### Width-2 ROBP Affine-Sign Recurrence, Exact `L_1 ≤ n + 1` Bound, & Permuted Rank-1 Collapse -/

/-- Sign encoding of a width-2 state `s : Fin 2`: `0 ↦ +1`, `1 ↦ -1`. -/
def width2Sign (s : Fin 2) : Int :=
  if s.val = 0 then 1 else -1

/-- Affine decomposition `(c, d)` of any map `t : Fin 2 → Fin 2` in the `width2Sign` basis:
    `width2Sign (t s) = c + d * width2Sign s`, with `(c, d) ∈ {(±1, 0), (0, ±1)}`. -/
def width2CoeffC (t : Fin 2 → Fin 2) : Int :=
  if t ⟨0, by decide⟩ = t ⟨1, by decide⟩ then width2Sign (t ⟨0, by decide⟩) else 0

def width2CoeffD (t : Fin 2 → Fin 2) : Int :=
  if t ⟨0, by decide⟩ = t ⟨1, by decide⟩ then 0
  else if t ⟨0, by decide⟩ = ⟨0, by decide⟩ then 1 else -1

private theorem width2_affine_spec (t : Fin 2 → Fin 2) (s : Fin 2) :
    width2Sign (t s) = width2CoeffC t + width2CoeffD t * width2Sign s := by
  unfold width2CoeffC width2CoeffD width2Sign
  match s with
  | ⟨0, _⟩ =>
      match h0 : t ⟨0, by decide⟩, h1 : t ⟨1, by decide⟩ with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩ =>
      match h0 : t ⟨0, by decide⟩, h1 : t ⟨1, by decide⟩ with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl

private theorem width2_coeff_dichotomy (t : Fin 2 → Fin 2) :
    (intAbs (width2CoeffC t) = 1 ∧ width2CoeffD t = 0) ∨
    (width2CoeffC t = 0 ∧ intAbs (width2CoeffD t) = 1) := by
  unfold width2CoeffC width2CoeffD width2Sign intAbs
  match t ⟨0, by decide⟩, t ⟨1, by decide⟩ with
  | ⟨0, _⟩, ⟨0, _⟩ => left; exact ⟨rfl, rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩ => right; exact ⟨rfl, rfl⟩
  | ⟨1, _⟩, ⟨0, _⟩ => right; exact ⟨rfl, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩ => left; exact ⟨rfl, rfl⟩

private theorem intAbs_pair_sum_diff_le_two {a b : Int}
    (ha : intAbs a ≤ 1) (hb : intAbs b ≤ 1) :
    intAbs (a + b) + intAbs (a - b) ≤ 2 := by
  have ha' := intAbs_le_iff.mp ha
  have hb' := intAbs_le_iff.mp hb
  have ha3 : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb3 : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;> decide

/-- Exact Walsh `L_1`-norm bound for the state-sign function `width2Sign (P.run x)` of ANY
    width-2 ROBP `P : ROBP n 2`: `∑_α |W(width2Sign ∘ P.run, α)| ≤ (n + 1) · 2^n`. -/
theorem width2_robp_state_fourier_l1_le :
    {n : Nat} → (P : ROBP n 2) →
    cubeSum (fun α : Fin n → Bool => intAbs (walshIntFn (fun x => width2Sign (P.run x)) α)) ≤
      ((n + 1 : Nat) : Int) * (2 ^ n : Int)
  | 0, P => by
      simp only [cubeSum, walshIntFn, Nat.zero_add, Int.pow_zero, Int.mul_one]
      have hdot : bitVecDot (fun k : Fin 0 => k.elim0) (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hdot]; simp only [bsign]
      unfold width2Sign intAbs
      cases h : P.run (fun k : Fin 0 => k.elim0) with
      | mk val hlt =>
          have hv : val = 0 ∨ val = 1 := by omega
          rcases hv with rfl | rfl <;> exact Int.le_refl 1
  | n + 1, P => by
      let c0 := width2CoeffC (P.step (Fin.last n) false)
      let c1 := width2CoeffC (P.step (Fin.last n) true)
      let d0 := width2CoeffD (P.step (Fin.last n) false)
      let d1 := width2CoeffD (P.step (Fin.last n) true)
      let Fprev : (Fin n → Bool) → Int := fun x => width2Sign (P.dropLast.run x)
      have hwalsh : ∀ (α : Fin n → Bool) (β : Bool),
          walshIntFn (fun x => width2Sign (P.run x)) (bsnoc α β) =
            (c0 + bsign β * c1) * (if α = vecZero then (2 ^ n : Int) else 0) +
            (d0 + bsign β * d1) * walshIntFn Fprev α := by
        intro α β
        unfold walshIntFn
        simp only [cubeSum, P.run_bsnoc, bitVecDot_bsnoc, bsign_xor]
        simp only [Bool.false_and, Bool.true_and]
        have hstep0 : ∀ x : Fin n → Bool,
            width2Sign (P.step (Fin.last n) false (P.dropLast.run x)) * (bsign (bitVecDot x α) * bsign false) =
              c0 * bsign (bitVecDot x α) + d0 * (Fprev x * bsign (bitVecDot x α)) := by
          intro x
          rw [width2_affine_spec (P.step (Fin.last n) false) (P.dropLast.run x)]
          have hbf : bsign false = 1 := rfl
          rw [hbf]
          dsimp only [c0, d0, Fprev]; poly_ring_r
        have hstep1 : ∀ x : Fin n → Bool,
            width2Sign (P.step (Fin.last n) true (P.dropLast.run x)) * (bsign (bitVecDot x α) * bsign β) =
              (bsign β * c1) * bsign (bitVecDot x α) + (bsign β * d1) * (Fprev x * bsign (bitVecDot x α)) := by
          intro x
          rw [width2_affine_spec (P.step (Fin.last n) true) (P.dropLast.run x)]
          dsimp only [c1, d1, Fprev]; poly_ring_r
        have hdot0 : cubeSum (fun x : Fin n → Bool => bsign (bitVecDot x α)) =
            if α = vecZero then (2 ^ n : Int) else 0 := phaseSum_bitVecDot α
        simp only [hstep0, hstep1, cubeSum_add, cubeSum_mul_left, hdot0]
        poly_ring_r
      have hbound : ∀ α : Fin n → Bool,
          intAbs (walshIntFn (fun x => width2Sign (P.run x)) (bsnoc α false)) +
          intAbs (walshIntFn (fun x => width2Sign (P.run x)) (bsnoc α true)) ≤
            2 * (if α = vecZero then (2 ^ n : Int) else 0) +
            2 * intAbs (walshIntFn Fprev α) := by
        intro α
        rw [hwalsh α false, hwalsh α true]
        have hbf : bsign false = 1 := rfl
        have hbt : bsign true = -1 := rfl
        rw [hbf, hbt, Int.one_mul, Int.one_mul, Int.neg_mul, Int.neg_mul, Int.one_mul, Int.one_mul]
        have hc0 : intAbs c0 ≤ 1 := by
          dsimp only [c0]
          rcases width2_coeff_dichotomy (P.step (Fin.last n) false) with ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rw [h]; decide
        have hc1 : intAbs c1 ≤ 1 := by
          dsimp only [c1]
          rcases width2_coeff_dichotomy (P.step (Fin.last n) true) with ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · rw [h]; decide
        have hd0 : intAbs d0 ≤ 1 := by
          dsimp only [d0]
          rcases width2_coeff_dichotomy (P.step (Fin.last n) false) with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; decide
          · omega
        have hd1 : intAbs d1 ≤ 1 := by
          dsimp only [d1]
          rcases width2_coeff_dichotomy (P.step (Fin.last n) true) with ⟨_, h⟩ | ⟨_, h⟩
          · rw [h]; decide
          · omega
        have hc_sum : intAbs (c0 + c1) + intAbs (c0 + -c1) ≤ 2 := by
          rw [← Int.sub_eq_add_neg]; exact intAbs_pair_sum_diff_le_two hc0 hc1
        have hd_sum : intAbs (d0 + d1) + intAbs (d0 + -d1) ≤ 2 := by
          rw [← Int.sub_eq_add_neg]; exact intAbs_pair_sum_diff_le_two hd0 hd1
        have htri1 := intAbs_add_le
          ((c0 + c1) * (if α = vecZero then (2 ^ n : Int) else 0))
          ((d0 + d1) * walshIntFn Fprev α)
        have htri2 := intAbs_add_le
          ((c0 + -c1) * (if α = vecZero then (2 ^ n : Int) else 0))
          ((d0 + -d1) * walshIntFn Fprev α)
        rw [intAbs_mul, intAbs_mul] at htri1 htri2
        have hdelta_abs : intAbs (if α = vecZero then (2 ^ n : Int) else 0) =
            if α = vecZero then (2 ^ n : Int) else 0 := by
          by_cases hα : α = vecZero
          · subst hα; rw [ite_eq_left rfl]
            have h2 : (2 ^ n : Int) = ((2 ^ n : Nat) : Int) := by norm_cast
            rw [h2]; rfl
          · rw [ite_eq_right hα]; rfl
        rw [hdelta_abs] at htri1 htri2
        have hdelta_nn : 0 ≤ (if α = vecZero then (2 ^ n : Int) else 0) := by
          by_cases hα : α = vecZero
          · rw [ite_eq_left hα]; exact Int.pow_nonneg (by decide)
          · rw [ite_eq_right hα]; exact Int.le_refl 0
        have hW_nn : 0 ≤ intAbs (walshIntFn Fprev α) := intAbs_nonneg _
        have hmc : (intAbs (c0 + c1) + intAbs (c0 + -c1)) *
            (if α = vecZero then (2 ^ n : Int) else 0) ≤
            2 * (if α = vecZero then (2 ^ n : Int) else 0) :=
          Int.mul_le_mul_of_nonneg_right hc_sum hdelta_nn
        have hmd : (intAbs (d0 + d1) + intAbs (d0 + -d1)) * intAbs (walshIntFn Fprev α) ≤
            2 * intAbs (walshIntFn Fprev α) :=
          Int.mul_le_mul_of_nonneg_right hd_sum hW_nn
        have hcomb := Int.add_le_add htri1 htri2
        have hrearr1 :
            intAbs (c0 + c1) * (if α = vecZero then (2 ^ n : Int) else 0) +
            intAbs (d0 + d1) * intAbs (walshIntFn Fprev α) +
            (intAbs (c0 + -c1) * (if α = vecZero then (2 ^ n : Int) else 0) +
             intAbs (d0 + -d1) * intAbs (walshIntFn Fprev α)) =
            (intAbs (c0 + c1) + intAbs (c0 + -c1)) * (if α = vecZero then (2 ^ n : Int) else 0) +
            (intAbs (d0 + d1) + intAbs (d0 + -d1)) * intAbs (walshIntFn Fprev α) := by poly_ring_r
        rw [hrearr1] at hcomb
        exact Int.le_trans hcomb (Int.add_le_add hmc hmd)
      simp only [cubeSum, ← cubeSum_add]
      refine Int.le_trans (cubeSum_le_cubeSum_int hbound) ?_
      rw [cubeSum_add, cubeSum_mul_left, cubeSum_mul_left, cubeSum_single]
      have hih := width2_robp_state_fourier_l1_le P.dropLast
      have h2n : (2 ^ (n + 1) : Int) = 2 * (2 ^ n : Int) := by rw [Int.pow_succ]; omega
      rw [h2n]
      have hnat : (((n + 1 + 1 : Nat) : Int)) = (((n + 1 : Nat) : Int)) + 1 := by omega
      rw [hnat]
      have h2ih : 2 * cubeSum (fun α => intAbs (walshIntFn Fprev α)) ≤
          2 * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) := Int.mul_le_mul_of_nonneg_left hih (by decide)
      have hlin : 2 * (2 ^ n : Int) + 2 * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) =
          (((n + 1 : Nat) : Int) + 1) * (2 * (2 ^ n : Int)) := by poly_ring_r
      omega

/-- **Width-2 ROBP Exact `O(n)` Fourier `L_1`-Norm Theorem (`width2_robp_fourier_l1_le`)**
    (sharpening Bogdanov–Dvir–Verbin–Yehudayoff 2013 & Steinke–Vadhan–Wan 2014 to explicit
    constant `n + 1`): for EVERY `P : ROBP n 2`, `∑_α |W(P.eval, α)| ≤ (n + 1) · 2^n`. -/
theorem width2_robp_fourier_l1_le {n : Nat} (P : ROBP n 2) :
    cubeSum (fun α : Fin n → Bool => intAbs (boolWalshInt P.eval α)) ≤
      ((n + 1 : Nat) : Int) * (2 ^ n : Int) := by
  have hout : (∀ s : Fin 2, bsign (P.accept s) = 1) ∨
              (∀ s : Fin 2, bsign (P.accept s) = -1) ∨
              (∀ s : Fin 2, bsign (P.accept s) = width2Sign s) ∨
              (∀ s : Fin 2, bsign (P.accept s) = -width2Sign s) := by
    cases h0 : P.accept ⟨0, by decide⟩ <;> cases h1 : P.accept ⟨1, by decide⟩
    · left; intro ⟨v, hv⟩
      have h2 : v = 0 ∨ v = 1 := by omega
      rcases h2 with rfl | rfl
      · change bsign (P.accept ⟨0, by decide⟩) = 1; rw [h0]; rfl
      · change bsign (P.accept ⟨1, by decide⟩) = 1; rw [h1]; rfl
    · right; right; left; intro ⟨v, hv⟩
      have h2 : v = 0 ∨ v = 1 := by omega
      rcases h2 with rfl | rfl
      · change bsign (P.accept ⟨0, by decide⟩) = width2Sign ⟨0, by decide⟩; rw [h0]; rfl
      · change bsign (P.accept ⟨1, by decide⟩) = width2Sign ⟨1, by decide⟩; rw [h1]; rfl
    · right; right; right; intro ⟨v, hv⟩
      have h2 : v = 0 ∨ v = 1 := by omega
      rcases h2 with rfl | rfl
      · change bsign (P.accept ⟨0, by decide⟩) = -width2Sign ⟨0, by decide⟩; rw [h0]; rfl
      · change bsign (P.accept ⟨1, by decide⟩) = -width2Sign ⟨1, by decide⟩; rw [h1]; rfl
    · right; left; intro ⟨v, hv⟩
      have h2 : v = 0 ∨ v = 1 := by omega
      rcases h2 with rfl | rfl
      · change bsign (P.accept ⟨0, by decide⟩) = -1; rw [h0]; rfl
      · change bsign (P.accept ⟨1, by decide⟩) = -1; rw [h1]; rfl
  rcases hout with hconst | hconst | hsame | hneg
  · have hw : ∀ α : Fin n → Bool,
        intAbs (boolWalshInt P.eval α) = if α = vecZero then (2 ^ n : Int) else 0 := by
      intro α
      rw [boolWalshInt_eq_walshIntFn]
      unfold walshIntFn ROBP.eval
      have hf : (fun x : Fin n → Bool => bsign (P.accept (P.run x)) * bsign (bitVecDot x α)) =
          (fun x => bsign (bitVecDot x α)) := by
        funext x; rw [hconst (P.run x), Int.one_mul]
      rw [hf]
      have hsum : cubeSum (fun x : Fin n → Bool => bsign (bitVecDot x α)) =
          if α = vecZero then (2 ^ n : Int) else 0 := phaseSum_bitVecDot α
      rw [hsum]
      by_cases hα : α = vecZero
      · subst hα; simp only [↓reduceIte, intAbs]
        have hp : (0 : Int) ≤ (2 ^ n : Int) := Int.pow_nonneg (by decide); omega
      · simp [hα, intAbs]
    simp only [hw, cubeSum_single]
    have hp : (0 : Int) ≤ (2 ^ n : Int) := Int.pow_nonneg (by decide)
    have h1 : (1 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right h1 hp
    rwa [Int.one_mul] at hm
  · have hw : ∀ α : Fin n → Bool,
        intAbs (boolWalshInt P.eval α) = if α = vecZero then (2 ^ n : Int) else 0 := by
      intro α
      rw [boolWalshInt_eq_walshIntFn]
      unfold walshIntFn ROBP.eval
      have hf : (fun x : Fin n → Bool => bsign (P.accept (P.run x)) * bsign (bitVecDot x α)) =
          (fun x => -(bsign (bitVecDot x α))) := by
        funext x; rw [hconst (P.run x)]; poly_ring_r
      rw [hf, cubeSum_neg]
      have hsum : cubeSum (fun x : Fin n → Bool => bsign (bitVecDot x α)) =
          if α = vecZero then (2 ^ n : Int) else 0 := phaseSum_bitVecDot α
      rw [hsum]
      by_cases hα : α = vecZero
      · subst hα; simp only [↓reduceIte, intAbs]
        have hp : (0 : Int) ≤ (2 ^ n : Int) := Int.pow_nonneg (by decide); omega
      · simp [hα, intAbs]
    simp only [hw, cubeSum_single]
    have hp : (0 : Int) ≤ (2 ^ n : Int) := Int.pow_nonneg (by decide)
    have h1 : (1 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right h1 hp
    rwa [Int.one_mul] at hm
  · have hw : ∀ α, boolWalshInt P.eval α = walshIntFn (fun x => width2Sign (P.run x)) α := by
      intro α; rw [boolWalshInt_eq_walshIntFn]; unfold walshIntFn ROBP.eval
      congr 1; funext x; dsimp only; rw [hsame]
    simp only [hw]
    exact width2_robp_state_fourier_l1_le P
  · have hw : ∀ α, intAbs (boolWalshInt P.eval α) =
        intAbs (walshIntFn (fun x => width2Sign (P.run x)) α) := by
      intro α; rw [boolWalshInt_eq_walshIntFn]; unfold walshIntFn ROBP.eval
      have h1 : (fun x => bsign (P.accept (P.run x)) * bsign (bitVecDot x α)) =
          (fun x => -(width2Sign (P.run x) * bsign (bitVecDot x α))) := by
        funext x; rw [hneg]; poly_ring_r
      rw [h1, cubeSum_neg]; unfold intAbs; dsimp only; omega
    simp only [hw]
    exact width2_robp_state_fourier_l1_le P

/-- Invariance of `finXor` under any bijection `π` on `Fin n`. -/
theorem finXor_bijection {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (f : Fin n → Bool) :
    finXor (fun i => f (π i)) = finXor f := by
  have hdbl1 : finXor (fun i : Fin n => f (π i)) =
      finXor (fun i : Fin n => finXor (fun j : Fin n => if π i = j then f j else false)) := by
    apply finXor_congr; intro i
    have h := finXor_single (π i) (f (π i))
    have heq : (fun j : Fin n => if π i = j then f j else false) =
        (fun j : Fin n => if j = π i then f (π i) else false) := by
      funext j
      by_cases hj : j = π i
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    rw [heq, h]
  have hdbl2 : finXor f =
      finXor (fun j : Fin n => finXor (fun i : Fin n => if π i = j then f j else false)) := by
    apply finXor_congr; intro j
    have heq : (fun i : Fin n => if π i = j then f j else false) =
        (fun i : Fin n => if i = π_inv j then f j else false) := by
      funext i
      by_cases hi : i = π_inv j
      · subst hi; simp [hR j]
      · have hne : π i ≠ j := fun h => hi (by rw [← hL i, h])
        simp [hi, hne]
    rw [heq, finXor_single]
  rw [hdbl1, hdbl2, finXor_comm]

theorem bitVecDot_perm {n : Nat} (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) (x y : Fin n → Bool) :
    bitVecDot (fun i => x (π i)) (fun i => y (π i)) = bitVecDot x y :=
  finXor_bijection π π_inv hL hR (fun i => x i && y i)

/-- **Width-2 ROBP Exponential Permuted `2`-Forrelation Collapse
    (`width2_robp_permuted_2forr_bound`)**:
    for EVERY width-2 ROBP `P : ROBP n 2`, EVERY wire permutation `π : Fin n ≃ Fin n`, and
    EVERY Boolean function `g : (Fin n → Bool) → Bool`:
    1. `|S(P.eval ∘ π, g)| ≤ (n + 1) · 2^n`,
    2. `(Φ(P.eval ∘ π, g))^2 ≤ (n + 1)^2 · (1/2)^n` in `DyadicQ`! -/
theorem width2_robp_permuted_2forr_bound {n : Nat}
    (P : ROBP n 2) (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i)
    (g : (Fin n → Bool) → Bool) :
    let fPerm : (Fin n → Bool) → Bool := fun x => P.eval (fun i => x (π i))
    intAbs (phaseSum (forrelationPhase fPerm g)) ≤ ((n + 1 : Nat) : Int) * (2 ^ n : Int) ∧
    le (twoForrAmplitude fPerm g * twoForrAmplitude fPerm g)
       (CommRingOps.intCast (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * npow halfQ n) := by
  intro fPerm
  have hwalsh_perm : ∀ α : Fin n → Bool,
      boolWalshInt fPerm α = boolWalshInt P.eval (fun i => α (π i)) := by
    intro α
    unfold boolWalshInt fPerm
    let σ : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (π i)
    let ρ : (Fin n → Bool) → (Fin n → Bool) := fun x i => x (π_inv i)
    have hσL : ∀ x, ρ (σ x) = x := fun x => funext fun i => by dsimp [σ, ρ]; rw [hR i]
    have hσR : ∀ x, σ (ρ x) = x := fun x => funext fun i => by dsimp [σ, ρ]; rw [hL i]
    rw [← cubeSum_bijection ρ σ hσR hσL]
    congr 1; funext x
    have hdot : bitVecDot (ρ x) α = bitVecDot x (σ α) := by
      have h := bitVecDot_perm π π_inv hL hR (ρ x) α
      have h1 : (fun i => ρ x (π i)) = x := hσR x
      rw [h1] at h
      exact h.symm
    have hpx : (fun i => ρ x (π i)) = x := hσR x
    rw [hpx, hdot]
  have hL1_perm : cubeSum (fun α : Fin n → Bool => intAbs (boolWalshInt fPerm α)) ≤
      ((n + 1 : Nat) : Int) * (2 ^ n : Int) := by
    simp only [hwalsh_perm]
    let σ : (Fin n → Bool) → (Fin n → Bool) := fun α i => α (π i)
    let ρ : (Fin n → Bool) → (Fin n → Bool) := fun α i => α (π_inv i)
    have hσL : ∀ α, ρ (σ α) = α := fun α => funext fun i => by dsimp [σ, ρ]; rw [hR i]
    have hσR : ∀ α, σ (ρ α) = α := fun α => funext fun i => by dsimp [σ, ρ]; rw [hL i]
    rw [cubeSum_bijection σ ρ hσL hσR (fun α => intAbs (boolWalshInt P.eval α))]
    exact width2_robp_fourier_l1_le P
  have hS : intAbs (phaseSum (forrelationPhase fPerm g)) ≤ ((n + 1 : Nat) : Int) * (2 ^ n : Int) :=
    (fourier_l1_bounded_forrelation_approx fPerm g (fun _ => false) _ hL1_perm).2.2
  refine ⟨hS, ?_⟩
  -- Lift `S^2 ≤ (n + 1)^2 * 2^{2n}` to `Φ^2 = (1/2)^{3n} * S^2 ≤ (n + 1)^2 * (1/2)^n` in `DyadicQ`
  have hS_sq : phaseSum (forrelationPhase fPerm g) * phaseSum (forrelationPhase fPerm g) ≤
      (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ (2 * n) : Nat) : Int) := by
    have hab := intAbs_le_iff.mp hS
    have hsq_le : phaseSum (forrelationPhase fPerm g) * phaseSum (forrelationPhase fPerm g) ≤
        (((n + 1 : Nat) : Int) * (2 ^ n : Int)) * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) := by
      have h1 : 0 ≤ (((n + 1 : Nat) : Int) * (2 ^ n : Int) - phaseSum (forrelationPhase fPerm g)) *
                    (phaseSum (forrelationPhase fPerm g) + ((n + 1 : Nat) : Int) * (2 ^ n : Int)) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : (((n + 1 : Nat) : Int) * (2 ^ n : Int) - phaseSum (forrelationPhase fPerm g)) *
                (phaseSum (forrelationPhase fPerm g) + ((n + 1 : Nat) : Int) * (2 ^ n : Int)) =
                (((n + 1 : Nat) : Int) * (2 ^ n : Int)) * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) -
                phaseSum (forrelationPhase fPerm g) * phaseSum (forrelationPhase fPerm g) := by poly_ring_r
      rw [h2] at h1; omega
    have h2pow : ((2 ^ n : Int) * (2 ^ n : Int)) = ((2 ^ (2 * n) : Nat) : Int) := by
      rw [← Int.pow_add]
      have h2 : n + n = 2 * n := by omega
      rw [h2]; norm_cast
    calc phaseSum (forrelationPhase fPerm g) * phaseSum (forrelationPhase fPerm g)
        ≤ (((n + 1 : Nat) : Int) * (2 ^ n : Int)) * (((n + 1 : Nat) : Int) * (2 ^ n : Int)) := hsq_le
      _ = (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ n : Int) * (2 ^ n : Int)) := by poly_ring_r
      _ = (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ (2 * n) : Nat) : Int) := by rw [h2pow]
  have h2pow_half : ∀ r : Nat, (intCast ((2 ^ r : Nat) : Int) : DyadicQ) * npow halfQ r = 1 := by
    intro r
    induction r with
    | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
          show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
            = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
                ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have hhalf_nonneg : ∀ r : Nat, le (0 : DyadicQ) (npow halfQ r) := by
    have hhalf_pos : (0 : DyadicQ) < halfQ := by
      have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
        show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
        rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
      have h2pos : (0 : DyadicQ) < intCast ((2 : Nat) : Int) := natCast_pos (by decide)
      rcases LinearOrderedCommRing.lt_trichotomy (0 : DyadicQ) halfQ with hlt | heq | hgt
      · exact hlt
      · exfalso; rw [← heq, mul_zero] at h2h
        have h01 : (0 : DyadicQ) < 1 := LinearOrderedCommRing.zero_lt_one
        rw [← h2h] at h01
        exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ) h01
      · exfalso
        have hp := LinearOrderedCommRing.mul_pos h2pos ((neg_pos_iff halfQ).mpr hgt)
        have hneg1 : (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) = -1 := by
          calc (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ)
              = -((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
            _ = -1 := by rw [h2h]
        rw [hneg1] at hp
        exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ)
          (LinearOrderedCommRing.lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hp))
    intro r
    induction r with
    | zero => exact Or.inl LinearOrderedCommRing.zero_lt_one
    | succ k ih =>
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        rw [hnp]; exact mul_nonneg ih (Or.inl hhalf_pos)
  have hint_le : ∀ a b : Int, a ≤ b → le (intCast a : DyadicQ) (intCast b : DyadicQ) := by
    intro a b hab
    rw [le_iff_sub_nonneg, ← intCast_sub]
    cases hba : b - a with
    | ofNat m =>
        cases m with
        | zero => exact le_refl 0
        | succ m => exact Or.inl (natCast_pos (Nat.succ_pos m))
    | negSucc m =>
        have hge : 0 ≤ b - a := Int.sub_nonneg.mpr hab
        rw [hba] at hge; cases hge
  have hPhi_sq : twoForrAmplitude fPerm g * twoForrAmplitude fPerm g =
      npow halfQ (3 * n) * intCast (phaseSum (forrelationPhase fPerm g) * phaseSum (forrelationPhase fPerm g)) := by
    unfold twoForrAmplitude
    rw [intCast_mul]
    calc (npow invSqrt2Q (3 * n) * intCast (phaseSum (forrelationPhase fPerm g))) *
         (npow invSqrt2Q (3 * n) * intCast (phaseSum (forrelationPhase fPerm g)))
        = (npow invSqrt2Q (3 * n) * npow invSqrt2Q (3 * n)) *
          (intCast (phaseSum (forrelationPhase fPerm g)) * intCast (phaseSum (forrelationPhase fPerm g))) := by poly_ring_r
      _ = npow halfQ (3 * n) *
          (intCast (phaseSum (forrelationPhase fPerm g)) * intCast (phaseSum (forrelationPhase fPerm g))) := by
        rw [invSqrt2Q_npow_sq]
  rw [hPhi_sq]
  have hmul := mul_le_mul_of_nonneg_left_ord (hhalf_nonneg (3 * n)) (hint_le _ _ hS_sq)
  have hrhs : npow halfQ (3 * n) *
      intCast ((((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((2 ^ (2 * n) : Nat) : Int)) =
      intCast (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * npow halfQ n := by
    rw [intCast_mul]
    have h3 : 3 * n = 2 * n + n := by omega
    rw [h3, npow_add]
    calc (npow halfQ (2 * n) * npow halfQ n) *
         (intCast (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * intCast ((2 ^ (2 * n) : Nat) : Int))
        = (intCast ((2 ^ (2 * n) : Nat) : Int) * npow halfQ (2 * n)) *
          (intCast (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * npow halfQ n) := by poly_ring_r
      _ = intCast (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * npow halfQ n := by
        rw [h2pow_half (2 * n), one_mul]
  rwa [hrhs] at hmul

/-- Weighted ROBP sum `∑_{y ∈ F_2^n} (-1)^{Q.eval y} ∏_{i=0}^{n-1} wt(i, y_i)` computed in
    `O(n w^2)` via a `w × w` weighted transition matrix product (works in ANY variable order!). -/
def robpWeightedLayerMat {n w : Nat} {R : Type} [CommRingOps R]
    (Q : ROBP n w) (wt : Fin n → Bool → R) (i : Fin n) : Mat w w R :=
  matAdd (matScale (wt i false) (Q.transMat i false))
         (matScale (wt i true) (Q.transMat i true))

def robpWeightedProd {R : Type} [CommRingOps R] :
    {n w : Nat} → ROBP n w → (Fin n → Bool → R) → Mat w w R
  | 0, w, _, _ => matId w
  | _ + 1, _, Q, wt =>
      matMul (robpWeightedProd Q.dropLast (fun j => wt j.castSucc))
             (robpWeightedLayerMat Q wt (Fin.last _))

theorem robpWeightedProd_entry {R : Type} [CommRingOps R] :
    {n w : Nat} → (Q : ROBP n w) → (wt : Fin n → Bool → R) → (s t : Fin w) →
    robpWeightedProd Q wt s t =
      cubeSum (fun y : Fin n → Bool =>
        if Q.runFrom s y = t then finProd (fun i => wt i (y i)) else 0)
  | 0, _, _, _, s, t => by
      simp only [robpWeightedProd, matId, cubeSum, ROBP.runFrom, finProd]
      rfl
  | n + 1, w, Q, wt, s, t => by
      simp only [robpWeightedProd, matMul]
      have hih : ∀ m : Fin w,
          robpWeightedProd Q.dropLast (fun j => wt j.castSucc) s m *
            robpWeightedLayerMat Q wt (Fin.last n) m t =
          cubeSum (fun y : Fin n → Bool =>
            (if Q.dropLast.runFrom s y = m then finProd (fun j => wt j.castSucc (y j)) else 0) *
              robpWeightedLayerMat Q wt (Fin.last n) m t) := by
        intro m
        rw [robpWeightedProd_entry Q.dropLast (fun j => wt j.castSucc) s m, ← cubeSum_mul_right]
      simp only [hih, ← cubeSum_finSum_comm]
      have hcollapse : ∀ y : Fin n → Bool,
          finSum (fun m : Fin w =>
            (if Q.dropLast.runFrom s y = m then finProd (fun j => wt j.castSucc (y j)) else 0) *
              robpWeightedLayerMat Q wt (Fin.last n) m t) =
          finProd (fun j => wt j.castSucc (y j)) *
            robpWeightedLayerMat Q wt (Fin.last n) (Q.dropLast.runFrom s y) t := by
        intro y
        rw [finSum_eq_single (Q.dropLast.runFrom s y) (fun m hm => by
          have hne : Q.dropLast.runFrom s y ≠ m := fun h => hm h.symm
          simp [hne, zero_mul])]
        simp
      simp only [hcollapse]
      simp only [cubeSum, ← cubeSum_add]
      congr 1; funext y
      unfold robpWeightedLayerMat matAdd matScale ROBP.transMat
      rw [Q.runFrom_bsnoc, Q.runFrom_bsnoc]
      have hfp : ∀ b : Bool,
          finProd (fun i : Fin (n + 1) => wt i (bsnoc y b i)) =
            finProd (fun j : Fin n => wt j.castSucc (y j)) * wt (Fin.last n) b := by
        intro b
        simp only [finProd, bsnoc_last]
        have hsub : (fun i : Fin n => wt i.castSucc (bsnoc y b i.castSucc)) =
            (fun j : Fin n => wt j.castSucc (y j)) := funext fun j => by rw [bsnoc_castSucc]
        rw [hsub]
      rw [hfp false, hfp true, left_distrib]
      have hterm : ∀ (p : Prop) [Decidable p] (a b : R),
          a * (b * (if p then (1 : R) else 0)) = if p then a * b else 0 := by
        intro p _ a b; by_cases hp : p <;> simp [hp, mul_one, mul_zero]
      rw [hterm, hterm]

theorem robpWeightedSum_eq_prod {R : Type} [CommRingOps R] {n w : Nat}
    (Q : ROBP n w) (wt : Fin n → Bool → R) :
    cubeSum (fun y : Fin n → Bool =>
        (phaseR (Q.eval y) : R) * finProd (fun i => wt i (y i))) =
      finSum (fun t : Fin w => robpWeightedProd Q wt Q.start t * phaseR (Q.accept t)) := by
  have h1 : ∀ t : Fin w,
      robpWeightedProd Q wt Q.start t * phaseR (Q.accept t) =
        cubeSum (fun y : Fin n → Bool =>
          if Q.run y = t then (phaseR (Q.eval y) : R) * finProd (fun i => wt i (y i)) else 0) := by
    intro t
    rw [robpWeightedProd_entry Q wt Q.start t, ← cubeSum_mul_right]
    congr 1; funext y
    by_cases hy : Q.run y = t
    · simp only [ROBP.run] at hy
      simp only [hy, ↓reduceIte, ROBP.eval, ROBP.run]
      exact mul_comm _ _
    · have hy' : Q.runFrom Q.start y ≠ t := hy
      simp [hy, hy', zero_mul]
  simp only [h1, ← cubeSum_finSum_comm]
  congr 1; funext y
  rw [finSum_eq_single (Q.run y) (fun t ht => by
    have hne : Q.run y ≠ t := fun h => ht h.symm
    simp [hne])]
  simp

/-- Exact `(n + 1)`-term rank-1 product decomposition of any width-2 ROBP's state sign:
    `width2Sign (P.run x) = ∑_{k=0}^{n} ∏_{j=0}^{n-1} width2Rank1Factor P k j (x j)`. -/
def width2Rank1Factor {n : Nat} (P : ROBP n 2) (k : Fin (n + 1)) (j : Fin n) (b : Bool) : Int :=
  if k.val = 0 then
    (if j.val = 0 then width2Sign P.start else 1) * width2CoeffD (P.step j b)
  else if j.val + 1 < k.val then 1
  else if j.val + 1 = k.val then width2CoeffC (P.step j b)
  else width2CoeffD (P.step j b)

theorem width2_robp_rank1_decomp :
    {n : Nat} → (P : ROBP n 2) → (x : Fin n → Bool) →
    width2Sign (P.run x) =
      finSum (fun k : Fin (n + 1) =>
        (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
          finProd (fun j : Fin n => width2Rank1Factor P k j (x j)))
  | 0, P, _ => by
      simp only [finSum, finProd, ROBP.run, ROBP.runFrom]
      change width2Sign P.start = 0 + (if (Fin.last 0).val = 0 ∧ 0 = 0 then width2Sign P.start else 1) * 1
      simp [Fin.last]
  | n + 1, P, x => by
      have hx : x = bsnoc (fun j : Fin n => x j.castSucc) (x (Fin.last n)) := (bsnoc_eta x).symm
      let x0 : Fin n → Bool := fun j => x j.castSucc
      let b : Bool := x (Fin.last n)
      have hrun : P.run x = P.step (Fin.last n) b (P.dropLast.run x0) := by
        conv => lhs; rw [hx]
        exact P.run_bsnoc x0 b
      rw [hrun, width2_affine_spec (P.step (Fin.last n) b) (P.dropLast.run x0),
          width2_robp_rank1_decomp P.dropLast x0]
      have hlast : (if (Fin.last (n + 1)).val = 0 ∧ n + 1 = 0 then width2Sign P.start else 1) *
          finProd (fun j : Fin (n + 1) => width2Rank1Factor P (Fin.last (n + 1)) j (x j)) =
          width2CoeffC (P.step (Fin.last n) b) := by
        have hnz : ¬ ((Fin.last (n + 1)).val = 0 ∧ n + 1 = 0) := by simp
        simp only [hnz, ↓reduceIte, Int.one_mul, finProd]
        have hpref : finProd (fun j : Fin n => width2Rank1Factor P (Fin.last (n + 1)) j.castSucc (x j.castSucc)) = 1 := by
          have hall : ∀ (m : Nat) (f : Fin m → Int), (∀ j, f j = 1) → finProd f = 1 := by
            intro m f hf; induction m with
            | zero => rfl
            | succ m ih =>
                simp only [finProd]
                rw [hf (Fin.last m), ih (fun j => f j.castSucc) (fun j => hf j.castSucc), Int.mul_one]
          apply hall; intro j
          unfold width2Rank1Factor
          have h1 : (Fin.last (n + 1)).val ≠ 0 := by simp
          have h2 : j.castSucc.val + 1 < (Fin.last (n + 1)).val := by simp [Fin.val_last]
          simp only [h1, h2, ↓reduceIte]
        have hfl : width2Rank1Factor P (Fin.last (n + 1)) (Fin.last n) (x (Fin.last n)) =
            width2CoeffC (P.step (Fin.last n) b) := by
          unfold width2Rank1Factor
          simp [b]
        rw [hpref, hfl, Int.one_mul]
      conv => rhs; unfold finSum; dsimp only
      rw [hlast, Int.add_comm]
      congr 1
      rw [← finSum_mul_left]
      apply finSum_congr; intro k
      have hnz : ¬ (k.castSucc.val = 0 ∧ n + 1 = 0) := by omega
      simp only [hnz, ↓reduceIte, Int.one_mul, finProd]
      have hfl : width2Rank1Factor P k.castSucc (Fin.last n) (x (Fin.last n)) =
          (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) * width2CoeffD (P.step (Fin.last n) b) := by
        unfold width2Rank1Factor
        by_cases hk0 : k.val = 0
        · simp only [Fin.val_castSucc, hk0, ↓reduceIte, Fin.val_last]
          by_cases hn0 : n = 0
          · subst hn0; simp [b]
          · simp [hn0, b]
        · have hk0' : k.castSucc.val ≠ 0 := by simp [hk0]
          have h1 : ¬ ((Fin.last n).val + 1 < k.castSucc.val) := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          have h2 : ¬ ((Fin.last n).val + 1 = k.castSucc.val) := by
            simp only [Fin.val_last, Fin.val_castSucc]; omega
          simp only [hk0', h1, h2, hk0, false_and, ↓reduceIte, Int.one_mul, b]
      have hpref : (fun j : Fin n => width2Rank1Factor P k.castSucc j.castSucc (x j.castSucc)) =
          (fun j : Fin n => width2Rank1Factor P.dropLast k j (x0 j)) := by
        funext j
        unfold width2Rank1Factor ROBP.dropLast x0
        rfl
      have hstart : P.dropLast.start = P.start := rfl
      rw [hfl, hpref, hstart]
      poly_ring_r

/-- Factor-level Walsh transform of a single rank-1 product factor `f : Bool → Int`:
    `∑_{x ∈ Bool} f(x) (-1)^{x · y} = f(false) + (-1)^y f(true)`. -/
def factorWalsh (f : Bool → Int) (y : Bool) : Int :=
  f false + bsign y * f true

private theorem cubeSum_finProd_walsh :
    {n : Nat} → (fac : Fin n → Bool → Int) → (y : Fin n → Bool) →
    cubeSum (fun x : Fin n → Bool => finProd (fun j => fac j (x j)) * bsign (bitVecDot x y)) =
      finProd (fun j => factorWalsh (fac j) (y j))
  | 0, _, y => by
      simp only [cubeSum, finProd]
      have hdot : bitVecDot (fun k : Fin 0 => k.elim0) y = false := rfl
      rw [hdot]; rfl
  | n + 1, fac, y => by
      simp only [cubeSum, finProd]
      have hy : y = bsnoc (fun j : Fin n => y j.castSucc) (y (Fin.last n)) := (bsnoc_eta y).symm
      let y0 : Fin n → Bool := fun j => y j.castSucc
      let b : Bool := y (Fin.last n)
      have hsplit : ∀ a : Bool,
          cubeSum (fun x : Fin n → Bool =>
            (finProd (fun i : Fin n => fac i.castSucc (bsnoc x a i.castSucc)) *
              fac (Fin.last n) (bsnoc x a (Fin.last n))) *
            bsign (bitVecDot (bsnoc x a) y)) =
          cubeSum (fun x : Fin n → Bool =>
            finProd (fun i : Fin n => fac i.castSucc (x i)) * bsign (bitVecDot x y0)) *
            (fac (Fin.last n) a * bsign (a && b)) := by
        intro a
        rw [← cubeSum_mul_right]
        congr 1; funext x
        have hfp : (fun i : Fin n => fac i.castSucc (bsnoc x a i.castSucc)) =
            (fun i : Fin n => fac i.castSucc (x i)) := funext fun i => by rw [bsnoc_castSucc]
        have hdot : bitVecDot (bsnoc x a) y = xor (bitVecDot x y0) (a && b) := by
          conv => lhs; rw [hy]
          exact bitVecDot_bsnoc x y0 a b
        rw [hfp, bsnoc_last, hdot, bsign_xor]
        poly_ring_r
      rw [hsplit false, hsplit true, cubeSum_finProd_walsh (fun i => fac i.castSucc) y0]
      simp only [Bool.false_and, Bool.true_and, bsign, factorWalsh, b]
      have hbf : (if false = true then (-1 : Int) else 1) = 1 := rfl
      rw [hbf]
      poly_ring_r

private theorem finProd_bijection {R : Type} [CommRingOps R] {n : Nat}
    (π π_inv : Fin n → Fin n) (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i)
    (f : Fin n → R) :
    finProd (fun i => f (π i)) = finProd f := by
  -- Prove via inserting one element at a time using a Fin-predicate product over `m ≤ n`
  -- Wait: simpler! Over `Fin n`, `finProd f = finProd_filter`? Even cleaner: swap induction on `n`!
  induction n with
  | zero => rfl
  | succ n ih =>
      -- Consider `p := π (Fin.last n)` and `q := π_inv (Fin.last n)`.
      -- Define a bijection `σ : Fin n → Fin n` on the first `n` elements by routing `q` to `p`!
      by_cases hlast : π (Fin.last n) = Fin.last n
      · have hlast_inv : π_inv (Fin.last n) = Fin.last n := by
          calc π_inv (Fin.last n) = π_inv (π (Fin.last n)) := by rw [hlast]
            _ = Fin.last n := hL (Fin.last n)
        let σ : Fin n → Fin n := fun i =>
          ⟨(π i.castSucc).val, by
            have hne : π i.castSucc ≠ Fin.last n := fun heq => by
              have h1 := congrArg π_inv heq
              rw [hL, hlast_inv] at h1
              exact Fin.castSucc_ne_last i h1
            have hv := (π i.castSucc).isLt
            have hnv : (π i.castSucc).val ≠ n := fun hv' => hne (Fin.ext hv')
            omega⟩
        let σ_inv : Fin n → Fin n := fun j =>
          ⟨(π_inv j.castSucc).val, by
            have hne : π_inv j.castSucc ≠ Fin.last n := fun heq => by
              have h1 := congrArg π heq
              rw [hR, hlast] at h1
              exact Fin.castSucc_ne_last j h1
            have hv := (π_inv j.castSucc).isLt
            have hnv : (π_inv j.castSucc).val ≠ n := fun hv' => hne (Fin.ext hv')
            omega⟩
        have hσL : ∀ i, σ_inv (σ i) = i := by
          intro i; ext; dsimp [σ, σ_inv]
          rw [hL]; rfl
        have hσR : ∀ j, σ (σ_inv j) = j := by
          intro j; ext; dsimp [σ, σ_inv]
          rw [hR]; rfl
        simp only [finProd, hlast]
        congr 1
        have heq : (fun i : Fin n => f (π i.castSucc)) = (fun i : Fin n => f (σ i).castSucc) := by
          funext i; congr 1
        rw [heq]
        exact ih σ σ_inv hσL hσR (fun j => f j.castSucc)
      · -- Compose with transposition swapping `p := π (Fin.last n)` and `Fin.last n`!
        let p := π (Fin.last n)
        let swap : Fin (n + 1) → Fin (n + 1) := fun k =>
          if k = p then Fin.last n else if k = Fin.last n then p else k
        have hswap_inv : ∀ k, swap (swap k) = k := by
          intro k; unfold swap
          by_cases h1 : k = p
          · subst h1; simp
          · by_cases h2 : k = Fin.last n
            · subst h2; simp [h1]
            · simp [h1, h2]
        have hprod_swap : ∀ (g : Fin (n + 1) → R), finProd (fun i => g (swap i)) = finProd g := by
          intro g
          have hp_lt : p.val < n := by
            have hv := p.isLt; have hnv : p.val ≠ n := fun hv' => hlast (Fin.ext hv'); omega
          let p0 : Fin n := ⟨p.val, hp_lt⟩
          have hp0_cs : p0.castSucc = p := by ext; rfl
          have hfactor : ∀ (m : Nat) (idx : Fin m) (h1 h2 : Fin m → R),
              (∀ j, j ≠ idx → h1 j = h2 j) →
              finProd h1 * h2 idx = finProd h2 * h1 idx := by
            intro m idx h1 h2 hdiff
            induction m with
            | zero => exact idx.elim0
            | succ m ihm =>
                revert hdiff
                refine Fin.lastCases (fun hdiff => ?_) (fun j hdiff => ?_) idx
                · simp only [finProd]
                  have hpre : (fun i : Fin m => h1 i.castSucc) = (fun i : Fin m => h2 i.castSucc) :=
                    funext fun i => hdiff i.castSucc (Fin.castSucc_ne_last i)
                  rw [hpre]; poly_ring_r
                · simp only [finProd]
                  have hfl : h1 (Fin.last m) = h2 (Fin.last m) := hdiff (Fin.last m) (Fin.castSucc_ne_last j).symm
                  rw [hfl]
                  have hrec := ihm j (fun i => h1 i.castSucc) (fun i => h2 i.castSucc)
                    (fun i hi => hdiff i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))
                  calc (finProd (fun i => h1 i.castSucc) * h2 (Fin.last m)) * h2 j.castSucc
                      = (finProd (fun i => h1 i.castSucc) * h2 j.castSucc) * h2 (Fin.last m) := by poly_ring_r
                    _ = (finProd (fun i => h2 i.castSucc) * h1 j.castSucc) * h2 (Fin.last m) := by rw [hrec]
                    _ = (finProd (fun i => h2 i.castSucc) * h2 (Fin.last m)) * h1 j.castSucc := by poly_ring_r
          simp only [finProd]
          have hswap_last : swap (Fin.last n) = p := by unfold swap; simp
          rw [hswap_last]
          have hswap_p : swap p = Fin.last n := by unfold swap; simp
          have hdiff : ∀ j : Fin n, j ≠ p0 → g (swap j.castSucc) = g j.castSucc := by
            intro j hj
            unfold swap
            have h1 : j.castSucc ≠ p := fun h => hj (by rw [← hp0_cs] at h; exact Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
            simp [h1, h2]
          have hf := hfactor n p0 (fun j => g (swap j.castSucc)) (fun j => g j.castSucc) hdiff
          rw [hp0_cs, hswap_p] at hf
          exact hf
        let π' : Fin (n + 1) → Fin (n + 1) := fun i => swap (π i)
        let π'_inv : Fin (n + 1) → Fin (n + 1) := fun j => π_inv (swap j)
        have hπ'L : ∀ i, π'_inv (π' i) = i := fun i => by dsimp [π', π'_inv]; rw [hswap_inv, hL]
        have hπ'R : ∀ j, π' (π'_inv j) = j := fun j => by dsimp [π', π'_inv]; rw [hR, hswap_inv]
        have hπ'last : π' (Fin.last n) = Fin.last n := by dsimp [π', swap, p]; simp
        have hπ'last_inv : π'_inv (Fin.last n) = Fin.last n := by
          calc π'_inv (Fin.last n) = π'_inv (π' (Fin.last n)) := by rw [hπ'last]
            _ = Fin.last n := hπ'L (Fin.last n)
        let σ : Fin n → Fin n := fun i =>
          ⟨(π' i.castSucc).val, by
            have hne : π' i.castSucc ≠ Fin.last n := fun heq => by
              have h1 := congrArg π'_inv heq; rw [hπ'L, hπ'last_inv] at h1; exact Fin.castSucc_ne_last i h1
            have hv := (π' i.castSucc).isLt
            have hnv : (π' i.castSucc).val ≠ n := fun hv' => hne (Fin.ext hv'); omega⟩
        let σ_inv : Fin n → Fin n := fun j =>
          ⟨(π'_inv j.castSucc).val, by
            have hne : π'_inv j.castSucc ≠ Fin.last n := fun heq => by
              have h1 := congrArg π' heq; rw [hπ'R, hπ'last] at h1; exact Fin.castSucc_ne_last j h1
            have hv := (π'_inv j.castSucc).isLt
            have hnv : (π'_inv j.castSucc).val ≠ n := fun hv' => hne (Fin.ext hv'); omega⟩
        have hσL : ∀ i, σ_inv (σ i) = i := by
          intro i; ext; dsimp [σ, σ_inv]; rw [hπ'L]; rfl
        have hσR : ∀ j, σ (σ_inv j) = j := by
          intro j; ext; dsimp [σ, σ_inv]; rw [hπ'R]; rfl
        have hrew : (fun i => f (π i)) = (fun i => (fun j => f (swap j)) (π' i)) := by
          funext i; dsimp [π']; rw [hswap_inv]
        rw [hrew, ← hprod_swap f]
        simp only [finProd, hπ'last]
        congr 1
        have heq : (fun i : Fin n => f (swap (π' i.castSucc))) =
            (fun i : Fin n => f (swap (σ i).castSucc)) := by
          funext i; congr 1
        rw [heq]
        exact ih σ σ_inv hσL hσR (fun j => f (swap j.castSucc))

/-- **Exact Width-2 vs. Arbitrarily Permuted Width-`w` ROBP `O(n^2 w^2)` Collapse
    (`width2_vs_permuted_robp_exact_eval`)**:
    for ANY width-2 ROBP `P : ROBP n 2` whose output is `width2Sign ∘ P.run` (i.e., `P.accept = (· = 1)`),
    ANY width-`w` ROBP `Q : ROBP n w`, and ANY wire permutation `π : Fin n ≃ Fin n`,
    the exact integer `2`-Forrelation sum `S(P.eval, Q.eval ∘ π)` equals the `(n + 1)`-term sum of
    `w × w` weighted ROBP transfer-matrix products — in deterministic logspace `L` for constant `w`
    and `GapL` for `w = poly(n)`, completely independent of permutation cutwidth! -/
theorem width2_vs_permuted_robp_exact_eval {n w : Nat}
    (P : ROBP n 2) (hacc : ∀ s : Fin 2, bsign (P.accept s) = width2Sign s)
    (Q : ROBP n w) (π π_inv : Fin n → Fin n)
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i) :
    phaseSum (forrelationPhase P.eval (fun y => Q.eval (fun i => y (π i)))) =
      finSum (fun k : Fin (n + 1) =>
        (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
        finSum (fun t : Fin w =>
          robpWeightedProd (R := Int) Q
            (fun i b => factorWalsh (width2Rank1Factor P k (π i)) b)
            Q.start t * bsign (Q.accept t))) := by
  let gPerm : (Fin n → Bool) → Bool := fun y => Q.eval (fun i => y (π i))
  rw [forrelation_eq_walsh_dot P.eval gPerm]
  have hwalsh : ∀ y : Fin n → Bool,
      boolWalshInt P.eval y =
        finSum (fun k : Fin (n + 1) =>
          (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
          finProd (fun j : Fin n => factorWalsh (width2Rank1Factor P k j) (y j))) := by
    intro y
    rw [boolWalshInt_eq_walshIntFn]
    unfold walshIntFn ROBP.eval
    have h1 : (fun x : Fin n → Bool => bsign (P.accept (P.run x)) * bsign (bitVecDot x y)) =
        (fun x => finSum (fun k : Fin (n + 1) =>
          ((if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
            finProd (fun j : Fin n => width2Rank1Factor P k j (x j))) * bsign (bitVecDot x y))) := by
      funext x
      rw [hacc, width2_robp_rank1_decomp P x, finSum_mul_right]
    rw [h1, cubeSum_finSum_comm]
    apply finSum_congr; intro k
    have hmul : (fun x : Fin n → Bool =>
        ((if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
          finProd (fun j : Fin n => width2Rank1Factor P k j (x j))) * bsign (bitVecDot x y)) =
        (fun x => (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
          (finProd (fun j : Fin n => width2Rank1Factor P k j (x j)) * bsign (bitVecDot x y))) := by
      funext x; poly_ring_r
    rw [hmul, cubeSum_mul_left, cubeSum_finProd_walsh]
  simp only [hwalsh, ← finSum_mul_right, cubeSum_finSum_comm]
  apply finSum_congr; intro k
  have hmul : (fun y : Fin n → Bool =>
      ((if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
        finProd (fun j : Fin n => factorWalsh (width2Rank1Factor P k j) (y j))) * bsign (gPerm y)) =
      (fun y => (if k.val = 0 ∧ n = 0 then width2Sign P.start else 1) *
        (bsign (gPerm y) * finProd (fun j : Fin n => factorWalsh (width2Rank1Factor P k j) (y j)))) := by
    funext y; poly_ring_r
  rw [hmul, cubeSum_mul_left]
  congr 1
  -- Reindex `y' = y ∘ π` via `cubeSum_bijection` and permute `finProd` via `finProd_bijection`!
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun y i => y (π i)
  let ρ : (Fin n → Bool) → (Fin n → Bool) := fun y i => y (π_inv i)
  have hσL : ∀ y, ρ (σ y) = y := fun y => funext fun i => by dsimp [σ, ρ]; rw [hR i]
  have hσR : ∀ y, σ (ρ y) = y := fun y => funext fun i => by dsimp [σ, ρ]; rw [hL i]
  rw [← cubeSum_bijection ρ σ hσR hσL]
  have hrew : (fun y' : Fin n → Bool =>
      bsign (gPerm (ρ y')) * finProd (fun j : Fin n => factorWalsh (width2Rank1Factor P k j) (ρ y' j))) =
      (fun y' : Fin n → Bool =>
      (phaseR (Q.eval y') : Int) * finProd (fun i : Fin n => factorWalsh (width2Rank1Factor P k (π i)) (y' i))) := by
    funext y'
    have hQ : gPerm (ρ y') = Q.eval y' := by
      unfold gPerm; congr 1; exact hσR y'
    have hphase : bsign (Q.eval y') = (phaseR (Q.eval y') : Int) := by cases Q.eval y' <;> rfl
    rw [hQ, hphase]
    congr 1
    rw [← finProd_bijection π π_inv hL hR (fun j => factorWalsh (width2Rank1Factor P k j) (ρ y' j))]
    congr 1; funext i
    dsimp [ρ]; rw [hL i]
  rw [hrew, robpWeightedSum_eq_prod (R := Int) Q (fun i b => factorWalsh (width2Rank1Factor P k (π i)) b)]
  apply finSum_congr; intro t
  have hp : (phaseR (Q.accept t) : Int) = bsign (Q.accept t) := by cases Q.accept t <;> rfl
  rw [hp]

/-! ### Section 4: Part 2A — Width-4 Block ROBP Architecture, Fixed Bent Matching, & Myhill–Nerode Bounds -/

/-- State encoding `(par : Bool, acc : Bool) ↔ Fin 4` for disjoint-block width-4 ROBPs. -/
def state4 (par acc : Bool) : Fin 4 :=
  ⟨(if par then 2 else 0) + (if acc then 1 else 0), by cases par <;> cases acc <;> decide⟩

def state4Par (s : Fin 4) : Bool := decide (2 ≤ s.val)
def state4Acc (s : Fin 4) : Bool := decide (s.val % 2 = 1)

theorem state4Par_state4 (p a : Bool) : state4Par (state4 p a) = p := by
  cases p <;> cases a <;> rfl

theorem state4Acc_state4 (p a : Bool) : state4Acc (state4 p a) = a := by
  cases p <;> cases a <;> rfl

/-- Elementary width-4 running-parity ROBP layer transitions. -/
def step4XorBit (b : Bool) (s : Fin 4) : Fin 4 :=
  state4 (xor (state4Par s) b) false

def step4LoadAcc (b : Bool) (s : Fin 4) : Fin 4 :=
  state4 (state4Par s) b

def step4AndAcc (b : Bool) (s : Fin 4) : Fin 4 :=
  state4 (state4Par s) (state4Acc s && b)

def step4XorAccAnd (b : Bool) (s : Fin 4) : Fin 4 :=
  state4 (xor (state4Par s) (state4Acc s && b)) false

def step4XorAccKeep (b : Bool) (s : Fin 4) : Fin 4 :=
  state4 (xor (state4Par s) (state4Acc s && b)) (state4Acc s)

/-- Concatenate two ROBPs of identical width `w` in series (`n1 + n2` layers). -/
def ROBP.append {n1 n2 w : Nat} (P1 : ROBP n1 w) (P2 : ROBP n2 w) : ROBP (n1 + n2) w where
  start := P1.start
  step := fun i => if h : i.val < n1 then P1.step ⟨i.val, h⟩ else P2.step ⟨i.val - n1, by omega⟩
  accept := P2.accept

private theorem ROBP.runFrom_step_congr :
    {n w : Nat} → {P Q : ROBP n w} →
    (∀ i b s, P.step i b s = Q.step i b s) → (st : Fin w) → (x : Fin n → Bool) →
    P.runFrom st x = Q.runFrom st x
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, P, Q, hstep, st, x => by
      simp only [ROBP.runFrom]
      rw [hstep, ROBP.runFrom_step_congr (P := P.dropLast) (Q := Q.dropLast)
        (fun i b s => hstep i.castSucc b s)]

theorem ROBP.runFrom_append {n1 n2 w : Nat} (P1 : ROBP n1 w) (P2 : ROBP n2 w)
    (st : Fin w) (x : Fin n1 → Bool) (y : Fin n2 → Bool) :
    (P1.append P2).runFrom st (appendVec x y) = P2.runFrom (P1.runFrom st x) y := by
  rw [ROBP.runFrom_appendVec]
  have h1 : (P1.append P2).takePrefix.runFrom st x = P1.runFrom st x := by
    apply ROBP.runFrom_step_congr
    intro i b s; unfold ROBP.takePrefix ROBP.append Fin.castAdd; simp [i.isLt]
  have h2 : ∀ st', (P1.append P2).dropPrefix.runFrom st' y = P2.runFrom st' y := by
    intro st'; apply ROBP.runFrom_step_congr
    intro j b s; unfold ROBP.dropPrefix ROBP.append Fin.natAdd
    have hnot : ¬ (n1 + j.val < n1) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; ext; dsimp only; omega
  rw [h1, h2]

/-- Single-bit linear parity block `a` (width 4). -/
def linBlockROBP : ROBP 1 4 where
  start := state4 false false
  step := fun _ => step4XorBit
  accept := state4Par

/-- 2-bit quadratic AND block `a && b` (width 4). -/
def quadBlockROBP : ROBP 2 4 where
  start := state4 false false
  step := fun i => if i.val = 0 then step4LoadAcc else step4XorAccAnd
  accept := state4Par

/-- 3-bit cubic AND block `a && b && c` (width 4). -/
def cubBlockROBP : ROBP 3 4 where
  start := state4 false false
  step := fun i =>
    if i.val = 0 then step4LoadAcc
    else if i.val = 1 then step4AndAcc
    else step4XorAccAnd
  accept := state4Par

/-- 3-bit ring-hub block `u && (t ⊕ s)` (width 4). -/
def hubBlockROBP : ROBP 3 4 where
  start := state4 false false
  step := fun i =>
    if i.val = 0 then step4LoadAcc
    else if i.val = 1 then step4XorAccKeep
    else step4XorAccAnd
  accept := state4Par

theorem linBlockROBP_runFrom (p : Bool) (x : Fin 1 → Bool) :
    linBlockROBP.runFrom (state4 p false) x = state4 (xor p (x ⟨0, by decide⟩)) false := by
  simp only [ROBP.runFrom, linBlockROBP, step4XorBit, state4Par_state4]
  rfl

theorem quadBlockROBP_runFrom (p : Bool) (x : Fin 2 → Bool) :
    quadBlockROBP.runFrom (state4 p false) x =
      state4 (xor p (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) false := by
  simp only [ROBP.runFrom, ROBP.dropLast, quadBlockROBP, Fin.val_last, Fin.val_castSucc]
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, step4LoadAcc, step4XorAccAnd,
    state4Par_state4, state4Acc_state4]
  rfl

theorem cubBlockROBP_runFrom (p : Bool) (x : Fin 3 → Bool) :
    cubBlockROBP.runFrom (state4 p false) x =
      state4 (xor p ((x ⟨0, by decide⟩ && x ⟨1, by decide⟩) && x ⟨2, by decide⟩)) false := by
  simp only [ROBP.runFrom, ROBP.dropLast, cubBlockROBP, Fin.val_last, Fin.val_castSucc]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (1 : Nat) ≠ 0 by decide, ↓reduceIte, step4LoadAcc, step4AndAcc, step4XorAccAnd,
    state4Par_state4, state4Acc_state4]
  rfl

theorem hubBlockROBP_runFrom (p : Bool) (x : Fin 3 → Bool) :
    hubBlockROBP.runFrom (state4 p false) x =
      state4 (xor p (x ⟨0, by decide⟩ && xor (x ⟨1, by decide⟩) (x ⟨2, by decide⟩))) false := by
  simp only [ROBP.runFrom, ROBP.dropLast, hubBlockROBP, Fin.val_last, Fin.val_castSucc]
  simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
    show (1 : Nat) ≠ 0 by decide, ↓reduceIte, step4LoadAcc, step4XorAccKeep, step4XorAccAnd,
    state4Par_state4, state4Acc_state4]
  have h0 : ((Fin.last 0).castSucc.castSucc : Fin 3) = ⟨0, by decide⟩ := rfl
  have h1 : ((Fin.last 1).castSucc : Fin 3) = ⟨1, by decide⟩ := rfl
  have h2 : (Fin.last 2 : Fin 3) = ⟨2, by decide⟩ := rfl
  rw [h0, h1, h2]
  cases p <;> cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl

/-- Fixed universal quadratic bent matching `b_m(y) = ⨁_{ℓ=0}^{m-1} y_{2ℓ} ∧ y_{2ℓ+1}` on `2m` bits. -/
def bentMatching : (m : Nat) → (Fin (2 * m) → Bool) → Bool
  | 0, _ => false
  | m + 1, y =>
      xor (bentMatching m (fun j : Fin (2 * m) => y ⟨j.val, by omega⟩))
          (y ⟨2 * m, by omega⟩ && y ⟨2 * m + 1, by omega⟩)

/-- Explicit width-4 ROBP computing `bentMatching m` on `2 * m` bits. -/
def bentMatchingROBP : (m : Nat) → ROBP (2 * m) 4
  | 0 => { start := state4 false false, step := fun i => i.elim0, accept := state4Par }
  | m + 1 => (bentMatchingROBP m).append quadBlockROBP

theorem bentMatchingROBP_runFrom :
    (m : Nat) → (p : Bool) → (y : Fin (2 * m) → Bool) →
    (bentMatchingROBP m).runFrom (state4 p false) y = state4 (xor p (bentMatching m y)) false
  | 0, p, _ => by
      simp only [bentMatching, ROBP.runFrom, Bool.xor_false]
  | m + 1, p, y => by
      let yL : Fin (2 * m) → Bool := fun j => y ⟨j.val, by omega⟩
      let yR : Fin 2 → Bool := fun j => y ⟨2 * m + j.val, by omega⟩
      have happ : y = appendVec yL yR := by
        funext k; unfold appendVec yL yR
        by_cases hk : k.val < 2 * m
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      conv => lhs; rw [happ]
      unfold bentMatchingROBP
      rw [ROBP.runFrom_append, bentMatchingROBP_runFrom m p yL, quadBlockROBP_runFrom]
      simp only [bentMatching, yL, yR]
      cases p <;> cases bentMatching m (fun j : Fin (2 * m) => y ⟨j.val, by omega⟩) <;>
        cases y ⟨2 * m, by omega⟩ <;> cases y ⟨2 * m + 1, by omega⟩ <;> rfl

/-- Exact certification: `(bentMatchingROBP m).eval = bentMatching m` (width 4 for all `m`). -/
theorem bentMatchingROBP_eval (m : Nat) (y : Fin (2 * m) → Bool) :
    (bentMatchingROBP m).eval y = bentMatching m y := by
  unfold ROBP.eval ROBP.run
  have hstart : ∀ k, (bentMatchingROBP k).start = state4 false false := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact ih
  have hacc : (bentMatchingROBP m).accept = state4Par := by
    cases m <;> rfl
  rw [hstart m, hacc, bentMatchingROBP_runFrom m false y, state4Par_state4, Bool.false_xor]

/-- **Universal 2-Bit Self-Dual Bent Walsh Identity (`bentMatching_walsh_sum`)**:
    `∑_{y ∈ F_2^{2m}} (-1)^{x · y ⊕ b_m(y)} = 2^m · (-1)^{b_m(x)}`. -/
theorem bentMatching_walsh_sum :
    (m : Nat) → (x : Fin (2 * m) → Bool) →
    cubeSum (fun y : Fin (2 * m) → Bool => bsign (xor (bitVecDot x y) (bentMatching m y))) =
      (2 ^ m : Int) * bsign (bentMatching m x)
  | 0, x => by
      simp only [cubeSum, bentMatching, Int.pow_zero, Int.one_mul]
      have hdot : bitVecDot x (fun k : Fin 0 => k.elim0) = false := rfl
      rw [hdot]; rfl
  | m + 1, x => by
      -- Peel off the last two coordinates `2m` and `2m + 1` via two `bsnoc`s!
      let x0 : Fin (2 * m) → Bool := fun j => x ⟨j.val, by omega⟩
      let a0 : Bool := x ⟨2 * m, by omega⟩
      let a1 : Bool := x ⟨2 * m + 1, by omega⟩
      have hx : x = bsnoc (bsnoc x0 a0) a1 := by
        funext k; unfold bsnoc x0 a0 a1
        by_cases h1 : k.val < 2 * m + 1
        · by_cases h2 : k.val < 2 * m
          · simp [h1, h2]
          · have heq : k.val = 2 * m := by omega
            simp only [h1, h2, ↓reduceDIte]
            congr 1; ext; exact heq
        · have heq : k.val = 2 * m + 1 := by have := k.isLt; omega
          simp only [h1, ↓reduceDIte]
          congr 1; ext; exact heq
      have hstep : ∀ (y : Fin (2 * m) → Bool) (b0 b1 : Bool),
          bsign (xor (bitVecDot x (bsnoc (bsnoc y b0) b1)) (bentMatching (m + 1) (bsnoc (bsnoc y b0) b1))) =
            bsign (xor (bitVecDot x0 y) (bentMatching m y)) *
            bsign (xor (xor (a0 && b0) (a1 && b1)) (b0 && b1)) := by
        intro y b0 b1
        have hdot : bitVecDot x (bsnoc (bsnoc y b0) b1) =
            xor (xor (bitVecDot x0 y) (a0 && b0)) (a1 && b1) := by
          conv => lhs; rw [hx]
          rw [bitVecDot_bsnoc, bitVecDot_bsnoc]
        have hb : bentMatching (m + 1) (bsnoc (bsnoc y b0) b1) =
            xor (bentMatching m y) (b0 && b1) := by
          simp only [bentMatching]
          have hy : (fun j : Fin (2 * m) => bsnoc (bsnoc y b0) b1 ⟨j.val, by omega⟩) = y := by
            funext j; unfold bsnoc
            have h1 : j.val < 2 * m + 1 := by omega
            have h2 : j.val < 2 * m := j.isLt
            simp [h1, h2]
          have hb0 : bsnoc (bsnoc y b0) b1 ⟨2 * m, by omega⟩ = b0 := by
            unfold bsnoc; simp
          have hb1 : bsnoc (bsnoc y b0) b1 ⟨2 * m + 1, by omega⟩ = b1 := by
            unfold bsnoc; simp
          rw [hy, hb0, hb1]
        rw [hdot, hb]
        cases bitVecDot x0 y <;> cases bentMatching m y <;>
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
      have h2bit :
          bsign (xor (xor (a0 && false) (a1 && false)) (false && false)) +
          bsign (xor (xor (a0 && true) (a1 && false)) (true && false)) +
          (bsign (xor (xor (a0 && false) (a1 && true)) (false && true)) +
           bsign (xor (xor (a0 && true) (a1 && true)) (true && true))) =
          2 * bsign (a0 && a1) := by
        cases a0 <;> cases a1 <;> rfl
      show cubeSum (fun y : Fin (2 * m + 2) → Bool =>
            bsign (xor (bitVecDot x y) (bentMatching (m + 1) y))) = _
      simp only [cubeSum]
      simp only [hstep, cubeSum_mul_right, bentMatching_walsh_sum m x0]
      have hfactor :
          (2 ^ m : Int) * bsign (bentMatching m x0) * bsign (xor (xor (a0 && false) (a1 && false)) (false && false)) +
          (2 ^ m : Int) * bsign (bentMatching m x0) * bsign (xor (xor (a0 && true) (a1 && false)) (true && false)) +
          ((2 ^ m : Int) * bsign (bentMatching m x0) * bsign (xor (xor (a0 && false) (a1 && true)) (false && true)) +
           (2 ^ m : Int) * bsign (bentMatching m x0) * bsign (xor (xor (a0 && true) (a1 && true)) (true && true))) =
          ((2 ^ m : Int) * bsign (bentMatching m x0)) *
          (bsign (xor (xor (a0 && false) (a1 && false)) (false && false)) +
           bsign (xor (xor (a0 && true) (a1 && false)) (true && false)) +
           (bsign (xor (xor (a0 && false) (a1 && true)) (false && true)) +
            bsign (xor (xor (a0 && true) (a1 && true)) (true && true)))) := by poly_ring_r
      rw [hfactor, h2bit]
      simp only [bentMatching, bsign_xor, Int.pow_succ]
      dsimp only [x0, a0, a1]
      poly_ring_r

/-- **Exact Permuted-Bent `y`-Summation Theorem (`forrelation_with_permuted_bent`)**:
    for ANY bijection `π : Fin (2 * m) ≃ Fin (2 * m)` and ANY Boolean function `f`:
    `S(f, b_m ∘ π) = 2^m · ∑_{x ∈ F_2^{2m}} (-1)^{f(x) ⊕ b_m(x ∘ π)}`. -/
theorem forrelation_with_permuted_bent {m : Nat}
    (π π_inv : Fin (2 * m) → Fin (2 * m))
    (hL : ∀ i, π_inv (π i) = i) (hR : ∀ i, π (π_inv i) = i)
    (f : (Fin (2 * m) → Bool) → Bool) :
    phaseSum (forrelationPhase f (fun y => bentMatching m (fun k => y (π k)))) =
      (2 ^ m : Int) * phaseSum (fun x => xor (f x) (bentMatching m (fun k => x (π k)))) := by
  unfold phaseSum forrelationPhase
  rw [cubeSum_appendVec (fun x y => bsign (xor (xor (f x) (bitVecDot x y)) (bentMatching m (fun k => y (π k)))))]
  have hinner : ∀ x : Fin (2 * m) → Bool,
      cubeSum (fun y : Fin (2 * m) → Bool =>
        bsign (xor (xor (f x) (bitVecDot x y)) (bentMatching m (fun k => y (π k))))) =
      (2 ^ m : Int) * bsign (xor (f x) (bentMatching m (fun k => x (π k)))) := by
    intro x
    let σ : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) := fun y k => y (π k)
    let ρ : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) := fun y k => y (π_inv k)
    have hσL : ∀ y, ρ (σ y) = y := fun y => funext fun i => by dsimp [σ, ρ]; rw [hR i]
    have hσR : ∀ y, σ (ρ y) = y := fun y => funext fun i => by dsimp [σ, ρ]; rw [hL i]
    rw [← cubeSum_bijection ρ σ hσR hσL]
    have hrew : (fun y' : Fin (2 * m) → Bool =>
        bsign (xor (xor (f x) (bitVecDot x (ρ y'))) (bentMatching m (fun k => ρ y' (π k))))) =
        (fun y' : Fin (2 * m) → Bool =>
        bsign (f x) * bsign (xor (bitVecDot (σ x) y') (bentMatching m y'))) := by
      funext y'
      have hy' : (fun k => ρ y' (π k)) = y' := hσR y'
      have hdot : bitVecDot x (ρ y') = bitVecDot (σ x) y' := by
        have h := bitVecDot_perm π π_inv hL hR x (ρ y')
        rw [hy'] at h; exact h.symm
      rw [hy', hdot, bsign_xor, bsign_xor, bsign_xor]
      poly_ring_r
    rw [hrew, cubeSum_mul_left, bentMatching_walsh_sum m (σ x), bsign_xor]
    dsimp only [σ]; poly_ring_r
  simp only [hinner, cubeSum_mul_left]

/-! #### Constructive Pigeonhole & Myhill–Nerode ROBP Width-4 Lower Bounds -/

/-- Constructive finite pigeonhole (`Classical.choice`-free):
    any injection `f : Fin r → Fin w` enforces `r ≤ w`. -/
theorem le_of_fin_injective :
    {r w : Nat} → (f : Fin r → Fin w) → (∀ i j, f i = f j → i = j) → r ≤ w
  | 0, _, _, _ => Nat.zero_le _
  | r + 1, 0, f, _ => (f ⟨0, Nat.succ_pos r⟩).elim0
  | r + 1, w + 1, f, hinj => by
      -- Map `i : Fin r` into `Fin w` by skipping `f (Fin.last r)`!
      let lastVal := f (Fin.last r)
      let g : Fin r → Fin w := fun i =>
        let y := f i.castSucc
        if h : y.val < lastVal.val then
          ⟨y.val, by have := lastVal.isLt; omega⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ lastVal := fun heq => Fin.castSucc_ne_last i (hinj _ _ heq)
            have hnv : y.val ≠ lastVal.val := fun hv => hne (Fin.ext hv)
            have hy := y.isLt
            omega⟩
      have hginj : ∀ i j : Fin r, g i = g j → i = j := by
        intro i j hij
        have hval := congrArg Fin.val hij
        dsimp only [g] at hval
        have hne_i : (f i.castSucc).val ≠ lastVal.val := fun hv =>
          Fin.castSucc_ne_last i (hinj _ _ (Fin.ext hv))
        have hne_j : (f j.castSucc).val ≠ lastVal.val := fun hv =>
          Fin.castSucc_ne_last j (hinj _ _ (Fin.ext hv))
        have hfeq : f i.castSucc = f j.castSucc := by
          apply Fin.ext
          by_cases hi : (f i.castSucc).val < lastVal.val <;>
            by_cases hj : (f j.castSucc).val < lastVal.val <;>
            simp [hi, hj] at hval <;> omega
        exact Fin.castSucc_inj.mp (hinj _ _ hfeq)
      exact Nat.succ_le_succ (le_of_fin_injective g hginj)

/-- **General Myhill–Nerode ROBP Width Lower Bound (`robp_width_ge_of_distinct_residuals`)**:
    if `f : (Fin (k + m) → Bool) → Bool` has `r` prefixes `pref : Fin r → (Fin k → Bool)` with
    pairwise distinct residual functions on `Fin m → Bool`, then EVERY ROBP `P : ROBP (k + m) w`
    computing `f` must have width `w ≥ r`. -/
theorem robp_width_ge_of_distinct_residuals {k m w r : Nat}
    (P : ROBP (k + m) w) (f : (Fin (k + m) → Bool) → Bool) (heval : ∀ x, P.eval x = f x)
    (pref : Fin r → (Fin k → Bool))
    (hdist : ∀ i j : Fin r, i ≠ j → ∃ s : Fin m → Bool,
      f (appendVec (pref i) s) ≠ f (appendVec (pref j) s)) :
    r ≤ w := by
  let stateOf : Fin r → Fin w := fun i => P.takePrefix.runFrom P.start (pref i)
  apply le_of_fin_injective stateOf
  intro i j hij
  by_cases h : i = j
  · exact h
  · exfalso
    obtain ⟨s, hs⟩ := hdist i j h
    have heqi := heval (appendVec (pref i) s)
    have heqj := heval (appendVec (pref j) s)
    unfold ROBP.eval ROBP.run at heqi heqj
    rw [ROBP.runFrom_appendVec] at heqi heqj
    change P.accept (P.dropPrefix.runFrom (stateOf i) s) = f (appendVec (pref i) s) at heqi
    change P.accept (P.dropPrefix.runFrom (stateOf j) s) = f (appendVec (pref j) s) at heqj
    rw [hij, heqj] at heqi
    exact hs heqi.symm

/-- Running-parity 3-bit cubic monomial `p ⊕ (a ∧ b ∧ c)` on `Fin 4`. -/
def mono3WithParity (x : Fin 4 → Bool) : Bool :=
  xor (x ⟨0, by decide⟩) ((x ⟨1, by decide⟩ && x ⟨2, by decide⟩) && x ⟨3, by decide⟩)

/-- Running-parity 3-bit ring hub `p ⊕ (u ∧ (t ⊕ s))` on `Fin 4`. -/
def hub3WithParity (x : Fin 4 → Bool) : Bool :=
  xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩ && xor (x ⟨2, by decide⟩) (x ⟨3, by decide⟩))

/-- Standalone 3-bit ring hub `u ∧ (t ⊕ s)` on `Fin 3`. -/
def hub3Standalone (x : Fin 3 → Bool) : Bool :=
  x ⟨0, by decide⟩ && xor (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)

/-- 2-pair bent matching `(y_0 ∧ y_1) ⊕ (y_2 ∧ y_3)` on `Fin 4` (= `bentMatching 2`). -/
def bent2Fn (y : Fin 4 → Bool) : Bool :=
  xor (y ⟨0, by decide⟩ && y ⟨1, by decide⟩) (y ⟨2, by decide⟩ && y ⟨3, by decide⟩)

theorem bent2Fn_eq_bentMatching2 (y : Fin 4 → Bool) : bent2Fn y = bentMatching 2 y := by
  unfold bent2Fn bentMatching bentMatching bentMatching
  simp

private def pref2Bits (i : Fin 4) : Fin 2 → Bool := fun j =>
  match i.val, j.val with
  | 0, 0 => false | 0, 1 => false
  | 1, 0 => true  | 1, 1 => false
  | 2, 0 => false | 2, 1 => true
  | _, 0 => true  | _, _ => true

private def pref3Bent (i : Fin 4) : Fin 3 → Bool := fun j =>
  match i.val, j.val with
  | 0, 0 => false | 0, 1 => false | 0, 2 => false
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => false
  | 2, 0 => false | 2, 1 => false | 2, 2 => true
  | _, 0 => true  | _, 1 => true  | _, _ => true

private def pref2Hub3 (i : Fin 3) : Fin 2 → Bool := fun j =>
  match i.val, j.val with
  | 0, 0 => false | 0, 1 => false
  | 1, 0 => true  | 1, 1 => false
  | _, 0 => true  | _, _ => true

/-- **Myhill–Nerode Exact Minimal ROBP Width-4 Theorem (`myhill_nerode_width4_lower_bound`)**:
    1. `p ⊕ (a ∧ b ∧ c)` has exact minimal ROBP width `4` (witnessed by width-4 ROBP and
       lower-bounded by `≥ 4` for EVERY ROBP computing it);
    2. `p ⊕ (u ∧ (t ⊕ s))` has exact minimal ROBP width `4`;
    3. `(y_0 ∧ y_1) ⊕ (y_2 ∧ y_3)` (`bentMatching 2`) has exact minimal ROBP width `4`;
    4. Standalone `u ∧ (t ⊕ s)` has minimal ROBP width `≥ 3` (and achieves `3`). -/
theorem myhill_nerode_width4_lower_bound :
    (∃ P : ROBP 4 4, ∀ x, P.eval x = mono3WithParity x) ∧
    (∀ w (P : ROBP 4 w), (∀ x, P.eval x = mono3WithParity x) → 4 ≤ w) ∧
    (∃ P : ROBP 4 4, ∀ x, P.eval x = hub3WithParity x) ∧
    (∀ w (P : ROBP 4 w), (∀ x, P.eval x = hub3WithParity x) → 4 ≤ w) ∧
    (∃ P : ROBP 4 4, ∀ y, P.eval y = bent2Fn y) ∧
    (∀ w (P : ROBP 4 w), (∀ y, P.eval y = bent2Fn y) → 4 ≤ w) ∧
    (∀ w (P : ROBP 3 w), (∀ x, P.eval x = hub3Standalone x) → 3 ≤ w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨linBlockROBP.append cubBlockROBP, fun x => ?_⟩
    let xL : Fin 1 → Bool := fun j => x ⟨j.val, by omega⟩
    let xR : Fin 3 → Bool := fun j => x ⟨1 + j.val, by omega⟩
    have happ : x = appendVec xL xR := by
      funext k; unfold appendVec xL xR
      by_cases hk : k.val < 1
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    unfold ROBP.eval ROBP.run
    conv => lhs; rw [happ]
    rw [ROBP.runFrom_append]
    change state4Par (cubBlockROBP.runFrom (linBlockROBP.runFrom (state4 false false) xL) xR) = _
    rw [linBlockROBP_runFrom, cubBlockROBP_runFrom, state4Par_state4, Bool.false_xor]
    rfl
  · intro w P heval
    refine robp_width_ge_of_distinct_residuals (k := 2) (m := 2) P mono3WithParity heval pref2Bits ?_
    decide
  · refine ⟨linBlockROBP.append hubBlockROBP, fun x => ?_⟩
    let xL : Fin 1 → Bool := fun j => x ⟨j.val, by omega⟩
    let xR : Fin 3 → Bool := fun j => x ⟨1 + j.val, by omega⟩
    have happ : x = appendVec xL xR := by
      funext k; unfold appendVec xL xR
      by_cases hk : k.val < 1
      · simp [hk]
      · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
    unfold ROBP.eval ROBP.run
    conv => lhs; rw [happ]
    rw [ROBP.runFrom_append]
    change state4Par (hubBlockROBP.runFrom (linBlockROBP.runFrom (state4 false false) xL) xR) = _
    rw [linBlockROBP_runFrom, hubBlockROBP_runFrom, state4Par_state4, Bool.false_xor]
    rfl
  · intro w P heval
    refine robp_width_ge_of_distinct_residuals (k := 2) (m := 2) P hub3WithParity heval pref2Bits ?_
    decide
  · exact ⟨bentMatchingROBP 2, fun y => by rw [bentMatchingROBP_eval 2 y, ← bent2Fn_eq_bentMatching2]⟩
  · intro w P heval
    refine robp_width_ge_of_distinct_residuals (k := 3) (m := 1) P bent2Fn heval pref3Bent ?_
    decide
  · intro w P heval
    refine robp_width_ge_of_distinct_residuals (k := 2) (m := 1) P hub3Standalone heval pref2Hub3 ?_
    decide

/-! ### Section 5: Part 2B — Exact Ring-Copy Width-4 ROBP Reduction from Arbitrary Cubic Polynomials -/

/-- Explicit degree-`≤ 3` Boolean monomial on `v` variables. -/
inductive Mono3 (v : Nat) where
  | lin (a : Fin v)
  | quad (a b : Fin v)
  | cub (a b c : Fin v)
  deriving DecidableEq

/-- Number of variable occurrences in a `Mono3 v` monomial (`1`, `2`, or `3`). -/
def Mono3.arity {v : Nat} : Mono3 v → Nat
  | .lin _ => 1
  | .quad _ _ => 2
  | .cub _ _ _ => 3

/-- Evaluate a `Mono3 v` monomial on `z : Fin v → Bool`. -/
def Mono3.eval {v : Nat} (z : Fin v → Bool) : Mono3 v → Bool
  | .lin a => z a
  | .quad a b => z a && z b
  | .cub a b c => (z a && z b) && z c

/-- Evaluate a cubic `F_2` polynomial (XOR of a list of `Mono3 v` monomials) on `z : Fin v → Bool`. -/
def evalPoly3 {v : Nat} : List (Mono3 v) → (Fin v → Bool) → Bool
  | [], _ => false
  | m :: ms, z => xor (m.eval z) (evalPoly3 ms z)

/-- Total variable-occurrence count `D_tot = ∑_i d_i` of a list of `Mono3 v` monomials. -/
def polyArity {v : Nat} : List (Mono3 v) → Nat
  | [] => 0
  | m :: ms => m.arity + polyArity ms

/-- Variable index `occVar ms e : Fin v` associated with leaf wire `e : Fin (polyArity ms)`. -/
def occVar {v : Nat} : (ms : List (Mono3 v)) → Fin (polyArity ms) → Fin v
  | [], e => e.elim0
  | .lin a :: ms, e =>
      if h0 : e.val = 0 then a
      else occVar ms ⟨e.val - 1, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩
  | .quad a b :: ms, e =>
      if h0 : e.val = 0 then a
      else if h1 : e.val = 1 then b
      else occVar ms ⟨e.val - 2, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩
  | .cub a b c :: ms, e =>
      if h0 : e.val = 0 then a
      else if h1 : e.val = 1 then b
      else if h2 : e.val = 2 then c
      else occVar ms ⟨e.val - 3, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩

/-- Disjoint-block monomial evaluation `f_mono(w)` on `polyArity ms` independent leaf bits `w`. -/
def evalLeafMono3 {v : Nat} : (ms : List (Mono3 v)) → (Fin (polyArity ms) → Bool) → Bool
  | [], _ => false
  | .lin _ :: ms, w =>
      xor (w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩)
          (evalLeafMono3 ms (fun j => w ⟨1 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩))
  | .quad _ _ :: ms, w =>
      xor (w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩ &&
           w ⟨1, by simp only [polyArity, Mono3.arity]; omega⟩)
          (evalLeafMono3 ms (fun j => w ⟨2 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩))
  | .cub _ _ _ :: ms, w =>
      xor ((w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩ &&
            w ⟨1, by simp only [polyArity, Mono3.arity]; omega⟩) &&
           w ⟨2, by simp only [polyArity, Mono3.arity]; omega⟩)
          (evalLeafMono3 ms (fun j => w ⟨3 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩))

/-- Pullback of disjoint-block leaf polynomial `f_mono` along `w_e := z_{occVar e}` equals `evalPoly3 ms z`. -/
theorem evalLeafMono3_pullback {v : Nat} :
    (ms : List (Mono3 v)) → (z : Fin v → Bool) →
    evalLeafMono3 ms (fun e => z (occVar ms e)) = evalPoly3 ms z
  | [], _ => rfl
  | .lin a :: ms, z => by
      simp only [evalLeafMono3, evalPoly3, Mono3.eval, occVar]
      congr 1
      have hrest : (fun j : Fin (polyArity ms) =>
            z (if h0 : 1 + j.val = 0 then a else occVar ms ⟨1 + j.val - 1, by omega⟩)) =
          (fun j : Fin (polyArity ms) => z (occVar ms j)) := by
        funext j
        have hnz : 1 + j.val ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]
        congr 2; ext; dsimp only; omega
      rw [hrest, evalLeafMono3_pullback ms z]
  | .quad a b :: ms, z => by
      simp only [evalLeafMono3, evalPoly3, Mono3.eval, occVar]
      congr 1
      have hrest : (fun j : Fin (polyArity ms) =>
            z (if h0 : 2 + j.val = 0 then a else if h1 : 2 + j.val = 1 then b
               else occVar ms ⟨2 + j.val - 2, by omega⟩)) =
          (fun j : Fin (polyArity ms) => z (occVar ms j)) := by
        funext j
        have h0 : 2 + j.val ≠ 0 := by omega
        have h1 : 2 + j.val ≠ 1 := by omega
        simp only [h0, h1, ↓reduceDIte]
        congr 2; ext; dsimp only; omega
      rw [hrest, evalLeafMono3_pullback ms z]
  | .cub a b c :: ms, z => by
      simp only [evalLeafMono3, evalPoly3, Mono3.eval, occVar]
      congr 1
      have hrest : (fun j : Fin (polyArity ms) =>
            z (if h0 : 3 + j.val = 0 then a else if h1 : 3 + j.val = 1 then b else if h2 : 3 + j.val = 2 then c
               else occVar ms ⟨3 + j.val - 3, by omega⟩)) =
          (fun j : Fin (polyArity ms) => z (occVar ms j)) := by
        funext j
        have h0 : 3 + j.val ≠ 0 := by omega
        have h1 : 3 + j.val ≠ 1 := by omega
        have h2 : 3 + j.val ≠ 2 := by omega
        simp only [h0, h1, h2, ↓reduceDIte]
        congr 2; ext; dsimp only; omega
      rw [hrest, evalLeafMono3_pullback ms z]

/-- Cast the bit-length index of an ROBP along an equality `n1 = n2`. -/
def ROBP.castLen {n1 n2 w : Nat} (h : n1 = n2) (P : ROBP n1 w) : ROBP n2 w where
  start := P.start
  step := fun i => P.step ⟨i.val, h ▸ i.isLt⟩
  accept := P.accept

theorem ROBP.eval_castLen {n1 n2 w : Nat} (h : n1 = n2) (P : ROBP n1 w) (x : Fin n2 → Bool) :
    (P.castLen h).eval x = P.eval (fun i => x ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Explicit width-4 ROBP computing the contiguous disjoint leaf monomials `evalLeafMono3 ms`. -/
def leafBlockROBP {v : Nat} : (ms : List (Mono3 v)) → ROBP (polyArity ms) 4
  | [] => { start := state4 false false, step := fun i => i.elim0, accept := state4Par }
  | .lin _ :: ms => linBlockROBP.append (leafBlockROBP ms)
  | .quad _ _ :: ms => quadBlockROBP.append (leafBlockROBP ms)
  | .cub _ _ _ :: ms => cubBlockROBP.append (leafBlockROBP ms)

theorem leafBlockROBP_runFrom {v : Nat} :
    (ms : List (Mono3 v)) → (p : Bool) → (w : Fin (polyArity ms) → Bool) →
    (leafBlockROBP ms).runFrom (state4 p false) w = state4 (xor p (evalLeafMono3 ms w)) false
  | [], p, _ => by simp only [evalLeafMono3, Bool.xor_false]; rfl
  | .lin _ :: ms, p, w => by
      let wL : Fin 1 → Bool := fun j => w ⟨j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      let wR : Fin (polyArity ms) → Bool := fun j => w ⟨1 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      have happ : w = appendVec wL wR := by
        funext k; unfold appendVec wL wR
        by_cases hk : k.val < 1
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      change (linBlockROBP.append (leafBlockROBP ms)).runFrom (state4 p false) w = _
      conv => lhs; rw [happ]
      rw [ROBP.runFrom_append, linBlockROBP_runFrom, leafBlockROBP_runFrom ms]
      simp only [evalLeafMono3, wL, wR]
      cases p <;> cases w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases evalLeafMono3 ms (fun j => w ⟨1 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩) <;> rfl
  | .quad _ _ :: ms, p, w => by
      let wL : Fin 2 → Bool := fun j => w ⟨j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      let wR : Fin (polyArity ms) → Bool := fun j => w ⟨2 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      have happ : w = appendVec wL wR := by
        funext k; unfold appendVec wL wR
        by_cases hk : k.val < 2
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      change (quadBlockROBP.append (leafBlockROBP ms)).runFrom (state4 p false) w = _
      conv => lhs; rw [happ]
      rw [ROBP.runFrom_append, quadBlockROBP_runFrom, leafBlockROBP_runFrom ms]
      simp only [evalLeafMono3, wL, wR]
      cases p <;> cases w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases w ⟨1, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases evalLeafMono3 ms (fun j => w ⟨2 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩) <;> rfl
  | .cub _ _ _ :: ms, p, w => by
      let wL : Fin 3 → Bool := fun j => w ⟨j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      let wR : Fin (polyArity ms) → Bool := fun j => w ⟨3 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩
      have happ : w = appendVec wL wR := by
        funext k; unfold appendVec wL wR
        by_cases hk : k.val < 3
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      change (cubBlockROBP.append (leafBlockROBP ms)).runFrom (state4 p false) w = _
      conv => lhs; rw [happ]
      rw [ROBP.runFrom_append, cubBlockROBP_runFrom, leafBlockROBP_runFrom ms]
      simp only [evalLeafMono3, wL, wR]
      cases p <;> cases w ⟨0, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases w ⟨1, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases w ⟨2, by simp only [polyArity, Mono3.arity]; omega⟩ <;>
        cases evalLeafMono3 ms (fun j => w ⟨3 + j.val, by have := j.isLt; simp only [polyArity, Mono3.arity]; omega⟩) <;> rfl

/-- Explicit width-4 ROBP computing `D` contiguous disjoint 3-bit ring hubs `u_e ∧ (t_e ⊕ s_e)`. -/
def hubChainROBP : (D : Nat) → ROBP (3 * D) 4
  | 0 => { start := state4 false false, step := fun i => i.elim0, accept := state4Par }
  | D + 1 => (hubChainROBP D).append hubBlockROBP

def hubChainFn (D : Nat) (h : Fin (3 * D) → Bool) : Bool :=
  finXor (fun e : Fin D =>
    h ⟨3 * e.val, by omega⟩ && xor (h ⟨3 * e.val + 1, by omega⟩) (h ⟨3 * e.val + 2, by omega⟩))

theorem hubChainROBP_runFrom :
    (D : Nat) → (p : Bool) → (h : Fin (3 * D) → Bool) →
    (hubChainROBP D).runFrom (state4 p false) h = state4 (xor p (hubChainFn D h)) false
  | 0, p, _ => by simp only [hubChainFn, finXor, ROBP.runFrom, Bool.xor_false]
  | D + 1, p, h => by
      let hL : Fin (3 * D) → Bool := fun j => h ⟨j.val, by omega⟩
      let hR : Fin 3 → Bool := fun j => h ⟨3 * D + j.val, by omega⟩
      have happ : h = appendVec hL hR := by
        funext k; unfold appendVec hL hR
        by_cases hk : k.val < 3 * D
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      conv => lhs; rw [happ]
      unfold hubChainROBP
      rw [ROBP.runFrom_append, hubChainROBP_runFrom D p hL, hubBlockROBP_runFrom]
      unfold hubChainFn; simp only [finXor, Fin.val_last, Fin.val_castSucc]
      dsimp only [hL, hR]
      have h0 : 3 * D + 0 = 3 * D := Nat.add_zero _
      simp only [h0]
      cases p <;>
        cases finXor (fun e : Fin D =>
          h ⟨3 * e.val, by omega⟩ && xor (h ⟨3 * e.val + 1, by omega⟩) (h ⟨3 * e.val + 2, by omega⟩)) <;>
        cases h ⟨3 * D, by omega⟩ <;> cases h ⟨3 * D + 1, by omega⟩ <;> cases h ⟨3 * D + 2, by omega⟩ <;> rfl

/-- Explicit width-4 Ring-Copy row ROBP `f_row` on `N = 4 * D_tot` wires. -/
def ringCopyRowROBP {v : Nat} (ms : List (Mono3 v)) : ROBP (4 * polyArity ms) 4 :=
  ((leafBlockROBP ms).append (hubChainROBP (polyArity ms))).castLen (by omega)

/-- Exact closed-form Boolean function `f_row(x)` on `4 * polyArity ms` wires:
    `0 .. D-1` are the monomial leaves `w_e`, and `D + 3*e .. D + 3*e + 2` are the ring hubs `(u_e, t_e, s_e)`. -/
def ringCopyRowFn {v : Nat} (ms : List (Mono3 v)) (x : Fin (4 * polyArity ms) → Bool) : Bool :=
  let D := polyArity ms
  xor (evalLeafMono3 ms (fun e : Fin D => x ⟨e.val, by omega⟩))
      (finXor (fun e : Fin D =>
        x ⟨D + 3 * e.val, by omega⟩ &&
        xor (x ⟨D + 3 * e.val + 1, by omega⟩) (x ⟨D + 3 * e.val + 2, by omega⟩)))

/-- Certification: `ringCopyRowROBP ms` (exact width 4!) computes `ringCopyRowFn ms`. -/
theorem ringCopyRowROBP_eval {v : Nat} (ms : List (Mono3 v)) (x : Fin (4 * polyArity ms) → Bool) :
    (ringCopyRowROBP ms).eval x = ringCopyRowFn ms x := by
  unfold ringCopyRowROBP
  rw [ROBP.eval_castLen]
  let D := polyArity ms
  let x' : Fin (D + 3 * D) → Bool := fun i => x ⟨i.val, by omega⟩
  let xL : Fin D → Bool := fun e => x ⟨e.val, by omega⟩
  let xR : Fin (3 * D) → Bool := fun j => x ⟨D + j.val, by omega⟩
  have happ : x' = appendVec xL xR := by
    funext k; unfold appendVec x' xL xR
    by_cases hk : k.val < D
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
  change ((leafBlockROBP ms).append (hubChainROBP D)).eval x' = ringCopyRowFn ms x
  unfold ROBP.eval ROBP.run
  have hstart : ∀ (ls : List (Mono3 v)), (leafBlockROBP ls).start = state4 false false := by
    intro ls; induction ls with
    | nil => rfl
    | cons m ls ih => cases m <;> rfl
  have hacc : ∀ k, (hubChainROBP k).accept = state4Par := by
    intro k; cases k <;> rfl
  have hst : ((leafBlockROBP ms).append (hubChainROBP D)).start = state4 false false := hstart ms
  have hac : ((leafBlockROBP ms).append (hubChainROBP D)).accept = state4Par := hacc D
  rw [hst, hac, happ, ROBP.runFrom_append, leafBlockROBP_runFrom, hubChainROBP_runFrom,
      state4Par_state4, Bool.false_xor]
  rfl

/-! #### Constructive Cyclic Fiber Permutation `nextSameVar` / `prevSameVar` on `Fin D` -/

/-- Smallest `j : Fin D` with `j.val < k` satisfying `p j = true`. -/
def findMinFin {D : Nat} (p : Fin D → Bool) : (k : Nat) → (k ≤ D) → Option (Fin D)
  | 0, _ => none
  | k + 1, hk =>
      match findMinFin p k (Nat.le_of_succ_le hk) with
      | some r => some r
      | none => if p ⟨k, hk⟩ then some ⟨k, hk⟩ else none

/-- Largest `j : Fin D` with `j.val < k` satisfying `p j = true`. -/
def findMaxFin {D : Nat} (p : Fin D → Bool) : (k : Nat) → (k ≤ D) → Option (Fin D)
  | 0, _ => none
  | k + 1, hk =>
      if p ⟨k, hk⟩ then some ⟨k, hk⟩
      else findMaxFin p k (Nat.le_of_succ_le hk)

private theorem findMinFin_some_spec {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → (r : Fin D) → findMinFin p k hk = some r →
    r.val < k ∧ p r = true ∧ ∀ j : Fin D, j.val < k → p j = true → r.val ≤ j.val
  | 0, _, _, h => by simp [findMinFin] at h
  | k + 1, hk, r, h => by
      simp only [findMinFin] at h
      cases hm : findMinFin p k (Nat.le_of_succ_le hk) with
      | some r0 =>
          rw [hm] at h
          have heq : r0 = r := Option.some.inj h
          subst heq
          obtain ⟨hlt, hp, hmin⟩ := findMinFin_some_spec p k (Nat.le_of_succ_le hk) r0 hm
          refine ⟨by omega, hp, fun j hj hjp => ?_⟩
          by_cases hjk : j.val < k
          · exact hmin j hjk hjp
          · omega
      | none =>
          rw [hm] at h
          by_cases hpk : p ⟨k, by omega⟩ = true
          · simp only [hpk, ↓reduceIte] at h
            have heq : (⟨k, by omega⟩ : Fin D) = r := Option.some.inj h
            subst heq
            refine ⟨Nat.lt_succ_self k, hpk, fun j hj hjp => ?_⟩
            by_cases hjk : j.val < k
            · exfalso
              have hnone : ∀ (m : Nat) (hm' : m ≤ D), findMinFin p m hm' = none →
                  ∀ i : Fin D, i.val < m → p i = false := by
                intro m hm' hmn
                induction m with
                | zero => intro i hi; omega
                | succ m ihm =>
                    simp only [findMinFin] at hmn
                    cases hsub : findMinFin p m (Nat.le_of_succ_le hm') with
                    | some r' => rw [hsub] at hmn; simp at hmn
                    | none =>
                        rw [hsub] at hmn
                        have hpm : p ⟨m, by omega⟩ = false := by
                          cases hpm' : p ⟨m, by omega⟩
                          · rfl
                          · simp [hpm'] at hmn
                        intro i hi
                        by_cases him : i.val < m
                        · exact ihm (Nat.le_of_succ_le hm') hsub i him
                        · have hieq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
                          rw [hieq]; exact hpm
              have hfalse := hnone k (Nat.le_of_succ_le hk) hm j hjk
              rw [hfalse] at hjp; exact Bool.noConfusion hjp
            · dsimp only; omega
          · simp [hpk] at h

private theorem findMinFin_none_spec {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → findMinFin p k hk = none →
    ∀ j : Fin D, j.val < k → p j = false
  | 0, _, _, j, hj => by omega
  | k + 1, hk, h, j, hj => by
      simp only [findMinFin] at h
      cases hm : findMinFin p k (Nat.le_of_succ_le hk) with
      | some _ => rw [hm] at h; simp at h
      | none =>
          rw [hm] at h
          have hpk : p ⟨k, by omega⟩ = false := by
            cases hpk' : p ⟨k, by omega⟩
            · rfl
            · simp [hpk'] at h
          by_cases hjk : j.val < k
          · exact findMinFin_none_spec p k (Nat.le_of_succ_le hk) hm j hjk
          · have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hpk

private theorem findMaxFin_some_spec {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → (r : Fin D) → findMaxFin p k hk = some r →
    r.val < k ∧ p r = true ∧ ∀ j : Fin D, j.val < k → p j = true → j.val ≤ r.val
  | 0, _, _, h => by simp [findMaxFin] at h
  | k + 1, hk, r, h => by
      simp only [findMaxFin] at h
      by_cases hpk : p ⟨k, by omega⟩ = true
      · simp only [hpk, ↓reduceIte] at h
        have heq : (⟨k, by omega⟩ : Fin D) = r := Option.some.inj h
        subst heq
        exact ⟨Nat.lt_succ_self k, hpk, fun j hj _ => by dsimp only; omega⟩
      · simp only [hpk] at h
        obtain ⟨hlt, hp, hmax⟩ := findMaxFin_some_spec p k (Nat.le_of_succ_le hk) r h
        refine ⟨by omega, hp, fun j hj hjp => ?_⟩
        by_cases hjk : j.val < k
        · exact hmax j hjk hjp
        · exfalso
          have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq] at hjp; exact hpk hjp

private theorem findMaxFin_none_spec {D : Nat} (p : Fin D → Bool) :
    (k : Nat) → (hk : k ≤ D) → findMaxFin p k hk = none →
    ∀ j : Fin D, j.val < k → p j = false
  | 0, _, _, j, hj => by omega
  | k + 1, hk, h, j, hj => by
      simp only [findMaxFin] at h
      by_cases hpk : p ⟨k, by omega⟩ = true
      · simp [hpk] at h
      · simp only [hpk] at h
        by_cases hjk : j.val < k
        · exact findMaxFin_none_spec p k (Nat.le_of_succ_le hk) h j hjk
        · have heq : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]; cases hpk' : p ⟨k, by omega⟩
          · rfl
          · exact absurd hpk' hpk

/-- Cyclic successor within the same variable fiber `{e' : Fin D | varOf e' = varOf e}`. -/
def nextSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) : Fin D :=
  let pGt : Fin D → Bool := fun j => decide (e.val < j.val) && decide (varOf j = varOf e)
  match findMinFin pGt D (Nat.le_refl D) with
  | some r => r
  | none =>
      let pEq : Fin D → Bool := fun j => decide (varOf j = varOf e)
      match findMinFin pEq D (Nat.le_refl D) with
      | some r => r
      | none => e

/-- Cyclic predecessor within the same variable fiber `{e' : Fin D | varOf e' = varOf e}`. -/
def prevSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) : Fin D :=
  let pLt : Fin D → Bool := fun j => decide (j.val < e.val) && decide (varOf j = varOf e)
  match findMaxFin pLt D (Nat.le_refl D) with
  | some r => r
  | none =>
      let pEq : Fin D → Bool := fun j => decide (varOf j = varOf e)
      match findMaxFin pEq D (Nat.le_refl D) with
      | some r => r
      | none => e

theorem varOf_nextSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) :
    varOf (nextSameVar varOf e) = varOf e := by
  unfold nextSameVar
  dsimp only
  cases h1 : findMinFin (fun j => decide (e.val < j.val) && decide (varOf j = varOf e)) D (Nat.le_refl D) with
  | some r =>
      have hp := (findMinFin_some_spec _ D (Nat.le_refl D) r h1).2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.2
  | none =>
      cases h2 : findMinFin (fun j => decide (varOf j = varOf e)) D (Nat.le_refl D) with
      | some r =>
          have hp := (findMinFin_some_spec _ D (Nat.le_refl D) r h2).2.1
          simp only [decide_eq_true_eq] at hp
          exact hp
      | none => rfl

theorem varOf_prevSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) :
    varOf (prevSameVar varOf e) = varOf e := by
  unfold prevSameVar
  dsimp only
  cases h1 : findMaxFin (fun j => decide (j.val < e.val) && decide (varOf j = varOf e)) D (Nat.le_refl D) with
  | some r =>
      have hp := (findMaxFin_some_spec _ D (Nat.le_refl D) r h1).2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.2
  | none =>
      cases h2 : findMaxFin (fun j => decide (varOf j = varOf e)) D (Nat.le_refl D) with
      | some r =>
          have hp := (findMaxFin_some_spec _ D (Nat.le_refl D) r h2).2.1
          simp only [decide_eq_true_eq] at hp
          exact hp
      | none => rfl

theorem prevSameVar_nextSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) :
    prevSameVar varOf (nextSameVar varOf e) = e := by
  unfold nextSameVar
  dsimp only
  cases h1 : findMinFin (fun j => decide (e.val < j.val) && decide (varOf j = varOf e)) D (Nat.le_refl D) with
  | some r =>
      obtain ⟨_, hrp, hrmin⟩ := findMinFin_some_spec _ D (Nat.le_refl D) r h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp
      obtain ⟨her, hvr⟩ := hrp
      unfold prevSameVar; dsimp only
      cases h2 : findMaxFin (fun j => decide (j.val < r.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) with
      | some s =>
          obtain ⟨_, hsp, hsmax⟩ := findMaxFin_some_spec _ D (Nat.le_refl D) s h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
          obtain ⟨hsr, hvs⟩ := hsp
          have hle1 : e.val ≤ s.val := hsmax e e.isLt (by simp [her, hvr])
          have hle2 : s.val ≤ e.val := by
            by_cases hgt : e.val < s.val
            · have hrle := hrmin s s.isLt (by simp [hgt, hvs, hvr])
              omega
            · omega
          exact Fin.ext (Nat.le_antisymm hle2 hle1)
      | none =>
          exfalso
          have hf := findMaxFin_none_spec _ D (Nat.le_refl D) h2 e e.isLt
          simp [her, hvr] at hf
  | none =>
      have hnone1 := findMinFin_none_spec _ D (Nat.le_refl D) h1
      cases h2 : findMinFin (fun j => decide (varOf j = varOf e)) D (Nat.le_refl D) with
      | some r =>
          obtain ⟨_, hrp, hrmin⟩ := findMinFin_some_spec _ D (Nat.le_refl D) r h2
          simp only [decide_eq_true_eq] at hrp
          unfold prevSameVar; dsimp only
          have hnoneLt : findMaxFin (fun j => decide (j.val < r.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) = none := by
            cases h3 : findMaxFin (fun j => decide (j.val < r.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) with
            | none => rfl
            | some s =>
                exfalso
                have hsp := (findMaxFin_some_spec _ D (Nat.le_refl D) s h3).2.1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
                have hrle := hrmin s s.isLt (by simp [hsp.2, hrp])
                omega
          rw [hnoneLt]
          cases h4 : findMaxFin (fun j => decide (varOf j = varOf r)) D (Nat.le_refl D) with
          | some s =>
              obtain ⟨_, hsp, hsmax⟩ := findMaxFin_some_spec _ D (Nat.le_refl D) s h4
              simp only [decide_eq_true_eq] at hsp
              have hle1 : e.val ≤ s.val := hsmax e e.isLt (by simp [hrp])
              have hle2 : s.val ≤ e.val := by
                by_cases hgt : e.val < s.val
                · have hf := hnone1 s s.isLt
                  simp [hgt, hsp, hrp] at hf
                · omega
              exact Fin.ext (Nat.le_antisymm hle2 hle1)
          | none =>
              exfalso
              have hf := findMaxFin_none_spec _ D (Nat.le_refl D) h4 e e.isLt
              simp [hrp] at hf
      | none =>
          exfalso
          have hf := findMinFin_none_spec _ D (Nat.le_refl D) h2 e e.isLt
          simp at hf

theorem nextSameVar_prevSameVar {v D : Nat} (varOf : Fin D → Fin v) (e : Fin D) :
    nextSameVar varOf (prevSameVar varOf e) = e := by
  unfold prevSameVar
  dsimp only
  cases h1 : findMaxFin (fun j => decide (j.val < e.val) && decide (varOf j = varOf e)) D (Nat.le_refl D) with
  | some r =>
      obtain ⟨_, hrp, hrmax⟩ := findMaxFin_some_spec _ D (Nat.le_refl D) r h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp
      obtain ⟨hre, hvr⟩ := hrp
      unfold nextSameVar; dsimp only
      cases h2 : findMinFin (fun j => decide (r.val < j.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) with
      | some s =>
          obtain ⟨_, hsp, hsmin⟩ := findMinFin_some_spec _ D (Nat.le_refl D) s h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
          obtain ⟨hrs, hvs⟩ := hsp
          have hle1 : s.val ≤ e.val := hsmin e e.isLt (by simp [hre, hvr])
          have hle2 : e.val ≤ s.val := by
            by_cases hlt : s.val < e.val
            · have hsle := hrmax s s.isLt (by simp [hlt, hvs, hvr])
              omega
            · omega
          exact Fin.ext (Nat.le_antisymm hle1 hle2)
      | none =>
          exfalso
          have hf := findMinFin_none_spec _ D (Nat.le_refl D) h2 e e.isLt
          simp [hre, hvr] at hf
  | none =>
      have hnone1 := findMaxFin_none_spec _ D (Nat.le_refl D) h1
      cases h2 : findMaxFin (fun j => decide (varOf j = varOf e)) D (Nat.le_refl D) with
      | some r =>
          obtain ⟨_, hrp, hrmax⟩ := findMaxFin_some_spec _ D (Nat.le_refl D) r h2
          simp only [decide_eq_true_eq] at hrp
          unfold nextSameVar; dsimp only
          have hnoneGt : findMinFin (fun j => decide (r.val < j.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) = none := by
            cases h3 : findMinFin (fun j => decide (r.val < j.val) && decide (varOf j = varOf r)) D (Nat.le_refl D) with
            | none => rfl
            | some s =>
                exfalso
                have hsp := (findMinFin_some_spec _ D (Nat.le_refl D) s h3).2.1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
                have hsle := hrmax s s.isLt (by simp [hsp.2, hrp])
                omega
          rw [hnoneGt]
          cases h4 : findMinFin (fun j => decide (varOf j = varOf r)) D (Nat.le_refl D) with
          | some s =>
              obtain ⟨_, hsp, hsmin⟩ := findMinFin_some_spec _ D (Nat.le_refl D) s h4
              simp only [decide_eq_true_eq] at hsp
              have hle1 : s.val ≤ e.val := hsmin e e.isLt (by simp [hrp])
              have hle2 : e.val ≤ s.val := by
                by_cases hlt : s.val < e.val
                · have hf := hnone1 s s.isLt
                  simp [hlt, hsp, hrp] at hf
                · omega
              exact Fin.ext (Nat.le_antisymm hle1 hle2)
          | none =>
              exfalso
              have hf := findMinFin_none_spec _ D (Nat.le_refl D) h4 e e.isLt
              simp [hrp] at hf
      | none =>
          exfalso
          have hf := findMaxFin_none_spec _ D (Nat.le_refl D) h2 e e.isLt
          simp at hf

/-- **Cyclic Fiber Constancy Lemma**: if `u : Fin D → Bool` is invariant under `nextSameVar varOf`,
    then `u e1 = u e2` whenever `varOf e1 = varOf e2`. -/
theorem const_on_fiber_of_nextSameVar_inv {v D : Nat} (varOf : Fin D → Fin v)
    (u : Fin D → Bool) (hinv : ∀ e : Fin D, u e = u (nextSameVar varOf e)) :
    ∀ e1 e2 : Fin D, varOf e1 = varOf e2 → u e1 = u e2 := by
  have hmin : ∀ (k : Nat) (e1 e2 : Fin D), e1.val < k → varOf e1 = varOf e2 →
      (∀ j : Fin D, varOf j = varOf e2 → e2.val ≤ j.val) → u e1 = u e2 := by
    intro k
    induction k with
    | zero => intro e1 _ hlt; omega
    | succ k ih =>
        intro e1 e2 hlt hv hle
        by_cases heq : e1 = e2
        · subst heq; rfl
        · have hlt2 : e2.val < e1.val := by
            have h1 := hle e1 hv
            have hne : e1.val ≠ e2.val := fun h => heq (Fin.ext h)
            omega
          let p := prevSameVar varOf e1
          have hplt : p.val < e1.val := by
            dsimp only [p]; unfold prevSameVar; dsimp only
            cases h1 : findMaxFin (fun j => decide (j.val < e1.val) && decide (varOf j = varOf e1)) D (Nat.le_refl D) with
            | some r =>
                have hrp := (findMaxFin_some_spec _ D (Nat.le_refl D) r h1).2.1
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrp
                exact hrp.1
            | none =>
                exfalso
                have hf := findMaxFin_none_spec _ D (Nat.le_refl D) h1 e2 e2.isLt
                simp [hlt2, hv] at hf
          have hvp : varOf p = varOf e2 := by rw [varOf_prevSameVar varOf e1, hv]
          have hup : u p = u e2 := ih p e2 (by omega) hvp hle
          calc u e1 = u (nextSameVar varOf p) := by rw [nextSameVar_prevSameVar]
            _ = u p := (hinv p).symm
            _ = u e2 := hup
  intro e1 e2 hv
  cases hm : findMinFin (fun j => decide (varOf j = varOf e1)) D (Nat.le_refl D) with
  | none =>
      exfalso
      have hf := findMinFin_none_spec _ D (Nat.le_refl D) hm e1 e1.isLt
      simp at hf
  | some e0 =>
      obtain ⟨_, he0p, he0min⟩ := findMinFin_some_spec _ D (Nat.le_refl D) e0 hm
      simp only [decide_eq_true_eq] at he0p
      have hle0 : ∀ j : Fin D, varOf j = varOf e0 → e0.val ≤ j.val := by
        intro j hj; apply he0min j j.isLt; simp [hj, he0p]
      have h1 : u e1 = u e0 := hmin D e1 e0 e1.isLt he0p.symm hle0
      have h2 : u e2 = u e0 := hmin D e2 e0 e2.isLt (hv.symm.trans he0p.symm) hle0
      rw [h1, h2]

/-! #### Explicit Ring-Copy Wire Permutation `π` and Exact Integer Theorem 3.2 -/

/-- Ring-Copy wire permutation `π : Fin (4 * D) → Fin (4 * D)` mapping each bent matching pair
    `(4e, 4e+1) ↦ (t_e, u_{next(e)})` and `(4e+2, 4e+3) ↦ (s_e, w_e)`. -/
def ringCopyPerm {v : Nat} (ms : List (Mono3 v)) (k : Fin (4 * polyArity ms)) :
    Fin (4 * polyArity ms) :=
  let D := polyArity ms
  let e : Fin D := ⟨k.val / 4, by omega⟩
  if k.val % 4 = 0 then ⟨D + 3 * e.val + 1, by omega⟩
  else if k.val % 4 = 1 then ⟨D + 3 * (nextSameVar (occVar ms) e).val, by have := (nextSameVar (occVar ms) e).isLt; omega⟩
  else if k.val % 4 = 2 then ⟨D + 3 * e.val + 2, by omega⟩
  else ⟨e.val, by omega⟩

/-- Explicit inverse permutation `π⁻¹ : Fin (4 * D) → Fin (4 * D)` of `ringCopyPerm ms`. -/
def ringCopyPermInv {v : Nat} (ms : List (Mono3 v)) (k : Fin (4 * polyArity ms)) :
    Fin (4 * polyArity ms) :=
  let D := polyArity ms
  if h : k.val < D then
    ⟨4 * k.val + 3, by omega⟩
  else
    let e : Fin D := ⟨(k.val - D) / 3, by omega⟩
    if (k.val - D) % 3 = 0 then
      ⟨4 * (prevSameVar (occVar ms) e).val + 1, by have := (prevSameVar (occVar ms) e).isLt; omega⟩
    else if (k.val - D) % 3 = 1 then
      ⟨4 * e.val, by omega⟩
    else
      ⟨4 * e.val + 2, by omega⟩

theorem ringCopyPerm_left_inv {v : Nat} (ms : List (Mono3 v)) (k : Fin (4 * polyArity ms)) :
    ringCopyPermInv ms (ringCopyPerm ms k) = k := by
  let D := polyArity ms
  let e : Fin D := ⟨k.val / 4, by omega⟩
  have hmod : k.val % 4 = 0 ∨ k.val % 4 = 1 ∨ k.val % 4 = 2 ∨ k.val % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm
  · unfold ringCopyPerm ringCopyPermInv
    simp only [hm, ↓reduceIte]
    have hge : ¬ (D + 3 * (k.val / 4) + 1 < D) := by omega
    have hsub : D + 3 * (k.val / 4) + 1 - D = 3 * (k.val / 4) + 1 := by omega
    have hrem1 : (3 * (k.val / 4) + 1) % 3 = 1 := by omega
    ext; simp only [D] at hge hsub hrem1 ⊢
    simp only [hge, ↓reduceDIte, hsub, hrem1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega
  · unfold ringCopyPerm ringCopyPermInv
    simp only [hm, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    let e' := nextSameVar (occVar ms) e
    have hge : ¬ (D + 3 * e'.val < D) := by omega
    have hsub : D + 3 * e'.val - D = 3 * e'.val := by omega
    have hrem0 : (3 * e'.val) % 3 = 0 := by omega
    ext; simp only [D, e', e] at hge hsub hrem0 ⊢
    simp only [hge, ↓reduceDIte, hsub, hrem0, ↓reduceIte]
    have heq : (⟨3 * (nextSameVar (occVar ms) ⟨k.val / 4, by omega⟩).val / 3,
        by have := (nextSameVar (occVar ms) ⟨k.val / 4, by omega⟩).isLt; omega⟩ : Fin (polyArity ms)) =
        nextSameVar (occVar ms) ⟨k.val / 4, by omega⟩ := by ext; dsimp only; omega
    have hprev : prevSameVar (occVar ms) ⟨3 * (nextSameVar (occVar ms) ⟨k.val / 4, by omega⟩).val / 3,
        by have := (nextSameVar (occVar ms) ⟨k.val / 4, by omega⟩).isLt; omega⟩ = ⟨k.val / 4, by omega⟩ := by
      rw [heq, prevSameVar_nextSameVar]
    change 4 * (prevSameVar (occVar ms) ⟨3 * (nextSameVar (occVar ms) ⟨k.val / 4, _⟩).val / 3, _⟩).val + 1 = k.val
    rw [hprev]; dsimp only; omega
  · unfold ringCopyPerm ringCopyPermInv
    simp only [hm, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    have hge : ¬ (D + 3 * (k.val / 4) + 2 < D) := by omega
    have hsub : D + 3 * (k.val / 4) + 2 - D = 3 * (k.val / 4) + 2 := by omega
    have hrem0 : (3 * (k.val / 4) + 2) % 3 ≠ 0 := by omega
    have hrem1 : (3 * (k.val / 4) + 2) % 3 ≠ 1 := by omega
    ext; simp only [D] at hge hsub hrem0 hrem1 ⊢
    simp only [hge, ↓reduceDIte, hsub, hrem0, hrem1, ↓reduceIte]; omega
  · unfold ringCopyPerm ringCopyPermInv
    simp only [hm, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hlt : k.val / 4 < D := by omega
    ext; simp only [D] at hlt ⊢
    simp only [hlt, ↓reduceDIte]; omega

theorem ringCopyPerm_right_inv {v : Nat} (ms : List (Mono3 v)) (k : Fin (4 * polyArity ms)) :
    ringCopyPerm ms (ringCopyPermInv ms k) = k := by
  let D := polyArity ms
  unfold ringCopyPermInv
  by_cases hlt : k.val < D
  · simp only [D] at hlt ⊢
    simp only [hlt, ↓reduceDIte]
    unfold ringCopyPerm
    have h0 : (4 * k.val + 3) % 4 ≠ 0 := by omega
    have h1 : (4 * k.val + 3) % 4 ≠ 1 := by omega
    have h2 : (4 * k.val + 3) % 4 ≠ 2 := by omega
    ext; simp only [h0, h1, h2, ↓reduceIte]; omega
  · simp only [D] at hlt ⊢
    simp only [hlt, ↓reduceDIte]
    have hmod : (k.val - D) % 3 = 0 ∨ (k.val - D) % 3 = 1 ∨ (k.val - D) % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · simp only [D] at hm ⊢
      simp only [hm, ↓reduceIte]
      unfold ringCopyPerm
      let e' := prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩
      have h1 : (4 * e'.val + 1) % 4 = 1 := by omega
      ext; simp only [e'] at h1 ⊢
      simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      have heq : (⟨(4 * (prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩).val + 1) / 4,
          by have := (prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩).isLt; omega⟩ : Fin (polyArity ms)) =
          prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩ := by ext; dsimp only; omega
      have hnext : nextSameVar (occVar ms)
          ⟨(4 * (prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩).val + 1) / 4,
            by have := (prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, by omega⟩).isLt; omega⟩ =
          ⟨(k.val - polyArity ms) / 3, by omega⟩ := by rw [heq, nextSameVar_prevSameVar]
      change polyArity ms + 3 * (nextSameVar (occVar ms)
        ⟨(4 * (prevSameVar (occVar ms) ⟨(k.val - polyArity ms) / 3, _⟩).val + 1) / 4, _⟩).val = k.val
      rw [hnext]; dsimp only
      have hk_ge : polyArity ms ≤ k.val := Nat.le_of_not_lt hlt
      omega
    · simp only [D] at hm ⊢
      simp only [hm, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      unfold ringCopyPerm
      have h0 : (4 * ((k.val - polyArity ms) / 3)) % 4 = 0 := by omega
      ext; simp only [h0, ↓reduceIte]; omega
    · simp only [D] at hm ⊢
      simp only [hm, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      unfold ringCopyPerm
      have h2 : (4 * ((k.val - polyArity ms) / 3) + 2) % 4 = 2 := by omega
      ext; simp only [h2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega

/-- Helper: `bentMatching (2 * D) (fun k => x (ringCopyPerm ms k))` in `(w, u, t, s)` coordinates. -/
private theorem bentMatching_ringCopyPerm {v : Nat} (ms : List (Mono3 v))
    (x : Fin (4 * polyArity ms) → Bool) :
    let D := polyArity ms
    bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩)) =
      finXor (fun e : Fin D =>
        xor (x ⟨D + 3 * e.val + 1, by omega⟩ && x ⟨D + 3 * (nextSameVar (occVar ms) e).val, by have := (nextSameVar (occVar ms) e).isLt; omega⟩)
            (x ⟨D + 3 * e.val + 2, by omega⟩ && x ⟨e.val, by omega⟩)) := by
  intro D
  have hgen : ∀ (m : Nat) (y : Fin (2 * m) → Bool),
      bentMatching m y = finXor (fun ℓ : Fin m => y ⟨2 * ℓ.val, by omega⟩ && y ⟨2 * ℓ.val + 1, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro y; simp only [bentMatching, finXor]
        rw [ih (fun j => y ⟨j.val, by omega⟩)]
        rfl
  rw [hgen (2 * D)]
  have hpair : ∀ (k : Nat) (f : Fin (2 * k) → Bool),
      finXor f = finXor (fun e : Fin k => xor (f ⟨2 * e.val, by omega⟩) (f ⟨2 * e.val + 1, by omega⟩)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro f
        change xor (xor (finXor (fun i : Fin (2 * k) => f ⟨i.val, by omega⟩))
                        (f ⟨2 * k, by omega⟩))
                   (f ⟨2 * k + 1, by omega⟩) = _
        rw [ih (fun i : Fin (2 * k) => f ⟨i.val, by omega⟩)]
        simp only [finXor, Fin.val_last, Fin.val_castSucc]
        cases finXor (fun e : Fin k => f ⟨2 * e.val, by omega⟩ ^^ f ⟨2 * e.val + 1, by omega⟩) <;>
          cases f ⟨2 * k, by omega⟩ <;> cases f ⟨2 * k + 1, by omega⟩ <;> rfl
  rw [hpair D]
  apply finXor_congr; intro e
  have he_lt : e.val < polyArity ms := e.isLt
  have h0 : ringCopyPerm ms ⟨4 * e.val, by omega⟩ = ⟨D + 3 * e.val + 1, by omega⟩ := by
    unfold ringCopyPerm
    have hm : (4 * e.val) % 4 = 0 := by omega
    ext; simp only [D, hm, ↓reduceIte]; omega
  have h1 : ringCopyPerm ms ⟨4 * e.val + 1, by omega⟩ =
      ⟨D + 3 * (nextSameVar (occVar ms) e).val, by have := (nextSameVar (occVar ms) e).isLt; omega⟩ := by
    unfold ringCopyPerm
    have hm1 : (4 * e.val + 1) % 4 = 1 := by omega
    ext; simp only [D, hm1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have he : (⟨(4 * e.val + 1) / 4, by omega⟩ : Fin (polyArity ms)) = e := by ext; dsimp only; omega
    congr 2; exact congrArg Fin.val (congrArg (nextSameVar (occVar ms)) he)
  have h2 : ringCopyPerm ms ⟨4 * e.val + 2, by omega⟩ = ⟨D + 3 * e.val + 2, by omega⟩ := by
    unfold ringCopyPerm
    have hm2 : (4 * e.val + 2) % 4 = 2 := by omega
    ext; simp only [D, hm2, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega
  have h3 : ringCopyPerm ms ⟨4 * e.val + 3, by omega⟩ = ⟨e.val, by omega⟩ := by
    unfold ringCopyPerm
    have hm3 : (4 * e.val + 3) % 4 = 3 := by omega
    ext; simp only [D, hm3, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; omega
  have ha : (⟨2 * (2 * e.val), by omega⟩ : Fin (4 * polyArity ms)) = ⟨4 * e.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hb : (⟨2 * (2 * e.val) + 1, by omega⟩ : Fin (4 * polyArity ms)) = ⟨4 * e.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hc : (⟨2 * (2 * e.val + 1), by omega⟩ : Fin (4 * polyArity ms)) = ⟨4 * e.val + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hd : (⟨2 * (2 * e.val + 1) + 1, by omega⟩ : Fin (4 * polyArity ms)) = ⟨4 * e.val + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
  dsimp only
  rw [ha, hb, hc, hd, h0, h1, h2, h3]

/-- **Theorem 3.2 (Exact Ring-Copy Width-4 ROBP Reduction from Arbitrary Cubic Exponential Sums)**:
    for ANY degree-`≤ 3` polynomial `ms : List (Mono3 v)` where every variable `i : Fin v` occurs
    at least once (`hocc`), letting `D := polyArity ms` and `N := 4 * D`:
    - `f_row := (ringCopyRowROBP ms).eval` is computed by an explicit **width-4 ROBP**,
    - `g_col := fun y => (bentMatchingROBP (2 * D)).eval (fun k => y (ringCopyPerm ms k))` is the
      fixed universal degree-2 bent matching composed with a single bijection `π`,
    and their exact integer `2`-Forrelation sum satisfies BOTH:
    1. `phaseSum (forrelationPhase f_row g_col) = 2^N · phaseSum (evalPoly3 ms)`, AND
    2. `phaseSum (forrelationPhase f_row g_col) = 2^N · ∑_{z : Fin (2^v)} (-1)^{evalPoly3 ms (decodeBits z)}`! -/
theorem ringCopy_2forr_eq_pow2_mul_cubicSum {v : Nat} (ms : List (Mono3 v))
    (hocc : ∀ i : Fin v, ∃ e : Fin (polyArity ms), occVar ms e = i) :
    let D := polyArity ms
    let N := 4 * D
    let fRow : (Fin N → Bool) → Bool := (ringCopyRowROBP ms).eval
    let gCol : (Fin N → Bool) → Bool :=
      fun y => (bentMatchingROBP (2 * D)).eval (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩))
    phaseSum (forrelationPhase fRow gCol) = (2 ^ N : Int) * phaseSum (evalPoly3 ms) ∧
    phaseSum (forrelationPhase fRow gCol) =
      (2 ^ N : Int) * finSum (fun z : Fin (2 ^ v) => bsign (evalPoly3 ms (decodeBits z))) := by
  intro D N fRow gCol
  have hmain : phaseSum (forrelationPhase fRow gCol) = (2 ^ N : Int) * phaseSum (evalPoly3 ms) := by
    have hf : fRow = ringCopyRowFn ms := funext (ringCopyRowROBP_eval ms)
    have hg : gCol = fun y => bentMatching (2 * D) (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩)) := by
      funext y; exact bentMatchingROBP_eval (2 * D) _
    rw [hf, hg]
    -- Step 1: Apply `forrelation_with_permuted_bent` on `2 * (2 * D) = 4 * D = N`
    have h4D : 2 * (2 * D) = N := by dsimp [N]; omega
    let castN : Fin (2 * (2 * D)) → Fin N := fun k => ⟨k.val, h4D ▸ k.isLt⟩
    let castN_inv : Fin N → Fin (2 * (2 * D)) := fun k => ⟨k.val, h4D.symm ▸ k.isLt⟩
    let π2 : Fin (2 * (2 * D)) → Fin (2 * (2 * D)) := fun k => castN_inv (ringCopyPerm ms (castN k))
    let π2_inv : Fin (2 * (2 * D)) → Fin (2 * (2 * D)) := fun k => castN_inv (ringCopyPermInv ms (castN k))
    have hπL : ∀ k, π2_inv (π2 k) = k := fun k => by
      ext; dsimp [π2, π2_inv, castN, castN_inv]
      have h1 := congrArg Fin.val (ringCopyPerm_left_inv ms (castN k))
      exact h1
    have hπR : ∀ k, π2 (π2_inv k) = k := fun k => by
      ext; dsimp [π2, π2_inv, castN, castN_inv]
      have h1 := congrArg Fin.val (ringCopyPerm_right_inv ms (castN k))
      exact h1
    have hStep1 : phaseSum (forrelationPhase (ringCopyRowFn ms)
          (fun y => bentMatching (2 * D) (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩)))) =
        (2 ^ (2 * D) : Int) * phaseSum (fun x : Fin N → Bool =>
          xor (ringCopyRowFn ms x) (bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩)))) := by
      let f2 : (Fin (2 * (2 * D)) → Bool) → Bool := fun x => ringCopyRowFn ms (fun k => x (castN_inv k))
      have hforr := forrelation_with_permuted_bent π2 π2_inv hπL hπR f2
      -- Transport `phaseSum` along `2 * (2 * D) = N` via `castN`
      have hcast_cube : ∀ (n1 n2 : Nat) (h : n1 = n2) (F : (Fin n2 → Bool) → Int),
          cubeSum (fun x : Fin n1 → Bool => F (fun k => x ⟨k.val, h.symm ▸ k.isLt⟩)) = cubeSum F := by
        intro n1 n2 h F; subst h; rfl
      have hlhs : phaseSum (forrelationPhase f2 (fun y => bentMatching (2 * D) (fun k => y (π2 k)))) =
          phaseSum (forrelationPhase (ringCopyRowFn ms)
            (fun y => bentMatching (2 * D) (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩)))) := by
        unfold phaseSum forrelationPhase
        rw [cubeSum_appendVec (fun x y => bsign (xor (xor (f2 x) (bitVecDot x y)) (bentMatching (2 * D) (fun k => y (π2 k))))),
            cubeSum_appendVec (fun x y => bsign (xor (xor (ringCopyRowFn ms x) (bitVecDot x y))
              (bentMatching (2 * D) (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩)))))]
        rw [← hcast_cube (2 * (2 * D)) N h4D
          (fun x : Fin N → Bool => cubeSum (fun y : Fin N → Bool =>
            bsign (xor (xor (ringCopyRowFn ms x) (bitVecDot x y))
                       (bentMatching (2 * D) (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩))))))]
        congr 1; funext x
        rw [← hcast_cube (2 * (2 * D)) N h4D]
        congr 1; funext y
        congr 1; congr 1
        · congr 1
          have hdot : bitVecDot x y =
              bitVecDot (fun k : Fin N => x (castN_inv k)) (fun k : Fin N => y (castN_inv k)) := by
            unfold bitVecDot
            have hxor : ∀ (a b : Nat) (h : a = b) (p : Fin a → Bool),
                finXor p = finXor (fun k : Fin b => p ⟨k.val, h.symm ▸ k.isLt⟩) := by
              intro a b h p; subst h; rfl
            exact hxor (2 * (2 * D)) N h4D _
          exact hdot
      have hrhs : phaseSum (fun x => xor (f2 x) (bentMatching (2 * D) (fun k => x (π2 k)))) =
          phaseSum (fun x : Fin N → Bool =>
            xor (ringCopyRowFn ms x) (bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩)))) := by
        unfold phaseSum
        exact hcast_cube (2 * (2 * D)) N h4D (fun x : Fin N → Bool =>
          bsign (xor (ringCopyRowFn ms x) (bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩)))))
      rw [← hlhs, hforr, hrhs]
    rw [hStep1]
    -- Step 2: Re-coordinate `x : Fin N → Bool` into `(u, w, t, s) : (Fin D → Bool)^4`!
    let pack : (Fin (((D + D) + D) + D) → Bool) → (Fin N → Bool) := fun z k =>
      let u := splitLeft (splitLeft (splitLeft z))
      let w := splitRight (splitLeft (splitLeft z))
      let t := splitRight (splitLeft z)
      let s := splitRight z
      if hk : k.val < D then w ⟨k.val, hk⟩
      else
        let e : Fin D := ⟨(k.val - D) / 3, by omega⟩
        if (k.val - D) % 3 = 0 then u e
        else if (k.val - D) % 3 = 1 then t e
        else s e
    let unpack : (Fin N → Bool) → (Fin (((D + D) + D) + D) → Bool) := fun x =>
      appendVec
        (appendVec
          (appendVec (fun e : Fin D => x ⟨D + 3 * e.val, by omega⟩)
                     (fun e : Fin D => x ⟨e.val, by omega⟩))
          (fun e : Fin D => x ⟨D + 3 * e.val + 1, by omega⟩))
        (fun e : Fin D => x ⟨D + 3 * e.val + 2, by omega⟩)
    have hpack_L : ∀ z, unpack (pack z) = z := by
      intro z
      have hsplit_eta : ∀ {a b : Nat} (v : Fin (a + b) → Bool), appendVec (splitLeft v) (splitRight v) = v := by
        intro a b v; funext k; unfold appendVec splitLeft splitRight
        by_cases hk : k.val < a
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only [Fin.natAdd]; omega
      have hu : (fun e : Fin D => pack z ⟨D + 3 * e.val, by omega⟩) = splitLeft (splitLeft (splitLeft z)) := by
        funext e; dsimp only [pack]
        have hge : ¬ (D + 3 * e.val < D) := by omega
        have hsub : D + 3 * e.val - D = 3 * e.val := by omega
        have hrem : (3 * e.val) % 3 = 0 := by omega
        simp only [hge, ↓reduceDIte, hsub, hrem, ↓reduceIte]
        congr 1; ext; dsimp only; omega
      have hw : (fun e : Fin D => pack z ⟨e.val, by omega⟩) = splitRight (splitLeft (splitLeft z)) := by
        funext e; dsimp only [pack]; simp [e.isLt]
      have ht : (fun e : Fin D => pack z ⟨D + 3 * e.val + 1, by omega⟩) = splitRight (splitLeft z) := by
        funext e; dsimp only [pack]
        have hge : ¬ (D + 3 * e.val + 1 < D) := by omega
        have hsub : D + 3 * e.val + 1 - D = 3 * e.val + 1 := by omega
        have hrem1 : (3 * e.val + 1) % 3 = 1 := by omega
        simp only [hge, ↓reduceDIte, hsub, hrem1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        congr 1; ext; dsimp only; omega
      have hs : (fun e : Fin D => pack z ⟨D + 3 * e.val + 2, by omega⟩) = splitRight z := by
        funext e; dsimp only [pack]
        have hge : ¬ (D + 3 * e.val + 2 < D) := by omega
        have hsub : D + 3 * e.val + 2 - D = 3 * e.val + 2 := by omega
        have hrem0 : (3 * e.val + 2) % 3 ≠ 0 := by omega
        have hrem1 : (3 * e.val + 2) % 3 ≠ 1 := by omega
        simp only [hge, ↓reduceDIte, hsub, hrem0, hrem1, ↓reduceIte]
        congr 1; ext; dsimp only; omega
      dsimp only [unpack]
      rw [hu, hw, ht, hs, hsplit_eta, hsplit_eta, hsplit_eta]
    have hpack_R : ∀ x, pack (unpack x) = x := by
      intro x; funext k; dsimp only [pack, unpack]
      rw [splitRight_appendVec, splitLeft_appendVec, splitRight_appendVec,
          splitLeft_appendVec, splitRight_appendVec, splitLeft_appendVec]
      by_cases hk : k.val < D
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        have hmod : (k.val - D) % 3 = 0 ∨ (k.val - D) % 3 = 1 ∨ (k.val - D) % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · simp only [hm, ↓reduceIte]; congr 1; ext; dsimp only; omega
        · simp only [hm, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; congr 1; ext; dsimp only; omega
        · simp only [hm, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; congr 1; ext; dsimp only; omega
    have hsum_x : phaseSum (fun x : Fin N → Bool =>
          xor (ringCopyRowFn ms x) (bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩)))) =
        (2 ^ (2 * D) : Int) * phaseSum (evalPoly3 ms) := by
      unfold phaseSum
      have hN4 : (((D + D) + D) + D) = N := by dsimp [N]; omega
      let σ : (Fin (((D + D) + D) + D) → Bool) → (Fin (((D + D) + D) + D) → Bool) :=
        fun z => unpack (fun k => z ⟨k.val, hN4.symm ▸ k.isLt⟩)
      -- Simply transport via `hN4` + `cubeSum_bijection` on `Fin (((D+D)+D)+D) → Bool`!
      have hcast_sum : cubeSum (fun x : Fin N → Bool =>
            bsign (xor (ringCopyRowFn ms x)
                       (bentMatching (2 * D) (fun k => x (ringCopyPerm ms ⟨k.val, by omega⟩))))) =
          cubeSum (fun z : Fin (((D + D) + D) + D) → Bool =>
            bsign (xor (ringCopyRowFn ms (pack z))
                       (bentMatching (2 * D) (fun k => pack z (ringCopyPerm ms ⟨k.val, by omega⟩))))) := by
        have hc : ∀ (n1 n2 : Nat) (h : n1 = n2) (p : (Fin n1 → Bool) → (Fin n2 → Bool))
            (q : (Fin n2 → Bool) → (Fin n1 → Bool))
            (hL : ∀ z, q (p z) = z) (hR : ∀ x, p (q x) = x) (F : (Fin n2 → Bool) → Int),
            cubeSum F = cubeSum (fun z => F (p z)) := by
          intro n1 n2 h p q hL hR F; subst h; exact (cubeSum_bijection p q hL hR F).symm
        exact hc (((D + D) + D) + D) N hN4 pack unpack hpack_L hpack_R _
      rw [hcast_sum]
      -- Simplify integrand on `pack z` and split via `cubeSum_appendVec` × 3!
      have hint : ∀ z : Fin (((D + D) + D) + D) → Bool,
          let u := splitLeft (splitLeft (splitLeft z))
          let w := splitRight (splitLeft (splitLeft z))
          let t := splitRight (splitLeft z)
          let s := splitRight z
          bsign (xor (ringCopyRowFn ms (pack z))
                     (bentMatching (2 * D) (fun k => pack z (ringCopyPerm ms ⟨k.val, by omega⟩)))) =
          bsign (evalLeafMono3 ms w) *
            bsign (bitVecDot t (fun e => xor (u e) (u (nextSameVar (occVar ms) e)))) *
            bsign (bitVecDot s (fun e => xor (u e) (w e))) := by
        intro z u w t s
        rw [bentMatching_ringCopyPerm ms (pack z)]
        unfold ringCopyRowFn
        have hu : ∀ e : Fin D, pack z ⟨D + 3 * e.val, by omega⟩ = u e := by
          intro e; dsimp only [pack, u]
          have hge : ¬ (D + 3 * e.val < D) := by omega
          have hsub : D + 3 * e.val - D = 3 * e.val := by omega
          have hrem : (3 * e.val) % 3 = 0 := by omega
          simp only [hge, ↓reduceDIte, hsub, hrem, ↓reduceIte]
          congr 1; ext; dsimp only; omega
        have hw : (fun e : Fin D => pack z ⟨e.val, by omega⟩) = w := by
          funext e; dsimp only [pack, w]; simp [e.isLt]
        have ht : ∀ e : Fin D, pack z ⟨D + 3 * e.val + 1, by omega⟩ = t e := by
          intro e; dsimp only [pack, t]
          have hge : ¬ (D + 3 * e.val + 1 < D) := by omega
          have hsub : D + 3 * e.val + 1 - D = 3 * e.val + 1 := by omega
          have hrem1 : (3 * e.val + 1) % 3 = 1 := by omega
          simp only [hge, ↓reduceDIte, hsub, hrem1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          congr 1; ext; dsimp only; omega
        have hs : ∀ e : Fin D, pack z ⟨D + 3 * e.val + 2, by omega⟩ = s e := by
          intro e; dsimp only [pack, s]
          have hge : ¬ (D + 3 * e.val + 2 < D) := by omega
          have hsub : D + 3 * e.val + 2 - D = 3 * e.val + 2 := by omega
          have hrem0 : (3 * e.val + 2) % 3 ≠ 0 := by omega
          have hrem1 : (3 * e.val + 2) % 3 ≠ 1 := by omega
          simp only [hge, ↓reduceDIte, hsub, hrem0, hrem1, ↓reduceIte]
          congr 1; ext; dsimp only; omega
        have hcomb :
            xor (finXor (fun e : Fin D =>
                  pack z ⟨D + 3 * e.val, by omega⟩ &&
                  xor (pack z ⟨D + 3 * e.val + 1, by omega⟩) (pack z ⟨D + 3 * e.val + 2, by omega⟩)))
                (finXor (fun e : Fin D =>
                  xor (pack z ⟨D + 3 * e.val + 1, by omega⟩ &&
                       pack z ⟨D + 3 * (nextSameVar (occVar ms) e).val, by have := (nextSameVar (occVar ms) e).isLt; omega⟩)
                      (pack z ⟨D + 3 * e.val + 2, by omega⟩ && pack z ⟨e.val, by omega⟩))) =
            xor (bitVecDot t (fun e => xor (u e) (u (nextSameVar (occVar ms) e))))
                (bitVecDot s (fun e => xor (u e) (w e))) := by
          unfold bitVecDot
          rw [← finXor_xor, ← finXor_xor]
          apply finXor_congr; intro e
          have hwe : pack z ⟨e.val, by omega⟩ = w e := congrFun hw e
          rw [hu e, hu (nextSameVar (occVar ms) e), ht e, hs e, hwe]
          dsimp only
          cases u e <;> cases u (nextSameVar (occVar ms) e) <;> cases w e <;> cases t e <;> cases s e <;> rfl
        dsimp only
        rw [hw, bsign_xor, bsign_xor]
        have h2 : bsign (finXor (fun e : Fin D =>
              pack z ⟨D + 3 * e.val, by omega⟩ &&
              xor (pack z ⟨D + 3 * e.val + 1, by omega⟩) (pack z ⟨D + 3 * e.val + 2, by omega⟩))) *
            bsign (finXor (fun e : Fin D =>
              xor (pack z ⟨D + 3 * e.val + 1, by omega⟩ &&
                   pack z ⟨D + 3 * (nextSameVar (occVar ms) e).val, by have := (nextSameVar (occVar ms) e).isLt; omega⟩)
                  (pack z ⟨D + 3 * e.val + 2, by omega⟩ && pack z ⟨e.val, by omega⟩))) =
            bsign (bitVecDot t (fun e => xor (u e) (u (nextSameVar (occVar ms) e)))) *
            bsign (bitVecDot s (fun e => xor (u e) (w e))) := by
          rw [← bsign_xor, hcomb, bsign_xor]
        rw [Int.mul_assoc, h2, ← Int.mul_assoc]
      have hrew : (fun z : Fin (((D + D) + D) + D) → Bool =>
            bsign (xor (ringCopyRowFn ms (pack z))
                       (bentMatching (2 * D) (fun k => pack z (ringCopyPerm ms ⟨k.val, by omega⟩))))) =
          (fun z =>
            bsign (evalLeafMono3 ms (splitRight (splitLeft (splitLeft z)))) *
            bsign (bitVecDot (splitRight (splitLeft z))
              (fun e => xor (splitLeft (splitLeft (splitLeft z)) e)
                            (splitLeft (splitLeft (splitLeft z)) (nextSameVar (occVar ms) e)))) *
            bsign (bitVecDot (splitRight z)
              (fun e => xor (splitLeft (splitLeft (splitLeft z)) e)
                            (splitRight (splitLeft (splitLeft z)) e)))) := funext hint
      rw [hrew, cubeSum_appendVec (fun z1 s =>
            bsign (evalLeafMono3 ms (splitRight (splitLeft z1))) *
            bsign (bitVecDot (splitRight z1)
              (fun e => xor (splitLeft (splitLeft z1) e)
                            (splitLeft (splitLeft z1) (nextSameVar (occVar ms) e)))) *
            bsign (bitVecDot s (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e))))]
      -- Sum out `s` using `phaseSum_bitVecDot`!
      have hs_sum : ∀ z1 : Fin ((D + D) + D) → Bool,
          cubeSum (fun s : Fin D → Bool =>
            bsign (evalLeafMono3 ms (splitRight (splitLeft z1))) *
            bsign (bitVecDot (splitRight z1)
              (fun e => xor (splitLeft (splitLeft z1) e)
                            (splitLeft (splitLeft z1) (nextSameVar (occVar ms) e)))) *
            bsign (bitVecDot s (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e)))) =
          (2 ^ D : Int) *
            (if splitRight (splitLeft z1) = splitLeft (splitLeft z1) then
               bsign (evalLeafMono3 ms (splitLeft (splitLeft z1))) *
               bsign (bitVecDot (splitRight z1)
                 (fun e => xor (splitLeft (splitLeft z1) e)
                               (splitLeft (splitLeft z1) (nextSameVar (occVar ms) e))))
             else 0) := by
        intro z1
        rw [cubeSum_mul_left]
        have hdot : cubeSum (fun s : Fin D → Bool =>
            bsign (bitVecDot s (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e)))) =
            if (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e)) = vecZero
            then (2 ^ D : Int) else 0 := phaseSum_bitVecDot _
        rw [hdot]
        by_cases hw : splitRight (splitLeft z1) = splitLeft (splitLeft z1)
        · have hz : (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e)) = vecZero := by
            funext e; rw [hw]; unfold vecZero zeroVec; cases splitLeft (splitLeft z1) e <;> rfl
          rw [hz]; simp only [hw, ↓reduceIte]; exact Int.mul_comm _ _
        · have hnz : (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e)) ≠ vecZero := by
            intro h; apply hw; funext e
            have he := congrFun h e; unfold vecZero zeroVec at he
            cases h1 : splitLeft (splitLeft z1) e <;> cases h2 : splitRight (splitLeft z1) e <;> simp [h1, h2] at he ⊢
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]; simp only [hw, ↓reduceIte, Int.mul_zero]
      have hhs : (fun z1 : Fin ((D + D) + D) → Bool =>
            cubeSum (fun s : Fin D → Bool =>
              bsign (evalLeafMono3 ms (splitRight (splitLeft z1))) *
              bsign (bitVecDot (splitRight z1)
                (fun e => xor (splitLeft (splitLeft z1) e)
                              (splitLeft (splitLeft z1) (nextSameVar (occVar ms) e)))) *
              bsign (bitVecDot s (fun e => xor (splitLeft (splitLeft z1) e) (splitRight (splitLeft z1) e))))) =
          (fun z1 => (2 ^ D : Int) *
            (if splitRight (splitLeft z1) = splitLeft (splitLeft z1) then
               bsign (evalLeafMono3 ms (splitLeft (splitLeft z1))) *
               bsign (bitVecDot (splitRight z1)
                 (fun e => xor (splitLeft (splitLeft z1) e)
                               (splitLeft (splitLeft z1) (nextSameVar (occVar ms) e))))
             else 0)) := funext hs_sum
      rw [hhs, cubeSum_mul_left]
      rw [cubeSum_appendVec (fun z2 t =>
            if splitRight z2 = splitLeft z2 then
              bsign (evalLeafMono3 ms (splitLeft z2)) *
              bsign (bitVecDot t (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))))
            else 0)]
      -- Sum out `t` using `phaseSum_bitVecDot`!
      have ht_sum : ∀ z2 : Fin (D + D) → Bool,
          cubeSum (fun t : Fin D → Bool =>
            if splitRight z2 = splitLeft z2 then
              bsign (evalLeafMono3 ms (splitLeft z2)) *
              bsign (bitVecDot t (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))))
            else 0) =
          (2 ^ D : Int) *
            (if splitRight z2 = splitLeft z2 then
               if (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))) = vecZero then
                 bsign (evalLeafMono3 ms (splitLeft z2))
               else 0
             else 0) := by
        intro z2
        by_cases hw : splitRight z2 = splitLeft z2
        · simp only [hw, ↓reduceIte, cubeSum_mul_left]
          have hdot : cubeSum (fun t : Fin D → Bool =>
              bsign (bitVecDot t (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))))) =
              if (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))) = vecZero
              then (2 ^ D : Int) else 0 := phaseSum_bitVecDot _
          rw [hdot]
          by_cases hinv : (fun e => xor (splitLeft z2 e) (splitLeft z2 (nextSameVar (occVar ms) e))) = vecZero
          · simp only [hinv, ↓reduceIte]; poly_ring_r
          · simp only [hinv, ↓reduceIte, Int.mul_zero]
        · simp only [hw, ↓reduceIte, cubeSum_zero_const, Int.mul_zero]
      have hht := funext ht_sum
      rw [hht, cubeSum_mul_left]
      rw [cubeSum_appendVec (fun u w =>
            if w = u then
              if (fun e => xor (u e) (u (nextSameVar (occVar ms) e))) = vecZero then
                bsign (evalLeafMono3 ms u)
              else 0
            else 0)]
      -- Sum out `w` using `cubeSum_single`!
      have hw_sum : ∀ u : Fin D → Bool,
          cubeSum (fun w : Fin D → Bool =>
            if w = u then
              if (fun e => xor (u e) (u (nextSameVar (occVar ms) e))) = vecZero then
                bsign (evalLeafMono3 ms u)
              else 0
            else 0) =
          if (fun e => xor (u e) (u (nextSameVar (occVar ms) e))) = vecZero then
            bsign (evalLeafMono3 ms u)
          else 0 := fun u => cubeSum_single u _
      have hhw := funext hw_sum
      rw [hhw]
      -- Step 3: Double-sum collapse of fiber-constant `u` onto `z : Fin v → Bool`!
      have hdouble :
          cubeSum (fun u : Fin D → Bool =>
            if (fun e => xor (u e) (u (nextSameVar (occVar ms) e))) = vecZero then
              bsign (evalLeafMono3 ms u)
            else 0) =
          cubeSum (fun z : Fin v → Bool => bsign (evalPoly3 ms z)) := by
        have h1 : cubeSum (fun z : Fin v → Bool => bsign (evalPoly3 ms z)) =
            cubeSum (fun z : Fin v → Bool => cubeSum (fun u : Fin D → Bool =>
              if u = (fun e => z (occVar ms e)) then bsign (evalLeafMono3 ms u) else 0)) := by
          congr 1; funext z
          have hpt : (fun u : Fin D → Bool =>
              if u = (fun e => z (occVar ms e)) then bsign (evalLeafMono3 ms u) else 0) =
              (fun u => if u = (fun e => z (occVar ms e)) then
                bsign (evalLeafMono3 ms (fun e => z (occVar ms e))) else 0) := by
            funext u; by_cases hu : u = fun e => z (occVar ms e)
            · rw [hu, ite_eq_left rfl]
            · rw [ite_eq_right hu, ite_eq_right hu]
          rw [hpt, cubeSum_single (fun e => z (occVar ms e)) (bsign (evalLeafMono3 ms (fun e => z (occVar ms e)))),
              evalLeafMono3_pullback]
        rw [h1, cubeSum_comm]
        congr 1; funext u
        by_cases hinv : (fun e => xor (u e) (u (nextSameVar (occVar ms) e))) = vecZero
        · simp only [hinv, ↓reduceIte]
          have hu_inv : ∀ e : Fin D, u e = u (nextSameVar (occVar ms) e) := by
            intro e
            have he := congrFun hinv e; unfold vecZero zeroVec at he
            cases h1 : u e <;> cases h2 : u (nextSameVar (occVar ms) e) <;> simp [h1, h2] at he ⊢
          -- Construct unique `z0 : Fin v → Bool` via `findMinFin` (100% constructive, zero Choice!)
          let z0 : Fin v → Bool := fun i =>
            match findMinFin (fun e : Fin D => decide (occVar ms e = i)) D (Nat.le_refl D) with
            | some e0 => u e0
            | none => false
          have hz0_eq : u = (fun e => z0 (occVar ms e)) := by
            funext e
            dsimp only [z0]
            cases hm : findMinFin (fun e' : Fin D => decide (occVar ms e' = occVar ms e)) D (Nat.le_refl D) with
            | none =>
                exfalso
                have hf := findMinFin_none_spec _ D (Nat.le_refl D) hm e e.isLt
                simp at hf
            | some e0 =>
                have hp := (findMinFin_some_spec _ D (Nat.le_refl D) e0 hm).2.1
                simp only [decide_eq_true_eq] at hp
                exact const_on_fiber_of_nextSameVar_inv (occVar ms) u hu_inv e e0 hp.symm
          have huniq : ∀ z : Fin v → Bool, (u = fun e => z (occVar ms e)) ↔ z = z0 := by
            intro z; constructor
            · intro hzu; funext i
              obtain ⟨e, he⟩ := hocc i
              have h1 := congrFun hzu e
              have h2 := congrFun hz0_eq e
              rw [he] at h1 h2; rw [← h1, h2]
            · intro hzz; subst hzz; exact hz0_eq
          have hrewz : (fun z : Fin v → Bool => if u = (fun e => z (occVar ms e)) then bsign (evalLeafMono3 ms u) else 0) =
              (fun z : Fin v → Bool => if z = z0 then bsign (evalLeafMono3 ms u) else 0) := by
            funext z; by_cases hz : z = z0
            · simp [hz, (huniq z).mpr hz]
            · have hne : u ≠ fun e => z (occVar ms e) := fun h => hz ((huniq z).mp h)
              simp [hz, hne]
          rw [hrewz, cubeSum_single]
        · simp only [hinv, ↓reduceIte]
          have hall0 : (fun z : Fin v → Bool => if u = (fun e => z (occVar ms e)) then bsign (evalLeafMono3 ms u) else 0) =
              (fun _ => 0) := by
            funext z
            have hne : u ≠ fun e => z (occVar ms e) := by
              intro h; apply hinv; funext e; rw [h]; dsimp only
              rw [varOf_nextSameVar (occVar ms) e]
              unfold vecZero zeroVec; cases z (occVar ms e) <;> rfl
            simp [hne]
          rw [hall0, cubeSum_zero_const]
      rw [hdouble, ← Int.mul_assoc, ← Int.pow_add]
      have h2D : D + D = 2 * D := by omega
      rw [h2D]
    rw [hsum_x, ← Int.mul_assoc, ← Int.pow_add]
    have h4 : 2 * D + 2 * D = N := by dsimp [N]; omega
    rw [h4]
  refine ⟨hmain, ?_⟩
  rw [hmain]
  congr 1
  exact cubeSum_eq_finSum (fun z => bsign (evalPoly3 ms z))

/-! #### Universal Bridge from `CubicHypergraph v` & `WhiteBoxForrelation` Echo Circuits -/

/-- Compile every active monomial of `H : CubicHypergraph v` (plus cancelling linear pairs
    `[.lin i, .lin i]` for every `i : Fin v` so every variable has `d_i ≥ 2 ≥ 1`) into `List (Mono3 v)`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => Fin.last n :: (finList n).map Fin.castSucc

theorem mem_finList : {n : Nat} → (i : Fin n) → i ∈ finList n
  | 0, i => i.elim0
  | n + 1, i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [finList]
      · simp only [finList, List.mem_cons, List.mem_map]
        right; exact ⟨j, mem_finList j, rfl⟩

private theorem evalPoly3_append {v : Nat} (ms1 ms2 : List (Mono3 v)) (z : Fin v → Bool) :
    evalPoly3 (ms1 ++ ms2) z = xor (evalPoly3 ms1 z) (evalPoly3 ms2 z) := by
  induction ms1 with
  | nil => simp [evalPoly3]
  | cons m ms1 ih =>
      simp only [List.cons_append, evalPoly3, ih]
      cases m.eval z <;> cases evalPoly3 ms1 z <;> cases evalPoly3 ms2 z <;> rfl

/-- Cancelling dummy linear pairs `[.lin i, .lin i]` for all `i : Fin v` ensuring every variable occurs. -/
def dummyOccMonos (v : Nat) : List (Mono3 v) :=
  (finList v).flatMap (fun i => [.lin i, .lin i])

private theorem evalPoly3_dummyOccMonos {v : Nat} (z : Fin v → Bool) :
    evalPoly3 (dummyOccMonos v) z = false := by
  have hgen : ∀ (ls : List (Fin v)), evalPoly3 (ls.flatMap (fun i => [.lin i, .lin i])) z = false := by
    intro ls; induction ls with
    | nil => rfl
    | cons i ls ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, evalPoly3, Mono3.eval, ih]
        cases z i <;> rfl
  exact hgen (finList v)

private theorem polyArity_append {v : Nat} (ms1 ms2 : List (Mono3 v)) :
    polyArity (ms1 ++ ms2) = polyArity ms1 + polyArity ms2 := by
  induction ms1 with
  | nil => simp [polyArity]
  | cons m ms ih => simp only [List.cons_append, polyArity, ih]; omega

private theorem occVar_append_left {v : Nat} (ms1 ms2 : List (Mono3 v)) (e : Fin (polyArity ms1)) :
    occVar (ms1 ++ ms2) ⟨e.val, by rw [polyArity_append]; have := e.isLt; omega⟩ = occVar ms1 e := by
  induction ms1 with
  | nil => exact e.elim0
  | cons m ms ih =>
      cases m with
      | lin a =>
          simp only [List.cons_append, occVar]
          by_cases h0 : e.val = 0
          · simp [h0]
          · simp only [h0, ↓reduceDIte]
            exact ih ⟨e.val - 1, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩
      | quad a b =>
          simp only [List.cons_append, occVar]
          by_cases h0 : e.val = 0
          · simp [h0]
          · by_cases h1 : e.val = 1
            · simp [h1]
            · simp only [h0, h1, ↓reduceDIte]
              exact ih ⟨e.val - 2, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩
      | cub a b c =>
          simp only [List.cons_append, occVar]
          by_cases h0 : e.val = 0
          · simp [h0]
          · by_cases h1 : e.val = 1
            · simp [h1]
            · by_cases h2 : e.val = 2
              · simp [h2]
              · simp only [h0, h1, h2, ↓reduceDIte]
                exact ih ⟨e.val - 3, by have := e.isLt; simp only [polyArity, Mono3.arity] at *; omega⟩

/-- Extract all active linear, quadratic, and cubic monomials from `H : CubicHypergraph v`,
    prefixed by `dummyOccMonos v` so every variable has `d_i ≥ 2 ≥ 1`. -/
def hypergraphToMonos {v : Nat} (H : CubicHypergraph v) : List (Mono3 v) :=
  dummyOccMonos v ++
  ((finList v).filterMap (fun i => if H.lin i then some (.lin i) else none)) ++
  ((finList v).flatMap (fun i => (finList v).filterMap (fun j => if H.quad i j then some (.quad i j) else none))) ++
  ((finList v).flatMap (fun i => (finList v).flatMap (fun j =>
    (finList v).filterMap (fun k => if H.cub i j k then some (.cub i j k) else none))))

private theorem evalPoly3_filterMap_finList {v n : Nat} (p : Fin n → Bool) (f : Fin n → Mono3 v)
    (z : Fin v → Bool) :
    evalPoly3 ((finList n).filterMap (fun i => if p i then some (f i) else none)) z =
      finXor (fun i : Fin n => p i && (f i).eval z) := by
  have hgen : ∀ (k : Nat) (q : Fin k → Bool) (g : Fin k → Mono3 v),
      evalPoly3 ((finList k).filterMap (fun i => if q i then some (g i) else none)) z =
        finXor (fun i : Fin k => q i && (g i).eval z) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro q g
        simp only [finList, List.filterMap_cons, finXor]
        have hmap : List.filterMap (fun i : Fin (k + 1) => if q i then some (g i) else none)
              ((finList k).map Fin.castSucc) =
            (finList k).filterMap (fun i : Fin k => if q i.castSucc then some (g i.castSucc) else none) := by
          have hfm : ∀ {α β γ : Type} (h : α → β) (r : β → Option γ) (l : List α),
              List.filterMap r (l.map h) = l.filterMap (fun a => r (h a)) := by
            intro α β γ h r l; induction l with
            | nil => rfl
            | cons a l ihl =>
                simp only [List.map_cons, List.filterMap_cons]
                cases r (h a) <;> simp [ihl]
          exact hfm Fin.castSucc _ (finList k)
        cases hq : q (Fin.last k)
        · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [hmap, ih (fun i => q i.castSucc) (fun i => g i.castSucc)]
        · simp only [Bool.true_and, ↓reduceIte, evalPoly3]
          rw [hmap, ih (fun i => q i.castSucc) (fun i => g i.castSucc)]
          cases (g (Fin.last k)).eval z <;>
            cases finXor (fun i : Fin k => q i.castSucc && (g i.castSucc).eval z) <;> rfl
  exact hgen n p f

private theorem evalPoly3_flatMap_finList {v n : Nat} (F : Fin n → List (Mono3 v)) (z : Fin v → Bool) :
    evalPoly3 ((finList n).flatMap F) z = finXor (fun i : Fin n => evalPoly3 (F i) z) := by
  have hgen : ∀ (k : Nat) (G : Fin k → List (Mono3 v)),
      evalPoly3 ((finList k).flatMap G) z = finXor (fun i : Fin k => evalPoly3 (G i) z) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro G
        simp only [finList, List.flatMap_cons, evalPoly3_append, finXor]
        have hmap : List.flatMap G ((finList k).map Fin.castSucc) =
            (finList k).flatMap (fun i : Fin k => G i.castSucc) := by
          have hfm : ∀ {α β γ : Type} (h : α → β) (r : β → List γ) (l : List α),
              List.flatMap r (l.map h) = l.flatMap (fun a => r (h a)) := by
            intro α β γ h r l; induction l with
            | nil => rfl
            | cons a l ihl => simp [List.map_cons, List.flatMap_cons, ihl]
          exact hfm Fin.castSucc G (finList k)
        rw [hmap, ih (fun i => G i.castSucc)]
        cases evalPoly3 (G (Fin.last k)) z <;>
          cases finXor (fun i : Fin k => evalPoly3 (G i.castSucc) z) <;> rfl
  exact hgen n F

theorem evalPoly3_hypergraphToMonos {v : Nat} (H : CubicHypergraph v) (z : Fin v → Bool) :
    evalPoly3 (hypergraphToMonos H) z = xor H.c0 (H.eval z) := by
  unfold hypergraphToMonos CubicHypergraph.eval evalCubic evalLin evalQuad evalCubHomog
  simp only [evalPoly3_append, evalPoly3_dummyOccMonos, Bool.false_xor]
  rw [evalPoly3_filterMap_finList]
  rw [evalPoly3_flatMap_finList]
  have hq : (fun i : Fin v => evalPoly3
      ((finList v).filterMap (fun j => if H.quad i j then some (.quad i j) else none)) z) =
      (fun i : Fin v => finXor (fun j : Fin v => H.quad i j && z i && z j)) := by
    funext i; rw [evalPoly3_filterMap_finList]
    apply finXor_congr; intro j; simp only [Mono3.eval]
    cases H.quad i j <;> cases z i <;> cases z j <;> rfl
  rw [hq, evalPoly3_flatMap_finList]
  have hc : (fun i : Fin v => evalPoly3
      ((finList v).flatMap (fun j =>
        (finList v).filterMap (fun k => if H.cub i j k then some (.cub i j k) else none))) z) =
      (fun i : Fin v => finXor (fun j : Fin v => finXor (fun k : Fin v => H.cub i j k && z i && z j && z k))) := by
    funext i; rw [evalPoly3_flatMap_finList]
    apply finXor_congr; intro j; rw [evalPoly3_filterMap_finList]
    apply finXor_congr; intro k; simp only [Mono3.eval]
    cases H.cub i j k <;> cases z i <;> cases z j <;> cases z k <;> rfl
  rw [hc]
  have hl : (fun i : Fin v => H.lin i && (Mono3.lin i).eval z) = (fun i : Fin v => H.lin i && z i) := rfl
  rw [hl]
  cases H.c0 <;>
    cases finXor (fun i => H.lin i && z i) <;>
    cases finXor (fun i => finXor (fun j => H.quad i j && z i && z j)) <;>
    cases finXor (fun i => finXor (fun j => finXor (fun k => H.cub i j k && z i && z j && z k))) <;> rfl

theorem hypergraphToMonos_all_vars_occur {v : Nat} (H : CubicHypergraph v) (i : Fin v) :
    ∃ e : Fin (polyArity (hypergraphToMonos H)), occVar (hypergraphToMonos H) e = i := by
  have hdummy : ∀ (ls : List (Fin v)), i ∈ ls →
      ∃ e : Fin (polyArity (ls.flatMap (fun j => [.lin j, .lin j]))),
        occVar (ls.flatMap (fun j => [.lin j, .lin j])) e = i := by
    intro ls hmem; induction ls with
    | nil => cases hmem
    | cons a ls ih =>
        simp only [List.mem_cons] at hmem
        have hflat : (a :: ls).flatMap (fun j => [Mono3.lin j, Mono3.lin j]) =
            Mono3.lin a :: Mono3.lin a :: ls.flatMap (fun j => [Mono3.lin j, Mono3.lin j]) := rfl
        rw [hflat]
        rcases hmem with rfl | htail
        · refine ⟨⟨0, by simp only [polyArity, Mono3.arity]; omega⟩, ?_⟩
          simp [occVar]
        · obtain ⟨e, he⟩ := ih htail
          refine ⟨⟨2 + e.val, by have := e.isLt; simp only [polyArity, Mono3.arity]; omega⟩, ?_⟩
          simp only [occVar]
          have h0 : 2 + e.val ≠ 0 := by omega
          have h1 : 2 + e.val - 1 ≠ 0 := by omega
          simp only [h0, h1, ↓reduceDIte]
          have heq : (⟨2 + e.val - 1 - 1, by have := e.isLt; omega⟩ : Fin (polyArity (ls.flatMap fun j => [Mono3.lin j, Mono3.lin j]))) = e := by
            ext; dsimp only; omega
          rw [heq, he]
  obtain ⟨e0, he0⟩ := hdummy (finList v) (mem_finList i)
  unfold hypergraphToMonos
  rw [List.append_assoc, List.append_assoc]
  let e0' : Fin (polyArity (dummyOccMonos v)) := e0
  have he0' : occVar (dummyOccMonos v) e0' = i := he0
  refine ⟨⟨e0'.val, by rw [polyArity_append]; have := e0'.isLt; omega⟩, ?_⟩
  rw [occVar_append_left (dummyOccMonos v) _ e0', he0']

/-- Flip the output bit of any ROBP by a constant `c : Bool` (preserving width identically!). -/
def ROBP.xorConst {n w : Nat} (P : ROBP n w) (c : Bool) : ROBP n w where
  start := P.start
  step := P.step
  accept := fun s => xor c (P.accept s)

theorem ROBP.eval_xorConst {n w : Nat} (P : ROBP n w) (c : Bool) (x : Fin n → Bool) :
    (P.xorConst c).eval x = xor c (P.eval x) := by
  unfold ROBP.eval ROBP.run
  have hrun : (P.xorConst c).runFrom P.start x = P.runFrom P.start x :=
    ROBP.runFrom_step_congr (P := P.xorConst c) (Q := P) (fun _ _ _ => rfl) P.start x
  change xor c (P.accept ((P.xorConst c).runFrom P.start x)) = xor c (P.accept (P.runFrom P.start x))
  rw [hrun]

/-- **Universal `CubicHypergraph → Width-4 Permuted ROBP 2-Forrelation` Theorem**:
    every `H : CubicHypergraph v` compiles directly to a width-4 ROBP `P_row` and a single wire
    permutation `π` of `bentMatchingROBP` with exact identity `S(P_row, b ∘ π) = 2^N · phaseSum H.eval`. -/
theorem cubicHypergraph_to_width4_ringCopy_2forr {v : Nat} (H : CubicHypergraph v) :
    let ms := hypergraphToMonos H
    let D := polyArity ms
    let N := 4 * D
    let P_row : ROBP N 4 := (ringCopyRowROBP ms).xorConst H.c0
    let gCol : (Fin N → Bool) → Bool :=
      fun y => (bentMatchingROBP (2 * D)).eval (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩))
    phaseSum (forrelationPhase P_row.eval gCol) = (2 ^ N : Int) * phaseSum H.eval := by
  intro ms D N P_row gCol
  have hrc := (ringCopy_2forr_eq_pow2_mul_cubicSum ms (hypergraphToMonos_all_vars_occur H)).1
  have hxor_forr : ∀ (f g : (Fin N → Bool) → Bool) (c0 : Bool),
      phaseSum (forrelationPhase (fun x => xor c0 (f x)) g) = bsign c0 * phaseSum (forrelationPhase f g) := by
    intro f g c0; unfold phaseSum forrelationPhase
    rw [← cubeSum_mul_left]; congr 1; funext z; dsimp only
    cases c0 <;> cases f (splitLeft z) <;> cases bitVecDot (splitLeft z) (splitRight z) <;> cases g (splitRight z) <;> rfl
  have hxor_poly : ∀ (p : (Fin v → Bool) → Bool) (c0 : Bool),
      phaseSum (fun z => xor c0 (p z)) = bsign c0 * phaseSum p := by
    intro p c0; unfold phaseSum
    rw [← cubeSum_mul_left]; congr 1; funext z; dsimp only
    cases c0 <;> cases p z <;> rfl
  have hP_eval : P_row.eval = fun x => xor H.c0 ((ringCopyRowROBP ms).eval x) :=
    funext (ROBP.eval_xorConst (ringCopyRowROBP ms) H.c0)
  rw [hP_eval, hxor_forr, hrc]
  have hpoly : evalPoly3 ms = fun z => xor H.c0 (H.eval z) := funext (evalPoly3_hypergraphToMonos H)
  rw [hpoly, hxor_poly]
  have hsq : bsign H.c0 * bsign H.c0 = 1 := by cases H.c0 <;> rfl
  calc bsign H.c0 * ((2 ^ N : Int) * (bsign H.c0 * phaseSum H.eval))
      = (bsign H.c0 * bsign H.c0) * ((2 ^ N : Int) * phaseSum H.eval) := by poly_ring_r
    _ = (2 ^ N : Int) * phaseSum H.eval := by rw [hsq, Int.one_mul]

private theorem scale_pow2_gap_iff (N K : Nat) (S S0 : Int) (hS : S = (2 ^ N : Int) * S0) :
    (3 * S0 ≤ -((2 ^ K : Nat) : Int) ↔ 3 * S ≤ -((2 ^ (N + K) : Nat) : Int)) ∧
    (((2 ^ K : Nat) : Int) ≤ 3 * S0 ↔ ((2 ^ (N + K) : Nat) : Int) ≤ 3 * S) := by
  have h2N_pos : (0 : Int) < (2 ^ N : Int) := Int.pow_pos (by decide)
  have h2NK : ((2 ^ (N + K) : Nat) : Int) = (2 ^ N : Int) * ((2 ^ K : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]; norm_cast
  rw [hS, h2NK]
  constructor
  · constructor
    · intro h
      have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt h2N_pos)
      have hl : (2 ^ N : Int) * (3 * S0) = 3 * ((2 ^ N : Int) * S0) := by poly_ring_r
      have hr : (2 ^ N : Int) * -((2 ^ K : Nat) : Int) = -((2 ^ N : Int) * ((2 ^ K : Nat) : Int)) := by poly_ring_r
      rw [hl, hr] at hm; exact hm
    · intro h
      have h' : (2 ^ N : Int) * (3 * S0) ≤ (2 ^ N : Int) * -((2 ^ K : Nat) : Int) := by
        have hl : (2 ^ N : Int) * (3 * S0) = 3 * ((2 ^ N : Int) * S0) := by poly_ring_r
        have hr : (2 ^ N : Int) * -((2 ^ K : Nat) : Int) = -((2 ^ N : Int) * ((2 ^ K : Nat) : Int)) := by poly_ring_r
        rw [hl, hr]; exact h
      exact Int.le_of_mul_le_mul_left h' h2N_pos
  · constructor
    · intro h
      have hm := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt h2N_pos)
      have hr : (2 ^ N : Int) * (3 * S0) = 3 * ((2 ^ N : Int) * S0) := by poly_ring_r
      rw [hr] at hm; exact hm
    · intro h
      have h' : (2 ^ N : Int) * ((2 ^ K : Nat) : Int) ≤ (2 ^ N : Int) * (3 * S0) := by
        have hr : (2 ^ N : Int) * (3 * S0) = 3 * ((2 ^ N : Int) * S0) := by poly_ring_r
        rw [hr]; exact h
      exact Int.le_of_mul_le_mul_left h' h2N_pos

/-- **Universal `Echo Circuit → Width-4 Permuted ROBP 2-Forrelation` (`Scaled-PromiseBQP`-Hardness)**:
    every `{H, X, Z, CNOT, Toffoli}` circuit `c : CircuitCode n` and readout wire `q : Fin n`
    compiles explicitly to a width-4 ROBP `P_row : ROBP N 4` and a wire permutation `π` of the
    fixed universal width-4 bent matching `bentMatchingROBP (N / 2)` such that
    - `bornAcceptProb c q ≥ 2/3  ↔  3 * S(P_row, b ∘ π) ≤ -2^{N + K}`
    - `bornAcceptProb c q ≤ 1/3  ↔  2^{N + K} ≤ 3 * S(P_row, b ∘ π)`,
    where `K = hDiagHCount (rewriteCircuitToHDiag c) + n`. -/
theorem echo_circuit_reduces_to_width4_ringCopy_2forr {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let H := compileCircuitToCubic (echoCircuit c q)
    let ms := hypergraphToMonos H
    let D := polyArity ms
    let N := 4 * D
    let K := hDiagHCount (rewriteCircuitToHDiag c) + n
    let P_row : ROBP N 4 := (ringCopyRowROBP ms).xorConst H.c0
    let gCol : (Fin N → Bool) → Bool :=
      fun y => (bentMatchingROBP (2 * D)).eval (fun k => y (ringCopyPerm ms ⟨k.val, by omega⟩))
    let S := phaseSum (forrelationPhase P_row.eval gCol)
    S = (2 ^ N : Int) * phaseSum H.eval ∧
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      3 * S ≤ -((2 ^ (N + K) : Nat) : Int)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      ((2 ^ (N + K) : Nat) : Int) ≤ 3 * S) := by
  intro H ms D N K P_row gCol S
  have hS : S = (2 ^ N : Int) * phaseSum H.eval := cubicHypergraph_to_width4_ringCopy_2forr H
  have hgap := promiseBQP_iff_cubic_phase_gap c q
  have hsc := scale_pow2_gap_iff N K S (phaseSum H.eval) hS
  exact ⟨hS, hgap.1.trans hsc.1, hgap.2.trans hsc.2⟩

/-! ### Section 6: Part 3 — FGHZ-Style Discrete Lightcone-Quantization Gap, Unit-Marginal
    Factorization, Sign Recovery, & Non-Local Width-6 Escape -/

private theorem two_pow_mul_halfQ_pow (L : Nat) :
    (CommRingOps.intCast ((2 ^ L : Nat) : Int) : DyadicQ) * npow halfQ L = 1 := by
  induction L with
  | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
  | succ k ih =>
      rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
      have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
      have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
        show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
        rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
      rw [hnp]
      calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
          = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
              ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
        _ = 1 := by rw [ih, h2h, one_mul]

private theorem halfQ_pos : (0 : DyadicQ) < halfQ := by
  have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
    show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
    rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
  have h2pos : (0 : DyadicQ) < intCast ((2 : Nat) : Int) := natCast_pos (by decide)
  rcases LinearOrderedCommRing.lt_trichotomy (0 : DyadicQ) halfQ with hlt | heq | hgt
  · exact hlt
  · exfalso; rw [← heq, mul_zero] at h2h
    have h01 : (0 : DyadicQ) < 1 := LinearOrderedCommRing.zero_lt_one
    rw [← h2h] at h01
    exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ) h01
  · exfalso
    have hp := LinearOrderedCommRing.mul_pos h2pos ((neg_pos_iff halfQ).mpr hgt)
    have hneg1 : (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) = -1 := by
      calc (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ)
          = -((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
        _ = -1 := by rw [h2h]
    rw [hneg1] at hp
    exact LinearOrderedCommRing.lt_irrefl (0 : DyadicQ)
      (LinearOrderedCommRing.lt_trans LinearOrderedCommRing.zero_lt_one ((neg_pos_iff 1).mp hp))

private theorem npow_halfQ_pos (L : Nat) : (0 : DyadicQ) < npow halfQ L := by
  induction L with
  | zero => exact LinearOrderedCommRing.zero_lt_one
  | succ k ih =>
      have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
      rw [hnp]; exact LinearOrderedCommRing.mul_pos ih halfQ_pos

private theorem intCast_lt_intCast_iff_dyadic (a b : Int) :
    (CommRingOps.intCast a : DyadicQ) < CommRingOps.intCast b ↔ a < b := by
  rw [← sub_pos_iff, ← intCast_sub]
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have hge : 0 ≤ a - b := by omega
      let k : Nat := (a - b).toNat
      have hk : (k : Int) = a - b := Int.toNat_of_nonneg hge
      have hba : b - a = -((k : Int)) := by omega
      have hneg_le : le (intCast (b - a) : DyadicQ) 0 := by
        rw [hba, intCast_neg]
        cases k with
        | zero =>
            rw [show (intCast ((0 : Nat) : Int) : DyadicQ) = 0 from intCast_zero, neg_zero]
            exact le_refl 0
        | succ m =>
            have hp : (0 : DyadicQ) < natCast (m + 1) := natCast_pos (Nat.succ_pos m)
            have hlt : -(natCast (m + 1) : DyadicQ) < 0 := by
              rw [← sub_pos_iff, show (0 : DyadicQ) - -(natCast (m + 1) : DyadicQ) = natCast (m + 1) by poly_ring_r]
              exact hp
            exact Or.inl hlt
      exact LinearOrderedCommRing.lt_irrefl 0 (lt_of_lt_of_le h hneg_le)
  · intro hab
    have hge : 0 ≤ b - a := by omega
    let k : Nat := (b - a).toNat
    have hk : (k : Int) = b - a := Int.toNat_of_nonneg hge
    have hk_pos : 0 < k := by omega
    rw [← hk]
    exact natCast_pos hk_pos

/-- **FGHZ-Style Discrete Dyadic Marginal Quantization Gap (`dyadic_marginal_quantization_gap`)**:
    following Fenner–Green–Homer–Zhang (`quant-ph/0312209`, *Theory of Computing* 2005),
    if a dyadic marginal `p ∈ 2^{-L} Z` satisfies `p < 1`, then `1 - p ≥ 2^{-L}` identically! -/
theorem dyadic_marginal_quantization_gap {L : Nat} {m : Int} {p : DyadicQ}
    (hp : p = CommRingOps.intCast m * npow halfQ L) (hlt : p < 1) :
    le (npow halfQ L) (1 - p) := by
  have h2L_pos : (0 : DyadicQ) < intCast ((2 ^ L : Nat) : Int) := natCast_pos (Nat.two_pow_pos L)
  have hmul_lt := mul_lt_mul_of_pos_left_ord h2L_pos hlt
  have hl : (intCast ((2 ^ L : Nat) : Int) : DyadicQ) * p = intCast m := by
    rw [hp]
    calc (intCast ((2 ^ L : Nat) : Int) : DyadicQ) * (intCast m * npow halfQ L)
        = ((intCast ((2 ^ L : Nat) : Int) : DyadicQ) * npow halfQ L) * intCast m := by poly_ring_r
      _ = intCast m := by rw [two_pow_mul_halfQ_pow L, one_mul]
  rw [hl, mul_one] at hmul_lt
  have hm_lt : m < ((2 ^ L : Nat) : Int) := (intCast_lt_intCast_iff_dyadic m ((2 ^ L : Nat) : Int)).mp hmul_lt
  have hdiff_dy : le (1 : DyadicQ) (intCast (((2 ^ L : Nat) : Int) - m)) := by
    by_cases heq : ((2 ^ L : Nat) : Int) - m = 1
    · rw [heq, intCast_one]; exact le_refl 1
    · have hlt1 : (1 : Int) < ((2 ^ L : Nat) : Int) - m := by omega
      have h1 := (intCast_lt_intCast_iff_dyadic 1 (((2 ^ L : Nat) : Int) - m)).mpr hlt1
      rw [intCast_one] at h1; exact Or.inl h1
  have hscaled := mul_le_mul_of_nonneg_right_ord hdiff_dy (Or.inl (npow_halfQ_pos L))
  rw [one_mul, intCast_sub, sub_mul, two_pow_mul_halfQ_pow L, ← hp] at hscaled
  exact hscaled

/-- **Independent-Set Product Decay Bound (`independent_marginal_product_le`)**:
    over ANY `LinearOrderedCommRing R`, if `r` independent marginals satisfy `0 ≤ p_i ≤ 1 - γ`
    with `γ ≤ 1`, then their product obeys `∏_{i=0}^{r-1} p_i ≤ (1 - γ)^r`. -/
theorem independent_marginal_product_le {R : Type} [LinearOrderedCommRing R] :
    {r : Nat} → (p : Fin r → R) → (γ : R) →
    (∀ i, le 0 (p i)) → (∀ i, le (p i) (1 - γ)) → le γ 1 →
    le (finProd p) (npow (1 - γ) r)
  | 0, _, _, _, _, _ => le_refl 1
  | r + 1, p, γ, hnn, hub, hγ => by
      simp only [finProd, npow]
      have hih := independent_marginal_product_le (fun i : Fin r => p i.castSucc) γ
        (fun i => hnn i.castSucc) (fun i => hub i.castSucc) hγ
      have h1γ_nn : le 0 (1 - γ) := (le_iff_sub_nonneg γ 1).mp hγ
      have hfp_nn : le 0 (finProd (fun i : Fin r => p i.castSucc)) := by
        have hall : ∀ (k : Nat) (q : Fin k → R), (∀ i, le 0 (q i)) → le 0 (finProd q) := by
          intro k q hq; induction k with
          | zero => exact Or.inl LinearOrderedCommRing.zero_lt_one
          | succ k ihk => simp only [finProd]; exact mul_nonneg (ihk _ (fun i => hq i.castSucc)) (hq _)
        exact hall r _ (fun i => hnn i.castSucc)
      have h1 := mul_le_mul_of_nonneg_left_ord hfp_nn (hub (Fin.last r))
      have h2 := mul_le_mul_of_nonneg_right_ord hih h1γ_nn
      exact le_trans h1 h2

/-! #### Pure-State `2`-Forrelation Vector, Unit Norm, & Exact Backward-Lightcone Cancellation -/

/-- Exact unnormalized integer `2`-Forrelation output statevector:
    `ψ_unnorm(f, g)(z) = ∑_{x, y} (-1)^{z·x ⊕ f(x) ⊕ x·y ⊕ g(y)}`. -/
def psiForrUnnorm {n : Nat} (f g : (Fin n → Bool) → Bool) (z : Fin n → Bool) : Int :=
  cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
    bsign (xor (xor (bitVecDot z x) (f x)) (xor (bitVecDot x y) (g y)))))

/-- Exact normalized `2`-Forrelation pure state `|ψ⟩ = H^{⊗n} D_f H^{⊗n} D_g H^{⊗n} |0^n⟩`
    over `DyadicQ`. -/
def psiForr {n : Nat} (f g : (Fin n → Bool) → Bool) (z : Fin n → Bool) : DyadicQ :=
  npow invSqrt2Q (3 * n) * CommRingOps.intCast (psiForrUnnorm f g z)

/-- Single-qubit `0`-marginal `p_i(0) = ∑_{z : z_i = false} ψ(z)^2` over any `CommRingOps R`. -/
def marginalZero {n : Nat} {R : Type} [CommRingOps R]
    (ψ : (Fin n → Bool) → R) (i : Fin n) : R :=
  cubeSum (fun z : Fin n → Bool => if z i = false then ψ z * ψ z else 0)

/-- Subset all-zero marginal `p_S(0) = ∑_{z : ∀ i ∈ S, z_i = false} ψ(z)^2`. -/
def subsetMarginalZero {n : Nat} {R : Type} [CommRingOps R]
    (ψ : (Fin n → Bool) → R) (S : Fin n → Bool) : R :=
  cubeSum (fun z : Fin n → Bool => if ∀ i : Fin n, S i = true → z i = false then ψ z * ψ z else 0)

theorem psiForrUnnorm_eq_walsh {n : Nat} (f g : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    psiForrUnnorm f g z =
      cubeSum (fun x : Fin n → Bool => bsign (bitVecDot z x) * bsign (f x) * boolWalshInt g x) := by
  unfold psiForrUnnorm boolWalshInt
  congr 1; funext x
  rw [← cubeSum_mul_left]
  congr 1; funext y
  rw [bitVecDot_comm x y, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
  poly_ring_r

theorem psiForr_at_zero {n : Nat} (f g : (Fin n → Bool) → Bool) :
    psiForr f g vecZero = twoForrAmplitude f g := by
  unfold psiForr twoForrAmplitude psiForrUnnorm phaseSum forrelationPhase
  congr 2
  rw [cubeSum_appendVec (fun x y => bsign (xor (xor (f x) (bitVecDot x y)) (g y)))]
  congr 1; funext x; congr 1; funext y
  rw [bitVecDot_zero_left]
  cases f x <;> cases bitVecDot x y <;> cases g y <;> rfl

/-- Exact unit-norm identity `∑_z |ψ(f, g)(z)|^2 = 1` in `DyadicQ` for EVERY pair `(f, g)`. -/
theorem psiForr_unit_norm {n : Nat} (f g : (Fin n → Bool) → Bool) :
    cubeSum (fun z : Fin n → Bool => psiForr f g z * psiForr f g z) = 1 := by
  have hint : cubeSum (fun z : Fin n → Bool => psiForrUnnorm f g z * psiForrUnnorm f g z) =
      ((2 ^ (3 * n) : Nat) : Int) := by
    have hparseval : ∀ F : (Fin n → Bool) → Int,
        cubeSum (fun z : Fin n → Bool => walshIntFn F z * walshIntFn F z) =
          (2 ^ n : Int) * cubeSum (fun x : Fin n → Bool => F x * F x) := by
      intro F
      have hexp : ∀ z : Fin n → Bool,
          walshIntFn F z * walshIntFn F z =
            cubeSum (fun x => cubeSum (fun y => F x * F y * bsign (bitVecDot (vecXor x y) z))) := by
        intro z; unfold walshIntFn
        rw [← cubeSum_mul_left]; congr 1; funext x
        rw [← cubeSum_mul_right]; congr 1; funext y
        rw [bitVecDot_xor_left, bsign_xor]; poly_ring_r
      simp only [hexp]
      rw [cubeSum_comm]
      have hinner : ∀ x : Fin n → Bool,
          cubeSum (fun z => cubeSum (fun y => F x * F y * bsign (bitVecDot (vecXor x y) z))) =
            (2 ^ n : Int) * (F x * F x) := by
        intro x; rw [cubeSum_comm]
        have horth : ∀ y : Fin n → Bool,
            cubeSum (fun z => F x * F y * bsign (bitVecDot (vecXor x y) z)) =
              if y = x then (2 ^ n : Int) * (F x * F x) else 0 := by
          intro y; rw [cubeSum_mul_left]
          have hc : cubeSum (fun z : Fin n → Bool => bsign (bitVecDot (vecXor x y) z)) =
              if vecXor x y = vecZero then (2 ^ n : Int) else 0 := by
            have h1 : (fun z : Fin n → Bool => bsign (bitVecDot (vecXor x y) z)) =
                (fun z => bsign (bitVecDot z (vecXor x y))) := funext fun z => by rw [bitVecDot_comm]
            rw [h1]; exact phaseSum_bitVecDot (vecXor x y)
          rw [hc]
          by_cases hyx : y = x
          · subst hyx
            have hz : vecXor y y = vecZero := by funext i; unfold vecXor vecZero zeroVec; cases y i <;> rfl
            simp only [hz, ↓reduceIte]; exact Int.mul_comm _ _
          · have hnz : vecXor x y ≠ vecZero := fun h => hyx (by
              funext i; have hi := congrFun h i; unfold vecXor vecZero zeroVec at hi
              cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), Int.mul_zero,
                ite_eq_right_iff.mpr (fun h => absurd h hyx)]
        simp only [horth, cubeSum_single]
      simp only [hinner, cubeSum_mul_left]
    have hpsi : ∀ z : Fin n → Bool,
        psiForrUnnorm f g z = walshIntFn (fun x => bsign (f x) * boolWalshInt g x) z := by
      intro z; rw [psiForrUnnorm_eq_walsh]; unfold walshIntFn
      congr 1; funext x; rw [bitVecDot_comm]; poly_ring_r
    simp only [hpsi, hparseval]
    have hsq : (fun x : Fin n → Bool =>
        (bsign (f x) * boolWalshInt g x) * (bsign (f x) * boolWalshInt g x)) =
        (fun x => boolWalshInt g x * boolWalshInt g x) := by
      funext x
      have hb : bsign (f x) * bsign (f x) = 1 := by cases f x <;> rfl
      calc (bsign (f x) * boolWalshInt g x) * (bsign (f x) * boolWalshInt g x)
          = (bsign (f x) * bsign (f x)) * (boolWalshInt g x * boolWalshInt g x) := by poly_ring_r
        _ = boolWalshInt g x * boolWalshInt g x := by rw [hb, Int.one_mul]
    rw [hsq, walsh_parseval_int g, ← Int.pow_add]
    have h3 : n + 2 * n = 3 * n := by omega
    rw [h3]; norm_cast
  have hsq_dy : (fun z : Fin n → Bool => psiForr f g z * psiForr f g z) =
      (fun z => npow halfQ (3 * n) * intCast (psiForrUnnorm f g z * psiForrUnnorm f g z)) := by
    funext z; unfold psiForr; rw [intCast_mul]
    calc (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm f g z)) *
         (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm f g z))
        = (npow invSqrt2Q (3 * n) * npow invSqrt2Q (3 * n)) *
          (intCast (psiForrUnnorm f g z) * intCast (psiForrUnnorm f g z)) := by poly_ring_r
      _ = npow halfQ (3 * n) * (intCast (psiForrUnnorm f g z) * intCast (psiForrUnnorm f g z)) := by
        rw [invSqrt2Q_npow_sq]
  rw [hsq_dy, cubeSum_mul_left, cubeSum_intCast, hint, mul_comm, two_pow_mul_halfQ_pow (3 * n)]

/-- Count of coordinates `i : Fin n` with `S i = false`. -/
def countFalse : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => countFalse (fun j : Fin n => S j.castSucc) + (if S (Fin.last n) = false then 1 else 0)

/-- Exact masked character orthogonality:
    `∑_{z : z|_S = 0} (-1)^{z · d} = 2^{|S̄|} · 1[d|_{S̄} = 0]`. -/
theorem cubeSum_masked_dot :
    {n : Nat} → (S d : Fin n → Bool) →
    cubeSum (fun z : Fin n → Bool =>
      if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z d) else 0) =
    if ∀ i : Fin n, S i = false → d i = false then (2 ^ countFalse S : Int) else 0
  | 0, S, d => by
      simp only [cubeSum, countFalse, Int.pow_zero]
      have h1 : ∀ i : Fin 0, S i = true → (fun k : Fin 0 => k.elim0) i = false := fun i => i.elim0
      have h2 : ∀ i : Fin 0, S i = false → d i = false := fun i => i.elim0
      have hdot : bitVecDot (fun k : Fin 0 => k.elim0) d = false := rfl
      rw [ite_eq_left h1, ite_eq_left h2, hdot]; rfl
  | n + 1, S, d => by
      let S0 : Fin n → Bool := fun j => S j.castSucc
      let d0 : Fin n → Bool := fun j => d j.castSucc
      simp only [cubeSum, countFalse]
      cases hSl : S (Fin.last n)
      · -- `S (last n) = false`: both `z_last = false` and `true` survive!
        have hcond : ∀ (z : Fin n → Bool) (b : Bool),
            (∀ i : Fin (n + 1), S i = true → bsnoc z b i = false) ↔
            (∀ j : Fin n, S0 j = true → z j = false) := by
          intro z b; constructor
          · intro h j hj; have := h j.castSucc hj; rwa [bsnoc_castSucc] at this
          · intro h i hi
            refine Fin.lastCases ?_ (fun j => ?_) i hi
            · intro hlast; rw [hSl] at hlast; exact Bool.noConfusion hlast
            · intro hj; rw [bsnoc_castSucc]; exact h j hj
        have hpart : ∀ b : Bool,
            (fun z : Fin n → Bool =>
              if ∀ i : Fin (n + 1), S i = true → bsnoc z b i = false then bsign (bitVecDot (bsnoc z b) d) else 0) =
            (fun z => bsign (b && d (Fin.last n)) *
              (if ∀ j : Fin n, S0 j = true → z j = false then bsign (bitVecDot z d0) else 0)) := by
          intro b; funext z
          have hdot : bitVecDot (bsnoc z b) d = xor (bitVecDot z d0) (b && d (Fin.last n)) := by
            conv => lhs; rw [← bsnoc_eta d]
            exact bitVecDot_bsnoc z d0 b (d (Fin.last n))
          by_cases hc : ∀ j : Fin n, S0 j = true → z j = false
          · have hc' := (hcond z b).mpr hc
            rw [ite_eq_left hc', ite_eq_left hc, hdot, bsign_xor, Int.mul_comm]
          · have hc' : ¬ (∀ i : Fin (n + 1), S i = true → bsnoc z b i = false) :=
              fun h => hc ((hcond z b).mp h)
            rw [ite_eq_right hc', ite_eq_right hc, Int.mul_zero]
        rw [hpart false, hpart true, cubeSum_mul_left, cubeSum_mul_left, cubeSum_masked_dot S0 d0]
        simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
        have hbf : bsign false = 1 := rfl
        rw [hbf]
        cases hdl : d (Fin.last n)
        · have hall : (∀ i : Fin (n + 1), S i = false → d i = false) ↔
              (∀ j : Fin n, S0 j = false → d0 j = false) := by
            constructor
            · intro h j hj; exact h j.castSucc hj
            · intro h i hi
              refine Fin.lastCases ?_ (fun j => ?_) i hi
              · intro _; exact hdl
              · intro hj; exact h j hj
          by_cases hd0 : ∀ j : Fin n, S0 j = false → d0 j = false
          · have hd' := hall.mpr hd0
            rw [ite_eq_left hd0, ite_eq_left hd', hbf, Int.pow_succ]; poly_ring_r
          · have hd' : ¬ (∀ i : Fin (n + 1), S i = false → d i = false) := fun h => hd0 (hall.mp h)
            rw [ite_eq_right hd0, ite_eq_right hd', hbf, Int.mul_zero, Int.add_zero]
        · have hnot : ¬ (∀ i : Fin (n + 1), S i = false → d i = false) := by
            intro h; have := h (Fin.last n) hSl; rw [hdl] at this; exact Bool.noConfusion this
          have hbt : bsign true = -1 := rfl
          rw [ite_eq_right hnot, hbt]; poly_ring_r
      · -- `S (last n) = true`: `z_last = true` vanishes identically, `z_last = false` passes through!
        have hfalse_part : (fun z : Fin n → Bool =>
            if ∀ i : Fin (n + 1), S i = true → bsnoc z false i = false then bsign (bitVecDot (bsnoc z false) d) else 0) =
            (fun z => if ∀ j : Fin n, S0 j = true → z j = false then bsign (bitVecDot z d0) else 0) := by
          funext z
          have hcond : (∀ i : Fin (n + 1), S i = true → bsnoc z false i = false) ↔
              (∀ j : Fin n, S0 j = true → z j = false) := by
            constructor
            · intro h j hj; have := h j.castSucc hj; rwa [bsnoc_castSucc] at this
            · intro h i hi
              refine Fin.lastCases ?_ (fun j => ?_) i hi
              · intro _; exact bsnoc_last z false
              · intro hj; rw [bsnoc_castSucc]; exact h j hj
          have hdot : bitVecDot (bsnoc z false) d = bitVecDot z d0 := by
            conv => lhs; rw [← bsnoc_eta d]
            rw [bitVecDot_bsnoc, Bool.false_and, Bool.xor_false]
          by_cases hc : ∀ j : Fin n, S0 j = true → z j = false
          · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hdot]
          · have hc' : ¬ (∀ i : Fin (n + 1), S i = true → bsnoc z false i = false) := fun h => hc (hcond.mp h)
            rw [ite_eq_right hc', ite_eq_right hc]
        have htrue_part : (fun z : Fin n → Bool =>
            if ∀ i : Fin (n + 1), S i = true → bsnoc z true i = false then bsign (bitVecDot (bsnoc z true) d) else 0) =
            (fun _ => 0) := by
          funext z
          have hnot : ¬ (∀ i : Fin (n + 1), S i = true → bsnoc z true i = false) := by
            intro h; have := h (Fin.last n) hSl; rw [bsnoc_last] at this; exact Bool.noConfusion this
          rw [ite_eq_right hnot]
        rw [hfalse_part, htrue_part, cubeSum_zero_const, Int.add_zero, cubeSum_masked_dot S0 d0]
        simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
        have hall : (∀ i : Fin (n + 1), S i = false → d i = false) ↔
            (∀ j : Fin n, S0 j = false → d0 j = false) := by
          constructor
          · intro h j hj; exact h j.castSucc hj
          · intro h i hi
            refine Fin.lastCases ?_ (fun j => ?_) i hi
            · intro hlast; rw [hSl] at hlast; exact Bool.noConfusion hlast
            · intro hj; exact h j hj
        by_cases hd0 : ∀ j : Fin n, S0 j = false → d0 j = false
        · rw [ite_eq_left hd0, ite_eq_left (hall.mpr hd0)]
        · have hd' : ¬ (∀ i : Fin (n + 1), S i = false → d i = false) := fun h => hd0 (hall.mp h)
          rw [ite_eq_right hd0, ite_eq_right hd']

/-- **Exact `2`-Forrelation Backward-Lightcone Cancellation Theorem
    (`forr_marginal_eq_lightcone_restriction`)**:
    if `f = fA ⊕ fRest` where `fA` depends only on `A ⊇ S` and `fRest` does not touch `S`, and
    `g = gL ⊕ gRest` where `gRest` does not touch `A`, then every term in `fRest` and `gRest`
    cancels identically from the `S`-marginal:
    `subsetMarginalZero (psiForr f g) S = subsetMarginalZero (psiForr fA gL) S`! -/
theorem forr_marginal_eq_lightcone_restriction {n : Nat}
    (S A : Fin n → Bool) (fA fRest gL gRest : (Fin n → Bool) → Bool)
    (hfA_supp : ∀ x x', (∀ i, A i = true → x i = x' i) → fA x = fA x')
    (hfRest_disj : ∀ x x', (∀ i, S i = false → x i = x' i) → fRest x = fRest x')
    (hgRest_disj : ∀ y y', (∀ i, A i = false → y i = y' i) → gRest y = gRest y') :
    subsetMarginalZero (psiForr (fun x => xor (fA x) (fRest x)) (fun y => xor (gL y) (gRest y))) S =
      subsetMarginalZero (psiForr fA gL) S := by
  let f : (Fin n → Bool) → Bool := fun x => xor (fA x) (fRest x)
  let g : (Fin n → Bool) → Bool := fun y => xor (gL y) (gRest y)
  have hsq_dy : ∀ (p q : (Fin n → Bool) → Bool),
      subsetMarginalZero (psiForr p q) S =
        npow halfQ (3 * n) * intCast (cubeSum (fun z : Fin n → Bool =>
          if ∀ i : Fin n, S i = true → z i = false then psiForrUnnorm p q z * psiForrUnnorm p q z else 0)) := by
    intro p q; unfold subsetMarginalZero
    rw [← cubeSum_intCast, ← cubeSum_mul_left]
    congr 1; funext z
    by_cases hz : ∀ i : Fin n, S i = true → z i = false
    · rw [ite_eq_left hz, ite_eq_left hz, intCast_mul]; unfold psiForr
      calc (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm p q z)) *
           (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm p q z))
          = (npow invSqrt2Q (3 * n) * npow invSqrt2Q (3 * n)) *
            (intCast (psiForrUnnorm p q z) * intCast (psiForrUnnorm p q z)) := by poly_ring_r
        _ = npow halfQ (3 * n) * (intCast (psiForrUnnorm p q z) * intCast (psiForrUnnorm p q z)) := by
          rw [invSqrt2Q_npow_sq]
    · rw [ite_eq_right hz, ite_eq_right hz, intCast_zero, mul_zero]
  rw [hsq_dy f g, hsq_dy fA gL]
  congr 2
  -- Expand integer marginal sum via `cubeSum_masked_dot`!
  have hexpand : ∀ (p q : (Fin n → Bool) → Bool),
      cubeSum (fun z : Fin n → Bool =>
        if ∀ i : Fin n, S i = true → z i = false then psiForrUnnorm p q z * psiForrUnnorm p q z else 0) =
      (2 ^ countFalse S : Int) *
        cubeSum (fun y => cubeSum (fun y' =>
          bsign (xor (q y) (q y')) *
          cubeSum (fun Δ =>
            if ∀ i : Fin n, S i = false → Δ i = false then
              bsign (bitVecDot Δ y') *
              cubeSum (fun x => bsign (xor (p x) (p (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
            else 0))) := by
    intro p q
    have hterm : ∀ z : Fin n → Bool,
        (if ∀ i : Fin n, S i = true → z i = false then psiForrUnnorm p q z * psiForrUnnorm p q z else 0) =
        cubeSum (fun x => cubeSum (fun x' => cubeSum (fun y => cubeSum (fun y' =>
          (if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z (vecXor x x')) else 0) *
          (bsign (xor (p x) (p x')) * bsign (xor (q y) (q y')) *
           bsign (bitVecDot x y) * bsign (bitVecDot x' y')))))) := by
      intro z
      by_cases hz : ∀ i : Fin n, S i = true → z i = false
      · rw [ite_eq_left hz, psiForrUnnorm_eq_walsh p q z]
        unfold boolWalshInt
        have hmul_sum : ∀ (A B : Int) (F G : (Fin n → Bool) → Int),
            (A * cubeSum F) * (B * cubeSum G) =
              cubeSum (fun y => cubeSum (fun y' => A * B * F y * G y')) := by
          intro A B F G
          calc (A * cubeSum F) * (B * cubeSum G)
              = (A * B) * (cubeSum F * cubeSum G) := by poly_ring_r
            _ = (A * B) * cubeSum (fun y => cubeSum (fun y' => F y * G y')) := by
                congr 1; rw [← cubeSum_mul_right]; congr 1; funext y; rw [← cubeSum_mul_left]
            _ = cubeSum (fun y => cubeSum (fun y' => A * B * F y * G y')) := by
                rw [← cubeSum_mul_left]; congr 1; funext y; rw [← cubeSum_mul_left]; congr 1; funext y'; poly_ring_r
        rw [← cubeSum_mul_right]; congr 1; funext x
        rw [← cubeSum_mul_left]; congr 1; funext x'
        rw [hmul_sum]; congr 1; funext y; congr 1; funext y'
        rw [ite_eq_left hz, bitVecDot_xor_right, bitVecDot_comm x y, bitVecDot_comm x' y',
            bsign_xor, bsign_xor, bsign_xor, bsign_xor, bsign_xor]
        poly_ring_r
      · rw [ite_eq_right hz]
        have hz0 : (fun x => cubeSum (fun x' => cubeSum (fun y => cubeSum (fun y' =>
            (if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z (vecXor x x')) else 0) *
            (bsign (xor (p x) (p x')) * bsign (xor (q y) (q y')) *
             bsign (bitVecDot x y) * bsign (bitVecDot x' y')))))) = (fun _ => 0) := by
          funext x
          simp only [ite_eq_right hz, Int.zero_mul, cubeSum_zero_const]
        rw [hz0, cubeSum_zero_const]
    rw [funext hterm]
    -- Push `z`-sum all the way inside and apply `cubeSum_masked_dot`!
    rw [cubeSum_comm]
    have hpush1 : ∀ x : Fin n → Bool,
        cubeSum (fun z => cubeSum (fun x' => cubeSum (fun y => cubeSum (fun y' =>
          (if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z (vecXor x x')) else 0) *
          (bsign (xor (p x) (p x')) * bsign (xor (q y) (q y')) *
           bsign (bitVecDot x y) * bsign (bitVecDot x' y')))))) =
        (2 ^ countFalse S : Int) *
        cubeSum (fun Δ =>
          if ∀ i : Fin n, S i = false → Δ i = false then
            cubeSum (fun y => cubeSum (fun y' =>
              bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
              bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))
          else 0) := by
      intro x
      rw [cubeSum_comm]
      -- Reindex `x' = vecXor x Δ`
      rw [← cubeSum_involution (fun Δ => vecXor x Δ) (vecXor_cancel_left x)]
      have hinner : ∀ Δ : Fin n → Bool,
          cubeSum (fun z => cubeSum (fun y => cubeSum (fun y' =>
            (if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z (vecXor x (vecXor x Δ))) else 0) *
            (bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
             bsign (bitVecDot x y) * bsign (bitVecDot (vecXor x Δ) y'))))) =
          (2 ^ countFalse S : Int) *
          (if ∀ i : Fin n, S i = false → Δ i = false then
            cubeSum (fun y => cubeSum (fun y' =>
              bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
              bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))
           else 0) := by
        intro Δ
        rw [vecXor_cancel_left x Δ, cubeSum_comm]
        have hinner2 : ∀ y : Fin n → Bool,
            cubeSum (fun z => cubeSum (fun y' =>
              (if ∀ i : Fin n, S i = true → z i = false then bsign (bitVecDot z Δ) else 0) *
              (bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
               bsign (bitVecDot x y) * bsign (bitVecDot (vecXor x Δ) y')))) =
            (if ∀ i : Fin n, S i = false → Δ i = false then (2 ^ countFalse S : Int) else 0) *
            cubeSum (fun y' =>
              bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
              bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')) := by
          intro y
          rw [cubeSum_comm, ← cubeSum_mul_left]
          congr 1; funext y'
          rw [cubeSum_mul_right, cubeSum_masked_dot S Δ, bitVecDot_xor_left, bitVecDot_xor_right,
              bsign_xor (bitVecDot x y'), bsign_xor (bitVecDot x y)]
          poly_ring_r
        rw [funext hinner2, cubeSum_mul_left]
        by_cases hΔ : ∀ i : Fin n, S i = false → Δ i = false
        · rw [ite_eq_left hΔ, ite_eq_left hΔ]
        · rw [ite_eq_right hΔ, ite_eq_right hΔ, Int.zero_mul, Int.mul_zero]
      rw [funext hinner, cubeSum_mul_left]
    rw [funext hpush1, cubeSum_mul_left]
    congr 1
    -- Swap sums `(x, Δ, y, y') ↦ (y, y', Δ, x)`!
    rw [cubeSum_comm]
    have hsw1 : ∀ Δ : Fin n → Bool,
        cubeSum (fun x =>
          if ∀ i : Fin n, S i = false → Δ i = false then
            cubeSum (fun y => cubeSum (fun y' =>
              bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
              bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))
          else 0) =
        cubeSum (fun y => cubeSum (fun y' =>
          bsign (xor (q y) (q y')) *
          (if ∀ i : Fin n, S i = false → Δ i = false then
             bsign (bitVecDot Δ y') *
             cubeSum (fun x => bsign (xor (p x) (p (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
           else 0))) := by
      intro Δ
      by_cases hΔ : ∀ i : Fin n, S i = false → Δ i = false
      · have hL : (fun x =>
            if ∀ i : Fin n, S i = false → Δ i = false then
              cubeSum (fun y => cubeSum (fun y' =>
                bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
                bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))
            else 0) = (fun x =>
              cubeSum (fun y => cubeSum (fun y' =>
                bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
                bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))) := funext fun x => ite_eq_left hΔ
        rw [hL, cubeSum_comm]
        congr 1; funext y
        rw [cubeSum_comm]
        congr 1; funext y'
        rw [ite_eq_left hΔ, ← cubeSum_mul_left, ← cubeSum_mul_left]
        congr 1; funext x; poly_ring_r
      · have hL : (fun x : Fin n → Bool =>
            if ∀ i : Fin n, S i = false → Δ i = false then
              cubeSum (fun y => cubeSum (fun y' =>
                bsign (xor (p x) (p (vecXor x Δ))) * bsign (xor (q y) (q y')) *
                bsign (bitVecDot x (vecXor y y')) * bsign (bitVecDot Δ y')))
            else 0) = (fun _ => 0) := funext fun _ => ite_eq_right hΔ
        have hR : (fun y : Fin n → Bool => cubeSum (fun y' : Fin n → Bool =>
            bsign (xor (q y) (q y')) *
            (if ∀ i : Fin n, S i = false → Δ i = false then
               bsign (bitVecDot Δ y') *
               cubeSum (fun x => bsign (xor (p x) (p (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
             else 0))) = (fun _ => 0) := by
          funext y; simp only [ite_eq_right hΔ, Int.mul_zero, cubeSum_zero_const]
        rw [hL, hR, cubeSum_zero_const]
    rw [funext hsw1]
    rw [cubeSum_comm]
    congr 1; funext y
    rw [cubeSum_comm]
    congr 1; funext y'
    rw [cubeSum_mul_left]
  rw [hexpand f g, hexpand fA gL]
  congr 1; congr 1; funext y; congr 1; funext y'
  -- Step 1: On every surviving `Δ` (`Δ|_{S̄} = 0`), `fRest x = fRest (x ⊕ Δ)`, so `f` collapses to `fA`!
  have hf_cancel : ∀ (Δ x : Fin n → Bool), (∀ i, S i = false → Δ i = false) →
      xor (f x) (f (vecXor x Δ)) = xor (fA x) (fA (vecXor x Δ)) := by
    intro Δ x hΔ
    have hfr : fRest x = fRest (vecXor x Δ) := by
      apply hfRest_disj; intro i hi
      unfold vecXor; rw [hΔ i hi, Bool.xor_false]
    dsimp only [f]; rw [hfr]
    cases fA x <;> cases fA (vecXor x Δ) <;> cases fRest (vecXor x Δ) <;> rfl
  -- Step 2: If `∃ i, A i = false ∧ y i ≠ y' i`, then `∑_x (-1)^{fA(x) ⊕ fA(x⊕Δ) ⊕ x·(y⊕y')} = 0`!
  by_cases hy : ∀ i : Fin n, A i = false → y i = y' i
  · have hgr : gRest y = gRest y' := hgRest_disj y y' hy
    have hg_eq : xor (g y) (g y') = xor (gL y) (gL y') := by
      dsimp only [g]; rw [hgr]
      cases gL y <;> cases gL y' <;> cases gRest y' <;> rfl
    rw [hg_eq]
    congr 1; congr 1; funext Δ
    by_cases hΔ : ∀ i, S i = false → Δ i = false
    · rw [ite_eq_left hΔ, ite_eq_left hΔ]
      congr 1; congr 1; funext x; rw [hf_cancel Δ x hΔ]
    · rw [ite_eq_right hΔ, ite_eq_right hΔ]
  · -- Constructively find a disagreeing coordinate `i0` with `A i0 = false ∧ y i0 ≠ y' i0`!
    have hex : ∃ i : Fin n, A i = false ∧ y i ≠ y' i := by
      cases hm : findMinFin (fun i : Fin n => (!A i) && decide (y i ≠ y' i)) n (Nat.le_refl n) with
      | some i0 =>
          have hp := (findMinFin_some_spec _ n (Nat.le_refl n) i0 hm).2.1
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
          exact ⟨i0, hp⟩
      | none =>
          exfalso; apply hy; intro i hi
          have hf := findMinFin_none_spec _ n (Nat.le_refl n) hm i i.isLt
          by_cases heq : y i = y' i
          · exact heq
          · simp [hi, heq] at hf
    obtain ⟨i0, hAi0, hyi0⟩ := hex
    have hvanish : ∀ (Δ : Fin n → Bool),
        cubeSum (fun x : Fin n → Bool =>
          bsign (xor (fA x) (fA (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y'))) = 0 := by
      intro Δ
      let F : (Fin n → Bool) → Int := fun x =>
        bsign (xor (fA x) (fA (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y'))
      have hflip : ∀ x : Fin n → Bool, F (flipBit x i0) = -F x := by
        intro x; dsimp only [F]
        have hfA1 : fA (flipBit x i0) = fA x := by
          apply hfA_supp; intro i hi
          unfold flipBit
          have hne : i ≠ i0 := fun h => by subst h; rw [hAi0] at hi; exact Bool.noConfusion hi
          simp [hne]
        have hfA2 : fA (vecXor (flipBit x i0) Δ) = fA (vecXor x Δ) := by
          apply hfA_supp; intro i hi
          unfold vecXor flipBit
          have hne : i ≠ i0 := fun h => by subst h; rw [hAi0] at hi; exact Bool.noConfusion hi
          simp [hne]
        have hdot : bitVecDot (flipBit x i0) (vecXor y y') = !(bitVecDot x (vecXor y y')) := by
          have hfx : flipBit x i0 = vecXor x (singleMask i0) := by
            funext k; unfold flipBit vecXor singleMask
            by_cases hk : k = i0 <;> simp [hk]
          rw [hfx, bitVecDot_xor_left, bitVecDot_comm (singleMask i0),
              bitVecDot_comm (vecXor y y') (singleMask i0), bitVecDot_singleMask_left]
          unfold vecXor
          have hdiff : xor (y i0) (y' i0) = true := by
            cases h1 : y i0 <;> cases h2 : y' i0 <;> simp [h1, h2] at hyi0 ⊢
          rw [hdiff]; cases bitVecDot x (vecXor y y') <;> rfl
        rw [hfA1, hfA2, hdot]
        cases bitVecDot x (vecXor y y') <;> simp [bsign]
      have hsum_eq : cubeSum F = -cubeSum F := by
        calc cubeSum F = cubeSum (fun x => F (flipBit x i0)) := (cubeSum_flip F i0).symm
          _ = cubeSum (fun x => -F x) := by congr 1; funext x; exact hflip x
          _ = -cubeSum F := cubeSum_neg F
      dsimp only [F] at hsum_eq
      omega
    have hL0 : cubeSum (fun Δ =>
        if ∀ i : Fin n, S i = false → Δ i = false then
          bsign (bitVecDot Δ y') *
          cubeSum (fun x => bsign (xor (f x) (f (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
        else 0) = 0 := by
      have hz : (fun Δ =>
          if ∀ i : Fin n, S i = false → Δ i = false then
            bsign (bitVecDot Δ y') *
            cubeSum (fun x => bsign (xor (f x) (f (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
          else 0) = (fun _ => 0) := by
        funext Δ
        by_cases hΔ : ∀ i, S i = false → Δ i = false
        · rw [ite_eq_left hΔ]
          have hc : (fun x => bsign (xor (f x) (f (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y'))) =
              (fun x => bsign (xor (fA x) (fA (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y'))) := by
            funext x; rw [hf_cancel Δ x hΔ]
          rw [hc, hvanish Δ, Int.mul_zero]
        · rw [ite_eq_right hΔ]
      rw [hz, cubeSum_zero_const]
    have hR0 : cubeSum (fun Δ =>
        if ∀ i : Fin n, S i = false → Δ i = false then
          bsign (bitVecDot Δ y') *
          cubeSum (fun x => bsign (xor (fA x) (fA (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
        else 0) = 0 := by
      have hz : (fun Δ =>
          if ∀ i : Fin n, S i = false → Δ i = false then
            bsign (bitVecDot Δ y') *
            cubeSum (fun x => bsign (xor (fA x) (fA (vecXor x Δ))) * bsign (bitVecDot x (vecXor y y')))
          else 0) = (fun _ => 0) := by
        funext Δ
        by_cases hΔ : ∀ i, S i = false → Δ i = false
        · rw [ite_eq_left hΔ, hvanish Δ, Int.mul_zero]
        · rw [ite_eq_right hΔ]
      rw [hz, cubeSum_zero_const]
    rw [hL0, hR0, Int.mul_zero, Int.mul_zero]

/-- Count of coordinates `i : Fin n` with `L i = true`. -/
def countTrue : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, L => countTrue (fun j : Fin n => L j.castSucc) + (if L (Fin.last n) = true then 1 else 0)

private theorem countTrue_add_countFalse :
    {n : Nat} → (L : Fin n → Bool) → countTrue L + countFalse L = n
  | 0, _ => rfl
  | n + 1, L => by
      simp only [countTrue, countFalse]
      have ih := countTrue_add_countFalse (fun j : Fin n => L j.castSucc)
      cases L (Fin.last n) <;> simp <;> omega

private theorem psiForrUnnorm_bsnoc {n : Nat} (f g : (Fin (n + 1) → Bool) → Bool)
    (z : Fin n → Bool) (b : Bool) :
    psiForrUnnorm f g (bsnoc z b) =
      psiForrUnnorm (fun x => f (bsnoc x false)) (fun y => g (bsnoc y false)) z +
      psiForrUnnorm (fun x => f (bsnoc x false)) (fun y => g (bsnoc y true)) z +
      bsign b * psiForrUnnorm (fun x => f (bsnoc x true)) (fun y => g (bsnoc y false)) z -
      bsign b * psiForrUnnorm (fun x => f (bsnoc x true)) (fun y => g (bsnoc y true)) z := by
  unfold psiForrUnnorm
  simp only [cubeSum]
  have hterm : ∀ (a c : Bool),
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        bsign (xor (xor (bitVecDot (bsnoc z b) (bsnoc x a)) (f (bsnoc x a)))
                   (xor (bitVecDot (bsnoc x a) (bsnoc y c)) (g (bsnoc y c)))))) =
      bsign (xor (b && a) (a && c)) *
      cubeSum (fun x : Fin n → Bool => cubeSum (fun y : Fin n → Bool =>
        bsign (xor (xor (bitVecDot z x) (f (bsnoc x a)))
                   (xor (bitVecDot x y) (g (bsnoc y c)))))) := by
    intro a c
    rw [← cubeSum_mul_left]; congr 1; funext x
    rw [← cubeSum_mul_left]; congr 1; funext y
    rw [bitVecDot_bsnoc, bitVecDot_bsnoc]
    cases bitVecDot z x <;> cases f (bsnoc x a) <;> cases bitVecDot x y <;> cases g (bsnoc y c) <;>
      cases b <;> cases a <;> cases c <;> rfl
  rw [cubeSum_add, hterm false false, hterm false true, cubeSum_add, hterm true false, hterm true true]
  have hff : bsign (xor (b && false) (false && false)) = 1 := by cases b <;> rfl
  have hft : bsign (xor (b && false) (false && true)) = 1 := by cases b <;> rfl
  have htf : bsign (xor (b && true) (true && false)) = bsign b := by cases b <;> rfl
  have htt : bsign (xor (b && true) (true && true)) = -bsign b := by cases b <;> rfl
  rw [hff, hft, htf, htt]; poly_ring_r

/-- Constructive lightcone-reduced unnormalized statevector (divides out `2` on every idle wire
    outside `L`, with zero `Classical.choice`). -/
def psiForrUnnormDiv : {n : Nat} → (Fin n → Bool) → ((Fin n → Bool) → Bool) →
    ((Fin n → Bool) → Bool) → (Fin n → Bool) → Int
  | 0, _, f, g, z => psiForrUnnorm f g z
  | n + 1, L, f, g, z =>
      let L0 : Fin n → Bool := fun j => L j.castSucc
      let z0 : Fin n → Bool := fun j => z j.castSucc
      if L (Fin.last n) = false then
        psiForrUnnormDiv L0 (fun x => f (bsnoc x false)) (fun y => g (bsnoc y false)) z0
      else
        psiForrUnnormDiv L0 (fun x => f (bsnoc x false)) (fun y => g (bsnoc y false)) z0 +
        psiForrUnnormDiv L0 (fun x => f (bsnoc x false)) (fun y => g (bsnoc y true)) z0 +
        bsign (z (Fin.last n)) * psiForrUnnormDiv L0 (fun x => f (bsnoc x true)) (fun y => g (bsnoc y false)) z0 -
        bsign (z (Fin.last n)) * psiForrUnnormDiv L0 (fun x => f (bsnoc x true)) (fun y => g (bsnoc y true)) z0

private theorem psiForrUnnormDiv_supp :
    {n : Nat} → (L : Fin n → Bool) → (f g : (Fin n → Bool) → Bool) →
    ∀ z z' : Fin n → Bool, (∀ i, L i = true → z i = z' i) →
    psiForrUnnormDiv L f g z = psiForrUnnormDiv L f g z'
  | 0, _, f, g, z, z', _ => by
      have heq : z = z' := funext fun i => i.elim0
      rw [heq]
  | n + 1, L, f, g, z, z', hagree => by
      simp only [psiForrUnnormDiv]
      have h0 : ∀ j : Fin n, L j.castSucc = true → z j.castSucc = z' j.castSucc :=
        fun j hj => hagree j.castSucc hj
      cases hL : L (Fin.last n)
      · simp only [↓reduceIte]
        exact psiForrUnnormDiv_supp (fun j => L j.castSucc) _ _ _ _ h0
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hlast : z (Fin.last n) = z' (Fin.last n) := hagree (Fin.last n) hL
        rw [hlast,
            psiForrUnnormDiv_supp (fun j => L j.castSucc) (fun x => f (bsnoc x false)) (fun y => g (bsnoc y false)) _ _ h0,
            psiForrUnnormDiv_supp (fun j => L j.castSucc) (fun x => f (bsnoc x false)) (fun y => g (bsnoc y true)) _ _ h0,
            psiForrUnnormDiv_supp (fun j => L j.castSucc) (fun x => f (bsnoc x true)) (fun y => g (bsnoc y false)) _ _ h0,
            psiForrUnnormDiv_supp (fun j => L j.castSucc) (fun x => f (bsnoc x true)) (fun y => g (bsnoc y true)) _ _ h0]

private theorem psiForrUnnorm_eq_pow2_mul_div :
    {n : Nat} → (L : Fin n → Bool) → (f g : (Fin n → Bool) → Bool) →
    (∀ x x', (∀ i, L i = true → x i = x' i) → f x = f x') →
    (∀ y y', (∀ i, L i = true → y i = y' i) → g y = g y') →
    ∀ z : Fin n → Bool, psiForrUnnorm f g z = (2 ^ countFalse L : Int) * psiForrUnnormDiv L f g z
  | 0, _, f, g, _, _, z => by simp [countFalse, psiForrUnnormDiv]
  | n + 1, L, f, g, hf, hg, z => by
      rw [← bsnoc_eta z, psiForrUnnorm_bsnoc]
      let L0 : Fin n → Bool := fun j => L j.castSucc
      let z0 : Fin n → Bool := fun j => z j.castSucc
      have hf_sub : ∀ (a : Bool) (x x' : Fin n → Bool),
          (∀ j : Fin n, L0 j = true → x j = x' j) → f (bsnoc x a) = f (bsnoc x' a) := by
        intro a x x' h; apply hf; intro i hi
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · intro _; simp [bsnoc_last]
        · intro hj; simp only [bsnoc_castSucc]; exact h j hj
      have hg_sub : ∀ (c : Bool) (y y' : Fin n → Bool),
          (∀ j : Fin n, L0 j = true → y j = y' j) → g (bsnoc y c) = g (bsnoc y' c) := by
        intro c y y' h; apply hg; intro i hi
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · intro _; simp [bsnoc_last]
        · intro hj; simp only [bsnoc_castSucc]; exact h j hj
      simp only [countFalse, psiForrUnnormDiv]
      cases hL : L (Fin.last n)
      · simp only [↓reduceIte, Int.pow_succ]
        have hf_eq : (fun x : Fin n → Bool => f (bsnoc x true)) = (fun x => f (bsnoc x false)) := by
          funext x; apply hf; intro i hi
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · intro hlast; rw [hL] at hlast; exact Bool.noConfusion hlast
          · intro _; simp [bsnoc_castSucc]
        have hg_eq : (fun y : Fin n → Bool => g (bsnoc y true)) = (fun y => g (bsnoc y false)) := by
          funext y; apply hg; intro i hi
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · intro hlast; rw [hL] at hlast; exact Bool.noConfusion hlast
          · intro _; simp [bsnoc_castSucc]
        rw [hf_eq, hg_eq,
            psiForrUnnorm_eq_pow2_mul_div L0 (fun x => f (bsnoc x false)) (fun y => g (bsnoc y false))
              (hf_sub false) (hg_sub false) z0]
        have hzs : (fun j : Fin n => bsnoc z0 (z (Fin.last n)) j.castSucc) = z0 :=
          funext fun j => bsnoc_castSucc z0 (z (Fin.last n)) j
        rw [hzs]; poly_ring_r
      · simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
        rw [psiForrUnnorm_eq_pow2_mul_div L0 _ _ (hf_sub false) (hg_sub false) z0,
            psiForrUnnorm_eq_pow2_mul_div L0 _ _ (hf_sub false) (hg_sub true) z0,
            psiForrUnnorm_eq_pow2_mul_div L0 _ _ (hf_sub true) (hg_sub false) z0,
            psiForrUnnorm_eq_pow2_mul_div L0 _ _ (hf_sub true) (hg_sub true) z0]
        have hzs : (fun j : Fin n => bsnoc z0 (z (Fin.last n)) j.castSucc) = z0 :=
          funext fun j => bsnoc_castSucc z0 (z (Fin.last n)) j
        rw [hzs, bsnoc_last]; poly_ring_r

/-- Constructive lightcone-reduced hypercube sum (sums only over active coordinates in `L`). -/
def cubeSumDiv : {n : Nat} → (Fin n → Bool) → ((Fin n → Bool) → Int) → Int
  | 0, _, H => H (fun k => k.elim0)
  | n + 1, L, H =>
      let L0 : Fin n → Bool := fun j => L j.castSucc
      if L (Fin.last n) = false then
        cubeSumDiv L0 (fun z => H (bsnoc z false))
      else
        cubeSumDiv L0 (fun z => H (bsnoc z false)) + cubeSumDiv L0 (fun z => H (bsnoc z true))

private theorem cubeSum_eq_pow2_mul_div :
    {n : Nat} → (L : Fin n → Bool) → (H : (Fin n → Bool) → Int) →
    (∀ z z', (∀ i, L i = true → z i = z' i) → H z = H z') →
    cubeSum H = (2 ^ countFalse L : Int) * cubeSumDiv L H
  | 0, _, H, _ => by simp [cubeSum, countFalse, cubeSumDiv]
  | n + 1, L, H, hH => by
      let L0 : Fin n → Bool := fun j => L j.castSucc
      have hH_sub : ∀ (b : Bool) (z z' : Fin n → Bool),
          (∀ j : Fin n, L0 j = true → z j = z' j) → H (bsnoc z b) = H (bsnoc z' b) := by
        intro b z z' h; apply hH; intro i hi
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · intro _; simp [bsnoc_last]
        · intro hj; simp only [bsnoc_castSucc]; exact h j hj
      simp only [cubeSum, countFalse, cubeSumDiv]
      cases hL : L (Fin.last n)
      · simp only [↓reduceIte, Int.pow_succ]
        have heq : (fun z : Fin n → Bool => H (bsnoc z true)) = (fun z => H (bsnoc z false)) := by
          funext z; apply hH; intro i hi
          refine Fin.lastCases ?_ (fun j => ?_) i hi
          · intro hlast; rw [hL] at hlast; exact Bool.noConfusion hlast
          · intro _; simp [bsnoc_castSucc]
        rw [heq, cubeSum_eq_pow2_mul_div L0 _ (hH_sub false)]; poly_ring_r
      · simp only [Bool.true_eq_false, ↓reduceIte, Nat.add_zero]
        rw [cubeSum_eq_pow2_mul_div L0 _ (hH_sub false),
            cubeSum_eq_pow2_mul_div L0 _ (hH_sub true)]; poly_ring_r

/-- **End-to-End FGHZ Backward-Lightcone Quantization Theorem for `2`-Forrelation
    (`forr_lightcone_marginal_quantization_gap`)**:
    following Fenner–Green–Homer–Zhang (`quant-ph/0312209`, *Theory of Computing* 2005),
    if `f = fA ⊕ fRest` and `g = gL ⊕ gRest` satisfy the backward-lightcone containment `S ⊆ A ⊆ L`
    with `fA` supported on `A`, `fRest` disjoint from `S`, `gL` supported on `L`, and `gRest`
    disjoint from `A`, then:
    1. `subsetMarginalZero (psiForr f g) S` lies in `2^{-3|L|} Z` (independent of `n`!), and
    2. whenever `subsetMarginalZero (psiForr f g) S < 1`, the defect satisfies the sharp
       `n`-independent quantization floor `1 - p_S(0) ≥ (1/2)^{3|L|}`! -/
theorem forr_lightcone_marginal_quantization_gap {n : Nat}
    (S A L : Fin n → Bool) (fA fRest gL gRest : (Fin n → Bool) → Bool)
    (hSA : ∀ i, S i = true → A i = true)
    (hAL : ∀ i, A i = true → L i = true)
    (hfA_supp : ∀ x x', (∀ i, A i = true → x i = x' i) → fA x = fA x')
    (hfRest_disj : ∀ x x', (∀ i, S i = false → x i = x' i) → fRest x = fRest x')
    (hgL_supp : ∀ y y', (∀ i, L i = true → y i = y' i) → gL y = gL y')
    (hgRest_disj : ∀ y y', (∀ i, A i = false → y i = y' i) → gRest y = gRest y') :
    let f := fun x => xor (fA x) (fRest x)
    let g := fun y => xor (gL y) (gRest y)
    (∃ M : Int, subsetMarginalZero (psiForr f g) S = CommRingOps.intCast M * npow halfQ (3 * countTrue L)) ∧
    (subsetMarginalZero (psiForr f g) S < 1 →
      le (npow halfQ (3 * countTrue L)) (1 - subsetMarginalZero (psiForr f g) S)) := by
  intro f g
  have hlight : subsetMarginalZero (psiForr f g) S = subsetMarginalZero (psiForr fA gL) S :=
    forr_marginal_eq_lightcone_restriction S A fA fRest gL gRest hfA_supp hfRest_disj hgRest_disj
  have hfA_L : ∀ x x', (∀ i, L i = true → x i = x' i) → fA x = fA x' :=
    fun x x' h => hfA_supp x x' (fun i hi => h i (hAL i hi))
  have hSL : ∀ i, S i = true → L i = true := fun i hi => hAL i (hSA i hi)
  let H : (Fin n → Bool) → Int := fun z =>
    if ∀ i : Fin n, S i = true → z i = false then
      psiForrUnnormDiv L fA gL z * psiForrUnnormDiv L fA gL z
    else 0
  have hH_supp : ∀ z z', (∀ i, L i = true → z i = z' i) → H z = H z' := by
    intro z z' hagree
    dsimp only [H]
    have hiff : (∀ i : Fin n, S i = true → z i = false) ↔ (∀ i : Fin n, S i = true → z' i = false) := by
      constructor
      · intro h i hi; rw [← hagree i (hSL i hi)]; exact h i hi
      · intro h i hi; rw [hagree i (hSL i hi)]; exact h i hi
    by_cases hz : ∀ i : Fin n, S i = true → z i = false
    · rw [ite_eq_left hz, ite_eq_left (hiff.mp hz), psiForrUnnormDiv_supp L fA gL z z' hagree]
    · rw [ite_eq_right hz, ite_eq_right (fun h => hz (hiff.mpr h))]
  have hdyad : subsetMarginalZero (psiForr f g) S =
      CommRingOps.intCast (cubeSumDiv L H) * npow halfQ (3 * countTrue L) := by
    rw [hlight]
    have hsq_dy : subsetMarginalZero (psiForr fA gL) S =
        npow halfQ (3 * n) * intCast (cubeSum (fun z : Fin n → Bool =>
          if ∀ i : Fin n, S i = true → z i = false then
            psiForrUnnorm fA gL z * psiForrUnnorm fA gL z
          else 0)) := by
      unfold subsetMarginalZero
      rw [← cubeSum_intCast, ← cubeSum_mul_left]
      congr 1; funext z
      by_cases hz : ∀ i : Fin n, S i = true → z i = false
      · rw [ite_eq_left hz, ite_eq_left hz, intCast_mul]; unfold psiForr
        calc (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm fA gL z)) *
             (npow invSqrt2Q (3 * n) * intCast (psiForrUnnorm fA gL z))
            = (npow invSqrt2Q (3 * n) * npow invSqrt2Q (3 * n)) *
              (intCast (psiForrUnnorm fA gL z) * intCast (psiForrUnnorm fA gL z)) := by poly_ring_r
          _ = npow halfQ (3 * n) * (intCast (psiForrUnnorm fA gL z) * intCast (psiForrUnnorm fA gL z)) := by
            rw [invSqrt2Q_npow_sq]
      · rw [ite_eq_right hz, ite_eq_right hz, intCast_zero, mul_zero]
    rw [hsq_dy]
    have hpull : (fun z : Fin n → Bool =>
        if ∀ i : Fin n, S i = true → z i = false then
          psiForrUnnorm fA gL z * psiForrUnnorm fA gL z
        else 0) = (fun z => (2 ^ (2 * countFalse L) : Int) * H z) := by
      funext z; dsimp only [H]
      by_cases hz : ∀ i : Fin n, S i = true → z i = false
      · rw [ite_eq_left hz, ite_eq_left hz, psiForrUnnorm_eq_pow2_mul_div L fA gL hfA_L hgL_supp z]
        have hpow : (2 ^ countFalse L : Int) * (2 ^ countFalse L : Int) = (2 ^ (2 * countFalse L) : Int) := by
          rw [← Int.pow_add]; congr 1; omega
        calc ((2 ^ countFalse L : Int) * psiForrUnnormDiv L fA gL z) *
             ((2 ^ countFalse L : Int) * psiForrUnnormDiv L fA gL z)
            = ((2 ^ countFalse L : Int) * (2 ^ countFalse L : Int)) *
              (psiForrUnnormDiv L fA gL z * psiForrUnnormDiv L fA gL z) := by poly_ring_r
          _ = (2 ^ (2 * countFalse L) : Int) * (psiForrUnnormDiv L fA gL z * psiForrUnnormDiv L fA gL z) := by rw [hpow]
      · rw [ite_eq_right hz, ite_eq_right hz, Int.mul_zero]
    rw [hpull, cubeSum_mul_left, cubeSum_eq_pow2_mul_div L H hH_supp, ← Int.mul_assoc, ← Int.pow_add]
    have h3f : 2 * countFalse L + countFalse L = 3 * countFalse L := by omega
    have h3n : 3 * n = 3 * countFalse L + 3 * countTrue L := by
      have := countTrue_add_countFalse L; omega
    have hnat : (2 ^ (3 * countFalse L) : Int) = ((2 ^ (3 * countFalse L) : Nat) : Int) := by norm_cast
    rw [h3f, hnat, intCast_mul, h3n, npow_add]
    calc (npow halfQ (3 * countFalse L) * npow halfQ (3 * countTrue L)) *
         (intCast ((2 ^ (3 * countFalse L) : Nat) : Int) * intCast (cubeSumDiv L H))
        = (intCast ((2 ^ (3 * countFalse L) : Nat) : Int) * npow halfQ (3 * countFalse L)) *
          (intCast (cubeSumDiv L H) * npow halfQ (3 * countTrue L)) := by poly_ring_r
      _ = intCast (cubeSumDiv L H) * npow halfQ (3 * countTrue L) := by
        rw [two_pow_mul_halfQ_pow (3 * countFalse L), one_mul]
  exact ⟨⟨cubeSumDiv L H, hdyad⟩, fun hlt => dyadic_marginal_quantization_gap hdyad hlt⟩

/-! #### Unit-Marginal Pure-State Factorization & Exact Sign-Recovery Identity -/

private theorem cubeSum_nonneg_ord {R : Type} [LinearOrderedCommRing R] :
    {n : Nat} → {h : (Fin n → Bool) → R} → (∀ z, le 0 (h z)) → le 0 (cubeSum h)
  | 0, _, hnn => hnn _
  | _ + 1, _, hnn => add_nonneg
      (cubeSum_nonneg_ord (fun z => hnn (bsnoc z false)))
      (cubeSum_nonneg_ord (fun z => hnn (bsnoc z true)))

private theorem cubeSum_nonneg_eq_zero {R : Type} [LinearOrderedCommRing R] :
    {n : Nat} → {h : (Fin n → Bool) → R} → (∀ z, le 0 (h z)) → cubeSum h = 0 →
    ∀ z : Fin n → Bool, h z = 0
  | 0, h, _, hz, z => by
      have heq : z = (fun k : Fin 0 => k.elim0) := funext fun k => k.elim0
      rw [heq]; exact hz
  | n + 1, h, hnn, hz, z => by
      simp only [cubeSum] at hz
      have h0_nn : le 0 (cubeSum (fun y : Fin n → Bool => h (bsnoc y false))) :=
        cubeSum_nonneg_ord (fun y => hnn (bsnoc y false))
      have h1_nn : le 0 (cubeSum (fun y : Fin n → Bool => h (bsnoc y true))) :=
        cubeSum_nonneg_ord (fun y => hnn (bsnoc y true))
      have hboth : cubeSum (fun y : Fin n → Bool => h (bsnoc y false)) = 0 ∧
                   cubeSum (fun y : Fin n → Bool => h (bsnoc y true)) = 0 := by
        rcases h0_nn with h0p | h0z
        · exfalso
          have hpos := add_pos_of_nonneg_of_pos h1_nn h0p
          rw [add_comm, hz] at hpos
          exact LinearOrderedCommRing.lt_irrefl 0 hpos
        · rw [← h0z, zero_add] at hz
          exact ⟨h0z.symm, hz⟩
      rw [← bsnoc_eta z]
      cases z (Fin.last n) with
      | false => exact cubeSum_nonneg_eq_zero (fun y => hnn (bsnoc y false)) hboth.1 _
      | true => exact cubeSum_nonneg_eq_zero (fun y => hnn (bsnoc y true)) hboth.2 _

/-- **Pure-State Zero-Support Vanishing (`psi_vanishes_outside_imperfect_set`)**:
    over ANY `LinearOrderedCommRing R`, if a unit vector `ψ : (Fin n → Bool) → R`
    (`∑_z ψ(z)^2 = 1`) has `marginalZero ψ i = 1` for every `i ∉ S` (`S i = false`), then EVERY
    basis amplitude `ψ z` with any bit `i ∉ S` set to `true` vanishes identically (`ψ z = 0`). -/
theorem psi_vanishes_outside_imperfect_set {R : Type} [LinearOrderedCommRing R] {n : Nat}
    (ψ : (Fin n → Bool) → R) (S : Fin n → Bool)
    (hunit : cubeSum (fun z => ψ z * ψ z) = 1)
    (hperf : ∀ i : Fin n, S i = false → marginalZero ψ i = 1) :
    ∀ (z : Fin n → Bool) (i : Fin n), S i = false → z i = true → ψ z = 0 := by
  intro z i hSi hzi
  have hsplit : marginalZero ψ i + cubeSum (fun w => if w i = true then ψ w * ψ w else 0) =
      cubeSum (fun w => ψ w * ψ w) := by
    unfold marginalZero
    rw [← cubeSum_add]
    congr 1; funext w
    cases w i
    · simp [add_zero]
    · simp [zero_add]
  rw [hperf i hSi, hunit] at hsplit
  have hsum0 : cubeSum (fun w => if w i = true then ψ w * ψ w else 0) = 0 := by
    have h : (1 : R) + cubeSum (fun w => if w i = true then ψ w * ψ w else 0) = 1 + 0 := by
      rw [hsplit, add_zero]
    exact add_left_cancel h
  have hnn : ∀ w : Fin n → Bool, le 0 (if w i = true then ψ w * ψ w else 0) := by
    intro w; cases w i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_refl 0
    · simp only [↓reduceIte]; exact mul_self_nonneg (ψ w)
  have hsq0 := cubeSum_nonneg_eq_zero hnn hsum0 z
  simp only [hzi, ↓reduceIte] at hsq0
  rcases mul_eq_zero hsq0 with h0 | h0 <;> exact h0

/-- Mask `z : Fin n → Bool` onto subset `S : Fin n → Bool` (zeroing coordinates outside `S`). -/
def maskToSubset {n : Nat} (S : Fin n → Bool) (z : Fin n → Bool) : Fin n → Bool :=
  fun i => if S i then z i else false

/-- **Unit-Marginal Pure-State Factorization (`unit_marginals_factor_pure_state`)**:
    under the hypotheses of `psi_vanishes_outside_imperfect_set`, `|ψ⟩` factors identically as
    `|0^{S̄}⟩_{S̄} ⊗ |φ⟩_S`, and the all-zero probability `ψ(0^n)^2` equals the `S`-marginal
    `subsetMarginalZero ψ S`! -/
theorem unit_marginals_factor_pure_state {R : Type} [LinearOrderedCommRing R] {n : Nat}
    (ψ : (Fin n → Bool) → R) (S : Fin n → Bool)
    (hunit : cubeSum (fun z => ψ z * ψ z) = 1)
    (hperf : ∀ i : Fin n, S i = false → marginalZero ψ i = 1) :
    (∀ z : Fin n → Bool,
      ψ z = (if ∀ i : Fin n, S i = false → z i = false then (1 : R) else 0) *
            ψ (maskToSubset S z)) ∧
    ψ vecZero * ψ vecZero = subsetMarginalZero ψ S := by
  have hvan := psi_vanishes_outside_imperfect_set ψ S hunit hperf
  constructor
  · intro z
    by_cases hz : ∀ i : Fin n, S i = false → z i = false
    · have hmask : maskToSubset S z = z := by
        funext i; unfold maskToSubset
        cases hSi : S i
        · exact (hz i hSi).symm
        · rfl
      rw [ite_eq_left hz, hmask, one_mul]
    · rw [ite_eq_right hz, zero_mul]
      cases hm : findMinFin (fun i : Fin n => (!S i) && z i) n (Nat.le_refl n) with
      | some i0 =>
          have hp := (findMinFin_some_spec _ n (Nat.le_refl n) i0 hm).2.1
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
          exact hvan z i0 hp.1 hp.2
      | none =>
          exfalso; apply hz; intro i hSi
          have hf := findMinFin_none_spec _ n (Nat.le_refl n) hm i i.isLt
          cases hzi : z i
          · rfl
          · simp [hSi, hzi] at hf
  · unfold subsetMarginalZero
    have hsingle : (fun z : Fin n → Bool =>
        if ∀ i : Fin n, S i = true → z i = false then ψ z * ψ z else 0) =
        (fun z => if z = vecZero then ψ vecZero * ψ vecZero else 0) := by
      funext z
      by_cases hz0 : z = vecZero
      · subst hz0
        have hall : ∀ i : Fin n, S i = true → vecZero i = false := fun _ _ => rfl
        rw [ite_eq_left hall, ite_eq_left rfl]
      · rw [ite_eq_right hz0]
        by_cases hS : ∀ i : Fin n, S i = true → z i = false
        · rw [ite_eq_left hS]
          let ⟨i0, hi0⟩ := findSetBit z hz0
          have hSi0 : S i0 = false := by
            cases hSi : S i0
            · rfl
            · have := hS i0 hSi; rw [hi0] at this; exact Bool.noConfusion this
          rw [hvan z i0 hSi0 hi0, mul_zero]
        · rw [ite_eq_right hS]
    rw [hsingle, cubeSum_single]

/-- **Exact `2`-Forrelation Sign-Recovery Identity (`forr_sign_recovery_identity`)**:
    for ANY `f, g` and ANY query point `x : Fin n → Bool`:
    `∑_z ψ_unnorm(f, g)(z) · (-1)^{z · x} = 2^n · (-1)^{f(x)} · W(g, x)`.
    When `psiForr f g` has unit marginals outside `S`, the LHS restricts solely to `z` supported
    on `S`, fixing the global sign `σ ∈ {-1, +1}` of `|φ⟩_S` (and `sgn(Φ(f, g))`) from a single
    query to `f(x)` and `W(g, x)`! -/
theorem forr_sign_recovery_identity {n : Nat} (f g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    cubeSum (fun z : Fin n → Bool => psiForrUnnorm f g z * bsign (bitVecDot z x)) =
      (2 ^ n : Int) * bsign (f x) * boolWalshInt g x := by
  have hexp : ∀ z : Fin n → Bool,
      psiForrUnnorm f g z * bsign (bitVecDot z x) =
        cubeSum (fun u : Fin n → Bool =>
          bsign (f u) * boolWalshInt g u * bsign (bitVecDot z (vecXor u x))) := by
    intro z
    rw [psiForrUnnorm_eq_walsh, ← cubeSum_mul_right]
    congr 1; funext u
    rw [bitVecDot_xor_right, bsign_xor]; poly_ring_r
  simp only [hexp]
  rw [cubeSum_comm]
  have horth : ∀ u : Fin n → Bool,
      cubeSum (fun z : Fin n → Bool => bsign (f u) * boolWalshInt g u * bsign (bitVecDot z (vecXor u x))) =
        if u = x then (2 ^ n : Int) * bsign (f x) * boolWalshInt g x else 0 := by
    intro u
    rw [cubeSum_mul_left]
    have hdot : cubeSum (fun z : Fin n → Bool => bsign (bitVecDot z (vecXor u x))) =
        if vecXor u x = vecZero then (2 ^ n : Int) else 0 := phaseSum_bitVecDot (vecXor u x)
    rw [hdot]
    by_cases hux : u = x
    · subst hux
      have hz : vecXor u u = vecZero := by funext i; unfold vecXor vecZero zeroVec; cases u i <;> rfl
      simp only [hz, ↓reduceIte]; poly_ring_r
    · have hnz : vecXor u x ≠ vecZero := fun h => hux (by
        funext i; have hi := congrFun h i; unfold vecXor vecZero zeroVec at hi
        cases h1 : u i <;> cases h2 : x i <;> simp [h1, h2] at hi ⊢)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnz), Int.mul_zero,
          ite_eq_right_iff.mpr (fun h => absurd h hux)]
  simp only [horth, cubeSum_single]

/-! #### Non-Local Width-6 ROBP Escape Witness (`f = b ⊕ AND_{2m}`, `g = b`) -/

/-- All-ones conjunction `AND_n(x) = ⋀_{i=0}^{n-1} x_i`. -/
def allOnes (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (∀ i : Fin n, x i = true)

/-- Non-local perturbed bent function `f_m(x) = b_m(x) ⊕ AND_{2m}(x)` on `2m` bits. -/
def bentXorAllOnes (m : Nat) (x : Fin (2 * m) → Bool) : Bool :=
  xor (bentMatching m x) (allOnes (2 * m) x)

/-- 6-state encoding for `bentXorAllOnesROBP`:
    - `0..3`: `allSoFar = false`, encoding `(par, acc) = (0,0), (0,1), (1,0), (1,1)`
    - `4, 5`: `allSoFar = true`, encoding `par = false` (`4`) and `par = true` (`5`). -/
def step6First (b : Bool) (s : Fin 6) : Fin 6 :=
  match s.val, b with
  | 0, false => ⟨0, by decide⟩ | 0, true => ⟨1, by decide⟩
  | 2, false => ⟨2, by decide⟩ | 2, true => ⟨3, by decide⟩
  | 4, false => ⟨0, by decide⟩ | 4, true => ⟨4, by decide⟩
  | 5, false => ⟨2, by decide⟩ | 5, true => ⟨5, by decide⟩
  | _, _ => ⟨0, by decide⟩

def step6Second (b : Bool) (s : Fin 6) : Fin 6 :=
  match s.val, b with
  | 0, _     => ⟨0, by decide⟩
  | 1, false => ⟨0, by decide⟩ | 1, true => ⟨2, by decide⟩
  | 2, _     => ⟨2, by decide⟩
  | 3, false => ⟨2, by decide⟩ | 3, true => ⟨0, by decide⟩
  | 4, false => ⟨0, by decide⟩ | 4, true => ⟨5, by decide⟩
  | 5, false => ⟨2, by decide⟩ | 5, true => ⟨4, by decide⟩
  | _, _     => ⟨0, by decide⟩

def accept6 (s : Fin 6) : Bool :=
  match s.val with
  | 2 => true
  | 4 => true
  | _ => false

def state6Boundary (par allSoFar : Bool) : Fin 6 :=
  match par, allSoFar with
  | false, false => ⟨0, by decide⟩
  | true,  false => ⟨2, by decide⟩
  | false, true  => ⟨4, by decide⟩
  | true,  true  => ⟨5, by decide⟩

/-- 2-bit pair block for the width-6 `b ⊕ AND_{2m}` ROBP. -/
def pairBlock6ROBP : ROBP 2 6 where
  start := ⟨4, by decide⟩
  step := fun i => if i.val = 0 then step6First else step6Second
  accept := accept6

/-- Explicit **width-6 ROBP** computing `bentXorAllOnes m = b_m ⊕ AND_{2m}` on `2m` bits. -/
def bentXorAllOnesROBP : (m : Nat) → ROBP (2 * m) 6
  | 0 => { start := ⟨4, by decide⟩, step := fun i => i.elim0, accept := accept6 }
  | m + 1 => (bentXorAllOnesROBP m).append pairBlock6ROBP

private theorem pairBlock6ROBP_runFrom (p all : Bool) (x : Fin 2 → Bool) :
    pairBlock6ROBP.runFrom (state6Boundary p all) x =
      state6Boundary (xor p (x ⟨0, by decide⟩ && x ⟨1, by decide⟩))
                     (all && (x ⟨0, by decide⟩ && x ⟨1, by decide⟩)) := by
  simp only [ROBP.runFrom, ROBP.dropLast, pairBlock6ROBP, Fin.val_last, Fin.val_castSucc]
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  have h0 : ((Fin.last 0).castSucc : Fin 2) = ⟨0, by decide⟩ := rfl
  have h1 : (Fin.last 1 : Fin 2) = ⟨1, by decide⟩ := rfl
  rw [h0, h1]
  cases p <;> cases all <;> cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> rfl

theorem bentXorAllOnesROBP_runFrom :
    (m : Nat) → (p all : Bool) → (x : Fin (2 * m) → Bool) →
    (bentXorAllOnesROBP m).runFrom (state6Boundary p all) x =
      state6Boundary (xor p (bentMatching m x)) (all && allOnes (2 * m) x)
  | 0, p, all, x => by
      have hall : allOnes 0 x = true := by unfold allOnes; exact decide_eq_true (fun i => i.elim0)
      simp only [ROBP.runFrom, bentMatching, hall, Bool.xor_false, Bool.and_true]
  | m + 1, p, all, x => by
      let xL : Fin (2 * m) → Bool := fun j => x ⟨j.val, by omega⟩
      let xR : Fin 2 → Bool := fun j => x ⟨2 * m + j.val, by omega⟩
      have happ : x = appendVec xL xR := by
        funext k; unfold appendVec xL xR
        by_cases hk : k.val < 2 * m
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp only; omega
      have hall_split : allOnes (2 * (m + 1)) x =
          (allOnes (2 * m) xL && (x ⟨2 * m, by omega⟩ && x ⟨2 * m + 1, by omega⟩)) := by
        unfold allOnes xL
        by_cases h1 : ∀ i : Fin (2 * (m + 1)), x i = true
        · have hL : ∀ j : Fin (2 * m), x ⟨j.val, by omega⟩ = true := fun j => h1 ⟨j.val, by omega⟩
          have ha : x ⟨2 * m, by omega⟩ = true := h1 ⟨2 * m, by omega⟩
          have hb : x ⟨2 * m + 1, by omega⟩ = true := h1 ⟨2 * m + 1, by omega⟩
          rw [decide_eq_true h1, decide_eq_true hL, ha, hb]; rfl
        · rw [decide_eq_false h1]
          cases hL : decide (∀ j : Fin (2 * m), x ⟨j.val, by omega⟩ = true)
          · rfl
          · cases ha : x ⟨2 * m, by omega⟩
            · rfl
            · cases hb : x ⟨2 * m + 1, by omega⟩
              · rfl
              · exfalso; apply h1; intro i
                have hL' := of_decide_eq_true hL
                by_cases hilt : i.val < 2 * m
                · exact hL' ⟨i.val, hilt⟩
                · have hcases : i.val = 2 * m ∨ i.val = 2 * m + 1 := by have := i.isLt; omega
                  rcases hcases with he | he
                  · have hi : i = ⟨2 * m, by omega⟩ := Fin.ext he; rw [hi, ha]
                  · have hi : i = ⟨2 * m + 1, by omega⟩ := Fin.ext he; rw [hi, hb]
      conv => lhs; rw [happ]
      unfold bentXorAllOnesROBP
      rw [ROBP.runFrom_append, bentXorAllOnesROBP_runFrom m p all xL, pairBlock6ROBP_runFrom]
      simp only [bentMatching, hall_split, xL, xR]
      have h0 : 2 * m + 0 = 2 * m := Nat.add_zero _
      simp only [h0]
      cases p <;> cases all <;> cases bentMatching m (fun j : Fin (2 * m) => x ⟨j.val, by omega⟩) <;>
        cases allOnes (2 * m) (fun j : Fin (2 * m) => x ⟨j.val, by omega⟩) <;>
        cases x ⟨2 * m, by omega⟩ <;> cases x ⟨2 * m + 1, by omega⟩ <;> rfl

/-- Exact width-6 ROBP certification: `(bentXorAllOnesROBP m).eval = bentXorAllOnes m`. -/
theorem bentXorAllOnesROBP_eval (m : Nat) (x : Fin (2 * m) → Bool) :
    (bentXorAllOnesROBP m).eval x = bentXorAllOnes m x := by
  unfold ROBP.eval ROBP.run bentXorAllOnes
  have hstart : ∀ k, (bentXorAllOnesROBP k).start = state6Boundary false true := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact ih
  have hacc : (bentXorAllOnesROBP m).accept = accept6 := by cases m <;> rfl
  rw [hstart m, hacc, bentXorAllOnesROBP_runFrom m false true x, Bool.false_xor, Bool.true_and]
  cases bentMatching m x <;> cases allOnes (2 * m) x <;> rfl

/-- Exact unnormalized statevector of `f = b_m ⊕ AND_{2m}`, `g = b_m`:
    `ψ_unnorm(z) = 2^{3m} δ_{z, 0} - 2^{m+1} (-1)^{z · 1^{2m}}`. -/
theorem psiForrUnnorm_bentXorAllOnes (m : Nat) (z : Fin (2 * m) → Bool) :
    psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z =
      (if z = vecZero then (2 ^ (3 * m) : Int) else 0) -
      (2 ^ (m + 1) : Int) * bsign (bitVecDot z (fun _ => true)) := by
  rw [psiForrUnnorm_eq_walsh]
  have hw : ∀ x : Fin (2 * m) → Bool,
      boolWalshInt (bentMatching m) x = (2 ^ m : Int) * bsign (bentMatching m x) := by
    intro x; unfold boolWalshInt
    have h1 : (fun y : Fin (2 * m) → Bool => bsign (xor (bentMatching m y) (bitVecDot y x))) =
        (fun y => bsign (xor (bitVecDot x y) (bentMatching m y))) := by
      funext y; rw [bitVecDot_comm y x]; cases bentMatching m y <;> cases bitVecDot x y <;> rfl
    rw [h1]; exact bentMatching_walsh_sum m x
  have hcancel : ∀ x : Fin (2 * m) → Bool,
      bsign (bitVecDot z x) * bsign (bentXorAllOnes m x) * boolWalshInt (bentMatching m) x =
        (2 ^ m : Int) * (bsign (bitVecDot z x) -
          (if x = (fun _ => true) then 2 * bsign (bitVecDot z (fun _ => true)) else 0)) := by
    intro x
    rw [hw x]
    unfold bentXorAllOnes allOnes
    have hsq : bsign (bentMatching m x) * bsign (bentMatching m x) = 1 := by cases bentMatching m x <;> rfl
    by_cases hx : x = (fun _ => true)
    · subst hx
      have hdec : decide (∀ i : Fin (2 * m), (fun _ : Fin (2 * m) => true) i = true) = true :=
        decide_eq_true (fun _ => rfl)
      have hbt : bsign true = -1 := rfl
      rw [hdec, ite_eq_left rfl, bsign_xor, hbt]
      calc bsign (bitVecDot z fun _ => true) * (bsign (bentMatching m fun _ => true) * -1) *
            ((2 ^ m : Int) * bsign (bentMatching m fun _ => true))
          = (2 ^ m : Int) * (bsign (bentMatching m fun _ => true) * bsign (bentMatching m fun _ => true)) *
            (-(bsign (bitVecDot z fun _ => true))) := by poly_ring_r
        _ = (2 ^ m : Int) * (bsign (bitVecDot z fun _ => true) - 2 * bsign (bitVecDot z fun _ => true)) := by
          rw [hsq]; poly_ring_r
    · have hnot : ¬ (∀ i : Fin (2 * m), x i = true) := fun hall => hx (funext hall)
      simp only [hnot, decide_false, ↓reduceIte, hx, Bool.xor_false]
      calc bsign (bitVecDot z x) * bsign (bentMatching m x) * ((2 ^ m : Int) * bsign (bentMatching m x))
          = (2 ^ m : Int) * (bsign (bentMatching m x) * bsign (bentMatching m x)) * bsign (bitVecDot z x) := by poly_ring_r
        _ = (2 ^ m : Int) * (bsign (bitVecDot z x) - 0) := by rw [hsq]; poly_ring_r
  simp only [hcancel, cubeSum_mul_left, cubeSum_sub, cubeSum_single]
  have hdot : cubeSum (fun x : Fin (2 * m) → Bool => bsign (bitVecDot z x)) =
      if z = vecZero then (2 ^ (2 * m) : Int) else 0 := by
    have hc : (fun x : Fin (2 * m) → Bool => bsign (bitVecDot z x)) =
        (fun x => bsign (bitVecDot x z)) := funext fun x => by rw [bitVecDot_comm]
    rw [hc]; exact phaseSum_bitVecDot z
  rw [hdot, Int.mul_sub]
  have h1 : (2 ^ m : Int) * (if z = vecZero then (2 ^ (2 * m) : Int) else 0) =
      if z = vecZero then (2 ^ (3 * m) : Int) else 0 := by
    by_cases hz : z = vecZero
    · simp only [hz, ↓reduceIte, ← Int.pow_add]; congr 1; omega
    · simp only [hz, ↓reduceIte, Int.mul_zero]
  have h2 : (2 ^ m : Int) * (2 * bsign (bitVecDot z fun _ => true)) =
      (2 ^ (m + 1) : Int) * bsign (bitVecDot z fun _ => true) := by
    rw [Int.pow_succ]; poly_ring_r
  rw [h1, h2]

private theorem cubeSum_bit_true_count :
    {n : Nat} → (i : Fin n) →
    cubeSum (fun z : Fin n → Bool => if z i = true then (1 : Int) else 0) = (2 ^ (n - 1) : Int)
  | 0, i => i.elim0
  | n + 1, i => by
      simp only [cubeSum, Nat.add_sub_cancel]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h0 : (fun z : Fin n → Bool => if bsnoc z false (Fin.last n) = true then (1 : Int) else 0) =
            (fun _ => 0) := funext fun z => by simp [bsnoc_last]
        have h1 : (fun z : Fin n → Bool => if bsnoc z true (Fin.last n) = true then (1 : Int) else 0) =
            (fun _ => 1) := funext fun z => by simp [bsnoc_last]
        rw [h0, h1, cubeSum_zero_const, cubeSum_const_int]; omega
      · have h0 : (fun z : Fin n → Bool => if bsnoc z false j.castSucc = true then (1 : Int) else 0) =
            (fun z => if z j = true then 1 else 0) := funext fun z => by rw [bsnoc_castSucc]
        have h1 : (fun z : Fin n → Bool => if bsnoc z true j.castSucc = true then (1 : Int) else 0) =
            (fun z => if z j = true then 1 else 0) := funext fun z => by rw [bsnoc_castSucc]
        rw [h0, h1, cubeSum_bit_true_count j]
        cases n with
        | zero => exact j.elim0
        | succ k =>
            have hk : k + 1 - 1 = k := by omega
            rw [hk, Int.pow_succ]; omega

/-- **Non-Local Width-6 ROBP Escape Theorem (`nonlocal_width6_breaks_quantization_gap`)**:
    for every `m ≥ 1` (`n = 2m`), letting `f = (bentXorAllOnesROBP m).eval` (exact width 6)
    and `g = (bentMatchingROBP m).eval` (exact width 4):
    1. Exact unnormalized `2`-Forrelation sum: `S(f, g) = 2^{3m} - 2^{m+1}`,
    2. Exact `2`-Forrelation amplitude: `Φ(f, g) = 1 - (1/2)^{2m - 1}` in `DyadicQ`,
    3. Exact single-qubit defect on EVERY qubit `i : Fin (2 * m)`:
       `1 - marginalZero (psiForr f g) i = (1/2)^{2m - 1}`,
    4. Breaking EVERY constant quantization floor `2^{-L}`: at `m = L + 1`, EVERY qubit `i` has
       `0 < 1 - p_i(0) < (1/2)^L` (so `|S_imp| = 2(L + 1)` violates any constant gap `2^{-L}`),
       while `Φ(f, g) = 1 - (1/2)^{2L + 1} > 1 - (1/2)^L`! -/
theorem nonlocal_width6_breaks_quantization_gap (m : Nat) (hm : 1 ≤ m) :
    let f := (bentXorAllOnesROBP m).eval
    let g := (bentMatchingROBP m).eval
    phaseSum (forrelationPhase f g) = (2 ^ (3 * m) : Int) - (2 ^ (m + 1) : Int) ∧
    twoForrAmplitude f g = 1 - npow halfQ (2 * m - 1) ∧
    (∀ i : Fin (2 * m), 1 - marginalZero (psiForr f g) i = npow halfQ (2 * m - 1)) ∧
    (∀ L : Nat, L < 2 * m - 1 → ∀ i : Fin (2 * m),
      (0 : DyadicQ) < 1 - marginalZero (psiForr f g) i ∧
      1 - marginalZero (psiForr f g) i < npow halfQ L) := by
  intro f g
  have hf : f = bentXorAllOnes m := funext (bentXorAllOnesROBP_eval m)
  have hg : g = bentMatching m := funext (bentMatchingROBP_eval m)
  rw [hf, hg]
  have hS : phaseSum (forrelationPhase (bentXorAllOnes m) (bentMatching m)) =
      (2 ^ (3 * m) : Int) - (2 ^ (m + 1) : Int) := by
    have h0 : phaseSum (forrelationPhase (bentXorAllOnes m) (bentMatching m)) =
        psiForrUnnorm (bentXorAllOnes m) (bentMatching m) vecZero := by
      unfold phaseSum forrelationPhase psiForrUnnorm
      rw [cubeSum_appendVec (fun x y => bsign (xor (xor (bentXorAllOnes m x) (bitVecDot x y)) (bentMatching m y)))]
      congr 1; funext x; congr 1; funext y
      rw [bitVecDot_zero_left]
      cases bentXorAllOnes m x <;> cases bitVecDot x y <;> cases bentMatching m y <;> rfl
    rw [h0, psiForrUnnorm_bentXorAllOnes m vecZero, bitVecDot_zero_left]
    simp [bsign]
  have hPhi : twoForrAmplitude (bentXorAllOnes m) (bentMatching m) = 1 - npow halfQ (2 * m - 1) := by
    unfold twoForrAmplitude
    rw [hS, intCast_sub]
    have h6m : 3 * (2 * m) = 3 * m + 3 * m := by omega
    rw [h6m, npow_add, invSqrt2Q_npow_sq, mul_sub]
    have h1 : npow halfQ (3 * m) * intCast (2 ^ (3 * m) : Int) = 1 := by
      have hnat : (2 ^ (3 * m) : Int) = ((2 ^ (3 * m) : Nat) : Int) := by norm_cast
      rw [hnat, mul_comm, two_pow_mul_halfQ_pow (3 * m)]
    have h2 : npow halfQ (3 * m) * intCast (2 ^ (m + 1) : Int) = npow halfQ (2 * m - 1) := by
      have hexp : 3 * m = (m + 1) + (2 * m - 1) := by omega
      have hnat : (2 ^ (m + 1) : Int) = ((2 ^ (m + 1) : Nat) : Int) := by norm_cast
      rw [hexp, npow_add, hnat]
      calc (npow halfQ (m + 1) * npow halfQ (2 * m - 1)) * intCast ((2 ^ (m + 1) : Nat) : Int)
          = (intCast ((2 ^ (m + 1) : Nat) : Int) * npow halfQ (m + 1)) * npow halfQ (2 * m - 1) := by poly_ring_r
        _ = npow halfQ (2 * m - 1) := by rw [two_pow_mul_halfQ_pow (m + 1), one_mul]
    rw [h1, h2]
  have hmarg : ∀ i : Fin (2 * m),
      1 - marginalZero (psiForr (bentXorAllOnes m) (bentMatching m)) i = npow halfQ (2 * m - 1) := by
    intro i
    have hsplit : marginalZero (psiForr (bentXorAllOnes m) (bentMatching m)) i +
        cubeSum (fun z => if z i = true then
          psiForr (bentXorAllOnes m) (bentMatching m) z * psiForr (bentXorAllOnes m) (bentMatching m) z else 0) = 1 := by
      rw [← psiForr_unit_norm (bentXorAllOnes m) (bentMatching m)]
      unfold marginalZero; rw [← cubeSum_add]
      congr 1; funext z; cases z i <;> simp [add_zero, zero_add]
    have h1sub : 1 - marginalZero (psiForr (bentXorAllOnes m) (bentMatching m)) i =
        cubeSum (fun z => if z i = true then
          psiForr (bentXorAllOnes m) (bentMatching m) z * psiForr (bentXorAllOnes m) (bentMatching m) z else 0) := by
      apply add_left_cancel (a := marginalZero (psiForr (bentXorAllOnes m) (bentMatching m)) i)
      rw [hsplit]; poly_ring_r
    rw [h1sub]
    have hsq_dy : cubeSum (fun z : Fin (2 * m) → Bool => if z i = true then
          psiForr (bentXorAllOnes m) (bentMatching m) z * psiForr (bentXorAllOnes m) (bentMatching m) z else 0) =
        npow halfQ (6 * m) * intCast (cubeSum (fun z : Fin (2 * m) → Bool =>
          if z i = true then
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z *
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z
          else 0)) := by
      rw [← cubeSum_intCast, ← cubeSum_mul_left]
      congr 1; funext z
      by_cases hzi : z i = true
      · simp only [hzi, ↓reduceIte, psiForr, intCast_mul]
        have h6 : 3 * (2 * m) = 6 * m := by omega
        rw [h6]
        calc (npow invSqrt2Q (6 * m) * intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z)) *
             (npow invSqrt2Q (6 * m) * intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z))
            = (npow invSqrt2Q (6 * m) * npow invSqrt2Q (6 * m)) *
              (intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z) *
               intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z)) := by poly_ring_r
          _ = npow halfQ (6 * m) *
              (intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z) *
               intCast (psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z)) := by rw [invSqrt2Q_npow_sq]
      · rw [ite_eq_right hzi, ite_eq_right hzi, intCast_zero, mul_zero]
    rw [hsq_dy]
    have hint : cubeSum (fun z : Fin (2 * m) → Bool =>
          if z i = true then
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z *
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z
          else 0) = ((2 ^ (4 * m + 1) : Nat) : Int) := by
      have hconst_term : ∀ z : Fin (2 * m) → Bool,
          (if z i = true then
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z *
            psiForrUnnorm (bentXorAllOnes m) (bentMatching m) z
           else 0) =
          (2 ^ (2 * m + 2) : Int) * (if z i = true then 1 else 0) := by
        intro z
        by_cases hzi : z i = true
        · have hnz : z ≠ vecZero := fun h => by
            have := congrFun h i; unfold vecZero zeroVec at this; rw [hzi] at this; exact Bool.noConfusion this
          simp only [hzi, ↓reduceIte, Int.mul_one, psiForrUnnorm_bentXorAllOnes]
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]
          have hsqb : bsign (bitVecDot z fun _ => true) * bsign (bitVecDot z fun _ => true) = 1 := by
            cases bitVecDot z fun _ => true <;> rfl
          have hpow : (2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int) = (2 ^ (2 * m + 2) : Int) := by
            rw [← Int.pow_add]; congr 1; omega
          calc (0 - (2 ^ (m + 1) : Int) * bsign (bitVecDot z fun _ => true)) *
               (0 - (2 ^ (m + 1) : Int) * bsign (bitVecDot z fun _ => true))
              = ((2 ^ (m + 1) : Int) * (2 ^ (m + 1) : Int)) *
                (bsign (bitVecDot z fun _ => true) * bsign (bitVecDot z fun _ => true)) := by poly_ring_r
            _ = (2 ^ (2 * m + 2) : Int) := by rw [hpow, hsqb, Int.mul_one]
        · rw [ite_eq_right hzi, ite_eq_right hzi, Int.mul_zero]
      simp only [hconst_term, cubeSum_mul_left, cubeSum_bit_true_count i, ← Int.pow_add]
      have hexp : 2 * m + 2 + (2 * m - 1) = 4 * m + 1 := by omega
      rw [hexp]; norm_cast
    rw [hint]
    have h6 : 6 * m = (4 * m + 1) + (2 * m - 1) := by omega
    rw [h6, npow_add]
    calc (npow halfQ (4 * m + 1) * npow halfQ (2 * m - 1)) * intCast ((2 ^ (4 * m + 1) : Nat) : Int)
        = (intCast ((2 ^ (4 * m + 1) : Nat) : Int) * npow halfQ (4 * m + 1)) * npow halfQ (2 * m - 1) := by poly_ring_r
      _ = npow halfQ (2 * m - 1) := by rw [two_pow_mul_halfQ_pow (4 * m + 1), one_mul]
  refine ⟨hS, hPhi, hmarg, ?_⟩
  intro L hL i
  rw [hmarg i]
  refine ⟨npow_halfQ_pos (2 * m - 1), ?_⟩
  -- Prove `npow halfQ (2 * m - 1) < npow halfQ L` from `L < 2 * m - 1`!
  have hhalf_lt_one : halfQ < (1 : DyadicQ) := by
    have hsub : (1 : DyadicQ) - halfQ = halfQ := by
      show DyadicQ.mk Dyadic.one - DyadicQ.mk Dyadic.half = DyadicQ.mk Dyadic.half
      rw [← DyadicQ.mk_sub]; exact Quotient.sound (by decide)
    rw [← sub_pos_iff, hsub]; exact halfQ_pos
  have hdec : ∀ (a b : Nat), a < b → npow halfQ b < npow halfQ a := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    subst hd
    have hpow_lt : ∀ k : Nat, npow halfQ (k + 1) < (1 : DyadicQ) := by
      intro k; induction k with
      | zero => exact hhalf_lt_one
      | succ k ih =>
          have hnp : npow halfQ (k + 2) = npow halfQ (k + 1) * halfQ := rfl
          rw [hnp]
          have h1 := mul_lt_mul_of_pos_left_ord halfQ_pos ih
          rw [mul_comm, mul_one] at h1
          exact LinearOrderedCommRing.lt_trans h1 hhalf_lt_one
    rw [npow_add]
    have h1 := mul_lt_mul_of_pos_left_ord (npow_halfQ_pos a) (hpow_lt d)
    rwa [mul_one] at h1
  exact hdec L (2 * m - 1) hL

end PvPCore
