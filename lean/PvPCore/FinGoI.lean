/-
  PvPCore/FinGoI.lean
  Repaired block-matrix Finitary Geometry of Interaction (FinGoI):
  1. Nilpotent Trace Trap (strictly lower-triangular feedback has zero trace for all k >= 1)
     vs. open boundary-to-boundary Schur-complement execution computing H * H = I_2.
  2. Exact SubPerm Closure of Deterministic GoI (row/col sums <= 1, zero ray branching, sde = 0)
     plus constructive equivalence with partial injections `Fin n -> Option (Fin m)`.
  3. Certified 1-query Deutsch separation: orthogonal Hadamard conduct U_Q separates I_2 vs Z
     into orthogonal basis states |0> vs |1>, whereas ZERO classical {0,1} sub-permutation
     conducts can separate any diagonal sign oracles in computational-basis probabilities.
-/

import PvPCore.Dyadic

namespace PvPCore

/-! ### Part 1: Nilpotent Trace Trap & Open Schur-Complement Execution (`execGoI`) -/

/-- A square `Dyadic` matrix is strictly lower-triangular (DAG-ordered) if all entries on or above
    the diagonal vanish modulo `Dyadic.equiv`. -/
def IsStrictlyLower {n : Nat} (M : Mat n n Dyadic) : Prop :=
  ∀ i j : Fin n, i.val ≤ j.val → M i j ≈ Dyadic.zero

instance {n : Nat} (M : Mat n n Dyadic) : Decidable (IsStrictlyLower M) := by
  unfold IsStrictlyLower
  infer_instance

theorem matMul_id_left_dyadic {m n : Nat} (M : Mat m n Dyadic) :
    MatEquiv (matMul (matId m) M) M := by
  intro i j
  simp only [matMul, matId]
  have hcongr : ∀ l : Fin m,
      (if i = l then Dyadic.one else Dyadic.zero) * M l j ≈
      (if l = i then M i j else Dyadic.zero) := by
    intro l
    by_cases hli : l = i
    · subst hli
      simp only [↓reduceIte]
      exact Dyadic.one_mul (M l j)
    · have hil : i ≠ l := fun h => hli h.symm
      simp only [hil, hli, ↓reduceIte]
      exact Dyadic.zero_mul (M l j)
  exact Dyadic.equiv_trans (finSum_dyadic_congr hcongr) (finSum_dyadic_single i (M i j))

/-- Inductive shift lemma: for strictly lower-triangular `M`, `(M^k)_{i,j} ≈ 0`
    whenever `i < j + k` (for all `k ≥ 1`). -/
theorem strictlyLower_pow_zero {n : Nat} (M : Mat n n Dyadic) (hM : IsStrictlyLower M) :
    ∀ k : Nat, 1 ≤ k → ∀ i j : Fin n, i.val < j.val + k → (matPow M k) i j ≈ Dyadic.zero := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      intro i j hij
      cases k with
      | zero =>
          have h1 : (matPow M 1) i j ≈ M i j := matMul_id_left_dyadic M i j
          exact Dyadic.equiv_trans h1 (hM i j (by omega))
      | succ k' =>
          change finSum (fun l : Fin n => (matPow M (k' + 1)) i l * M l j) ≈ Dyadic.zero
          have hterm : ∀ l : Fin n, (matPow M (k' + 1)) i l * M l j ≈ Dyadic.zero := by
            intro l
            by_cases hlj : l.val ≤ j.val
            · exact Dyadic.equiv_trans
                (Dyadic.mul_congr (Dyadic.equiv_refl _) (hM l j hlj))
                (Dyadic.mul_zero _)
            · have hil : i.val < l.val + (k' + 1) := by omega
              have hleft := ih (by omega) i l hil
              exact Dyadic.equiv_trans
                (Dyadic.mul_congr hleft (Dyadic.equiv_refl _))
                (Dyadic.zero_mul _)
          exact Dyadic.equiv_trans (finSum_dyadic_congr hterm) finSum_dyadic_zero

/-- Any strictly lower-triangular `n × n` matrix (`n ≥ 1`) is nilpotent of index `≤ n`. -/
theorem strictlyLower_nilpotent {n : Nat} (hn : 1 ≤ n) (M : Mat n n Dyadic)
    (hM : IsStrictlyLower M) : MatEquiv (matPow M n) (matZero n n) := by
  intro i j
  exact strictlyLower_pow_zero M hM n hn i j (by omega)

/-- Nilpotent Trace Trap: for EVERY strictly lower-triangular (DAG) feedback matrix `M`
    and EVERY `k ≥ 1`, the closed loop trace `Tr(M^k)` vanishes identically! -/
theorem strictlyLower_trace_pow_zero {n : Nat} (M : Mat n n Dyadic)
    (hM : IsStrictlyLower M) (k : Nat) (hk : 1 ≤ k) :
    matTrace (matPow M k) ≈ Dyadic.zero := by
  unfold matTrace
  have hdiag : ∀ i : Fin n, (matPow M k) i i ≈ Dyadic.zero := fun i =>
    strictlyLower_pow_zero M hM k hk i i (by omega)
  exact Dyadic.equiv_trans (finSum_dyadic_congr hdiag) finSum_dyadic_zero

/-- Truncated Neumann series `sum_{k=0}^{K-1} M^k` over `Dyadic`. -/
def neumannSum {d : Nat} (M : Mat d d Dyadic) : Nat → Mat d d Dyadic
  | 0 => matZero d d
  | K + 1 => matAdd (neumannSum M K) (matPow M K)

/-- Open boundary-to-boundary Schur-complement GoI execution over `Dyadic`:
    `execGoI u11 u12 u21 u22 A K = u22 + u21 * A * (sum_{k=0}^{K-1} (u11 * A)^k) * u12`. -/
def execGoI {d e : Nat}
    (u11 : Mat d d Dyadic) (u12 : Mat d e Dyadic)
    (u21 : Mat e d Dyadic) (u22 : Mat e e Dyadic)
    (A : Mat d d Dyadic) (K : Nat) : Mat e e Dyadic :=
  matAdd u22 (matMul (matMul (matMul u21 A) (neumannSum (matMul u11 A) K)) u12)

/-- Assemble four blocks `u11, u12, u21, u22` into a `(d + e) × (d + e)` block matrix. -/
def blockMat {d e : Nat} {R : Type}
    (u11 : Mat d d R) (u12 : Mat d e R)
    (u21 : Mat e d R) (u22 : Mat e e R) : Mat (d + e) (d + e) R := fun i j =>
  if hi : i.val < d then
    if hj : j.val < d then u11 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else u12 ⟨i.val, hi⟩ ⟨j.val - d, by omega⟩
  else
    if hj : j.val < d then u21 ⟨i.val - d, by omega⟩ ⟨j.val, hj⟩
    else u22 ⟨i.val - d, by omega⟩ ⟨j.val - d, by omega⟩

/-- Extract the four blocks of a `(d + e) × (d + e)` matrix. -/
def block11 {d e : Nat} {R : Type} (U : Mat (d + e) (d + e) R) : Mat d d R :=
  fun i j => U (Fin.castAdd e i) (Fin.castAdd e j)

def block12 {d e : Nat} {R : Type} (U : Mat (d + e) (d + e) R) : Mat d e R :=
  fun i j => U (Fin.castAdd e i) (Fin.natAdd d j)

def block21 {d e : Nat} {R : Type} (U : Mat (d + e) (d + e) R) : Mat e d R :=
  fun i j => U (Fin.natAdd d i) (Fin.castAdd e j)

def block22 {d e : Nat} {R : Type} (U : Mat (d + e) (d + e) R) : Mat e e R :=
  fun i j => U (Fin.natAdd d i) (Fin.natAdd d j)

/-! ### Concrete 2-Stage Orthogonal Hadamard Interferometer Witness (`d = 4, e = 2`) -/

/-- Internal feedback routing stage 0 (`0..1`) -> stage 1 (`2..3`) via `I_2` (strictly lower-triangular). -/
def interfU11 : Mat 4 4 Dyadic := fun i j =>
  if i.val = j.val + 2 then Dyadic.one else Dyadic.zero

/-- External -> Stage 0 (`0..1`) via `H`. -/
def interfU12 : Mat 4 2 Dyadic := fun i j =>
  if h : i.val < 2 then hadamard2 ⟨i.val, h⟩ j else Dyadic.zero

/-- Stage 1 (`2..3`) -> External via `H`. -/
def interfU21 : Mat 2 4 Dyadic := fun i j =>
  if h : 2 ≤ j.val then hadamard2 i ⟨j.val - 2, by omega⟩ else Dyadic.zero

/-- No direct external-to-external bypass. -/
def interfU22 : Mat 2 2 Dyadic := matZero 2 2

/-- Full `6 × 6` orthogonal conduct for the 2-stage Hadamard interferometer. -/
def interfU6 : Mat (4 + 2) (4 + 2) Dyadic := blockMat interfU11 interfU12 interfU21 interfU22

theorem interfU6_orthogonal :
    MatEquiv (matMul (transpose interfU6) interfU6) (matId 6) := by
  decide

theorem interf_feedback_strictlyLower :
    IsStrictlyLower (matMul interfU11 (matId 4)) := by
  decide

theorem interf_feedback_nonzero :
    ¬ MatEquiv (matMul interfU11 (matId 4)) (matZero 4 4) := by
  decide

theorem interf_feedback_nilpotent2 :
    MatEquiv (matPow (matMul interfU11 (matId 4)) 2) (matZero 4 4) := by
  decide

/-- The internal feedback loop `M = U_11 * I_4` suffers the Nilpotent Trace Trap for ALL `k ≥ 1`. -/
theorem interf_feedback_trace_trap (k : Nat) (hk : 1 ≤ k) :
    matTrace (matPow (matMul interfU11 (matId 4)) k) ≈ Dyadic.zero :=
  strictlyLower_trace_pow_zero _ interf_feedback_strictlyLower k hk

/-- Yet open boundary-to-boundary execution `execGoI` escapes the trace trap and computes `H * H = I_2`! -/
theorem interf_execGoI_eq_id2 :
    MatEquiv (execGoI interfU11 interfU12 interfU21 interfU22 (matId 4) 2) (matId 2) := by
  decide

theorem interf_execGoI_trace_two :
    matTrace (execGoI interfU11 interfU12 interfU21 interfU22 (matId 4) 2) ≈ Dyadic.ofInt 2 := by
  decide

/-! ### Part 2: `SubPerm` Closure of Deterministic GoI -/

/-- A `{0, 1}` sub-permutation matrix over `Nat`: every row sum `≤ 1` and every column sum `≤ 1`. -/
def IsSubPerm {m n : Nat} (M : Mat m n Nat) : Prop :=
  (∀ i : Fin m, finSum (fun j : Fin n => M i j) ≤ 1) ∧
  (∀ j : Fin n, finSum (fun i : Fin m => M i j) ≤ 1)

instance {m n : Nat} (M : Mat m n Nat) : Decidable (IsSubPerm M) := by
  unfold IsSubPerm
  infer_instance

theorem IsSubPerm.entry_le_one {m n : Nat} {M : Mat m n Nat} (hM : IsSubPerm M)
    (i : Fin m) (j : Fin n) : M i j ≤ 1 :=
  Nat.le_trans (finSum_nat_elem_le (fun j' => M i j') j) (hM.1 i)

theorem IsSubPerm.entry_zero_or_one {m n : Nat} {M : Mat m n Nat} (hM : IsSubPerm M)
    (i : Fin m) (j : Fin n) : M i j = 0 ∨ M i j = 1 := by
  have h := hM.entry_le_one i j
  omega

theorem IsSubPerm.transpose {m n : Nat} {M : Mat m n Nat} (hM : IsSubPerm M) :
    IsSubPerm (PvPCore.transpose M) :=
  ⟨hM.2, hM.1⟩

/-- Helper: if `f : Fin m → Nat` has sum `≤ 1` and `f i = 1`, then `f k = 0` for all `k ≠ i`. -/
theorem finSum_le_one_unique {m : Nat} {f : Fin m → Nat} (hsum : finSum f ≤ 1)
    {i k : Fin m} (hi : f i = 1) (hk : f k = 1) : i = k := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      simp only [finSum] at hsum
      revert hi hk
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ k
        · intro _ _; rfl
        · intro k' hi hk'
          have hk_le : f k'.castSucc ≤ finSum (fun x : Fin m => f x.castSucc) :=
            finSum_nat_elem_le (fun x : Fin m => f x.castSucc) k'
          omega
      · intro i'
        refine Fin.lastCases ?_ ?_ k
        · intro hi' hk
          have hi_le : f i'.castSucc ≤ finSum (fun x : Fin m => f x.castSucc) :=
            finSum_nat_elem_le (fun x : Fin m => f x.castSucc) i'
          omega
        · intro k' hi' hk'
          have hsub : finSum (fun x : Fin m => f x.castSucc) ≤ 1 := by omega
          exact congrArg Fin.castSucc (ih hsub hi' hk')

/-- Helper: indicator sum of a subsingleton predicate on `Fin n` is `≤ 1`. -/
private theorem finSum_indicator_le_one {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (huniq : ∀ a b, P a → P b → a = b) :
    finSum (fun i : Fin n => if P i then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
      simp only [finSum]
      by_cases hlast : P (Fin.last n)
      · have hzero : finSum (fun i : Fin n => if P i.castSucc then 1 else 0) = 0 := by
          have : (fun i : Fin n => if P i.castSucc then 1 else 0) = (fun _ => 0) := by
            funext i
            have hnot : ¬ P i.castSucc := by
              intro hi
              have heq := huniq i.castSucc (Fin.last n) hi hlast
              have hv := congrArg Fin.val heq
              simp at hv
              omega
            simp [hnot]
          rw [this, finSum_nat_zero]
        rw [hzero]
        simp [hlast]
      · simp only [hlast, ↓reduceIte, Nat.add_zero]
        exact ih (fun a b ha hb => Fin.castSucc_inj.mp (huniq a.castSucc b.castSucc ha hb))

/-- Constructively find the unique row `i` (if any) where `v i = 1`. -/
private def findOne : {m : Nat} → (Fin m → Nat) → Option (Fin m)
  | 0, _ => none
  | m + 1, v =>
      if v (Fin.last m) = 1 then some (Fin.last m)
      else (findOne (fun i : Fin m => v i.castSucc)).map Fin.castSucc

private theorem findOne_eq_some_iff {m : Nat} (v : Fin m → Nat) (hsum : finSum v ≤ 1)
    (i : Fin m) : findOne v = some i ↔ v i = 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      simp only [findOne]
      simp only [finSum] at hsum
      by_cases hlast : v (Fin.last m) = 1
      · simp only [hlast, ↓reduceIte, Option.some.injEq]
        constructor
        · intro heq; subst heq; exact hlast
        · intro hi
          exact finSum_le_one_unique (f := v) (by simp [finSum]; exact hsum) hlast hi
      · simp only [hlast, ↓reduceIte]
        have hsub : finSum (fun x : Fin m => v x.castSucc) ≤ 1 := by omega
        refine Fin.lastCases ?_ ?_ i
        · constructor
          · intro hmap
            cases hrec : findOne (fun x : Fin m => v x.castSucc) with
            | none => simp [hrec] at hmap
            | some k =>
                simp [hrec] at hmap
                have hv := congrArg Fin.val hmap
                simp at hv
                omega
          · intro hi; exact False.elim (hlast hi)
        · intro j
          constructor
          · intro hmap
            cases hrec : findOne (fun x : Fin m => v x.castSucc) with
            | none => simp [hrec] at hmap
            | some k =>
                simp [hrec] at hmap
                have hkj : k = j := Fin.castSucc_inj.mp hmap
                subst hkj
                exact (ih _ hsub k).mp hrec
          · intro hj
            have hrec := (ih _ hsub j).mpr hj
            simp [hrec]

/-- Constructive equivalence: `IsSubPerm M` iff `M` is the matrix of a partial injection
    `f : Fin n → Option (Fin m)`. -/
theorem isSubPerm_iff_partialInj {m n : Nat} (M : Mat m n Nat) :
    IsSubPerm M ↔
      ∃ f : Fin n → Option (Fin m),
        (∀ j1 j2 y, f j1 = some y → f j2 = some y → j1 = j2) ∧
        (∀ i j, M i j = if f j = some i then 1 else 0) := by
  constructor
  · intro hM
    refine ⟨fun j => findOne (fun i => M i j), ?_, ?_⟩
    · intro j1 j2 y h1 h2
      have hm1 : M y j1 = 1 := (findOne_eq_some_iff (fun i => M i j1) (hM.2 j1) y).mp h1
      have hm2 : M y j2 = 1 := (findOne_eq_some_iff (fun i => M i j2) (hM.2 j2) y).mp h2
      exact finSum_le_one_unique (hM.1 y) hm1 hm2
    · intro i j
      by_cases hfind : findOne (fun i' => M i' j) = some i
      · simp only [hfind, ↓reduceIte]
        exact (findOne_eq_some_iff (fun i' => M i' j) (hM.2 j) i).mp hfind
      · simp only [hfind, ↓reduceIte]
        have hnot1 : M i j ≠ 1 := fun h1 =>
          hfind ((findOne_eq_some_iff (fun i' => M i' j) (hM.2 j) i).mpr h1)
        have hle := hM.entry_le_one i j
        omega
  · rintro ⟨f, hinj, hmat⟩
    constructor
    · intro i
      have hcongr : (fun j : Fin n => M i j) = (fun j : Fin n => if f j = some i then 1 else 0) := by
        funext j; exact hmat i j
      rw [hcongr]
      exact finSum_indicator_le_one (fun j1 j2 h1 h2 => hinj j1 j2 i h1 h2)
    · intro j
      have hcongr : (fun i : Fin m => M i j) = (fun i : Fin m => if f j = some i then 1 else 0) := by
        funext i; exact hmat i j
      rw [hcongr]
      exact finSum_indicator_le_one (fun i1 i2 h1 h2 => by
        rw [h1] at h2; exact Option.some.inj h2)

-- Exact L1-contraction & telescoping proof of `execGoINat_isSubPerm`

/-- Column-sum bound: if every column of `A` sums to `≤ 1`, then `‖A v‖₁ ≤ ‖v‖₁`. -/
private theorem matVec_l1_le {m n : Nat} (A : Mat m n Nat)
    (hcol : ∀ j : Fin n, finSum (fun i : Fin m => A i j) ≤ 1) (v : Fin n → Nat) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => A i j * v j)) ≤ finSum v := by
  rw [finSum_nat_comm]
  apply finSum_nat_le
  intro j
  rw [finSum_nat_mul_right]
  have hj := hcol j
  calc finSum (fun i : Fin m => A i j) * v j
      ≤ 1 * v j := Nat.mul_le_mul_right (v j) hj
    _ = v j := Nat.one_mul (v j)

/-- Block column-sum split: for a `(d + e) × (d + e)` `IsSubPerm` conduct `U`,
    for any internal vector `w : Fin d → Nat`, `‖U21 w‖₁ + ‖U11 w‖₁ ≤ ‖w‖₁`. -/
private theorem block_internal_l1_le {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (hU : IsSubPerm U) (w : Fin d → Nat) :
    finSum (fun r : Fin e => finSum (fun l : Fin d => block21 U r l * w l)) +
    finSum (fun i : Fin d => finSum (fun l : Fin d => block11 U i l * w l)) ≤ finSum w := by
  rw [finSum_nat_comm (fun r l => block21 U r l * w l)]
  rw [finSum_nat_comm (fun i l => block11 U i l * w l)]
  rw [← finSum_nat_add]
  apply finSum_nat_le
  intro l
  rw [finSum_nat_mul_right, finSum_nat_mul_right, ← Nat.add_mul]
  have hcol : finSum (fun i : Fin d => block11 U i l) +
      finSum (fun r : Fin e => block21 U r l) ≤ 1 := by
    have hsplit := finSum_nat_split (fun idx : Fin (d + e) => U idx (Fin.castAdd e l))
    have hUcol := hU.2 (Fin.castAdd e l)
    simpa only [block11, block21] using hsplit ▸ hUcol
  calc (finSum (fun r : Fin e => block21 U r l) + finSum (fun i : Fin d => block11 U i l)) * w l
      ≤ 1 * w l := Nat.mul_le_mul_right (w l) (by omega)
    _ = w l := Nat.one_mul (w l)

/-- Truncated Neumann series over `Nat`. -/
def neumannSumNat {d : Nat} (M : Mat d d Nat) : Nat → Mat d d Nat
  | 0 => matZero d d
  | K + 1 => matAdd (neumannSumNat M K) (matPow M K)

/-- Deterministic GoI execution over `Nat`:
    `execGoINat U A K = U_22 + U_21 * A * (sum_{k=0}^{K-1} (U_11 * A)^k) * U_12`. -/
def execGoINat {d e : Nat} (U : Mat (d + e) (d + e) Nat) (A : Mat d d Nat) (K : Nat) :
    Mat e e Nat :=
  matAdd (block22 U)
    (matMul (matMul (matMul (block21 U) A) (neumannSumNat (matMul (block11 U) A) K)) (block12 U))

/-- Telescoping energy invariant across horizon `K`:
    `‖(U_21 * A * neumannSum_K * U_12)_{·,j}‖₁ + ‖((U_11 * A)^K * U_12)_{·,j}‖₁ ≤ ‖(U_12)_{·,j}‖₁`. -/
private theorem execGoINat_telescope {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (A : Mat d d Nat) (hU : IsSubPerm U) (hA : IsSubPerm A) (j : Fin e) (K : Nat) :
    finSum (fun r : Fin e =>
      matMul (matMul (matMul (block21 U) A) (neumannSumNat (matMul (block11 U) A) K)) (block12 U) r j) +
    finSum (fun i : Fin d =>
      matMul (matPow (matMul (block11 U) A) K) (block12 U) i j) ≤
    finSum (fun i : Fin d => block12 U i j) := by
  induction K with
  | zero =>
      simp only [neumannSumNat, matPow]
      rw [matMul_zero_right_nat, matMul_zero_left_nat, matMul_id_left_nat]
      simp [matZero, finSum_nat_zero]
  | succ K ih =>
      let M := matMul (block11 U) A
      let v : Fin d → Nat := fun i => matMul (matPow M K) (block12 U) i j
      let w : Fin d → Nat := fun l => finSum (fun i : Fin d => A l i * v i)
      have hw_le_v : finSum w ≤ finSum v := matVec_l1_le A hA.2 v
      have hstep :
          finSum (fun r : Fin e => finSum (fun l : Fin d => block21 U r l * w l)) +
          finSum (fun i : Fin d => finSum (fun l : Fin d => block11 U i l * w l)) ≤
          finSum v :=
        Nat.le_trans (block_internal_l1_le U hU w) hw_le_v
      have hexit :
          (fun r : Fin e =>
            matMul (matMul (matMul (block21 U) A) (matPow M K)) (block12 U) r j) =
          (fun r : Fin e => finSum (fun l : Fin d => block21 U r l * w l)) := by
        funext r
        rw [matMul_assoc_nat (block21 U) A (matPow M K),
            matMul_assoc_nat (block21 U) (matMul A (matPow M K)) (block12 U),
            matMul_assoc_nat A (matPow M K) (block12 U)]
        rfl
      have hnext :
          (fun i : Fin d => matMul (matPow M (K + 1)) (block12 U) i j) =
          (fun i : Fin d => finSum (fun l : Fin d => block11 U i l * w l)) := by
        funext i
        rw [matPow_succ_left_nat M K]
        dsimp only [M]
        rw [matMul_assoc_nat (block11 U) A (matPow (matMul (block11 U) A) K),
            matMul_assoc_nat (block11 U) (matMul A (matPow (matMul (block11 U) A) K)) (block12 U),
            matMul_assoc_nat A (matPow (matMul (block11 U) A) K) (block12 U)]
        rfl
      have hadd :
          finSum (fun r : Fin e =>
            matMul (matMul (matMul (block21 U) A) (neumannSumNat M (K + 1))) (block12 U) r j) =
          finSum (fun r : Fin e =>
            matMul (matMul (matMul (block21 U) A) (neumannSumNat M K)) (block12 U) r j) +
          finSum (fun r : Fin e =>
            matMul (matMul (matMul (block21 U) A) (matPow M K)) (block12 U) r j) := by
        simp only [neumannSumNat]
        rw [matMul_add_left_nat, matMul_add_right_nat]
        exact finSum_nat_add _ _
      rw [hadd, hexit, hnext]
      dsimp only [M, v] at *
      omega

/-- Every column sum of `execGoINat U A K` is `≤ 1`. -/
private theorem execGoINat_colSum_le_one {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (A : Mat d d Nat) (hU : IsSubPerm U) (hA : IsSubPerm A) (K : Nat) (j : Fin e) :
    finSum (fun r : Fin e => execGoINat U A K r j) ≤ 1 := by
  unfold execGoINat matAdd
  rw [finSum_nat_add]
  have htel := execGoINat_telescope U A hU hA j K
  have hUcol : finSum (fun i : Fin d => block12 U i j) +
      finSum (fun r : Fin e => block22 U r j) ≤ 1 := by
    have hsplit := finSum_nat_split (fun idx : Fin (d + e) => U idx (Fin.natAdd d j))
    have hcol := hU.2 (Fin.natAdd d j)
    simpa only [block12, block22] using hsplit ▸ hcol
  omega

-- Exact transpose duality for GoI execution

private theorem mul_pow_shift_nat {d : Nat} (A B : Mat d d Nat) (k : Nat) :
    matMul A (matPow (matMul B A) k) = matMul (matPow (matMul A B) k) A := by
  induction k with
  | zero =>
      simp only [matPow]
      rw [matMul_id_left_nat, matMul_id_right_nat]
  | succ k ih =>
      calc matMul A (matPow (matMul B A) (k + 1))
          = matMul A (matMul (matPow (matMul B A) k) (matMul B A)) := rfl
        _ = matMul (matMul A (matPow (matMul B A) k)) (matMul B A) := (matMul_assoc_nat _ _ _).symm
        _ = matMul (matMul (matPow (matMul A B) k) A) (matMul B A) := by rw [ih]
        _ = matMul (matPow (matMul A B) k) (matMul A (matMul B A)) := matMul_assoc_nat _ _ _
        _ = matMul (matPow (matMul A B) k) (matMul (matMul A B) A) := by rw [matMul_assoc_nat A B A]
        _ = matMul (matMul (matPow (matMul A B) k) (matMul A B)) A := (matMul_assoc_nat _ _ _).symm
        _ = matMul (matPow (matMul A B) (k + 1)) A := rfl

private theorem transpose_neumannSumNat {d : Nat} (M : Mat d d Nat) (K : Nat) :
    transpose (neumannSumNat M K) = neumannSumNat (transpose M) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
      simp only [neumannSumNat]
      rw [transpose_matAdd_nat, ih, transpose_matPow_nat]

private theorem mul_neumannSum_shift_nat {d : Nat} (A B : Mat d d Nat) (K : Nat) :
    matMul A (neumannSumNat (matMul B A) K) = matMul (neumannSumNat (matMul A B) K) A := by
  induction K with
  | zero =>
      simp only [neumannSumNat]
      rw [matMul_zero_right_nat, matMul_zero_left_nat]
  | succ K ih =>
      simp only [neumannSumNat]
      rw [matMul_add_left_nat, matMul_add_right_nat, ih, mul_pow_shift_nat]

/-- Exact Transpose Duality: `transpose (execGoINat U A K) = execGoINat (transpose U) (transpose A) K`. -/
theorem transpose_execGoINat {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (A : Mat d d Nat) (K : Nat) :
    transpose (execGoINat U A K) = execGoINat (transpose U) (transpose A) K := by
  unfold execGoINat
  rw [transpose_matAdd_nat]
  congr 1
  rw [transpose_matMul_nat, transpose_matMul_nat, transpose_matMul_nat]
  rw [transpose_neumannSumNat, transpose_matMul_nat]
  have hb11 : transpose (block11 U) = block11 (transpose U) := rfl
  have hb12 : transpose (block12 U) = block21 (transpose U) := rfl
  have hb21 : transpose (block21 U) = block12 (transpose U) := rfl
  rw [hb11, hb12, hb21]
  calc matMul (block21 (transpose U))
         (matMul (neumannSumNat (matMul (transpose A) (block11 (transpose U))) K)
           (matMul (transpose A) (block12 (transpose U))))
      = matMul (block21 (transpose U))
          (matMul (matMul (neumannSumNat (matMul (transpose A) (block11 (transpose U))) K) (transpose A))
            (block12 (transpose U))) := by
          rw [← matMul_assoc_nat (neumannSumNat (matMul (transpose A) (block11 (transpose U))) K)]
    _ = matMul (block21 (transpose U))
          (matMul (matMul (transpose A) (neumannSumNat (matMul (block11 (transpose U)) (transpose A)) K))
            (block12 (transpose U))) := by
          rw [← mul_neumannSum_shift_nat (transpose A) (block11 (transpose U)) K]
    _ = matMul (matMul (matMul (block21 (transpose U)) (transpose A))
          (neumannSumNat (matMul (block11 (transpose U)) (transpose A)) K))
          (block12 (transpose U)) := by
          rw [← matMul_assoc_nat (block21 (transpose U)),
              ← matMul_assoc_nat (block21 (transpose U)) (transpose A)]

/-- Main Theorem (`SubPerm` Closure of Deterministic GoI):
    For ANY deterministic reversible block conduct `U` (`IsSubPerm`) and ANY deterministic oracle `A`
    (`IsSubPerm`), the external GoI execution `execGoINat U A K` is STRICTLY a `{0, 1}` sub-permutation
    (every row sum `≤ 1`, every col sum `≤ 1`, every entry in `{0, 1}`, zero ray branching)! -/
theorem execGoINat_isSubPerm {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (A : Mat d d Nat) (hU : IsSubPerm U) (hA : IsSubPerm A) (K : Nat) :
    IsSubPerm (execGoINat U A K) := by
  constructor
  · intro i
    have hT := execGoINat_colSum_le_one (transpose U) (transpose A) hU.transpose hA.transpose K i
    rw [← transpose_execGoINat] at hT
    exact hT
  · exact execGoINat_colSum_le_one U A hU hA K

/-- Nilpotent stabilization: if `(U_11 * A)^K = 0`, then `execGoINat U A (K + m) = execGoINat U A K`
    for all `m : Nat`. -/
theorem execGoINat_nilpotent_stable {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (A : Mat d d Nat) (K : Nat) (hnil : matPow (matMul (block11 U) A) K = matZero d d) :
    ∀ m : Nat, execGoINat U A (K + m) = execGoINat U A K := by
  have hpow : ∀ m : Nat, matPow (matMul (block11 U) A) (K + m) = matZero d d := by
    intro m
    induction m with
    | zero => exact hnil
    | succ m' ihm' =>
        change matMul (matPow (matMul (block11 U) A) (K + m')) (matMul (block11 U) A) = matZero d d
        rw [ihm', matMul_zero_left_nat]
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
      have hsum : neumannSumNat (matMul (block11 U) A) (K + m + 1) =
          neumannSumNat (matMul (block11 U) A) (K + m) := by
        simp only [neumannSumNat, hpow m]
        funext i j
        simp [matAdd, matZero]
      have hstep : execGoINat U A (K + m + 1) = execGoINat U A (K + m) := by
        unfold execGoINat
        rw [hsum]
      exact Eq.trans hstep ih

/-- Embed a `Nat` matrix into `Dyadic` (all entries have `b = 0, k = 0`, hence `sde = 0`). -/
def matOfNat {m n : Nat} (M : Mat m n Nat) : Mat m n Dyadic :=
  fun i j => Dyadic.ofNat (M i j)

theorem matOfNat_add {m n : Nat} (A B : Mat m n Nat) :
    matAdd (matOfNat A) (matOfNat B) = matOfNat (matAdd A B) := by
  funext i j; exact Dyadic.ofNat_add _ _

theorem matOfNat_mul {m k n : Nat} (A : Mat m k Nat) (B : Mat k n Nat) :
    matMul (matOfNat A) (matOfNat B) = matOfNat (matMul A B) := by
  funext i j
  simp only [matMul, matOfNat]
  have h : (fun l : Fin k => Dyadic.ofNat (A i l) * Dyadic.ofNat (B l j)) =
      (fun l : Fin k => Dyadic.ofNat (A i l * B l j)) := by
    funext l; exact Dyadic.ofNat_mul _ _
  rw [h, finSum_dyadic_ofNat]

theorem matOfNat_id (n : Nat) : matOfNat (matId n) = matId n := by
  funext i j
  simp only [matOfNat, matId]
  split <;> rfl

theorem matOfNat_zero (m n : Nat) : matOfNat (matZero m n) = matZero m n := rfl

theorem matOfNat_pow {n : Nat} (A : Mat n n Nat) (k : Nat) :
    matPow (matOfNat A) k = matOfNat (matPow A k) := by
  induction k with
  | zero => exact (matOfNat_id n).symm
  | succ k ih =>
      simp only [matPow, ih]
      exact matOfNat_mul _ _

theorem matOfNat_neumannSum {d : Nat} (M : Mat d d Nat) (K : Nat) :
    neumannSum (matOfNat M) K = matOfNat (neumannSumNat M K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
      simp only [neumannSum, neumannSumNat, ih, matOfNat_pow]
      exact matOfNat_add _ _

/-- Zero-Branching & `sde = 0` Corollary over `Dyadic`:
    executing a classical `IsSubPerm` conduct `U` with a classical `IsSubPerm` oracle `A`
    inside `Dyadic` agrees EXACTLY with `matOfNat (execGoINat U A K)`, so every entry is in
    `{0, 1}` with `sde = 0`! -/
theorem execGoI_subPerm_dyadic_sde_zero {d e : Nat}
    (U : Mat (d + e) (d + e) Nat) (A : Mat d d Nat)
    (hU : IsSubPerm U) (hA : IsSubPerm A) (K : Nat) :
    execGoI (matOfNat (block11 U)) (matOfNat (block12 U))
            (matOfNat (block21 U)) (matOfNat (block22 U))
            (matOfNat A) K = matOfNat (execGoINat U A K) ∧
    (∀ i j, Dyadic.sde (matOfNat (execGoINat U A K) i j) = 0) := by
  constructor
  · unfold execGoI execGoINat
    rw [matOfNat_mul, matOfNat_mul, matOfNat_neumannSum, matOfNat_mul, matOfNat_mul, matOfNat_add]
  · intro i j
    have hsp := execGoINat_isSubPerm U A hU hA K
    rcases hsp.entry_zero_or_one i j with h0 | h1
    · simp [matOfNat, h0, Dyadic.sde, Dyadic.reduce, Dyadic.ofNat, Dyadic.zero]
    · simp [matOfNat, h1, Dyadic.sde, Dyadic.reduce, Dyadic.reduceLoop, Dyadic.ofNat]

/-! ### Part 3: Certified 1-Query Quantum vs. Classical SubPerm Separation -/

/-- Explicit `4 × 4` orthogonal Hadamard-interferometer conduct `U_Q = [[0, H], [H, 0]]`
    (1-query port signature: `d_int = 2`, `d_ext = 2`). -/
def uDeutschQ : Mat (2 + 2) (2 + 2) Dyadic :=
  blockMat (matZero 2 2) hadamard2 hadamard2 (matZero 2 2)

theorem uDeutschQ_orthogonal :
    MatEquiv (matMul (transpose uDeutschQ) uDeutschQ) (matId 4) := by
  decide

/-- 1-query execution of `U_Q` on `A_+ = I_2` produces `I_2` (`|0> |-> |0>`). -/
theorem uDeutschQ_on_I2 :
    MatEquiv (execGoI (block11 uDeutschQ) (block12 uDeutschQ)
                      (block21 uDeutschQ) (block22 uDeutschQ) (matId 2) 1) (matId 2) := by
  decide

/-- 1-query execution of `U_Q` on `A_- = Z` produces `X` (`|0> |-> |1>`). -/
theorem uDeutschQ_on_Z :
    MatEquiv (execGoI (block11 uDeutschQ) (block12 uDeutschQ)
                      (block21 uDeutschQ) (block22 uDeutschQ) pauliZ2 1) pauliX2 := by
  decide

/-- Certified Born probability separation on input `|0>`:
    `U_Q` outputs `|0>` with probability `1` on `I_2` and `|1>` with probability `1` on `Z` in 1 query! -/
theorem uDeutschQ_separates_I2_vs_Z_1q :
    let exPlus := execGoI (block11 uDeutschQ) (block12 uDeutschQ)
                          (block21 uDeutschQ) (block22 uDeutschQ) (matId 2) 1
    let exMinus := execGoI (block11 uDeutschQ) (block12 uDeutschQ)
                           (block21 uDeutschQ) (block22 uDeutschQ) pauliZ2 1
    (exPlus 0 0 * exPlus 0 0 ≈ Dyadic.one) ∧
    (exPlus 1 0 * exPlus 1 0 ≈ Dyadic.zero) ∧
    (exMinus 0 0 * exMinus 0 0 ≈ Dyadic.zero) ∧
    (exMinus 1 0 * exMinus 1 0 ≈ Dyadic.one) := by
  decide

/-- Embed a `Nat` matrix into `Int` for exact signed-oracle arithmetic. -/
def matNatToInt {m n : Nat} (M : Mat m n Nat) : Mat m n Int :=
  fun i j => (M i j : Int)

/-- Diagonal sign matrix from `s : Fin d → Int`. -/
def diagInt {d : Nat} (s : Fin d → Int) : Mat d d Int :=
  fun i j => if i = j then s i else 0

/-- 1-query GoI execution over `Int` (`U_11 = 0`): `U_22 + U_21 * A * U_12`. -/
def execGoI1qInt {d e : Nat} (U : Mat (d + e) (d + e) Nat) (A : Mat d d Int) : Mat e e Int :=
  matAdd (matNatToInt (block22 U))
    (matMul (matMul (matNatToInt (block21 U)) A) (matNatToInt (block12 U)))

private theorem finSum_int_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

private theorem finSum_int_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_int_single {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else (0 : Int)) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [finSum]
      refine Fin.lastCases ?_ ?_ k
      · have hzero : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else (0 : Int)) = 0 := by
          have : (fun i : Fin n => if i.castSucc = Fin.last n then v else (0 : Int)) = (fun _ => 0) := by
            funext i
            have hne : i.castSucc ≠ Fin.last n := by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega
            simp [hne]
          rw [this, finSum_int_zero]
        rw [hzero]; simp
      · intro j
        have hne : Fin.last n ≠ j.castSucc := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        simp only [hne, ↓reduceIte, Int.add_zero]
        have hcongr : (fun i : Fin n => if i.castSucc = j.castSucc then v else (0 : Int)) =
            (fun i : Fin n => if i = j then v else (0 : Int)) := by
          funext i; simp [Fin.castSucc_inj]
        rw [hcongr]
        exact ih j

/-- Evaluate `execGoI1qInt U (diagInt s) r j` explicitly as `U22 r j + sum_l U21 r l * s l * U12 l j`. -/
private theorem execGoI1qInt_diag_eval {d e : Nat} (U : Mat (d + e) (d + e) Nat)
    (s : Fin d → Int) (r j : Fin e) :
    execGoI1qInt U (diagInt s) r j =
      Int.ofNat (block22 U r j) +
      finSum (fun l : Fin d => Int.ofNat (block21 U r l) * s l * Int.ofNat (block12 U l j)) := by
  unfold execGoI1qInt matAdd matMul matNatToInt diagInt
  congr 1
  apply finSum_int_congr
  intro l
  have hinner : finSum (fun k : Fin d => Int.ofNat (block21 U r k) * (if k = l then s k else 0)) =
      Int.ofNat (block21 U r l) * s l := by
    have h : (fun k : Fin d => Int.ofNat (block21 U r k) * (if k = l then s k else 0)) =
        (fun k : Fin d => if k = l then Int.ofNat (block21 U r l) * s l else 0) := by
      funext k
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    rw [h]
    exact finSum_int_single l _
  change finSum (fun k : Fin d => Int.ofNat (block21 U r k) * (if k = l then s k else 0)) *
      Int.ofNat (block12 U l j) =
      Int.ofNat (block21 U r l) * s l * Int.ofNat (block12 U l j)
  rw [hinner]

/-- Universal Phase-Oracle Blindness of Classical Sub-Permutation GoI (ALL dimensions `d, e`):
    for ANY classical `{0, 1}` sub-permutation conduct `U` and ANY diagonal `±1` sign oracle `s`,
    every output Born probability `(Ex(U, diag(s))_{r,j})^2` is 100% invariant of `s`! -/
theorem classical_subperm_1q_blind_to_sign_oracles {d e : Nat}
    (U : Mat (d + e) (d + e) Nat) (hU : IsSubPerm U)
    (s : Fin d → Int) (hs : ∀ l : Fin d, s l * s l = 1) (r j : Fin e) :
    execGoI1qInt U (diagInt s) r j * execGoI1qInt U (diagInt s) r j =
    execGoI1qInt U (diagInt (fun _ => 1)) r j * execGoI1qInt U (diagInt (fun _ => 1)) r j := by
  rw [execGoI1qInt_diag_eval, execGoI1qInt_diag_eval]
  have hUcol : finSum (fun l : Fin d => block12 U l j) +
      finSum (fun r' : Fin e => block22 U r' j) ≤ 1 := by
    have hsplit := finSum_nat_split (fun idx : Fin (d + e) => U idx (Fin.natAdd d j))
    have hcol := hU.2 (Fin.natAdd d j)
    simpa only [block12, block22] using hsplit ▸ hcol
  have h12_sum : finSum (fun l : Fin d => block12 U l j) ≤ 1 := by omega
  cases hfind : findOne (fun l : Fin d => block12 U l j) with
  | none =>
      have hall0 : ∀ l : Fin d, block12 U l j = 0 := by
        intro l
        have hle : block12 U l j ≤ 1 :=
          Nat.le_trans (finSum_nat_elem_le (fun l' => block12 U l' j) l) h12_sum
        have hne1 : block12 U l j ≠ 1 := by
          intro h1
          have hs := (findOne_eq_some_iff (fun l' => block12 U l' j) h12_sum l).mpr h1
          rw [hfind] at hs
          cases hs
        omega
      have hz1 : finSum (fun l : Fin d => Int.ofNat (block21 U r l) * s l * Int.ofNat (block12 U l j)) = 0 := by
        rw [finSum_int_congr (g := fun _ => (0 : Int)) (fun l => by simp [hall0 l]), finSum_int_zero]
      have hz2 : finSum (fun l : Fin d => Int.ofNat (block21 U r l) * 1 * Int.ofNat (block12 U l j)) = 0 := by
        rw [finSum_int_congr (g := fun _ => (0 : Int)) (fun l => by simp [hall0 l]), finSum_int_zero]
      rw [hz1, hz2]
  | some l0 =>
      have hl0 : block12 U l0 j = 1 :=
        (findOne_eq_some_iff (fun l' => block12 U l' j) h12_sum l0).mp hfind
      have h12_ge1 : 1 ≤ finSum (fun l : Fin d => block12 U l j) := by
        have := finSum_nat_elem_le (fun l' => block12 U l' j) l0
        omega
      have h22_zero : block22 U r j = 0 := by
        have := finSum_nat_elem_le (fun r' => block22 U r' j) r
        omega
      have hother : ∀ l : Fin d, l ≠ l0 → block12 U l j = 0 := by
        intro l hne
        have hle : block12 U l j ≤ 1 :=
          Nat.le_trans (finSum_nat_elem_le (fun l' => block12 U l' j) l) h12_sum
        have hne1 : block12 U l j ≠ 1 := fun h1 =>
          hne (finSum_le_one_unique h12_sum h1 hl0)
        omega
      have collapse : ∀ t : Fin d → Int,
          finSum (fun l : Fin d => Int.ofNat (block21 U r l) * t l * Int.ofNat (block12 U l j)) =
          Int.ofNat (block21 U r l0) * t l0 := by
        intro t
        have h : (fun l : Fin d => Int.ofNat (block21 U r l) * t l * Int.ofNat (block12 U l j)) =
            (fun l : Fin d => if l = l0 then Int.ofNat (block21 U r l0) * t l0 else 0) := by
          funext l
          by_cases hll : l = l0
          · subst hll; simp [hl0]
          · simp [hll, hother l hll]
        rw [h]
        exact finSum_int_single l0 _
      rw [h22_zero, collapse s, collapse (fun _ => 1)]
      have hsl : s l0 * s l0 = 1 := hs l0
      grind

/-- Encode a 4-column `{0, 1}` matrix with at most one `1` per column via `c0..c3 : Fin 5`
    (`0..3` selects row `0..3`, while `4` denotes an all-zero column). -/
def matOfCols4 (c0 c1 c2 c3 : Fin 5) : Mat (2 + 2) (2 + 2) Nat := fun i j =>
  let c := match j.val with
    | 0 => c0.val
    | 1 => c1.val
    | 2 => c2.val
    | _ => c3.val
  if c = i.val then 1 else 0

def oracleI2Int : Mat 2 2 Int := diagInt (fun _ => 1)
def oracleZInt : Mat 2 2 Int := diagInt (fun i => if i.val = 0 then 1 else -1)

/-- Concrete Exhaustive Finite Certification (`decide` over all `5^4 = 625` 4-column partial maps):
    ZERO classical `{0, 1}` sub-permutation 1-query conducts of port signature `(2, 2)`
    can separate `I_2` from `Z` on `|0>`! -/
theorem exhaustive_subperm_1q_2x2_cannot_separate_decide :
    ∀ c0 c1 c2 c3 : Fin 5,
      IsSubPerm (matOfCols4 c0 c1 c2 c3) →
      (execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleI2Int 0 0 *
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleI2Int 0 0 =
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleZInt 0 0 *
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleZInt 0 0) ∧
      (execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleI2Int 1 0 *
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleI2Int 1 0 =
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleZInt 1 0 *
       execGoI1qInt (matOfCols4 c0 c1 c2 c3) oracleZInt 1 0) := by
  decide

/-- Corollary (No Classical `{0, 1}` SubPerm Conduct Matches `U_Q`'s 1-Query Separation):
    No `IsSubPerm` `(2 + 2) × (2 + 2)` conduct `U` can map `|0>` to probability `1` on `|0>`
    under `I_2` and probability `1` on `|1>` under `Z`. -/
theorem no_classical_subperm_separates_I2_vs_Z_1q :
    ¬ ∃ U : Mat (2 + 2) (2 + 2) Nat,
        IsSubPerm U ∧
        execGoI1qInt U oracleI2Int 0 0 * execGoI1qInt U oracleI2Int 0 0 = 1 ∧
        execGoI1qInt U oracleZInt 0 0 * execGoI1qInt U oracleZInt 0 0 = 0 := by
  rintro ⟨U, hU, h1, h0⟩
  have hblind := classical_subperm_1q_blind_to_sign_oracles U hU
    (fun i : Fin 2 => if i.val = 0 then 1 else -1)
    (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) 0 0
  change execGoI1qInt U oracleZInt 0 0 * execGoI1qInt U oracleZInt 0 0 =
         execGoI1qInt U oracleI2Int 0 0 * execGoI1qInt U oracleI2Int 0 0 at hblind
  omega

end PvPCore
