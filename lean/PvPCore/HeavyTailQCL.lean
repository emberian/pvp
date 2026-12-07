/-
  PvPCore/HeavyTailQCL.lean
  Constructive, `Classical.choice`-free mechanization of the `CL` vs. `QCL` / `EQ_U CL`
  dichotomy, falling-factorial oracle separation, and symplectic Clifford obstruction:

  - Part 1: Half-Edge Rotation-System `LMT00` Reversibilization (`lmtAlpha`, `lmtRho`,
            `lmtPhi = lmtRho ∘ lmtAlpha`) & Disjoint-Tree / Disjoint-Trajectory Kac Bounds
            (`lmt00_phi_bijective`, `disjoint_trajectory_kac_sum_le`, `lmt00_euler_kac_sum_le`).
  - Part 2: Collision-Free Stall Bijection `S_x` on `Dart × Fin (T_cut + 1)`, Truncated
            Bennett Probe `P_x`, and Unconditional Uniform `RCLP ⊆ EQ_U CL` on arbitrarily
            entangled catalyst+reference states `|Ψ⟩_{CR}` (`stallStep_left_inv`,
            `stallStep_right_inv`, `truncated_bennett_probe_exact_epr`,
            `variable_halting_rclp_in_equ_cl`).
  - Part 3: Constructive Choice-Free Adelman Shift Cover (`M = n + c + 1`), Symmetric
            Shift-Counter Unitary, `CL/poly ⊆ EQ_U CL/poly`, and Logspace-Uniform HSG Lift
            (`exists_shift_cover_constructive`, `shift_counter_exact_epr_of_hitting`,
            `hsg_derandomizes_cl_to_equ_cl`).
  - Part 4: Exact Bipartite-Matching Falling-Factorial Polynomial Method
            (`CL^O ⊈ EQP^O ⟹ CL^O ⊈ QCL^O`) & Constructive `𝔽₂`-Symplectic Clifford
            Obstruction (`matching_monomial_falling_factorial_identity`,
            `poly_roots_bound_degree`, `eqp_oracle_degree_lower_bound`,
            `symplectic_lagrangian_double_intersection`,
            `symplectic_clifford_linked_isotropic_supports`,
            `symplectic_clifford_isotropic_half_support`).
  - Part 5: Hilbert-space Clifford layer over `Z[1/sqrt(2), i]`: Weyl operators and their
            product law, Clifford circuits `{H, S, CNOT, X, Z}` with unitary and symplectic
            semantics and the covariance law `U_C W(v) U_C† = η W(M_C v)`, unit-norm stabilizer
            states by sign filtering, `Z`-eigenstate support confinement, and bad-set retention
            (`htClifford_conjugation`, `htLagrangian_stabilizer_state`, `htZ_eigen_support`,
            `htClifford_stabilizer_unit_retention`).
-/

import PvPCore.Algebra
import PvPCore.MetaCAPP
import PvPCore.Syntax

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ### Part 0: Constructive Finite-Sum, Iteration, XOR, & Tensor-Unitary Primitives -/

section HeavyTailPrelims

/-- Structural finite sum in `Nat` over `Fin n`. -/
def htFinSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => htFinSumNat (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem htFinSumNat_zero {n : Nat} : htFinSumNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [htFinSumNat]; rw [ih]

theorem htFinSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    htFinSumNat f = htFinSumNat g := by
  have : f = g := funext h
  rw [this]

theorem htFinSumNat_eq_zero {n : Nat} {f : Fin n → Nat} (h : ∀ i, f i = 0) :
    htFinSumNat f = 0 := by
  rw [htFinSumNat_congr h, htFinSumNat_zero]

theorem htFinSumNat_add {n : Nat} (f g : Fin n → Nat) :
    htFinSumNat (fun i => f i + g i) = htFinSumNat f + htFinSumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [htFinSumNat]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem htFinSumNat_const (n c : Nat) :
    htFinSumNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [htFinSumNat]
  | succ n ih =>
      simp only [htFinSumNat, ih, Nat.succ_mul]

theorem htFinSumNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    htFinSumNat (fun i => c * f i) = c * htFinSumNat f := by
  induction n with
  | zero => simp [htFinSumNat]
  | succ n ih =>
      simp only [htFinSumNat]
      rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem htFinSumNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    htFinSumNat (fun i => f i * c) = htFinSumNat f * c := by
  induction n with
  | zero => simp [htFinSumNat]
  | succ n ih =>
      simp only [htFinSumNat]
      rw [ih (fun i => f i.castSucc), Nat.add_mul]

theorem htFinSumNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    htFinSumNat f ≤ htFinSumNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [htFinSumNat]
      exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem htFinSumNat_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    htFinSumNat (fun i => htFinSumNat (fun j => f i j)) =
      htFinSumNat (fun j => htFinSumNat (fun i => f i j)) := by
  induction m with
  | zero => exact htFinSumNat_zero.symm
  | succ m ih =>
      simp only [htFinSumNat]
      rw [ih (fun i j => f i.castSucc j)]
      exact (htFinSumNat_add _ _).symm

theorem htFinSumNat_single {n : Nat} (k : Fin n) (v : Nat) :
    htFinSumNat (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [htFinSumNat]
      refine Fin.lastCases ?_ ?_ k
      · rw [htFinSumNat_eq_zero (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Nat.add_zero]
        rw [htFinSumNat_congr (g := fun i : Fin n => if i = j then v else 0)
          (fun i => by simp [Fin.castSucc_inj])]
        exact ih j

theorem htFinSumNat_single_right {n : Nat} (k : Fin n) (v : Nat) :
    htFinSumNat (fun i : Fin n => if k = i then v else 0) = v := by
  rw [htFinSumNat_congr (g := fun i : Fin n => if i = k then v else 0)
    (fun i => by by_cases h : i = k <;> simp [h, Ne.symm])]
  exact htFinSumNat_single k v

theorem htFinSumNat_indicator_le_one :
    ∀ {n : Nat} (p : Fin n → Prop) [DecidablePred p],
      (∀ i j : Fin n, p i → p j → i = j) →
      htFinSumNat (fun i : Fin n => if p i then 1 else 0) ≤ 1
  | 0, _, _, _ => Nat.zero_le 1
  | n + 1, p, _, huniq => by
      simp only [htFinSumNat]
      by_cases hlast : p (Fin.last n)
      · have hzero : htFinSumNat (fun i : Fin n => if p i.castSucc then 1 else 0) = 0 := by
          apply htFinSumNat_eq_zero
          intro i
          have hnot : ¬ p i.castSucc := fun hi =>
            Fin.castSucc_ne_last i (huniq i.castSucc (Fin.last n) hi hlast)
          simp [hnot]
        simp [hlast, hzero]
      · have ih := htFinSumNat_indicator_le_one (fun i : Fin n => p i.castSucc)
          (fun i j hi hj => Fin.castSucc_inj.mp (huniq i.castSucc j.castSucc hi hj))
        simp [hlast, ih]

theorem htExists_pos_of_finSumNat_pos :
    ∀ {n : Nat} (f : Fin n → Nat), 0 < htFinSumNat f → ∃ i : Fin n, 0 < f i
  | 0, _, h => by simp [htFinSumNat] at h
  | n + 1, f, h => by
      simp only [htFinSumNat] at h
      by_cases hlast : 0 < f (Fin.last n)
      · exact ⟨Fin.last n, hlast⟩
      · have hpre : 0 < htFinSumNat (fun i : Fin n => f i.castSucc) := by omega
        obtain ⟨i0, hi0⟩ := htExists_pos_of_finSumNat_pos (fun i : Fin n => f i.castSucc) hpre
        exact ⟨i0.castSucc, hi0⟩

/-- Local deprecation-free `ite` reduction lemmas. -/
private theorem htIte_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem htIte_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

private theorem htDite_pos {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem htDite_neg {p : Prop} [Decidable p] {α : Type} {a : p → α} {b : ¬ p → α} (h : ¬ p) :
    (if hp : p then a hp else b hp) = b h := by
  split
  · exact absurd ‹_› h
  · rfl

/-- Constructive `Classical.choice`-free snoc on `Fin (n + 1) → α`. -/
def htSnoc {n : Nat} {α : Type} (lastVal : α) (init : Fin n → α) (i : Fin (n + 1)) : α :=
  if h : i.val < n then init ⟨i.val, h⟩ else lastVal

@[simp] theorem htSnoc_castSucc {n : Nat} {α : Type} (lastVal : α) (init : Fin n → α) (i : Fin n) :
    htSnoc lastVal init i.castSucc = init i := by
  simp only [htSnoc, Fin.val_castSucc, htDite_pos i.isLt]

@[simp] theorem htSnoc_last {n : Nat} {α : Type} (lastVal : α) (init : Fin n → α) :
    htSnoc lastVal init (Fin.last n) = lastVal := by
  simp only [htSnoc, Fin.val_last, htDite_neg (Nat.lt_irrefl n)]

/-- Constructive strict monotonicity of `2 ^ n` (`Classical.choice`-free). -/
theorem htTwoPow_lt_of_lt : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | a, 0, h => absurd h (Nat.not_lt_zero a)
  | a, b + 1, h => by
      have hpow_pos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hsucc : 2 ^ b < 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
      by_cases hab : a = b
      · subst hab; exact hsucc
      · exact Nat.lt_trans (htTwoPow_lt_of_lt (by omega)) hsucc

/-- Constructive `Classical.choice`-free list erasure using `[DecidableEq α]`. -/
def htListErase {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: htListErase a xs

theorem htListErase_length_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∈ l → (htListErase a l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
      simp only [htListErase]
      by_cases hx : x = a
      · rw [htIte_pos hx]; simp
      · rw [htIte_neg hx]
        rcases List.mem_cons.mp h with rfl | htl
        · exact absurd rfl hx
        · simp only [List.length_cons]
          have ih := htListErase_length_of_mem a htl
          omega

theorem mem_htListErase_of_ne {α : Type} [DecidableEq α] {a y : α} (hne : y ≠ a) :
    ∀ {l : List α}, y ∈ l → y ∈ htListErase a l
  | [], h => by cases h
  | x :: xs, h => by
      simp only [htListErase]
      by_cases hx : x = a
      · rw [htIte_pos hx]
        rcases List.mem_cons.mp h with rfl | htl
        · exact absurd hx hne
        · exact htl
      · rw [htIte_neg hx, List.mem_cons]
        rcases List.mem_cons.mp h with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (mem_htListErase_of_ne hne htl)

/-- Constructive bijectivity (injective + surjective) without Mathlib dependency. -/
def HTBijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ ∀ y : β, ∃ x : α, f x = y

/-- Reindexing a `Nat` finite sum along any explicit bijection `f` with inverse `g`. -/
theorem htFinSumNat_bijection {n : Nat} (f g : Fin n → Fin n)
    (hleft : ∀ i, g (f i) = i) (hright : ∀ j, f (g j) = j)
    (val : Fin n → Nat) :
    htFinSumNat (fun i => val (f i)) = htFinSumNat val := by
  calc htFinSumNat (fun i => val (f i))
      = htFinSumNat (fun i => htFinSumNat (fun j => if j = f i then val j else 0)) := by
          apply htFinSumNat_congr
          intro i
          rw [htFinSumNat_congr (g := fun j => if j = f i then val (f i) else 0)
            (fun j => by by_cases hj : j = f i <;> simp [hj])]
          exact (htFinSumNat_single (f i) (val (f i))).symm
    _ = htFinSumNat (fun j => htFinSumNat (fun i => if j = f i then val j else 0)) :=
          htFinSumNat_comm _
    _ = htFinSumNat (fun j => htFinSumNat (fun i => if i = g j then val j else 0)) := by
          apply htFinSumNat_congr
          intro j
          apply htFinSumNat_congr
          intro i
          have hiff : j = f i ↔ i = g j := by
            constructor
            · intro h; rw [h, hleft]
            · intro h; rw [h, hright]
          by_cases h : i = g j
          · have h' : j = f i := hiff.mpr h
            rw [htIte_pos h', htIte_pos h]
          · have h' : j ≠ f i := fun hc => h (hiff.mp hc)
            rw [htIte_neg h', htIte_neg h]
    _ = htFinSumNat val := by
          apply htFinSumNat_congr
          intro j
          exact htFinSumNat_single (g j) (val j)

/-- Constructive minimum element of a nonempty `Fin n` array (no `Classical.choice`). -/
def htArgminFin : {n : Nat} → (0 < n) → (Fin n → Nat) → Fin n
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 2, _, f =>
      let prev := htArgminFin (Nat.zero_lt_succ n) (fun i : Fin (n + 1) => f i.castSucc)
      if f (Fin.last (n + 1)) < f prev.castSucc then Fin.last (n + 1) else prev.castSucc

theorem htArgminFin_le :
    ∀ {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (i : Fin n),
      f (htArgminFin hn f) ≤ f i
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _, i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi; exact Nat.le_refl _
  | n + 2, _, f, i => by
      simp only [htArgminFin]
      have hprev : ∀ j : Fin (n + 1),
          f (htArgminFin (Nat.zero_lt_succ n) (fun k : Fin (n + 1) => f k.castSucc)).castSucc ≤
            f j.castSucc :=
        htArgminFin_le (Nat.zero_lt_succ n) (fun k : Fin (n + 1) => f k.castSucc)
      refine Fin.lastCases ?_ ?_ i
      · split
        · exact Nat.le_refl _
        · omega
      · intro j
        split
        · have hj := hprev j
          omega
        · exact hprev j

/-- Constructive averaging bound: `n * f(argmin) ≤ ∑_i f(i)`. -/
theorem htMul_argmin_le_finSumNat {n : Nat} (hn : 0 < n) (f : Fin n → Nat) :
    n * f (htArgminFin hn f) ≤ htFinSumNat f := by
  rw [← htFinSumNat_const n (f (htArgminFin hn f))]
  exact htFinSumNat_le (htArgminFin_le hn f)

/-- `n`-fold deterministic iteration of a map `step : α → α`. -/
def htIter {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | t + 1, x => step (htIter step t x)

theorem htIter_zero {α : Type} (step : α → α) (x : α) : htIter step 0 x = x := rfl

theorem htIter_succ {α : Type} (step : α → α) (t : Nat) (x : α) :
    htIter step (t + 1) x = step (htIter step t x) := rfl

theorem htIter_add {α : Type} (step : α → α) (t1 t2 : Nat) (x : α) :
    htIter step (t1 + t2) x = htIter step t2 (htIter step t1 x) := by
  induction t2 with
  | zero => rfl
  | succ t2 ih =>
      show step (htIter step (t1 + t2) x) = step (htIter step t2 (htIter step t1 x))
      rw [ih]

theorem htIter_succ_inside {α : Type} (step : α → α) (t : Nat) (x : α) :
    htIter step (t + 1) x = htIter step t (step x) := by
  have h := htIter_add step 1 t x
  simpa [Nat.add_comm, htIter] using h

theorem htIter_left_inv {α : Type} (f g : α → α) (hleft : ∀ x, g (f x) = x) :
    ∀ (t : Nat) (x : α), htIter g t (htIter f t x) = x
  | 0, _ => rfl
  | t + 1, x => by
      rw [htIter_succ_inside g, htIter_succ f, hleft]
      exact htIter_left_inv f g hleft t x

theorem htIter_right_inv {α : Type} (f g : α → α) (hright : ∀ x, f (g x) = x) :
    ∀ (t : Nat) (x : α), htIter f t (htIter g t x) = x
  | 0, _ => rfl
  | t + 1, x => by
      rw [htIter_succ_inside f, htIter_succ g, hright]
      exact htIter_right_inv f g hright t x

theorem htIter_inj {α : Type} {f : α → α} (hinj : Function.Injective f) :
    ∀ (t : Nat), Function.Injective (htIter f t)
  | 0, _, _, h => h
  | t + 1, _, _, h => htIter_inj hinj t (hinj h)

/-- Periodic orbits satisfy `htIter f (k % p) x = htIter f k x` whenever `htIter f p x = x`. -/
theorem htIter_mod_eq_of_period {α : Type} (f : α → α) {p : Nat} (_hp : 0 < p) {x : α}
    (hper : htIter f p x = x) :
    ∀ (k : Nat), htIter f (k % p) x = htIter f k x := by
  have hmul : ∀ q : Nat, htIter f (p * q) x = x := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
        rw [Nat.mul_succ, htIter_add, ih, hper]
  intro k
  calc htIter f (k % p) x
      = htIter f (k % p) (htIter f (p * (k / p)) x) := by rw [hmul (k / p)]
    _ = htIter f (p * (k / p) + k % p) x := (htIter_add f (p * (k / p)) (k % p) x).symm
    _ = htIter f k x := by rw [Nat.div_add_mod k p]

/-- Pair encoding `Fin S × Fin C → Fin (S * C)`. -/
def htEncodePair {S C : Nat} (p : Fin S × Fin C) : Fin (S * C) :=
  ⟨p.1.val * C + p.2.val, by
    have h1 : p.1.val + 1 ≤ S := p.1.isLt
    have h2 : p.2.val < C := p.2.isLt
    have hmul : (p.1.val + 1) * C ≤ S * C := Nat.mul_le_mul_right C h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

theorem htEncodePair_injective {S C : Nat} {p q : Fin S × Fin C}
    (h : htEncodePair p = htEncodePair q) : p = q := by
  have hC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  have hv : p.1.val * C + p.2.val = q.1.val * C + q.2.val := congrArg Fin.val h
  have h1 : p.1.val = q.1.val := by
    have hp := Nat.div_eq_of_lt p.2.isLt
    have hq := Nat.div_eq_of_lt q.2.isLt
    have hdp : (p.1.val * C + p.2.val) / C = p.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hC, hp, Nat.add_zero]
    have hdq : (q.1.val * C + q.2.val) / C = q.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hC, hq, Nat.add_zero]
    calc p.1.val = (p.1.val * C + p.2.val) / C := hdp.symm
      _ = (q.1.val * C + q.2.val) / C := by rw [hv]
      _ = q.1.val := hdq
  have h2 : p.2.val = q.2.val := by
    rw [h1] at hv; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Counting elements of `Fin n` satisfying a Boolean predicate. -/
def htCountFin {n : Nat} (p : Fin n → Bool) : Nat :=
  htFinSumNat (fun i : Fin n => if p i then 1 else 0)

theorem htCountFin_le (n : Nat) (p : Fin n → Bool) : htCountFin p ≤ n := by
  calc htCountFin p
      ≤ htFinSumNat (fun _ : Fin n => 1) := htFinSumNat_le (fun i => by cases p i <;> decide)
    _ = n * 1 := htFinSumNat_const n 1
    _ = n := Nat.mul_one n

/-- Exact Markov counting bound from any finite sum bound `∑_i T i ≤ B`:
    for every cutoff `k`, `k * count(T ≥ k) ≤ B`. -/
theorem htMarkov_count_le {C : Nat} (T : Fin C → Nat) (B k : Nat)
    (hsum : htFinSumNat T ≤ B) :
    k * htCountFin (fun tau => decide (k ≤ T tau)) ≤ B := by
  unfold htCountFin
  rw [← htFinSumNat_mul_left]
  have hle : htFinSumNat (fun tau : Fin C => k * (if decide (k ≤ T tau) then 1 else 0)) ≤
      htFinSumNat T := by
    apply htFinSumNat_le
    intro tau
    by_cases hk : k ≤ T tau
    · simp [hk]
    · simp [hk]
  exact Nat.le_trans hle hsum

/-- Bitwise XOR on `Fin (2 ^ c)`. -/
def htFinXor {c : Nat} (a b : Fin (2 ^ c)) : Fin (2 ^ c) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem htFinXor_comm {c : Nat} (a b : Fin (2 ^ c)) :
    htFinXor a b = htFinXor b a := Fin.ext (Nat.xor_comm a.val b.val)

theorem htFinXor_assoc {c : Nat} (a b d : Fin (2 ^ c)) :
    htFinXor (htFinXor a b) d = htFinXor a (htFinXor b d) :=
  Fin.ext (Nat.xor_assoc a.val b.val d.val)

theorem htFinXor_self {c : Nat} (a : Fin (2 ^ c)) :
    htFinXor a a = ⟨0, Nat.two_pow_pos c⟩ := Fin.ext (Nat.xor_self a.val)

theorem htFinXor_zero {c : Nat} (a : Fin (2 ^ c)) :
    htFinXor a ⟨0, Nat.two_pow_pos c⟩ = a := Fin.ext (Nat.xor_zero a.val)

theorem htFinXor_involutive {c : Nat} (r a : Fin (2 ^ c)) :
    htFinXor (htFinXor a r) r = a := by
  rw [htFinXor_assoc, htFinXor_self, htFinXor_zero]

theorem htFinXor_involutive_left {c : Nat} (tau r : Fin (2 ^ c)) :
    htFinXor tau (htFinXor tau r) = r := by
  rw [← htFinXor_assoc, htFinXor_self, htFinXor_comm, htFinXor_zero]

/-- Skip index `p : Fin (n + 1)` cleanly when embedding `Fin n ↪ Fin (n + 1)`. -/
def htSuccAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < p.val then ⟨i.val, Nat.lt_trans h p.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem htSuccAbove_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : htSuccAbove p i ≠ p := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold htSuccAbove at hv
  split at hv
  · simp only at hv; omega
  · simp only at hv; omega

theorem htSuccAbove_injective {n : Nat} (p : Fin (n + 1)) :
    Function.Injective (htSuccAbove p) := by
  intro i j heq
  have hv := congrArg Fin.val heq
  unfold htSuccAbove at hv
  split at hv <;> split at hv <;> (simp only at hv; exact Fin.ext (by omega))

/-- Inverse of `htSuccAbove p` on any `q ≠ p`. -/
def htPredAbove {n : Nat} (p q : Fin (n + 1)) (hne : q ≠ p) : Fin n :=
  if h : q.val < p.val then ⟨q.val, by omega⟩
  else ⟨q.val - 1, by
    have : q.val ≠ p.val := fun hv => hne (Fin.ext hv)
    omega⟩

theorem htSuccAbove_predAbove {n : Nat} (p q : Fin (n + 1)) (hne : q ≠ p) :
    htSuccAbove p (htPredAbove p q hne) = q := by
  have hneVal : q.val ≠ p.val := fun hv => hne (Fin.ext hv)
  unfold htPredAbove htSuccAbove
  by_cases h : q.val < p.val
  · simp [h]
  · have hge : p.val < q.val := by omega
    have hnotlt : ¬ (q.val - 1 < p.val) := by omega
    simp only [h, ↓reduceDIte, hnotlt]
    exact Fin.ext (by simp only; omega)

theorem htPredAbove_succAbove {n : Nat} (p : Fin (n + 1)) (i : Fin n) :
    htPredAbove p (htSuccAbove p i) (htSuccAbove_ne p i) = i := by
  apply htSuccAbove_injective p
  exact htSuccAbove_predAbove p (htSuccAbove p i) (htSuccAbove_ne p i)

/-- Action of a basis bijection unitary `(U_π ⊗ I_R)` on any entangled amplitude tensor
    `ψ : X × Fin Rdim → R` over an arbitrary commutative ring `R`, given `πInv = π⁻¹`:
    `(U_π ⊗ I_R) |ψ⟩` has amplitude `ψ (πInv x, r)` on basis state `(x, r)`. -/
def applyBijectionTensor {X : Type} {Rdim : Nat} {R : Type}
    (piInv : X → X) (psi : X × Fin Rdim → R) : X × Fin Rdim → R :=
  fun (x, r) => psi (piInv x, r)

theorem applyBijectionTensor_add {X : Type} {Rdim : Nat} {R : Type} [Add R]
    (piInv : X → X) (psi phi : X × Fin Rdim → R) :
    applyBijectionTensor piInv (fun xr => psi xr + phi xr) =
      fun xr => applyBijectionTensor piInv psi xr + applyBijectionTensor piInv phi xr := rfl

theorem applyBijectionTensor_smul {X : Type} {Rdim : Nat} {R : Type} [Mul R]
    (piInv : X → X) (c : R) (psi : X × Fin Rdim → R) :
    applyBijectionTensor piInv (fun xr => c * psi xr) =
      fun xr => c * applyBijectionTensor piInv psi xr := rfl

theorem applyBijectionTensor_comp {X : Type} {Rdim : Nat} {R : Type}
    (piInv1 piInv2 : X → X) (psi : X × Fin Rdim → R) :
    applyBijectionTensor piInv2 (applyBijectionTensor piInv1 psi) =
      applyBijectionTensor (fun x => piInv1 (piInv2 x)) psi := rfl

theorem applyBijectionTensor_cancel {X : Type} {Rdim : Nat} {R : Type}
    (pi piInv : X → X) (hright : ∀ x, pi (piInv x) = x)
    (psi : X × Fin Rdim → R) :
    applyBijectionTensor piInv (applyBijectionTensor pi psi) = psi := by
  funext ⟨x, r⟩
  simp [applyBijectionTensor, hright]

end HeavyTailPrelims

/-! ### Part 1: Half-Edge Rotation-System `LMT00` Reversibilization & Disjoint-Tree Kac Bound -/

section LMT00Reversibilization

/-- A local bounded-in-degree directed configuration graph `G` on vertex type `V` with
    out-degree `≤ 1` (`parent`) and in-degree `≤ D_max` (`childAt`).
    This captures any deterministic Turing machine configuration graph (including arbitrary
    Garden-of-Eden trees and unreachable cycles), where `parentPort u` is the local
    reverse-transition index encoding previous control state, head shifts, and bits. -/
structure LMTGraph (V : Type) (D_max : Nat) where
  parent : V → Option V
  parentPort : V → Fin D_max
  childAt : V → Fin D_max → Option V
  child_matches_parent : ∀ v j u, childAt v j = some u → parent u = some v ∧ parentPort u = j
  parent_matches_child : ∀ u v, parent u = some v → childAt v (parentPort u) = some u

/-- Half-edge (dart) space `H(G) = V × Fin (D_max + 1)`:
    port `0` is the UP (parent) dart, ports `j.succ` (`j : Fin D_max`) are DOWN (child) darts. -/
abbrev LMTDart (V : Type) (D_max : Nat) := V × Fin (D_max + 1)

/-- Decidable validity of port `p` at vertex `u` in `G`. -/
def lmtValidPort {V : Type} {D_max : Nat} (G : LMTGraph V D_max) (u : V) :
    Fin (D_max + 1) → Bool :=
  Fin.cases (G.parent u).isSome (fun j => (G.childAt u j).isSome)

/-- Decidable validity of dart `(u, p)` in `G`. -/
def lmtValidDart {V : Type} {D_max : Nat} (G : LMTGraph V D_max) (d : LMTDart V D_max) : Bool :=
  lmtValidPort G d.1 d.2

/-- Dart reversal involution `α : H(G) → H(G)`:
    swaps each valid UP dart `(u, 0)` with its unique matching DOWN dart
    `(parent u, (parentPort u).succ)`, and fixes all invalid darts. -/
def lmtAlpha {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    LMTDart V D_max → LMTDart V D_max
  | (u, p) =>
      Fin.cases
        (match G.parent u with
         | none => (u, 0)
         | some v => (v, (G.parentPort u).succ))
        (fun j =>
         match G.childAt u j with
         | none => (u, j.succ)
         | some w => (w, 0))
        p

/-- Exact involution property `α(α(d)) = d` on ALL darts (including invalid darts and
    unreachable components). -/
theorem alpha_involutive {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtAlpha G (lmtAlpha G d) = d := by
  rcases d with ⟨u, p⟩
  refine Fin.cases ?_ ?_ p
  · simp only [lmtAlpha, Fin.cases_zero]
    cases hp : G.parent u with
    | none => simp [hp]
    | some v =>
        simp only [Fin.cases_succ]
        rw [G.parent_matches_child u v hp]
  · intro j
    simp only [lmtAlpha, Fin.cases_succ]
    cases hc : G.childAt u j with
    | none => simp [hc]
    | some w =>
        have hmp := G.child_matches_parent u j w hc
        simp only [Fin.cases_zero, hmp.1, hmp.2]

theorem lmtAlpha_preserves_valid {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtValidDart G (lmtAlpha G d) = lmtValidDart G d := by
  rcases d with ⟨u, p⟩
  refine Fin.cases ?_ ?_ p
  · simp only [lmtValidDart, lmtValidPort, lmtAlpha, Fin.cases_zero]
    cases hp : G.parent u with
    | none => simp [hp]
    | some v =>
        simp only [Fin.cases_succ, G.parent_matches_child u v hp, Option.isSome_some]
  · intro j
    simp only [lmtValidDart, lmtValidPort, lmtAlpha, Fin.cases_succ]
    cases hc : G.childAt u j with
    | none => simp [hc]
    | some w =>
        have hmp := G.child_matches_parent u j w hc
        simp only [Fin.cases_zero, hmp.1, Option.isSome_some]

/-- Cyclic modular advance `(p + off) mod K` on `Fin K`. -/
def htAddMod {K : Nat} (p : Fin K) (off : Nat) : Fin K :=
  ⟨(p.val + off) % K, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

/-- Cyclic modular retreat `(p - off) mod K` on `Fin K` (valid for `off ≤ K`). -/
def htSubMod {K : Nat} (p : Fin K) (off : Nat) : Fin K :=
  ⟨(p.val + (K - off % K)) % K, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩

theorem htAddMod_zero {K : Nat} (p : Fin K) : htAddMod p 0 = p := by
  apply Fin.ext
  simp [htAddMod, Nat.mod_eq_of_lt p.isLt]

theorem htAddMod_full {K : Nat} (p : Fin K) : htAddMod p K = p := by
  apply Fin.ext
  simp [htAddMod, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

theorem htSubMod_full {K : Nat} (p : Fin K) : htSubMod p K = p := by
  apply Fin.ext
  simp [htSubMod, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

theorem htSubMod_addMod {K : Nat} (p : Fin K) {off : Nat} (hoff : off ≤ K) :
    htSubMod (htAddMod p off) off = p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  apply Fin.ext
  simp only [htSubMod, htAddMod]
  by_cases heq : off = K
  · subst heq
    simp [Nat.mod_self, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  · have hlt : off < K := Nat.lt_of_le_of_ne hoff heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
    have hsum : p.val + off + (K - off) = p.val + K := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

theorem htAddMod_subMod {K : Nat} (p : Fin K) {off : Nat} (hoff : off ≤ K) :
    htAddMod (htSubMod p off) off = p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  apply Fin.ext
  simp only [htAddMod, htSubMod]
  by_cases heq : off = K
  · subst heq
    simp [Nat.mod_self, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  · have hlt : off < K := Nat.lt_of_le_of_ne hoff heq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod]
    have hsum : p.val + (K - off) + off = p.val + K := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]

theorem htSubMod_addMod_sub {K : Nat} (p : Fin K) {k m : Nat}
    (hk : k ≤ K) (hm : m < k) :
    htSubMod (htAddMod p k) m = htAddMod p (k - m) := by
  have hmK : m < K := Nat.lt_of_lt_of_le hm hk
  apply Fin.ext
  simp only [htSubMod, htAddMod]
  rw [Nat.mod_eq_of_lt hmK, Nat.mod_add_mod]
  have hsum : p.val + k + (K - m) = (p.val + (k - m)) + K := by omega
  rw [hsum, Nat.add_mod_right]

theorem htAddMod_subMod_sub {K : Nat} (p : Fin K) {k m : Nat}
    (hk : k ≤ K) (hm0 : 0 < m) (hm : m < k) :
    htAddMod (htSubMod p k) m = htSubMod p (k - m) := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  have hkm_lt : k - m < K := by omega
  apply Fin.ext
  simp only [htAddMod, htSubMod]
  rw [Nat.mod_eq_of_lt hkm_lt, Nat.mod_add_mod]
  by_cases hkeq : k = K
  · subst hkeq
    rw [Nat.mod_self, Nat.sub_zero]
    have hsum : p.val + k + m = p.val + (k - (k - m)) + k := by omega
    rw [hsum, Nat.add_mod_right]
  · have hklt : k < K := Nat.lt_of_le_of_ne hk hkeq
    rw [Nat.mod_eq_of_lt hklt]
    have hsum : p.val + (K - k) + m = p.val + (K - (k - m)) := by omega
    rw [hsum]

/-- Search for the minimal offset `off ∈ [start, start + fuel]` with `pred off = true`. -/
def htFindFirstOffset (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, start => start
  | fuel + 1, start => if pred start then start else htFindFirstOffset pred fuel (start + 1)

theorem htFindFirstOffset_spec (pred : Nat → Bool) :
    ∀ (fuel start : Nat),
      pred (start + fuel) = true →
      let res := htFindFirstOffset pred fuel start
      start ≤ res ∧ res ≤ start + fuel ∧
      pred res = true ∧
      ∀ m, start ≤ m → m < res → pred m = false
  | 0, start, h => by
      simp only [htFindFirstOffset, Nat.add_zero] at h ⊢
      exact ⟨Nat.le_refl _, Nat.le_refl _, h, fun m h1 h2 => by omega⟩
  | fuel + 1, start, h => by
      by_cases hs : pred start = true
      · have hres : htFindFirstOffset pred (fuel + 1) start = start := by
          simp [htFindFirstOffset, hs]
        dsimp only
        rw [hres]
        exact ⟨Nat.le_refl _, by omega, hs, fun m h1 h2 => by omega⟩
      · have hsf : pred start = false := Bool.eq_false_iff.mpr hs
        have hres : htFindFirstOffset pred (fuel + 1) start =
            htFindFirstOffset pred fuel (start + 1) := by
          simp [htFindFirstOffset, hsf]
        dsimp only
        rw [hres]
        have h' : pred (start + 1 + fuel) = true := by
          have : start + 1 + fuel = start + (fuel + 1) := by omega
          rw [this]; exact h
        have ih := htFindFirstOffset_spec pred fuel (start + 1) h'
        refine ⟨by omega, by omega, ih.2.2.1, fun m h1 h2 => ?_⟩
        by_cases hm : m = start
        · subst hm; exact hsf
        · exact ih.2.2.2 m (by omega) h2

theorem htFindFirstOffset_unique (pred : Nat → Bool) {fuel start k : Nat}
    (hk1 : start ≤ k) (_hk2 : k ≤ start + fuel)
    (hpred : pred k = true)
    (hmin : ∀ m, start ≤ m → m < k → pred m = false)
    (hend : pred (start + fuel) = true) :
    htFindFirstOffset pred fuel start = k := by
  have hsp := htFindFirstOffset_spec pred fuel start hend
  by_cases hlt : htFindFirstOffset pred fuel start < k
  · have hf := hmin (htFindFirstOffset pred fuel start) hsp.1 hlt
    rw [hsp.2.2.1] at hf; cases hf
  · by_cases hgt : k < htFindFirstOffset pred fuel start
    · have hf := hsp.2.2.2 k hk1 hgt
      rw [hpred] at hf; cases hf
    · omega

/-- Forward cyclic offset to the next valid port in `Fin K` (`1 ≤ off ≤ K`). -/
def nextValidOffset {K : Nat} (valid : Fin K → Bool) (p : Fin K) : Nat :=
  htFindFirstOffset (fun off => valid (htAddMod p off)) (K - 1) 1

/-- Backward cyclic offset to the previous valid port in `Fin K` (`1 ≤ off ≤ K`). -/
def prevValidOffset {K : Nat} (valid : Fin K → Bool) (p : Fin K) : Nat :=
  htFindFirstOffset (fun off => valid (htSubMod p off)) (K - 1) 1

/-- Local cyclic port rotation: advances valid ports to the next valid port, fixes invalid ports. -/
def nextValidPort {K : Nat} (valid : Fin K → Bool) (p : Fin K) : Fin K :=
  if valid p then htAddMod p (nextValidOffset valid p) else p

/-- Exact inverse of `nextValidPort`. -/
def prevValidPort {K : Nat} (valid : Fin K → Bool) (p : Fin K) : Fin K :=
  if valid p then htSubMod p (prevValidOffset valid p) else p

theorem nextValidPort_preserves_valid {K : Nat} (valid : Fin K → Bool) (p : Fin K) :
    valid (nextValidPort valid p) = valid p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  unfold nextValidPort
  by_cases hv : valid p = true
  · simp only [hv, ↓reduceIte]
    have hend : valid (htAddMod p (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htAddMod_full]; exact hv
    exact (htFindFirstOffset_spec (fun off => valid (htAddMod p off)) (K - 1) 1 hend).2.2.1
  · have hvf : valid p = false := Bool.eq_false_iff.mpr hv
    simp [hvf]

theorem prevValidPort_preserves_valid {K : Nat} (valid : Fin K → Bool) (p : Fin K) :
    valid (prevValidPort valid p) = valid p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  unfold prevValidPort
  by_cases hv : valid p = true
  · simp only [hv, ↓reduceIte]
    have hend : valid (htSubMod p (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htSubMod_full]; exact hv
    exact (htFindFirstOffset_spec (fun off => valid (htSubMod p off)) (K - 1) 1 hend).2.2.1
  · have hvf : valid p = false := Bool.eq_false_iff.mpr hv
    simp [hvf]

theorem prevValidPort_nextValidPort {K : Nat} (valid : Fin K → Bool) (p : Fin K) :
    prevValidPort valid (nextValidPort valid p) = p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  by_cases hv : valid p = true
  · have hvq : valid (nextValidPort valid p) = true := by
      rw [nextValidPort_preserves_valid valid p]; exact hv
    have hendF : valid (htAddMod p (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htAddMod_full]; exact hv
    let k := nextValidOffset valid p
    have hspF := htFindFirstOffset_spec (fun off => valid (htAddMod p off)) (K - 1) 1 hendF
    have hk1 : 1 ≤ k := hspF.1
    have hk2 : k ≤ 1 + (K - 1) := hspF.2.1
    have hkK : k ≤ K := by omega
    let q := htAddMod p k
    have hq_eq : nextValidPort valid p = q := by simp [nextValidPort, hv, q, k]
    have hvq' : valid q = true := hq_eq ▸ hvq
    have hendB : valid (htSubMod q (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htSubMod_full]; exact hvq'
    have hprev_eq : prevValidOffset valid q = k := by
      apply htFindFirstOffset_unique (fun off => valid (htSubMod q off)) hk1 hk2
      · rw [htSubMod_addMod p hkK]; exact hv
      · intro m hm1 hmk
        rw [htSubMod_addMod_sub p hkK hmk]
        exact hspF.2.2.2 (k - m) (by omega) (by change k - m < k; omega)
      · exact hendB
    rw [hq_eq]
    simp only [prevValidPort, hvq', ↓reduceIte, hprev_eq]
    exact htSubMod_addMod p hkK
  · have hvf : valid p = false := Bool.eq_false_iff.mpr hv
    simp [nextValidPort, prevValidPort, hvf]

theorem nextValidPort_prevValidPort {K : Nat} (valid : Fin K → Bool) (p : Fin K) :
    nextValidPort valid (prevValidPort valid p) = p := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  by_cases hv : valid p = true
  · have hvq : valid (prevValidPort valid p) = true := by
      rw [prevValidPort_preserves_valid valid p]; exact hv
    have hendB : valid (htSubMod p (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htSubMod_full]; exact hv
    let k := prevValidOffset valid p
    have hspB := htFindFirstOffset_spec (fun off => valid (htSubMod p off)) (K - 1) 1 hendB
    have hk1 : 1 ≤ k := hspB.1
    have hk2 : k ≤ 1 + (K - 1) := hspB.2.1
    have hkK : k ≤ K := by omega
    let q := htSubMod p k
    have hq_eq : prevValidPort valid p = q := by simp [prevValidPort, hv, q, k]
    have hvq' : valid q = true := hq_eq ▸ hvq
    have hendF : valid (htAddMod q (1 + (K - 1))) = true := by
      have h1 : 1 + (K - 1) = K := by omega
      rw [h1, htAddMod_full]; exact hvq'
    have hnext_eq : nextValidOffset valid q = k := by
      apply htFindFirstOffset_unique (fun off => valid (htAddMod q off)) hk1 hk2
      · rw [htAddMod_subMod p hkK]; exact hv
      · intro m hm1 hmk
        rw [htAddMod_subMod_sub p hkK (by omega) hmk]
        exact hspB.2.2.2 (k - m) (by omega) (by change k - m < k; omega)
      · exact hendF
    rw [hq_eq]
    simp only [nextValidPort, hvq', ↓reduceIte, hnext_eq]
    exact htAddMod_subMod p hkK
  · have hvf : valid p = false := Bool.eq_false_iff.mpr hv
    simp [nextValidPort, prevValidPort, hvf]

/-- Local cyclic port rotation `ρ : H(G) → H(G)` on the dart space. -/
def lmtRho {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    LMTDart V D_max → LMTDart V D_max
  | (u, p) => (u, nextValidPort (lmtValidPort G u) p)

/-- Explicit inverse `ρ⁻¹ : H(G) → H(G)`. -/
def lmtRhoInv {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    LMTDart V D_max → LMTDart V D_max
  | (u, p) => (u, prevValidPort (lmtValidPort G u) p)

theorem lmtRho_left_inv {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtRhoInv G (lmtRho G d) = d := by
  rcases d with ⟨u, p⟩
  exact Prod.ext rfl (prevValidPort_nextValidPort (lmtValidPort G u) p)

theorem lmtRho_right_inv {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtRho G (lmtRhoInv G d) = d := by
  rcases d with ⟨u, p⟩
  exact Prod.ext rfl (nextValidPort_prevValidPort (lmtValidPort G u) p)

theorem rho_bijective {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    HTBijective (lmtRho G) := by
  refine ⟨fun d1 d2 h => ?_, fun d => ⟨lmtRhoInv G d, lmtRho_right_inv G d⟩⟩
  have h1 := congrArg (lmtRhoInv G) h
  rwa [lmtRho_left_inv, lmtRho_left_inv] at h1

theorem lmtRho_preserves_valid {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtValidDart G (lmtRho G d) = lmtValidDart G d := by
  rcases d with ⟨u, p⟩
  exact nextValidPort_preserves_valid (lmtValidPort G u) p

/-- Full `LMT00` half-edge Euler-tour rotation step `Φ := ρ ∘ α`. -/
def lmtPhi {V : Type} {D_max : Nat} (G : LMTGraph V D_max) (d : LMTDart V D_max) :
    LMTDart V D_max :=
  lmtRho G (lmtAlpha G d)

/-- Explicit inverse `Φ⁻¹ := α ∘ ρ⁻¹`. -/
def lmtPhiInv {V : Type} {D_max : Nat} (G : LMTGraph V D_max) (d : LMTDart V D_max) :
    LMTDart V D_max :=
  lmtAlpha G (lmtRhoInv G d)

theorem lmtPhi_left_inv {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtPhiInv G (lmtPhi G d) = d := by
  simp only [lmtPhi, lmtPhiInv, lmtRho_left_inv, alpha_involutive]

theorem lmtPhi_right_inv {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtPhi G (lmtPhiInv G d) = d := by
  simp only [lmtPhi, lmtPhiInv, alpha_involutive, lmtRho_right_inv]

/-- Total bijectivity of `Φ = ρ ∘ α` on the entire dart space `H(G)` (even with unreachable
    cycles and Garden-of-Eden trees). -/
theorem phi_bijective {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    HTBijective (lmtPhi G) := by
  refine ⟨fun d1 d2 h => ?_, fun d => ⟨lmtPhiInv G d, lmtPhi_right_inv G d⟩⟩
  have h1 := congrArg (lmtPhiInv G) h
  rwa [lmtPhi_left_inv, lmtPhi_left_inv] at h1

/-- Flagship alias for `LMT00` rotation-system total bijectivity. -/
theorem lmt00_phi_bijective {V : Type} {D_max : Nat} (G : LMTGraph V D_max) :
    HTBijective (lmtPhi G) := phi_bijective G

theorem lmtPhi_preserves_valid {V : Type} {D_max : Nat} (G : LMTGraph V D_max)
    (d : LMTDart V D_max) : lmtValidDart G (lmtPhi G d) = lmtValidDart G d := by
  rw [lmtPhi, lmtRho_preserves_valid, lmtAlpha_preserves_valid]

/-- `Φ` preserves any component/tree labeling `label : V → Option (Fin C)` constant across
    all directed edges `u → parent u`. -/
theorem lmtPhi_preserves_label {V : Type} {D_max C : Nat} (G : LMTGraph V D_max)
    (label : V → Option (Fin C))
    (hconst : ∀ u v, G.parent u = some v → label u = label v)
    (d : LMTDart V D_max) :
    label (lmtPhi G d).1 = label d.1 := by
  rcases d with ⟨u, p⟩
  simp only [lmtPhi, lmtRho]
  refine Fin.cases ?_ ?_ p
  · simp only [lmtAlpha, Fin.cases_zero]
    cases hp : G.parent u with
    | none => rfl
    | some v => exact (hconst u v hp).symm
  · intro j
    simp only [lmtAlpha, Fin.cases_succ]
    cases hc : G.childAt u j with
    | none => rfl
    | some w =>
        have hmp := G.child_matches_parent u j w hc
        exact hconst w u hmp.1

/-- Injection of all valid darts of `G` (on `Fin S × Fin C`) into `Fin (2 * (S * C))`,
    completely independent of `D_max`: UP dart `(u, 0) ↦ (0, u)`,
    DOWN dart `(v, j.succ) ↦ (1, (α (v, j.succ)).1)`. -/
def encodeValidDart {S C D_max : Nat} (G : LMTGraph (Fin S × Fin C) D_max)
    (d : LMTDart (Fin S × Fin C) D_max) : Fin (2 * (S * C)) :=
  Fin.cases
    (htEncodePair ((⟨0, by decide⟩ : Fin 2), htEncodePair d.1))
    (fun _ => htEncodePair ((⟨1, by decide⟩ : Fin 2), htEncodePair (lmtAlpha G d).1))
    d.2

theorem encodeValidDart_injective {S C D_max : Nat} (G : LMTGraph (Fin S × Fin C) D_max)
    {d1 d2 : LMTDart (Fin S × Fin C) D_max}
    (hv1 : lmtValidDart G d1 = true) (hv2 : lmtValidDart G d2 = true)
    (heq : encodeValidDart G d1 = encodeValidDart G d2) : d1 = d2 := by
  rcases d1 with ⟨u1, p1⟩
  rcases d2 with ⟨u2, p2⟩
  revert hv1 hv2 heq
  refine Fin.cases ?_ ?_ p1
  · refine Fin.cases ?_ ?_ p2
    · intro _ _ heq'
      simp only [encodeValidDart, Fin.cases_zero] at heq'
      have hpair := htEncodePair_injective heq'
      have hu := htEncodePair_injective (congrArg Prod.snd hpair)
      exact Prod.ext hu rfl
    · intro j2 _ _ heq'
      simp only [encodeValidDart, Fin.cases_zero, Fin.cases_succ] at heq'
      have hpair := htEncodePair_injective heq'
      have h01 := congrArg (fun x => x.1.val) hpair
      simp at h01
  · intro j1
    refine Fin.cases ?_ ?_ p2
    · intro _ _ heq'
      simp only [encodeValidDart, Fin.cases_zero, Fin.cases_succ] at heq'
      have hpair := htEncodePair_injective heq'
      have h10 := congrArg (fun x => x.1.val) hpair
      simp at h10
    · intro j2 hv1 hv2 heq'
      simp only [encodeValidDart, Fin.cases_succ] at heq'
      have hpair := htEncodePair_injective heq'
      have hw := htEncodePair_injective (congrArg Prod.snd hpair)
      simp only [lmtValidDart, lmtValidPort, Fin.cases_succ] at hv1 hv2
      cases hc1 : G.childAt u1 j1 with
      | none => simp [hc1] at hv1
      | some w1 =>
        cases hc2 : G.childAt u2 j2 with
        | none => simp [hc2] at hv2
        | some w2 =>
          have ha1 : lmtAlpha G (u1, j1.succ) = (w1, 0) := by simp [lmtAlpha, hc1]
          have ha2 : lmtAlpha G (u2, j2.succ) = (w2, 0) := by simp [lmtAlpha, hc2]
          rw [ha1, ha2] at hw
          have hw' : w1 = w2 := hw
          have haeq : lmtAlpha G (u1, j1.succ) = lmtAlpha G (u2, j2.succ) := by
            rw [ha1, ha2, hw']
          have hinv := congrArg (lmtAlpha G) haeq
          rwa [alpha_involutive, alpha_involutive] at hinv

/-- **General Finite-Pigeonhole Segment-Sum Bound**:
    whenever a family of finite trajectories `emit τ t ∈ Fin M` (`0 ≤ t < len τ`) is jointly
    injective across all `(τ, t)`, the total length obeys `∑_τ len τ ≤ M`. -/
theorem htDisjoint_segments_sum_le {C M : Nat} (len : Fin C → Nat)
    (emit : (tau : Fin C) → Fin (len tau) → Fin M)
    (hinj : ∀ (tau1 tau2 : Fin C) (t1 : Fin (len tau1)) (t2 : Fin (len tau2)),
      emit tau1 t1 = emit tau2 t2 → tau1 = tau2 ∧ t1.val = t2.val) :
    htFinSumNat len ≤ M := by
  let hitsAt (m : Fin M) (tau : Fin C) : Nat :=
    htFinSumNat (fun t : Fin (len tau) => if m = emit tau t then 1 else 0)
  have hrow : ∀ tau : Fin C, len tau = htFinSumNat (fun m : Fin M => hitsAt m tau) := by
    intro tau
    calc len tau
        = len tau * 1 := (Nat.mul_one _).symm
      _ = htFinSumNat (fun _ : Fin (len tau) => 1) := (htFinSumNat_const _ 1).symm
      _ = htFinSumNat (fun t : Fin (len tau) =>
            htFinSumNat (fun m : Fin M => if m = emit tau t then 1 else 0)) := by
            apply htFinSumNat_congr
            intro t
            exact (htFinSumNat_single (emit tau t) 1).symm
      _ = htFinSumNat (fun m : Fin M => hitsAt m tau) := htFinSumNat_comm _
  have hm_le : ∀ m : Fin M, htFinSumNat (fun tau : Fin C => hitsAt m tau) ≤ 1 := by
    intro m
    have htau_le : ∀ tau : Fin C, hitsAt m tau ≤ if 0 < hitsAt m tau then 1 else 0 := by
      intro tau
      have h1 : hitsAt m tau ≤ 1 := by
        apply htFinSumNat_indicator_le_one
        intro t1 t2 ht1 ht2
        exact Fin.ext (hinj tau tau t1 t2 (ht1.symm.trans ht2)).2
      by_cases hpos : 0 < hitsAt m tau
      · simp [hpos, h1]
      · have hz : hitsAt m tau = 0 := by omega
        simp [hz]
    calc htFinSumNat (fun tau : Fin C => hitsAt m tau)
        ≤ htFinSumNat (fun tau : Fin C => if 0 < hitsAt m tau then 1 else 0) :=
          htFinSumNat_le htau_le
      _ ≤ 1 := by
          apply htFinSumNat_indicator_le_one
          intro tau1 tau2 hpos1 hpos2
          obtain ⟨t1, ht1_pos⟩ := htExists_pos_of_finSumNat_pos _ hpos1
          obtain ⟨t2, ht2_pos⟩ := htExists_pos_of_finSumNat_pos _ hpos2
          have heq1 : m = emit tau1 t1 := by
            by_cases h : m = emit tau1 t1
            · exact h
            · simp [h] at ht1_pos
          have heq2 : m = emit tau2 t2 := by
            by_cases h : m = emit tau2 t2
            · exact h
            · simp [h] at ht2_pos
          exact (hinj tau1 tau2 t1 t2 (heq1.symm.trans heq2)).1
  calc htFinSumNat len
      = htFinSumNat (fun tau => htFinSumNat (fun m => hitsAt m tau)) := htFinSumNat_congr hrow
    _ = htFinSumNat (fun m => htFinSumNat (fun tau => hitsAt m tau)) := htFinSumNat_comm _
    _ ≤ htFinSumNat (fun _ : Fin M => 1) := htFinSumNat_le hm_le
    _ = M * 1 := htFinSumNat_const M 1
    _ = M := Nat.mul_one M

/-- **Disjoint-Trajectory Kac Bound (`∑_τ T(τ) ≤ S * C`)**:
    For any deterministic catalytic transition function `step` on `Fin S × Fin C` with
    first-halting stopping times `T : Fin C → Nat` restoring catalyst `τ` at halting,
    `∑_τ (T τ + 1) ≤ S * C` and `∑_τ T τ ≤ S * C`. -/
theorem disjoint_trajectory_kac_sum_le
    {S C : Nat} (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (htIter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (htIter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (htIter step (T tau) (s0, tau)).2 = tau) :
    htFinSumNat T ≤ S * C := by
  have hsum := htDisjoint_segments_sum_le (C := C) (M := S * C)
    (fun tau => T tau + 1)
    (fun tau t => htEncodePair (htIter step t.val (s0, tau)))
    (by
      intro tau1 tau2 t1 t2 henc
      have heq := htEncodePair_injective henc
      have ht1 : t1.val ≤ T tau1 := Nat.le_of_lt_succ t1.isLt
      have ht2 : t2.val ≤ T tau2 := Nat.le_of_lt_succ t2.isLt
      let r1 := T tau1 - t1.val
      let r2 := T tau2 - t2.val
      have hr : r1 = r2 := by
        by_cases hlt1 : r1 < r2
        · exfalso
          have hs := congrArg (htIter step r1) heq
          rw [← htIter_add, ← htIter_add] at hs
          have h1 : t1.val + r1 = T tau1 := by omega
          have h2 : t2.val + r1 < T tau2 := by omega
          rw [h1] at hs
          exact h_first tau2 (t2.val + r1) h2 (hs ▸ h_halt tau1)
        · by_cases hlt2 : r2 < r1
          · exfalso
            have hs := congrArg (htIter step r2) heq
            rw [← htIter_add, ← htIter_add] at hs
            have h1 : t1.val + r2 < T tau1 := by omega
            have h2 : t2.val + r2 = T tau2 := by omega
            rw [h2] at hs
            exact h_first tau1 (t1.val + r2) h1 (hs.symm ▸ h_halt tau2)
          · omega
      have hs := congrArg (htIter step r1) heq
      rw [← htIter_add, ← htIter_add] at hs
      have h1 : t1.val + r1 = T tau1 := by omega
      have h2 : t2.val + r1 = T tau2 := by omega
      rw [h1, h2] at hs
      have htau : tau1 = tau2 := by
        have h2nd := congrArg Prod.snd hs
        rwa [h_restore tau1, h_restore tau2] at h2nd
      refine ⟨htau, ?_⟩
      subst htau
      omega)
  have hle : htFinSumNat T ≤ htFinSumNat (fun tau => T tau + 1) :=
    htFinSumNat_le (fun tau => Nat.le_succ (T tau))
  exact Nat.le_trans hle hsum

/-- Strict-minority Markov bound at cutoff `2 * S`: `2 * countSlow ≤ C`. -/
theorem disjoint_trajectory_markov_2S_le
    {S C : Nat} (hS : 0 < S)
    (step : Fin S × Fin C → Fin S × Fin C)
    (isHalting : Fin S × Fin C → Prop)
    (s0 : Fin S) (T : Fin C → Nat)
    (h_halt : ∀ tau : Fin C, isHalting (htIter step (T tau) (s0, tau)))
    (h_first : ∀ (tau : Fin C) (t : Nat), t < T tau → ¬ isHalting (htIter step t (s0, tau)))
    (h_restore : ∀ tau : Fin C, (htIter step (T tau) (s0, tau)).2 = tau) :
    2 * htCountFin (fun tau : Fin C => decide (2 * S ≤ T tau)) ≤ C := by
  have hm := htMarkov_count_le T (S * C) (2 * S)
    (disjoint_trajectory_kac_sum_le step isHalting s0 T h_halt h_first h_restore)
  have hre : S * (2 * htCountFin (fun tau : Fin C => decide (2 * S ≤ T tau))) ≤ S * C := by
    have hcomm : S * (2 * htCountFin (fun tau : Fin C => decide (2 * S ≤ T tau))) =
        (2 * S) * htCountFin (fun tau : Fin C => decide (2 * S ≤ T tau)) := by ac_rfl
    rw [hcomm]; exact hm
  exact Nat.le_of_mul_le_mul_left hre hS

/-- **Lemma 1.1 (`LMT00` Disjoint-Tree Half-Edge Kac Bound)**:
    For any configuration graph `G : LMTGraph (Fin S × Fin C) D_max` with tree labeling `label`
    constant along directed edges `u → parent u`, valid start darts `d0 τ` in tree `τ`, and
    first-hitting times `t τ` of any root predicate `isRoot`, the sum of Euler-tour first-hit
    times across all catalysts obeys `∑_τ t(τ) ≤ 2 * (S * C)` — independent of `D_max`, and
    even in the presence of Garden-of-Eden trees and unreachable cycles. -/
theorem lmt00_euler_kac_sum_le
    {S C D_max : Nat} (G : LMTGraph (Fin S × Fin C) D_max)
    (label : Fin S × Fin C → Option (Fin C))
    (hconst : ∀ u v, G.parent u = some v → label u = label v)
    (d0 : Fin C → LMTDart (Fin S × Fin C) D_max)
    (hvalid0 : ∀ tau, lmtValidDart G (d0 tau) = true)
    (hlabel0 : ∀ tau, label (d0 tau).1 = some tau)
    (isRoot : LMTDart (Fin S × Fin C) D_max → Bool)
    (tHit : Fin C → Nat)
    (h_hit : ∀ tau, isRoot (htIter (lmtPhi G) (tHit tau) (d0 tau)) = true)
    (h_first : ∀ tau k, k < tHit tau → isRoot (htIter (lmtPhi G) k (d0 tau)) = false) :
    htFinSumNat tHit ≤ 2 * (S * C) := by
  have hvalid_iter : ∀ tau k, lmtValidDart G (htIter (lmtPhi G) k (d0 tau)) = true := by
    intro tau k
    induction k with
    | zero => exact hvalid0 tau
    | succ k ih => rw [htIter_succ, lmtPhi_preserves_valid]; exact ih
  have hlabel_iter : ∀ tau k, label (htIter (lmtPhi G) k (d0 tau)).1 = some tau := by
    intro tau k
    induction k with
    | zero => exact hlabel0 tau
    | succ k ih => rw [htIter_succ, lmtPhi_preserves_label G label hconst]; exact ih
  apply htDisjoint_segments_sum_le (C := C) (M := 2 * (S * C)) tHit
    (fun tau k => encodeValidDart G (htIter (lmtPhi G) k.val (d0 tau)))
  intro tau1 tau2 k1 k2 henc
  have hd : htIter (lmtPhi G) k1.val (d0 tau1) = htIter (lmtPhi G) k2.val (d0 tau2) :=
    encodeValidDart_injective G (hvalid_iter tau1 k1.val) (hvalid_iter tau2 k2.val) henc
  have htau : tau1 = tau2 := by
    have hl := congrArg (fun d => label d.1) hd
    rw [hlabel_iter, hlabel_iter] at hl
    exact Option.some.inj hl
  refine ⟨htau, ?_⟩
  subst htau
  -- Within a single orbit before first root hit, no dart can repeat (otherwise periodic -> earlier hit)
  have hno_lt : ∀ {a b : Nat}, a < b → b < tHit tau1 →
      htIter (lmtPhi G) a (d0 tau1) ≠ htIter (lmtPhi G) b (d0 tau1) := by
    intro a b hab hbt hcol
    have hinj := (lmt00_phi_bijective G).1
    have hba : (b - a) + a = b := by omega
    rw [← hba, htIter_add] at hcol
    have hper : htIter (lmtPhi G) (b - a) (d0 tau1) = d0 tau1 :=
      (htIter_inj hinj a hcol).symm
    have hp : 0 < b - a := by omega
    have hmod := htIter_mod_eq_of_period (lmtPhi G) hp hper (tHit tau1)
    have hmlt : tHit tau1 % (b - a) < tHit tau1 :=
      Nat.lt_trans (Nat.mod_lt _ hp) (by omega)
    have hr1 := h_first tau1 (tHit tau1 % (b - a)) hmlt
    rw [hmod, h_hit tau1] at hr1
    cases hr1
  by_cases hlt : k1.val < k2.val
  · exact absurd hd (hno_lt hlt k2.isLt)
  · by_cases hgt : k2.val < k1.val
    · exact absurd hd.symm (hno_lt hgt k1.isLt)
    · omega

/-- Markov slow-catalyst count bound for `LMT00` Euler-tour hitting times:
    for `S > 0` and any `K > 0`, at cutoff `2 * K * S`, `K * countSlow ≤ C`. -/
theorem lmt00_markov_slow_le
    {S C D_max : Nat} (hS : 0 < S) (K : Nat)
    (G : LMTGraph (Fin S × Fin C) D_max)
    (label : Fin S × Fin C → Option (Fin C))
    (hconst : ∀ u v, G.parent u = some v → label u = label v)
    (d0 : Fin C → LMTDart (Fin S × Fin C) D_max)
    (hvalid0 : ∀ tau, lmtValidDart G (d0 tau) = true)
    (hlabel0 : ∀ tau, label (d0 tau).1 = some tau)
    (isRoot : LMTDart (Fin S × Fin C) D_max → Bool)
    (tHit : Fin C → Nat)
    (h_hit : ∀ tau, isRoot (htIter (lmtPhi G) (tHit tau) (d0 tau)) = true)
    (h_first : ∀ tau k, k < tHit tau → isRoot (htIter (lmtPhi G) k (d0 tau)) = false) :
    K * htCountFin (fun tau : Fin C => decide (2 * K * S ≤ tHit tau)) ≤ C := by
  have hsum := lmt00_euler_kac_sum_le G label hconst d0 hvalid0 hlabel0 isRoot tHit h_hit h_first
  have hm := htMarkov_count_le tHit (2 * (S * C)) (2 * K * S) hsum
  have h2S : 0 < 2 * S := by omega
  have hre : (2 * S) * (K * htCountFin (fun tau : Fin C => decide (2 * K * S ≤ tHit tau))) ≤
      (2 * S) * C := by
    have h1 : (2 * S) * (K * htCountFin (fun tau : Fin C => decide (2 * K * S ≤ tHit tau))) =
        (2 * K * S) * htCountFin (fun tau : Fin C => decide (2 * K * S ≤ tHit tau)) := by ac_rfl
    have h2 : (2 * S) * C = 2 * (S * C) := by ac_rfl
    rw [h1, h2]
    exact hm
  exact Nat.le_of_mul_le_mul_left hre h2S

/-- On a reversible catalytic graph (`D_max = 1`, in-degree `≤ 1`), each non-root vertex with a
    valid parent and unique child has ports `{0, 1}` both valid, so `lmtPhi` advances directly
    along `parent` with zero Garden-of-Eden branching: `(u, 0) ↦ (v, 0)` while `v` is non-root,
    and `(u, 0) ↦ (r, 1)` when entering a root `r`. -/
theorem lmtPhi_reversible_step_nonroot {V : Type} (G : LMTGraph V 1)
    {u v : V} (huv : G.parent u = some v) (hv : (G.parent v).isSome = true) :
    lmtPhi G (u, 0) = (v, 0) := by
  have hp0 : G.parentPort u = (0 : Fin 1) := Fin.ext (by omega)
  have hchild : G.childAt v 0 = some u := by
    have h := G.parent_matches_child u v huv
    rwa [hp0] at h
  simp only [lmtPhi, lmtAlpha, Fin.cases_zero, huv, hp0, lmtRho]
  refine Prod.ext rfl ?_
  have hv0 : lmtValidPort G v 0 = true := by simp [lmtValidPort, hv]
  have hv1 : lmtValidPort G v ((0 : Fin 1).succ) = true := by
    simp only [lmtValidPort, Fin.cases_succ, hchild, Option.isSome_some]
  simp only [nextValidPort, hv1, ↓reduceIte, nextValidOffset]
  have hadd : htAddMod ((0 : Fin 1).succ) 1 = (0 : Fin 2) := by decide
  rw [show (2 - 1 : Nat) = 1 from rfl]
  simp only [htFindFirstOffset, hadd, hv0, ↓reduceIte]

theorem lmtPhi_reversible_step_to_root {V : Type} (G : LMTGraph V 1)
    {u r : V} (hur : G.parent u = some r) (hr : G.parent r = none) :
    lmtPhi G (u, 0) = (r, (0 : Fin 1).succ) := by
  have hp0 : G.parentPort u = (0 : Fin 1) := Fin.ext (by omega)
  have hchild : G.childAt r 0 = some u := by
    have h := G.parent_matches_child u r hur
    rwa [hp0] at h
  simp only [lmtPhi, lmtAlpha, Fin.cases_zero, hur, hp0, lmtRho]
  refine Prod.ext rfl ?_
  have hv0 : lmtValidPort G r 0 = false := by simp [lmtValidPort, hr]
  have hv1 : lmtValidPort G r ((0 : Fin 1).succ) = true := by
    simp only [lmtValidPort, Fin.cases_succ, hchild, Option.isSome_some]
  simp only [nextValidPort, hv1, ↓reduceIte, nextValidOffset]
  have hadd1 : htAddMod ((0 : Fin 1).succ) 1 = (0 : Fin 2) := by decide
  have hadd2 : htAddMod ((0 : Fin 1).succ) 2 = ((0 : Fin 1).succ) := by decide
  rw [show (2 - 1 : Nat) = 1 from rfl]
  simp only [htFindFirstOffset, hadd1, hv0, Bool.false_eq_true, ↓reduceIte]
  exact hadd2

/-- Path-following theorem for `D_max = 1` reversible machines: if `u0 → u1 → ... → uT` is a
    directed path of length `T ≥ 1` with `u_0, ..., u_{T-1}` non-root and `u_T` a root
    (`G.parent u_T = none`), then `lmtPhi G` hits root dart `(u_T, 1)` at exact step `T` and
    is non-root at all steps `0 ≤ k < T`. -/
theorem lmt00_reversible_exact_hit_time {V : Type} (G : LMTGraph V 1)
    (path : Nat → V) (T : Nat) (hT : 0 < T)
    (hstep : ∀ k, k < T → G.parent (path k) = some (path (k + 1)))
    (hroot : G.parent (path T) = none) :
    htIter (lmtPhi G) T (path 0, 0) = (path T, (0 : Fin 1).succ) ∧
    ∀ k, k < T → (htIter (lmtPhi G) k (path 0, 0)).1 = path k ∧
      (G.parent (htIter (lmtPhi G) k (path 0, 0)).1).isSome = true := by
  have hprefix : ∀ k, k < T → htIter (lmtPhi G) k (path 0, 0) = (path k, 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        have hkT : k < T := by omega
        rw [htIter_succ, ih hkT]
        have hpk : G.parent (path k) = some (path (k + 1)) := hstep k hkT
        have hp1 : (G.parent (path (k + 1))).isSome = true := by
          rw [hstep (k + 1) hk]; rfl
        exact lmtPhi_reversible_step_nonroot G hpk hp1
  refine ⟨?_, fun k hk => ?_⟩
  · have hTm : T - 1 + 1 = T := by omega
    have hlast : G.parent (path (T - 1)) = some (path T) := by
      have h := hstep (T - 1) (by omega)
      rwa [hTm] at h
    calc htIter (lmtPhi G) T (path 0, 0)
        = htIter (lmtPhi G) (T - 1 + 1) (path 0, 0) := by rw [hTm]
      _ = lmtPhi G (htIter (lmtPhi G) (T - 1) (path 0, 0)) := htIter_succ _ _ _
      _ = lmtPhi G (path (T - 1), 0) := by rw [hprefix (T - 1) (by omega)]
      _ = (path T, (0 : Fin 1).succ) := lmtPhi_reversible_step_to_root G hlast hroot
  · rw [hprefix k hk]
    exact ⟨rfl, by rw [hstep k hk]; rfl⟩

end LMT00Reversibilization

/-! ### Part 2: Collision-Free Stall Bijection `S_x`, Truncated Bennett Probe `P_x`, & `RCLP ⊆ EQ_U CL` -/

section CollisionFreeStallAndBennettProbe

/-- **Lemma 1.2 (Collision-Free Stall Bijection `S_x`)**:
    Given any total bijection `phi : α → α`, root predicate `atRoot : α → Bool`, and cutoff
    `T_cut : Nat`, defines the 4-case collision-free stall permutation on `α × Fin (T_cut + 1)`:
    - `(d, c) ↦ (d, c + 1)` if `atRoot d ∧ c < T_cut`,
    - `(d, T_cut) ↦ (phi d, 0)` if `atRoot d ∧ c = T_cut`,
    - `(d, 0) ↦ (phi d, 0)` if `¬ atRoot d ∧ c = 0`,
    - `(d, c) ↦ (d, c)` if `¬ atRoot d ∧ c > 0`. -/
def stallStep {α : Type} (phi : α → α) (atRoot : α → Bool) (T_cut : Nat) :
    α × Fin (T_cut + 1) → α × Fin (T_cut + 1)
  | (d, c) =>
      if atRoot d then
        if h : c.val < T_cut then
          (d, ⟨c.val + 1, Nat.succ_lt_succ h⟩)
        else
          (phi d, ⟨0, Nat.zero_lt_succ T_cut⟩)
      else
        if c.val = 0 then
          (phi d, ⟨0, Nat.zero_lt_succ T_cut⟩)
        else
          (d, c)

/-- Explicit total inverse `S_x⁻¹` of `stallStep`. -/
def stallStepInv {α : Type} (phiInv : α → α) (atRoot : α → Bool) (T_cut : Nat) :
    α × Fin (T_cut + 1) → α × Fin (T_cut + 1)
  | (d', c') =>
      if h0 : c'.val = 0 then
        let d := phiInv d'
        if atRoot d then
          (d, ⟨T_cut, Nat.lt_succ_self T_cut⟩)
        else
          (d, ⟨0, Nat.zero_lt_succ T_cut⟩)
      else
        if atRoot d' then
          (d', ⟨c'.val - 1, by omega⟩)
        else
          (d', c')

/-- Exact left-inverse law `S_x⁻¹ (S_x (d, c)) = (d, c)` for ALL `(d, c)` and ALL `T_cut`. -/
theorem stallStep_left_inv {α : Type} (phi phiInv : α → α)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot : α → Bool) (T_cut : Nat) (s : α × Fin (T_cut + 1)) :
    stallStepInv phiInv atRoot T_cut (stallStep phi atRoot T_cut s) = s := by
  rcases s with ⟨d, c⟩
  unfold stallStep
  by_cases hr : atRoot d = true
  · simp only [hr, ↓reduceIte]
    by_cases hlt : c.val < T_cut
    · simp only [hlt, ↓reduceDIte, stallStepInv]
      have hne : c.val + 1 ≠ 0 := Nat.succ_ne_zero c.val
      simp only [hne, ↓reduceDIte, hr, ↓reduceIte]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · simp only [hlt, ↓reduceDIte, stallStepInv]
      simp only [hleft, hr, ↓reduceIte]
      have hce : c.val = T_cut := by omega
      exact Prod.ext rfl (Fin.ext hce.symm)
  · have hrf : atRoot d = false := Bool.eq_false_iff.mpr hr
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    by_cases hc0 : c.val = 0
    · simp only [hc0, ↓reduceIte, stallStepInv, ↓reduceDIte, hleft, hrf, Bool.false_eq_true]
      exact Prod.ext rfl (Fin.ext hc0.symm)
    · simp only [hc0, ↓reduceIte, stallStepInv, ↓reduceDIte, hrf, Bool.false_eq_true]

/-- Exact right-inverse law `S_x (S_x⁻¹ (d', c')) = (d', c')` for ALL `(d', c')` and ALL `T_cut`. -/
theorem stallStep_right_inv {α : Type} (phi phiInv : α → α)
    (hright : ∀ d, phi (phiInv d) = d)
    (atRoot : α → Bool) (T_cut : Nat) (s : α × Fin (T_cut + 1)) :
    stallStep phi atRoot T_cut (stallStepInv phiInv atRoot T_cut s) = s := by
  rcases s with ⟨d', c'⟩
  unfold stallStepInv
  by_cases hc0 : c'.val = 0
  · simp only [hc0, ↓reduceDIte]
    by_cases hr : atRoot (phiInv d') = true
    · simp only [hr, ↓reduceIte, stallStep, Nat.lt_irrefl, ↓reduceDIte, hright]
      exact Prod.ext rfl (Fin.ext hc0.symm)
    · have hrf : atRoot (phiInv d') = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, stallStep, hright]
      exact Prod.ext rfl (Fin.ext hc0.symm)
  · simp only [hc0, ↓reduceDIte]
    by_cases hr : atRoot d' = true
    · simp only [hr, ↓reduceIte, stallStep]
      have hlt : c'.val - 1 < T_cut := by omega
      simp only [hlt, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by simp only; omega))
    · have hrf : atRoot d' = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, stallStep, hc0]

theorem stallStep_bijective {α : Type} (phi phiInv : α → α)
    (hleft : ∀ d, phiInv (phi d) = d) (hright : ∀ d, phi (phiInv d) = d)
    (atRoot : α → Bool) (T_cut : Nat) :
    HTBijective (stallStep phi atRoot T_cut) := by
  refine ⟨fun s1 s2 h => ?_,
    fun s => ⟨stallStepInv phiInv atRoot T_cut s, stallStep_right_inv phi phiInv hright atRoot T_cut s⟩⟩
  have h1 := congrArg (stallStepInv phiInv atRoot T_cut) h
  rwa [stallStep_left_inv phi phiInv hleft, stallStep_left_inv phi phiInv hleft] at h1

/-- Before hitting any root, `S_x^k (d0, 0) = (phi^k d0, 0)`. -/
theorem stallStep_iter_before_root {α : Type} (phi : α → α) (atRoot : α → Bool) (T_cut : Nat)
    (d0 : α) :
    ∀ k : Nat, (∀ j, j < k → atRoot (htIter phi j d0) = false) →
      htIter (stallStep phi atRoot T_cut) k (d0, ⟨0, Nat.zero_lt_succ T_cut⟩) =
        (htIter phi k d0, ⟨0, Nat.zero_lt_succ T_cut⟩)
  | 0, _ => rfl
  | k + 1, hno => by
      rw [htIter_succ, stallStep_iter_before_root phi atRoot T_cut d0 k
        (fun j hj => hno j (Nat.lt_succ_of_lt hj))]
      have hkf : atRoot (htIter phi k d0) = false := hno k (Nat.lt_succ_self k)
      simp [stallStep, hkf, htIter_succ]

/-- Once at a root `r` with counter `0`, for every `m ≤ T_cut`, `S_x^m (r, 0) = (r, m)`. -/
theorem stallStep_iter_at_root {α : Type} (phi : α → α) (atRoot : α → Bool) (T_cut : Nat)
    {r : α} (hr : atRoot r = true) :
    ∀ (m : Nat) (hm : m ≤ T_cut),
      htIter (stallStep phi atRoot T_cut) m (r, ⟨0, Nat.zero_lt_succ T_cut⟩) =
        (r, ⟨m, Nat.lt_succ_of_le hm⟩)
  | 0, _ => rfl
  | m + 1, hm => by
      rw [htIter_succ, stallStep_iter_at_root phi atRoot T_cut hr m (Nat.le_of_succ_le hm)]
      have hmlt : m < T_cut := by omega
      simp [stallStep, hr, hmlt]

/-- Exact `T_cut`-step landing on fast branches (`t0 ≤ T_cut`): stalls at the first root
    `r_* = phi^{t0} d0` with counter `T_cut - t0`. -/
theorem stallStep_pow_Tcut_fast {α : Type} (phi : α → α) (atRoot : α → Bool) (T_cut : Nat)
    (d0 : α) {t0 : Nat} (ht0 : t0 ≤ T_cut)
    (h_hit : atRoot (htIter phi t0 d0) = true)
    (h_first : ∀ j, j < t0 → atRoot (htIter phi j d0) = false) :
    htIter (stallStep phi atRoot T_cut) T_cut (d0, ⟨0, Nat.zero_lt_succ T_cut⟩) =
      (htIter phi t0 d0, ⟨T_cut - t0, by omega⟩) := by
  have hsplit : t0 + (T_cut - t0) = T_cut := by omega
  calc htIter (stallStep phi atRoot T_cut) T_cut (d0, ⟨0, Nat.zero_lt_succ T_cut⟩)
      = htIter (stallStep phi atRoot T_cut) (t0 + (T_cut - t0)) (d0, ⟨0, Nat.zero_lt_succ T_cut⟩) := by
          rw [hsplit]
    _ = htIter (stallStep phi atRoot T_cut) (T_cut - t0)
          (htIter (stallStep phi atRoot T_cut) t0 (d0, ⟨0, Nat.zero_lt_succ T_cut⟩)) :=
          htIter_add _ _ _ _
    _ = htIter (stallStep phi atRoot T_cut) (T_cut - t0)
          (htIter phi t0 d0, ⟨0, Nat.zero_lt_succ T_cut⟩) := by
          rw [stallStep_iter_before_root phi atRoot T_cut d0 t0 h_first]
    _ = (htIter phi t0 d0, ⟨T_cut - t0, by omega⟩) :=
          stallStep_iter_at_root phi atRoot T_cut h_hit (T_cut - t0) (by omega)

/-- Exact `T_cut`-step landing on slow/unhalted branches (`∀ t ≤ T_cut, ¬ atRoot (phi^t d0)`):
    lands at `(phi^{T_cut} d0, 0)` with `atRoot = false`. -/
theorem stallStep_pow_Tcut_slow {α : Type} (phi : α → α) (atRoot : α → Bool) (T_cut : Nat)
    (d0 : α) (hslow : ∀ t, t ≤ T_cut → atRoot (htIter phi t d0) = false) :
    htIter (stallStep phi atRoot T_cut) T_cut (d0, ⟨0, Nat.zero_lt_succ T_cut⟩) =
      (htIter phi T_cut d0, ⟨0, Nat.zero_lt_succ T_cut⟩) ∧
    atRoot (htIter (stallStep phi atRoot T_cut) T_cut (d0, ⟨0, Nat.zero_lt_succ T_cut⟩)).1 = false := by
  have heq := stallStep_iter_before_root phi atRoot T_cut d0 T_cut
    (fun j hj => hslow j (Nat.le_of_lt hj))
  exact ⟨heq, by rw [heq]; exact hslow T_cut (Nat.le_refl T_cut)⟩

/-- Controlled readout gate `CCNOT_{atRoot, ans → hit}` on `Bool × (α × Fin (T_cut + 1))`. -/
def ccnotReadout {α : Type} {T_cut : Nat} (atRoot ans : α → Bool) :
    Bool × (α × Fin (T_cut + 1)) → Bool × (α × Fin (T_cut + 1))
  | (b, (d, c)) => (xor b (atRoot d && ans d), (d, c))

theorem ccnotReadout_involutive {α : Type} {T_cut : Nat} (atRoot ans : α → Bool)
    (x : Bool × (α × Fin (T_cut + 1))) :
    ccnotReadout atRoot ans (ccnotReadout atRoot ans x) = x := by
  rcases x with ⟨b, ⟨d, c⟩⟩
  simp only [ccnotReadout]
  refine Prod.ext ?_ rfl
  cases b <;> cases atRoot d <;> cases ans d <;> rfl

/-- **Truncated Bennett Probe `P_x`**:
    `P_x = (I_hit ⊗ U_{x, T_cut}†) · CCNOT_{atRoot, ans → hit} · (I_hit ⊗ U_{x, T_cut})`,
    where `U_{x, T_cut} = S_x^{T_cut}`. -/
def bennettProbe {α : Type} (phi phiInv : α → α) (atRoot ans : α → Bool) (T_cut : Nat) :
    Bool × (α × Fin (T_cut + 1)) → Bool × (α × Fin (T_cut + 1))
  | (b, s) =>
      let s1 := htIter (stallStep phi atRoot T_cut) T_cut s
      let (b2, s2) := ccnotReadout atRoot ans (b, s1)
      (b2, htIter (stallStepInv phiInv atRoot T_cut) T_cut s2)

/-- Exact diagonal simplification of `bennettProbe` for EVERY state `(b, s)` (including
    unhalted slow branches and dirty clean states): `s` is restored identically. -/
theorem bennettProbe_diagonal_all {α : Type} (phi phiInv : α → α)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : α → Bool) (T_cut : Nat) (b : Bool) (s : α × Fin (T_cut + 1)) :
    bennettProbe phi phiInv atRoot ans T_cut (b, s) =
      (xor b (let dMid := (htIter (stallStep phi atRoot T_cut) T_cut s).1
              atRoot dMid && ans dMid), s) := by
  simp only [bennettProbe, ccnotReadout]
  refine Prod.ext rfl ?_
  exact htIter_left_inv (stallStep phi atRoot T_cut) (stallStepInv phiInv atRoot T_cut)
    (stallStep_left_inv phi phiInv hleft atRoot T_cut) T_cut s

/-- `bennettProbe` is an exact involution (hence unitary and self-adjoint). -/
theorem bennettProbe_involutive {α : Type} (phi phiInv : α → α)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : α → Bool) (T_cut : Nat) (x : Bool × (α × Fin (T_cut + 1))) :
    bennettProbe phi phiInv atRoot ans T_cut
      (bennettProbe phi phiInv atRoot ans T_cut x) = x := by
  rcases x with ⟨b, s⟩
  rw [bennettProbe_diagonal_all phi phiInv hleft, bennettProbe_diagonal_all phi phiInv hleft]
  refine Prod.ext ?_ rfl
  cases b <;> cases (atRoot (htIter (stallStep phi atRoot T_cut) T_cut s).1 &&
    ans (htIter (stallStep phi atRoot T_cut) T_cut s).1) <;> rfl

/-- Prepared entangled probe state `|b0⟩_hit |0_clean⟩ |Ψ⟩_{CR}` over any ring `R`
    with explicit catalyst register `Fin C`, clean register `Clean`, and arbitrary reference
    Hilbert-space register `Fin Rdim`. -/
def initProbeEPR {Clean : Type} [DecidableEq Clean] {C T_cut Rdim : Nat} {R : Type} [Zero R]
    (b0 : Bool) (clean0 : Clean) (psiCR : Fin C → Fin Rdim → R) :
    (Bool × ((Clean × Fin C) × Fin (T_cut + 1))) × Fin Rdim → R
  | ((b, ((cl, tau), c)), r) =>
      if b = b0 ∧ cl = clean0 ∧ c.val = 0 then psiCR tau r else 0

/-- **Truncated Bennett Probe Exact EPR Action (`truncated_bennett_probe_exact_epr`)**:
    For ANY bijection `(phi, phiInv)` on `Clean × Fin C`, ANY cutoff `T_cut`, ANY bad-catalyst
    set `inBad : Fin C → Bool` characterizing `t(τ) > T_cut`, ANY Boolean output `f_x : Bool`
    consistent with `ans` on halted roots, ANY commutative ring `R`, and ANY entangled
    catalyst+reference state `|Ψ⟩_{CR}`, applying `(P_x ⊗ I_R)` to `|b0⟩_hit |0_clean⟩ |Ψ⟩_{CR}`
    acts diagonally as:
      `|b0⟩ |0_clean⟩ |τ⟩ |r⟩ ↦ |b0 ⊕ (f_x ∧ ¬inBad(τ))⟩ |0_clean⟩ |τ⟩ |r⟩`,
    restoring ALL clean ancillas AND restoring EVERY catalyst branch (including `τ ∈ B_x`)
    with zero phase error. -/
theorem truncated_bennett_probe_exact_epr
    {Clean : Type} [DecidableEq Clean] {C T_cut Rdim : Nat} {R : Type} [Zero R]
    (phi phiInv : Clean × Fin C → Clean × Fin C)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin C → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin C → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    (b0 : Bool) (psiCR : Fin C → Fin Rdim → R) :
    applyBijectionTensor (bennettProbe phi phiInv atRoot ans T_cut)
      (initProbeEPR b0 clean0 psiCR) =
    fun ((b, ((cl, tau), c)), r) =>
      if b = xor b0 (f_x && !(inBad tau)) ∧ cl = clean0 ∧ c.val = 0 then psiCR tau r else 0 := by
  funext ⟨⟨b, ⟨⟨cl, tau⟩, c⟩⟩, r⟩
  simp only [applyBijectionTensor, bennettProbe_diagonal_all phi phiInv hleft, initProbeEPR]
  by_cases hclean : cl = clean0 ∧ c.val = 0
  · rcases hclean with ⟨hcl, hc0⟩
    have hcz : c = ⟨0, Nat.zero_lt_succ T_cut⟩ := Fin.ext hc0
    rw [hcl, hcz]
    have hflag :
        (atRoot (htIter (stallStep phi atRoot T_cut) T_cut ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)).1 &&
          ans (htIter (stallStep phi atRoot T_cut) T_cut ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)).1) =
        (f_x && !(inBad tau)) := by
      cases hb : inBad tau with
      | false =>
          obtain ⟨t0, ht0, hhit, hans, hfirst⟩ := hfast tau hb
          rw [stallStep_pow_Tcut_fast phi atRoot T_cut (clean0, tau) ht0 hhit hfirst]
          simp [hhit, hans]
      | true =>
          have hs := stallStep_pow_Tcut_slow phi atRoot T_cut (clean0, tau) (hslow tau hb)
          rw [hs.2]
          simp
    rw [hflag]
    have hxor_iff : (xor b (f_x && !(inBad tau)) = b0) ↔ (b = xor b0 (f_x && !(inBad tau))) := by
      cases b <;> cases b0 <;> cases (f_x && !(inBad tau)) <;> decide
    by_cases hcond : b = xor b0 (f_x && !(inBad tau))
    · have hcond' : xor b (f_x && !(inBad tau)) = b0 := hxor_iff.mpr hcond
      rw [htIte_pos ⟨hcond', rfl, rfl⟩, htIte_pos ⟨hcond, rfl, rfl⟩]
    · have hcond' : xor b (f_x && !(inBad tau)) ≠ b0 := fun hc => hcond (hxor_iff.mp hc)
      rw [htIte_neg (fun h => hcond' h.1), htIte_neg (fun h => hcond h.1)]
  · rw [htIte_neg (fun h => hclean h.2), htIte_neg (fun h => hclean h.2)]

/-- **Theorem 1.1 (`variable_halting_rclp_in_equ_cl`, Unconditional Uniform `RCLP ⊆ EQ_U CL`)**:
    For ANY reversible catalytic machine (`D_max = 1`, `G : LMTGraph (Fin S × Fin C) 1`) whose
    execution from `(s0, τ)` halts in arbitrary `τ`-dependent time `1 ≤ T(τ) ≤ T_max` at a root
    configuration carrying output bit `f_x`, the `LMT00` Truncated Bennett Probe at cutoff
    `T_cut = T_max` acts on EVERY entangled catalyst+reference state `|Ψ⟩_{CR}` as:
      `(P_x ⊗ I_R) |0⟩_hit |0_clean⟩ |Ψ⟩_{CR} = |f_x⟩_hit |0_clean⟩ |Ψ⟩_{CR}`
    with exact `0` error. -/
theorem variable_halting_rclp_in_equ_cl
    {S C T_max Rdim : Nat} {R : Type} [Zero R]
    (G : LMTGraph (Fin S × Fin C) 1)
    (s0 : Fin S) (f_x : Bool)
    (ans : Fin S × Fin C → Bool)
    (T : Fin C → Nat)
    (path : Fin C → Nat → Fin S × Fin C)
    (hpath0 : ∀ tau, path tau 0 = (s0, tau))
    (hTpos : ∀ tau, 0 < T tau)
    (hTle : ∀ tau, T tau ≤ T_max)
    (hstep : ∀ tau k, k < T tau → G.parent (path tau k) = some (path tau (k + 1)))
    (hroot : ∀ tau, G.parent (path tau (T tau)) = none)
    (hans : ∀ tau, ans (path tau (T tau)) = f_x)
    (psiCR : Fin C → Fin Rdim → R) :
    let atRootDart : (Fin S × Fin 2) × Fin C → Bool :=
      fun ((s, _), tau) => (G.parent (s, tau)).isNone
    let ansDart : (Fin S × Fin 2) × Fin C → Bool :=
      fun ((s, _), tau) => ans (s, tau)
    let toDart : (Fin S × Fin 2) × Fin C → LMTDart (Fin S × Fin C) 1 :=
      fun ((s, p), tau) => ((s, tau), p)
    let fromDart : LMTDart (Fin S × Fin C) 1 → (Fin S × Fin 2) × Fin C :=
      fun ((s, tau), p) => ((s, p), tau)
    let phi : (Fin S × Fin 2) × Fin C → (Fin S × Fin 2) × Fin C :=
      fun x => fromDart (lmtPhi G (toDart x))
    let phiInv : (Fin S × Fin 2) × Fin C → (Fin S × Fin 2) × Fin C :=
      fun x => fromDart (lmtPhiInv G (toDart x))
    applyBijectionTensor (bennettProbe phi phiInv atRootDart ansDart T_max)
      (initProbeEPR (T_cut := T_max) false (s0, 0) psiCR) =
    initProbeEPR (T_cut := T_max) f_x (s0, 0) psiCR := by
  intro atRootDart ansDart toDart fromDart phi phiInv
  have htf : ∀ d, toDart (fromDart d) = d := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hft : ∀ x, fromDart (toDart x) = x := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hleft : ∀ x, phiInv (phi x) = x := by
    intro x
    simp only [phi, phiInv, htf, lmtPhi_left_inv, hft]
  have hiter_comm : ∀ k x, toDart (htIter phi k x) = htIter (lmtPhi G) k (toDart x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [htIter_succ, htIter_succ]
        simp only [phi, htf, ih]
  have hmain := truncated_bennett_probe_exact_epr (Clean := Fin S × Fin 2) (C := C)
    (T_cut := T_max) (Rdim := Rdim) (R := R)
    phi phiInv hleft atRootDart ansDart (s0, 0) f_x (fun _ => false)
    (by
      intro tau _
      have hex := lmt00_reversible_exact_hit_time G (path tau) (T tau) (hTpos tau)
        (hstep tau) (hroot tau)
      refine ⟨T tau, hTle tau, ?_, ?_, fun j hj => ?_⟩
      · have h1 := hiter_comm (T tau) ((s0, 0), tau)
        have hstart : toDart ((s0, 0), tau) = (path tau 0, 0) := by
          simp [toDart, hpath0]
        rw [hstart, hex.1] at h1
        have h2 : htIter phi (T tau) ((s0, 0), tau) = fromDart (path tau (T tau), (0 : Fin 1).succ) := by
          rw [← hft (htIter phi (T tau) ((s0, 0), tau)), h1]
        rw [h2]
        simp [fromDart, atRootDart, hroot tau]
      · have h1 := hiter_comm (T tau) ((s0, 0), tau)
        have hstart : toDart ((s0, 0), tau) = (path tau 0, 0) := by
          simp [toDart, hpath0]
        rw [hstart, hex.1] at h1
        have h2 : htIter phi (T tau) ((s0, 0), tau) = fromDart (path tau (T tau), (0 : Fin 1).succ) := by
          rw [← hft (htIter phi (T tau) ((s0, 0), tau)), h1]
        rw [h2]
        simp [fromDart, ansDart, hans tau]
      · have h1 := hiter_comm j ((s0, 0), tau)
        have hstart : toDart ((s0, 0), tau) = (path tau 0, 0) := by
          simp [toDart, hpath0]
        rw [hstart] at h1
        have h2 := (hex.2 j hj).2
        rw [← h1] at h2
        rcases hval : htIter phi j ((s0, 0), tau) with ⟨⟨sj, pj⟩, tauj⟩
        rw [hval] at h2
        simp only [toDart] at h2
        simp only [atRootDart]
        cases hgp : G.parent (sj, tauj) with
        | none => simp [hgp] at h2
        | some _ => rfl)
    (fun _ h => Bool.noConfusion h)
    false psiCR
  rw [hmain]
  funext ⟨⟨b, ⟨⟨cl, tau⟩, c⟩⟩, r⟩
  simp [initProbeEPR]

end CollisionFreeStallAndBennettProbe

/-! ### Part 3: Constructive Adelman Shift Cover, Symmetric Shift-Counter Unitary, & HSG Lift -/

section ShiftCounterAndHSG

/-- Explicit enumeration of all `(x, τ) ∈ Fin (2^n) × Fin (2^c)`. -/
def allInputCatPairs (n c : Nat) : List (Fin (2 ^ n) × Fin (2 ^ c)) :=
  (List.finRange (2 ^ n)).flatMap (fun x => (List.finRange (2 ^ c)).map (fun tau => (x, tau)))

theorem mem_allInputCatPairs (n c : Nat) (x : Fin (2 ^ n)) (tau : Fin (2 ^ c)) :
    (x, tau) ∈ allInputCatPairs n c := by
  simp only [allInputCatPairs, List.mem_flatMap, List.mem_map]
  exact ⟨x, List.mem_finRange x, tau, List.mem_finRange tau, rfl⟩

private theorem htList_length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, hk a, ih, List.length_cons, Nat.succ_mul]
      omega

theorem allInputCatPairs_length (n c : Nat) :
    (allInputCatPairs n c).length = 2 ^ (n + c) := by
  unfold allInputCatPairs
  rw [htList_length_flatMap_const _ _ (2 ^ c) (fun _ => by simp)]
  simp only [List.length_finRange, Nat.pow_add]

/-- Subset of currently uncovered `(x, τ)` pairs remaining bad after applying shift mask `r`. -/
def uncoveredAfter {n c : Nat} (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (r : Fin (2 ^ c)) (U : List (Fin (2 ^ n) × Fin (2 ^ c))) :
    List (Fin (2 ^ n) × Fin (2 ^ c)) :=
  U.filter (fun p => B p.1 (htFinXor p.2 r))

/-- Double-counting lemma: summing `|(uncoveredAfter B r U)|` over all `r ∈ Fin (2^c)` equals
    summing `|B(x)|` over all `(x, τ) ∈ U` (since `r ↦ τ ⊕ r` is a bijection on `Fin (2^c)`). -/
theorem sum_uncoveredAfter_le_half {n c : Nat}
    (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (hbal : ∀ x : Fin (2 ^ n), 2 * htCountFin (B x) ≤ 2 ^ c)
    (U : List (Fin (2 ^ n) × Fin (2 ^ c))) :
    2 * htFinSumNat (fun r : Fin (2 ^ c) => (uncoveredAfter B r U).length) ≤
      U.length * 2 ^ c := by
  induction U with
  | nil =>
      simp only [uncoveredAfter, List.filter_nil, List.length_nil, htFinSumNat_zero, Nat.mul_zero,
        Nat.zero_mul, Nat.le_refl]
  | cons p tl ih =>
      have hsplit : htFinSumNat (fun r : Fin (2 ^ c) => (uncoveredAfter B r (p :: tl)).length) =
          htCountFin (fun r : Fin (2 ^ c) => B p.1 (htFinXor p.2 r)) +
            htFinSumNat (fun r : Fin (2 ^ c) => (uncoveredAfter B r tl).length) := by
        unfold htCountFin
        rw [← htFinSumNat_add]
        apply htFinSumNat_congr
        intro r
        simp only [uncoveredAfter, List.filter_cons]
        by_cases hb : B p.1 (htFinXor p.2 r) = true <;> simp [hb, Nat.add_comm]
      have hinv : htCountFin (fun r : Fin (2 ^ c) => B p.1 (htFinXor p.2 r)) =
          htCountFin (B p.1) := by
        unfold htCountFin
        exact htFinSumNat_bijection (fun r => htFinXor p.2 r) (fun r => htFinXor p.2 r)
          (htFinXor_involutive_left p.2)
          (htFinXor_involutive_left p.2)
          (fun u => if B p.1 u then 1 else 0)
      rw [hsplit, hinv, Nat.mul_add, List.length_cons, Nat.succ_mul tl.length (2 ^ c),
        Nat.add_comm (tl.length * 2 ^ c)]
      exact Nat.add_le_add (hbal p.1) ih

/-- Constructive greedy halving step: pick the shift `r*` minimizing `|(uncoveredAfter B r U)|`. -/
def bestHalvingShift {n c : Nat} (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (U : List (Fin (2 ^ n) × Fin (2 ^ c))) : Fin (2 ^ c) :=
  htArgminFin (Nat.two_pow_pos c) (fun r : Fin (2 ^ c) => (uncoveredAfter B r U).length)

theorem bestHalvingShift_halves {n c : Nat}
    (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (hbal : ∀ x : Fin (2 ^ n), 2 * htCountFin (B x) ≤ 2 ^ c)
    (U : List (Fin (2 ^ n) × Fin (2 ^ c))) :
    2 * (uncoveredAfter B (bestHalvingShift B U) U).length ≤ U.length := by
  have havg := htMul_argmin_le_finSumNat (Nat.two_pow_pos c)
    (fun r : Fin (2 ^ c) => (uncoveredAfter B r U).length)
  have hsum := sum_uncoveredAfter_le_half B hbal U
  have h1 : 2 ^ c * (2 * (uncoveredAfter B (bestHalvingShift B U) U).length) ≤
      2 ^ c * U.length := by
    calc 2 ^ c * (2 * (uncoveredAfter B (bestHalvingShift B U) U).length)
        = 2 * (2 ^ c * (uncoveredAfter B (bestHalvingShift B U) U).length) := by ac_rfl
      _ ≤ 2 * htFinSumNat (fun r : Fin (2 ^ c) => (uncoveredAfter B r U).length) :=
            Nat.mul_le_mul_left 2 havg
      _ ≤ U.length * 2 ^ c := hsum
      _ = 2 ^ c * U.length := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos c)

/-- Iterated greedy shift-cover construction producing `k` explicit shifts and the remaining
    uncovered pairs. -/
def greedyShiftCover {n c : Nat} (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool) :
    Nat → List (Fin (2 ^ n) × Fin (2 ^ c)) →
      List (Fin (2 ^ c)) × List (Fin (2 ^ n) × Fin (2 ^ c))
  | 0, U => ([], U)
  | k + 1, U =>
      let r := bestHalvingShift B U
      let (rs, Ufin) := greedyShiftCover B k (uncoveredAfter B r U)
      (r :: rs, Ufin)

theorem greedyShiftCover_spec {n c : Nat}
    (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (hbal : ∀ x : Fin (2 ^ n), 2 * htCountFin (B x) ≤ 2 ^ c) :
    ∀ (k : Nat) (U : List (Fin (2 ^ n) × Fin (2 ^ c))),
      let res := greedyShiftCover B k U
      res.1.length = k ∧
      2 ^ k * res.2.length ≤ U.length ∧
      ∀ p ∈ U, p ∈ res.2 ∨ ∃ r ∈ res.1, B p.1 (htFinXor p.2 r) = false
  | 0, U => ⟨rfl, by simp [greedyShiftCover], fun p hp => Or.inl hp⟩
  | k + 1, U => by
      dsimp only [greedyShiftCover]
      have ih := greedyShiftCover_spec B hbal k (uncoveredAfter B (bestHalvingShift B U) U)
      dsimp only at ih
      have hhalf := bestHalvingShift_halves B hbal U
      refine ⟨by simp [ih.1], ?_, fun p hp => ?_⟩
      · calc 2 ^ (k + 1) * (greedyShiftCover B k (uncoveredAfter B (bestHalvingShift B U) U)).2.length
            = 2 * (2 ^ k * (greedyShiftCover B k (uncoveredAfter B (bestHalvingShift B U) U)).2.length) := by
                rw [Nat.pow_succ]; ac_rfl
          _ ≤ 2 * (uncoveredAfter B (bestHalvingShift B U) U).length :=
                Nat.mul_le_mul_left 2 ih.2.1
          _ ≤ U.length := hhalf
      · cases hb : B p.1 (htFinXor p.2 (bestHalvingShift B U)) with
        | false =>
            exact Or.inr ⟨bestHalvingShift B U, List.mem_cons_self, hb⟩
        | true =>
            have hmem : p ∈ uncoveredAfter B (bestHalvingShift B U) U := by
              simp [uncoveredAfter, hp, hb]
            rcases ih.2.2 p hmem with hrem | ⟨r, hr, hrf⟩
            · exact Or.inl hrem
            · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, hrf⟩

/-- **Constructive Adelman Shift Cover (`exists_shift_cover_constructive`)**:
    100% `Classical.choice`-free existence (explicitly constructed via greedy halving) of
    `M = n + c + 1` input-independent XOR shift masks `shifts : Fin (n + c + 1) → Fin (2^c)`
    covering EVERY `(x, τ) ∈ Fin (2^n) × Fin (2^c)` whenever every bad set obeys
    `2 * |B_x| ≤ 2^c`. -/
theorem exists_shift_cover_constructive (n c : Nat)
    (B : Fin (2 ^ n) → Fin (2 ^ c) → Bool)
    (hbal : ∀ x : Fin (2 ^ n), 2 * htCountFin (B x) ≤ 2 ^ c) :
    ∃ shifts : Fin (n + c + 1) → Fin (2 ^ c),
      ∀ (x : Fin (2 ^ n)) (tau : Fin (2 ^ c)),
        ∃ j : Fin (n + c + 1), B x (htFinXor tau (shifts j)) = false := by
  let res := greedyShiftCover B (n + c + 1) (allInputCatPairs n c)
  have hsp := greedyShiftCover_spec B hbal (n + c + 1) (allInputCatPairs n c)
  have hlen : res.1.length = n + c + 1 := hsp.1
  have hrem_zero : res.2.length = 0 := by
    have hle : 2 ^ (n + c + 1) * res.2.length ≤ 2 ^ (n + c) := by
      have h := hsp.2.1
      rwa [allInputCatPairs_length] at h
    have hpow : 2 ^ (n + c + 1) = 2 * 2 ^ (n + c) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ (n + c) := Nat.two_pow_pos (n + c)
    rw [hpow] at hle
    by_cases hz : res.2.length = 0
    · exact hz
    · have hge1 : 1 ≤ res.2.length := Nat.pos_of_ne_zero hz
      have hge2 : 2 * 2 ^ (n + c) ≤ 2 * 2 ^ (n + c) * res.2.length :=
        Nat.le_mul_of_pos_right _ hge1
      omega
  have hrem_nil : res.2 = [] := List.eq_nil_of_length_eq_zero hrem_zero
  refine ⟨fun j => res.1.get ⟨j.val, by omega⟩, fun x tau => ?_⟩
  rcases hsp.2.2 (x, tau) (mem_allInputCatPairs n c x tau) with hin | ⟨r, hr, hrf⟩
  · rw [hrem_nil] at hin; cases hin
  · obtain ⟨idx, rfl⟩ := List.get_of_mem hr
    refine ⟨⟨idx.val, by omega⟩, hrf⟩

/-- Modular increment `cnt ↦ (cnt + 1) mod (M + 1)` on `Fin (M + 1)`. -/
def modInc {M : Nat} (cnt : Fin (M + 1)) : Fin (M + 1) :=
  ⟨(cnt.val + 1) % (M + 1), Nat.mod_lt _ (Nat.zero_lt_succ M)⟩

/-- Modular decrement `cnt ↦ (cnt + M) mod (M + 1)` on `Fin (M + 1)`. -/
def modDec {M : Nat} (cnt : Fin (M + 1)) : Fin (M + 1) :=
  ⟨(cnt.val + M) % (M + 1), Nat.mod_lt _ (Nat.zero_lt_succ M)⟩

theorem modDec_modInc {M : Nat} (cnt : Fin (M + 1)) : modDec (modInc cnt) = cnt := by
  apply Fin.ext
  simp only [modDec, modInc, Nat.mod_add_mod]
  have hsum : cnt.val + 1 + M = cnt.val + (M + 1) := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt cnt.isLt]

theorem modInc_modDec {M : Nat} (cnt : Fin (M + 1)) : modInc (modDec cnt) = cnt := by
  apply Fin.ext
  simp only [modInc, modDec, Nat.mod_add_mod]
  have hsum : cnt.val + M + 1 = cnt.val + (M + 1) := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt cnt.isLt]

/-- Catalyst XOR shift involution `X(r)` on `(Clean × Fin (2^c)) × Fin (T_cut + 1)`. -/
def shiftCatState {Clean : Type} {c T_cut : Nat} (r : Fin (2 ^ c)) :
    (Clean × Fin (2 ^ c)) × Fin (T_cut + 1) → (Clean × Fin (2 ^ c)) × Fin (T_cut + 1)
  | ((cl, tau), k) => ((cl, htFinXor tau r), k)

theorem shiftCatState_involutive {Clean : Type} {c T_cut : Nat} (r : Fin (2 ^ c))
    (s : (Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) :
    shiftCatState r (shiftCatState r s) = s := by
  rcases s with ⟨⟨cl, tau⟩, k⟩
  simp [shiftCatState, htFinXor_involutive]

/-- Single forward shifted-probe increment step on `Fin (M + 1) × ((Clean × Fin (2^c)) × Fin (T_cut + 1))`:
    `X(r) · (I_cnt ⊗ U_{x, T_cut}†) · C-INC_{atRoot ∧ ans → cnt} · (I_cnt ⊗ U_{x, T_cut}) · X(r)`. -/
def shiftedProbeInc {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c)) :
    Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))
  | (cnt, s) =>
      let s1 := htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)
      let cnt2 := if atRoot s1.1 && ans s1.1 then modInc cnt else cnt
      let s2 := shiftCatState r (htIter (stallStepInv phiInv atRoot T_cut) T_cut s1)
      (cnt2, s2)

/-- Exact inverse step (decrementing `cnt` modulo `M + 1`). -/
def shiftedProbeDec {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c)) :
    Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))
  | (cnt, s) =>
      let s1 := htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)
      let cnt2 := if atRoot s1.1 && ans s1.1 then modDec cnt else cnt
      let s2 := shiftCatState r (htIter (stallStepInv phiInv atRoot T_cut) T_cut s1)
      (cnt2, s2)

theorem shiftedProbeInc_diagonal {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c))
    (cnt : Fin (M + 1)) (s : (Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) :
    shiftedProbeInc phi phiInv atRoot ans r (cnt, s) =
      (let dMid := (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1
       if atRoot dMid && ans dMid then modInc cnt else cnt, s) := by
  simp only [shiftedProbeInc]
  refine Prod.ext rfl ?_
  rw [htIter_left_inv (stallStep phi atRoot T_cut) (stallStepInv phiInv atRoot T_cut)
    (stallStep_left_inv phi phiInv hleft atRoot T_cut) T_cut (shiftCatState r s),
    shiftCatState_involutive]

theorem shiftedProbeDec_diagonal {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c))
    (cnt : Fin (M + 1)) (s : (Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) :
    shiftedProbeDec phi phiInv atRoot ans r (cnt, s) =
      (let dMid := (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1
       if atRoot dMid && ans dMid then modDec cnt else cnt, s) := by
  simp only [shiftedProbeDec]
  refine Prod.ext rfl ?_
  rw [htIter_left_inv (stallStep phi atRoot T_cut) (stallStepInv phiInv atRoot T_cut)
    (stallStep_left_inv phi phiInv hleft atRoot T_cut) T_cut (shiftCatState r s),
    shiftCatState_involutive]

theorem shiftedProbeInc_left_inv {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c))
    (x : Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))) :
    shiftedProbeDec phi phiInv atRoot ans r (shiftedProbeInc phi phiInv atRoot ans r x) = x := by
  rcases x with ⟨cnt, s⟩
  rw [shiftedProbeInc_diagonal phi phiInv hleft, shiftedProbeDec_diagonal phi phiInv hleft]
  refine Prod.ext ?_ rfl
  dsimp only
  cases (atRoot (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1 &&
    ans (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1)
  · rfl
  · exact modDec_modInc cnt

theorem shiftedProbeInc_right_inv {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (r : Fin (2 ^ c))
    (x : Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))) :
    shiftedProbeInc phi phiInv atRoot ans r (shiftedProbeDec phi phiInv atRoot ans r x) = x := by
  rcases x with ⟨cnt, s⟩
  rw [shiftedProbeDec_diagonal phi phiInv hleft, shiftedProbeInc_diagonal phi phiInv hleft]
  refine Prod.ext ?_ rfl
  dsimp only
  cases (atRoot (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1 &&
    ans (htIter (stallStep phi atRoot T_cut) T_cut (shiftCatState r s)).1)
  · rfl
  · exact modInc_modDec cnt

/-- Forward sweep `W_fwd` applying `shiftedProbeInc` across a list of shift masks. -/
def shiftSweepFwd {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) :
    List (Fin (2 ^ c)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))
  | [], x => x
  | r :: rs, x => shiftSweepFwd phi phiInv atRoot ans rs (shiftedProbeInc phi phiInv atRoot ans r x)

/-- Reverse sweep `W_fwd†` applying `shiftedProbeDec` in exact reverse order. -/
def shiftSweepInv {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) :
    List (Fin (2 ^ c)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)) →
      Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))
  | [], x => x
  | r :: rs, x => shiftedProbeDec phi phiInv atRoot ans r (shiftSweepInv phi phiInv atRoot ans rs x)

theorem shiftSweepFwd_left_inv {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) :
    ∀ (rs : List (Fin (2 ^ c))) (x : Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))),
      shiftSweepInv phi phiInv atRoot ans rs (shiftSweepFwd phi phiInv atRoot ans rs x) = x
  | [], _ => rfl
  | r :: rs, x => by
      simp only [shiftSweepFwd, shiftSweepInv]
      rw [shiftSweepFwd_left_inv phi phiInv hleft atRoot ans rs,
        shiftedProbeInc_left_inv phi phiInv hleft]

theorem shiftSweepFwd_right_inv {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) :
    ∀ (rs : List (Fin (2 ^ c))) (x : Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))),
      shiftSweepFwd phi phiInv atRoot ans rs (shiftSweepInv phi phiInv atRoot ans rs x) = x
  | [], _ => rfl
  | r :: rs, x => by
      simp only [shiftSweepFwd, shiftSweepInv]
      rw [shiftedProbeInc_right_inv phi phiInv hleft,
        shiftSweepFwd_right_inv phi phiInv hleft atRoot ans rs]

/-- Number of shifts `r ∈ rs` landing in the good set (`inBad (τ ⊕ r) = false`). -/
def countGoodShifts {c : Nat} (inBad : Fin (2 ^ c) → Bool) (tau : Fin (2 ^ c)) :
    List (Fin (2 ^ c)) → Nat
  | [] => 0
  | r :: rs => (if !(inBad (htFinXor tau r)) then 1 else 0) + countGoodShifts inBad tau rs

theorem countGoodShifts_le_length {c : Nat} (inBad : Fin (2 ^ c) → Bool) (tau : Fin (2 ^ c)) :
    ∀ rs : List (Fin (2 ^ c)), countGoodShifts inBad tau rs ≤ rs.length
  | [] => Nat.le_refl 0
  | r :: rs => by
      simp only [countGoodShifts, List.length_cons]
      have ih := countGoodShifts_le_length inBad tau rs
      cases inBad (htFinXor tau r) <;> simp <;> omega

theorem countGoodShifts_pos_of_exists {c : Nat} (inBad : Fin (2 ^ c) → Bool) (tau : Fin (2 ^ c)) :
    ∀ {rs : List (Fin (2 ^ c))}, (∃ r ∈ rs, inBad (htFinXor tau r) = false) →
      0 < countGoodShifts inBad tau rs
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | r :: rs, ⟨r0, hmem, hgood⟩ => by
      simp only [countGoodShifts]
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp [hgood]; omega
      · have ih := countGoodShifts_pos_of_exists inBad tau ⟨r0, htl, hgood⟩
        omega

/-- Exact modular counter accumulation under `shiftSweepFwd` on clean start state `(clean0, τ, 0)`. -/
theorem shiftSweepFwd_eval_clean {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin (2 ^ c) → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false) :
    ∀ (rs : List (Fin (2 ^ c))) (cnt : Fin (M + 1)) (tau : Fin (2 ^ c)),
      shiftSweepFwd phi phiInv atRoot ans rs
        (cnt, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) =
      (⟨(cnt.val + (if f_x then countGoodShifts inBad tau rs else 0)) % (M + 1),
          Nat.mod_lt _ (Nat.zero_lt_succ M)⟩,
        ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))
  | [], cnt, tau => by
      simp only [shiftSweepFwd, countGoodShifts]
      refine Prod.ext (Fin.ext ?_) rfl
      cases f_x <;> simp [Nat.mod_eq_of_lt cnt.isLt]
  | r :: rs, cnt, tau => by
      simp only [shiftSweepFwd]
      rw [shiftedProbeInc_diagonal phi phiInv hleft]
      dsimp only
      have hflag :
          (atRoot (htIter (stallStep phi atRoot T_cut) T_cut
            (shiftCatState r ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1 &&
            ans (htIter (stallStep phi atRoot T_cut) T_cut
            (shiftCatState r ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩))).1) =
          (f_x && !(inBad (htFinXor tau r))) := by
        simp only [shiftCatState]
        cases hb : inBad (htFinXor tau r) with
        | false =>
            obtain ⟨t0, ht0, hhit, hans, hfirst⟩ := hfast (htFinXor tau r) hb
            rw [stallStep_pow_Tcut_fast phi atRoot T_cut (clean0, htFinXor tau r) ht0 hhit hfirst]
            simp [hhit, hans]
        | true =>
            have hs := stallStep_pow_Tcut_slow phi atRoot T_cut (clean0, htFinXor tau r)
              (hslow (htFinXor tau r) hb)
            rw [hs.2]; simp
      rw [hflag]
      let cnt1 : Fin (M + 1) := if f_x && !(inBad (htFinXor tau r)) then modInc cnt else cnt
      have ih := shiftSweepFwd_eval_clean phi phiInv hleft atRoot ans clean0 f_x inBad hfast hslow
        rs cnt1 tau
      rw [ih]
      refine Prod.ext (Fin.ext ?_) rfl
      simp only [cnt1, countGoodShifts, modInc]
      cases f_x with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      | true =>
          simp only [Bool.true_and, ↓reduceIte]
          cases inBad (htFinXor tau r) with
          | false =>
              simp only [Bool.not_false, ↓reduceIte, Nat.mod_add_mod]
              congr 1; omega
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

/-- Readout CNOT flipping `out` iff `cnt ≠ 0`. -/
def readoutNonZeroCnt {S : Type} {M : Nat} :
    Bool × (Fin (M + 1) × S) → Bool × (Fin (M + 1) × S)
  | (out, (cnt, s)) => (xor out (decide (cnt.val ≠ 0)), (cnt, s))

/-- **Symmetric Shift-Counter Unitary (`shiftCounterUnitary`)**:
    `(I_out ⊗ W_fwd†) · CNOT_{[cnt ≠ 0] → out} · (I_out ⊗ W_fwd)`. -/
def shiftCounterUnitary {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (rs : List (Fin (2 ^ c))) :
    Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))) →
      Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))
  | (out, x) =>
      let x1 := shiftSweepFwd phi phiInv atRoot ans rs x
      let (out2, x2) := readoutNonZeroCnt (out, x1)
      (out2, shiftSweepInv phi phiInv atRoot ans rs x2)

theorem shiftCounterUnitary_diagonal_all {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (rs : List (Fin (2 ^ c)))
    (out : Bool) (x : Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1))) :
    shiftCounterUnitary phi phiInv atRoot ans rs (out, x) =
      (xor out (decide ((shiftSweepFwd phi phiInv atRoot ans rs x).1.val ≠ 0)), x) := by
  simp only [shiftCounterUnitary, readoutNonZeroCnt]
  refine Prod.ext rfl ?_
  exact shiftSweepFwd_left_inv phi phiInv hleft atRoot ans rs x

/-- `shiftCounterUnitary` is an exact involution (hence unitary and self-adjoint). -/
theorem shiftCounterUnitary_involutive {Clean : Type} {c T_cut M : Nat}
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool) (rs : List (Fin (2 ^ c)))
    (z : Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))) :
    shiftCounterUnitary phi phiInv atRoot ans rs
      (shiftCounterUnitary phi phiInv atRoot ans rs z) = z := by
  rcases z with ⟨out, x⟩
  rw [shiftCounterUnitary_diagonal_all phi phiInv hleft,
    shiftCounterUnitary_diagonal_all phi phiInv hleft]
  refine Prod.ext ?_ rfl
  cases out <;> cases decide ((shiftSweepFwd phi phiInv atRoot ans rs x).1.val ≠ 0) <;> rfl

/-- Initial entangled state `|out0⟩_out |0⟩_cnt |0_clean⟩ |Ψ⟩_{CR}` for the shift-counter circuit. -/
def initShiftCounterEPR {Clean : Type} [DecidableEq Clean] {c T_cut M Rdim : Nat}
    {R : Type} [Zero R] (out0 : Bool) (clean0 : Clean)
    (psiCR : Fin (2 ^ c) → Fin Rdim → R) :
    (Bool × (Fin (M + 1) × ((Clean × Fin (2 ^ c)) × Fin (T_cut + 1)))) × Fin Rdim → R
  | ((out, (cnt, ((cl, tau), k))), r) =>
      if out = out0 ∧ cnt.val = 0 ∧ cl = clean0 ∧ k.val = 0 then psiCR tau r else 0

/-- **Theorem 1.2 Core (`shift_counter_exact_epr_of_hitting`)**:
    Whenever `rs : List (Fin (2^c))` of length `≤ M` hits the good set (`inBad (τ ⊕ r) = false`)
    for EVERY catalyst `τ ∈ Fin (2^c)`, the Symmetric Shift-Counter Unitary restores ALL clean
    ancillas (`cnt = 0`, `cl = clean0`, `k = 0`) AND EVERY entangled catalyst+reference state
    `|Ψ⟩_{CR}` over ANY ring `R` with **exact `0` error**:
      `(W_sym ⊗ I_R) |out0⟩ |0_cnt⟩ |0_clean⟩ |Ψ⟩_{CR} = |out0 ⊕ f_x⟩ |0_cnt⟩ |0_clean⟩ |Ψ⟩_{CR}`. -/
theorem shift_counter_exact_epr_of_hitting
    {Clean : Type} [DecidableEq Clean] {c T_cut M Rdim : Nat} {R : Type} [Zero R]
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin (2 ^ c) → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    (rs : List (Fin (2 ^ c))) (hlen : rs.length ≤ M)
    (hhit : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, inBad (htFinXor tau r) = false)
    (out0 : Bool) (psiCR : Fin (2 ^ c) → Fin Rdim → R) :
    applyBijectionTensor (shiftCounterUnitary phi phiInv atRoot ans rs)
      (initShiftCounterEPR (M := M) (T_cut := T_cut) out0 clean0 psiCR) =
    initShiftCounterEPR (M := M) (T_cut := T_cut) (xor out0 f_x) clean0 psiCR := by
  funext ⟨⟨out, ⟨cnt, ⟨⟨cl, tau⟩, k⟩⟩⟩, r⟩
  simp only [applyBijectionTensor, shiftCounterUnitary_diagonal_all phi phiInv hleft,
    initShiftCounterEPR]
  by_cases hclean : cnt.val = 0 ∧ cl = clean0 ∧ k.val = 0
  · rcases hclean with ⟨hcnt0, hcl, hk0⟩
    have hcntz : cnt = ⟨0, Nat.zero_lt_succ M⟩ := Fin.ext hcnt0
    have hkz : k = ⟨0, Nat.zero_lt_succ T_cut⟩ := Fin.ext hk0
    rw [hcntz, hcl, hkz]
    rw [shiftSweepFwd_eval_clean phi phiInv hleft atRoot ans clean0 f_x inBad hfast hslow
      rs ⟨0, Nat.zero_lt_succ M⟩ tau]
    have hdec :
        decide (((0 + (if f_x then countGoodShifts inBad tau rs else 0)) % (M + 1)) ≠ 0) = f_x := by
      cases f_x with
      | false => simp
      | true =>
          have hpos : 0 < countGoodShifts inBad tau rs :=
            countGoodShifts_pos_of_exists inBad tau (hhit tau)
          have hle : countGoodShifts inBad tau rs ≤ M :=
            Nat.le_trans (countGoodShifts_le_length inBad tau rs) hlen
          have hlt : countGoodShifts inBad tau rs < M + 1 := Nat.lt_succ_of_le hle
          simp only [↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlt]
          have hne : countGoodShifts inBad tau rs ≠ 0 := Nat.ne_of_gt hpos
          simp [hne]
    rw [hdec]
    have hxor_iff : (xor out f_x = out0) ↔ (out = xor out0 f_x) := by
      cases out <;> cases out0 <;> cases f_x <;> decide
    by_cases hcond : out = xor out0 f_x
    · have hcond' : xor out f_x = out0 := hxor_iff.mpr hcond
      rw [htIte_pos ⟨hcond', rfl, rfl, rfl⟩, htIte_pos ⟨hcond, rfl, rfl, rfl⟩]
    · have hcond' : xor out f_x ≠ out0 := fun hc => hcond (hxor_iff.mp hc)
      rw [htIte_neg (fun h => hcond' h.1), htIte_neg (fun h => hcond h.1)]
  · rw [htIte_neg (fun h => hclean h.2), htIte_neg (fun h => hclean h.2)]

/-- **Theorem 1.2(1) (`cl_poly_in_equ_cl_poly`, Unconditional `CL/poly ⊆ EQ_U CL/poly`)**:
    For ANY family of catalytic machines indexed by `x ∈ Fin (2^n)` with clean space `S > 0`,
    catalytic space `c` (`2^c` tapes), and `LMT00` Euler-tour hitting times `tHit x τ` obeying
    `∑_τ tHit x τ ≤ 2 * (S * 2^c)` (proved in Part 1), setting cutoff `T_cut = 4 * S` yields
    `2 * |B_x| ≤ 2^c` for every `x`, and there exists a SINGLE input-independent advice list of
    `M = n + c + 1` shift masks such that for EVERY `x ∈ Fin (2^n)` and EVERY entangled
    `|Ψ⟩_{CR}`, the Symmetric Shift-Counter Unitary computes `f(x)` with exact `0` error. -/
theorem cl_poly_in_equ_cl_poly
    {Clean : Type} [DecidableEq Clean] {n c S Rdim : Nat} (hS : 0 < S) {R : Type} [Zero R]
    (phi phiInv : Fin (2 ^ n) → Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ x d, phiInv x (phi x d) = d)
    (atRoot ans : Fin (2 ^ n) → Clean × Fin (2 ^ c) → Bool)
    (clean0 : Clean) (f : Fin (2 ^ n) → Bool)
    (tHit : Fin (2 ^ n) → Fin (2 ^ c) → Nat)
    (hkac : ∀ x, htFinSumNat (tHit x) ≤ 2 * (S * 2 ^ c))
    (hhit : ∀ x tau, atRoot x (htIter (phi x) (tHit x tau) (clean0, tau)) = true ∧
      ans x (htIter (phi x) (tHit x tau) (clean0, tau)) = f x)
    (hfirst : ∀ x tau j, j < tHit x tau → atRoot x (htIter (phi x) j (clean0, tau)) = false) :
    ∃ shifts : Fin (n + c + 1) → Fin (2 ^ c),
      ∀ (x : Fin (2 ^ n)) (psiCR : Fin (2 ^ c) → Fin Rdim → R),
        let rs := (List.finRange (n + c + 1)).map shifts
        applyBijectionTensor (shiftCounterUnitary (T_cut := 4 * S) (M := n + c + 1)
          (phi x) (phiInv x) (atRoot x) (ans x) rs)
          (initShiftCounterEPR (M := n + c + 1) (T_cut := 4 * S) false clean0 psiCR) =
        initShiftCounterEPR (M := n + c + 1) (T_cut := 4 * S) (f x) clean0 psiCR := by
  let B : Fin (2 ^ n) → Fin (2 ^ c) → Bool := fun x tau => decide (4 * S < tHit x tau)
  have hbal : ∀ x, 2 * htCountFin (B x) ≤ 2 ^ c := by
    intro x
    have hle_cnt : htCountFin (B x) ≤ htCountFin (fun tau => decide (4 * S ≤ tHit x tau)) := by
      unfold htCountFin
      apply htFinSumNat_le
      intro tau
      by_cases h : 4 * S < tHit x tau
      · have hle : 4 * S ≤ tHit x tau := Nat.le_of_lt h
        simp [B, h, hle]
      · simp [B, h]
    have hm := htMarkov_count_le (tHit x) (2 * (S * 2 ^ c)) (4 * S) (hkac x)
    have h2S : 0 < 2 * S := by omega
    have hre : (2 * S) * (2 * htCountFin (B x)) ≤ (2 * S) * 2 ^ c := by
      calc (2 * S) * (2 * htCountFin (B x))
          = (2 * 2) * S * htCountFin (B x) := by ac_rfl
        _ = (4 * S) * htCountFin (B x) := rfl
        _ ≤ (4 * S) * htCountFin (fun tau => decide (4 * S ≤ tHit x tau)) :=
            Nat.mul_le_mul_left (4 * S) hle_cnt
        _ ≤ 2 * (S * 2 ^ c) := hm
        _ = (2 * S) * 2 ^ c := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hre h2S
  obtain ⟨shifts, hcov⟩ := exists_shift_cover_constructive n c B hbal
  refine ⟨shifts, fun x psiCR => ?_⟩
  dsimp only
  let rs := (List.finRange (n + c + 1)).map shifts
  have hlen : rs.length ≤ n + c + 1 := by simp [rs]
  have hhit_rs : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, B x (htFinXor tau r) = false := by
    intro tau
    obtain ⟨j, hj⟩ := hcov x tau
    exact ⟨shifts j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hj⟩
  have hfast : ∀ tau, B x tau = false →
      ∃ t0, t0 ≤ 4 * S ∧
        atRoot x (htIter (phi x) t0 (clean0, tau)) = true ∧
        ans x (htIter (phi x) t0 (clean0, tau)) = f x ∧
        ∀ j, j < t0 → atRoot x (htIter (phi x) j (clean0, tau)) = false := by
    intro tau hbf
    have hle : tHit x tau ≤ 4 * S := by
      simp only [B, decide_eq_false_iff_not] at hbf
      omega
    exact ⟨tHit x tau, hle, (hhit x tau).1, (hhit x tau).2, hfirst x tau⟩
  have hslow : ∀ tau, B x tau = true →
      ∀ t, t ≤ 4 * S → atRoot x (htIter (phi x) t (clean0, tau)) = false := by
    intro tau hbt t ht
    have hlt : 4 * S < tHit x tau := of_decide_eq_true hbt
    exact hfirst x tau t (by omega)
  have hmain := shift_counter_exact_epr_of_hitting (T_cut := 4 * S) (M := n + c + 1)
    (phi x) (phiInv x) (hleft x) (atRoot x) (ans x) clean0 (f x) (B x)
    hfast hslow rs hlen hhit_rs false psiCR
  simpa using hmain

/-- A `(1/4)`-hitting set generator `G : Fin M → Fin (2^c)` against a class `admissible` of
    Boolean distinguishers `D : Fin (2^c) → Bool` (e.g., `SIZE(poly)` circuits computed in
    `SPACE[O(log n)]` from `DSPACE(O(n)) ⊈ SIZE(2^{εn})` via STV01/NW94, vs. `P`-computable
    from `E ⊈ SIZE(2^{εn})`). -/
structure QuarterHSG (c M : Nat) (admissible : (Fin (2 ^ c) → Bool) → Prop) where
  gen : Fin M → Fin (2 ^ c)
  hits : ∀ D : Fin (2 ^ c) → Bool,
    admissible D →
    3 * 2 ^ c ≤ 4 * htCountFin D →
    ∃ j : Fin M, D (gen j) = true

/-- **Theorem 1.2(2) (`hsg_derandomizes_cl_to_equ_cl`)**:
    Given ANY `(1/4)`-HSG `H : QuarterHSG c M admissible` (in particular, a `SPACE[O(log n)]`-
    uniform HSG under `DSPACE(O(n)) ⊈ SIZE(2^{εn})`), for every catalytic machine whose `LMT00`
    hitting times satisfy `∑_τ tHit(τ) ≤ 2 * (S * 2^c)` and whose shifted good-catalyst
    distinguishers `D_τ(r) := ¬(8*S < tHit(τ ⊕ r))` belong to `admissible`, the Symmetric
    Shift-Counter Unitary with shifts `[H.gen 0, ..., H.gen (M - 1)]` at cutoff `T_cut = 8 * S`
    computes `f_x` with exact `0` error on EVERY entangled catalyst+reference state `|Ψ⟩_{CR}`. -/
theorem hsg_derandomizes_cl_to_equ_cl
    {Clean : Type} [DecidableEq Clean] {c S M Rdim : Nat} (hS : 0 < S) {R : Type} [Zero R]
    (admissible : (Fin (2 ^ c) → Bool) → Prop)
    (H : QuarterHSG c M admissible)
    (phi phiInv : Clean × Fin (2 ^ c) → Clean × Fin (2 ^ c))
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin (2 ^ c) → Bool)
    (clean0 : Clean) (f_x : Bool)
    (tHit : Fin (2 ^ c) → Nat)
    (hkac : htFinSumNat tHit ≤ 2 * (S * 2 ^ c))
    (hhit : ∀ tau, atRoot (htIter phi (tHit tau) (clean0, tau)) = true ∧
      ans (htIter phi (tHit tau) (clean0, tau)) = f_x)
    (hfirst : ∀ tau j, j < tHit tau → atRoot (htIter phi j (clean0, tau)) = false)
    (hadm : ∀ tau : Fin (2 ^ c),
      admissible (fun r : Fin (2 ^ c) => !(decide (8 * S < tHit (htFinXor tau r)))))
    (psiCR : Fin (2 ^ c) → Fin Rdim → R) :
    let rs := (List.finRange M).map H.gen
    applyBijectionTensor (shiftCounterUnitary (T_cut := 8 * S) (M := M) phi phiInv atRoot ans rs)
      (initShiftCounterEPR (M := M) (T_cut := 8 * S) false clean0 psiCR) =
    initShiftCounterEPR (M := M) (T_cut := 8 * S) f_x clean0 psiCR := by
  dsimp only
  let inBad : Fin (2 ^ c) → Bool := fun tau => decide (8 * S < tHit tau)
  have hbad_quarter : 4 * htCountFin inBad ≤ 2 ^ c := by
    have hle_cnt : htCountFin inBad ≤ htCountFin (fun tau => decide (8 * S ≤ tHit tau)) := by
      unfold htCountFin
      apply htFinSumNat_le
      intro tau
      by_cases h : 8 * S < tHit tau
      · have hle : 8 * S ≤ tHit tau := Nat.le_of_lt h
        simp [inBad, h, hle]
      · simp [inBad, h]
    have hm := htMarkov_count_le tHit (2 * (S * 2 ^ c)) (8 * S) hkac
    have h2S : 0 < 2 * S := by omega
    have hre : (2 * S) * (4 * htCountFin inBad) ≤ (2 * S) * 2 ^ c := by
      calc (2 * S) * (4 * htCountFin inBad)
          = (2 * 4) * S * htCountFin inBad := by ac_rfl
        _ = (8 * S) * htCountFin inBad := rfl
        _ ≤ (8 * S) * htCountFin (fun tau => decide (8 * S ≤ tHit tau)) :=
            Nat.mul_le_mul_left (8 * S) hle_cnt
        _ ≤ 2 * (S * 2 ^ c) := hm
        _ = (2 * S) * 2 ^ c := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hre h2S
  let rs := (List.finRange M).map H.gen
  have hlen : rs.length ≤ M := by simp [rs]
  have hhit_rs : ∀ tau : Fin (2 ^ c), ∃ r ∈ rs, inBad (htFinXor tau r) = false := by
    intro tau
    let D : Fin (2 ^ c) → Bool := fun r => !(inBad (htFinXor tau r))
    have hD_add : htCountFin D + htCountFin (fun r => inBad (htFinXor tau r)) = 2 ^ c := by
      unfold htCountFin
      rw [← htFinSumNat_add]
      calc htFinSumNat (fun r : Fin (2 ^ c) =>
              (if D r then 1 else 0) + (if inBad (htFinXor tau r) then 1 else 0))
          = htFinSumNat (fun _ : Fin (2 ^ c) => 1) := by
              apply htFinSumNat_congr
              intro r
              simp only [D]
              by_cases hb : inBad (htFinXor tau r) = true <;> simp [hb]
        _ = 2 ^ c * 1 := htFinSumNat_const (2 ^ c) 1
        _ = 2 ^ c := Nat.mul_one _
    have hD_shift : htCountFin (fun r => inBad (htFinXor tau r)) = htCountFin inBad := by
      unfold htCountFin
      exact htFinSumNat_bijection (fun r => htFinXor tau r) (fun r => htFinXor tau r)
        (htFinXor_involutive_left tau)
        (htFinXor_involutive_left tau)
        (fun u => if inBad u then 1 else 0)
    have hD_large : 3 * 2 ^ c ≤ 4 * htCountFin D := by
      rw [hD_shift] at hD_add
      omega
    obtain ⟨j, hj⟩ := H.hits D (hadm tau) hD_large
    refine ⟨H.gen j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    simp only [D, Bool.not_eq_true'] at hj
    exact hj
  have hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ 8 * S ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false := by
    intro tau hbf
    have hle : tHit tau ≤ 8 * S := by
      simp only [inBad, decide_eq_false_iff_not] at hbf
      omega
    exact ⟨tHit tau, hle, (hhit tau).1, (hhit tau).2, hfirst tau⟩
  have hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ 8 * S → atRoot (htIter phi t (clean0, tau)) = false := by
    intro tau hbt t ht
    have hlt : 8 * S < tHit tau := of_decide_eq_true hbt
    exact hfirst tau t (by omega)
  have hmain := shift_counter_exact_epr_of_hitting (T_cut := 8 * S) (M := M)
    phi phiInv hleft atRoot ans clean0 f_x inBad hfast hslow rs hlen hhit_rs false psiCR
  simpa using hmain

end ShiftCounterAndHSG

/-! ### Part 4A: Exact Bipartite-Matching Falling-Factorial Polynomial Method (`CL^O ⊈ EQP^O ⟹ CL^O ⊈ QCL^O`) -/

section FallingFactorialOracleSeparation

/-- Factorial `htFact n` (`1 * 2 * ... * n`) in `Nat` (zero external dependencies). -/
def htFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * htFact n

theorem htFact_pos : ∀ n : Nat, 0 < htFact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (htFact_pos n)

/-- Binomial coefficient `C(n, k)` in `Nat`. -/
def htChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => htChoose n k + htChoose n (k + 1)

theorem htChoose_zero_right (n : Nat) : htChoose n 0 = 1 := by cases n <;> rfl

theorem htChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → htChoose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      simp only [htChoose]
      rw [htChoose_eq_zero_of_lt (by omega : n < k),
        htChoose_eq_zero_of_lt (by omega : n < k + 1)]

/-- Falling factorial `n^{\underline{r}} = n (n - 1) ⋯ (n - r + 1)` in `Nat`. -/
def fallingNat (n : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => fallingNat n r * (n - r)

theorem fallingNat_zero (n : Nat) : fallingNat n 0 = 1 := rfl

theorem fallingNat_succ_right (n r : Nat) :
    fallingNat n (r + 1) = fallingNat n r * (n - r) := rfl

theorem fallingNat_succ_succ (n : Nat) :
    ∀ r : Nat, fallingNat (n + 1) (r + 1) = (n + 1) * fallingNat n r
  | 0 => by simp [fallingNat]
  | r + 1 => by
      rw [fallingNat_succ_right, fallingNat_succ_succ n r, fallingNat_succ_right, Nat.mul_assoc]
      congr 2
      omega

theorem fallingNat_eq_zero_of_lt {n : Nat} : ∀ {r : Nat}, n < r → fallingNat n r = 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | r + 1, h => by
      rw [fallingNat_succ_right]
      by_cases hlt : n < r
      · rw [fallingNat_eq_zero_of_lt hlt, Nat.zero_mul]
      · have heq : n = r := by omega
        subst heq
        simp

theorem fallingNat_add (n a : Nat) :
    ∀ b : Nat, fallingNat n (a + b) = fallingNat n a * fallingNat (n - a) b
  | 0 => by simp [fallingNat]
  | b + 1 => by
      rw [← Nat.add_assoc, fallingNat_succ_right, fallingNat_add n a b,
        fallingNat_succ_right, Nat.mul_assoc]
      congr 2
      omega

theorem fallingNat_self (n : Nat) : fallingNat n n = htFact n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fallingNat_succ_succ, ih]; rfl

theorem htChoose_mul_fact : ∀ (n k : Nat), htChoose n k * htFact k = fallingNat n k
  | n, 0 => by simp [htChoose_zero_right, htFact, fallingNat]
  | 0, k + 1 => by
      simp only [htChoose, Nat.zero_mul]
      exact (fallingNat_eq_zero_of_lt (Nat.zero_lt_succ k)).symm
  | n + 1, k + 1 => by
      simp only [htChoose, htFact]
      have h1 : htChoose n k * ((k + 1) * htFact k) = (k + 1) * fallingNat n k := by
        calc htChoose n k * ((k + 1) * htFact k)
            = (k + 1) * (htChoose n k * htFact k) := by ac_rfl
          _ = (k + 1) * fallingNat n k := by rw [htChoose_mul_fact n k]
      have h2 : htChoose n (k + 1) * ((k + 1) * htFact k) = fallingNat n (k + 1) :=
        htChoose_mul_fact n (k + 1)
      rw [Nat.add_mul, h1, h2, fallingNat_succ_right, fallingNat_succ_succ]
      by_cases hk : k ≤ n
      · calc (k + 1) * fallingNat n k + fallingNat n k * (n - k)
            = (k + 1) * fallingNat n k + (n - k) * fallingNat n k := by rw [Nat.mul_comm (fallingNat n k)]
          _ = ((k + 1) + (n - k)) * fallingNat n k := (Nat.add_mul _ _ _).symm
          _ = (n + 1) * fallingNat n k := by congr 1; omega
      · have hzero : fallingNat n k = 0 := fallingNat_eq_zero_of_lt (by omega)
        rw [hzero]
        simp

/-- Falling factorial `x^{\underline{r}} = x(x-1)⋯(x-r+1)` in any commutative ring `R`. -/
def fallingRing {R : Type} [CommRingOps R] (x : R) : Nat → R
  | 0 => 1
  | r + 1 => fallingRing x r * (x - CommRingOps.natCast r)

private theorem htNatCast_sub {R : Type} [CommRingOps R] {a b : Nat} (h : b ≤ a) :
    (CommRingOps.natCast a : R) - CommRingOps.natCast b = CommRingOps.natCast (a - b) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  subst hd
  rw [Nat.add_sub_cancel_left, CommRingOps.natCast_add, CommRingOps.add_comm,
    CommRingOps.add_sub_cancel]

theorem fallingRing_natCast {R : Type} [CommRingOps R] (n : Nat) :
    ∀ r : Nat, fallingRing (CommRingOps.natCast n : R) r = CommRingOps.natCast (fallingNat n r)
  | 0 => by simp [fallingRing, fallingNat, CommRingOps.natCast_one]
  | r + 1 => by
      rw [fallingRing, fallingRing_natCast n r, fallingNat_succ_right, CommRingOps.natCast_mul]
      by_cases hr : r ≤ n
      · rw [htNatCast_sub hr]
      · have hlt : n < r := by omega
        have hzero : fallingNat n r = 0 := fallingNat_eq_zero_of_lt hlt
        rw [hzero, CommRingOps.natCast_zero, CommRingOps.zero_mul, CommRingOps.zero_mul]

theorem fallingRing_zero_of_pos {R : Type} [CommRingOps R] :
    ∀ {r : Nat}, 0 < r → fallingRing (0 : R) r = 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
      simp only [fallingRing, CommRingOps.natCast_zero, CommRingOps.sub_zero, CommRingOps.mul_zero]
  | r + 2, _ => by
      rw [fallingRing, fallingRing_zero_of_pos (Nat.zero_lt_succ r), CommRingOps.zero_mul]

/-- Exact count of size-`k` partial matchings between an `N0`-element set `U` and an
    `M`-element set `S`: `C(N0, k) * C(M, k) * htFact k = C(N0, k) * M^{\underline{k}}`. -/
def numMatchings (N0 M k : Nat) : Nat :=
  htChoose N0 k * fallingNat M k

/-- Exact count of size-`k` partial matchings satisfying a non-contradictory `(a, b, c)`-monomial
    (`a` forced pairs, `b` forbidden `U`-vertices, `c` forbidden `S`-vertices). -/
def monomialMatchingCount (N0 M a b c k : Nat) : Nat :=
  if a ≤ k then numMatchings (N0 - a - b) (M - a - c) (k - a) else 0

/-- **Lemma 1.3 Combinatorial Core (`matching_monomial_falling_factorial_identity`)**:
    For ALL `N0, M, a, b, c, k : Nat` with `a + b ≤ N0`, `a + c ≤ M`, `k ≤ N0`, `k ≤ M`,
    the exact monomial matching count obeys the universal cross-multiplied falling-factorial
    identity (no fractions needed, and automatically vanishing for `k < a`, `k > N0 - b`, or
    `k > M - c`):
      `monomialMatchingCount N0 M a b c k * (N0^{\underline{a+b}} * M^{\underline{a+c}})
        = numMatchings N0 M k * (k^{\underline{a}} * (N0 - k)^{\underline{b}} * (M - k)^{\underline{c}})`. -/
theorem matching_monomial_falling_factorial_identity
    (N0 M a b c k : Nat) :
    monomialMatchingCount N0 M a b c k * (fallingNat N0 (a + b) * fallingNat M (a + c)) =
      numMatchings N0 M k * (fallingNat k a * fallingNat (N0 - k) b * fallingNat (M - k) c) := by
  unfold monomialMatchingCount numMatchings
  by_cases hak : a ≤ k
  · rw [htIte_pos hak]
    have hfact_pos : 0 < htFact (k - a) := htFact_pos (k - a)
    apply Nat.eq_of_mul_eq_mul_right hfact_pos
    -- Collapse `fallingNat N0 (a + b) * fallingNat (N0 - a - b) (k - a) = fallingNat N0 k * fallingNat (N0 - k) b`
    have hN : fallingNat N0 (a + b) * fallingNat (N0 - a - b) (k - a) =
        fallingNat N0 k * fallingNat (N0 - k) b := by
      have hsub1 : N0 - a - b = N0 - (a + b) := by omega
      have hadd1 : a + b + (k - a) = k + b := by omega
      rw [hsub1, ← fallingNat_add N0 (a + b) (k - a), hadd1, fallingNat_add N0 k b]
    -- Collapse `fallingNat M (a + c) * fallingNat (M - a - c) (k - a) = fallingNat M k * fallingNat (M - k) c`
    have hM : fallingNat M (a + c) * fallingNat (M - a - c) (k - a) =
        fallingNat M k * fallingNat (M - k) c := by
      have hsub2 : M - a - c = M - (a + c) := by omega
      have hadd2 : a + c + (k - a) = k + c := by omega
      rw [hsub2, ← fallingNat_add M (a + c) (k - a), hadd2, fallingNat_add M k c]
    -- Collapse `fallingNat k a * htFact (k - a) = htFact k`
    have hK : fallingNat k a * htFact (k - a) = htFact k := by
      rw [← fallingNat_self (k - a), ← fallingNat_add k a (k - a)]
      have hsum : a + (k - a) = k := by omega
      rw [hsum, fallingNat_self]
    calc htChoose (N0 - a - b) (k - a) * fallingNat (M - a - c) (k - a) *
            (fallingNat N0 (a + b) * fallingNat M (a + c)) * htFact (k - a)
        = (fallingNat N0 (a + b) * (htChoose (N0 - a - b) (k - a) * htFact (k - a))) *
            (fallingNat M (a + c) * fallingNat (M - a - c) (k - a)) := by ac_rfl
      _ = (fallingNat N0 (a + b) * fallingNat (N0 - a - b) (k - a)) *
            (fallingNat M (a + c) * fallingNat (M - a - c) (k - a)) := by
            rw [htChoose_mul_fact]
      _ = (fallingNat N0 k * fallingNat (N0 - k) b) *
            (fallingNat M k * fallingNat (M - k) c) := by rw [hN, hM]
      _ = ((htChoose N0 k * htFact k) * fallingNat (N0 - k) b) *
            (fallingNat M k * fallingNat (M - k) c) := by rw [htChoose_mul_fact]
      _ = ((htChoose N0 k * (fallingNat k a * htFact (k - a))) * fallingNat (N0 - k) b) *
            (fallingNat M k * fallingNat (M - k) c) := by rw [hK]
      _ = htChoose N0 k * fallingNat M k *
            (fallingNat k a * fallingNat (N0 - k) b * fallingNat (M - k) c) * htFact (k - a) := by
            ac_rfl
  · rw [htIte_neg hak, Nat.zero_mul]
    have hlt : k < a := by omega
    rw [fallingNat_eq_zero_of_lt hlt, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero]

/-- Ring-cast version of `matching_monomial_falling_factorial_identity` over ANY `[CommRingOps R]`. -/
theorem matching_monomial_falling_factorial_ring {R : Type} [CommRingOps R]
    (N0 M a b c k : Nat)
    (hkN : k ≤ N0) (hkM : k ≤ M) :
    (CommRingOps.natCast (monomialMatchingCount N0 M a b c k) : R) *
        (fallingRing (CommRingOps.natCast N0) (a + b) * fallingRing (CommRingOps.natCast M) (a + c)) =
      (CommRingOps.natCast (numMatchings N0 M k) : R) *
        (fallingRing (CommRingOps.natCast k) a *
          fallingRing (CommRingOps.natCast N0 - CommRingOps.natCast k) b *
          fallingRing (CommRingOps.natCast M - CommRingOps.natCast k) c) := by
  rw [htNatCast_sub hkN, htNatCast_sub hkM, fallingRing_natCast, fallingRing_natCast,
    fallingRing_natCast, fallingRing_natCast, fallingRing_natCast,
    ← CommRingOps.natCast_mul, ← CommRingOps.natCast_mul,
    ← CommRingOps.natCast_mul, ← CommRingOps.natCast_mul, ← CommRingOps.natCast_mul]
  exact congrArg (CommRingOps.natCast (R := R))
    (matching_monomial_falling_factorial_identity N0 M a b c k)

/-! #### Explicit Enumeration & Counting of Size-`k` Bipartite Matchings -/

/-- A concrete partial matching between `Fin N0` and `Fin M` is a map `Fin N0 → Option (Fin M)`
    injective on `some` values, with exact cardinality `k`. -/
def IsValidMatching {N0 M : Nat} (k : Nat) (m : Fin N0 → Option (Fin M)) : Prop :=
  (∀ u1 u2 s, m u1 = some s → m u2 = some s → u1 = u2) ∧
  htCountFin (fun u => (m u).isSome) = k

/-- Lift a matching on `Fin N0 → Option (Fin M)` to `Fin (N0 + 1)` leaving `Fin.last N0` unmatched. -/
def extendMatchNone {N0 M : Nat} (m : Fin N0 → Option (Fin M)) :
    Fin (N0 + 1) → Option (Fin M) :=
  htSnoc none m

/-- Lift a matching on `Fin N0 → Option (Fin M)` to `Fin (N0 + 1) → Option (Fin (M + 1))`
    matching `Fin.last N0 ↦ some s0` and shifting codomain values via `htSuccAbove s0`. -/
def extendMatchSome {N0 M : Nat} (s0 : Fin (M + 1)) (m : Fin N0 → Option (Fin M)) :
    Fin (N0 + 1) → Option (Fin (M + 1)) :=
  htSnoc (some s0) (fun i => (m i).map (htSuccAbove s0))

/-- Constructive list enumerating ALL size-`k` partial matchings between `Fin N0` and `Fin M`. -/
def allMatchings : (N0 M k : Nat) → List (Fin N0 → Option (Fin M))
  | 0, _, 0 => [fun i => Fin.elim0 i]
  | 0, _, _ + 1 => []
  | _ + 1, _, 0 => [fun _ => none]
  | _ + 1, 0, _ + 1 => []
  | N0 + 1, M + 1, k + 1 =>
      (allMatchings N0 (M + 1) (k + 1)).map extendMatchNone ++
      (List.finRange (M + 1)).flatMap (fun s0 =>
        (allMatchings N0 M k).map (extendMatchSome s0))

theorem allMatchings_length : ∀ (N0 M k : Nat),
    (allMatchings N0 M k).length = numMatchings N0 M k
  | 0, _, 0 => by simp [allMatchings, numMatchings, htChoose, fallingNat]
  | 0, _, _ + 1 => by simp [allMatchings, numMatchings, htChoose]
  | _ + 1, _, 0 => by simp [allMatchings, numMatchings, htChoose, fallingNat]
  | _ + 1, 0, k + 1 => by
      simp only [allMatchings, List.length_nil, numMatchings]
      rw [fallingNat_eq_zero_of_lt (Nat.zero_lt_succ k), Nat.mul_zero]
  | N0 + 1, M + 1, k + 1 => by
      simp only [allMatchings, List.length_append, List.length_map]
      rw [htList_length_flatMap_const _ _ (allMatchings N0 M k).length
        (fun _ => List.length_map _),
        List.length_finRange, allMatchings_length N0 (M + 1) (k + 1),
        allMatchings_length N0 M k]
      unfold numMatchings
      calc htChoose N0 (k + 1) * fallingNat (M + 1) (k + 1) +
              (M + 1) * (htChoose N0 k * fallingNat M k)
          = htChoose N0 (k + 1) * fallingNat (M + 1) (k + 1) +
              htChoose N0 k * ((M + 1) * fallingNat M k) := by
                congr 1; ac_rfl
        _ = htChoose N0 (k + 1) * fallingNat (M + 1) (k + 1) +
              htChoose N0 k * fallingNat (M + 1) (k + 1) := by
                rw [fallingNat_succ_succ M k]
        _ = (htChoose N0 k + htChoose N0 (k + 1)) * fallingNat (M + 1) (k + 1) := by
                rw [Nat.add_comm, ← Nat.add_mul]
        _ = htChoose (N0 + 1) (k + 1) * fallingNat (M + 1) (k + 1) := rfl

/-- Exact bijective cardinality lemma on `Nodup` lists (100% Choice-free). -/
private theorem htList_length_le_of_inj {α β : Type} [DecidableEq β]
    {L1 : List α} {L2 : List β} (hnd1 : L1.Nodup) (f : α → β)
    (hinj : ∀ a1 ∈ L1, ∀ a2 ∈ L1, f a1 = f a2 → a1 = a2)
    (hmem : ∀ a ∈ L1, f a ∈ L2) :
    L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
      have hnd_cons := List.nodup_cons.mp hnd1
      have ha_mem : f a ∈ L2 := hmem a List.mem_cons_self
      let L2' := htListErase (f a) L2
      have hlen_er : L2'.length + 1 = L2.length :=
        htListErase_length_of_mem (f a) ha_mem
      have hsub : tl.length ≤ L2'.length := by
        apply ih hnd_cons.2
        · intro x hx y hy hxy
          exact hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
        · intro x hx
          have hfx_ne : f x ≠ f a := by
            intro heq
            have hxa := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq
            exact hnd_cons.1 (hxa ▸ hx)
          exact mem_htListErase_of_ne hfx_ne (hmem x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons]
      omega

theorem htList_length_eq_of_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    {L1 : List α} {L2 : List β} (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ L1, f a ∈ L2 ∧ g (f a) = a)
    (hg : ∀ b ∈ L2, g b ∈ L1 ∧ f (g b) = b) :
    L1.length = L2.length := by
  have h1 : L1.length ≤ L2.length :=
    htList_length_le_of_inj hnd1 f
      (fun a1 h1 a2 h2 heq => by
        have := congrArg g heq
        rwa [(hf a1 h1).2, (hf a2 h2).2] at this)
      (fun a ha => (hf a ha).1)
  have h2 : L2.length ≤ L1.length :=
    htList_length_le_of_inj hnd2 g
      (fun b1 h1 b2 h2 heq => by
        have := congrArg f heq
        rwa [(hg b1 h1).2, (hg b2 h2).2] at this)
      (fun b hb => (hg b hb).1)
  omega

theorem allMatchings_valid : ∀ (N0 M k : Nat) (m : Fin N0 → Option (Fin M)),
    m ∈ allMatchings N0 M k → IsValidMatching k m
  | 0, _, 0, m, hm => by
      simp only [allMatchings, List.mem_singleton] at hm
      subst hm
      exact ⟨fun u1 => Fin.elim0 u1, rfl⟩
  | 0, _, _ + 1, _, hm => by simp [allMatchings] at hm
  | N0 + 1, _, 0, m, hm => by
      simp only [allMatchings, List.mem_singleton] at hm
      subst hm
      refine And.intro (fun _ _ _ h _ => by cases h) ?_
      unfold htCountFin
      exact htFinSumNat_eq_zero (fun _ => rfl)
  | N0 + 1, 0, _ + 1, _, hm => by simp [allMatchings] at hm
  | N0 + 1, M + 1, k + 1, m, hm => by
      simp only [allMatchings, List.mem_append, List.mem_map, List.mem_flatMap] at hm
      rcases hm with ⟨m', hm', rfl⟩ | ⟨s0, _, m', hm', rfl⟩
      · have ih := allMatchings_valid N0 (M + 1) (k + 1) m' hm'
        refine ⟨fun u1 u2 s h1 h2 => ?_, ?_⟩
        · revert h1 h2
          refine Fin.lastCases ?_ (fun i1 => Fin.lastCases ?_ (fun i2 h1 h2 => ?_) u2) u1
          · intro h1; simp [extendMatchNone] at h1
          · intro _ h2; simp [extendMatchNone] at h2
          · simp only [extendMatchNone, htSnoc_castSucc] at h1 h2
            exact congrArg Fin.castSucc (ih.1 i1 i2 s h1 h2)
        · unfold htCountFin at ih ⊢
          simp only [htFinSumNat, extendMatchNone, htSnoc_castSucc, htSnoc_last,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih.2
      · have ih := allMatchings_valid N0 M k m' hm'
        refine ⟨fun u1 u2 s h1 h2 => ?_, ?_⟩
        · revert h1 h2
          refine Fin.lastCases ?_ (fun i1 => Fin.lastCases ?_ (fun i2 h1 h2 => ?_) u2) u1
          · refine Fin.lastCases (fun _ _ => rfl) (fun i2 h1 h2 => ?_) u2
            simp only [extendMatchSome, htSnoc_last, htSnoc_castSucc] at h1 h2
            cases hm2 : m' i2 with
            | none => simp [hm2] at h2
            | some t2 =>
                simp only [hm2, Option.map_some] at h2
                have hs1 : s0 = s := Option.some.inj h1
                have hs2 : htSuccAbove s0 t2 = s := Option.some.inj h2
                exact absurd (hs2.trans hs1.symm) (htSuccAbove_ne s0 t2)
          · intro h1 h2
            simp only [extendMatchSome, htSnoc_last, htSnoc_castSucc] at h1 h2
            cases hm1 : m' i1 with
            | none => simp [hm1] at h1
            | some t1 =>
                simp only [hm1, Option.map_some] at h1
                have hs1 : htSuccAbove s0 t1 = s := Option.some.inj h1
                have hs2 : s0 = s := Option.some.inj h2
                exact absurd (hs1.trans hs2.symm) (htSuccAbove_ne s0 t1)
          · simp only [extendMatchSome, htSnoc_castSucc] at h1 h2
            cases hm1 : m' i1 with
            | none => simp [hm1] at h1
            | some t1 =>
              cases hm2 : m' i2 with
              | none => simp [hm2] at h2
              | some t2 =>
                  simp only [hm1, hm2, Option.map_some] at h1 h2
                  have ht : t1 = t2 := htSuccAbove_injective s0
                    ((Option.some.inj h1).trans (Option.some.inj h2).symm)
                  subst ht
                  exact congrArg Fin.castSucc (ih.1 i1 i2 t1 hm1 hm2)
        · have ih2 := ih.2
          unfold htCountFin at ih2 ⊢
          simp only [htFinSumNat, extendMatchSome, htSnoc_castSucc, htSnoc_last,
            Option.isSome_some, ↓reduceIte, Option.isSome_map]
          rw [ih2]

theorem mem_allMatchings_of_valid : ∀ (N0 M k : Nat) (m : Fin N0 → Option (Fin M)),
    IsValidMatching k m → m ∈ allMatchings N0 M k
  | 0, _, 0, m, _ => by
      simp only [allMatchings, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | 0, _, k + 1, m, hv => by
      have h0 := hv.2
      unfold htCountFin at h0
      simp only [htFinSumNat] at h0
      exact Nat.noConfusion h0
  | N0 + 1, M, 0, m, hv => by
      simp only [allMatchings, List.mem_singleton]
      funext i
      cases hmi : m i with
      | none => rfl
      | some s =>
          exfalso
          have hpos : 0 < htCountFin (fun u => (m u).isSome) := by
            unfold htCountFin
            have hle : (if (m i).isSome then 1 else 0) ≤
                htFinSumNat (fun u => if (m u).isSome then 1 else 0) := by
              rw [← htFinSumNat_single i (if (m i).isSome then 1 else 0)]
              apply htFinSumNat_le
              intro u
              by_cases hu : u = i
              · subst hu; rw [htIte_pos rfl]; exact Nat.le_refl _
              · rw [htIte_neg hu]; exact Nat.zero_le _
            simp only [hmi, Option.isSome_some, ↓reduceIte] at hle
            exact Nat.lt_of_lt_of_le Nat.zero_lt_one hle
          rw [hv.2] at hpos
          omega
  | N0 + 1, 0, k + 1, m, hv => by
      exfalso
      have hzero : htCountFin (fun u => (m u).isSome) = 0 := by
        unfold htCountFin
        apply htFinSumNat_eq_zero
        intro u
        cases hmu : m u with
        | none => simp only [hmu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        | some s => exact Fin.elim0 s
      rw [hv.2] at hzero
      omega
  | N0 + 1, M + 1, k + 1, m, hv => by
      simp only [allMatchings, List.mem_append, List.mem_map, List.mem_flatMap]
      cases hlast : m (Fin.last N0) with
      | none =>
          left
          refine ⟨fun i => m i.castSucc, mem_allMatchings_of_valid N0 (M + 1) (k + 1) _ ?_, ?_⟩
          · refine ⟨fun i1 i2 s h1 h2 => Fin.castSucc_inj.mp (hv.1 _ _ s h1 h2), ?_⟩
            have hcnt := hv.2
            unfold htCountFin at hcnt ⊢
            simp only [htFinSumNat, hlast, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero] at hcnt
            exact hcnt
          · funext u
            refine Fin.lastCases ?_ (fun i => ?_) u
            · simp only [extendMatchNone, htSnoc_last, hlast]
            · simp only [extendMatchNone, htSnoc_castSucc]
      | some s0 =>
          right
          have hne_s0 : ∀ i : Fin N0, ∀ s, m i.castSucc = some s → s ≠ s0 := by
            intro i s hmi heq
            subst heq
            have hcol := hv.1 i.castSucc (Fin.last N0) s hmi hlast
            exact Fin.castSucc_ne_last i hcol
          let m' : Fin N0 → Option (Fin M) := fun i =>
            match h : m i.castSucc with
            | none => none
            | some s => some (htPredAbove s0 s (hne_s0 i s h))
          refine ⟨s0, List.mem_finRange s0, m', mem_allMatchings_of_valid N0 M k m' ?_, ?_⟩
          · refine ⟨fun i1 i2 t h1 h2 => ?_, ?_⟩
            · simp only [m'] at h1 h2
              split at h1
              · cases h1
              · split at h2
                · cases h2
                · rename_i s1 hs1 s2 hs2
                  have hpred : htPredAbove s0 s1 (hne_s0 i1 s1 hs1) =
                      htPredAbove s0 s2 (hne_s0 i2 s2 hs2) :=
                    (Option.some.inj h1).trans (Option.some.inj h2).symm
                  have hs12 : s1 = s2 := by
                    have := congrArg (htSuccAbove s0) hpred
                    rwa [htSuccAbove_predAbove, htSuccAbove_predAbove] at this
                  subst hs12
                  exact Fin.castSucc_inj.mp (hv.1 _ _ s1 hs1 hs2)
            · have hcnt := hv.2
              unfold htCountFin at hcnt ⊢
              simp only [htFinSumNat, hlast, Option.isSome_some, ↓reduceIte] at hcnt
              have hmi_some : ∀ i : Fin N0, (m' i).isSome = (m i.castSucc).isSome := by
                intro i
                dsimp only [m']
                split
                · rename_i h; exact (congrArg Option.isSome h).symm
                · rename_i s h; exact (congrArg Option.isSome h).symm
              have hsame : htFinSumNat (fun i : Fin N0 => if (m' i).isSome then 1 else 0) =
                  htFinSumNat (fun i : Fin N0 => if (m i.castSucc).isSome then 1 else 0) :=
                htFinSumNat_congr (fun i => by rw [hmi_some i])
              rw [hsame]; omega
          · funext u
            refine Fin.lastCases ?_ (fun i => ?_) u
            · simp only [extendMatchSome, htSnoc_last, hlast]
            · simp only [extendMatchSome, htSnoc_castSucc, m']
              split
              · rename_i hnone; rw [hnone]; rfl
              · rename_i s hs
                simp only [Option.map_some, htSuccAbove_predAbove]
                exact hs.symm

/-! #### Univariate Polynomial Ring, Ruffini Factor Theorem, & Constructive Root Bound -/

/-- Univariate polynomial represented as coefficient list `[c_0, c_1, ..., c_d]`. -/
abbrev UniPoly (R : Type) := List R

/-- Horner evaluation of a univariate polynomial over any `[CommRingOps R]`. -/
def evalUniPoly {R : Type} [CommRingOps R] : UniPoly R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * evalUniPoly cs x

/-- Constant polynomial `[c]`. -/
def polyConst {R : Type} (c : R) : UniPoly R := [c]

theorem evalUniPoly_const {R : Type} [CommRingOps R] (c x : R) :
    evalUniPoly (polyConst c) x = c := by
  simp only [polyConst, evalUniPoly, CommRingOps.mul_zero, CommRingOps.add_zero]

/-- Coefficient-wise polynomial addition preserving `length ≤ max p.length q.length`. -/
def polyAdd {R : Type} [Add R] : UniPoly R → UniPoly R → UniPoly R
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

theorem polyAdd_length_le {R : Type} [Add R] :
    ∀ (p q : UniPoly R) (d : Nat), p.length ≤ d → q.length ≤ d → (polyAdd p q).length ≤ d
  | [], _, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | _ :: as, _ :: bs, 0, hp, _ => by simp at hp
  | _ :: as, _ :: bs, d + 1, hp, hq => by
      simp only [polyAdd, List.length_cons] at hp hq ⊢
      exact Nat.succ_le_succ (polyAdd_length_le as bs d (Nat.le_of_succ_le_succ hp)
        (Nat.le_of_succ_le_succ hq))

theorem evalUniPoly_add {R : Type} [CommRingOps R] :
    ∀ (p q : UniPoly R) (x : R),
      evalUniPoly (polyAdd p q) x = evalUniPoly p x + evalUniPoly q x
  | [], q, x => by simp [polyAdd, evalUniPoly, CommRingOps.zero_add]
  | a :: as, [], x => by simp [polyAdd, evalUniPoly, CommRingOps.add_zero]
  | a :: as, b :: bs, x => by
      simp only [polyAdd, evalUniPoly]
      rw [evalUniPoly_add as bs x, CommRingOps.left_distrib, CommRingOps.add_add_add_comm]

/-- Coefficient-wise polynomial negation. -/
def polyNeg {R : Type} [Neg R] (p : UniPoly R) : UniPoly R := p.map (fun c => -c)

theorem polyNeg_length {R : Type} [Neg R] (p : UniPoly R) : (polyNeg p).length = p.length :=
  List.length_map _

theorem evalUniPoly_neg {R : Type} [CommRingOps R] :
    ∀ (p : UniPoly R) (x : R), evalUniPoly (polyNeg p) x = -(evalUniPoly p x)
  | [], _ => by simp [polyNeg, evalUniPoly, CommRingOps.neg_zero]
  | c :: cs, x => by
      simp only [polyNeg, List.map_cons, evalUniPoly]
      change -c + x * evalUniPoly (polyNeg cs) x = -(c + x * evalUniPoly cs x)
      rw [evalUniPoly_neg cs x, CommRingOps.mul_neg, CommRingOps.neg_add_distrib]

/-- Polynomial subtraction `p - q`. -/
def polySub {R : Type} [Add R] [Neg R] (p q : UniPoly R) : UniPoly R :=
  polyAdd p (polyNeg q)

theorem evalUniPoly_sub {R : Type} [CommRingOps R] (p q : UniPoly R) (x : R) :
    evalUniPoly (polySub p q) x = evalUniPoly p x - evalUniPoly q x := by
  rw [polySub, evalUniPoly_add, evalUniPoly_neg, CommRingOps.sub_eq_add_neg]

/-- Scalar multiplication of a polynomial. -/
def polyScale {R : Type} [Mul R] (s : R) (p : UniPoly R) : UniPoly R := p.map (fun c => s * c)

theorem polyScale_length {R : Type} [Mul R] (s : R) (p : UniPoly R) :
    (polyScale s p).length = p.length := List.length_map _

theorem evalUniPoly_scale {R : Type} [CommRingOps R] (s : R) :
    ∀ (p : UniPoly R) (x : R), evalUniPoly (polyScale s p) x = s * evalUniPoly p x
  | [], _ => by simp [polyScale, evalUniPoly, CommRingOps.mul_zero]
  | c :: cs, x => by
      simp only [polyScale, List.map_cons, evalUniPoly]
      change s * c + x * evalUniPoly (polyScale s cs) x = s * (c + x * evalUniPoly cs x)
      rw [evalUniPoly_scale s cs x, CommRingOps.left_distrib, CommRingOps.mul_left_comm]

/-- Multiply a polynomial by `(a + b * X)`: increases length by at most 1. -/
def polyMulLinear {R : Type} [Zero R] [Add R] [Mul R] (a b : R) (p : UniPoly R) : UniPoly R :=
  polyAdd (polyScale a p) (0 :: polyScale b p)

theorem polyMulLinear_length_le {R : Type} [Zero R] [Add R] [Mul R] (a b : R) (p : UniPoly R) :
    (polyMulLinear a b p).length ≤ p.length + 1 := by
  unfold polyMulLinear
  apply polyAdd_length_le
  · rw [polyScale_length]; exact Nat.le_succ _
  · simp [polyScale_length]

theorem evalUniPoly_mulLinear {R : Type} [CommRingOps R] (a b : R) (p : UniPoly R) (x : R) :
    evalUniPoly (polyMulLinear a b p) x = (a + b * x) * evalUniPoly p x := by
  unfold polyMulLinear
  rw [evalUniPoly_add, evalUniPoly_scale]
  simp only [evalUniPoly, CommRingOps.zero_add, evalUniPoly_scale]
  rw [CommRingOps.right_distrib, CommRingOps.mul_left_comm x b, CommRingOps.mul_assoc]

/-- **Constructive Ruffini Factor Theorem (`uniPoly_factor_of_root`)**:
    Over ANY `[CommRingOps R]`, for EVERY polynomial `p : UniPoly R` and `r : R`,
    there exists an explicit quotient `q : UniPoly R` with `q.length ≤ p.length - 1`
    satisfying `p(x) = (x - r) * q(x) + p(r)` for all `x : R`. -/
def uniPolyQuot {R : Type} [CommRingOps R] (r : R) : UniPoly R → UniPoly R
  | [] => []
  | [_] => []
  | _ :: c2 :: cs => evalUniPoly (c2 :: cs) r :: uniPolyQuot r (c2 :: cs)

theorem uniPolyQuot_length {R : Type} [CommRingOps R] (r : R) :
    ∀ p : UniPoly R, (uniPolyQuot r p).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c2 :: cs => by
      simp only [uniPolyQuot, List.length_cons, Nat.add_sub_cancel]
      have ih := uniPolyQuot_length r (c2 :: cs)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih
      omega

theorem uniPoly_factor_of_root {R : Type} [CommRingOps R] (r : R) :
    ∀ (p : UniPoly R) (x : R),
      evalUniPoly p x = (x - r) * evalUniPoly (uniPolyQuot r p) x + evalUniPoly p r
  | [], x => by
      simp only [uniPolyQuot, evalUniPoly, CommRingOps.mul_zero, CommRingOps.add_zero]
  | [c], x => by
      simp only [uniPolyQuot, evalUniPoly, CommRingOps.mul_zero, CommRingOps.add_zero,
        CommRingOps.zero_add]
  | c :: c2 :: cs, x => by
      let tail := c2 :: cs
      simp only [uniPolyQuot, evalUniPoly]
      change c + x * evalUniPoly tail x =
        (x - r) * (evalUniPoly tail r + x * evalUniPoly (uniPolyQuot r tail) x) +
          (c + r * evalUniPoly tail r)
      have ih := uniPoly_factor_of_root r tail x
      rw [ih]
      calc c + x * ((x - r) * evalUniPoly (uniPolyQuot r tail) x + evalUniPoly tail r)
          = c + (x * ((x - r) * evalUniPoly (uniPolyQuot r tail) x) + x * evalUniPoly tail r) := by
              rw [CommRingOps.left_distrib]
        _ = (x - r) * (x * evalUniPoly (uniPolyQuot r tail) x) + (c + x * evalUniPoly tail r) := by
              rw [CommRingOps.mul_left_comm x (x - r), CommRingOps.add_left_comm]
        _ = (x - r) * (x * evalUniPoly (uniPolyQuot r tail) x) +
              ((x - r) * evalUniPoly tail r + (c + r * evalUniPoly tail r)) := by
              congr 1
              rw [CommRingOps.sub_mul, CommRingOps.add_left_comm,
                CommRingOps.sub_add_cancel]
        _ = (x - r) * (evalUniPoly tail r + x * evalUniPoly (uniPolyQuot r tail) x) +
              (c + r * evalUniPoly tail r) := by
              rw [← CommRingOps.add_assoc, CommRingOps.add_comm ((x - r) * (x * _)),
                ← CommRingOps.left_distrib]

/-- **Constructive Root-Count Degree Bound (`poly_roots_bound_degree`)**:
    Over ANY integral domain `[LinearOrderedCommRing R]`, if a polynomial `p : UniPoly R` of
    length `≤ d + 1` (degree `≤ d`) vanishes on `> d` pairwise distinct points `roots`, then
    `evalUniPoly p x = 0` identically for ALL `x : R`. (100% `Classical.choice`-free.) -/
theorem poly_roots_bound_degree {R : Type} [LinearOrderedCommRing R] :
    ∀ (roots : List R) (d : Nat) (p : UniPoly R),
      p.length ≤ d + 1 →
      roots.Pairwise (· ≠ ·) →
      d < roots.length →
      (∀ r ∈ roots, evalUniPoly p r = 0) →
      ∀ x : R, evalUniPoly p x = 0
  | [], _, _, _, _, hgt, _, _ => by simp at hgt
  | r :: rs, d, p, hplen, hpw, hgt, hzero, x => by
      have hpr : evalUniPoly p r = 0 := hzero r List.mem_cons_self
      have hfac := uniPoly_factor_of_root r p
      have hq_eval : ∀ y, evalUniPoly p y = (y - r) * evalUniPoly (uniPolyQuot r p) y := by
        intro y
        rw [hfac y, hpr, CommRingOps.add_zero]
      rw [hq_eval x]
      cases d with
      | zero =>
          have hqlen : (uniPolyQuot r p).length = 0 := by
            rw [uniPolyQuot_length]; omega
          have hqnil : uniPolyQuot r p = [] := List.eq_nil_of_length_eq_zero hqlen
          rw [hqnil, evalUniPoly, CommRingOps.mul_zero]
      | succ d' =>
          have hpw_cons := List.pairwise_cons.mp hpw
          have hq_zero : ∀ s ∈ rs, evalUniPoly (uniPolyQuot r p) s = 0 := by
            intro s hs
            have hne : r ≠ s := hpw_cons.1 s hs
            have hsub_ne : s - r ≠ 0 := by
              intro hsub
              exact hne ((CommRingOps.sub_eq_zero_iff s r).mp hsub).symm
            have hprod : (s - r) * evalUniPoly (uniPolyQuot r p) s = 0 := by
              rw [← hq_eval s]
              exact hzero s (List.mem_cons_of_mem r hs)
            exact (LinearOrderedCommRing.mul_eq_zero hprod).resolve_left hsub_ne
          have hqlen : (uniPolyQuot r p).length ≤ d' + 1 := by
            rw [uniPolyQuot_length]; omega
          have hgt' : d' < rs.length := by
            simp only [List.length_cons] at hgt; omega
          rw [poly_roots_bound_degree rs d' (uniPolyQuot r p) hqlen hpw_cons.2 hgt' hq_zero x,
            CommRingOps.mul_zero]

/-- Explicit polynomial for `x^{\underline{a}}` of length `≤ a + 1`. -/
def fallingShiftPoly {R : Type} [CommRingOps R] : Nat → UniPoly R
  | 0 => polyConst 1
  | a + 1 => polyMulLinear (-(CommRingOps.natCast a)) 1 (fallingShiftPoly a)

theorem fallingShiftPoly_length_le {R : Type} [CommRingOps R] :
    ∀ a : Nat, (fallingShiftPoly (R := R) a).length ≤ a + 1
  | 0 => Nat.le_refl 1
  | a + 1 => Nat.le_trans (polyMulLinear_length_le _ _ _)
      (Nat.succ_le_succ (fallingShiftPoly_length_le a))

theorem evalUniPoly_fallingShiftPoly {R : Type} [CommRingOps R] :
    ∀ (a : Nat) (x : R), evalUniPoly (fallingShiftPoly a) x = fallingRing x a
  | 0, x => by simp [fallingShiftPoly, evalUniPoly_const, fallingRing]
  | a + 1, x => by
      simp only [fallingShiftPoly, evalUniPoly_mulLinear, evalUniPoly_fallingShiftPoly a x,
        fallingRing]
      rw [CommRingOps.one_mul, CommRingOps.add_comm, ← CommRingOps.sub_eq_add_neg,
        CommRingOps.mul_comm]

/-- Multiply a polynomial by `(N - x)^{\underline{b}}`, increasing length by at most `b`. -/
def mulFallingSubPoly {R : Type} [CommRingOps R] (N : Nat) : Nat → UniPoly R → UniPoly R
  | 0, p => p
  | b + 1, p =>
      polyMulLinear (CommRingOps.natCast N - CommRingOps.natCast b) (-1)
        (mulFallingSubPoly N b p)

theorem mulFallingSubPoly_length_le {R : Type} [CommRingOps R] (N : Nat) :
    ∀ (b : Nat) (p : UniPoly R), (mulFallingSubPoly N b p).length ≤ p.length + b
  | 0, _ => Nat.le_refl _
  | b + 1, p => by
      simp only [mulFallingSubPoly]
      have h1 := polyMulLinear_length_le (CommRingOps.natCast N - CommRingOps.natCast b : R) (-1)
        (mulFallingSubPoly N b p)
      have h2 := mulFallingSubPoly_length_le N b p
      omega

theorem evalUniPoly_mulFallingSubPoly {R : Type} [CommRingOps R] (N : Nat) :
    ∀ (b : Nat) (p : UniPoly R) (x : R),
      evalUniPoly (mulFallingSubPoly N b p) x =
        evalUniPoly p x * fallingRing (CommRingOps.natCast N - x) b
  | 0, p, x => by simp [mulFallingSubPoly, fallingRing, CommRingOps.mul_one]
  | b + 1, p, x => by
      simp only [mulFallingSubPoly, evalUniPoly_mulLinear,
        evalUniPoly_mulFallingSubPoly N b p x, fallingRing]
      have hlin : (CommRingOps.natCast N - CommRingOps.natCast b : R) + (-1) * x =
          (CommRingOps.natCast N - x) - CommRingOps.natCast b := by
        rw [← CommRingOps.neg_eq_neg_one_mul, CommRingOps.sub_eq_add_neg,
          CommRingOps.sub_eq_add_neg, CommRingOps.sub_eq_add_neg, CommRingOps.add_right_comm]
      rw [hlin, CommRingOps.mul_left_comm,
        CommRingOps.mul_comm ((CommRingOps.natCast N - x) - CommRingOps.natCast b)]

/-- Explicit univariate falling-factorial monomial polynomial
    `P_{a,b,c}(x) = x^{\underline{a}} (N0 - x)^{\underline{b}} (M - x)^{\underline{c}}`
    of degree `≤ a + b + c`. -/
def monomialPoly {R : Type} [CommRingOps R] (N0 M a b c : Nat) : UniPoly R :=
  mulFallingSubPoly M c (mulFallingSubPoly N0 b (fallingShiftPoly a))

theorem monomialPoly_length_le {R : Type} [CommRingOps R] (N0 M a b c : Nat) :
    (monomialPoly (R := R) N0 M a b c).length ≤ a + b + c + 1 := by
  have h1 := mulFallingSubPoly_length_le (R := R) M c
    (mulFallingSubPoly N0 b (fallingShiftPoly a))
  have h2 := mulFallingSubPoly_length_le (R := R) N0 b (fallingShiftPoly a)
  have h3 := fallingShiftPoly_length_le (R := R) a
  unfold monomialPoly
  omega

theorem evalUniPoly_monomialPoly {R : Type} [CommRingOps R] (N0 M a b c : Nat) (x : R) :
    evalUniPoly (monomialPoly N0 M a b c) x =
      fallingRing x a * fallingRing (CommRingOps.natCast N0 - x) b *
        fallingRing (CommRingOps.natCast M - x) c := by
  unfold monomialPoly
  rw [evalUniPoly_mulFallingSubPoly, evalUniPoly_mulFallingSubPoly, evalUniPoly_fallingShiftPoly]

/-- **Key Vanishing Lemma**: whenever `b ≥ 1` (i.e., the monomial contains at least one
    unmatched-`U` indicator `F_u` multiplying the oracle answer `a_n`), `P_{a,b,c}(N0) = 0`. -/
theorem monomialPoly_vanishes_at_N0 {R : Type} [CommRingOps R]
    (N0 M a b c : Nat) (hb : 0 < b) :
    evalUniPoly (monomialPoly (R := R) N0 M a b c) (CommRingOps.natCast N0) = 0 := by
  rw [evalUniPoly_monomialPoly, CommRingOps.sub_self, fallingRing_zero_of_pos hb,
    CommRingOps.mul_zero, CommRingOps.zero_mul]

/-- A weighted `(a, b, c)`-monomial term contributing to the difference polynomial `D(k) = p_1(k) - p_0(k)`
    of a `T`-query algorithm querying `(O_ans, Π)`: because `U_ans|_u = E_⊥ + F_u (E_{a_n} - E_⊥)`,
    every term whose coefficient differs between `a_n = 1` and `a_n = 0` carries `b ≥ 1`. -/
structure DiffMonomialTerm (R : Type) where
  weight : R
  a : Nat
  b : Nat
  c : Nat
  hb : 0 < b

/-- Univariate difference polynomial `D(x) = ∑ w_i · P_{a_i, b_i, c_i}(x)` assembled from
    a list of `a_n`-dependent query monomial terms. -/
def diffPolyFromTerms {R : Type} [CommRingOps R] (N0 M : Nat) :
    List (DiffMonomialTerm R) → UniPoly R
  | [] => []
  | t :: ts =>
      polyAdd (polyScale t.weight (monomialPoly N0 M t.a t.b t.c))
        (diffPolyFromTerms N0 M ts)

theorem diffPolyFromTerms_length_le {R : Type} [CommRingOps R] (N0 M d : Nat) :
    ∀ terms : List (DiffMonomialTerm R),
      (∀ t ∈ terms, t.a + t.b + t.c ≤ d) →
      (diffPolyFromTerms N0 M terms).length ≤ d + 1
  | [], _ => Nat.zero_le _
  | t :: ts, hdeg => by
      simp only [diffPolyFromTerms]
      apply polyAdd_length_le
      · rw [polyScale_length]
        have ht := hdeg t List.mem_cons_self
        have hm := monomialPoly_length_le (R := R) N0 M t.a t.b t.c
        omega
      · exact diffPolyFromTerms_length_le N0 M d ts
          (fun t' ht' => hdeg t' (List.mem_cons_of_mem t ht'))

theorem diffPolyFromTerms_vanishes_at_N0 {R : Type} [CommRingOps R] (N0 M : Nat) :
    ∀ terms : List (DiffMonomialTerm R),
      evalUniPoly (diffPolyFromTerms N0 M terms) (CommRingOps.natCast N0) = 0
  | [] => rfl
  | t :: ts => by
      simp only [diffPolyFromTerms]
      rw [evalUniPoly_add, evalUniPoly_scale, monomialPoly_vanishes_at_N0 N0 M t.a t.b t.c t.hb,
        CommRingOps.mul_zero, diffPolyFromTerms_vanishes_at_N0 N0 M ts, CommRingOps.zero_add]

/-- Strictly monotone natural casts `natCast m < natCast n` for `m < n` in any
    `LinearOrderedCommRing R`. -/
theorem htNatCast_strictMono {R : Type} [LinearOrderedCommRing R] :
    ∀ {m n : Nat}, m < n → (CommRingOps.natCast m : R) < CommRingOps.natCast n
  | m, n, h => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
      have hpos : ∀ k : Nat, (0 : R) < CommRingOps.natCast (k + 1) := by
        intro k
        induction k with
        | zero => rw [CommRingOps.natCast_one]; exact LinearOrderedCommRing.zero_lt_one
        | succ k ih =>
            rw [CommRingOps.natCast_succ]
            exact LinearOrderedCommRing.add_pos ih LinearOrderedCommRing.zero_lt_one
      have hadd : n = m + (d + 1) := by omega
      rw [hadd, CommRingOps.natCast_add]
      have hlt := LinearOrderedCommRing.add_lt_add_left (hpos d) (CommRingOps.natCast m : R)
      rwa [CommRingOps.add_zero] at hlt

/-- List `[natCast 0, natCast 1, ..., natCast M]` of `M + 1` pairwise distinct elements in `R`. -/
def natCastRange {R : Type} [CommRingOps R] : Nat → List R
  | 0 => []
  | n + 1 => CommRingOps.natCast n :: natCastRange n

theorem natCastRange_length {R : Type} [CommRingOps R] :
    ∀ n : Nat, (natCastRange (R := R) n).length = n
  | 0 => rfl
  | n + 1 => by simp [natCastRange, natCastRange_length n]

theorem mem_natCastRange_iff {R : Type} [CommRingOps R] :
    ∀ (n : Nat) (r : R), r ∈ natCastRange n ↔ ∃ k, k < n ∧ r = CommRingOps.natCast k
  | 0, _ => Iff.intro (fun h => by cases h) (fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _))
  | n + 1, r => by
      simp only [natCastRange, List.mem_cons, mem_natCastRange_iff n r]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases hkn : k = n
        · left; rw [hkn]
        · right; exact ⟨k, by omega, rfl⟩

theorem natCastRange_pairwise {R : Type} [LinearOrderedCommRing R] :
    ∀ n : Nat, (natCastRange (R := R) n).Pairwise (· ≠ ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      simp only [natCastRange, List.pairwise_cons]
      refine ⟨fun r hr => ?_, natCastRange_pairwise n⟩
      obtain ⟨k, hk, rfl⟩ := (mem_natCastRange_iff n r).mp hr
      exact (LinearOrderedCommRing.ne_of_lt (htNatCast_strictMono hk)).symm

/-- **Lemma 1.3 & Theorem 1.3 Degree Lower Bound (`eqp_oracle_degree_lower_bound`)**:
    Over ANY integral domain `[LinearOrderedCommRing R]`, let `D : UniPoly R` have degree
    `≤ 2 * T` (`D.length ≤ 2 * T + 1`), equal a nonzero constant `C_scale ≠ 0` at every matching
    size `k ∈ {0, 1, ..., M}`, and vanish at `k = N0` (`D(N0) = 0`). Then necessarily:
      `M + 1 ≤ 2 * T` (i.e., `T ≥ (M + 1) / 2`). -/
theorem eqp_oracle_degree_lower_bound {R : Type} [LinearOrderedCommRing R]
    (N0 M T : Nat) (D : UniPoly R) (C_scale : R)
    (hC : C_scale ≠ 0)
    (hdeg : D.length ≤ 2 * T + 1)
    (hexact : ∀ k, k ≤ M → evalUniPoly D (CommRingOps.natCast k) = C_scale)
    (hvanish : evalUniPoly D (CommRingOps.natCast N0) = 0) :
    M + 1 ≤ 2 * T := by
  by_cases hle : M + 1 ≤ 2 * T
  · exact hle
  · exfalso
    have hlt : 2 * T < (natCastRange (R := R) (M + 1)).length := by
      rw [natCastRange_length]; omega
    let P : UniPoly R := polySub D (polyConst C_scale)
    have hPlen : P.length ≤ 2 * T + 1 := by
      unfold P polySub
      apply polyAdd_length_le
      · exact hdeg
      · rw [polyNeg_length]; simp [polyConst]
    have hPzero : ∀ r ∈ natCastRange (R := R) (M + 1), evalUniPoly P r = 0 := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := (mem_natCastRange_iff (M + 1) r).mp hr
      simp only [P, evalUniPoly_sub, evalUniPoly_const, hexact k (by omega), CommRingOps.sub_self]
    have hall := poly_roots_bound_degree (natCastRange (M + 1)) (2 * T) P hPlen
      (natCastRange_pairwise (M + 1)) hlt hPzero (CommRingOps.natCast N0)
    simp only [P, evalUniPoly_sub, evalUniPoly_const, hvanish, CommRingOps.zero_sub] at hall
    exact hC ((CommRingOps.neg_eq_zero_iff C_scale).mp hall)

/-- **Combined Falling-Factorial `EQP^O` Lower Bound (`eqp_oracle_terms_lower_bound`)**:
    Any `T`-query difference combination `D = diffPolyFromTerms N0 M terms` (every term of
    degree `a + b + c ≤ 2 * T` and `b ≥ 1`) that separates `a_n = 1` from `a_n = 0` exactly
    (`D(k) = C_scale ≠ 0` for all `k = 0, ..., M`) forces `M + 1 ≤ 2 * T`. -/
theorem eqp_oracle_terms_lower_bound {R : Type} [LinearOrderedCommRing R]
    (N0 M T : Nat) (terms : List (DiffMonomialTerm R)) (C_scale : R)
    (hC : C_scale ≠ 0)
    (hdeg : ∀ t ∈ terms, t.a + t.b + t.c ≤ 2 * T)
    (hexact : ∀ k, k ≤ M → evalUniPoly (diffPolyFromTerms N0 M terms) (CommRingOps.natCast k) = C_scale) :
    M + 1 ≤ 2 * T :=
  eqp_oracle_degree_lower_bound N0 M T (diffPolyFromTerms N0 M terms) C_scale hC
    (diffPolyFromTerms_length_le N0 M (2 * T) terms hdeg)
    hexact
    (diffPolyFromTerms_vanishes_at_N0 N0 M terms)

/-! #### Explicit `CL^O` Oracle Slice, Exact Catalytic Algorithm, & `H^{⊗4n}` Frobenius Bound -/

/-- Explicit unitary involution oracle slice `O = (O_ans, Π)` on `U ⊔ S` (`Fin N0 ⊕ Fin M`):
    a secret bit `a_bit : Bool`, a secret partial matching `matchMap : Fin N0 → Option (Fin M)`
    of size `≤ M`, with:
    - `oAns u = some a_bit` for unmatched `u ∈ U \ B'`, and `none` (`⊥`) on `B = S ∪ B'`,
    - `oPi` swapping each `u ∈ B'` with `s = φ(u) ∈ S` and fixing all other points (`oPi^2 = I`). -/
structure OracleSlice (N0 M : Nat) where
  a_bit : Bool
  matchMap : Fin N0 → Option (Fin M)
  invMatch : Fin M → Option (Fin N0)
  match_inv : ∀ u s, matchMap u = some s → invMatch s = some u
  inv_match : ∀ s u, invMatch s = some u → matchMap u = some s

def OracleSlice.oAns {N0 M : Nat} (O : OracleSlice N0 M) : Fin N0 ⊕ Fin M → Option Bool
  | Sum.inl u => match O.matchMap u with | none => some O.a_bit | some _ => none
  | Sum.inr _ => none

def OracleSlice.oPi {N0 M : Nat} (O : OracleSlice N0 M) : Fin N0 ⊕ Fin M → Fin N0 ⊕ Fin M
  | Sum.inl u => match O.matchMap u with | none => Sum.inl u | some s => Sum.inr s
  | Sum.inr s => match O.invMatch s with | none => Sum.inr s | some u => Sum.inl u

theorem OracleSlice.oPi_involutive {N0 M : Nat} (O : OracleSlice N0 M)
    (x : Fin N0 ⊕ Fin M) : O.oPi (O.oPi x) = x := by
  cases x with
  | inl u =>
      simp only [OracleSlice.oPi]
      cases hm : O.matchMap u with
      | none => simp [hm]
      | some s => simp [O.match_inv u s hm]
  | inr s =>
      simp only [OracleSlice.oPi]
      cases hi : O.invMatch s with
      | none => simp [hi]
      | some u => simp [O.inv_match s u hi]

/-- Pigeonhole search for a non-`⊥` witness in `U \ B'` whenever `M < N0`:
    since `O.matchMap` injects matched `U`-elements into `Fin M`, at most `M` elements of
    `Fin (M + 1) ↪ Fin N0` can be matched, so sweeping `r = 0, ..., M` MUST find an unmatched
    `u ∈ U` returning `some O.a_bit`. -/
theorem OracleSlice.exists_unmatched_in_prefix {N0 M : Nat} (hMN : M < N0)
    (O : OracleSlice N0 M) :
    ∃ r : Fin (M + 1), O.oAns (Sum.inl ⟨r.val, by omega⟩) = some O.a_bit := by
  by_cases hex : ∃ r : Fin (M + 1), O.matchMap ⟨r.val, by omega⟩ = none
  · obtain ⟨r, hr⟩ := hex
    exact ⟨r, by simp [OracleSlice.oAns, hr]⟩
  · exfalso
    let matchTarget (r : Fin (M + 1)) : Fin M :=
      match h : O.matchMap ⟨r.val, by omega⟩ with
      | some s => s
      | none => absurd ⟨r, h⟩ hex
    have htarget_spec : ∀ r : Fin (M + 1), O.matchMap ⟨r.val, by omega⟩ = some (matchTarget r) := by
      intro r
      unfold matchTarget
      split
      · assumption
      · rename_i h; exact absurd ⟨r, h⟩ hex
    have hsum : htFinSumNat (fun _ : Fin (M + 1) => 1) ≤ M := by
      apply htDisjoint_segments_sum_le (C := M + 1) (M := M) (fun _ => 1)
        (fun r _ => matchTarget r)
      intro r1 r2 t1 t2 heq
      have ht : t1.val = t2.val := by omega
      refine ⟨?_, ht⟩
      have h1 := htarget_spec r1
      have h2 := htarget_spec r2
      rw [heq] at h1
      have hi1 := O.match_inv _ (matchTarget r2) h1
      have hi2 := O.match_inv _ (matchTarget r2) h2
      have hu : (⟨r1.val, by omega⟩ : Fin N0) = ⟨r2.val, by omega⟩ :=
        Option.some.inj (hi1.symm.trans hi2)
      exact Fin.ext (congrArg (fun x : Fin N0 => x.val) hu)
    rw [htFinSumNat_const, Nat.mul_one] at hsum
    omega

/-- Explicit `CL^O` catalytic oracle algorithm on `Fin N0 ⊕ Fin M` (with `M < N0`):
    1. Query `O.oAns τ`; if `some b`, halt immediately returning `(b, τ)`.
    2. Otherwise compress `τ` into `S` via `O.oPi` if `τ ∈ U`, sweep `r = 0..M` in clean space
       using the `3n` freed zero bits until `O.oAns (inl r) = some b`, and uncompress via `O.oPi`. -/
def clOracleSweep {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M) : Nat → Bool
  | 0 => false
  | r + 1 =>
      if hr : r < N0 then
        match O.oAns (Sum.inl ⟨r, hr⟩) with
        | some b => b
        | none => clOracleSweep hMN O r
      else clOracleSweep hMN O r

theorem clOracleSweep_eq_of_mem {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M) :
    ∀ (k : Nat), (∃ r : Nat, r < k ∧ ∃ hr : r < N0, O.oAns (Sum.inl ⟨r, hr⟩) = some O.a_bit) →
      clOracleSweep hMN O k = O.a_bit
  | 0, ⟨_, hr0, _⟩ => absurd hr0 (Nat.not_lt_zero _)
  | k + 1, ⟨r, hrk, hrN, hans⟩ => by
      simp only [clOracleSweep]
      by_cases hkN : k < N0
      · simp only [hkN, ↓reduceDIte]
        cases hka : O.oAns (Sum.inl ⟨k, hkN⟩) with
        | some b =>
            simp only [OracleSlice.oAns] at hka
            cases hkm : O.matchMap ⟨k, hkN⟩ with
            | none => simp [hkm] at hka; exact hka.symm
            | some _ => simp [hkm] at hka
        | none =>
            have hne : r ≠ k := by
              intro hEq
              subst hEq
              rw [hka] at hans; cases hans
            exact clOracleSweep_eq_of_mem hMN O k ⟨r, by omega, hrN, hans⟩
      · have hne : r ≠ k := by intro hEq; subst hEq; exact hkN hrN
        simp only [hkN, ↓reduceDIte]
        exact clOracleSweep_eq_of_mem hMN O k ⟨r, by omega, hrN, hans⟩

def clOracleAlg {N0 M : Nat} (hMN : M < N0) (O : OracleSlice N0 M)
    (tau : Fin N0 ⊕ Fin M) : Bool × (Fin N0 ⊕ Fin M) :=
  match O.oAns tau with
  | some b => (b, tau)
  | none =>
      let compressed := match tau with | Sum.inl _ => true | Sum.inr _ => false
      let tau1 := if compressed then O.oPi tau else tau
      let ans := clOracleSweep hMN O (M + 1)
      let tau2 := if compressed then O.oPi tau1 else tau1
      (ans, tau2)

/-- Exact correctness and exact catalyst restoration of `clOracleAlg` on EVERY `τ ∈ U ⊔ S`. -/
theorem cl_oracle_alg_correct_and_restores {N0 M : Nat} (hMN : M < N0)
    (O : OracleSlice N0 M) (tau : Fin N0 ⊕ Fin M) :
    clOracleAlg hMN O tau = (O.a_bit, tau) := by
  unfold clOracleAlg
  cases ha : O.oAns tau with
  | some b =>
      have hb : b = O.a_bit := by
        cases tau with
        | inr s => simp [OracleSlice.oAns] at ha
        | inl u =>
            simp only [OracleSlice.oAns] at ha
            cases hm : O.matchMap u with
            | none => simp [hm] at ha; exact ha.symm
            | some _ => simp [hm] at ha
      rw [hb]
  | none =>
      have hex := O.exists_unmatched_in_prefix hMN
      obtain ⟨r, hr⟩ := hex
      have hsw := clOracleSweep_eq_of_mem hMN O (M + 1) ⟨r.val, r.isLt, by omega, hr⟩
      rw [hsw]
      cases tau with
      | inl u => simp [OracleSlice.oPi_involutive]
      | inr s => rfl

/-- Exact Frobenius-norm square-root beat for `H^{⊗4n}` on `|B_n| ≤ 2^{n+1}` (`D = 2^{4n}`):
    for all `n ≥ 2`, `4 * |B_n|² ≤ D` (i.e., `‖Π_{B_n} H^{⊗4n} Π_{B_n}‖_op ≤ |B_n|/√D ≤ 1/2`),
    driving Theorem 1.3(3)'s `L(O) ∈ EQ_U CL_{2^{-Ω(n)}}^O` QSVT separation. -/
theorem hadamard_frobenius_half_bound (n B_size : Nat) (hn : 2 ≤ n)
    (hB : B_size ≤ 2 ^ (n + 1)) :
    4 * (B_size * B_size) ≤ 2 ^ (4 * n) := by
  have hsq : B_size * B_size ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul hB hB
  have hpow1 : 4 * (2 ^ (n + 1) * 2 ^ (n + 1)) = 2 ^ (2 * n + 4) := by
    calc 4 * (2 ^ (n + 1) * 2 ^ (n + 1))
        = 2 ^ 2 * 2 ^ ((n + 1) + (n + 1)) := by rw [← Nat.pow_add]
      _ = 2 ^ (2 + ((n + 1) + (n + 1))) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (2 * n + 4) := by congr 1; omega
  have hle_exp : 2 * n + 4 ≤ 4 * n := by omega
  have hmono : 2 ^ (2 * n + 4) ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by omega) hle_exp
  exact Nat.le_trans (Nat.mul_le_mul_left 4 hsq) (hpow1 ▸ hmono)

end FallingFactorialOracleSeparation

/-! ### Part 4B: Constructive `𝔽₂`-Symplectic Clifford Obstruction (Theorem 1.4(1)) -/

section SymplecticCliffordObstruction

/-- Structural XOR sum over `Fin n`. -/
def htFinXorSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (htFinXorSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem htFinXorSum_false {n : Nat} : htFinXorSum (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [htFinXorSum, ih, Bool.xor_false]

theorem htFinXorSum_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    htFinXorSum f = htFinXorSum g := by
  have : f = g := funext h
  rw [this]

theorem htFinXorSum_eq_false {n : Nat} {f : Fin n → Bool} (h : ∀ i, f i = false) :
    htFinXorSum f = false := by
  rw [htFinXorSum_congr h, htFinXorSum_false]

theorem htFinXorSum_xor {n : Nat} (f g : Fin n → Bool) :
    htFinXorSum (fun i => xor (f i) (g i)) = xor (htFinXorSum f) (htFinXorSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [htFinXorSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      cases htFinXorSum (fun i : Fin n => f i.castSucc) <;>
        cases htFinXorSum (fun i : Fin n => g i.castSucc) <;>
        cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

theorem htFinXorSum_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    htFinXorSum (fun i => a && f i) = (a && htFinXorSum f) := by
  cases a with
  | false => exact htFinXorSum_eq_false (fun _ => rfl)
  | true => simp only [Bool.true_and]

theorem htFinXorSum_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    htFinXorSum (fun i => htFinXorSum (fun j => f i j)) =
      htFinXorSum (fun j => htFinXorSum (fun i => f i j)) := by
  induction m with
  | zero => exact htFinXorSum_false.symm
  | succ m ih =>
      simp only [htFinXorSum]
      rw [ih (fun i j => f i.castSucc j)]
      exact (htFinXorSum_xor _ _).symm

theorem htFinXorSum_single {n : Nat} (k : Fin n) (v : Bool) :
    htFinXorSum (fun i : Fin n => if i = k then v else false) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      simp only [htFinXorSum]
      refine Fin.lastCases ?_ ?_ k
      · rw [htFinXorSum_eq_false (fun i => by simp [Fin.castSucc_ne_last i])]
        simp
      · intro j
        simp only [(Fin.castSucc_ne_last j).symm, ↓reduceIte, Bool.xor_false]
        rw [htFinXorSum_congr (g := fun i : Fin n => if i = j then v else false)
          (fun i => by simp [Fin.castSucc_inj])]
        exact ih j

theorem htFinXorSum_single_decide {n : Nat} (k : Fin n) (v : Bool) :
    htFinXorSum (fun i : Fin n => decide (i = k) && v) = v := by
  rw [htFinXorSum_congr (g := fun i : Fin n => if i = k then v else false)
    (fun i => by by_cases h : i = k <;> simp [h])]
  exact htFinXorSum_single k v

/-- Splitting an XOR sum over `Fin (n + 1)` at any index `p : Fin (n + 1)`. -/
theorem htFinXorSum_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    htFinXorSum f = xor (f p) (htFinXorSum (fun j : Fin n => f (htSuccAbove p j))) := by
  have h1 : htFinXorSum (fun j : Fin n => f (htSuccAbove p j)) =
      htFinXorSum (fun i : Fin (n + 1) => if i = p then false else f i) := by
    calc htFinXorSum (fun j : Fin n => f (htSuccAbove p j))
        = htFinXorSum (fun j : Fin n =>
            htFinXorSum (fun i : Fin (n + 1) =>
              if i = htSuccAbove p j then f (htSuccAbove p j) else false)) := by
            apply htFinXorSum_congr
            intro j
            exact (htFinXorSum_single (htSuccAbove p j) (f (htSuccAbove p j))).symm
      _ = htFinXorSum (fun i : Fin (n + 1) =>
            htFinXorSum (fun j : Fin n =>
              if i = htSuccAbove p j then f (htSuccAbove p j) else false)) :=
            htFinXorSum_comm _
      _ = htFinXorSum (fun i : Fin (n + 1) => if i = p then false else f i) := by
            apply htFinXorSum_congr
            intro i
            by_cases hip : i = p
            · subst hip
              rw [htIte_pos rfl]
              apply htFinXorSum_eq_false
              intro j
              exact htIte_neg (htSuccAbove_ne i j).symm
            · rw [htIte_neg hip]
              let j0 := htPredAbove p i hip
              rw [htFinXorSum_congr (g := fun j : Fin n => if j = j0 then f i else false)
                (fun j => by
                  by_cases hj : j = j0
                  · subst hj
                    rw [htIte_pos rfl, htIte_pos (htSuccAbove_predAbove p i hip).symm,
                      htSuccAbove_predAbove p i hip]
                  · have hne : i ≠ htSuccAbove p j := by
                      intro heq
                      have := htSuccAbove_injective p ((htSuccAbove_predAbove p i hip).trans heq)
                      exact hj this.symm
                    rw [htIte_neg hne, htIte_neg hj])]
              exact htFinXorSum_single j0 (f i)
  rw [h1, ← htFinXorSum_single p (f p), ← htFinXorSum_xor]
  apply htFinXorSum_congr
  intro i
  by_cases h : i = p
  · subst h; simp
  · simp [h]

/-- Constructively locate a witness `i : Fin m` with `p i = true`, if any exists. -/
def htFindTrueFin : {m : Nat} → (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, p =>
      if p (Fin.last m) then some (Fin.last m)
      else (htFindTrueFin (fun i : Fin m => p i.castSucc)).map Fin.castSucc

theorem htFindTrueFin_some :
    ∀ {m : Nat} {p : Fin m → Bool} {i : Fin m},
      htFindTrueFin p = some i → p i = true
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, p, i, h => by
      simp only [htFindTrueFin] at h
      by_cases hlast : p (Fin.last m) = true
      · simp only [hlast, ↓reduceIte] at h
        cases h; exact hlast
      · simp only [hlast] at h
        cases hf : htFindTrueFin (fun k : Fin m => p k.castSucc) with
        | none => simp [hf] at h
        | some j =>
            simp only [hf, Option.map_some] at h
            have hi := Option.some.inj h
            rw [← hi]
            exact htFindTrueFin_some (p := fun k : Fin m => p k.castSucc) hf

theorem htFindTrueFin_none :
    ∀ {m : Nat} {p : Fin m → Bool},
      htFindTrueFin p = none → ∀ i : Fin m, p i = false
  | 0, _, _, i => Fin.elim0 i
  | m + 1, p, h, i => by
      simp only [htFindTrueFin] at h
      by_cases hlast : p (Fin.last m) = true
      · simp [hlast] at h
      · have hlf : p (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
        simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h
        have hpre : htFindTrueFin (fun k : Fin m => p k.castSucc) = none := by
          cases hf : htFindTrueFin (fun k : Fin m => p k.castSucc) with
          | none => rfl
          | some _ => simp [hf] at h
        refine Fin.lastCases hlf (fun j => htFindTrueFin_none hpre j) i

/-- `𝔽₂`-vector type `Fin n → Bool`. -/
abbrev BitVecF2 (n : Nat) := Fin n → Bool

/-- Constructive `DecidableEq` on `BitVecF2 n` (`100%` Choice-free). -/
instance instDecidableEqBitVecF2 {n : Nat} : DecidableEq (BitVecF2 n) := fun u v =>
  if h : (List.finRange n).all (fun i => decide (u i = v i)) = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse (fun heq => by
      apply h
      apply List.all_eq_true.mpr
      intro i _
      rw [heq]; exact decide_eq_true rfl)

def htF2Zero (n : Nat) : BitVecF2 n := fun _ => false

def htF2Add {n : Nat} (u v : BitVecF2 n) : BitVecF2 n := fun i => xor (u i) (v i)

def htF2Basis {n : Nat} (i : Fin n) : BitVecF2 n := fun j => decide (j = i)

def htF2Dot {n : Nat} (u v : BitVecF2 n) : Bool := htFinXorSum (fun i => u i && v i)

theorem htF2Add_comm {n : Nat} (u v : BitVecF2 n) : htF2Add u v = htF2Add v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

theorem htF2Add_assoc {n : Nat} (u v w : BitVecF2 n) :
    htF2Add (htF2Add u v) w = htF2Add u (htF2Add v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

theorem htF2Add_self {n : Nat} (u : BitVecF2 n) : htF2Add u u = htF2Zero n := by
  funext i; exact Bool.xor_self (u i)

theorem htF2Add_zero {n : Nat} (u : BitVecF2 n) : htF2Add u (htF2Zero n) = u := by
  funext i; exact Bool.xor_false (u i)

theorem htF2Dot_comm {n : Nat} (u v : BitVecF2 n) : htF2Dot u v = htF2Dot v u :=
  htFinXorSum_congr (fun i => Bool.and_comm (u i) (v i))

theorem htF2Dot_zero_left {n : Nat} (v : BitVecF2 n) : htF2Dot (htF2Zero n) v = false :=
  htFinXorSum_eq_false (fun _ => rfl)

theorem htF2Dot_zero_right {n : Nat} (u : BitVecF2 n) : htF2Dot u (htF2Zero n) = false := by
  rw [htF2Dot_comm]; exact htF2Dot_zero_left u

theorem htF2Dot_add_right {n : Nat} (u v w : BitVecF2 n) :
    htF2Dot u (htF2Add v w) = xor (htF2Dot u v) (htF2Dot u w) := by
  unfold htF2Dot htF2Add
  rw [← htFinXorSum_xor]
  apply htFinXorSum_congr
  intro i
  cases u i <;> cases v i <;> cases w i <;> rfl

theorem htF2Dot_add_left {n : Nat} (u v w : BitVecF2 n) :
    htF2Dot (htF2Add u v) w = xor (htF2Dot u w) (htF2Dot v w) := by
  rw [htF2Dot_comm, htF2Dot_add_right, htF2Dot_comm w u, htF2Dot_comm w v]

theorem htF2Dot_basis_left {n : Nat} (i : Fin n) (v : BitVecF2 n) :
    htF2Dot (htF2Basis i) v = v i := by
  unfold htF2Dot htF2Basis
  rw [htFinXorSum_congr (g := fun j => if j = i then v i else false)
    (fun j => by by_cases h : j = i <;> simp [h])]
  exact htFinXorSum_single i (v i)

theorem htF2Dot_basis_right {n : Nat} (u : BitVecF2 n) (i : Fin n) :
    htF2Dot u (htF2Basis i) = u i := by
  rw [htF2Dot_comm]; exact htF2Dot_basis_left i u

/-- Linear combination `∑_{j : Fin d} coeff j • B j` in `𝔽₂ⁿ`. -/
def htF2LinComb {d n : Nat} (coeff : Fin d → Bool) (B : Fin d → BitVecF2 n) : BitVecF2 n :=
  fun coord => htFinXorSum (fun j : Fin d => coeff j && B j coord)

theorem htF2LinComb_add {d n : Nat} (c1 c2 : Fin d → Bool) (B : Fin d → BitVecF2 n) :
    htF2LinComb (htF2Add c1 c2) B = htF2Add (htF2LinComb c1 B) (htF2LinComb c2 B) := by
  funext coord
  unfold htF2LinComb htF2Add
  rw [← htFinXorSum_xor]
  apply htFinXorSum_congr
  intro j
  cases c1 j <;> cases c2 j <;> cases B j coord <;> rfl

theorem htF2LinComb_basis {d n : Nat} (j : Fin d) (B : Fin d → BitVecF2 n) :
    htF2LinComb (htF2Basis j) B = B j := by
  funext coord
  unfold htF2LinComb htF2Basis
  rw [htFinXorSum_congr (g := fun i : Fin d => if i = j then B j coord else false)
    (fun i => by by_cases h : i = j <;> simp [h])]
  exact htFinXorSum_single j (B j coord)

theorem htF2Dot_linComb_right {d n : Nat} (u : BitVecF2 n) (coeff : Fin d → Bool)
    (B : Fin d → BitVecF2 n) :
    htF2Dot u (htF2LinComb coeff B) = htFinXorSum (fun j : Fin d => coeff j && htF2Dot u (B j)) := by
  unfold htF2Dot htF2LinComb
  calc htFinXorSum (fun coord => u coord && htFinXorSum (fun j => coeff j && B j coord))
      = htFinXorSum (fun coord => htFinXorSum (fun j => u coord && (coeff j && B j coord))) := by
          apply htFinXorSum_congr
          intro coord
          exact (htFinXorSum_and_left (u coord) _).symm
    _ = htFinXorSum (fun j => htFinXorSum (fun coord => u coord && (coeff j && B j coord))) :=
          htFinXorSum_comm _
    _ = htFinXorSum (fun j => htFinXorSum (fun coord => coeff j && (u coord && B j coord))) := by
          apply htFinXorSum_congr
          intro j
          apply htFinXorSum_congr
          intro coord
          cases u coord <;> cases coeff j <;> cases B j coord <;> rfl
    _ = htFinXorSum (fun j => coeff j && htFinXorSum (fun coord => u coord && B j coord)) := by
          apply htFinXorSum_congr
          intro j
          exact htFinXorSum_and_left (coeff j) _

theorem htF2Dot_linComb_left {d n : Nat} (coeff : Fin d → Bool)
    (B : Fin d → BitVecF2 n) (v : BitVecF2 n) :
    htF2Dot (htF2LinComb coeff B) v = htFinXorSum (fun j : Fin d => coeff j && htF2Dot (B j) v) := by
  rw [htF2Dot_comm, htF2Dot_linComb_right]
  apply htFinXorSum_congr
  intro j
  rw [htF2Dot_comm]

/-- Linear independence of `d` vectors in `𝔽₂ⁿ`. -/
def htF2Indep {d n : Nat} (B : Fin d → BitVecF2 n) : Prop :=
  ∀ coeff : Fin d → Bool, htF2LinComb coeff B = htF2Zero n → coeff = htF2Zero d

theorem htF2Indep_standard (n : Nat) : htF2Indep (htF2Basis (n := n)) := by
  intro coeff hzero
  funext i
  have hi := congrFun hzero i
  unfold htF2LinComb htF2Basis htF2Zero at hi
  rw [htFinXorSum_congr (g := fun j : Fin n => if j = i then coeff i else false)
    (fun j => by by_cases h : j = i <;> simp [h, Ne.symm])] at hi
  rwa [htFinXorSum_single] at hi

/-- **Constructive 1-Equation Hyperplane Restriction Lemma over `𝔽₂`**:
    Given `d + 1` linearly independent vectors `B` in `𝔽₂ⁿ` and ANY linear functional `L`,
    constructs `d` linearly independent vectors `B'` in `span(B)` all annihilated by `L`
    (hence preserving every previous linear constraint vanishing on `B`). -/
theorem htF2_hyperplane_restrict_indep {d n : Nat}
    (B : Fin (d + 1) → BitVecF2 n) (hind : htF2Indep B)
    (L : BitVecF2 n → Bool) (hL_add : ∀ u v, L (htF2Add u v) = xor (L u) (L v)) :
    ∃ B' : Fin d → BitVecF2 n,
      htF2Indep B' ∧
      (∀ j : Fin d, L (B' j) = false) ∧
      (∀ (M : BitVecF2 n → Bool), (∀ u v, M (htF2Add u v) = xor (M u) (M v)) →
        (∀ i : Fin (d + 1), M (B i) = false) → ∀ j : Fin d, M (B' j) = false) := by
  cases hfind : htFindTrueFin (fun i : Fin (d + 1) => L (B i)) with
  | none =>
      have hall0 : ∀ i : Fin (d + 1), L (B i) = false := htFindTrueFin_none hfind
      refine ⟨fun j => B j.castSucc, ?_, fun j => hall0 j.castSucc, fun M _ hM j => hM j.castSucc⟩
      intro coeff hzero
      let cExt : Fin (d + 1) → Bool := htSnoc false coeff
      have hcomb : htF2LinComb cExt B = htF2Zero n := by
        funext coord
        have hc := congrFun hzero coord
        unfold htF2LinComb at hc ⊢
        simp only [htFinXorSum, cExt, htSnoc_castSucc, htSnoc_last,
          Bool.false_and, Bool.xor_false]
        exact hc
      have hcz := hind cExt hcomb
      funext j
      have hj := congrFun hcz j.castSucc
      simpa [cExt, htF2Zero] using hj
  | some j0 =>
      have hj0_true : L (B j0) = true := htFindTrueFin_some hfind
      let B' : Fin d → BitVecF2 n := fun j =>
        if L (B (htSuccAbove j0 j)) then htF2Add (B (htSuccAbove j0 j)) (B j0)
        else B (htSuccAbove j0 j)
      refine ⟨B', ?_, ?_, ?_⟩
      · intro coeff hzero
        let c0 : Bool := htFinXorSum (fun j : Fin d => coeff j && L (B (htSuccAbove j0 j)))
        let cExt : Fin (d + 1) → Bool := fun i =>
          if h : i = j0 then c0 else coeff (htPredAbove j0 i h)
        have hcomb : htF2LinComb cExt B = htF2Zero n := by
          funext coord
          have hc := congrFun hzero coord
          unfold htF2LinComb at hc ⊢
          rw [htFinXorSum_split_at j0]
          simp only [cExt, ↓reduceDIte]
          have htail : htFinXorSum (fun j : Fin d =>
              (if h : htSuccAbove j0 j = j0 then c0 else coeff (htPredAbove j0 (htSuccAbove j0 j) h)) &&
                B (htSuccAbove j0 j) coord) =
              htFinXorSum (fun j : Fin d => coeff j && B (htSuccAbove j0 j) coord) := by
            apply htFinXorSum_congr
            intro j
            rw [htDite_neg (htSuccAbove_ne j0 j), htPredAbove_succAbove]
          rw [htail]
          have hc0_mul : (c0 && B j0 coord) =
              htFinXorSum (fun j : Fin d => coeff j && (L (B (htSuccAbove j0 j)) && B j0 coord)) := by
            unfold c0
            rw [Bool.and_comm, ← htFinXorSum_and_left]
            apply htFinXorSum_congr
            intro j
            cases coeff j <;> cases L (B (htSuccAbove j0 j)) <;> cases B j0 coord <;> rfl
          rw [hc0_mul, ← htFinXorSum_xor]
          have hmatch : htFinXorSum (fun j : Fin d =>
              xor (coeff j && (L (B (htSuccAbove j0 j)) && B j0 coord))
                  (coeff j && B (htSuccAbove j0 j) coord)) =
              htFinXorSum (fun j : Fin d => coeff j && B' j coord) := by
            apply htFinXorSum_congr
            intro j
            simp only [B']
            cases hL : L (B (htSuccAbove j0 j))
            · simp
            · simp only [↓reduceIte, htF2Add]
              cases coeff j <;> cases B (htSuccAbove j0 j) coord <;> cases B j0 coord <;> rfl
          rw [hmatch]
          exact hc
        have hcz := hind cExt hcomb
        funext j
        have hj := congrFun hcz (htSuccAbove j0 j)
        simp only [cExt, htDite_neg (htSuccAbove_ne j0 j), htPredAbove_succAbove, htF2Zero] at hj
        exact hj
      · intro j
        simp only [B']
        cases hL : L (B (htSuccAbove j0 j))
        · exact hL
        · simp only [↓reduceIte, hL_add, hL, hj0_true]; rfl
      · intro M hM_add hM j
        simp only [B']
        cases L (B (htSuccAbove j0 j))
        · exact hM (htSuccAbove j0 j)
        · simp only [↓reduceIte, hM_add, hM (htSuccAbove j0 j), hM j0]; rfl

/-- **Constructive Rank-Nullity Kernel Basis Theorem over `𝔽₂` (`htF2_kernel_indep_basis`)**:
    For ANY `m ≤ d`, ANY `d` linearly independent vectors `B` in `𝔽₂ⁿ`, and ANY `m` linear
    functionals `Ls : Fin m → (BitVecF2 n → Bool)`, constructs `d - m` linearly independent
    vectors in `span(B)` annihilated by ALL `m` functionals. -/
theorem htF2_kernel_indep_basis {n : Nat} :
    ∀ (m d : Nat), m ≤ d →
      ∀ (B : Fin d → BitVecF2 n), htF2Indep B →
      ∀ (Ls : Fin m → (BitVecF2 n → Bool)),
      (∀ i u v, Ls i (htF2Add u v) = xor (Ls i u) (Ls i v)) →
      ∃ B' : Fin (d - m) → BitVecF2 n,
        htF2Indep B' ∧ ∀ (i : Fin m) (j : Fin (d - m)), Ls i (B' j) = false
  | 0, d, _, B, hind, _, _ => ⟨B, hind, fun i => Fin.elim0 i⟩
  | m + 1, 0, hmd, _, _, _, _ => absurd hmd (Nat.not_succ_le_zero m)
  | m + 1, d + 1, hmd, B, hind, Ls, hL_add => by
      have hmd' : m ≤ d := Nat.le_of_succ_le_succ hmd
      obtain ⟨B1, hind1, hLlast, hpres⟩ :=
        htF2_hyperplane_restrict_indep B hind (Ls (Fin.last m)) (hL_add (Fin.last m))
      -- Restrict to the remaining `m` functionals on `d` vectors `B1`, keeping `Ls (Fin.last m) = 0`.
      have ih_rec : ∀ (k : Nat), k ≤ d →
          ∀ (C : Fin d → BitVecF2 n), htF2Indep C →
          (∀ j : Fin d, Ls (Fin.last m) (C j) = false) →
          ∀ (Ms : Fin k → (BitVecF2 n → Bool)),
          (∀ i u v, Ms i (htF2Add u v) = xor (Ms i u) (Ms i v)) →
          ∃ C' : Fin (d - k) → BitVecF2 n,
            htF2Indep C' ∧
            (∀ j : Fin (d - k), Ls (Fin.last m) (C' j) = false) ∧
            (∀ (i : Fin k) (j : Fin (d - k)), Ms i (C' j) = false) := by
        intro k
        induction k with
        | zero =>
            intro _ C hC hLast _ _
            exact ⟨C, hC, hLast, fun i => Fin.elim0 i⟩
        | succ k ihk =>
            intro hk C hC hLast Ms hMs
            obtain ⟨Cpre, hCpre_ind, hCpre_last, hCpre_ms⟩ :=
              ihk (Nat.le_of_succ_le hk) C hC hLast (fun i => Ms i.castSucc)
                (fun i => hMs i.castSucc)
            have hdk : d - k = (d - (k + 1)) + 1 := by omega
            let Cpre' : Fin ((d - (k + 1)) + 1) → BitVecF2 n :=
              fun idx => Cpre ⟨idx.val, by omega⟩
            have hCpre'_ind : htF2Indep Cpre' := by
              intro coeff hzero
              let c2 : Fin (d - k) → Bool := fun idx => coeff ⟨idx.val, by omega⟩
              have hcomb : htF2LinComb c2 Cpre = htF2Zero n := by
                funext coord
                have hc := congrFun hzero coord
                have heq_sum : ∀ {a b : Nat} (hab : a = b) (f : Fin b → Bool),
                    htFinXorSum (fun i : Fin a => f ⟨i.val, hab ▸ i.isLt⟩) = htFinXorSum f := by
                  intro a b hab f; subst hab; rfl
                have h := heq_sum hdk.symm (fun idx : Fin (d - k) => c2 idx && Cpre idx coord)
                exact h.symm.trans hc
              have hcz := hCpre_ind c2 hcomb
              funext idx
              have := congrFun hcz ⟨idx.val, by omega⟩
              simpa [c2, htF2Zero] using this
            obtain ⟨Cfin, hCfin_ind, hCfin_lastM, hCfin_pres⟩ :=
              htF2_hyperplane_restrict_indep Cpre' hCpre'_ind (Ms (Fin.last k)) (hMs (Fin.last k))
            refine ⟨Cfin, hCfin_ind, ?_, ?_⟩
            · exact hCfin_pres (Ls (Fin.last m)) (hL_add (Fin.last m))
                (fun idx => hCpre_last ⟨idx.val, by omega⟩)
            · intro i j
              refine Fin.lastCases (hCfin_lastM j) (fun i' => ?_) i
              exact hCfin_pres (Ms i'.castSucc) (hMs i'.castSucc)
                (fun idx => hCpre_ms i' ⟨idx.val, by omega⟩) j
      obtain ⟨Bfin, hBfin_ind, hBfin_last, hBfin_pre⟩ :=
        ih_rec m hmd' B1 hind1 hLlast (fun i => Ls i.castSucc) (fun i => hL_add i.castSucc)
      have hsub : d + 1 - (m + 1) = d - m := Nat.succ_sub_succ d m
      let Bfin' : Fin (d + 1 - (m + 1)) → BitVecF2 n := fun j => Bfin ⟨j.val, by omega⟩
      refine ⟨Bfin', ?_, ?_⟩
      · intro coeff hzero
        let c2 : Fin (d - m) → Bool := fun j => coeff ⟨j.val, by omega⟩
        have hcomb : htF2LinComb c2 Bfin = htF2Zero n := by
          funext coord
          have hc := congrFun hzero coord
          have heq_sum : ∀ {a b : Nat} (hab : a = b) (f : Fin b → Bool),
              htFinXorSum (fun i : Fin a => f ⟨i.val, hab ▸ i.isLt⟩) = htFinXorSum f := by
            intro a b hab f; subst hab; rfl
          have h := heq_sum hsub (fun j : Fin (d - m) => c2 j && Bfin j coord)
          exact h.symm.trans hc
        have hcz := hBfin_ind c2 hcomb
        funext j
        have := congrFun hcz ⟨j.val, by omega⟩
        simpa [c2, htF2Zero] using this
      · intro i j
        refine Fin.lastCases (hBfin_last ⟨j.val, by omega⟩) (fun i' => hBfin_pre i' ⟨j.val, by omega⟩) i

/-- Constructive enumeration of all `2^n` vectors in `𝔽₂ⁿ`. -/
def allBitVecs : (n : Nat) → List (BitVecF2 n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allBitVecs n).map (fun v => htSnoc false v) ++
      (allBitVecs n).map (fun v => htSnoc true v)

theorem allBitVecs_length : ∀ n : Nat, (allBitVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [allBitVecs, List.length_append, List.length_map, allBitVecs_length n,
        Nat.pow_succ, Nat.mul_two]

theorem mem_allBitVecs : ∀ {n : Nat} (v : BitVecF2 n), v ∈ allBitVecs n
  | 0, v => by
      simp only [allBitVecs, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, v => by
      simp only [allBitVecs, List.mem_append, List.mem_map]
      cases hlast : v (Fin.last n) with
      | false =>
          left
          refine ⟨fun i => v i.castSucc, mem_allBitVecs _, ?_⟩
          funext i
          refine Fin.lastCases ?_ (fun j => by simp) i
          simp [hlast]
      | true =>
          right
          refine ⟨fun i => v i.castSucc, mem_allBitVecs _, ?_⟩
          funext i
          refine Fin.lastCases ?_ (fun j => by simp) i
          simp [hlast]

private theorem htList_nodup_map {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, htList_nodup_map hinj hc.2⟩
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
      exact hc.1 (hinj hfx ▸ hx)

private theorem htList_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      cases p a with
      | false => exact htList_nodup_filter p hc.2
      | true =>
          simp only [↓reduceIte, List.nodup_cons]
          exact ⟨fun hmem => hc.1 (List.mem_filter.mp hmem).1, htList_nodup_filter p hc.2⟩

private theorem htList_nodup_append {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ a ∈ l1, a ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: tl, l2, h1, h2, hdisj => by
      have hc := List.nodup_cons.mp h1
      simp only [List.cons_append, List.nodup_cons, List.mem_append]
      refine ⟨fun hmem => ?_,
        htList_nodup_append hc.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
      rcases hmem with htl | hl2
      · exact hc.1 htl
      · exact hdisj a List.mem_cons_self hl2

theorem allBitVecs_nodup : ∀ n : Nat, (allBitVecs n).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.Pairwise.nil⟩
  | n + 1 => by
      simp only [allBitVecs]
      have hinj : ∀ b : Bool,
          Function.Injective (fun v : BitVecF2 n => htSnoc b v) := by
        intro b v1 v2 heq
        funext i
        have hi := congrFun heq i.castSucc
        simpa using hi
      apply htList_nodup_append (htList_nodup_map (hinj false) (allBitVecs_nodup n))
        (htList_nodup_map (hinj true) (allBitVecs_nodup n))
      intro a ha1 ha2
      obtain ⟨v1, _, rfl⟩ := List.mem_map.mp ha1
      obtain ⟨v2, _, heq⟩ := List.mem_map.mp ha2
      have hlast := congrFun heq (Fin.last n)
      simp at hlast

/-- Exact count of `c`-bit strings satisfying predicate `p : BitVecF2 c → Bool`. -/
def countBoolVecs (c : Nat) (p : BitVecF2 c → Bool) : Nat :=
  ((allBitVecs c).filter p).length

/-- **Constructive Gram-Schmidt Dual-Basis Theorem over `𝔽₂` (`htF2_exists_dual_basis`)**:
    For EVERY `k` linearly independent vectors `G : Fin k → BitVecF2 c`, constructs a dual
    family `D : Fin k → BitVecF2 c` with `htF2Dot (G i) (D j) = decide (i = j)`. -/
theorem htF2_exists_dual_basis {c : Nat} :
    ∀ (k : Nat) (G : Fin k → BitVecF2 c), htF2Indep G →
      ∃ D : Fin k → BitVecF2 c, ∀ i j : Fin k, htF2Dot (G i) (D j) = decide (i = j)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, G, hind => by
      have hind_pre : htF2Indep (fun i : Fin k => G i.castSucc) := by
        intro coeff hzero
        let cExt : Fin (k + 1) → Bool := htSnoc false coeff
        have hcomb : htF2LinComb cExt G = htF2Zero c := by
          funext coord
          have hc := congrFun hzero coord
          unfold htF2LinComb at hc ⊢
          simp only [htFinXorSum, cExt, htSnoc_castSucc, htSnoc_last,
            Bool.false_and, Bool.xor_false]
          exact hc
        have hcz := hind cExt hcomb
        funext i
        have hi := congrFun hcz i.castSucc
        simpa [cExt, htF2Zero] using hi
      obtain ⟨Dpre, hDpre⟩ := htF2_exists_dual_basis k (fun i => G i.castSucc) hind_pre
      -- Construct `v = G(last k) ⊕ ∑_{j < k} ⟨G(last k), Dpre j⟩ • G j`, nonzero by independence.
      let a : Fin k → Bool := fun j => htF2Dot (G (Fin.last k)) (Dpre j)
      let v : BitVecF2 c := htF2Add (G (Fin.last k)) (htF2LinComb a (fun j => G j.castSucc))
      have hv_ne : v ≠ htF2Zero c := by
        intro hvz
        let cExt : Fin (k + 1) → Bool := htSnoc true a
        have hcomb : htF2LinComb cExt G = htF2Zero c := by
          funext coord
          have hc := congrFun hvz coord
          unfold htF2LinComb at hc ⊢
          simp only [htFinXorSum, cExt, htSnoc_castSucc, htSnoc_last, Bool.true_and]
          rw [Bool.xor_comm]
          exact hc
        have hcz := hind cExt hcomb
        have hlast := congrFun hcz (Fin.last k)
        simp [cExt, htF2Zero] at hlast
      -- Constructively find a coordinate `coord : Fin c` where `v coord = true`.
      have hcoord : ∃ coord : Fin c, v coord = true := by
        cases hft : htFindTrueFin v with
        | some coord => exact ⟨coord, htFindTrueFin_some hft⟩
        | none =>
            exfalso
            apply hv_ne
            funext i
            exact htFindTrueFin_none hft i
      obtain ⟨coord, hvc⟩ := hcoord
      let e : BitVecF2 c := htF2Basis coord
      let b : Fin k → Bool := fun j => htF2Dot (G j.castSucc) e
      let dLast : BitVecF2 c := htF2Add e (htF2LinComb b Dpre)
      have hdLast_pre : ∀ i : Fin k, htF2Dot (G i.castSucc) dLast = false := by
        intro i
        simp only [dLast, htF2Dot_add_right, htF2Dot_linComb_right]
        have hsum : htFinXorSum (fun j : Fin k => b j && htF2Dot (G i.castSucc) (Dpre j)) = b i := by
          rw [htFinXorSum_congr (g := fun j : Fin k => if j = i then b i else false)
            (fun j => by
              rw [hDpre i j]
              by_cases h : j = i
              · subst h; simp
              · have h' : i ≠ j := fun hc => h hc.symm
                simp [h, h'])]
          exact htFinXorSum_single i (b i)
        rw [hsum]
        exact Bool.xor_self (b i)
      have hdLast_last : htF2Dot (G (Fin.last k)) dLast = true := by
        have hdot_v : htF2Dot v e = true := by rw [htF2Dot_basis_right]; exact hvc
        calc htF2Dot (G (Fin.last k)) dLast
            = xor (htF2Dot (G (Fin.last k)) e)
                (htFinXorSum (fun j : Fin k => b j && a j)) := by
                  simp only [dLast, htF2Dot_add_right, htF2Dot_linComb_right, a]
          _ = xor (htF2Dot (G (Fin.last k)) e)
                (htFinXorSum (fun j : Fin k => a j && htF2Dot (G j.castSucc) e)) := by
                  congr 1
                  apply htFinXorSum_congr
                  intro j; exact Bool.and_comm (b j) (a j)
          _ = htF2Dot v e := by
                  simp only [v, htF2Dot_add_left, htF2Dot_linComb_left]
          _ = true := hdot_v
      let D : Fin (k + 1) → BitVecF2 c :=
        htSnoc dLast (fun j => if a j then htF2Add (Dpre j) dLast else Dpre j)
      refine ⟨D, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [D, hdLast_last]
        · simp [D, hdLast_pre i', Fin.castSucc_ne_last i']
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [D, htSnoc_castSucc, (Fin.castSucc_ne_last j').symm, decide_false]
          cases ha : a j' with
          | false => exact ha
          | true =>
              simp only [↓reduceIte, htF2Dot_add_right, hdLast_last]
              change xor (a j') true = false
              rw [ha]; rfl
        · simp only [D, htSnoc_castSucc, Fin.castSucc_inj]
          cases a j' with
          | false => exact hDpre i' j'
          | true => simp only [↓reduceIte, htF2Dot_add_right, hdLast_pre i', Bool.xor_false, hDpre i' j']

/-- **Exact `Z`-Stabilizer Kernel Cardinality (`htF2_kernel_count_eq`)**:
    For ANY `k` linearly independent vectors `G : Fin k → BitVecF2 c` (`k ≤ c`), the number of
    computational-basis strings `x ∈ {0,1}^c` orthogonal to ALL `G i` is **EXACTLY `2 ^ (c - k)`**. -/
theorem htF2_kernel_count_eq {c k : Nat} (G : Fin k → BitVecF2 c) (hind : htF2Indep G) :
    k ≤ c ∧
    countBoolVecs c (fun x => (List.finRange k).all (fun i => !(htF2Dot (G i) x))) =
      2 ^ (c - k) := by
  obtain ⟨D, hD⟩ := htF2_exists_dual_basis k G hind
  let evalG : BitVecF2 c → BitVecF2 k := fun x i => htF2Dot (G i) x
  have hevalG_add : ∀ x y, evalG (htF2Add x y) = htF2Add (evalG x) (evalG y) := by
    intro x y; funext i; exact htF2Dot_add_right (G i) x y
  have hevalG_dual : ∀ y : BitVecF2 k, evalG (htF2LinComb y D) = y := by
    intro y; funext i
    simp only [evalG, htF2Dot_linComb_right]
    rw [htFinXorSum_congr (g := fun j : Fin k => if j = i then y i else false)
      (fun j => by
        rw [hD i j]
        by_cases h : j = i
        · subst h; simp
        · have h' : i ≠ j := fun hc => h hc.symm
          simp [h, h'])]
    exact htFinXorSum_single i (y i)
  -- Every fiber `{x | evalG x = y}` has the EXACT same cardinality as `ker(evalG)` via `x ↦ x ⊕ linComb y D`.
  have hfiber_eq : ∀ y : BitVecF2 k,
      ((allBitVecs c).filter (fun x => decide (evalG x = y))).length =
      ((allBitVecs c).filter (fun x => decide (evalG x = htF2Zero k))).length := by
    intro y
    let shift : BitVecF2 c := htF2LinComb y D
    have hshift : evalG shift = y := hevalG_dual y
    apply htList_length_eq_of_bijection
      (htList_nodup_filter _ (allBitVecs_nodup c))
      (htList_nodup_filter _ (allBitVecs_nodup c))
      (fun x => htF2Add x shift) (fun x => htF2Add x shift)
    · intro x hx
      have hx_eq : evalG x = y := of_decide_eq_true (List.mem_filter.mp hx).2
      refine ⟨List.mem_filter.mpr ⟨mem_allBitVecs _, decide_eq_true ?_⟩, ?_⟩
      · rw [hevalG_add, hx_eq, hshift, htF2Add_self]
      · rw [htF2Add_assoc, htF2Add_self, htF2Add_zero]
    · intro x hx
      have hx_eq : evalG x = htF2Zero k := of_decide_eq_true (List.mem_filter.mp hx).2
      refine ⟨List.mem_filter.mpr ⟨mem_allBitVecs _, decide_eq_true ?_⟩, ?_⟩
      · rw [hevalG_add, hx_eq, hshift, htF2Add_comm, htF2Add_zero]
      · rw [htF2Add_assoc, htF2Add_self, htF2Add_zero]
  -- Partition `allBitVecs c` across all `2^k` fibers `y ∈ allBitVecs k`:
  have hpart : ∀ (Ys : List (BitVecF2 k)), Ys.Nodup →
      (Ys.flatMap (fun y => (allBitVecs c).filter (fun x => decide (evalG x = y)))).length =
        Ys.length * ((allBitVecs c).filter (fun x => decide (evalG x = htF2Zero k))).length := by
    intro Ys _
    exact htList_length_flatMap_const Ys _ _ hfiber_eq
  let allFibers := (allBitVecs k).flatMap (fun y => (allBitVecs c).filter (fun x => decide (evalG x = y)))
  have hall_eq : allFibers.length = (allBitVecs c).length := by
    have hnd_fib : allFibers.Nodup := by
      have hgen : ∀ (Ys : List (BitVecF2 k)), Ys.Nodup →
          (Ys.flatMap (fun y => (allBitVecs c).filter (fun x => decide (evalG x = y)))).Nodup := by
        intro Ys hnd
        induction Ys with
        | nil => exact List.Pairwise.nil
        | cons y tl ih =>
            have hc := List.nodup_cons.mp hnd
            simp only [List.flatMap_cons]
            apply htList_nodup_append (htList_nodup_filter _ (allBitVecs_nodup c)) (ih hc.2)
            intro x hx1 hx2
            have hxy : evalG x = y := of_decide_eq_true (List.mem_filter.mp hx1).2
            obtain ⟨y', hy', hxy'⟩ := List.mem_flatMap.mp hx2
            have hxy'_eq : evalG x = y' := of_decide_eq_true (List.mem_filter.mp hxy').2
            exact hc.1 ((hxy.symm.trans hxy'_eq) ▸ hy')
      exact hgen (allBitVecs k) (allBitVecs_nodup k)
    apply htList_length_eq_of_bijection hnd_fib (allBitVecs_nodup c) id id
    · intro x _; exact ⟨mem_allBitVecs x, rfl⟩
    · intro x _
      refine ⟨List.mem_flatMap.mpr ⟨evalG x, mem_allBitVecs (evalG x),
        List.mem_filter.mpr ⟨mem_allBitVecs x, decide_eq_true rfl⟩⟩, rfl⟩
  have hmul_eq : 2 ^ k * ((allBitVecs c).filter (fun x => decide (evalG x = htF2Zero k))).length = 2 ^ c := by
    rw [← allBitVecs_length k, ← hpart (allBitVecs k) (allBitVecs_nodup k), hall_eq, allBitVecs_length c]
  have hker_pos : 0 < ((allBitVecs c).filter (fun x => decide (evalG x = htF2Zero k))).length := by
    apply List.length_pos_of_mem (a := htF2Zero c)
    refine List.mem_filter.mpr ⟨mem_allBitVecs _, decide_eq_true ?_⟩
    funext i; exact htF2Dot_zero_right (G i)
  have hkc : k ≤ c := by
    have hpow_le : 2 ^ k ≤ 2 ^ c := by
      have hge := Nat.le_mul_of_pos_right (2 ^ k) hker_pos
      omega
    by_cases hle : k ≤ c
    · exact hle
    · exfalso
      have hgt : 2 ^ c < 2 ^ k := htTwoPow_lt_of_lt (by omega)
      omega
  have hpred_eq : (fun x : BitVecF2 c => (List.finRange k).all (fun i => !(htF2Dot (G i) x))) =
      (fun x : BitVecF2 c => decide (evalG x = htF2Zero k)) := by
    funext x
    by_cases h : evalG x = htF2Zero k
    · rw [decide_eq_true h]
      apply List.all_eq_true.mpr
      intro i _
      have hi := congrFun h i
      simp [evalG, htF2Zero] at hi
      simp [hi]
    · rw [decide_eq_false h]
      cases hall : (List.finRange k).all (fun i => !(htF2Dot (G i) x)) with
      | false => rfl
      | true =>
          exfalso
          apply h
          funext i
          have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
          simp only [Bool.not_eq_true'] at hi
          exact hi
  refine ⟨hkc, ?_⟩
  unfold countBoolVecs
  rw [hpred_eq]
  have hpow_split : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hpow_split] at hmul_eq
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hmul_eq

/-! #### Symplectic Space `(𝔽₂²ᶜ, ω)` & Theorem 1.4(1) Double-Intersection Bound -/

/-- Symplectic phase-space vector `(x, z) ∈ 𝔽₂ᶜ × 𝔽₂ᶜ` representing a `c`-qubit Pauli operator. -/
abbrev SympVec (c : Nat) := BitVecF2 c × BitVecF2 c

def sympZero (c : Nat) : SympVec c := (htF2Zero c, htF2Zero c)

def sympAdd {c : Nat} (u v : SympVec c) : SympVec c := (htF2Add u.1 v.1, htF2Add u.2 v.2)

/-- Canonical `𝔽₂`-symplectic form `ω((x, z), (x', z')) = x · z' ⊕ z · x'`. -/
def sympForm {c : Nat} (u v : SympVec c) : Bool :=
  xor (htF2Dot u.1 v.2) (htF2Dot u.2 v.1)

theorem sympForm_self {c : Nat} (u : SympVec c) : sympForm u u = false := by
  unfold sympForm
  rw [htF2Dot_comm u.2 u.1]
  exact Bool.xor_self _

theorem sympForm_symm {c : Nat} (u v : SympVec c) : sympForm u v = sympForm v u := by
  unfold sympForm
  rw [htF2Dot_comm u.1 v.2, htF2Dot_comm u.2 v.1, Bool.xor_comm]

theorem sympForm_add_right {c : Nat} (u v w : SympVec c) :
    sympForm u (sympAdd v w) = xor (sympForm u v) (sympForm u w) := by
  unfold sympForm sympAdd
  rw [htF2Dot_add_right, htF2Dot_add_right]
  cases htF2Dot u.1 v.2 <;> cases htF2Dot u.1 w.2 <;>
    cases htF2Dot u.2 v.1 <;> cases htF2Dot u.2 w.1 <;> rfl

theorem sympForm_add_left {c : Nat} (u v w : SympVec c) :
    sympForm (sympAdd u v) w = xor (sympForm u w) (sympForm v w) := by
  rw [sympForm_symm, sympForm_add_right, sympForm_symm w u, sympForm_symm w v]

/-- Membership in the computational-basis `Z`-Lagrangian `Z_0 = {(0, z) : z ∈ 𝔽₂ᶜ}`. -/
def sympInZ0 {c : Nat} (u : SympVec c) : Prop := u.1 = htF2Zero c

theorem sympForm_eq_false_of_inZ0 {c : Nat} {u v : SympVec c}
    (hu : sympInZ0 u) (hv : sympInZ0 v) : sympForm u v = false := by
  unfold sympInZ0 at hu hv
  simp only [sympForm, hu, hv, htF2Dot_zero_left, htF2Dot_zero_right, Bool.xor_false]

/-- Embed `SympVec c` into `BitVecF2 (2 * c)` and project back (exact linear isomorphism). -/
def sympToFlat {c : Nat} (u : SympVec c) : BitVecF2 (c + c) :=
  fun i => if h : i.val < c then u.1 ⟨i.val, h⟩ else u.2 ⟨i.val - c, by omega⟩

def flatToSymp {c : Nat} (v : BitVecF2 (c + c)) : SympVec c :=
  (fun i => v ⟨i.val, by omega⟩, fun i => v ⟨c + i.val, by omega⟩)

theorem flatToSymp_sympToFlat {c : Nat} (u : SympVec c) :
    flatToSymp (sympToFlat u) = u := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [flatToSymp, sympToFlat]
  · simp only [flatToSymp, sympToFlat]
    have hnot : ¬ (c + i.val < c) := by omega
    rw [htDite_neg hnot]
    exact congrArg u.2 (Fin.ext (by simp only; omega))

theorem sympToFlat_flatToSymp {c : Nat} (v : BitVecF2 (c + c)) :
    sympToFlat (flatToSymp v) = v := by
  funext i
  simp only [sympToFlat, flatToSymp]
  by_cases h : i.val < c
  · rw [htDite_pos h]
  · rw [htDite_neg h]
    exact congrArg v (Fin.ext (by simp only; omega))

theorem sympToFlat_add {c : Nat} (u v : SympVec c) :
    sympToFlat (sympAdd u v) = htF2Add (sympToFlat u) (sympToFlat v) := by
  funext i
  simp only [sympToFlat, sympAdd, htF2Add]
  by_cases h : i.val < c <;> simp [h]

theorem flatToSymp_add {c : Nat} (u v : BitVecF2 (c + c)) :
    flatToSymp (htF2Add u v) = sympAdd (flatToSymp u) (flatToSymp v) := by
  refine Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

/-- Linear combination in `SympVec c`. -/
def sympLinComb {d c : Nat} (coeff : Fin d → Bool) (B : Fin d → SympVec c) : SympVec c :=
  (htF2LinComb coeff (fun j => (B j).1), htF2LinComb coeff (fun j => (B j).2))

theorem sympToFlat_linComb {d c : Nat} (coeff : Fin d → Bool) (B : Fin d → SympVec c) :
    sympToFlat (sympLinComb coeff B) = htF2LinComb coeff (fun j => sympToFlat (B j)) := by
  funext i
  simp only [sympToFlat, sympLinComb, htF2LinComb]
  by_cases h : i.val < c <;> simp [h]

theorem sympLinComb_add {d c : Nat} (c1 c2 : Fin d → Bool) (B : Fin d → SympVec c) :
    sympLinComb (htF2Add c1 c2) B = sympAdd (sympLinComb c1 B) (sympLinComb c2 B) :=
  Prod.ext (htF2LinComb_add c1 c2 _) (htF2LinComb_add c1 c2 _)

theorem sympLinComb_basis {d c : Nat} (j : Fin d) (B : Fin d → SympVec c) :
    sympLinComb (htF2Basis j) B = B j :=
  Prod.ext (htF2LinComb_basis j _) (htF2LinComb_basis j _)

theorem sympForm_linComb_right {d c : Nat} (u : SympVec c) (coeff : Fin d → Bool)
    (B : Fin d → SympVec c) :
    sympForm u (sympLinComb coeff B) = htFinXorSum (fun j => coeff j && sympForm u (B j)) := by
  unfold sympForm sympLinComb
  rw [htF2Dot_linComb_right, htF2Dot_linComb_right, ← htFinXorSum_xor]
  apply htFinXorSum_congr
  intro j
  cases coeff j <;> cases htF2Dot u.1 (B j).2 <;> cases htF2Dot u.2 (B j).1 <;> rfl

/-- Linear independence, span, and isotropy in `(𝔽₂²ᶜ, ω)`. -/
def sympIndep {d c : Nat} (B : Fin d → SympVec c) : Prop :=
  ∀ coeff : Fin d → Bool, sympLinComb coeff B = sympZero c → coeff = htF2Zero d

def sympInSpan {d c : Nat} (B : Fin d → SympVec c) (w : SympVec c) : Prop :=
  ∃ coeff : Fin d → Bool, sympLinComb coeff B = w

def sympIsIsotropic {d c : Nat} (B : Fin d → SympVec c) : Prop :=
  ∀ i j : Fin d, sympForm (B i) (B j) = false

theorem sympIndep_iff_flat {d c : Nat} (B : Fin d → SympVec c) :
    sympIndep B ↔ htF2Indep (fun j => sympToFlat (B j)) := by
  constructor
  · intro hind coeff hzero
    apply hind coeff
    have hflat : sympToFlat (sympLinComb coeff B) = sympToFlat (sympZero c) := by
      rw [sympToFlat_linComb, hzero]
      funext i; simp only [sympToFlat, sympZero, htF2Zero]; split <;> rfl
    have := congrArg flatToSymp hflat
    rwa [flatToSymp_sympToFlat, flatToSymp_sympToFlat] at this
  · intro hind coeff hzero
    apply hind coeff
    rw [← sympToFlat_linComb, hzero]
    funext i; simp only [sympToFlat, sympZero, htF2Zero]; split <;> rfl

/-- A symplectic linear operator `M ∈ Sp(2c, 𝔽₂)` (the symplectic representation of ANY `c`-qubit
    Clifford unitary `C ∈ Cl_c`). -/
structure SympMap (c : Nat) where
  apply : SympVec c → SympVec c
  inv : SympVec c → SympVec c
  apply_add : ∀ u v, apply (sympAdd u v) = sympAdd (apply u) (apply v)
  left_inv : ∀ u, inv (apply u) = u
  right_inv : ∀ u, apply (inv u) = u
  preserves_form : ∀ u v, sympForm (apply u) (apply v) = sympForm u v

theorem SympMap.apply_zero {c : Nat} (M : SympMap c) : M.apply (sympZero c) = sympZero c := by
  have hz : sympAdd (sympZero c) (sympZero c) = sympZero c :=
    Prod.ext (htF2Add_zero (htF2Zero c)) (htF2Add_zero (htF2Zero c))
  have h := M.apply_add (sympZero c) (sympZero c)
  rw [hz] at h
  have hadd := congrArg (sympAdd (M.apply (sympZero c))) h
  have hself : sympAdd (M.apply (sympZero c)) (M.apply (sympZero c)) = sympZero c :=
    Prod.ext (htF2Add_self _) (htF2Add_self _)
  have hz2 : sympAdd (M.apply (sympZero c)) (sympZero c) = M.apply (sympZero c) :=
    Prod.ext (htF2Add_zero _) (htF2Add_zero _)
  rw [hself, hz2] at hadd
  exact hadd.symm

theorem SympMap.inv_add {c : Nat} (M : SympMap c) (u v : SympVec c) :
    M.inv (sympAdd u v) = sympAdd (M.inv u) (M.inv v) := by
  have h := congrArg M.inv (by rw [M.apply_add, M.right_inv, M.right_inv] :
    M.apply (sympAdd (M.inv u) (M.inv v)) = sympAdd u v)
  rw [M.left_inv] at h
  exact h.symm

theorem SympMap.inv_zero {c : Nat} (M : SympMap c) : M.inv (sympZero c) = sympZero c := by
  have h := congrArg M.inv M.apply_zero
  rw [M.left_inv] at h
  exact h.symm

theorem SympMap.inv_preserves_form {c : Nat} (M : SympMap c) (u v : SympVec c) :
    sympForm (M.inv u) (M.inv v) = sympForm u v := by
  rw [← M.preserves_form (M.inv u) (M.inv v), M.right_inv, M.right_inv]

/-- Canonical non-vacuous witnesses: identity and transversal Hadamard `H^{⊗c}` in `Sp(2c, 𝔽₂)`. -/
def SympMap.id (c : Nat) : SympMap c where
  apply := fun u => u
  inv := fun u => u
  apply_add := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  preserves_form := fun _ _ => rfl

def SympMap.hadamardAll (c : Nat) : SympMap c where
  apply := fun (x, z) => (z, x)
  inv := fun (x, z) => (z, x)
  apply_add := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  preserves_form := fun (x1, z1) (x2, z2) => by
    simp only [sympForm]
    exact Bool.xor_comm _ _

theorem SympMap.apply_linComb {d c : Nat} (M : SympMap c) (coeff : Fin d → Bool)
    (B : Fin d → SympVec c) :
    M.apply (sympLinComb coeff B) = sympLinComb coeff (fun j => M.apply (B j)) := by
  induction d with
  | zero => exact M.apply_zero
  | succ d ih =>
      have hsplit : ∀ (f : Fin (d + 1) → SympVec c),
          sympLinComb coeff f =
            sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) (fun i => f i.castSucc))
              (if coeff (Fin.last d) then f (Fin.last d) else sympZero c) := by
        intro f
        refine Prod.ext (funext fun coord => ?_) (funext fun coord => ?_)
        · simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero]
          cases coeff (Fin.last d) <;> rfl
        · simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero]
          cases coeff (Fin.last d) <;> rfl
      rw [hsplit B, M.apply_add, ih (fun i => coeff i.castSucc) (fun i => B i.castSucc),
        hsplit (fun j => M.apply (B j))]
      congr 1
      cases coeff (Fin.last d)
      · exact M.apply_zero
      · rfl

theorem SympMap.inv_linComb {d c : Nat} (M : SympMap c) (coeff : Fin d → Bool)
    (B : Fin d → SympVec c) :
    M.inv (sympLinComb coeff B) = sympLinComb coeff (fun j => M.inv (B j)) := by
  have h := congrArg M.inv (M.apply_linComb coeff (fun j => M.inv (B j)))
  simp only [M.right_inv, M.left_inv] at h
  exact h.symm

/-- Constructive decision procedure for membership in `span(B)` (`100%` Choice-free). -/
def sympInSpanDec {d c : Nat} (B : Fin d → SympVec c) (w : SympVec c) : Bool :=
  (allBitVecs d).any (fun coeff => decide (sympLinComb coeff B = w))

theorem sympInSpanDec_eq_true_iff {d c : Nat} (B : Fin d → SympVec c) (w : SympVec c) :
    sympInSpanDec B w = true ↔ sympInSpan B w := by
  unfold sympInSpanDec sympInSpan
  rw [List.any_eq_true]
  constructor
  · rintro ⟨coeff, _, heq⟩
    exact ⟨coeff, of_decide_eq_true heq⟩
  · rintro ⟨coeff, heq⟩
    exact ⟨coeff, mem_allBitVecs coeff, decide_eq_true heq⟩

/-- Appending a vector `w ∉ span(B)` to an independent family `B` preserves linear independence. -/
theorem sympIndep_snoc {d c : Nat} {B : Fin d → SympVec c} (hind : sympIndep B)
    {w : SympVec c} (hnot : ¬ sympInSpan B w) :
    sympIndep (htSnoc w B) := by
  intro coeff hzero
  have hsplit : sympLinComb coeff (htSnoc w B) =
      sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) B)
        (if coeff (Fin.last d) then w else sympZero c) := by
    refine Prod.ext (funext fun coord => ?_) (funext fun coord => ?_)
    · simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero,
        htSnoc_castSucc, htSnoc_last]
      cases coeff (Fin.last d) <;> rfl
    · simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero,
        htSnoc_castSucc, htSnoc_last]
      cases coeff (Fin.last d) <;> rfl
  rw [hsplit] at hzero
  cases hlast : coeff (Fin.last d) with
  | true =>
      exfalso
      simp only [hlast, ↓reduceIte] at hzero
      apply hnot
      refine ⟨fun i => coeff i.castSucc, ?_⟩
      have hadd := congrArg (fun x => sympAdd x w) hzero
      have hl : sympAdd (sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) B) w) w =
          sympLinComb (fun i : Fin d => coeff i.castSucc) B := by
        refine Prod.ext ?_ ?_ <;> (simp only [sympAdd]; rw [htF2Add_assoc, htF2Add_self, htF2Add_zero])
      have hr : sympAdd (sympZero c) w = w := by
        refine Prod.ext ?_ ?_ <;> (simp only [sympAdd, sympZero]; rw [htF2Add_comm]; exact htF2Add_zero _)
      rw [hl, hr] at hadd
      exact hadd
  | false =>
      simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hzero
      have hpre : sympLinComb (fun i : Fin d => coeff i.castSucc) B = sympZero c := by
        have hz : sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) B) (sympZero c) =
            sympLinComb (fun i : Fin d => coeff i.castSucc) B :=
          Prod.ext (htF2Add_zero _) (htF2Add_zero _)
        rwa [hz] at hzero
      have hcz := hind _ hpre
      funext i
      refine Fin.lastCases hlast (fun j => congrFun hcz j) i

/-- Pigeonhole dimension witness: if `A` has `d1` linearly independent vectors and `B` has `d2 < d1`
    vectors, then constructively some `A i ∉ span(B)`. -/
theorem symp_exists_outside_smaller_span {c d1 d2 : Nat} (hlt : d2 < d1)
    (A : Fin d1 → SympVec c) (hindA : sympIndep A) (B : Fin d2 → SympVec c) :
    ∃ i : Fin d1, ¬ sympInSpan B (A i) := by
  cases hfind : htFindTrueFin (fun i : Fin d1 => !(sympInSpanDec B (A i))) with
  | some i =>
      have ht := htFindTrueFin_some hfind
      simp only [Bool.not_eq_true'] at ht
      refine ⟨i, fun hsp => ?_⟩
      rw [(sympInSpanDec_eq_true_iff B (A i)).mpr hsp] at ht
      cases ht
  | none =>
      exfalso
      have hall_in : ∀ i : Fin d1, sympInSpan B (A i) := by
        intro i
        have hf := htFindTrueFin_none hfind i
        simp only [Bool.not_eq_false'] at hf
        exact (sympInSpanDec_eq_true_iff B (A i)).mp hf
      -- Every `sympLinComb coeff A` lies in `span(B)` (so in `(allBitVecs d2).map (sympLinComb · B)`).
      have hcomb_in : ∀ coeff : Fin d1 → Bool,
          sympLinComb coeff A ∈ (allBitVecs d2).map (fun cB => sympLinComb cB B) := by
        intro coeff
        have hsp : sympInSpan B (sympLinComb coeff A) := by
          clear hlt hindA hfind
          induction d1 with
          | zero =>
              refine ⟨htF2Zero d2, ?_⟩
              refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
                exact htFinXorSum_eq_false (fun _ => rfl)
          | succ d1 ih =>
              obtain ⟨cPre, hcPre⟩ := ih (fun i => A i.castSucc) (fun i => hall_in i.castSucc)
                (fun i => coeff i.castSucc)
              obtain ⟨cLast, hcLast⟩ := hall_in (Fin.last d1)
              refine ⟨if coeff (Fin.last d1) then htF2Add cPre cLast else cPre, ?_⟩
              have hsplit : sympLinComb coeff A =
                  sympAdd (sympLinComb (fun i : Fin d1 => coeff i.castSucc) (fun i => A i.castSucc))
                    (if coeff (Fin.last d1) then A (Fin.last d1) else sympZero c) := by
                refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
                  (simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero];
                   cases coeff (Fin.last d1) <;> rfl)
              rw [hsplit]
              cases coeff (Fin.last d1) with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hcPre]; exact (Prod.ext (htF2Add_zero _) (htF2Add_zero _)).symm
              | true =>
                  simp only [↓reduceIte, sympLinComb_add, hcPre, hcLast]
        obtain ⟨cB, hcB⟩ := hsp
        exact List.mem_map.mpr ⟨cB, mem_allBitVecs cB, hcB⟩
      have hinj_comb : ∀ c1 ∈ allBitVecs d1, ∀ c2 ∈ allBitVecs d1,
          sympLinComb c1 A = sympLinComb c2 A → c1 = c2 := by
        intro c1 _ c2 _ heq
        have hzero : sympLinComb (htF2Add c1 c2) A = sympZero c := by
          rw [sympLinComb_add, heq]
          exact Prod.ext (htF2Add_self _) (htF2Add_self _)
        have hadd0 := hindA (htF2Add c1 c2) hzero
        funext i
        have hi := congrFun hadd0 i
        simp only [htF2Add, htF2Zero] at hi
        cases h1 : c1 i <;> cases h2 : c2 i <;> simp [h1, h2] at hi <;> rfl
      have hlen := htList_length_le_of_inj (allBitVecs_nodup d1)
        (fun coeff => sympLinComb coeff A) hinj_comb (fun coeff _ => hcomb_in coeff)
      rw [allBitVecs_length, List.length_map, allBitVecs_length] at hlen
      have hpow_lt : 2 ^ d2 < 2 ^ d1 := htTwoPow_lt_of_lt hlt
      omega

/-- Constructively extend ANY isotropic basis `B` of dimension `d ≤ c` in `(𝔽₂²ᶜ, ω)` to a
    full `c`-dimensional Lagrangian `L` containing `span(B)`. -/
theorem htSymp_extend_isotropic_to_lagrangian {c : Nat} :
    ∀ (rem d : Nat), d + rem = c →
      ∀ (B : Fin d → SympVec c), sympIndep B → sympIsIsotropic B →
      ∃ L : Fin c → SympVec c,
        sympIndep L ∧ sympIsIsotropic L ∧ ∀ i : Fin d, sympInSpan L (B i)
  | 0, d, hdc, B, hind, hiso => by
      have hEq : d = c := by omega
      subst hEq
      exact ⟨B, hind, hiso, fun i => ⟨htF2Basis i, sympLinComb_basis i B⟩⟩
  | rem + 1, d, hdc, B, hind, hiso => by
      -- Build `B^⊥` in `𝔽₂^{2c}` via `htF2_kernel_indep_basis`: `2c - d` independent vectors.
      have hd2c : d ≤ c + c := by omega
      let Ls : Fin d → (BitVecF2 (c + c) → Bool) := fun i v => sympForm (B i) (flatToSymp v)
      have hL_add : ∀ i u v, Ls i (htF2Add u v) = xor (Ls i u) (Ls i v) := by
        intro i u v
        simp only [Ls, flatToSymp_add, sympForm_add_right]
      obtain ⟨PerpFlat, hPerpInd, hPerpZero⟩ :=
        htF2_kernel_indep_basis d (c + c) hd2c (htF2Basis (n := c + c))
          (htF2Indep_standard (c + c)) Ls hL_add
      let Perp : Fin (c + c - d) → SympVec c := fun j => flatToSymp (PerpFlat j)
      have hPerpSympInd : sympIndep Perp := by
        rw [sympIndep_iff_flat]
        have hEq : (fun j => sympToFlat (Perp j)) = PerpFlat := by
          funext j; exact sympToFlat_flatToSymp (PerpFlat j)
        rw [hEq]; exact hPerpInd
      have hlt : d < c + c - d := by omega
      obtain ⟨j0, hj0_not⟩ := symp_exists_outside_smaller_span hlt Perp hPerpSympInd B
      let w := Perp j0
      let B1 : Fin (d + 1) → SympVec c := htSnoc w B
      have hB1_ind : sympIndep B1 := sympIndep_snoc hind hj0_not
      have hB1_iso : sympIsIsotropic B1 := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [B1, htSnoc_last]; exact sympForm_self w
          · simp only [B1, htSnoc_last, htSnoc_castSucc]
            rw [sympForm_symm]
            exact hPerpZero j' j0
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [B1, htSnoc_last, htSnoc_castSucc]
            exact hPerpZero i' j0
          · simp only [B1, htSnoc_castSucc]
            exact hiso i' j'
      obtain ⟨L, hL_ind, hL_iso, hL_span⟩ :=
        htSymp_extend_isotropic_to_lagrangian rem (d + 1) (by omega) B1 hB1_ind hB1_iso
      refine ⟨L, hL_ind, hL_iso, fun i => ?_⟩
      simpa [B1] using hL_span i.castSucc

/-- Constructively deduplicate and merge two mutually symplectic-orthogonal isotropic families
    `U1` (`k1` vectors) and `U2` (`k2` vectors) into a single independent isotropic basis `B` of
    dimension `d ≤ k1 + k2` spanning BOTH `U1` and `U2`. -/
private theorem htSymp_merge_isotropic {c : Nat} :
    ∀ (k2 d : Nat) (B : Fin d → SympVec c),
      sympIndep B → sympIsIsotropic B →
      ∀ (U2 : Fin k2 → SympVec c),
      sympIsIsotropic U2 →
      (∀ i j, sympForm (B i) (U2 j) = false) →
      ∃ (d' : Nat) (B' : Fin d' → SympVec c),
        d' ≤ d + k2 ∧ sympIndep B' ∧ sympIsIsotropic B' ∧
        (∀ i : Fin d, sympInSpan B' (B i)) ∧
        (∀ j : Fin k2, sympInSpan B' (U2 j))
  | 0, d, B, hind, hiso, _, _, _ =>
      ⟨d, B, Nat.le_refl d, hind, hiso, fun i => ⟨htF2Basis i, sympLinComb_basis i B⟩,
        fun j => Fin.elim0 j⟩
  | k2 + 1, d, B, hind, hiso, U2, hiso2, horth => by
      let w := U2 (Fin.last k2)
      cases hdec : sympInSpanDec B w with
      | true =>
        have hsp : sympInSpan B w := (sympInSpanDec_eq_true_iff B w).mp hdec
        obtain ⟨d', B', hd', hind', hiso', hspB, hspPre⟩ :=
          htSymp_merge_isotropic k2 d B hind hiso (fun j => U2 j.castSucc)
            (fun i j => hiso2 i.castSucc j.castSucc) (fun i j => horth i j.castSucc)
        refine ⟨d', B', by omega, hind', hiso', hspB, fun j => ?_⟩
        refine Fin.lastCases ?_ hspPre j
        obtain ⟨coeff, hw⟩ := hsp
        change sympInSpan B' w
        rw [← hw]
        clear hw hd' hiso' hspPre horth hiso2 hind hiso hind' hdec
        induction d with
        | zero =>
            refine ⟨htF2Zero d', ?_⟩
            refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
              exact htFinXorSum_eq_false (fun _ => rfl)
        | succ d ih =>
            obtain ⟨cPre, hcPre⟩ := ih (fun i => B i.castSucc) (fun i => hspB i.castSucc)
              (fun i => coeff i.castSucc)
            obtain ⟨cLast, hcLast⟩ := hspB (Fin.last d)
            refine ⟨if coeff (Fin.last d) then htF2Add cPre cLast else cPre, ?_⟩
            have hsplit : sympLinComb coeff B =
                sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) (fun i => B i.castSucc))
                  (if coeff (Fin.last d) then B (Fin.last d) else sympZero c) := by
              refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
                (simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero];
                 cases coeff (Fin.last d) <;> rfl)
            rw [hsplit]
            cases coeff (Fin.last d) with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hcPre]; exact (Prod.ext (htF2Add_zero _) (htF2Add_zero _)).symm
            | true =>
                simp only [↓reduceIte, sympLinComb_add, hcPre, hcLast]
      | false =>
        have hsp : ¬ sympInSpan B w := fun h => by
          rw [(sympInSpanDec_eq_true_iff B w).mpr h] at hdec; cases hdec
        let B1 : Fin (d + 1) → SympVec c := htSnoc w B
        have hB1_ind : sympIndep B1 := sympIndep_snoc hind hsp
        have hB1_iso : sympIsIsotropic B1 := by
          intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [B1, htSnoc_last]; exact sympForm_self w
            · simp only [B1, htSnoc_last, htSnoc_castSucc]
              rw [sympForm_symm]; exact horth j' (Fin.last k2)
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp only [B1, htSnoc_last, htSnoc_castSucc]
              exact horth i' (Fin.last k2)
            · simp only [B1, htSnoc_castSucc]
              exact hiso i' j'
        have hB1_orth : ∀ (i : Fin (d + 1)) (j : Fin k2), sympForm (B1 i) (U2 j.castSucc) = false := by
          intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [B1, htSnoc_last]; exact hiso2 (Fin.last k2) j.castSucc
          · simp only [B1, htSnoc_castSucc]; exact horth i' j.castSucc
        obtain ⟨d', B', hd', hind', hiso', hspB1, hspPre⟩ :=
          htSymp_merge_isotropic k2 (d + 1) B1 hB1_ind hB1_iso (fun j => U2 j.castSucc)
            (fun i j => hiso2 i.castSucc j.castSucc) hB1_orth
        refine ⟨d', B', by omega, hind', hiso',
          fun i => by simpa [B1] using hspB1 i.castSucc,
          fun j => Fin.lastCases (by simpa [B1] using hspB1 (Fin.last d)) hspPre j⟩

/-- **Theorem 1.4(1) Structural Core (`symplectic_lagrangian_double_intersection`)**:
    For EVERY `c : Nat` and EVERY symplectic matrix `M ∈ Sp(2c, 𝔽₂)`, constructively builds:
    - a full `c`-dimensional Lagrangian `L : Fin c → SympVec c` (linearly independent & isotropic),
    - a `⌊c/2⌋`-dimensional independent family `U1 ⊆ L ∩ Z_0`, and
    - a `⌈c/2⌉`-dimensional independent family `U2 ⊆ L ∩ M⁻¹(Z_0)` (so `M(U2) ⊆ Z_0`),
    with `U1 + U2 ⊆ span(L)` isotropic. (100% `Classical.choice`-free.) -/
theorem symplectic_lagrangian_double_intersection (c : Nat) (M : SympMap c) :
    ∃ (L : Fin c → SympVec c)
      (U1 : Fin (c / 2) → SympVec c)
      (U2 : Fin (c - c / 2) → SympVec c),
      sympIndep L ∧ sympIsIsotropic L ∧
      sympIndep U1 ∧ (∀ i, sympInZ0 (U1 i)) ∧ (∀ i, sympInSpan L (U1 i)) ∧
      sympIndep U2 ∧ (∀ r, sympInZ0 (M.apply (U2 r))) ∧ (∀ r, sympInSpan L (U2 r)) := by
  let k1 := c / 2
  have hk1 : k1 ≤ c := Nat.div_le_self c 2
  -- 1. Choose `U1 ⊂ Z_0` of dimension `k1 = ⌊c/2⌋`: `(0, e_0), ..., (0, e_{k1-1})`.
  let U1 : Fin k1 → SympVec c := fun i => (htF2Zero c, htF2Basis ⟨i.val, by omega⟩)
  have hU1_Z0 : ∀ i, sympInZ0 (U1 i) := fun _ => rfl
  have hU1_ind : sympIndep U1 := by
    intro coeff hzero
    have h2 := congrArg Prod.snd hzero
    funext i
    have hi := congrFun h2 ⟨i.val, by omega⟩
    simp only [sympLinComb, sympZero, htF2LinComb, htF2Zero, U1, htF2Basis] at hi
    rw [htFinXorSum_congr (g := fun j : Fin k1 => if j = i then coeff i else false)
      (fun j => by
        by_cases h : j = i
        · subst h; simp
        · have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv.symm)
          have hne : (⟨i.val, by omega⟩ : Fin c) ≠ ⟨j.val, by omega⟩ :=
            fun heq => hval (congrArg (fun x : Fin c => x.val) heq)
          simp [h, hne])] at hi
    rwa [htFinXorSum_single] at hi
  have hU1_iso : sympIsIsotropic U1 := fun i j => sympForm_eq_false_of_inZ0 (hU1_Z0 i) (hU1_Z0 j)
  -- 2. Construct `k2 = c - k1 = ⌈c/2⌉` independent `α_r ∈ 𝔽₂ᶜ` in `ker(E)`, where
  --    `E_i(α) = ω(U1_i, M⁻¹(0, α))`.
  let Ls : Fin k1 → (BitVecF2 c → Bool) := fun i alpha => sympForm (U1 i) (M.inv (htF2Zero c, alpha))
  have hL_add : ∀ i a1 a2, Ls i (htF2Add a1 a2) = xor (Ls i a1) (Ls i a2) := by
    intro i a1 a2
    have hpair : (htF2Zero c, htF2Add a1 a2) = sympAdd (htF2Zero c, a1) (htF2Zero c, a2) :=
      Prod.ext (htF2Add_zero _).symm rfl
    simp only [Ls, hpair, M.inv_add, sympForm_add_right]
  obtain ⟨alpha, halpha_ind, halpha_ker⟩ :=
    htF2_kernel_indep_basis k1 c hk1 (htF2Basis (n := c)) (htF2Indep_standard c) Ls hL_add
  let U2 : Fin (c - k1) → SympVec c := fun r => M.inv (htF2Zero c, alpha r)
  have hU2_Z0 : ∀ r, sympInZ0 (M.apply (U2 r)) := by
    intro r; simp [U2, M.right_inv, sympInZ0]
  have hU2_ind : sympIndep U2 := by
    intro coeff hzero
    have happ := congrArg M.apply hzero
    rw [M.apply_linComb, M.apply_zero] at happ
    have h2 := congrArg Prod.snd happ
    apply halpha_ind coeff
    funext coord
    have hc := congrFun h2 coord
    simpa [U2, M.right_inv, sympLinComb, sympZero, htF2LinComb, htF2Zero] using hc
  have hU2_iso : sympIsIsotropic U2 := by
    intro r1 r2
    rw [← M.preserves_form (U2 r1) (U2 r2)]
    exact sympForm_eq_false_of_inZ0 (hU2_Z0 r1) (hU2_Z0 r2)
  have horth : ∀ i r, sympForm (U1 i) (U2 r) = false := halpha_ker
  -- 3. Merge `U1` and `U2` into an independent isotropic basis `B` of dim `d ≤ k1 + (c - k1) = c`,
  --    then extend `B` to a full `c`-dimensional Lagrangian `L`.
  obtain ⟨d, B, hd, hB_ind, hB_iso, hB_U1, hB_U2⟩ :=
    htSymp_merge_isotropic (c - k1) k1 U1 hU1_ind hU1_iso U2 hU2_iso horth
  have hdc : d + (c - d) = c := by omega
  obtain ⟨L, hL_ind, hL_iso, hL_B⟩ :=
    htSymp_extend_isotropic_to_lagrangian (c - d) d hdc B hB_ind hB_iso
  -- Helper: transitivity of `sympInSpan` (`v ∈ span(B)` & `∀ i, B i ∈ span(L)` ⟹ `v ∈ span(L)`).
  have hspan_trans : ∀ w : SympVec c, sympInSpan B w → sympInSpan L w := by
    intro w ⟨coeff, hw⟩
    rw [← hw]
    clear hw hd hB_ind hB_iso hB_U1 hB_U2 hdc hL_ind hL_iso
    induction d with
    | zero =>
        refine ⟨htF2Zero c, ?_⟩
        refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
          exact htFinXorSum_eq_false (fun _ => rfl)
    | succ d ih =>
        obtain ⟨cPre, hcPre⟩ := ih (fun i => B i.castSucc) (fun i => hL_B i.castSucc)
          (fun i => coeff i.castSucc)
        obtain ⟨cLast, hcLast⟩ := hL_B (Fin.last d)
        refine ⟨if coeff (Fin.last d) then htF2Add cPre cLast else cPre, ?_⟩
        have hsplit : sympLinComb coeff B =
            sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) (fun i => B i.castSucc))
              (if coeff (Fin.last d) then B (Fin.last d) else sympZero c) := by
          refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
            (simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero];
             cases coeff (Fin.last d) <;> rfl)
        rw [hsplit]
        cases coeff (Fin.last d) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hcPre]; exact (Prod.ext (htF2Add_zero _) (htF2Add_zero _)).symm
        | true =>
            simp only [↓reduceIte, sympLinComb_add, hcPre, hcLast]
  exact ⟨L, U1, U2, hL_ind, hL_iso, hU1_ind, hU1_Z0, fun i => hspan_trans _ (hB_U1 i),
    hU2_ind, hU2_Z0, fun r => hspan_trans _ (hB_U2 r)⟩

/-- Union bound for `countBoolVecs`. -/
theorem countBoolVecs_or_le (c : Nat) (S1 S2 : BitVecF2 c → Bool) :
    countBoolVecs c (fun x => S1 x || S2 x) ≤ countBoolVecs c S1 + countBoolVecs c S2 := by
  unfold countBoolVecs
  have hfilt_or : ∀ (L : List (BitVecF2 c)),
      (L.filter (fun x => S1 x || S2 x)).length ≤
        (L.filter S1).length + (L.filter S2).length := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons x tl ih =>
        simp only [List.filter_cons]
        cases S1 x <;> cases S2 x <;> simp <;> omega
  exact hfilt_or (allBitVecs c)

/-- Density arithmetic: `2^⌊c/2⌋ (2^⌈c/2⌉ + 2^⌊c/2⌋) ≤ 2 · 2^c`. -/
theorem htHalfSupport_density_le (c n : Nat) (h : n ≤ 2 ^ (c - c / 2) + 2 ^ (c / 2)) :
    2 ^ (c / 2) * n ≤ 2 * 2 ^ c := by
  have h1 : 2 ^ (c / 2) * n ≤ 2 ^ (c / 2) * (2 ^ (c - c / 2) + 2 ^ (c / 2)) :=
    Nat.mul_le_mul_left _ h
  have h2 : 2 ^ (c / 2) * (2 ^ (c - c / 2) + 2 ^ (c / 2)) ≤ 2 * 2 ^ c := by
    rw [Nat.mul_add, ← Nat.pow_add, ← Nat.pow_add]
    have ha : c / 2 + (c - c / 2) = c := by omega
    have hb : c / 2 + c / 2 ≤ c := by omega
    rw [ha]
    have hpow_le : 2 ^ (c / 2 + c / 2) ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hb
    omega
  exact Nat.le_trans h1 h2

/-- **Theorem 1.4(1), Subspace-Linked Form (`symplectic_clifford_linked_isotropic_supports`)**:
    For every `c` and every `M ∈ Sp(2c, 𝔽₂)` there are a Lagrangian `L` and independent families
    `G1 : Fin ⌊c/2⌋ → 𝔽₂ᶜ`, `G2 : Fin ⌈c/2⌉ → 𝔽₂ᶜ` such that
    - every `(0, G1 i)` lies in `span(L) ∩ Z_0`,
    - every `(0, G2 r)` lies in `M(span(L)) ∩ Z_0`, and
    - the `Z`-supports `S1 = G1^⊥`, `S2 = G2^⊥` (the supports of `|ψ_L⟩` and `C |ψ_L⟩` up to an
      affine shift) have `|S1| = 2^⌈c/2⌉`, `|S2| = 2^⌊c/2⌋`, and `2^⌊c/2⌋ |S1 ∪ S2| ≤ 2 · 2^c`.
    The supports are defined from `G1`, `G2`, which are in turn tied to `L` and `M`. -/
theorem symplectic_clifford_linked_isotropic_supports (c : Nat) (M : SympMap c) :
    ∃ (L : Fin c → SympVec c)
      (G1 : Fin (c / 2) → BitVecF2 c) (G2 : Fin (c - c / 2) → BitVecF2 c),
      sympIndep L ∧ sympIsIsotropic L ∧
      htF2Indep G1 ∧ (∀ i : Fin (c / 2), sympInSpan L (htF2Zero c, G1 i)) ∧
      htF2Indep G2 ∧
        (∀ r : Fin (c - c / 2), ∃ u, sympInSpan L u ∧ M.apply u = (htF2Zero c, G2 r)) ∧
      countBoolVecs c (fun x => (List.finRange (c / 2)).all (fun i => !(htF2Dot (G1 i) x))) =
        2 ^ (c - c / 2) ∧
      countBoolVecs c (fun x => (List.finRange (c - c / 2)).all (fun r => !(htF2Dot (G2 r) x))) =
        2 ^ (c / 2) ∧
      2 ^ (c / 2) * countBoolVecs c (fun x =>
          (List.finRange (c / 2)).all (fun i => !(htF2Dot (G1 i) x)) ||
          (List.finRange (c - c / 2)).all (fun r => !(htF2Dot (G2 r) x))) ≤ 2 * 2 ^ c := by
  obtain ⟨L, U1, U2, hL_ind, hL_iso, hU1_ind, hU1_Z0, hU1_span, hU2_ind, hU2_Z0, hU2_span⟩ :=
    symplectic_lagrangian_double_intersection c M
  -- The independent `Z`-parts of `U1` and `M(U2)`.
  let G1 : Fin (c / 2) → BitVecF2 c := fun i => (U1 i).2
  let G2 : Fin (c - c / 2) → BitVecF2 c := fun r => (M.apply (U2 r)).2
  have hG1_ind : htF2Indep G1 := by
    intro coeff hzero
    apply hU1_ind coeff
    refine Prod.ext (funext fun coord => ?_) hzero
    simp only [sympLinComb, sympZero, htF2LinComb, htF2Zero]
    exact htFinXorSum_eq_false (fun i => by rw [hU1_Z0 i]; simp [htF2Zero])
  have hG2_ind : htF2Indep G2 := by
    intro coeff hzero
    apply hU2_ind coeff
    have happ : M.apply (sympLinComb coeff U2) = sympZero c := by
      rw [M.apply_linComb]
      refine Prod.ext (funext fun coord => ?_) hzero
      simp only [sympLinComb, sympZero, htF2LinComb, htF2Zero]
      exact htFinXorSum_eq_false (fun r => by rw [hU2_Z0 r]; simp [htF2Zero])
    have hinv := congrArg M.inv happ
    rwa [M.left_inv, M.inv_zero] at hinv
  have hG1_span : ∀ i : Fin (c / 2), sympInSpan L (htF2Zero c, G1 i) := by
    intro i
    have hEq : ((htF2Zero c, G1 i) : SympVec c) = U1 i := Prod.ext (hU1_Z0 i).symm rfl
    rw [hEq]; exact hU1_span i
  have hG2_img : ∀ r : Fin (c - c / 2),
      ∃ u, sympInSpan L u ∧ M.apply u = (htF2Zero c, G2 r) :=
    fun r => ⟨U2 r, hU2_span r, Prod.ext (hU2_Z0 r) rfl⟩
  let S1 : BitVecF2 c → Bool := fun x => (List.finRange (c / 2)).all (fun i => !(htF2Dot (G1 i) x))
  let S2 : BitVecF2 c → Bool := fun x => (List.finRange (c - c / 2)).all (fun r => !(htF2Dot (G2 r) x))
  have hcnt1 : countBoolVecs c S1 = 2 ^ (c - c / 2) := (htF2_kernel_count_eq G1 hG1_ind).2
  have hcnt2 : countBoolVecs c S2 = 2 ^ (c / 2) := by
    have h := (htF2_kernel_count_eq G2 hG2_ind).2
    have hsub : c - (c - c / 2) = c / 2 := by omega
    rwa [hsub] at h
  have hunion : countBoolVecs c (fun x => S1 x || S2 x) ≤ countBoolVecs c S1 + countBoolVecs c S2 :=
    countBoolVecs_or_le c S1 S2
  have hexp_bound : 2 ^ (c / 2) * countBoolVecs c (fun x => S1 x || S2 x) ≤ 2 * 2 ^ c := by
    rw [hcnt1, hcnt2] at hunion
    exact htHalfSupport_density_le c _ hunion
  exact ⟨L, G1, G2, hL_ind, hL_iso, hG1_ind, hG1_span, hG2_ind, hG2_img, hcnt1, hcnt2, hexp_bound⟩

/-- **Theorem 1.4(1) Support-Size Obstruction (`symplectic_clifford_isotropic_half_support`)**:
    Counting form of `symplectic_clifford_linked_isotropic_supports`, kept with its original
    statement for downstream users: the supports `S1`, `S2` are the `Z`-kernels of the linked
    families `G1 ⊆ span(L) ∩ Z_0` and `G2 ⊆ M(span(L)) ∩ Z_0` built there, with
    `|S1| = 2^⌈c/2⌉`, `|S2| = 2^⌊c/2⌋`, `|S1 ∪ S2| ≤ 2^⌈c/2⌉ + 2^⌊c/2⌋`, and
    `2^⌊c/2⌋ |S1 ∪ S2| ≤ 2 · 2^c` (density at most `2^{1 - ⌊c/2⌋}`). -/
theorem symplectic_clifford_isotropic_half_support (c : Nat) (M : SympMap c) :
    ∃ (L : Fin c → SympVec c)
      (S1 S2 : BitVecF2 c → Bool),
      sympIndep L ∧ sympIsIsotropic L ∧
      countBoolVecs c S1 = 2 ^ (c - c / 2) ∧
      countBoolVecs c S2 = 2 ^ (c / 2) ∧
      countBoolVecs c (fun x => S1 x || S2 x) ≤ 2 ^ (c - c / 2) + 2 ^ (c / 2) ∧
      2 ^ (c / 2) * countBoolVecs c (fun x => S1 x || S2 x) ≤ 2 * 2 ^ c := by
  obtain ⟨L, G1, G2, hL_ind, hL_iso, _, _, _, _, hcnt1, hcnt2, hexp⟩ :=
    symplectic_clifford_linked_isotropic_supports c M
  refine ⟨L, _, _, hL_ind, hL_iso, hcnt1, hcnt2, ?_, hexp⟩
  have h := countBoolVecs_or_le c
    (fun x => (List.finRange (c / 2)).all (fun i => !(htF2Dot (G1 i) x)))
    (fun x => (List.finRange (c - c / 2)).all (fun r => !(htF2Dot (G2 r) x)))
  rw [hcnt1, hcnt2] at h
  exact h

end SymplecticCliffordObstruction

/-! ### Part 5: Hilbert-Space Clifford Unitaries, Pauli Covariance, & Stabilizer Retention

  The symplectic obstruction above is lifted to actual `c`-qubit operators over the exact ring
  `Z[1/sqrt(2), i]` (`ComplexPair DyadicQ`):
  - unsigned Weyl operators `W(x, z) = X(x) Z(z)` on `Fin (2^c)` with the product law
    `W(a) W(b) = (-1)^{z_a · x_b} W(a + b)`;
  - Clifford generators `H_j`, `S_j`, `CNOT_{jk}`, `X_j`, `Z_j` written as Pauli combinations,
    their unitarity, and the covariance law `C W(v) = η W(M_C v) C` with `η ∈ {±1, ±i}`;
  - a constructive unit-norm stabilizer state for every Lagrangian, built by sign filtering
    from `|0^c⟩` while keeping the norm exactly `1`;
  - `Z`-eigenstate support confinement and the bad-set retention theorem
    `htClifford_stabilizer_unit_retention`. -/

section HilbertCliffordStabilizer

open ComplexPair

/-- Scalars `Z[1/sqrt(2), i]`, `c`-qubit kets, and `c`-qubit operators. -/
abbrev HtCP := ComplexPair DyadicQ
abbrev HtKet (c : Nat) := Fin (2 ^ c) → HtCP
abbrev HtOp (c : Nat) := Mat (2 ^ c) (2 ^ c) HtCP

/-- Sign `(-1)^b`. -/
def htSgn (b : Bool) : HtCP := if b then -1 else 1

theorem htSgn_false : htSgn false = 1 := rfl
theorem htSgn_true : htSgn true = -1 := rfl

theorem htSgn_xor (a b : Bool) : htSgn (xor a b) = htSgn a * htSgn b := by
  cases a <;> cases b <;> simp only [htSgn, Bool.xor_false, Bool.xor_true, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> poly_ring_r

theorem htSgn_mul_self (b : Bool) : htSgn b * htSgn b = 1 := by
  rw [← htSgn_xor, Bool.xor_self]; rfl

theorem conj_htSgn (b : Bool) : conj (htSgn b) = htSgn b := by
  cases b <;> ext <;> simp [htSgn, conj] <;> poly_ring_r

/-- Basis shift `|k⟩ ↦ |k ⊕ x⟩` on indices. -/
def htShift {c : Nat} (k : Fin (2 ^ c)) (x : BitVecF2 c) : Fin (2 ^ c) :=
  basisIndex (htF2Add (basisBits k) x)

theorem htShift_bits {c : Nat} (k : Fin (2 ^ c)) (x : BitVecF2 c) :
    basisBits (htShift k x) = htF2Add (basisBits k) x := basisBits_basisIndex _

theorem htShift_shift {c : Nat} (k : Fin (2 ^ c)) (x y : BitVecF2 c) :
    htShift (htShift k x) y = htShift k (htF2Add x y) := by
  unfold htShift; rw [basisBits_basisIndex, htF2Add_assoc]

theorem htShift_zero {c : Nat} (k : Fin (2 ^ c)) : htShift k (htF2Zero c) = k := by
  unfold htShift; rw [htF2Add_zero, basisIndex_basisBits]

theorem htShift_self {c : Nat} (k : Fin (2 ^ c)) (x : BitVecF2 c) :
    htShift (htShift k x) x = k := by
  rw [htShift_shift, htF2Add_self, htShift_zero]

theorem htShift_eq_iff {c : Nat} (i k : Fin (2 ^ c)) (x : BitVecF2 c) :
    i = htShift k x ↔ k = htShift i x := by
  constructor
  · intro h; rw [h, htShift_self]
  · intro h; rw [h, htShift_self]

/-- Unsigned Weyl operator `W(x, z) = X(x) Z(z)`: `W(x, z) |k⟩ = (-1)^{z · k} |k ⊕ x⟩`. -/
def htWeyl {c : Nat} (v : SympVec c) : HtOp c := fun i k =>
  if i = htShift k v.1 then htSgn (htF2Dot v.2 (basisBits k)) else 0

/-- **Weyl product law**: `W(a) W(b) = (-1)^{z_a · x_b} W(a + b)`. -/
theorem htWeyl_mul {c : Nat} (a b : SympVec c) :
    matMul (htWeyl a) (htWeyl b) = matScale (htSgn (htF2Dot a.2 b.1)) (htWeyl (sympAdd a b)) := by
  funext i k
  simp only [matMul, matScale]
  rw [finSum_eq_single (htShift k b.1) (fun l hl => by
    simp only [htWeyl, hl, ↓reduceIte, mul_zero])]
  simp only [htWeyl, ↓reduceIte, htShift_shift, sympAdd, htShift_bits, htF2Dot_add_right,
    htF2Dot_add_left, htSgn_xor, htF2Add_comm b.1 a.1]
  by_cases h : i = htShift k (htF2Add a.1 b.1)
  · simp only [h, ↓reduceIte]; poly_ring_r
  · simp only [h, ↓reduceIte, zero_mul, mul_zero]

theorem htWeyl_zero (c : Nat) : htWeyl (sympZero c) = matId (2 ^ c) := by
  funext i k
  simp only [htWeyl, matId, sympZero, htShift_zero, htF2Dot_zero_left, htSgn_false]

theorem htWeyl_cAdjoint {c : Nat} (v : SympVec c) :
    cAdjoint (htWeyl v) = matScale (htSgn (htF2Dot v.2 v.1)) (htWeyl v) := by
  funext i k
  simp only [cAdjoint, matScale, htWeyl]
  by_cases h : i = htShift k v.1
  · subst h
    simp only [htShift_self, ↓reduceIte, htShift_bits, htF2Dot_add_right, htSgn_xor]
    rw [conj_mul, conj_htSgn, conj_htSgn, mul_comm]
  · have h' : ¬ k = htShift i v.1 := fun e => h ((htShift_eq_iff i k v.1).mpr e)
    simp only [h, h', ↓reduceIte, mul_zero]
    ext <;> simp [conj, neg_zero]

theorem htCAdj_matMul {m k n : Nat} (A : Mat m k HtCP) (B : Mat k n HtCP) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j
  simp only [cAdjoint, matMul]
  rw [conj_finSum]
  exact finSum_congr (fun l => by rw [conj_mul, mul_comm])

theorem htCAdj_matScale {m n : Nat} (α : HtCP) (A : Mat m n HtCP) :
    cAdjoint (matScale α A) = matScale (conj α) (cAdjoint A) :=
  funext (fun i => funext (fun j => conj_mul α (A j i)))

theorem htCAdj_matAdd {m n : Nat} (A B : Mat m n HtCP) :
    cAdjoint (matAdd A B) = matAdd (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_add (A j i) (B j i)))

theorem htMatScale_mul {m n : Nat} (a b : HtCP) (A : Mat m n HtCP) :
    matScale a (matScale b A) = matScale (a * b) A :=
  funext (fun i => funext (fun j => (mul_assoc a b (A i j)).symm))

theorem htMatScale_one {m n : Nat} (A : Mat m n HtCP) : matScale (1 : HtCP) A = A :=
  funext (fun i => funext (fun j => one_mul (A i j)))

theorem htIsUnitary_mul {n : Nat} {A B : Mat n n HtCP}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [htCAdj_matMul, matMul_assoc, ← matMul_assoc (cAdjoint A) A B,
        hA.1, matMul_id_left, hB.1]
  · rw [htCAdj_matMul, matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A),
        hB.2, matMul_id_left, hA.2]

/-- Every Weyl operator is unitary. -/
theorem htWeyl_unitary {c : Nat} (v : SympVec c) : IsUnitaryMat (htWeyl v) := by
  have hvv : sympAdd v v = sympZero c := Prod.ext (htF2Add_self _) (htF2Add_self _)
  have hsq : matMul (htWeyl v) (htWeyl v) = matScale (htSgn (htF2Dot v.2 v.1)) (matId (2 ^ c)) := by
    rw [htWeyl_mul, hvv, htWeyl_zero]
  refine ⟨?_, ?_⟩
  · rw [htWeyl_cAdjoint, matMul_scale_left, hsq, htMatScale_mul, htSgn_mul_self, htMatScale_one]
  · rw [htWeyl_cAdjoint, matMul_scale_right, hsq, htMatScale_mul, htSgn_mul_self, htMatScale_one]

/-- Commutation law `W(a) W(b) = (-1)^{ω(a, b)} W(b) W(a)`. -/
theorem htWeyl_comm {c : Nat} (a b : SympVec c) :
    matMul (htWeyl a) (htWeyl b) = matScale (htSgn (sympForm a b)) (matMul (htWeyl b) (htWeyl a)) := by
  have hab : sympAdd b a = sympAdd a b := Prod.ext (htF2Add_comm _ _) (htF2Add_comm _ _)
  rw [htWeyl_mul, htWeyl_mul, hab, htMatScale_mul]
  congr 1
  unfold sympForm
  rw [htF2Dot_comm a.1 b.2, htSgn_xor]
  rw [mul_comm (htSgn (htF2Dot b.2 a.1)) (htSgn (htF2Dot a.2 b.1)), mul_assoc, htSgn_mul_self,
    mul_one]

/-- Entry formulas for multiplying by a Weyl operator on either side. -/
theorem htMul_weyl_right {c : Nat} (A : HtOp c) (v : SympVec c) (i k : Fin (2 ^ c)) :
    matMul A (htWeyl v) i k = A i (htShift k v.1) * htSgn (htF2Dot v.2 (basisBits k)) := by
  simp only [matMul]
  rw [finSum_eq_single (htShift k v.1) (fun l hl => by simp only [htWeyl, hl, ↓reduceIte, mul_zero])]
  simp only [htWeyl, ↓reduceIte]

theorem htMul_weyl_left {c : Nat} (A : HtOp c) (v : SympVec c) (i k : Fin (2 ^ c)) :
    matMul (htWeyl v) A i k =
      htSgn (htF2Dot v.2 (basisBits (htShift i v.1))) * A (htShift i v.1) k := by
  simp only [matMul]
  rw [finSum_eq_single (htShift i v.1) (fun l hl => by
    have hne : ¬ i = htShift l v.1 := fun e => hl ((htShift_eq_iff i l v.1).mp e)
    simp only [htWeyl, hne, ↓reduceIte, zero_mul])]
  simp only [htWeyl, htShift_self, ↓reduceIte]

theorem htConj_zero : conj (0 : HtCP) = 0 := by decide

/-- Monomial matrix `|k⟩ ↦ α(k) |π k⟩`. -/
def htMonoMat {c : Nat} (π : Fin (2 ^ c) → Fin (2 ^ c)) (α : Fin (2 ^ c) → HtCP) : HtOp c :=
  fun i k => if i = π k then α k else 0

/-- A monomial matrix with involutive permutation and unit phases is unitary. -/
theorem htMonoMat_unitary {c : Nat} (π : Fin (2 ^ c) → Fin (2 ^ c)) (α : Fin (2 ^ c) → HtCP)
    (hπ : ∀ k, π (π k) = k) (hα : ∀ k, conj (α k) * α k = 1) :
    IsUnitaryMat (htMonoMat π α) := by
  have hiff : ∀ i l, i = π l ↔ l = π i := fun i l =>
    ⟨fun h => by rw [h, hπ], fun h => by rw [h, hπ]⟩
  refine ⟨?_, ?_⟩
  · funext i k
    simp only [matMul, cAdjoint, htMonoMat, matId]
    rw [finSum_eq_single (π i) (fun l hl => by
      have hne : ¬ l = π i := hl
      simp only [hne, ↓reduceIte]; rw [htConj_zero, zero_mul])]
    by_cases h : i = k
    · subst h; simp only [↓reduceIte]; exact hα i
    · have hne : ¬ π i = π k := fun e => h (by rw [← hπ i, e, hπ])
      simp only [h, hne, ↓reduceIte, mul_zero]
  · funext i k
    simp only [matMul, cAdjoint, htMonoMat, matId]
    rw [finSum_eq_single (π i) (fun l hl => by
      have hne : ¬ i = π l := fun e => hl ((hiff i l).mp e)
      simp only [hne, ↓reduceIte, zero_mul])]
    by_cases h : i = k
    · subst h; simp only [hπ, ↓reduceIte]; rw [mul_comm]; exact hα (π i)
    · have hne : ¬ k = i := fun e => h e.symm
      simp only [hπ, ↓reduceIte, h, hne]
      rw [htConj_zero, mul_zero]

/-- Scaled basis vector `b · e_j` in `𝔽₂ᶜ`. -/
def htBasisIf {c : Nat} (b : Bool) (j : Fin c) : BitVecF2 c := fun t => b && decide (t = j)

theorem htF2Dot_basisIf_left {c : Nat} (b : Bool) (j : Fin c) (w : BitVecF2 c) :
    htF2Dot (htBasisIf b j) w = (b && w j) := by
  cases b
  · have h0 : htBasisIf false j = htF2Zero c := funext (fun _ => rfl)
    rw [h0, htF2Dot_zero_left]; rfl
  · have h1 : htBasisIf true j = htF2Basis j := funext (fun _ => rfl)
    rw [h1, htF2Dot_basis_left]; rfl

theorem htF2Dot_basisIf_right {c : Nat} (w : BitVecF2 c) (b : Bool) (j : Fin c) :
    htF2Dot w (htBasisIf b j) = (b && w j) := by
  rw [htF2Dot_comm, htF2Dot_basisIf_left]

theorem htSympAdd_self {c : Nat} (u : SympVec c) : sympAdd u u = sympZero c :=
  Prod.ext (htF2Add_self u.1) (htF2Add_self u.2)

theorem htSympAdd_comm {c : Nat} (u v : SympVec c) : sympAdd u v = sympAdd v u :=
  Prod.ext (htF2Add_comm u.1 v.1) (htF2Add_comm u.2 v.2)

/-- Pauli `X_j` and `Z_j` as symplectic vectors. -/
def htSympX {c : Nat} (j : Fin c) : SympVec c := (htF2Basis j, htF2Zero c)
def htSympZ {c : Nat} (j : Fin c) : SympVec c := (htF2Zero c, htF2Basis j)

/-- Exact scalars: `1/sqrt(2)`, `i`. -/
def htInvSqrt2 : HtCP := ofReal DyadicQ.invSqrt2
def htI : HtCP := ⟨0, 1⟩

theorem htInvSqrt2_sq_two : htInvSqrt2 * htInvSqrt2 + htInvSqrt2 * htInvSqrt2 = 1 := by decide
theorem htI_mul_htI : htI * htI = -1 := by decide
theorem conj_htI_mul_htI : conj htI * htI = 1 := by decide
theorem conj_htInvSqrt2 : conj htInvSqrt2 = htInvSqrt2 := by decide

/-! ##### Clifford generators: matrices, symplectic action, unitarity, covariance -/

/-- Elementary `c`-qubit Clifford generators. -/
inductive HtCliffordGate (c : Nat) where
  | had (j : Fin c)
  | phaseS (j : Fin c)
  | cnot (j k : Fin c) (hjk : j ≠ k)
  | pauliX (j : Fin c)
  | pauliZ (j : Fin c)

/-- A Clifford circuit, listed in time order (head applied first). -/
abbrev HtCliffordCircuit (c : Nat) := List (HtCliffordGate c)

/-- `H_j = (X_j + Z_j) / sqrt(2)`. -/
def htHadMat {c : Nat} (j : Fin c) : HtOp c :=
  matScale htInvSqrt2 (matAdd (htWeyl (htSympX j)) (htWeyl (htSympZ j)))

/-- `S_j = diag(1, i)` on qubit `j`. -/
def htPhaseSMat {c : Nat} (j : Fin c) : HtOp c :=
  htMonoMat (fun k => k) (fun k => if basisBits k j then htI else 1)

/-- `CNOT` with control `j` and target `t`: `|k⟩ ↦ |k ⊕ k_j e_t⟩`. -/
def htCnotPerm {c : Nat} (j t : Fin c) (k : Fin (2 ^ c)) : Fin (2 ^ c) :=
  htShift k (htBasisIf (basisBits k j) t)

def htCnotMat {c : Nat} (j t : Fin c) : HtOp c := htMonoMat (htCnotPerm j t) (fun _ => 1)

def htGateMat {c : Nat} : HtCliffordGate c → HtOp c
  | .had j => htHadMat j
  | .phaseS j => htPhaseSMat j
  | .cnot j t _ => htCnotMat j t
  | .pauliX j => htWeyl (htSympX j)
  | .pauliZ j => htWeyl (htSympZ j)

theorem htHadMat_cAdjoint {c : Nat} (j : Fin c) : cAdjoint (htHadMat j) = htHadMat j := by
  unfold htHadMat
  rw [htCAdj_matScale, htCAdj_matAdd, htWeyl_cAdjoint, htWeyl_cAdjoint, conj_htInvSqrt2]
  simp only [htSympX, htSympZ, htF2Dot_zero_left, htF2Dot_zero_right, htSgn_false, htMatScale_one]

theorem htHadMat_sq {c : Nat} (j : Fin c) : matMul (htHadMat j) (htHadMat j) = matId (2 ^ c) := by
  unfold htHadMat
  rw [matMul_scale_left, matMul_scale_right, matMul_add_left, matMul_add_right, matMul_add_right,
    htWeyl_mul, htWeyl_mul, htWeyl_mul, htWeyl_mul]
  have hjj : htF2Dot (htF2Basis j) (htF2Basis j) = true := by
    rw [htF2Dot_basis_left]; simp [htF2Basis]
  rw [htSympAdd_self, htSympAdd_self, htSympAdd_comm (htSympZ j), htWeyl_zero]
  simp only [htSympX, htSympZ, htF2Dot_zero_left, htF2Dot_zero_right, hjj, htSgn_false, htSgn_true]
  funext i k
  simp only [matScale, matAdd]
  have key : ∀ a b : HtCP, htInvSqrt2 * (htInvSqrt2 * (1 * a + 1 * b + (-1 * b + 1 * a))) = a := by
    intro a b
    calc htInvSqrt2 * (htInvSqrt2 * (1 * a + 1 * b + (-1 * b + 1 * a)))
        = (htInvSqrt2 * htInvSqrt2 + htInvSqrt2 * htInvSqrt2) * a := by poly_ring_r
      _ = a := by rw [htInvSqrt2_sq_two, one_mul]
  exact key _ _

theorem htGateMat_unitary {c : Nat} (g : HtCliffordGate c) : IsUnitaryMat (htGateMat g) := by
  cases g with
  | had j =>
      show IsUnitaryMat (htHadMat j)
      unfold IsUnitaryMat
      rw [htHadMat_cAdjoint, htHadMat_sq]; exact ⟨rfl, rfl⟩
  | phaseS j =>
      refine htMonoMat_unitary _ _ (fun _ => rfl) (fun k => ?_)
      cases basisBits k j
      · decide
      · exact conj_htI_mul_htI
  | cnot j t hjt =>
      refine htMonoMat_unitary _ _ (fun k => ?_) (fun _ => by decide)
      unfold htCnotPerm
      have hbit : basisBits (htShift k (htBasisIf (basisBits k j) t)) j = basisBits k j := by
        rw [htShift_bits]
        have hd : decide (j = t) = false := decide_eq_false hjt
        simp [htF2Add, htBasisIf, hd]
      rw [hbit, htShift_self]
  | pauliX j => exact htWeyl_unitary _
  | pauliZ j => exact htWeyl_unitary _

/-- Symplectic actions of the generators (all involutions). -/
def htHadApply {c : Nat} (j : Fin c) (v : SympVec c) : SympVec c :=
  (htF2Add v.1 (htBasisIf (xor (v.1 j) (v.2 j)) j), htF2Add v.2 (htBasisIf (xor (v.1 j) (v.2 j)) j))

def htPhaseSApply {c : Nat} (j : Fin c) (v : SympVec c) : SympVec c :=
  (v.1, htF2Add v.2 (htBasisIf (v.1 j) j))

def htCnotApply {c : Nat} (j t : Fin c) (v : SympVec c) : SympVec c :=
  (htF2Add v.1 (htBasisIf (v.1 j) t), htF2Add v.2 (htBasisIf (v.2 t) j))

/-- A linear, form-preserving involution of `(𝔽₂²ᶜ, ω)` as a `SympMap`. -/
def htInvolSympMap {c : Nat} (f : SympVec c → SympVec c)
    (hadd : ∀ u v, f (sympAdd u v) = sympAdd (f u) (f v))
    (hinv : ∀ v, f (f v) = v)
    (hform : ∀ u v, sympForm (f u) (f v) = sympForm u v) : SympMap c where
  apply := f
  inv := f
  apply_add := hadd
  left_inv := hinv
  right_inv := hinv
  preserves_form := hform

theorem htF2Add_basisIf_xor {c : Nat} (a b : Bool) (j : Fin c) :
    htBasisIf (xor a b) j = htF2Add (htBasisIf a j) (htBasisIf b j) := by
  funext t; simp only [htBasisIf, htF2Add]; cases a <;> cases b <;> simp

theorem htF2Dot_basisIf_basisIf {c : Nat} (a b : Bool) (j t : Fin c) :
    htF2Dot (htBasisIf a j) (htBasisIf b t) = (a && (b && decide (j = t))) := by
  rw [htF2Dot_basisIf_left]; rfl

theorem htF2Add_apply {c : Nat} (u v : BitVecF2 c) (s : Fin c) :
    htF2Add u v s = xor (u s) (v s) := rfl

theorem htF2Add_basisIf_apply {c : Nat} (w : BitVecF2 c) (b : Bool) (t s : Fin c) :
    htF2Add w (htBasisIf b t) s = xor (w s) (b && decide (s = t)) := rfl

theorem htF2Add_basisIf_apply_self {c : Nat} (w : BitVecF2 c) (b : Bool) (j : Fin c) :
    htF2Add w (htBasisIf b j) j = xor (w j) b := by
  simp [htF2Add, htBasisIf]

def htHadSymp {c : Nat} (j : Fin c) : SympMap c :=
  htInvolSympMap (htHadApply j)
    (fun u v => by
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
      · simp only [htHadApply, sympAdd, htF2Add, htBasisIf]
        cases u.1 t <;> cases v.1 t <;> cases u.2 t <;> cases v.2 t <;> cases u.1 j <;>
          cases v.1 j <;> cases u.2 j <;> cases v.2 j <;> cases decide (t = j) <;> rfl)
    (fun v => by
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
      · simp only [htHadApply, htF2Add, htBasisIf, decide_true, Bool.and_true]
        cases v.1 t <;> cases v.2 t <;> cases v.1 j <;> cases v.2 j <;> cases decide (t = j) <;> rfl)
    (fun u v => by
      simp only [sympForm, htHadApply, htF2Dot_add_left, htF2Dot_add_right, htF2Dot_basisIf_left,
        htF2Dot_basisIf_right, htF2Add_basisIf_apply_self]
      cases htF2Dot u.1 v.2 <;> cases htF2Dot u.2 v.1 <;> cases u.1 j <;> cases v.1 j <;>
        cases u.2 j <;> cases v.2 j <;> rfl)

def htPhaseSSymp {c : Nat} (j : Fin c) : SympMap c :=
  htInvolSympMap (htPhaseSApply j)
    (fun u v => by
      refine Prod.ext rfl (funext fun t => ?_)
      simp only [htPhaseSApply, sympAdd, htF2Add, htBasisIf]
      cases u.2 t <;> cases v.2 t <;> cases u.1 j <;> cases v.1 j <;> cases decide (t = j) <;> rfl)
    (fun v => by
      refine Prod.ext rfl (funext fun t => ?_)
      simp only [htPhaseSApply, htF2Add, htBasisIf]
      cases v.2 t <;> cases v.1 j <;> cases decide (t = j) <;> rfl)
    (fun u v => by
      simp only [sympForm, htPhaseSApply, htF2Dot_add_left, htF2Dot_add_right, htF2Dot_basisIf_left,
        htF2Dot_basisIf_right]
      cases htF2Dot u.1 v.2 <;> cases htF2Dot u.2 v.1 <;> cases u.1 j <;> cases v.1 j <;> rfl)

def htCnotSymp {c : Nat} (j t : Fin c) (hjt : j ≠ t) : SympMap c :=
  have hd : decide (j = t) = false := decide_eq_false hjt
  have hd' : decide (t = j) = false := decide_eq_false (fun e => hjt e.symm)
  htInvolSympMap (htCnotApply j t)
    (fun u v => by
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
      · simp only [htCnotApply, sympAdd, htF2Add, htBasisIf]
        cases u.1 s <;> cases v.1 s <;> cases u.1 j <;> cases v.1 j <;> cases decide (s = t) <;> rfl
      · simp only [htCnotApply, sympAdd, htF2Add, htBasisIf]
        cases u.2 s <;> cases v.2 s <;> cases u.2 t <;> cases v.2 t <;> cases decide (s = j) <;> rfl)
    (fun v => by
      refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
      · simp only [htCnotApply, htF2Add, htBasisIf, hd, Bool.and_false, Bool.xor_false]
        cases v.1 s <;> cases v.1 j <;> cases decide (s = t) <;> rfl
      · simp only [htCnotApply, htF2Add, htBasisIf, hd', Bool.and_false, Bool.xor_false]
        cases v.2 s <;> cases v.2 t <;> cases decide (s = j) <;> rfl)
    (fun u v => by
      simp only [sympForm, htCnotApply, htF2Dot_add_left, htF2Dot_add_right, htF2Dot_basisIf_left,
        htF2Dot_basisIf_right, htF2Add_basisIf_apply, hd, hd', Bool.and_false, Bool.xor_false]
      cases htF2Dot u.1 v.2 <;> cases htF2Dot u.2 v.1 <;> cases u.1 j <;> cases v.1 j <;>
        cases u.2 t <;> cases v.2 t <;> rfl)

def htGateSymp {c : Nat} : HtCliffordGate c → SympMap c
  | .had j => htHadSymp j
  | .phaseS j => htPhaseSSymp j
  | .cnot j t hjt => htCnotSymp j t hjt
  | .pauliX _ => SympMap.id c
  | .pauliZ _ => SympMap.id c

/-- Composition `M ∘ N` in `Sp(2c, 𝔽₂)`. -/
def htSympComp {c : Nat} (M N : SympMap c) : SympMap c where
  apply := fun v => M.apply (N.apply v)
  inv := fun v => N.inv (M.inv v)
  apply_add := fun u v => by rw [N.apply_add, M.apply_add]
  left_inv := fun v => by rw [M.left_inv, N.left_inv]
  right_inv := fun v => by rw [N.right_inv, M.right_inv]
  preserves_form := fun u v => by rw [M.preserves_form, N.preserves_form]

/-- Covariance phases `η(g, v)`. -/
def htGatePhase {c : Nat} : HtCliffordGate c → SympVec c → HtCP
  | .had j, v => htSgn (v.1 j && v.2 j)
  | .phaseS j, v => if v.1 j then htI else 1
  | .cnot _ _ _, _ => 1
  | .pauliX j, v => htSgn (v.2 j)
  | .pauliZ j, v => htSgn (v.1 j)

theorem htHadApply_add_X {c : Nat} (j : Fin c) (v : SympVec c) :
    sympAdd (htHadApply j v) (htSympX j) =
      sympAdd (if xor (v.1 j) (v.2 j) then htSympZ j else htSympX j) v := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
  · by_cases ht : t = j
    · subst ht
      cases h1 : v.1 t <;> cases h2 : v.2 t <;>
        simp [htHadApply, sympAdd, htF2Add, htBasisIf, htSympX, htSympZ, htF2Basis, htF2Zero, h1, h2]
    · cases h1 : v.1 j <;> cases h2 : v.2 j <;>
        simp [htHadApply, sympAdd, htF2Add, htBasisIf, htSympX, htSympZ, htF2Basis, htF2Zero, h1, h2, ht]

theorem htHadApply_add_Z {c : Nat} (j : Fin c) (v : SympVec c) :
    sympAdd (htHadApply j v) (htSympZ j) =
      sympAdd (if xor (v.1 j) (v.2 j) then htSympX j else htSympZ j) v := by
  refine Prod.ext (funext fun t => ?_) (funext fun t => ?_) <;>
  · by_cases ht : t = j
    · subst ht
      cases h1 : v.1 t <;> cases h2 : v.2 t <;>
        simp [htHadApply, sympAdd, htF2Add, htBasisIf, htSympX, htSympZ, htF2Basis, htF2Zero, h1, h2]
    · cases h1 : v.1 j <;> cases h2 : v.2 j <;>
        simp [htHadApply, sympAdd, htF2Add, htBasisIf, htSympX, htSympZ, htF2Basis, htF2Zero, h1, h2, ht]

/-- `H_j W(v) = (-1)^{x_j z_j} W(H_j v) H_j`. -/
theorem htHad_covariance {c : Nat} (j : Fin c) (v : SympVec c) :
    matMul (htHadMat j) (htWeyl v) =
      matScale (htSgn (v.1 j && v.2 j)) (matMul (htWeyl (htHadApply j v)) (htHadMat j)) := by
  unfold htHadMat
  rw [matMul_scale_left, matMul_add_left, htWeyl_mul, htWeyl_mul, matMul_scale_right,
    matMul_add_right, htWeyl_mul, htWeyl_mul, htHadApply_add_X, htHadApply_add_Z]
  have hz : (htHadApply j v).2 j = v.1 j := by
    simp only [htHadApply, htF2Add_basisIf_apply_self]
    cases v.1 j <;> cases v.2 j <;> rfl
  simp only [htSympX, htSympZ, htF2Dot_zero_left, htF2Dot_zero_right, htF2Dot_basis_left,
    htF2Dot_basis_right, hz]
  cases h1 : v.1 j <;> cases h2 : v.2 j <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Bool.and_false, Bool.and_true, htSgn_false, htSgn_true] <;>
    funext i k <;> simp only [matScale, matAdd] <;> poly_ring_r

/-- `S_j W(v) = i^{x_j} W(S_j v) S_j`. -/
theorem htPhaseS_covariance {c : Nat} (j : Fin c) (v : SympVec c) :
    matMul (htPhaseSMat j) (htWeyl v) =
      matScale (if v.1 j then htI else 1) (matMul (htWeyl (htPhaseSApply j v)) (htPhaseSMat j)) := by
  funext i k
  rw [htMul_weyl_right]
  simp only [matScale]
  rw [htMul_weyl_left]
  simp only [htPhaseSMat, htMonoMat, htPhaseSApply]
  by_cases h : i = htShift k v.1
  · subst h
    simp only [htShift_self, ↓reduceIte, htShift_bits, htF2Dot_add_left, htF2Dot_basisIf_left,
      htSgn_xor, htF2Add_apply]
    generalize htSgn (htF2Dot v.2 (basisBits k)) = sg
    cases h1 : v.1 j <;> cases h2 : basisBits k j <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.xor_self, Bool.false_eq_true,
        ↓reduceIte, Bool.and_false, Bool.and_true, htSgn_false, htSgn_true]
    · poly_ring_r
    · poly_ring_r
    · poly_ring_r
    · rw [show htI * (sg * -1 * htI) = -(htI * htI) * sg by poly_ring_r, htI_mul_htI]
      poly_ring_r
  · have h' : ¬ htShift i v.1 = k := fun e => h ((htShift_eq_iff i k v.1).mpr e.symm)
    simp only [h, h', ↓reduceIte, zero_mul, mul_zero]

theorem htCnotPerm_shift {c : Nat} (j t : Fin c) (k : Fin (2 ^ c)) (x : BitVecF2 c) :
    htCnotPerm j t (htShift k x) = htShift (htCnotPerm j t k) (htF2Add x (htBasisIf (x j) t)) := by
  unfold htCnotPerm
  rw [htShift_shift, htShift_shift, htShift_bits]
  congr 1
  funext s
  simp only [htF2Add, htBasisIf]
  cases basisBits k j <;> cases x j <;> cases x s <;> cases decide (s = t) <;> rfl

/-- `CNOT_{jt} W(v) = W(CNOT_{jt} v) CNOT_{jt}`. -/
theorem htCnot_covariance {c : Nat} (j t : Fin c) (hjt : j ≠ t) (v : SympVec c) :
    matMul (htCnotMat j t) (htWeyl v) =
      matScale 1 (matMul (htWeyl (htCnotApply j t v)) (htCnotMat j t)) := by
  have hd' : decide (t = j) = false := decide_eq_false (fun e => hjt e.symm)
  funext i k
  rw [htMul_weyl_right]
  simp only [matScale]
  rw [htMul_weyl_left]
  simp only [htCnotMat, htMonoMat]
  have hkey := htCnotPerm_shift j t k v.1
  by_cases h : i = htCnotPerm j t (htShift k v.1)
  · have h' : htShift i (htCnotApply j t v).1 = htCnotPerm j t k := by
      rw [h, hkey]; exact htShift_self _ _
    rw [h']
    simp only [h, ↓reduceIte]
    have hdot : htF2Dot (htCnotApply j t v).2 (basisBits (htCnotPerm j t k)) =
        htF2Dot v.2 (basisBits k) := by
      simp only [htCnotApply, htCnotPerm, htShift_bits, htF2Dot_add_left, htF2Dot_add_right,
        htF2Dot_basisIf_left, htF2Dot_basisIf_right, hd', Bool.and_false, Bool.xor_false,
        htF2Add_basisIf_apply]
      cases htF2Dot v.2 (basisBits k) <;> cases v.2 t <;> cases basisBits k j <;> rfl
    rw [hdot]; poly_ring_r
  · have h' : ¬ htShift i (htCnotApply j t v).1 = htCnotPerm j t k := by
      intro e
      apply h
      rw [hkey]
      exact (htShift_eq_iff _ _ _).mpr e.symm
    simp only [h, h', ↓reduceIte, zero_mul, mul_zero]

/-- **Gate-level Pauli covariance**: `g W(v) = η(g, v) W(M_g v) g`. -/
theorem htGate_covariance {c : Nat} (g : HtCliffordGate c) (v : SympVec c) :
    matMul (htGateMat g) (htWeyl v) =
      matScale (htGatePhase g v) (matMul (htWeyl ((htGateSymp g).apply v)) (htGateMat g)) := by
  cases g with
  | had j => exact htHad_covariance j v
  | phaseS j => exact htPhaseS_covariance j v
  | cnot j t hjt => exact htCnot_covariance j t hjt v
  | pauliX j =>
      show matMul (htWeyl (htSympX j)) (htWeyl v) =
        matScale (htSgn (v.2 j)) (matMul (htWeyl v) (htWeyl (htSympX j)))
      rw [htWeyl_comm]
      congr 2
      simp [sympForm, htSympX, htF2Dot_basis_left, htF2Dot_zero_left]
  | pauliZ j =>
      show matMul (htWeyl (htSympZ j)) (htWeyl v) =
        matScale (htSgn (v.1 j)) (matMul (htWeyl v) (htWeyl (htSympZ j)))
      rw [htWeyl_comm]
      congr 2
      simp [sympForm, htSympZ, htF2Dot_basis_left, htF2Dot_zero_left]

/-! ##### Clifford circuits: unitary semantics, symplectic semantics, covariance -/

/-- Unitary semantics: `U_{g :: C} = U_C · g` (the head gate acts first). -/
def htEvalCliffordMat {c : Nat} : HtCliffordCircuit c → HtOp c
  | [] => matId (2 ^ c)
  | g :: C => matMul (htEvalCliffordMat C) (htGateMat g)

/-- Symplectic semantics: `M_{g :: C} = M_C ∘ M_g`. -/
def htCliffordToSymp {c : Nat} : HtCliffordCircuit c → SympMap c
  | [] => SympMap.id c
  | g :: C => htSympComp (htCliffordToSymp C) (htGateSymp g)

/-- Accumulated covariance phase. -/
def htCliffordPhase {c : Nat} : HtCliffordCircuit c → SympVec c → HtCP
  | [], _ => 1
  | g :: C, v => htGatePhase g v * htCliffordPhase C ((htGateSymp g).apply v)

theorem htEvalCliffordMat_unitary {c : Nat} (C : HtCliffordCircuit c) :
    IsUnitaryMat (htEvalCliffordMat C) := by
  induction C with
  | nil => exact isUnitaryMat_id _
  | cons g C ih => exact htIsUnitary_mul ih (htGateMat_unitary g)

/-- **Circuit-level Pauli covariance**: `U_C W(v) = η(C, v) W(M_C v) U_C`. -/
theorem htClifford_covariance {c : Nat} (C : HtCliffordCircuit c) (v : SympVec c) :
    matMul (htEvalCliffordMat C) (htWeyl v) =
      matScale (htCliffordPhase C v)
        (matMul (htWeyl ((htCliffordToSymp C).apply v)) (htEvalCliffordMat C)) := by
  induction C generalizing v with
  | nil =>
      simp only [htEvalCliffordMat, htCliffordPhase, htCliffordToSymp, SympMap.id]
      rw [matMul_id_left, matMul_id_right, htMatScale_one]
  | cons g C ih =>
      simp only [htEvalCliffordMat, htCliffordPhase, htCliffordToSymp, htSympComp]
      rw [matMul_assoc, htGate_covariance, matMul_scale_right, ← matMul_assoc, ih,
        matMul_scale_left, matMul_assoc, htMatScale_mul]

/-- Phases in `{1, -1, i, -i}`. -/
def htIsQuarterPhase (η : HtCP) : Prop := η = 1 ∨ η = -1 ∨ η = htI ∨ η = -htI

theorem htIsQuarterPhase_mul {a b : HtCP} (ha : htIsQuarterPhase a) (hb : htIsQuarterPhase b) :
    htIsQuarterPhase (a * b) := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    unfold htIsQuarterPhase <;> decide

theorem htIsQuarterPhase_unit {a : HtCP} (ha : htIsQuarterPhase a) :
    conj a * a = 1 ∧ normSq a = 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem htIsQuarterPhase_sgn (b : Bool) : htIsQuarterPhase (htSgn b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem htGatePhase_quarter {c : Nat} (g : HtCliffordGate c) (v : SympVec c) :
    htIsQuarterPhase (htGatePhase g v) := by
  cases g with
  | had j => exact htIsQuarterPhase_sgn _
  | phaseS j =>
      show htIsQuarterPhase (if v.1 j then htI else 1)
      cases v.1 j
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
  | cnot j t hjt => exact Or.inl rfl
  | pauliX j => exact htIsQuarterPhase_sgn _
  | pauliZ j => exact htIsQuarterPhase_sgn _

theorem htCliffordPhase_quarter {c : Nat} (C : HtCliffordCircuit c) (v : SympVec c) :
    htIsQuarterPhase (htCliffordPhase C v) := by
  induction C generalizing v with
  | nil => exact Or.inl rfl
  | cons g C ih => exact htIsQuarterPhase_mul (htGatePhase_quarter g v) (ih _)

/-- **Clifford conjugation law (`htClifford_conjugation`)**: for every Clifford circuit `C` and
    every Pauli `v`, `U_C W(v) U_C† = η W(M_C v)` with `η ∈ {±1, ±i}` and `|η|² = 1`. -/
theorem htClifford_conjugation {c : Nat} (C : HtCliffordCircuit c) (v : SympVec c) :
    ∃ η : HtCP, htIsQuarterPhase η ∧ normSq η = 1 ∧
      matMul (matMul (htEvalCliffordMat C) (htWeyl v)) (cAdjoint (htEvalCliffordMat C)) =
        matScale η (htWeyl ((htCliffordToSymp C).apply v)) := by
  refine ⟨htCliffordPhase C v, htCliffordPhase_quarter C v,
    (htIsQuarterPhase_unit (htCliffordPhase_quarter C v)).2, ?_⟩
  rw [htClifford_covariance, matMul_scale_left, matMul_assoc, (htEvalCliffordMat_unitary C).2,
    matMul_id_right]

/-! ##### Kets: operator action, norms, and the stabilizer predicate -/

theorem htCMatVec_weyl {c : Nat} (v : SympVec c) (φ : HtKet c) (i : Fin (2 ^ c)) :
    cMatVec (htWeyl v) φ i = htSgn (htF2Dot v.2 (basisBits (htShift i v.1))) * φ (htShift i v.1) := by
  simp only [cMatVec]
  rw [finSum_eq_single (htShift i v.1) (fun l hl => by
    have hne : ¬ i = htShift l v.1 := fun e => hl ((htShift_eq_iff i l v.1).mp e)
    simp only [htWeyl, hne, ↓reduceIte, zero_mul])]
  simp only [htWeyl, htShift_self, ↓reduceIte]

theorem htCMatVec_matMul {c : Nat} (A B : HtOp c) (φ : HtKet c) :
    cMatVec (matMul A B) φ = cMatVec A (cMatVec B φ) := by
  funext i
  simp only [cMatVec, matMul]
  calc finSum (fun j => finSum (fun l => A i l * B l j) * φ j)
      = finSum (fun j => finSum (fun l => A i l * B l j * φ j)) :=
        finSum_congr (fun j => (finSum_mul_right _ _).symm)
    _ = finSum (fun l => finSum (fun j => A i l * B l j * φ j)) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun j => B l j * φ j)) :=
        finSum_congr (fun l => by
          rw [← finSum_mul_left]; exact finSum_congr (fun j => mul_assoc _ _ _))

theorem htCMatVec_scale_mat {c : Nat} (a : HtCP) (A : HtOp c) (φ : HtKet c) :
    cMatVec (matScale a A) φ = fun i => a * cMatVec A φ i := by
  funext i
  simp only [cMatVec, matScale]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc _ _ _)

theorem htCMatVec_scale_vec {c : Nat} (A : HtOp c) (a : HtCP) (φ : HtKet c) :
    cMatVec A (fun i => a * φ i) = fun i => a * cMatVec A φ i := by
  funext i
  simp only [cMatVec]
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_left_comm _ _ _)

theorem htCMatVec_add_vec {c : Nat} (A : HtOp c) (φ χ : HtKet c) :
    cMatVec A (fun i => φ i + χ i) = fun i => cMatVec A φ i + cMatVec A χ i := by
  funext i
  simp only [cMatVec]
  rw [← finSum_add]
  exact finSum_congr (fun j => left_distrib _ _ _)

theorem htCMatVec_sub_vec {c : Nat} (A : HtOp c) (φ χ : HtKet c) :
    cMatVec A (fun i => φ i - χ i) = fun i => cMatVec A φ i - cMatVec A χ i := by
  funext i
  simp only [cMatVec]
  rw [← finSum_sub]
  exact finSum_congr (fun j => mul_sub _ _ _)

theorem htCMatVec_id {c : Nat} (φ : HtKet c) : cMatVec (matId (2 ^ c)) φ = φ := by
  funext i
  simp only [cMatVec, matId]
  rw [finSum_eq_single i (fun l hl => by
    have hne : ¬ i = l := fun e => hl e.symm
    simp only [hne, ↓reduceIte, zero_mul])]
  simp only [↓reduceIte, one_mul]

/-- Parallelogram law for kets. -/
theorem htCNormSq_parallelogram {c : Nat} (φ χ : HtKet c) :
    cNormSq (fun i => φ i + χ i) + cNormSq (fun i => φ i - χ i) =
      (cNormSq φ + cNormSq φ) + (cNormSq χ + cNormSq χ) := by
  unfold cNormSq
  rw [← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add]
  exact finSum_congr (fun i => by simp only [normSq, add_re, add_im, sub_re, sub_im]; poly_ring_r)

/-- `φ` is an eigenvector of `W(v)`. -/
def htStab {c : Nat} (φ : HtKet c) (v : SympVec c) : Prop :=
  ∃ lam : HtCP, cMatVec (htWeyl v) φ = fun i => lam * φ i

/-- Lagrangian-type stabilizer dichotomy: every `b` is either a stabilizer of `φ` or anticommutes
    with one. -/
def htLagr {c : Nat} (φ : HtKet c) : Prop :=
  ∀ b : SympVec c, htStab φ b ∨ ∃ g, htStab φ g ∧ sympForm g b = true

theorem htStab_zero {c : Nat} (φ : HtKet c) : htStab φ (sympZero c) :=
  ⟨1, by rw [htWeyl_zero, htCMatVec_id]; funext i; exact (one_mul _).symm⟩

theorem htStab_add {c : Nat} {φ : HtKet c} {a b : SympVec c}
    (ha : htStab φ a) (hb : htStab φ b) : htStab φ (sympAdd a b) := by
  obtain ⟨la, hla⟩ := ha
  obtain ⟨lb, hlb⟩ := hb
  have hW : htWeyl (sympAdd a b) =
      matScale (htSgn (htF2Dot a.2 b.1)) (matMul (htWeyl a) (htWeyl b)) := by
    rw [htWeyl_mul, htMatScale_mul, htSgn_mul_self, htMatScale_one]
  refine ⟨htSgn (htF2Dot a.2 b.1) * (lb * la), ?_⟩
  rw [hW, htCMatVec_scale_mat, htCMatVec_matMul, hlb, htCMatVec_scale_vec, hla]
  funext i; poly_ring_r

theorem htStab_linComb {c d : Nat} {φ : HtKet c} :
    ∀ (L : Fin d → SympVec c), (∀ j, htStab φ (L j)) →
      ∀ coeff : Fin d → Bool, htStab φ (sympLinComb coeff L) := by
  induction d with
  | zero =>
      intro L _ coeff
      have h0 : sympLinComb coeff L = sympZero c :=
        Prod.ext (funext fun _ => htFinXorSum_eq_false (fun i => i.elim0))
          (funext fun _ => htFinXorSum_eq_false (fun i => i.elim0))
      rw [h0]; exact htStab_zero φ
  | succ d ih =>
      intro L hL coeff
      have hsplit : sympLinComb coeff L =
          sympAdd (sympLinComb (fun i : Fin d => coeff i.castSucc) (fun i => L i.castSucc))
            (if coeff (Fin.last d) then L (Fin.last d) else sympZero c) := by
        refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;>
          (simp only [sympLinComb, sympAdd, htF2LinComb, htFinXorSum, htF2Add, sympZero];
           cases coeff (Fin.last d) <;> rfl)
      rw [hsplit]
      refine htStab_add (ih _ (fun i => hL i.castSucc) _) ?_
      cases coeff (Fin.last d)
      · exact htStab_zero φ
      · exact hL (Fin.last d)

theorem htStab_span {c d : Nat} {φ : HtKet c} {L : Fin d → SympVec c}
    (hL : ∀ j, htStab φ (L j)) {v : SympVec c} (hv : sympInSpan L v) : htStab φ v := by
  obtain ⟨coeff, rfl⟩ := hv
  exact htStab_linComb L hL coeff

/-- Eigenvalues of Weyl operators on unit kets are unit scalars. -/
theorem htStab_eigen_unit {c : Nat} {φ : HtKet c} (hn : cNormSq φ = 1) {v : SympVec c}
    {lam : HtCP} (h : cMatVec (htWeyl v) φ = fun i => lam * φ i) : normSq lam = 1 := by
  have h1 := cNormSq_cMatVec_of_unitary (htWeyl_unitary v) φ
  rw [h, cNormSq_scale, hn, mul_one] at h1
  exact h1

/-! ##### Constructive unit-norm stabilizer states by sign filtering -/

/-- Phase `μ(a)` making `μ(a) W(a)` an involution: `(μ W(a))² = I`. -/
def htPhaseFix {c : Nat} (a : SympVec c) : HtCP := if htF2Dot a.2 a.1 then htI else 1

theorem htPhaseFix_sq {c : Nat} (a : SympVec c) :
    htPhaseFix a * (htPhaseFix a * htSgn (htF2Dot a.2 a.1)) = 1 := by
  unfold htPhaseFix
  cases htF2Dot a.2 a.1 <;> decide

theorem htPhaseFix_unit {c : Nat} (a : SympVec c) :
    conj (htPhaseFix a) * htPhaseFix a = 1 ∧ normSq (htPhaseFix a) = 1 := by
  unfold htPhaseFix
  cases htF2Dot a.2 a.1 <;> decide

/-- The involutive unitary `A_a = μ(a) W(a)` acting on kets. -/
def htHermW {c : Nat} (a : SympVec c) (φ : HtKet c) : HtKet c :=
  fun i => htPhaseFix a * cMatVec (htWeyl a) φ i

theorem htHermW_invol {c : Nat} (a : SympVec c) (φ : HtKet c) : htHermW a (htHermW a φ) = φ := by
  unfold htHermW
  rw [htCMatVec_scale_vec, ← htCMatVec_matMul, htWeyl_mul, htSympAdd_self, htWeyl_zero,
    htCMatVec_scale_mat, htCMatVec_id]
  funext i
  calc htPhaseFix a * (htPhaseFix a * (htSgn (htF2Dot a.2 a.1) * φ i))
      = (htPhaseFix a * (htPhaseFix a * htSgn (htF2Dot a.2 a.1))) * φ i := by poly_ring_r
    _ = φ i := by rw [htPhaseFix_sq, one_mul]

theorem htHermW_norm {c : Nat} (a : SympVec c) (φ : HtKet c) : cNormSq (htHermW a φ) = cNormSq φ := by
  unfold htHermW
  rw [cNormSq_scale, (htPhaseFix_unit a).2, one_mul,
    cNormSq_cMatVec_of_unitary (htWeyl_unitary a)]

theorem htHermW_add {c : Nat} (a : SympVec c) (φ χ : HtKet c) :
    htHermW a (fun i => φ i + χ i) = fun i => htHermW a φ i + htHermW a χ i := by
  unfold htHermW
  rw [htCMatVec_add_vec]
  funext i; exact left_distrib _ _ _

theorem htHermW_scale {c : Nat} (a : SympVec c) (k : HtCP) (φ : HtKet c) :
    htHermW a (fun i => k * φ i) = fun i => k * htHermW a φ i := by
  unfold htHermW
  rw [htCMatVec_scale_vec]
  funext i; exact mul_left_comm _ _ _

/-- `W(x) A_a = (-1)^{ω(x, a)} A_a W(x)` on kets. -/
theorem htWeyl_hermW {c : Nat} (x a : SympVec c) (φ : HtKet c) :
    cMatVec (htWeyl x) (htHermW a φ) =
      fun i => htSgn (sympForm x a) * htHermW a (cMatVec (htWeyl x) φ) i := by
  unfold htHermW
  rw [htCMatVec_scale_vec, ← htCMatVec_matMul, htWeyl_comm, htCMatVec_scale_mat, htCMatVec_matMul]
  funext i; exact mul_left_comm _ _ _

theorem htDyadic_half_add_half :
    DyadicQ.invSqrt2 * DyadicQ.invSqrt2 + DyadicQ.invSqrt2 * DyadicQ.invSqrt2 = 1 := by decide

/-- **Sign-filter step**: from a unit ket `ψ` satisfying the Lagrangian dichotomy and any `a`,
    build a unit ket `ψ'` that is an eigenvector of `W(a)`, still satisfies the dichotomy, and
    keeps every old stabilizer commuting with `a`. If `a` anticommutes with a stabilizer `g`, then
    `ψ' = (ψ + A_a ψ) / sqrt(2)` and `W(g)` swaps the two halves, so `‖ψ + A_a ψ‖² = 2` exactly. -/
theorem htStab_filter_step {c : Nat} (ψ : HtKet c) (hn : cNormSq ψ = 1) (hL : htLagr ψ)
    (a : SympVec c) :
    ∃ ψ' : HtKet c, cNormSq ψ' = 1 ∧ htLagr ψ' ∧ htStab ψ' a ∧
      ∀ x, htStab ψ x → sympForm x a = false → htStab ψ' x := by
  rcases hL a with ha | ⟨g, hg, hga⟩
  · exact ⟨ψ, hn, hL, ha, fun x hx _ => hx⟩
  · have hg0 := hg
    obtain ⟨lam, hlam⟩ := hg0
    let p : HtKet c := fun i => ψ i + htHermW a ψ i
    let m : HtKet c := fun i => ψ i - htHermW a ψ i
    let ψ' : HtKet c := fun i => htInvSqrt2 * p i
    have hWp : cMatVec (htWeyl g) p = fun i => lam * m i := by
      show cMatVec (htWeyl g) (fun i => ψ i + htHermW a ψ i) = fun i => lam * (ψ i - htHermW a ψ i)
      rw [htCMatVec_add_vec, htWeyl_hermW, hlam, hga, htHermW_scale]
      funext i; simp only [htSgn_true]; poly_ring_r
    have hlamu : normSq lam = 1 := htStab_eigen_unit hn hlam
    have hpm : cNormSq p = cNormSq m := by
      have h1 := cNormSq_cMatVec_of_unitary (htWeyl_unitary g) p
      rw [hWp, cNormSq_scale, hlamu, one_mul] at h1
      exact h1.symm
    have hpar : cNormSq p + cNormSq m = (1 + 1) + (1 + 1) := by
      have h := htCNormSq_parallelogram ψ (htHermW a ψ)
      rw [htHermW_norm, hn] at h
      exact h
    rw [← hpm] at hpar
    have hnorm' : cNormSq ψ' = 1 := by
      show cNormSq (fun i => htInvSqrt2 * p i) = 1
      rw [cNormSq_scale]
      have hX : cNormSq p = DyadicQ.invSqrt2 * DyadicQ.invSqrt2 * ((1 + 1) + (1 + 1)) := by
        calc cNormSq p
            = (DyadicQ.invSqrt2 * DyadicQ.invSqrt2 + DyadicQ.invSqrt2 * DyadicQ.invSqrt2) *
                cNormSq p := by rw [htDyadic_half_add_half, one_mul]
          _ = DyadicQ.invSqrt2 * DyadicQ.invSqrt2 * (cNormSq p + cNormSq p) := by poly_ring_r
          _ = _ := by rw [hpar]
      rw [hX]; decide
    have hAp : htHermW a p = p := by
      show htHermW a (fun i => ψ i + htHermW a ψ i) = fun i => ψ i + htHermW a ψ i
      rw [htHermW_add, htHermW_invol]
      funext i; exact add_comm _ _
    have hAψ' : htHermW a ψ' = ψ' := by
      show htHermW a (fun i => htInvSqrt2 * p i) = fun i => htInvSqrt2 * p i
      rw [htHermW_scale, hAp]
    have hstab_a : htStab ψ' a := by
      refine ⟨conj (htPhaseFix a), ?_⟩
      have hW : cMatVec (htWeyl a) ψ' = fun i => conj (htPhaseFix a) * htHermW a ψ' i := by
        funext i
        unfold htHermW
        rw [← mul_assoc, (htPhaseFix_unit a).1, one_mul]
      rw [hW, hAψ']
    have hpres : ∀ x, htStab ψ x → sympForm x a = false → htStab ψ' x := by
      intro x hx hxa
      obtain ⟨κ, hκ⟩ := hx
      refine ⟨κ, ?_⟩
      show cMatVec (htWeyl x) (fun i => htInvSqrt2 * (ψ i + htHermW a ψ i)) =
        fun i => κ * (htInvSqrt2 * (ψ i + htHermW a ψ i))
      rw [htCMatVec_scale_vec, htCMatVec_add_vec, htWeyl_hermW, hxa, hκ, htHermW_scale]
      funext i; simp only [htSgn_false]; poly_ring_r
    refine ⟨ψ', hnorm', ?_, hstab_a, hpres⟩
    intro b
    cases hab : sympForm a b
    · cases hgb : sympForm g b
      · rcases hL b with hb | ⟨h, hh, hhb⟩
        · exact Or.inl (hpres b hb (by rw [sympForm_symm]; exact hab))
        · cases hha : sympForm h a
          · exact Or.inr ⟨h, hpres h hh hha, hhb⟩
          · refine Or.inr ⟨sympAdd h g, hpres _ (htStab_add hh hg) ?_, ?_⟩
            · rw [sympForm_add_left, hha, hga]; rfl
            · rw [sympForm_add_left, hhb, hgb]; rfl
      · rcases hL (sympAdd b a) with hba | ⟨g2, hg2, hg2ba⟩
        · have h1 : htStab ψ' (sympAdd b a) := hpres _ hba (by
            rw [sympForm_add_left, sympForm_symm b a, hab, sympForm_self]; rfl)
          have h2 := htStab_add h1 hstab_a
          have heq : sympAdd (sympAdd b a) a = b :=
            Prod.ext (by show htF2Add (htF2Add b.1 a.1) a.1 = b.1
                         rw [htF2Add_assoc, htF2Add_self, htF2Add_zero])
              (by show htF2Add (htF2Add b.2 a.2) a.2 = b.2
                  rw [htF2Add_assoc, htF2Add_self, htF2Add_zero])
          rw [heq] at h2
          exact Or.inl h2
        · rw [sympForm_add_right] at hg2ba
          cases hg2a : sympForm g2 a
          · rw [hg2a, Bool.xor_false] at hg2ba
            exact Or.inr ⟨g2, hpres g2 hg2 hg2a, hg2ba⟩
          · have hg2b : sympForm g2 b = false := by
              cases h' : sympForm g2 b
              · rfl
              · rw [h', hg2a] at hg2ba; cases hg2ba
            refine Or.inr ⟨sympAdd g2 g, hpres _ (htStab_add hg2 hg) ?_, ?_⟩
            · rw [sympForm_add_left, hg2a, hga]; rfl
            · rw [sympForm_add_left, hg2b, hgb]; rfl
    · exact Or.inr ⟨a, hstab_a, hab⟩

/-- `|0^c⟩`. -/
def htZeroKet (c : Nat) : HtKet c := fun i => if i = basisIndex (htF2Zero c) then 1 else 0

theorem htZeroKet_norm (c : Nat) : cNormSq (htZeroKet c) = 1 := by
  unfold cNormSq htZeroKet
  rw [finSum_eq_single (basisIndex (htF2Zero c)) (fun l hl => by
    simp only [hl, ↓reduceIte]; decide)]
  simp only [↓reduceIte]; decide

theorem htZeroKet_stabZ (c : Nat) (z : BitVecF2 c) : htStab (htZeroKet c) (htF2Zero c, z) := by
  refine ⟨1, ?_⟩
  funext i
  rw [htCMatVec_weyl]
  simp only [htShift_zero]
  unfold htZeroKet
  by_cases h : i = basisIndex (htF2Zero c)
  · subst h
    simp only [basisBits_basisIndex, htF2Dot_zero_right, htSgn_false, ↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

theorem htZeroKet_lagr (c : Nat) : htLagr (htZeroKet c) := by
  intro b
  by_cases hb : b.1 = htF2Zero c
  · have hbeq : b = (htF2Zero c, b.2) := Prod.ext hb rfl
    rw [hbeq]
    exact Or.inl (htZeroKet_stabZ c b.2)
  · obtain ⟨j, hj⟩ := exists_bit_true_of_ne_zero (s := b.1) (fun h => hb h)
    refine Or.inr ⟨htSympZ j, htZeroKet_stabZ c (htF2Basis j), ?_⟩
    simp only [sympForm, htSympZ, htF2Dot_zero_left, htF2Dot_basis_left, hj, Bool.false_xor]

/-- Every isotropic family has a joint unit-norm eigenvector (with the Lagrangian dichotomy). -/
theorem htStabilizer_family {c : Nat} :
    ∀ (m : Nat) (F : Fin m → SympVec c), sympIsIsotropic F →
      ∃ ψ : HtKet c, cNormSq ψ = 1 ∧ htLagr ψ ∧ ∀ i, htStab ψ (F i)
  | 0, _, _ => ⟨htZeroKet c, htZeroKet_norm c, htZeroKet_lagr c, fun i => i.elim0⟩
  | m + 1, F, hiso => by
      obtain ⟨ψ, hn, hL, hS⟩ :=
        htStabilizer_family m (fun i => F i.castSucc) (fun i j => hiso i.castSucc j.castSucc)
      obtain ⟨ψ', hn', hL', ha, hpres⟩ := htStab_filter_step ψ hn hL (F (Fin.last m))
      exact ⟨ψ', hn', hL', fun i =>
        Fin.lastCases ha (fun i' => hpres _ (hS i') (hiso i'.castSucc (Fin.last m))) i⟩

/-- **Unit-norm stabilizer state of a Lagrangian (`htLagrangian_stabilizer_state`)**:
    every isotropic `L` has an explicit ket `ψ_L` over `Z[1/sqrt(2), i]` with `‖ψ_L‖² = 1`
    exactly, which is a unit-eigenvalue eigenvector of `W(v)` for every `v ∈ span(L)`. -/
theorem htLagrangian_stabilizer_state {c d : Nat} (L : Fin d → SympVec c)
    (hiso : sympIsIsotropic L) :
    ∃ ψ : HtKet c, cNormSq ψ = 1 ∧
      ∀ v, sympInSpan L v →
        ∃ lam : HtCP, normSq lam = 1 ∧ cMatVec (htWeyl v) ψ = fun i => lam * ψ i := by
  obtain ⟨ψ, hn, _, hS⟩ := htStabilizer_family d L hiso
  refine ⟨ψ, hn, fun v hv => ?_⟩
  obtain ⟨lam, hlam⟩ := htStab_span hS hv
  exact ⟨lam, htStab_eigen_unit hn hlam, hlam⟩

/-! ##### `Z`-eigenstate support confinement and bad-set retention -/

theorem htCMatVec_weylZ {c : Nat} (z : BitVecF2 c) (φ : HtKet c) (i : Fin (2 ^ c)) :
    cMatVec (htWeyl (htF2Zero c, z)) φ i = htSgn (htF2Dot z (basisBits i)) * φ i := by
  rw [htCMatVec_weyl]; simp only [htShift_zero]

theorem htTwo_mul_eq_zero {w : HtCP} (h : (1 + 1) * w = 0) : w = 0 :=
  calc w = (htInvSqrt2 * htInvSqrt2 + htInvSqrt2 * htInvSqrt2) * w := by
          rw [htInvSqrt2_sq_two, one_mul]
    _ = htInvSqrt2 * htInvSqrt2 * ((1 + 1) * w) := by poly_ring_r
    _ = 0 := by rw [h, mul_zero]

/-- **`Z`-eigenstate support confinement (`htZ_eigen_support`)**: if `Z(z) ψ = (-1)^b ψ`, then
    `ψ u = 0` for every basis state `u` with `⟨z, u⟩ ≠ b`. -/
theorem htZ_eigen_support {c : Nat} (ψ : HtKet c) (z : BitVecF2 c) (b : Bool)
    (h : cMatVec (htWeyl (htF2Zero c, z)) ψ = fun i => htSgn b * ψ i) :
    ∀ u, htF2Dot z (basisBits u) ≠ b → ψ u = 0 := by
  intro u hu
  have hu' := congrFun h u
  rw [htCMatVec_weylZ] at hu'
  have hnb : htF2Dot z (basisBits u) = !b := by
    cases hz : htF2Dot z (basisBits u) <;> cases b <;> simp_all
  rw [hnb] at hu'
  apply htTwo_mul_eq_zero
  cases b
  · simp only [Bool.not_false, htSgn_true, htSgn_false] at hu'
    calc (1 + 1) * ψ u = 1 * ψ u - -1 * ψ u := by poly_ring_r
      _ = 1 * ψ u - 1 * ψ u := by rw [hu']
      _ = 0 := sub_self _
  · simp only [Bool.not_true, htSgn_true, htSgn_false] at hu'
    calc (1 + 1) * ψ u = 1 * ψ u - -1 * ψ u := by poly_ring_r
      _ = 1 * ψ u - 1 * ψ u := by rw [← hu']
      _ = 0 := sub_self _

/-- `Z[1/sqrt(2), i]` has no zero divisors. -/
theorem htCP_eq_zero_of_mul {x y : HtCP} (h : x * y = 0) (hy : y ≠ 0) : x = 0 := by
  have h2 : x * ofReal (normSq y) = 0 := by rw [← mul_conj, ← mul_assoc, h, zero_mul]
  have hn : normSq y ≠ 0 := by
    intro hn0
    apply hy
    by_cases hre : y.re = 0
    · by_cases him : y.im = 0
      · exact ComplexPair.ext hre him
      · have hpos : 0 < normSq y := add_pos_of_nonneg_of_pos (mul_self_nonneg y.re) (mul_self_pos him)
        exact absurd hn0 (ne_of_lt hpos).symm
    · have hpos : 0 < normSq y := by
        unfold normSq
        rw [add_comm]
        exact add_pos_of_nonneg_of_pos (mul_self_nonneg y.im) (mul_self_pos hre)
      exact absurd hn0 (ne_of_lt hpos).symm
  have hre : x.re * normSq y = 0 := by
    have := congrArg ComplexPair.re h2
    simp only [mul_re, ofReal_re, ofReal_im, zero_re, mul_zero, sub_zero] at this
    exact this
  have him : x.im * normSq y = 0 := by
    have := congrArg ComplexPair.im h2
    simp only [mul_im, ofReal_re, ofReal_im, zero_im, mul_zero, zero_add] at this
    exact this
  exact ComplexPair.ext ((mul_eq_zero hre).resolve_right hn) ((mul_eq_zero him).resolve_right hn)

theorem htSgn_inj {a b : Bool} (h : htSgn a = htSgn b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- A `Z(z)` eigenvalue is read off from any nonzero amplitude. -/
theorem htZ_eigen_sign {c : Nat} {φ : HtKet c} {z : BitVecF2 c} {lam : HtCP}
    (h : cMatVec (htWeyl (htF2Zero c, z)) φ = fun i => lam * φ i) {u : Fin (2 ^ c)}
    (hu : φ u ≠ 0) : lam = htSgn (htF2Dot z (basisBits u)) := by
  have hu' := congrFun h u
  rw [htCMatVec_weylZ] at hu'
  have hz : (lam - htSgn (htF2Dot z (basisBits u))) * φ u = 0 := by
    rw [sub_mul, ← hu', sub_self]
  exact (sub_eq_zero_iff _ _).mp (htCP_eq_zero_of_mul hz hu)

/-- A unit ket has a nonzero amplitude, found by finite search. -/
theorem htExists_ne_zero {c : Nat} (ψ : HtKet c) (h : cNormSq ψ = 1) : ∃ u, ψ u ≠ 0 := by
  cases hf : htFindTrueFin (fun u => !(decide (ψ u = 0))) with
  | some u =>
      have hu := htFindTrueFin_some hf
      exact ⟨u, by simpa using hu⟩
  | none =>
      have hall : ∀ u, ψ u = 0 := fun u => by
        have hu := htFindTrueFin_none hf u
        simpa using hu
      have h0 : cNormSq ψ = 0 := by
        unfold cNormSq
        exact finSum_eq_zero (fun u => by rw [hall u]; decide)
      rw [h0] at h
      exact absurd h (by decide)

/-- Affine `Z`-kernel `{x : G_i · (x ⊕ u0) = 0 ∀ i}`. -/
def htShiftedKernel {c k : Nat} (G : Fin k → BitVecF2 c) (u0 : BitVecF2 c) (x : BitVecF2 c) : Bool :=
  (List.finRange k).all (fun i => !(htF2Dot (G i) (htF2Add x u0)))

/-- Union of two affine `Z`-kernels. -/
def htCosetBad {c k1 k2 : Nat} (G1 : Fin k1 → BitVecF2 c) (G2 : Fin k2 → BitVecF2 c)
    (u0 u1 : BitVecF2 c) (x : BitVecF2 c) : Bool :=
  htShiftedKernel G1 u0 x || htShiftedKernel G2 u1 x

/-- Diagonal projector `Π_B` onto the computational-basis bad set `B`. -/
def htBadProj {c : Nat} (B : BitVecF2 c → Bool) : HtOp c :=
  fun i k => if i = k ∧ B (basisBits i) = true then 1 else 0

theorem htBadProj_apply {c : Nat} (B : BitVecF2 c → Bool) (φ : HtKet c) :
    cMatVec (htBadProj B) φ = fun i => if B (basisBits i) = true then φ i else 0 := by
  funext i
  simp only [cMatVec, htBadProj]
  rw [finSum_eq_single i (fun l hl => by
    have hne : ¬ (i = l ∧ B (basisBits i) = true) := fun e => hl e.1.symm
    simp only [hne, ↓reduceIte, zero_mul])]
  cases B (basisBits i) <;> simp [one_mul, zero_mul]

theorem htCountBoolVecs_shift_le {c : Nat} (P : BitVecF2 c → Bool) (u0 : BitVecF2 c) :
    countBoolVecs c (fun x => P (htF2Add x u0)) ≤ countBoolVecs c P := by
  unfold countBoolVecs
  refine htList_length_le_of_inj (htList_nodup_filter _ (allBitVecs_nodup c))
    (fun x => htF2Add x u0) (fun x _ y _ hxy => ?_) (fun x hx => ?_)
  · have h := congrArg (fun w => htF2Add w u0) hxy
    simp only [htF2Add_assoc, htF2Add_self, htF2Add_zero] at h
    exact h
  · exact List.mem_filter.mpr ⟨mem_allBitVecs _, (List.mem_filter.mp hx).2⟩

theorem htShiftedKernel_count {c k : Nat} (G : Fin k → BitVecF2 c) (u0 : BitVecF2 c) :
    countBoolVecs c (htShiftedKernel G u0) ≤
      countBoolVecs c (fun x => (List.finRange k).all (fun i => !(htF2Dot (G i) x))) :=
  htCountBoolVecs_shift_le (fun x => (List.finRange k).all (fun i => !(htF2Dot (G i) x))) u0

/-- A joint eigenvector of all `Z(G_i)` is supported inside the affine kernel through any of its
    nonzero amplitudes. -/
theorem htZ_family_support {c k : Nat} (φ : HtKet c) (G : Fin k → BitVecF2 c)
    (hZ : ∀ i, ∃ lam : HtCP, cMatVec (htWeyl (htF2Zero c, G i)) φ = fun j => lam * φ j)
    (u0 : Fin (2 ^ c)) (hu0 : φ u0 ≠ 0) :
    ∀ u, φ u ≠ 0 → htShiftedKernel G (basisBits u0) (basisBits u) = true := by
  intro u hu
  unfold htShiftedKernel
  refine List.all_eq_true.mpr (fun i _ => ?_)
  obtain ⟨lam, hlam⟩ := hZ i
  have hsame : htF2Dot (G i) (basisBits u) = htF2Dot (G i) (basisBits u0) :=
    htSgn_inj ((htZ_eigen_sign hlam hu).symm.trans (htZ_eigen_sign hlam hu0))
  rw [htF2Dot_add_right, hsame, Bool.xor_self]
  rfl

/-- **Stabilizer Bad-Set Unit Retention (`htClifford_stabilizer_unit_retention`)**:
    for every `c`-qubit Clifford circuit `C` (unitary `U_C`, symplectic image `M_C`) there are
    - a Lagrangian `L` with independent `G1 ⊆ span(L) ∩ Z_0` and `G2 ⊆ M_C(span(L)) ∩ Z_0`,
    - a stabilizer ket `ψ_L` over `Z[1/sqrt(2), i]` with `‖ψ_L‖² = 1` exactly, a unit-eigenvalue
      eigenvector of `W(v)` for every `v ∈ span(L)`, and
    - shifts `u0, u1` defining the bad set `B = (u0 + G1^⊥) ∪ (u1 + G2^⊥)` with
      `|B| ≤ 2^⌈c/2⌉ + 2^⌊c/2⌋` and `2^⌊c/2⌋ |B| ≤ 2 · 2^c`,
    such that `Π_B ψ_L = ψ_L`, `Π_B U_C ψ_L = U_C ψ_L`, and `‖Π_B U_C Π_B ψ_L‖² = 1`. -/
theorem htClifford_stabilizer_unit_retention (c : Nat) (C : HtCliffordCircuit c) :
    ∃ (L : Fin c → SympVec c) (G1 : Fin (c / 2) → BitVecF2 c) (G2 : Fin (c - c / 2) → BitVecF2 c)
      (ψ : HtKet c) (u0 u1 : BitVecF2 c),
      sympIndep L ∧ sympIsIsotropic L ∧
      htF2Indep G1 ∧ (∀ i, sympInSpan L (htF2Zero c, G1 i)) ∧
      htF2Indep G2 ∧
        (∀ r, ∃ w, sympInSpan L w ∧ (htCliffordToSymp C).apply w = (htF2Zero c, G2 r)) ∧
      cNormSq ψ = 1 ∧
      (∀ v, sympInSpan L v →
        ∃ lam : HtCP, normSq lam = 1 ∧ cMatVec (htWeyl v) ψ = fun i => lam * ψ i) ∧
      countBoolVecs c (htCosetBad G1 G2 u0 u1) ≤ 2 ^ (c - c / 2) + 2 ^ (c / 2) ∧
      2 ^ (c / 2) * countBoolVecs c (htCosetBad G1 G2 u0 u1) ≤ 2 * 2 ^ c ∧
      cMatVec (htBadProj (htCosetBad G1 G2 u0 u1)) ψ = ψ ∧
      cMatVec (htBadProj (htCosetBad G1 G2 u0 u1)) (cMatVec (htEvalCliffordMat C) ψ) =
        cMatVec (htEvalCliffordMat C) ψ ∧
      cNormSq (cMatVec (htBadProj (htCosetBad G1 G2 u0 u1))
        (cMatVec (htEvalCliffordMat C) (cMatVec (htBadProj (htCosetBad G1 G2 u0 u1)) ψ))) = 1 := by
  obtain ⟨L, G1, G2, hLind, hLiso, hG1ind, hG1span, hG2ind, hG2img, hcnt1, hcnt2, _⟩ :=
    symplectic_clifford_linked_isotropic_supports c (htCliffordToSymp C)
  obtain ⟨ψ, hn, hstab⟩ := htLagrangian_stabilizer_state L hLiso
  let U := htEvalCliffordMat C
  let φ := cMatVec U ψ
  have hφn : cNormSq φ = 1 := by
    show cNormSq (cMatVec U ψ) = 1
    rw [cNormSq_cMatVec_of_unitary (htEvalCliffordMat_unitary C), hn]
  obtain ⟨u0, hu0⟩ := htExists_ne_zero ψ hn
  obtain ⟨u1, hu1⟩ := htExists_ne_zero φ hφn
  have hZψ : ∀ i, ∃ lam : HtCP, cMatVec (htWeyl (htF2Zero c, G1 i)) ψ = fun j => lam * ψ j := by
    intro i
    obtain ⟨lam, _, hlam⟩ := hstab _ (hG1span i)
    exact ⟨lam, hlam⟩
  have hZφ : ∀ r, ∃ lam : HtCP, cMatVec (htWeyl (htF2Zero c, G2 r)) φ = fun j => lam * φ j := by
    intro r
    obtain ⟨w, hw, hMw⟩ := hG2img r
    obtain ⟨κ, _, hκ⟩ := hstab w hw
    have hunit := (htIsQuarterPhase_unit (htCliffordPhase_quarter C w)).1
    have hcomm : matMul (htWeyl ((htCliffordToSymp C).apply w)) U =
        matScale (conj (htCliffordPhase C w)) (matMul U (htWeyl w)) := by
      show _ = matScale (conj (htCliffordPhase C w)) (matMul (htEvalCliffordMat C) (htWeyl w))
      rw [htClifford_covariance, htMatScale_mul, hunit, htMatScale_one]
    refine ⟨conj (htCliffordPhase C w) * κ, ?_⟩
    rw [← hMw]
    show cMatVec (htWeyl ((htCliffordToSymp C).apply w)) (cMatVec U ψ) = _
    rw [← htCMatVec_matMul, hcomm, htCMatVec_scale_mat, htCMatVec_matMul, hκ, htCMatVec_scale_vec]
    funext j; exact (mul_assoc _ _ _).symm
  have hsuppψ := htZ_family_support ψ G1 hZψ u0 hu0
  have hsuppφ := htZ_family_support φ G2 hZφ u1 hu1
  let B := htCosetBad G1 G2 (basisBits u0) (basisBits u1)
  have hPψ : cMatVec (htBadProj B) ψ = ψ := by
    rw [htBadProj_apply]
    funext u
    by_cases hz : ψ u = 0
    · simp only [hz]; split <;> rfl
    · have hB : B (basisBits u) = true := by
        show (htShiftedKernel G1 (basisBits u0) (basisBits u) ||
          htShiftedKernel G2 (basisBits u1) (basisBits u)) = true
        rw [hsuppψ u hz, Bool.true_or]
      simp only [hB, ↓reduceIte]
  have hPφ : cMatVec (htBadProj B) φ = φ := by
    rw [htBadProj_apply]
    funext u
    by_cases hz : φ u = 0
    · simp only [hz]; split <;> rfl
    · have hB : B (basisBits u) = true := by
        show (htShiftedKernel G1 (basisBits u0) (basisBits u) ||
          htShiftedKernel G2 (basisBits u1) (basisBits u)) = true
        rw [hsuppφ u hz, Bool.or_true]
      simp only [hB, ↓reduceIte]
  have hcount : countBoolVecs c B ≤ 2 ^ (c - c / 2) + 2 ^ (c / 2) := by
    have h1 := countBoolVecs_or_le c (htShiftedKernel G1 (basisBits u0))
      (htShiftedKernel G2 (basisBits u1))
    have h2 := htShiftedKernel_count G1 (basisBits u0)
    have h3 := htShiftedKernel_count G2 (basisBits u1)
    rw [hcnt1] at h2
    rw [hcnt2] at h3
    show countBoolVecs c (fun x => htShiftedKernel G1 (basisBits u0) x ||
      htShiftedKernel G2 (basisBits u1) x) ≤ _
    omega
  refine ⟨L, G1, G2, ψ, basisBits u0, basisBits u1, hLind, hLiso, hG1ind, hG1span, hG2ind, hG2img,
    hn, hstab, hcount, htHalfSupport_density_le c _ hcount, hPψ, hPφ, ?_⟩
  show cNormSq (cMatVec (htBadProj B) (cMatVec U (cMatVec (htBadProj B) ψ))) = 1
  rw [hPψ]
  show cNormSq (cMatVec (htBadProj B) φ) = 1
  rw [hPφ, hφn]

end HilbertCliffordStabilizer

end PvPCore
