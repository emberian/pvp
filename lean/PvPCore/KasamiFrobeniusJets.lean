/-
  PvPCore/KasamiFrobeniusJets.lean
  Characteristic-2 Frobenius-Truncated Jet Algebra J_2(n), Quadratic Derivative-Span
  Restricted [2]-Lie Stabilizer, Trace-Bilinear Multiplier Cancellation, F_4-Shift
  Projection Separation, and Single-Query Extremal Breaks for Non-Normal Bent Functions.

  All theorems are constructive, Classical.choice-free, and avoid Lean.ofReduceBool.

  Main results:
  1. Characteristic-2 Frobenius-Truncated Jet Algebra `J_2(n) = F_2[z_1, ..., z_n] / (z_i^2)`
     (`kfj_jetMul_comm`, `kfj_jetMul_assoc`, `kfj_jet_sq_zero_of_const_false`,
      `kfj_linear_jet_sq_zero`, `kfj_jetSubst_mul`, `kfj_gl_induces_jet_automorphism`,
      `kfj_gl_exterior_annihilator_equiv`):
     Commutative exterior algebra structure on bitmask monomials `Fin (2 ^ n) → Bool`,
     nilpotence of every maximal-ideal element and every homogeneous 1-jet, universal
     property for nilpotent substitutions, and exact graded ring automorphism action of
     `GL(n, F_2)` preserving all exterior annihilator spaces.
  2. Quadratic Derivative-Span `Q_F` and Restricted [2]-Lie Stabilizer `stab(Q)`
     (`kfj_quadDerivSpan_gl_covariant`, `kfj_stabLie_gl_conjugate`,
      `kfj_quadDerivSpan_stabLie_gl_conjugate`, `kfj_stabLie_bracket_closed`,
      `kfj_stabLie_sq_closed`, `kfj_f4_even_projection_idempotent`,
      `kfj_f4_even_quadSpan_gl_covariant`):
     Exact `GL(n, F_2) ⋉ F_2^n` and affine-modulation covariance of `(d - 2)`-th derivative
     quadratic spans and their stabilizers, Lie bracket and characteristic-2 Frobenius
     squaring closure (restricted [2]-Lie algebra structure), and idempotent `F_4`-even
     projection isolating pure even-shift cyclotomic blocks.
  3. Trace-Bilinear Multiplier Cancellation (`kfj_trace_bilinear_multiplier_cancellation`,
     `kfj_trace_bilinear_even_shift_fixed`, `kfj_trace_bilinear_odd_shift_annihilated`):
     In any characteristic-2 commutative ring with Frobenius endomorphism `σ` and linear
     trace `τ`, `Q_γ(β x, y) ⊕ Q_γ(x, β y) = Q_{γ(β + σ(β))}(x, y)`, placing the entire
     field algebra inside `stab(Q)` for pure cyclotomic blocks and certifying exact
     annihilation of odd-shift terms by the `F_4`-even projection. The ring hypotheses are
     bundled as `KfjChar2FrobRing` (`kfj_ring_trace_bilinear_*`) and realized concretely by
     `kfj_gf16FrobRing r` on `F_16` with `σ = x ↦ x^(2^r)`, where `ω = t^2 + t` separates odd
     from even shifts (`kfj_gf16_odd_shift_annihilated`, `kfj_gf16_even_shift_fixed`,
     `kfj_gf16_odd_even_separation`); `kfj_three_dvd_kasami_exp` gives `3 ∣ 2^(2k) - 2^k + 1`
     for odd `k`.
  4. Non-Normal Extremal Forrelation Single-Query Breaks
     (`kfj_known_primal_up_to_affine_single_query_break`,
      `kfj_f4_symmetry_single_query_break`, `kfj_observable_f4_single_query_break`,
      `kfj_f4_secret_structure_observable`):
     Single-query recovery of the extremal sign bit `σ` without requiring any flat affine
     `m`-plane (applicable to non-weakly-normal Kasami bent functions), both from full
     pre-affine primal recovery and directly from any `F_4` symmetry `M_A` and shift `z_0`.
-/

import PvPCore.ScrambledExtremalAndKloosterman

namespace PvPCore

open CommRingOps

/-! ### Section 1: Characteristic-2 Frobenius-Truncated Jet Algebra `J_2(n)` -/

/-- Element of the characteristic-2 Frobenius-truncated jet ring
    `J_2(n) = F_2[z_1, ..., z_n] / (z_1^2, ..., z_n^2) ≅ Λ^*(F_2^n)`,
    represented by coefficients on bitmask monomials `Fin (2 ^ n)`. -/
abbrev kfj_Jet2 (n : Nat) := Fin (2 ^ n) → Bool

/-- Additive zero in `J_2(n)`. -/
def kfj_jetZero {n : Nat} : kfj_Jet2 n := fun _ => false

/-- Multiplicative identity `1` (empty bitmask `0`) in `J_2(n)`. -/
def kfj_jetOne {n : Nat} : kfj_Jet2 n := fun m => m.val == 0

/-- Characteristic-2 addition in `J_2(n)`. -/
def kfj_jetAdd {n : Nat} (f g : kfj_Jet2 n) : kfj_Jet2 n :=
  fun m => xor (f m) (g m)

/-- Bitwise OR of two `n`-bit masks remains strictly below `2 ^ n`. -/
theorem kfj_or_lt_two_pow {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (a ||| b) < 2 ^ n :=
  Nat.or_lt_two_pow ha hb

/-- Bitwise AND of two `n`-bit masks remains strictly below `2 ^ n`. -/
theorem kfj_and_lt_two_pow {n a b : Nat} (ha : a < 2 ^ n) :
    (a &&& b) < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha

/-- Commutative exterior multiplication in `J_2(n)`:
    `(f * g)_m = ⨁_{m1, m2 : m1 &&& m2 = 0, m1 ||| m2 = m} (f m1 && g m2)`. -/
def kfj_jetMul {n : Nat} (f g : kfj_Jet2 n) : kfj_Jet2 n :=
  fun m =>
    finXor (fun m1 : Fin (2 ^ n) =>
      finXor (fun m2 : Fin (2 ^ n) =>
        if (m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val then
          f m1 && g m2
        else false))

/-- Monomial basis vector `e_m` in `J_2(n)`. -/
def kfj_jetBasis {n : Nat} (m0 : Fin (2 ^ n)) : kfj_Jet2 n :=
  fun m => decide (m = m0)

/-- Constructive strict monotonicity of `2 ^ k` (avoids `Classical.choice` in `Nat.pow_lt_pow_right`). -/
theorem kfj_two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => exact absurd h (Nat.not_lt_zero a)
  | succ b ih =>
      have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
      rw [hpow]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
      | inl hlt =>
          have h1 := ih hlt
          have hpos := Nat.two_pow_pos b
          omega
      | inr heq =>
          subst heq
          have hpos := Nat.two_pow_pos a
          omega

/-- Constructive `Nat` boolean inequality without `LawfulBEq`. -/
theorem kfj_nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- Constructive `Nat` boolean equality without `LawfulBEq`. -/
theorem kfj_nat_beq_true_of_eq {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h; exact Nat.beq_refl a

/-- Constructive `Nat` reflexivity for `==` without `LawfulBEq`. -/
theorem kfj_nat_beq_self (a : Nat) : (a == a) = true :=
  Nat.beq_refl a

/-- Coordinate generator `z_i` (bitmask `2 ^ i`) in `J_2(n)`. -/
def kfj_jetVar {n : Nat} (i : Fin n) : kfj_Jet2 n :=
  kfj_jetBasis ⟨2 ^ i.val, kfj_two_pow_lt_two_pow i.isLt⟩

/-- Homogeneous linear 1-jet `∑_i c_i z_i` in `J_2(n)`. -/
def kfj_linearJet {n : Nat} (c : Fin n → Bool) : kfj_Jet2 n :=
  fun m => finXor (fun i : Fin n => c i && kfj_jetVar i m)

/-- Number of set bits in a Boolean vector `Fin n → Bool`. -/
def kfj_countBits : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => kfj_countBits (fun i => x i.castSucc) + (if x (Fin.last n) then 1 else 0)

/-- Monomial degree (Hamming weight of the lower `n` bits) of a bitmask `m : Fin (2 ^ n)`. -/
def kfj_maskDeg {n : Nat} (m : Fin (2 ^ n)) : Nat :=
  kfj_countBits (fun i : Fin n => Nat.testBit m.val i.val)

/-- Homogeneous degree-`d` predicate in `J_2(n)`. -/
def kfj_isHomog {n : Nat} (d : Nat) (f : kfj_Jet2 n) : Prop :=
  ∀ m : Fin (2 ^ n), f m = true → kfj_maskDeg m = d

theorem kfj_jetAdd_comm {n : Nat} (f g : kfj_Jet2 n) :
    kfj_jetAdd f g = kfj_jetAdd g f := by
  funext m; unfold kfj_jetAdd; cases f m <;> cases g m <;> rfl

theorem kfj_jetAdd_assoc {n : Nat} (f g h : kfj_Jet2 n) :
    kfj_jetAdd (kfj_jetAdd f g) h = kfj_jetAdd f (kfj_jetAdd g h) := by
  funext m; unfold kfj_jetAdd; cases f m <;> cases g m <;> cases h m <;> rfl

theorem kfj_jetAdd_self {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetAdd f f = kfj_jetZero := by
  funext m; unfold kfj_jetAdd kfj_jetZero; cases f m <;> rfl

theorem kfj_jetAdd_zero_left {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetAdd kfj_jetZero f = f := by
  funext m; unfold kfj_jetAdd kfj_jetZero; cases f m <;> rfl

theorem kfj_jetAdd_zero_right {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetAdd f kfj_jetZero = f := by
  funext m; unfold kfj_jetAdd kfj_jetZero; cases f m <;> rfl

theorem kfj_jetMul_comm {n : Nat} (f g : kfj_Jet2 n) :
    kfj_jetMul f g = kfj_jetMul g f := by
  funext m
  unfold kfj_jetMul
  rw [finXor_comm]
  apply finXor_congr; intro m1
  apply finXor_congr; intro m2
  rw [Nat.and_comm m2.val m1.val, Nat.or_comm m2.val m1.val, Bool.and_comm (f m2) (g m1)]

theorem kfj_jetMul_zero_left {n : Nat} (g : kfj_Jet2 n) :
    kfj_jetMul kfj_jetZero g = kfj_jetZero := by
  funext m
  unfold kfj_jetMul kfj_jetZero
  have h1 : ∀ m1 : Fin (2 ^ n),
      finXor (fun m2 : Fin (2 ^ n) =>
        if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val) = true
        then false && g m2 else false) = false := by
    intro m1
    have h2 : (fun m2 : Fin (2 ^ n) =>
        if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val) = true
        then false && g m2 else false) = (fun _ => false) := by
      funext m2; split <;> rfl
    rw [h2, finXor_const_false]
  rw [finXor_congr h1, finXor_const_false]

theorem kfj_jetMul_zero_right {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetMul f kfj_jetZero = kfj_jetZero := by
  rw [kfj_jetMul_comm, kfj_jetMul_zero_left]

theorem kfj_jetMul_add_left {n : Nat} (f1 f2 g : kfj_Jet2 n) :
    kfj_jetMul (kfj_jetAdd f1 f2) g = kfj_jetAdd (kfj_jetMul f1 g) (kfj_jetMul f2 g) := by
  funext m
  unfold kfj_jetMul kfj_jetAdd
  rw [← finXor_xor]
  apply finXor_congr; intro m1
  rw [← finXor_xor]
  apply finXor_congr; intro m2
  split
  · cases f1 m1 <;> cases f2 m1 <;> cases g m2 <;> rfl
  · rfl

theorem kfj_jetMul_add_right {n : Nat} (f g1 g2 : kfj_Jet2 n) :
    kfj_jetMul f (kfj_jetAdd g1 g2) = kfj_jetAdd (kfj_jetMul f g1) (kfj_jetMul f g2) := by
  rw [kfj_jetMul_comm, kfj_jetMul_add_left, kfj_jetMul_comm g1 f, kfj_jetMul_comm g2 f]

theorem kfj_jetMul_one_left {n : Nat} (g : kfj_Jet2 n) :
    kfj_jetMul kfj_jetOne g = g := by
  funext m
  unfold kfj_jetMul kfj_jetOne
  have houter : (fun m1 : Fin (2 ^ n) =>
      finXor (fun m2 : Fin (2 ^ n) =>
        if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val) = true
        then (m1.val == 0) && g m2 else false)) =
      (fun m1 : Fin (2 ^ n) =>
        if m1 = ⟨0, Nat.two_pow_pos n⟩ then g m else false) := by
    funext m1
    by_cases h0 : m1 = ⟨0, Nat.two_pow_pos n⟩
    · subst h0
      simp only [↓reduceIte, kfj_nat_beq_self, Bool.true_and, Nat.zero_and, Nat.zero_or]
      have hinner : (fun m2 : Fin (2 ^ n) => if (m2.val == m.val) = true then g m2 else false) =
          (fun m2 : Fin (2 ^ n) => if m2 = m then g m else false) := by
        funext m2
        by_cases hm : m2 = m
        · subst hm; simp only [kfj_nat_beq_self, ↓reduceIte]
        · have hne : m2.val ≠ m.val := fun e => hm (Fin.ext e)
          have hbf : (m2.val == m.val) = false := kfj_nat_beq_false_of_ne hne
          simp only [hm, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hinner, finXor_single]
    · have hne : m1.val ≠ 0 := fun e => h0 (Fin.ext e)
      have hbeq : (m1.val == 0) = false := kfj_nat_beq_false_of_ne hne
      simp only [h0, ↓reduceIte, hbeq, Bool.false_and]
      have hzf : (fun m2 : Fin (2 ^ n) =>
          if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val) = true
          then false else false) = (fun _ => false) := by
        funext m2; split <;> rfl
      rw [hzf, finXor_const_false]
  rw [houter, finXor_single]

theorem kfj_jetMul_one_right {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetMul f kfj_jetOne = f := by
  rw [kfj_jetMul_comm, kfj_jetMul_one_left]

/-- Pairwise-disjointness equivalence for three bitmasks. -/
private theorem kfj_disjoint_triple_iff (a b c : Nat) :
    ((a &&& b) = 0 ∧ ((a ||| b) &&& c) = 0) ↔
    ((b &&& c) = 0 ∧ (a &&& (b ||| c)) = 0) := by
  have h1 : ∀ x y : Nat, (x &&& y) = 0 ↔ ∀ k : Nat, (x.testBit k && y.testBit k) = false := by
    intro x y
    constructor
    · intro h k
      have hk := congrArg (fun t => t.testBit k) h
      rw [Nat.testBit_and, Nat.zero_testBit] at hk
      exact hk
    · intro h
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact h k
  rw [h1, h1, h1, h1]
  constructor
  · intro ⟨hab, habc⟩
    constructor
    · intro k
      have h2 := habc k; rw [Nat.testBit_or] at h2
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all
    · intro k
      have h0 := hab k
      have h2 := habc k; rw [Nat.testBit_or] at h2
      rw [Nat.testBit_or]
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all
  · intro ⟨hbc, habc⟩
    constructor
    · intro k
      have h2 := habc k; rw [Nat.testBit_or] at h2
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all
    · intro k
      have h0 := hbc k
      have h2 := habc k; rw [Nat.testBit_or] at h2
      rw [Nat.testBit_or]
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

/-- Exact associativity of multiplication in `J_2(n)`. -/
theorem kfj_jetMul_assoc {n : Nat} (f g h : kfj_Jet2 n) :
    kfj_jetMul (kfj_jetMul f g) h = kfj_jetMul f (kfj_jetMul g h) := by
  funext m
  have hlhs : kfj_jetMul (kfj_jetMul f g) h m =
      finXor (fun m1 : Fin (2 ^ n) =>
        finXor (fun m2 : Fin (2 ^ n) =>
          finXor (fun m3 : Fin (2 ^ n) =>
            if ((m1.val &&& m2.val) == 0 && (((m1.val ||| m2.val) &&& m3.val) == 0) &&
                (((m1.val ||| m2.val) ||| m3.val) == m.val)) then
              f m1 && g m2 && h m3
            else false))) := by
    unfold kfj_jetMul
    have hpull : ∀ m12 : Fin (2 ^ n),
        finXor (fun m3 : Fin (2 ^ n) =>
          if ((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val) = true then
            finXor (fun m1 : Fin (2 ^ n) =>
              finXor (fun m2 : Fin (2 ^ n) =>
                if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m12.val) = true
                then f m1 && g m2 else false)) && h m3
          else false) =
        finXor (fun m1 : Fin (2 ^ n) =>
          finXor (fun m2 : Fin (2 ^ n) =>
            finXor (fun m3 : Fin (2 ^ n) =>
              if (((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val) &&
                  ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m12.val)) = true then
                f m1 && g m2 && h m3
              else false))) := by
      intro m12
      have hstep : (fun m3 : Fin (2 ^ n) =>
          if ((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val) = true then
            finXor (fun m1 : Fin (2 ^ n) =>
              finXor (fun m2 : Fin (2 ^ n) =>
                if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m12.val) = true
                then f m1 && g m2 else false)) && h m3
          else false) =
        (fun m3 : Fin (2 ^ n) =>
          finXor (fun m1 : Fin (2 ^ n) =>
            finXor (fun m2 : Fin (2 ^ n) =>
              if (((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val) &&
                  ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m12.val)) = true then
                f m1 && g m2 && h m3
              else false))) := by
        funext m3
        cases hc : ((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have hz : ∀ m1 : Fin (2 ^ n),
              finXor (fun _ : Fin (2 ^ n) => false) = false := fun _ => finXor_const_false
          rw [finXor_congr hz, finXor_const_false]
        · simp only [↓reduceIte, Bool.true_and]
          rw [and_finXor_left]
          apply finXor_congr; intro m1
          rw [and_finXor_left]
          apply finXor_congr; intro m2
          split <;> rfl
      rw [hstep, finXor_comm]
      apply finXor_congr; intro m1
      rw [finXor_comm]
    rw [finXor_congr hpull, finXor_comm]
    apply finXor_congr; intro m1
    rw [finXor_comm]
    apply finXor_congr; intro m2
    rw [finXor_comm]
    apply finXor_congr; intro m3
    let u12 : Fin (2 ^ n) := ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩
    have hcollapse : (fun m12 : Fin (2 ^ n) =>
        if (((m12.val &&& m3.val) == 0 && (m12.val ||| m3.val) == m.val) &&
            ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m12.val)) = true then
          f m1 && g m2 && h m3
        else false) =
      (fun m12 : Fin (2 ^ n) =>
        if m12 = u12 then
          if ((m1.val &&& m2.val) == 0 && (((m1.val ||| m2.val) &&& m3.val) == 0) &&
              (((m1.val ||| m2.val) ||| m3.val) == m.val)) then
            f m1 && g m2 && h m3
          else false
        else false) := by
      funext m12
      by_cases heq : m12 = u12
      · subst heq
        simp only [u12, ↓reduceIte, kfj_nat_beq_self, Bool.and_true]
        cases ((m1.val &&& m2.val) == 0) <;>
        cases (((m1.val ||| m2.val) &&& m3.val) == 0) <;>
        cases (((m1.val ||| m2.val) ||| m3.val) == m.val) <;> rfl
      · have hne : (m1.val ||| m2.val) ≠ m12.val := fun e => heq (Fin.ext e.symm)
        have hbf : ((m1.val ||| m2.val) == m12.val) = false := kfj_nat_beq_false_of_ne hne
        simp only [heq, hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcollapse, finXor_single]
  have hrhs : kfj_jetMul f (kfj_jetMul g h) m =
      finXor (fun m1 : Fin (2 ^ n) =>
        finXor (fun m2 : Fin (2 ^ n) =>
          finXor (fun m3 : Fin (2 ^ n) =>
            if ((m2.val &&& m3.val) == 0 && ((m1.val &&& (m2.val ||| m3.val)) == 0) &&
                ((m1.val ||| (m2.val ||| m3.val)) == m.val)) then
              f m1 && g m2 && h m3
            else false))) := by
    unfold kfj_jetMul
    apply finXor_congr; intro m1
    have hpull : ∀ m23 : Fin (2 ^ n),
        (if ((m1.val &&& m23.val) == 0 && (m1.val ||| m23.val) == m.val) = true then
          f m1 && finXor (fun m2 : Fin (2 ^ n) =>
            finXor (fun m3 : Fin (2 ^ n) =>
              if ((m2.val &&& m3.val) == 0 && (m2.val ||| m3.val) == m23.val) = true
              then g m2 && h m3 else false))
        else false) =
        finXor (fun m2 : Fin (2 ^ n) =>
          finXor (fun m3 : Fin (2 ^ n) =>
            if (((m1.val &&& m23.val) == 0 && (m1.val ||| m23.val) == m.val) &&
                ((m2.val &&& m3.val) == 0 && (m2.val ||| m3.val) == m23.val)) = true then
              f m1 && g m2 && h m3
            else false)) := by
      intro m23
      cases hc : ((m1.val &&& m23.val) == 0 && (m1.val ||| m23.val) == m.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hz : ∀ m2 : Fin (2 ^ n),
            finXor (fun _ : Fin (2 ^ n) => false) = false := fun _ => finXor_const_false
        rw [finXor_congr hz, finXor_const_false]
      · simp only [↓reduceIte, Bool.true_and]
        rw [and_finXor_right]
        apply finXor_congr; intro m2
        rw [and_finXor_right]
        apply finXor_congr; intro m3
        split
        · exact (Bool.and_assoc (f m1) (g m2) (h m3)).symm
        · exact Bool.and_false (f m1)
    rw [finXor_congr hpull, finXor_comm]
    apply finXor_congr; intro m2
    rw [finXor_comm]
    apply finXor_congr; intro m3
    let u23 : Fin (2 ^ n) := ⟨m2.val ||| m3.val, kfj_or_lt_two_pow m2.isLt m3.isLt⟩
    have hcollapse : (fun m23 : Fin (2 ^ n) =>
        if (((m1.val &&& m23.val) == 0 && (m1.val ||| m23.val) == m.val) &&
            ((m2.val &&& m3.val) == 0 && (m2.val ||| m3.val) == m23.val)) = true then
          f m1 && g m2 && h m3
        else false) =
      (fun m23 : Fin (2 ^ n) =>
        if m23 = u23 then
          if ((m2.val &&& m3.val) == 0 && ((m1.val &&& (m2.val ||| m3.val)) == 0) &&
              ((m1.val ||| (m2.val ||| m3.val)) == m.val)) then
            f m1 && g m2 && h m3
          else false
        else false) := by
      funext m23
      by_cases heq : m23 = u23
      · subst heq
        simp only [u23, ↓reduceIte, kfj_nat_beq_self, Bool.and_true]
        cases ((m2.val &&& m3.val) == 0) <;>
        cases ((m1.val &&& (m2.val ||| m3.val)) == 0) <;>
        cases ((m1.val ||| (m2.val ||| m3.val)) == m.val) <;> rfl
      · have hne : (m2.val ||| m3.val) ≠ m23.val := fun e => heq (Fin.ext e.symm)
        have hbf : ((m2.val ||| m3.val) == m23.val) = false := kfj_nat_beq_false_of_ne hne
        simp only [heq, hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcollapse, finXor_single]
  rw [hlhs, hrhs]
  apply finXor_congr; intro m1
  apply finXor_congr; intro m2
  apply finXor_congr; intro m3
  have hcond : (((m1.val &&& m2.val) == 0 && (((m1.val ||| m2.val) &&& m3.val) == 0) &&
      (((m1.val ||| m2.val) ||| m3.val) == m.val))) =
      (((m2.val &&& m3.val) == 0 && ((m1.val &&& (m2.val ||| m3.val)) == 0) &&
      ((m1.val ||| (m2.val ||| m3.val)) == m.val))) := by
    rw [Nat.or_assoc m1.val m2.val m3.val]
    have hd := kfj_disjoint_triple_iff m1.val m2.val m3.val
    by_cases hA : (m1.val &&& m2.val) = 0 ∧ ((m1.val ||| m2.val) &&& m3.val) = 0
    · have hB := hd.mp hA
      rw [kfj_nat_beq_true_of_eq hA.1, kfj_nat_beq_true_of_eq hA.2,
          kfj_nat_beq_true_of_eq hB.1, kfj_nat_beq_true_of_eq hB.2]
    · have hB : ¬ ((m2.val &&& m3.val) = 0 ∧ (m1.val &&& (m2.val ||| m3.val)) = 0) :=
        fun hb => hA (hd.mpr hb)
      have hl : (((m1.val &&& m2.val) == 0) && (((m1.val ||| m2.val) &&& m3.val) == 0)) = false := by
        cases h1 : ((m1.val &&& m2.val) == 0)
        · rfl
        · cases h2 : (((m1.val ||| m2.val) &&& m3.val) == 0)
          · rfl
          · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩ hA
      have hr : (((m2.val &&& m3.val) == 0) && ((m1.val &&& (m2.val ||| m3.val)) == 0)) = false := by
        cases h1 : ((m2.val &&& m3.val) == 0)
        · rfl
        · cases h2 : ((m1.val &&& (m2.val ||| m3.val)) == 0)
          · rfl
          · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩ hB
      rw [hl, hr]
  rw [hcond]

/-- **Maximal-Ideal Nilpotence in `J_2(n)`**: every element `f ∈ J_2(n)` with zero constant
    term (`f 0 = false`) satisfies `f * f = 0`, because every diagonal term has `m &&& m = m ≠ 0`
    and off-diagonal pairs `(m1, m2)` and `(m2, m1)` cancel identically in characteristic 2. -/
theorem kfj_jet_sq_zero_of_const_false {n : Nat} (f : kfj_Jet2 n)
    (hconst : f ⟨0, Nat.two_pow_pos n⟩ = false) :
    kfj_jetMul f f = kfj_jetZero := by
  funext m
  unfold kfj_jetMul kfj_jetZero
  exact w3ef_finXor_symm_zero_diag
    (fun m1 m2 : Fin (2 ^ n) =>
      if (m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val then f m1 && f m2 else false)
    (fun m1 m2 => by
      rw [Nat.and_comm m1.val m2.val, Nat.or_comm m1.val m2.val, Bool.and_comm (f m1) (f m2)])
    (fun m1 => by
      rw [Nat.and_self m1.val]
      by_cases h0 : m1.val = 0
      · have hm1 : m1 = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext h0
        subst hm1
        simp only [hconst, Bool.and_self]
        split <;> rfl
      · have hbf : (m1.val == 0) = false := kfj_nat_beq_false_of_ne h0
        simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte])

/-- **Linear 1-Jet Nilpotence (`kfj_linear_jet_sq_zero`)**: every homogeneous linear form
    `l = ∑_i c_i z_i ∈ J_2^{(1)}(n)` satisfies `l * l = 0` in `J_2(n)`. -/
theorem kfj_linear_jet_sq_zero {n : Nat} (c : Fin n → Bool) :
    kfj_jetMul (kfj_linearJet c) (kfj_linearJet c) = kfj_jetZero := by
  apply kfj_jet_sq_zero_of_const_false
  unfold kfj_linearJet kfj_jetVar kfj_jetBasis
  have h : (fun i : Fin n => c i && decide ((⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) =
      ⟨2 ^ i.val, kfj_two_pow_lt_two_pow i.isLt⟩)) = (fun _ => false) := by
    funext i
    have hne : (0 : Nat) ≠ 2 ^ i.val := Nat.ne_of_lt (Nat.two_pow_pos i.val)
    have hneF : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠
        ⟨2 ^ i.val, kfj_two_pow_lt_two_pow i.isLt⟩ :=
      fun e => hne (congrArg Fin.val e)
    simp only [hneF, decide_false, Bool.and_false]
  rw [h, finXor_const_false]

/-- Product of two basis monomials in `J_2(n)`. -/
theorem kfj_jetMul_basis {n : Nat} (m1 m2 : Fin (2 ^ n)) :
    kfj_jetMul (kfj_jetBasis m1) (kfj_jetBasis m2) =
      if (m1.val &&& m2.val) == 0 then
        kfj_jetBasis ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩
      else kfj_jetZero := by
  funext m
  unfold kfj_jetMul kfj_jetBasis kfj_jetZero
  have houter : (fun a : Fin (2 ^ n) =>
      finXor (fun b : Fin (2 ^ n) =>
        if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true
        then decide (a = m1) && decide (b = m2) else false)) =
      (fun a : Fin (2 ^ n) =>
        if a = m1 then
          if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m.val) = true
          then true else false
        else false) := by
    funext a
    by_cases ha : a = m1
    · subst ha
      simp only [↓reduceIte, decide_true, Bool.true_and]
      have hinner : (fun b : Fin (2 ^ n) =>
          if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true
          then decide (b = m2) else false) =
        (fun b : Fin (2 ^ n) =>
          if b = m2 then
            if ((a.val &&& m2.val) == 0 && (a.val ||| m2.val) == m.val) = true
            then true else false
          else false) := by
        funext b
        by_cases hb : b = m2
        · subst hb; simp only [↓reduceIte, decide_true]
        · simp only [hb, ↓reduceIte, decide_false]
          split <;> rfl
      rw [hinner, finXor_single]
    · simp only [ha, ↓reduceIte, decide_false, Bool.false_and]
      have hz : (fun b : Fin (2 ^ n) =>
          if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true
          then false else false) = (fun _ => false) := by
        funext b; split <;> rfl
      rw [hz, finXor_const_false]
  rw [houter, finXor_single]
  cases hd : (m1.val &&& m2.val) == 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and]
    by_cases hm : m = ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩
    · subst hm; simp only [kfj_nat_beq_self, ↓reduceIte, decide_true]
    · have hne : (m1.val ||| m2.val) ≠ m.val := fun e => hm (Fin.ext e.symm)
      have hbf : ((m1.val ||| m2.val) == m.val) = false := kfj_nat_beq_false_of_ne hne
      simp only [hm, hbf, Bool.false_eq_true, ↓reduceIte, decide_false]

/-- Degree of the empty bitmask is `0`. -/
theorem kfj_maskDeg_zero (n : Nat) :
    kfj_maskDeg (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = 0 := by
  unfold kfj_maskDeg
  have h : ∀ k : Nat, kfj_countBits (fun _ : Fin k => false) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [kfj_countBits, ih]
  have h0 : (fun i : Fin n => Nat.testBit 0 i.val) = (fun _ => false) := by
    funext i; exact Nat.zero_testBit i.val
  rw [h0]; exact h n

/-- Degree of a single coordinate bitmask `2 ^ i` is `1`. -/
theorem kfj_maskDeg_pow2 {n : Nat} (i : Fin n) :
    kfj_maskDeg (⟨2 ^ i.val, kfj_two_pow_lt_two_pow i.isLt⟩ : Fin (2 ^ n)) = 1 := by
  unfold kfj_maskDeg
  have hsingle : ∀ {k : Nat} (j : Fin k),
      kfj_countBits (fun t : Fin k => decide (j.val = t.val)) = 1 := by
    intro k
    induction k with
    | zero => intro j; exact j.elim0
    | succ k ih =>
        intro j
        simp only [kfj_countBits]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last, decide_true, ↓reduceIte]
          have hrest : (fun t : Fin k => decide (k = t.castSucc.val)) = (fun _ => false) := by
            funext t
            have hlt : t.val < k := t.isLt
            simp [Nat.ne_of_gt hlt]
          rw [hrest]
          have h0 : ∀ m : Nat, kfj_countBits (fun _ : Fin m => false) = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => simp [kfj_countBits, ihm]
          rw [h0]
        · have hne : j'.castSucc.val ≠ (Fin.last k).val := Nat.ne_of_lt j'.isLt
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih j'
  have htb : (fun t : Fin n => Nat.testBit (2 ^ i.val) t.val) =
      (fun t : Fin n => decide (i.val = t.val)) := by
    funext t; exact Nat.testBit_two_pow
  rw [htb]; exact hsingle i

/-- Additivity of monomial degree under disjoint bitmask union. -/
theorem kfj_maskDeg_or_of_disjoint {n : Nat} (m1 m2 : Fin (2 ^ n))
    (hdisj : (m1.val &&& m2.val) = 0) :
    kfj_maskDeg ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩ =
      kfj_maskDeg m1 + kfj_maskDeg m2 := by
  unfold kfj_maskDeg
  have hcount : ∀ {k : Nat} (x y : Fin k → Bool),
      (∀ i, (x i && y i) = false) →
      kfj_countBits (fun i => x i || y i) = kfj_countBits x + kfj_countBits y := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
        intro x y hxy
        simp only [kfj_countBits]
        rw [ih (fun i => x i.castSucc) (fun i => y i.castSucc) (fun i => hxy i.castSucc)]
        have hl := hxy (Fin.last k)
        by_cases hx : x (Fin.last k) = true <;> by_cases hy : y (Fin.last k) = true <;>
          simp_all <;> omega
  have htb : (fun i : Fin n => Nat.testBit (m1.val ||| m2.val) i.val) =
      (fun i : Fin n => Nat.testBit m1.val i.val || Nat.testBit m2.val i.val) := by
    funext i; exact Nat.testBit_or m1.val m2.val i.val
  rw [htb]
  apply hcount
  intro i
  have hi := congrArg (fun t => t.testBit i.val) hdisj
  rw [Nat.testBit_and, Nat.zero_testBit] at hi
  exact hi

/-- Witness extraction from a `true` `finXor`. -/
theorem kfj_exists_true_of_finXor_true :
    {k : Nat} → {p : Fin k → Bool} → finXor p = true → ∃ i : Fin k, p i = true
  | 0, _, h => Bool.noConfusion h
  | k + 1, p, h => by
      simp only [finXor] at h
      cases hl : p (Fin.last k) with
      | true => exact ⟨Fin.last k, hl⟩
      | false =>
          rw [hl] at h
          have h' : finXor (fun i : Fin k => p i.castSucc) = true := by
            cases h0 : finXor (fun i : Fin k => p i.castSucc) <;> simp_all
          obtain ⟨i, hi⟩ := kfj_exists_true_of_finXor_true h'
          exact ⟨i.castSucc, hi⟩

/-- `kfj_jetAdd` preserves homogeneous degree `d`. -/
theorem kfj_jetAdd_homog {n d : Nat} {f g : kfj_Jet2 n}
    (hf : kfj_isHomog d f) (hg : kfj_isHomog d g) :
    kfj_isHomog d (kfj_jetAdd f g) := by
  intro m hm
  unfold kfj_jetAdd at hm
  cases hfm : f m with
  | true => exact hf m hfm
  | false =>
      rw [hfm] at hm
      cases hgm : g m with
      | true => exact hg m hgm
      | false => rw [hgm] at hm; exact Bool.noConfusion hm

/-- `kfj_jetMul` is strictly graded: multiplying a `d1`-jet by a `d2`-jet yields a `(d1 + d2)`-jet. -/
theorem kfj_jetMul_homog {n d1 d2 : Nat} {f g : kfj_Jet2 n}
    (hf : kfj_isHomog d1 f) (hg : kfj_isHomog d2 g) :
    kfj_isHomog (d1 + d2) (kfj_jetMul f g) := by
  intro m hm
  unfold kfj_jetMul at hm
  obtain ⟨m1, hm1⟩ := kfj_exists_true_of_finXor_true hm
  obtain ⟨m2, hm2⟩ := kfj_exists_true_of_finXor_true hm1
  split at hm2
  · rename_i hc
    have hdisj : (m1.val &&& m2.val) = 0 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hc).1
    have hor : (m1.val ||| m2.val) = m.val := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hc).2
    have hfm1 : f m1 = true := (Bool.and_eq_true_iff.mp hm2).1
    have hgm2 : g m2 = true := (Bool.and_eq_true_iff.mp hm2).2
    have hm_eq : m = ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩ := Fin.ext hor.symm
    rw [hm_eq, kfj_maskDeg_or_of_disjoint m1 m2 hdisj, hf m1 hfm1, hg m2 hgm2]
  · exact Bool.noConfusion hm2

/-- Every linear form `kfj_linearJet c` is homogeneous of degree `1`. -/
theorem kfj_linearJet_homog {n : Nat} (c : Fin n → Bool) :
    kfj_isHomog 1 (kfj_linearJet c) := by
  intro m hm
  unfold kfj_linearJet at hm
  obtain ⟨i, hi⟩ := kfj_exists_true_of_finXor_true hm
  have hvar : kfj_jetVar i m = true := (Bool.and_eq_true_iff.mp hi).2
  unfold kfj_jetVar kfj_jetBasis at hvar
  have hm_eq : m = ⟨2 ^ i.val, kfj_two_pow_lt_two_pow i.isLt⟩ := of_decide_eq_true hvar
  rw [hm_eq]
  exact kfj_maskDeg_pow2 i

/-- Finite product in `J_2(n)` over `Fin k`. -/
def kfj_jetProd {n : Nat} : {k : Nat} → (Fin k → kfj_Jet2 n) → kfj_Jet2 n
  | 0, _ => kfj_jetOne
  | k + 1, F => kfj_jetMul (kfj_jetProd (fun i : Fin k => F i.castSucc)) (F (Fin.last k))

theorem kfj_jetProd_mul {n : Nat} :
    {k : Nat} → (F G : Fin k → kfj_Jet2 n) →
    kfj_jetMul (kfj_jetProd F) (kfj_jetProd G) =
      kfj_jetProd (fun i => kfj_jetMul (F i) (G i))
  | 0, _, _ => kfj_jetMul_one_left kfj_jetOne
  | k + 1, F, G => by
      simp only [kfj_jetProd]
      rw [← kfj_jetProd_mul (fun i : Fin k => F i.castSucc) (fun i : Fin k => G i.castSucc)]
      -- Rearrange `(A * B) * (C * D) = (A * C) * (B * D)` using commutativity and associativity.
      rw [kfj_jetMul_assoc, ← kfj_jetMul_assoc (F (Fin.last k)),
          kfj_jetMul_comm (F (Fin.last k)) (kfj_jetProd (fun i : Fin k => G i.castSucc)),
          kfj_jetMul_assoc, ← kfj_jetMul_assoc]

theorem kfj_jetProd_zero_of_exists {n : Nat} :
    {k : Nat} → {F : Fin k → kfj_Jet2 n} → (i : Fin k) → F i = kfj_jetZero →
    kfj_jetProd F = kfj_jetZero
  | 0, _, i, _ => i.elim0
  | k + 1, F, i, hi => by
      simp only [kfj_jetProd]
      refine Fin.lastCases ?_ (fun j => ?_) i hi
      · intro hlast; rw [hlast, kfj_jetMul_zero_right]
      · intro hj
        rw [kfj_jetProd_zero_of_exists j hj, kfj_jetMul_zero_left]

/-- Evaluation of a bitmask monomial `m` under substitution `z_i ↦ L i`. -/
def kfj_evalMonomial {n : Nat} (L : Fin n → kfj_Jet2 n) (m : Fin (2 ^ n)) : kfj_Jet2 n :=
  kfj_jetProd (fun i : Fin n => if Nat.testBit m.val i.val then L i else kfj_jetOne)

/-- Substitution map `f(z_1, ..., z_n) ↦ f(L_1, ..., L_n)` on `J_2(n)`. -/
def kfj_jetSubst {n : Nat} (L : Fin n → kfj_Jet2 n) (f : kfj_Jet2 n) : kfj_Jet2 n :=
  fun m => finXor (fun m' : Fin (2 ^ n) => f m' && kfj_evalMonomial L m' m)

/-- Bitwise disjointness on `n`-bit numbers `a, b < 2 ^ n` holds iff no bit `i < n` is set in both. -/
private theorem kfj_and_eq_zero_iff_bits {n a b : Nat} (ha : a < 2 ^ n) (_hb : b < 2 ^ n) :
    (a &&& b) = 0 ↔ ∀ i : Fin n, (Nat.testBit a i.val && Nat.testBit b i.val) = false := by
  constructor
  · intro h i
    have hi := congrArg (fun t => t.testBit i.val) h
    rw [Nat.testBit_and, Nat.zero_testBit] at hi
    exact hi
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < n
    · exact h ⟨k, hk⟩
    · have hge : n ≤ k := Nat.le_of_not_lt hk
      have ha' : a < 2 ^ k := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow ha', Bool.false_and]

/-- Monomial evaluation is multiplicative on `J_2(n)` whenever every `L i` squares to zero. -/
theorem kfj_evalMonomial_mul {n : Nat} (L : Fin n → kfj_Jet2 n)
    (hsq : ∀ i : Fin n, kfj_jetMul (L i) (L i) = kfj_jetZero)
    (m1 m2 : Fin (2 ^ n)) :
    kfj_jetMul (kfj_evalMonomial L m1) (kfj_evalMonomial L m2) =
      if (m1.val &&& m2.val) == 0 then
        kfj_evalMonomial L ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩
      else kfj_jetZero := by
  unfold kfj_evalMonomial
  rw [kfj_jetProd_mul]
  by_cases hdisj : (m1.val &&& m2.val) = 0
  · have hbt : ((m1.val &&& m2.val) == 0) = true := kfj_nat_beq_true_of_eq hdisj
    simp only [hbt, ↓reduceIte]
    have hbits := (kfj_and_eq_zero_iff_bits m1.isLt m2.isLt).mp hdisj
    congr 1; funext i
    rw [Nat.testBit_or]
    have hi := hbits i
    cases h1 : Nat.testBit m1.val i.val <;> cases h2 : Nat.testBit m2.val i.val
    · exact kfj_jetMul_one_left kfj_jetOne
    · exact kfj_jetMul_one_left (L i)
    · exact kfj_jetMul_one_right (L i)
    · rw [h1, h2] at hi; exact Bool.noConfusion hi
  · have hbf : ((m1.val &&& m2.val) == 0) = false := kfj_nat_beq_false_of_ne hdisj
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    -- Find an explicit shared bit `i : Fin n` constructively (no Classical.choice).
    have hfind : ∀ k : Nat, k ≤ n →
        (∃ i : Fin k, (Nat.testBit m1.val i.val && Nat.testBit m2.val i.val) = true) ∨
        (∀ i : Fin k, (Nat.testBit m1.val i.val && Nat.testBit m2.val i.val) = false) := by
      intro k
      induction k with
      | zero => intro _; right; intro i; exact i.elim0
      | succ k ih =>
          intro hle
          cases hlast : (Nat.testBit m1.val k && Nat.testBit m2.val k) with
          | true => left; exact ⟨Fin.last k, hlast⟩
          | false =>
              rcases ih (by omega) with ⟨j, hj⟩ | hall
              · left; exact ⟨j.castSucc, hj⟩
              · right; intro i
                refine Fin.lastCases hlast (fun j => hall j) i
    rcases hfind n (Nat.le_refl n) with ⟨i, hi⟩ | hall
    · have h1 : Nat.testBit m1.val i.val = true := (Bool.and_eq_true_iff.mp hi).1
      have h2 : Nat.testBit m2.val i.val = true := (Bool.and_eq_true_iff.mp hi).2
      apply kfj_jetProd_zero_of_exists i
      simp only [h1, h2, ↓reduceIte]
      exact hsq i
    · exact absurd ((kfj_and_eq_zero_iff_bits m1.isLt m2.isLt).mpr hall) hdisj

theorem kfj_jetSubst_add {n : Nat} (L : Fin n → kfj_Jet2 n) (f g : kfj_Jet2 n) :
    kfj_jetSubst L (kfj_jetAdd f g) = kfj_jetAdd (kfj_jetSubst L f) (kfj_jetSubst L g) := by
  funext m
  unfold kfj_jetSubst kfj_jetAdd
  rw [← finXor_xor]
  apply finXor_congr; intro m'
  cases f m' <;> cases g m' <;> cases kfj_evalMonomial L m' m <;> rfl

theorem kfj_jetSubst_basis {n : Nat} (L : Fin n → kfj_Jet2 n) (m0 : Fin (2 ^ n)) :
    kfj_jetSubst L (kfj_jetBasis m0) = kfj_evalMonomial L m0 := by
  funext m
  unfold kfj_jetSubst kfj_jetBasis
  have h : (fun m' : Fin (2 ^ n) => decide (m' = m0) && kfj_evalMonomial L m' m) =
      (fun m' : Fin (2 ^ n) => if m' = m0 then kfj_evalMonomial L m0 m else false) := by
    funext m'
    by_cases heq : m' = m0
    · subst heq; simp
    · simp [heq]
  rw [h, finXor_single]

theorem kfj_jetSubst_one {n : Nat} (L : Fin n → kfj_Jet2 n) :
    kfj_jetSubst L kfj_jetOne = kfj_jetOne := by
  have h1 : kfj_jetOne (n := n) = kfj_jetBasis ⟨0, Nat.two_pow_pos n⟩ := by
    funext m; unfold kfj_jetOne kfj_jetBasis
    by_cases h0 : m = ⟨0, Nat.two_pow_pos n⟩
    · subst h0; simp only [kfj_nat_beq_self, decide_true]
    · have hne : m.val ≠ 0 := fun e => h0 (Fin.ext e)
      simp only [h0, kfj_nat_beq_false_of_ne hne, decide_false]
  rw [h1, kfj_jetSubst_basis]
  unfold kfj_evalMonomial
  have hall : ∀ {k : Nat}, kfj_jetProd (n := n) (fun _ : Fin k => kfj_jetOne) = kfj_jetOne := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp only [kfj_jetProd, ih]; exact kfj_jetMul_one_left kfj_jetOne
  have h0 : (fun i : Fin n => if Nat.testBit 0 i.val then L i else kfj_jetOne) =
      (fun _ : Fin n => kfj_jetOne) := by
    funext i; rw [Nat.zero_testBit]; rfl
  rw [h0]; exact hall

theorem kfj_jetSubst_var {n : Nat} (L : Fin n → kfj_Jet2 n) (i : Fin n) :
    kfj_jetSubst L (kfj_jetVar i) = L i := by
  unfold kfj_jetVar
  rw [kfj_jetSubst_basis]
  unfold kfj_evalMonomial
  have hsingle : ∀ {k : Nat} (F : Fin k → kfj_Jet2 n) (j : Fin k),
      kfj_jetProd (fun t : Fin k => if decide (j.val = t.val) then F t else kfj_jetOne) = F j := by
    intro k
    induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ih =>
        intro F j
        simp only [kfj_jetProd]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.val_last, decide_true, ↓reduceIte]
          have hpre : (fun t : Fin k =>
              if decide (k = t.castSucc.val) = true then F t.castSucc else kfj_jetOne) =
              (fun _ : Fin k => kfj_jetOne) := by
            funext t
            have hne : k ≠ t.val := Nat.ne_of_gt t.isLt
            simp [hne]
          rw [hpre]
          have hall : ∀ {m : Nat}, kfj_jetProd (n := n) (fun _ : Fin m => kfj_jetOne) = kfj_jetOne := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm => simp only [kfj_jetProd, ihm]; exact kfj_jetMul_one_left kfj_jetOne
          rw [hall, kfj_jetMul_one_left]
        · have hne : j'.castSucc.val ≠ (Fin.last k).val := Nat.ne_of_lt j'.isLt
          simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, kfj_jetMul_one_right]
          exact ih (fun t => F t.castSucc) j'
  have htb : (fun t : Fin n => if Nat.testBit (2 ^ i.val) t.val = true then L t else kfj_jetOne) =
      (fun t : Fin n => if decide (i.val = t.val) = true then L t else kfj_jetOne) := by
    funext t; rw [Nat.testBit_two_pow]
  rw [htb]; exact hsingle L i

/-- **Universal Property of `J_2(n)` (`kfj_jetSubst_mul`)**:
    Any family of nilpotent jets `L : Fin n → J_2(n)` (`L i * L i = 0`) induces an exact
    multiplicative ring homomorphism `kfj_jetSubst L : J_2(n) → J_2(n)`. -/
theorem kfj_jetSubst_mul {n : Nat} (L : Fin n → kfj_Jet2 n)
    (hsq : ∀ i : Fin n, kfj_jetMul (L i) (L i) = kfj_jetZero)
    (f g : kfj_Jet2 n) :
    kfj_jetSubst L (kfj_jetMul f g) = kfj_jetMul (kfj_jetSubst L f) (kfj_jetSubst L g) := by
  funext m
  -- Expand RHS via bilinearity of `kfj_jetMul` in `finXor`.
  have hrhs : kfj_jetMul (kfj_jetSubst L f) (kfj_jetSubst L g) m =
      finXor (fun m1 : Fin (2 ^ n) =>
        finXor (fun m2 : Fin (2 ^ n) =>
          (f m1 && g m2) &&
            kfj_jetMul (kfj_evalMonomial L m1) (kfj_evalMonomial L m2) m)) := by
    unfold kfj_jetMul kfj_jetSubst
    have hstep1 : ∀ a b : Fin (2 ^ n),
        (if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true then
          finXor (fun m1 => f m1 && kfj_evalMonomial L m1 a) &&
          finXor (fun m2 => g m2 && kfj_evalMonomial L m2 b)
        else false) =
        finXor (fun m1 : Fin (2 ^ n) =>
          finXor (fun m2 : Fin (2 ^ n) =>
            (f m1 && g m2) &&
            (if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true then
              kfj_evalMonomial L m1 a && kfj_evalMonomial L m2 b
            else false))) := by
      intro a b
      cases hc : ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        have hz : ∀ m1 : Fin (2 ^ n), finXor (fun _ : Fin (2 ^ n) => false) = false :=
          fun _ => finXor_const_false
        rw [finXor_congr hz, finXor_const_false]
      · simp only [↓reduceIte]
        rw [and_finXor_left]
        apply finXor_congr; intro m1
        rw [and_finXor_right]
        apply finXor_congr; intro m2
        cases f m1 <;> cases g m2 <;>
        cases kfj_evalMonomial L m1 a <;> cases kfj_evalMonomial L m2 b <;> rfl
    have hstep2 : ∀ a : Fin (2 ^ n),
        finXor (fun b : Fin (2 ^ n) =>
          if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true then
            finXor (fun m1 => f m1 && kfj_evalMonomial L m1 a) &&
            finXor (fun m2 => g m2 && kfj_evalMonomial L m2 b)
          else false) =
        finXor (fun m1 : Fin (2 ^ n) =>
          finXor (fun m2 : Fin (2 ^ n) =>
            finXor (fun b : Fin (2 ^ n) =>
              (f m1 && g m2) &&
              (if ((a.val &&& b.val) == 0 && (a.val ||| b.val) == m.val) = true then
                kfj_evalMonomial L m1 a && kfj_evalMonomial L m2 b
              else false)))) := by
      intro a
      rw [finXor_congr (hstep1 a), finXor_comm]
      apply finXor_congr; intro m1
      rw [finXor_comm]
    rw [finXor_congr hstep2, finXor_comm]
    apply finXor_congr; intro m1
    rw [finXor_comm]
    apply finXor_congr; intro m2
    rw [and_finXor_right]
    apply finXor_congr; intro a
    rw [and_finXor_right]
  rw [hrhs]
  have hsub : (fun m1 : Fin (2 ^ n) =>
      finXor (fun m2 : Fin (2 ^ n) =>
        (f m1 && g m2) &&
          kfj_jetMul (kfj_evalMonomial L m1) (kfj_evalMonomial L m2) m)) =
    (fun m1 : Fin (2 ^ n) =>
      finXor (fun m2 : Fin (2 ^ n) =>
        if (m1.val &&& m2.val) == 0 then
          (f m1 && g m2) &&
            kfj_evalMonomial L ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩ m
        else false)) := by
    funext m1; apply finXor_congr; intro m2
    rw [kfj_evalMonomial_mul L hsq m1 m2]
    split
    · rfl
    · unfold kfj_jetZero; exact Bool.and_false _
  rw [hsub]
  -- Expand LHS and collapse the inner `m'` sum via `finXor_single`.
  unfold kfj_jetSubst kfj_jetMul
  have hlhs1 : ∀ m' : Fin (2 ^ n),
      (finXor (fun m1 : Fin (2 ^ n) =>
        finXor (fun m2 : Fin (2 ^ n) =>
          if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m'.val) = true
          then f m1 && g m2 else false)) && kfj_evalMonomial L m' m) =
      finXor (fun m1 : Fin (2 ^ n) =>
        finXor (fun m2 : Fin (2 ^ n) =>
          if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m'.val) = true
          then (f m1 && g m2) && kfj_evalMonomial L m' m else false)) := by
    intro m'
    rw [and_finXor_left]
    apply finXor_congr; intro m1
    rw [and_finXor_left]
    apply finXor_congr; intro m2
    split <;> rfl
  rw [finXor_congr hlhs1, finXor_comm]
  apply finXor_congr; intro m1
  rw [finXor_comm]
  apply finXor_congr; intro m2
  let u12 : Fin (2 ^ n) := ⟨m1.val ||| m2.val, kfj_or_lt_two_pow m1.isLt m2.isLt⟩
  have hcol : (fun m' : Fin (2 ^ n) =>
      if ((m1.val &&& m2.val) == 0 && (m1.val ||| m2.val) == m'.val) = true
      then (f m1 && g m2) && kfj_evalMonomial L m' m else false) =
    (fun m' : Fin (2 ^ n) =>
      if m' = u12 then
        if (m1.val &&& m2.val) == 0 then (f m1 && g m2) && kfj_evalMonomial L u12 m else false
      else false) := by
    funext m'
    by_cases heq : m' = u12
    · subst heq
      simp only [u12, ↓reduceIte, kfj_nat_beq_self, Bool.and_true]
    · have hne : (m1.val ||| m2.val) ≠ m'.val := fun e => heq (Fin.ext e.symm)
      have hbf : ((m1.val ||| m2.val) == m'.val) = false := kfj_nat_beq_false_of_ne hne
      simp only [heq, hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hcol, finXor_single]

/-- Graded algebra endomorphism of `J_2(n)` induced by an `n × n` matrix `A` over `F_2`:
    substitutes `z_i ↦ ∑_j A_{i, j} z_j`. -/
def kfj_jetAction {n : Nat} (A : Fin n → Fin n → Bool) : kfj_Jet2 n → kfj_Jet2 n :=
  kfj_jetSubst (fun i => kfj_linearJet (A i))

theorem kfj_jetAction_add {n : Nat} (A : Fin n → Fin n → Bool) (f g : kfj_Jet2 n) :
    kfj_jetAction A (kfj_jetAdd f g) = kfj_jetAdd (kfj_jetAction A f) (kfj_jetAction A g) :=
  kfj_jetSubst_add _ f g

theorem kfj_jetAction_one {n : Nat} (A : Fin n → Fin n → Bool) :
    kfj_jetAction A kfj_jetOne = kfj_jetOne :=
  kfj_jetSubst_one _

theorem kfj_jetAction_mul {n : Nat} (A : Fin n → Fin n → Bool) (f g : kfj_Jet2 n) :
    kfj_jetAction A (kfj_jetMul f g) = kfj_jetMul (kfj_jetAction A f) (kfj_jetAction A g) :=
  kfj_jetSubst_mul _ (fun i => kfj_linear_jet_sq_zero (A i)) f g

theorem kfj_jetAction_var {n : Nat} (A : Fin n → Fin n → Bool) (i : Fin n) :
    kfj_jetAction A (kfj_jetVar i) = kfj_linearJet (A i) :=
  kfj_jetSubst_var _ i

/-- `kfj_jetSubst` agrees with `kfj_jetSubst` whenever their values on every basis monomial agree. -/
private theorem kfj_evalMonomial_hom {n : Nat}
    (φ : kfj_Jet2 n → kfj_Jet2 n)
    (h1 : φ kfj_jetOne = kfj_jetOne)
    (hmul : ∀ f g, φ (kfj_jetMul f g) = kfj_jetMul (φ f) (φ g))
    (L : Fin n → kfj_Jet2 n) :
    ∀ m : Fin (2 ^ n), φ (kfj_evalMonomial L m) = kfj_evalMonomial (fun i => φ (L i)) m := by
  intro m
  unfold kfj_evalMonomial
  have hprod : ∀ {k : Nat} (F : Fin k → kfj_Jet2 n),
      φ (kfj_jetProd F) = kfj_jetProd (fun i => φ (F i)) := by
    intro k; induction k with
    | zero => intro _; exact h1
    | succ k ih =>
        intro F; simp only [kfj_jetProd, hmul, ih (fun i => F i.castSucc)]
  rw [hprod]
  congr 1; funext i
  cases Nat.testBit m.val i.val
  · exact h1
  · rfl

/-- Composition of two ring homomorphisms `kfj_jetSubst L1 ∘ kfj_jetSubst L2`. -/
theorem kfj_jetSubst_comp {n : Nat} (L1 L2 : Fin n → kfj_Jet2 n)
    (hsq1 : ∀ i : Fin n, kfj_jetMul (L1 i) (L1 i) = kfj_jetZero)
    (f : kfj_Jet2 n) :
    kfj_jetSubst L1 (kfj_jetSubst L2 f) =
      kfj_jetSubst (fun i => kfj_jetSubst L1 (L2 i)) f := by
  funext m
  unfold kfj_jetSubst
  have hdist : ∀ m' : Fin (2 ^ n),
      (finXor (fun m2 : Fin (2 ^ n) => f m2 && kfj_evalMonomial L2 m2 m') &&
        kfj_evalMonomial L1 m' m) =
      finXor (fun m2 : Fin (2 ^ n) =>
        f m2 && (kfj_evalMonomial L2 m2 m' && kfj_evalMonomial L1 m' m)) := by
    intro m'
    rw [and_finXor_left]
    apply finXor_congr; intro m2
    exact Bool.and_assoc (f m2) (kfj_evalMonomial L2 m2 m') (kfj_evalMonomial L1 m' m)
  rw [finXor_congr hdist, finXor_comm]
  apply finXor_congr; intro m2
  rw [← and_finXor_right]
  have hact := kfj_evalMonomial_hom (kfj_jetSubst L1)
    (kfj_jetSubst_one L1) (kfj_jetSubst_mul L1 hsq1) L2 m2
  have hpt := congrFun hact m
  unfold kfj_jetSubst at hpt
  rw [hpt]

/-- Applying `kfj_jetAction A` to a linear 1-jet `kfj_linearJet c` yields `kfj_linearJet (A^T c)`. -/
theorem kfj_jetAction_linearJet {n : Nat} (A : Fin n → Fin n → Bool) (c : Fin n → Bool) :
    kfj_jetAction A (kfj_linearJet c) =
      kfj_linearJet (fun j => finXor (fun i : Fin n => c i && A i j)) := by
  have hlin : kfj_linearJet c =
      fun m => finXor (fun i : Fin n => c i && kfj_jetVar i m) := rfl
  funext m
  unfold kfj_jetAction kfj_jetSubst kfj_linearJet
  have h1 : ∀ m' : Fin (2 ^ n),
      (finXor (fun i : Fin n => c i && kfj_jetVar i m') &&
        kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m) =
      finXor (fun i : Fin n =>
        c i && (kfj_jetVar i m' && kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m)) := by
    intro m'
    rw [and_finXor_left]
    apply finXor_congr; intro i
    exact Bool.and_assoc _ _ _
  have h1' : (fun m' : Fin (2 ^ n) =>
      finXor (fun i : Fin n => c i && kfj_jetVar i m') &&
        kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m) =
      (fun m' : Fin (2 ^ n) =>
        finXor (fun i : Fin n =>
          c i && (kfj_jetVar i m' && kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m))) :=
    funext h1
  change finXor (fun m' : Fin (2 ^ n) =>
      finXor (fun i : Fin n => c i && kfj_jetVar i m') &&
        kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m) = _
  rw [h1', finXor_comm]
  have h2 : (fun i : Fin n =>
      finXor (fun m' : Fin (2 ^ n) =>
        c i && (kfj_jetVar i m' && kfj_evalMonomial (fun k => kfj_linearJet (A k)) m' m))) =
    (fun i : Fin n => c i && kfj_linearJet (A i) m) := by
    funext i
    rw [← and_finXor_right]
    have hv := congrFun (kfj_jetAction_var A i) m
    unfold kfj_jetAction kfj_jetSubst at hv
    rw [hv]
  rw [h2]
  unfold kfj_linearJet
  have h3 : (fun i : Fin n => c i && finXor (fun j : Fin n => A i j && kfj_jetVar j m)) =
      (fun i : Fin n => finXor (fun j : Fin n => (c i && A i j) && kfj_jetVar j m)) := by
    funext i
    rw [and_finXor_right]
    apply finXor_congr; intro j
    exact (Bool.and_assoc _ _ _).symm
  rw [h3, finXor_comm]
  apply finXor_congr; intro j
  rw [and_finXor_left]

/-- Functoriality of the `GL(n, F_2)` action on `J_2(n)`:
    `kfj_jetAction A (kfj_jetAction B f) = kfj_jetAction (matMulF2 B A) f`. -/
theorem kfj_jetAction_comp {n : Nat} (A B : Fin n → Fin n → Bool) (f : kfj_Jet2 n) :
    kfj_jetAction A (kfj_jetAction B f) = kfj_jetAction (matMulF2 B A) f := by
  unfold kfj_jetAction
  rw [kfj_jetSubst_comp _ _ (fun i => kfj_linear_jet_sq_zero (A i))]
  congr 1; funext i
  exact kfj_jetAction_linearJet A (B i)

/-- Identity matrix acts as the identity on `J_2(n)`. -/
theorem kfj_jetAction_id {n : Nat} (f : kfj_Jet2 n) :
    kfj_jetAction (matIdF2 n) f = f := by
  have hlin : (fun i : Fin n => kfj_linearJet (matIdF2 n i)) = (fun i : Fin n => kfj_jetVar i) := by
    funext i m
    unfold kfj_linearJet matIdF2
    have h : (fun j : Fin n => decide (i = j) && kfj_jetVar j m) =
        (fun j : Fin n => if j = i then kfj_jetVar i m else false) := by
      funext j
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := fun e => hij e.symm
        simp [hij, hji]
    rw [h, finXor_single]
  have heval : ∀ m' : Fin (2 ^ n),
      kfj_evalMonomial (fun i : Fin n => kfj_jetVar i) m' = kfj_jetBasis m' := by
    intro m'
    unfold kfj_evalMonomial
    have hstep : ∀ (k : Nat) (hk : k ≤ n) (mask : Nat) (hmask : mask < 2 ^ k),
        kfj_jetProd (n := n)
          (fun i : Fin k =>
            if Nat.testBit mask i.val then
              kfj_jetVar ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
            else kfj_jetOne) =
        kfj_jetBasis ⟨mask, Nat.lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) hk)⟩ := by
      intro k
      induction k with
      | zero =>
          intro hk mask hmask
          have h0 : mask = 0 := by omega
          subst h0
          funext m; unfold kfj_jetProd kfj_jetOne kfj_jetBasis
          by_cases hm : m = ⟨0, Nat.two_pow_pos n⟩
          · subst hm; simp only [kfj_nat_beq_self, decide_true]
          · have hne : m.val ≠ 0 := fun e => hm (Fin.ext e)
            simp only [hm, kfj_nat_beq_false_of_ne hne, decide_false]
      | succ k ih =>
          intro hk mask hmask
          simp only [kfj_jetProd]
          let low := mask % 2 ^ k
          have hlow_lt : low < 2 ^ k := Nat.mod_lt mask (Nat.two_pow_pos k)
          have htb_low : ∀ i : Fin k, Nat.testBit mask i.val = Nat.testBit low i.val := by
            intro i
            dsimp only [low]
            rw [Nat.testBit_mod_two_pow]
            simp [i.isLt]
          have hpre : (fun i : Fin k =>
              if Nat.testBit mask i.castSucc.val = true then
                kfj_jetVar ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩
              else kfj_jetOne) =
            (fun i : Fin k =>
              if Nat.testBit low i.val = true then
                kfj_jetVar ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩
              else kfj_jetOne) := by
            funext i
            change (if Nat.testBit mask i.val = true then
                kfj_jetVar ⟨i.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩
              else kfj_jetOne) = _
            rw [htb_low i]
          rw [hpre, ih (by omega) low hlow_lt]
          change kfj_jetMul (kfj_jetBasis _)
            (if Nat.testBit mask k = true then
              kfj_jetVar ⟨k, hk⟩ else kfj_jetOne) = _
          cases hbit : Nat.testBit mask k with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, kfj_jetMul_one_right]
              have hmeq : low = mask := by
                apply Nat.eq_of_testBit_eq; intro t
                by_cases ht : t < k
                · exact (htb_low ⟨t, ht⟩).symm
                · by_cases htk : t = k
                  · subst htk
                    rw [Nat.testBit_lt_two_pow hlow_lt, hbit]
                  · have hge : k + 1 ≤ t := by omega
                    have hm' : mask < 2 ^ t := Nat.lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) hge)
                    have hl' : low < 2 ^ t := Nat.lt_of_lt_of_le hlow_lt (Nat.pow_le_pow_right (by omega) (by omega))
                    rw [Nat.testBit_lt_two_pow hl', Nat.testBit_lt_two_pow hm']
              congr 1; exact Fin.ext hmeq
          | true =>
              simp only [↓reduceIte]
              unfold kfj_jetVar
              rw [kfj_jetMul_basis]
              have hdisj : (low &&& 2 ^ k) = 0 := by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
                by_cases htk : k = t
                · subst htk; rw [Nat.testBit_lt_two_pow hlow_lt]; rfl
                · simp [htk]
              have hdt : ((low &&& 2 ^ k) == 0) = true := kfj_nat_beq_true_of_eq hdisj
              simp only [hdt, ↓reduceIte]
              have hor : (low ||| 2 ^ k) = mask := by
                apply Nat.eq_of_testBit_eq; intro t
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases ht : t < k
                · have hne : k ≠ t := Nat.ne_of_gt ht
                  simp [hne, htb_low ⟨t, ht⟩]
                · by_cases htk : t = k
                  · subst htk; simp [hbit]
                  · have hne : k ≠ t := fun e => htk e.symm
                    have hge : k + 1 ≤ t := by omega
                    have hm' : mask < 2 ^ t := Nat.lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by omega) hge)
                    have hl' : low < 2 ^ t := Nat.lt_of_lt_of_le hlow_lt (Nat.pow_le_pow_right (by omega) (by omega))
                    simp [hne, Nat.testBit_lt_two_pow hl', Nat.testBit_lt_two_pow hm']
              congr 1; exact Fin.ext hor
    exact hstep n (Nat.le_refl n) m'.val m'.isLt
  funext m
  unfold kfj_jetAction kfj_jetSubst
  rw [hlin]
  have hpt : (fun m' : Fin (2 ^ n) =>
      f m' && kfj_evalMonomial (fun i : Fin n => kfj_jetVar i) m' m) =
    (fun m' : Fin (2 ^ n) => if m' = m then f m else false) := by
    funext m'
    rw [heval m']
    unfold kfj_jetBasis
    by_cases heq : m' = m
    · subst heq; simp
    · have hne : m ≠ m' := fun e => heq e.symm
      simp [heq, hne]
  rw [hpt, finXor_single]

/-- `kfj_jetAction A` preserves every homogeneous degree `d`. -/
theorem kfj_jetAction_preserves_homog {n d : Nat} (A : Fin n → Fin n → Bool)
    {f : kfj_Jet2 n} (hf : kfj_isHomog d f) :
    kfj_isHomog d (kfj_jetAction A f) := by
  have heval_deg : ∀ m' : Fin (2 ^ n),
      kfj_isHomog (kfj_maskDeg m') (kfj_evalMonomial (fun i => kfj_linearJet (A i)) m') := by
    intro m'
    unfold kfj_evalMonomial kfj_maskDeg
    have hprod_deg : ∀ {k : Nat} (F : Fin k → kfj_Jet2 n) (b : Fin k → Bool),
        (∀ i, kfj_isHomog 1 (F i)) →
        kfj_isHomog (kfj_countBits b)
          (kfj_jetProd (fun i : Fin k => if b i then F i else kfj_jetOne)) := by
      intro k
      induction k with
      | zero =>
          intro _ _ _ m hm
          unfold kfj_jetProd kfj_jetOne at hm
          have h0 : m = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext (Nat.eq_of_beq_eq_true hm)
          rw [h0, kfj_maskDeg_zero]; rfl
      | succ k ih =>
          intro F b hF
          simp only [kfj_jetProd, kfj_countBits]
          have hpre := ih (fun i => F i.castSucc) (fun i => b i.castSucc) (fun i => hF i.castSucc)
          cases hb : b (Fin.last k) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, kfj_jetMul_one_right]
              exact hpre
          | true =>
              simp only [↓reduceIte]
              exact kfj_jetMul_homog hpre (hF (Fin.last k))
    exact hprod_deg (fun i => kfj_linearJet (A i)) (fun i => Nat.testBit m'.val i.val)
      (fun i => kfj_linearJet_homog (A i))
  intro m hm
  unfold kfj_jetAction kfj_jetSubst at hm
  obtain ⟨m', hm'⟩ := kfj_exists_true_of_finXor_true hm
  have hfm' : f m' = true := (Bool.and_eq_true_iff.mp hm').1
  have hem' : kfj_evalMonomial (fun i => kfj_linearJet (A i)) m' m = true :=
    (Bool.and_eq_true_iff.mp hm').2
  rw [← hf m' hfm']
  exact heval_deg m' m hem'

/-- **Graded Ring Automorphism of `J_2(n)` Induced by `GL(n, F_2)` (`kfj_gl_induces_jet_automorphism`)**:
    For any mutually inverse pair `(A, Ainv)` in `GL(n, F_2)` (`matMulF2 A Ainv = I` and
    `matMulF2 Ainv A = I`), `kfj_jetAction A` and `kfj_jetAction Ainv` are mutually inverse
    degree-preserving ring automorphisms of `J_2(n)`. -/
theorem kfj_gl_induces_jet_automorphism {n : Nat}
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : matMulF2 Ainv A = matIdF2 n)
    (hRight : matMulF2 A Ainv = matIdF2 n) :
    (∀ f g, kfj_jetAction A (kfj_jetAdd f g) = kfj_jetAdd (kfj_jetAction A f) (kfj_jetAction A g)) ∧
    (∀ f g, kfj_jetAction A (kfj_jetMul f g) = kfj_jetMul (kfj_jetAction A f) (kfj_jetAction A g)) ∧
    (kfj_jetAction A kfj_jetOne = kfj_jetOne) ∧
    (∀ f, kfj_jetAction A (kfj_jetAction Ainv f) = f) ∧
    (∀ f, kfj_jetAction Ainv (kfj_jetAction A f) = f) ∧
    (∀ d f, kfj_isHomog d f ↔ kfj_isHomog d (kfj_jetAction A f)) := by
  refine ⟨kfj_jetAction_add A, kfj_jetAction_mul A, kfj_jetAction_one A, ?_, ?_, ?_⟩
  · intro f; rw [kfj_jetAction_comp, hLeft, kfj_jetAction_id]
  · intro f; rw [kfj_jetAction_comp, hRight, kfj_jetAction_id]
  · intro d f
    constructor
    · exact kfj_jetAction_preserves_homog A
    · intro hAf
      have hback := kfj_jetAction_preserves_homog Ainv hAf
      rw [kfj_jetAction_comp, hRight, kfj_jetAction_id] at hback
      exact hback

/-- **`GL(n, F_2)` Invariance of Exterior Annihilators in `J_2(n)`**:
    `η ∈ Ann_r(ω) ↔ (A · η) ∈ Ann_r(A · ω)` for every `(A, Ainv) ∈ GL(n, F_2)`. -/
theorem kfj_gl_exterior_annihilator_equiv {n : Nat}
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : matMulF2 Ainv A = matIdF2 n)
    (hRight : matMulF2 A Ainv = matIdF2 n)
    (r : Nat) (η ω : kfj_Jet2 n) :
    (kfj_isHomog r η ∧ kfj_jetMul η ω = kfj_jetZero) ↔
      (kfj_isHomog r (kfj_jetAction A η) ∧
        kfj_jetMul (kfj_jetAction A η) (kfj_jetAction A ω) = kfj_jetZero) := by
  have haut := kfj_gl_induces_jet_automorphism A Ainv hLeft hRight
  have hzero : kfj_jetAction A kfj_jetZero = kfj_jetZero := by
    have h0 := haut.1 kfj_jetZero kfj_jetZero
    rw [kfj_jetAdd_self] at h0
    rw [h0, kfj_jetAdd_self]
  constructor
  · intro ⟨hdeg, hann⟩
    refine ⟨(haut.2.2.2.2.2 r η).mp hdeg, ?_⟩
    rw [← haut.2.1 η ω, hann, hzero]
  · intro ⟨hdegA, hannA⟩
    refine ⟨(haut.2.2.2.2.2 r η).mpr hdegA, ?_⟩
    have hzeroInv : kfj_jetAction Ainv kfj_jetZero = kfj_jetZero := by
      have h0 := kfj_jetAction_add Ainv kfj_jetZero kfj_jetZero
      rw [kfj_jetAdd_self] at h0
      rw [h0, kfj_jetAdd_self]
    have h1 := congrArg (kfj_jetAction Ainv) hannA
    rw [kfj_jetAction_mul Ainv, haut.2.2.2.2.1, haut.2.2.2.2.1, hzeroInv] at h1
    exact h1

/-! ### Section 2: Matrix Algebra over `F_2`, Quadratic Derivative Span `Q_F`, & Restricted [2]-Lie Stabilizer -/

/-- Entrywise XOR of two `r × c` Boolean matrices. -/
def kfj_matXor {r c : Nat} (X Y : Fin r → Fin c → Bool) : Fin r → Fin c → Bool :=
  fun i j => xor (X i j) (Y i j)

/-- Zero `r × c` Boolean matrix. -/
def kfj_matZero (r c : Nat) : Fin r → Fin c → Bool :=
  fun _ _ => false

/-- Lie commutator `[X, Y] = X Y ⊕ Y X` over `F_2`. -/
def kfj_matBracket {n : Nat} (X Y : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  kfj_matXor (matMulF2 X Y) (matMulF2 Y X)

/-- Bilinear Lie action `Δ_B(Q) = B^T Q ⊕ Q B` on `n × n` matrices over `F_2`. -/
def kfj_quadLieAct {n : Nat} (B Q : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  kfj_matXor (matMulF2 (sek_matTranspose B) Q) (matMulF2 Q B)

theorem kfj_matXor_comm {r c : Nat} (X Y : Fin r → Fin c → Bool) :
    kfj_matXor X Y = kfj_matXor Y X := by
  funext i j; unfold kfj_matXor; cases X i j <;> cases Y i j <;> rfl

theorem kfj_matXor_assoc {r c : Nat} (X Y Z : Fin r → Fin c → Bool) :
    kfj_matXor (kfj_matXor X Y) Z = kfj_matXor X (kfj_matXor Y Z) := by
  funext i j; unfold kfj_matXor; cases X i j <;> cases Y i j <;> cases Z i j <;> rfl

theorem kfj_matXor_self {r c : Nat} (X : Fin r → Fin c → Bool) :
    kfj_matXor X X = kfj_matZero r c := by
  funext i j; unfold kfj_matXor kfj_matZero; cases X i j <;> rfl

theorem kfj_matXor_zero_left {r c : Nat} (X : Fin r → Fin c → Bool) :
    kfj_matXor (kfj_matZero r c) X = X := by
  funext i j; unfold kfj_matXor kfj_matZero; cases X i j <;> rfl

theorem kfj_matXor_zero_right {r c : Nat} (X : Fin r → Fin c → Bool) :
    kfj_matXor X (kfj_matZero r c) = X := by
  funext i j; unfold kfj_matXor kfj_matZero; cases X i j <;> rfl

theorem kfj_matMul_assoc {a b c d : Nat}
    (X : Fin a → Fin b → Bool) (Y : Fin b → Fin c → Bool) (Z : Fin c → Fin d → Bool) :
    matMulF2 (matMulF2 X Y) Z = matMulF2 X (matMulF2 Y Z) := by
  funext i j
  unfold matMulF2
  have hl : (fun l : Fin c => finXor (fun k : Fin b => X i k && Y k l) && Z l j) =
      (fun l : Fin c => finXor (fun k : Fin b => (X i k && Y k l) && Z l j)) := by
    funext l; exact and_finXor_left _ _
  have hr : (fun k : Fin b => X i k && finXor (fun l : Fin c => Y k l && Z l j)) =
      (fun k : Fin b => finXor (fun l : Fin c => X i k && (Y k l && Z l j))) := by
    funext k; exact and_finXor_right _ _
  rw [hl, hr, finXor_comm]
  apply finXor_congr; intro k
  apply finXor_congr; intro l
  exact Bool.and_assoc (X i k) (Y k l) (Z l j)

theorem kfj_matMul_id_left {m n : Nat} (X : Fin m → Fin n → Bool) :
    matMulF2 (matIdF2 m) X = X := by
  funext i j
  unfold matMulF2 matIdF2
  have h : (fun l : Fin m => decide (i = l) && X l j) =
      (fun l : Fin m => if l = i then X i j else false) := by
    funext l
    by_cases hl : l = i
    · subst hl; simp
    · have hne : i ≠ l := fun e => hl e.symm
      simp [hl, hne]
  rw [h, finXor_single]

theorem kfj_matMul_id_right {m n : Nat} (X : Fin m → Fin n → Bool) :
    matMulF2 X (matIdF2 n) = X := by
  funext i j
  unfold matMulF2 matIdF2
  have h : (fun l : Fin n => X i l && decide (l = j)) =
      (fun l : Fin n => if l = j then X i j else false) := by
    funext l
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl]
  rw [h, finXor_single]

theorem kfj_matMul_xor_left {a b c : Nat}
    (X Y : Fin a → Fin b → Bool) (Z : Fin b → Fin c → Bool) :
    matMulF2 (kfj_matXor X Y) Z = kfj_matXor (matMulF2 X Z) (matMulF2 Y Z) := by
  funext i j
  unfold matMulF2 kfj_matXor
  rw [← finXor_xor]
  apply finXor_congr; intro l
  cases X i l <;> cases Y i l <;> cases Z l j <;> rfl

theorem kfj_matMul_xor_right {a b c : Nat}
    (X : Fin a → Fin b → Bool) (Y Z : Fin b → Fin c → Bool) :
    matMulF2 X (kfj_matXor Y Z) = kfj_matXor (matMulF2 X Y) (matMulF2 X Z) := by
  funext i j
  unfold matMulF2 kfj_matXor
  rw [← finXor_xor]
  apply finXor_congr; intro l
  cases X i l <;> cases Y l j <;> cases Z l j <;> rfl

theorem kfj_matMul_zero_left {a b c : Nat} (Z : Fin b → Fin c → Bool) :
    matMulF2 (kfj_matZero a b) Z = kfj_matZero a c := by
  funext i j; unfold matMulF2 kfj_matZero
  have h : (fun l : Fin b => false && Z l j) = (fun _ => false) := by funext l; rfl
  rw [h, finXor_const_false]

theorem kfj_matMul_zero_right {a b c : Nat} (X : Fin a → Fin b → Bool) :
    matMulF2 X (kfj_matZero b c) = kfj_matZero a c := by
  funext i j; unfold matMulF2 kfj_matZero
  have h : (fun l : Fin b => X i l && false) = (fun _ => false) := by
    funext l; exact Bool.and_false _
  rw [h, finXor_const_false]

theorem kfj_matTranspose_mul {a b c : Nat}
    (X : Fin a → Fin b → Bool) (Y : Fin b → Fin c → Bool) :
    sek_matTranspose (matMulF2 X Y) = matMulF2 (sek_matTranspose Y) (sek_matTranspose X) := by
  funext i j
  unfold sek_matTranspose matMulF2
  apply finXor_congr; intro l
  exact Bool.and_comm (X j l) (Y l i)

theorem kfj_matTranspose_xor {a b : Nat} (X Y : Fin a → Fin b → Bool) :
    sek_matTranspose (kfj_matXor X Y) = kfj_matXor (sek_matTranspose X) (sek_matTranspose Y) := by
  funext i j; rfl

theorem kfj_matTranspose_id (n : Nat) :
    sek_matTranspose (matIdF2 n) = matIdF2 n := by
  funext i j; unfold sek_matTranspose matIdF2
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun e => h e.symm
    simp [h, h']

theorem kfj_matTranspose_involutive {a b : Nat} (X : Fin a → Fin b → Bool) :
    sek_matTranspose (sek_matTranspose X) = X := by
  funext i j; rfl

/-- Equational matrix inverse law from vector inverse law over `F_2`. -/
theorem kfj_matMul_eq_id_of_matVec {n : Nat}
    (A B : Fin n → Fin n → Bool)
    (h : ∀ z : Fin n → Bool, matVecF2 A (matVecF2 B z) = z) :
    matMulF2 A B = matIdF2 n := by
  funext i j
  have hv := congrFun (h (singleMask j)) i
  rw [matVecF2_comp] at hv
  unfold matVecF2 at hv
  have hl : finXor (fun k : Fin n => matMulF2 A B i k && singleMask j k) = matMulF2 A B i j := by
    have hpt : (fun k : Fin n => matMulF2 A B i k && singleMask j k) =
        (fun k : Fin n => if k = j then matMulF2 A B i j else false) := by
      funext k; unfold singleMask
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hpt, finXor_single]
  rw [hl] at hv
  unfold matIdF2
  unfold singleMask at hv
  exact hv

/-- Constructive `F_2`-linear span of a predicate `S` on `n × n` matrices. -/
inductive kfj_MatSpan {n : Nat} (S : (Fin n → Fin n → Bool) → Prop) :
    (Fin n → Fin n → Bool) → Prop where
  | zero : kfj_MatSpan S (kfj_matZero n n)
  | gen {M} : S M → kfj_MatSpan S M
  | xor {X Y} : kfj_MatSpan S X → kfj_MatSpan S Y → kfj_MatSpan S (kfj_matXor X Y)

/-- Append two directions `(u, v)` to an `r`-tuple of directions. -/
def kfj_append2 {n r : Nat} (dirs : Fin r → Fin n → Bool) (u v : Fin n → Bool) :
    Fin (r + 2) → Fin n → Bool :=
  fun k =>
    if h : k.val < r then dirs ⟨k.val, h⟩
    else if k.val = r then u
    else v

/-- Matrix entry of the `r`-th directional derivative bilinear form
    `Q_{dirs}(e_i, e_j) = D_{dirs_0} ⋯ D_{dirs_{r-1}} D_{e_i} D_{e_j} F(0)`. -/
def kfj_quadSlice {n : Nat} (r : Nat) (F : (Fin n → Bool) → Bool)
    (dirs : Fin r → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => w3ef_iterDeriv (r + 2) F (kfj_append2 dirs (singleMask i) (singleMask j)) vecZero

/-- The quadratic derivative span `Q_F = span_{dirs}{ D_{dirs} F_top }` in `F_2^{n × n}`. -/
def kfj_inQuadDerivSpan {n : Nat} (r : Nat) (F : (Fin n → Bool) → Bool) :
    (Fin n → Fin n → Bool) → Prop :=
  kfj_MatSpan (fun Q => ∃ dirs : Fin r → Fin n → Bool, Q = kfj_quadSlice r F dirs)

/-- Bilinear evaluation of an `r`-th top-degree derivative slice `D_{dirs} D_u D_v F(0)` is
    `F_2`-linear in `u` and `v` once `deg(F) ≤ r + 2`, so `Q_{dirs}` transforms by matrix
    congruence `Q_F(dirs) = A^T Q_f(A dirs) A`. -/
private theorem kfj_iterDeriv_top_linear_at {n : Nat} :
    (k : Nat) → {f : (Fin n → Bool) → Bool} → w3ef_degLe k f →
    (idx : Fin k) → (dirs : Fin k → Fin n → Bool) → (u v z : Fin n → Bool) →
    w3ef_iterDeriv k f (fun t => if t = idx then vecXor u v else dirs t) z =
      xor (w3ef_iterDeriv k f (fun t => if t = idx then u else dirs t) z)
          (w3ef_iterDeriv k f (fun t => if t = idx then v else dirs t) z)
  | 0, _, _, idx, _, _, _, _ => idx.elim0
  | k + 1, f, hdeg, idx, dirs, u, v, z => by
      refine Fin.lastCases ?_ (fun j => ?_) idx
      · -- Last index: `deriv1 f (u ⊕ v) x = deriv1 f u x ⊕ deriv1 f v (x ⊕ u)`.
        simp only [w3ef_iterDeriv, ↓reduceIte]
        have hdirs : ∀ w : Fin n → Bool,
            (fun t : Fin k => if t.castSucc = Fin.last k then w else dirs t.castSucc) =
            (fun t : Fin k => dirs t.castSucc) := by
          intro w; funext t
          have hne : t.castSucc ≠ Fin.last k := fun e => Nat.ne_of_lt t.isLt (congrArg Fin.val e)
          simp [hne]
        rw [hdirs (vecXor u v), hdirs u, hdirs v]
        have hd1 : deriv1 f (vecXor u v) =
            fun x => xor (deriv1 f u x) (deriv1 f v (vecXor x u)) := by
          funext x; unfold deriv1
          rw [← vecXor_assoc x u v]
          cases f (vecXor (vecXor x u) v) <;> cases f (vecXor x u) <;> cases f x <;> rfl
        rw [hd1, w3ef_iterDeriv_xor, w3ef_iterDeriv_translate]
        have hdeg_dv : w3ef_degLe k (deriv1 f v) := by
          intro ds x
          let ds' : Fin (k + 2) → Fin n → Bool :=
            fun t => if h : t.val < k + 1 then ds ⟨t.val, h⟩ else v
          have h0 : w3ef_iterDeriv (k + 1) (deriv1 f (ds' (Fin.last (k + 1))))
              (fun t => ds' t.castSucc) x = false := hdeg ds' x
          have hlast : ds' (Fin.last (k + 1)) = v := by
            dsimp only [ds', Fin.last]
            have hnot : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
            simp only [hnot, ↓reduceDIte]
          have hsub : (fun t : Fin (k + 1) => ds' t.castSucc) = ds := by
            funext t
            dsimp only [ds']
            have hlt : t.castSucc.val < k + 1 := t.isLt
            simp only [hlt, ↓reduceDIte]
            rfl
          rw [hlast, hsub] at h0
          exact h0
        have hshift := w3ef_iterDeriv_top_shift_invariant hdeg_dv u
          (fun t : Fin k => dirs t.castSucc) z
        rw [w3ef_iterDeriv_translate] at hshift
        rw [hshift]
      · simp only [w3ef_iterDeriv]
        have hne : Fin.last k ≠ j.castSucc := fun e => Nat.ne_of_lt j.isLt (congrArg Fin.val e).symm
        simp only [hne, ↓reduceIte]
        have hdeg_d : w3ef_degLe k (deriv1 f (dirs (Fin.last k))) := by
          intro ds x
          let ds' : Fin (k + 2) → Fin n → Bool :=
            fun t => if h : t.val < k + 1 then ds ⟨t.val, h⟩ else dirs (Fin.last k)
          have h0 : w3ef_iterDeriv (k + 1) (deriv1 f (ds' (Fin.last (k + 1))))
              (fun t => ds' t.castSucc) x = false := hdeg ds' x
          have hlast : ds' (Fin.last (k + 1)) = dirs (Fin.last k) := by
            dsimp only [ds', Fin.last]
            have hnot : ¬ k + 1 < k + 1 := Nat.lt_irrefl _
            simp only [hnot, ↓reduceDIte]
          have hsub : (fun t : Fin (k + 1) => ds' t.castSucc) = ds := by
            funext t
            dsimp only [ds']
            have hlt : t.castSucc.val < k + 1 := t.isLt
            simp only [hlt, ↓reduceDIte]
            rfl
          rw [hlast, hsub] at h0
          exact h0
        have hcast : ∀ w : Fin n → Bool,
            (fun t : Fin k => if t.castSucc = j.castSucc then w else dirs t.castSucc) =
            (fun t : Fin k => if t = j then w else dirs t.castSucc) := by
          intro w; funext t
          by_cases ht : t = j
          · subst ht; simp
          · have hne' : t.castSucc ≠ j.castSucc := by
              intro e
              apply ht
              have hv : t.castSucc.val = j.castSucc.val := congrArg Fin.val e
              exact Fin.ext hv
            simp [ht, hne']
        rw [hcast (vecXor u v), hcast u, hcast v]
        exact kfj_iterDeriv_top_linear_at k hdeg_d j (fun t => dirs t.castSucc) u v z

/-- Zero argument annihilates a top-degree iterated derivative. -/
private theorem kfj_iterDeriv_top_zero_at {n k : Nat} {f : (Fin n → Bool) → Bool}
    (hdeg : w3ef_degLe k f) (idx : Fin k) (dirs : Fin k → Fin n → Bool) (z : Fin n → Bool) :
    w3ef_iterDeriv k f (fun t => if t = idx then vecZero else dirs t) z = false := by
  have h := kfj_iterDeriv_top_linear_at k hdeg idx dirs vecZero vecZero z
  rw [vecXor_zero_left] at h
  cases hx : w3ef_iterDeriv k f (fun t => if t = idx then vecZero else dirs t) z
  · rfl
  · rw [hx] at h; exact Bool.noConfusion h

/-- Expansion of a top-degree iterated derivative along a single coordinate vector `v` in the
    standard basis `{singleMask i}`. -/
private theorem kfj_iterDeriv_top_expand_vec {n k : Nat} {f : (Fin n → Bool) → Bool}
    (hdeg : w3ef_degLe k f) (idx : Fin k) (dirs : Fin k → Fin n → Bool)
    (v z : Fin n → Bool) :
    w3ef_iterDeriv k f (fun t => if t = idx then v else dirs t) z =
      finXor (fun i : Fin n =>
        v i && w3ef_iterDeriv k f (fun t => if t = idx then singleMask i else dirs t) z) := by
  -- Express `v` as prefix XOR of masked basis vectors up to index `m ≤ n`.
  let pref : (m : Nat) → m ≤ n → Fin n → Bool := fun m _ j =>
    if j.val < m then v j else false
  have hpref : ∀ (m : Nat) (hm : m ≤ n),
      w3ef_iterDeriv k f (fun t => if t = idx then pref m hm else dirs t) z =
      finXor (fun i : Fin m =>
        v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ &&
        w3ef_iterDeriv k f
          (fun t => if t = idx then singleMask ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ else dirs t) z) := by
    intro m
    induction m with
    | zero =>
        intro hm
        have h0 : pref 0 hm = vecZero := by funext j; simp [pref, vecZero, zeroVec]
        rw [h0]; exact kfj_iterDeriv_top_zero_at hdeg idx dirs z
    | succ m ih =>
        intro hm
        let idxM : Fin n := ⟨m, hm⟩
        have hsplit : pref (m + 1) hm =
            vecXor (pref m (by omega)) (if v idxM then singleMask idxM else vecZero) := by
          funext j
          unfold vecXor pref singleMask vecZero zeroVec
          by_cases hlt : j.val < m
          · have hlt1 : j.val < m + 1 := by omega
            have hne : j ≠ idxM := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e)
            cases v idxM <;> simp [hlt, hlt1, hne]
          · by_cases heq : j.val = m
            · have hjeq : j = idxM := Fin.ext heq
              subst hjeq
              have hlt1 : idxM.val < m + 1 := by omega
              have hnlt : ¬ idxM.val < m := by omega
              simp only [hlt1, hnlt, ↓reduceIte]
              cases v idxM <;> simp
            · have hnlt1 : ¬ j.val < m + 1 := by omega
              have hne : j ≠ idxM := fun e => heq (congrArg Fin.val e)
              cases v idxM <;> simp [hlt, hnlt1, hne]
        rw [hsplit, kfj_iterDeriv_top_linear_at k hdeg idx dirs]
        simp only [finXor]
        rw [ih (by omega)]
        congr 1
        have hlast_eq : (⟨(Fin.last m).val, Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin n) = idxM :=
          Fin.ext rfl
        rw [hlast_eq]
        cases hv : v idxM with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
            exact kfj_iterDeriv_top_zero_at hdeg idx dirs z
        | true =>
            simp only [↓reduceIte, Bool.true_and]
  have hfull : pref n (Nat.le_refl n) = v := by
    funext j; simp [pref, j.isLt]
  have hres := hpref n (Nat.le_refl n)
  rw [hfull] at hres
  exact hres

/-- Matrix congruence identity for top-degree quadratic slices:
    `Q_{F}(dirs) = A^T Q_f(A dirs) A` for `F = sek_scrambledFn f A b c d`. -/
theorem kfj_quadSlice_gl_congruence {n : Nat} (r : Nat)
    (f : (Fin n → Bool) → Bool) (hdeg : w3ef_degLe (r + 2) f)
    (A : Fin n → Fin n → Bool) (b c : Fin n → Bool) (d : Bool)
    (dirs : Fin r → Fin n → Bool) :
    kfj_quadSlice r (sek_scrambledFn f A b c d) dirs =
      matMulF2 (sek_matTranspose A)
        (matMulF2 (kfj_quadSlice r f (fun t => matVecF2 A (dirs t))) A) := by
  funext i j
  unfold kfj_quadSlice
  rw [sek_gl_iterDeriv_covariant_ge_2 r f A b c d _ vecZero,
      matVecF2_zero, vecXor_zero_left]
  have hshift := w3ef_iterDeriv_top_shift_invariant hdeg b
    (fun k => matVecF2 A (kfj_append2 dirs (singleMask i) (singleMask j) k)) vecZero
  rw [w3ef_iterDeriv_translate, vecXor_zero_left] at hshift
  rw [hshift]
  -- Rewrite the `(r + 2)`-tuple as `kfj_append2 (A dirs) (A e_i) (A e_j)`.
  have happ : (fun k : Fin (r + 2) => matVecF2 A (kfj_append2 dirs (singleMask i) (singleMask j) k)) =
      kfj_append2 (fun t => matVecF2 A (dirs t)) (matVecF2 A (singleMask i)) (matVecF2 A (singleMask j)) := by
    funext k; unfold kfj_append2
    split
    · rfl
    · split <;> rfl
  rw [happ]
  let idx0 : Fin (r + 2) := ⟨r, by omega⟩
  let idx1 : Fin (r + 2) := ⟨r + 1, by omega⟩
  have hrep0 : kfj_append2 (fun t => matVecF2 A (dirs t))
        (matVecF2 A (singleMask i)) (matVecF2 A (singleMask j)) =
      (fun t => if t = idx0 then matVecF2 A (singleMask i)
        else kfj_append2 (fun s => matVecF2 A (dirs s)) vecZero (matVecF2 A (singleMask j)) t) := by
    funext t; unfold kfj_append2
    by_cases ht : t = idx0
    · subst ht; simp [idx0]
    · have hne : t.val ≠ r := fun e => ht (Fin.ext e)
      simp [ht, hne]
  rw [hrep0, kfj_iterDeriv_top_expand_vec hdeg idx0]
  have hcolA : ∀ (col row : Fin n), matVecF2 A (singleMask col) row = A row col := by
    intro col row; unfold matVecF2 singleMask
    have hpt : (fun k : Fin n => A row k && decide (k = col)) =
        (fun k : Fin n => if k = col then A row col else false) := by
      funext k
      by_cases hk : k = col
      · subst hk; simp
      · simp [hk]
    rw [hpt, finXor_single]
  have hinner : ∀ a : Fin n,
      w3ef_iterDeriv (r + 2) f
        (fun t => if t = idx0 then singleMask a
          else kfj_append2 (fun s => matVecF2 A (dirs s)) vecZero (matVecF2 A (singleMask j)) t)
        vecZero =
      finXor (fun bIdx : Fin n =>
        A bIdx j &&
          w3ef_iterDeriv (r + 2) f
            (kfj_append2 (fun s => matVecF2 A (dirs s)) (singleMask a) (singleMask bIdx))
            vecZero) := by
    intro a
    have hrep1 : (fun t => if t = idx0 then singleMask a
          else kfj_append2 (fun s => matVecF2 A (dirs s)) vecZero (matVecF2 A (singleMask j)) t) =
        (fun t => if t = idx1 then matVecF2 A (singleMask j)
          else kfj_append2 (fun s => matVecF2 A (dirs s)) (singleMask a) vecZero t) := by
      funext t; unfold kfj_append2
      by_cases h1 : t = idx1
      · subst h1
        have hnotlt : ¬ r + 1 < r := by omega
        have hne_idx : idx1 ≠ idx0 := fun e => by
          have hv : r + 1 = r := congrArg Fin.val e
          omega
        have hne_r : r + 1 ≠ r := by omega
        simp only [hne_idx, ↓reduceIte]
        dsimp only [idx1]
        simp only [hnotlt, hne_r, ↓reduceDIte, ↓reduceIte]
      · by_cases h0 : t = idx0
        · subst h0
          have hnotlt : ¬ r < r := Nat.lt_irrefl r
          have hne_idx : idx0 ≠ idx1 := fun e => by
            have hv : r = r + 1 := congrArg Fin.val e
            omega
          simp only [hne_idx, ↓reduceIte]
          dsimp only [idx0]
          simp only [hnotlt, ↓reduceDIte, ↓reduceIte]
        · have hne0 : t.val ≠ r := fun e => h0 (Fin.ext e)
          have hne1 : t.val ≠ r + 1 := fun e => h1 (Fin.ext e)
          have hlt : t.val < r := by omega
          simp only [h0, h1, hlt, ↓reduceIte, ↓reduceDIte]
    rw [hrep1, kfj_iterDeriv_top_expand_vec hdeg idx1]
    apply finXor_congr; intro bIdx
    rw [hcolA j bIdx]
    congr 1; congr 1; funext t; unfold kfj_append2
    by_cases h1 : t = idx1
    · subst h1
      have hnotlt : ¬ r + 1 < r := by omega
      have hne_r : r + 1 ≠ r := by omega
      simp only [↓reduceIte]
      dsimp only [idx1]
      simp only [hnotlt, hne_r, ↓reduceDIte, ↓reduceIte]
    · have hne1 : t.val ≠ r + 1 := fun e => h1 (Fin.ext e)
      by_cases hlt : t.val < r
      · simp only [h1, hlt, ↓reduceIte, ↓reduceDIte]
      · have heq : t.val = r := by omega
        simp only [h1, heq, ↓reduceIte]
  unfold matMulF2 sek_matTranspose
  apply finXor_congr; intro a
  rw [hcolA i a, hinner a]
  congr 1
  apply finXor_congr; intro bIdx
  rw [Bool.and_comm]

/-- **Coordinate-Free `GL(n, F_2)` Covariance of the Quadratic Derivative Span `Q_F`**:
    For `deg(f) ≤ r + 2` and `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d`,
    `Q ∈ Q_F ↔ A^{-T} Q A^{-1} ∈ Q_f` (completely independent of `b, c, d`). -/
theorem kfj_quadDerivSpan_gl_covariant {n : Nat} (r : Nat)
    (f : (Fin n → Bool) → Bool) (hdeg : w3ef_degLe (r + 2) f)
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin n → Bool) (d : Bool)
    (Q : Fin n → Fin n → Bool) :
    kfj_inQuadDerivSpan r (sek_scrambledFn f A b c d) Q ↔
      kfj_inQuadDerivSpan r f (matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv)) := by
  have hAA : matMulF2 A Ainv = matIdF2 n := kfj_matMul_eq_id_of_matVec A Ainv hRight
  have hAAinv : matMulF2 Ainv A = matIdF2 n := kfj_matMul_eq_id_of_matVec Ainv A hLeft
  have hAT : matMulF2 (sek_matTranspose Ainv) (sek_matTranspose A) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hAA, kfj_matTranspose_id]
  have hATinv : matMulF2 (sek_matTranspose A) (sek_matTranspose Ainv) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hAAinv, kfj_matTranspose_id]
  constructor
  · intro hQ
    induction hQ with
    | zero =>
        rw [kfj_matMul_zero_left, kfj_matMul_zero_right]
        exact kfj_MatSpan.zero
    | gen hgen =>
        obtain ⟨dirs, rfl⟩ := hgen
        rw [kfj_quadSlice_gl_congruence r f hdeg A b c d dirs]
        rw [kfj_matMul_assoc (sek_matTranspose A) _ Ainv,
            ← kfj_matMul_assoc (sek_matTranspose Ainv) (sek_matTranspose A),
            hAT, kfj_matMul_id_left, kfj_matMul_assoc _ A Ainv, hAA, kfj_matMul_id_right]
        exact kfj_MatSpan.gen ⟨fun t => matVecF2 A (dirs t), rfl⟩
    | xor _ _ ih1 ih2 =>
        rw [kfj_matMul_xor_left, kfj_matMul_xor_right]
        exact kfj_MatSpan.xor ih1 ih2
  · intro hQf
    have hconj_back : ∀ Q0,
        kfj_inQuadDerivSpan r f Q0 →
        kfj_inQuadDerivSpan r (sek_scrambledFn f A b c d)
          (matMulF2 (sek_matTranspose A) (matMulF2 Q0 A)) := by
      intro Q0 hQ0
      induction hQ0 with
      | zero =>
          rw [kfj_matMul_zero_left, kfj_matMul_zero_right]
          exact kfj_MatSpan.zero
      | gen hgen =>
          obtain ⟨dirs, rfl⟩ := hgen
          let dirs' : Fin r → Fin n → Bool := fun t => matVecF2 Ainv (dirs t)
          have hslice := kfj_quadSlice_gl_congruence r f hdeg A b c d dirs'
          have hdirs : (fun t => matVecF2 A (dirs' t)) = dirs := by
            funext t; exact hRight (dirs t)
          rw [hdirs] at hslice
          rw [← hslice]
          exact kfj_MatSpan.gen ⟨dirs', rfl⟩
      | xor _ _ ih1 ih2 =>
          rw [kfj_matMul_xor_left, kfj_matMul_xor_right]
          exact kfj_MatSpan.xor ih1 ih2
    have h1 := hconj_back _ hQf
    rw [kfj_matMul_assoc (sek_matTranspose Ainv) _ A,
        ← kfj_matMul_assoc (sek_matTranspose A) (sek_matTranspose Ainv),
        hATinv, kfj_matMul_id_left, kfj_matMul_assoc Q Ainv A, hAAinv, kfj_matMul_id_right] at h1
    exact h1

/-- Linear Lie stabilizer of a subspace `P` of bilinear forms:
    `B ∈ stab(P) ↔ ∀ Q ∈ P, B^T Q ⊕ Q B ∈ P`. -/
def kfj_inStabLie {n : Nat} (P : (Fin n → Fin n → Bool) → Prop)
    (B : Fin n → Fin n → Bool) : Prop :=
  ∀ Q : Fin n → Fin n → Bool, P Q → P (kfj_quadLieAct B Q)

/-- Conjugation law for `kfj_quadLieAct`:
    `A^{-T} Δ_B(Q) A^{-1} = Δ_{A B A^{-1}}(A^{-T} Q A^{-1})`. -/
theorem kfj_quadLieAct_conjugate {n : Nat}
    (A Ainv B Q : Fin n → Fin n → Bool)
    (hLeft : matMulF2 Ainv A = matIdF2 n)
    (_hRight : matMulF2 A Ainv = matIdF2 n) :
    matMulF2 (sek_matTranspose Ainv) (matMulF2 (kfj_quadLieAct B Q) Ainv) =
      kfj_quadLieAct (matMulF2 A (matMulF2 B Ainv))
        (matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv)) := by
  have hAT : matMulF2 (sek_matTranspose A) (sek_matTranspose Ainv) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hLeft, kfj_matTranspose_id]
  unfold kfj_quadLieAct
  rw [kfj_matMul_xor_left, kfj_matMul_xor_right]
  congr 1
  · rw [kfj_matTranspose_mul, kfj_matTranspose_mul]
    rw [kfj_matMul_assoc (sek_matTranspose Ainv) (sek_matTranspose B) (sek_matTranspose A),
        kfj_matMul_assoc (sek_matTranspose Ainv) (matMulF2 (sek_matTranspose B) (sek_matTranspose A)),
        kfj_matMul_assoc (sek_matTranspose B) (sek_matTranspose A),
        ← kfj_matMul_assoc (sek_matTranspose A) (sek_matTranspose Ainv),
        hAT, kfj_matMul_id_left, kfj_matMul_assoc (sek_matTranspose B) Q Ainv]
  · rw [kfj_matMul_assoc (sek_matTranspose Ainv) (matMulF2 Q Ainv),
        kfj_matMul_assoc Q Ainv (matMulF2 A (matMulF2 B Ainv)),
        ← kfj_matMul_assoc Ainv A (matMulF2 B Ainv),
        hLeft, kfj_matMul_id_left, ← kfj_matMul_assoc Q B Ainv]

/-- **`GL(n, F_2)` Conjugation Covariance of the Lie Stabilizer (`kfj_stabLie_gl_conjugate`)**:
    For any bilinear-form subspace `P` and its congruent image `P_A(Q) := P(A^{-T} Q A^{-1})`,
    `B ∈ stab(P_A) ↔ A B A^{-1} ∈ stab(P)`. -/
theorem kfj_stabLie_gl_conjugate {n : Nat}
    (P : (Fin n → Fin n → Bool) → Prop)
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : matMulF2 Ainv A = matIdF2 n)
    (hRight : matMulF2 A Ainv = matIdF2 n)
    (B : Fin n → Fin n → Bool) :
    kfj_inStabLie (fun Q => P (matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv))) B ↔
      kfj_inStabLie P (matMulF2 A (matMulF2 B Ainv)) := by
  have hAT : matMulF2 (sek_matTranspose Ainv) (sek_matTranspose A) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hRight, kfj_matTranspose_id]
  constructor
  · intro hB Q0 hQ0
    let Q := matMulF2 (sek_matTranspose A) (matMulF2 Q0 A)
    have hQ : matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv) = Q0 := by
      dsimp only [Q]
      rw [kfj_matMul_assoc (sek_matTranspose A) (matMulF2 Q0 A) Ainv,
          ← kfj_matMul_assoc (sek_matTranspose Ainv) (sek_matTranspose A),
          hAT, kfj_matMul_id_left, kfj_matMul_assoc Q0 A Ainv, hRight, kfj_matMul_id_right]
    have h1 := hB Q (by dsimp only; rw [hQ]; exact hQ0)
    dsimp only at h1
    rw [kfj_quadLieAct_conjugate A Ainv B Q hLeft hRight, hQ] at h1
    exact h1
  · intro hB Q hQ
    rw [kfj_quadLieAct_conjugate A Ainv B Q hLeft hRight]
    exact hB _ hQ

/-- Direct corollary: `B ∈ stab(Q_F) ↔ A B A^{-1} ∈ stab(Q_f)` for any affine-scrambled and
    affine-modulated function `F(z) = f(A z ⊕ b) ⊕ <c, z> ⊕ d` of degree `≤ r + 2`. -/
theorem kfj_quadDerivSpan_stabLie_gl_conjugate {n : Nat} (r : Nat)
    (f : (Fin n → Bool) → Bool) (hdeg : w3ef_degLe (r + 2) f)
    (A Ainv : Fin n → Fin n → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin n → Bool) (d : Bool)
    (B : Fin n → Fin n → Bool) :
    kfj_inStabLie (kfj_inQuadDerivSpan r (sek_scrambledFn f A b c d)) B ↔
      kfj_inStabLie (kfj_inQuadDerivSpan r f) (matMulF2 A (matMulF2 B Ainv)) := by
  have heq : kfj_inQuadDerivSpan r (sek_scrambledFn f A b c d) =
      fun Q => kfj_inQuadDerivSpan r f (matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv)) := by
    funext Q
    exact propext (kfj_quadDerivSpan_gl_covariant r f hdeg A Ainv hLeft hRight b c d Q)
  rw [heq]
  exact kfj_stabLie_gl_conjugate (kfj_inQuadDerivSpan r f) A Ainv
    (kfj_matMul_eq_id_of_matVec Ainv A hLeft) (kfj_matMul_eq_id_of_matVec A Ainv hRight) B

/-- Additivity of `kfj_quadLieAct` in the operator `B`. -/
theorem kfj_quadLieAct_xor_left {n : Nat} (B1 B2 Q : Fin n → Fin n → Bool) :
    kfj_quadLieAct (kfj_matXor B1 B2) Q =
      kfj_matXor (kfj_quadLieAct B1 Q) (kfj_quadLieAct B2 Q) := by
  funext i j
  unfold kfj_quadLieAct
  rw [kfj_matTranspose_xor, kfj_matMul_xor_left, kfj_matMul_xor_right]
  unfold kfj_matXor
  cases matMulF2 (sek_matTranspose B1) Q i j <;>
  cases matMulF2 (sek_matTranspose B2) Q i j <;>
  cases matMulF2 Q B1 i j <;>
  cases matMulF2 Q B2 i j <;> rfl

/-- Additivity of `kfj_quadLieAct` in the bilinear form `Q`. -/
theorem kfj_quadLieAct_xor_right {n : Nat} (B Q1 Q2 : Fin n → Fin n → Bool) :
    kfj_quadLieAct B (kfj_matXor Q1 Q2) =
      kfj_matXor (kfj_quadLieAct B Q1) (kfj_quadLieAct B Q2) := by
  funext i j
  unfold kfj_quadLieAct
  rw [kfj_matMul_xor_right, kfj_matMul_xor_left]
  unfold kfj_matXor
  cases matMulF2 (sek_matTranspose B) Q1 i j <;>
  cases matMulF2 (sek_matTranspose B) Q2 i j <;>
  cases matMulF2 Q1 B i j <;>
  cases matMulF2 Q2 B i j <;> rfl

/-- Exact matrix Lie-bracket representation identity in characteristic 2:
    `Δ_{[B1, B2]}(Q) = Δ_{B2}(Δ_{B1}(Q)) ⊕ Δ_{B1}(Δ_{B2}(Q))`. -/
theorem kfj_quadLieAct_bracket {n : Nat} (B1 B2 Q : Fin n → Fin n → Bool) :
    kfj_quadLieAct (kfj_matBracket B1 B2) Q =
      kfj_matXor (kfj_quadLieAct B2 (kfj_quadLieAct B1 Q))
                 (kfj_quadLieAct B1 (kfj_quadLieAct B2 Q)) := by
  funext i j
  unfold kfj_quadLieAct kfj_matBracket
  rw [kfj_matTranspose_xor, kfj_matTranspose_mul, kfj_matTranspose_mul,
      kfj_matMul_xor_left, kfj_matMul_xor_right,
      kfj_matMul_xor_right, kfj_matMul_xor_left,
      kfj_matMul_xor_right, kfj_matMul_xor_left]
  rw [kfj_matMul_assoc (sek_matTranspose B2) (sek_matTranspose B1) Q,
      kfj_matMul_assoc (sek_matTranspose B1) (sek_matTranspose B2) Q,
      kfj_matMul_assoc Q B1 B2, kfj_matMul_assoc Q B2 B1,
      kfj_matMul_assoc (sek_matTranspose B2) Q B1,
      kfj_matMul_assoc (sek_matTranspose B1) Q B2]
  unfold kfj_matXor
  cases matMulF2 (sek_matTranspose B2) (matMulF2 (sek_matTranspose B1) Q) i j <;>
  cases matMulF2 (sek_matTranspose B1) (matMulF2 (sek_matTranspose B2) Q) i j <;>
  cases matMulF2 (sek_matTranspose B2) (matMulF2 Q B1) i j <;>
  cases matMulF2 (sek_matTranspose B1) (matMulF2 Q B2) i j <;>
  cases matMulF2 Q (matMulF2 B1 B2) i j <;>
  cases matMulF2 Q (matMulF2 B2 B1) i j <;> rfl

/-- Exact characteristic-2 Frobenius squaring identity:
    `Δ_B(Δ_B(Q)) = Δ_{B^2}(Q)` (the cross terms `B^T Q B ⊕ B^T Q B` cancel identically). -/
theorem kfj_quadLieAct_sq {n : Nat} (B Q : Fin n → Fin n → Bool) :
    kfj_quadLieAct B (kfj_quadLieAct B Q) = kfj_quadLieAct (matMulF2 B B) Q := by
  funext i j
  unfold kfj_quadLieAct
  rw [kfj_matTranspose_mul, kfj_matMul_xor_right, kfj_matMul_xor_left,
      kfj_matMul_assoc (sek_matTranspose B) (sek_matTranspose B) Q,
      kfj_matMul_assoc (sek_matTranspose B) Q B,
      kfj_matMul_assoc Q B B]
  unfold kfj_matXor
  cases matMulF2 (sek_matTranspose B) (matMulF2 (sek_matTranspose B) Q) i j <;>
  cases matMulF2 (sek_matTranspose B) (matMulF2 Q B) i j <;>
  cases matMulF2 Q (matMulF2 B B) i j <;> rfl

/-- Identity matrix acts trivially: `Δ_I(Q) = Q ⊕ Q = 0`. -/
theorem kfj_quadLieAct_id {n : Nat} (Q : Fin n → Fin n → Bool) :
    kfj_quadLieAct (matIdF2 n) Q = kfj_matZero n n := by
  unfold kfj_quadLieAct
  rw [kfj_matTranspose_id, kfj_matMul_id_left, kfj_matMul_id_right, kfj_matXor_self]

/-- `stab(P)` is closed under XOR addition whenever `P` is XOR-closed. -/
theorem kfj_stabLie_add_closed {n : Nat} {P : (Fin n → Fin n → Bool) → Prop}
    (hXor : ∀ X Y, P X → P Y → P (kfj_matXor X Y))
    {B1 B2 : Fin n → Fin n → Bool}
    (h1 : kfj_inStabLie P B1) (h2 : kfj_inStabLie P B2) :
    kfj_inStabLie P (kfj_matXor B1 B2) := by
  intro Q hQ
  rw [kfj_quadLieAct_xor_left]
  exact hXor _ _ (h1 Q hQ) (h2 Q hQ)

/-- **Lie Bracket Closure (`kfj_stabLie_bracket_closed`)**:
    For every XOR-closed bilinear-form subspace `P`, `B1, B2 ∈ stab(P) → [B1, B2] ∈ stab(P)`. -/
theorem kfj_stabLie_bracket_closed {n : Nat} {P : (Fin n → Fin n → Bool) → Prop}
    (hXor : ∀ X Y, P X → P Y → P (kfj_matXor X Y))
    {B1 B2 : Fin n → Fin n → Bool}
    (h1 : kfj_inStabLie P B1) (h2 : kfj_inStabLie P B2) :
    kfj_inStabLie P (kfj_matBracket B1 B2) := by
  intro Q hQ
  rw [kfj_quadLieAct_bracket]
  exact hXor _ _ (h2 _ (h1 Q hQ)) (h1 _ (h2 Q hQ))

/-- **Restricted [2]-Lie Algebra Squaring Closure (`kfj_stabLie_sq_closed`)**:
    For every bilinear-form subspace `P`, `B ∈ stab(P) → B^2 ∈ stab(P)` unconditionally,
    proving that `stab(P)` is a characteristic-2 restricted `[2]`-Lie algebra. -/
theorem kfj_stabLie_sq_closed {n : Nat} {P : (Fin n → Fin n → Bool) → Prop}
    {B : Fin n → Fin n → Bool} (hB : kfj_inStabLie P B) :
    kfj_inStabLie P (matMulF2 B B) := by
  intro Q hQ
  rw [← kfj_quadLieAct_sq]
  exact hB _ (hB Q hQ)

/-- `F_4`-even projection operator `Π_even(M, Q) := Q ⊕ Δ_M(Q)`. -/
def kfj_f4EvenProj {n : Nat} (M Q : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  kfj_matXor Q (kfj_quadLieAct M Q)

/-- **Idempotence of the `F_4`-Even Projection (`kfj_f4_even_projection_idempotent`)**:
    Whenever `M` satisfies the `F_4` minimal polynomial `M^2 ⊕ M ⊕ I = 0`,
    1. `Δ_M(Δ_M(Q)) = Δ_M(Q)`,
    2. `Π_even(M, Π_even(M, Q)) = Π_even(M, Q)`, and
    3. `Δ_M(Π_even(M, Q)) = 0` (the image lies strictly in `ker(Δ_M)`). -/
theorem kfj_f4_even_projection_idempotent {n : Nat}
    (M : Fin n → Fin n → Bool)
    (hF4 : kfj_matXor (kfj_matXor (matMulF2 M M) M) (matIdF2 n) = kfj_matZero n n)
    (Q : Fin n → Fin n → Bool) :
    kfj_quadLieAct M (kfj_quadLieAct M Q) = kfj_quadLieAct M Q ∧
    kfj_f4EvenProj M (kfj_f4EvenProj M Q) = kfj_f4EvenProj M Q ∧
    kfj_quadLieAct M (kfj_f4EvenProj M Q) = kfj_matZero n n := by
  have hM2 : matMulF2 M M = kfj_matXor M (matIdF2 n) := by
    funext i j
    have h0 := congrFun (congrFun hF4 i) j
    unfold kfj_matXor kfj_matZero at h0
    unfold kfj_matXor
    cases h1 : matMulF2 M M i j <;> cases h2 : M i j <;> cases h3 : matIdF2 n i j <;> simp_all
  have hidem : kfj_quadLieAct M (kfj_quadLieAct M Q) = kfj_quadLieAct M Q := by
    rw [kfj_quadLieAct_sq, hM2, kfj_quadLieAct_xor_left, kfj_quadLieAct_id, kfj_matXor_zero_right]
  refine ⟨hidem, ?_, ?_⟩
  · unfold kfj_f4EvenProj
    rw [kfj_quadLieAct_xor_right, hidem, kfj_matXor_self, kfj_matXor_zero_right]
  · unfold kfj_f4EvenProj
    rw [kfj_quadLieAct_xor_right, hidem, kfj_matXor_self]

/-- Exact `GL(n, F_2)` covariance of the `F_4`-even projected quadratic span
    `Q_F^even = { Π_even(A^{-1} M A, Q) : Q ∈ Q_F }`. -/
theorem kfj_f4_even_quadSpan_gl_covariant {n : Nat}
    (P : (Fin n → Fin n → Bool) → Prop)
    (M A Ainv : Fin n → Fin n → Bool)
    (hLeft : matMulF2 Ainv A = matIdF2 n)
    (hRight : matMulF2 A Ainv = matIdF2 n)
    (Q : Fin n → Fin n → Bool) :
    let MA := matMulF2 Ainv (matMulF2 M A)
    let PA := fun X => P (matMulF2 (sek_matTranspose Ainv) (matMulF2 X Ainv))
    (∃ X, PA X ∧ Q = kfj_f4EvenProj MA X) ↔
      (∃ X0, P X0 ∧ matMulF2 (sek_matTranspose Ainv) (matMulF2 Q Ainv) = kfj_f4EvenProj M X0) := by
  intro MA PA
  have hAT : matMulF2 (sek_matTranspose Ainv) (sek_matTranspose A) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hRight, kfj_matTranspose_id]
  have hATinv : matMulF2 (sek_matTranspose A) (sek_matTranspose Ainv) = matIdF2 n := by
    rw [← kfj_matTranspose_mul, hLeft, kfj_matTranspose_id]
  have hconjM : matMulF2 A (matMulF2 MA Ainv) = M := by
    dsimp only [MA]
    rw [kfj_matMul_assoc Ainv (matMulF2 M A) Ainv,
        ← kfj_matMul_assoc A Ainv, hRight, kfj_matMul_id_left,
        kfj_matMul_assoc M A Ainv, hRight, kfj_matMul_id_right]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨matMulF2 (sek_matTranspose Ainv) (matMulF2 X Ainv), hX, ?_⟩
    unfold kfj_f4EvenProj
    rw [kfj_matMul_xor_left, kfj_matMul_xor_right,
        kfj_quadLieAct_conjugate A Ainv MA X hLeft hRight, hconjM]
  · rintro ⟨X0, hX0, hQ⟩
    let X := matMulF2 (sek_matTranspose A) (matMulF2 X0 A)
    have hX : matMulF2 (sek_matTranspose Ainv) (matMulF2 X Ainv) = X0 := by
      dsimp only [X]
      rw [kfj_matMul_assoc (sek_matTranspose A) (matMulF2 X0 A) Ainv,
          ← kfj_matMul_assoc (sek_matTranspose Ainv) (sek_matTranspose A),
          hAT, kfj_matMul_id_left, kfj_matMul_assoc X0 A Ainv, hRight, kfj_matMul_id_right]
    refine ⟨X, by dsimp only [PA]; rw [hX]; exact hX0, ?_⟩
    have hproj : matMulF2 (sek_matTranspose Ainv) (matMulF2 (kfj_f4EvenProj MA X) Ainv) =
        kfj_f4EvenProj M X0 := by
      unfold kfj_f4EvenProj
      rw [kfj_matMul_xor_left, kfj_matMul_xor_right,
          kfj_quadLieAct_conjugate A Ainv MA X hLeft hRight, hconjM, hX]
    have heq := hQ.trans hproj.symm
    have hback := congrArg (fun Z => matMulF2 (sek_matTranspose A) (matMulF2 Z A)) heq
    rw [kfj_matMul_assoc (sek_matTranspose Ainv) (matMulF2 Q Ainv) A,
        ← kfj_matMul_assoc (sek_matTranspose A) (sek_matTranspose Ainv),
        hATinv, kfj_matMul_id_left, kfj_matMul_assoc Q Ainv A, hLeft, kfj_matMul_id_right,
        kfj_matMul_assoc (sek_matTranspose Ainv) (matMulF2 (kfj_f4EvenProj MA X) Ainv) A,
        ← kfj_matMul_assoc (sek_matTranspose A) (sek_matTranspose Ainv),
        hATinv, kfj_matMul_id_left,
        kfj_matMul_assoc (kfj_f4EvenProj MA X) Ainv A, hLeft, kfj_matMul_id_right] at hback
    exact hback

/-! ### Section 3: Trace-Bilinear Multiplier Cancellation & `F_4`-Shift Eigenspace Separation -/

/-- Monomial trace-bilinear form `Q_γ(x, y) = τ(γ · (x · σ(y) + σ(x) · y))` over an abstract
    characteristic-2 commutative ring `E` with Frobenius endomorphism `σ` and trace `τ`. -/
def kfj_traceBilin {E : Type} (add mul : E → E → E) (σ : E → E) (τ : E → Bool)
    (γ x y : E) : Bool :=
  τ (mul γ (add (mul x (σ y)) (mul (σ x) y)))

/-- **Trace-Bilinear Multiplier Cancellation Theorem (`kfj_trace_bilinear_multiplier_cancellation`)**:
    In any characteristic-2 commutative ring `E` with ring endomorphism `σ : E → E` and
    `F_2`-linear trace `τ : E → Bool`, multiplication by ANY field scalar `β ∈ E` satisfies
    `Q_γ(β x, y) ⊕ Q_γ(x, β y) = Q_{γ · (β + σ(β))}(x, y)`.
    Consequently, every pure cyclotomic trace family `{ Q_γ : γ ∈ E }` is stabilized by the
    entire field multiplication algebra `{ M_β : β ∈ E }`. -/
theorem kfj_trace_bilinear_multiplier_cancellation {E : Type}
    (add mul : E → E → E) (σ : E → E) (τ : E → Bool)
    (h_add_comm : ∀ a b, add a b = add b a)
    (h_add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h_mul_comm : ∀ a b, mul a b = mul b a)
    (h_mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h_left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (h_right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (h_sigma_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (h_tau_add : ∀ a b, τ (add a b) = xor (τ a) (τ b))
    (γ β x y : E) :
    xor (kfj_traceBilin add mul σ τ γ (mul β x) y)
        (kfj_traceBilin add mul σ τ γ x (mul β y)) =
      kfj_traceBilin add mul σ τ (mul γ (add β (σ β))) x y := by
  unfold kfj_traceBilin
  rw [← h_tau_add, ← h_left_distrib, h_sigma_mul β x, h_sigma_mul β y]
  congr 1
  rw [h_mul_assoc γ (add β (σ β))]
  congr 1
  -- Show `(β x σ(y) + σ(β) σ(x) y) + (x σ(β) σ(y) + σ(x) β y) = (β + σ(β)) (x σ(y) + σ(x) y)`.
  have t1 : mul (mul β x) (σ y) = mul β (mul x (σ y)) := h_mul_assoc β x (σ y)
  have t2 : mul (mul (σ β) (σ x)) y = mul (σ β) (mul (σ x) y) := h_mul_assoc (σ β) (σ x) y
  have t3 : mul x (mul (σ β) (σ y)) = mul (σ β) (mul x (σ y)) := by
    rw [← h_mul_assoc x (σ β) (σ y), h_mul_comm x (σ β), h_mul_assoc (σ β) x (σ y)]
  have t4 : mul (σ x) (mul β y) = mul β (mul (σ x) y) := by
    rw [← h_mul_assoc (σ x) β y, h_mul_comm (σ x) β, h_mul_assoc β (σ x) y]
  rw [t1, t2, t3, t4]
  let A := mul β (mul x (σ y))
  let B := mul (σ β) (mul (σ x) y)
  let C := mul (σ β) (mul x (σ y))
  let D := mul β (mul (σ x) y)
  change add (add A B) (add C D) = mul (add β (σ β)) (add (mul x (σ y)) (mul (σ x) y))
  rw [h_left_distrib, h_right_distrib, h_right_distrib]
  change add (add A B) (add C D) = add (add A C) (add D B)
  rw [h_add_assoc A B (add C D), ← h_add_assoc B C D, h_add_comm B C,
      h_add_assoc C B D, h_add_comm B D, ← h_add_assoc A C (add D B)]

/-- Even-shift `F_4` eigenspace theorem: whenever `σ(ω) = ω` (even Frobenius shift `r = 2j`),
    `Q_γ(ω x, y) ⊕ Q_γ(x, ω y) = false`, so `Π_even(ω, Q_γ) = Q_γ`. -/
theorem kfj_trace_bilinear_even_shift_fixed {E : Type}
    (zero : E) (add mul : E → E → E) (σ : E → E) (τ : E → Bool)
    (h_add_comm : ∀ a b, add a b = add b a)
    (h_add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h_add_self : ∀ a, add a a = zero)
    (h_mul_comm : ∀ a b, mul a b = mul b a)
    (h_mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h_mul_zero : ∀ a, mul a zero = zero)
    (h_zero_mul : ∀ a, mul zero a = zero)
    (h_left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (h_right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (h_sigma_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (h_tau_add : ∀ a b, τ (add a b) = xor (τ a) (τ b))
    (h_tau_zero : τ zero = false)
    (ω γ x y : E) (hEven : σ ω = ω) :
    xor (kfj_traceBilin add mul σ τ γ (mul ω x) y)
        (kfj_traceBilin add mul σ τ γ x (mul ω y)) = false := by
  rw [kfj_trace_bilinear_multiplier_cancellation add mul σ τ
        h_add_comm h_add_assoc h_mul_comm h_mul_assoc h_left_distrib h_right_distrib
        h_sigma_mul h_tau_add γ ω x y]
  rw [hEven, h_add_self ω, h_mul_zero γ]
  unfold kfj_traceBilin
  rw [h_zero_mul, h_tau_zero]

/-- Odd-shift `F_4` eigenspace theorem: whenever `ω + σ(ω) = 1` (odd Frobenius shift `r = 2j + 1`),
    `Q_γ(ω x, y) ⊕ Q_γ(x, ω y) = Q_γ(x, y)`, so `Π_even(ω, Q_γ) = Q_γ ⊕ Q_γ = false`. -/
theorem kfj_trace_bilinear_odd_shift_annihilated {E : Type}
    (one : E) (add mul : E → E → E) (σ : E → E) (τ : E → Bool)
    (h_add_comm : ∀ a b, add a b = add b a)
    (h_add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (h_mul_comm : ∀ a b, mul a b = mul b a)
    (h_mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h_mul_one : ∀ a, mul a one = a)
    (h_left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (h_right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (h_sigma_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (h_tau_add : ∀ a b, τ (add a b) = xor (τ a) (τ b))
    (ω γ x y : E) (hOdd : add ω (σ ω) = one) :
    xor (kfj_traceBilin add mul σ τ γ x y)
        (xor (kfj_traceBilin add mul σ τ γ (mul ω x) y)
             (kfj_traceBilin add mul σ τ γ x (mul ω y))) = false := by
  rw [kfj_trace_bilinear_multiplier_cancellation add mul σ τ
        h_add_comm h_add_assoc h_mul_comm h_mul_assoc h_left_distrib h_right_distrib
        h_sigma_mul h_tau_add γ ω x y]
  rw [hOdd, h_mul_one γ]
  cases kfj_traceBilin add mul σ τ γ x y <;> rfl

/-- Characteristic-2 commutative ring `E` with a ring endomorphism `σ` (the Frobenius power
    `x ↦ x^(2^r)` in the intended models) and an `F_2`-linear functional `τ` (the absolute
    trace). Bundles the hypotheses of the three trace-bilinear theorems above. -/
structure KfjChar2FrobRing (E : Type) where
  zero : E
  one : E
  add : E → E → E
  mul : E → E → E
  σ : E → E
  τ : E → Bool
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  sigma_add : ∀ a b, σ (add a b) = add (σ a) (σ b)
  sigma_mul : ∀ a b, σ (mul a b) = mul (σ a) (σ b)
  sigma_one : σ one = one
  tau_add : ∀ a b, τ (add a b) = xor (τ a) (τ b)
  tau_zero : τ zero = false

/-- Bundled form of `kfj_trace_bilinear_multiplier_cancellation`. -/
theorem kfj_ring_trace_bilinear_multiplier_cancellation {E : Type}
    (R : KfjChar2FrobRing E) (γ β x y : E) :
    xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul β x) y)
        (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul β y)) =
      kfj_traceBilin R.add R.mul R.σ R.τ (R.mul γ (R.add β (R.σ β))) x y :=
  kfj_trace_bilinear_multiplier_cancellation R.add R.mul R.σ R.τ R.add_comm R.add_assoc
    R.mul_comm R.mul_assoc R.left_distrib R.right_distrib R.sigma_mul R.tau_add γ β x y

/-- Bundled form of `kfj_trace_bilinear_even_shift_fixed`. -/
theorem kfj_ring_trace_bilinear_even_shift_fixed {E : Type}
    (R : KfjChar2FrobRing E) (ω γ x y : E) (hEven : R.σ ω = ω) :
    xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul ω x) y)
        (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul ω y)) = false :=
  kfj_trace_bilinear_even_shift_fixed R.zero R.add R.mul R.σ R.τ R.add_comm R.add_assoc
    R.add_self R.mul_comm R.mul_assoc R.mul_zero R.zero_mul R.left_distrib R.right_distrib
    R.sigma_mul R.tau_add R.tau_zero ω γ x y hEven

/-- Bundled form of `kfj_trace_bilinear_odd_shift_annihilated`. -/
theorem kfj_ring_trace_bilinear_odd_shift_annihilated {E : Type}
    (R : KfjChar2FrobRing E) (ω γ x y : E) (hOdd : R.add ω (R.σ ω) = R.one) :
    xor (kfj_traceBilin R.add R.mul R.σ R.τ γ x y)
        (xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul ω x) y)
             (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul ω y))) = false :=
  kfj_trace_bilinear_odd_shift_annihilated R.one R.add R.mul R.σ R.τ R.add_comm R.add_assoc
    R.mul_comm R.mul_assoc R.mul_one R.left_distrib R.right_distrib R.sigma_mul R.tau_add
    ω γ x y hOdd

/-! #### Concrete model: `F_16 = F_2[t]/(t^4 + t + 1)` with Frobenius power `x ↦ x^(2^r)` -/

/-- Squaring in `F_16`. -/
def kfj_gf16Sq (x : Fin 16) : Fin 16 := sek_gf16_mul x x

/-- Frobenius power `x ↦ x^(2^r)` on `F_16`, computed as `r` iterated squarings. -/
def kfj_gf16Frob : Nat → Fin 16 → Fin 16
  | 0, x => x
  | r + 1, x => kfj_gf16Frob r (kfj_gf16Sq x)

theorem kfj_gf16Sq_mul (a b : Fin 16) :
    kfj_gf16Sq (sek_gf16_mul a b) = sek_gf16_mul (kfj_gf16Sq a) (kfj_gf16Sq b) := by
  revert a b; decide +kernel

theorem kfj_gf16Sq_add (a b : Fin 16) :
    kfj_gf16Sq (sek_xor16 a b) = sek_xor16 (kfj_gf16Sq a) (kfj_gf16Sq b) := by
  revert a b; decide +kernel

theorem kfj_gf16Frob_mul (r : Nat) (a b : Fin 16) :
    kfj_gf16Frob r (sek_gf16_mul a b) = sek_gf16_mul (kfj_gf16Frob r a) (kfj_gf16Frob r b) := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih => simp only [kfj_gf16Frob]; rw [kfj_gf16Sq_mul, ih]

theorem kfj_gf16Frob_add (r : Nat) (a b : Fin 16) :
    kfj_gf16Frob r (sek_xor16 a b) = sek_xor16 (kfj_gf16Frob r a) (kfj_gf16Frob r b) := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih => simp only [kfj_gf16Frob]; rw [kfj_gf16Sq_add, ih]

theorem kfj_gf16Frob_one (r : Nat) : kfj_gf16Frob r 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih

/-- `kfj_gf16Frob (2 j)` fixes every element of `F_4 = { x : x^4 = x }`. -/
theorem kfj_gf16Frob_even_fix (j : Nat) (x : Fin 16) (hx : kfj_gf16Sq (kfj_gf16Sq x) = x) :
    kfj_gf16Frob (2 * j) x = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show kfj_gf16Frob (2 * j) (kfj_gf16Sq (kfj_gf16Sq x)) = x
    rw [hx, ih]

/-- `F_16` with Frobenius power `σ = (x ↦ x^(2^r))` and absolute trace `τ = Tr_{F_16/F_2}`. -/
def kfj_gf16FrobRing (r : Nat) : KfjChar2FrobRing (Fin 16) where
  zero := 0
  one := 1
  add := sek_xor16
  mul := sek_gf16_mul
  σ := kfj_gf16Frob r
  τ := sek_gf16_trace
  add_comm := by decide +kernel
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_self := by decide +kernel
  mul_comm := by decide +kernel
  mul_assoc := by decide +kernel
  mul_one := by decide +kernel
  mul_zero := by decide +kernel
  zero_mul := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  sigma_add := kfj_gf16Frob_add r
  sigma_mul := kfj_gf16Frob_mul r
  sigma_one := kfj_gf16Frob_one r
  tau_add := by decide +kernel
  tau_zero := by decide +kernel

/-- `ω = t^2 + t` (encoded `6`) is a root of `x^2 + x + 1` outside `F_2`, so it generates
    `F_4 ⊂ F_16`; the trace `τ` is not identically zero. -/
theorem kfj_gf16_omega_nonvacuous :
    sek_xor16 (sek_xor16 (sek_gf16_mul 6 6) 6) 1 = 0 ∧
    (6 : Fin 16) ≠ 0 ∧ (6 : Fin 16) ≠ 1 ∧
    sek_gf16_trace 8 = true := by
  decide

/-- Odd shift `r = 2 j + 1` on `F_16`: `ω + σ(ω) = 1` for `ω = 6`, so the `F_4`-even
    projection annihilates every `Q_γ`. -/
theorem kfj_gf16_odd_shift_annihilated (j : Nat) (γ x y : Fin 16) :
    let R := kfj_gf16FrobRing (2 * j + 1)
    xor (kfj_traceBilin R.add R.mul R.σ R.τ γ x y)
        (xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul 6 x) y)
             (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul 6 y))) = false := by
  intro R
  apply kfj_ring_trace_bilinear_odd_shift_annihilated R
  show sek_xor16 6 (kfj_gf16Frob (2 * j) (kfj_gf16Sq 6)) = 1
  rw [kfj_gf16Frob_even_fix j (kfj_gf16Sq 6) (by decide)]
  decide

/-- Even shift `r = 2 j` on `F_16`: `σ(ω) = ω` for `ω = 6`, so `Q_γ` is fixed by the
    `F_4`-even projection. -/
theorem kfj_gf16_even_shift_fixed (j : Nat) (γ x y : Fin 16) :
    let R := kfj_gf16FrobRing (2 * j)
    xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul 6 x) y)
        (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul 6 y)) = false := by
  intro R
  exact kfj_ring_trace_bilinear_even_shift_fixed R 6 γ x y
    (kfj_gf16Frob_even_fix j 6 (by decide))

/-- Separation at `r = 1` versus `r = 2`: the mixed term `Q_γ(ω x, y) ⊕ Q_γ(x, ω y)` is
    nonzero for some `(γ, x, y)` under the odd shift, while it vanishes identically under the
    even shift (`kfj_gf16_even_shift_fixed`). -/
theorem kfj_gf16_odd_even_separation :
    (∃ γ x y : Fin 16,
      let R := kfj_gf16FrobRing 1
      xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul 6 x) y)
          (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul 6 y)) = true) ∧
    (∀ γ x y : Fin 16,
      let R := kfj_gf16FrobRing 2
      xor (kfj_traceBilin R.add R.mul R.σ R.τ γ (R.mul 6 x) y)
          (kfj_traceBilin R.add R.mul R.σ R.τ γ x (R.mul 6 y)) = false) :=
  ⟨by decide +kernel, fun γ x y => kfj_gf16_even_shift_fixed 1 γ x y⟩

/-- Kasami exponent divisibility: for odd `k`, `3 ∣ 2^(2k) - 2^k + 1`. -/
theorem kfj_three_dvd_kasami_exp (k : Nat) (hOdd : k % 2 = 1) :
    3 ∣ (2 ^ (2 * k) - 2 ^ k + 1) := by
  have hk : k = 2 * (k / 2) + 1 := by omega
  have h2 : ∀ m : Nat, 2 ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by omega, Nat.pow_add, Nat.mul_mod, ih]
  have h4 : ∀ m : Nat, 2 ^ (2 * m) % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 from by omega, Nat.pow_add, Nat.mul_mod, ih]
  have ha : 2 ^ k % 3 = 2 := by rw [hk]; exact h2 _
  have hb : 2 ^ (2 * k) % 3 = 1 := h4 k
  have hle : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.dvd_of_mod_eq_zero
  omega

/-! ### Section 4: Non-Normal Extremal Forrelation Single-Query Breaks -/

/-- **Full-Field Pre-Affine Recovery Single-Query Break (`kfj_known_primal_up_to_affine_single_query_break`)**:
    Even when `f` is non-weakly-normal (admitting zero flat affine `m`-planes), once an attacker
    recovers the unmodulated scrambled primal `fAb z := f(A z ⊕ b)`, evaluating `F ⊕ fAb` at
    `0` and the `2m` standard basis vectors `e_i` recovers the exact secret affine mask `(c, d)`,
    and a single query to `G(0)` (or `G(c)`) recovers the global sign bit `σ` via
    `sek_affine_scrambled_bent_dual`. -/
theorem kfj_known_primal_up_to_affine_single_query_break {m : Nat}
    (f fDual G : (Fin (m + m) → Bool) → Bool)
    (hDual : ∀ y : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun x => bsign (f x)) y = bsign (fDual y) * ((2 ^ m : Nat) : Int))
    (A Ainv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (b c : Fin (m + m) → Bool) (d σ : Bool)
    (hRel : ∀ w : Fin (m + m) → Bool,
      G w = xor (sek_scrambledDual fDual Ainv b c d w) σ) :
    let F := sek_scrambledFn f A b c d
    let fAb := fun z : Fin (m + m) → Bool => f (vecXor (matVecF2 A z) b)
    let dRec := xor (F vecZero) (fAb vecZero)
    let cRec : Fin (m + m) → Bool := fun i => xor (xor (F (singleMask i)) (fAb (singleMask i))) dRec
    (∀ w, w3ef_walshUnnorm (fun z => bsign (F z)) w =
      bsign (sek_scrambledDual fDual Ainv b c d w) * ((2 ^ m : Nat) : Int)) ∧
    dRec = d ∧
    cRec = c ∧
    σ = xor (sek_scrambledDual fDual Ainv b cRec dRec vecZero) (G vecZero) ∧
    σ = xor (xor (fDual vecZero) dRec) (G cRec) := by
  intro F fAb dRec cRec
  have hFdual := sek_affine_scrambled_bent_dual f fDual hDual A Ainv hLeft hRight b c d
  have hd : dRec = d := by
    dsimp only [dRec, F, fAb, sek_scrambledFn]
    rw [bitVecDot_zero_right]
    cases f (vecXor (matVecF2 A vecZero) b) <;> cases d <;> rfl
  have hc : cRec = c := by
    funext i
    dsimp only [cRec]
    rw [hd]
    dsimp only [F, fAb, sek_scrambledFn]
    rw [bitVecDot_comm c (singleMask i), bitVecDot_singleMask_left i c]
    cases f (vecXor (matVecF2 A (singleMask i)) b) <;> cases c i <;> cases d <;> rfl
  refine ⟨hFdual, hd, hc, ?_, ?_⟩
  · rw [hc, hd, hRel vecZero]
    cases sek_scrambledDual fDual Ainv b c d vecZero <;> cases σ <;> rfl
  · rw [hc, hd, hRel c]
    unfold sek_scrambledDual
    dsimp only
    rw [vecXor_self, matVecF2_zero, bitVecDot_zero_right]
    cases fDual vecZero <;> cases d <;> cases σ <;> rfl

/-- Observable shift-difference vector `v_i := F(z_0 ⊕ M_A e_i) ⊕ F(z_0 ⊕ e_i)`, computed from
    oracle access to `F` and the attacker-held pair `(M_A, z_0)`. -/
def kfj_f4ObsShiftDiff {n : Nat} (F : (Fin n → Bool) → Bool)
    (MA : Fin n → Fin n → Bool) (z0 : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (F (vecXor z0 (matVecF2 MA (singleMask i)))) (F (vecXor z0 (singleMask i)))

/-- Recovered linear mask `cRec := M_A^T v`. -/
def kfj_f4ObsMaskRec {n : Nat} (F : (Fin n → Bool) → Bool)
    (MA : Fin n → Fin n → Bool) (z0 : Fin n → Bool) : Fin n → Bool :=
  matVecF2 (sek_matTranspose MA) (kfj_f4ObsShiftDiff F MA z0)

/-- Recovered constant `dRec := F(z_0) ⊕ <cRec, z_0>`. -/
def kfj_f4ObsConstRec {n : Nat} (F : (Fin n → Bool) → Bool)
    (MA : Fin n → Fin n → Bool) (z0 : Fin n → Bool) : Bool :=
  xor (F z0) (bitVecDot (kfj_f4ObsMaskRec F MA z0) z0)

/-- Recovered sign `σRec := fDual(0) ⊕ dRec ⊕ G(cRec)`, using one query to `G` and the public
    value `fDual0 = fDual(0)` of the unscrambled dual. -/
def kfj_f4ObsSignRec {n : Nat} (F G : (Fin n → Bool) → Bool)
    (MA : Fin n → Fin n → Bool) (z0 : Fin n → Bool) (fDual0 : Bool) : Bool :=
  xor (xor fDual0 (kfj_f4ObsConstRec F MA z0)) (G (kfj_f4ObsMaskRec F MA z0))

/-- **Attacker-Facing `F_4` Single-Query Break (`kfj_observable_f4_single_query_break`)**:
    Let `F, G` be oracles and `(M_A, z_0)` any pair held by the attacker with
    `M_A^2 ⊕ M_A ⊕ I = 0` and the centered affine relation
    `F(z_0 ⊕ M_A u) ⊕ F(z_0 ⊕ u) = <c, M_A u ⊕ u>` for an unknown mask `c`. If moreover
    `F(z_0) = <c, z_0> ⊕ d` and `G(c) = fDual(0) ⊕ d ⊕ σ`, then the recovery maps
    `kfj_f4ObsMaskRec`, `kfj_f4ObsConstRec`, `kfj_f4ObsSignRec`, which are functions of
    `F`, `G`, `M_A`, `z_0` and `fDual(0)` alone, return exactly `c`, `d` and `σ`. -/
theorem kfj_observable_f4_single_query_break {n : Nat}
    (F G : (Fin n → Bool) → Bool)
    (MA : Fin n → Fin n → Bool) (z0 c : Fin n → Bool) (d σ fDual0 : Bool)
    (hMA_f4 : kfj_matXor (kfj_matXor (matMulF2 MA MA) MA) (matIdF2 n) = kfj_matZero n n)
    (hCenteredAff : ∀ u, xor (F (vecXor z0 (matVecF2 MA u))) (F (vecXor z0 u)) =
      bitVecDot c (vecXor (matVecF2 MA u) u))
    (hAnchor : F z0 = xor (bitVecDot c z0) d)
    (hQuery : G c = xor (xor fDual0 d) σ) :
    kfj_f4ObsMaskRec F MA z0 = c ∧
    kfj_f4ObsConstRec F MA z0 = d ∧
    kfj_f4ObsSignRec F G MA z0 fDual0 = σ := by
  -- `M_A^2 ⊕ M_A = I`, hence `(M_A ⊕ I) M_A = I`.
  have hMM : kfj_matXor (matMulF2 MA MA) MA = matIdF2 n := by
    funext i j
    have h0 := congrFun (congrFun hMA_f4 i) j
    unfold kfj_matXor kfj_matZero at h0
    unfold kfj_matXor
    cases h1 : matMulF2 MA MA i j <;> cases h2 : MA i j <;> cases h3 : matIdF2 n i j <;> simp_all
  have hInv : matMulF2 (kfj_matXor MA (matIdF2 n)) MA = matIdF2 n := by
    rw [kfj_matMul_xor_left, kfj_matMul_id_left]; exact hMM
  -- `v = (M_A ⊕ I)^T c`.
  have hv_eq : kfj_f4ObsShiftDiff F MA z0 =
      matVecF2 (sek_matTranspose (kfj_matXor MA (matIdF2 n))) c := by
    funext i
    unfold kfj_f4ObsShiftDiff
    rw [hCenteredAff (singleMask i)]
    have hvec2 : vecXor (matVecF2 MA (singleMask i)) (singleMask i) =
        matVecF2 (kfj_matXor MA (matIdF2 n)) (singleMask i) := by
      funext r
      conv => lhs; arg 2; rw [← matVecF2_id (singleMask i)]
      unfold vecXor matVecF2 kfj_matXor
      rw [← finXor_xor]
      apply finXor_congr; intro j
      cases MA r j <;> cases matIdF2 n r j <;> cases singleMask i j <;> rfl
    rw [hvec2, bitVecDot_comm, sek_bitVecDot_matVecF2, bitVecDot_singleMask_left]
  have hc : kfj_f4ObsMaskRec F MA z0 = c := by
    unfold kfj_f4ObsMaskRec
    rw [hv_eq, matVecF2_comp, ← kfj_matTranspose_mul, hInv, kfj_matTranspose_id, matVecF2_id]
  have hd : kfj_f4ObsConstRec F MA z0 = d := by
    unfold kfj_f4ObsConstRec
    rw [hc, hAnchor]
    cases bitVecDot c z0 <;> cases d <;> rfl
  refine ⟨hc, hd, ?_⟩
  unfold kfj_f4ObsSignRec
  rw [hd, hc, hQuery]
  cases fDual0 <;> cases d <;> cases σ <;> rfl

/-- **Secret Structure Implies the Observable Hypotheses (`kfj_f4_secret_structure_observable`)**:
    For `F = sek_scrambledFn f A b c d` with `f(0) = false`, an `F_4` symmetry `M` of `f`
    (`f(M u) = f(u)`, `M^2 ⊕ M ⊕ I = 0`), and `G = sek_scrambledDual fDual Ainv b c d ⊕ σ`,
    the pair `M_A := A^{-1} M A`, `z_0 := A^{-1} b` satisfies every hypothesis of
    `kfj_observable_f4_single_query_break` with `fDual0 := fDual(0)`. -/
theorem kfj_f4_secret_structure_observable {n : Nat}
    (f fDual G : (Fin n → Bool) → Bool)
    (hf0 : f vecZero = false)
    (M A Ainv : Fin n → Fin n → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (hSym : ∀ u, f (matVecF2 M u) = f u)
    (hF4 : kfj_matXor (kfj_matXor (matMulF2 M M) M) (matIdF2 n) = kfj_matZero n n)
    (b c : Fin n → Bool) (d σ : Bool)
    (hRel : ∀ w : Fin n → Bool, G w = xor (sek_scrambledDual fDual Ainv b c d w) σ) :
    let F := sek_scrambledFn f A b c d
    let MA := matMulF2 Ainv (matMulF2 M A)
    let z0 := matVecF2 Ainv b
    kfj_matXor (kfj_matXor (matMulF2 MA MA) MA) (matIdF2 n) = kfj_matZero n n ∧
    (∀ u, xor (F (vecXor z0 (matVecF2 MA u))) (F (vecXor z0 u)) =
      bitVecDot c (vecXor (matVecF2 MA u) u)) ∧
    F z0 = xor (bitVecDot c z0) d ∧
    G c = xor (xor (fDual vecZero) d) σ := by
  intro F MA z0
  have hAA : matMulF2 A Ainv = matIdF2 n := kfj_matMul_eq_id_of_matVec A Ainv hRight
  have hAAinv : matMulF2 Ainv A = matIdF2 n := kfj_matMul_eq_id_of_matVec Ainv A hLeft
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hMA2 : matMulF2 MA MA = matMulF2 Ainv (matMulF2 (matMulF2 M M) A) := by
      dsimp only [MA]
      rw [kfj_matMul_assoc Ainv (matMulF2 M A),
          kfj_matMul_assoc M A (matMulF2 Ainv (matMulF2 M A)),
          ← kfj_matMul_assoc A Ainv (matMulF2 M A),
          hAA, kfj_matMul_id_left, ← kfj_matMul_assoc M M A]
    have hI : matIdF2 n = matMulF2 Ainv (matMulF2 (matIdF2 n) A) := by
      rw [kfj_matMul_id_left, hAAinv]
    rw [hMA2, hI]
    dsimp only [MA]
    rw [← kfj_matMul_xor_right, ← kfj_matMul_xor_left, ← kfj_matMul_xor_right,
        ← kfj_matMul_xor_left, hF4, kfj_matMul_zero_left, kfj_matMul_zero_right]
  · intro u
    exact sek_scalar_symmetry_shift_equation f M A Ainv hLeft hRight hSym b c d u
  · dsimp only [F, z0, sek_scrambledFn]
    rw [hRight b, vecXor_self, hf0]
    cases bitVecDot c (matVecF2 Ainv b) <;> cases d <;> rfl
  · rw [hRel c]
    unfold sek_scrambledDual
    dsimp only
    rw [vecXor_self, matVecF2_zero, bitVecDot_zero_right]
    cases fDual vecZero <;> cases d <;> rfl

/-- **Universal `F_4`-Symmetry Single-Query Break (`kfj_f4_symmetry_single_query_break`)**:
    Let `f` be ANY bent function on `m + m` bits with `f(0) = false` and an `F_4` linear symmetry
    `M` (`f(M u) = f(u)` and `M^2 ⊕ M ⊕ I = 0`, satisfied by every Kasami bent function for all
    even `n = 2m` and all `gcd(k, n) = 1`, whether normal or non-weakly-normal).
    For `F = sek_scrambledFn f A b c d`, this statement instantiates the shift
    `z_0 = A^{-1} b` and conjugated symmetry `M_A = A^{-1} M A` from the secret data; the
    recovery formulas below use `F`, `G`, `M_A`, `z_0` and `fDual(0)` only, and their
    correctness for an arbitrary attacker-held pair `(M_A, z_0)` is
    `kfj_observable_f4_single_query_break`, to which this theorem reduces through
    `kfj_f4_secret_structure_observable`.
    1. `cRec := M_A^T v` recovers the exact secret linear mask `c`, where
       `v_i := F(z_0 ⊕ M_A e_i) ⊕ F(z_0 ⊕ e_i)`.
    2. `dRec := F(z_0) ⊕ <cRec, z_0>` recovers the exact secret constant `d`.
    3. A single oracle query `G(cRec)` recovers `σ = fDual(0) ⊕ dRec ⊕ G(cRec)`. -/
theorem kfj_f4_symmetry_single_query_break {m : Nat}
    (f fDual G : (Fin (m + m) → Bool) → Bool)
    (hDual : ∀ y : Fin (m + m) → Bool,
      w3ef_walshUnnorm (fun x => bsign (f x)) y = bsign (fDual y) * ((2 ^ m : Nat) : Int))
    (hf0 : f vecZero = false)
    (M A Ainv : Fin (m + m) → Fin (m + m) → Bool)
    (hLeft : ∀ z, matVecF2 Ainv (matVecF2 A z) = z)
    (hRight : ∀ z, matVecF2 A (matVecF2 Ainv z) = z)
    (hSym : ∀ u, f (matVecF2 M u) = f u)
    (hF4 : kfj_matXor (kfj_matXor (matMulF2 M M) M) (matIdF2 (m + m)) = kfj_matZero (m + m) (m + m))
    (b c : Fin (m + m) → Bool) (d σ : Bool)
    (hRel : ∀ w : Fin (m + m) → Bool,
      G w = xor (sek_scrambledDual fDual Ainv b c d w) σ) :
    let F := sek_scrambledFn f A b c d
    let MA := matMulF2 Ainv (matMulF2 M A)
    let z0 := matVecF2 Ainv b
    let v : Fin (m + m) → Bool := fun i =>
      xor (F (vecXor z0 (matVecF2 MA (singleMask i)))) (F (vecXor z0 (singleMask i)))
    let cRec := matVecF2 (sek_matTranspose MA) v
    let dRec := xor (F z0) (bitVecDot cRec z0)
    (∀ w, w3ef_walshUnnorm (fun z => bsign (F z)) w =
      bsign (sek_scrambledDual fDual Ainv b c d w) * ((2 ^ m : Nat) : Int)) ∧
    cRec = c ∧
    dRec = d ∧
    σ = xor (xor (fDual vecZero) dRec) (G cRec) := by
  intro F MA z0 v cRec dRec
  have hFdual := sek_affine_scrambled_bent_dual f fDual hDual A Ainv hLeft hRight b c d
  obtain ⟨hMA_f4, hCenteredAff, hAnchor, hQuery⟩ :=
    kfj_f4_secret_structure_observable f fDual G hf0 M A Ainv hLeft hRight hSym hF4 b c d σ hRel
  obtain ⟨hc, hd, hs⟩ :=
    kfj_observable_f4_single_query_break F G MA z0 c d σ (fDual vecZero)
      hMA_f4 hCenteredAff hAnchor hQuery
  exact ⟨hFdual, hc, hd, hs.symm⟩

end PvPCore
