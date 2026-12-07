/-
  PvPCore/PrimeKloostermanScrambling.lean
  Constructive, `Classical.choice`-free mechanization of prime-dimension subfield-free
  Kloosterman scrambling, composite-vs-prime 2-plane retention separation, and the
  logarithmic-clean-space reversible Phase-Kickback Coherent-OR catalytic cascade:

  - Part 1: Prime-degree subfield-freeness (`(2^d - 1) ∣ (2^p - 1) ↔ d ∣ p`, forcing
            `d = 1` or `d = p` for prime `p`) and certified `F_32 = F_2[x]/(x^5 + x^2 + 1)`
            multiplication, trace, and inversion bijection (`pks_two_pow_sub_one_dvd_iff`,
            `pks_prime_div_order_trivial_or_full`, `pks_gf32_inv_involutive`).
  - Part 2: Composite `c = 4` (`F_16`) exact subfield-annihilator and spike-free affine
            subfield-coset traps (`pks_c4_pure_kloosterman_subfield_trap_witness`) vs.
            prime `p = 5` (`F_32`) orthogonality, exact odd-`p` Weil bound, zero-spike
            semi-bent modulation, Clifford saturation, and certified Sylvester contraction
            across all 155 linear 2-planes (`pks_p5_semibent_kills_all_linear_2planes`,
            `pks_p5_pure_kloosterman_kills_all_linear_2planes`).
  - Part 3: Hilbert-space sequential scrambled bad-set retention operator `R_m`, exact
            equivalence with the cumulative walk `Pi_B K_m ... Pi_B K_1`, and geometric
            decay under step contraction over any `LinearOrderedCommRing R`
            (`pks_walkResidual_normSq_eq`, `pks_sequential_scrambled_bad_set_decay`).
  - Part 4: Reversible Phase-Kickback Coherent-OR Catalytic Cascade on `Fin (m + 1) × Fin D`
            (requiring only `O(log m)` clean ancilla qubits): global unitarity, exact
            one-sided zero error on `f_x = false`, exact residual identity and L2 norm bound
            on `f_x = true`, and entangled catalyst+reference EPR restoration bounds
            (`pks_phase_kickback_cascade_exact_residual`,
            `pks_phase_kickback_cascade_error_norm_sq`,
            `pks_coherent_or_catalytic_probe_epr_error_bound`).
-/

import PvPCore.Algebra
import PvPCore.MetaCAPP
import PvPCore.HeavyTailQCL
import PvPCore.ScrambledExtremalAndKloosterman

namespace PvPCore

open CommRingOps LinearOrderedCommRing ComplexPair

/-! ### Part 1: Prime-Degree Subfield-Freeness and Certified `F_32` Inversion Bijection -/

section PrimeSubfieldAndGF32

/-- Constructive primality predicate on `Nat`. -/
def pks_IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Exact divisibility `(2^d - 1) ∣ (2^(d * q) - 1)` for every `d, q : Nat`. -/
theorem pks_two_pow_sub_one_dvd_mul (d q : Nat) : (2 ^ d - 1) ∣ (2 ^ (d * q) - 1) := by
  induction q with
  | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.sub_self]
      exact Nat.dvd_zero _
  | succ q ih =>
      obtain ⟨k, hk⟩ := ih
      have hd1 : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      have hq1 : 1 ≤ 2 ^ (d * q) := Nat.two_pow_pos (d * q)
      refine ⟨k * 2 ^ d + 1, ?_⟩
      have hpow : 2 ^ (d * (q + 1)) = 2 ^ (d * q) * 2 ^ d := by
        rw [Nat.mul_succ, Nat.pow_add]
      rw [hpow]
      have hdecomp : 2 ^ (d * q) * 2 ^ d - 1 = (2 ^ (d * q) - 1) * 2 ^ d + (2 ^ d - 1) := by
        have hmul : (2 ^ (d * q) - 1) * 2 ^ d + 2 ^ d = 2 ^ (d * q) * 2 ^ d := by
          rw [Nat.sub_mul, Nat.one_mul]
          have hge : 2 ^ d ≤ 2 ^ (d * q) * 2 ^ d := Nat.le_mul_of_pos_left _ hq1
          exact Nat.sub_add_cancel hge
        omega
      rw [hdecomp, hk]
      have hring : (2 ^ d - 1) * k * 2 ^ d + (2 ^ d - 1) = (2 ^ d - 1) * (k * 2 ^ d + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      exact hring

/-- Exact remainder reduction: `2^(d * q + r) - 1 = (2^(d * q) - 1) * 2^r + (2^r - 1)`. -/
theorem pks_two_pow_add_sub_one (a r : Nat) :
    2 ^ (a + r) - 1 = (2 ^ a - 1) * 2 ^ r + (2 ^ r - 1) := by
  have ha1 : 1 ≤ 2 ^ a := Nat.two_pow_pos a
  have hr1 : 1 ≤ 2 ^ r := Nat.two_pow_pos r
  rw [Nat.pow_add]
  have hmul : (2 ^ a - 1) * 2 ^ r + 2 ^ r = 2 ^ a * 2 ^ r := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hge : 2 ^ r ≤ 2 ^ a * 2 ^ r := Nat.le_mul_of_pos_left _ ha1
    exact Nat.sub_add_cancel hge
  omega

/-- **Finite-Field Subfield Order Divisibility Theorem**:
    For every `d > 0` and `n : Nat`, `(2^d - 1) ∣ (2^n - 1) ↔ d ∣ n`.
    In `F_{2^n}`, any subfield `F_{2^d}` has multiplicative subgroup `F_{2^d}^*` of order
    `2^d - 1` dividing `2^n - 1`, forcing `d ∣ n`. -/
theorem pks_two_pow_sub_one_dvd_iff {d n : Nat} (hd : 0 < d) :
    (2 ^ d - 1) ∣ (2 ^ n - 1) ↔ d ∣ n := by
  constructor
  · intro hdvd
    have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    have hrem_lt : n % d < d := Nat.mod_lt n hd
    have h1 : (2 ^ d - 1) ∣ (2 ^ (d * (n / d)) - 1) := pks_two_pow_sub_one_dvd_mul d (n / d)
    have h1r : (2 ^ d - 1) ∣ ((2 ^ (d * (n / d)) - 1) * 2 ^ (n % d)) :=
      Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
    have hdecomp : 2 ^ n - 1 = (2 ^ (d * (n / d)) - 1) * 2 ^ (n % d) + (2 ^ (n % d) - 1) := by
      conv => lhs; rw [hdiv]
      exact pks_two_pow_add_sub_one (d * (n / d)) (n % d)
    rw [hdecomp] at hdvd
    have hrem_dvd : (2 ^ d - 1) ∣ (2 ^ (n % d) - 1) := (Nat.dvd_add_right h1r).mp hdvd
    have hlt_pow : 2 ^ (n % d) < 2 ^ d := htTwoPow_lt_of_lt hrem_lt
    have hrem_zero : 2 ^ (n % d) - 1 = 0 := by
      rcases hrem_dvd with ⟨k, hk⟩
      cases k with
      | zero => simp at hk; exact hk
      | succ k' =>
          have hd_pos : 1 ≤ 2 ^ d - 1 := by
            have : 2 ^ 1 ≤ 2 ^ d := by
              have : 0 < d := hd
              cases d with
              | zero => omega
              | succ d' =>
                  have := Nat.two_pow_pos d'
                  rw [Nat.pow_succ]; omega
            omega
          have hge : 2 ^ d - 1 ≤ (2 ^ d - 1) * (k' + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos k')
          omega
    have hmod0 : n % d = 0 := by
      by_cases hm : n % d = 0
      · exact hm
      · have hpos : 0 < n % d := Nat.pos_of_ne_zero hm
        have hgt : 2 ^ 0 < 2 ^ (n % d) := htTwoPow_lt_of_lt hpos
        have h1 : 2 ^ 0 = 1 := rfl
        omega
    exact Nat.dvd_of_mod_eq_zero hmod0
  · rintro ⟨q, rfl⟩
    exact pks_two_pow_sub_one_dvd_mul d q

/-- **Prime-Degree Subfield-Freeness Theorem**:
    If `p` is prime, then any positive subfield degree `d` whose multiplicative group order
    `2^d - 1` divides `2^p - 1` must be trivial (`d = 1`, the prime subfield `F_2` whose
    annihilator has density `1/2`) or full (`d = p`, all of `F_{2^p}`).
    Hence `F_{2^p}` has zero intermediate subfields and zero `sqrt(N)` subfield traps. -/
theorem pks_prime_div_order_trivial_or_full {p d : Nat}
    (hp : pks_IsPrime p) (hd : 0 < d) (hdvd : (2 ^ d - 1) ∣ (2 ^ p - 1)) :
    d = 1 ∨ d = p :=
  hp.2 d ((pks_two_pow_sub_one_dvd_iff hd).mp hdvd)

/-- Certified primality of the benchmark dimensions `p ∈ {5, 7, 11, 13}`. -/
theorem pks_prime_5_7_11_13 :
    pks_IsPrime 5 ∧ pks_IsPrime 7 ∧ pks_IsPrime 11 ∧ pks_IsPrime 13 := by
  have check_small : ∀ p : Nat, 2 ≤ p →
      (∀ d : Fin (p + 1), d.val ∣ p → d.val = 1 ∨ d.val = p) → pks_IsPrime p := by
    intro p hp2 hfin
    refine ⟨hp2, fun d hd => ?_⟩
    have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
    exact hfin ⟨d, Nat.lt_succ_of_le hle⟩ hd
  exact ⟨check_small 5 (by decide) (by decide),
         check_small 7 (by decide) (by decide),
         check_small 11 (by decide) (by decide),
         check_small 13 (by decide) (by decide)⟩

/-- `F_32 = F_2[x]/(x^5 + x^2 + 1)` (`modPoly = 37 = 0b100101`). -/
def pks_gf32_mul (a b : Fin 32) : Fin 32 :=
  ⟨sek_gf2c_mul 5 37 a.val b.val % 32, Nat.mod_lt _ (by omega)⟩

private def pks_all32Aux (p : Fin 32 → Bool) : (k : Nat) → k ≤ 32 → Bool
  | 0, _ => true
  | k + 1, hk => p ⟨k, hk⟩ && pks_all32Aux p k (Nat.le_of_lt hk)

private theorem pks_all32Aux_spec (p : Fin 32 → Bool) :
    ∀ (k : Nat) (hk : k ≤ 32), pks_all32Aux p k hk = true →
      ∀ (i : Fin 32), i.val < k → p i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, hall, i, hi => by
      unfold pks_all32Aux at hall
      rw [Bool.and_eq_true] at hall
      by_cases hik : i.val = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext hik
        rw [heq]; exact hall.1
      · exact pks_all32Aux_spec p k (Nat.le_of_lt hk) hall.2 i (by omega)

private def pks_all32 (p : Fin 32 → Bool) : Bool :=
  pks_all32Aux p 32 (Nat.le_refl 32)

private theorem pks_of_all32 {p : Fin 32 → Bool} (h : pks_all32 p = true) (x : Fin 32) :
    p x = true :=
  pks_all32Aux_spec p 32 (Nat.le_refl 32) h x x.isLt

private def pks_all32_2 (p : Fin 32 → Fin 32 → Bool) : Bool :=
  pks_all32 (fun u => pks_all32 (fun v => p u v))

private theorem pks_of_all32_2 {p : Fin 32 → Fin 32 → Bool}
    (h : pks_all32_2 p = true) (u v : Fin 32) : p u v = true :=
  pks_of_all32 (pks_of_all32 h u) v

private def pks_sum32Aux (f : Fin 32 → Int) : (k : Nat) → k ≤ 32 → Int
  | 0, _ => 0
  | k + 1, hk => pks_sum32Aux f k (Nat.le_of_lt hk) + f ⟨k, hk⟩

private theorem pks_finSum_eq_sum32Aux (f : Fin 32 → Int) :
    ∀ (k : Nat) (hk : k ≤ 32),
      finSum (fun i : Fin k => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) = pks_sum32Aux f k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [finSum, pks_sum32Aux]
      rw [← pks_finSum_eq_sum32Aux f k (Nat.le_of_lt hk)]
      rfl

private def pks_sum32 (f : Fin 32 → Int) : Int :=
  pks_sum32Aux f 32 (Nat.le_refl 32)

private theorem pks_finSum32_eq_sum32 (f : Fin 32 → Int) : finSum f = pks_sum32 f :=
  pks_finSum_eq_sum32Aux f 32 (Nat.le_refl 32)

/-- Reversible finite-field inversion `x ↦ x^{30}` (with `0 ↦ 0`) on `F_32`. -/
def pks_gf32_inv (x : Fin 32) : Fin 32 :=
  ⟨sek_gf2c_inv 5 37 x.val % 32, Nat.mod_lt _ (by omega)⟩

/-- Trace `Tr_{F_32/F_2}(x) = x + x^2 + x^4 + x^8 + x^{16} ∈ F_2`. -/
def pks_gf32_trace (x : Fin 32) : Bool :=
  let x2 := pks_gf32_mul x x
  let x4 := pks_gf32_mul x2 x2
  let x8 := pks_gf32_mul x4 x4
  let x16 := pks_gf32_mul x8 x8
  ((x.val ^^^ x2.val ^^^ x4.val ^^^ x8.val ^^^ x16.val) % 2) == 1

/-- XOR on `Fin 32`. -/
def pks_xor32 (a b : Fin 32) : Fin 32 :=
  ⟨(a.val ^^^ b.val) % 32, Nat.mod_lt _ (by omega)⟩

/-- Exact 5-bit inner product on `Fin 32` (using arithmetic bit extraction for fast kernel reduction). -/
def pks_bitDot5 (a b : Fin 32) : Bool :=
  let b0 := (a.val % 2) * (b.val % 2)
  let b1 := ((a.val / 2) % 2) * ((b.val / 2) % 2)
  let b2 := ((a.val / 4) % 2) * ((b.val / 4) % 2)
  let b3 := ((a.val / 8) % 2) * ((b.val / 8) % 2)
  let b4 := ((a.val / 16) % 2) * ((b.val / 16) % 2)
  ((b0 + b1 + b2 + b3 + b4) % 2) == 1

/-- Semi-bent quadratic phase `q_sb(x) = (x_0 ∧ x_1) ⊕ (x_2 ∧ x_3)` on `Fin 32`. -/
def pks_semiBent5 (x : Fin 32) : Bool :=
  let x0 := (x.val % 2) == 1
  let x1 := ((x.val / 2) % 2) == 1
  let x2 := ((x.val / 4) % 2) == 1
  let x3 := ((x.val / 8) % 2) == 1
  xor (x0 && x1) (x2 && x3)

/-- Trace dual vector `t_α ∈ Fin 32` satisfying `<t_α, x> = Tr(α · x)` on `F_32`. -/
def pks_traceVec32 (α : Fin 32) : Fin 32 :=
  let b0 := if pks_gf32_trace (pks_gf32_mul α ⟨1, by omega⟩) then 1 else 0
  let b1 := if pks_gf32_trace (pks_gf32_mul α ⟨2, by omega⟩) then 2 else 0
  let b2 := if pks_gf32_trace (pks_gf32_mul α ⟨4, by omega⟩) then 4 else 0
  let b3 := if pks_gf32_trace (pks_gf32_mul α ⟨8, by omega⟩) then 8 else 0
  let b4 := if pks_gf32_trace (pks_gf32_mul α ⟨16, by omega⟩) then 16 else 0
  ⟨(b0 + b1 + b2 + b3 + b4) % 32, Nat.mod_lt _ (by omega)⟩

/-- **Certified `F_32` Inversion Bijection**:
    `x ↦ x^{30}` (with `0 ↦ 0`) on `F_2[x]/(x^5 + x^2 + 1)` is an exact involution,
    a strict multiplicative inverse on all 31 nonzero elements, and `pks_gf32_trace`
    agrees with the linear inner product `pks_bitDot5 (pks_traceVec32 α) x`. -/
theorem pks_gf32_inv_involutive :
    (∀ x : Fin 32, pks_gf32_inv (pks_gf32_inv x) = x) ∧
    (∀ x : Fin 32, x.val ≠ 0 → pks_gf32_mul x (pks_gf32_inv x) = ⟨1, by omega⟩) ∧
    (∀ x : Fin 32, pks_gf32_mul x ⟨1, by omega⟩ = x) ∧
    (∀ α x : Fin 32, pks_gf32_trace (pks_gf32_mul α x) = pks_bitDot5 (pks_traceVec32 α) x) := by
  have h1b : pks_all32 (fun x => decide (pks_gf32_inv (pks_gf32_inv x) = x)) = true := by decide
  have h2b : pks_all32 (fun x => decide (x.val = 0) || decide (pks_gf32_mul x (pks_gf32_inv x) = ⟨1, by omega⟩)) = true := by decide
  have h3b : pks_all32 (fun x => decide (pks_gf32_mul x ⟨1, by omega⟩ = x)) = true := by decide
  have h4b : pks_all32 (fun α =>
      let t := pks_traceVec32 α
      pks_all32 (fun x => decide (pks_gf32_trace (pks_gf32_mul α x) = pks_bitDot5 t x))) = true := by decide
  refine ⟨fun x => of_decide_eq_true (pks_of_all32 h1b x),
          fun x hnz => ?_,
          fun x => of_decide_eq_true (pks_of_all32 h3b x),
          fun α x => of_decide_eq_true (pks_of_all32 (pks_of_all32 h4b α) x)⟩
  have hx := pks_of_all32 h2b x
  rw [Bool.or_eq_true] at hx
  rcases hx with hz | hm
  · exact absurd (of_decide_eq_true hz) hnz
  · exact of_decide_eq_true hm

end PrimeSubfieldAndGF32

/-! ### Part 2: Composite `c = 4` Subfield Trap vs. Prime `p = 5` (`F_32`) Contraction -/

section CompositeTrapVsPrimeF32

/-- Explicit `F_4` subfield `{0, 1, 6, 7}` inside `F_16 = F_2[t]/(t^4 + t + 1)`. -/
def pks_gf16_subF4 : Fin 4 → Fin 16
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨6, by omega⟩
  | ⟨3, _⟩ => ⟨7, by omega⟩

/-- **Exact Composite `c = 4` Subfield Trap Theorem**:
    In `F_16 = F_2[t]/(t^4 + t + 1)`, the proper intermediate subfield `F_4 = {0, 1, 6, 7}`
    is closed under inversion `sek_gf16_inv`. Consequently, for the single pure Kloosterman
    unitary `W_1 = H^{⊗4} D_{Tr(x)} U_inv H^{⊗4}` (with `t_1 = 8 ∈ F_4^⊥`),
    1. on the linear subfield-annihilator plane `B_sub = F_4^⊥ = {0, 6, 8, 14}`,
       `W_1` retains `v = (1, 1, 1, 1)` with exact unit norm (`256 · ‖v‖_2^2`);
    2. even on the spike-free affine subfield coset `B_coset = 2 ⊕ F_4^⊥ = {2, 4, 10, 12}`
       (strictly disjoint from both `0` and `t_1 = 8`), `W_1` still retains `v = (1, 1, 1, 1)`
       with exact unit operator norm `1` (`256 · ‖v‖_2^2`). -/
theorem pks_c4_pure_kloosterman_subfield_trap_witness :
    let α : Fin 16 := ⟨1, by omega⟩
    let Bsub := sek_aff2Plane ⟨0, by omega⟩ ⟨6, by omega⟩ ⟨8, by omega⟩
    let Bcoset := sek_aff2Plane ⟨2, by omega⟩ ⟨6, by omega⟩ ⟨8, by omega⟩
    let v : Fin 4 → Int := fun _ => 1
    (∀ i : Fin 4, ∃ j : Fin 4, sek_gf16_inv (pks_gf16_subF4 i) = pks_gf16_subF4 j) ∧
    (∀ i j : Fin 4, sek_bitDot4 (pks_gf16_subF4 i) (Bsub j) = false) ∧
    (∀ j : Fin 4, Bcoset j ≠ ⟨0, by omega⟩ ∧ Bcoset j ≠ sek_traceVec16 α) ∧
    sek_normSq4 (sek_subMatVec4 (sek_kloosterman16_pure α) Bsub v) = 256 * sek_normSq4 v ∧
    sek_normSq4 (sek_subMatVec4 (sek_kloosterman16_pure α) Bcoset v) = 256 * sek_normSq4 v := by
  decide

/-- Exact integer-scaled base prime-5 Kloosterman matrix `32 · (H^{⊗5} U_inv H^{⊗5})_{u, v}`. -/
def pks_kloosterman32_base (u v : Fin 32) : Int :=
  finSum (fun x : Fin 32 => bsign (xor (pks_bitDot5 u x) (pks_bitDot5 v (pks_gf32_inv x))))

/-- Exact integer-scaled pure prime-5 Kloosterman unitary
    `32 · (W_α)_{u, v} = 32 · (H^{⊗5} D_{Tr(α x)} U_inv H^{⊗5})_{u, v}`. -/
def pks_kloosterman32_pure (α u v : Fin 32) : Int :=
  finSum (fun x : Fin 32 =>
    bsign (xor (xor (pks_bitDot5 u x) (pks_gf32_trace (pks_gf32_mul α x)))
               (pks_bitDot5 v (pks_gf32_inv x))))

/-- Exact integer-scaled semi-bent prime-5 Kloosterman unitary
    `32 · (W_sb)_{u, v} = 32 · (H^{⊗5} D_{q_sb} U_inv H^{⊗5})_{u, v}`. -/
def pks_kloosterman32_semibent (u v : Fin 32) : Int :=
  finSum (fun x : Fin 32 =>
    bsign (xor (xor (pks_bitDot5 u x) (pks_semiBent5 x))
               (pks_bitDot5 v (pks_gf32_inv x))))

/-- Precomputed `O(1)` lookup table for `8 · (H^{⊗5} U_inv H^{⊗5})_{u, v}`
    (i.e. `pks_kloosterman32_base u v / 4`). -/
private def pks_b8_r0 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 8 else 0) else (if v < 3 then 0 else 0)) else (if v < 6 then (if v < 5 then 0 else 0) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 0) else (if v < 11 then 0 else 0)) else (if v < 14 then (if v < 13 then 0 else 0) else (if v < 15 then 0 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 0) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then 0 else 0) else (if v < 23 then 0 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 0) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 0 else 0) else (if v < 31 then 0 else 0)))))
private def pks_b8_r1 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -1 else -2)) else (if v < 6 then (if v < 5 then 1 else -2) else (if v < 7 then 2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 1) else (if v < 11 then -1 else 0)) else (if v < 14 then (if v < 13 then -1 else 2) else (if v < 15 then -2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 0) else (if v < 19 then -2 else 3)) else (if v < 22 then (if v < 21 then 2 else 1) else (if v < 23 then 1 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else 0) else (if v < 27 then -2 else 1)) else (if v < 30 then (if v < 29 then 0 else 1) else (if v < 31 then 1 else 0)))))
private def pks_b8_r2 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then -2 else 1)) else (if v < 6 then (if v < 5 then 2 else -1) else (if v < 7 then 2 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -2) else (if v < 11 then 1 else 2)) else (if v < 14 then (if v < 13 then -1 else -2) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -2) else (if v < 19 then 1 else 2)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then -1 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 3) else (if v < 27 then 2 else 1)) else (if v < 30 then (if v < 29 then 0 else 1) else (if v < 31 then 0 else 1)))))
private def pks_b8_r3 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then -1 else -1) else (if v < 7 then 0 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then 0 else 0)) else (if v < 14 then (if v < 13 then 2 else 2) else (if v < 15 then 3 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else -2) else (if v < 19 then 1 else 1)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then -2 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -1) else (if v < 27 then -2 else 2)) else (if v < 30 then (if v < 29 then -2 else 2) else (if v < 31 then -1 else 1)))))
private def pks_b8_r4 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 2 else -1)) else (if v < 6 then (if v < 5 then 2 else 1) else (if v < 7 then 0 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 2) else (if v < 11 then 1 else -2)) else (if v < 14 then (if v < 13 then 1 else 0) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else 1) else (if v < 19 then -2 else 1)) else (if v < 22 then (if v < 21 then 2 else -1) else (if v < 23 then -2 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 0) else (if v < 27 then 3 else 2)) else (if v < 30 then (if v < 29 then -1 else 0) else (if v < 31 then 1 else -2)))))
private def pks_b8_r5 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then -1 else -1)) else (if v < 6 then (if v < 5 then 1 else 1) else (if v < 7 then -2 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 1) else (if v < 11 then 0 else -2)) else (if v < 14 then (if v < 13 then 0 else 2) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 1) else (if v < 19 then 2 else 2)) else (if v < 22 then (if v < 21 then -2 else 2) else (if v < 23 then -1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 2) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then 3 else 1) else (if v < 31 then 0 else 0)))))
private def pks_b8_r6 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then 2 else 0)) else (if v < 6 then (if v < 5 then 0 else -2) else (if v < 7 then 0 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 0) else (if v < 11 then 2 else -2)) else (if v < 14 then (if v < 13 then -2 else -2) else (if v < 15 then 2 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 3 else 1) else (if v < 19 then 1 else -1)) else (if v < 22 then (if v < 21 then -1 else 1) else (if v < 23 then -1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else -1) else (if v < 27 then 1 else 1)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then 1 else 1)))))
private def pks_b8_r7 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -1 else 2)) else (if v < 6 then (if v < 5 then -1 else 0) else (if v < 7 then 2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 1) else (if v < 11 then 1 else 0)) else (if v < 14 then (if v < 13 then 1 else -2) else (if v < 15 then 2 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else 1) else (if v < 19 then -1 else 0)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then 2 else 3))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 1) else (if v < 27 then 1 else -2)) else (if v < 30 then (if v < 29 then -1 else 2) else (if v < 31 then -2 else -1)))))
private def pks_b8_r8 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then 1 else -1)) else (if v < 6 then (if v < 5 then 1 else 1) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else -2) else (if v < 11 then -1 else -1)) else (if v < 14 then (if v < 13 then 1 else 3) else (if v < 15 then 0 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -1) else (if v < 19 then 2 else 0)) else (if v < 22 then (if v < 21 then 2 else -2) else (if v < 23 then 1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then 2 else -2)) else (if v < 30 then (if v < 29 then 0 else 2) else (if v < 31 then -1 else 1)))))
private def pks_b8_r9 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -2 else 1)) else (if v < 6 then (if v < 5 then 2 else 1) else (if v < 7 then 0 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else 3) else (if v < 11 then 2 else 1)) else (if v < 14 then (if v < 13 then 2 else 1) else (if v < 15 then -2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 1) else (if v < 19 then 2 else -1)) else (if v < 22 then (if v < 21 then 0 else 1) else (if v < 23 then 0 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 1) else (if v < 27 then 0 else 1)) else (if v < 30 then (if v < 29 then -2 else -1) else (if v < 31 then 0 else -1)))))
private def pks_b8_r10 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then 1 else 0)) else (if v < 6 then (if v < 5 then 1 else 0) else (if v < 7 then 2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 2) else (if v < 11 then 2 else 1)) else (if v < 14 then (if v < 13 then -2 else 1) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else -1) else (if v < 19 then 1 else -2)) else (if v < 22 then (if v < 21 then 1 else -2) else (if v < 23 then 0 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 2) else (if v < 27 then -2 else -1)) else (if v < 30 then (if v < 29 then 2 else -1) else (if v < 31 then 3 else 0)))))
private def pks_b8_r11 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 2 else 0)) else (if v < 6 then (if v < 5 then -2 else -2) else (if v < 7 then -2 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then 1 else 1)) else (if v < 14 then (if v < 13 then -1 else 1) else (if v < 15 then -1 else 3)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 1) else (if v < 19 then -1 else 1)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then 1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 2) else (if v < 27 then 2 else -2)) else (if v < 30 then (if v < 29 then -2 else 0) else (if v < 31 then 2 else 2)))))
private def pks_b8_r12 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then -1 else 2)) else (if v < 6 then (if v < 5 then 1 else 0) else (if v < 7 then -2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 2) else (if v < 11 then -2 else -1)) else (if v < 14 then (if v < 13 then 2 else -1) else (if v < 15 then 1 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -2) else (if v < 19 then -2 else -1)) else (if v < 22 then (if v < 21 then 0 else 1) else (if v < 23 then 3 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else 1) else (if v < 27 then 1 else 0)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then 2 else 1)))))
private def pks_b8_r13 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then -2 else 2)) else (if v < 6 then (if v < 5 then 0 else 2) else (if v < 7 then -2 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then 3 else 1) else (if v < 11 then 1 else 1)) else (if v < 14 then (if v < 13 then -1 else 1) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 0) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then 0 else -2) else (if v < 23 then -2 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -1) else (if v < 27 then -1 else -1)) else (if v < 30 then (if v < 29 then -1 else 1) else (if v < 31 then 1 else 1)))))
private def pks_b8_r14 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 1 else 3)) else (if v < 6 then (if v < 5 then 1 else 1) else (if v < 7 then 2 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -2) else (if v < 11 then 1 else -1)) else (if v < 14 then (if v < 13 then 1 else 1) else (if v < 15 then -2 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 0) else (if v < 19 then -1 else 1)) else (if v < 22 then (if v < 21 then -1 else -1) else (if v < 23 then 0 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else -2) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then 2 else -2)))))
private def pks_b8_r15 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then 0 else 1)) else (if v < 6 then (if v < 5 then 0 else 1) else (if v < 7 then -2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else -1) else (if v < 11 then 0 else 3)) else (if v < 14 then (if v < 13 then -2 else 1) else (if v < 15 then 2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 2) else (if v < 19 then -1 else 2)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then 1 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 0) else (if v < 27 then 1 else 2)) else (if v < 30 then (if v < 29 then 1 else -2) else (if v < 31 then -1 else -2)))))
private def pks_b8_r16 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 0)) else (if v < 6 then (if v < 5 then -2 else -1) else (if v < 7 then 3 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 2) else (if v < 11 then -2 else 1)) else (if v < 14 then (if v < 13 then 1 else 2) else (if v < 15 then 2 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else -1) else (if v < 19 then 1 else 0)) else (if v < 22 then (if v < 21 then -2 else -1) else (if v < 23 then 1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else 0) else (if v < 27 then 2 else 1)) else (if v < 30 then (if v < 29 then 1 else -2) else (if v < 31 then 0 else -1)))))
private def pks_b8_r17 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then -2 else -2)) else (if v < 6 then (if v < 5 then 1 else 1) else (if v < 7 then 1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then -1 else 1)) else (if v < 14 then (if v < 13 then -2 else 0) else (if v < 15 then 0 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 1) else (if v < 19 then 1 else -1)) else (if v < 22 then (if v < 21 then -2 else 0) else (if v < 23 then 2 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else -2) else (if v < 27 then 2 else 2)) else (if v < 30 then (if v < 29 then -1 else 3) else (if v < 31 then 1 else 1)))))
private def pks_b8_r18 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then -2 else 2) else (if v < 7 then 1 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 2) else (if v < 11 then 1 else -1)) else (if v < 14 then (if v < 13 then -2 else 0) else (if v < 15 then -1 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 1) else (if v < 19 then 2 else 0)) else (if v < 22 then (if v < 21 then 3 else 1) else (if v < 23 then 2 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -1) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then -2 else 0)))))
private def pks_b8_r19 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 3) else (if v < 3 then 2 else 1)) else (if v < 6 then (if v < 5 then 1 else 2) else (if v < 7 then -1 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -1) else (if v < 11 then -2 else 1)) else (if v < 14 then (if v < 13 then -1 else 0) else (if v < 15 then 1 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else -1) else (if v < 19 then 0 else -1)) else (if v < 22 then (if v < 21 then 1 else 2) else (if v < 23 then 1 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 1) else (if v < 27 then -2 else 1)) else (if v < 30 then (if v < 29 then 1 else 2) else (if v < 31 then 1 else -2)))))
private def pks_b8_r20 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then 2 else -2) else (if v < 7 then -1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 0) else (if v < 11 then 1 else 1)) else (if v < 14 then (if v < 13 then 0 else 0) else (if v < 15 then -1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else -2) else (if v < 19 then 3 else 1)) else (if v < 22 then (if v < 21 then 0 else 2) else (if v < 23 then 1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else -2) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then 0 else -2) else (if v < 31 then -1 else -1)))))
private def pks_b8_r21 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 0 else 1)) else (if v < 6 then (if v < 5 then -1 else 2) else (if v < 7 then 1 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else 1) else (if v < 11 then -2 else 1)) else (if v < 14 then (if v < 13 then 1 else -2) else (if v < 15 then -1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 0) else (if v < 19 then 1 else 2)) else (if v < 22 then (if v < 21 then 2 else 1) else (if v < 23 then -2 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else -2) else (if v < 27 then 1 else 0)) else (if v < 30 then (if v < 29 then 2 else -1) else (if v < 31 then 2 else 3)))))
private def pks_b8_r22 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -1 else -2)) else (if v < 6 then (if v < 5 then -2 else -1) else (if v < 7 then -1 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 0) else (if v < 11 then 0 else 1)) else (if v < 14 then (if v < 13 then 3 else -2) else (if v < 15 then 0 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 2) else (if v < 19 then 2 else 1)) else (if v < 22 then (if v < 21 then 1 else -2) else (if v < 23 then 0 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else 1) else (if v < 27 then -1 else 0)) else (if v < 30 then (if v < 29 then 2 else 1) else (if v < 31 then 1 else -2)))))
private def pks_b8_r23 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then -2 else 0)) else (if v < 6 then (if v < 5 then -1 else 1) else (if v < 7 then 1 else 3))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -1) else (if v < 11 then 1 else -1)) else (if v < 14 then (if v < 13 then 0 else 2) else (if v < 15 then 0 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 0) else (if v < 19 then -2 else -2)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then -1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then 1 else 1)) else (if v < 30 then (if v < 29 then 2 else -2) else (if v < 31 then -2 else 2)))))
private def pks_b8_r24 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then 0 else 1)) else (if v < 6 then (if v < 5 then 1 else -2) else (if v < 7 then -1 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -2) else (if v < 11 then 1 else 0)) else (if v < 14 then (if v < 13 then 2 else 1) else (if v < 15 then 0 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 2) else (if v < 19 then 1 else -2)) else (if v < 22 then (if v < 21 then 2 else -1) else (if v < 23 then 2 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else -1) else (if v < 27 then 0 else 3)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then 1 else 2)))))
private def pks_b8_r25 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 3 else -1)) else (if v < 6 then (if v < 5 then 0 else 2) else (if v < 7 then -1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 1) else (if v < 11 then 2 else 2)) else (if v < 14 then (if v < 13 then 1 else -1) else (if v < 15 then -2 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else -2) else (if v < 19 then -1 else 1)) else (if v < 22 then (if v < 21 then -2 else -2) else (if v < 23 then 1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else 1) else (if v < 27 then 0 else 2)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then -2 else 2)))))
private def pks_b8_r26 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 2 else -2)) else (if v < 6 then (if v < 5 then 3 else 1) else (if v < 7 then 1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 0) else (if v < 11 then -2 else 2)) else (if v < 14 then (if v < 13 then 1 else -1) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 2) else (if v < 19 then 0 else -2)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then -1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 0) else (if v < 27 then 0 else -2)) else (if v < 30 then (if v < 29 then -1 else -1) else (if v < 31 then -1 else 1)))))
private def pks_b8_r27 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 2)) else (if v < 6 then (if v < 5 then 2 else -1) else (if v < 7 then 1 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else 1) else (if v < 11 then -1 else -2)) else (if v < 14 then (if v < 13 then 0 else -1) else (if v < 15 then -1 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 2) else (if v < 19 then 0 else 1)) else (if v < 22 then (if v < 21 then -1 else 0) else (if v < 23 then 0 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 3 else 2) else (if v < 27 then -2 else 1)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then -2 else 1)))))
private def pks_b8_r28 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 0 else -2)) else (if v < 6 then (if v < 5 then -1 else 3) else (if v < 7 then 1 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -2) else (if v < 11 then 2 else -2)) else (if v < 14 then (if v < 13 then 1 else -1) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -1) else (if v < 19 then 1 else 1)) else (if v < 22 then (if v < 21 then 0 else 2) else (if v < 23 then 2 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then -1 else 1)) else (if v < 30 then (if v < 29 then -2 else -2) else (if v < 31 then 2 else 0)))))
private def pks_b8_r29 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 2)) else (if v < 6 then (if v < 5 then 0 else 1) else (if v < 7 then 1 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else -1) else (if v < 11 then -1 else 0)) else (if v < 14 then (if v < 13 then 0 else 1) else (if v < 15 then 1 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else 3) else (if v < 19 then 1 else 2)) else (if v < 22 then (if v < 21 then -2 else -1) else (if v < 23 then 1 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 1) else (if v < 27 then -1 else 0)) else (if v < 30 then (if v < 29 then -2 else -1) else (if v < 31 then 1 else 2)))))
private def pks_b8_r30 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 0 else -1)) else (if v < 6 then (if v < 5 then 1 else 0) else (if v < 7 then 1 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 0) else (if v < 11 then 3 else 2)) else (if v < 14 then (if v < 13 then 2 else 1) else (if v < 15 then 2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then -2 else 1)) else (if v < 22 then (if v < 21 then -1 else 2) else (if v < 23 then 1 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -2) else (if v < 27 then -1 else -2)) else (if v < 30 then (if v < 29 then 2 else 1) else (if v < 31 then 0 else 1)))))
private def pks_b8_r31 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then -2 else 0) else (if v < 7 then 1 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -1) else (if v < 11 then 0 else 2)) else (if v < 14 then (if v < 13 then 1 else 1) else (if v < 15 then -2 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 1) else (if v < 19 then 0 else -2)) else (if v < 22 then (if v < 21 then -1 else 3) else (if v < 23 then -2 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else 2) else (if v < 27 then 1 else 1)) else (if v < 30 then (if v < 29 then 0 else 2) else (if v < 31 then 1 else -1)))))
def pks_k32_base8_tab (u v : Fin 32) : Int :=
  (if u.val < 16 then (if u.val < 8 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then pks_b8_r0 v.val else pks_b8_r1 v.val) else (if u.val < 3 then pks_b8_r2 v.val else pks_b8_r3 v.val)) else (if u.val < 6 then (if u.val < 5 then pks_b8_r4 v.val else pks_b8_r5 v.val) else (if u.val < 7 then pks_b8_r6 v.val else pks_b8_r7 v.val))) else (if u.val < 12 then (if u.val < 10 then (if u.val < 9 then pks_b8_r8 v.val else pks_b8_r9 v.val) else (if u.val < 11 then pks_b8_r10 v.val else pks_b8_r11 v.val)) else (if u.val < 14 then (if u.val < 13 then pks_b8_r12 v.val else pks_b8_r13 v.val) else (if u.val < 15 then pks_b8_r14 v.val else pks_b8_r15 v.val)))) else (if u.val < 24 then (if u.val < 20 then (if u.val < 18 then (if u.val < 17 then pks_b8_r16 v.val else pks_b8_r17 v.val) else (if u.val < 19 then pks_b8_r18 v.val else pks_b8_r19 v.val)) else (if u.val < 22 then (if u.val < 21 then pks_b8_r20 v.val else pks_b8_r21 v.val) else (if u.val < 23 then pks_b8_r22 v.val else pks_b8_r23 v.val))) else (if u.val < 28 then (if u.val < 26 then (if u.val < 25 then pks_b8_r24 v.val else pks_b8_r25 v.val) else (if u.val < 27 then pks_b8_r26 v.val else pks_b8_r27 v.val)) else (if u.val < 30 then (if u.val < 29 then pks_b8_r28 v.val else pks_b8_r29 v.val) else (if u.val < 31 then pks_b8_r30 v.val else pks_b8_r31 v.val)))))
/-- Precomputed `O(1)` lookup table for `8 · (W_sb)_{u, v}` on `F_32`
    (i.e. `pks_kloosterman32_semibent u v / 4`). -/
private def pks_sb8_r0 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 1) else (if v < 3 then 0 else -3)) else (if v < 6 then (if v < 5 then 3 else 0) else (if v < 7 then 1 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 0) else (if v < 11 then 1 else 0)) else (if v < 14 then (if v < 13 then -2 else 1) else (if v < 15 then 0 else -3)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then 2 else 1)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then -1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else 2) else (if v < 27 then 1 else 2)) else (if v < 30 then (if v < 29 then 2 else -1) else (if v < 31 then 0 else -1)))))
private def pks_sb8_r1 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 0) else (if v < 3 then 1 else -1)) else (if v < 6 then (if v < 5 then 0 else 0) else (if v < 7 then 1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then 0 else -2)) else (if v < 14 then (if v < 13 then 3 else 3) else (if v < 15 then -2 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 1) else (if v < 19 then 0 else 2)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then 0 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 0) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then -2 else 2) else (if v < 31 then -1 else -1)))))
private def pks_sb8_r2 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 2) else (if v < 3 then 2 else 0)) else (if v < 6 then (if v < 5 then -1 else -1) else (if v < 7 then 1 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 0) else (if v < 11 then 2 else 0)) else (if v < 14 then (if v < 13 then -1 else -1) else (if v < 15 then 3 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else -1) else (if v < 19 then 1 else -1)) else (if v < 22 then (if v < 21 then 2 else -2) else (if v < 23 then -2 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then -2 else 2) else (if v < 31 then 0 else 2)))))
private def pks_sb8_r3 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else -1) else (if v < 3 then -1 else 0)) else (if v < 6 then (if v < 5 then 0 else -3) else (if v < 7 then 1 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 3) else (if v < 11 then 1 else 0)) else (if v < 14 then (if v < 13 then 0 else -1) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else -1) else (if v < 19 then 1 else 0)) else (if v < 22 then (if v < 21 then 0 else 3) else (if v < 23 then 1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 3) else (if v < 27 then -1 else 0)) else (if v < 30 then (if v < 29 then 0 else 1) else (if v < 31 then 1 else 2)))))
private def pks_sb8_r4 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 0) else (if v < 3 then 0 else 0)) else (if v < 6 then (if v < 5 then 1 else -1) else (if v < 7 then -1 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 4 else 0) else (if v < 11 then 0 else -2)) else (if v < 14 then (if v < 13 then -1 else -1) else (if v < 15 then -1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 0) else (if v < 19 then -2 else 2)) else (if v < 22 then (if v < 21 then -1 else 1) else (if v < 23 then -1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 0) else (if v < 27 then 2 else 0)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then 3 else 1)))))
private def pks_sb8_r5 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else -1) else (if v < 3 then -1 else 0)) else (if v < 6 then (if v < 5 then 0 else 1) else (if v < 7 then -1 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 3) else (if v < 11 then -1 else 0)) else (if v < 14 then (if v < 13 then 0 else 1) else (if v < 15 then 3 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -3 else 0) else (if v < 19 then -2 else 1)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then 0 else 3))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 0) else (if v < 27 then -2 else 1)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then 0 else -1)))))
private def pks_sb8_r6 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else -1) else (if v < 3 then 0 else 3)) else (if v < 6 then (if v < 5 then 1 else 0) else (if v < 7 then 1 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 0) else (if v < 11 then 1 else 0)) else (if v < 14 then (if v < 13 then 2 else -3) else (if v < 15 then 2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 0) else (if v < 19 then -1 else 0)) else (if v < 22 then (if v < 21 then 0 else 1) else (if v < 23 then 0 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else -1) else (if v < 27 then 2 else 3)) else (if v < 30 then (if v < 29 then -1 else 0) else (if v < 31 then -1 else -2)))))
private def pks_sb8_r7 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else 0) else (if v < 3 then -1 else 1)) else (if v < 6 then (if v < 5 then 0 else 0) else (if v < 7 then 1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -3) else (if v < 11 then 0 else 0)) else (if v < 14 then (if v < 13 then -1 else 1) else (if v < 15 then 2 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 0) else (if v < 19 then 1 else 3)) else (if v < 22 then (if v < 21 then 0 else 0) else (if v < 23 then -1 else 3))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else -1) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 1 else 3) else (if v < 31 then -2 else 0)))))
private def pks_sb8_r8 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 1) else (if v < 3 then -3 else 2)) else (if v < 6 then (if v < 5 then 2 else 1) else (if v < 7 then 3 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 0) else (if v < 11 then 0 else 1)) else (if v < 14 then (if v < 13 then 1 else 0) else (if v < 15 then -2 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -2) else (if v < 19 then 0 else -1)) else (if v < 22 then (if v < 21 then 1 else -2) else (if v < 23 then 2 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 1) else (if v < 27 then -1 else -2)) else (if v < 30 then (if v < 29 then 0 else 1) else (if v < 31 then 1 else 0)))))
private def pks_sb8_r9 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 2) else (if v < 3 then 0 else 0)) else (if v < 6 then (if v < 5 then -1 else -1) else (if v < 7 then -3 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then -1 else 1)) else (if v < 14 then (if v < 13 then 0 else 2) else (if v < 15 then 0 else -2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 4 else 0) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then 1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -1) else (if v < 27 then -1 else 1)) else (if v < 30 then (if v < 29 then -2 else 0) else (if v < 31 then 0 else 2)))))
private def pks_sb8_r10 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else -4) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then 0 else 0) else (if v < 7 then -1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else -2) else (if v < 11 then -1 else 1)) else (if v < 14 then (if v < 13 then 0 else 2) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else -2) else (if v < 19 then 1 else 1)) else (if v < 22 then (if v < 21 then 0 else 0) else (if v < 23 then 1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else 2) else (if v < 27 then 1 else -1)) else (if v < 30 then (if v < 29 then 2 else 0) else (if v < 31 then 1 else 1)))))
private def pks_sb8_r11 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else -1) else (if v < 3 then 0 else 1)) else (if v < 6 then (if v < 5 then 1 else 0) else (if v < 7 then 1 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 1) else (if v < 11 then 2 else 3)) else (if v < 14 then (if v < 13 then -1 else 2) else (if v < 15 then -1 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 0) else (if v < 19 then -1 else 2)) else (if v < 22 then (if v < 21 then 2 else -1) else (if v < 23 then -2 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 0) else (if v < 27 then -1 else 2)) else (if v < 30 then (if v < 29 then -2 else -1) else (if v < 31 then 2 else -1)))))
private def pks_sb8_r12 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else 0) else (if v < 3 then 1 else 1)) else (if v < 6 then (if v < 5 then 2 else 2) else (if v < 7 then -1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 2) else (if v < 11 then 1 else -3)) else (if v < 14 then (if v < 13 then 2 else 2) else (if v < 15 then 1 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -1) else (if v < 19 then 2 else -2)) else (if v < 22 then (if v < 21 then -1 else -1) else (if v < 23 then -2 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else -1) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then 2 else 0)))))
private def pks_sb8_r13 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else 1) else (if v < 3 then -2 else 1)) else (if v < 6 then (if v < 5 then 1 else 2) else (if v < 7 then -3 else -2))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 1) else (if v < 11 then 0 else 1)) else (if v < 14 then (if v < 13 then 1 else 0) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then 0 else 1)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then 1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 3) else (if v < 27 then 4 else -1)) else (if v < 30 then (if v < 29 then -1 else 0) else (if v < 31 then -1 else 0)))))
private def pks_sb8_r14 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then -2 else 1) else (if v < 3 then 3 else 0)) else (if v < 6 then (if v < 5 then 0 else -1) else (if v < 7 then 1 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 0) else (if v < 11 then 0 else -1)) else (if v < 14 then (if v < 13 then -1 else 0) else (if v < 15 then 0 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then -3 else 0)) else (if v < 22 then (if v < 21 then 2 else -1) else (if v < 23 then 3 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 0) else (if v < 27 then 2 else -1)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then 2 else -1)))))
private def pks_sb8_r15 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 2 else 0) else (if v < 3 then 0 else 2)) else (if v < 6 then (if v < 5 then -1 else 1) else (if v < 7 then -1 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then 3 else 1)) else (if v < 14 then (if v < 13 then -2 else 0) else (if v < 15 then 0 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 3) else (if v < 19 then 1 else -1)) else (if v < 22 then (if v < 21 then -2 else 0) else (if v < 23 then 0 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else 0) else (if v < 27 then 0 else -2)) else (if v < 30 then (if v < 29 then 1 else -1) else (if v < 31 then 1 else -1)))))
private def pks_sb8_r16 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 1 else -1)) else (if v < 6 then (if v < 5 then -1 else -1) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 2) else (if v < 11 then -1 else 3)) else (if v < 14 then (if v < 13 then 1 else -1) else (if v < 15 then -2 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 0) else (if v < 19 then 3 else -1)) else (if v < 22 then (if v < 21 then 1 else -1) else (if v < 23 then 0 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else -2) else (if v < 27 then 3 else 1)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then 0 else 0)))))
private def pks_sb8_r17 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 3) else (if v < 3 then 0 else 1)) else (if v < 6 then (if v < 5 then 2 else -1) else (if v < 7 then 0 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then -2 else 1) else (if v < 11 then 0 else 1)) else (if v < 14 then (if v < 13 then 0 else 1) else (if v < 15 then 0 else 3)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else -2) else (if v < 19 then -1 else 0)) else (if v < 22 then (if v < 21 then -1 else 0) else (if v < 23 then 1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else -2) else (if v < 27 then 1 else 2)) else (if v < 30 then (if v < 29 then 3 else 0) else (if v < 31 then -1 else 2)))))
private def pks_sb8_r18 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 2)) else (if v < 6 then (if v < 5 then 1 else -2) else (if v < 7 then 0 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 3 else 0) else (if v < 11 then -2 else -1)) else (if v < 14 then (if v < 13 then 0 else 1) else (if v < 15 then 1 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 2) else (if v < 19 then 2 else -1)) else (if v < 22 then (if v < 21 then 2 else -1) else (if v < 23 then 1 else -2))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 1) else (if v < 27 then -1 else 0)) else (if v < 30 then (if v < 29 then 1 else -2) else (if v < 31 then -2 else -1)))))
private def pks_sb8_r19 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 0 else -2)) else (if v < 6 then (if v < 5 then 0 else 4) else (if v < 7 then 0 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 1) else (if v < 11 then -1 else -1)) else (if v < 14 then (if v < 13 then -1 else -3) else (if v < 15 then -1 else 3)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 0) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then 2 else 0) else (if v < 23 then 0 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then -1 else 1)) else (if v < 30 then (if v < 29 then 1 else 1) else (if v < 31 then -1 else 1)))))
private def pks_sb8_r20 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -1 else 0)) else (if v < 6 then (if v < 5 then -1 else 0) else (if v < 7 then 2 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 2) else (if v < 11 then 0 else -1)) else (if v < 14 then (if v < 13 then 0 else -1) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then 3 else 4)) else (if v < 22 then (if v < 21 then -1 else 0) else (if v < 23 then 2 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 3 else -2) else (if v < 27 then 0 else -1)) else (if v < 30 then (if v < 29 then 0 else -1) else (if v < 31 then 1 else 0)))))
private def pks_sb8_r21 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then 0 else 0)) else (if v < 6 then (if v < 5 then 0 else 2) else (if v < 7 then 2 else 2))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -1) else (if v < 11 then -3 else 1)) else (if v < 14 then (if v < 13 then -1 else 1) else (if v < 15 then 1 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else -1) else (if v < 19 then 1 else -1)) else (if v < 22 then (if v < 21 then -1 else 3) else (if v < 23 then -1 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 0) else (if v < 27 then 2 else 0)) else (if v < 30 then (if v < 29 then -2 else -2) else (if v < 31 then 2 else 0)))))
private def pks_sb8_r22 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 2) else (if v < 3 then 1 else -1)) else (if v < 6 then (if v < 5 then -3 else 1) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 0) else (if v < 11 then 3 else 1)) else (if v < 14 then (if v < 13 then 1 else 1) else (if v < 15 then 0 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else -3) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then 0 else 2) else (if v < 23 then 1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 2 else 0) else (if v < 31 then -1 else -3)))))
private def pks_sb8_r23 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then -2 else 1)) else (if v < 6 then (if v < 5 then -2 else 1) else (if v < 7 then 0 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -1) else (if v < 11 then 0 else 1)) else (if v < 14 then (if v < 13 then 0 else 1) else (if v < 15 then 0 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else 3) else (if v < 19 then 0 else -1)) else (if v < 22 then (if v < 21 then 2 else 1) else (if v < 23 then 0 else -3))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else -1) else (if v < 27 then 0 else 1)) else (if v < 30 then (if v < 29 then 2 else 3) else (if v < 31 then 2 else 1)))))
private def pks_sb8_r24 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -2) else (if v < 3 then 0 else -2)) else (if v < 6 then (if v < 5 then 0 else 2) else (if v < 7 then 2 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 2 else 0) else (if v < 11 then 2 else 0)) else (if v < 14 then (if v < 13 then 0 else 2) else (if v < 15 then 2 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 1) else (if v < 19 then -1 else -1)) else (if v < 22 then (if v < 21 then -1 else -1) else (if v < 23 then 3 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else -1) else (if v < 27 then 1 else 1)) else (if v < 30 then (if v < 29 then -1 else -1) else (if v < 31 then -1 else 3)))))
private def pks_sb8_r25 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 0)) else (if v < 6 then (if v < 5 then -1 else 0) else (if v < 7 then 0 else -1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -1) else (if v < 11 then -1 else 0)) else (if v < 14 then (if v < 13 then 1 else 0) else (if v < 15 then 0 else 1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 1) else (if v < 19 then 1 else 0)) else (if v < 22 then (if v < 21 then -3 else -2) else (if v < 23 then 2 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then 0 else 3) else (if v < 27 then -1 else 4)) else (if v < 30 then (if v < 29 then -1 else 2) else (if v < 31 then 2 else -1)))))
private def pks_sb8_r26 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else -1) else (if v < 3 then 2 else 1)) else (if v < 6 then (if v < 5 then 0 else 1) else (if v < 7 then 2 else -5))) else (if v < 12 then (if v < 10 then (if v < 9 then -1 else 0) else (if v < 11 then -1 else 0)) else (if v < 14 then (if v < 13 then 1 else 0) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 2 else 1) else (if v < 19 then 0 else -1)) else (if v < 22 then (if v < 21 then 2 else 3) else (if v < 23 then 0 else 1))) else (if v < 28 then (if v < 26 then (if v < 25 then -1 else 0) else (if v < 27 then -1 else 0)) else (if v < 30 then (if v < 29 then 1 else 0) else (if v < 31 then 1 else 0)))))
private def pks_sb8_r27 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 3 else 1)) else (if v < 6 then (if v < 5 then 3 else 1) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else 1) else (if v < 11 then 0 else 2)) else (if v < 14 then (if v < 13 then -2 else 0) else (if v < 15 then -1 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 1) else (if v < 19 then 0 else 0)) else (if v < 22 then (if v < 21 then -2 else 2) else (if v < 23 then 1 else -1))) else (if v < 28 then (if v < 26 then (if v < 25 then 2 else 0) else (if v < 27 then -1 else -1)) else (if v < 30 then (if v < 29 then -1 else 3) else (if v < 31 then -2 else 0)))))
private def pks_sb8_r28 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 2 else -1)) else (if v < 6 then (if v < 5 then 2 else 1) else (if v < 7 then -2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -2) else (if v < 11 then 1 else 2)) else (if v < 14 then (if v < 13 then 3 else -2) else (if v < 15 then 1 else 0)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -1 else 0) else (if v < 19 then 1 else 2)) else (if v < 22 then (if v < 21 then 1 else 0) else (if v < 23 then 1 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then -2 else -1) else (if v < 27 then -2 else -1)) else (if v < 30 then (if v < 29 then 0 else -1) else (if v < 31 then 2 else 1)))))
private def pks_sb8_r29 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then 1 else 3)) else (if v < 6 then (if v < 5 then -1 else 1) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 1 else -1) else (if v < 11 then 2 else -2)) else (if v < 14 then (if v < 13 then 0 else 0) else (if v < 15 then -3 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then -2 else 0) else (if v < 19 then 1 else 1)) else (if v < 22 then (if v < 21 then 1 else 1) else (if v < 23 then 0 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 1) else (if v < 27 then 0 else 2)) else (if v < 30 then (if v < 29 then 0 else -2) else (if v < 31 then -1 else 3)))))
private def pks_sb8_r30 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 0) else (if v < 3 then -2 else -2)) else (if v < 6 then (if v < 5 then 2 else -2) else (if v < 7 then 0 else 0))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else -2) else (if v < 11 then 2 else 0)) else (if v < 14 then (if v < 13 then 2 else 0) else (if v < 15 then 0 else 2)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 0 else 2) else (if v < 19 then 0 else -2)) else (if v < 22 then (if v < 21 then 0 else 2) else (if v < 23 then 0 else 2))) else (if v < 28 then (if v < 26 then (if v < 25 then 4 else 0) else (if v < 27 then 0 else 0)) else (if v < 30 then (if v < 29 then 0 else 0) else (if v < 31 then 0 else 0)))))
private def pks_sb8_r31 (v : Nat) : Int := (if v < 16 then (if v < 8 then (if v < 4 then (if v < 2 then (if v < 1 then 0 else 1) else (if v < 3 then 1 else 0)) else (if v < 6 then (if v < 5 then -1 else 0) else (if v < 7 then 2 else 1))) else (if v < 12 then (if v < 10 then (if v < 9 then 0 else 1) else (if v < 11 then -1 else 2)) else (if v < 14 then (if v < 13 then 3 else 0) else (if v < 15 then 0 else -1)))) else (if v < 24 then (if v < 20 then (if v < 18 then (if v < 17 then 1 else 2) else (if v < 19 then -2 else 1)) else (if v < 22 then (if v < 21 then -2 else -1) else (if v < 23 then -3 else 0))) else (if v < 28 then (if v < 26 then (if v < 25 then 1 else 2) else (if v < 27 then 0 else -1)) else (if v < 30 then (if v < 29 then 2 else -1) else (if v < 31 then -1 else 2)))))
def pks_k32_sb8_tab (u v : Fin 32) : Int :=
  (if u.val < 16 then (if u.val < 8 then (if u.val < 4 then (if u.val < 2 then (if u.val < 1 then pks_sb8_r0 v.val else pks_sb8_r1 v.val) else (if u.val < 3 then pks_sb8_r2 v.val else pks_sb8_r3 v.val)) else (if u.val < 6 then (if u.val < 5 then pks_sb8_r4 v.val else pks_sb8_r5 v.val) else (if u.val < 7 then pks_sb8_r6 v.val else pks_sb8_r7 v.val))) else (if u.val < 12 then (if u.val < 10 then (if u.val < 9 then pks_sb8_r8 v.val else pks_sb8_r9 v.val) else (if u.val < 11 then pks_sb8_r10 v.val else pks_sb8_r11 v.val)) else (if u.val < 14 then (if u.val < 13 then pks_sb8_r12 v.val else pks_sb8_r13 v.val) else (if u.val < 15 then pks_sb8_r14 v.val else pks_sb8_r15 v.val)))) else (if u.val < 24 then (if u.val < 20 then (if u.val < 18 then (if u.val < 17 then pks_sb8_r16 v.val else pks_sb8_r17 v.val) else (if u.val < 19 then pks_sb8_r18 v.val else pks_sb8_r19 v.val)) else (if u.val < 22 then (if u.val < 21 then pks_sb8_r20 v.val else pks_sb8_r21 v.val) else (if u.val < 23 then pks_sb8_r22 v.val else pks_sb8_r23 v.val))) else (if u.val < 28 then (if u.val < 26 then (if u.val < 25 then pks_sb8_r24 v.val else pks_sb8_r25 v.val) else (if u.val < 27 then pks_sb8_r26 v.val else pks_sb8_r27 v.val)) else (if u.val < 30 then (if u.val < 29 then pks_sb8_r28 v.val else pks_sb8_r29 v.val) else (if u.val < 31 then pks_sb8_r30 v.val else pks_sb8_r31 v.val)))))
/-- Precomputed `O(1)` lookup table for `pks_gf32_inv` on `F_32`. -/
def pks_gf32_inv_tab (x : Fin 32) : Fin 32 :=
  match x.val with
  | 0 => ⟨0, by omega⟩ | 1 => ⟨1, by omega⟩ | 2 => ⟨18, by omega⟩ | 3 => ⟨28, by omega⟩
  | 4 => ⟨9, by omega⟩ | 5 => ⟨23, by omega⟩ | 6 => ⟨14, by omega⟩ | 7 => ⟨12, by omega⟩
  | 8 => ⟨22, by omega⟩ | 9 => ⟨4, by omega⟩ | 10 => ⟨25, by omega⟩ | 11 => ⟨16, by omega⟩
  | 12 => ⟨7, by omega⟩ | 13 => ⟨15, by omega⟩ | 14 => ⟨6, by omega⟩ | 15 => ⟨13, by omega⟩
  | 16 => ⟨11, by omega⟩ | 17 => ⟨24, by omega⟩ | 18 => ⟨2, by omega⟩ | 19 => ⟨29, by omega⟩
  | 20 => ⟨30, by omega⟩ | 21 => ⟨26, by omega⟩ | 22 => ⟨8, by omega⟩ | 23 => ⟨5, by omega⟩
  | 24 => ⟨17, by omega⟩ | 25 => ⟨10, by omega⟩ | 26 => ⟨21, by omega⟩ | 27 => ⟨31, by omega⟩
  | 28 => ⟨3, by omega⟩ | 29 => ⟨19, by omega⟩ | 30 => ⟨20, by omega⟩ | _ => ⟨27, by omega⟩

theorem pks_gf32_inv_eq_tab : ∀ x : Fin 32, pks_gf32_inv x = pks_gf32_inv_tab x := by
  have hb : pks_all32 (fun x => decide (pks_gf32_inv x = pks_gf32_inv_tab x)) = true := by decide
  exact fun x => of_decide_eq_true (pks_of_all32 hb x)

/-- Fast `O(1)`-lookup sum equivalent to `pks_kloosterman32_base`. -/
def pks_kloosterman32_base_fast (u v : Fin 32) : Int :=
  pks_sum32 (fun x : Fin 32 => bsign (xor (pks_bitDot5 u x) (pks_bitDot5 v (pks_gf32_inv_tab x))))

/-- Fast `O(1)`-lookup sum equivalent to `pks_kloosterman32_semibent`. -/
def pks_kloosterman32_semibent_fast (u v : Fin 32) : Int :=
  pks_sum32 (fun x : Fin 32 =>
    bsign (xor (xor (pks_bitDot5 u x) (pks_semiBent5 x))
               (pks_bitDot5 v (pks_gf32_inv_tab x))))

theorem pks_kloosterman32_base_eq_tab :
    ∀ u v : Fin 32, pks_kloosterman32_base u v = 4 * pks_k32_base8_tab u v := by
  have hfast : ∀ u v : Fin 32, pks_kloosterman32_base u v = pks_kloosterman32_base_fast u v := by
    intro u v; unfold pks_kloosterman32_base pks_kloosterman32_base_fast
    rw [← pks_finSum32_eq_sum32]
    apply finSum_congr; intro x; rw [pks_gf32_inv_eq_tab x]
  have htabb : pks_all32_2 (fun u v => decide (pks_kloosterman32_base_fast u v = 4 * pks_k32_base8_tab u v)) = true := by
    decide
  intro u v; rw [hfast u v, of_decide_eq_true (pks_of_all32_2 htabb u v)]

theorem pks_kloosterman32_semibent_eq_tab :
    ∀ u v : Fin 32, pks_kloosterman32_semibent u v = 4 * pks_k32_sb8_tab u v := by
  have hfast : ∀ u v : Fin 32, pks_kloosterman32_semibent u v = pks_kloosterman32_semibent_fast u v := by
    intro u v; unfold pks_kloosterman32_semibent pks_kloosterman32_semibent_fast
    rw [← pks_finSum32_eq_sum32]
    apply finSum_congr; intro x; rw [pks_gf32_inv_eq_tab x]
  have htabb : pks_all32_2 (fun u v => decide (pks_kloosterman32_semibent_fast u v = 4 * pks_k32_sb8_tab u v)) = true := by
    decide
  intro u v; rw [hfast u v, of_decide_eq_true (pks_of_all32_2 htabb u v)]

private def pks_vec5 (a : Fin 32) : Fin 5 → Bool
  | ⟨0, _⟩ => (a.val % 2) == 1
  | ⟨1, _⟩ => ((a.val / 2) % 2) == 1
  | ⟨2, _⟩ => ((a.val / 4) % 2) == 1
  | ⟨3, _⟩ => ((a.val / 8) % 2) == 1
  | _ => ((a.val / 16) % 2) == 1

private theorem pks_bitDot5_eq_bitVecDot :
    ∀ a x : Fin 32, pks_bitDot5 a x = bitVecDot (pks_vec5 a) (pks_vec5 x) := by
  have hb : pks_all32_2 (fun a x => decide (pks_bitDot5 a x = bitVecDot (pks_vec5 a) (pks_vec5 x))) = true := by
    decide
  exact fun a x => of_decide_eq_true (pks_of_all32_2 hb a x)

private theorem pks_vec5_xor32 :
    ∀ a b : Fin 32, pks_vec5 (pks_xor32 a b) = vecXor (pks_vec5 a) (pks_vec5 b) := by
  have hb : pks_all32_2 (fun a b =>
    let lhs := pks_vec5 (pks_xor32 a b)
    let rhs := vecXor (pks_vec5 a) (pks_vec5 b)
    decide (lhs ⟨0, by decide⟩ = rhs ⟨0, by decide⟩) &&
    decide (lhs ⟨1, by decide⟩ = rhs ⟨1, by decide⟩) &&
    decide (lhs ⟨2, by decide⟩ = rhs ⟨2, by decide⟩) &&
    decide (lhs ⟨3, by decide⟩ = rhs ⟨3, by decide⟩) &&
    decide (lhs ⟨4, by decide⟩ = rhs ⟨4, by decide⟩)) = true := by decide
  intro a b
  have hab := pks_of_all32_2 hb a b
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hab
  funext ⟨k, hk⟩
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk5 with rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true hab.1.1.1.1
  · exact of_decide_eq_true hab.1.1.1.2
  · exact of_decide_eq_true hab.1.1.2
  · exact of_decide_eq_true hab.1.2
  · exact of_decide_eq_true hab.2

theorem pks_kloosterman32_pure_eq_shift :
    ∀ α u v : Fin 32,
      pks_kloosterman32_pure α u v = pks_kloosterman32_base (pks_xor32 u (pks_traceVec32 α)) v := by
  have htr : ∀ α x : Fin 32,
      pks_gf32_trace (pks_gf32_mul α x) = pks_bitDot5 (pks_traceVec32 α) x :=
    pks_gf32_inv_involutive.2.2.2
  have hxor : ∀ a b x : Fin 32,
      xor (pks_bitDot5 a x) (pks_bitDot5 b x) = pks_bitDot5 (pks_xor32 a b) x := by
    intro a b x
    rw [pks_bitDot5_eq_bitVecDot a x, pks_bitDot5_eq_bitVecDot b x,
        pks_bitDot5_eq_bitVecDot (pks_xor32 a b) x, pks_vec5_xor32 a b,
        f2DotVec_xor_left]
  intro α u v
  unfold pks_kloosterman32_pure pks_kloosterman32_base
  apply finSum_congr; intro x
  rw [htr α x, hxor u (pks_traceVec32 α) x]

/-- Exact orthogonality `(8 W)(8 W)^T = 64 I_{32}` of both `W_base` and `W_sb` on `F_32`,
    exact odd-`p` Weil bound `|32 (W_α)_{u, v}| ≤ 12` (`≤ 1 + 2 √32`) on every off-spike entry,
    and strict zero-spike entry bound `|32 (W_sb)_{u, v}| ≤ 20 < 32` everywhere. -/
theorem pks_kloosterman32_orth_and_weil :
    (∀ i j : Fin 32,
      finSum (fun k : Fin 32 => pks_k32_base8_tab i k * pks_k32_base8_tab j k) =
        if i = j then 64 else 0) ∧
    (∀ i j : Fin 32,
      finSum (fun k : Fin 32 => pks_k32_sb8_tab i k * pks_k32_sb8_tab j k) =
        if i = j then 64 else 0) ∧
    (∀ α u v : Fin 32,
      (u ≠ pks_traceVec32 α ∨ v.val ≠ 0) →
      w3ef_abs (pks_kloosterman32_pure α u v) ≤ 12) ∧
    (∀ u v : Fin 32, w3ef_abs (pks_kloosterman32_semibent u v) ≤ 20) := by
  have h1b : pks_all32_2 (fun i j =>
      decide (pks_sum32 (fun k : Fin 32 => pks_k32_base8_tab i k * pks_k32_base8_tab j k) =
        if i = j then 64 else 0)) = true := by decide
  have h2b : pks_all32_2 (fun i j =>
      decide (pks_sum32 (fun k : Fin 32 => pks_k32_sb8_tab i k * pks_k32_sb8_tab j k) =
        if i = j then 64 else 0)) = true := by decide
  have hbase_weil_b : pks_all32_2 (fun u v =>
      (decide (u.val = 0) && decide (v.val = 0)) || decide (w3ef_abs (pks_k32_base8_tab u v) ≤ 3)) = true := by
    decide
  have hsb_bound_b : pks_all32_2 (fun u v => decide (w3ef_abs (pks_k32_sb8_tab u v) ≤ 5)) = true := by
    decide
  have hnz_b : pks_all32_2 (fun a b => decide (a = b) || decide ((pks_xor32 a b).val ≠ 0)) = true := by
    decide
  refine ⟨fun i j => by rw [pks_finSum32_eq_sum32]; exact of_decide_eq_true (pks_of_all32_2 h1b i j),
          fun i j => by rw [pks_finSum32_eq_sum32]; exact of_decide_eq_true (pks_of_all32_2 h2b i j),
          ?_, ?_⟩
  · intro α u v hne
    rw [pks_kloosterman32_pure_eq_shift, pks_kloosterman32_base_eq_tab, w3ef_abs_mul]
    have h4 : w3ef_abs 4 = 4 := rfl
    rw [h4]
    have hne' : (pks_xor32 u (pks_traceVec32 α)).val ≠ 0 ∨ v.val ≠ 0 := by
      cases hne with
      | inl hu =>
          left
          have hx := pks_of_all32_2 hnz_b u (pks_traceVec32 α)
          rw [Bool.or_eq_true] at hx
          rcases hx with heq | hnz
          · exact absurd (of_decide_eq_true heq) hu
          · exact of_decide_eq_true hnz
      | inr hv => exact Or.inr hv
    have hbw := pks_of_all32_2 hbase_weil_b (pks_xor32 u (pks_traceVec32 α)) v
    rw [Bool.or_eq_true] at hbw
    rcases hbw with hzz | hle3
    · rw [Bool.and_eq_true] at hzz
      rcases hne' with hnu | hnv
      · exact absurd (of_decide_eq_true hzz.1) hnu
      · exact absurd (of_decide_eq_true hzz.2) hnv
    · have hb := of_decide_eq_true hle3
      omega
  · intro u v
    rw [pks_kloosterman32_semibent_eq_tab, w3ef_abs_mul]
    have h4 : w3ef_abs 4 = 4 := rfl
    rw [h4]
    have hb := of_decide_eq_true (pks_of_all32_2 hsb_bound_b u v)
    omega

/-- Principal `4 × 4` submatrix action `(Π_B W Π_B) w` on `Fin 32`. -/
def pks_subMatVec4_32 (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (w : Fin 4 → Int) (i : Fin 4) : Int :=
  finSum (fun j : Fin 4 => W (B i) (B j) * w j)

/-- Gram matrix `G(W, B)_{j, l} = ∑_{i : Fin 4} W(B i, B j) · W(B i, B l)` on `Fin 32`. -/
def pks_subGram4_32 (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32) : Fin 4 → Fin 4 → Int :=
  fun j l => finSum (fun i : Fin 4 => W (B i) (B j) * W (B i) (B l))

theorem pks_normSq4_subMatVec4_32 (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (w : Fin 4 → Int) :
    sek_normSq4 (pks_subMatVec4_32 W B w) = sek_quad4 (pks_subGram4_32 W B) w := by
  unfold sek_normSq4 pks_subMatVec4_32 sek_quad4 pks_subGram4_32
  simp only [finSum, Fin.castSucc, Fin.last]
  poly_ring_r

/-- Exact scaled Gram deficit matrix `num · I_4 - den · G(W, B)` on `Fin 32`. -/
def pks_deficitMat4_32 (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (num den : Int) : Fin 4 → Fin 4 → Int :=
  fun i j => (if i.val == j.val then num else 0) - den * pks_subGram4_32 W B i j

theorem pks_deficitMat4_32_symm (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (num den : Int) (i j : Fin 4) :
    pks_deficitMat4_32 W B num den i j = pks_deficitMat4_32 W B num den j i := by
  unfold pks_deficitMat4_32 pks_subGram4_32
  have h1 : ∀ a b : Fin 4, (a.val == b.val) = (b.val == a.val) := by decide
  have h2 : finSum (fun k : Fin 4 => W (B k) (B i) * W (B k) (B j)) =
      finSum (fun k : Fin 4 => W (B k) (B j) * W (B k) (B i)) := by
    apply finSum_congr; intro k; exact mul_comm _ _
  rw [h1 i j, h2]

/-- Sylvester-Lagrange operator norm bound on `Fin 32` reusing `sek_quad4_nonneg_of_sylvester`. -/
theorem pks_submat_bound_of_sylvester_32 (W : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (num den : Int)
    (hpos : sek_sylvester4_pos (pks_deficitMat4_32 W B num den) = true) (w : Fin 4 → Int) :
    den * sek_normSq4 (pks_subMatVec4_32 W B w) ≤ num * sek_normSq4 w := by
  have hq := sek_quad4_nonneg_of_sylvester (pks_deficitMat4_32_symm W B num den) hpos w
  have hdiff : sek_quad4 (pks_deficitMat4_32 W B num den) w =
      num * sek_normSq4 w - den * sek_normSq4 (pks_subMatVec4_32 W B w) := by
    rw [pks_normSq4_subMatVec4_32]
    unfold sek_quad4 pks_deficitMat4_32 sek_normSq4
    simp only [finSum, Fin.castSucc, Fin.last, Fin.val_mk]
    let g := pks_subGram4_32 W B
    change (((0 + (0 + w 0 * (num - den * g 0 0) * w 0 +
                       w 0 * (0 - den * g 0 1) * w 1 +
                       w 0 * (0 - den * g 0 2) * w 2 +
                       w 0 * (0 - den * g 0 3) * w 3)) +
            (0 + w 1 * (0 - den * g 1 0) * w 0 +
                 w 1 * (num - den * g 1 1) * w 1 +
                 w 1 * (0 - den * g 1 2) * w 2 +
                 w 1 * (0 - den * g 1 3) * w 3)) +
            (0 + w 2 * (0 - den * g 2 0) * w 0 +
                 w 2 * (0 - den * g 2 1) * w 1 +
                 w 2 * (num - den * g 2 2) * w 2 +
                 w 2 * (0 - den * g 2 3) * w 3)) +
            (0 + w 3 * (0 - den * g 3 0) * w 0 +
                 w 3 * (0 - den * g 3 1) * w 1 +
                 w 3 * (0 - den * g 3 2) * w 2 +
                 w 3 * (num - den * g 3 3) * w 3) =
      num * (0 + w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) -
      den * ((((0 + (0 + w 0 * g 0 0 * w 0 + w 0 * g 0 1 * w 1 + w 0 * g 0 2 * w 2 + w 0 * g 0 3 * w 3)) +
               (0 + w 1 * g 1 0 * w 0 + w 1 * g 1 1 * w 1 + w 1 * g 1 2 * w 2 + w 1 * g 1 3 * w 3)) +
               (0 + w 2 * g 2 0 * w 0 + w 2 * g 2 1 * w 1 + w 2 * g 2 2 * w 2 + w 2 * g 2 3 * w 3)) +
               (0 + w 3 * g 3 0 * w 0 + w 3 * g 3 1 * w 1 + w 3 * g 3 2 * w 2 + w 3 * g 3 3 * w 3))
    poly_ring_r
  rw [hdiff] at hq
  exact Int.le_of_sub_nonneg hq

/-- Reindexing `B : Fin 4 → Fin 32` by a bijection `π : Fin 4 → Fin 4` preserves the bound. -/
theorem pks_submat_bound_of_perm_32 (W : Fin 32 → Fin 32 → Int)
    (B1 B2 : Fin 4 → Fin 32) (π πInv : Fin 4 → Fin 4)
    (hL : ∀ i, πInv (π i) = i) (hR : ∀ j, π (πInv j) = j)
    (hB : ∀ i, B1 i = B2 (π i))
    (num den : Int)
    (hbound : ∀ w : Fin 4 → Int,
      den * sek_normSq4 (pks_subMatVec4_32 W B2 w) ≤ num * sek_normSq4 w) :
    ∀ w : Fin 4 → Int,
      den * sek_normSq4 (pks_subMatVec4_32 W B1 w) ≤ num * sek_normSq4 w := by
  have hfinSum_bij : ∀ (g : Fin 4 → Int),
      finSum (fun i : Fin 4 => g (π i)) = finSum g := by
    intro g
    have h1 : finSum (fun i : Fin 4 => g (π i)) =
        finSum (fun i : Fin 4 => finSum (fun j : Fin 4 => if j = π i then g j else 0)) := by
      apply finSum_congr; intro i
      have hpt : (fun j : Fin 4 => if j = π i then g j else 0) =
          (fun j : Fin 4 => if j = π i then g (π i) else 0) := by
        funext j
        by_cases hj : j = π i
        · subst hj; rfl
        · simp only [hj, ↓reduceIte]
      rw [hpt, finSum_single]
    rw [h1, finSum_comm]
    apply finSum_congr; intro j
    have h2 : (fun i : Fin 4 => if j = π i then g j else 0) =
        (fun i : Fin 4 => if i = πInv j then g j else 0) := by
      funext i
      by_cases hi : i = πInv j
      · subst hi; simp only [hR j, ↓reduceIte]
      · have hne : j ≠ π i := fun heq => hi (by rw [heq, hL i])
        simp only [hi, hne, ↓reduceIte]
    rw [h2, finSum_single]
  intro w
  let w' : Fin 4 → Int := fun j => w (πInv j)
  have hnorm_w : sek_normSq4 w = sek_normSq4 w' := by
    unfold sek_normSq4
    have hc : (fun i : Fin 4 => w i * w i) = (fun i : Fin 4 => w' (π i) * w' (π i)) := by
      funext i; dsimp only [w']; rw [hL i]
    rw [hc]; exact hfinSum_bij (fun j => w' j * w' j)
  have hmv : ∀ i : Fin 4, pks_subMatVec4_32 W B1 w i = pks_subMatVec4_32 W B2 w' (π i) := by
    intro i; unfold pks_subMatVec4_32; rw [hB i]
    have hc : (fun j : Fin 4 => W (B2 (π i)) (B1 j) * w j) =
        (fun j : Fin 4 => W (B2 (π i)) (B2 (π j)) * w' (π j)) := by
      funext j; dsimp only [w']; rw [hB j, hL j]
    rw [hc]; exact hfinSum_bij (fun l => W (B2 (π i)) (B2 l) * w' l)
  have hnorm_mv : sek_normSq4 (pks_subMatVec4_32 W B1 w) = sek_normSq4 (pks_subMatVec4_32 W B2 w') := by
    unfold sek_normSq4
    have hc : (fun i : Fin 4 => pks_subMatVec4_32 W B1 w i * pks_subMatVec4_32 W B1 w i) =
        (fun i : Fin 4 => pks_subMatVec4_32 W B2 w' (π i) * pks_subMatVec4_32 W B2 w' (π i)) := by
      funext i; rw [hmv i]
    rw [hc]; exact hfinSum_bij (fun j => pks_subMatVec4_32 W B2 w' j * pks_subMatVec4_32 W B2 w' j)
  rw [hnorm_mv, hnorm_w]
  exact hbound w'

/-- Linear 2-plane `{0, u, v, u ⊕ v}` in `F_2^5`. -/
def pks_lin2Plane32 (u v : Fin 32) : Fin 4 → Fin 32
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => u
  | ⟨2, _⟩ => v
  | ⟨3, _⟩ => pks_xor32 u v

/-- Canonical strictly ascending linear 2-plane predicate (selects all 155 distinct
    linear 2-planes in `F_2^5`). -/
def pks_isCanonLin2_32 (u v : Fin 32) : Bool :=
  decide (0 < u.val) && decide (u.val < v.val) && decide (v.val < (pks_xor32 u v).val)

/-- Exact canonicalization of any linear 2-plane `(u, v)` (`u ≠ 0, v ≠ 0, u ≠ v`)
    by sorting the 3 nonzero elements `(u, v, u ⊕ v)` into strictly ascending order. -/
def pks_canonLin2Pair32 (u v : Fin 32) : Fin 32 × Fin 32 :=
  let w := pks_xor32 u v
  let swap (x y : Fin 32) : Fin 32 × Fin 32 := if x.val ≤ y.val then (x, y) else (y, x)
  let (a, b) := swap u v
  let (b1, _c1) := swap b w
  let (a2, b2) := swap a b1
  (a2, b2)

/-- Locate `x` inside `B : Fin 4 → Fin 32`. -/
def pks_findIdx4_32 (B : Fin 4 → Fin 32) (x : Fin 32) : Fin 4 :=
  if B 0 = x then 0
  else if B 1 = x then 1
  else if B 2 = x then 2
  else 3

theorem pks_canonLin2_32_spec :
    ∀ u v : Fin 32, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      let (u', v') := pks_canonLin2Pair32 u v
      let B1 := pks_lin2Plane32 u v
      let B2 := pks_lin2Plane32 u' v'
      let π := fun i => pks_findIdx4_32 B2 (B1 i)
      let πInv := fun j => pks_findIdx4_32 B1 (B2 j)
      pks_isCanonLin2_32 u' v' = true ∧
      (∀ i : Fin 4, πInv (π i) = i) ∧
      (∀ j : Fin 4, π (πInv j) = j) ∧
      (∀ i : Fin 4, B1 i = B2 (π i)) := by
  have hb : pks_all32_2 (fun u v =>
    decide (u.val = 0) || decide (v.val = 0) || decide (u = v) ||
    (let (u', v') := pks_canonLin2Pair32 u v
     let B1 := pks_lin2Plane32 u v
     let B2 := pks_lin2Plane32 u' v'
     let π := fun i => pks_findIdx4_32 B2 (B1 i)
     let πInv := fun j => pks_findIdx4_32 B1 (B2 j)
     pks_isCanonLin2_32 u' v' &&
     decide (∀ i : Fin 4, πInv (π i) = i) &&
     decide (∀ j : Fin 4, π (πInv j) = j) &&
     decide (∀ i : Fin 4, B1 i = B2 (π i)))) = true := by decide
  intro u v hu hv huv
  have hx := pks_of_all32_2 hb u v
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hx
  rcases hx with ((h1 | h2) | h3) | hok
  · exact absurd (of_decide_eq_true h1) hu
  · exact absurd (of_decide_eq_true h2) hv
  · exact absurd (of_decide_eq_true h3) huv
  · dsimp only at hok ⊢
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
    exact ⟨hok.1.1.1, of_decide_eq_true hok.1.1.2, of_decide_eq_true hok.1.2, of_decide_eq_true hok.2⟩

/-- Scaled 5-qubit Clifford unitary `4 · (H^{⊗4} ⊗ I_1)` on `Fin 32`. -/
def pks_clifford5_h4i_scaled (u v : Fin 32) : Int :=
  if (u.val / 16) == (v.val / 16) then
    bsign (sek_bitDot4 ⟨u.val % 16, Nat.mod_lt _ (by omega)⟩ ⟨v.val % 16, Nat.mod_lt _ (by omega)⟩)
  else 0

/-- Certified Sylvester check across all 155 canonical linear 2-planes in `F_2^5`:
    `36 · I_4 - (8 W_sb,B)^T (8 W_sb,B) > 0`, i.e. `‖Π_B W_sb Π_B‖_op^2 ≤ 36 / 64 = 9 / 16`. -/
theorem pks_sb32_canon155_sylvester :
    ∀ u v : Fin 32, pks_isCanonLin2_32 u v = true →
      sek_sylvester4_pos (pks_deficitMat4_32 pks_k32_sb8_tab (pks_lin2Plane32 u v) 36 1) = true := by
  have hb : pks_all32_2 (fun u v =>
      !(pks_isCanonLin2_32 u v) ||
      sek_sylvester4_pos (pks_deficitMat4_32 pks_k32_sb8_tab (pks_lin2Plane32 u v) 36 1)) = true := by decide
  intro u v hc
  have hx := pks_of_all32_2 hb u v
  rw [hc] at hx
  exact hx

/-- Certified Sylvester check across all 155 canonical linear 2-planes for single pure
    Kloosterman `W_1` (`t_1 = 9`): whenever `9 ∉ B` (avoiding the unique 2-element spike),
    `32 · I_4 - (8 W_1,B)^T (8 W_1,B) > 0`, i.e. `‖Π_B W_1 Π_B‖_op^2 ≤ 1 / 2`. -/
theorem pks_pure32_avoid_spike_canon155_sylvester :
    ∀ u v : Fin 32, pks_isCanonLin2_32 u v = true →
      (u.val ≠ 9 ∧ v.val ≠ 9 ∧ (pks_xor32 u v).val ≠ 9) →
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨9, by omega⟩) c)
        (pks_lin2Plane32 u v) 32 1) = true := by
  have hb : pks_all32_2 (fun u v =>
      !(pks_isCanonLin2_32 u v) ||
      decide (u.val = 9) || decide (v.val = 9) || decide ((pks_xor32 u v).val = 9) ||
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨9, by omega⟩) c)
        (pks_lin2Plane32 u v) 32 1)) = true := by decide
  intro u v hc ⟨hu, hv, hw⟩
  have hx := pks_of_all32_2 hb u v
  rw [hc] at hx
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hx
  rcases hx with (((h0 | h1) | h2) | h3) | hok
  · cases h0
  · exact absurd (of_decide_eq_true h1) hu
  · exact absurd (of_decide_eq_true h2) hv
  · exact absurd (of_decide_eq_true h3) hw
  · exact hok

/-- Certified Sylvester check across all 155 canonical linear 2-planes for the 4-element pure
    Kloosterman basis family `α ∈ {1, 2, 4, 8}` (`t_α ∈ {9, 20, 26, 13}`): for every linear
    2-plane `B ⊂ F_2^5`, at least one `α ∈ {1, 2, 4, 8}` satisfies
    `24 · I_4 - (8 W_α,B)^T (8 W_α,B) > 0`, i.e. `‖Π_B W_α Π_B‖_op^2 ≤ 24 / 64 = 3 / 8`. -/
theorem pks_pure32_basis_canon155_sylvester :
    ∀ u v : Fin 32, pks_isCanonLin2_32 u v = true →
      (sek_sylvester4_pos (pks_deficitMat4_32
          (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨9, by omega⟩) c)
          (pks_lin2Plane32 u v) 24 1) = true) ∨
      (sek_sylvester4_pos (pks_deficitMat4_32
          (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨20, by omega⟩) c)
          (pks_lin2Plane32 u v) 24 1) = true) ∨
      (sek_sylvester4_pos (pks_deficitMat4_32
          (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨26, by omega⟩) c)
          (pks_lin2Plane32 u v) 24 1) = true) ∨
      (sek_sylvester4_pos (pks_deficitMat4_32
          (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨13, by omega⟩) c)
          (pks_lin2Plane32 u v) 24 1) = true) := by
  have hb : pks_all32_2 (fun u v =>
      !(pks_isCanonLin2_32 u v) ||
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨9, by omega⟩) c) (pks_lin2Plane32 u v) 24 1) ||
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨20, by omega⟩) c) (pks_lin2Plane32 u v) 24 1) ||
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨26, by omega⟩) c) (pks_lin2Plane32 u v) 24 1) ||
      sek_sylvester4_pos (pks_deficitMat4_32
        (fun r c => pks_k32_base8_tab (pks_xor32 r ⟨13, by omega⟩) c) (pks_lin2Plane32 u v) 24 1)) = true := by
    decide
  intro u v hc
  have hx := pks_of_all32_2 hb u v
  rw [hc] at hx
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hx
  rcases hx with (((h0 | s1) | s2) | s3) | s4
  · cases h0
  · exact Or.inl s1
  · exact Or.inr (Or.inl s2)
  · exact Or.inr (Or.inr (Or.inl s3))
  · exact Or.inr (Or.inr (Or.inr s4))

/-- Helper lifting an `8`-scaled `Fin 32` submatrix bound to a `32`-scaled (`4 ×`) bound. -/
theorem pks_lift_scale4_32 (W32 W8 : Fin 32 → Fin 32 → Int) (B : Fin 4 → Fin 32)
    (heq : ∀ r c, W32 r c = 4 * W8 r c) (w : Fin 4 → Int) :
    sek_normSq4 (pks_subMatVec4_32 W32 B w) = 16 * sek_normSq4 (pks_subMatVec4_32 W8 B w) := by
  have hmv : ∀ i : Fin 4, pks_subMatVec4_32 W32 B w i = 4 * pks_subMatVec4_32 W8 B w i := by
    intro i; unfold pks_subMatVec4_32
    have hpt : (fun j : Fin 4 => W32 (B i) (B j) * w j) =
        (fun j : Fin 4 => 4 * (W8 (B i) (B j) * w j)) := by
      funext j; rw [heq]; poly_ring_r
    rw [hpt]; simp only [finSum, Fin.castSucc, Fin.last]; poly_ring_r
  unfold sek_normSq4
  have hsq : (fun i : Fin 4 => pks_subMatVec4_32 W32 B w i * pks_subMatVec4_32 W32 B w i) =
      (fun i : Fin 4 => 16 * (pks_subMatVec4_32 W8 B w i * pks_subMatVec4_32 W8 B w i)) := by
    funext i; rw [hmv i]; poly_ring_r
  rw [hsq]; simp only [finSum, Fin.castSucc, Fin.last]; poly_ring_r

/-- **Certified Prime `p = 5` (`F_32`) Semi-Bent Kloosterman Linear 2-Plane Contraction vs.
    Clifford Saturation**:
    1. On the 5-qubit Lagrangian linear 2-plane `B_Lag = {0, 3, 12, 15}`, the Clifford unitary
       `H^{⊗4} ⊗ I_1` retains `v = (1, 1, 1, 1)` with exact unit norm (`16 · ‖v‖_2^2`).
    2. For EVERY linear 2-plane `B = {0, u, v, u ⊕ v} ⊂ F_2^5` (`u ≠ 0, v ≠ 0, u ≠ v`) and
       EVERY integer vector `w : Fin 4 → Int`, the single subfield-free semi-bent prime-5
       Kloosterman unitary `W_sb = H^{⊗5} D_{q_sb} U_inv H^{⊗5}` satisfies
       `16 · ‖(32 Π_B W_sb Π_B) w‖_2^2 ≤ 9 · 1024 · ‖w‖_2^2` (`‖Π_B W_sb Π_B‖_op^2 ≤ 9 / 16 < 1`). -/
theorem pks_p5_semibent_kills_all_linear_2planes :
    (let BLag := pks_lin2Plane32 ⟨3, by omega⟩ ⟨12, by omega⟩
     let v : Fin 4 → Int := fun _ => 1
     sek_normSq4 (pks_subMatVec4_32 pks_clifford5_h4i_scaled BLag v) = 16 * sek_normSq4 v) ∧
    (∀ u v : Fin 32, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      ∀ w : Fin 4 → Int,
        16 * sek_normSq4 (pks_subMatVec4_32 pks_kloosterman32_semibent (pks_lin2Plane32 u v) w) ≤
          9 * 1024 * sek_normSq4 w) := by
  constructor
  · decide
  · intro u v hu hv huv w
    have hspec := pks_canonLin2_32_spec u v hu hv huv
    dsimp only at hspec
    obtain ⟨hcan, hL, hR, hB⟩ := hspec
    have hcanon_bound : ∀ w' : Fin 4 → Int,
        1 * sek_normSq4 (pks_subMatVec4_32 pks_k32_sb8_tab
          (pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2) w') ≤
          36 * sek_normSq4 w' :=
      pks_submat_bound_of_sylvester_32 pks_k32_sb8_tab _ 36 1 (pks_sb32_canon155_sylvester _ _ hcan)
    have htab_bound := pks_submat_bound_of_perm_32 pks_k32_sb8_tab (pks_lin2Plane32 u v) _ _ _
      hL hR hB 36 1 hcanon_bound w
    rw [pks_lift_scale4_32 pks_kloosterman32_semibent pks_k32_sb8_tab _
      pks_kloosterman32_semibent_eq_tab w]
    have hmul := Int.mul_le_mul_of_nonneg_left htab_bound (show (0 : Int) ≤ 256 by decide)
    have hL1 : (16 : Int) * (16 * sek_normSq4 (pks_subMatVec4_32 pks_k32_sb8_tab (pks_lin2Plane32 u v) w)) =
        256 * (1 * sek_normSq4 (pks_subMatVec4_32 pks_k32_sb8_tab (pks_lin2Plane32 u v) w)) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
    have hR1 : (256 : Int) * (36 * sek_normSq4 w) = 9 * 1024 * sek_normSq4 w := by
      rw [← Int.mul_assoc]; rfl
    rw [hL1, ← hR1]
    exact hmul

/-- **Certified Prime `p = 5` (`F_32`) Pure Kloosterman Subfield-Free Linear 2-Plane Contraction**:
    Unlike composite `c = 4` (where `W_1` is trapped with norm `1` on `F_4^⊥` and `2 ⊕ F_4^⊥`),
    on prime `p = 5`:
    1. For EVERY linear 2-plane `B = {0, u, v, u ⊕ v}` avoiding the single spike vector `t_1 = 9`,
       the single pure Kloosterman unitary `W_1` strictly contracts `B` with
       `2 · ‖(32 Π_B W_1 Π_B) w‖_2^2 ≤ 1024 · ‖w‖_2^2` (`‖Π_B W_1 Π_B‖_op^2 ≤ 1 / 2`).
    2. Across the 4-element basis family `α ∈ {1, 2, 4, 8}`, for EVERY linear 2-plane `B ⊂ F_2^5`
       (with no spike exclusion), at least one `W_α` satisfies
       `8 · ‖(32 Π_B W_α Π_B) w‖_2^2 ≤ 3 · 1024 · ‖w‖_2^2` (`‖Π_B W_α Π_B‖_op^2 ≤ 3 / 8`). -/
theorem pks_p5_pure_kloosterman_kills_all_linear_2planes :
    (∀ u v : Fin 32, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      (∀ i : Fin 4, pks_lin2Plane32 u v i ≠ pks_traceVec32 ⟨1, by omega⟩) →
      ∀ w : Fin 4 → Int,
        2 * sek_normSq4 (pks_subMatVec4_32 (pks_kloosterman32_pure ⟨1, by omega⟩) (pks_lin2Plane32 u v) w) ≤
          1024 * sek_normSq4 w) ∧
    (∀ u v : Fin 32, u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      ∃ α : Fin 32,
        (α.val = 1 ∨ α.val = 2 ∨ α.val = 4 ∨ α.val = 8) ∧
        ∀ w : Fin 4 → Int,
          8 * sek_normSq4 (pks_subMatVec4_32 (pks_kloosterman32_pure α) (pks_lin2Plane32 u v) w) ≤
            3 * 1024 * sek_normSq4 w) := by
  have hlift_pure : ∀ (α t : Fin 32) (u v : Fin 32) (num : Int),
      pks_traceVec32 α = t →
      u.val ≠ 0 → v.val ≠ 0 → u ≠ v →
      sek_sylvester4_pos (pks_deficitMat4_32 (fun r c => pks_k32_base8_tab (pks_xor32 r t) c)
        (pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2) num 1) = true →
      ∀ w : Fin 4 → Int,
        sek_normSq4 (pks_subMatVec4_32 (pks_kloosterman32_pure α) (pks_lin2Plane32 u v) w) ≤
          16 * num * sek_normSq4 w := by
    intro α t u v num ht hu hv huv hsylv w
    have hspec := pks_canonLin2_32_spec u v hu hv huv
    dsimp only at hspec
    obtain ⟨_, hL, hR, hB⟩ := hspec
    let W8 : Fin 32 → Fin 32 → Int := fun r c => pks_k32_base8_tab (pks_xor32 r t) c
    have hcanon_bound : ∀ w' : Fin 4 → Int,
        1 * sek_normSq4 (pks_subMatVec4_32 W8
          (pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2) w') ≤
          num * sek_normSq4 w' :=
      pks_submat_bound_of_sylvester_32 W8 _ num 1 hsylv
    have htab_bound := pks_submat_bound_of_perm_32 W8 (pks_lin2Plane32 u v) _ _ _
      hL hR hB num 1 hcanon_bound w
    have heq : ∀ r c : Fin 32, pks_kloosterman32_pure α r c = 4 * W8 r c := fun r c => by
      rw [pks_kloosterman32_pure_eq_shift, ht, pks_kloosterman32_base_eq_tab]
    rw [pks_lift_scale4_32 (pks_kloosterman32_pure α) W8 _ heq w]
    have hmul := Int.mul_le_mul_of_nonneg_left htab_bound (show (0 : Int) ≤ 16 by decide)
    rw [Int.one_mul, ← Int.mul_assoc] at hmul
    exact hmul
  constructor
  · intro u v hu hv huv havoid w
    have hspec := pks_canonLin2_32_spec u v hu hv huv
    dsimp only at hspec
    obtain ⟨hcan, _, hR, hB⟩ := hspec
    have ht1 : pks_traceVec32 ⟨1, by omega⟩ = ⟨9, by omega⟩ := by decide
    have havoid_can :
        (pks_canonLin2Pair32 u v).1.val ≠ 9 ∧
        (pks_canonLin2Pair32 u v).2.val ≠ 9 ∧
        (pks_xor32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2).val ≠ 9 := by
      have hne_can : ∀ j : Fin 4,
          pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2 j ≠ ⟨9, by omega⟩ := by
        intro j heq
        let i := pks_findIdx4_32 (pks_lin2Plane32 u v)
          (pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2 j)
        have hBi : pks_lin2Plane32 u v i =
            pks_lin2Plane32 (pks_canonLin2Pair32 u v).1 (pks_canonLin2Pair32 u v).2 j := by
          have h1 := hB i
          have h2 := hR j
          rw [h1, h2]
        have := havoid i
        rw [ht1, hBi] at this
        exact this heq
      refine ⟨?_, ?_, ?_⟩
      · intro h; exact hne_can 1 (Fin.ext h)
      · intro h; exact hne_can 2 (Fin.ext h)
      · intro h; exact hne_can 3 (Fin.ext h)
    have hsylv := pks_pure32_avoid_spike_canon155_sylvester _ _ hcan havoid_can
    have hbd := hlift_pure ⟨1, by omega⟩ ⟨9, by omega⟩ u v 32 ht1 hu hv huv hsylv w
    omega
  · intro u v hu hv huv
    have hspec := pks_canonLin2_32_spec u v hu hv huv
    dsimp only at hspec
    obtain ⟨hcan, _, _, _⟩ := hspec
    rcases pks_pure32_basis_canon155_sylvester _ _ hcan with h1 | h2 | h3 | h4
    · refine ⟨⟨1, by omega⟩, Or.inl rfl, fun w => ?_⟩
      have hbd := hlift_pure ⟨1, by omega⟩ ⟨9, by omega⟩ u v 24 (by decide) hu hv huv h1 w
      omega
    · refine ⟨⟨2, by omega⟩, Or.inr (Or.inl rfl), fun w => ?_⟩
      have hbd := hlift_pure ⟨2, by omega⟩ ⟨20, by omega⟩ u v 24 (by decide) hu hv huv h2 w
      omega
    · refine ⟨⟨4, by omega⟩, Or.inr (Or.inr (Or.inl rfl)), fun w => ?_⟩
      have hbd := hlift_pure ⟨4, by omega⟩ ⟨26, by omega⟩ u v 24 (by decide) hu hv huv h3 w
      omega
    · refine ⟨⟨8, by omega⟩, Or.inr (Or.inr (Or.inr rfl)), fun w => ?_⟩
      have hbd := hlift_pure ⟨8, by omega⟩ ⟨13, by omega⟩ u v 24 (by decide) hu hv huv h4 w
      omega

end CompositeTrapVsPrimeF32

/-! ### Part 3: Hilbert-Space Sequential Scrambled Residual and Geometric Decay -/

section SequentialScrambledDecay

variable {R : Type}

/-- Matrix-vector associativity `cMatVec (matMul A B) v = cMatVec A (cMatVec B v)`. -/
theorem pks_cMatVec_matMul [CommRingOps R] {D : Nat}
    (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i
  unfold cMatVec matMul
  calc finSum (fun j => finSum (fun k => A i k * B k j) * v j)
      = finSum (fun j => finSum (fun k => (A i k * B k j) * v j)) :=
          finSum_congr (fun _ => (finSum_mul_right _ _).symm)
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * v j))) := by
          rw [finSum_comm]
          exact finSum_congr (fun _ => finSum_congr (fun _ => mul_assoc _ _ _))
    _ = finSum (fun k => A i k * finSum (fun j => B k j * v j)) :=
          finSum_congr (fun _ => finSum_mul_left _ _)

theorem pks_cMatVec_id [CommRingOps R] {D : Nat} (v : Fin D → ComplexPair R) :
    cMatVec (matId D : Mat D D (ComplexPair R)) v = v := by
  funext i; unfold cMatVec matId
  rw [finSum_congr (g := fun j => if i = j then v i else 0)
    (fun j => by by_cases h : i = j <;> simp [h, one_mul, zero_mul])]
  exact finSum_single_right i (v i)

theorem pks_cMatVec_zero [CommRingOps R] {D : Nat} (v : Fin D → ComplexPair R) :
    cMatVec (matZero D D : Mat D D (ComplexPair R)) v = fun _ => 0 := by
  funext i; unfold cMatVec matZero
  exact finSum_eq_zero (fun _ => zero_mul _)

theorem pks_cMatVec_add [CommRingOps R] {D : Nat}
    (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i + v i) = fun i => cMatVec A u i + cMatVec A v i := by
  funext i; unfold cMatVec
  rw [← finSum_add]
  exact finSum_congr (fun j => left_distrib _ _ _)

theorem pks_cMatVec_sub [CommRingOps R] {D : Nat}
    (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i - v i) = fun i => cMatVec A u i - cMatVec A v i := by
  funext i; unfold cMatVec
  rw [← finSum_sub]
  exact finSum_congr (fun j => mul_sub _ _ _)

theorem pks_cMatVec_add_mat [CommRingOps R] {D : Nat}
    (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matAdd A B) v = fun i => cMatVec A v i + cMatVec B v i := by
  funext i; unfold cMatVec matAdd
  rw [← finSum_add]
  exact finSum_congr (fun j => right_distrib _ _ _)

theorem pks_cMatVec_sub_mat [CommRingOps R] {D : Nat}
    (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matSub A B) v = fun i => cMatVec A v i - cMatVec B v i := by
  funext i; unfold cMatVec matSub
  rw [← finSum_sub]
  exact finSum_congr (fun j => sub_mul _ _ _)

theorem pks_cMatVec_scale [CommRingOps R] {D : Nat}
    (A : Mat D D (ComplexPair R)) (c : ComplexPair R) (v : Fin D → ComplexPair R) :
    cMatVec A (fun i => c * v i) = fun i => c * cMatVec A v i := by
  funext i; unfold cMatVec
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by poly_ring_r)

theorem pks_cAdjoint_matMul [CommRingOps R] {a b c : Nat}
    (A : Mat a b (ComplexPair R)) (B : Mat b c (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j; unfold cAdjoint matMul
  rw [conj_finSum]
  exact finSum_congr (fun k => by rw [conj_mul, mul_comm])

theorem pks_cAdjoint_cAdjoint [CommRingOps R] {m n : Nat}
    (A : Mat m n (ComplexPair R)) : cAdjoint (cAdjoint A) = A :=
  funext fun i => funext fun j => conj_conj (A i j)

theorem pks_isUnitaryMat_mul [CommRingOps R] {D : Nat}
    {A B : Mat D D (ComplexPair R)} (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) :
    IsUnitaryMat (matMul A B) := by
  unfold IsUnitaryMat
  rw [pks_cAdjoint_matMul]
  constructor
  · calc matMul (matMul (cAdjoint B) (cAdjoint A)) (matMul A B)
        = matMul (cAdjoint B) (matMul (matMul (cAdjoint A) A) B) := by
            rw [matMul_assoc, ← matMul_assoc (cAdjoint A) A B]
      _ = matMul (cAdjoint B) B := by rw [hA.1, matMul_id_left]
      _ = matId D := hB.1
  · calc matMul (matMul A B) (matMul (cAdjoint B) (cAdjoint A))
        = matMul A (matMul (matMul B (cAdjoint B)) (cAdjoint A)) := by
            rw [matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A)]
      _ = matMul A (cAdjoint A) := by rw [hB.2, matMul_id_left]
      _ = matId D := hA.2

theorem pks_isUnitaryMat_adjoint [CommRingOps R] {D : Nat}
    {U : Mat D D (ComplexPair R)} (hU : IsUnitaryMat U) :
    IsUnitaryMat (cAdjoint U) := by
  unfold IsUnitaryMat
  rw [pks_cAdjoint_cAdjoint]
  exact ⟨hU.2, hU.1⟩

/-- Orthogonal diagonal projector `Π_B` onto a bad set `B : Fin D → Bool`. -/
def pks_projMat [CommRingOps R] {D : Nat} (B : Fin D → Bool) : Mat D D (ComplexPair R) :=
  fun i j => if i = j then (if B i then 1 else 0) else 0

/-- Complementary orthogonal projector `I - Π_B` onto the good set. -/
def pks_complProjMat [CommRingOps R] {D : Nat} (B : Fin D → Bool) : Mat D D (ComplexPair R) :=
  pks_projMat (fun i => !(B i))

theorem pks_cMatVec_projMat [CommRingOps R] {D : Nat}
    (B : Fin D → Bool) (v : Fin D → ComplexPair R) (i : Fin D) :
    cMatVec (pks_projMat B) v i = if B i then v i else 0 := by
  unfold cMatVec pks_projMat
  rw [finSum_congr (g := fun j => if i = j then (if B i then v i else 0) else 0)
    (fun j => by
      by_cases hij : i = j
      · subst hij; cases B i <;> simp [one_mul, zero_mul]
      · simp [hij, zero_mul])]
  exact finSum_single_right i _

theorem pks_projMat_adjoint [CommRingOps R] {D : Nat} (B : Fin D → Bool) :
    cAdjoint (pks_projMat B : Mat D D (ComplexPair R)) = pks_projMat B := by
  funext i j; unfold cAdjoint pks_projMat
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    cases B j <;> (ext <;> simp <;> poly_ring_r)
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]
    ext <;> simp <;> poly_ring_r

theorem pks_projMat_idem [CommRingOps R] {D : Nat} (B : Fin D → Bool) :
    matMul (pks_projMat B : Mat D D (ComplexPair R)) (pks_projMat B) = pks_projMat B := by
  funext i j; unfold matMul pks_projMat
  rw [finSum_congr (g := fun k => if i = k then (if i = j then (if B i then 1 else 0) else 0) else 0)
    (fun k => by
      by_cases hik : i = k
      · subst hik
        by_cases hkj : i = j
        · subst hkj; cases B i <;> simp [one_mul, zero_mul]
        · simp [hkj, mul_zero]
      · simp [hik, zero_mul])]
  exact finSum_single_right i _

/-- Conjugated bad-set projector `Q = W† Π_B W` for a unitary scrambler `W`. -/
def pks_conjProj [CommRingOps R] {D : Nat}
    (W : Mat D D (ComplexPair R)) (B : Fin D → Bool) : Mat D D (ComplexPair R) :=
  matMul (cAdjoint W) (matMul (pks_projMat B) W)

/-- Hermitian and idempotent projector predicate `Q† = Q ∧ Q² = Q`. -/
def pks_IsOrthoProj [CommRingOps R] {D : Nat} (Q : Mat D D (ComplexPair R)) : Prop :=
  cAdjoint Q = Q ∧ matMul Q Q = Q

theorem pks_isOrthoProj_id [CommRingOps R] (D : Nat) :
    pks_IsOrthoProj (matId D : Mat D D (ComplexPair R)) := by
  refine ⟨?_, matMul_id_left _⟩
  funext i j; unfold cAdjoint matId
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; ext <;> simp <;> poly_ring_r
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]; ext <;> simp <;> poly_ring_r

theorem pks_isOrthoProj_conjProj [CommRingOps R] {D : Nat}
    {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W) (B : Fin D → Bool) :
    pks_IsOrthoProj (pks_conjProj W B) := by
  unfold pks_IsOrthoProj pks_conjProj
  constructor
  · rw [pks_cAdjoint_matMul, pks_cAdjoint_matMul, pks_cAdjoint_cAdjoint,
        pks_projMat_adjoint, matMul_assoc]
  · calc matMul (matMul (cAdjoint W) (matMul (pks_projMat B) W))
                (matMul (cAdjoint W) (matMul (pks_projMat B) W))
        = matMul (cAdjoint W) (matMul (pks_projMat B)
            (matMul (matMul W (cAdjoint W)) (matMul (pks_projMat B) W))) := by
            simp only [matMul_assoc]
      _ = matMul (cAdjoint W) (matMul (matMul (pks_projMat B) (pks_projMat B)) W) := by
            rw [hW.2, matMul_id_left, matMul_assoc]
      _ = matMul (cAdjoint W) (matMul (pks_projMat B) W) := by
            rw [pks_projMat_idem]

/-- Norm contraction of a diagonal projector: `‖Π_B v‖² ≤ ‖v‖²`. -/
theorem pks_cNormSq_proj_le [LinearOrderedCommRing R] {D : Nat}
    (B : Fin D → Bool) (v : Fin D → ComplexPair R) :
    le (cNormSq (cMatVec (pks_projMat B) v)) (cNormSq v) := by
  unfold cNormSq
  have hle : ∀ i : Fin D, le (normSq (cMatVec (pks_projMat B) v i)) (normSq (v i)) := by
    intro i
    rw [pks_cMatVec_projMat]
    cases B i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : normSq (0 : ComplexPair R) = 0 := by unfold normSq; simp; poly_ring_r
      rw [h0]
      exact normSq_nonneg (v i)
    · simp only [↓reduceIte]
      exact le_refl _
  have hdiff : le 0 (finSum (fun i : Fin D => normSq (v i) - normSq (cMatVec (pks_projMat B) v i))) :=
    finSum_nonneg (fun i => (le_iff_sub_nonneg _ _).mp (hle i))
  rw [finSum_sub] at hdiff
  exact (le_iff_sub_nonneg _ _).mpr hdiff

/-- Norm squared of `Q v = W† Π_B W v` equals `‖Π_B W v‖²`. -/
theorem pks_cNormSq_conjProj [CommRingOps R] {D : Nat}
    {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W)
    (B : Fin D → Bool) (v : Fin D → ComplexPair R) :
    cNormSq (cMatVec (pks_conjProj W B) v) = cNormSq (cMatVec (pks_projMat B) (cMatVec W v)) := by
  unfold pks_conjProj
  rw [pks_cMatVec_matMul, pks_cMatVec_matMul, cNormSq_cMatVec_adjoint_of_unitary hW]

/-- Sequential scrambled residual operator
    `R_m = (W_{m-1}† Π_B W_{m-1}) · ... · (W_1† Π_B W_1) · (W_0† Π_B W_0)`. -/
def pks_seqResidual [CommRingOps R] {D : Nat} :
    (m : Nat) → (Fin m → Mat D D (ComplexPair R)) → (Fin D → Bool) → Mat D D (ComplexPair R)
  | 0, _, _ => matId D
  | m + 1, W, B =>
      matMul (pks_conjProj (W (Fin.last m)) B)
        (pks_seqResidual m (fun j => W j.castSucc) B)

/-- Cumulative walk unitary `W_cum(m) = K_{m-1} · ... · K_0` built from incremental step
    unitaries `K_0, ..., K_{m-1}`. -/
def pks_cumUnitary [CommRingOps R] {D : Nat} :
    (m : Nat) → (Fin m → Mat D D (ComplexPair R)) → Mat D D (ComplexPair R)
  | 0, _ => matId D
  | m + 1, K => matMul (K (Fin.last m)) (pks_cumUnitary m (fun j => K j.castSucc))

theorem pks_cumUnitary_unitary [CommRingOps R] {D : Nat} :
    ∀ (m : Nat) (K : Fin m → Mat D D (ComplexPair R)),
      (∀ j, IsUnitaryMat (K j)) → IsUnitaryMat (pks_cumUnitary m K)
  | 0, _, _ => isUnitaryMat_id D
  | m + 1, K, hK =>
      pks_isUnitaryMat_mul (hK (Fin.last m))
        (pks_cumUnitary_unitary m (fun j => K j.castSucc) (fun j => hK j.castSucc))

/-- Prefix-indexed cumulative walk scramblers `W_j = K_j · ... · K_0` for `j : Fin m`. -/
def pks_prefixCumUnitary [CommRingOps R] {D : Nat} {m : Nat}
    (K : Fin m → Mat D D (ComplexPair R)) (j : Fin m) : Mat D D (ComplexPair R) :=
  pks_cumUnitary (j.val + 1) (fun r => K ⟨r.val, Nat.lt_of_lt_of_le r.isLt j.isLt⟩)

theorem pks_prefixCumUnitary_last [CommRingOps R] {D : Nat} {m : Nat}
    (K : Fin (m + 1) → Mat D D (ComplexPair R)) :
    pks_prefixCumUnitary K (Fin.last m) = pks_cumUnitary (m + 1) K := by
  unfold pks_prefixCumUnitary
  have hfn : (fun r : Fin (m + 1) => K ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Fin.last m).isLt⟩) = K := by
    funext ⟨r, hr⟩; rfl
  simp only [Fin.val_last, hfn]

theorem pks_prefixCumUnitary_castSucc [CommRingOps R] {D : Nat} {m : Nat}
    (K : Fin (m + 1) → Mat D D (ComplexPair R)) (j : Fin m) :
    pks_prefixCumUnitary K j.castSucc = pks_prefixCumUnitary (fun r => K r.castSucc) j := by
  unfold pks_prefixCumUnitary
  simp only [Fin.val_castSucc]
  rfl

/-- Direct walk residual `R_walk(m) = (Π_B K_{m-1}) · ... · (Π_B K_0)`. -/
def pks_walkResidual [CommRingOps R] {D : Nat} :
    (m : Nat) → (Fin m → Mat D D (ComplexPair R)) → (Fin D → Bool) → Mat D D (ComplexPair R)
  | 0, _, _ => matId D
  | m + 1, K, B =>
      matMul (pks_projMat B)
        (matMul (K (Fin.last m)) (pks_walkResidual m (fun j => K j.castSucc) B))

/-- **Exact Cumulative Walk Identity**:
    With cumulative scramblers `W_j = K_j · ... · K_0`, the conjugated residual `R_m` and the
    direct walk residual `R_walk(m) = (Π_B K_{m-1}) · ... · (Π_B K_0)` satisfy
    `R_walk(m) = W_cum(m) · R_m`, and hence `‖R_walk(m) ψ‖² = ‖R_m ψ‖²` for every `ψ`. -/
theorem pks_walkResidual_eq_cum_mul_seqResidual [CommRingOps R] {D : Nat} :
    ∀ (m : Nat) (K : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool),
      (∀ j, IsUnitaryMat (K j)) →
      pks_walkResidual m K B =
        matMul (pks_cumUnitary m K) (pks_seqResidual m (pks_prefixCumUnitary K) B)
  | 0, _, _, _ => by
      unfold pks_walkResidual pks_cumUnitary pks_seqResidual
      exact (matMul_id_left _).symm
  | m + 1, K, B, hK => by
      have ih := pks_walkResidual_eq_cum_mul_seqResidual m (fun j => K j.castSucc) B
        (fun j => hK j.castSucc)
      have hcumU := pks_cumUnitary_unitary (m + 1) K hK
      have hsub : (fun j : Fin m => pks_prefixCumUnitary K j.castSucc) =
          pks_prefixCumUnitary (fun j => K j.castSucc) := by
        funext j; exact pks_prefixCumUnitary_castSucc K j
      unfold pks_walkResidual pks_seqResidual
      rw [hsub, pks_prefixCumUnitary_last, ih]
      unfold pks_conjProj
      change matMul (pks_projMat B)
          (matMul (K (Fin.last m))
            (matMul (pks_cumUnitary m (fun j => K j.castSucc))
              (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B))) =
        matMul (pks_cumUnitary (m + 1) K)
          (matMul (matMul (cAdjoint (pks_cumUnitary (m + 1) K))
            (matMul (pks_projMat B) (pks_cumUnitary (m + 1) K)))
            (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B))
      calc matMul (pks_projMat B)
              (matMul (K (Fin.last m))
                (matMul (pks_cumUnitary m (fun j => K j.castSucc))
                  (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B)))
          = matMul (pks_projMat B)
              (matMul (pks_cumUnitary (m + 1) K)
                (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B)) := by
              rw [← matMul_assoc (K (Fin.last m))]; rfl
        _ = matMul (matId D)
              (matMul (pks_projMat B)
                (matMul (pks_cumUnitary (m + 1) K)
                  (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B))) := by
              rw [matMul_id_left]
        _ = matMul (matMul (pks_cumUnitary (m + 1) K) (cAdjoint (pks_cumUnitary (m + 1) K)))
              (matMul (pks_projMat B)
                (matMul (pks_cumUnitary (m + 1) K)
                  (pks_seqResidual m (pks_prefixCumUnitary (fun j => K j.castSucc)) B))) := by
              rw [hcumU.2]
        _ = _ := by simp only [matMul_assoc]

theorem pks_walkResidual_normSq_eq [CommRingOps R] {D : Nat}
    (m : Nat) (K : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hK : ∀ j, IsUnitaryMat (K j)) (psi : Fin D → ComplexPair R) :
    cNormSq (cMatVec (pks_walkResidual m K B) psi) =
      cNormSq (cMatVec (pks_seqResidual m (pks_prefixCumUnitary K) B) psi) := by
  rw [pks_walkResidual_eq_cum_mul_seqResidual m K B hK, pks_cMatVec_matMul,
      cNormSq_cMatVec_of_unitary (pks_cumUnitary_unitary m K hK)]

/-- Product of `R`-elements over `Fin m`. -/
def pks_finProd [CommRingOps R] : {m : Nat} → (Fin m → R) → R
  | 0, _ => 1
  | m + 1, f => pks_finProd (fun i : Fin m => f i.castSucc) * f (Fin.last m)

/-- Power `γ^k` in any `CommRingOps R`. -/
def pks_powR [CommRingOps R] (γ : R) : Nat → R
  | 0 => 1
  | k + 1 => pks_powR γ k * γ

/-- **Sequential Scrambled Bad-Set Decay (Variable Contraction Rates)**:
    For any `m + 1` unitary catalyst scramblers `W_0, ..., W_m` and any bad set `B`,
    if each consecutive relative transition `T_j = W_{j+1} W_j†` contracts `Π_B` with
    nonnegative factor `γ_j` (`‖Π_B T_j Π_B v‖² ≤ γ_j ‖Π_B v‖²`), then for every catalyst
    state `ψ`:
      `‖R_{m+1} ψ‖² ≤ (∏_{j=0}^{m-1} γ_j) · ‖Π_B W_0 ψ‖² ≤ (∏_{j=0}^{m-1} γ_j) · ‖ψ‖²`. -/
theorem pks_sequential_scrambled_bad_set_decay_prod [LinearOrderedCommRing R] {D : Nat} :
    ∀ (m : Nat) (W : Fin (m + 1) → Mat D D (ComplexPair R)) (B : Fin D → Bool)
      (γ : Fin m → R),
      (∀ j, IsUnitaryMat (W j)) →
      (∀ j : Fin m, le 0 (γ j)) →
      (∀ (j : Fin m) (v : Fin D → ComplexPair R),
        le (cNormSq (cMatVec (pks_projMat B)
              (cMatVec (matMul (W j.succ) (cAdjoint (W j.castSucc)))
                (cMatVec (pks_projMat B) v))))
           (γ j * cNormSq (cMatVec (pks_projMat B) v))) →
      ∀ psi : Fin D → ComplexPair R,
        le (cNormSq (cMatVec (pks_seqResidual (m + 1) W B) psi))
           (pks_finProd γ * cNormSq (cMatVec (pks_projMat B) (cMatVec (W 0) psi)))
  | 0, W, B, γ, hW, _, _, psi => by
      simp only [pks_seqResidual, pks_finProd]
      rw [matMul_id_right, pks_cNormSq_conjProj (hW (Fin.last 0)) B psi, one_mul]
      exact le_refl _
  | m + 1, W, B, γ, hW, hγ_nn, hcontract, psi => by
      let Wpre : Fin (m + 1) → Mat D D (ComplexPair R) := fun j => W j.castSucc
      let γpre : Fin m → R := fun j => γ j.castSucc
      have ih := pks_sequential_scrambled_bad_set_decay_prod m Wpre B γpre
        (fun j => hW j.castSucc)
        (fun j => hγ_nn j.castSucc)
        (fun j v => by
          have hc := hcontract j.castSucc v
          have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
          rw [hsucc] at hc
          exact hc)
        psi
      -- Expand the last step: R_{m+2} ψ = Q_{m+1} (Q_m R_m ψ).
      let u := cMatVec (pks_seqResidual (m + 1) Wpre B) psi
      have hlast_eq : cMatVec (pks_seqResidual (m + 2) W B) psi =
          cMatVec (pks_conjProj (W (Fin.last (m + 1))) B) u :=
        pks_cMatVec_matMul (pks_conjProj (W (Fin.last (m + 1))) B)
          (pks_seqResidual (m + 1) Wpre B) psi
      rw [hlast_eq, pks_cNormSq_conjProj (hW (Fin.last (m + 1))) B u]
      -- Write `u = W_m† (Π_B (W_m u_prev))`, so `W_{m+1} u = (W_{m+1} W_m†) (Π_B (W_m u_prev))`.
      let u_prev := cMatVec (pks_seqResidual m (fun j => Wpre j.castSucc) B) psi
      let v_mid := cMatVec (W (Fin.last m).castSucc) u_prev
      have hu_decomp : u = cMatVec (cAdjoint (W (Fin.last m).castSucc))
          (cMatVec (pks_projMat B) v_mid) := by
        dsimp only [u, u_prev, v_mid, Wpre]
        simp only [pks_seqResidual, pks_conjProj]
        rw [pks_cMatVec_matMul, pks_cMatVec_matMul, pks_cMatVec_matMul]
      have hstep_vec :
          cMatVec (W (Fin.last (m + 1))) u =
          cMatVec (matMul (W (Fin.last m).succ) (cAdjoint (W (Fin.last m).castSucc)))
            (cMatVec (pks_projMat B) v_mid) := by
        rw [hu_decomp, ← pks_cMatVec_matMul]
        rfl
      rw [hstep_vec]
      have h1 := hcontract (Fin.last m) v_mid
      have hvmid_norm : cNormSq (cMatVec (pks_projMat B) v_mid) = cNormSq u := by
        rw [hu_decomp, cNormSq_cMatVec_adjoint_of_unitary (hW (Fin.last m).castSucc)]
      rw [hvmid_norm] at h1
      have h2 := mul_le_mul_of_nonneg_left_ord (hγ_nn (Fin.last m)) ih
      have hcomb := le_trans h1 h2
      have hrhs : γ (Fin.last m) * (pks_finProd γpre * cNormSq (cMatVec (pks_projMat B) (cMatVec (Wpre 0) psi))) =
          pks_finProd γ * cNormSq (cMatVec (pks_projMat B) (cMatVec (W 0) psi)) := by
        simp only [pks_finProd, γpre, Wpre]
        change γ (Fin.last m) * ((pks_finProd fun i => γ i.castSucc) *
            cNormSq (cMatVec (pks_projMat B) (cMatVec (W 0) psi))) =
          ((pks_finProd fun i => γ i.castSucc) * γ (Fin.last m)) *
            cNormSq (cMatVec (pks_projMat B) (cMatVec (W 0) psi))
        poly_ring_r
      rwa [hrhs] at hcomb

/-- **Geometric Decay of Sequential Scrambled Bad-Set Retention (`pks_sequential_scrambled_bad_set_decay`)**:
    When every consecutive transition `W_{j+1} W_j†` satisfies uniform contraction `γ ≥ 0` on `B`,
    `‖R_{m+1} ψ‖² ≤ γ^m ‖Π_B W_0 ψ‖² ≤ γ^m ‖ψ‖²` for every catalyst state `ψ`. -/
theorem pks_sequential_scrambled_bad_set_decay [LinearOrderedCommRing R] {D : Nat}
    (m : Nat) (W : Fin (m + 1) → Mat D D (ComplexPair R)) (B : Fin D → Bool) (γ : R)
    (hW : ∀ j, IsUnitaryMat (W j)) (hγ : le 0 γ)
    (hcontract : ∀ (j : Fin m) (v : Fin D → ComplexPair R),
      le (cNormSq (cMatVec (pks_projMat B)
            (cMatVec (matMul (W j.succ) (cAdjoint (W j.castSucc)))
              (cMatVec (pks_projMat B) v))))
         (γ * cNormSq (cMatVec (pks_projMat B) v)))
    (psi : Fin D → ComplexPair R) :
    le (cNormSq (cMatVec (pks_seqResidual (m + 1) W B) psi)) (pks_powR γ m * cNormSq psi) := by
  have hprod_eq : ∀ k : Nat, pks_finProd (fun _ : Fin k => γ) = pks_powR γ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => unfold pks_finProd pks_powR; rw [ih]
  have hpow_nn : ∀ k : Nat, le 0 (pks_powR γ k) := by
    intro k
    induction k with
    | zero => exact Or.inl zero_lt_one
    | succ k ih => unfold pks_powR; exact mul_nonneg ih hγ
  have h1 := pks_sequential_scrambled_bad_set_decay_prod m W B (fun _ => γ) hW (fun _ => hγ) hcontract psi
  rw [hprod_eq m] at h1
  have hproj := pks_cNormSq_proj_le B (cMatVec (W 0) psi)
  rw [cNormSq_cMatVec_of_unitary (hW 0)] at hproj
  exact le_trans h1 (mul_le_mul_of_nonneg_left_ord (hpow_nn m) hproj)

end SequentialScrambledDecay

/-! ### Part 4: Reversible Phase-Kickback Coherent-OR Catalytic Cascade & EPR Fidelity -/

section PhaseKickbackCascade

variable {R : Type}

/-- Product Hilbert space state on `C^{m+1}_anc ⊗ C^D_cat` (`O(log m)` clean ancilla qubits). -/
abbrev pks_AncState (R : Type) (m D : Nat) := Fin (m + 1) → Fin D → ComplexPair R

/-- Hermitian inner product on `C^{m+1}_anc ⊗ C^D_cat`. -/
def pks_ancInner [CommRingOps R] {m D : Nat} (u v : pks_AncState R m D) : ComplexPair R :=
  finSum (fun a : Fin (m + 1) => cInner (u a) (v a))

/-- Squared Euclidean norm on `C^{m+1}_anc ⊗ C^D_cat`. -/
def pks_ancNormSq [CommRingOps R] {m D : Nat} (u : pks_AncState R m D) : R :=
  finSum (fun a : Fin (m + 1) => cNormSq (u a))

/-- Prepared clean-ancilla state `|0>_anc ⊗ |ψ>_C`. -/
def pks_initAnc [CommRingOps R] {m D : Nat} (psi : Fin D → ComplexPair R) : pks_AncState R m D :=
  fun a => if a.val = 0 then psi else fun _ => 0

/-- Linear operations on `pks_AncState R m D`. -/
def pks_ancAdd [CommRingOps R] {m D : Nat} (u v : pks_AncState R m D) : pks_AncState R m D :=
  fun a i => u a i + v a i

def pks_ancSub [CommRingOps R] {m D : Nat} (u v : pks_AncState R m D) : pks_AncState R m D :=
  fun a i => u a i - v a i

def pks_ancNeg [CommRingOps R] {m D : Nat} (u : pks_AncState R m D) : pks_AncState R m D :=
  fun a i => -u a i

def pks_ancScale [CommRingOps R] {m D : Nat} (c : ComplexPair R) (u : pks_AncState R m D) :
    pks_AncState R m D :=
  fun a i => c * u a i

theorem pks_cInner_add_right [CommRingOps R] {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i + w i) = cInner u v + cInner u w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => left_distrib _ _ _)

theorem pks_cInner_add_left [CommRingOps R] {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i + v i) w = cInner u w + cInner v w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun i => by rw [conj_add, right_distrib])

theorem pks_cInner_zero_left [CommRingOps R] {D : Nat} (v : Fin D → ComplexPair R) :
    cInner (fun _ : Fin D => (0 : ComplexPair R)) v = 0 := by
  unfold cInner
  exact finSum_eq_zero (fun _ => by
    have h0 : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
    rw [h0, zero_mul])

theorem pks_cInner_zero_right [CommRingOps R] {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u (fun _ : Fin D => (0 : ComplexPair R)) = 0 := by
  unfold cInner
  exact finSum_eq_zero (fun _ => mul_zero _)

theorem pks_cNormSq_zero [CommRingOps R] {D : Nat} :
    cNormSq (fun _ : Fin D => (0 : ComplexPair R)) = 0 := by
  unfold cNormSq
  exact finSum_eq_zero (fun _ => by unfold normSq; simp; poly_ring_r)

theorem pks_ancInner_self [CommRingOps R] {m D : Nat} (u : pks_AncState R m D) :
    pks_ancInner u u = ofReal (pks_ancNormSq u) := by
  unfold pks_ancInner pks_ancNormSq
  rw [ofReal_finSum]
  exact finSum_congr (fun a => cInner_self_eq_ofReal_cNormSq (u a))

theorem pks_ancNormSq_initAnc [CommRingOps R] {m D : Nat} (psi : Fin D → ComplexPair R) :
    pks_ancNormSq (pks_initAnc (m := m) psi) = cNormSq psi := by
  unfold pks_ancNormSq pks_initAnc
  have hpt : (fun a : Fin (m + 1) => cNormSq (if a.val = 0 then psi else fun _ => 0)) =
      (fun a : Fin (m + 1) => if a = (0 : Fin (m + 1)) then cNormSq psi else 0) := by
    funext a
    by_cases h : a = (0 : Fin (m + 1))
    · subst h; simp
    · have hv : a.val ≠ 0 := fun e => h (Fin.ext e)
      simp [h, hv, pks_cNormSq_zero]
  rw [hpt, finSum_single]

theorem pks_ancInner_initAnc_right [CommRingOps R] {m D : Nat}
    (u : pks_AncState R m D) (psi : Fin D → ComplexPair R) :
    pks_ancInner u (pks_initAnc psi) = cInner (u 0) psi := by
  unfold pks_ancInner pks_initAnc
  have hpt : (fun a : Fin (m + 1) => cInner (u a) (if a.val = 0 then psi else fun _ => 0)) =
      (fun a : Fin (m + 1) => if a = (0 : Fin (m + 1)) then cInner (u 0) psi else 0) := by
    funext a
    by_cases h : a = (0 : Fin (m + 1))
    · subst h; simp
    · have hv : a.val ≠ 0 := fun e => h (Fin.ext e)
      simp [h, hv, pks_cInner_zero_right]
  rw [hpt, finSum_single]

theorem pks_ancNormSq_scale [CommRingOps R] {m D : Nat}
    (c : ComplexPair R) (u : pks_AncState R m D) :
    pks_ancNormSq (pks_ancScale c u) = normSq c * pks_ancNormSq u := by
  unfold pks_ancNormSq pks_ancScale
  rw [← finSum_mul_left]
  exact finSum_congr (fun a => cNormSq_scale c (u a))

/-- Single-round reversible probe step on `C^{m+1}_anc ⊗ C^D_cat`:
    `V_j(Q) = Swap_{0, j+1} ⊗ (I - Q) + I_{m+1} ⊗ Q`,
    where `Q` is the conjugated bad-set projector (`Q = W_j† Π_B W_j` on `f_x = true`,
    `Q = I_D` on `f_x = false`). -/
def pks_roundStep [CommRingOps R] {m D : Nat}
    (Q : Mat D D (ComplexPair R)) (j : Fin m) (st : pks_AncState R m D) : pks_AncState R m D :=
  fun a =>
    if a.val = 0 then
      fun i => cMatVec Q (st 0) i + cMatVec (matSub (matId D) Q) (st j.succ) i
    else if a.val = j.val + 1 then
      fun i => cMatVec (matSub (matId D) Q) (st 0) i + cMatVec Q (st j.succ) i
    else
      st a

theorem pks_roundStep_add [CommRingOps R] {m D : Nat}
    (Q : Mat D D (ComplexPair R)) (j : Fin m) (u v : pks_AncState R m D) :
    pks_roundStep Q j (pks_ancAdd u v) =
      pks_ancAdd (pks_roundStep Q j u) (pks_roundStep Q j v) := by
  funext a i
  unfold pks_roundStep pks_ancAdd
  dsimp only
  by_cases h0 : a.val = 0
  · simp only [h0, ↓reduceIte]
    rw [pks_cMatVec_add Q (u 0) (v 0), pks_cMatVec_add (matSub (matId D) Q) (u j.succ) (v j.succ)]
    poly_ring_r
  · by_cases hj : a.val = j.val + 1
    · simp only [hj, Nat.succ_ne_zero, ↓reduceIte]
      rw [pks_cMatVec_add (matSub (matId D) Q) (u 0) (v 0), pks_cMatVec_add Q (u j.succ) (v j.succ)]
      poly_ring_r
    · simp only [h0, hj, ↓reduceIte]

theorem pks_roundStep_scale [CommRingOps R] {m D : Nat}
    (Q : Mat D D (ComplexPair R)) (j : Fin m) (c : ComplexPair R) (u : pks_AncState R m D) :
    pks_roundStep Q j (pks_ancScale c u) = pks_ancScale c (pks_roundStep Q j u) := by
  funext a i
  unfold pks_roundStep pks_ancScale
  dsimp only
  by_cases h0 : a.val = 0
  · simp only [h0, ↓reduceIte]
    rw [pks_cMatVec_scale Q c (u 0), pks_cMatVec_scale (matSub (matId D) Q) c (u j.succ)]
    poly_ring_r
  · by_cases hj : a.val = j.val + 1
    · simp only [hj, Nat.succ_ne_zero, ↓reduceIte]
      rw [pks_cMatVec_scale (matSub (matId D) Q) c (u 0), pks_cMatVec_scale Q c (u j.succ)]
      poly_ring_r
    · simp only [h0, hj, ↓reduceIte]

/-- Exact involutivity `V_j(Q) (V_j(Q) st) = st` for every orthogonal projector `Q`. -/
theorem pks_roundStep_involutive [CommRingOps R] {m D : Nat}
    {Q : Mat D D (ComplexPair R)} (hQ : pks_IsOrthoProj Q)
    (j : Fin m) (st : pks_AncState R m D) :
    pks_roundStep Q j (pks_roundStep Q j st) = st := by
  have hQbar_Q : matMul (matSub (matId D) Q) Q = matZero D D := by
    rw [matMul_sub_left, matMul_id_left, hQ.2]
    funext r c; unfold matSub matZero; poly_ring_r
  have hQ_Qbar : matMul Q (matSub (matId D) Q) = matZero D D := by
    rw [matMul_sub_right, matMul_id_right, hQ.2]
    funext r c; unfold matSub matZero; poly_ring_r
  have hQbar_sq : matMul (matSub (matId D) Q) (matSub (matId D) Q) = matSub (matId D) Q := by
    rw [matMul_sub_left, matMul_id_left, hQ_Qbar]
    funext r c; unfold matSub matZero; poly_ring_r
  funext a i
  unfold pks_roundStep
  by_cases h0 : a.val = 0
  · have ha0 : a = (0 : Fin (m + 1)) := Fin.ext h0
    subst ha0
    simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    rw [pks_cMatVec_add, pks_cMatVec_add,
        ← pks_cMatVec_matMul, ← pks_cMatVec_matMul, ← pks_cMatVec_matMul, ← pks_cMatVec_matMul,
        hQ.2, hQ_Qbar, hQbar_Q, hQbar_sq, pks_cMatVec_zero]
    dsimp only
    have hsum : cMatVec Q (st 0) i + cMatVec (matSub (matId D) Q) (st 0) i = st 0 i := by
      rw [pks_cMatVec_sub_mat, pks_cMatVec_id]; poly_ring_r
    rw [add_zero, add_zero]
    exact hsum
  · by_cases hj : a.val = j.val + 1
    · have haj : a = j.succ := Fin.ext hj
      subst haj
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      rw [pks_cMatVec_add, pks_cMatVec_add,
          ← pks_cMatVec_matMul, ← pks_cMatVec_matMul, ← pks_cMatVec_matMul, ← pks_cMatVec_matMul,
          hQbar_Q, hQbar_sq, hQ_Qbar, hQ.2, pks_cMatVec_zero]
      dsimp only
      have hsum : cMatVec (matSub (matId D) Q) (st j.succ) i + cMatVec Q (st j.succ) i = st j.succ i := by
        rw [pks_cMatVec_sub_mat, pks_cMatVec_id]; poly_ring_r
      rw [zero_add, zero_add]
      exact hsum
    · simp only [h0, hj, ↓reduceIte]

/-- Exact Hermitian self-adjointness `⟨u | V_j(Q) v⟩ = ⟨V_j(Q) u | v⟩` on `C^{m+1}_anc ⊗ C^D_cat`. -/
theorem pks_roundStep_selfAdjoint [CommRingOps R] {m D : Nat}
    {Q : Mat D D (ComplexPair R)} (hQ : pks_IsOrthoProj Q)
    (j : Fin m) (u v : pks_AncState R m D) :
    pks_ancInner u (pks_roundStep Q j v) = pks_ancInner (pks_roundStep Q j u) v := by
  have hQbar_adj : cAdjoint (matSub (matId D) Q) = matSub (matId D) Q := by
    funext r c; unfold cAdjoint matSub matId
    rw [conj_sub]
    have hQrc : conj (Q c r) = Q r c := congrFun (congrFun hQ.1 r) c
    rw [hQrc]
    by_cases h : c = r
    · subst h; simp only [↓reduceIte]; ext <;> simp <;> poly_ring_r
    · have h' : r ≠ c := fun e => h e.symm
      simp only [h, h', ↓reduceIte]; ext <;> simp <;> poly_ring_r
  have hQ_sa : ∀ x y : Fin D → ComplexPair R,
      cInner x (cMatVec Q y) = cInner (cMatVec Q x) y := fun x y => by
    have h := cQuadForm_eq_adjoint_left x Q y
    unfold cQuadForm at h; rw [h, hQ.1]
  have hQbar_sa : ∀ x y : Fin D → ComplexPair R,
      cInner x (cMatVec (matSub (matId D) Q) y) = cInner (cMatVec (matSub (matId D) Q) x) y := fun x y => by
    have h := cQuadForm_eq_adjoint_left x (matSub (matId D) Q) y
    unfold cQuadForm at h; rw [h, hQbar_adj]
  -- Split `finSum` over `a : Fin (m + 1)` into `a = 0`, `a = j.succ`, and all other `a`.
  have hsplit : ∀ f : Fin (m + 1) → ComplexPair R,
      finSum f = f 0 + f j.succ +
        finSum (fun a : Fin (m + 1) => if a = 0 ∨ a = j.succ then 0 else f a) := by
    intro f
    have hj_ne0 : (j.succ : Fin (m + 1)) ≠ 0 := fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h)
    have hpt : ∀ a : Fin (m + 1),
        f a = (if a = 0 then f 0 else 0) + (if a = j.succ then f j.succ else 0) +
          (if a = 0 ∨ a = j.succ then 0 else f a) := by
      intro a
      by_cases h0 : a = 0
      · subst h0; simp [hj_ne0.symm]; poly_ring_r
      · by_cases hj : a = j.succ
        · subst hj; simp [h0]; poly_ring_r
        · simp [h0, hj]; poly_ring_r
    rw [finSum_congr hpt, finSum_add, finSum_add, finSum_single, finSum_single]
  unfold pks_ancInner
  rw [hsplit (fun a => cInner (u a) (pks_roundStep Q j v a)),
      hsplit (fun a => cInner (pks_roundStep Q j u a) (v a))]
  have hrest :
      finSum (fun a : Fin (m + 1) =>
        if a = 0 ∨ a = j.succ then 0 else cInner (u a) (pks_roundStep Q j v a)) =
      finSum (fun a : Fin (m + 1) =>
        if a = 0 ∨ a = j.succ then 0 else cInner (pks_roundStep Q j u a) (v a)) := by
    apply finSum_congr; intro a
    by_cases hor : a = 0 ∨ a = j.succ
    · simp [hor]
    · have ha0 : a.val ≠ 0 := fun e => hor (Or.inl (Fin.ext e))
      have haj : a.val ≠ j.val + 1 := fun e => hor (Or.inr (Fin.ext e))
      simp only [hor, ↓reduceIte]
      unfold pks_roundStep
      simp [ha0, haj]
  rw [hrest]
  congr 1
  unfold pks_roundStep
  simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
  rw [pks_cInner_add_right, pks_cInner_add_right, pks_cInner_add_left, pks_cInner_add_left,
      hQ_sa (u 0) (v 0), hQbar_sa (u 0) (v j.succ), hQbar_sa (u j.succ) (v 0), hQ_sa (u j.succ) (v j.succ)]
  poly_ring_r

/-- Exact global norm preservation `‖V_j(Q) st‖² = ‖st‖²`. -/
theorem pks_roundStep_preserves_normSq [CommRingOps R] {m D : Nat}
    {Q : Mat D D (ComplexPair R)} (hQ : pks_IsOrthoProj Q)
    (j : Fin m) (st : pks_AncState R m D) :
    pks_ancNormSq (pks_roundStep Q j st) = pks_ancNormSq st := by
  apply ofReal_injective
  rw [← pks_ancInner_self, ← pks_ancInner_self,
      pks_roundStep_selfAdjoint hQ j, pks_roundStep_involutive hQ j]

/-- Effective round projector `Q_eff(f_x, W_j, B)`: equals `W_j† Π_B W_j` on `f_x = true`
    and `I_D` on `f_x = false` (matching `truncated_bennett_probe_exact_epr`). -/
def pks_roundProj [CommRingOps R] {D : Nat}
    (f_x : Bool) (W : Mat D D (ComplexPair R)) (B : Fin D → Bool) : Mat D D (ComplexPair R) :=
  if f_x then pks_conjProj W B else matId D

theorem pks_roundProj_ortho [CommRingOps R] {D : Nat}
    (f_x : Bool) {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W) (B : Fin D → Bool) :
    pks_IsOrthoProj (pks_roundProj f_x W B) := by
  unfold pks_roundProj
  cases f_x
  · exact pks_isOrthoProj_id D
  · exact pks_isOrthoProj_conjProj hW B

/-- Forward cascade `U_fwd^{(k)} = V_{k-1} ∘ ... ∘ V_0` applying the first `k ≤ m` rounds. -/
def pks_cascadeFwdPrefix [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    (k : Nat) → (k ≤ m) → pks_AncState R m D → pks_AncState R m D
  | 0, _, st => st
  | k + 1, hk, st =>
      pks_roundStep (pks_roundProj f_x (W ⟨k, hk⟩) B) ⟨k, hk⟩
        (pks_cascadeFwdPrefix f_x W B k (Nat.le_of_succ_le hk) st)

/-- Adjoint backward cascade `U_bwd^{(k)} = V_0 ∘ ... ∘ V_{k-1}` uncomputing the first `k ≤ m` rounds. -/
def pks_cascadeBwdPrefix [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    (k : Nat) → (k ≤ m) → pks_AncState R m D → pks_AncState R m D
  | 0, _, st => st
  | k + 1, hk, st =>
      pks_cascadeBwdPrefix f_x W B k (Nat.le_of_succ_le hk)
        (pks_roundStep (pks_roundProj f_x (W ⟨k, hk⟩) B) ⟨k, hk⟩ st)

/-- Full `m`-round forward and backward cascades `U_fwd`, `U_bwd` on `C^{m+1}_anc ⊗ C^D_cat`. -/
def pks_cascadeFwd [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    pks_AncState R m D → pks_AncState R m D :=
  pks_cascadeFwdPrefix f_x W B m (Nat.le_refl m)

def pks_cascadeBwd [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    pks_AncState R m D → pks_AncState R m D :=
  pks_cascadeBwdPrefix f_x W B m (Nat.le_refl m)

theorem pks_cascadeBwdPrefix_add [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (u v : pks_AncState R m D),
      pks_cascadeBwdPrefix f_x W B k hk (pks_ancAdd u v) =
        pks_ancAdd (pks_cascadeBwdPrefix f_x W B k hk u) (pks_cascadeBwdPrefix f_x W B k hk v)
  | 0, _, _, _ => rfl
  | k + 1, hk, u, v => by
      simp only [pks_cascadeBwdPrefix]
      rw [pks_roundStep_add, pks_cascadeBwdPrefix_add f_x W B k (Nat.le_of_succ_le hk)]

theorem pks_cascadeBwdPrefix_scale [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (c : ComplexPair R) (u : pks_AncState R m D),
      pks_cascadeBwdPrefix f_x W B k hk (pks_ancScale c u) =
        pks_ancScale c (pks_cascadeBwdPrefix f_x W B k hk u)
  | 0, _, _, _ => rfl
  | k + 1, hk, c, u => by
      simp only [pks_cascadeBwdPrefix]
      rw [pks_roundStep_scale, pks_cascadeBwdPrefix_scale f_x W B k (Nat.le_of_succ_le hk)]

theorem pks_cascadeFwdPrefix_left_inv [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hW : ∀ j, IsUnitaryMat (W j)) :
    ∀ (k : Nat) (hk : k ≤ m) (st : pks_AncState R m D),
      pks_cascadeBwdPrefix f_x W B k hk (pks_cascadeFwdPrefix f_x W B k hk st) = st
  | 0, _, _ => rfl
  | k + 1, hk, st => by
      simp only [pks_cascadeBwdPrefix, pks_cascadeFwdPrefix]
      rw [pks_roundStep_involutive (pks_roundProj_ortho f_x (hW ⟨k, hk⟩) B)]
      exact pks_cascadeFwdPrefix_left_inv f_x W B hW k (Nat.le_of_succ_le hk) st

theorem pks_cascadeFwdPrefix_adjoint [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hW : ∀ j, IsUnitaryMat (W j)) :
    ∀ (k : Nat) (hk : k ≤ m) (u v : pks_AncState R m D),
      pks_ancInner u (pks_cascadeFwdPrefix f_x W B k hk v) =
        pks_ancInner (pks_cascadeBwdPrefix f_x W B k hk u) v
  | 0, _, _, _ => rfl
  | k + 1, hk, u, v => by
      simp only [pks_cascadeFwdPrefix, pks_cascadeBwdPrefix]
      rw [pks_roundStep_selfAdjoint (pks_roundProj_ortho f_x (hW ⟨k, hk⟩) B),
          pks_cascadeFwdPrefix_adjoint f_x W B hW k (Nat.le_of_succ_le hk)]

theorem pks_cascadeBwdPrefix_preserves_normSq [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hW : ∀ j, IsUnitaryMat (W j)) :
    ∀ (k : Nat) (hk : k ≤ m) (st : pks_AncState R m D),
      pks_ancNormSq (pks_cascadeBwdPrefix f_x W B k hk st) = pks_ancNormSq st
  | 0, _, _ => rfl
  | k + 1, hk, st => by
      simp only [pks_cascadeBwdPrefix]
      rw [pks_cascadeBwdPrefix_preserves_normSq f_x W B hW k (Nat.le_of_succ_le hk),
          pks_roundStep_preserves_normSq (pks_roundProj_ortho f_x (hW ⟨k, hk⟩) B)]

/-- Exact forward-cascade action on `|0>_anc ⊗ |ψ>_C`:
    - When `f_x = false`, `U_fwd |0, ψ⟩ = |0, ψ⟩` identically.
    - When `f_x = true`, after `k` rounds, slot `0` is identically `R_k |ψ⟩` and all slots
      `a > k` remain identically `0`. -/
theorem pks_cascadeFwdPrefix_false [CommRingOps R] {m D : Nat}
    (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (st : pks_AncState R m D),
      pks_cascadeFwdPrefix false W B k hk st = st
  | 0, _, _ => rfl
  | k + 1, hk, st => by
      simp only [pks_cascadeFwdPrefix]
      rw [pks_cascadeFwdPrefix_false W B k (Nat.le_of_succ_le hk) st]
      funext a i
      unfold pks_roundStep pks_roundProj
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub0 : matSub (matId D : Mat D D (ComplexPair R)) (matId D) = matZero D D := by
        funext r c; unfold matSub matZero; poly_ring_r
      rw [hsub0, pks_cMatVec_id, pks_cMatVec_zero]
      by_cases h0 : a.val = 0
      · have ha0 : a = (0 : Fin (m + 1)) := Fin.ext h0
        subst ha0; simp [add_zero]
      · by_cases hj : a.val = k + 1
        · have haj : a = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hj
          subst haj
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          rw [pks_cMatVec_zero, pks_cMatVec_id, zero_add]
          rfl
        · simp [h0, hj]

theorem pks_cascadeFwdPrefix_true_slots [CommRingOps R] {m D : Nat}
    (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool) (psi : Fin D → ComplexPair R) :
    ∀ (k : Nat) (hk : k ≤ m),
      pks_cascadeFwdPrefix true W B k hk (pks_initAnc psi) 0 =
        cMatVec (pks_seqResidual k (fun j => W ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) B) psi ∧
      ∀ a : Fin (m + 1), k < a.val →
        pks_cascadeFwdPrefix true W B k hk (pks_initAnc psi) a = fun _ => 0
  | 0, hk => by
      constructor
      · unfold pks_cascadeFwdPrefix pks_initAnc pks_seqResidual
        simp [pks_cMatVec_id]
      · intro a ha
        unfold pks_cascadeFwdPrefix pks_initAnc
        have hne : a.val ≠ 0 := by omega
        simp [hne]
  | k + 1, hk => by
      have ih := pks_cascadeFwdPrefix_true_slots W B psi k (Nat.le_of_succ_le hk)
      have hslot_zero : pks_cascadeFwdPrefix true W B k (Nat.le_of_succ_le hk) (pks_initAnc psi)
          ⟨k + 1, Nat.succ_lt_succ hk⟩ = fun _ => 0 :=
        ih.2 ⟨k + 1, Nat.succ_lt_succ hk⟩ (Nat.lt_succ_self k)
      constructor
      · unfold pks_cascadeFwdPrefix pks_roundStep pks_roundProj
        simp only [Fin.val_zero, ↓reduceIte]
        have hsucc_eq : (⟨k, hk⟩ : Fin m).succ = ⟨k + 1, Nat.succ_lt_succ hk⟩ := rfl
        rw [hsucc_eq, hslot_zero]
        have hz : cMatVec (matSub (matId D) (pks_conjProj (W ⟨k, hk⟩) B))
            (fun _ : Fin D => (0 : ComplexPair R)) = fun _ => 0 := by
          funext i; unfold cMatVec; exact finSum_eq_zero (fun _ => mul_zero _)
        rw [hz, ih.1]
        funext i
        rw [add_zero]
        simp only [pks_seqResidual]
        rw [pks_cMatVec_matMul]
        rfl
      · intro a ha
        unfold pks_cascadeFwdPrefix pks_roundStep
        have ha0 : a.val ≠ 0 := by omega
        have hak : a.val ≠ k + 1 := by omega
        simp only [ha0, hak, ↓reduceIte]
        exact ih.2 a (by omega)

/-- Reflection about `|0>_anc`: `Z_0 = (2 |0><0| - I_{m+1}) ⊗ I_D`. -/
def pks_reflectZero [CommRingOps R] {m D : Nat} (st : pks_AncState R m D) : pks_AncState R m D :=
  fun a i => if a.val = 0 then st a i else -(st a i)

theorem pks_reflectZero_decomp [CommRingOps R] {m D : Nat} (st : pks_AncState R m D) :
    pks_reflectZero st =
      pks_ancAdd (pks_ancNeg st) (pks_ancScale (ofReal (natCast 2)) (pks_initAnc (st 0))) := by
  funext a i
  unfold pks_reflectZero pks_ancAdd pks_ancNeg pks_ancScale pks_initAnc
  by_cases h0 : a.val = 0
  · have ha0 : a = (0 : Fin (m + 1)) := Fin.ext h0
    subst ha0
    simp only [Fin.val_zero, ↓reduceIte]
    ext <;> simp [ofReal, natCast] <;> poly_ring_r
  · simp only [h0, ↓reduceIte]
    ext <;> simp [ofReal, natCast] <;> poly_ring_r

/-- **Reversible Phase-Kickback Coherent-OR Catalytic Unitary**:
    `U_PK = U_fwd† · ((2 |0><0| - I_{m+1}) ⊗ I_D) · U_fwd`
    using only `O(log m)` clean ancilla qubits (`Fin (m + 1)`). -/
def pks_phaseKickbackCascade [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (st : pks_AncState R m D) : pks_AncState R m D :=
  pks_cascadeBwd f_x W B (pks_reflectZero (pks_cascadeFwd f_x W B st))

/-- **Exact Phase-Kickback Coherent-OR Catalytic Residual Theorem**:
    For ANY `m` unitary scramblers `W_0, ..., W_{m-1}`, ANY bad set `B`, and ANY catalyst
    state `ψ ∈ C^D`:
    1. (`f_x = false`): `U_PK |0, ψ⟩ = +|0, ψ⟩` identically (one-sided zero error).
    2. (`f_x = true`): `U_PK |0, ψ⟩ = -|0, ψ⟩ + 2 · U_fwd† (|0⟩ ⊗ R_m |ψ⟩)`. -/
theorem pks_phase_kickback_cascade_exact_residual [CommRingOps R] {m D : Nat}
    (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hW : ∀ j, IsUnitaryMat (W j)) (psi : Fin D → ComplexPair R) :
    pks_phaseKickbackCascade false W B (pks_initAnc psi) = pks_initAnc psi ∧
    pks_phaseKickbackCascade true W B (pks_initAnc psi) =
      pks_ancAdd (pks_ancNeg (pks_initAnc psi))
        (pks_ancScale (ofReal (natCast 2))
          (pks_cascadeBwd true W B (pks_initAnc (cMatVec (pks_seqResidual m W B) psi)))) := by
  constructor
  · unfold pks_phaseKickbackCascade pks_cascadeFwd pks_cascadeBwd
    rw [pks_cascadeFwdPrefix_false W B m (Nat.le_refl m)]
    have href : pks_reflectZero (pks_initAnc (m := m) psi) = pks_initAnc psi := by
      funext a i
      unfold pks_reflectZero pks_initAnc
      by_cases h0 : a.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; ext <;> simp <;> poly_ring_r
    rw [href]
    have hinv := pks_cascadeFwdPrefix_left_inv false W B hW m (Nat.le_refl m) (pks_initAnc psi)
    rwa [pks_cascadeFwdPrefix_false W B m (Nat.le_refl m)] at hinv
  · unfold pks_phaseKickbackCascade pks_cascadeFwd pks_cascadeBwd
    rw [pks_reflectZero_decomp]
    have hneg_scale : ∀ st : pks_AncState R m D, pks_ancNeg st = pks_ancScale (-1) st := fun st => by
      funext a i; unfold pks_ancNeg pks_ancScale; poly_ring_r
    rw [pks_cascadeBwdPrefix_add, hneg_scale, pks_cascadeBwdPrefix_scale, pks_cascadeBwdPrefix_scale,
        pks_cascadeFwdPrefix_left_inv true W B hW m (Nat.le_refl m), ← hneg_scale]
    have hslot := (pks_cascadeFwdPrefix_true_slots W B psi m (Nat.le_refl m)).1
    have hW_eq : (fun j : Fin m => W ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl m)⟩) = W := by
      funext ⟨j, hj⟩; rfl
    rw [hW_eq] at hslot
    rw [hslot]

/-- **Exact Phase-Kickback Error Norm Squared and Real Overlap Identity**:
    On `f_x = true`, for every catalyst state `ψ ∈ C^D`:
    1. `‖U_PK |0, ψ⟩ - (-|0, ψ⟩)‖² = 4 · ‖R_m ψ‖²`,
    2. `⟨0, ψ | U_PK | 0, ψ⟩ = ofReal (-‖ψ‖² + 2 · ‖R_m ψ‖²)`. -/
theorem pks_phase_kickback_cascade_error_norm_sq [CommRingOps R] {m D : Nat}
    (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (hW : ∀ j, IsUnitaryMat (W j)) (psi : Fin D → ComplexPair R) :
    pks_ancNormSq (pks_ancSub (pks_phaseKickbackCascade true W B (pks_initAnc psi))
      (pks_ancNeg (pks_initAnc psi))) =
      natCast 4 * cNormSq (cMatVec (pks_seqResidual m W B) psi) ∧
    pks_ancInner (pks_initAnc psi) (pks_phaseKickbackCascade true W B (pks_initAnc psi)) =
      ofReal (-(cNormSq psi) + natCast 2 * cNormSq (cMatVec (pks_seqResidual m W B) psi)) := by
  have hex := (pks_phase_kickback_cascade_exact_residual W B hW psi).2
  let rmPsi := cMatVec (pks_seqResidual m W B) psi
  let delta := pks_cascadeBwd true W B (pks_initAnc (m := m) rmPsi)
  have hsub : pks_ancSub (pks_phaseKickbackCascade true W B (pks_initAnc psi))
      (pks_ancNeg (pks_initAnc psi)) = pks_ancScale (ofReal (natCast 2)) delta := by
    rw [hex]
    funext a i
    unfold pks_ancSub pks_ancAdd pks_ancNeg pks_ancScale
    poly_ring_r
  constructor
  · rw [hsub, pks_ancNormSq_scale]
    have h2sq : normSq (ofReal (natCast 2 : R)) = natCast 4 := by
      unfold normSq ofReal natCast; poly_ring_r
    rw [h2sq]
    dsimp only [delta, pks_cascadeBwd]
    rw [pks_cascadeBwdPrefix_preserves_normSq true W B hW m (Nat.le_refl m), pks_ancNormSq_initAnc]
  · rw [hex]
    have hlin : pks_ancInner (pks_initAnc (m := m) psi)
        (pks_ancAdd (pks_ancNeg (pks_initAnc (m := m) psi)) (pks_ancScale (ofReal (natCast 2)) delta)) =
        -(pks_ancInner (pks_initAnc (m := m) psi) (pks_initAnc (m := m) psi)) +
          ofReal (natCast 2) * pks_ancInner (pks_initAnc (m := m) psi) delta := by
      unfold pks_ancInner pks_ancAdd pks_ancNeg pks_ancScale
      have hneg : -(finSum (fun a : Fin (m + 1) => cInner (pks_initAnc (m := m) psi a) (pks_initAnc (m := m) psi a))) =
          finSum (fun a : Fin (m + 1) => -(cInner (pks_initAnc (m := m) psi a) (pks_initAnc (m := m) psi a))) := by
        rw [finSum_neg]
      rw [hneg, ← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro a
      rw [pks_cInner_add_right, cInner_scale_right]
      congr 1
      unfold cInner; rw [← finSum_neg]
      exact finSum_congr (fun i => by poly_ring_r)
    rw [hlin, pks_ancInner_self, pks_ancNormSq_initAnc]
    -- Compute ⟨0, ψ | U_fwd† | 0, R_m ψ⟩ = ⟨U_fwd | 0, ψ⟩ | 0, R_m ψ⟩ = ⟨R_m ψ | R_m ψ⟩ = ‖R_m ψ‖².
    have hinner_delta : pks_ancInner (pks_initAnc (m := m) psi) delta = ofReal (cNormSq rmPsi) := by
      dsimp only [delta, pks_cascadeBwd]
      have hadj : pks_ancInner (pks_initAnc (m := m) psi)
            (pks_cascadeBwdPrefix true W B m (Nat.le_refl m) (pks_initAnc (m := m) rmPsi)) =
          pks_ancInner (pks_cascadeFwdPrefix true W B m (Nat.le_refl m) (pks_initAnc (m := m) psi))
            (pks_initAnc (m := m) rmPsi) := by
        have hsymm : ∀ x y : pks_AncState R m D, conj (pks_ancInner x y) = pks_ancInner y x := by
          intro x y; unfold pks_ancInner; rw [conj_finSum]
          exact finSum_congr (fun a => conj_cInner (x a) (y a))
        have h2 := pks_cascadeFwdPrefix_adjoint true W B hW m (Nat.le_refl m)
          (pks_initAnc (m := m) rmPsi) (pks_initAnc (m := m) psi)
        have h3 := congrArg conj h2
        rw [hsymm, hsymm] at h3
        exact h3.symm
      rw [hadj, pks_ancInner_initAnc_right]
      have hslot := (pks_cascadeFwdPrefix_true_slots W B psi m (Nat.le_refl m)).1
      have hW_eq : (fun j : Fin m => W ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl m)⟩) = W := by
        funext ⟨j, hj⟩; rfl
      rw [hW_eq] at hslot
      rw [hslot, cInner_self_eq_ofReal_cNormSq]
    rw [hinner_delta]
    ext <;> simp [ofReal] <;> poly_ring_r

/-- Scaled Hadamard-test decision branches (`2 · U_dec |0>_out |0>_anc |ψ>_C`) over any ring `R`:
    - `branch0 = |0, ψ⟩ + U_PK |0, ψ⟩` (amplitude on `|0>_out`),
    - `branch1 = |0, ψ⟩ - U_PK |0, ψ⟩` (amplitude on `|1>_out`).
    Multiplying by `2` avoids division by `2`, so the theorem holds over arbitrary ordered rings. -/
def pks_hadTestBranch0 [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (psi : Fin D → ComplexPair R) : pks_AncState R m D :=
  pks_ancAdd (pks_initAnc psi) (pks_phaseKickbackCascade f_x W B (pks_initAnc psi))

def pks_hadTestBranch1 [CommRingOps R] {m D : Nat}
    (f_x : Bool) (W : Fin m → Mat D D (ComplexPair R)) (B : Fin D → Bool)
    (psi : Fin D → ComplexPair R) : pks_AncState R m D :=
  pks_ancSub (pks_initAnc psi) (pks_phaseKickbackCascade f_x W B (pks_initAnc psi))

/-- **End-to-End Coherent-OR Catalytic Probe EPR Restoration & Geometric Error Decay Theorem**:
    For ANY `m + 1` unitary scramblers `W_0, ..., W_m` with uniform relative contraction
    `‖Π_B (W_{j+1} W_j†) Π_B v‖² ≤ γ ‖Π_B v‖²` (`γ ≥ 0`), ANY bad set `B`, and ANY
    arbitrarily entangled catalyst+reference state `Ψ : Fin Rdim → Fin D → ComplexPair R`
    (including the maximally entangled EPR state `|Φ^+⟩_{CR}`):
    1. (`f_x = false`): zero error on every reference branch `r` (`branch0 = 2 |0, ψ_r⟩`,
       `branch1 = 0`).
    2. (`f_x = true`):
       - Exact wrong-answer norm squared `∑_r ‖branch0_r‖² = 4 · ∑_r ‖R_{m+1} ψ_r‖²`
         (i.e. `Pr[out = 0] = ∑_r ‖R_{m+1} ψ_r‖²`),
       - Exact total L2 state error from `2 |1, 0, Ψ⟩`:
         `∑_r (‖branch0_r‖² + ‖branch1_r - 2 |0, ψ_r⟩‖²) = 8 · ∑_r ‖R_{m+1} ψ_r‖²`
         (i.e. `‖U_dec |0, 0, Ψ⟩ - |1, 0, Ψ⟩‖² = 2 ∑_r ‖R_{m+1} ψ_r‖²`),
       - Exact real EPR amplitude overlap `∑_r ⟨0, ψ_r | branch1_r⟩ = ofReal(2 (‖Ψ‖² - ∑_r ‖R_{m+1} ψ_r‖²))`
         (i.e. `⟨1, 0, Ψ | U_dec | 0, 0, Ψ⟩ = ‖Ψ‖² - ∑_r ‖R_{m+1} ψ_r‖²`),
       - Geometric decay across all entangled catalyst+reference states:
         `∑_r ‖R_{m+1} ψ_r‖² ≤ γ^m · ∑_r ‖ψ_r‖²`. -/
theorem pks_coherent_or_catalytic_probe_epr_error_bound [LinearOrderedCommRing R]
    {m D Rdim : Nat}
    (W : Fin (m + 1) → Mat D D (ComplexPair R)) (B : Fin D → Bool) (γ : R)
    (hW : ∀ j, IsUnitaryMat (W j)) (hγ : le 0 γ)
    (hcontract : ∀ (j : Fin m) (v : Fin D → ComplexPair R),
      le (cNormSq (cMatVec (pks_projMat B)
            (cMatVec (matMul (W j.succ) (cAdjoint (W j.castSucc)))
              (cMatVec (pks_projMat B) v))))
         (γ * cNormSq (cMatVec (pks_projMat B) v)))
    (psiCR : Fin Rdim → Fin D → ComplexPair R) :
    let totNormSq := finSum (fun r : Fin Rdim => cNormSq (psiCR r))
    let totResSq := finSum (fun r : Fin Rdim =>
      cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))
    (∀ r : Fin Rdim,
      pks_hadTestBranch0 false W B (psiCR r) = pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r)) ∧
      pks_hadTestBranch1 false W B (psiCR r) = fun _ _ => 0) ∧
    finSum (fun r : Fin Rdim => pks_ancNormSq (pks_hadTestBranch0 true W B (psiCR r))) =
      natCast 4 * totResSq ∧
    finSum (fun r : Fin Rdim =>
      pks_ancNormSq (pks_hadTestBranch0 true W B (psiCR r)) +
      pks_ancNormSq (pks_ancSub (pks_hadTestBranch1 true W B (psiCR r))
        (pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r))))) =
      natCast 8 * totResSq ∧
    finSum (fun r : Fin Rdim =>
      pks_ancInner (pks_initAnc (psiCR r)) (pks_hadTestBranch1 true W B (psiCR r))) =
      ofReal (natCast 2 * (totNormSq - totResSq)) ∧
    le totResSq (pks_powR γ m * totNormSq) := by
  intro totNormSq totResSq
  have h2sq : normSq (ofReal (natCast 2 : R)) = natCast 4 := by
    unfold normSq ofReal natCast; poly_ring_r
  have hm2sq : normSq (-(ofReal (natCast 2 : R))) = natCast 4 := by
    unfold normSq ofReal natCast; simp; poly_ring_r
  -- Per-branch exact identities on `f_x = true`.
  have hbr0_norm : ∀ r : Fin Rdim,
      pks_ancNormSq (pks_hadTestBranch0 true W B (psiCR r)) =
        natCast 4 * cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)) := by
    intro r
    have hex := (pks_phase_kickback_cascade_exact_residual W B hW (psiCR r)).2
    have hsimp : pks_hadTestBranch0 true W B (psiCR r) =
        pks_ancScale (ofReal (natCast 2))
          (pks_cascadeBwd true W B (pks_initAnc (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))) := by
      unfold pks_hadTestBranch0; rw [hex]
      funext a i; unfold pks_ancAdd pks_ancNeg pks_ancScale; poly_ring_r
    rw [hsimp, pks_ancNormSq_scale, h2sq]
    unfold pks_cascadeBwd
    rw [pks_cascadeBwdPrefix_preserves_normSq true W B hW (m + 1) (Nat.le_refl _), pks_ancNormSq_initAnc]
  have hbr1_err : ∀ r : Fin Rdim,
      pks_ancNormSq (pks_ancSub (pks_hadTestBranch1 true W B (psiCR r))
        (pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r)))) =
        natCast 4 * cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)) := by
    intro r
    have hex := (pks_phase_kickback_cascade_exact_residual W B hW (psiCR r)).2
    have hsimp : pks_ancSub (pks_hadTestBranch1 true W B (psiCR r))
        (pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r))) =
        pks_ancScale (-(ofReal (natCast 2)))
          (pks_cascadeBwd true W B (pks_initAnc (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))) := by
      unfold pks_hadTestBranch1; rw [hex]
      funext a i; unfold pks_ancSub pks_ancAdd pks_ancNeg pks_ancScale
      ext <;> simp [ofReal, natCast] <;> poly_ring_r
    rw [hsimp, pks_ancNormSq_scale, hm2sq]
    unfold pks_cascadeBwd
    rw [pks_cascadeBwdPrefix_preserves_normSq true W B hW (m + 1) (Nat.le_refl _), pks_ancNormSq_initAnc]
  have hbr1_inner : ∀ r : Fin Rdim,
      pks_ancInner (pks_initAnc (psiCR r)) (pks_hadTestBranch1 true W B (psiCR r)) =
        ofReal (natCast 2 * (cNormSq (psiCR r) - cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))) := by
    intro r
    have hpk_in := (pks_phase_kickback_cascade_error_norm_sq W B hW (psiCR r)).2
    have hsub_in : pks_ancInner (pks_initAnc (m := m + 1) (psiCR r)) (pks_hadTestBranch1 true W B (psiCR r)) =
        pks_ancInner (pks_initAnc (m := m + 1) (psiCR r)) (pks_initAnc (m := m + 1) (psiCR r)) -
          pks_ancInner (pks_initAnc (m := m + 1) (psiCR r))
            (pks_phaseKickbackCascade true W B (pks_initAnc (m := m + 1) (psiCR r))) := by
      unfold pks_hadTestBranch1 pks_ancInner pks_ancSub
      rw [← finSum_sub]
      apply finSum_congr; intro a
      unfold cInner; rw [← finSum_sub]
      exact finSum_congr (fun i => by poly_ring_r)
    rw [hsub_in, pks_ancInner_self, pks_ancNormSq_initAnc, hpk_in]
    ext <;> simp [ofReal, natCast] <;> poly_ring_r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have hf := (pks_phase_kickback_cascade_exact_residual W B hW (psiCR r)).1
    constructor
    · unfold pks_hadTestBranch0; rw [hf]
      funext a i; unfold pks_ancAdd pks_ancScale
      ext <;> simp [ofReal, natCast] <;> poly_ring_r
    · unfold pks_hadTestBranch1; rw [hf]
      funext a i; unfold pks_ancSub; poly_ring_r
  · rw [finSum_congr hbr0_norm, finSum_mul_left]
  · rw [finSum_congr (fun r => by rw [hbr0_norm r, hbr1_err r])]
    have h44 : ∀ x : R, natCast 4 * x + natCast 4 * x = natCast 8 * x := fun x => by
      unfold natCast; poly_ring_r
    rw [finSum_congr (fun r => h44 _), finSum_mul_left]
  · rw [finSum_congr hbr1_inner, ← ofReal_finSum, finSum_mul_left, finSum_sub]
  · have hstep : ∀ r : Fin Rdim,
        le (cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))
           (pks_powR γ m * cNormSq (psiCR r)) :=
      fun r => pks_sequential_scrambled_bad_set_decay m W B γ hW hγ hcontract (psiCR r)
    have hdiff : le 0 (finSum (fun r : Fin Rdim =>
        pks_powR γ m * cNormSq (psiCR r) -
          cNormSq (cMatVec (pks_seqResidual (m + 1) W B) (psiCR r)))) :=
      finSum_nonneg (fun r => (le_iff_sub_nonneg _ _).mp (hstep r))
    rw [finSum_sub, finSum_mul_left] at hdiff
    exact (le_iff_sub_nonneg _ _).mpr hdiff

/-- **Algebraic Cancellation in Parallel Non-Cumulative Transitions**:
    For any unitary matrices `H, U, D_a, D_b`, the relative transition between
    `W_a = H D_a U H` and `W_b = H D_b U H` cancels `U` identically:
      `W_a W_b† = H D_a D_b† H†`.
    When `D_a, D_b` are linear trace phases and `U = U_inv`, the non-Clifford inversion
    cancels out, reducing `W_a W_b†` to a pure Pauli-X shift. -/
theorem pks_parallel_inv_cancels_in_relative_transition [CommRingOps R] {D : Nat}
    (H U Da Db : Mat D D (ComplexPair R))
    (hH : IsUnitaryMat H) (hU : IsUnitaryMat U) :
    matMul (matMul H (matMul Da (matMul U H)))
      (cAdjoint (matMul H (matMul Db (matMul U H)))) =
    matMul H (matMul Da (matMul (cAdjoint Db) (cAdjoint H))) := by
  rw [pks_cAdjoint_matMul, pks_cAdjoint_matMul, pks_cAdjoint_matMul]
  calc matMul (matMul H (matMul Da (matMul U H)))
          (matMul (matMul (matMul (cAdjoint H) (cAdjoint U)) (cAdjoint Db)) (cAdjoint H))
      = matMul H (matMul Da (matMul U
          (matMul (matMul H (cAdjoint H))
            (matMul (cAdjoint U) (matMul (cAdjoint Db) (cAdjoint H)))))) := by
          simp only [matMul_assoc]
    _ = matMul H (matMul Da
          (matMul (matMul U (cAdjoint U)) (matMul (cAdjoint Db) (cAdjoint H)))) := by
          rw [hH.2, matMul_id_left, matMul_assoc]
    _ = matMul H (matMul Da (matMul (cAdjoint Db) (cAdjoint H))) := by
          rw [hU.2, matMul_id_left]

/-- Consecutive relative transition of a cumulative walk equals the next step unitary:
    `W_{j+1} W_j† = K_{j+1}` when `W_j = K_j · ... · K_0`. -/
theorem pks_prefixCumUnitary_rel_step [CommRingOps R] {D m : Nat}
    (K : Fin (m + 1) → Mat D D (ComplexPair R))
    (hK : ∀ j, IsUnitaryMat (K j)) (j : Fin m) :
    matMul (pks_prefixCumUnitary K j.succ) (cAdjoint (pks_prefixCumUnitary K j.castSucc)) =
      K j.succ := by
  have hstep : pks_prefixCumUnitary K j.succ =
      matMul (K j.succ) (pks_prefixCumUnitary K j.castSucc) := by
    unfold pks_prefixCumUnitary
    simp only [Fin.val_succ, Fin.val_castSucc, pks_cumUnitary]
    rfl
  have hUj : IsUnitaryMat (pks_prefixCumUnitary K j.castSucc) :=
    pks_cumUnitary_unitary (j.val + 1) _ (fun r => hK _)
  rw [hstep, matMul_assoc, hUj.2, matMul_id_right]

/-- **Cumulative-Walk EPR Restoration Corollary**:
    Applying the Phase-Kickback Coherent-OR Catalytic Cascade to the cumulative walk
    `W_j = K_j · ... · K_0` directly eliminates `U_inv` cancellation: if each incremental step
    `K_{j+1}` satisfies `‖Π_B K_{j+1} Π_B v‖² ≤ γ ‖Π_B v‖²`, then for every entangled
    catalyst+reference state `Ψ_{CR}`, the total residual `∑_r ‖R_walk(m+1) ψ_r‖²` decays
    geometrically as `≤ γ^m · ‖Ψ_{CR}‖²`. -/
theorem pks_cumulative_walk_epr_error_bound [LinearOrderedCommRing R] {m D Rdim : Nat}
    (K : Fin (m + 1) → Mat D D (ComplexPair R)) (B : Fin D → Bool) (γ : R)
    (hK : ∀ j, IsUnitaryMat (K j)) (hγ : le 0 γ)
    (hstep : ∀ (j : Fin m) (v : Fin D → ComplexPair R),
      le (cNormSq (cMatVec (pks_projMat B) (cMatVec (K j.succ) (cMatVec (pks_projMat B) v))))
         (γ * cNormSq (cMatVec (pks_projMat B) v)))
    (psiCR : Fin Rdim → Fin D → ComplexPair R) :
    le (finSum (fun r : Fin Rdim =>
          cNormSq (cMatVec (pks_walkResidual (m + 1) K B) (psiCR r))))
       (pks_powR γ m * finSum (fun r : Fin Rdim => cNormSq (psiCR r))) := by
  have hW : ∀ j : Fin (m + 1), IsUnitaryMat (pks_prefixCumUnitary K j) :=
    fun j => pks_cumUnitary_unitary (j.val + 1) _ (fun r => hK _)
  have hmain := pks_coherent_or_catalytic_probe_epr_error_bound
    (pks_prefixCumUnitary K) B γ hW hγ
    (fun j v => by rw [pks_prefixCumUnitary_rel_step K hK j]; exact hstep j v)
    psiCR
  have hwalk_eq :
      finSum (fun r : Fin Rdim => cNormSq (cMatVec (pks_walkResidual (m + 1) K B) (psiCR r))) =
      finSum (fun r : Fin Rdim =>
        cNormSq (cMatVec (pks_seqResidual (m + 1) (pks_prefixCumUnitary K) B) (psiCR r))) :=
    finSum_congr (fun r => pks_walkResidual_normSq_eq (m + 1) K B hK (psiCR r))
  rw [hwalk_eq]
  exact hmain.2.2.2.2

/-! ### Gate-level realization of a cascade round by the truncated Bennett probe

One physical round `j` of the cascade acts on the register
`(Bool × ((Clean × Fin D) × Fin (T_cut + 1))) × Fin (m + 1)`: the reusable `hit` qubit, the
reversible `CL` machine with catalyst `Fin D` and stall counter, and the `O(log m)`-qubit
timestamp ancilla `Fin (m + 1)`. The ancilla plays the role of the reference register of
`applyBijectionTensor`, so the probe `bennettProbe phi phiInv atRoot ans T_cut` is applied as the
basis-permutation unitary `U_P ⊗ I_anc`. Since `bennettProbe` is an involution under `hleft`
(`bennettProbe_involutive`), its pullback is its own inverse and `U_P = U_P†`; the same gate
serves as compute and uncompute. -/

/-- Full physical register of one round: `hit`, machine + catalyst + stall counter, ancilla. -/
abbrev pks_FullState (R Clean : Type) (T_cut m D : Nat) :=
  (Bool × ((Clean × Fin D) × Fin (T_cut + 1))) × Fin (m + 1) → ComplexPair R

/-- A `D × D` gate `U` acting on the catalyst register `Fin D` only. -/
def pks_catalystGate [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (U : Mat D D (ComplexPair R)) (psi : pks_FullState R Clean T_cut m D) :
    pks_FullState R Clean T_cut m D :=
  fun ((h, ((cl, tau), c)), a) => finSum (fun sigma => U tau sigma * psi ((h, ((cl, sigma), c)), a))

/-- Ancilla transposition `0 ↔ j + 1` on `Fin (m + 1)`. -/
def pks_ancSwap {m : Nat} (j : Fin m) (a : Fin (m + 1)) : Fin (m + 1) :=
  if a.val = 0 then j.succ else if a.val = j.val + 1 then 0 else a

/-- `hit`-controlled ancilla swap `C-Swap_{hit → (0 ↔ j + 1)}`. -/
def pks_hitCSwap {Clean : Type} {T_cut m D : Nat} (j : Fin m)
    (psi : pks_FullState R Clean T_cut m D) : pks_FullState R Clean T_cut m D :=
  fun ((h, s), a) => psi ((h, s), if h then pks_ancSwap j a else a)

/-- Physical 5-stage round `W_j† · U_P · C-Swap_{hit → (0 ↔ j+1)} · U_P · W_j`. -/
def pks_physicalBennettRound [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D) (atRoot ans : Clean × Fin D → Bool)
    (W : Mat D D (ComplexPair R)) (j : Fin m) (psi : pks_FullState R Clean T_cut m D) :
    pks_FullState R Clean T_cut m D :=
  pks_catalystGate (cAdjoint W)
    (applyBijectionTensor (bennettProbe phi phiInv atRoot ans T_cut)
      (pks_hitCSwap j
        (applyBijectionTensor (bennettProbe phi phiInv atRoot ans T_cut)
          (pks_catalystGate W psi))))

/-- Clean embedding `|false⟩_hit |clean0, 0⟩ ⊗ st` of an ancilla+catalyst state. -/
def pks_embedCleanAnc [CommRingOps R] {Clean : Type} [DecidableEq Clean] {T_cut m D : Nat}
    (clean0 : Clean) (st : pks_AncState R m D) : pks_FullState R Clean T_cut m D :=
  fun ((h, ((cl, tau), c)), a) => if h = false ∧ cl = clean0 ∧ c.val = 0 then st a tau else 0

/-- Pointwise clean-input action of the probe, read off from `truncated_bennett_probe_exact_epr`:
    on `(b, ((clean0, τ), 0))` it flips `hit` by `f_x ∧ ¬inBad τ` and restores everything else. -/
theorem pks_bennettProbe_clean_action {Clean : Type} [DecidableEq Clean] {D T_cut : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin D → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin D → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    (b : Bool) (tau : Fin D) :
    bennettProbe phi phiInv atRoot ans T_cut (b, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) =
      (xor b (f_x && !(inBad tau)), ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)) := by
  have hepr := truncated_bennett_probe_exact_epr (Rdim := 1) (R := Nat) (T_cut := T_cut)
    phi phiInv hleft atRoot ans clean0 f_x inBad hfast hslow
    (xor b (f_x && !(inBad tau))) (fun _ _ => 1)
  have hx := congrFun hepr ((b, ((clean0, tau), ⟨0, Nat.zero_lt_succ T_cut⟩)), (0 : Fin 1))
  simp only [applyBijectionTensor, bennettProbe_diagonal_all phi phiInv hleft,
    initProbeEPR] at hx
  rw [bennettProbe_diagonal_all phi phiInv hleft]
  refine Prod.ext ?_ rfl
  generalize (let dMid := (htIter (stallStep phi atRoot T_cut) T_cut
      ((clean0, tau), (⟨0, Nat.zero_lt_succ T_cut⟩ : Fin (T_cut + 1)))).1
    atRoot dMid && ans dMid) = fl at hx ⊢
  generalize (f_x && !(inBad tau)) = g at hx ⊢
  cases b <;> cases fl <;> cases g <;> simp_all

/-- Scrambled-swap form of the round projector split: for a unitary `W`,
    `W† (Π_B W u + (I - Π_B) W v) = Q u + (I - Q) v` with `Q = W† Π_B W`. -/
theorem pks_conjProj_split_apply [CommRingOps R] {D : Nat}
    {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W) (B : Fin D → Bool)
    (u v : Fin D → ComplexPair R) :
    cMatVec (cAdjoint W) (fun sigma => if B sigma then cMatVec W u sigma else cMatVec W v sigma) =
      fun i => cMatVec (pks_conjProj W B) u i +
        cMatVec (matSub (matId D) (pks_conjProj W B)) v i := by
  have hWv : cMatVec (cAdjoint W) (cMatVec W v) = v := by
    rw [← pks_cMatVec_matMul, hW.1, pks_cMatVec_id]
  have hfun : (fun sigma => if B sigma then cMatVec W u sigma else cMatVec W v sigma) =
      fun sigma => cMatVec (pks_projMat B) (cMatVec W u) sigma +
        (cMatVec W v sigma - cMatVec (pks_projMat B) (cMatVec W v) sigma) := by
    funext sigma
    rw [pks_cMatVec_projMat, pks_cMatVec_projMat]
    cases B sigma <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> poly_ring_r
  rw [hfun, pks_cMatVec_add, pks_cMatVec_sub, hWv, pks_cMatVec_sub_mat, pks_cMatVec_id]
  unfold pks_conjProj
  simp only [pks_cMatVec_matMul]

/-- `pks_roundStep` written as a catalyst-scrambled, flag-controlled ancilla swap:
    `V_j(Q_eff) st = W† (a ↦ W st_{swap_{g(σ)}(a)})` with `g(σ) = f_x ∧ ¬B(σ)`. -/
theorem pks_roundStep_eq_scrambled_swap [CommRingOps R] {m D : Nat}
    {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W) (f_x : Bool) (B : Fin D → Bool)
    (j : Fin m) (st : pks_AncState R m D) (a : Fin (m + 1)) :
    pks_roundStep (pks_roundProj f_x W B) j st a =
      cMatVec (cAdjoint W)
        (fun sigma => cMatVec W (st (if (f_x && !(B sigma)) then pks_ancSwap j a else a)) sigma) := by
  have hWW : ∀ v : Fin D → ComplexPair R, cMatVec (cAdjoint W) (cMatVec W v) = v := fun v => by
    rw [← pks_cMatVec_matMul, hW.1, pks_cMatVec_id]
  cases f_x with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [show (fun sigma => cMatVec W (st a) sigma) = cMatVec W (st a) from rfl, hWW]
      funext i
      unfold pks_roundStep pks_roundProj
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub0 : matSub (matId D : Mat D D (ComplexPair R)) (matId D) = matZero D D := by
        funext r c; unfold matSub matZero; poly_ring_r
      rw [hsub0]
      by_cases h0 : a.val = 0
      · have ha0 : a = (0 : Fin (m + 1)) := Fin.ext h0
        subst ha0
        simp only [Fin.val_zero, ↓reduceIte, pks_cMatVec_id, pks_cMatVec_zero, add_zero]
      · by_cases hj : a.val = j.val + 1
        · have haj : a = j.succ := Fin.ext (by simp [hj])
          subst haj
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, pks_cMatVec_id,
            pks_cMatVec_zero, zero_add]
        · simp only [h0, hj, ↓reduceIte]
  | true =>
      simp only [Bool.true_and]
      have hfun : (fun sigma => cMatVec W (st (if !(B sigma) then pks_ancSwap j a else a)) sigma) =
          fun sigma => if B sigma then cMatVec W (st a) sigma
            else cMatVec W (st (pks_ancSwap j a)) sigma := by
        funext sigma; cases B sigma <;> rfl
      rw [hfun, pks_conjProj_split_apply hW B]
      funext i
      unfold pks_roundStep pks_roundProj pks_ancSwap
      simp only [↓reduceIte]
      by_cases h0 : a.val = 0
      · have ha0 : a = (0 : Fin (m + 1)) := Fin.ext h0
        subst ha0
        simp only [Fin.val_zero, ↓reduceIte]
      · by_cases hj : a.val = j.val + 1
        · have haj : a = j.succ := Fin.ext (by simp [hj])
          subst haj
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
          exact add_comm _ _
        · simp only [h0, hj, ↓reduceIte]
          rw [pks_cMatVec_sub_mat, pks_cMatVec_id]
          poly_ring_r

/-- **Gate-Level Bennett-Probe Round Realization Theorem**: under the reversible-`CL`
    hypotheses `(hleft, hfast, hslow)` of `truncated_bennett_probe_exact_epr` and a unitary
    scrambler `W`, the physical round maps every cleanly embedded state `|false, clean0, 0⟩ ⊗ st`
    to `|false, clean0, 0⟩ ⊗ V_j(Q_eff(f_x, W, inBad)) st`. The `hit` qubit, the machine register
    and the stall counter are restored with no residual garbage, and the induced operator on
    `C^{m+1}_anc ⊗ C^D_cat` is exactly `pks_roundStep (pks_roundProj f_x W inBad) j`. -/
theorem pks_physicalBennettRound_realizes_roundStep [CommRingOps R]
    {Clean : Type} [DecidableEq Clean] {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin D → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin D → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    {W : Mat D D (ComplexPair R)} (hW : IsUnitaryMat W)
    (j : Fin m) (st : pks_AncState R m D) :
    pks_physicalBennettRound (T_cut := T_cut) phi phiInv atRoot ans W j
        (pks_embedCleanAnc clean0 st) =
      pks_embedCleanAnc clean0 (pks_roundStep (pks_roundProj f_x W inBad) j st) := by
  have hP := pks_bennettProbe_clean_action phi phiInv hleft atRoot ans clean0 f_x inBad
    hfast hslow
  funext ⟨⟨h, ⟨⟨cl, tau⟩, c⟩⟩, a⟩
  by_cases hc : h = false ∧ cl = clean0 ∧ c.val = 0
  · obtain ⟨rfl, rfl, hc0⟩ := hc
    have hcz : c = ⟨0, Nat.zero_lt_succ T_cut⟩ := Fin.ext hc0
    subst hcz
    simp only [pks_physicalBennettRound, pks_catalystGate, applyBijectionTensor, pks_hitCSwap,
      hP, pks_embedCleanAnc, Bool.xor_self, Bool.false_xor,
      and_self, ↓reduceIte]
    rw [pks_roundStep_eq_scrambled_swap hW f_x inBad j st a]
    rfl
  · simp only [pks_physicalBennettRound, pks_catalystGate, applyBijectionTensor, pks_hitCSwap,
      bennettProbe_diagonal_all phi phiInv hleft, pks_embedCleanAnc, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false, hc, ↓reduceIte, mul_zero, finSum_zero]

/-- Physical forward cascade: the first `k ≤ m` physical rounds. -/
def pks_physCascadeFwdPrefix [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D) (atRoot ans : Clean × Fin D → Bool)
    (W : Fin m → Mat D D (ComplexPair R)) :
    (k : Nat) → (k ≤ m) → pks_FullState R Clean T_cut m D → pks_FullState R Clean T_cut m D
  | 0, _, psi => psi
  | k + 1, hk, psi =>
      pks_physicalBennettRound phi phiInv atRoot ans (W ⟨k, hk⟩) ⟨k, hk⟩
        (pks_physCascadeFwdPrefix phi phiInv atRoot ans W k (Nat.le_of_succ_le hk) psi)

/-- Physical backward cascade: the first `k ≤ m` physical rounds in reverse order. -/
def pks_physCascadeBwdPrefix [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D) (atRoot ans : Clean × Fin D → Bool)
    (W : Fin m → Mat D D (ComplexPair R)) :
    (k : Nat) → (k ≤ m) → pks_FullState R Clean T_cut m D → pks_FullState R Clean T_cut m D
  | 0, _, psi => psi
  | k + 1, hk, psi =>
      pks_physCascadeBwdPrefix phi phiInv atRoot ans W k (Nat.le_of_succ_le hk)
        (pks_physicalBennettRound phi phiInv atRoot ans (W ⟨k, hk⟩) ⟨k, hk⟩ psi)

/-- Physical reflection `Z_0 = 2 |0⟩⟨0|_anc - I` on the timestamp ancilla. -/
def pks_physReflectZero [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (psi : pks_FullState R Clean T_cut m D) : pks_FullState R Clean T_cut m D :=
  fun (x, a) => if a.val = 0 then psi (x, a) else -(psi (x, a))

/-- Full physical Bennett-probe cascade: `m` rounds, `Z_0`, `m` inverse rounds. -/
def pks_physicalBennettCascade [CommRingOps R] {Clean : Type} {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D) (atRoot ans : Clean × Fin D → Bool)
    (W : Fin m → Mat D D (ComplexPair R)) (psi : pks_FullState R Clean T_cut m D) :
    pks_FullState R Clean T_cut m D :=
  pks_physCascadeBwdPrefix phi phiInv atRoot ans W m (Nat.le_refl m)
    (pks_physReflectZero
      (pks_physCascadeFwdPrefix phi phiInv atRoot ans W m (Nat.le_refl m) psi))

theorem pks_physReflectZero_embed [CommRingOps R] {Clean : Type} [DecidableEq Clean]
    {T_cut m D : Nat} (clean0 : Clean) (st : pks_AncState R m D) :
    pks_physReflectZero (pks_embedCleanAnc (T_cut := T_cut) clean0 st) =
      pks_embedCleanAnc clean0 (pks_reflectZero st) := by
  funext ⟨⟨h, ⟨⟨cl, tau⟩, c⟩⟩, a⟩
  simp only [pks_physReflectZero, pks_embedCleanAnc, pks_reflectZero]
  by_cases hc : h = false ∧ cl = clean0 ∧ c.val = 0
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte, neg_zero, ite_self]

/-- **Physical Bennett-Probe Cascade Realization**: under the hypotheses of
    `pks_physicalBennettRound_realizes_roundStep` (with one unitary scrambler per round), the
    full physical cascade maps `|false, clean0, 0⟩ ⊗ st` to
    `|false, clean0, 0⟩ ⊗ U_PK st` with `U_PK = pks_phaseKickbackCascade f_x W inBad`. -/
theorem pks_physicalBennettCascade_realizes [CommRingOps R]
    {Clean : Type} [DecidableEq Clean] {T_cut m D : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin D → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin D → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    (W : Fin m → Mat D D (ComplexPair R)) (hW : ∀ j, IsUnitaryMat (W j))
    (st : pks_AncState R m D) :
    pks_physicalBennettCascade (T_cut := T_cut) phi phiInv atRoot ans W
        (pks_embedCleanAnc clean0 st) =
      pks_embedCleanAnc clean0 (pks_phaseKickbackCascade f_x W inBad st) := by
  have hround := fun (j : Fin m) (s : pks_AncState R m D) =>
    pks_physicalBennettRound_realizes_roundStep (T_cut := T_cut) phi phiInv hleft atRoot ans
      clean0 f_x inBad hfast hslow (hW j) j s
  have hfwd : ∀ (k : Nat) (hk : k ≤ m) (s : pks_AncState R m D),
      pks_physCascadeFwdPrefix phi phiInv atRoot ans W k hk
          (pks_embedCleanAnc (T_cut := T_cut) clean0 s) =
        pks_embedCleanAnc clean0 (pks_cascadeFwdPrefix f_x W inBad k hk s) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk s
        simp only [pks_physCascadeFwdPrefix, pks_cascadeFwdPrefix]
        rw [ih (Nat.le_of_succ_le hk) s, hround]
  have hbwd : ∀ (k : Nat) (hk : k ≤ m) (s : pks_AncState R m D),
      pks_physCascadeBwdPrefix phi phiInv atRoot ans W k hk
          (pks_embedCleanAnc (T_cut := T_cut) clean0 s) =
        pks_embedCleanAnc clean0 (pks_cascadeBwdPrefix f_x W inBad k hk s) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk s
        simp only [pks_physCascadeBwdPrefix, pks_cascadeBwdPrefix]
        rw [hround, ih (Nat.le_of_succ_le hk)]
  unfold pks_physicalBennettCascade pks_phaseKickbackCascade pks_cascadeFwd pks_cascadeBwd
  rw [hfwd, pks_physReflectZero_embed, hbwd]

theorem pks_embedCleanAnc_ancAdd [CommRingOps R] {Clean : Type} [DecidableEq Clean]
    {T_cut m D : Nat} (clean0 : Clean) (u v : pks_AncState R m D) :
    pks_embedCleanAnc (T_cut := T_cut) clean0 (pks_ancAdd u v) =
      fun x => pks_embedCleanAnc clean0 u x + pks_embedCleanAnc clean0 v x := by
  funext ⟨⟨h, ⟨⟨cl, tau⟩, c⟩⟩, a⟩
  simp only [pks_embedCleanAnc, pks_ancAdd]
  by_cases hc : h = false ∧ cl = clean0 ∧ c.val = 0
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte, add_zero]

theorem pks_embedCleanAnc_ancSub [CommRingOps R] {Clean : Type} [DecidableEq Clean]
    {T_cut m D : Nat} (clean0 : Clean) (u v : pks_AncState R m D) :
    pks_embedCleanAnc (T_cut := T_cut) clean0 (pks_ancSub u v) =
      fun x => pks_embedCleanAnc clean0 u x - pks_embedCleanAnc clean0 v x := by
  funext ⟨⟨h, ⟨⟨cl, tau⟩, c⟩⟩, a⟩
  simp only [pks_embedCleanAnc, pks_ancSub]
  by_cases hc : h = false ∧ cl = clean0 ∧ c.val = 0
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte, sub_self]

/-- **End-to-End Physical Bennett-Probe Cascade EPR Error Bound**: for the reversible `CL`
    machine `(phi, phiInv, atRoot, ans, T_cut)` of `truncated_bennett_probe_exact_epr` and
    `m + 1` unitary scramblers, the physical Hadamard-test branches
    `|false, clean0, 0⟩ ⊗ |0, ψ_r⟩ ± U_cascade (|false, clean0, 0⟩ ⊗ |0, ψ_r⟩)` are exactly the
    clean embeddings of `pks_hadTestBranch0/1 f_x W inBad ψ_r`, so the `hit`, machine and stall
    registers end clean on every reference branch, and the branches obey the exact error
    identities and the geometric decay `∑_r ‖R_{m+1} ψ_r‖² ≤ γ^m ∑_r ‖ψ_r‖²` of
    `pks_coherent_or_catalytic_probe_epr_error_bound`. -/
theorem pks_physicalBennettCascade_epr_error_bound [LinearOrderedCommRing R]
    {Clean : Type} [DecidableEq Clean] {T_cut m D Rdim : Nat}
    (phi phiInv : Clean × Fin D → Clean × Fin D)
    (hleft : ∀ d, phiInv (phi d) = d)
    (atRoot ans : Clean × Fin D → Bool)
    (clean0 : Clean) (f_x : Bool) (inBad : Fin D → Bool)
    (hfast : ∀ tau, inBad tau = false →
      ∃ t0, t0 ≤ T_cut ∧
        atRoot (htIter phi t0 (clean0, tau)) = true ∧
        ans (htIter phi t0 (clean0, tau)) = f_x ∧
        ∀ j, j < t0 → atRoot (htIter phi j (clean0, tau)) = false)
    (hslow : ∀ tau, inBad tau = true →
      ∀ t, t ≤ T_cut → atRoot (htIter phi t (clean0, tau)) = false)
    (W : Fin (m + 1) → Mat D D (ComplexPair R)) (γ : R)
    (hW : ∀ j, IsUnitaryMat (W j)) (hγ : le 0 γ)
    (hcontract : ∀ (j : Fin m) (v : Fin D → ComplexPair R),
      le (cNormSq (cMatVec (pks_projMat inBad)
            (cMatVec (matMul (W j.succ) (cAdjoint (W j.castSucc)))
              (cMatVec (pks_projMat inBad) v))))
         (γ * cNormSq (cMatVec (pks_projMat inBad) v)))
    (psiCR : Fin Rdim → Fin D → ComplexPair R) :
    let totNormSq := finSum (fun r : Fin Rdim => cNormSq (psiCR r))
    let totResSq := finSum (fun r : Fin Rdim =>
      cNormSq (cMatVec (pks_seqResidual (m + 1) W inBad) (psiCR r)))
    (∀ r : Fin Rdim,
      (fun x => pks_embedCleanAnc (T_cut := T_cut) clean0 (pks_initAnc (psiCR r)) x +
          pks_physicalBennettCascade phi phiInv atRoot ans W
            (pks_embedCleanAnc clean0 (pks_initAnc (psiCR r))) x) =
        pks_embedCleanAnc clean0 (pks_hadTestBranch0 f_x W inBad (psiCR r)) ∧
      (fun x => pks_embedCleanAnc (T_cut := T_cut) clean0 (pks_initAnc (psiCR r)) x -
          pks_physicalBennettCascade phi phiInv atRoot ans W
            (pks_embedCleanAnc clean0 (pks_initAnc (psiCR r))) x) =
        pks_embedCleanAnc clean0 (pks_hadTestBranch1 f_x W inBad (psiCR r))) ∧
    (∀ r : Fin Rdim,
      pks_hadTestBranch0 false W inBad (psiCR r) =
        pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r)) ∧
      pks_hadTestBranch1 false W inBad (psiCR r) = fun _ _ => 0) ∧
    finSum (fun r : Fin Rdim => pks_ancNormSq (pks_hadTestBranch0 true W inBad (psiCR r))) =
      natCast 4 * totResSq ∧
    finSum (fun r : Fin Rdim =>
      pks_ancNormSq (pks_hadTestBranch0 true W inBad (psiCR r)) +
      pks_ancNormSq (pks_ancSub (pks_hadTestBranch1 true W inBad (psiCR r))
        (pks_ancScale (ofReal (natCast 2)) (pks_initAnc (psiCR r))))) =
      natCast 8 * totResSq ∧
    finSum (fun r : Fin Rdim =>
      pks_ancInner (pks_initAnc (psiCR r)) (pks_hadTestBranch1 true W inBad (psiCR r))) =
      ofReal (natCast 2 * (totNormSq - totResSq)) ∧
    le totResSq (pks_powR γ m * totNormSq) := by
  intro totNormSq totResSq
  have hcasc := fun (s : pks_AncState R (m + 1) D) =>
    pks_physicalBennettCascade_realizes (T_cut := T_cut) phi phiInv hleft atRoot ans
      clean0 f_x inBad hfast hslow W hW s
  refine ⟨fun r => ⟨?_, ?_⟩,
    pks_coherent_or_catalytic_probe_epr_error_bound W inBad γ hW hγ hcontract psiCR⟩
  · rw [hcasc, pks_hadTestBranch0, pks_embedCleanAnc_ancAdd]
  · rw [hcasc, pks_hadTestBranch1, pks_embedCleanAnc_ancSub]

end PhaseKickbackCascade

end PvPCore
