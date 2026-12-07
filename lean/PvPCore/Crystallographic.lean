/-
  PvPCore/Crystallographic.lean
  Formalization of the Temperley-Lieb Crystallographic Galois Degree Dichotomy:
    1. Exact polynomial quantum-dimension recurrence in `D = delta^2` (`qDimEven`, `qDimOddDiv`),
       closed forms & factorizations through `k = 7`, and monic integer polynomial structure
       for all levels `r >= 3`.
    2. Gauss's Monic Rational-Root Lemma (general `List Int`, degree-2, degree-3, and unreduced),
       the open unitary interval integer trichotomy `0 < D < 4 <-> D in {1, 2, 3}`,
       the Master Crystallographic Dichotomy (both for general monic polynomials and across
       every primitive level `r >= 3`), and zero-rational-root certificates for `P_5`, `P_7`, `P_8`.
    3. Exact real-root isolation in linearly ordered commutative rings and signature flip to
       indefinite `SU(p, q)` on every non-physical Galois conjugate sheet at `r = 5, 7, 8`,
       realized concretely in `PvPCore.ZPhi` (`Z[phi]` -> `Z[zeta_10]`) and `PvPCore.Dyadic`.
-/

import PvPCore.ZPhi

namespace PvPCore

/-! ### Part 1: Polynomial Quantum-Dimension Recurrence in `D = delta^2` -/

/-- Simultaneous structural recurrence computing `(Delta_{2m}(D), Delta_{2m+1}(D) / delta)`
    as integer polynomials in `D = delta^2`. -/
def qDimPair : Nat → Int → Int × Int
  | 0, _ => (1, 1)
  | m + 1, D =>
      let p := qDimPair m D
      let e' := D * p.2 - p.1
      (e', e' - p.2)

/-- Even quantum dimension `Delta_{2m}` as a polynomial in `D = delta^2`. -/
def qDimEven (m : Nat) (D : Int) : Int :=
  (qDimPair m D).1

/-- Odd quantum dimension divided by `delta`, `Delta_{2m+1} / delta`,
    as a polynomial in `D = delta^2`. -/
def qDimOddDiv (m : Nat) (D : Int) : Int :=
  (qDimPair m D).2

/-- Alias matching the full descriptive name `qDimOddDivDelta`. -/
abbrev qDimOddDivDelta := qDimOddDiv

theorem qDimEven_zero (D : Int) : qDimEven 0 D = 1 := rfl

theorem qDimOddDiv_zero (D : Int) : qDimOddDiv 0 D = 1 := rfl

theorem qDimEven_succ (m : Nat) (D : Int) :
    qDimEven (m + 1) D = D * qDimOddDiv m D - qDimEven m D := rfl

theorem qDimOddDiv_succ (m : Nat) (D : Int) :
    qDimOddDiv (m + 1) D = qDimEven (m + 1) D - qDimOddDiv m D := rfl

/-- Direct integer Chebyshev quantum-dimension recurrence
    `Delta_0 = 1, Delta_1 = delta, Delta_{k+2} = delta * Delta_{k+1} - Delta_k`. -/
def qDimInt (δ : Int) : Nat → Int
  | 0 => 1
  | 1 => δ
  | k + 2 => δ * qDimInt δ (k + 1) - qDimInt δ k

/-- Soundness of the even/odd `D = delta^2` recurrence against `Delta_{k+1} = delta * Delta_k - Delta_{k-1}`. -/
theorem qDimInt_pair (δ : Int) (m : Nat) :
    qDimInt δ (2 * m) = qDimEven m (δ * δ) ∧
    qDimInt δ (2 * m + 1) = δ * qDimOddDiv m (δ * δ) := by
  induction m with
  | zero =>
      simp [qDimInt, qDimEven, qDimOddDiv, qDimPair]
  | succ m ih =>
      rcases ih with ⟨he, ho⟩
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h3 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have he' : qDimInt δ (2 * (m + 1)) = qDimEven (m + 1) (δ * δ) := by
        rw [h2]
        simp only [qDimInt, qDimEven_succ]
        rw [ho, he]
        poly_ring_r
      have ho' : qDimInt δ (2 * (m + 1) + 1) = δ * qDimOddDiv (m + 1) (δ * δ) := by
        rw [h3]
        simp only [qDimInt, qDimOddDiv_succ, qDimEven_succ]
        rw [ho, he]
        poly_ring_r
      exact ⟨he', ho'⟩

theorem qDimInt_even (δ : Int) (m : Nat) :
    qDimInt δ (2 * m) = qDimEven m (δ * δ) :=
  (qDimInt_pair δ m).1

theorem qDimInt_odd (δ : Int) (m : Nat) :
    qDimInt δ (2 * m + 1) = δ * qDimOddDiv m (δ * δ) :=
  (qDimInt_pair δ m).2

-- Closed forms and primitive factorizations for k = 2, 3, 4, 5, 6, 7

/-- `Delta_2(D) = D - 1` (vanishes at `D = 1`, level `r = 3`). -/
theorem qDimEven_1 (D : Int) : qDimEven 1 D = D - 1 := by
  simp only [qDimEven, qDimPair]; poly_ring_r

/-- `Delta_3(D) / delta = D - 2` (vanishes at `D = 2`, level `r = 4`). -/
theorem qDimOddDiv_1 (D : Int) : qDimOddDiv 1 D = D - 2 := by
  simp only [qDimOddDiv, qDimPair]; poly_ring_r

/-- `Delta_4(D) = D^2 - 3D + 1` (minimal polynomial `P_5(D)` at `r = 5`, `D = phi^2`). -/
theorem qDimEven_2 (D : Int) : qDimEven 2 D = D ^ 2 - 3 * D + 1 := by
  simp only [qDimEven, qDimPair]; poly_ring_r

/-- `Delta_5(D) / delta = D^2 - 4D + 3` (at `r = 6`, `D = 3`). -/
theorem qDimOddDiv_2 (D : Int) : qDimOddDiv 2 D = D ^ 2 - 4 * D + 3 := by
  simp only [qDimOddDiv, qDimPair]; poly_ring_r

/-- Factorization `Delta_5(D) / delta = (D - 1)(D - 3)`, isolating the re-entrant
    sporadic classical `P` factor `D - 3` at `r = 6` (`delta = sqrt(3)`). -/
theorem qDimOddDiv_2_factored (D : Int) :
    qDimOddDiv 2 D = (D - 1) * (D - 3) := by
  rw [qDimOddDiv_2]; poly_ring_r

/-- `Delta_6(D) = D^3 - 5D^2 + 6D - 1` (minimal polynomial `P_7(D)` at `r = 7`). -/
theorem qDimEven_3 (D : Int) : qDimEven 3 D = D ^ 3 - 5 * D ^ 2 + 6 * D - 1 := by
  simp only [qDimEven, qDimPair]; poly_ring_r

/-- `Delta_7(D) / delta = D^3 - 6D^2 + 10D - 4`. -/
theorem qDimOddDiv_3 (D : Int) : qDimOddDiv 3 D = D ^ 3 - 6 * D ^ 2 + 10 * D - 4 := by
  simp only [qDimOddDiv, qDimPair]; poly_ring_r

/-- Factorization `Delta_7(D) / delta = (D - 2)(D^2 - 4D + 2)`,
    isolating the primitive minimal polynomial `P_8(D) = D^2 - 4D + 2` at `r = 8`. -/
theorem qDimOddDiv_3_factored (D : Int) :
    qDimOddDiv 3 D = (D - 2) * (D ^ 2 - 4 * D + 2) := by
  rw [qDimOddDiv_3]; poly_ring_r

-- Named primitive level minimal polynomials over `Int` and their homogenizations

def P3 (D : Int) : Int := D - 1
def P4 (D : Int) : Int := D - 2
def P5 (D : Int) : Int := D ^ 2 - 3 * D + 1
def P6 (D : Int) : Int := D - 3
def P7 (D : Int) : Int := D ^ 3 - 5 * D ^ 2 + 6 * D - 1
def P8 (D : Int) : Int := D ^ 2 - 4 * D + 2

def homP5 (p : Int) (q : Nat) : Int :=
  p ^ 2 - 3 * p * (q : Int) + (q : Int) ^ 2

def homP7 (p : Int) (q : Nat) : Int :=
  p ^ 3 - 5 * p ^ 2 * (q : Int) + 6 * p * (q : Int) ^ 2 - (q : Int) ^ 3

def homP8 (p : Int) (q : Nat) : Int :=
  p ^ 2 - 4 * p * (q : Int) + 2 * (q : Int) ^ 2

/-! ### Part 2: Monic Polynomials, Gauss's Monic Rational-Root Lemma, and the Crystallographic Dichotomy -/

/-- Evaluate the monic integer polynomial of degree `coeffs.length` whose lower coefficients
    are given in ascending order `[c_0, c_1, ..., c_{d-1}]`:
    `evalMonic [c_0, ..., c_{d-1}] D = D^d + c_{d-1}*D^{d-1} + ... + c_1*D + c_0`. -/
def evalMonic : List Int → Int → Int
  | [], _ => 1
  | c :: cs, D => c + D * evalMonic cs D

/-- Homogenized evaluation of a monic integer polynomial at a rational `p / q`:
    `evalMonicHom [c_0, ..., c_{d-1}] p q = p^d + c_{d-1}*p^{d-1}*q + ... + c_0*q^d`. -/
def evalMonicHom : List Int → Int → Nat → Int
  | [], _, _ => 1
  | c :: cs, p, q => c * (q : Int) ^ (cs.length + 1) + p * evalMonicHom cs p q

theorem evalMonicHom_one (coeffs : List Int) (p : Int) :
    evalMonicHom coeffs p 1 = evalMonic coeffs p := by
  induction coeffs with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalMonicHom, evalMonic, ih]
      change c * (1 : Int) ^ (cs.length + 1) + p * evalMonic cs p = c + p * evalMonic cs p
      rw [Int.one_pow, Int.mul_one]

/-- Structural identity: `evalMonicHom coeffs p q = p^(coeffs.length) + q * r`
    for some integer `r`. -/
theorem evalMonicHom_eq_pow_add_mul_q (coeffs : List Int) (p : Int) (q : Nat) :
    ∃ r : Int, evalMonicHom coeffs p q = p ^ coeffs.length + (q : Int) * r := by
  induction coeffs with
  | nil =>
      exact ⟨0, by simp [evalMonicHom]⟩
  | cons c cs ih =>
      rcases ih with ⟨r, hr⟩
      refine ⟨c * (q : Int) ^ cs.length + p * r, ?_⟩
      simp only [evalMonicHom, List.length_cons, hr]
      have hp : p * p ^ cs.length = p ^ (cs.length + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      have hq : (q : Int) ^ (cs.length + 1) = (q : Int) * (q : Int) ^ cs.length := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hq, ← hp]
      poly_ring_r

/-- Homogeneity of `evalMonicHom`: scaling `(p, q)` by `g` multiplies the value by `g^d`. -/
theorem evalMonicHom_mul_scale (coeffs : List Int) (p : Int) (q g : Nat) :
    evalMonicHom coeffs (p * (g : Int)) (q * g) =
      (g : Int) ^ coeffs.length * evalMonicHom coeffs p q := by
  induction coeffs with
  | nil =>
      simp [evalMonicHom]
  | cons c cs ih =>
      simp only [evalMonicHom, List.length_cons, ih]
      have hqg : ((q * g : Nat) : Int) ^ (cs.length + 1) =
          (q : Int) ^ (cs.length + 1) * (g : Int) ^ (cs.length + 1) := by
        rw [Int.natCast_mul, Int.mul_pow]
      have hgp : (g : Int) * (g : Int) ^ cs.length = (g : Int) ^ (cs.length + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hqg, ← hgp]
      poly_ring_r

/-- **Gauss's Monic Rational-Root Lemma (General `List Int`)**:
    If a reduced rational `p / q` (`Coprime |p| q`) is a root of any monic integer
    polynomial, then `q = 1` and `p` is an integer root. -/
theorem monic_rat_root_den_eq_one (coeffs : List Int) (p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q) (hroot : evalMonicHom coeffs p q = 0) :
    q = 1 ∧ evalMonic coeffs p = 0 := by
  rcases evalMonicHom_eq_pow_add_mul_q coeffs p q with ⟨r, hr⟩
  have hpdvd : (q : Int) ∣ p ^ coeffs.length := by
    refine ⟨-r, ?_⟩
    have hsum : p ^ coeffs.length + (q : Int) * r = 0 := hr.symm.trans hroot
    have hsub : p ^ coeffs.length - (q : Int) * (-r) = p ^ coeffs.length + (q : Int) * r := by
      poly_ring_r
    exact Int.sub_eq_zero.mp (hsub.trans hsum)
  have hnatdvd : q ∣ p.natAbs ^ coeffs.length := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp hpdvd
  have hcopPow : q.Coprime (p.natAbs ^ coeffs.length) :=
    (hcop.pow_left coeffs.length).symm
  have hq1 : q ∣ 1 := by
    have hmul : q ∣ p.natAbs ^ coeffs.length * 1 := by
      rw [Nat.mul_one]
      exact hnatdvd
    exact hcopPow.dvd_of_dvd_mul_left hmul
  have hqeq : q = 1 := Nat.dvd_one.mp hq1
  subst hqeq
  rw [evalMonicHom_one] at hroot
  exact ⟨rfl, hroot⟩

/-- Explicit degree-2 Gauss Monic Rational-Root Lemma:
    if `p^2 + a*p*q + b*q^2 = 0` with `Coprime |p| q`, then `q = 1`. -/
theorem monic_deg2_rat_root_den_eq_one (a b p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q)
    (hroot : p ^ 2 + a * p * (q : Int) + b * (q : Int) ^ 2 = 0) :
    q = 1 ∧ p ^ 2 + a * p + b = 0 := by
  have hhom : evalMonicHom [b, a] p q = 0 := by
    change b * (q : Int) ^ 2 + p * (a * (q : Int) ^ 1 + p * 1) = 0
    rw [← hroot]; poly_ring_r
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one [b, a] p q hcop hhom
  refine ⟨hq1, ?_⟩
  change b + p * (a + p * 1) = 0 at hint
  rw [← hint]; poly_ring_r

/-- Explicit degree-3 Gauss Monic Rational-Root Lemma:
    if `p^3 + a*p^2*q + b*p*q^2 + c*q^3 = 0` with `Coprime |p| q`, then `q = 1`. -/
theorem monic_deg3_rat_root_den_eq_one (a b c p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q)
    (hroot : p ^ 3 + a * p ^ 2 * (q : Int) + b * p * (q : Int) ^ 2 + c * (q : Int) ^ 3 = 0) :
    q = 1 ∧ p ^ 3 + a * p ^ 2 + b * p + c = 0 := by
  have hhom : evalMonicHom [c, b, a] p q = 0 := by
    change c * (q : Int) ^ 3 + p * (b * (q : Int) ^ 2 + p * (a * (q : Int) ^ 1 + p * 1)) = 0
    rw [← hroot]; poly_ring_r
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one [c, b, a] p q hcop hhom
  refine ⟨hq1, ?_⟩
  change c + p * (b + p * (a + p * 1)) = 0 at hint
  rw [← hint]; poly_ring_r

/-- Unreduced Gauss Monic Rational-Root Lemma:
    for any `(p : Int)` and `(q : Nat)` with `q > 0` (no coprimality hypothesis required),
    if `evalMonicHom coeffs p q = 0`, then `q ∣ p` and `p / q` is an exact integer root. -/
theorem monic_rat_root_is_int (coeffs : List Int) (p : Int) (q : Nat)
    (hq : 0 < q) (hroot : evalMonicHom coeffs p q = 0) :
    (q : Int) ∣ p ∧ evalMonic coeffs (p / (q : Int)) = 0 := by
  let g := p.natAbs.gcd q
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  have hgdvd_p_nat : g ∣ p.natAbs := Nat.gcd_dvd_left p.natAbs q
  have hgdvd_q : g ∣ q := Nat.gcd_dvd_right p.natAbs q
  have hgdvd_p : (g : Int) ∣ p := Int.ofNat_dvd_left.mpr hgdvd_p_nat
  let p' : Int := p / (g : Int)
  let q' : Nat := q / g
  have hp_eq : p' * (g : Int) = p := Int.ediv_mul_cancel hgdvd_p
  have hq_eq : q' * g = q := Nat.div_mul_cancel hgdvd_q
  have hcop : p'.natAbs.Coprime q' := by
    have hnatAbs : p'.natAbs = p.natAbs / g := by
      have hm : p'.natAbs * g = p.natAbs := by
        calc p'.natAbs * g = p'.natAbs * (g : Int).natAbs := by rw [Int.natAbs_natCast]
          _ = (p' * (g : Int)).natAbs := (Int.natAbs_mul p' (g : Int)).symm
          _ = p.natAbs := by rw [hp_eq]
      rw [← hm, Nat.mul_div_cancel p'.natAbs hgpos]
    rw [hnatAbs]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hscale : (g : Int) ^ coeffs.length * evalMonicHom coeffs p' q' = 0 := by
    rw [← evalMonicHom_mul_scale, hp_eq, hq_eq, hroot]
  have hgpow_ne : (g : Int) ^ coeffs.length ≠ 0 :=
    Int.pow_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgpos))
  have hroot' : evalMonicHom coeffs p' q' = 0 := by
    rcases Int.mul_eq_zero.mp hscale with h0 | h0
    · exact absurd h0 hgpow_ne
    · exact h0
  have ⟨hq'1, hint'⟩ := monic_rat_root_den_eq_one coeffs p' q' hcop hroot'
  have hqg : q = g := by
    rw [← hq_eq, hq'1, Nat.one_mul]
  rw [hqg]
  exact ⟨hgdvd_p, hint'⟩

/-- **Open Unitary Interval Integer Trichotomy**:
    the only integers strictly inside `(0, 4)` are `1`, `2`, and `3`. -/
theorem open_unitary_int_trichotomy (D : Int) :
    (0 < D ∧ D < 4) ↔ D = 1 ∨ D = 2 ∨ D = 3 := by
  constructor
  · rintro ⟨hlow, hhigh⟩
    match D, hlow, hhigh with
    | Int.ofNat 0, h, _ => exact absurd h (by decide)
    | Int.ofNat 1, _, _ => exact Or.inl rfl
    | Int.ofNat 2, _, _ => exact Or.inr (Or.inl rfl)
    | Int.ofNat 3, _, _ => exact Or.inr (Or.inr rfl)
    | Int.ofNat (n + 4), _, h =>
        have hlt : n + 4 < 4 := Int.ofNat_lt.mp h
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 n))
    | Int.negSucc _, h, _ => exact absurd h (fun h' => nomatch h')
  · rintro (rfl | rfl | rfl) <;> decide

/-- **Master Crystallographic Dichotomy Theorem (Reduced Form)**:
    If a monic integer polynomial has a reduced rational root `p / q` strictly inside `(0, 4)`,
    then `q = 1` and `p ∈ {1, 2, 3}` is an integer root. -/
theorem monic_rat_root_in_unitary_interval (coeffs : List Int) (p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q) (hlow : 0 < p) (hhigh : p < 4 * (q : Int))
    (hroot : evalMonicHom coeffs p q = 0) :
    q = 1 ∧ (p = 1 ∨ p = 2 ∨ p = 3) ∧ evalMonic coeffs p = 0 := by
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one coeffs p q hcop hroot
  have hbound : 0 < p ∧ p < 4 := by
    subst hq1
    exact ⟨hlow, by rwa [Int.natCast_one, Int.mul_one] at hhigh⟩
  exact ⟨hq1, (open_unitary_int_trichotomy p).mp hbound, hint⟩

/-- **Master Crystallographic Obstruction Theorem**:
    Any monic integer polynomial nonzero at `D = 1, 2, 3` has zero rational roots
    (reduced or unreduced) strictly inside the unitary interval `(0, 4)`. -/
theorem monic_poly_no_rat_root_in_unitary_interval (coeffs : List Int)
    (h1 : evalMonic coeffs 1 ≠ 0)
    (h2 : evalMonic coeffs 2 ≠ 0)
    (h3 : evalMonic coeffs 3 ≠ 0) :
    ∀ (p : Int) (q : Nat), 0 < q → 0 < p → p < 4 * (q : Int) →
      evalMonicHom coeffs p q ≠ 0 := by
  intro p q hq hlow hhigh hroot
  have ⟨hdvd, hint⟩ := monic_rat_root_is_int coeffs p q hq hroot
  let d : Int := p / (q : Int)
  have hmul : d * (q : Int) = p := Int.ediv_mul_cancel hdvd
  have hd_low : 0 < d := by
    rcases Int.lt_or_le 0 d with h | h
    · exact h
    · have hle : d * (q : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg q)
      rw [hmul] at hle
      exact absurd (Int.lt_of_lt_of_le hlow hle) (Int.lt_irrefl 0)
  have hd_high : d < 4 := by
    rcases Int.lt_or_le d 4 with h | h
    · exact h
    · have hle : 4 * (q : Int) ≤ d * (q : Int) :=
        Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg q)
      rw [hmul] at hle
      exact absurd (Int.lt_of_lt_of_le hhigh hle) (Int.lt_irrefl _)
  change evalMonic coeffs d = 0 at hint
  rcases (open_unitary_int_trichotomy d).mp ⟨hd_low, hd_high⟩ with h | h | h
  · rw [h] at hint; exact h1 hint
  · rw [h] at hint; exact h2 hint
  · rw [h] at hint; exact h3 hint

/-! #### Monic Polynomial Coefficient Structure for ALL Levels `r >= 3` -/

/-- Pointwise subtraction of coefficient lists. -/
def subCoeffs : List Int → List Int → List Int
  | [], [] => []
  | a :: as, b :: bs => (a - b) :: subCoeffs as bs
  | as, [] => as
  | [], _ => []

private theorem subCoeffs_length (as bs : List Int) (hlen : as.length = bs.length) :
    (subCoeffs as bs).length = as.length := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => rfl
      | cons _ _ => cases hlen
  | cons a as ih =>
      cases bs with
      | nil => cases hlen
      | cons b bs =>
          simp only [subCoeffs, List.length_cons] at hlen ⊢
          exact congrArg Nat.succ (ih bs (Nat.succ.inj hlen))

private theorem evalMonic_subCoeffs_append_one (as bs : List Int)
    (hlen : as.length = bs.length + 1) (D : Int) :
    evalMonic (subCoeffs as (bs ++ [1])) D = evalMonic as D - evalMonic bs D := by
  induction bs generalizing as with
  | nil =>
      cases as with
      | nil => cases hlen
      | cons a as' =>
          cases as' with
          | nil =>
              simp only [List.nil_append, subCoeffs, evalMonic]
              poly_ring_r
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              cases Nat.succ.inj hlen
  | cons b bs ih =>
      cases as with
      | nil => cases hlen
      | cons a as' =>
          simp only [List.cons_append, subCoeffs, evalMonic]
          have hlen' : as'.length = bs.length + 1 := Nat.succ.inj hlen
          rw [ih as' hlen']
          poly_ring_r

/-- Exact lower-coefficient lists of `(qDimEven m, qDimOddDiv m)`, certifying
    that every `Delta_{2m}(D)` and `Delta_{2m+1}(D)/delta` is a monic integer polynomial
    of degree `m`. -/
def qDimCoeffsPair : Nat → List Int × List Int
  | 0 => ([], [])
  | m + 1 =>
      let p := qDimCoeffsPair m
      let e' := subCoeffs (0 :: p.2) (p.1 ++ [1])
      let o' := subCoeffs e' (p.2 ++ [1])
      (e', o')

def qDimEvenCoeffs (m : Nat) : List Int := (qDimCoeffsPair m).1
def qDimOddDivCoeffs (m : Nat) : List Int := (qDimCoeffsPair m).2

theorem qDimCoeffsPair_spec (m : Nat) :
    (qDimEvenCoeffs m).length = m ∧
    (qDimOddDivCoeffs m).length = m ∧
    (∀ D : Int, evalMonic (qDimEvenCoeffs m) D = qDimEven m D) ∧
    (∀ D : Int, evalMonic (qDimOddDivCoeffs m) D = qDimOddDiv m D) := by
  induction m with
  | zero =>
      exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | succ m ih =>
      rcases ih with ⟨hle, hlo, he, ho⟩
      have hlenE : (0 :: qDimOddDivCoeffs m).length = (qDimEvenCoeffs m ++ [1]).length := by
        simp [hlo, hle]
      have hle' : (qDimEvenCoeffs (m + 1)).length = m + 1 := by
        change (subCoeffs (0 :: qDimOddDivCoeffs m) (qDimEvenCoeffs m ++ [1])).length = m + 1
        rw [subCoeffs_length _ _ hlenE]
        simp [hlo]
      have hlenO : (qDimEvenCoeffs (m + 1)).length = (qDimOddDivCoeffs m ++ [1]).length := by
        simp [hle', hlo]
      have hlo' : (qDimOddDivCoeffs (m + 1)).length = m + 1 := by
        change (subCoeffs (qDimEvenCoeffs (m + 1)) (qDimOddDivCoeffs m ++ [1])).length = m + 1
        rw [subCoeffs_length _ _ hlenO]
        exact hle'
      have he' : ∀ D : Int, evalMonic (qDimEvenCoeffs (m + 1)) D = qDimEven (m + 1) D := by
        intro D
        change evalMonic (subCoeffs (0 :: qDimOddDivCoeffs m) (qDimEvenCoeffs m ++ [1])) D = _
        rw [evalMonic_subCoeffs_append_one _ _ (by simp [hlo, hle])]
        simp only [evalMonic, Int.zero_add, ho D, he D, qDimEven_succ]
      have ho' : ∀ D : Int, evalMonic (qDimOddDivCoeffs (m + 1)) D = qDimOddDiv (m + 1) D := by
        intro D
        change evalMonic (subCoeffs (qDimEvenCoeffs (m + 1)) (qDimOddDivCoeffs m ++ [1])) D = _
        rw [evalMonic_subCoeffs_append_one _ _ (by simp [hle', hlo])]
        rw [he' D, ho D, qDimOddDiv_succ]
      exact ⟨hle', hlo', he', ho'⟩

/-- Unified reduced quantum-dimension polynomial coefficients for index `k`:
    even `k = 2m` gives `Delta_{2m}(D)`, odd `k = 2m+1` gives `Delta_{2m+1}(D)/delta`. -/
def qDimRedCoeffs (k : Nat) : List Int :=
  if k % 2 = 0 then qDimEvenCoeffs (k / 2) else qDimOddDivCoeffs (k / 2)

/-- Unified reduced quantum dimension `qDimRed k D` (`Delta_k` for even `k`, `Delta_k/delta` for odd `k`). -/
def qDimRed (k : Nat) (D : Int) : Int :=
  evalMonic (qDimRedCoeffs k) D

/-- Homogenized reduced quantum dimension `qDimRedHom k p q`. -/
def qDimRedHom (k : Nat) (p : Int) (q : Nat) : Int :=
  evalMonicHom (qDimRedCoeffs k) p q

theorem qDimRed_even (m : Nat) (D : Int) : qDimRed (2 * m) D = qDimEven m D := by
  unfold qDimRed qDimRedCoeffs
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv]
  exact (qDimCoeffsPair_spec m).2.2.1 D

theorem qDimRed_odd (m : Nat) (D : Int) : qDimRed (2 * m + 1) D = qDimOddDiv m D := by
  unfold qDimRed qDimRedCoeffs
  have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hmod, ↓reduceIte, hdiv]
  exact (qDimCoeffsPair_spec m).2.2.2 D

/-- **All-Levels Crystallographic Dichotomy (`∀ r ≥ 3`)**:
    Across every Temperley-Lieb truncation level `r ≥ 3`, a reduced rational `p / q ∈ (0, 4)`
    is a primitive level-`r` quantum-dimension root (vanishing at `k = r - 1` and nonzero
    at every intermediate `1 ≤ k < r - 1`) IF AND only IF `(r, p, q)` is one of the
    three classical crystallographic islands `(3, 1, 1)`, `(4, 2, 1)`, or `(6, 3, 1)`. -/
theorem crystallographic_all_levels_dichotomy (r : Nat) (hr : 3 ≤ r)
    (p : Int) (q : Nat) (hcop : p.natAbs.Coprime q)
    (hlow : 0 < p) (hhigh : p < 4 * (q : Int)) :
    (qDimRedHom (r - 1) p q = 0 ∧ ∀ k, 1 ≤ k → k < r - 1 → qDimRedHom k p q ≠ 0) ↔
    (r = 3 ∧ p = 1 ∧ q = 1) ∨ (r = 4 ∧ p = 2 ∧ q = 1) ∨ (r = 6 ∧ p = 3 ∧ q = 1) := by
  constructor
  · rintro ⟨hzero, hprim⟩
    have ⟨hq1, hp123, hint⟩ :=
      monic_rat_root_in_unitary_interval (qDimRedCoeffs (r - 1)) p q hcop hlow hhigh hzero
    subst hq1
    have hprim1 : ∀ k, 1 ≤ k → k < r - 1 → qDimRed k p ≠ 0 := by
      intro k hk1 hkr h0
      apply hprim k hk1 hkr
      unfold qDimRedHom
      rw [evalMonicHom_one]
      exact h0
    rcases hp123 with rfl | rfl | rfl
    · match r, hr with
      | 0, h | 1, h | 2, h => exact absurd h (by decide)
      | 3, _ => exact Or.inl ⟨rfl, rfl, rfl⟩
      | n + 4, _ =>
          exact absurd rfl
            (hprim1 2 (by decide) (Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left 3 n)))
    · match r, hr, hint with
      | 0, h, _ | 1, h, _ | 2, h, _ => exact absurd h (by decide)
      | 3, _, h => exact absurd h (by decide)
      | 4, _, _ => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | n + 5, _, _ =>
          exact absurd rfl
            (hprim1 3 (by decide) (Nat.lt_of_lt_of_le (by decide : 3 < 4) (Nat.le_add_left 4 n)))
    · match r, hr, hint with
      | 0, h, _ | 1, h, _ | 2, h, _ => exact absurd h (by decide)
      | 3, _, h | 4, _, h | 5, _, h => exact absurd h (by decide)
      | 6, _, _ => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      | n + 7, _, _ =>
          exact absurd rfl
            (hprim1 5 (by decide) (Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_add_left 6 n)))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      match k, hk1, hkr with
      | 0, h, _ => exact absurd h (by decide)
      | 1, _, _ => decide
      | n + 2, _, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      match k, hk1, hkr with
      | 0, h, _ => exact absurd h (by decide)
      | 1, _, _ | 2, _, _ => decide
      | n + 3, _, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      match k, hk1, hkr with
      | 0, h, _ => exact absurd h (by decide)
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => decide
      | n + 5, _, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 5 n))

/-- **All-Levels Crystallographic Dichotomy (Unreduced Rational Form, `∀ r ≥ 3`)**:
    For any positive denominator `q > 0` and integer `p` with `0 < p / q < 4` (no coprimality
    assumption required), `p / q` is a primitive level-`r` quantum-dimension root IF AND only IF
    `(r, p/q) ∈ {(3, 1), (4, 2), (6, 3)}`. -/
theorem crystallographic_all_levels_dichotomy_unreduced (r : Nat) (hr : 3 ≤ r)
    (p : Int) (q : Nat) (hq : 0 < q) (hlow : 0 < p) (hhigh : p < 4 * (q : Int)) :
    (qDimRedHom (r - 1) p q = 0 ∧ ∀ k, 1 ≤ k → k < r - 1 → qDimRedHom k p q ≠ 0) ↔
    (r = 3 ∧ p = (q : Int)) ∨ (r = 4 ∧ p = 2 * (q : Int)) ∨ (r = 6 ∧ p = 3 * (q : Int)) := by
  let g := p.natAbs.gcd q
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right p.natAbs hq
  have hgdvd_p : (g : Int) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left p.natAbs q)
  have hgdvd_q : g ∣ q := Nat.gcd_dvd_right p.natAbs q
  let p' : Int := p / (g : Int)
  let q' : Nat := q / g
  have hp_eq : p' * (g : Int) = p := Int.ediv_mul_cancel hgdvd_p
  have hq_eq : q' * g = q := Nat.div_mul_cancel hgdvd_q
  have hcop : p'.natAbs.Coprime q' := by
    have hnatAbs : p'.natAbs = p.natAbs / g := by
      have hm : p'.natAbs * g = p.natAbs := by
        calc p'.natAbs * g = p'.natAbs * (g : Int).natAbs := by rw [Int.natAbs_natCast]
          _ = (p' * (g : Int)).natAbs := (Int.natAbs_mul p' (g : Int)).symm
          _ = p.natAbs := by rw [hp_eq]
      rw [← hm, Nat.mul_div_cancel p'.natAbs hgpos]
    rw [hnatAbs]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hlow' : 0 < p' := by
    rcases Int.lt_or_le 0 p' with h | h
    · exact h
    · have hle : p' * (g : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg g)
      rw [hp_eq] at hle
      exact absurd (Int.lt_of_lt_of_le hlow hle) (Int.lt_irrefl 0)
  have hhigh' : p' < 4 * (q' : Int) := by
    rcases Int.lt_or_le p' (4 * (q' : Int)) with h | h
    · exact h
    · have hmul : 4 * (q' : Int) * (g : Int) ≤ p' * (g : Int) :=
        Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg g)
      have hqg : 4 * (q' : Int) * (g : Int) = 4 * (q : Int) := by
        rw [Int.mul_assoc, ← Int.natCast_mul, hq_eq]
      rw [hqg, hp_eq] at hmul
      exact absurd (Int.lt_of_lt_of_le hhigh hmul) (Int.lt_irrefl _)
  have hscale_iff : ∀ k, qDimRedHom k p q = 0 ↔ qDimRedHom k p' q' = 0 := by
    intro k
    unfold qDimRedHom
    rw [← hp_eq, ← hq_eq, evalMonicHom_mul_scale]
    have hgpow_ne : (g : Int) ^ (qDimRedCoeffs k).length ≠ 0 :=
      Int.pow_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hgpos))
    constructor
    · intro h0
      rcases Int.mul_eq_zero.mp h0 with h1 | h2
      · exact absurd h1 hgpow_ne
      · exact h2
    · intro h0; rw [h0, Int.mul_zero]
  have hred := crystallographic_all_levels_dichotomy r hr p' q' hcop hlow' hhigh'
  constructor
  · rintro ⟨h0, hprim⟩
    have h0' : qDimRedHom (r - 1) p' q' = 0 := (hscale_iff (r - 1)).mp h0
    have hprim' : ∀ k, 1 ≤ k → k < r - 1 → qDimRedHom k p' q' ≠ 0 := by
      intro k hk1 hkr hk0
      exact hprim k hk1 hkr ((hscale_iff k).mpr hk0)
    rcases hred.mp ⟨h0', hprim'⟩ with ⟨rfl, hp1, hq1⟩ | ⟨rfl, hp2, hq1⟩ | ⟨rfl, hp3, hq1⟩
    · left; refine ⟨rfl, ?_⟩
      have hqg : q = g := by rw [← hq_eq, hq1, Nat.one_mul]
      rw [← hp_eq, hp1, Int.one_mul, hqg]
    · right; left; refine ⟨rfl, ?_⟩
      have hqg : q = g := by rw [← hq_eq, hq1, Nat.one_mul]
      rw [← hp_eq, hp2, hqg]
    · right; right; refine ⟨rfl, ?_⟩
      have hqg : q = g := by rw [← hq_eq, hq1, Nat.one_mul]
      rw [← hp_eq, hp3, hqg]
  · intro hcases
    have hqnz : (q : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hq)
    have hred_rhs : (r = 3 ∧ p' = 1 ∧ q' = 1) ∨ (r = 4 ∧ p' = 2 ∧ q' = 1) ∨ (r = 6 ∧ p' = 3 ∧ q' = 1) := by
      rcases hcases with ⟨rfl, hpq⟩ | ⟨rfl, hpq⟩ | ⟨rfl, hpq⟩
      · have hqg : g = q := by
          dsimp only [g]; rw [hpq, Int.natAbs_natCast, Nat.gcd_self]
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'1 : p' = 1 := by
          have : p' * (q : Int) = 1 * (q : Int) := by rw [← hqg, hp_eq, hpq, Int.one_mul, hqg]
          exact Int.eq_of_mul_eq_mul_right hqnz this
        exact Or.inl ⟨rfl, hp'1, hq'1⟩
      · have hqg : g = q := by
          dsimp only [g]
          have habs : p.natAbs = 2 * q := by
            rw [hpq, Int.natAbs_mul, Int.natAbs_natCast]; rfl
          rw [habs]
          exact Nat.gcd_eq_right ⟨2, Nat.mul_comm 2 q⟩
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'2 : p' = 2 := by
          have : p' * (q : Int) = 2 * (q : Int) := by rw [← hqg, hp_eq, hpq, hqg]
          exact Int.eq_of_mul_eq_mul_right hqnz this
        exact Or.inr (Or.inl ⟨rfl, hp'2, hq'1⟩)
      · have hqg : g = q := by
          dsimp only [g]
          have habs : p.natAbs = 3 * q := by
            rw [hpq, Int.natAbs_mul, Int.natAbs_natCast]; rfl
          rw [habs]
          exact Nat.gcd_eq_right ⟨3, Nat.mul_comm 3 q⟩
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'3 : p' = 3 := by
          have : p' * (q : Int) = 3 * (q : Int) := by rw [← hqg, hp_eq, hpq, hqg]
          exact Int.eq_of_mul_eq_mul_right hqnz this
        exact Or.inr (Or.inr ⟨rfl, hp'3, hq'1⟩)
    have ⟨h0', hprim'⟩ := hred.mpr hred_rhs
    refine ⟨(hscale_iff (r - 1)).mpr h0', fun k hk1 hkr hk0 => hprim' k hk1 hkr ((hscale_iff k).mp hk0)⟩

/-! #### Exact Classification for Levels `r = 3, 4, 5, 6, 7, 8` -/

/-- Classical `P` island `r = 3` (`D = 1`, `delta = 1`): exact integer root with all
    active intermediate quantum dimensions strictly positive (`Delta_1 / delta = 1 > 0`). -/
theorem r3_exact_int_root :
    P3 1 = 0 ∧ qDimEven 1 1 = 0 ∧ 0 < qDimOddDiv 0 1 := by
  decide

/-- Classical `P` island `r = 4` (`D = 2`, `delta = sqrt(2)`, Ising/Clifford):
    exact integer root with all active intermediate quantum dimensions strictly positive. -/
theorem r4_exact_int_root :
    P4 2 = 0 ∧ qDimOddDiv 1 2 = 0 ∧ 0 < qDimOddDiv 0 2 ∧ 0 < qDimEven 1 2 := by
  decide

/-- Re-entrant sporadic classical `P` island `r = 6` (`D = 3`, `delta = sqrt(3)`, metaplectic):
    exact integer root of the primitive factor `D - 3` of `Delta_5 / delta = (D - 1)(D - 3)`
    with ALL active intermediate quantum dimensions `Delta_1..Delta_4` strictly positive. -/
theorem r6_exact_int_root :
    P6 3 = 0 ∧ qDimOddDiv 2 3 = 0 ∧
    0 < qDimOddDiv 0 3 ∧ 0 < qDimEven 1 3 ∧ 0 < qDimOddDiv 1 3 ∧ 0 < qDimEven 2 3 := by
  decide

-- Zero integer roots & zero rational roots (anywhere in Q) for P_5, P_7, P_8

theorem P5_no_int_root (D : Int) : P5 D ≠ 0 := by
  unfold P5
  intro h
  have hcases : D ≤ 0 ∨ D = 1 ∨ D = 2 ∨ 3 ≤ D := by omega
  rcases hcases with hle | rfl | rfl | hge
  · have h1 : 0 ≤ D * D := int_mul_self_nonneg D
    have h2 : 0 ≤ -3 * D := by omega
    have hsq : D ^ 2 = D * D := by poly_ring_r
    omega
  · omega
  · omega
  · have h1 : 0 ≤ D * (D - 3) := Int.mul_nonneg (by omega) (by omega)
    have hid : D ^ 2 - 3 * D + 1 = D * (D - 3) + 1 := by poly_ring_r
    omega

theorem P5_no_rat_root (p : Int) (q : Nat) (hq : 0 < q) : homP5 p q ≠ 0 := by
  intro h
  have hhom : evalMonicHom [1, -3] p q = 0 := by
    change 1 * (q : Int) ^ 2 + p * (-3 * (q : Int) ^ 1 + p * 1) = 0
    rw [← h]; unfold homP5; poly_ring_r
  have ⟨_, hint⟩ := monic_rat_root_is_int [1, -3] p q hq hhom
  apply P5_no_int_root (p / (q : Int))
  unfold P5
  change 1 + (p / (q : Int)) * (-3 + (p / (q : Int)) * 1) = 0 at hint
  rw [← hint]; poly_ring_r

theorem P7_no_int_root (D : Int) : P7 D ≠ 0 := by
  unfold P7
  intro h
  have hfac : D * ((D - 2) * (D - 3)) = 1 := by
    have e : D * ((D - 2) * (D - 3)) = (D ^ 3 - 5 * D ^ 2 + 6 * D - 1) + 1 := by poly_ring_r
    rw [e, h]; rfl
  have hdvd : D ∣ 1 := ⟨(D - 2) * (D - 3), hfac.symm⟩
  have hnat : D.natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr hdvd
  have habs : D.natAbs = 1 := Nat.dvd_one.mp hnat
  have hpm : D = 1 ∨ D = -1 := by omega
  rcases hpm with rfl | rfl <;> omega

theorem P7_no_rat_root (p : Int) (q : Nat) (hq : 0 < q) : homP7 p q ≠ 0 := by
  intro h
  have hhom : evalMonicHom [-1, 6, -5] p q = 0 := by
    change (-1) * (q : Int) ^ 3 + p * (6 * (q : Int) ^ 2 + p * ((-5) * (q : Int) ^ 1 + p * 1)) = 0
    rw [← h]; unfold homP7; poly_ring_r
  have ⟨_, hint⟩ := monic_rat_root_is_int [-1, 6, -5] p q hq hhom
  apply P7_no_int_root (p / (q : Int))
  unfold P7
  change (-1) + (p / (q : Int)) * (6 + (p / (q : Int)) * ((-5) + (p / (q : Int)) * 1)) = 0 at hint
  rw [← hint]; poly_ring_r

theorem P8_no_int_root (D : Int) : P8 D ≠ 0 := by
  unfold P8
  intro h
  have hsq : (D - 2) * (D - 2) = 2 := by
    have e : (D - 2) * (D - 2) = (D ^ 2 - 4 * D + 2) + 2 := by poly_ring_r
    rw [e, h]; rfl
  have hcases : D ≤ 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 ∨ 4 ≤ D := by omega
  rcases hcases with hle | rfl | rfl | rfl | hge
  · have hpos : 2 ≤ 2 - D := by omega
    have h4 : 4 ≤ (2 - D) * (2 - D) := Int.mul_le_mul hpos hpos (by omega) (by omega)
    have heq : (2 - D) * (2 - D) = (D - 2) * (D - 2) := by poly_ring_r
    omega
  · omega
  · omega
  · omega
  · have hpos : 2 ≤ D - 2 := by omega
    have h4 : 4 ≤ (D - 2) * (D - 2) := Int.mul_le_mul hpos hpos (by omega) (by omega)
    omega

theorem P8_no_rat_root (p : Int) (q : Nat) (hq : 0 < q) : homP8 p q ≠ 0 := by
  intro h
  have hhom : evalMonicHom [2, -4] p q = 0 := by
    change 2 * (q : Int) ^ 2 + p * ((-4) * (q : Int) ^ 1 + p * 1) = 0
    rw [← h]; unfold homP8; poly_ring_r
  have ⟨_, hint⟩ := monic_rat_root_is_int [2, -4] p q hq hhom
  apply P8_no_int_root (p / (q : Int))
  unfold P8
  change 2 + (p / (q : Int)) * ((-4) + (p / (q : Int)) * 1) = 0 at hint
  rw [← hint]; poly_ring_r

/-- **Exact Crystallographic Classification across `r ∈ {3, 4, 5, 6, 7, 8}`**:
    `r ∈ {3, 4, 6}` have exact integer roots `D ∈ {1, 2, 3}` (degree-1 extensions `Q(delta_r^2) = Q`),
    whereas `r ∈ {5, 7, 8}` have zero rational roots (`[Q(delta_r^2) : Q] ≥ 2`, forcing
    non-trivial Galois conjugate sheets). -/
theorem crystallographic_classification_r3_to_r8 :
    (P3 1 = 0 ∧ P4 2 = 0 ∧ P6 3 = 0) ∧
    (∀ (p : Int) (q : Nat), 0 < q → homP5 p q ≠ 0) ∧
    (∀ (p : Int) (q : Nat), 0 < q → homP7 p q ≠ 0) ∧
    (∀ (p : Int) (q : Nat), 0 < q → homP8 p q ≠ 0) :=
  ⟨⟨rfl, rfl, rfl⟩, P5_no_rat_root, P7_no_rat_root, P8_no_rat_root⟩

/-! ### Part 3: Linearly Ordered Rings, Real-Root Isolation, and `SU(p, q)` Signature Flip -/

/-- Exact integer sign-change certificates enclosing all real roots of `P_5`, `P_7`, and `P_8`
    (zero floating-point arithmetic). -/
theorem P5_sign_changes :
    P5 0 = 1 ∧ P5 1 = -1 ∧ P5 2 = -1 ∧ P5 3 = 1 ∧
    0 < P5 0 ∧ P5 1 < 0 ∧ P5 2 < 0 ∧ 0 < P5 3 := by
  decide

theorem P7_sign_changes :
    P7 0 = -1 ∧ P7 1 = 1 ∧ P7 2 = -1 ∧ P7 3 = -1 ∧ P7 4 = 7 ∧
    P7 0 < 0 ∧ 0 < P7 1 ∧ P7 2 < 0 ∧ P7 3 < 0 ∧ 0 < P7 4 := by
  decide

theorem P8_sign_changes :
    P8 0 = 2 ∧ P8 1 = -1 ∧ P8 3 = -1 ∧ P8 4 = 2 ∧
    0 < P8 0 ∧ P8 1 < 0 ∧ P8 3 < 0 ∧ 0 < P8 4 := by
  decide

/-! #### Order facts in any `LinearOrderedCommRing` -/

namespace LinearOrderedCommRing

open CommRingOps

section Order

variable {R : Type} [LinearOrderedCommRing R]

theorem le_or_lt (a b : R) : le a b ∨ b < a := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem lt_or_le (a b : R) : a < b ∨ le b a := (le_or_lt b a).symm

theorem sub_nonneg_of_le {a b : R} (h : le a b) : le 0 (b - a) := by
  rcases h with h | h
  · exact Or.inl ((sub_pos_iff b a).mpr h)
  · exact Or.inr (by rw [h, sub_self])

theorem sub_neg_of_lt {a b : R} (h : a < b) : a - b < 0 := by
  rw [← neg_sub]
  exact (neg_neg_iff _).mpr ((sub_pos_iff b a).mpr h)

theorem natCast_nonneg (n : Nat) : le 0 (natCast n : R) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact Or.inl (add_pos_of_nonneg_of_pos ih zero_lt_one)

theorem natCast_pos {n : Nat} (h : 0 < n) : 0 < (natCast n : R) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact add_pos_of_nonneg_of_pos (natCast_nonneg k) zero_lt_one

theorem natCast_lt {m n : Nat} (h : m < n) : (natCast m : R) < natCast n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  have := add_lt_add_left (natCast_pos (R := R) (Nat.succ_pos k)) (natCast m)
  rwa [add_zero, ← natCast_add] at this

theorem one_lt_natCast {n : Nat} (h : 1 < n) : (1 : R) < natCast n := by
  have := natCast_lt (R := R) h
  rwa [natCast_one] at this

/-- A root `x = 0` cannot be identically equal to a positive quantity. -/
theorem false_of_root_eq_pos {x y : R} (hx : x = 0) (h : x = y) (hy : 0 < y) : False := by
  rw [← h, hx] at hy
  exact lt_irrefl 0 hy

/-- A root `x = 0` cannot be identically equal to a negative quantity. -/
theorem false_of_root_eq_neg {x y : R} (hx : x = 0) (h : x = -y) (hy : 0 < y) : False := by
  have := (neg_neg_iff y).mpr hy
  rw [← h, hx] at this
  exact lt_irrefl 0 this

end Order

/-! #### Quantum-dimension and level polynomials over any commutative ring `R` -/

section Polynomials

variable {R : Type} [CommRingOps R]

/-- `Delta_2(D) = D - 1`. -/
def qDim2R (D : R) : R := D - 1
/-- `Delta_3(D) / delta = D - 2`. -/
def qDim3DivR (D : R) : R := D - natCast 2
/-- `Delta_4(D) = D^2 - 3D + 1 = P_5(D)`. -/
def qDim4R (D : R) : R := D * D - natCast 3 * D + 1
/-- `Delta_5(D) / delta = D^2 - 4D + 3`. -/
def qDim5DivR (D : R) : R := D * D - natCast 4 * D + natCast 3
/-- `Delta_6(D) = D^3 - 5D^2 + 6D - 1 = P_7(D)`. -/
def qDim6R (D : R) : R := D * D * D - natCast 5 * (D * D) + natCast 6 * D - 1
/-- `P_8(D) = D^2 - 4D + 2`. -/
def P8R (D : R) : R := D * D - natCast 4 * D + natCast 2

/-- `Delta_5(D) / delta = (D - 1)(D - 3)`. -/
theorem qDim5DivR_factored (D : R) : qDim5DivR D = (D - 1) * (D - natCast 3) := by
  unfold qDim5DivR; poly_ring_r

/-- Exact algebraic reduction: `Delta_6(D) = (D - 1) * P_8(D) + 1`,
    so `Delta_6(D) = 1 > 0` at every root of `P_8(D) = 0`. -/
theorem qDim6R_mod_P8R (D : R) : qDim6R D = (D - 1) * P8R D + 1 := by
  unfold qDim6R P8R; poly_ring_r

end Polynomials

section Roots

variable {R : Type} [LinearOrderedCommRing R]

/-- `Delta_4(D) = D (D - 3) + 1` is positive for `D > 3`. -/
private theorem qDim4R_pos_of_gt3 {D : R} (h : natCast 3 < D) : 0 < qDim4R D := by
  rw [show qDim4R D = D * (D - natCast 3) + 1 by unfold qDim4R; poly_ring_r]
  exact add_pos (mul_pos (lt_trans (natCast_pos (by decide)) h) ((sub_pos_iff _ _).mpr h))
    zero_lt_one

/-! #### Exact root localization and signature flip in any `LinearOrderedCommRing R`

Each excluded interval is ruled out by one polynomial identity exhibiting `±P(D)` as a sum of
products of nonnegative quantities plus a positive constant. -/

/-- Every root of `P_5(D) = D^2 - 3D + 1` lies strictly in `(0, 1) ∪ (2, 3)`. -/
theorem P5R_root_localization (D : R) (hroot : qDim4R D = 0) :
    (0 < D ∧ D < 1) ∨ (natCast 2 < D ∧ D < natCast 3) := by
  rcases le_or_lt D 0 with h0 | h0
  · -- `D ≤ 0`: `P_5(D) = s^2 + 3s + 1` with `s = -D ≥ 0`.
    have hs := sub_nonneg_of_le h0
    exact (false_of_root_eq_pos hroot
      (show qDim4R D = (0 - D) * (0 - D) + natCast 3 * (0 - D) + 1 by unfold qDim4R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hs hs) (mul_nonneg (natCast_nonneg 3) hs))
        zero_lt_one)).elim
  rcases lt_or_le D 1 with h1 | h1
  · exact Or.inl ⟨h0, h1⟩
  rcases le_or_lt D (natCast 2) with h2 | h2
  · -- `1 ≤ D ≤ 2`: `-P_5(D) = (D - 1)(2 - D) + 1`.
    exact (false_of_root_eq_neg hroot
      (show qDim4R D = -((D - 1) * (natCast 2 - D) + 1) by unfold qDim4R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg_of_le h1) (sub_nonneg_of_le h2))
        zero_lt_one)).elim
  rcases lt_or_le D (natCast 3) with h3 | h3
  · exact Or.inr ⟨h2, h3⟩
  · -- `D ≥ 3`: `P_5(D) = t^2 + 3t + 1` with `t = D - 3 ≥ 0`.
    have ht := sub_nonneg_of_le h3
    exact (false_of_root_eq_pos hroot
      (show qDim4R D = (D - natCast 3) * (D - natCast 3) + natCast 3 * (D - natCast 3) + 1 by
        unfold qDim4R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ht ht) (mul_nonneg (natCast_nonneg 3) ht))
        zero_lt_one)).elim

/-- **Signature Flip at `r = 5` (`SU(2)_3` Fibonacci vs. Hyperbolic `SU(1, 1)`)**:
    In any linearly ordered commutative ring `R`, every root `D` of `P_5(D) = D^2 - 3D + 1 = 0`
    lies either on the physical sheet `D ∈ (2, 3)`, where `Delta_2, Delta_3/delta > 0`, or on the
    Galois conjugate sheet `D ∈ (0, 1)`, where `Delta_2(D) = D - 1 < 0` (indefinite `SU(1, 1)`). -/
theorem su11_signature_flip_r5 (D : R) (hroot : qDim4R D = 0) :
    ((0 < D ∧ D < 1) ∧ qDim2R D < 0 ∧ qDim3DivR D < 0) ∨
    ((natCast 2 < D ∧ D < natCast 3) ∧ 0 < qDim2R D ∧ 0 < qDim3DivR D) := by
  rcases P5R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨⟨h0, h1⟩, sub_neg_of_lt h1,
      sub_neg_of_lt (lt_trans h1 (one_lt_natCast (by decide)))⟩
  · exact Or.inr ⟨⟨h2, h3⟩, (sub_pos_iff _ _).mpr (lt_trans (one_lt_natCast (by decide)) h2),
      (sub_pos_iff _ _).mpr h2⟩

/-- Every root of `P_7(D) = D^3 - 5D^2 + 6D - 1` lies strictly in `(0, 1) ∪ (1, 2) ∪ (3, 4)`. -/
theorem P7R_root_localization (D : R) (hroot : qDim6R D = 0) :
    (0 < D ∧ D < 1) ∨ (1 < D ∧ D < natCast 2) ∨ (natCast 3 < D ∧ D < natCast 4) := by
  rcases le_or_lt D 0 with h0 | h0
  · -- `D ≤ 0`: `-P_7(D) = s^3 + 5s^2 + 6s + 1` with `s = -D ≥ 0`.
    have hs := sub_nonneg_of_le h0
    exact (false_of_root_eq_neg hroot
      (show qDim6R D = -((0 - D) * (0 - D) * (0 - D) + natCast 5 * ((0 - D) * (0 - D)) +
          natCast 6 * (0 - D) + 1) by unfold qDim6R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hs hs) hs)
        (mul_nonneg (natCast_nonneg 5) (mul_nonneg hs hs))) (mul_nonneg (natCast_nonneg 6) hs))
        zero_lt_one)).elim
  rcases lt_trichotomy D 1 with h1 | h1 | h1
  · exact Or.inl ⟨h0, h1⟩
  · -- `P_7(1) = 1`.
    subst h1
    exact (false_of_root_eq_pos hroot (show qDim6R (1 : R) = 1 by unfold qDim6R; poly_ring_r)
      zero_lt_one).elim
  rcases lt_or_le D (natCast 2) with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  rcases le_or_lt D (natCast 3) with h3 | h3
  · -- `2 ≤ D ≤ 3`: `-P_7(D) = D (D - 2)(3 - D) + 1`.
    exact (false_of_root_eq_neg hroot
      (show qDim6R D = -(D * ((D - natCast 2) * (natCast 3 - D)) + 1) by
        unfold qDim6R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (mul_nonneg (Or.inl h0)
        (mul_nonneg (sub_nonneg_of_le h2) (sub_nonneg_of_le h3))) zero_lt_one)).elim
  rcases lt_or_le D (natCast 4) with h4 | h4
  · exact Or.inr (Or.inr ⟨h3, h4⟩)
  · -- `D ≥ 4`: `P_7(D) = t^3 + 7t^2 + 14t + 7` with `t = D - 4 ≥ 0`.
    have ht := sub_nonneg_of_le h4
    exact (false_of_root_eq_pos hroot
      (show qDim6R D = (D - natCast 4) * (D - natCast 4) * (D - natCast 4) +
          natCast 7 * ((D - natCast 4) * (D - natCast 4)) + natCast 14 * (D - natCast 4) +
          natCast 7 by unfold qDim6R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ht ht) ht)
        (mul_nonneg (natCast_nonneg 7) (mul_nonneg ht ht))) (mul_nonneg (natCast_nonneg 14) ht))
        (natCast_pos (by decide)))).elim

/-- **Indefinite `SU(p, q)` Signature on Every Non-Physical Galois Sheet at `r = 7`**:
    In any linearly ordered commutative ring `R`, every root `D` of `P_7(D) = 0` lies on
    - the physical sheet `D ∈ (3, 4)`, where `Delta_2, Delta_3/delta, Delta_4, Delta_5/delta > 0`;
    - conjugate sheet 1 `D ∈ (0, 1)`, where `Delta_2(D) = D - 1 < 0`; or
    - conjugate sheet 2 `D ∈ (1, 2)`, where `Delta_2(D) > 0` but `Delta_3(D)/delta = D - 2 < 0`. -/
theorem su_indefinite_r7 (D : R) (hroot : qDim6R D = 0) :
    ((0 < D ∧ D < 1) ∧ qDim2R D < 0) ∨
    ((1 < D ∧ D < natCast 2) ∧ 0 < qDim2R D ∧ qDim3DivR D < 0) ∨
    ((natCast 3 < D ∧ D < natCast 4) ∧
      0 < qDim2R D ∧ 0 < qDim3DivR D ∧ 0 < qDim4R D ∧ 0 < qDim5DivR D) := by
  rcases P7R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨⟨h0, h1⟩, sub_neg_of_lt h1⟩
  · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, (sub_pos_iff _ _).mpr h1, sub_neg_of_lt h2⟩)
  · have hgt2 : natCast 2 < D := lt_trans (natCast_lt (by decide)) h3
    have hd1 : 0 < qDim2R D := (sub_pos_iff _ _).mpr (lt_trans (one_lt_natCast (by decide)) hgt2)
    refine Or.inr (Or.inr ⟨⟨h3, h4⟩, hd1, (sub_pos_iff _ _).mpr hgt2, qDim4R_pos_of_gt3 h3, ?_⟩)
    rw [qDim5DivR_factored]
    exact mul_pos hd1 ((sub_pos_iff _ _).mpr h3)

/-- Biconditional form at `r = 7`: a root `D` of `P_7(D) = 0` has all of
    `Delta_2, Delta_3/delta, Delta_4, Delta_5/delta` positive iff it lies in `(2, 4)`. -/
theorem su_indefinite_r7_iff (D : R) (hroot : qDim6R D = 0) :
    (0 < qDim2R D ∧ 0 < qDim3DivR D ∧ 0 < qDim4R D ∧ 0 < qDim5DivR D) ↔
    (natCast 2 < D ∧ D < natCast 4) := by
  rcases su_indefinite_r7 D hroot with
    ⟨⟨_, h1⟩, hneg2⟩ | ⟨⟨_, h2⟩, _, hneg3⟩ | ⟨⟨h3, h4⟩, hd1, hd2, hd4, hd5⟩
  · constructor
    · intro ⟨hpos2, _⟩; exact absurd (lt_trans hpos2 hneg2) (lt_irrefl 0)
    · intro ⟨hgt2, _⟩
      exact absurd (lt_trans (lt_trans (one_lt_natCast (by decide)) hgt2) h1) (lt_irrefl 1)
  · constructor
    · intro ⟨_, hpos3, _⟩; exact absurd (lt_trans hpos3 hneg3) (lt_irrefl 0)
    · intro ⟨hgt2, _⟩; exact absurd (lt_trans hgt2 h2) (lt_irrefl _)
  · exact ⟨fun _ => ⟨lt_trans (natCast_lt (by decide)) h3, h4⟩, fun _ => ⟨hd1, hd2, hd4, hd5⟩⟩

/-- Every root of `P_8(D) = D^2 - 4D + 2` lies strictly in `(0, 1) ∪ (3, 4)`. -/
theorem P8R_root_localization (D : R) (hroot : P8R D = 0) :
    (0 < D ∧ D < 1) ∨ (natCast 3 < D ∧ D < natCast 4) := by
  rcases le_or_lt D 0 with h0 | h0
  · -- `D ≤ 0`: `P_8(D) = s^2 + 4s + 2` with `s = -D ≥ 0`.
    have hs := sub_nonneg_of_le h0
    exact (false_of_root_eq_pos hroot
      (show P8R D = (0 - D) * (0 - D) + natCast 4 * (0 - D) + natCast 2 by unfold P8R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hs hs) (mul_nonneg (natCast_nonneg 4) hs))
        (natCast_pos (by decide)))).elim
  rcases lt_or_le D 1 with h1 | h1
  · exact Or.inl ⟨h0, h1⟩
  rcases le_or_lt D (natCast 3) with h3 | h3
  · -- `1 ≤ D ≤ 3`: `-P_8(D) = (D - 1)(3 - D) + 1`.
    exact (false_of_root_eq_neg hroot
      (show P8R D = -((D - 1) * (natCast 3 - D) + 1) by unfold P8R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg_of_le h1) (sub_nonneg_of_le h3))
        zero_lt_one)).elim
  rcases lt_or_le D (natCast 4) with h4 | h4
  · exact Or.inr ⟨h3, h4⟩
  · -- `D ≥ 4`: `P_8(D) = t^2 + 4t + 2` with `t = D - 4 ≥ 0`.
    have ht := sub_nonneg_of_le h4
    exact (false_of_root_eq_pos hroot
      (show P8R D = (D - natCast 4) * (D - natCast 4) + natCast 4 * (D - natCast 4) +
          natCast 2 by unfold P8R; poly_ring_r)
      (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ht ht) (mul_nonneg (natCast_nonneg 4) ht))
        (natCast_pos (by decide)))).elim

/-- **Signature Flip at `r = 8` (`P_8(D) = D^2 - 4D + 2`)**:
    In any linearly ordered commutative ring `R`, every root `D` of `P_8(D) = 0` lies either
    - on the physical sheet `D ∈ (3, 4)`, where `Delta_2, Delta_3/delta, Delta_4, Delta_5/delta,
      Delta_6` are all positive (`Delta_6(D) = 1` modulo `P_8`), or
    - on the Galois conjugate sheet `D ∈ (0, 1)`, where `Delta_2(D) = D - 1 < 0`. -/
theorem su11_signature_flip_r8 (D : R) (hroot : P8R D = 0) :
    ((0 < D ∧ D < 1) ∧ qDim2R D < 0 ∧ qDim3DivR D < 0) ∨
    ((natCast 3 < D ∧ D < natCast 4) ∧
      0 < qDim2R D ∧ 0 < qDim3DivR D ∧ 0 < qDim4R D ∧ 0 < qDim5DivR D ∧ 0 < qDim6R D) := by
  rcases P8R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨⟨h0, h1⟩, sub_neg_of_lt h1,
      sub_neg_of_lt (lt_trans h1 (one_lt_natCast (by decide)))⟩
  · have hgt2 : natCast 2 < D := lt_trans (natCast_lt (by decide)) h3
    have hd1 : 0 < qDim2R D := (sub_pos_iff _ _).mpr (lt_trans (one_lt_natCast (by decide)) hgt2)
    have hd5 : 0 < qDim5DivR D := by
      rw [qDim5DivR_factored]; exact mul_pos hd1 ((sub_pos_iff _ _).mpr h3)
    have hd6 : 0 < qDim6R D := by
      rw [qDim6R_mod_P8R, hroot, mul_zero, zero_add]; exact zero_lt_one
    exact Or.inr ⟨⟨h3, h4⟩, hd1, (sub_pos_iff _ _).mpr hgt2, qDim4R_pos_of_gt3 h3, hd5, hd6⟩

end Roots

end LinearOrderedCommRing

/-! ### Part 4: Concrete Galois Sheets in `Z[phi] ↪ Z[zeta_10]` and `Dyadic` -/

open LinearOrderedCommRing CommRingOps in
/-- Galois signature flip at `r = 5` in `Z[phi]` (`PvPCore.ZPhi`), bridged to `PvPCore.GoldenTL`:
    1. `phi^2` and its conjugate `conj(phi^2) = phi^{-2}` are roots of `P_5(D) = D^2 - 3D + 1`.
    2. `phi^2 ∈ (2, 3)` is the physical sheet, with `Delta_2(phi^2) = phi > 0`.
    3. `conj(phi^2) ∈ (0, 1)` is the conjugate sheet, with `Delta_2(conj(phi^2)) = -phi^{-1} < 0`.
    4. Under `toZeta10`, `conj` is `Zeta10.galoisTau`, which sends `Zeta10.qdim 2 = Zeta10.phi`
       to `Zeta10.neg Zeta10.phiInv`. -/
theorem ZPhi.golden_galois_signature_flip :
    qDim4R ZPhi.phiSq = 0 ∧ qDim4R (ZPhi.conj ZPhi.phiSq) = 0 ∧
    natCast 2 < ZPhi.phiSq ∧ ZPhi.phiSq < natCast 3 ∧
    0 < ZPhi.conj ZPhi.phiSq ∧ ZPhi.conj ZPhi.phiSq < 1 ∧
    qDim2R ZPhi.phiSq = ZPhi.phi ∧ qDim2R (ZPhi.conj ZPhi.phiSq) = ZPhi.neg ZPhi.phiInv ∧
    0 < ZPhi.qdim 2 ∧ ZPhi.conj (ZPhi.qdim 2) < 0 ∧
    Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv ∧
    ZPhi.toZeta10 (ZPhi.conj (ZPhi.qdim 2)) = Zeta10.galoisTau (Zeta10.qdim 2) := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide,
    rfl, rfl⟩

/-- Physical `r = 8` loop parameter `D_8 = 2 + sqrt(2)` in `PvPCore.Dyadic`. -/
def dyadicD8Phys : Dyadic := ⟨2, 1, 0⟩

/-- Galois-conjugate `r = 8` loop parameter `D_8^tau = 2 - sqrt(2)` in `PvPCore.Dyadic`. -/
def dyadicD8Conj : Dyadic := ⟨2, -1, 0⟩

/-- Both `2 + sqrt(2)` and `2 - sqrt(2)` are exact roots of `P_8(D) = D^2 - 4D + 2` in `Dyadic`,
    while `Delta_2(2 + sqrt(2)) = 1 + sqrt(2)` and `Delta_2(2 - sqrt(2)) = 1 - sqrt(2)`
    have opposite signs (`(1 + sqrt(2)) * (1 - sqrt(2)) = -1 < 0`). -/
theorem dyadic_r8_roots_and_flip :
    Dyadic.equiv (Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Phys dyadicD8Phys)
      (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Phys)) (Dyadic.ofInt 2)) Dyadic.zero ∧
    Dyadic.equiv (Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Conj dyadicD8Conj)
      (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Conj)) (Dyadic.ofInt 2)) Dyadic.zero ∧
    Dyadic.equiv
      (Dyadic.mul (Dyadic.sub dyadicD8Phys Dyadic.one) (Dyadic.sub dyadicD8Conj Dyadic.one))
      (Dyadic.ofInt (-1)) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ### Top-Level Bundled Signature-Flip Theorems -/

open LinearOrderedCommRing CommRingOps in
/-- **Signature flip at `r = 5`**: integer sign changes of `P_5` on `0, 1, 2, 3`; the
    ordered-ring sheet dichotomy (`D ∈ (0, 1)` with `Delta_2, Delta_3/delta < 0`, or
    `D ∈ (2, 3)` with both positive) in every `LinearOrderedCommRing`; and its concrete
    conjugate sheet in `Z[phi]`: `conj(phi^2) ∈ (0, 1)` with
    `Delta_2(conj(phi^2)) = conj(Delta_2(phi)) < 0`, matching
    `Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv`. -/
theorem su11_signature_flip_r5 :
    (P5 0 = 1 ∧ P5 1 = -1 ∧ P5 2 = -1 ∧ P5 3 = 1) ∧
    (∀ {R : Type} [LinearOrderedCommRing R] (D : R), qDim4R D = 0 →
      ((0 < D ∧ D < 1) ∧ qDim2R D < 0 ∧ qDim3DivR D < 0) ∨
      ((natCast 2 < D ∧ D < natCast 3) ∧ 0 < qDim2R D ∧ 0 < qDim3DivR D)) ∧
    (qDim4R (ZPhi.conj ZPhi.phiSq) = 0 ∧
      0 < ZPhi.conj ZPhi.phiSq ∧ ZPhi.conj ZPhi.phiSq < 1 ∧
      qDim2R (ZPhi.conj ZPhi.phiSq) = ZPhi.conj (ZPhi.qdim 2) ∧
      ZPhi.conj (ZPhi.qdim 2) < 0 ∧
      Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su11_signature_flip_r5 D hroot,
   ⟨rfl, by decide, by decide, rfl, by decide, rfl⟩⟩

open LinearOrderedCommRing CommRingOps in
/-- **Indefinite signature at `r = 7`**: integer sign changes of `P_7` on `0, ..., 4` (three
    real roots, in `(0, 1)`, `(1, 2)`, `(3, 4)`), and in every `LinearOrderedCommRing` the
    trichotomy of `su_indefinite_r7`: only the sheet `(3, 4)` has all active quantum dimensions
    positive; each conjugate sheet has a negative one. -/
theorem su_indefinite_r7 :
    (P7 0 = -1 ∧ P7 1 = 1 ∧ P7 2 = -1 ∧ P7 3 = -1 ∧ P7 4 = 7) ∧
    (∀ {R : Type} [LinearOrderedCommRing R] (D : R), qDim6R D = 0 →
      ((0 < D ∧ D < 1) ∧ qDim2R D < 0) ∨
      ((1 < D ∧ D < natCast 2) ∧ 0 < qDim2R D ∧ qDim3DivR D < 0) ∨
      ((natCast 3 < D ∧ D < natCast 4) ∧
        0 < qDim2R D ∧ 0 < qDim3DivR D ∧ 0 < qDim4R D ∧ 0 < qDim5DivR D)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su_indefinite_r7 D hroot⟩

open LinearOrderedCommRing CommRingOps in
/-- **Signature flip at `r = 8`**: integer sign changes of `P_8` on `0, 1, 3, 4`; the
    ordered-ring dichotomy of `su11_signature_flip_r8` in every `LinearOrderedCommRing`; and the
    concrete roots `2 ± sqrt(2)` in `PvPCore.Dyadic`. -/
theorem su11_signature_flip_r8 :
    (P8 0 = 2 ∧ P8 1 = -1 ∧ P8 3 = -1 ∧ P8 4 = 2) ∧
    (∀ {R : Type} [LinearOrderedCommRing R] (D : R), P8R D = 0 →
      ((0 < D ∧ D < 1) ∧ qDim2R D < 0 ∧ qDim3DivR D < 0) ∨
      ((natCast 3 < D ∧ D < natCast 4) ∧
        0 < qDim2R D ∧ 0 < qDim3DivR D ∧ 0 < qDim4R D ∧ 0 < qDim5DivR D ∧ 0 < qDim6R D)) ∧
    (Dyadic.equiv (Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Phys dyadicD8Phys)
        (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Phys)) (Dyadic.ofInt 2)) Dyadic.zero ∧
      Dyadic.equiv (Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Conj dyadicD8Conj)
        (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Conj)) (Dyadic.ofInt 2)) Dyadic.zero ∧
      Dyadic.equiv
        (Dyadic.mul (Dyadic.sub dyadicD8Phys Dyadic.one) (Dyadic.sub dyadicD8Conj Dyadic.one))
        (Dyadic.ofInt (-1))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su11_signature_flip_r8 D hroot,
   dyadic_r8_roots_and_flip⟩

end PvPCore
