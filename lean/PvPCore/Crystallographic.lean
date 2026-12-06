/-
  PvPCore/Crystallographic.lean
  Zero-sorry formalization of the Temperley-Lieb Crystallographic Galois Degree Dichotomy:
    1. Exact polynomial quantum-dimension recurrence in `D = delta^2` (`qDimEven`, `qDimOddDiv`),
       closed forms & factorizations through `k = 7`, and monic integer polynomial structure
       for all levels `r >= 3`.
    2. Gauss's Monic Rational-Root Lemma (general `List Int`, degree-2, degree-3, and unreduced),
       the open unitary interval integer trichotomy `0 < D < 4 <-> D in {1, 2, 3}`,
       the Master Crystallographic Dichotomy (both for general monic polynomials and across
       every primitive level `r >= 3`), and zero-rational-root certificates for `P_5`, `P_7`, `P_8`.
    3. Exact real-root isolation in linearly ordered commutative rings and signature flip to
       indefinite `SU(p, q)` on every non-physical Galois conjugate sheet at `r = 5, 7, 8`,
       bridged directly to `PvPCore.GoldenTL` (`Z[phi]` -> `Z[zeta_10]`) and `PvPCore.Dyadic`.
-/

import PvPCore.GoldenTL

namespace PvPCore

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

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
        grind
      have ho' : qDimInt δ (2 * (m + 1) + 1) = δ * qDimOddDiv (m + 1) (δ * δ) := by
        rw [h3]
        simp only [qDimInt, qDimOddDiv_succ, qDimEven_succ]
        rw [ho, he]
        grind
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
  simp only [qDimEven, qDimPair]; grind

/-- `Delta_3(D) / delta = D - 2` (vanishes at `D = 2`, level `r = 4`). -/
theorem qDimOddDiv_1 (D : Int) : qDimOddDiv 1 D = D - 2 := by
  simp only [qDimOddDiv, qDimPair]; grind

/-- `Delta_4(D) = D^2 - 3D + 1` (minimal polynomial `P_5(D)` at `r = 5`, `D = phi^2`). -/
theorem qDimEven_2 (D : Int) : qDimEven 2 D = D ^ 2 - 3 * D + 1 := by
  simp only [qDimEven, qDimPair]; grind

/-- `Delta_5(D) / delta = D^2 - 4D + 3` (at `r = 6`, `D = 3`). -/
theorem qDimOddDiv_2 (D : Int) : qDimOddDiv 2 D = D ^ 2 - 4 * D + 3 := by
  simp only [qDimOddDiv, qDimPair]; grind

/-- Factorization `Delta_5(D) / delta = (D - 1)(D - 3)`, isolating the re-entrant
    sporadic classical `P` factor `D - 3` at `r = 6` (`delta = sqrt(3)`). -/
theorem qDimOddDiv_2_factored (D : Int) :
    qDimOddDiv 2 D = (D - 1) * (D - 3) := by
  rw [qDimOddDiv_2]; grind

/-- `Delta_6(D) = D^3 - 5D^2 + 6D - 1` (minimal polynomial `P_7(D)` at `r = 7`). -/
theorem qDimEven_3 (D : Int) : qDimEven 3 D = D ^ 3 - 5 * D ^ 2 + 6 * D - 1 := by
  simp only [qDimEven, qDimPair]; grind

/-- `Delta_7(D) / delta = D^3 - 6D^2 + 10D - 4`. -/
theorem qDimOddDiv_3 (D : Int) : qDimOddDiv 3 D = D ^ 3 - 6 * D ^ 2 + 10 * D - 4 := by
  simp only [qDimOddDiv, qDimPair]; grind

/-- Factorization `Delta_7(D) / delta = (D - 2)(D^2 - 4D + 2)`,
    isolating the primitive minimal polynomial `P_8(D) = D^2 - 4D + 2` at `r = 8`. -/
theorem qDimOddDiv_3_factored (D : Int) :
    qDimOddDiv 3 D = (D - 2) * (D ^ 2 - 4 * D + 2) := by
  rw [qDimOddDiv_3]; grind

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
      rw [hq]
      grind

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
      rw [hqg]
      grind

/-- **Gauss's Monic Rational-Root Lemma (General `List Int`)**:
    If a reduced rational `p / q` (`Coprime |p| q`) is a root of any monic integer
    polynomial, then `q = 1` and `p` is an integer root. -/
theorem monic_rat_root_den_eq_one (coeffs : List Int) (p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q) (hroot : evalMonicHom coeffs p q = 0) :
    q = 1 ∧ evalMonic coeffs p = 0 := by
  rcases evalMonicHom_eq_pow_add_mul_q coeffs p q with ⟨r, hr⟩
  have hpdvd : (q : Int) ∣ p ^ coeffs.length := by
    refine ⟨-r, ?_⟩
    grind
  have hnatdvd : q ∣ p.natAbs ^ coeffs.length := by
    rw [← Int.natAbs_pow]
    exact Int.ofNat_dvd_left.mp hpdvd
  have hcopPow : q.Coprime (p.natAbs ^ coeffs.length) :=
    (hcop.pow_left coeffs.length).symm
  have hq1 : q ∣ 1 := by
    have hmul : q ∣ p.natAbs ^ coeffs.length * 1 := by
      simpa [Nat.mul_one] using hnatdvd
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
    simp only [evalMonicHom, List.length_cons, List.length_nil]
    grind
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one [b, a] p q hcop hhom
  refine ⟨hq1, ?_⟩
  simp only [evalMonic] at hint
  grind

/-- Explicit degree-3 Gauss Monic Rational-Root Lemma:
    if `p^3 + a*p^2*q + b*p*q^2 + c*q^3 = 0` with `Coprime |p| q`, then `q = 1`. -/
theorem monic_deg3_rat_root_den_eq_one (a b c p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q)
    (hroot : p ^ 3 + a * p ^ 2 * (q : Int) + b * p * (q : Int) ^ 2 + c * (q : Int) ^ 3 = 0) :
    q = 1 ∧ p ^ 3 + a * p ^ 2 + b * p + c = 0 := by
  have hhom : evalMonicHom [c, b, a] p q = 0 := by
    simp only [evalMonicHom, List.length_cons, List.length_nil]
    grind
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one [c, b, a] p q hcop hhom
  refine ⟨hq1, ?_⟩
  simp only [evalMonic] at hint
  grind

/-- Unreduced Gauss Monic Rational-Root Lemma:
    for ANY `(p : Int)` and `(q : Nat)` with `q > 0` (no coprimality hypothesis required),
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
      dsimp only [p']
      rw [Int.natAbs_ediv]
      simp [Int.natAbs_natCast, hgdvd_p]
    rw [hnatAbs]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hscale : (g : Int) ^ coeffs.length * evalMonicHom coeffs p' q' = 0 := by
    rw [← evalMonicHom_mul_scale, hp_eq, hq_eq, hroot]
  have hgpow_ne : (g : Int) ^ coeffs.length ≠ 0 := by
    have hgnz : (g : Int) ≠ 0 := by omega
    exact Int.pow_ne_zero hgnz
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
  omega

/-- **Master Crystallographic Dichotomy Theorem (Reduced Form)**:
    If a monic integer polynomial has a reduced rational root `p / q` strictly inside `(0, 4)`,
    then `q = 1` and `p ∈ {1, 2, 3}` is an integer root. -/
theorem monic_rat_root_in_unitary_interval (coeffs : List Int) (p : Int) (q : Nat)
    (hcop : p.natAbs.Coprime q) (hlow : 0 < p) (hhigh : p < 4 * (q : Int))
    (hroot : evalMonicHom coeffs p q = 0) :
    q = 1 ∧ (p = 1 ∨ p = 2 ∨ p = 3) ∧ evalMonic coeffs p = 0 := by
  have ⟨hq1, hint⟩ := monic_rat_root_den_eq_one coeffs p q hcop hroot
  have hbound : 0 < p ∧ p < 4 := by
    subst hq1; omega
  exact ⟨hq1, (open_unitary_int_trichotomy p).mp hbound, hint⟩

/-- **Master Crystallographic Obstruction Theorem**:
    Any monic integer polynomial nonzero at `D = 1, 2, 3` has ZERO rational roots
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
    by_cases h : 0 < d
    · exact h
    · have : d * (q : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hd_high : d < 4 := by
    by_cases h : d < 4
    · exact h
    · have : 4 * (q : Int) ≤ d * (q : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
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
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
          simp only [subCoeffs, List.length_cons] at hlen ⊢
          exact congrArg Nat.succ (ih bs (by omega))

private theorem evalMonic_subCoeffs_append_one (as bs : List Int)
    (hlen : as.length = bs.length + 1) (D : Int) :
    evalMonic (subCoeffs as (bs ++ [1])) D = evalMonic as D - evalMonic bs D := by
  induction bs generalizing as with
  | nil =>
      cases as with
      | nil => simp at hlen
      | cons a as' =>
          cases as' with
          | nil =>
              simp only [List.nil_append, subCoeffs, evalMonic]
              grind
          | cons _ _ => simp at hlen
  | cons b bs ih =>
      cases as with
      | nil => simp at hlen
      | cons a as' =>
          simp only [List.cons_append, subCoeffs, evalMonic]
          have hlen' : as'.length = bs.length + 1 := by
            simp only [List.length_cons] at hlen; omega
          rw [ih as' hlen']
          grind

/-- Exact lower-coefficient lists of `(qDimEven m, qDimOddDiv m)`, certifying
    that EVERY `Delta_{2m}(D)` and `Delta_{2m+1}(D)/delta` is a monic integer polynomial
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
    Across EVERY Temperley-Lieb truncation level `r ≥ 3`, a reduced rational `p / q ∈ (0, 4)`
    is a primitive level-`r` quantum-dimension root (vanishing at `k = r - 1` and nonzero
    at every intermediate `1 ≤ k < r - 1`) IF AND ONLY IF `(r, p, q)` is one of the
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
    · have hle : r - 1 ≤ 2 := by
        by_cases h : r - 1 ≤ 2
        · exact h
        · exact absurd rfl (hprim1 2 (by omega) (by omega))
      left; exact ⟨by omega, rfl, rfl⟩
    · have hle : r - 1 ≤ 3 := by
        by_cases h : r - 1 ≤ 3
        · exact h
        · exact absurd rfl (hprim1 3 (by omega) (by omega))
      have hne3 : r ≠ 3 := by
        intro hr3; subst hr3; exact absurd hint (by decide)
      right; left; exact ⟨by omega, rfl, rfl⟩
    · have hle : r - 1 ≤ 5 := by
        by_cases h : r - 1 ≤ 5
        · exact h
        · exact absurd rfl (hprim1 5 (by omega) (by omega))
      have hne3 : r ≠ 3 := by intro h; subst h; exact absurd hint (by decide)
      have hne4 : r ≠ 4 := by intro h; subst h; exact absurd hint (by decide)
      have hne5 : r ≠ 5 := by intro h; subst h; exact absurd hint (by decide)
      right; right; exact ⟨by omega, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      have hk : k = 1 := by omega
      subst hk; decide
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      have hk : k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl <;> decide
    · refine ⟨rfl, fun k hk1 hkr => ?_⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- **All-Levels Crystallographic Dichotomy (Unreduced Rational Form, `∀ r ≥ 3`)**:
    For ANY positive denominator `q > 0` and integer `p` with `0 < p / q < 4` (no coprimality
    assumption required), `p / q` is a primitive level-`r` quantum-dimension root IF AND ONLY IF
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
      dsimp only [p']
      rw [Int.natAbs_ediv]
      simp [Int.natAbs_natCast, hgdvd_p]
    rw [hnatAbs]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  have hlow' : 0 < p' := by
    by_cases h : 0 < p'
    · exact h
    · have : p' * (g : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hhigh' : p' < 4 * (q' : Int) := by
    by_cases h : p' < 4 * (q' : Int)
    · exact h
    · have hmul : 4 * (q' : Int) * (g : Int) ≤ p' * (g : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hqg : (q' : Int) * (g : Int) = (q : Int) := by
        rw [← Int.natCast_mul, hq_eq]
      grind
  have hscale_iff : ∀ k, qDimRedHom k p q = 0 ↔ qDimRedHom k p' q' = 0 := by
    intro k
    unfold qDimRedHom
    rw [← hp_eq, ← hq_eq, evalMonicHom_mul_scale]
    have hgpow_ne : (g : Int) ^ (qDimRedCoeffs k).length ≠ 0 := Int.pow_ne_zero (by omega)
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
    have hred_rhs : (r = 3 ∧ p' = 1 ∧ q' = 1) ∨ (r = 4 ∧ p' = 2 ∧ q' = 1) ∨ (r = 6 ∧ p' = 3 ∧ q' = 1) := by
      rcases hcases with ⟨rfl, hpq⟩ | ⟨rfl, hpq⟩ | ⟨rfl, hpq⟩
      · have hqg : g = q := by
          dsimp only [g]; rw [hpq, Int.natAbs_natCast, Nat.gcd_self]
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'1 : p' = 1 := by
          have : p' * (q : Int) = 1 * (q : Int) := by rw [← hqg, hp_eq, hpq, Int.one_mul, hqg]
          exact Int.eq_of_mul_eq_mul_right (by omega) this
        exact Or.inl ⟨rfl, hp'1, hq'1⟩
      · have hqg : g = q := by
          dsimp only [g]
          have habs : p.natAbs = 2 * q := by rw [hpq]; omega
          rw [habs, show 2 * q = 2 * q from rfl]
          have hd : q ∣ 2 * q := ⟨2, by omega⟩
          have h1 : (2 * q).gcd q = q := Nat.gcd_eq_right hd
          exact h1
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'2 : p' = 2 := by
          have : p' * (q : Int) = 2 * (q : Int) := by rw [← hqg, hp_eq, hpq, hqg]
          exact Int.eq_of_mul_eq_mul_right (by omega) this
        exact Or.inr (Or.inl ⟨rfl, hp'2, hq'1⟩)
      · have hqg : g = q := by
          dsimp only [g]
          have habs : p.natAbs = 3 * q := by rw [hpq]; omega
          rw [habs]
          exact Nat.gcd_eq_right ⟨3, by omega⟩
        have hq'1 : q' = 1 := by dsimp only [q']; rw [hqg, Nat.div_self hq]
        have hp'3 : p' = 3 := by
          have : p' * (q : Int) = 3 * (q : Int) := by rw [← hqg, hp_eq, hpq, hqg]
          exact Int.eq_of_mul_eq_mul_right (by omega) this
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

-- Zero integer roots & zero rational roots (anywhere in Q!) for P_5, P_7, P_8

theorem P5_no_int_root (D : Int) : P5 D ≠ 0 := by
  unfold P5
  intro h
  have hcases : D ≤ 0 ∨ D = 1 ∨ D = 2 ∨ 3 ≤ D := by omega
  rcases hcases with hle | rfl | rfl | hge
  · have h1 : 0 ≤ D * D := int_mul_self_nonneg D
    have h2 : 0 ≤ -3 * D := by omega
    have hsq : D ^ 2 = D * D := by grind
    omega
  · omega
  · omega
  · have h1 : 0 ≤ D * (D - 3) := Int.mul_nonneg (by omega) (by omega)
    have hid : D ^ 2 - 3 * D + 1 = D * (D - 3) + 1 := by grind
    omega

theorem P5_no_rat_root (p : Int) (q : Nat) (hq : 0 < q) : homP5 p q ≠ 0 := by
  intro h
  have hhom : evalMonicHom [1, -3] p q = 0 := by
    simp only [evalMonicHom, List.length_cons, List.length_nil]
    unfold homP5 at h
    grind
  have ⟨_, hint⟩ := monic_rat_root_is_int [1, -3] p q hq hhom
  apply P5_no_int_root (p / (q : Int))
  unfold P5
  simp only [evalMonic] at hint
  grind

theorem P7_no_int_root (D : Int) : P7 D ≠ 0 := by
  unfold P7
  intro h
  have hfac : D * (D - 2) * (D - 3) = 1 := by grind
  have hdvd : D ∣ 1 := ⟨(D - 2) * (D - 3), by grind⟩
  have hnat : D.natAbs ∣ 1 := Int.natAbs_dvd_natAbs.mpr hdvd
  have habs : D.natAbs = 1 := Nat.dvd_one.mp hnat
  have hpm : D = 1 ∨ D = -1 := by omega
  rcases hpm with rfl | rfl <;> omega

theorem P7_no_rat_root (p : Int) (q : Nat) (hq : 0 < q) : homP7 p q ≠ 0 := by
  intro h
  have hhom : evalMonicHom [-1, 6, -5] p q = 0 := by
    simp only [evalMonicHom, List.length_cons, List.length_nil]
    unfold homP7 at h
    grind
  have ⟨_, hint⟩ := monic_rat_root_is_int [-1, 6, -5] p q hq hhom
  apply P7_no_int_root (p / (q : Int))
  unfold P7
  simp only [evalMonic] at hint
  grind

theorem P8_no_int_root (D : Int) : P8 D ≠ 0 := by
  unfold P8
  intro h
  have hsq : (D - 2) * (D - 2) = 2 := by grind
  have hcases : D ≤ 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 ∨ 4 ≤ D := by omega
  rcases hcases with hle | rfl | rfl | rfl | hge
  · have hpos : 2 ≤ 2 - D := by omega
    have h4 : 4 ≤ (2 - D) * (2 - D) := Int.mul_le_mul hpos hpos (by omega) (by omega)
    have heq : (2 - D) * (2 - D) = (D - 2) * (D - 2) := by grind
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
    simp only [evalMonicHom, List.length_cons, List.length_nil]
    unfold homP8 at h
    grind
  have ⟨_, hint⟩ := monic_rat_root_is_int [2, -4] p q hq hhom
  apply P8_no_int_root (p / (q : Int))
  unfold P8
  simp only [evalMonic] at hint
  grind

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

/-- Lightweight linearly ordered commutative ring abstraction (zero external dependencies),
    instantiated below by `Int` and the exact real quadratic integer ring `ZFib = Z[phi]`,
    and satisfied by `Q` and `R`. -/
class LinearOrderedCommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

namespace LinearOrderedCommRing

variable {R : Type u} [LinearOrderedCommRing R]

def sub (a b : R) : R := add a (neg b)
def le (a b : R) : Prop := lt a b ∨ a = b
def ofNat : Nat → R
  | 0 => zero
  | 1 => one
  | n + 1 => add (ofNat n) one
def sq (a : R) : R := mul a a
def cube (a : R) : R := mul (mul a a) a

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
    rw [← right_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : R) : mul a zero = zero := by rw [mul_comm, zero_mul]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [add_neg, ← right_distrib, add_neg, zero_mul]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg, neg_add]

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg, add_assoc, ← add_assoc b, add_comm b (neg a), add_assoc (neg a), add_neg,
    add_zero, add_neg]

theorem neg_zero : neg (zero : R) = zero := by
  apply add_left_cancel (a := zero)
  rw [add_neg, add_zero]

theorem neg_sub (a b : R) : neg (sub a b) = sub b a := by
  unfold sub
  rw [neg_add_distrib, neg_neg, add_comm]

theorem add_lt_add_right {a b : R} (h : lt a b) (c : R) : lt (add a c) (add b c) := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem lt_of_le_of_lt {a b c : R} (hab : le a b) (hbc : lt b c) : lt a c := by
  rcases hab with h | rfl
  · exact lt_trans h hbc
  · exact hbc

theorem lt_of_lt_of_le {a b c : R} (hab : lt a b) (hbc : le b c) : lt a c := by
  rcases hbc with h | rfl
  · exact lt_trans hab h
  · exact hab

theorem le_trans {a b c : R} (hab : le a b) (hbc : le b c) : le a c := by
  rcases hab with h | rfl
  · exact Or.inl (lt_of_lt_of_le h hbc)
  · exact hbc

theorem ne_of_lt {a b : R} (h : lt a b) : a ≠ b := fun heq =>
  lt_irrefl a (heq ▸ h)

theorem sub_pos_iff (a b : R) : lt zero (sub a b) ↔ lt b a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add] at h1
    unfold sub at h1
    rw [add_assoc, neg_add, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (neg b)
    rw [add_neg] at h1
    exact h1

theorem sub_neg_iff (a b : R) : lt (sub a b) zero ↔ lt a b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add] at h1
    unfold sub at h1
    rw [add_assoc, neg_add, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (neg b)
    rw [add_neg] at h1
    exact h1

theorem neg_pos_of_neg {a : R} (h : lt a zero) : lt zero (neg a) := by
  have h1 := add_lt_add_right h (neg a)
  rw [add_neg, zero_add] at h1
  exact h1

theorem neg_neg_of_pos {a : R} (h : lt zero a) : lt (neg a) zero := by
  have h1 := add_lt_add_right h (neg a)
  rw [zero_add, add_neg] at h1
  exact h1

theorem mul_neg_of_pos_of_neg {a b : R} (ha : lt zero a) (hb : lt b zero) :
    lt (mul a b) zero := by
  have h := mul_pos ha (neg_pos_of_neg hb)
  rw [mul_neg] at h
  have h2 := neg_neg_of_pos h
  rwa [neg_neg] at h2

theorem mul_pos_of_neg_of_neg {a b : R} (ha : lt a zero) (hb : lt b zero) :
    lt zero (mul a b) := by
  have h := mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  rwa [neg_mul, mul_neg, neg_neg] at h

theorem mul_nonneg {a b : R} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (mul_pos ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl

theorem mul_le_mul_of_nonneg_pos {a b c d : R}
    (hac : le a c) (hbd : le b d) (ha : le zero a) (hb : le zero b) :
    le (mul a b) (mul c d) := by
  have hc : le zero c := le_trans ha hac
  have h1 : le (mul a b) (mul c b) := by
    rcases hac with hlt | rfl
    · rcases hb with hbpos | rfl
      · have hdiff : lt zero (mul (sub c a) b) := mul_pos ((sub_pos_iff c a).mpr hlt) hbpos
        unfold sub at hdiff
        rw [right_distrib, neg_mul] at hdiff
        exact Or.inl ((sub_pos_iff (mul c b) (mul a b)).mp hdiff)
      · rw [mul_zero, mul_zero]; exact Or.inr rfl
    · exact Or.inr rfl
  have h2 : le (mul c b) (mul c d) := by
    rcases hbd with hlt | rfl
    · rcases hc with hcpos | rfl
      · have hdiff : lt zero (mul c (sub d b)) := mul_pos hcpos ((sub_pos_iff d b).mpr hlt)
        unfold sub at hdiff
        rw [left_distrib, mul_neg] at hdiff
        exact Or.inl ((sub_pos_iff (mul c d) (mul c b)).mp hdiff)
      · rw [zero_mul, zero_mul]; exact Or.inr rfl
    · exact Or.inr rfl
  exact le_trans h1 h2

theorem add_pos {a b : R} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) := by
  have h1 := add_lt_add_left hb a
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem add_nonneg_pos {a b : R} (ha : le zero a) (hb : lt zero b) : lt zero (add a b) := by
  rcases ha with h | rfl
  · exact add_pos h hb
  · rw [zero_add]; exact hb

theorem zero_lt_ofNat_succ (n : Nat) : lt (zero : R) (ofNat (n + 1)) := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact add_pos ih zero_lt_one

theorem ofNat_lt_succ (n : Nat) : lt (ofNat n : R) (ofNat (n + 1)) := by
  cases n with
  | zero => exact zero_lt_one
  | succ k =>
      change lt (ofNat (k + 1)) (add (ofNat (k + 1)) one)
      have h := add_lt_add_left (zero_lt_one (R := R)) (ofNat (k + 1))
      rwa [add_zero] at h

theorem ofNat_2_eq : (ofNat 2 : R) = add one one := rfl
theorem ofNat_3_eq : (ofNat 3 : R) = add (ofNat 2) one := rfl
theorem ofNat_4_eq : (ofNat 4 : R) = add (ofNat 3) one := rfl

private theorem ofNat_4_eq_2_add_2 : (ofNat 4 : R) = add (ofNat 2) (ofNat 2) := by
  rw [ofNat_4_eq, ofNat_3_eq, add_assoc]; rfl

-- Quantum-dimension polynomials and primitive level polynomials over any `LinearOrderedCommRing R`

/-- `Delta_2(D) = D - 1`. -/
def qDim2R (D : R) : R := sub D one
/-- `Delta_3(D) / delta = D - 2`. -/
def qDim3DivR (D : R) : R := sub D (ofNat 2)
/-- `Delta_4(D) = D^2 - 3D + 1 = P_5(D)`. -/
def qDim4R (D : R) : R := add (sub (sq D) (mul (ofNat 3) D)) one
/-- `Delta_5(D) / delta = D^2 - 4D + 3 = (D - 1)(D - 3)`. -/
def qDim5DivR (D : R) : R := add (sub (sq D) (mul (ofNat 4) D)) (ofNat 3)
/-- `Delta_6(D) = D^3 - 5D^2 + 6D - 1 = P_7(D)`. -/
def qDim6R (D : R) : R :=
  sub (add (sub (cube D) (mul (ofNat 5) (sq D))) (mul (ofNat 6) D)) one
/-- `P_8(D) = D^2 - 4D + 2`. -/
def P8R (D : R) : R := add (sub (sq D) (mul (ofNat 4) D)) (ofNat 2)

-- Elementary algebraic identities in any commutative ring `R`

private theorem mul_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

private theorem sub_mul (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

private theorem ofNat_add (m n : Nat) : add (ofNat m : R) (ofNat n) = ofNat (m + n) := by
  induction n with
  | zero => exact add_zero (ofNat m)
  | succ k ih =>
      cases k with
      | zero =>
          cases m with
          | zero => exact zero_add one
          | succ m' => rfl
      | succ k' =>
          have h1 : (ofNat (k' + 2) : R) = add (ofNat (k' + 1)) one := rfl
          have h2 : (ofNat (m + (k' + 2)) : R) = add (ofNat (m + (k' + 1))) one := by
            have : m + (k' + 2) = (m + (k' + 1)) + 1 := by omega
            rw [this]; rfl
          rw [h1, h2, ← add_assoc, ih]

private theorem ofNat_mul_add (m n : Nat) (x : R) :
    add (mul (ofNat m) x) (mul (ofNat n) x) = mul (ofNat (m + n)) x := by
  rw [← right_distrib, ofNat_add]

private theorem mul_ofNat_2 (x : R) : mul (ofNat 2) x = add x x := by
  rw [ofNat_2_eq, right_distrib, one_mul]

private theorem mul_ofNat_3 (x : R) : mul (ofNat 3) x = add (mul (ofNat 2) x) x := by
  rw [ofNat_3_eq, right_distrib, one_mul]

private theorem mul_ofNat_4 (x : R) : mul (ofNat 4) x = add (mul (ofNat 3) x) x := by
  rw [ofNat_4_eq, right_distrib, one_mul]

private theorem mul_ofNat_5 (x : R) : mul (ofNat 5) x = add (mul (ofNat 4) x) x := by
  change mul (add (ofNat 4) one) x = _
  rw [right_distrib, one_mul]

private theorem sq_ofNat_2 : sq (ofNat 2 : R) = ofNat 4 := by
  unfold sq; rw [mul_ofNat_2, ofNat_4_eq_2_add_2]

private theorem sub_add_cancel (a b : R) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, neg_add, add_zero]

private theorem add_sub_cancel (a b : R) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

private theorem qDim4R_eq_D_sub3 (D : R) :
    qDim4R D = add (mul D (sub D (ofNat 3))) one := by
  unfold qDim4R sq
  rw [mul_sub, mul_comm D (ofNat 3)]

private theorem qDim4R_eq_sub1_sub2 (D : R) :
    qDim4R D = sub (mul (sub D one) (sub D (ofNat 2))) one := by
  symm
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_comm D (ofNat 2)]
  unfold qDim4R sq sub
  rw [neg_add_distrib, neg_neg, ← add_assoc, add_assoc (mul D D),
    ← neg_add_distrib, ← mul_ofNat_3 D]
  rw [add_assoc, ofNat_2_eq, add_assoc one one (neg one), add_neg, add_zero]

theorem qDim5DivR_factored (D : R) :
    qDim5DivR D = mul (sub D one) (sub D (ofNat 3)) := by
  symm
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_comm D (ofNat 3)]
  unfold qDim5DivR sq sub
  rw [neg_add_distrib, neg_neg, ← add_assoc, add_assoc (mul D D),
    ← neg_add_distrib, ← mul_ofNat_4 D]

private theorem qDim6R_factored (D : R) :
    qDim6R D = sub (mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3)))) one := by
  have hquad : mul (sub D (ofNat 2)) (sub D (ofNat 3)) =
      add (sub (sq D) (mul (ofNat 5) D)) (ofNat 6) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm D (ofNat 3)]
    have h23 : mul (ofNat 2) (ofNat 3 : R) = ofNat 6 := by
      rw [mul_ofNat_2, ofNat_add]
    rw [h23]
    unfold sq sub
    rw [neg_add_distrib, neg_neg, ← add_assoc, add_assoc (mul D D),
      ← neg_add_distrib, ofNat_mul_add 3 2 D]
  have hcube : mul D (sq D) = cube D := by
    unfold cube sq; rw [mul_comm, mul_assoc]
  have h5 : mul D (mul (ofNat 5) D) = mul (ofNat 5) (sq D) := by
    unfold sq; rw [← mul_assoc, mul_comm D (ofNat 5), mul_assoc]
  rw [hquad]
  unfold qDim6R
  rw [left_distrib, mul_sub, hcube, h5, mul_comm D (ofNat 6)]

private theorem P8R_eq_sq_sub2 (D : R) :
    P8R D = sub (sq (sub D (ofNat 2))) (ofNat 2) := by
  symm
  have h22 : mul (ofNat 2) (ofNat 2 : R) = ofNat 4 := by
    rw [mul_ofNat_2, ← ofNat_4_eq_2_add_2]
  unfold sq
  rw [sub_mul, mul_sub, mul_sub, mul_comm D (ofNat 2), h22]
  unfold P8R sq sub
  rw [neg_add_distrib, neg_neg, ← add_assoc (add (mul D D) _), add_assoc (mul D D),
    ← neg_add_distrib, ofNat_mul_add 2 2 D, add_assoc]
  have h42 : add (ofNat 4) (neg (ofNat 2 : R)) = ofNat 2 := by
    rw [ofNat_4_eq_2_add_2, add_assoc, add_neg, add_zero]
  rw [h42]

/-- Exact algebraic reduction: `Delta_6(D) = (D - 1) * P_8(D) + 1`,
    proving `Delta_6(D) = 1 > 0` at every root of `P_8(D) = 0`. -/
theorem qDim6R_mod_P8R (D : R) :
    qDim6R D = add (mul (sub D one) (P8R D)) one := by
  unfold P8R
  rw [sub_mul, one_mul, left_distrib, mul_sub, mul_comm D (ofNat 2)]
  have h4 : mul D (mul (ofNat 4) D) = mul (ofNat 4) (sq D) := by
    unfold sq; rw [← mul_assoc, mul_comm D (ofNat 4), mul_assoc]
  rw [h4]
  have hcube : mul D (sq D) = cube D := by
    unfold cube sq; rw [mul_comm, mul_assoc]
  rw [hcube]
  unfold qDim6R sub
  rw [neg_add_distrib, neg_add_distrib, neg_neg]
  have h24 : add (mul (ofNat 2) D) (mul (ofNat 4) D) = mul (ofNat 6) D := ofNat_mul_add 2 4 D
  have h41 : add (neg (mul (ofNat 4) (sq D))) (neg (sq D)) = neg (mul (ofNat 5) (sq D)) := by
    rw [← neg_add_distrib, mul_ofNat_5]
  have h21 : add (neg (ofNat 2 : R)) one = neg one := by
    rw [ofNat_2_eq, neg_add_distrib, add_assoc, neg_add, add_zero]
  symm
  calc add (add (add (add (cube D) (neg (mul (ofNat 4) (sq D)))) (mul (ofNat 2) D))
          (add (add (neg (sq D)) (mul (ofNat 4) D)) (neg (ofNat 2)))) one
      = add (add (add (cube D) (neg (mul (ofNat 4) (sq D)))) (mul (ofNat 2) D))
          (add (add (neg (sq D)) (mul (ofNat 4) D)) (add (neg (ofNat 2)) one)) := by
          rw [add_assoc (add (add (cube D) (neg (mul (ofNat 4) (sq D)))) (mul (ofNat 2) D)),
            add_assoc (add (neg (sq D)) (mul (ofNat 4) D))]
    _ = add (add (add (cube D) (neg (mul (ofNat 4) (sq D)))) (mul (ofNat 2) D))
          (add (add (neg (sq D)) (mul (ofNat 4) D)) (neg one)) := by rw [h21]
    _ = add (add (add (add (cube D) (neg (mul (ofNat 4) (sq D)))) (mul (ofNat 2) D))
          (add (neg (sq D)) (mul (ofNat 4) D))) (neg one) := by rw [← add_assoc]
    _ = add (add (add (cube D) (add (neg (mul (ofNat 4) (sq D))) (neg (sq D))))
          (add (mul (ofNat 2) D) (mul (ofNat 4) D))) (neg one) := by
          congr 1
          rw [add_assoc (cube D), add_assoc (cube D), add_assoc (cube D)]
          congr 1
          rw [add_assoc (neg (mul (ofNat 4) (sq D))),
            add_comm (mul (ofNat 2) D) (add (neg (sq D)) (mul (ofNat 4) D)),
            add_assoc (neg (sq D)),
            ← add_assoc (neg (mul (ofNat 4) (sq D))),
            add_comm (mul (ofNat 4) D) (mul (ofNat 2) D)]
    _ = add (add (add (cube D) (neg (mul (ofNat 5) (sq D)))) (mul (ofNat 6) D)) (neg one) := by
          rw [h41, h24]

-- Exact Root Localization & Signature Flip Theorems in ANY `LinearOrderedCommRing R`

/-- Every root of `P_5(D) = D^2 - 3D + 1 = 0` lies strictly in `(0, 1) ∪ (2, 3)`. -/
theorem P5R_root_localization (D : R) (hroot : qDim4R D = zero) :
    (lt zero D ∧ lt D one) ∨ (lt (ofNat 2) D ∧ lt D (ofNat 3)) := by
  have hgt0 : lt zero D := by
    rcases lt_trichotomy zero D with h | rfl | h
    · exact h
    · have : qDim4R (zero : R) = one := by
        unfold qDim4R sq sub; rw [zero_mul, mul_zero, neg_zero, add_zero, zero_add]
      rw [this] at hroot
      exact absurd hroot.symm (ne_of_lt zero_lt_one)
    · have hsq : le zero (sq D) := Or.inl (mul_pos_of_neg_of_neg h h)
      have h3 : lt zero (neg (mul (ofNat 3) D)) := by
        rw [← mul_neg]
        exact mul_pos (zero_lt_ofNat_succ 2) (neg_pos_of_neg h)
      have hpos : lt zero (qDim4R D) := by
        unfold qDim4R sub
        exact add_pos (add_nonneg_pos hsq h3) zero_lt_one
      rw [hroot] at hpos
      exact absurd hpos (lt_irrefl zero)
  have hlt3 : lt D (ofNat 3) := by
    rcases lt_trichotomy D (ofNat 3) with h | h | h
    · exact h
    · subst h
      rw [qDim4R_eq_D_sub3] at hroot
      unfold sub at hroot
      rw [add_neg, mul_zero, zero_add] at hroot
      exact absurd hroot.symm (ne_of_lt zero_lt_one)
    · have hpos : lt zero (qDim4R D) := by
        rw [qDim4R_eq_D_sub3]
        exact add_pos (mul_pos hgt0 ((sub_pos_iff D (ofNat 3)).mpr h)) zero_lt_one
      rw [hroot] at hpos
      exact absurd hpos (lt_irrefl zero)
  have hnot12 : ¬ (le one D ∧ le D (ofNat 2)) := by
    rintro ⟨h1, h2⟩
    have ha : le zero (sub D one) := by
      rcases h1 with hlt | rfl
      · exact Or.inl ((sub_pos_iff D one).mpr hlt)
      · unfold sub; rw [add_neg]; exact Or.inr rfl
    have hb : le zero (sub (ofNat 2) D) := by
      rcases h2 with hlt | rfl
      · exact Or.inl ((sub_pos_iff (ofNat 2) D).mpr hlt)
      · unfold sub; rw [add_neg]; exact Or.inr rfl
    have hprod : le zero (mul (sub D one) (sub (ofNat 2) D)) := mul_nonneg ha hb
    have hneg_val : lt zero (neg (qDim4R D)) := by
      rw [qDim4R_eq_sub1_sub2, neg_sub]
      change lt zero (add one (neg (mul (sub D one) (sub D (ofNat 2)))))
      rw [← mul_neg, neg_sub, add_comm]
      exact add_nonneg_pos hprod zero_lt_one
    rw [hroot, neg_zero] at hneg_val
    exact lt_irrefl zero hneg_val
  rcases lt_trichotomy D one with hlt1 | rfl | hgt1
  · exact Or.inl ⟨hgt0, hlt1⟩
  · exact absurd ⟨Or.inr rfl, Or.inl (ofNat_lt_succ 1)⟩ hnot12
  · rcases lt_trichotomy D (ofNat 2) with hlt2 | rfl | hgt2
    · exact absurd ⟨Or.inl hgt1, Or.inl hlt2⟩ hnot12
    · exact absurd ⟨Or.inl (ofNat_lt_succ 1), Or.inr rfl⟩ hnot12
    · exact Or.inr ⟨hgt2, hlt3⟩

/-- **Signature Flip at `r = 5` (`SU(2)_3` Fibonacci vs. Hyperbolic `SU(1, 1)`)**:
    In ANY linearly ordered commutative ring `R`, every root `D` of `P_5(D) = D^2 - 3D + 1 = 0`
    splits cleanly between:
    - the physical sheet `D ∈ (2, 3)` where all active quantum dimensions `Delta_2, Delta_3/delta > 0`, and
    - the Galois conjugate sheet `D ∈ (0, 1)` where `Delta_2(D) = D - 1 < 0` (indefinite `SU(1, 1)`). -/
theorem su11_signature_flip_r5 (D : R) (hroot : qDim4R D = zero) :
    ((lt zero D ∧ lt D one) ∧ lt (qDim2R D) zero ∧ lt (qDim3DivR D) zero) ∨
    ((lt (ofNat 2) D ∧ lt D (ofNat 3)) ∧ lt zero (qDim2R D) ∧ lt zero (qDim3DivR D)) := by
  rcases P5R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h2, h3⟩
  · left
    refine ⟨⟨h0, h1⟩, (sub_neg_iff D one).mpr h1,
      (sub_neg_iff D (ofNat 2)).mpr (lt_trans h1 (ofNat_lt_succ 1))⟩
  · right
    refine ⟨⟨h2, h3⟩,
      (sub_pos_iff D one).mpr (lt_trans (ofNat_lt_succ 1) h2),
      (sub_pos_iff D (ofNat 2)).mpr h2⟩

/-- Every root of `P_7(D) = D^3 - 5D^2 + 6D - 1 = 0` lies strictly in
    `(0, 1) ∪ (1, 2) ∪ (3, 4)`. -/
theorem P7R_root_localization (D : R) (hroot : qDim6R D = zero) :
    (lt zero D ∧ lt D one) ∨
    (lt one D ∧ lt D (ofNat 2)) ∨
    (lt (ofNat 3) D ∧ lt D (ofNat 4)) := by
  have hprod1 : mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3))) = one := by
    rw [qDim6R_factored] at hroot
    have h1 := congrArg (fun x => add x one) hroot
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  have hgt0 : lt zero D := by
    rcases lt_trichotomy zero D with h | rfl | h
    · exact h
    · rw [zero_mul] at hprod1
      exact absurd hprod1 (ne_of_lt zero_lt_one)
    · have h2 : lt (sub D (ofNat 2)) zero :=
        (sub_neg_iff D (ofNat 2)).mpr (lt_trans h (zero_lt_ofNat_succ 1))
      have h3 : lt (sub D (ofNat 3)) zero :=
        (sub_neg_iff D (ofNat 3)).mpr (lt_trans h (zero_lt_ofNat_succ 2))
      have hpos23 : lt zero (mul (sub D (ofNat 2)) (sub D (ofNat 3))) :=
        mul_pos_of_neg_of_neg h2 h3
      have hneg : lt (mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3)))) zero := by
        rw [mul_comm]; exact mul_neg_of_pos_of_neg hpos23 h
      rw [hprod1] at hneg
      exact absurd (lt_trans zero_lt_one hneg) (lt_irrefl zero)
  have hne1 : D ≠ one := by
    intro h; subst h
    have hs2 : sub one (ofNat 2 : R) = neg one := by
      unfold sub; rw [ofNat_2_eq, neg_add_distrib, ← add_assoc, add_neg, zero_add]
    have hs3 : sub one (ofNat 3 : R) = neg (ofNat 2) := by
      unfold sub; rw [ofNat_3_eq, ofNat_2_eq, neg_add_distrib, neg_add_distrib,
        ← add_assoc, ← add_assoc, add_neg, zero_add]
    rw [one_mul, hs2, hs3, neg_mul, mul_neg, neg_neg, one_mul] at hprod1
    exact ne_of_lt (ofNat_lt_succ 1) hprod1.symm
  have hne2 : D ≠ ofNat 2 := by
    intro h; subst h
    unfold sub at hprod1
    rw [add_neg, zero_mul, mul_zero] at hprod1
    exact ne_of_lt zero_lt_one hprod1
  have hne3 : D ≠ ofNat 3 := by
    intro h; subst h
    unfold sub at hprod1
    rw [add_neg, mul_zero, mul_zero] at hprod1
    exact ne_of_lt zero_lt_one hprod1
  have hnot23 : ¬ (lt (ofNat 2) D ∧ lt D (ofNat 3)) := by
    rintro ⟨h2, h3⟩
    have hp2 : lt zero (sub D (ofNat 2)) := (sub_pos_iff D (ofNat 2)).mpr h2
    have hn3 : lt (sub D (ofNat 3)) zero := (sub_neg_iff D (ofNat 3)).mpr h3
    have hn23 : lt (mul (sub D (ofNat 2)) (sub D (ofNat 3))) zero :=
      mul_neg_of_pos_of_neg hp2 hn3
    have hneg : lt (mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3)))) zero :=
      mul_neg_of_pos_of_neg hgt0 hn23
    rw [hprod1] at hneg
    exact lt_irrefl zero (lt_trans zero_lt_one hneg)
  have hlt4 : lt D (ofNat 4) := by
    rcases lt_trichotomy D (ofNat 4) with h | h | h
    · exact h
    · exfalso
      have hge4 : le (ofNat 4) D := Or.inr h.symm
      have hd2 : le (ofNat 2) (sub D (ofNat 2)) := by
        rw [h]
        have : sub (ofNat 4) (ofNat 2 : R) = ofNat 2 := by
          rw [ofNat_4_eq_2_add_2, add_sub_cancel]
        rw [this]; exact Or.inr rfl
      have hd3 : le one (sub D (ofNat 3)) := by
        rw [h]
        have : sub (ofNat 4) (ofNat 3 : R) = one := by
          rw [ofNat_4_eq, add_comm, add_sub_cancel]
        rw [this]; exact Or.inr rfl
      have h23 : le (mul (ofNat 2) one) (mul (sub D (ofNat 2)) (sub D (ofNat 3))) :=
        mul_le_mul_of_nonneg_pos hd2 hd3 (Or.inl (zero_lt_ofNat_succ 1)) (Or.inl zero_lt_one)
      rw [mul_one] at h23
      have hbig : le (mul (ofNat 4) (ofNat 2)) (mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3)))) :=
        mul_le_mul_of_nonneg_pos hge4 h23 (Or.inl (zero_lt_ofNat_succ 3)) (Or.inl (zero_lt_ofNat_succ 1))
      rw [hprod1] at hbig
      have h1lt : lt one (mul (ofNat 4) (ofNat 2 : R)) := by
        rw [mul_comm, mul_ofNat_2]
        exact lt_trans (lt_trans (ofNat_lt_succ 1) (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)))
          (by
            have := add_lt_add_left (zero_lt_ofNat_succ 3 (R := R)) (ofNat 4)
            rwa [add_zero] at this)
      exact lt_irrefl one (lt_of_lt_of_le h1lt hbig)
    · exfalso
      have hd2 : lt (ofNat 2) (sub D (ofNat 2)) := by
        have h' := add_lt_add_right h (neg (ofNat 2))
        rw [ofNat_4_eq_2_add_2, add_assoc, add_neg, add_zero] at h'
        exact h'
      have hd3 : lt one (sub D (ofNat 3)) := by
        have h' := add_lt_add_right h (neg (ofNat 3))
        rw [ofNat_4_eq, add_comm (ofNat 3) one, add_assoc, add_neg, add_zero] at h'
        exact h'
      have h23 : le (mul (ofNat 2) one) (mul (sub D (ofNat 2)) (sub D (ofNat 3))) :=
        mul_le_mul_of_nonneg_pos (Or.inl hd2) (Or.inl hd3)
          (Or.inl (zero_lt_ofNat_succ 1)) (Or.inl zero_lt_one)
      rw [mul_one] at h23
      have hbig : le (mul (ofNat 4) (ofNat 2)) (mul D (mul (sub D (ofNat 2)) (sub D (ofNat 3)))) :=
        mul_le_mul_of_nonneg_pos (Or.inl h) h23
          (Or.inl (zero_lt_ofNat_succ 3)) (Or.inl (zero_lt_ofNat_succ 1))
      rw [hprod1] at hbig
      have h1lt : lt one (mul (ofNat 4) (ofNat 2 : R)) := by
        rw [mul_comm, mul_ofNat_2]
        exact lt_trans (lt_trans (ofNat_lt_succ 1) (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)))
          (by
            have := add_lt_add_left (zero_lt_ofNat_succ 3 (R := R)) (ofNat 4)
            rwa [add_zero] at this)
      exact lt_irrefl one (lt_of_lt_of_le h1lt hbig)
  rcases lt_trichotomy D one with hlt1 | heq1 | hgt1
  · exact Or.inl ⟨hgt0, hlt1⟩
  · exact absurd heq1 hne1
  · rcases lt_trichotomy D (ofNat 2) with hlt2 | heq2 | hgt2
    · exact Or.inr (Or.inl ⟨hgt1, hlt2⟩)
    · exact absurd heq2 hne2
    · rcases lt_trichotomy D (ofNat 3) with hlt3 | heq3 | hgt3
      · exact absurd ⟨hgt2, hlt3⟩ hnot23
      · exact absurd heq3 hne3
      · exact Or.inr (Or.inr ⟨hgt3, hlt4⟩)

/-- **Indefinite `SU(p, q)` Signature on Every Non-Physical Galois Sheet at `r = 7`**:
    In ANY linearly ordered commutative ring `R`, every root `D` of `P_7(D) = D^3 - 5D^2 + 6D - 1 = 0`
    falls into one of three distinct sheets:
    - Physical sheet `D ∈ (3, 4) ⊂ (2, 4)`: ALL five active quantum dimensions
      `Delta_1/delta, Delta_2, Delta_3/delta, Delta_4, Delta_5/delta` are strictly positive (compact unitary);
    - Conjugate sheet 1 `D ∈ (0, 1)`: `Delta_2(D) = D - 1 < 0` (indefinite);
    - Conjugate sheet 2 `D ∈ (1, 2)`: `Delta_2(D) > 0` while `Delta_3(D)/delta = D - 2 < 0` (indefinite). -/
theorem su_indefinite_r7 (D : R) (hroot : qDim6R D = zero) :
    ((lt zero D ∧ lt D one) ∧ lt (qDim2R D) zero) ∨
    ((lt one D ∧ lt D (ofNat 2)) ∧ lt zero (qDim2R D) ∧ lt (qDim3DivR D) zero) ∨
    ((lt (ofNat 3) D ∧ lt D (ofNat 4)) ∧
      lt zero (qDim2R D) ∧ lt zero (qDim3DivR D) ∧ lt zero (qDim4R D) ∧ lt zero (qDim5DivR D)) := by
  rcases P7R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h3, h4⟩
  · left
    exact ⟨⟨h0, h1⟩, (sub_neg_iff D one).mpr h1⟩
  · right; left
    exact ⟨⟨h1, h2⟩, (sub_pos_iff D one).mpr h1, (sub_neg_iff D (ofNat 2)).mpr h2⟩
  · right; right
    have hgt2 : lt (ofNat 2) D := lt_trans (ofNat_lt_succ 2) h3
    have hgt1 : lt one D := lt_trans (ofNat_lt_succ 1) hgt2
    have hgt0 : lt zero D := lt_trans zero_lt_one hgt1
    have hd1 : lt zero (qDim2R D) := (sub_pos_iff D one).mpr hgt1
    have hd2 : lt zero (qDim3DivR D) := (sub_pos_iff D (ofNat 2)).mpr hgt2
    have hd3 : lt zero (sub D (ofNat 3)) := (sub_pos_iff D (ofNat 3)).mpr h3
    have hd4 : lt zero (qDim4R D) := by
      rw [qDim4R_eq_D_sub3]
      exact add_pos (mul_pos hgt0 hd3) zero_lt_one
    have hd5 : lt zero (qDim5DivR D) := by
      rw [qDim5DivR_factored]
      exact mul_pos hd1 hd3
    exact ⟨⟨h3, h4⟩, hd1, hd2, hd4, hd5⟩

/-- Biconditional characterization at `r = 7`: a root `D` of `P_7(D) = 0` has all active
    quantum dimensions strictly positive iff it lies on the physical sheet `(2, 4)` (equivalently `(3, 4)`). -/
theorem su_indefinite_r7_iff (D : R) (hroot : qDim6R D = zero) :
    (lt zero (qDim2R D) ∧ lt zero (qDim3DivR D) ∧ lt zero (qDim4R D) ∧ lt zero (qDim5DivR D)) ↔
    (lt (ofNat 2) D ∧ lt D (ofNat 4)) := by
  rcases su_indefinite_r7 D hroot with
    ⟨⟨_, h1⟩, hneg2⟩ | ⟨⟨_, h2⟩, _, hneg3⟩ | ⟨⟨h3, h4⟩, hd1, hd2, hd4, hd5⟩
  · constructor
    · intro ⟨hpos2, _⟩; exact absurd (lt_trans hpos2 hneg2) (lt_irrefl zero)
    · intro ⟨hgt2, _⟩; exact absurd (lt_trans (lt_trans (ofNat_lt_succ 1) hgt2) h1) (lt_irrefl one)
  · constructor
    · intro ⟨_, hpos3, _⟩; exact absurd (lt_trans hpos3 hneg3) (lt_irrefl zero)
    · intro ⟨hgt2, _⟩; exact absurd (lt_trans hgt2 h2) (lt_irrefl (ofNat 2))
  · exact ⟨fun _ => ⟨lt_trans (ofNat_lt_succ 2) h3, h4⟩, fun _ => ⟨hd1, hd2, hd4, hd5⟩⟩

/-- Every root of `P_8(D) = D^2 - 4D + 2 = 0` lies strictly in `(0, 1) ∪ (3, 4)`. -/
theorem P8R_root_localization (D : R) (hroot : P8R D = zero) :
    (lt zero D ∧ lt D one) ∨ (lt (ofNat 3) D ∧ lt D (ofNat 4)) := by
  have hsq2 : sq (sub D (ofNat 2)) = ofNat 2 := by
    rw [P8R_eq_sq_sub2] at hroot
    have h1 := congrArg (fun x => add x (ofNat 2)) hroot
    rw [sub_add_cancel, zero_add] at h1
    exact h1
  have hsq_neg : sq (sub (ofNat 2) D) = ofNat 2 := by
    unfold sq
    rw [← neg_sub D (ofNat 2), neg_mul, mul_neg, neg_neg]
    exact hsq2
  have hgt0 : lt zero D := by
    rcases lt_trichotomy zero D with h | rfl | h
    · exact h
    · have h2 : sub (ofNat 2) (zero : R) = ofNat 2 := by
        unfold sub; rw [neg_zero, add_zero]
      rw [h2, sq_ofNat_2] at hsq_neg
      exact absurd hsq_neg.symm (ne_of_lt (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)))
    · have hge2 : le (ofNat 2) (sub (ofNat 2) D) := by
        have hpos : lt zero (neg D) := neg_pos_of_neg h
        have h' := add_lt_add_left hpos (ofNat 2)
        rw [add_zero] at h'
        exact Or.inl h'
      have h4 : le (sq (ofNat 2)) (sq (sub (ofNat 2) D)) :=
        mul_le_mul_of_nonneg_pos hge2 hge2 (Or.inl (zero_lt_ofNat_succ 1)) (Or.inl (zero_lt_ofNat_succ 1))
      rw [sq_ofNat_2, hsq_neg] at h4
      exact absurd (lt_of_lt_of_le (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)) h4) (lt_irrefl (ofNat 2))
  have hlt4 : lt D (ofNat 4) := by
    rcases lt_trichotomy D (ofNat 4) with h | h | h
    · exact h
    · exfalso
      rw [h] at hsq2
      have h2 : sub (ofNat 4) (ofNat 2 : R) = ofNat 2 := by
        rw [ofNat_4_eq_2_add_2, add_sub_cancel]
      rw [h2, sq_ofNat_2] at hsq2
      exact ne_of_lt (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)) hsq2.symm
    · exfalso
      have hgt2 : lt (ofNat 2) (sub D (ofNat 2)) := by
        have h' := add_lt_add_right h (neg (ofNat 2))
        rw [ofNat_4_eq_2_add_2, add_assoc, add_neg, add_zero] at h'
        exact h'
      have h4 : le (sq (ofNat 2)) (sq (sub D (ofNat 2))) :=
        mul_le_mul_of_nonneg_pos (Or.inl hgt2) (Or.inl hgt2)
          (Or.inl (zero_lt_ofNat_succ 1)) (Or.inl (zero_lt_ofNat_succ 1))
      rw [sq_ofNat_2, hsq2] at h4
      exact lt_irrefl (ofNat 2) (lt_of_lt_of_le (lt_trans (ofNat_lt_succ 2) (ofNat_lt_succ 3)) h4)
  have hnot13 : ¬ (le one D ∧ le D (ofNat 3)) := by
    rintro ⟨h1, h3⟩
    rcases lt_trichotomy D (ofNat 2) with hlt2 | rfl | hgt2
    · have h0 : le zero (sub (ofNat 2) D) := Or.inl ((sub_pos_iff (ofNat 2) D).mpr hlt2)
      have hle1 : le (sub (ofNat 2) D) one := by
        rcases h1 with hlt1 | rfl
        · have hsub : lt (sub (ofNat 2) D) one := by
            have hadd := add_lt_add_right hlt1 (sub (ofNat 2) D)
            rw [add_comm D, sub_add_cancel] at hadd
            have hlt' := add_lt_add_left hadd (neg one)
            rw [← add_assoc, neg_add, zero_add, ofNat_2_eq, ← add_assoc, neg_add, zero_add] at hlt'
            exact hlt'
          exact Or.inl hsub
        · have : sub (ofNat 2) (one : R) = one := by rw [ofNat_2_eq, add_sub_cancel]
          rw [this]; exact Or.inr rfl
      have hle : le (sq (sub (ofNat 2) D)) (sq one) :=
        mul_le_mul_of_nonneg_pos hle1 hle1 h0 h0
      rw [hsq_neg, sq, one_mul] at hle
      exact lt_irrefl one (lt_of_lt_of_le (ofNat_lt_succ 1) hle)
    · unfold sub at hsq2
      rw [add_neg, sq, zero_mul] at hsq2
      exact ne_of_lt (zero_lt_ofNat_succ 1) hsq2
    · have h0 : le zero (sub D (ofNat 2)) := Or.inl ((sub_pos_iff D (ofNat 2)).mpr hgt2)
      have hle1 : le (sub D (ofNat 2)) one := by
        rcases h3 with hlt3 | rfl
        · have h' := add_lt_add_right hlt3 (neg (ofNat 2))
          rw [ofNat_3_eq, add_comm (ofNat 2) one, add_assoc, add_neg, add_zero] at h'
          exact Or.inl h'
        · have : sub (ofNat 3) (ofNat 2 : R) = one := by
            rw [ofNat_3_eq, add_comm, add_sub_cancel]
          rw [this]; exact Or.inr rfl
      have hle : le (sq (sub D (ofNat 2))) (sq one) :=
        mul_le_mul_of_nonneg_pos hle1 hle1 h0 h0
      rw [hsq2, sq, one_mul] at hle
      exact lt_irrefl one (lt_of_lt_of_le (ofNat_lt_succ 1) hle)
  rcases lt_trichotomy D one with hlt1 | rfl | hgt1
  · exact Or.inl ⟨hgt0, hlt1⟩
  · exact absurd ⟨Or.inr rfl, Or.inl (lt_trans (ofNat_lt_succ 1) (ofNat_lt_succ 2))⟩ hnot13
  · rcases lt_trichotomy D (ofNat 3) with hlt3 | rfl | hgt3
    · exact absurd ⟨Or.inl hgt1, Or.inl hlt3⟩ hnot13
    · exact absurd ⟨Or.inl (lt_trans (ofNat_lt_succ 1) (ofNat_lt_succ 2)), Or.inr rfl⟩ hnot13
    · exact Or.inr ⟨hgt3, hlt4⟩

/-- **Signature Flip at `r = 8` (`P_8(D) = D^2 - 4D + 2`)**:
    In ANY linearly ordered commutative ring `R`, every root `D` of `P_8(D) = 0` lies either:
    - on the physical sheet `D ∈ (3, 4)` where ALL six active quantum dimensions
      `Delta_1/delta, Delta_2, Delta_3/delta, Delta_4, Delta_5/delta, Delta_6` are strictly positive
      (compact unitary, with `Delta_6(D) = 1 > 0` identically modulo `P_8`), OR
    - on the Galois conjugate sheet `D ∈ (0, 1)` where `Delta_2(D) = D - 1 < 0` (indefinite `SU(p, q)`). -/
theorem su11_signature_flip_r8 (D : R) (hroot : P8R D = zero) :
    ((lt zero D ∧ lt D one) ∧ lt (qDim2R D) zero ∧ lt (qDim3DivR D) zero) ∨
    ((lt (ofNat 3) D ∧ lt D (ofNat 4)) ∧
      lt zero (qDim2R D) ∧ lt zero (qDim3DivR D) ∧ lt zero (qDim4R D) ∧
      lt zero (qDim5DivR D) ∧ lt zero (qDim6R D)) := by
  rcases P8R_root_localization D hroot with ⟨h0, h1⟩ | ⟨h3, h4⟩
  · left
    exact ⟨⟨h0, h1⟩, (sub_neg_iff D one).mpr h1,
      (sub_neg_iff D (ofNat 2)).mpr (lt_trans h1 (ofNat_lt_succ 1))⟩
  · right
    have hgt2 : lt (ofNat 2) D := lt_trans (ofNat_lt_succ 2) h3
    have hgt1 : lt one D := lt_trans (ofNat_lt_succ 1) hgt2
    have hgt0 : lt zero D := lt_trans zero_lt_one hgt1
    have hd1 : lt zero (qDim2R D) := (sub_pos_iff D one).mpr hgt1
    have hd2 : lt zero (qDim3DivR D) := (sub_pos_iff D (ofNat 2)).mpr hgt2
    have hd3 : lt zero (sub D (ofNat 3)) := (sub_pos_iff D (ofNat 3)).mpr h3
    have hd4 : lt zero (qDim4R D) := by
      rw [qDim4R_eq_D_sub3]
      exact add_pos (mul_pos hgt0 hd3) zero_lt_one
    have hd5 : lt zero (qDim5DivR D) := by
      rw [qDim5DivR_factored]
      exact mul_pos hd1 hd3
    have hd6 : lt zero (qDim6R D) := by
      rw [qDim6R_mod_P8R, hroot, mul_zero, zero_add]
      exact zero_lt_one
    exact ⟨⟨h3, h4⟩, hd1, hd2, hd4, hd5, hd6⟩

end LinearOrderedCommRing

/-- `Int` is a `LinearOrderedCommRing`. -/
instance : LinearOrderedCommRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  lt := (· < ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := fun a => by omega
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  zero_lt_one := by omega
  lt_irrefl := Int.lt_irrefl
  lt_trans := Int.lt_trans
  lt_trichotomy := fun a b => by omega
  add_lt_add_left := fun h c => by omega
  mul_pos := fun ha hb => Int.mul_pos ha hb

/-! ### Part 4: Exact Real Quadratic Ring `ZFib = Z[phi]` and Bridge to `PvPCore.GoldenTL` (`Zeta10`) & `Dyadic` -/

/-- Exact element `a + b * phi` in the real quadratic integer ring `Z[phi] ⊂ R`,
    where `phi = (1 + sqrt(5))/2` satisfies `phi^2 = phi + 1`. -/
structure ZFib where
  a : Int
  b : Int
  deriving Repr, DecidableEq

namespace ZFib

def zero : ZFib := ⟨0, 0⟩
def one : ZFib := ⟨1, 0⟩
def phi : ZFib := ⟨0, 1⟩
def phiInv : ZFib := ⟨-1, 1⟩
def phiSq : ZFib := ⟨1, 1⟩

def add (x y : ZFib) : ZFib := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZFib) : ZFib := ⟨-x.a, -x.b⟩
def sub (x y : ZFib) : ZFib := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZFib) : ZFib :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

/-- Galois involution `tau : phi |-> 1 - phi = -phi^{-1}` generating `Gal(Q(sqrt(5))/Q)`. -/
def galoisTau (x : ZFib) : ZFib := ⟨x.a + x.b, -x.b⟩

/-- The Galois conjugate of `D_5 = phi^2`, namely `D_5^tau = phi^{-2} = 2 - phi`. -/
def tauPhiSq : ZFib := galoisTau phiSq

/-- Quantum dimensions `Delta_m` in `Z[phi]` at `delta = phi`. -/
def qdim : Nat → ZFib
  | 0 => one
  | 1 => phi
  | m + 2 => sub (mul phi (qdim (m + 1))) (qdim m)

/-- Exact signed-square indicator `sgnSq n = n * |n|`. -/
def sgnSq (n : Int) : Int :=
  if 0 ≤ n then n * n else -(n * n)

/-- Exact real-embedding positivity test for `a + b * phi = ((2a + b) + b * sqrt(5)) / 2 > 0`,
    decidable with zero floating-point arithmetic. -/
def isPos (x : ZFib) : Prop :=
  0 < sgnSq (2 * x.a + x.b) + 5 * sgnSq x.b

instance (x : ZFib) : Decidable (isPos x) := by
  unfold isPos; infer_instance

/-- Exact real-embedding strict order `x < y <-> isPos (y - x)`. -/
def lt (x y : ZFib) : Prop := isPos (sub y x)

instance (x y : ZFib) : Decidable (lt x y) := by
  unfold lt; infer_instance

-- Irrationality of `sqrt(5)` and ordered-ring axioms for `ZFib`

private theorem sqrt5_irrational_nat : ∀ n m : Nat, n * n = 5 * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    by_cases hn : n = 0
    · subst hn
      cases m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m' =>
          have hpos : 0 < (m' + 1) * (m' + 1) := Nat.mul_pos (Nat.succ_pos m') (Nat.succ_pos m')
          omega
    · have h5n : 5 ∣ n := by
        have hmod : (n * n) % 5 = 0 := by omega
        have hmod2 : (n % 5) * (n % 5) % 5 = 0 := by
          rw [← Nat.mul_mod]; exact hmod
        have hlt : n % 5 < 5 := Nat.mod_lt n (by omega)
        have h0 : n % 5 = 0 := by
          have : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases this with h | h | h | h | h <;> simp [h] at hmod2 <;> omega
        exact Nat.dvd_of_mod_eq_zero h0
      rcases h5n with ⟨k, rfl⟩
      have hm2 : m * m = 5 * (k * k) := by
        have : 5 * (5 * (k * k)) = 5 * (m * m) := by grind
        omega
      have h5m : 5 ∣ m := by
        have hmod : (m * m) % 5 = 0 := by omega
        have hmod2 : (m % 5) * (m % 5) % 5 = 0 := by
          rw [← Nat.mul_mod]; exact hmod
        have hlt : m % 5 < 5 := Nat.mod_lt m (by omega)
        have h0 : m % 5 = 0 := by
          have : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
          rcases this with h | h | h | h | h <;> simp [h] at hmod2 <;> omega
        exact Nat.dvd_of_mod_eq_zero h0
      rcases h5m with ⟨j, rfl⟩
      have hk2 : k * k = 5 * (j * j) := by
        have : 5 * (5 * (j * j)) = 5 * (k * k) := by grind
        omega
      have hkl : k < 5 * k := by omega
      have ⟨hk0, hj0⟩ := ih k hkl j hk2
      omega

private theorem sqrt5_irrational_int (u v : Int) (h : u * u = 5 * (v * v)) :
    u = 0 ∧ v = 0 := by
  have hnat : u.natAbs * u.natAbs = 5 * (v.natAbs * v.natAbs) := by
    have h1 : (u * u).natAbs = (5 * (v * v)).natAbs := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at h1
    exact h1
  have ⟨hu, hv⟩ := sqrt5_irrational_nat u.natAbs v.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp hu, Int.natAbs_eq_zero.mp hv⟩

private theorem sgnSq_neg (n : Int) : sgnSq (-n) = -sgnSq n := by
  unfold sgnSq
  by_cases h : 0 ≤ n
  · by_cases h0 : n = 0
    · subst h0; rfl
    · have hneg : ¬ (0 ≤ -n) := by omega
      simp only [h, hneg, ↓reduceIte]; grind
  · have hpos : 0 ≤ -n := by omega
    simp only [h, hpos, ↓reduceIte]; grind

private theorem sgnSq_pos_iff (u v : Int) :
    0 < sgnSq u + 5 * sgnSq v ↔
      (0 ≤ u ∧ 0 ≤ v ∧ (0 < u ∨ 0 < v)) ∨
      (0 < u ∧ v < 0 ∧ 5 * (v * v) < u * u) ∨
      (u < 0 ∧ 0 < v ∧ u * u < 5 * (v * v)) := by
  unfold sgnSq
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · have hsu : (if 0 ≤ u then u * u else -(u * u)) = u * u := ite_eq_left_iff.mpr (fun h => absurd hu h)
    have hsv : (if 0 ≤ v then v * v else -(v * v)) = v * v := ite_eq_left_iff.mpr (fun h => absurd hv h)
    rw [hsu, hsv]
    constructor
    · intro h
      left
      refine ⟨hu, hv, ?_⟩
      by_cases hor : 0 < u ∨ 0 < v
      · exact hor
      · have hu0 : u = 0 := by omega
        have hv0 : v = 0 := by omega
        subst hu0; subst hv0; omega
    · rintro (⟨_, _, h⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
      · rcases h with hu' | hv'
        · have h1 : 0 < u * u := Int.mul_pos hu' hu'
          have h2 : 0 ≤ v * v := int_mul_self_nonneg v
          omega
        · have h1 : 0 ≤ u * u := int_mul_self_nonneg u
          have h2 : 0 < v * v := Int.mul_pos hv' hv'
          omega
      · omega
      · omega
  · have hsu : (if 0 ≤ u then u * u else -(u * u)) = u * u := ite_eq_left_iff.mpr (fun h => absurd hu h)
    have hsv : (if 0 ≤ v then v * v else -(v * v)) = -(v * v) := ite_eq_right_iff.mpr (fun h => absurd h hv)
    rw [hsu, hsv]
    constructor
    · intro h
      right; left
      have hu' : 0 < u := by
        by_cases hpos : 0 < u
        · exact hpos
        · have hu0 : u = 0 := by omega
          subst hu0
          have : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          omega
      exact ⟨hu', by omega, by omega⟩
    · rintro (⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩) <;> omega
  · have hsu : (if 0 ≤ u then u * u else -(u * u)) = -(u * u) := ite_eq_right_iff.mpr (fun h => absurd h hu)
    have hsv : (if 0 ≤ v then v * v else -(v * v)) = v * v := ite_eq_left_iff.mpr (fun h => absurd hv h)
    rw [hsu, hsv]
    constructor
    · intro h
      right; right
      have hv' : 0 < v := by
        by_cases hpos : 0 < v
        · exact hpos
        · have hv0 : v = 0 := by omega
          subst hv0
          have : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          omega
      exact ⟨by omega, hv', by omega⟩
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩) <;> omega
  · have hsu : (if 0 ≤ u then u * u else -(u * u)) = -(u * u) := ite_eq_right_iff.mpr (fun h => absurd h hu)
    have hsv : (if 0 ≤ v then v * v else -(v * v)) = -(v * v) := ite_eq_right_iff.mpr (fun h => absurd h hv)
    rw [hsu, hsv]
    have h1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    have h2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
    constructor
    · intro h; omega
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩) <;> omega

private theorem sq_lt_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) (h : a * a < b * b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have : b * b ≤ a * a := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega

private theorem sq_lt_sq_of_pos {a b : Int} (ha : 0 < a) (h : a < b) : a * a < b * b :=
  Int.lt_trans (Int.mul_lt_mul_of_pos_left h ha) (Int.mul_lt_mul_of_pos_right h (by omega))

private theorem lt_of_mul_lt_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hle : c * b ≤ c * a :=
      Int.mul_le_mul_of_nonneg_left (by omega : b ≤ a) (by omega : 0 ≤ c)
    omega

private theorem sqrt5Pos_add_mixed {u1 v1 u2 v2 : Int}
    (hu1 : 0 < u1) (hv1 : v1 < 0) (hsq1 : 5 * (v1 * v1) < u1 * u1)
    (hu2 : u2 < 0) (hv2 : 0 < v2) (hsq2 : u2 * u2 < 5 * (v2 * v2)) :
    0 < sgnSq (u1 + u2) + 5 * sgnSq (v1 + v2) := by
  rw [sgnSq_pos_iff]
  have hAD_gt_BC : (-u2) * (-v1) < u1 * v2 := by
    have hposC2 : 0 < (-v1) * (-v1) := Int.mul_pos (by omega) (by omega)
    have hm1 : (-u2) * (-u2) * (5 * ((-v1) * (-v1))) < 5 * (v2 * v2) * (5 * ((-v1) * (-v1))) :=
      Int.mul_lt_mul_of_pos_right (by grind) (by omega)
    have hm2 : 5 * (v2 * v2) * (5 * ((-v1) * (-v1))) < 5 * (v2 * v2) * (u1 * u1) :=
      Int.mul_lt_mul_of_pos_left (by grind) (by have := Int.mul_pos hv2 hv2; omega)
    have hsq : ((-u2) * (-v1)) * ((-u2) * (-v1)) < (u1 * v2) * (u1 * v2) := by
      have : 5 * (((-u2) * (-v1)) * ((-u2) * (-v1))) < 5 * ((u1 * v2) * (u1 * v2)) := by grind
      omega
    exact sq_lt_of_pos (Int.mul_pos (by omega) (by omega)) (Int.mul_pos hu1 hv2) hsq
  by_cases hus : 0 ≤ u1 + u2
  · by_cases hvs : 0 ≤ v1 + v2
    · left
      refine ⟨hus, hvs, ?_⟩
      by_cases hor : 0 < u1 + u2 ∨ 0 < v1 + v2
      · exact hor
      · have hequ : u1 = -u2 := by omega
        have heqv : v1 = -v2 := by omega
        rw [hequ, heqv] at hsq1
        grind
    · right; left
      have hupos : 0 < u1 + u2 := by
        by_cases hp : 0 < u1 + u2
        · exact hp
        · have hequ : u1 = -u2 := by omega
          have hlt : (-u2) * (-v1) < (-u2) * v2 := by rw [hequ] at hAD_gt_BC; exact hAD_gt_BC
          have hvlt : -v1 < v2 := lt_of_mul_lt_mul_left_pos (by omega : 0 < -u2) hlt
          omega
      refine ⟨hupos, by omega, ?_⟩
      have hlin : u1 * (-(v1 + v2)) < (-v1) * (u1 + u2) := by grind
      have hsq_lin : (u1 * (-(v1 + v2))) * (u1 * (-(v1 + v2))) <
          ((-v1) * (u1 + u2)) * ((-v1) * (u1 + u2)) :=
        sq_lt_sq_of_pos (Int.mul_pos hu1 (by omega)) hlin
      have hstep : 5 * ((-v1) * (-v1)) * ((v1 + v2) * (v1 + v2)) <
          (u1 * u1) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by grind) (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
      have htot : ((-v1) * (-v1)) * (5 * ((v1 + v2) * (v1 + v2))) <
          ((-v1) * (-v1)) * ((u1 + u2) * (u1 + u2)) := by grind
      exact lt_of_mul_lt_mul_left_pos (Int.mul_pos (by omega) (by omega)) htot
  · by_cases hvs : 0 < v1 + v2
    · right; right
      refine ⟨by omega, hvs, ?_⟩
      have hlin : v2 * (-(u1 + u2)) < (-u2) * (v1 + v2) := by grind
      have hsq_lin : (v2 * (-(u1 + u2))) * (v2 * (-(u1 + u2))) <
          ((-u2) * (v1 + v2)) * ((-u2) * (v1 + v2)) :=
        sq_lt_sq_of_pos (Int.mul_pos hv2 (by omega)) hlin
      have hstep : ((-u2) * (-u2)) * ((v1 + v2) * (v1 + v2)) <
          (5 * (v2 * v2)) * ((v1 + v2) * (v1 + v2)) :=
        Int.mul_lt_mul_of_pos_right (by grind) (Int.mul_pos hvs hvs)
      have htot : (v2 * v2) * ((u1 + u2) * (u1 + u2)) <
          (v2 * v2) * (5 * ((v1 + v2) * (v1 + v2))) := by grind
      exact lt_of_mul_lt_mul_left_pos (Int.mul_pos hv2 hv2) htot
    · exfalso
      have hBC : u1 * v2 ≤ (-u2) * (-v1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega

private theorem sqrt5Pos_add {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 5 * sgnSq v1) (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 + u2) + 5 * sgnSq (v1 + v2) := by
  have h1' := (sgnSq_pos_iff u1 v1).mp h1
  have h2' := (sgnSq_pos_iff u2 v2).mp h2
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · rw [sgnSq_pos_iff]
    rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · left; exact ⟨by omega, by omega, by omega⟩
    · by_cases hvs : 0 ≤ v1 + v2
      · left; exact ⟨by omega, hvs, Or.inl (by omega)⟩
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        have hA : u2 * u2 ≤ (u1 + u2) * (u1 + u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v2) * (-v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have heq1 : (-(v1 + v2)) * (-(v1 + v2)) = (v1 + v2) * (v1 + v2) := by grind
        have heq2 : (-v2) * (-v2) = v2 * v2 := by grind
        omega
    · by_cases hus : 0 ≤ u1 + u2
      · left; exact ⟨hus, by omega, Or.inr (by omega)⟩
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hA : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u2) * (-u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : v2 * v2 ≤ (v1 + v2) * (v1 + v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have heq1 : (-(u1 + u2)) * (-(u1 + u2)) = (u1 + u2) * (u1 + u2) := by grind
        have heq2 : (-u2) * (-u2) = u2 * u2 := by grind
        omega
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [sgnSq_pos_iff]
      by_cases hvs : 0 ≤ v1 + v2
      · left; exact ⟨by omega, hvs, Or.inl (by omega)⟩
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        have hA : u1 * u1 ≤ (u1 + u2) * (u1 + u2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : (-(v1 + v2)) * (-(v1 + v2)) ≤ (-v1) * (-v1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have heq1 : (-(v1 + v2)) * (-(v1 + v2)) = (v1 + v2) * (v1 + v2) := by grind
        have heq2 : (-v1) * (-v1) = v1 * v1 := by grind
        omega
    · rw [sgnSq_pos_iff]; right; left
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : (5 * ((-v1) * (-v2))) * (5 * ((-v1) * (-v2))) < (u1 * u2) * (u1 * u2) := by
        have hpos2 : 0 < 5 * (v2 * v2) := by
          have : 0 < v2 * v2 := Int.mul_pos_of_neg_of_neg hv2 hv2; omega
        have hm1 : 5 * (v1 * v1) * (5 * (v2 * v2)) < u1 * u1 * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        have hm2 : u1 * u1 * (5 * (v2 * v2)) < u1 * u1 * (u2 * u2) :=
          Int.mul_lt_mul_of_pos_left hsq2 (Int.mul_pos hu1 hu1)
        grind
      have hcross : 5 * ((-v1) * (-v2)) < u1 * u2 :=
        sq_lt_of_pos (by have := Int.mul_pos (by omega : 0 < -v1) (by omega : 0 < -v2); omega)
          (Int.mul_pos hu1 hu2) hprod_sq
      grind
    · exact sqrt5Pos_add_mixed hu1 hv1 hsq1 hu2 hv2 hsq2
  · rcases h2' with ⟨hu2, hv2, _⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · rw [sgnSq_pos_iff]
      by_cases hus : 0 ≤ u1 + u2
      · left; exact ⟨hus, by omega, Or.inr (by omega)⟩
      · right; right
        refine ⟨by omega, by omega, ?_⟩
        have hA : (-(u1 + u2)) * (-(u1 + u2)) ≤ (-u1) * (-u1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have hB : v1 * v1 ≤ (v1 + v2) * (v1 + v2) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have heq1 : (-(u1 + u2)) * (-(u1 + u2)) = (u1 + u2) * (u1 + u2) := by grind
        have heq2 : (-u1) * (-u1) = u1 * u1 := by grind
        omega
    · rw [Int.add_comm u1 u2, Int.add_comm v1 v2]
      exact sqrt5Pos_add_mixed hu2 hv2 hsq2 hu1 hv1 hsq1
    · rw [sgnSq_pos_iff]; right; right
      refine ⟨by omega, by omega, ?_⟩
      have hprod_sq : ((-u1) * (-u2)) * ((-u1) * (-u2)) < (5 * (v1 * v2)) * (5 * (v1 * v2)) := by
        have hpos1 : 0 < u1 * u1 := Int.mul_pos_of_neg_of_neg hu1 hu1
        have hpos2 : 0 < 5 * (v2 * v2) := by have := Int.mul_pos hv2 hv2; omega
        have hm1 : u1 * u1 * (u2 * u2) < u1 * u1 * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_left hsq2 hpos1
        have hm2 : u1 * u1 * (5 * (v2 * v2)) < (5 * (v1 * v1)) * (5 * (v2 * v2)) :=
          Int.mul_lt_mul_of_pos_right hsq1 hpos2
        grind
      have hcross : (-u1) * (-u2) < 5 * (v1 * v2) :=
        sq_lt_of_pos (Int.mul_pos (by omega) (by omega))
          (by have := Int.mul_pos hv1 hv2; omega) hprod_sq
      grind

private theorem sqrt5Pos_scale {c u v : Int} (hc : 0 < c) (h : 0 < sgnSq u + 5 * sgnSq v) :
    0 < sgnSq (c * u) + 5 * sgnSq (c * v) := by
  have h1 := (sgnSq_pos_iff u v).mp h
  rw [sgnSq_pos_iff]
  rcases h1 with ⟨hu, hv, hor⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · left
    refine ⟨Int.mul_nonneg (by omega) hu, Int.mul_nonneg (by omega) hv, ?_⟩
    rcases hor with hu' | hv'
    · exact Or.inl (Int.mul_pos hc hu')
    · exact Or.inr (Int.mul_pos hc hv')
  · right; left
    refine ⟨Int.mul_pos hc hu, Int.mul_neg_of_pos_of_neg hc hv, ?_⟩
    have hc2 : 0 < c * c := Int.mul_pos hc hc
    have hm := Int.mul_lt_mul_of_pos_left hsq hc2
    grind
  · right; right
    refine ⟨Int.mul_neg_of_pos_of_neg hc hu, Int.mul_pos hc hv, ?_⟩
    have hc2 : 0 < c * c := Int.mul_pos hc hc
    have hm := Int.mul_lt_mul_of_pos_left hsq hc2
    grind

private theorem sqrt5Pos_mul_sqrt5 {u v : Int} (h : 0 < sgnSq u + 5 * sgnSq v) :
    0 < sgnSq (5 * v) + 5 * sgnSq u := by
  have h1 := (sgnSq_pos_iff u v).mp h
  rw [sgnSq_pos_iff]
  rcases h1 with ⟨hu, hv, hor⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · left; exact ⟨by omega, hu, by omega⟩
  · right; right; exact ⟨by omega, hu, by grind⟩
  · right; left; exact ⟨by omega, hu, by grind⟩

private theorem sqrt5Pos_mul_nonneg_left {u1 v1 u2 v2 : Int}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hor1 : 0 < u1 ∨ 0 < v1)
    (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 5 * v1 * v2) + 5 * sgnSq (u1 * v2 + u2 * v1) := by
  by_cases hu1p : 0 < u1
  · by_cases hv1p : 0 < v1
    · have hA := sqrt5Pos_scale hu1p h2
      have hB := sqrt5Pos_scale hv1p (sqrt5Pos_mul_sqrt5 h2)
      have hsum := sqrt5Pos_add hA hB
      have heq1 : u1 * u2 + v1 * (5 * v2) = u1 * u2 + 5 * v1 * v2 := by grind
      have heq2 : u1 * v2 + v1 * u2 = u1 * v2 + u2 * v1 := by grind
      rw [heq1, heq2] at hsum
      exact hsum
    · have hv10 : v1 = 0 := by omega
      subst hv10
      simpa using sqrt5Pos_scale hu1p h2
  · have hu10 : u1 = 0 := by omega
    have hv1p : 0 < v1 := by omega
    subst hu10
    have hB := sqrt5Pos_scale hv1p (sqrt5Pos_mul_sqrt5 h2)
    have heq1 : v1 * (5 * v2) = 0 * u2 + 5 * v1 * v2 := by grind
    have heq2 : v1 * u2 = 0 * v2 + u2 * v1 := by grind
    rw [heq1, heq2] at hB
    exact hB

private theorem sqrt5Pos_mul {u1 v1 u2 v2 : Int}
    (h1 : 0 < sgnSq u1 + 5 * sgnSq v1) (h2 : 0 < sgnSq u2 + 5 * sgnSq v2) :
    0 < sgnSq (u1 * u2 + 5 * v1 * v2) + 5 * sgnSq (u1 * v2 + u2 * v1) := by
  have h1' := (sgnSq_pos_iff u1 v1).mp h1
  have h2' := (sgnSq_pos_iff u2 v2).mp h2
  have hnorm : (u1 * u2 + 5 * v1 * v2) * (u1 * u2 + 5 * v1 * v2) -
      5 * ((u1 * v2 + u2 * v1) * (u1 * v2 + u2 * v1)) =
      (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) := by grind
  rcases h1' with ⟨hu1, hv1, hor1⟩ | ⟨hu1, hv1, hsq1⟩ | ⟨hu1, hv1, hsq1⟩
  · exact sqrt5Pos_mul_nonneg_left hu1 hv1 hor1 h2
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · have hcomm1 : u1 * u2 + 5 * v1 * v2 = u2 * u1 + 5 * v2 * v1 := by grind
      have hcomm2 : u1 * v2 + u2 * v1 = u2 * v1 + u1 * v2 := by grind
      rw [hcomm1, hcomm2]
      exact sqrt5Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sgnSq_pos_iff]; right; left
      have hu : 0 < u1 * u2 + 5 * v1 * v2 := by
        have hA : 0 < u1 * u2 := Int.mul_pos hu1 hu2
        have hB : 0 < v1 * v2 := Int.mul_pos_of_neg_of_neg hv1 hv2
        grind
      have hv : u1 * v2 + u2 * v1 < 0 := by
        have hA : u1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hv2
        have hB : u2 * v1 < 0 := Int.mul_neg_of_pos_of_neg hu2 hv1
        omega
      have hpos_norm : 0 < (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_pos (by omega) (by omega)
      exact ⟨hu, hv, by omega⟩
    · rw [sgnSq_pos_iff]; right; right
      have hu : u1 * u2 + 5 * v1 * v2 < 0 := by
        have hA : u1 * u2 < 0 := Int.mul_neg_of_pos_of_neg hu1 hu2
        have hB : v1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hv1 hv2
        grind
      have hv : 0 < u1 * v2 + u2 * v1 := by
        have hA : 0 < u1 * v2 := Int.mul_pos hu1 hv2
        have hB : 0 < u2 * v1 := Int.mul_pos_of_neg_of_neg hu2 hv1
        omega
      have hneg_norm : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      exact ⟨hu, hv, by omega⟩
  · rcases h2' with ⟨hu2, hv2, hor2⟩ | ⟨hu2, hv2, hsq2⟩ | ⟨hu2, hv2, hsq2⟩
    · have hcomm1 : u1 * u2 + 5 * v1 * v2 = u2 * u1 + 5 * v2 * v1 := by grind
      have hcomm2 : u1 * v2 + u2 * v1 = u2 * v1 + u1 * v2 := by grind
      rw [hcomm1, hcomm2]
      exact sqrt5Pos_mul_nonneg_left hu2 hv2 hor2 h1
    · rw [sgnSq_pos_iff]; right; right
      have hu : u1 * u2 + 5 * v1 * v2 < 0 := by
        have hA : u1 * u2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hu2
        have hB : v1 * v2 < 0 := Int.mul_neg_of_pos_of_neg hv1 hv2
        grind
      have hv : 0 < u1 * v2 + u2 * v1 := by
        have hA : 0 < u1 * v2 := Int.mul_pos_of_neg_of_neg hu1 hv2
        have hB : 0 < u2 * v1 := Int.mul_pos hu2 hv1
        omega
      have hneg_norm : (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) < 0 :=
        Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      exact ⟨hu, hv, by omega⟩
    · rw [sgnSq_pos_iff]; right; left
      have hu : 0 < u1 * u2 + 5 * v1 * v2 := by
        have hA : 0 < u1 * u2 := Int.mul_pos_of_neg_of_neg hu1 hu2
        have hB : 0 < v1 * v2 := Int.mul_pos hv1 hv2
        grind
      have hv : u1 * v2 + u2 * v1 < 0 := by
        have hA : u1 * v2 < 0 := Int.mul_neg_of_neg_of_pos hu1 hv2
        have hB : u2 * v1 < 0 := Int.mul_neg_of_neg_of_pos hu2 hv1
        omega
      have hpos_norm : 0 < (u1 * u1 - 5 * (v1 * v1)) * (u2 * u2 - 5 * (v2 * v2)) :=
        Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      exact ⟨hu, hv, by omega⟩

theorem isPos_add {x y : ZFib} (hx : isPos x) (hy : isPos y) : isPos (add x y) := by
  unfold isPos add at *
  dsimp only
  have hu : 2 * (x.a + y.a) + (x.b + y.b) = (2 * x.a + x.b) + (2 * y.a + y.b) := by omega
  rw [hu]
  exact sqrt5Pos_add hx hy

theorem isPos_mul {x y : ZFib} (hx : isPos x) (hy : isPos y) : isPos (mul x y) := by
  unfold isPos mul at *
  dsimp only
  have h2 := sqrt5Pos_mul hx hy
  have hu : (2 * x.a + x.b) * (2 * y.a + y.b) + 5 * x.b * y.b =
      2 * (2 * (x.a * y.a + x.b * y.b) + (x.a * y.b + x.b * y.a + x.b * y.b)) := by grind
  have hv : (2 * x.a + x.b) * y.b + (2 * y.a + y.b) * x.b =
      2 * (x.a * y.b + x.b * y.a + x.b * y.b) := by grind
  rw [hu, hv] at h2
  have hs : ∀ n : Int, sgnSq (2 * n) = 4 * sgnSq n := by
    intro n; unfold sgnSq
    by_cases hn : 0 ≤ n
    · have h2n : 0 ≤ 2 * n := by omega
      simp only [hn, h2n, ↓reduceIte]; grind
    · have h2n : ¬ (0 ≤ 2 * n) := by omega
      simp only [hn, h2n, ↓reduceIte]; grind
  rw [hs, hs] at h2
  omega

theorem isPos_trichotomy (x : ZFib) : isPos x ∨ x = zero ∨ isPos (neg x) := by
  unfold isPos neg zero
  dsimp only
  let u := 2 * x.a + x.b
  let v := x.b
  have hneg : sgnSq (2 * -x.a + -x.b) + 5 * sgnSq (-x.b) = -(sgnSq u + 5 * sgnSq v) := by
    have h1 : 2 * -x.a + -x.b = -u := by dsimp only [u]; omega
    rw [h1, sgnSq_neg, sgnSq_neg]
    dsimp only [v]
    omega
  change 0 < sgnSq u + 5 * sgnSq v ∨ x = ⟨0, 0⟩ ∨ 0 < sgnSq (2 * -x.a + -x.b) + 5 * sgnSq (-x.b)
  rw [hneg]
  by_cases hp : 0 < sgnSq u + 5 * sgnSq v
  · exact Or.inl hp
  · by_cases hn : sgnSq u + 5 * sgnSq v < 0
    · exact Or.inr (Or.inr (by omega))
    · right; left
      have h0 : sgnSq u + 5 * sgnSq v = 0 := by omega
      unfold sgnSq at h0
      have huv : u = 0 ∧ v = 0 := by
        by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · simp only [hu, hv, ↓reduceIte] at h0
          have h1 : 0 ≤ u * u := int_mul_self_nonneg u
          have h2 : 0 ≤ v * v := int_mul_self_nonneg v
          have hu2 : u * u = 0 := by omega
          have hv2 : v * v = 0 := by omega
          exact ⟨Int.mul_eq_zero.mp hu2 |>.elim id id, Int.mul_eq_zero.mp hv2 |>.elim id id⟩
        · simp only [hu, hv, ↓reduceIte] at h0
          exact sqrt5_irrational_int u v (by omega)
        · simp only [hu, hv, ↓reduceIte] at h0
          exact sqrt5_irrational_int u v (by omega)
        · simp only [hu, hv, ↓reduceIte] at h0
          have h1 : 0 < u * u := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          have h2 : 0 < v * v := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
          omega
      cases x; dsimp only [u, v] at huv; simp only [ZFib.mk.injEq]; omega

/-- `ZFib = Z[phi]` is a genuine `LinearOrderedCommRing`, certifying its exact real embedding. -/
instance : LinearOrderedCommRing ZFib where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  lt := lt
  add_comm x y := by cases x; cases y; simp only [add, ZFib.mk.injEq]; grind
  add_assoc x y z := by cases x; cases y; cases z; simp only [add, ZFib.mk.injEq]; grind
  zero_add x := by cases x; simp [add, zero]
  add_neg x := by cases x; simp only [add, neg, zero, ZFib.mk.injEq]; grind
  mul_comm x y := by cases x; cases y; simp only [mul, ZFib.mk.injEq]; grind
  mul_assoc x y z := by cases x; cases y; cases z; simp only [mul, ZFib.mk.injEq]; grind
  one_mul x := by cases x; simp [mul, one]
  left_distrib x y z := by cases x; cases y; cases z; simp only [mul, add, ZFib.mk.injEq]; grind
  zero_lt_one := by decide
  lt_irrefl x := by
    unfold lt isPos sub sgnSq
    dsimp only
    have h1 : x.a - x.a = 0 := by omega
    have h2 : x.b - x.b = 0 := by omega
    simp [h1, h2]
  lt_trans {a b c} hab hbc := by
    have hsum := isPos_add hab hbc
    have heq : add (sub b a) (sub c b) = sub c a := by
      cases a; cases b; cases c; simp only [add, sub, ZFib.mk.injEq]; grind
    rw [heq] at hsum
    exact hsum
  lt_trichotomy a b := by
    rcases isPos_trichotomy (sub b a) with hp | h0 | hn
    · exact Or.inl hp
    · right; left
      cases a; cases b; simp only [sub, zero, ZFib.mk.injEq] at h0 ⊢; omega
    · right; right
      have heq : neg (sub b a) = sub a b := by
        cases a; cases b; simp only [neg, sub, ZFib.mk.injEq]; grind
      rw [heq] at hn
      exact hn
  add_lt_add_left {a b} hab c := by
    unfold lt at hab ⊢
    have heq : sub (add c b) (add c a) = sub b a := by
      cases a; cases b; cases c; simp only [add, sub, ZFib.mk.injEq]; grind
    rw [heq]
    exact hab
  mul_pos {a b} ha hb := by
    unfold lt at ha hb ⊢
    have ha' : sub a zero = a := by cases a; simp [sub, zero]
    have hb' : sub b zero = b := by cases b; simp [sub, zero]
    have hab' : sub (mul a b) zero = mul a b := by simp [sub, zero]
    rw [ha'] at ha; rw [hb'] at hb; rw [hab']
    exact isPos_mul ha hb

-- Faithful Galois-equivariant embedding `ZFib -> Zeta10` (bridging to `PvPCore.GoldenTL`)

/-- Canonical ring embedding `Z[phi] ↪ Z[zeta_10]` sending `a + b * phi |-> a * 1 + b * Zeta10.phi`. -/
def toZeta10 (x : ZFib) : Zeta10 :=
  ⟨x.a + x.b, 0, x.b, -x.b⟩

theorem toZeta10_zero : toZeta10 zero = Zeta10.zero := rfl
theorem toZeta10_one : toZeta10 one = Zeta10.one := rfl
theorem toZeta10_phi : toZeta10 phi = Zeta10.phi := rfl
theorem toZeta10_phiInv : toZeta10 phiInv = Zeta10.phiInv := rfl

theorem toZeta10_injective {x y : ZFib} (h : toZeta10 x = toZeta10 y) : x = y := by
  cases x; cases y; simp only [toZeta10, Zeta10.mk.injEq, ZFib.mk.injEq] at h ⊢; omega

theorem toZeta10_add (x y : ZFib) :
    toZeta10 (add x y) = Zeta10.add (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, add, Zeta10.add, Zeta10.mk.injEq]; grind

theorem toZeta10_neg (x : ZFib) :
    toZeta10 (neg x) = Zeta10.neg (toZeta10 x) := by
  cases x; simp only [toZeta10, neg, Zeta10.neg, Zeta10.mk.injEq]; grind

theorem toZeta10_sub (x y : ZFib) :
    toZeta10 (sub x y) = Zeta10.sub (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, sub, Zeta10.sub, Zeta10.mk.injEq]; grind

theorem toZeta10_mul (x y : ZFib) :
    toZeta10 (mul x y) = Zeta10.mul (toZeta10 x) (toZeta10 y) := by
  cases x; cases y; simp only [toZeta10, mul, Zeta10.mul, Zeta10.mk.injEq]; grind

theorem toZeta10_galoisTau (x : ZFib) :
    toZeta10 (galoisTau x) = Zeta10.galoisTau (toZeta10 x) := by
  cases x; simp only [toZeta10, galoisTau, Zeta10.galoisTau, Zeta10.mk.injEq]; grind

theorem toZeta10_qdim (k : Nat) : toZeta10 (qdim k) = Zeta10.qdim k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          simp only [qdim, Zeta10.qdim]
          rw [toZeta10_sub, toZeta10_mul, toZeta10_phi, ih (m + 1) (by omega), ih m (by omega)]

/-- Direct `PvPCore.GoldenTL` Galois signature-flip certificate at `r = 5`:
    1. `phiSq = phi^2` and `tauPhiSq = tau(phi^2) = phi^{-2}` are exact roots of `P_5(D) = D^2 - 3D + 1` in `ZFib`.
    2. `phiSq ∈ (2, 3)` is the physical compact unitary sheet (`Delta_2(phi^2) = phi > 0`).
    3. `tauPhiSq ∈ (0, 1)` is the Galois conjugate hyperbolic sheet where `Delta_2(tau(phi^2)) = -phi^{-1} < 0`.
    4. Under `toZeta10`, `Zeta10.galoisTau` maps `Zeta10.qdim 2 = Zeta10.phi` directly to
       `Zeta10.neg Zeta10.phiInv`, whose unique real preimage in `ZFib` is strictly negative! -/
theorem golden_galois_signature_flip :
    LinearOrderedCommRing.qDim4R phiSq = zero ∧
    LinearOrderedCommRing.qDim4R tauPhiSq = zero ∧
    lt (LinearOrderedCommRing.ofNat 2) phiSq ∧ lt phiSq (LinearOrderedCommRing.ofNat 3) ∧
    lt zero tauPhiSq ∧ lt tauPhiSq one ∧
    LinearOrderedCommRing.qDim2R phiSq = phi ∧
    LinearOrderedCommRing.qDim2R tauPhiSq = neg phiInv ∧
    lt zero (qdim 2) ∧
    lt (galoisTau (qdim 2)) zero ∧
    Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv ∧
    toZeta10 (galoisTau (qdim 2)) = Zeta10.galoisTau (Zeta10.qdim 2) := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl, rfl,
    by decide, by decide, rfl, rfl⟩

end ZFib

/-! #### Concrete `PvPCore.Dyadic` Realization of the `r = 8` Galois Roots `2 ± sqrt(2)` -/

/-- Physical `r = 8` loop parameter `D_8 = 2 + sqrt(2)` in `PvPCore.Dyadic`. -/
def dyadicD8Phys : Dyadic := ⟨2, 1, 0⟩

/-- Galois-conjugate `r = 8` loop parameter `D_8^tau = 2 - sqrt(2)` in `PvPCore.Dyadic`. -/
def dyadicD8Conj : Dyadic := ⟨2, -1, 0⟩

/-- Both `2 + sqrt(2)` and `2 - sqrt(2)` are exact roots of `P_8(D) = D^2 - 4D + 2` in `Dyadic`,
    while `Delta_2(2 + sqrt(2)) = 1 + sqrt(2)` and `Delta_2(2 - sqrt(2)) = 1 - sqrt(2)`
    have opposite signs (`(1 + sqrt(2)) * (1 - sqrt(2)) = -1 < 0`). -/
theorem dyadic_r8_roots_and_flip :
    Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Phys dyadicD8Phys)
      (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Phys)) (Dyadic.ofInt 2) ≈ Dyadic.zero ∧
    Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Conj dyadicD8Conj)
      (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Conj)) (Dyadic.ofInt 2) ≈ Dyadic.zero ∧
    Dyadic.mul (Dyadic.sub dyadicD8Phys Dyadic.one) (Dyadic.sub dyadicD8Conj Dyadic.one) ≈
      Dyadic.ofInt (-1) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩


/-! ### Top-Level Bundled Signature-Flip Theorems (`PvPCore.*`) -/

/-- **Top-Level Signature Flip at `r = 5` (`SU(2)_3` Fibonacci vs. Hyperbolic `SU(1, 1)`)**:
    Combines:
    1. Exact integer sign-change bounds `P_5(0) = 1 > 0`, `P_5(1) = -1 < 0`, `P_5(2) = -1 < 0`, `P_5(3) = 1 > 0`,
    2. Complete ordered-ring sheet dichotomy: every root `D` of `P_5(D) = 0` in ANY `LinearOrderedCommRing R`
       lies either on the conjugate sheet `(0, 1)` where `Delta_2(D) = D - 1 < 0` (indefinite `SU(1, 1)`)
       or on the physical sheet `(2, 3)` where `Delta_2(D) > 0` and `Delta_3(D)/delta > 0` (compact unitary),
    3. Direct concrete realization in `ZFib ↪ Zeta10`: `tau(phi^2) = phi^{-2} ∈ (0, 1)` gives
       `Delta_2(tau(phi^2)) = -phi^{-1} < 0`, matching `Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv`. -/
theorem su11_signature_flip_r5 :
    (P5 0 = 1 ∧ P5 1 = -1 ∧ P5 2 = -1 ∧ P5 3 = 1) ∧
    (∀ {R : Type u} [LinearOrderedCommRing R] (D : R),
      LinearOrderedCommRing.qDim4R D = LinearOrderedCommRing.zero →
      ((LinearOrderedCommRing.lt LinearOrderedCommRing.zero D ∧
          LinearOrderedCommRing.lt D LinearOrderedCommRing.one) ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim2R D) LinearOrderedCommRing.zero ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim3DivR D) LinearOrderedCommRing.zero) ∨
      ((LinearOrderedCommRing.lt (LinearOrderedCommRing.ofNat 2) D ∧
          LinearOrderedCommRing.lt D (LinearOrderedCommRing.ofNat 3)) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim2R D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim3DivR D))) ∧
    (LinearOrderedCommRing.qDim4R ZFib.tauPhiSq = ZFib.zero ∧
      ZFib.lt ZFib.zero ZFib.tauPhiSq ∧ ZFib.lt ZFib.tauPhiSq ZFib.one ∧
      LinearOrderedCommRing.qDim2R ZFib.tauPhiSq = ZFib.galoisTau (ZFib.qdim 2) ∧
      ZFib.lt (ZFib.galoisTau (ZFib.qdim 2)) ZFib.zero ∧
      Zeta10.galoisTau (Zeta10.qdim 2) = Zeta10.neg Zeta10.phiInv) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su11_signature_flip_r5 D hroot,
   ⟨rfl, by decide, by decide, rfl, by decide, rfl⟩⟩

/-- **Top-Level Indefinite Signature Theorem at `r = 7` (`P_7(D) = D^3 - 5D^2 + 6D - 1`)**:
    Combines:
    1. Exact integer sign-change certificate `P_7(0) = -1 < 0`, `P_7(1) = 1 > 0`, `P_7(2) = -1 < 0`,
       `P_7(3) = -1 < 0`, `P_7(4) = 7 > 0` witnessing three distinct real roots in `(0, 1)`, `(1, 2)`, and `(3, 4) ⊂ (2, 4)`,
    2. Complete ordered-ring trichotomy: in ANY `LinearOrderedCommRing R`, every root `D` of `P_7(D) = 0`
       has ALL active quantum dimensions `Delta_1..Delta_5 > 0` (compact unitary) ONLY on `(3, 4) ⊂ (2, 4)`,
       whereas on `(0, 1)` `Delta_2 < 0` and on `(1, 2)` `Delta_2 > 0` while `Delta_3/delta = D - 2 < 0`
       (proving every non-physical Galois conjugate sheet has indefinite `SU(p, q)` signature). -/
theorem su_indefinite_r7 :
    (P7 0 = -1 ∧ P7 1 = 1 ∧ P7 2 = -1 ∧ P7 3 = -1 ∧ P7 4 = 7) ∧
    (∀ {R : Type u} [LinearOrderedCommRing R] (D : R),
      LinearOrderedCommRing.qDim6R D = LinearOrderedCommRing.zero →
      ((LinearOrderedCommRing.lt LinearOrderedCommRing.zero D ∧
          LinearOrderedCommRing.lt D LinearOrderedCommRing.one) ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim2R D) LinearOrderedCommRing.zero) ∨
      ((LinearOrderedCommRing.lt LinearOrderedCommRing.one D ∧
          LinearOrderedCommRing.lt D (LinearOrderedCommRing.ofNat 2)) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim2R D) ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim3DivR D) LinearOrderedCommRing.zero) ∨
      ((LinearOrderedCommRing.lt (LinearOrderedCommRing.ofNat 3) D ∧
          LinearOrderedCommRing.lt D (LinearOrderedCommRing.ofNat 4)) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim2R D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim3DivR D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim4R D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim5DivR D))) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su_indefinite_r7 D hroot⟩

/-- **Top-Level Signature Flip at `r = 8` (`P_8(D) = D^2 - 4D + 2`)**:
    Combines:
    1. Exact integer sign-change bounds `P_8(0) = 2 > 0`, `P_8(1) = -1 < 0`, `P_8(3) = -1 < 0`, `P_8(4) = 2 > 0`,
    2. Complete ordered-ring dichotomy: in ANY `LinearOrderedCommRing R`, every root `D` of `P_8(D) = 0`
       lies either on the conjugate sheet `(0, 1)` where `Delta_2(D) = D - 1 < 0` (indefinite `SU(p, q)`)
       or on the physical sheet `(3, 4)` where ALL active `Delta_1..Delta_6 > 0` (compact unitary),
    3. Concrete realization of both roots `2 ± sqrt(2)` in `PvPCore.Dyadic`. -/
theorem su11_signature_flip_r8 :
    (P8 0 = 2 ∧ P8 1 = -1 ∧ P8 3 = -1 ∧ P8 4 = 2) ∧
    (∀ {R : Type u} [LinearOrderedCommRing R] (D : R),
      LinearOrderedCommRing.P8R D = LinearOrderedCommRing.zero →
      ((LinearOrderedCommRing.lt LinearOrderedCommRing.zero D ∧
          LinearOrderedCommRing.lt D LinearOrderedCommRing.one) ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim2R D) LinearOrderedCommRing.zero ∧
        LinearOrderedCommRing.lt (LinearOrderedCommRing.qDim3DivR D) LinearOrderedCommRing.zero) ∨
      ((LinearOrderedCommRing.lt (LinearOrderedCommRing.ofNat 3) D ∧
          LinearOrderedCommRing.lt D (LinearOrderedCommRing.ofNat 4)) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim2R D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim3DivR D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim4R D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim5DivR D) ∧
        LinearOrderedCommRing.lt LinearOrderedCommRing.zero (LinearOrderedCommRing.qDim6R D))) ∧
    (Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Phys dyadicD8Phys)
        (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Phys)) (Dyadic.ofInt 2) ≈ Dyadic.zero ∧
      Dyadic.add (Dyadic.sub (Dyadic.mul dyadicD8Conj dyadicD8Conj)
        (Dyadic.mul (Dyadic.ofInt 4) dyadicD8Conj)) (Dyadic.ofInt 2) ≈ Dyadic.zero ∧
      Dyadic.mul (Dyadic.sub dyadicD8Phys Dyadic.one) (Dyadic.sub dyadicD8Conj Dyadic.one) ≈
        Dyadic.ofInt (-1)) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩,
   fun D hroot => LinearOrderedCommRing.su11_signature_flip_r8 D hroot,
   dyadic_r8_roots_and_flip⟩

end PvPCore
