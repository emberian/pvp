/-
  PvPBridge/KolmogorovEFIBridge.lean
  Dual-layer formal bridge connecting `PvPCore.QuantumKolmogorovEFI` with `CslibFrontier`'s
  time-bounded Kolmogorov complexity (`Cslib.Kolmogorov.levinKt`, `levinKtNat`, `plainNat`,
  `MKtPAt`, `GapMKtP`) and `Mathlib` over `ℚ`:

  1. Sharp Polynomial-Time Oracle-Table `Kt` Bound & Full Levin `Kt` Randomness Conservation:
     `exists_levinKtNat_le_length_add_clog_of_computableInPolyTime` (`Kt(sim O) ≤ |O| + O(log |O|)`)
     and `exists_levinKtNat_comp_le_of_computableInPolyTime` (`Kt(sim O) ≤ A · Kt(O) + B` for all
     `O : List Bool`, proved from multi-tape Turing machine padding + `universalTMRunFor`).
  2. `GapMKtP.noSet` Oracle Hardness Lower Bounds & Many-One Pullback:
     `gapMKtP_noSet_oracle_lower_bounds` & `gapMKtP_noSet_pullback` (any Boolean oracle `O` whose
     poly-time decoder `sim O` lands in `GapMKtP.noSet s₂` must itself lie in `GapMKtP.noSet s₁`).
  3. Aaronson–Kuperberg Quantum State Synthesis (`PvPCore.QuantumKolmogorovEFI`) ↔ `GapMKtP`:
     `aaronson_kuperberg_states_force_gapMKtP_hard_oracles`,
     `aaronson_kuperberg_fidelity_states_force_gapMKtP_hard_oracles`, and
     `aaronson_kuperberg_polytime_seed_gapMKtP_hard` (pairwise-separated quantum state families
     force synthesizing Boolean oracles—and any poly-time classical seeds generating them—into
     `Cslib.Kolmogorov.GapMKtP.noSet`).
  4. Exact Mathlib `Matrix` (`ℤ[1/√2]`) Density-Operator Bridge for `PvPCore.dyadic_plus_vs_bell_efiPair`.
-/

import PvPCore.QuantumKolmogorovEFI
import PvPBridge.DyadicCrtBQL
import CslibFrontier.Computability.Kolmogorov.MKtP
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

namespace PvPBridge

open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open _root_.Turing _root_.Turing.MultiTapeTM
open Finset

/-! ### Part 1: Polynomial-Time Classical-Oracle Levin `Kt` Conservation over `Cslib.Kolmogorov` -/

section LevinKtConservation

/-- **Sharp Coefficient-`1` Oracle-Table `Kt` Bound
    (`exists_levinKtNat_le_length_add_clog_of_computableInPolyTime`)**:
    If `sim : List Bool → List Bool` is computable in polynomial time (`ComputableInPolyTime`),
    there exist a monotone polynomial `pSim : Polynomial ℕ` (`n + 1 ≤ pSim.eval n`) and an
    additive constant `c : ℕ` such that for **every** Boolean oracle string `O : List Bool`,
    `levinKtNat (sim O) ≤ O.length + c + ⌈log₂(pSim(|O|))⌉`. -/
theorem exists_levinKtNat_le_length_add_clog_of_computableInPolyTime
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ∃ (pSim : Polynomial ℕ) (c : ℕ),
      (∀ n : ℕ, n + 1 ≤ pSim.eval n) ∧
      Monotone pSim.eval ∧
      ∀ O : List Bool,
        levinKtNat (sim O) ≤ O.length + c + Nat.clog 2 (pSim.eval O.length) := by
  obtain ⟨pSim, c, hp1, hmono, htb⟩ := exists_timeBounded_of_computableInPolyTime hsim
  refine ⟨pSim, c, hp1, hmono, fun O => ?_⟩
  have htO : timeBoundedAt (pSim.eval O.length) (sim O) ≤ ((O.length + c : ℕ) : ℕ∞) := by
    have h := htb (t := fun _ => pSim.eval O.length) O (by simp [encBits_apply])
    simpa [timeBounded_eq_timeBoundedAt, encBits_apply] using h
  refine levinKtNat_le_iff.mpr ?_
  calc levinKt (sim O)
      ≤ timeBoundedAt (pSim.eval O.length) (sim O) + Nat.clog 2 (pSim.eval O.length) :=
        levinKt_le_timeBoundedAt_add (pSim.eval O.length) (sim O)
    _ ≤ ((O.length + c : ℕ) : ℕ∞) + Nat.clog 2 (pSim.eval O.length) :=
        add_le_add_left htO _
    _ = ((O.length + c + Nat.clog 2 (pSim.eval O.length) : ℕ) : ℕ∞) := by
        push_cast; ring

/-- Helper arithmetic bound for exponential-time padded multi-tape runs:
    `c_big * (C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D + 1) ≤ 2 ^ (3 * D * (p_len + m) + (c_big + C + 2 * D + 3))`. -/
private theorem pad_step_le_two_pow (c_big C D m p_len : ℕ) :
    c_big * (C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D + 1) ≤
      2 ^ (3 * D * (p_len + m) + (c_big + C + 2 * D + 3)) := by
  set k := p_len + m
  have hm_le : m ≤ k := Nat.le_add_left m p_len
  have hlin : 2 * m + p_len + 2 ≤ 2 * k + 2 := by omega
  have hpow_base : 2 * m + p_len + 2 ≤ 2 ^ (2 * k + 2) :=
    hlin.trans (Nat.le_of_lt (2 * k + 2).lt_two_pow_self)
  have hpow_D : (2 * m + p_len + 2) ^ D ≤ 2 ^ ((2 * k + 2) * D) := by
    calc (2 * m + p_len + 2) ^ D
        ≤ (2 ^ (2 * k + 2)) ^ D := Nat.pow_le_pow_left hpow_base D
      _ = 2 ^ ((2 * k + 2) * D) := (Nat.pow_mul 2 (2 * k + 2) D).symm
  have hC : C ≤ 2 ^ C := Nat.le_of_lt C.lt_two_pow_self
  have hcb : c_big ≤ 2 ^ c_big := Nat.le_of_lt c_big.lt_two_pow_self
  have hm_pow : 2 ^ (D * m) ≤ 2 ^ (D * k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D hm_le)
  have hprod : C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D ≤
      2 ^ (C + D * k + (2 * k + 2) * D) := by
    calc C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D
        ≤ 2 ^ C * 2 ^ (D * k) * 2 ^ ((2 * k + 2) * D) :=
          Nat.mul_le_mul (Nat.mul_le_mul hC hm_pow) hpow_D
      _ = 2 ^ (C + D * k + (2 * k + 2) * D) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
  have h1_le : 1 ≤ 2 ^ (C + D * k + (2 * k + 2) * D) := Nat.one_le_two_pow
  have hplus1 : C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D + 1 ≤
      2 ^ (C + D * k + (2 * k + 2) * D + 1) := by
    rw [Nat.pow_succ]
    omega
  calc c_big * (C * 2 ^ (D * m) * (2 * m + p_len + 2) ^ D + 1)
      ≤ 2 ^ c_big * 2 ^ (C + D * k + (2 * k + 2) * D + 1) :=
        Nat.mul_le_mul hcb hplus1
    _ = 2 ^ (c_big + (C + D * k + (2 * k + 2) * D + 1)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (3 * D * k + (c_big + C + 2 * D + 3)) :=
        Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)

/-- Padded evaluation of a binary program `p = q.1.2` for `N = q.2` steps piped into `sim`. -/
private def evalPaddedOracleSim (sim : List Bool → List Bool)
    (q : (ℕ × List Bool) × ℕ) : List Bool :=
  (universalTMRunFor q.1.2 q.2).elim [] sim

private theorem computableInPolyTime_evalPaddedOracleSim
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ComputableInPolyTime (evalPaddedOracleSim sim)
      (encPair (encPair encUnary encBits) encUnary) encBits := by
  unfold evalPaddedOracleSim
  fun_prop

/-- **Full Classical-Oracle Levin `Kt` Conservation Theorem
    (`exists_levinKtNat_comp_le_of_computableInPolyTime`)**:
    For ANY polynomial-time computable classical decoder/simulator `sim : List Bool → List Bool`
    (`ComputableInPolyTime sim encBits encBits`), there exist machine-simulation constants
    `A, B : ℕ` (`1 ≤ A`) depending **only** on `sim` (completely independent of `|O|`!) such that
    for **every** Boolean oracle string `O : List Bool`:
    `levinKtNat (sim O) ≤ A * levinKtNat O + B`. -/
theorem exists_levinKtNat_comp_le_of_computableInPolyTime
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ∃ A B : ℕ, 1 ≤ A ∧
      ∀ O : List Bool, levinKtNat (sim O) ≤ A * levinKtNat O + B := by
  have hf := computableInPolyTime_evalPaddedOracleSim hsim
  have hν : ComputableInPolyTime (fun a : ℕ × List Bool => a.1)
      (encPair encUnary encBits) encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  obtain ⟨C, D, hpad⟩ := ComputableInPolyTime.exists_computableInO_pad hf hν
  obtain ⟨c_big, ⟨k_tapes, State, hfin, tm, htm⟩, _⟩ := hpad
  obtain ⟨c_tm, hsim_tm⟩ := exists_etimeBoundedComplexity_universalTM_le_ofMultiTapeTM tm
  refine ⟨3 * D + 2, c_tm + c_big + C + 2 * D + 4, by omega, fun O => ?_⟩
  obtain ⟨p, s, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat O
  set m := Nat.clog 2 s
  have hs_le : s ≤ 2 ^ m := (Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl
  have hp_pow : universalTMRunFor p (2 ^ m) = some O := by
    rw [universalTM_runFor] at hp_run
    exact Option.mem_def.mp (universalTMRunFor_mono p hs_le hp_run)
  have hf_eq : evalPaddedOracleSim sim ((m, p), 2 ^ m) = sim O := by
    unfold evalPaddedOracleSim; rw [hp_pow]; rfl
  let encIn := encPair encUnary encBits
  let T_raw := C * 2 ^ (D * m) * ((encIn (m, p)).length + 1) ^ D
  let T_step := c_big * (T_raw + 1)
  have hcomp := htm (m, p)
  have htm_le : (ofMultiTapeTM tm).etimeBoundedComplexity T_step (sim O) ≤
      ((encIn (m, p)).length : ℕ∞) := by
    have hc1 := hcomp.1
    dsimp only at hc1
    rw [hf_eq, encBits_apply] at hc1
    exact etimeBoundedComplexity_ofMultiTapeTM_le hcomp.2.1 hc1
  have hut_le : timeBoundedAt T_step (sim O) ≤ (((encIn (m, p)).length + c_tm : ℕ) : ℕ∞) := by
    calc timeBoundedAt T_step (sim O)
        ≤ (ofMultiTapeTM tm).etimeBoundedComplexity T_step (sim O) + c_tm :=
          hsim_tm T_step (sim O)
      _ ≤ ((encIn (m, p)).length : ℕ∞) + c_tm := add_le_add_left htm_le _
      _ = (((encIn (m, p)).length + c_tm : ℕ) : ℕ∞) := by push_cast; rfl
  have hlen_enc : (encIn (m, p)).length = 2 * m + 1 + p.length := by
    simp [encIn, encUnary_apply, encBits_apply]
  have hclog_le : Nat.clog 2 T_step ≤ 3 * D * (p.length + m) + (c_big + C + 2 * D + 3) := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    dsimp [T_step, T_raw]
    rw [hlen_enc, show 2 * m + 1 + p.length + 1 = 2 * m + p.length + 2 by omega]
    exact pad_step_le_two_pow c_big C D m p.length
  have hkt_le : levinKtNat (sim O) ≤ (encIn (m, p)).length + c_tm + Nat.clog 2 T_step := by
    refine levinKtNat_le_iff.mpr ?_
    calc levinKt (sim O)
        ≤ timeBoundedAt T_step (sim O) + Nat.clog 2 T_step :=
          levinKt_le_timeBoundedAt_add T_step (sim O)
      _ ≤ (((encIn (m, p)).length + c_tm : ℕ) : ℕ∞) + Nat.clog 2 T_step :=
          add_le_add_left hut_le _
      _ = (((encIn (m, p)).length + c_tm + Nat.clog 2 T_step : ℕ) : ℕ∞) := by
          push_cast; ring
  have hlen_bound : (encIn (m, p)).length ≤ 2 * (p.length + m) + 1 := by
    rw [hlen_enc]; omega
  calc levinKtNat (sim O)
      ≤ (encIn (m, p)).length + c_tm + Nat.clog 2 T_step := hkt_le
    _ ≤ (2 * (p.length + m) + 1) + c_tm +
        (3 * D * (p.length + m) + (c_big + C + 2 * D + 3)) := by omega
    _ = (3 * D + 2) * (p.length + m) + (c_tm + c_big + C + 2 * D + 4) := by ring
    _ = (3 * D + 2) * levinKtNat O + (c_tm + c_big + C + 2 * D + 4) := by rw [hopt]

end LevinKtConservation

/-! ### Part 2: `GapMKtP.noSet` Oracle Hardness Lower Bounds & Many-One Pullback -/

section GapMKtPPullback

/-- **`gapMKtP_noSet_oracle_lower_bounds`**:
    If `sim : List Bool → List Bool` is computable in polynomial time (`ComputableInPolyTime`),
    there exist `pSim : Polynomial ℕ`, `c, A, B : ℕ` (`1 ≤ A`) such that whenever `sim O` belongs
    to `GapMKtP.noSet s₂` (`s₂(|sim O|) < Kt(sim O)`), the Boolean oracle `O` satisfies BOTH:
    1. `s₂ (sim O).length < O.length + c + Nat.clog 2 (pSim.eval O.length)` (size lower bound), AND
    2. `s₂ (sim O).length < A * levinKtNat O + B` (`levinKtNat O` hardness lower bound)! -/
theorem gapMKtP_noSet_oracle_lower_bounds
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ∃ (pSim : Polynomial ℕ) (c A B : ℕ),
      1 ≤ A ∧ (∀ n : ℕ, n + 1 ≤ pSim.eval n) ∧
      ∀ (s₂ : ℕ → ℕ) (O : List Bool), sim O ∈ GapMKtP.noSet s₂ →
        s₂ (sim O).length < O.length + c + Nat.clog 2 (pSim.eval O.length) ∧
        s₂ (sim O).length < A * levinKtNat O + B := by
  obtain ⟨pSim, c, hp1, _, hlen_kt⟩ :=
    exists_levinKtNat_le_length_add_clog_of_computableInPolyTime hsim
  obtain ⟨A, B, hA, hcomp_kt⟩ :=
    exists_levinKtNat_comp_le_of_computableInPolyTime hsim
  refine ⟨pSim, c, A, B, hA, hp1, fun s₂ O hno => ?_⟩
  have hgt : s₂ (sim O).length < levinKtNat (sim O) :=
    GapMKtP.mem_noSet_iff_lt_levinKtNat.mp hno
  exact ⟨hgt.trans_le (hlen_kt O), hgt.trans_le (hcomp_kt O)⟩

/-- **`gapMKtP_noSet_pullback` (Any Oracle Decoding in Poly-Time to `GapMKtP.noSet` Is `GapMKtP`-Hard)**:
    Given `ComputableInPolyTime sim encBits encBits`, there exist `A, B : ℕ` (`1 ≤ A`) such that
    for any thresholds `s₁, s₂ : ℕ → ℕ` and any Boolean oracle `O : List Bool`, if
    `sim O ∈ GapMKtP.noSet s₂` and `A * s₁ O.length + B ≤ s₂ (sim O).length`, then
    `O ∈ GapMKtP.noSet s₁` (and `O ∉ MKtPAt s₁`)! -/
theorem gapMKtP_noSet_pullback
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ∃ A B : ℕ, 1 ≤ A ∧
      ∀ (s₁ s₂ : ℕ → ℕ) (O : List Bool),
        sim O ∈ GapMKtP.noSet s₂ →
        A * s₁ O.length + B ≤ s₂ (sim O).length →
        O ∈ GapMKtP.noSet s₁ ∧ O ∉ MKtPAt s₁ := by
  obtain ⟨A, B, hA, hcomp_kt⟩ := exists_levinKtNat_comp_le_of_computableInPolyTime hsim
  refine ⟨A, B, hA, fun s₁ s₂ O hno hthresh => ?_⟩
  have hgt : s₂ (sim O).length < A * levinKtNat O + B :=
    (GapMKtP.mem_noSet_iff_lt_levinKtNat.mp hno).trans_le (hcomp_kt O)
  have hlt_mul : A * s₁ O.length < A * levinKtNat O := by omega
  have hlt_s1 : s₁ O.length < levinKtNat O :=
    Nat.lt_of_not_ge fun hge => not_lt_of_ge (Nat.mul_le_mul_left A hge) hlt_mul
  have hmem : O ∈ GapMKtP.noSet s₁ := GapMKtP.mem_noSet_iff_lt_levinKtNat.mpr hlt_s1
  have hnmem : O ∉ MKtPAt s₁ := by
    rw [mem_MKtPAt_iff_levinKtNat_le]; omega
  exact ⟨hmem, hnmem⟩

end GapMKtPPullback

/-! ### Part 3: Aaronson–Kuperberg State Synthesis (`PvPCore`) ↔ `Cslib.Kolmogorov.GapMKtP` -/

section AaronsonKuperbergKolmogorovBridge

open scoped Classical

/-- Canonical length-`Q` bitstring serialization of a Boolean oracle table `O : Fin Q → Bool`. -/
def oracleTableBits {Q : ℕ} (O : Fin Q → Bool) : List Bool :=
  List.ofFn O

@[simp]
theorem length_oracleTableBits {Q : ℕ} (O : Fin Q → Bool) :
    (oracleTableBits O).length = Q :=
  List.length_ofFn

theorem oracleTableBits_injective (Q : ℕ) : Function.Injective (@oracleTableBits Q) :=
  fun _ _ h => List.ofFn_injective h

/-- Counting bound on `Cslib.Kolmogorov`: along any injective `O_for : Fin N → (Fin Q → Bool)`,
    fewer than `2 ^ (k + 1)` indices have `plain (oracleTableBits (O_for i)) ≤ k` (and a fortiori
    fewer than `2 ^ (k + 1)` belong to `MKtPAt (fun _ => k)`), forcing at least
    `N + 1 - 2 ^ (k + 1)` oracle tables into `GapMKtP.noSet (fun _ => k)`! -/
theorem card_gapMKtP_noSet_of_injective_oracles {N Q : ℕ}
    (O_for : Fin N → (Fin Q → Bool)) (hinj : ∀ i j : Fin N, O_for i = O_for j → i = j)
    (k : ℕ) :
    (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ MKtPAt (fun _ => k))).card < 2 ^ (k + 1) ∧
    N + 1 ≤ (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k))).card + 2 ^ (k + 1) ∧
    N + 1 ≤ (Finset.univ.filter (fun i : Fin N =>
      k < plainNat (oracleTableBits (O_for i)))).card + 2 ^ (k + 1) := by
  classical
  have hinj_enc : Function.Injective (fun i : Fin N => oracleTableBits (O_for i)) :=
    fun i j h => hinj i j (oracleTableBits_injective Q h)
  have hplain_encard : {i : Fin N | plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞)}.encard <
      2 ^ (k + 1) :=
    universalTM.encard_setOf_ecomplexity_le_lt hinj_enc k
  have hplain_card : (Finset.univ.filter (fun i : Fin N =>
      plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞))).card < 2 ^ (k + 1) := by
    rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard] at hplain_encard
    exact_mod_cast hplain_encard
  have hmktp_sub : Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ MKtPAt (fun _ => k)) ⊆
      Finset.univ.filter (fun i : Fin N =>
        plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_MKtPAt_iff] at hi ⊢
    exact (plain_le_levinKt _).trans hi
  have hmktp_lt : (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ MKtPAt (fun _ => k))).card < 2 ^ (k + 1) :=
    lt_of_le_of_lt (Finset.card_le_card hmktp_sub) hplain_card
  have hpart_mktp : (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ MKtPAt (fun _ => k))).card +
      (Finset.univ.filter (fun i : Fin N =>
        oracleTableBits (O_for i) ∉ MKtPAt (fun _ => k))).card = N := by
    have h := Finset.card_filter_add_card_filter_not
      (fun i : Fin N => oracleTableBits (O_for i) ∈ MKtPAt (fun _ => k))
      (s := (Finset.univ : Finset (Fin N)))
    simpa [Fintype.card_fin] using h
  have hno_card_eq : (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k))).card =
      (Finset.univ.filter (fun i : Fin N =>
        oracleTableBits (O_for i) ∉ MKtPAt (fun _ => k))).card := by
    congr 1; ext i; simp [GapMKtP.noSet_eq_compl]
  have hpart_plain : (Finset.univ.filter (fun i : Fin N =>
      plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞))).card +
      (Finset.univ.filter (fun i : Fin N =>
        ¬ (plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞)))).card = N := by
    have h := Finset.card_filter_add_card_filter_not
      (fun i : Fin N => plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞))
      (s := (Finset.univ : Finset (Fin N)))
    simpa [Fintype.card_fin] using h
  have hplain_compl_card : (Finset.univ.filter (fun i : Fin N =>
      k < plainNat (oracleTableBits (O_for i)))).card =
      (Finset.univ.filter (fun i : Fin N =>
        ¬ (plain (oracleTableBits (O_for i)) ≤ (k : ℕ∞)))).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le,
      ← natCast_plainNat (oracleTableBits (O_for i)), ENat.natCast_lt_natCast]
  refine ⟨hmktp_lt, ?_, ?_⟩
  · linarith
  · linarith

/-- **`aaronson_kuperberg_states_force_gapMKtP_hard_oracles`**:
    Bridges `PvPCore.separated_states_require_distinct_oracles` directly into `Cslib.Kolmogorov`:
    for ANY `N` pairwise `(2 * ε)`-separated quantum states `ψ : Fin N → PvPCore.CState D R`
    synthesized within `ε` by `synthFromOracle : (Fin Q → Bool) → PvPCore.CState D R`:
    1. `N ≤ 2 ^ Q`,
    2. For every `k : ℕ`, at least `N + 1 - 2 ^ (k + 1)` of the synthesizing oracle tables
       `oracleTableBits (O_for i)` belong to `Cslib.Kolmogorov.GapMKtP.noSet (fun _ => k)`
       (and satisfy `k < plainNat (oracleTableBits (O_for i))`),
    3. Whenever `2 ^ (k + 1) ≤ N`, there exists `i : Fin N` with
       `oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k)`! -/
theorem aaronson_kuperberg_states_force_gapMKtP_hard_oracles {D Q N : ℕ}
    {R : Type} [PvPCore.CommRingOps R]
    (synthFromOracle : (Fin Q → Bool) → PvPCore.CState D R)
    (Close : R → PvPCore.CState D R → PvPCore.CState D R → Prop) (ε : R)
    (htri : ∀ u x y : PvPCore.CState D R,
      Close ε u x → Close ε u y → Close (PvPCore.CommRingOps.natCast 2 * ε) x y)
    (ψ : Fin N → PvPCore.CState D R)
    (hsep : ∀ i j : Fin N, i ≠ j → ¬ Close (PvPCore.CommRingOps.natCast 2 * ε) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, Close ε (synthFromOracle (O_for i)) (ψ i)) (k : ℕ) :
    N ≤ 2 ^ Q ∧
    N + 1 ≤ (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k))).card + 2 ^ (k + 1) ∧
    (2 ^ (k + 1) ≤ N → ∃ i : Fin N,
      oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k) ∧
      k < plainNat (oracleTableBits (O_for i))) := by
  classical
  obtain ⟨hinj, hNQ⟩ := PvPCore.separated_states_require_distinct_oracles
    synthFromOracle Close ε htri ψ hsep O_for happrox
  obtain ⟨_, hno_card, hplain_card⟩ := card_gapMKtP_noSet_of_injective_oracles O_for hinj k
  refine ⟨hNQ, hno_card, fun hkN => ?_⟩
  have hpos : 0 < (Finset.univ.filter (fun i : Fin N =>
      k < plainNat (oracleTableBits (O_for i)))).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hplain_lt_kt : (k : ℕ∞) < levinKt (oracleTableBits (O_for i)) := by
    have h1 : (k : ℕ∞) < plain (oracleTableBits (O_for i)) := by
      rw [← natCast_plainNat]; exact_mod_cast hi
    exact h1.trans_le (plain_le_levinKt _)
  exact ⟨i, GapMKtP.mem_noSet_iff.mpr hplain_lt_kt, hi⟩

/-- **Phase-Invariant Projective Fidelity Specialization
    (`aaronson_kuperberg_fidelity_states_force_gapMKtP_hard_oracles`)**:
    For unit quantum states `ψ : Fin N → PvPCore.CState D R` over any `PvPCore.LinearOrderedCommRing R`
    (such as `PvPCore.DyadicQ`) with pairwise squared-overlap `< 1 - 4δ`, any unit-state oracle
    synthesizer achieving `PvPCore.HasFidelityAtLeast (1 - δ)` requires `GapMKtP`-hard oracles
    whenever `2 ^ (k + 1) ≤ N`. -/
theorem aaronson_kuperberg_fidelity_states_force_gapMKtP_hard_oracles {D Q N : ℕ}
    {R : Type} [PvPCore.LinearOrderedCommRing R]
    (synthFromOracle : (Fin Q → Bool) → PvPCore.CState D R) (δ : R)
    (hS_unit : ∀ O : Fin Q → Bool, PvPCore.cNormSq (synthFromOracle O) = 1)
    (ψ : Fin N → PvPCore.CState D R) (hψ_unit : ∀ i : Fin N, PvPCore.cNormSq (ψ i) = 1)
    (hsep : ∀ i j : Fin N, i ≠ j →
      ¬ PvPCore.HasFidelityAtLeast (1 - PvPCore.CommRingOps.natCast 4 * δ) (ψ i) (ψ j))
    (O_for : Fin N → (Fin Q → Bool))
    (happrox : ∀ i : Fin N, PvPCore.HasFidelityAtLeast (1 - δ) (synthFromOracle (O_for i)) (ψ i))
    (k : ℕ) :
    N ≤ 2 ^ Q ∧
    N + 1 ≤ (Finset.univ.filter (fun i : Fin N =>
      oracleTableBits (O_for i) ∈ GapMKtP.noSet (fun _ => k))).card + 2 ^ (k + 1) := by
  obtain ⟨hinj, hNQ⟩ := PvPCore.separated_states_require_distinct_oracles_fidelity
    synthFromOracle δ hS_unit ψ hψ_unit hsep O_for happrox
  exact ⟨hNQ, (card_gapMKtP_noSet_of_injective_oracles O_for hinj k).2.1⟩

/-- **End-to-End Classical-Seed-to-Quantum-State `Kt` Conservation Bridge
    (`aaronson_kuperberg_polytime_seed_gapMKtP_hard`)**:
    Suppose a polynomial-time classical seed expander `sim : List Bool → List Bool`
    (`ComputableInPolyTime sim encBits encBits`) generates the Boolean oracle truth tables
    `oracleTableBits (O_for i) = sim (seed i)` used by `synthFromOracle` to `ε`-approximate a
    pairwise `(2 * ε)`-separated quantum state family `ψ : Fin N → PvPCore.CState D R`.
    Then there exist constants `A, B : ℕ` (`1 ≤ A`, depending ONLY on `sim`) such that whenever
    `2 ^ (k + 1) ≤ N` and `A * s_seed + B ≤ k`, there exists `i : Fin N` whose classical seed
    `seed i` belongs to `GapMKtP.noSet (fun _ => s_seed)` (`s_seed < levinKtNat (seed i)`)! -/
theorem aaronson_kuperberg_polytime_seed_gapMKtP_hard {D Q N : ℕ}
    {R : Type} [PvPCore.CommRingOps R]
    {sim : List Bool → List Bool} (hsim : ComputableInPolyTime sim encBits encBits) :
    ∃ A B : ℕ, 1 ≤ A ∧
      ∀ (synthFromOracle : (Fin Q → Bool) → PvPCore.CState D R)
        (Close : R → PvPCore.CState D R → PvPCore.CState D R → Prop) (ε : R)
        (_ : ∀ u x y : PvPCore.CState D R,
          Close ε u x → Close ε u y → Close (PvPCore.CommRingOps.natCast 2 * ε) x y)
        (ψ : Fin N → PvPCore.CState D R)
        (_ : ∀ i j : Fin N, i ≠ j → ¬ Close (PvPCore.CommRingOps.natCast 2 * ε) (ψ i) (ψ j))
        (O_for : Fin N → (Fin Q → Bool))
        (_ : ∀ i : Fin N, Close ε (synthFromOracle (O_for i)) (ψ i))
        (seed : Fin N → List Bool)
        (_ : ∀ i : Fin N, oracleTableBits (O_for i) = sim (seed i))
        (k s_seed : ℕ),
        2 ^ (k + 1) ≤ N → A * s_seed + B ≤ k →
        ∃ i : Fin N, seed i ∈ GapMKtP.noSet (fun _ => s_seed) := by
  obtain ⟨A, B, hA, hpull⟩ := gapMKtP_noSet_pullback hsim
  refine ⟨A, B, hA,
    fun synthFromOracle Close ε htri ψ hsep O_for happrox seed hseed k s_seed hkN hthresh => ?_⟩
  obtain ⟨_, _, hex⟩ := aaronson_kuperberg_states_force_gapMKtP_hard_oracles
    synthFromOracle Close ε htri ψ hsep O_for happrox k
  obtain ⟨i, hi_no, _⟩ := hex hkN
  rw [hseed i] at hi_no
  exact ⟨i, (hpull (fun _ => s_seed) (fun _ => k) (seed i) hi_no hthresh).1⟩

end AaronsonKuperbergKolmogorovBridge

/-! ### Part 4: Mathlib `Matrix` (`DyadicQ`) Bridge for `PvPCore.dyadic_plus_vs_bell_efiPair` -/

section DyadicEFIMatrixBridge

open scoped Matrix

private theorem finSum_eq_univ_sum_dyadicQ :
    ∀ {n : ℕ} (f : Fin n → PvPCore.DyadicQ),
      PvPCore.finSum f = ∑ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
      rw [PvPCore.finSum, Fin.sum_univ_castSucc,
          finSum_eq_univ_sum_dyadicQ (fun i : Fin n => f i.castSucc)]

/-- Exact trace homomorphism between `PvPCore.matTrace` and Mathlib `Matrix.trace` over `DyadicQ`. -/
theorem pvp_matTrace_eq_matrix_trace {n : ℕ} (A : PvPCore.Mat n n PvPCore.DyadicQ) :
    PvPCore.matTrace A = (Matrix.of A).trace := by
  unfold PvPCore.matTrace Matrix.trace Matrix.diag
  simpa using finSum_eq_univ_sum_dyadicQ (fun i : Fin n => A i i)

/-- Exact multiplication homomorphism between `PvPCore.matMul` and Mathlib `Matrix` product over `DyadicQ`. -/
theorem pvp_matMul_eq_matrix_mul {m k n : ℕ}
    (A : PvPCore.Mat m k PvPCore.DyadicQ) (B : PvPCore.Mat k n PvPCore.DyadicQ) :
    Matrix.of (PvPCore.matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, PvPCore.matMul]
  exact finSum_eq_univ_sum_dyadicQ (fun l : Fin k => A i l * B l j)

/-- Exact Mathlib `Matrix` density-operator certification of `PvPCore.dyadic_plus_vs_bell_efiPair`:
    unit traces (`1`), purities (`1` vs `1/2`), squared Frobenius separation (`1/2`), and identical
    computational-basis (`Z`-diagonal) expectation for every diagonal observable `Matrix.diagonal d`. -/
theorem dyadic_efi_marginals_matrix_bridge :
    let ρPlus : Matrix (Fin 2) (Fin 2) PvPCore.DyadicQ := Matrix.of PvPCore.rhoPlus0
    let ρBell : Matrix (Fin 2) (Fin 2) PvPCore.DyadicQ := Matrix.of PvPCore.rhoBell1
    let halfQ : PvPCore.DyadicQ := PvPCore.DyadicQ.mk PvPCore.Dyadic.half
    ρPlus.trace = 1 ∧
    ρBell.trace = 1 ∧
    (ρPlus * ρPlus).trace = 1 ∧
    (ρBell * ρBell).trace = halfQ ∧
    (∑ i : Fin 2, ∑ j : Fin 2, (ρPlus i j - ρBell i j) * (ρPlus i j - ρBell i j)) = halfQ ∧
    (∀ d : Fin 2 → PvPCore.DyadicQ,
      (Matrix.diagonal d * ρPlus).trace = (Matrix.diagonal d * ρBell).trace) := by
  dsimp only
  have htr_plus : (Matrix.of PvPCore.rhoPlus0).trace = 1 := by
    rw [← pvp_matTrace_eq_matrix_trace]
    unfold PvPCore.rhoPlus0
    rw [PvPCore.matTrace_reducedSysState]
    exact PvPCore.dyadic_efi_marginals_and_purity.2.2.1
  have htr_bell : (Matrix.of PvPCore.rhoBell1).trace = 1 := by
    rw [← pvp_matTrace_eq_matrix_trace]
    unfold PvPCore.rhoBell1
    rw [PvPCore.matTrace_reducedSysState]
    exact PvPCore.dyadic_efi_marginals_and_purity.2.1
  have hpur_plus : (Matrix.of PvPCore.rhoPlus0 * Matrix.of PvPCore.rhoPlus0).trace = 1 := by
    rw [← pvp_matMul_eq_matrix_mul, ← pvp_matTrace_eq_matrix_trace]
    decide
  have hpur_bell : (Matrix.of PvPCore.rhoBell1 * Matrix.of PvPCore.rhoBell1).trace =
      PvPCore.DyadicQ.mk PvPCore.Dyadic.half := by
    rw [← pvp_matMul_eq_matrix_mul, ← pvp_matTrace_eq_matrix_trace]
    exact PvPCore.dyadic_efi_marginals_and_purity.2.2.2.2.2.2.1
  have hfrob : (∑ i : Fin 2, ∑ j : Fin 2,
      (Matrix.of PvPCore.rhoPlus0 i j - Matrix.of PvPCore.rhoBell1 i j) *
      (Matrix.of PvPCore.rhoPlus0 i j - Matrix.of PvPCore.rhoBell1 i j)) =
      PvPCore.DyadicQ.mk PvPCore.Dyadic.half := by
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        (PvPCore.rhoPlus0 i j - PvPCore.rhoBell1 i j) *
        (PvPCore.rhoPlus0 i j - PvPCore.rhoBell1 i j)) =
        PvPCore.frobNormSq (PvPCore.matSub PvPCore.rhoPlus0 PvPCore.rhoBell1) := by
      unfold PvPCore.frobNormSq PvPCore.matSub
      rw [finSum_eq_univ_sum_dyadicQ]
      exact Finset.sum_congr rfl fun i _ => (finSum_eq_univ_sum_dyadicQ _).symm
    simp only [Matrix.of_apply]
    rw [hsum]
    exact PvPCore.dyadic_efi_marginals_and_purity.2.2.2.2.2.2.2.2
  have hdiag_eq : ∀ d : Fin 2 → PvPCore.DyadicQ,
      (Matrix.diagonal d * Matrix.of PvPCore.rhoPlus0).trace =
      (Matrix.diagonal d * Matrix.of PvPCore.rhoBell1).trace := by
    intro d
    have hd_mat : Matrix.diagonal d = Matrix.of (PvPCore.diagObsMat d) := by
      ext i j; simp [Matrix.diagonal, PvPCore.diagObsMat]
    rw [hd_mat, ← pvp_matMul_eq_matrix_mul, ← pvp_matMul_eq_matrix_mul,
        ← pvp_matTrace_eq_matrix_trace, ← pvp_matTrace_eq_matrix_trace,
        PvPCore.matTrace_mul_diagObsMat, PvPCore.matTrace_mul_diagObsMat]
    have hdiag : ∀ i : Fin 2, PvPCore.rhoPlus0 i i = PvPCore.rhoBell1 i i := by
      intro i; revert i; decide
    exact PvPCore.finSum_congr (fun i => by rw [hdiag i])
  exact ⟨htr_plus, htr_bell, hpur_plus, hpur_bell, hfrob, hdiag_eq⟩

end DyadicEFIMatrixBridge

end PvPBridge
