/-
  PvPCore/MetaCAPP.lean
  Reusable meta-complexity, Circuit Approximate Probability Problem (`CAPP`) vs. `PromiseGap`
  oracle algebra, exact complex/real 2-design midpoint variance cliff (`r = 1` cut `< 2` vs.
  `r ≥ 2` cuts `Θ(D^{r-1})`), and gate-by-gate LFKN hybrid soundness vs. off-promise blindness.

  1. `CAPP` vs. `PromiseGap` Algebra (`LinearOrderedCommRing R`, 100% Choice-free via `absLe`):
     `capp_derandomizes_bpp`, `capp_search_to_decision_step`, `capp_search_to_decision_chain`,
     `capp_conditional_step_cross_bound`, and `capp_prefix_conditional_sampling`.
  2. Exact Projective & Spherical 2-Designs and the Midpoint Cut Variance Cliff:
     `ComplexProj2Design` (`I⊗I + SWAP`) and `RealSpherical2Design` (`I⊗I + SWAP + |Bell⟩⟨Bell|`),
     witnessed over `DyadicQ` by `pauli_plus_hadamard_1q_is_exact_2design` (`M=6, D=2, c₁=3, c₂=1`)
     and `dyadic_octagon_1q_is_exact_real_2design` (`M=8, D=2, c₁=4, c₂=1`); `midpoint_1cut_unbiased`,
     `midpoint_1cut_second_moment_exact`, `midpoint_1cut_second_moment_lt_two` (`< 2M` for all `D`),
     `midpoint_1cut_real_second_moment_exact`, `multi_cut_2_second_moment_exact`,
     `multi_cut_variance_exponential_blowup` (`E[|X₂|²] > D/4` even at `μ = 0`), and
     `multi_cut_r_moment_closed_form` (`Θ(D^{r-1}) = Θ(D^{k-2})`).
  3. Gate-by-Gate LFKN Hybrid Verification vs. Off-Promise Midpoint Blindness:
     `hybrid_gate_verification_soundness`, `capp_hybrid_rejects_cheating_prover`, and
     `promise_gap_blind_at_midpoint` (explicit `D = 4` Hadamard echo `(H⊗H)² = I₄` vs.
     `(H⊗H)(Z₀⊗I₂)(H⊗H) = X₀⊗I₂` sharing midpoint `|++⟩` inside `(1/3, 2/3)`).
-/

import PvPCore.ExactSpaceCollapse
import PvPCore.Crystallographic
import PvPCore.PositivMonotone
import PvPCore.WAYCatalytic

namespace PvPCore

/-! ### Part 0: Constructive Ordered-Ring & Symmetric-Deviation (`absLe`) Calculus -/

section OrderedRingCalculus

open CommRingOps LinearOrderedCommRing
variable {R : Type} [LinearOrderedCommRing R]

theorem not_lt_of_le_ord {a b : R} (hab : le a b) : ¬ b < a :=
  fun hba => lt_irrefl b (lt_of_lt_of_le hba hab)

theorem not_le_of_lt_ord {a b : R} (hab : a < b) : ¬ le b a :=
  fun hba => not_lt_of_le_ord hba hab

theorem sub_le_sub_right_ord {a b : R} (h : le a b) (c : R) : le (a - c) (b - c) := by
  rw [le_iff_sub_nonneg] at h ⊢; rwa [show (b - c) - (a - c) = b - a by poly_ring_r]

theorem mul_le_mul_of_nonneg_left_ord {c a b : R} (hc : le 0 c) (hab : le a b) :
    le (c * a) (c * b) := by
  rw [le_iff_sub_nonneg] at hab ⊢; rw [← mul_sub]; exact mul_nonneg hc hab

theorem mul_lt_mul_of_pos_left_ord {c a b : R} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  rw [← sub_pos_iff, ← mul_sub]; exact mul_pos hc ((sub_pos_iff b a).mpr hab)

theorem lt_of_mul_lt_mul_left_pos {c a b : R} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd (mul_lt_mul_of_pos_left_ord hc hgt) (lt_asymm h)

theorem le_of_mul_le_mul_left_pos {c a b : R} (hc : 0 < c) (h : le (c * a) (c * b)) : le a b := by
  rcases h with hlt | heq
  · exact Or.inl (lt_of_mul_lt_mul_left_pos hc hlt)
  · have hsub : c * (b - a) = 0 := by rw [mul_sub, heq, sub_self]
    exact Or.inr ((mul_eq_zero hsub).elim
      (fun hc0 => absurd hc0 (ne_of_lt hc).symm)
      (fun hba => ((sub_eq_zero_iff b a).mp hba).symm))

/-- Constructive (Choice-free) symmetric error bound `|x| ≤ b`, defined as `-b ≤ x ∧ x ≤ b`. -/
def absLe (x b : R) : Prop := le (-b) x ∧ le x b

theorem absLe_refl_zero : absLe (0 : R) 0 := ⟨by rw [neg_zero]; exact le_refl 0, le_refl 0⟩

theorem nonneg_of_absLe {x b : R} (h : absLe x b) : le 0 b := by
  have hsum := (le_iff_sub_nonneg _ _).mp (add_le_add_ord h.1 h.2)
  rw [show (x + b) - (-b + x) = natCast 2 * b by poly_ring_r] at hsum
  have hz : le (natCast 2 * (0 : R)) (natCast 2 * b) := by rwa [mul_zero]
  exact le_of_mul_le_mul_left_pos (natCast_pos (by decide)) hz

theorem absLe_neg {x b : R} (h : absLe x b) : absLe (-x) b :=
  ⟨(le_iff_sub_nonneg _ _).mpr (by rw [show -x - -b = b - x by poly_ring_r]; exact sub_nonneg_of_le h.2),
   (le_iff_sub_nonneg _ _).mpr (by rw [show b - -x = x - -b by poly_ring_r]; exact sub_nonneg_of_le h.1)⟩

theorem absLe_sub_comm (x y b : R) : absLe (x - y) b ↔ absLe (y - x) b :=
  ⟨fun h => by have hn := absLe_neg h; rwa [neg_sub] at hn,
   fun h => by have hn := absLe_neg h; rwa [neg_sub] at hn⟩

theorem absLe_mono {x a b : R} (hx : absLe x a) (hab : le a b) : absLe x b := by
  refine ⟨le_trans ?_ hx.1, le_trans hx.2 hab⟩
  rw [le_iff_sub_nonneg, show -a - -b = b - a by poly_ring_r]; exact sub_nonneg_of_le hab

theorem absLe_add {x y a b : R} (hx : absLe x a) (hy : absLe y b) : absLe (x + y) (a + b) :=
  ⟨by rw [neg_add_distrib]; exact add_le_add_ord hx.1 hy.1, add_le_add_ord hx.2 hy.2⟩

theorem absLe_sub {x y a b : R} (hx : absLe x a) (hy : absLe y b) : absLe (x - y) (a + b) := by
  rw [sub_eq_add_neg]; exact absLe_add hx (absLe_neg hy)

theorem absLe_mul_nonneg_left {c x b : R} (hc : le 0 c) (hx : absLe x b) :
    absLe (c * x) (c * b) :=
  ⟨by have h := mul_le_mul_of_nonneg_left_ord hc hx.1; rwa [mul_neg] at h,
   mul_le_mul_of_nonneg_left_ord hc hx.2⟩

theorem absLe_mul_nonneg_right {x b c : R} (hx : absLe x b) (hc : le 0 c) :
    absLe (x * c) (b * c) := by
  rw [mul_comm x c, mul_comm b c]; exact absLe_mul_nonneg_left hc hx

theorem sq_le_sq_of_absLe {x b : R} (hx : absLe x b) : le (x * x) (b * b) := by
  rw [le_iff_sub_nonneg, show b * b - x * x = (b - x) * (x - -b) by poly_ring_r]
  exact mul_nonneg (sub_nonneg_of_le hx.2) (sub_nonneg_of_le hx.1)

end OrderedRingCalculus

/-! ### Part 1: Abstract `CAPP` vs. `PromiseGap` Reduction Algebra -/

section CAPPAlgebra

open CommRingOps LinearOrderedCommRing
variable {R : Type} [LinearOrderedCommRing R]

/-- Standard BPP/BQP promise region `p ∈ [0, 1/3] ∪ [2/3, 1]` (`3p ≤ 1 ∨ 2 ≤ 3p`). -/
def InPromiseGap (p : R) : Prop := le (natCast 3 * p) 1 ∨ le (natCast 2) (natCast 3 * p)

/-- The off-promise dead zone `p ∈ (1/3, 2/3)` (`1 < 3p < 2`). -/
def OffPromiseZone (p : R) : Prop := 1 < natCast 3 * p ∧ natCast 3 * p < natCast 2

theorem offPromise_not_inPromiseGap {p : R} (hoff : OffPromiseZone p) : ¬ InPromiseGap p :=
  fun hin => hin.elim (fun hlo => not_lt_of_le_ord hlo hoff.1)
    (fun hhi => not_lt_of_le_ord hhi hoff.2)

/-- **`CAPPOracle`**: approximates `μ(C)` within additive error `ε` on **every** circuit `C`. -/
structure CAPPOracle (Circuit : Type) {R : Type} [LinearOrderedCommRing R]
    (μ : Circuit → R) (ε : R) where
  estimate : Circuit → R
  accurate_all : ∀ C : Circuit, absLe (estimate C - μ C) ε

/-- **`PromiseGapOracle`**: accurate within `ε` **only** when `InPromiseGap (μ C)` holds. -/
structure PromiseGapOracle (Circuit : Type) {R : Type} [LinearOrderedCommRing R]
    (μ : Circuit → R) (ε : R) where
  estimate : Circuit → R
  accurate_on_promise : ∀ C : Circuit, InPromiseGap (μ C) → absLe (estimate C - μ C) ε

def CAPPOracle.toPromiseGapOracle {Circuit : Type} {μ : Circuit → R} {ε : R}
    (O : CAPPOracle Circuit μ ε) : PromiseGapOracle Circuit μ ε :=
  ⟨O.estimate, fun C _ => O.accurate_all C⟩

/-- General 1-call promise-gap derandomization across `[0, α] ∪ [β, 1]` when `2 * ε < β - α`. -/
theorem capp_derandomizes_promise_gap {Circuit : Type} {μ : Circuit → R} {ε α β : R}
    (O : CAPPOracle Circuit μ ε) (hgap : natCast 2 * ε < β - α) (C : Circuit) :
    (le β (μ C) → α + β < natCast 2 * O.estimate C) ∧
      (le (μ C) α → natCast 2 * O.estimate C < α + β) := by
  have hacc := O.accurate_all C
  refine ⟨fun hyes => ?_, fun hno => ?_⟩
  · have hlo : le (β - ε) (O.estimate C) := by
      refine le_trans (sub_le_sub_right_ord hyes ε) ((le_iff_sub_nonneg _ _).mpr ?_)
      rw [show O.estimate C - (μ C - ε) = (O.estimate C - μ C) - -ε by poly_ring_r]
      exact sub_nonneg_of_le hacc.1
    have hst : α + β < natCast 2 * (β - ε) := by
      rw [← sub_pos_iff, show natCast 2 * (β - ε) - (α + β) = (β - α) - natCast 2 * ε by poly_ring_r]
      exact (sub_pos_iff _ _).mpr hgap
    exact lt_of_lt_of_le hst (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hlo)
  · have hhi : le (O.estimate C) (α + ε) := by
      refine le_trans ((le_iff_sub_nonneg _ _).mpr ?_) (add_le_add_ord hno (le_refl ε))
      rw [show (μ C + ε) - O.estimate C = ε - (O.estimate C - μ C) by poly_ring_r]
      exact sub_nonneg_of_le hacc.2
    have hst : natCast 2 * (α + ε) < α + β := by
      rw [← sub_pos_iff, show (α + β) - natCast 2 * (α + ε) = (β - α) - natCast 2 * ε by poly_ring_r]
      exact (sub_pos_iff _ _).mpr hgap
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 2) hhi) hst

/-- **`capp_derandomizes_bpp`**:
    Given a `CAPPOracle` with `ε < 1/6` (`6 * ε < 1`), **1** call decides any `[0, 1/3] ∪ [2/3, 1]`
    promise problem: `1 < 2 * E(C)` on YES, `2 * E(C) < 1` on NO, and `L C = true ↔ 1 ≤ 2 * E(C)`. -/
theorem capp_derandomizes_bpp {Circuit : Type} {μ : Circuit → R} {ε : R}
    (O : CAPPOracle Circuit μ ε) (hε : natCast 6 * ε < 1) :
    (∀ C : Circuit, le (natCast 2) (natCast 3 * μ C) → 1 < natCast 2 * O.estimate C) ∧
      (∀ C : Circuit, le (natCast 3 * μ C) 1 → natCast 2 * O.estimate C < 1) ∧
      (∀ (L : Circuit → Bool) (C : Circuit),
        (L C = true → le (natCast 2) (natCast 3 * μ C)) →
        (L C = false → le (natCast 3 * μ C) 1) →
        (L C = true ↔ le 1 (natCast 2 * O.estimate C))) := by
  let O3 : CAPPOracle Circuit (fun C => natCast 3 * μ C) (natCast 3 * ε) :=
    ⟨fun C => natCast 3 * O.estimate C, fun C => by
      rw [← mul_sub]; exact absLe_mul_nonneg_left (natCast_nonneg 3) (O.accurate_all C)⟩
  have hgap3 : natCast 2 * (natCast 3 * ε) < natCast 2 - (1 : R) := by
    rwa [show natCast 2 * (natCast 3 * ε) = natCast 6 * ε by poly_ring_r,
         show (natCast 2 : R) - 1 = 1 by poly_ring_r]
  have h3pos : (0 : R) < natCast 3 := natCast_pos (by decide)
  have hyes_fn : ∀ C, le (natCast 2) (natCast 3 * μ C) → 1 < natCast 2 * O.estimate C := fun C hy => by
    apply lt_of_mul_lt_mul_left_pos h3pos
    rw [show natCast 3 * (1 : R) = 1 + natCast 2 by poly_ring_r,
        show natCast 3 * (natCast 2 * O.estimate C) = natCast 2 * O3.estimate C by dsimp [O3]; poly_ring_r]
    exact (capp_derandomizes_promise_gap O3 hgap3 C).1 hy
  have hno_fn : ∀ C, le (natCast 3 * μ C) 1 → natCast 2 * O.estimate C < 1 := fun C hn => by
    apply lt_of_mul_lt_mul_left_pos h3pos
    rw [show natCast 3 * (1 : R) = 1 + natCast 2 by poly_ring_r,
        show natCast 3 * (natCast 2 * O.estimate C) = natCast 2 * O3.estimate C by dsimp [O3]; poly_ring_r]
    exact (capp_derandomizes_promise_gap O3 hgap3 C).2 hn
  refine ⟨hyes_fn, hno_fn, fun L C hyL hnL => ?_⟩
  cases hL : L C with
  | true => exact ⟨fun _ => Or.inl (hyes_fn C (hyL hL)), fun _ => rfl⟩
  | false => exact ⟨Bool.noConfusion, fun hge => absurd hge (not_le_of_lt_ord (hno_fn C (hnL hL)))⟩

/-- **`capp_search_to_decision_step` (Tight `1 * ε` Greedy Prefix Step)**:
    When `μ(C_0) + μ(C_1) = 2 * μ(C_cur)`, picking the branch with the larger `CAPP` estimate
    guarantees `μ(C_chosen) ≥ μ(C_cur) - ε`. -/
theorem capp_search_to_decision_step {Circuit : Type} {μ : Circuit → R} {ε : R}
    (O : CAPPOracle Circuit μ ε) (C_cur C_0 C_1 : Circuit)
    (hmarg : μ C_0 + μ C_1 = natCast 2 * μ C_cur) :
    (le (O.estimate C_1) (O.estimate C_0) → le (μ C_cur - ε) (μ C_0)) ∧
      (le (O.estimate C_0) (O.estimate C_1) → le (μ C_cur - ε) (μ C_1)) := by
  have hbr : ∀ A B : Circuit, μ A + μ B = natCast 2 * μ C_cur →
      le (O.estimate B) (O.estimate A) → le (μ C_cur - ε) (μ A) := fun A B hsum hcmp => by
    apply le_of_mul_le_mul_left_pos (natCast_pos (n := 2) (by decide))
    rw [le_iff_sub_nonneg, show natCast 2 * μ A - natCast 2 * (μ C_cur - ε) =
        (μ A + μ B - natCast 2 * μ C_cur) + ((ε - (O.estimate A - μ A)) +
          ((O.estimate B - μ B) - -ε) + (O.estimate A - O.estimate B)) by poly_ring_r,
        hsum, sub_self, zero_add]
    exact add_nonneg (add_nonneg (sub_nonneg_of_le (O.accurate_all A).2)
      (sub_nonneg_of_le (O.accurate_all B).1)) (sub_nonneg_of_le hcmp)
  exact ⟨hbr C_0 C_1 hmarg, hbr C_1 C_0 (by rw [add_comm]; exact hmarg)⟩

/-- `K`-bit search-to-decision chain: `p_{k+1} ≥ p_k - ε` yields `p_K ≥ p_0 - K * ε`, forcing
    `p_K = 1` at any deterministic leaf (`p_K ∈ {0, 1}`) once `K * ε < p_0`. -/
theorem capp_search_to_decision_chain (p : Nat → R) (ε : R)
    (hstep : ∀ k : Nat, le (p k - ε) (p (k + 1))) (K : Nat) :
    le (p 0 - natCast K * ε) (p K) ∧ ((p K = 0 ∨ p K = 1) → natCast K * ε < p 0 → p K = 1) := by
  have hchain : le (p 0 - natCast K * ε) (p K) := by
    induction K with
    | zero => rw [natCast_zero, zero_mul, sub_zero]; exact le_refl _
    | succ k ih =>
        have h1 := sub_le_sub_right_ord ih ε
        rw [show (p 0 - natCast k * ε) - ε = p 0 - natCast (k + 1) * ε by
          rw [natCast_succ]; poly_ring_r] at h1
        exact le_trans h1 (hstep k)
  refine ⟨hchain, fun hleaf hlt => ?_⟩
  have hpos : 0 < p K := lt_of_lt_of_le ((sub_pos_iff _ _).mpr hlt) hchain
  exact hleaf.elim (fun hz => absurd (hz ▸ hpos) (lt_irrefl 0)) id

/-- Cross-multiplied conditional ratio bound: `|e_next * p_cur - p_next * e_cur| ≤ 2 * ε * p_cur`. -/
theorem capp_conditional_step_cross_bound {Circuit : Type} {μ : Circuit → R} {ε : R}
    (O : CAPPOracle Circuit μ ε) (C_cur C_next : Circuit)
    (hp_nn : le 0 (μ C_next)) (hp_le : le (μ C_next) (μ C_cur)) :
    absLe (O.estimate C_next * μ C_cur - μ C_next * O.estimate C_cur)
      (natCast 2 * ε * μ C_cur) := by
  have h1 := absLe_mul_nonneg_right (O.accurate_all C_next) (le_trans hp_nn hp_le)
  have h2 : absLe (μ C_next * (O.estimate C_cur - μ C_cur)) (ε * μ C_cur) := by
    refine absLe_mono (absLe_mul_nonneg_left hp_nn (O.accurate_all C_cur)) ?_
    rw [mul_comm ε (μ C_cur)]
    exact mul_le_mul_of_nonneg_right_ord hp_le (nonneg_of_absLe (O.accurate_all C_cur))
  have hsub := absLe_sub h1 h2
  rwa [show (O.estimate C_next - μ C_next) * μ C_cur - μ C_next * (O.estimate C_cur - μ C_cur) =
         O.estimate C_next * μ C_cur - μ C_next * O.estimate C_cur by poly_ring_r,
       show ε * μ C_cur + ε * μ C_cur = natCast 2 * ε * μ C_cur by poly_ring_r] at hsub

def finProd {R : Type} [One R] [Mul R] : {K : Nat} → (Fin K → R) → R
  | 0, _ => 1
  | K + 1, f => finProd (fun i : Fin K => f i.castSucc) * f (Fin.last K)

theorem finProd_in_unit_interval :
    ∀ {K : Nat} (q : Fin K → R),
      (∀ k : Fin K, le 0 (q k)) → (∀ k : Fin K, le (q k) 1) → le 0 (finProd q) ∧ le (finProd q) 1
  | 0, _, _, _ => ⟨Or.inl zero_lt_one, le_refl 1⟩
  | K + 1, q, h0, h1 => by
      obtain ⟨ih0, ih1⟩ := finProd_in_unit_interval (fun i : Fin K => q i.castSucc)
        (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
      have hm := mul_le_mul_of_nonneg_left_ord ih0 (h1 (Fin.last K))
      rw [mul_one] at hm; exact ⟨mul_nonneg ih0 (h0 (Fin.last K)), le_trans hm ih1⟩

/-- **`capp_prefix_conditional_sampling` (Telescoping Prefix Conditional Product Error)**:
    If `q k, qHat k ∈ [0, 1]` satisfy `|qHat k - q k| ≤ η` for all `k < K`, then
    `|∏_{k < K} qHat k - ∏_{k < K} q k| ≤ K * η`. -/
theorem capp_prefix_conditional_sampling :
    ∀ {K : Nat} (q qHat : Fin K → R) (η : R),
      le 0 η → (∀ k : Fin K, le 0 (q k)) → (∀ k : Fin K, le (q k) 1) →
      (∀ k : Fin K, le 0 (qHat k)) → (∀ k : Fin K, le (qHat k) 1) →
      (∀ k : Fin K, absLe (qHat k - q k) η) → absLe (finProd qHat - finProd q) (natCast K * η)
  | 0, _, _, _, _, _, _, _, _, _ => by
      simp only [finProd, sub_self, natCast_zero, zero_mul]; exact absLe_refl_zero
  | K + 1, q, qHat, η, hη, hq0, hq1, hqh0, hqh1, herr => by
      let qPre : Fin K → R := fun i => q i.castSucc
      let qHatPre : Fin K → R := fun i => qHat i.castSucc
      have ih := capp_prefix_conditional_sampling qPre qHatPre η hη
        (fun i => hq0 i.castSucc) (fun i => hq1 i.castSucc)
        (fun i => hqh0 i.castSucc) (fun i => hqh1 i.castSucc) (fun i => herr i.castSucc)
      obtain ⟨hp0, hp1⟩ := finProd_in_unit_interval qHatPre
        (fun i => hqh0 i.castSucc) (fun i => hqh1 i.castSucc)
      have ht1 : absLe ((finProd qHatPre - finProd qPre) * q (Fin.last K)) (natCast K * η) := by
        refine absLe_mono (absLe_mul_nonneg_right ih (hq0 (Fin.last K))) ?_
        have hm := mul_le_mul_of_nonneg_left_ord (mul_nonneg (natCast_nonneg K) hη) (hq1 (Fin.last K))
        rwa [mul_one] at hm
      have ht2 : absLe (finProd qHatPre * (qHat (Fin.last K) - q (Fin.last K))) η := by
        refine absLe_mono (absLe_mul_nonneg_left hp0 (herr (Fin.last K))) ?_
        have hm := mul_le_mul_of_nonneg_right_ord hp1 hη; rwa [one_mul] at hm
      have hsum := absLe_add ht1 ht2; simp only [finProd]
      rwa [show (finProd qHatPre - finProd qPre) * q (Fin.last K) +
             finProd qHatPre * (qHat (Fin.last K) - q (Fin.last K)) =
             finProd qHatPre * qHat (Fin.last K) - finProd qPre * q (Fin.last K) by poly_ring_r,
           show natCast K * η + η = natCast (K + 1) * η by rw [natCast_succ]; poly_ring_r] at hsum

end CAPPAlgebra

/-! ### Part 2: Exact Projective & Spherical 2-Designs and the Midpoint Variance Cliff -/

/-- Exact Gaussian / complex extension `R[i]` represented as pairs `(re, im)` over `R`. -/
structure ComplexPair (R : Type) where
  re : R
  im : R
  deriving Repr

namespace ComplexPair

@[ext] theorem ext {R : Type} {z w : ComplexPair R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; cases hre; cases him; rfl

instance {R : Type} [DecidableEq R] : DecidableEq (ComplexPair R) := fun z w =>
  if hr : z.re = w.re then
    if hi : z.im = w.im then isTrue (ext hr hi) else isFalse (fun e => hi (congrArg im e))
  else isFalse (fun e => hr (congrArg re e))

section Ring
open CommRingOps
variable {R : Type} [CommRingOps R]

instance : Zero (ComplexPair R) := ⟨⟨0, 0⟩⟩
instance : One (ComplexPair R) := ⟨⟨1, 0⟩⟩
instance : Add (ComplexPair R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (ComplexPair R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (ComplexPair R) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul (ComplexPair R) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

@[simp] theorem zero_re : (0 : ComplexPair R).re = 0 := rfl
@[simp] theorem zero_im : (0 : ComplexPair R).im = 0 := rfl
@[simp] theorem one_re : (1 : ComplexPair R).re = 1 := rfl
@[simp] theorem one_im : (1 : ComplexPair R).im = 0 := rfl
@[simp] theorem add_re (z w : ComplexPair R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : ComplexPair R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : ComplexPair R) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : ComplexPair R) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : ComplexPair R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : ComplexPair R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : ComplexPair R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : ComplexPair R) : (z * w).im = z.re * w.im + z.im * w.re := rfl

instance : CommRingOps (ComplexPair R) where
  add_comm _ _ := by ext_ring
  add_assoc _ _ _ := by ext_ring
  zero_add _ := by ext_ring
  add_neg _ := by ext_ring
  sub_eq_add_neg _ _ := by ext_ring
  mul_comm _ _ := by ext_ring
  mul_assoc _ _ _ := by ext_ring
  one_mul _ := by ext_ring
  left_distrib _ _ _ := by ext_ring

def conj (z : ComplexPair R) : ComplexPair R := ⟨z.re, -z.im⟩
def normSq (z : ComplexPair R) : R := z.re * z.re + z.im * z.im
def ofReal (r : R) : ComplexPair R := ⟨r, 0⟩

@[simp] theorem conj_re (z : ComplexPair R) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : ComplexPair R) : (conj z).im = -z.im := rfl
@[simp] theorem ofReal_re (r : R) : (ofReal r).re = r := rfl
@[simp] theorem ofReal_im (r : R) : (ofReal r).im = 0 := rfl

theorem ofReal_injective {a b : R} (h : ofReal a = ofReal b) : a = b := congrArg ComplexPair.re h
theorem ofReal_zero : ofReal (0 : R) = 0 := rfl
theorem ofReal_one : ofReal (1 : R) = 1 := rfl
theorem ofReal_add (a b : R) : ofReal (a + b) = ofReal a + ofReal b := by ext <;> simp <;> poly_ring_r
theorem ofReal_sub (a b : R) : ofReal (a - b) = ofReal a - ofReal b := by ext <;> simp <;> poly_ring_r
theorem ofReal_mul (a b : R) : ofReal (a * b) = ofReal a * ofReal b := by ext <;> simp <;> poly_ring_r

theorem ofReal_finSum : ∀ {n : Nat} (f : Fin n → R), ofReal (finSum f) = finSum (fun i => ofReal (f i))
  | 0, _ => rfl
  | _ + 1, _ => by simp only [finSum]; rw [ofReal_add, ofReal_finSum]

theorem conj_zero : conj (0 : ComplexPair R) = 0 := by ext <;> simp <;> poly_ring_r
theorem conj_one : conj (1 : ComplexPair R) = 1 := by ext <;> simp <;> poly_ring_r
theorem conj_conj (z : ComplexPair R) : conj (conj z) = z := by ext <;> simp <;> poly_ring_r
theorem conj_ofReal (r : R) : conj (ofReal r) = ofReal r := by ext <;> simp <;> poly_ring_r
theorem conj_add (z w : ComplexPair R) : conj (z + w) = conj z + conj w := by ext <;> simp <;> poly_ring_r
theorem conj_sub (z w : ComplexPair R) : conj (z - w) = conj z - conj w := by ext <;> simp <;> poly_ring_r
theorem conj_mul (z w : ComplexPair R) : conj (z * w) = conj z * conj w := by ext <;> simp <;> poly_ring_r

theorem conj_finSum : ∀ {n : Nat} (f : Fin n → ComplexPair R), conj (finSum f) = finSum (fun i => conj (f i))
  | 0, _ => by ext <;> simp [finSum] <;> poly_ring_r
  | _ + 1, f => by simp only [finSum]; rw [conj_add, conj_finSum]

theorem re_finSum : ∀ {n : Nat} (f : Fin n → ComplexPair R),
    (finSum f).re = finSum (fun i : Fin n => (f i).re)
  | 0, _ => rfl
  | _ + 1, _ => by simp only [finSum, add_re, re_finSum]

theorem mul_conj (z : ComplexPair R) : z * conj z = ofReal (normSq z) := by ext <;> simp [normSq] <;> poly_ring_r
theorem conj_mul_self (z : ComplexPair R) : conj z * z = ofReal (normSq z) := by rw [mul_comm, mul_conj]
theorem normSq_mul (z w : ComplexPair R) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]; poly_ring_r
theorem normSq_ofReal (r : R) : normSq (ofReal r) = r * r := by simp only [normSq, ofReal_re, ofReal_im]; poly_ring_r

end Ring
end ComplexPair

/-! #### Hermitian Inner Products, Unitary Matrices, & Polymorphic Quartic Contractions -/

section InnerAndContractions

open CommRingOps ComplexPair

/-- Imaginary unit `i = (0, 1) ∈ ComplexPair R`. -/
def cImag {R : Type} [CommRingOps R] : ComplexPair R := ⟨0, 1⟩

/-- Complex sign `(-1)^b ∈ ComplexPair R`. -/
def cSign {R : Type} [CommRingOps R] (b : Bool) : ComplexPair R := if b then -1 else 1

/-- Complex Frobenius norm squared `‖A‖_F² = ∑_{i, j} |A_{i,j}|²`. -/
def cFrobNormSq {m n : Nat} {R : Type} [CommRingOps R] (A : Mat m n (ComplexPair R)) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin n => ComplexPair.normSq (A i j)))

def cInner {R : Type} [CommRingOps R] {D : Nat} (u v : Fin D → ComplexPair R) : ComplexPair R :=
  finSum (fun i => conj (u i) * v i)
def cNormSq {R : Type} [CommRingOps R] {D : Nat} (u : Fin D → ComplexPair R) : R :=
  finSum (fun i => normSq (u i))
def cMatVec {R : Type} [CommRingOps R] {D : Nat}
    (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) : Fin D → ComplexPair R :=
  fun i => finSum (fun j => U i j * v j)
def cAdjoint {R : Type} [CommRingOps R] {m n : Nat}
    (U : Mat m n (ComplexPair R)) : Mat n m (ComplexPair R) := fun i j => conj (U j i)
def cQuadForm {R : Type} [CommRingOps R] {D : Nat}
    (u : Fin D → ComplexPair R) (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    ComplexPair R := cInner u (cMatVec U v)
def IsUnitaryMat {R : Type} [CommRingOps R] {D : Nat} (U : Mat D D (ComplexPair R)) : Prop :=
  matMul (cAdjoint U) U = matId D ∧ matMul U (cAdjoint U) = matId D

section BasicInnerProps
variable {R : Type} [CommRingOps R]

theorem cImag_sq : (cImag : ComplexPair R) * cImag = -1 := by
  ext <;> simp [cImag] <;> poly_ring_r

theorem conj_cImag : conj (cImag : ComplexPair R) = -cImag := by
  ext <;> simp [cImag] <;> poly_ring_r

theorem normSq_cImag : normSq (cImag : ComplexPair R) = 1 := by
  simp only [normSq, cImag]; poly_ring_r

theorem cSign_xor (a b : Bool) : (cSign (Bool.xor a b) : ComplexPair R) = cSign a * cSign b := by
  cases a <;> cases b <;> simp [cSign] <;> poly_ring_r

theorem cSign_conj (b : Bool) : conj (cSign b : ComplexPair R) = cSign b := by
  cases b <;> simp only [cSign, ↓reduceIte, Bool.false_eq_true] <;> ext <;> simp <;> poly_ring_r

theorem cSign_normSq (b : Bool) : normSq (cSign b : ComplexPair R) = 1 := by
  cases b <;>
    simp only [cSign, normSq, ↓reduceIte, Bool.false_eq_true, neg_re, neg_im, one_re, one_im] <;>
    poly_ring_r

theorem cAdjoint_cAdjoint {m n : Nat} (A : Mat m n (ComplexPair R)) :
    cAdjoint (cAdjoint A) = A :=
  funext (fun i => funext (fun j => conj_conj (A i j)))

theorem cAdjoint_matId (n : Nat) :
    cAdjoint (matId n : Mat n n (ComplexPair R)) = matId n := by
  funext i j; simp only [cAdjoint, matId]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact conj_one
  · have h' : i ≠ j := fun e => h e.symm
    simp only [h, h', ↓reduceIte]; exact conj_zero

theorem cAdjoint_matAdd {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matAdd A B) = matAdd (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_add (A j i) (B j i)))

theorem cAdjoint_matSub {m n : Nat} (A B : Mat m n (ComplexPair R)) :
    cAdjoint (matSub A B) = matSub (cAdjoint A) (cAdjoint B) :=
  funext (fun i => funext (fun j => conj_sub (A j i) (B j i)))

theorem cAdjoint_matScale {m n : Nat} (α : ComplexPair R) (A : Mat m n (ComplexPair R)) :
    cAdjoint (matScale α A) = matScale (conj α) (cAdjoint A) :=
  funext (fun i => funext (fun j => conj_mul α (A j i)))

theorem cAdjoint_matMul {m k n : Nat}
    (A : Mat m k (ComplexPair R)) (B : Mat k n (ComplexPair R)) :
    cAdjoint (matMul A B) = matMul (cAdjoint B) (cAdjoint A) := by
  funext i j; simp only [cAdjoint, matMul]
  rw [conj_finSum]
  exact finSum_congr (fun l => by rw [conj_mul, mul_comm])

theorem cAdjoint_matKron {mS nS mC nC : Nat}
    (A : Mat mS nS (ComplexPair R)) (B : Mat mC nC (ComplexPair R)) :
    cAdjoint (matKron A B) = matKron (cAdjoint A) (cAdjoint B) := by
  apply mat_prod_ext; intro i t1 j t2
  simp only [cAdjoint, matKron_encodePair, conj_mul]

theorem isUnitaryMat_id (D : Nat) : IsUnitaryMat (matId D : Mat D D (ComplexPair R)) := by
  unfold IsUnitaryMat; rw [cAdjoint_matId]; exact ⟨matMul_id_left _, matMul_id_left _⟩

theorem isUnitaryMat_cAdjoint {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) : IsUnitaryMat (cAdjoint U) := by
  unfold IsUnitaryMat; rw [cAdjoint_cAdjoint]; exact ⟨hU.2, hU.1⟩

theorem isUnitaryMat_mul {D : Nat} {A B : Mat D D (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matMul A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc (cAdjoint A) A B, hA.1, matMul_id_left, hB.1]
  · rw [cAdjoint_matMul, matMul_assoc, ← matMul_assoc B (cAdjoint B) (cAdjoint A), hB.2,
      matMul_id_left, hA.2]

theorem isUnitaryMat_matKron {dS dC : Nat}
    {A : Mat dS dS (ComplexPair R)} {B : Mat dC dC (ComplexPair R)}
    (hA : IsUnitaryMat A) (hB : IsUnitaryMat B) : IsUnitaryMat (matKron A B) := by
  refine ⟨?_, ?_⟩
  · rw [cAdjoint_matKron, matKron_mul, hA.1, hB.1, matKron_id]
  · rw [cAdjoint_matKron, matKron_mul, hA.2, hB.2, matKron_id]

theorem cInner_zero_left {D : Nat} (v : Fin D → ComplexPair R) :
    cInner (fun _ => 0) v = 0 :=
  finSum_eq_zero (fun _ => by rw [conj_zero, zero_mul])

theorem cInner_zero_right {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u (fun _ => 0) = 0 :=
  finSum_eq_zero (fun _ => mul_zero _)

theorem cInner_add_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i + v i) w = cInner u w + cInner v w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun _ => by rw [conj_add, right_distrib])

theorem cInner_add_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i + w i) = cInner u v + cInner u w := by
  unfold cInner; rw [← finSum_add]
  exact finSum_congr (fun _ => left_distrib _ _ _)

theorem cInner_sub_left {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner (fun i => u i - v i) w = cInner u w - cInner v w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun _ => by rw [conj_sub, sub_mul])

theorem cInner_sub_right {D : Nat} (u v w : Fin D → ComplexPair R) :
    cInner u (fun i => v i - w i) = cInner u v - cInner u w := by
  unfold cInner; rw [← finSum_sub]
  exact finSum_congr (fun _ => mul_sub _ _ _)

theorem conj_cInner {D : Nat} (u v : Fin D → ComplexPair R) : conj (cInner u v) = cInner v u := by
  unfold cInner; rw [conj_finSum]
  exact finSum_congr (fun _ => by rw [conj_mul, conj_conj, mul_comm])

theorem cInner_self_eq_ofReal_cNormSq {D : Nat} (u : Fin D → ComplexPair R) :
    cInner u u = ofReal (cNormSq u) := by
  unfold cInner cNormSq; rw [ofReal_finSum]; exact finSum_congr (fun i => conj_mul_self (u i))

theorem cInner_scale_right {D : Nat} (u v : Fin D → ComplexPair R) (α : ComplexPair R) :
    cInner u (fun i => α * v i) = α * cInner u v := by
  unfold cInner; rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)

theorem cNormSq_scale {D : Nat} (α : ComplexPair R) (v : Fin D → ComplexPair R) :
    cNormSq (fun i => α * v i) = normSq α * cNormSq v := by
  unfold cNormSq; rw [← finSum_mul_left]; exact finSum_congr (fun i => normSq_mul α (v i))

theorem cMatVec_zero {D : Nat} (A : Mat D D (ComplexPair R)) :
    cMatVec A (fun _ : Fin D => (0 : ComplexPair R)) = fun _ => 0 := by
  funext i; unfold cMatVec; exact finSum_eq_zero (fun _ => mul_zero _)

theorem cMatVec_id {D : Nat} (v : Fin D → ComplexPair R) :
    cMatVec (matId D : Mat D D (ComplexPair R)) v = v := by
  funext i; unfold cMatVec matId
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

theorem cMatVec_add {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i + v i) = fun i => cMatVec A u i + cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_add]
  exact finSum_congr (fun _ => left_distrib _ _ _)

theorem cMatVec_sub {D : Nat} (A : Mat D D (ComplexPair R)) (u v : Fin D → ComplexPair R) :
    cMatVec A (fun i => u i - v i) = fun i => cMatVec A u i - cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_sub]
  exact finSum_congr (fun _ => mul_sub _ _ _)

theorem cMatVec_scale {D : Nat} (A : Mat D D (ComplexPair R))
    (α : ComplexPair R) (v : Fin D → ComplexPair R) :
    cMatVec A (fun i => α * v i) = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec; rw [← finSum_mul_left]
  exact finSum_congr (fun _ => mul_left_comm _ _ _)

theorem cMatVec_add_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matAdd A B) v = fun i => cMatVec A v i + cMatVec B v i := by
  funext i; unfold cMatVec matAdd; rw [← finSum_add]
  exact finSum_congr (fun _ => right_distrib _ _ _)

theorem cMatVec_sub_mat {D : Nat} (A B : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matSub A B) v = fun i => cMatVec A v i - cMatVec B v i := by
  funext i; unfold cMatVec matSub; rw [← finSum_sub]
  exact finSum_congr (fun _ => sub_mul _ _ _)

theorem cMatVec_scale_mat {D : Nat} (α : ComplexPair R) (A : Mat D D (ComplexPair R))
    (v : Fin D → ComplexPair R) :
    cMatVec (matScale α A) v = fun i => α * cMatVec A v i := by
  funext i; unfold cMatVec matScale; rw [← finSum_mul_left]
  exact finSum_congr (fun _ => mul_assoc _ _ _)

theorem cMatVec_matMul {D : Nat} (A B : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cMatVec (matMul A B) v = cMatVec A (cMatVec B v) := by
  funext i; unfold cMatVec matMul
  calc finSum (fun k => finSum (fun l => A i l * B l k) * v k)
      = finSum (fun k => finSum (fun l => A i l * (B l k * v k))) :=
        finSum_congr (fun _ => by rw [← finSum_mul_right]; exact finSum_congr (fun _ => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * v k))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * v k)) :=
        finSum_congr (fun _ => finSum_mul_left _ _)

theorem cMatVec_stdKet {D : Nat} (A : Mat D D (ComplexPair R)) (j : Fin D) :
    cMatVec A (basisVec j) = fun i => A i j := by
  funext i; unfold cMatVec basisVec
  rw [finSum_eq_single j (fun l hl => by simp [hl, mul_zero])]
  simp [mul_one]

theorem cQuadForm_eq_adjoint_left {D : Nat} (u : Fin D → ComplexPair R)
    (U : Mat D D (ComplexPair R)) (v : Fin D → ComplexPair R) :
    cQuadForm u U v = cInner (cMatVec (cAdjoint U) u) v := by
  unfold cQuadForm cInner cMatVec cAdjoint
  calc finSum (fun i => conj (u i) * finSum (fun j => U i j * v j))
      = finSum (fun i => finSum (fun j => conj (u i) * (U i j * v j))) :=
          finSum_congr (fun _ => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun i => conj (u i) * (U i j * v j))) := finSum_comm _
    _ = finSum (fun j => conj (finSum (fun i => conj (U i j) * u i)) * v j) := by
          refine finSum_congr (fun _ => ?_); rw [conj_finSum, ← finSum_mul_right]
          exact finSum_congr (fun _ => by rw [conj_mul, conj_conj]; poly_ring_r)

theorem cNormSq_cMatVec_of_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (v : Fin D → ComplexPair R) : cNormSq (cMatVec U v) = cNormSq v := by
  apply ofReal_injective; rw [← cInner_self_eq_ofReal_cNormSq, ← cInner_self_eq_ofReal_cNormSq]
  calc cInner (cMatVec U v) (cMatVec U v)
      = cInner (cMatVec (cAdjoint U) (cMatVec U v)) v := cQuadForm_eq_adjoint_left _ U v
    _ = cInner v v := by rw [← cMatVec_matMul, hU.1, cMatVec_id]

theorem cNormSq_cMatVec_adjoint_of_unitary {D : Nat} {U : Mat D D (ComplexPair R)}
    (hU : IsUnitaryMat U) (u : Fin D → ComplexPair R) :
    cNormSq (cMatVec (cAdjoint U) u) = cNormSq u :=
  cNormSq_cMatVec_of_unitary (isUnitaryMat_cAdjoint hU) u

end BasicInnerProps

section OrderedInnerProps
open LinearOrderedCommRing
variable {R : Type} [LinearOrderedCommRing R]

theorem normSq_nonneg (z : ComplexPair R) : le 0 (normSq z) :=
  add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem normSq_eq_zero_iff (z : ComplexPair R) : normSq z = 0 ↔ z = 0 := by
  refine ⟨fun hz => ?_, fun h => by rw [h]; simp only [normSq, zero_re, zero_im, mul_zero, add_zero]⟩
  rcases lt_trichotomy z.re 0 with hre | hre | hre
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im) (mul_self_pos (ne_of_lt hre))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)
  · rcases lt_trichotomy z.im 0 with him | him | him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re) (mul_self_pos (ne_of_lt him))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
    · exact ComplexPair.ext hre him
    · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.re)
        (mul_self_pos (fun e => ne_of_lt him e.symm))
      rw [show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
      exact absurd hp (lt_irrefl 0)
  · have hp := add_pos_of_nonneg_of_pos (mul_self_nonneg z.im)
      (mul_self_pos (fun e => ne_of_lt hre e.symm))
    rw [add_comm, show z.re * z.re + z.im * z.im = normSq z from rfl, hz] at hp
    exact absurd hp (lt_irrefl 0)

theorem cNormSq_nonneg {D : Nat} (u : Fin D → ComplexPair R) : le 0 (cNormSq u) :=
  finSum_nonneg (fun i => normSq_nonneg (u i))

/-- Constructive unit-vector Cauchy-Schwarz (`|⟨u | v⟩|² ≤ 1` when `‖u‖² = 1` and `‖v‖² = 1`). -/
theorem cInner_normSq_le_one_of_unit {D : Nat} {u v : Fin D → ComplexPair R}
    (hu : cNormSq u = 1) (hv : cNormSq v = 1) : le (normSq (cInner u v)) 1 := by
  let μ := cInner u v
  let w : Fin D → ComplexPair R := fun i => v i - μ * u i
  have hw_nn : le 0 (cNormSq w) := cNormSq_nonneg w
  have hw_eq : cNormSq w = 1 - normSq μ := by
    apply ofReal_injective; rw [← cInner_self_eq_ofReal_cNormSq]
    have hpt : ∀ i : Fin D, conj (w i) * w i =
        ((conj (v i) * v i - μ * (conj (v i) * u i)) - conj μ * (conj (u i) * v i)) +
          (conj μ * μ) * (conj (u i) * u i) := fun i => by
      dsimp [w]; rw [conj_sub, conj_mul]; poly_ring_r
    unfold cInner
    rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_sub,
        finSum_mul_left, finSum_mul_left, finSum_mul_left]
    change ((cInner v v - μ * cInner v u) - conj μ * cInner u v) +
        (conj μ * μ) * cInner u u = ofReal (1 - normSq μ)
    rw [← conj_cInner u v, cInner_self_eq_ofReal_cNormSq v, cInner_self_eq_ofReal_cNormSq u,
        hu, hv, mul_conj, conj_mul_self, ofReal_one, ofReal_sub, ofReal_one]; poly_ring_r
  rw [hw_eq] at hw_nn; exact (le_iff_sub_nonneg _ _).mpr hw_nn

theorem real_inner_sq_le_one_of_unit {D : Nat} {u v : Fin D → R}
    (hu : finSum (fun i => u i * u i) = 1) (hv : finSum (fun i => v i * v i) = 1) :
    le (finSum (fun i => u i * v i) * finSum (fun i => u i * v i)) 1 := by
  let μ := finSum (fun i => u i * v i)
  have hnn : le 0 (finSum (fun i => (v i - μ * u i) * (v i - μ * u i))) :=
    finSum_nonneg (fun _ => mul_self_nonneg _)
  have hexp : finSum (fun i => (v i - μ * u i) * (v i - μ * u i)) = 1 - μ * μ := by
    rw [finSum_congr (fun i => show (v i - μ * u i) * (v i - μ * u i) =
          (v i * v i - natCast 2 * μ * (u i * v i)) + (μ * μ) * (u i * u i) by poly_ring_r),
        finSum_add, finSum_sub, finSum_mul_left, finSum_mul_left, hu, hv]
    change (1 - natCast 2 * μ * μ) + (μ * μ) * 1 = 1 - μ * μ; poly_ring_r
  rw [hexp] at hnn; exact (le_iff_sub_nonneg _ _).mpr hnn

end OrderedInnerProps

section SumContractions
variable {S : Type} [CommRingOps S]

theorem finSum_outer_prod {m n : Nat} (a : Fin m → S) (b : Fin n → S) :
    finSum (fun i => finSum (fun j => a i * b j)) = finSum a * finSum b := by
  rw [finSum_congr (fun _ => finSum_mul_left _ _), finSum_mul_right]

theorem finSum_swap_bilinear {M D : Nat} (a b : Fin D → S) (f g : Fin M → Fin D → S) :
    finSum (fun s : Fin M =>
      finSum (fun i : Fin D => a i * f s i) * finSum (fun j : Fin D => g s j * b j)) =
    finSum (fun i : Fin D => finSum (fun j : Fin D =>
      a i * b j * finSum (fun s : Fin M => f s i * g s j))) := by
  calc finSum (fun s : Fin M =>
        finSum (fun i : Fin D => a i * f s i) * finSum (fun j : Fin D => g s j * b j))
      = finSum (fun s => finSum (fun i => finSum (fun j => (a i * f s i) * (g s j * b j)))) :=
          finSum_congr (fun s => (finSum_outer_prod (fun i => a i * f s i) (fun j => g s j * b j)).symm)
    _ = finSum (fun i => finSum (fun s => finSum (fun j => a i * b j * (f s i * g s j)))) := by
          rw [finSum_comm]
          exact finSum_congr (fun _ => finSum_congr (fun _ => finSum_congr (fun _ => by poly_ring_r)))
    _ = _ := finSum_congr (fun _ => by rw [finSum_comm]; exact finSum_congr (fun _ => finSum_mul_left _ _))

theorem finSum_bilinear_diag {D : Nat} (a b : Fin D → S) (c : S) :
    finSum (fun i : Fin D => finSum (fun j : Fin D =>
      a i * b j * (if i = j then c else 0))) = c * finSum (fun i : Fin D => a i * b i) := by
  rw [← finSum_mul_left]; refine finSum_congr (fun i => ?_)
  rw [finSum_congr (g := fun j => if i = j then c * (a i * b i) else 0) (fun j => by
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]; poly_ring_r
    · simp only [h, ↓reduceIte]; poly_ring_r)]
  exact finSum_single_right i _

theorem finSum_prod4_comm {M D : Nat} (A B C E : Fin M → Fin D → S) :
    finSum (fun s : Fin M => (finSum (A s) * finSum (B s)) * (finSum (C s) * finSum (E s))) =
    finSum (fun i1 : Fin D => finSum (fun j1 : Fin D => finSum (fun i2 : Fin D =>
      finSum (fun j2 : Fin D =>
        finSum (fun s : Fin M => (A s i1 * B s j1) * (C s i2 * E s j2)))))) := by
  have hexp : ∀ s : Fin M, (finSum (A s) * finSum (B s)) * (finSum (C s) * finSum (E s)) =
      finSum (fun i1 => finSum (fun j1 => finSum (fun i2 => finSum (fun j2 =>
        (A s i1 * B s j1) * (C s i2 * E s j2))))) := by
    intro s; rw [← finSum_mul_right, ← finSum_mul_right]; refine finSum_congr (R := S) (fun _ => ?_)
    rw [← finSum_mul_left, ← finSum_mul_right]; refine finSum_congr (R := S) (fun _ => ?_)
    rw [← finSum_mul_right, ← finSum_mul_left]; refine finSum_congr (R := S) (fun _ => ?_)
    rw [← finSum_mul_left, ← finSum_mul_left]
  rw [finSum_congr hexp, finSum_comm]; refine finSum_congr (R := S) (fun _ => ?_)
  rw [finSum_comm]; refine finSum_congr (R := S) (fun _ => ?_)
  rw [finSum_comm]; exact finSum_congr (R := S) (fun _ => finSum_comm _)

private theorem finSum_ite_left {D : Nat} (k : Fin D) (g : Fin D → S) :
    finSum (fun j : Fin D => if k = j then g j else (0 : S)) = g k := by
  rw [finSum_congr (g := fun j => if k = j then g k else (0 : S)) (fun j => by
    by_cases h : k = j
    · subst h; simp only [↓reduceIte]
    · simp only [h, ↓reduceIte])]
  exact finSum_single_right k (g k)

theorem finSum4_delta_12_34 {D : Nat} (W : Fin D → Fin D → Fin D → Fin D → S) :
    finSum (fun i1 : Fin D => finSum (fun j1 : Fin D => finSum (fun i2 : Fin D =>
      finSum (fun j2 : Fin D => W i1 j1 i2 j2 * (if i1 = j1 ∧ i2 = j2 then (1 : S) else 0))))) =
    finSum (fun i1 : Fin D => finSum (fun i2 : Fin D => W i1 i1 i2 i2)) := by
  refine finSum_congr (fun i1 => ?_)
  have hj1 : ∀ j1 : Fin D, finSum (fun i2 => finSum (fun j2 =>
        W i1 j1 i2 j2 * (if i1 = j1 ∧ i2 = j2 then (1 : S) else 0))) =
      if i1 = j1 then finSum (fun i2 => W i1 j1 i2 i2) else 0 := fun j1 => by
    by_cases h1 : i1 = j1
    · subst h1; simp only [↓reduceIte, true_and]; refine finSum_congr (fun i2 => ?_)
      rw [finSum_congr (g := fun j2 => if i2 = j2 then W i1 i1 i2 j2 else (0 : S)) (fun j2 => by
        by_cases h2 : i2 = j2
        · subst h2; simp only [↓reduceIte, mul_one]
        · simp only [h2, ↓reduceIte, mul_zero])]
      exact finSum_ite_left i2 _
    · simp only [h1, false_and, ↓reduceIte, mul_zero]; exact finSum_eq_zero (fun _ => finSum_zero)
  rw [finSum_congr hj1, finSum_ite_left]

theorem finSum4_delta_14_32 {D : Nat} (W : Fin D → Fin D → Fin D → Fin D → S) :
    finSum (fun i1 : Fin D => finSum (fun j1 : Fin D => finSum (fun i2 : Fin D =>
      finSum (fun j2 : Fin D => W i1 j1 i2 j2 * (if i1 = j2 ∧ i2 = j1 then (1 : S) else 0))))) =
    finSum (fun i1 : Fin D => finSum (fun i2 : Fin D => W i1 i2 i2 i1)) := by
  have hswap : ∀ i1 : Fin D,
      finSum (fun j1 => finSum (fun i2 => finSum (fun j2 =>
        W i1 j1 i2 j2 * (if i1 = j2 ∧ i2 = j1 then (1 : S) else 0)))) =
      finSum (fun j2 => finSum (fun i2 => finSum (fun j1 =>
        W i1 j1 i2 j2 * (if i1 = j2 ∧ i2 = j1 then (1 : S) else 0)))) := fun i1 => by
    rw [finSum_congr (fun _ => finSum_comm _), finSum_comm]
    exact finSum_congr (fun _ => finSum_comm _)
  rw [finSum_congr hswap]
  exact finSum4_delta_12_34 (fun i1 j2 i2 j1 => W i1 j1 i2 j2)

theorem finSum4_delta_13_24 {D : Nat} (W : Fin D → Fin D → Fin D → Fin D → S) :
    finSum (fun i1 : Fin D => finSum (fun j1 : Fin D => finSum (fun i2 : Fin D =>
      finSum (fun j2 : Fin D => W i1 j1 i2 j2 * (if i1 = i2 ∧ j1 = j2 then (1 : S) else 0))))) =
    finSum (fun i1 : Fin D => finSum (fun j1 : Fin D => W i1 j1 i1 j1)) := by
  rw [finSum_congr (fun i1 => finSum_comm _)]
  exact finSum4_delta_12_34 (fun i1 i2 j1 j2 => W i1 j1 i2 j2)

end SumContractions
end InnerAndContractions

/-! #### Exact Projective (Complex) & Spherical (Real) 2-Design Structures -/

/-- **Exact Complex Projective 2-Design Ensemble** (`I ⊗ I + SWAP`, `c₂ D (D + 1) = M`). -/
structure ComplexProj2Design (M D : Nat) (R : Type) [CommRingOps R] where
  φ : Fin M → Fin D → ComplexPair R
  c1 : R
  c2 : R
  unit_norm : ∀ s : Fin M, cNormSq (φ s) = 1
  c1_norm : c1 * CommRingOps.natCast D = CommRingOps.natCast M
  c2_norm : c2 * CommRingOps.natCast D * CommRingOps.natCast (D + 1) = CommRingOps.natCast M
  one_design : ∀ i j : Fin D,
    finSum (fun s : Fin M => φ s i * ComplexPair.conj (φ s j)) =
      ComplexPair.ofReal (if i = j then c1 else 0)
  two_design : ∀ i1 j1 i2 j2 : Fin D,
    finSum (fun s : Fin M =>
      (φ s i1 * ComplexPair.conj (φ s j1)) * (φ s i2 * ComplexPair.conj (φ s j2))) =
    ComplexPair.ofReal (c2 *
      ((if i1 = j1 ∧ i2 = j2 then (1 : R) else 0) + (if i1 = j2 ∧ i2 = j1 then (1 : R) else 0)))

/-- **Exact Real Spherical 2-Design Ensemble** (`I ⊗ I + SWAP + |Bell⟩⟨Bell|`, `c₂ D (D + 2) = M`). -/
structure RealSpherical2Design (M D : Nat) (R : Type) [CommRingOps R] where
  φ : Fin M → Fin D → R
  c1 : R
  c2 : R
  unit_norm : ∀ s : Fin M, finSum (fun i : Fin D => φ s i * φ s i) = 1
  c1_norm : c1 * CommRingOps.natCast D = CommRingOps.natCast M
  c2_norm : c2 * CommRingOps.natCast D * CommRingOps.natCast (D + 2) = CommRingOps.natCast M
  one_design : ∀ i j : Fin D, finSum (fun s : Fin M => φ s i * φ s j) = (if i = j then c1 else 0)
  two_design : ∀ i1 j1 i2 j2 : Fin D,
    finSum (fun s : Fin M => (φ s i1 * φ s j1) * (φ s i2 * φ s j2)) =
    c2 * (((if i1 = j1 ∧ i2 = j2 then (1 : R) else 0) +
           (if i1 = j2 ∧ i2 = j1 then (1 : R) else 0)) + (if i1 = i2 ∧ j1 = j2 then (1 : R) else 0))

/-! #### Explicit Zero-Axiom Non-Vacuity Witnesses (`D = 2` over `DyadicQ`) -/

section TwoDesignWitnesses

open CommRingOps ComplexPair

/-- Exact 6-state 1-qubit stabilizer ensemble `{|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩}` over `DyadicQ`. -/
def stab1qStates (s : Fin 6) (i : Fin 2) : ComplexPair DyadicQ :=
  let h := DyadicQ.mk Dyadic.invSqrt2
  match s.val, i.val with
  | 0, 0 => ⟨1, 0⟩ | 0, _ => ⟨0, 0⟩
  | 1, 0 => ⟨0, 0⟩ | 1, _ => ⟨1, 0⟩
  | 2, _ => ⟨h, 0⟩
  | 3, 0 => ⟨h, 0⟩ | 3, _ => ⟨-h, 0⟩
  | 4, 0 => ⟨h, 0⟩ | 4, _ => ⟨0, h⟩
  | _, 0 => ⟨h, 0⟩ | _, _ => ⟨0, -h⟩

/-- **`pauli_plus_hadamard_1q_is_exact_2design` (Non-Vacuity Witness)**:
    The 6-state 1-qubit stabilizer ensemble `{|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩}` over `DyadicQ`
    satisfies `ComplexProj2Design 6 2 DyadicQ` with `M = 6, D = 2, c₁ = 3, c₂ = 1`. -/
def pauli_plus_hadamard_1q_is_exact_2design : ComplexProj2Design 6 2 DyadicQ where
  φ := stab1qStates
  c1 := natCast 3
  c2 := 1
  unit_norm := by decide
  c1_norm := by decide
  c2_norm := by decide
  one_design := by decide
  two_design := by decide

/-- Exact 8-state dyadic octagon `{±|0⟩, ±|1⟩, ±|+⟩, ±|-⟩}` over `DyadicQ`. -/
def octagon1qStates (s : Fin 8) (i : Fin 2) : DyadicQ :=
  let h := DyadicQ.mk Dyadic.invSqrt2
  match s.val, i.val with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 0 => -1 | 1, _ => 0
  | 2, 0 => 0 | 2, _ => 1
  | 3, 0 => 0 | 3, _ => -1
  | 4, _ => h | 5, _ => -h
  | 6, 0 => h | 6, _ => -h
  | _, 0 => -h | _, _ => h

/-- **`dyadic_octagon_1q_is_exact_real_2design`**:
    The 8-state dyadic octagon `{±|0⟩, ±|1⟩, ±|+⟩, ±|-⟩}` satisfies
    `RealSpherical2Design 8 2 DyadicQ` with `M = 8, D = 2, c₁ = 4, c₂ = 1`. -/
def dyadic_octagon_1q_is_exact_real_2design : RealSpherical2Design 8 2 DyadicQ where
  φ := octagon1qStates
  c1 := natCast 4
  c2 := 1
  unit_norm := by decide
  c1_norm := by decide
  c2_norm := by decide
  one_design := by decide
  two_design := by decide

/-- Real vs. Complex 2-design separation on `(0, 1, 0, 1)`: the real octagon has Bell moment `1`,
    whereas `pauli_plus_hadamard_1q_is_exact_2design` cancels it to `0` via `|+i⟩, |-i⟩`. -/
theorem real_octagon_has_nonzero_bell_term :
    finSum (fun s : Fin 8 =>
      (octagon1qStates s 0 * octagon1qStates s 1) * (octagon1qStates s 0 * octagon1qStates s 1)) = 1 ∧
    finSum (fun s : Fin 6 =>
      (stab1qStates s 0 * conj (stab1qStates s 1)) * (stab1qStates s 0 * conj (stab1qStates s 1))) = 0 := by
  decide

end TwoDesignWitnesses

/-! #### 1-Cut Midpoint Estimator (`r = 1` Cut: Exact Unbiasedness & `< 2` Second Moment) -/

section MidpointOneCut

open CommRingOps ComplexPair

/-- 1-cut complex projective 2-design midpoint estimator `X(s) = D · ⟨ψ₂ | φ_s⟩ · ⟨φ_s | ψ₁⟩`. -/
def midpoint1CutEst {M D : Nat} {R : Type} [CommRingOps R]
    (design : ComplexProj2Design M D R) (ψ2 ψ1 : Fin D → ComplexPair R) (s : Fin M) : ComplexPair R :=
  ofReal (natCast D) * (cInner ψ2 (design.φ s) * cInner (design.φ s) ψ1)

/-- 1-cut real spherical 2-design midpoint estimator `X_real(s) = D · ⟨ψ₂, φ_s⟩ · ⟨φ_s, ψ₁⟩`. -/
def midpoint1CutRealEst {M D : Nat} {R : Type} [CommRingOps R]
    (design : RealSpherical2Design M D R) (ψ2 ψ1 : Fin D → R) (s : Fin M) : R :=
  natCast D * (finSum (fun i => ψ2 i * design.φ s i) * finSum (fun j => design.φ s j * ψ1 j))

section RingIdentities
variable {R : Type} [CommRingOps R]

/-- **`midpoint_1cut_unbiased`**: `∑_{s : Fin M} X(s) = M · ⟨ψ₂ | ψ₁⟩`. -/
theorem midpoint_1cut_unbiased {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ2 ψ1 : Fin D → ComplexPair R) :
    finSum (midpoint1CutEst design ψ2 ψ1) = ofReal (natCast M) * cInner ψ2 ψ1 := by
  unfold midpoint1CutEst cInner
  rw [finSum_mul_left, finSum_swap_bilinear (fun i => conj (ψ2 i)) ψ1 design.φ (fun s j => conj (design.φ s j))]
  have h1d : ∀ i j : Fin D,
      (conj (ψ2 i) * ψ1 j) * finSum (fun s : Fin M => design.φ s i * conj (design.φ s j)) =
      (conj (ψ2 i) * ψ1 j) * (if i = j then ofReal design.c1 else 0) := fun i j => by
    rw [design.one_design i j]; by_cases h : i = j <;> simp [h, ofReal_zero]
  rw [finSum_congr (fun i => finSum_congr (h1d i)), finSum_bilinear_diag,
      ← mul_assoc, ← ofReal_mul, mul_comm (natCast D) design.c1, design.c1_norm]

theorem one_design_overlap_norm_sum {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ : Fin D → ComplexPair R) :
    natCast D * finSum (fun s : Fin M => normSq (cInner (design.φ s) ψ)) = natCast M * cNormSq ψ := by
  apply ofReal_injective
  rw [ofReal_mul, ofReal_mul, ofReal_finSum, ← cInner_self_eq_ofReal_cNormSq]
  rw [finSum_congr (g := fun s => cInner ψ (design.φ s) * cInner (design.φ s) ψ)
        (fun s => by rw [← conj_cInner (design.φ s) ψ, conj_mul_self]), ← finSum_mul_left]
  exact midpoint_1cut_unbiased design ψ ψ

/-- **`midpoint_1cut_second_moment_exact`**:
    `(D + 1) · ∑_s |X(s)|² = M · D · (‖ψ₁‖² · ‖ψ₂‖² + |⟨ψ₂ | ψ₁⟩|²)`. -/
theorem midpoint_1cut_second_moment_exact {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ2 ψ1 : Fin D → ComplexPair R) :
    natCast (D + 1) * finSum (fun s : Fin M => normSq (midpoint1CutEst design ψ2 ψ1 s)) =
      natCast M * natCast D * (cNormSq ψ1 * cNormSq ψ2 + normSq (cInner ψ2 ψ1)) := by
  have hraw : finSum (fun s : Fin M => normSq (midpoint1CutEst design ψ2 ψ1 s)) =
      design.c2 * (natCast D * natCast D) * (cNormSq ψ1 * cNormSq ψ2 + normSq (cInner ψ2 ψ1)) := by
    apply ofReal_injective; rw [ofReal_finSum]
    have hsq : ∀ s : Fin M, ofReal (normSq (midpoint1CutEst design ψ2 ψ1 s)) =
        ofReal (natCast D * natCast D) *
          ((finSum (fun i1 => conj (ψ2 i1) * design.φ s i1) *
            finSum (fun j1 => conj (design.φ s j1) * ψ2 j1)) *
           (finSum (fun i2 => conj (ψ1 i2) * design.φ s i2) *
            finSum (fun j2 => conj (design.φ s j2) * ψ1 j2))) := fun s => by
      rw [← mul_conj]; unfold midpoint1CutEst
      rw [conj_mul, conj_mul, conj_ofReal, conj_cInner ψ2 (design.φ s),
          conj_cInner (design.φ s) ψ1, ofReal_mul]; unfold cInner; poly_ring_r
    rw [finSum_congr hsq, finSum_mul_left, finSum_prod4_comm]
    let W : Fin D → Fin D → Fin D → Fin D → ComplexPair R :=
      fun i1 j1 i2 j2 => (conj (ψ2 i1) * ψ2 j1) * (conj (ψ1 i2) * ψ1 j2)
    have h2d : ∀ i1 j1 i2 j2 : Fin D, finSum (fun s : Fin M =>
          ((conj (ψ2 i1) * design.φ s i1) * (conj (design.φ s j1) * ψ2 j1)) *
          ((conj (ψ1 i2) * design.φ s i2) * (conj (design.φ s j2) * ψ1 j2))) =
        ofReal design.c2 * (W i1 j1 i2 j2 * (if i1 = j1 ∧ i2 = j2 then 1 else 0) +
                            W i1 j1 i2 j2 * (if i1 = j2 ∧ i2 = j1 then 1 else 0)) := fun i1 j1 i2 j2 => by
      rw [finSum_congr (fun s => show
          ((conj (ψ2 i1) * design.φ s i1) * (conj (design.φ s j1) * ψ2 j1)) *
          ((conj (ψ1 i2) * design.φ s i2) * (conj (design.φ s j2) * ψ1 j2)) =
        W i1 j1 i2 j2 * ((design.φ s i1 * conj (design.φ s j1)) * (design.φ s i2 * conj (design.φ s j2)))
        by dsimp [W]; poly_ring_r), finSum_mul_left, design.two_design i1 j1 i2 j2, ofReal_mul, ofReal_add]
      have hd1 : ofReal (if i1 = j1 ∧ i2 = j2 then (1 : R) else 0) =
          (if i1 = j1 ∧ i2 = j2 then (1 : ComplexPair R) else 0) := by
        by_cases h : i1 = j1 ∧ i2 = j2 <;> simp [h, ofReal_one, ofReal_zero]
      have hd2 : ofReal (if i1 = j2 ∧ i2 = j1 then (1 : R) else 0) =
          (if i1 = j2 ∧ i2 = j1 then (1 : ComplexPair R) else 0) := by
        by_cases h : i1 = j2 ∧ i2 = j1 <;> simp [h, ofReal_one, ofReal_zero]
      rw [hd1, hd2]; poly_ring_r
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (h2d i1 j1 i2))))]
    simp only [finSum_mul_left, finSum_add]
    rw [finSum4_delta_12_34 W, finSum4_delta_14_32 W]
    have ht1 : finSum (fun i1 : Fin D => finSum (fun i2 : Fin D => W i1 i1 i2 i2)) =
        ofReal (cNormSq ψ1 * cNormSq ψ2) := by
      dsimp [W]; rw [finSum_outer_prod (fun i => conj (ψ2 i) * ψ2 i) (fun i => conj (ψ1 i) * ψ1 i)]
      change cInner ψ2 ψ2 * cInner ψ1 ψ1 = _
      rw [cInner_self_eq_ofReal_cNormSq, cInner_self_eq_ofReal_cNormSq, ← ofReal_mul, mul_comm (cNormSq ψ2)]
    have ht2 : finSum (fun i1 : Fin D => finSum (fun i2 : Fin D => W i1 i2 i2 i1)) =
        ofReal (normSq (cInner ψ2 ψ1)) := by
      rw [finSum_congr (fun i1 => finSum_congr (fun i2 => show W i1 i2 i2 i1 =
            (conj (ψ2 i1) * ψ1 i1) * (conj (ψ1 i2) * ψ2 i2) by dsimp [W]; poly_ring_r)),
          finSum_outer_prod (fun i => conj (ψ2 i) * ψ1 i) (fun i => conj (ψ1 i) * ψ2 i)]
      change cInner ψ2 ψ1 * cInner ψ1 ψ2 = _; rw [← conj_cInner ψ2 ψ1, mul_conj]
    rw [ht1, ht2, ← ofReal_add, ← ofReal_mul, ← ofReal_mul]; congr 1; poly_ring_r
  rw [hraw]
  calc natCast (D + 1) * (design.c2 * (natCast D * natCast D) * (cNormSq ψ1 * cNormSq ψ2 + normSq (cInner ψ2 ψ1)))
      = (design.c2 * natCast D * natCast (D + 1)) * natCast D *
          (cNormSq ψ1 * cNormSq ψ2 + normSq (cInner ψ2 ψ1)) := by poly_ring_r
    _ = _ := by rw [design.c2_norm]

/-- **`midpoint_1cut_real_unbiased`**: `∑_s X_real(s) = M · ⟨ψ₂, ψ₁⟩`. -/
theorem midpoint_1cut_real_unbiased {M D : Nat} (design : RealSpherical2Design M D R)
    (ψ2 ψ1 : Fin D → R) :
    finSum (midpoint1CutRealEst design ψ2 ψ1) = natCast M * finSum (fun i => ψ2 i * ψ1 i) := by
  unfold midpoint1CutRealEst
  rw [finSum_mul_left, finSum_swap_bilinear ψ2 ψ1 design.φ design.φ,
      finSum_congr (fun i => finSum_congr (fun j => by rw [design.one_design i j])), finSum_bilinear_diag]
  calc natCast D * (design.c1 * finSum (fun i => ψ2 i * ψ1 i))
      = (design.c1 * natCast D) * finSum (fun i => ψ2 i * ψ1 i) := by poly_ring_r
    _ = _ := by rw [design.c1_norm]

/-- **`midpoint_1cut_real_second_moment_exact`**:
    `(D + 2) · ∑_s X_real(s)² = M · D · (‖ψ₁‖² ‖ψ₂‖² + 2 ⟨ψ₂, ψ₁⟩²)`. -/
theorem midpoint_1cut_real_second_moment_exact {M D : Nat} (design : RealSpherical2Design M D R)
    (ψ2 ψ1 : Fin D → R) :
    natCast (D + 2) * finSum (fun s : Fin M =>
      midpoint1CutRealEst design ψ2 ψ1 s * midpoint1CutRealEst design ψ2 ψ1 s) =
    natCast M * natCast D *
      (finSum (fun i => ψ1 i * ψ1 i) * finSum (fun i => ψ2 i * ψ2 i) +
       natCast 2 * (finSum (fun i => ψ2 i * ψ1 i) * finSum (fun i => ψ2 i * ψ1 i))) := by
  let S := finSum (fun i => ψ1 i * ψ1 i) * finSum (fun i => ψ2 i * ψ2 i) +
    natCast 2 * (finSum (fun i => ψ2 i * ψ1 i) * finSum (fun i => ψ2 i * ψ1 i))
  have hraw : finSum (fun s : Fin M =>
      midpoint1CutRealEst design ψ2 ψ1 s * midpoint1CutRealEst design ψ2 ψ1 s) =
      design.c2 * (natCast D * natCast D) * S := by
    have hsq : ∀ s : Fin M, midpoint1CutRealEst design ψ2 ψ1 s * midpoint1CutRealEst design ψ2 ψ1 s =
        (natCast D * natCast D) *
          ((finSum (fun i1 => ψ2 i1 * design.φ s i1) * finSum (fun j1 => design.φ s j1 * ψ2 j1)) *
           (finSum (fun i2 => ψ1 i2 * design.φ s i2) * finSum (fun j2 => design.φ s j2 * ψ1 j2))) := fun s => by
      unfold midpoint1CutRealEst
      rw [← finSum_congr (fun i => mul_comm (ψ2 i) (design.φ s i)),
          ← finSum_congr (fun i => mul_comm (ψ1 i) (design.φ s i))]; poly_ring_r
    rw [finSum_congr hsq, finSum_mul_left, finSum_prod4_comm]
    let W : Fin D → Fin D → Fin D → Fin D → R := fun i1 j1 i2 j2 => (ψ2 i1 * ψ2 j1) * (ψ1 i2 * ψ1 j2)
    have h2d : ∀ i1 j1 i2 j2 : Fin D, finSum (fun s : Fin M =>
          ((ψ2 i1 * design.φ s i1) * (design.φ s j1 * ψ2 j1)) *
          ((ψ1 i2 * design.φ s i2) * (design.φ s j2 * ψ1 j2))) =
        design.c2 * ((W i1 j1 i2 j2 * (if i1 = j1 ∧ i2 = j2 then 1 else 0) +
                      W i1 j1 i2 j2 * (if i1 = j2 ∧ i2 = j1 then 1 else 0)) +
                     W i1 j1 i2 j2 * (if i1 = i2 ∧ j1 = j2 then 1 else 0)) := fun i1 j1 i2 j2 => by
      rw [finSum_congr (fun s => show
          ((ψ2 i1 * design.φ s i1) * (design.φ s j1 * ψ2 j1)) *
          ((ψ1 i2 * design.φ s i2) * (design.φ s j2 * ψ1 j2)) =
        W i1 j1 i2 j2 * ((design.φ s i1 * design.φ s j1) * (design.φ s i2 * design.φ s j2))
        by dsimp [W]; poly_ring_r), finSum_mul_left, design.two_design i1 j1 i2 j2]; poly_ring_r
    rw [finSum_congr (fun i1 => finSum_congr (fun j1 => finSum_congr (fun i2 => finSum_congr (h2d i1 j1 i2))))]
    simp only [finSum_mul_left, finSum_add]
    rw [finSum4_delta_12_34 W, finSum4_delta_14_32 W, finSum4_delta_13_24 W]
    have ht1 : finSum (fun i1 : Fin D => finSum (fun i2 : Fin D => W i1 i1 i2 i2)) =
        finSum (fun i => ψ1 i * ψ1 i) * finSum (fun i => ψ2 i * ψ2 i) := by
      dsimp [W]; rw [finSum_outer_prod (fun i => ψ2 i * ψ2 i) (fun i => ψ1 i * ψ1 i), mul_comm]
    have hmu : ∀ f : Fin D → Fin D → R, (∀ a b, f a b = (ψ2 a * ψ1 a) * (ψ2 b * ψ1 b)) →
        finSum (fun a => finSum (fun b => f a b)) =
          finSum (fun i => ψ2 i * ψ1 i) * finSum (fun i => ψ2 i * ψ1 i) := fun f hf => by
      rw [finSum_congr (fun a => finSum_congr (hf a)), finSum_outer_prod (fun a => ψ2 a * ψ1 a)]
    rw [ht1, hmu _ (fun _ _ => by dsimp [W]; poly_ring_r), hmu _ (fun _ _ => by dsimp [W]; poly_ring_r)]
    dsimp [S]; poly_ring_r
  rw [hraw]
  calc natCast (D + 2) * (design.c2 * (natCast D * natCast D) * S)
      = (design.c2 * natCast D * natCast (D + 2)) * natCast D * S := by poly_ring_r
    _ = natCast M * natCast D * S := by rw [design.c2_norm]

end RingIdentities

section OrderedBounds
open LinearOrderedCommRing
variable {R : Type} [LinearOrderedCommRing R]

/-- **`midpoint_1cut_second_moment_lt_two` (`1` Cut = `O(1)` Variance across ALL `D ≥ 1`)**:
    For unit vectors `ψ₁, ψ₂` and `M > 0`, `∑_{s : Fin M} |X(s)|² < 2 · M`. -/
theorem midpoint_1cut_second_moment_lt_two {M D : Nat} (design : ComplexProj2Design M D R)
    (hM : 0 < M) {ψ2 ψ1 : Fin D → ComplexPair R} (hψ1 : cNormSq ψ1 = 1) (hψ2 : cNormSq ψ2 = 1) :
    finSum (fun s : Fin M => normSq (midpoint1CutEst design ψ2 ψ1 s)) < natCast 2 * natCast M := by
  have hcs := cInner_normSq_le_one_of_unit hψ2 hψ1
  have hexact := midpoint_1cut_second_moment_exact design ψ2 ψ1
  rw [hψ1, hψ2, one_mul] at hexact
  apply lt_of_mul_lt_mul_left_pos (natCast_pos (Nat.succ_pos D))
  rw [hexact, ← sub_pos_iff, show natCast (D + 1) * (natCast 2 * natCast M) -
      natCast M * natCast D * (1 + normSq (cInner ψ2 ψ1)) =
      natCast M * (natCast D * (1 - normSq (cInner ψ2 ψ1)) + natCast 2) by
    rw [natCast_succ]; poly_ring_r]
  exact mul_pos (natCast_pos hM) (add_pos_of_nonneg_of_pos
    (mul_nonneg (natCast_nonneg D) (sub_nonneg_of_le hcs)) (natCast_pos (by decide)))

/-- Real spherical 2-design 1-cut bound: `∑_s X_real(s)² < 3 · M` across all `D ≥ 1`. -/
theorem midpoint_1cut_real_second_moment_lt_three {M D : Nat}
    (design : RealSpherical2Design M D R) (hM : 0 < M) {ψ2 ψ1 : Fin D → R}
    (hψ1 : finSum (fun i => ψ1 i * ψ1 i) = 1) (hψ2 : finSum (fun i => ψ2 i * ψ2 i) = 1) :
    finSum (fun s : Fin M => midpoint1CutRealEst design ψ2 ψ1 s * midpoint1CutRealEst design ψ2 ψ1 s) <
    natCast 3 * natCast M := by
  have hcs := real_inner_sq_le_one_of_unit hψ2 hψ1
  have hexact := midpoint_1cut_real_second_moment_exact design ψ2 ψ1
  rw [hψ1, hψ2, one_mul] at hexact
  apply lt_of_mul_lt_mul_left_pos (natCast_pos (show 0 < D + 2 by omega))
  let μ2 := finSum (fun i => ψ2 i * ψ1 i) * finSum (fun i => ψ2 i * ψ1 i)
  rw [hexact, ← sub_pos_iff, show natCast (D + 2) * (natCast 3 * natCast M) -
      natCast M * natCast D * (1 + natCast 2 * μ2) =
      natCast M * (natCast 2 * natCast D * (1 - μ2) + natCast 6) by
    rw [natCast_add D 2]; poly_ring_r]
  exact mul_pos (natCast_pos hM) (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (natCast_nonneg 2) (natCast_nonneg D)) (sub_nonneg_of_le hcs))
    (natCast_pos (by decide)))

end OrderedBounds
end MidpointOneCut

/-! #### Multi-Cut (`r ≥ 2` Cuts, `k ≥ 3` Slices) Exponential `Θ(D^{r-1})` Variance Explosion -/

section MultiCutVarianceCliff

open CommRingOps ComplexPair LinearOrderedCommRing

/-- 2-cut (`k = 3` slices) complex projective 2-design estimator:
    `X₂(s₁, s₂) = D² · ⟨ψ₃ | φ_{s₂}⟩ · ⟨φ_{s₂} | U_mid | φ_{s₁}⟩ · ⟨φ_{s₁} | ψ₁⟩`. -/
def midpoint2CutEst {M D : Nat} {R : Type} [CommRingOps R]
    (design : ComplexProj2Design M D R) (ψ3 : Fin D → ComplexPair R)
    (U_mid : Mat D D (ComplexPair R)) (ψ1 : Fin D → ComplexPair R) (s1 s2 : Fin M) : ComplexPair R :=
  (ofReal (natCast D) * ofReal (natCast D)) *
    (cInner ψ3 (design.φ s2) * (cQuadForm (design.φ s2) U_mid (design.φ s1) * cInner (design.φ s1) ψ1))

section MultiCutRing
variable {R : Type} [CommRingOps R]

private theorem midpoint2CutEst_eq_1cut {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ3 : Fin D → ComplexPair R) (U_mid : Mat D D (ComplexPair R))
    (ψ1 : Fin D → ComplexPair R) (s1 s2 : Fin M) :
    midpoint2CutEst design ψ3 U_mid ψ1 s1 s2 =
      midpoint1CutEst design ψ3
        (fun a => (ofReal (natCast D) * cInner (design.φ s1) ψ1) * cMatVec U_mid (design.φ s1) a) s2 := by
  unfold midpoint2CutEst midpoint1CutEst cQuadForm; rw [cInner_scale_right]; poly_ring_r

/-- **`multi_cut_2_unbiased`**: `∑_{s₁, s₂} X₂(s₁, s₂) = M² · ⟨ψ₃ | U_mid | ψ₁⟩`. -/
theorem multi_cut_2_unbiased {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ3 : Fin D → ComplexPair R) (U_mid : Mat D D (ComplexPair R)) (ψ1 : Fin D → ComplexPair R) :
    finSum (fun s1 : Fin M => finSum (fun s2 : Fin M => midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)) =
    ofReal (natCast M * natCast M) * cQuadForm ψ3 U_mid ψ1 := by
  have hinner : ∀ s1 : Fin M, finSum (fun s2 : Fin M => midpoint2CutEst design ψ3 U_mid ψ1 s1 s2) =
      ofReal (natCast M) * midpoint1CutEst design (cMatVec (cAdjoint U_mid) ψ3) ψ1 s1 := fun s1 => by
    rw [finSum_congr (midpoint2CutEst_eq_1cut design ψ3 U_mid ψ1 s1),
        midpoint_1cut_unbiased, cInner_scale_right]
    change ofReal (natCast M) * ((ofReal (natCast D) * cInner (design.φ s1) ψ1) *
        cQuadForm ψ3 U_mid (design.φ s1)) = _
    rw [cQuadForm_eq_adjoint_left]; unfold midpoint1CutEst; poly_ring_r
  rw [finSum_congr hinner, finSum_mul_left, midpoint_1cut_unbiased,
      ← cQuadForm_eq_adjoint_left, ofReal_mul]; poly_ring_r

/-- **`multi_cut_2_second_moment_exact`**:
    `(D + 1)² · ∑_{s₁, s₂} |X₂(s₁, s₂)|² = M² · D² · ((D + 2) · ‖ψ₁‖² ‖ψ₃‖² + |⟨ψ₃ | U_mid | ψ₁⟩|²)`. -/
theorem multi_cut_2_second_moment_exact {M D : Nat} (design : ComplexProj2Design M D R)
    (ψ3 : Fin D → ComplexPair R) {U_mid : Mat D D (ComplexPair R)} (hU : IsUnitaryMat U_mid)
    (ψ1 : Fin D → ComplexPair R) :
    (natCast (D + 1) * natCast (D + 1)) *
      finSum (fun s1 : Fin M => finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2))) =
    (natCast M * natCast M) * (natCast D * natCast D) *
      (natCast (D + 2) * (cNormSq ψ1 * cNormSq ψ3) + normSq (cQuadForm ψ3 U_mid ψ1)) := by
  let ψ3' := cMatVec (cAdjoint U_mid) ψ3
  have hinner : ∀ s1 : Fin M, natCast (D + 1) *
        finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)) =
      natCast M * natCast D *
        ((natCast D * natCast D) * normSq (cInner (design.φ s1) ψ1) * cNormSq ψ3 +
         normSq (midpoint1CutEst design ψ3' ψ1 s1)) := fun s1 => by
    let v1 : Fin D → ComplexPair R :=
      fun a => (ofReal (natCast D) * cInner (design.φ s1) ψ1) * cMatVec U_mid (design.φ s1) a
    rw [finSum_congr (fun s2 => congrArg normSq (midpoint2CutEst_eq_1cut design ψ3 U_mid ψ1 s1 s2)),
        midpoint_1cut_second_moment_exact design ψ3 v1]
    have hv1_norm : cNormSq v1 = (natCast D * natCast D) * normSq (cInner (design.φ s1) ψ1) := by
      unfold v1; rw [cNormSq_scale, normSq_mul, normSq_ofReal, cNormSq_cMatVec_of_unitary hU,
        design.unit_norm s1, mul_one]
    have hv1_inner : cInner ψ3 v1 = midpoint1CutEst design ψ3' ψ1 s1 := by
      unfold v1 midpoint1CutEst; rw [cInner_scale_right]
      change (ofReal (natCast D) * cInner (design.φ s1) ψ1) * cQuadForm ψ3 U_mid (design.φ s1) = _
      rw [cQuadForm_eq_adjoint_left]; dsimp [ψ3']; poly_ring_r
    rw [hv1_norm, hv1_inner]
  calc (natCast (D + 1) * natCast (D + 1)) *
        finSum (fun s1 : Fin M => finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)))
      = natCast (D + 1) * finSum (fun s1 : Fin M =>
          natCast M * natCast D * ((natCast D * natCast D) * normSq (cInner (design.φ s1) ψ1) * cNormSq ψ3 +
            normSq (midpoint1CutEst design ψ3' ψ1 s1))) := by
          rw [mul_assoc, ← finSum_mul_left, finSum_congr hinner]
    _ = (natCast M * natCast D) *
          (natCast (D + 1) * (natCast D * cNormSq ψ3 *
            (natCast D * finSum (fun s1 : Fin M => normSq (cInner (design.φ s1) ψ1)))) +
           natCast (D + 1) * finSum (fun s1 : Fin M => normSq (midpoint1CutEst design ψ3' ψ1 s1))) := by
          rw [finSum_mul_left, finSum_add]
          rw [show finSum (fun s1 : Fin M =>
                (natCast D * natCast D) * normSq (cInner (design.φ s1) ψ1) * cNormSq ψ3) =
              natCast D * cNormSq ψ3 * (natCast D * finSum (fun s1 : Fin M => normSq (cInner (design.φ s1) ψ1))) by
            rw [← finSum_mul_left, ← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)]
          poly_ring_r
    _ = _ := by
          rw [one_design_overlap_norm_sum design ψ1, midpoint_1cut_second_moment_exact design ψ3' ψ1,
              cNormSq_cMatVec_adjoint_of_unitary hU ψ3, ← cQuadForm_eq_adjoint_left,
              natCast_succ D, natCast_add D 2]; poly_ring_r

end MultiCutRing

section MultiCutOrdered
variable {R : Type} [LinearOrderedCommRing R]

/-- **`multi_cut_variance_exponential_blowup` (`r = 2` Cuts = `Θ(D) = Θ(2^n)` Explosion)**:
    For unit `ψ₁, ψ₃`, unitary `U_mid`, `M > 0`, and `D ≥ 1` (including `U_mid = I_D, μ = 0`):
    `(D + 1)² ∑_{s₁,s₂} |X₂|² ≥ M² D³` AND `4 ∑_{s₁,s₂} |X₂|² > D M²` (`E[|X₂|²] > D / 4`). -/
theorem multi_cut_variance_exponential_blowup {M D : Nat} (design : ComplexProj2Design M D R)
    (hM : 0 < M) (hD : 1 ≤ D) {ψ3 ψ1 : Fin D → ComplexPair R}
    (hψ1 : cNormSq ψ1 = 1) (hψ3 : cNormSq ψ3 = 1) {U_mid : Mat D D (ComplexPair R)} (hU : IsUnitaryMat U_mid) :
    le ((natCast M * natCast M) * (natCast D * natCast D * natCast D))
      ((natCast (D + 1) * natCast (D + 1)) *
        finSum (fun s1 : Fin M => finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)))) ∧
    natCast D * (natCast M * natCast M) <
      natCast 4 * finSum (fun s1 : Fin M => finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2))) := by
  have hexact := multi_cut_2_second_moment_exact design ψ3 hU ψ1
  rw [hψ1, hψ3, mul_one, mul_one] at hexact
  let μ2 := normSq (cQuadForm ψ3 U_mid ψ1)
  have hμ2_nn : le (0 : R) μ2 := normSq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hexact, le_iff_sub_nonneg, show (natCast M * natCast M) * (natCast D * natCast D) *
        (natCast (D + 2) + μ2) - (natCast M * natCast M) * (natCast D * natCast D * natCast D) =
        (natCast M * natCast M) * (natCast D * natCast D) * (natCast 2 + μ2) by
      rw [natCast_add D 2]; poly_ring_r]
    exact mul_nonneg (mul_nonneg (mul_nonneg (natCast_nonneg M) (natCast_nonneg M))
      (mul_nonneg (natCast_nonneg D) (natCast_nonneg D))) (add_nonneg (natCast_nonneg 2) hμ2_nn)
  · apply lt_of_mul_lt_mul_left_pos (mul_pos (natCast_pos (Nat.succ_pos D)) (natCast_pos (Nat.succ_pos D)))
    rw [show (natCast (D + 1) * natCast (D + 1)) * (natCast 4 * finSum (fun s1 : Fin M =>
          finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)))) =
        natCast 4 * ((natCast (D + 1) * natCast (D + 1)) * finSum (fun s1 : Fin M =>
          finSum (fun s2 : Fin M => normSq (midpoint2CutEst design ψ3 U_mid ψ1 s1 s2)))) by poly_ring_r,
        hexact, ← sub_pos_iff]
    obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    rw [show natCast 4 * ((natCast M * natCast M) * (natCast (k + 1) * natCast (k + 1)) *
          (natCast (k + 1 + 2) + μ2)) -
        (natCast (k + 1 + 1) * natCast (k + 1 + 1)) * (natCast (k + 1) * (natCast M * natCast M)) =
        (natCast M * natCast M) * (natCast (k + 1) *
          (natCast 4 * natCast (k + 1) * μ2 +
           (natCast 3 * (natCast k * natCast k) + natCast 12 * natCast k + natCast 8))) by
      rw [natCast_add k 2, natCast_add k 3, natCast_succ k]; poly_ring_r]
    have hcore : (0 : R) < natCast 3 * (natCast k * natCast k) + natCast 12 * natCast k + natCast 8 :=
      add_pos_of_nonneg_of_pos (add_nonneg
        (mul_nonneg (natCast_nonneg 3) (mul_nonneg (natCast_nonneg k) (natCast_nonneg k)))
        (mul_nonneg (natCast_nonneg 12) (natCast_nonneg k))) (natCast_pos (by decide))
    exact mul_pos (mul_pos (natCast_pos hM) (natCast_pos hM)) (mul_pos (natCast_pos (Nat.succ_pos k))
      (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (natCast_nonneg 4) (natCast_nonneg (k + 1))) hμ2_nn) hcore))

/-- General `r`-cut (`k = r + 1` slices) second-moment recurrence cleared of `(D + 1)^r`:
    `M_{r+1} = D · (D^r (D + 1)^r + M_r)` with `M_0 = |μ|²`. -/
def multiCutClearedNum {R : Type} [CommRingOps R] (D : Nat) (μ2 : R) : Nat → R
  | 0 => μ2
  | r + 1 => natCast D * (npow (natCast D) r * npow (natCast (D + 1)) r + multiCutClearedNum D μ2 r)

def geomSumDp1 {R : Type} [CommRingOps R] (D : Nat) : Nat → R
  | 0 => 0
  | r + 1 => geomSumDp1 D r + npow (natCast (D + 1)) r

/-- **`multi_cut_r_moment_closed_form`**:
    `(D + 1)^r E[|X_r|²] = D^r · (∑_{j < r} (D + 1)^j + |μ|²)`, certifying `Θ(D^{r-1}) = Θ(D^{k-2})`. -/
theorem multi_cut_r_moment_closed_form (D : Nat) (μ2 : R) (r : Nat) :
    multiCutClearedNum D μ2 r = npow (natCast D) r * (geomSumDp1 D r + μ2) := by
  induction r with
  | zero => simp only [multiCutClearedNum, npow, geomSumDp1, zero_add, one_mul]
  | succ _ ih => simp only [multiCutClearedNum, geomSumDp1, npow]; rw [ih]; poly_ring_r

theorem multi_cut_r_exponential_lower_bound (D r : Nat) {μ2 : R} (hμ2 : le 0 μ2) :
    le (npow (natCast D) (r + 1) * npow (natCast (D + 1)) r) (multiCutClearedNum D μ2 (r + 1)) := by
  have hpow_nn : ∀ (x : R), le 0 x → ∀ m : Nat, le 0 (npow x m) := fun x hx m => by
    induction m with | zero => exact Or.inl zero_lt_one | succ _ ih => exact mul_nonneg ih hx
  have hgeom_nn : ∀ m : Nat, le (0 : R) (geomSumDp1 D m) := fun m => by
    induction m with
    | zero => exact le_refl 0
    | succ m ihm => exact add_nonneg ihm (hpow_nn _ (natCast_nonneg (D + 1)) m)
  rw [multi_cut_r_moment_closed_form, le_iff_sub_nonneg]; simp only [geomSumDp1, npow]
  rw [show (npow (natCast D) r * natCast D) * (geomSumDp1 D r + npow (natCast (D + 1)) r + μ2) -
      (npow (natCast D) r * natCast D) * npow (natCast (D + 1)) r =
      (npow (natCast D) r * natCast D) * (geomSumDp1 D r + μ2) by poly_ring_r]
  exact mul_nonneg (mul_nonneg (hpow_nn _ (natCast_nonneg D) r) (natCast_nonneg D))
    (add_nonneg (hgeom_nn r) hμ2)

end MultiCutOrdered
end MultiCutVarianceCliff

/-! ### Part 3: Gate-by-Gate LFKN Hybrid Self-Reducibility vs. Off-Promise Midpoint Blindness -/

section HybridAndMidpointBlindness

open CommRingOps LinearOrderedCommRing

def trueTraj {R : Type} (init : R) (step : Nat → R → R) : Nat → R
  | 0 => init
  | t + 1 => step t (trueTraj init step t)

private theorem trueTraj_id {R : Type} (init : R) : ∀ T : Nat, trueTraj init (fun _ x => x) T = init
  | 0 => rfl
  | t + 1 => trueTraj_id init t

section HybridSoundness
variable {R : Type} [LinearOrderedCommRing R]

/-- **`hybrid_gate_verification_soundness` (`CAPP → MA` Witness Check Core)**:
    If `w 0 = init`, each `step t` is 1-Lipschitz, and every local step discrepancy satisfies
    `|w_{t+1} - step_t(w_t)| ≤ δ`, then `|w_T - trueTraj init step T| ≤ T · δ`. -/
theorem hybrid_gate_verification_soundness (init : R) (step : Nat → R → R)
    (w : Nat → R) (δ : R) (T : Nat)
    (hlip : ∀ t : Nat, t < T → ∀ a b B : R, absLe (a - b) B → absLe (step t a - step t b) B)
    (hw0 : w 0 = init) (hlocal : ∀ t : Nat, t < T → absLe (w (t + 1) - step t (w t)) δ) :
    absLe (w T - trueTraj init step T) (natCast T * δ) := by
  induction T with
  | zero => simp only [trueTraj, hw0, sub_self, natCast_zero, zero_mul]; exact absLe_refl_zero
  | succ t ih =>
      have iht := ih (fun k hk => hlip k (Nat.lt_succ_of_lt hk)) (fun k hk => hlocal k (Nat.lt_succ_of_lt hk))
      have hsum := absLe_add (hlocal t (Nat.lt_succ_self t))
        (hlip t (Nat.lt_succ_self t) (w t) (trueTraj init step t) (natCast t * δ) iht)
      simp only [trueTraj]
      rwa [show (w (t + 1) - step t (w t)) + (step t (w t) - step t (trueTraj init step t)) =
             w (t + 1) - step t (trueTraj init step t) by poly_ring_r,
           show δ + natCast t * δ = natCast (t + 1) * δ by rw [natCast_succ]; poly_ring_r] at hsum

/-- **`capp_hybrid_rejects_cheating_prover`**:
    No cheating prover can bridge `μ(H_0) ≤ 1/3` to `2/3 ≤ μ(H_T)` across `T` `CAPP`-checked
    hybrid steps `|E(H_{t+1}) - E(H_t)| ≤ δ_step` whenever `3 * (T * δ_step + 2 * ε) < 1`. -/
theorem capp_hybrid_rejects_cheating_prover {Circuit : Type} {μ : Circuit → R} {ε δ_step : R}
    (O : CAPPOracle Circuit μ ε) (H : Nat → Circuit) (T : Nat)
    (hno : le (natCast 3 * μ (H 0)) 1) (hclaimed_yes : le (natCast 2) (natCast 3 * μ (H T)))
    (hadj : ∀ t : Nat, t < T → absLe (O.estimate (H (t + 1)) - O.estimate (H t)) δ_step)
    (hbudget : natCast 3 * (natCast T * δ_step + natCast 2 * ε) < 1) : False := by
  have htel : absLe (O.estimate (H T) - O.estimate (H 0)) (natCast T * δ_step) := by
    have h := hybrid_gate_verification_soundness (O.estimate (H 0)) (fun _ x => x)
      (fun t => O.estimate (H t)) δ_step T (fun _ _ _ _ _ h => h) rfl hadj
    rwa [trueTraj_id] at h
  have htot := absLe_add
    (absLe_add ((absLe_sub_comm _ _ _).mp (O.accurate_all (H T))) htel) (O.accurate_all (H 0))
  rw [show ((μ (H T) - O.estimate (H T)) + (O.estimate (H T) - O.estimate (H 0))) +
        (O.estimate (H 0) - μ (H 0)) = μ (H T) - μ (H 0) by poly_ring_r,
      show (ε + natCast T * δ_step) + ε = natCast T * δ_step + natCast 2 * ε by poly_ring_r] at htot
  have hgap1 : le 1 (natCast 3 * (μ (H T) - μ (H 0))) := by
    rw [le_iff_sub_nonneg, show natCast 3 * (μ (H T) - μ (H 0)) - 1 =
        (1 - natCast 3 * μ (H 0)) + (natCast 3 * μ (H T) - natCast 2) by poly_ring_r]
    exact add_nonneg (sub_nonneg_of_le hno) (sub_nonneg_of_le hclaimed_yes)
  exact not_lt_of_le_ord (le_trans hgap1 (mul_le_mul_of_nonneg_left_ord (natCast_nonneg 3) htot.2)) hbudget

end HybridSoundness

/-! #### Explicit 2-Qubit (`D = 4`) Hadamard Echo Off-Promise Counterexample (`DyadicQ`) -/

section EchoCounterexample

open CommRingOps LinearOrderedCommRing

def kron2x2 {R : Type} [Mul R] (A B : Mat 2 2 R) : Mat 4 4 R :=
  fun i j => A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ * B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

def hh4 : Mat 4 4 DyadicQ := kron2x2 (DyadicQ.matMk hadamard2) (DyadicQ.matMk hadamard2)
def z0Id4 : Mat 4 4 DyadicQ := kron2x2 (DyadicQ.matMk pauliZ2) (matId 2)
def x0Id4 : Mat 4 4 DyadicQ := kron2x2 (DyadicQ.matMk pauliX2) (matId 2)

def echoYesMat : Mat 4 4 DyadicQ := matMul hh4 hh4
def echoNoLayer2Mat : Mat 4 4 DyadicQ := matMul hh4 z0Id4
def echoNoMat : Mat 4 4 DyadicQ := matMul echoNoLayer2Mat hh4

def probQubit0Zero (U : Mat 4 4 DyadicQ) (x : Fin 4) : DyadicQ := U 0 x * U 0 x + U 1 x * U 1 x
def psiMidVec : Fin 4 → DyadicQ := fun i => hh4 i 0
def psiCheatVec : Fin 4 → DyadicQ := fun i => matMul z0Id4 hh4 i 0

def swapTestProb (w ψ : Fin 4 → DyadicQ) : DyadicQ :=
  DyadicQ.mk Dyadic.half * (1 + finSum (fun i => w i * ψ i) * finSum (fun i => w i * ψ i))

theorem echo_circuits_exact :
    echoYesMat = matId 4 ∧ echoNoMat = x0Id4 ∧
      probQubit0Zero echoYesMat 0 = 1 ∧ probQubit0Zero echoNoMat 0 = 0 ∧
      (∀ i : Fin 4, psiMidVec i = DyadicQ.mk Dyadic.half) ∧
      matMul echoNoLayer2Mat (fun (i : Fin 4) (_ : Fin 1) => psiCheatVec i) 0 0 = 1 :=
  ⟨by funext i j; revert i j; decide, by funext i j; revert i j; decide,
   by decide, by decide, by decide, by decide⟩

theorem half_in_offPromiseZone : OffPromiseZone (DyadicQ.mk Dyadic.half) := by
  unfold OffPromiseZone; decide

inductive EchoQuery where
  | finalYes | finalNo | midMarginYes | midMarginNo
  | layer2BasisYes (x : Fin 4) | layer2BasisNo (x : Fin 4)
  | midSwapValid | midSwapCheat
  deriving DecidableEq

def echoTrueProb : EchoQuery → DyadicQ
  | .finalYes => probQubit0Zero echoYesMat 0
  | .finalNo => probQubit0Zero echoNoMat 0
  | .midMarginYes => probQubit0Zero hh4 0
  | .midMarginNo => probQubit0Zero hh4 0
  | .layer2BasisYes x => probQubit0Zero hh4 x
  | .layer2BasisNo x => probQubit0Zero echoNoLayer2Mat x
  | .midSwapValid => swapTestProb psiMidVec psiMidVec
  | .midSwapCheat => swapTestProb psiCheatVec psiMidVec

private theorem echo_midpoint_probs_eq_half :
    probQubit0Zero hh4 0 = DyadicQ.mk Dyadic.half ∧
      (∀ x : Fin 4, probQubit0Zero hh4 x = DyadicQ.mk Dyadic.half) ∧
      (∀ x : Fin 4, probQubit0Zero echoNoLayer2Mat x = DyadicQ.mk Dyadic.half) ∧
      swapTestProb psiMidVec psiMidVec = 1 ∧ swapTestProb psiCheatVec psiMidVec = DyadicQ.mk Dyadic.half := by
  decide

/-- **`promise_gap_blind_at_midpoint` (Explicit Off-Promise Counterexample)**:
    `C_yes` (`p = 1`) and `C_no` (`p = 0`) share midpoint `|++⟩`, placing midpoint marginals,
    every Layer-2 basis continuation, and the Swap test against cheated witness `|-+⟩` inside
    `OffPromiseZone (1/2)`; hence an exact (`ε = 0`) `PromiseGapOracle` cannot distinguish valid
    vs. cheated midpoint witnesses, whereas any `CAPPOracle` with `4 * ε < 1` separates them. -/
theorem promise_gap_blind_at_midpoint :
    echoTrueProb .finalYes = 1 ∧ echoTrueProb .finalNo = 0 ∧
      OffPromiseZone (echoTrueProb .midMarginYes) ∧
      (∀ x : Fin 4, OffPromiseZone (echoTrueProb (.layer2BasisYes x)) ∧
                    OffPromiseZone (echoTrueProb (.layer2BasisNo x))) ∧
      OffPromiseZone (echoTrueProb .midSwapCheat) ∧
      (∃ O_gap : PromiseGapOracle EchoQuery echoTrueProb 0,
        O_gap.estimate .midMarginYes = DyadicQ.mk Dyadic.half ∧
        O_gap.estimate .midMarginNo = DyadicQ.mk Dyadic.half ∧
        (∀ x : Fin 4, O_gap.estimate (.layer2BasisYes x) = DyadicQ.mk Dyadic.half ∧
                      O_gap.estimate (.layer2BasisNo x) = DyadicQ.mk Dyadic.half) ∧
        O_gap.estimate .midSwapValid = O_gap.estimate .midSwapCheat) ∧
      (∀ (ε : DyadicQ) (O_capp : CAPPOracle EchoQuery echoTrueProb ε),
        natCast 4 * ε < 1 → O_capp.estimate .midSwapCheat < O_capp.estimate .midSwapValid) := by
  obtain ⟨_, _, hyes_p, hno_p, _, _⟩ := echo_circuits_exact
  obtain ⟨hmid, hh_x, hno2_x, hsw_val, hsw_cheat⟩ := echo_midpoint_probs_eq_half
  have hoff_half := half_in_offPromiseZone
  have hbad : ∀ {p : DyadicQ}, p = DyadicQ.mk Dyadic.half → InPromiseGap p → False :=
    fun hp h => offPromise_not_inPromiseGap (hp ▸ hoff_half) h
  refine ⟨hyes_p, hno_p, by dsimp only [echoTrueProb]; rwa [hmid],
    fun x => by dsimp only [echoTrueProb]; rw [hh_x x, hno2_x x]; exact ⟨hoff_half, hoff_half⟩,
    by dsimp only [echoTrueProb]; rwa [hsw_cheat], ?_, ?_⟩
  · refine ⟨⟨fun q => match q with
        | .finalYes => 1 | .finalNo => 0
        | .midMarginYes => DyadicQ.mk Dyadic.half | .midMarginNo => DyadicQ.mk Dyadic.half
        | .layer2BasisYes _ => DyadicQ.mk Dyadic.half | .layer2BasisNo _ => DyadicQ.mk Dyadic.half
        | .midSwapValid => 1 | .midSwapCheat => 1, ?_⟩, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩
    intro q hprom; cases q with
    | finalYes => dsimp only [echoTrueProb] at *; rw [hyes_p, sub_self]; exact absLe_refl_zero
    | finalNo => dsimp only [echoTrueProb] at *; rw [hno_p, sub_self]; exact absLe_refl_zero
    | midMarginYes => exact False.elim (hbad hmid hprom)
    | midMarginNo => exact False.elim (hbad hmid hprom)
    | layer2BasisYes x => exact False.elim (hbad (hh_x x) hprom)
    | layer2BasisNo x => exact False.elim (hbad (hno2_x x) hprom)
    | midSwapValid => dsimp only [echoTrueProb] at *; rw [hsw_val, sub_self]; exact absLe_refl_zero
    | midSwapCheat => exact False.elim (hbad hsw_cheat hprom)
  · intro ε O_capp h4ε
    have hc : le (O_capp.estimate .midSwapCheat - swapTestProb psiCheatVec psiMidVec) ε :=
      (O_capp.accurate_all .midSwapCheat).2
    have hv : le (-ε) (O_capp.estimate .midSwapValid - swapTestProb psiMidVec psiMidVec) :=
      (O_capp.accurate_all .midSwapValid).1
    rw [hsw_cheat] at hc; rw [hsw_val] at hv
    apply lt_of_mul_lt_mul_left_pos (natCast_pos (R := DyadicQ) (n := 2) (by decide))
    rw [← sub_pos_iff]
    have h2half : (natCast 2 : DyadicQ) * DyadicQ.mk Dyadic.half = 1 := by decide
    rw [show natCast 2 * O_capp.estimate .midSwapValid - natCast 2 * O_capp.estimate .midSwapCheat =
          (1 - natCast 4 * ε) + natCast 2 * ((ε - (O_capp.estimate .midSwapCheat - DyadicQ.mk Dyadic.half)) +
            ((O_capp.estimate .midSwapValid - 1) - -ε)) +
          (1 - natCast 2 * DyadicQ.mk Dyadic.half) by poly_ring_r,
        h2half, sub_self, add_zero, add_comm]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (natCast_nonneg 2) (add_nonneg (sub_nonneg_of_le hc) (sub_nonneg_of_le hv)))
      ((sub_pos_iff 1 _).mpr h4ε)

end EchoCounterexample
end HybridAndMidpointBlindness

end PvPCore
