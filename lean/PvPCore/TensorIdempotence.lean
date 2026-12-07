/-
  PvPCore/TensorIdempotence.lean
  Metric/Euclidean hyperedge & Steiner-triangle cut pricing (Family 379 `VP ≠ VNP` geometry),
  1D matchgate chain `O(1)` cut width vs. constructive 2D `L × L` grid `Ω(L)` edge-isoperimetry,
  matrix permanent vs. determinant (`matPerm` vs. `matDet`), characteristic-2 collapse,
  Pólya's `3 × 3` (`K_{3,3}`) Hadamard-signing obstruction on `{0,1}` permutation matrices,
  and the formal-polynomial vs. Boolean-hypercube (`x^2 = x`) multilinearization collapse.
  100% `Classical.choice`-free, `sorryAx`-free, and `Lean.ofReduceBool`-free.
-/

import PvPCore.Syntax
import PvPCore.KoszulGoI

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ### Section 0: Constructive Ordered-Ring Helpers & Exact `1/2` Scalar Class -/

section OrderedRingHelpers

variable {R : Type} [LinearOrderedCommRing R]

private theorem locr_le_antisymm {a b : R} (h1 : le a b) (h2 : le b a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl a)
    · rfl
  · rfl

private theorem locr_add_le_add_left {a b : R} (h : le a b) (c : R) : le (c + a) (c + b) := by
  rcases h with h | rfl
  · exact Or.inl (add_lt_add_left h c)
  · exact le_refl _

private theorem locr_add_le_add_right {a b : R} (h : le a b) (c : R) : le (a + c) (b + c) := by
  rcases h with h | rfl
  · exact Or.inl (add_lt_add_right h c)
  · exact le_refl _

private theorem locr_add_le_add {a b c d : R} (hab : le a b) (hcd : le c d) :
    le (a + c) (b + d) :=
  le_trans (locr_add_le_add_right hab c) (locr_add_le_add_left hcd b)

private theorem locr_two_eq (x : R) : intCast 2 * x = x + x := by
  poly_ring_r

private theorem locr_two_pos : (0 : R) < intCast 2 := by
  have h2 : (intCast 2 : R) = 1 + 1 := by poly_ring_r
  rw [h2]
  exact add_pos zero_lt_one zero_lt_one

private theorem locr_le_of_two_mul_le {a b : R} (h : le (intCast 2 * a) (intCast 2 * b)) :
    le a b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · have h2gt : intCast 2 * b < intCast 2 * a := by
      rw [locr_two_eq, locr_two_eq]
      exact lt_trans (add_lt_add_right hgt b) (add_lt_add_left hgt a)
    rcases h with hlt2 | heq2
    · exact absurd (lt_trans hlt2 h2gt) (lt_irrefl _)
    · rw [heq2] at h2gt; exact absurd h2gt (lt_irrefl _)

private theorem locr_natCast_nonneg {n : Nat} : le (0 : R) (natCast n) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => exact Or.inl (add_pos_of_nonneg_of_pos ih zero_lt_one)

private theorem locr_natCast_pos {n : Nat} (h : 0 < n) : (0 : R) < natCast n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ k => exact add_pos_of_nonneg_of_pos locr_natCast_nonneg zero_lt_one

private theorem locr_finSum_nonneg {n : Nat} {f : Fin n → R}
    (hf : ∀ i : Fin n, le 0 (f i)) : le 0 (finSum f) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
      exact add_nonneg (ih (fun i : Fin n => hf i.castSucc)) (hf (Fin.last n))

private theorem locr_finSum_le {n : Nat} {f g : Fin n → R}
    (h : ∀ i : Fin n, le (f i) (g i)) : le (finSum f) (finSum g) := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
      exact locr_add_le_add (ih (fun i : Fin n => h i.castSucc)) (h (Fin.last n))

end OrderedRingHelpers

/-- Ordered commutative rings admitting an exact `1/2` (`2 * half = 1`), instantiated
    concretely by `DyadicQ = Z[1/sqrt(2)]`. -/
class InvTwo (R : Type) [CommRingOps R] where
  half : R
  two_mul_half : intCast 2 * half = 1

/-- Exact `1/2 = (1/sqrt(2))^2` in `DyadicQ`. -/
def DyadicQ.half : DyadicQ := DyadicQ.invSqrt2 * DyadicQ.invSqrt2

theorem DyadicQ.two_mul_half : intCast 2 * DyadicQ.half = 1 := by
  unfold DyadicQ.half
  rw [mul_comm]
  exact DyadicQ.invSqrt2_sq_mul_two

instance : InvTwo DyadicQ where
  half := DyadicQ.half
  two_mul_half := DyadicQ.two_mul_half

theorem InvTwo.half_nonneg {R : Type} [LinearOrderedCommRing R] [InvTwo R] :
    le 0 (InvTwo.half : R) := by
  apply locr_le_of_two_mul_le
  rw [mul_zero, InvTwo.two_mul_half]
  exact Or.inl zero_lt_one

/-! ### Part 1: Metric/Euclidean Hyperedge Cut Pricing & Subadditivity -/

/-- Abstract metric site space `(V, dist)` valued in any `LinearOrderedCommRing R`. -/
structure SiteMetric (V : Type) (R : Type) [LinearOrderedCommRing R] where
  dist : V → V → R
  dist_nonneg : ∀ u v : V, le 0 (dist u v)
  dist_refl : ∀ u : V, dist u u = 0
  dist_symm : ∀ u v : V, dist u v = dist v u
  dist_triangle : ∀ u v w : V, le (dist u w) (dist u v + dist v w)

section MetricCutPricing

variable {V : Type} {R : Type} [LinearOrderedCommRing R]

/-- 2-site wire metric cost `d(u, v)`. -/
def wirePrice (M : SiteMetric V R) (u v : V) : R := M.dist u v

/-- Denominator-free 3-site shared-bit triangle perimeter `d(u,v) + d(v,w) + d(w,u)`
    (`= 2 * halfPerim`), defined over every `LinearOrderedCommRing R` (including `Int`). -/
def triPrice3 (M : SiteMetric V R) (u v w : V) : R :=
  M.dist u v + M.dist v w + M.dist w u

/-- Exact unscaled 3-site Steiner/triangle half-perimeter `(d(u,v) + d(v,w) + d(w,u)) / 2`
    over any ordered ring with `InvTwo R` (such as `DyadicQ`). -/
def triHalfPerim3 [InvTwo R] (M : SiteMetric V R) (u v w : V) : R :=
  InvTwo.half * triPrice3 M u v w

theorem wirePrice_nonneg (M : SiteMetric V R) (u v : V) : le 0 (wirePrice M u v) :=
  M.dist_nonneg u v

theorem wirePrice_refl (M : SiteMetric V R) (u : V) : wirePrice M u u = 0 :=
  M.dist_refl u

theorem wirePrice_symm (M : SiteMetric V R) (u v : V) : wirePrice M u v = wirePrice M v u :=
  M.dist_symm u v

theorem wirePrice_triangle (M : SiteMetric V R) (u v w : V) :
    le (wirePrice M u w) (wirePrice M u v + wirePrice M v w) :=
  M.dist_triangle u v w

/-- Full `S_3` permutation symmetry of `triPrice3`. -/
theorem triPrice3_symm (M : SiteMetric V R) (u v w : V) :
    triPrice3 M u v w = triPrice3 M v u w ∧
    triPrice3 M u v w = triPrice3 M u w v ∧
    triPrice3 M u v w = triPrice3 M v w u := by
  unfold triPrice3
  refine ⟨?_, ?_, ?_⟩
  · rw [M.dist_symm v u, M.dist_symm u w, M.dist_symm w v]; poly_ring_r
  · rw [M.dist_symm u w, M.dist_symm w v, M.dist_symm v u]; poly_ring_r
  · poly_ring_r

/-- Nonnegativity of `triPrice3`. -/
theorem triPrice3_nonneg (M : SiteMetric V R) (u v w : V) : le 0 (triPrice3 M u v w) :=
  add_nonneg (add_nonneg (M.dist_nonneg u v) (M.dist_nonneg v w)) (M.dist_nonneg w u)

/-- **`triPrice3_dominates_each_edge`**: Every pairwise wire cost `d(u, v)` is at most the
    triangle half-perimeter, i.e. `2 * d(u, v) ≤ d(u, v) + d(v, w) + d(w, u)` over every
    `LinearOrderedCommRing R`. -/
theorem triPrice3_dominates_each_edge (M : SiteMetric V R) (u v w : V) :
    le (intCast 2 * wirePrice M u v) (triPrice3 M u v w) ∧
    le (intCast 2 * wirePrice M v w) (triPrice3 M u v w) ∧
    le (intCast 2 * wirePrice M w u) (triPrice3 M u v w) := by
  have huv : le (intCast 2 * wirePrice M u v) (triPrice3 M u v w) := by
    unfold wirePrice triPrice3
    rw [locr_two_eq, M.dist_symm w u]
    have htri : le (M.dist u v) (M.dist v w + M.dist u w) := by
      rw [M.dist_symm v w, add_comm]
      exact M.dist_triangle u w v
    have hadd := locr_add_le_add_left htri (M.dist u v)
    rwa [← add_assoc] at hadd
  refine ⟨huv, ?_, ?_⟩
  · have hcyc := (triPrice3_symm M u v w).2.2
    rw [hcyc]
    have hvw : le (intCast 2 * wirePrice M v w) (triPrice3 M v w u) := by
      unfold wirePrice triPrice3
      rw [locr_two_eq, M.dist_symm u v]
      have htri : le (M.dist v w) (M.dist w u + M.dist v u) := by
        rw [M.dist_symm w u, add_comm]
        exact M.dist_triangle v u w
      have hadd := locr_add_le_add_left htri (M.dist v w)
      rwa [← add_assoc] at hadd
    exact hvw
  · have hcyc : triPrice3 M u v w = triPrice3 M w u v := by
      unfold triPrice3; poly_ring_r
    rw [hcyc]
    unfold wirePrice triPrice3
    rw [locr_two_eq, M.dist_symm v w]
    have htri : le (M.dist w u) (M.dist u v + M.dist w v) := by
      rw [M.dist_symm u v, add_comm]
      exact M.dist_triangle w v u
    have hadd := locr_add_le_add_left htri (M.dist w u)
    rwa [← add_assoc] at hadd

/-- Unscaled half-perimeter identity `2 * triHalfPerim3 = d(u,v) + d(v,w) + d(w,u)` and
    direct edge domination `d(u,v) ≤ triHalfPerim3` over any `[InvTwo R]` (e.g. `DyadicQ`). -/
theorem triHalfPerim3_dominates_each_edge [InvTwo R] (M : SiteMetric V R) (u v w : V) :
    intCast 2 * triHalfPerim3 M u v w = M.dist u v + M.dist v w + M.dist w u ∧
    le 0 (triHalfPerim3 M u v w) ∧
    le (wirePrice M u v) (triHalfPerim3 M u v w) ∧
    le (wirePrice M v w) (triHalfPerim3 M u v w) ∧
    le (wirePrice M w u) (triHalfPerim3 M u v w) := by
  have h2 : intCast 2 * triHalfPerim3 M u v w = triPrice3 M u v w := by
    unfold triHalfPerim3
    rw [← mul_assoc, InvTwo.two_mul_half, one_mul]
  obtain ⟨huv, hvw, hwu⟩ := triPrice3_dominates_each_edge M u v w
  refine ⟨h2, mul_nonneg InvTwo.half_nonneg (triPrice3_nonneg M u v w), ?_, ?_, ?_⟩
  · apply locr_le_of_two_mul_le; rwa [h2]
  · apply locr_le_of_two_mul_le; rwa [h2]
  · apply locr_le_of_two_mul_le; rwa [h2]

/-- **Steiner Star Universal Lower Bound (`triPrice3_steiner_star_lower_bound`)**:
    Routing a shared 3-terminal gate at ANY physical hub site `s : V` via wires `(s,u), (s,v), (s,w)`
    incurs wire length `d(s,u) + d(s,v) + d(s,w)` at least the triangle half-perimeter. -/
theorem triPrice3_steiner_star_lower_bound (M : SiteMetric V R) (s u v w : V) :
    le (triPrice3 M u v w) (intCast 2 * (M.dist s u + M.dist s v + M.dist s w)) := by
  have h1 : le (M.dist u v) (M.dist s u + M.dist s v) := by
    rw [M.dist_symm s u]; exact M.dist_triangle u s v
  have h2 : le (M.dist v w) (M.dist s v + M.dist s w) := by
    rw [M.dist_symm s v]; exact M.dist_triangle v s w
  have h3 : le (M.dist w u) (M.dist s w + M.dist s u) := by
    rw [M.dist_symm s w]; exact M.dist_triangle w s u
  have hsum := locr_add_le_add (locr_add_le_add h1 h2) h3
  unfold triPrice3
  rwa [show (M.dist s u + M.dist s v) + (M.dist s v + M.dist s w) + (M.dist s w + M.dist s u) =
      intCast 2 * (M.dist s u + M.dist s v + M.dist s w) by poly_ring_r] at hsum

/-- Boolean indicator that a 2-site wire `(u, v)` crosses bipartition `S : V → Bool`. -/
def isWireCut (S : V → Bool) (u v : V) : Bool := xor (S u) (S v)

/-- Metric cut price of a single 2-site wire `(u, v)` across bipartition `S`. -/
def cutWirePrice (M : SiteMetric V R) (S : V → Bool) (u v : V) : R :=
  if isWireCut S u v then wirePrice M u v else 0

/-- Boolean indicator that a 3-site hyperedge `(u, v, w)` is non-monochromatic under `S`. -/
def isTriCut (S : V → Bool) (u v w : V) : Bool :=
  xor (S u) (S v) || xor (S v) (S w)

/-- Metric cut price of a 3-site hyperedge `(u, v, w)` across bipartition `S`. -/
def cutTriPrice (M : SiteMetric V R) (S : V → Bool) (u v w : V) : R :=
  if isTriCut S u v w then triPrice3 M u v w else 0

/-- Total metric cut price of a finite edge family `edges : Fin E → V × V` across `S`. -/
def cutEdgePrice {E : Nat} (M : SiteMetric V R) (edges : Fin E → V × V) (S : V → Bool) : R :=
  finSum (fun e : Fin E => cutWirePrice M S (edges e).1 (edges e).2)

theorem cutWirePrice_nonneg (M : SiteMetric V R) (S : V → Bool) (u v : V) :
    le 0 (cutWirePrice M S u v) := by
  unfold cutWirePrice
  cases isWireCut S u v
  · exact le_refl 0
  · exact wirePrice_nonneg M u v

theorem cutWirePrice_compl (M : SiteMetric V R) (S : V → Bool) (u v : V) :
    cutWirePrice M (fun x => !(S x)) u v = cutWirePrice M S u v := by
  unfold cutWirePrice isWireCut
  have hxor : xor (!(S u)) (!(S v)) = xor (S u) (S v) := by
    cases S u <;> cases S v <;> rfl
  rw [hxor]

/-- **3-Site Hyperedge Boundary Sandwich (`triCut_boundary_sandwich`)**:
    For EVERY bipartition `S : V → Bool` and triple `(u, v, w)`:
    `cutTriPrice ≤ 2 * (cutWire(u,v) + cutWire(v,w) + cutWire(w,u)) ≤ 2 * cutTriPrice`. -/
theorem triCut_boundary_sandwich (M : SiteMetric V R) (S : V → Bool) (u v w : V) :
    le (cutTriPrice M S u v w)
       (intCast 2 * (cutWirePrice M S u v + cutWirePrice M S v w + cutWirePrice M S w u)) ∧
    le (cutWirePrice M S u v + cutWirePrice M S v w + cutWirePrice M S w u)
       (cutTriPrice M S u v w) := by
  obtain ⟨huv, hvw, hwu⟩ := triPrice3_dominates_each_edge M u v w
  unfold cutTriPrice cutWirePrice isTriCut isWireCut wirePrice
  cases hSu : S u <;> cases hSv : S v <;> cases hSw : S w
  · change le 0 (intCast 2 * (0 + 0 + 0)) ∧ le (0 + 0 + 0) 0
    rw [add_zero, add_zero, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  · change le (triPrice3 M u v w) (intCast 2 * (0 + M.dist v w + M.dist w u)) ∧
           le (0 + M.dist v w + M.dist w u) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist u v) (M.dist v w + M.dist w u) := by
        rw [M.dist_symm v w, M.dist_symm w u, add_comm]; exact M.dist_triangle u w v
      have hadd := locr_add_le_add_right htri (M.dist v w + M.dist w u)
      rwa [show (M.dist v w + M.dist w u) + (M.dist v w + M.dist w u) =
            intCast 2 * (0 + M.dist v w + M.dist w u) by poly_ring_r,
          show M.dist u v + (M.dist v w + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at hadd
    · unfold triPrice3
      rw [zero_add]
      have h0 := locr_add_le_add_right (M.dist_nonneg u v) (M.dist v w + M.dist w u)
      rwa [zero_add, ← add_assoc] at h0
  · change le (triPrice3 M u v w) (intCast 2 * (M.dist u v + M.dist v w + 0)) ∧
           le (M.dist u v + M.dist v w + 0) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist w u) (M.dist u v + M.dist v w) := by
        rw [M.dist_symm w u]; exact M.dist_triangle u v w
      have hadd := locr_add_le_add_left htri (M.dist u v + M.dist v w)
      rwa [show (M.dist u v + M.dist v w) + (M.dist u v + M.dist v w) =
            intCast 2 * (M.dist u v + M.dist v w + 0) by poly_ring_r] at hadd
    · unfold triPrice3
      rw [add_zero]
      have h0 := locr_add_le_add_left (M.dist_nonneg w u) (M.dist u v + M.dist v w)
      rwa [add_zero] at h0
  · change le (triPrice3 M u v w) (intCast 2 * (M.dist u v + 0 + M.dist w u)) ∧
           le (M.dist u v + 0 + M.dist w u) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist v w) (M.dist u v + M.dist w u) := by
        rw [M.dist_symm u v, M.dist_symm w u]; exact M.dist_triangle v u w
      have hadd := locr_add_le_add_right htri (M.dist u v + M.dist w u)
      rwa [show (M.dist u v + M.dist w u) + (M.dist u v + M.dist w u) =
            intCast 2 * (M.dist u v + 0 + M.dist w u) by poly_ring_r,
          show M.dist v w + (M.dist u v + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at hadd
    · unfold triPrice3
      rw [add_zero]
      have h0 := locr_add_le_add_right (M.dist_nonneg v w) (M.dist u v + M.dist w u)
      rwa [zero_add, show M.dist v w + (M.dist u v + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at h0
  · change le (triPrice3 M u v w) (intCast 2 * (M.dist u v + 0 + M.dist w u)) ∧
           le (M.dist u v + 0 + M.dist w u) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist v w) (M.dist u v + M.dist w u) := by
        rw [M.dist_symm u v, M.dist_symm w u]; exact M.dist_triangle v u w
      have hadd := locr_add_le_add_right htri (M.dist u v + M.dist w u)
      rwa [show (M.dist u v + M.dist w u) + (M.dist u v + M.dist w u) =
            intCast 2 * (M.dist u v + 0 + M.dist w u) by poly_ring_r,
          show M.dist v w + (M.dist u v + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at hadd
    · unfold triPrice3
      rw [add_zero]
      have h0 := locr_add_le_add_right (M.dist_nonneg v w) (M.dist u v + M.dist w u)
      rwa [zero_add, show M.dist v w + (M.dist u v + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at h0
  · change le (triPrice3 M u v w) (intCast 2 * (M.dist u v + M.dist v w + 0)) ∧
           le (M.dist u v + M.dist v w + 0) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist w u) (M.dist u v + M.dist v w) := by
        rw [M.dist_symm w u]; exact M.dist_triangle u v w
      have hadd := locr_add_le_add_left htri (M.dist u v + M.dist v w)
      rwa [show (M.dist u v + M.dist v w) + (M.dist u v + M.dist v w) =
            intCast 2 * (M.dist u v + M.dist v w + 0) by poly_ring_r] at hadd
    · unfold triPrice3
      rw [add_zero]
      have h0 := locr_add_le_add_left (M.dist_nonneg w u) (M.dist u v + M.dist v w)
      rwa [add_zero] at h0
  · change le (triPrice3 M u v w) (intCast 2 * (0 + M.dist v w + M.dist w u)) ∧
           le (0 + M.dist v w + M.dist w u) (triPrice3 M u v w)
    constructor
    · unfold triPrice3
      have htri : le (M.dist u v) (M.dist v w + M.dist w u) := by
        rw [M.dist_symm v w, M.dist_symm w u, add_comm]; exact M.dist_triangle u w v
      have hadd := locr_add_le_add_right htri (M.dist v w + M.dist w u)
      rwa [show (M.dist v w + M.dist w u) + (M.dist v w + M.dist w u) =
            intCast 2 * (0 + M.dist v w + M.dist w u) by poly_ring_r,
          show M.dist u v + (M.dist v w + M.dist w u) =
            M.dist u v + M.dist v w + M.dist w u by poly_ring_r] at hadd
    · unfold triPrice3
      rw [zero_add]
      have h0 := locr_add_le_add_right (M.dist_nonneg u v) (M.dist v w + M.dist w u)
      rwa [zero_add, ← add_assoc] at h0
  · change le 0 (intCast 2 * (0 + 0 + 0)) ∧ le (0 + 0 + 0) 0
    rw [add_zero, add_zero, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩

private theorem cutWire_submod_aux (w : R) (hd : le 0 w) (a1 a2 b1 b2 : Bool) :
    le ((if xor (a1 || b1) (a2 || b2) then w else 0) +
        (if xor (a1 && b1) (a2 && b2) then w else 0))
       ((if xor a1 a2 then w else 0) + (if xor b1 b2 then w else 0)) := by
  have hd2 : le 0 (w + w) := add_nonneg hd hd
  have hd12 : le w (w + w) := by
    have h0 := locr_add_le_add_left hd w; rwa [add_zero] at h0
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    (simp [xor]; try rw [add_zero]; try rw [zero_add]; try rw [add_zero]; try rw [zero_add];
     first | exact le_refl _ | exact hd | exact hd2 | exact hd12)

/-- Single-wire submodularity: `cut(A ∪ B) + cut(A ∩ B) ≤ cut(A) + cut(B)`. -/
theorem cutWirePrice_submodular (M : SiteMetric V R) (A B : V → Bool) (u v : V) :
    le (cutWirePrice M (fun x => A x || B x) u v + cutWirePrice M (fun x => A x && B x) u v)
       (cutWirePrice M A u v + cutWirePrice M B u v) :=
  cutWire_submod_aux (wirePrice M u v) (wirePrice_nonneg M u v) (A u) (A v) (B u) (B v)

private theorem cutWire_xor_aux (w : R) (hd : le 0 w) (a1 a2 b1 b2 : Bool) :
    le (if xor (xor a1 b1) (xor a2 b2) then w else 0)
       ((if xor a1 a2 then w else 0) + (if xor b1 b2 then w else 0)) := by
  have hd2 : le 0 (w + w) := add_nonneg hd hd
  have hd12 : le w (w + w) := by
    have h0 := locr_add_le_add_left hd w; rwa [add_zero] at h0
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    (simp [xor, add_zero, zero_add];
     first | exact le_refl _ | exact hd | exact hd2 | exact hd12)

/-- Single-wire symmetric-difference subadditivity: `cut(A ⊕ B) ≤ cut(A) + cut(B)`. -/
theorem cutWirePrice_xor_subadditive (M : SiteMetric V R) (A B : V → Bool) (u v : V) :
    le (cutWirePrice M (fun x => xor (A x) (B x)) u v)
       (cutWirePrice M A u v + cutWirePrice M B u v) :=
  cutWire_xor_aux (wirePrice M u v) (wirePrice_nonneg M u v) (A u) (A v) (B u) (B v)

/-- **Graph Cut Submodularity (`cutEdgePrice_submodular`)**:
    Over any `LinearOrderedCommRing R`, total metric cut price is submodular across unions and
    intersections of bipartitions. -/
theorem cutEdgePrice_submodular {E : Nat} (M : SiteMetric V R)
    (edges : Fin E → V × V) (A B : V → Bool) :
    le (cutEdgePrice M edges (fun x => A x || B x) + cutEdgePrice M edges (fun x => A x && B x))
       (cutEdgePrice M edges A + cutEdgePrice M edges B) := by
  unfold cutEdgePrice
  rw [← finSum_add, ← finSum_add]
  exact locr_finSum_le (fun e => cutWirePrice_submodular M A B (edges e).1 (edges e).2)

/-- **Bipartition Cut-Price Subadditivity & Contraction Monotonicity (`cutEdgePrice_subadditive`)**:
    1. Union subadditivity: `cutEdgePrice(A ∪ B) ≤ cutEdgePrice(A) + cutEdgePrice(B)`;
    2. Symmetric-difference subadditivity: `cutEdgePrice(A ⊕ B) ≤ cutEdgePrice(A) + cutEdgePrice(B)`;
    3. 1-Lipschitz contraction/gluing monotonicity: for any metric contraction `φ : V → W`
       (`∀ u v, d_W(φ u, φ v) ≤ d_V(u, v)` — in particular vertex identification `φ a = φ b`),
       the contracted cut price of `SW : W → Bool` never exceeds the pullback cut price of `SW ∘ φ`. -/
theorem cutEdgePrice_subadditive {W : Type} {E : Nat}
    (M : SiteMetric V R) (MW : SiteMetric W R)
    (edges : Fin E → V × V) (A B : V → Bool)
    (φ : V → W) (hLip : ∀ u v : V, le (MW.dist (φ u) (φ v)) (M.dist u v))
    (SW : W → Bool) :
    le (cutEdgePrice M edges (fun x => A x || B x))
       (cutEdgePrice M edges A + cutEdgePrice M edges B) ∧
    le (cutEdgePrice M edges (fun x => xor (A x) (B x)))
       (cutEdgePrice M edges A + cutEdgePrice M edges B) ∧
    le (cutEdgePrice MW (fun e => (φ (edges e).1, φ (edges e).2)) SW)
       (cutEdgePrice M edges (fun x => SW (φ x))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub := cutEdgePrice_submodular M edges A B
    have hnn : le 0 (cutEdgePrice M edges (fun x => A x && B x)) :=
      locr_finSum_nonneg (fun e => cutWirePrice_nonneg M _ (edges e).1 (edges e).2)
    have hle := locr_add_le_add_left hnn (cutEdgePrice M edges (fun x => A x || B x))
    rw [add_zero] at hle
    exact le_trans hle hsub
  · unfold cutEdgePrice
    rw [← finSum_add]
    exact locr_finSum_le (fun e => cutWirePrice_xor_subadditive M A B (edges e).1 (edges e).2)
  · unfold cutEdgePrice
    apply locr_finSum_le
    intro e
    unfold cutWirePrice isWireCut wirePrice
    cases xor (SW (φ (edges e).1)) (SW (φ (edges e).2))
    · exact le_refl 0
    · exact hLip (edges e).1 (edges e).2

/-- Gluing two sites `a, b` (`DecidableEq V`) collapses any direct `(a, b)` wire cost to `0`. -/
def glueSites [DecidableEq V] (a b : V) (x : V) : V :=
  if x = b then a else x

theorem cutWirePrice_glued_self_eq_zero [DecidableEq V] (M : SiteMetric V R)
    (a b : V) (S : V → Bool) :
    cutWirePrice M (fun x => S (glueSites a b x)) a b = 0 := by
  unfold cutWirePrice isWireCut glueSites
  dsimp only
  have ha : (if a = b then a else a) = a := by by_cases h : a = b <;> simp [h]
  have hx : xor (S a) (S a) = false := by cases S a <;> rfl
  simp only [ha, ↓reduceIte, hx, Bool.false_eq_true]

end MetricCutPricing

/-! ### Part 2: 1D Path `O(1)` Cut Width vs. 2D `L × L` Grid `Ω(L)` Isoperimetry -/

/-- Structural `Nat`-valued sum over `Fin n`. -/
def natFinSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natFinSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structural Boolean cardinality counter `|{i : Fin n | p i = true}|`. -/
def finCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount (fun i : Fin n => p i.castSucc) + (if p (Fin.last n) then 1 else 0)

section NatFinCombinatorics

theorem natFinSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natFinSum f = natFinSum g := by
  rw [funext h]

theorem natFinSum_le {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i : Fin n, f i ≤ g i) : natFinSum f ≤ natFinSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      exact Nat.add_le_add (ih (fun i : Fin n => h i.castSucc)) (h (Fin.last n))

theorem natFinSum_add : {n : Nat} → (f g : Fin n → Nat) →
    natFinSum (fun i => f i + g i) = natFinSum f + natFinSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [natFinSum, natFinSum_add (fun i : Fin n => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem natFinSum_mul_left (c : Nat) : {n : Nat} → (f : Fin n → Nat) →
    natFinSum (fun i => c * f i) = c * natFinSum f
  | 0, _ => (Nat.mul_zero c).symm
  | n + 1, f => by
      simp only [natFinSum, natFinSum_mul_left c (fun i : Fin n => f i.castSucc), Nat.mul_add]

theorem natFinSum_const : {n : Nat} → (c : Nat) →
    natFinSum (fun _ : Fin n => c) = n * c
  | 0, c => (Nat.zero_mul c).symm
  | n + 1, c => by
      simp only [natFinSum, natFinSum_const (n := n) c, Nat.succ_mul]

theorem finCount_eq_natFinSum {n : Nat} (p : Fin n → Bool) :
    finCount p = natFinSum (fun i : Fin n => if p i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finCount, natFinSum, ih (fun i : Fin n => p i.castSucc)]

theorem finCount_le_length : {n : Nat} → (p : Fin n → Bool) → finCount p ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, p => by
      simp only [finCount]
      have ih := finCount_le_length (fun i : Fin n => p i.castSucc)
      cases p (Fin.last n) <;> simp <;> omega

theorem finCount_compl : {n : Nat} → (p : Fin n → Bool) →
    finCount (fun i => !(p i)) + finCount p = n
  | 0, _ => rfl
  | n + 1, p => by
      simp only [finCount]
      have ih := finCount_compl (fun i : Fin n => p i.castSucc)
      have hbit : ∀ b : Bool, (if !b then 1 else 0) + (if b then 1 else 0) = 1 :=
        fun b => by cases b <;> rfl
      have hb := hbit (p (Fin.last n))
      omega

theorem finCount_eq_zero_iff : {n : Nat} → (p : Fin n → Bool) →
    (finCount p = 0 ↔ ∀ i : Fin n, p i = false)
  | 0, _ => ⟨fun _ i => i.elim0, fun _ => rfl⟩
  | n + 1, p => by
      simp only [finCount]
      have ih := finCount_eq_zero_iff (fun i : Fin n => p i.castSucc)
      constructor
      · intro h0 i
        refine Fin.lastCases ?_ ?_ i
        · cases hp : p (Fin.last n)
          · rfl
          · simp [hp] at h0
        · intro j
          have hj0 : finCount (fun k : Fin n => p k.castSucc) = 0 := by
            cases p (Fin.last n) <;> simp at h0 <;> omega
          exact ih.mp hj0 j
      · intro hall
        rw [ih.mpr (fun j => hall j.castSucc), hall (Fin.last n)]
        rfl

theorem exists_true_of_finCount_pos : {n : Nat} → {p : Fin n → Bool} →
    0 < finCount p → ∃ i : Fin n, p i = true
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, p, h => by
      simp only [finCount] at h
      cases hp : p (Fin.last n)
      · rw [hp] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        obtain ⟨j, hj⟩ := exists_true_of_finCount_pos h
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last n, hp⟩

theorem exists_false_of_finCount_lt : {n : Nat} → {p : Fin n → Bool} →
    finCount p < n → ∃ i : Fin n, p i = false
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, p, h => by
      have hc := finCount_compl p
      have hpos : 0 < finCount (fun i => !(p i)) := by omega
      obtain ⟨i, hi⟩ := exists_true_of_finCount_pos hpos
      refine ⟨i, ?_⟩
      cases hpi : p i with
      | false => rfl
      | true => rw [hpi] at hi; exact absurd hi (by decide)

theorem finCount_single {n : Nat} (k : Fin n) :
    finCount (fun i : Fin n => decide (i = k)) = 1 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
      simp only [finCount]
      refine Fin.lastCases ?_ ?_ k
      · have hz : finCount (fun i : Fin n => decide (i.castSucc = Fin.last n)) = 0 :=
          (finCount_eq_zero_iff _).mpr (fun i => decide_eq_false (Fin.castSucc_ne_last i))
        rw [hz]
        simp
      · intro j
        have hlast : Fin.last n ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        have hcast : (fun i : Fin n => decide (i.castSucc = j.castSucc)) =
            (fun i : Fin n => decide (i = j)) :=
          funext (fun i => by simp [Fin.castSucc_inj])
        simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hcast, ih j]

end NatFinCombinatorics

/-! #### 1D Nearest-Neighbor Chain Graph & Prefix Cut `O(1)` Bound -/

/-- Exact 1D integer site distance `|a - b|`. -/
def natDistInt (a b : Nat) : Int :=
  if a ≤ b then ((b - a : Nat) : Int) else ((a - b : Nat) : Int)

/-- 1D `N`-site Euclidean/Manhattan metric `|i - j|` on `Fin N`. -/
def chain1DMetric (N : Nat) : SiteMetric (Fin N) Int where
  dist i j := natDistInt i.val j.val
  dist_nonneg i j := by
    unfold LinearOrderedCommRing.le natDistInt
    by_cases hij : i.val = j.val
    · right; simp [hij]
    · left
      by_cases hle : i.val ≤ j.val <;> simp [hle] <;> omega
  dist_refl i := by unfold natDistInt; simp
  dist_symm i j := by
    unfold natDistInt
    by_cases h1 : i.val ≤ j.val <;> by_cases h2 : j.val ≤ i.val <;> simp [h1, h2] <;> omega
  dist_triangle i j k := by
    unfold LinearOrderedCommRing.le natDistInt
    by_cases h1 : i.val ≤ k.val <;> by_cases h2 : i.val ≤ j.val <;> by_cases h3 : j.val ≤ k.val <;>
      simp only [h1, h2, h3, ↓reduceIte]
    all_goals
      (by_cases heq :
          (if i.val ≤ k.val then ((k.val - i.val : Nat) : Int) else ((i.val - k.val : Nat) : Int)) =
          (if i.val ≤ j.val then ((j.val - i.val : Nat) : Int) else ((i.val - j.val : Nat) : Int)) +
          (if j.val ≤ k.val then ((k.val - j.val : Nat) : Int) else ((j.val - k.val : Nat) : Int))
       · simp only [h1, h2, h3, ↓reduceIte] at heq; exact Or.inr heq
       · simp only [h1, h2, h3, ↓reduceIte] at heq; exact Or.inl (by omega))

/-- Nearest-neighbor wires `(i, i + 1)` of the `(M + 1)`-site 1D chain. -/
def chainEdge {M : Nat} (i : Fin M) : Fin (M + 1) × Fin (M + 1) :=
  (i.castSucc, i.succ)

/-- Number of nearest-neighbor edges cut by `f : Fin L → Bool` along a 1D line of length `L`. -/
def lineCutCount : {L : Nat} → (Fin L → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => finCount (fun i : Fin n => xor (f i.castSucc) (f i.succ))

/-- Contiguous prefix bipartition `{0, ..., k}` on `Fin N`. -/
def prefixCut1D {N : Nat} (k : Nat) (i : Fin N) : Bool :=
  decide (i.val ≤ k)

theorem lineCutCount_compl : {L : Nat} → (f : Fin L → Bool) →
    lineCutCount (fun i => !(f i)) = lineCutCount f
  | 0, _ => rfl
  | n + 1, f => by
      simp only [lineCutCount]
      congr 1
      funext i
      cases f i.castSucc <;> cases f i.succ <;> rfl

/-- **Constructive 1D Discrete Boundary Lemma (`lineCutCount_pos_of_mixed`)**:
    Every Boolean coloring `f : Fin L → Bool` attaining both `true` and `false` cuts at least
    `1` nearest-neighbor wire. -/
theorem lineCutCount_pos_of_mixed : {L : Nat} → {f : Fin L → Bool} →
    ∀ (i j : Fin L), f i = true → f j = false → 1 ≤ lineCutCount f
  | 0, _, i, _, _, _ => i.elim0
  | 1, f, i, j, hi, hj => by
      have hij : i = j := Fin.ext (by omega)
      rw [hij, hj] at hi
      cases hi
  | n + 2, f, i, j, hi, hj => by
      have hstep : lineCutCount f =
          lineCutCount (fun x : Fin (n + 1) => f x.castSucc) +
            (if xor (f (Fin.last n).castSucc) (f (Fin.last (n + 1))) then 1 else 0) := by
        simp only [lineCutCount, finCount]
        rfl
      rw [hstep]
      cases hlast : xor (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have heq : f (Fin.last (n + 1)) = f (Fin.last n).castSucc := by
          cases h1 : f (Fin.last n).castSucc <;> cases h2 : f (Fin.last (n + 1)) <;>
            rw [h1, h2] at hlast <;> first | rfl | cases hlast
        let i' : Fin (n + 1) :=
          if hlt : i.val < n + 1 then ⟨i.val, hlt⟩ else Fin.last n
        have hi' : f i'.castSucc = true := by
          dsimp only [i']
          split
          · rename_i hlt
            have : (⟨i.val, hlt⟩ : Fin (n + 1)).castSucc = i := Fin.ext rfl
            rw [this, hi]
          · rename_i hnlt
            have hilast : i = Fin.last (n + 1) := by
              ext; simp only [Fin.val_last]; have := i.isLt; omega
            rw [← heq, ← hilast, hi]
        let j' : Fin (n + 1) :=
          if hlt : j.val < n + 1 then ⟨j.val, hlt⟩ else Fin.last n
        have hj' : f j'.castSucc = false := by
          dsimp only [j']
          split
          · rename_i hlt
            have : (⟨j.val, hlt⟩ : Fin (n + 1)).castSucc = j := Fin.ext rfl
            rw [this, hj]
          · rename_i hnlt
            have hjlast : j = Fin.last (n + 1) := by
              ext; simp only [Fin.val_last]; have := j.isLt; omega
            rw [← heq, ← hjlast, hj]
        exact lineCutCount_pos_of_mixed i' j' hi' hj'
      · simp only [↓reduceIte]; omega

/-- **`chain1D_prefix_cut_eq_one`**:
    Every proper prefix `{0..k}` (`k < M`) of the `(M + 1)`-site 1D chain cuts **exact `1`**
    nearest-neighbor wire (and every prefix for arbitrary `k : Nat` cuts **at most `1`** wire). -/
theorem chain1D_prefix_cut_eq_one {M k : Nat} (hk : k < M) :
    lineCutCount (prefixCut1D (N := M + 1) k) = 1 := by
  simp only [lineCutCount]
  have hcongr : (fun i : Fin M =>
      xor (prefixCut1D (N := M + 1) k i.castSucc) (prefixCut1D (N := M + 1) k i.succ)) =
      (fun i : Fin M => decide (i = ⟨k, hk⟩)) := by
    funext i
    unfold prefixCut1D
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hik : i.val = k
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
      rw [hi_eq]; simp
    · have hneq : decide (i = ⟨k, hk⟩) = false :=
        decide_eq_false (fun h => hik (congrArg Fin.val h))
      rw [hneq]
      by_cases hle : i.val ≤ k
      · have hle2 : i.val + 1 ≤ k := by omega
        simp [hle, hle2, xor]
      · have hnle2 : ¬ (i.val + 1 ≤ k) := by omega
        simp [hle, hnle2, xor]
  rw [hcongr]
  exact finCount_single ⟨k, hk⟩

theorem chain1D_prefix_cut_le_one (N k : Nat) :
    lineCutCount (prefixCut1D (N := N) k) ≤ 1 := by
  cases N with
  | zero => exact Nat.zero_le 1
  | succ M =>
      by_cases hk : k < M
      · rw [chain1D_prefix_cut_eq_one hk]; exact Nat.le_refl 1
      · simp only [lineCutCount]
        have hz : finCount (fun i : Fin M =>
            xor (prefixCut1D (N := M + 1) k i.castSucc) (prefixCut1D (N := M + 1) k i.succ)) = 0 := by
          apply (finCount_eq_zero_iff _).mpr
          intro i
          unfold prefixCut1D
          have h1 : decide (i.castSucc.val ≤ k) = true :=
            decide_eq_true (by simp only [Fin.val_castSucc]; have := i.isLt; omega)
          have h2 : decide (i.succ.val ≤ k) = true :=
            decide_eq_true (by simp only [Fin.val_succ]; have := i.isLt; omega)
          rw [h1, h2]; rfl
        rw [hz]; exact Nat.zero_le 1

theorem finCount_prefixCut1D : {N : Nat} → {k : Nat} → k < N →
    finCount (prefixCut1D (N := N) k) = k + 1
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
      simp only [finCount]
      have hcast : (fun i : Fin n => prefixCut1D (N := n + 1) k i.castSucc) =
          prefixCut1D (N := n) k := rfl
      rw [hcast]
      by_cases hkn : k < n
      · rw [finCount_prefixCut1D hkn]
        have hlast : prefixCut1D (N := n + 1) k (Fin.last n) = false := by
          unfold prefixCut1D; simp [show ¬ (n ≤ k) by omega]
        rw [hlast]; simp
      · have hkeq : k = n := by omega
        subst hkeq
        have hall : finCount (prefixCut1D (N := k) k) = k := by
          have hc := finCount_compl (prefixCut1D (N := k) k)
          have hz : finCount (fun i : Fin k => !(prefixCut1D (N := k) k i)) = 0 :=
            (finCount_eq_zero_iff _).mpr (fun i => by
              unfold prefixCut1D; simp [Nat.le_of_lt i.isLt])
          omega
        have hlast : prefixCut1D (N := k + 1) k (Fin.last k) = true := by
          unfold prefixCut1D; simp
        rw [hall, hlast]; simp

/-! #### 2D `L × L` Grid, Manhattan `SiteMetric`, & Constructive Edge-Isoperimetric Theorem -/

/-- Coordinates `(row, col)` of the 2D `L × L` square lattice. -/
abbrev GridSite (L : Nat) : Type := Fin L × Fin L

/-- 2D `L1` (Manhattan) metric on `GridSite L`, proved a valid `SiteMetric`. -/
def gridManhattan (L : Nat) : SiteMetric (GridSite L) Int where
  dist u v := natDistInt u.1.val v.1.val + natDistInt u.2.val v.2.val
  dist_nonneg u v :=
    add_nonneg ((chain1DMetric L).dist_nonneg u.1 v.1) ((chain1DMetric L).dist_nonneg u.2 v.2)
  dist_refl u := by
    change (chain1DMetric L).dist u.1 u.1 + (chain1DMetric L).dist u.2 u.2 = 0
    rw [(chain1DMetric L).dist_refl, (chain1DMetric L).dist_refl]; rfl
  dist_symm u v := by
    change (chain1DMetric L).dist u.1 v.1 + (chain1DMetric L).dist u.2 v.2 =
      (chain1DMetric L).dist v.1 u.1 + (chain1DMetric L).dist v.2 u.2
    rw [(chain1DMetric L).dist_symm u.1 v.1, (chain1DMetric L).dist_symm u.2 v.2]
  dist_triangle u v w := by
    have h1 := (chain1DMetric L).dist_triangle u.1 v.1 w.1
    have h2 := (chain1DMetric L).dist_triangle u.2 v.2 w.2
    have hsum := locr_add_le_add h1 h2
    change le ((chain1DMetric L).dist u.1 w.1 + (chain1DMetric L).dist u.2 w.2)
      (((chain1DMetric L).dist u.1 v.1 + (chain1DMetric L).dist u.2 v.2) +
       ((chain1DMetric L).dist v.1 w.1 + (chain1DMetric L).dist v.2 w.2))
    rwa [show ((chain1DMetric L).dist u.1 v.1 + (chain1DMetric L).dist v.1 w.1) +
              ((chain1DMetric L).dist u.2 v.2 + (chain1DMetric L).dist v.2 w.2) =
              ((chain1DMetric L).dist u.1 v.1 + (chain1DMetric L).dist u.2 v.2) +
              ((chain1DMetric L).dist v.1 w.1 + (chain1DMetric L).dist v.2 w.2) by poly_ring_r] at hsum

/-- Complement of a grid subset `S`. -/
def complGrid {L : Nat} (S : GridSite L → Bool) : GridSite L → Bool :=
  fun p => !(S p)

/-- Number of `true` sites in row `r` of `S`. -/
def rowCard {L : Nat} (S : GridSite L → Bool) (r : Fin L) : Nat :=
  finCount (fun c : Fin L => S (r, c))

/-- Total cardinality `|S|` on the `L × L` grid. -/
def gridCard {L : Nat} (S : GridSite L → Bool) : Nat :=
  natFinSum (fun r : Fin L => rowCard S r)

/-- Horizontal cut edges in row `r`. -/
def rowHCut {L : Nat} (S : GridSite L → Bool) (r : Fin L) : Nat :=
  lineCutCount (fun c : Fin L => S (r, c))

/-- Vertical cut edges in column `c`. -/
def colVCut {L : Nat} (S : GridSite L → Bool) (c : Fin L) : Nat :=
  lineCutCount (fun r : Fin L => S (r, c))

/-- Total horizontal boundary edge count on the `L × L` grid. -/
def gridHCut {L : Nat} (S : GridSite L → Bool) : Nat :=
  natFinSum (fun r : Fin L => rowHCut S r)

/-- Total vertical boundary edge count on the `L × L` grid. -/
def gridVCut {L : Nat} (S : GridSite L → Bool) : Nat :=
  natFinSum (fun c : Fin L => colVCut S c)

/-- Total nearest-neighbor boundary cut count `hCut + vCut` on the `L × L` grid. -/
def gridCutCount {L : Nat} (S : GridSite L → Bool) : Nat :=
  gridHCut S + gridVCut S

/-- Decidable test whether row `r` is mixed (`0 < rowCard S r < L`). -/
def isMixedRow {L : Nat} (S : GridSite L → Bool) (r : Fin L) : Bool :=
  decide (0 < rowCard S r) && decide (rowCard S r < L)

theorem rowCard_le {L : Nat} (S : GridSite L → Bool) (r : Fin L) : rowCard S r ≤ L :=
  finCount_le_length (fun c => S (r, c))

theorem gridCard_le_sq {L : Nat} (S : GridSite L → Bool) : gridCard S ≤ L * L := by
  unfold gridCard
  calc natFinSum (fun r : Fin L => rowCard S r)
      ≤ natFinSum (fun _ : Fin L => L) := natFinSum_le (rowCard_le S)
    _ = L * L := natFinSum_const L

theorem gridCard_compl {L : Nat} (S : GridSite L → Bool) :
    gridCard (complGrid S) = L * L - gridCard S := by
  have hsum : gridCard (complGrid S) + gridCard S = L * L := by
    unfold gridCard
    rw [← natFinSum_add]
    calc natFinSum (fun r : Fin L => rowCard (complGrid S) r + rowCard S r)
        = natFinSum (fun _ : Fin L => L) :=
            natFinSum_congr (fun r => finCount_compl (fun c => S (r, c)))
      _ = L * L := natFinSum_const L
  omega

theorem gridCutCount_compl {L : Nat} (S : GridSite L → Bool) :
    gridCutCount (complGrid S) = gridCutCount S := by
  unfold gridCutCount gridHCut gridVCut rowHCut colVCut complGrid
  rw [natFinSum_congr (fun r => lineCutCount_compl (fun c => S (r, c))),
      natFinSum_congr (fun c => lineCutCount_compl (fun r => S (r, c)))]

theorem rowHCut_pos_of_mixed {L : Nat} (S : GridSite L → Bool) (r : Fin L)
    (h0 : 0 < rowCard S r) (hlt : rowCard S r < L) : 1 ≤ rowHCut S r := by
  obtain ⟨c1, hc1⟩ := exists_true_of_finCount_pos h0
  obtain ⟨c2, hc2⟩ := exists_false_of_finCount_lt hlt
  exact lineCutCount_pos_of_mixed c1 c2 hc1 hc2

/-- Row-by-row bound when no row is all-`true`: `gridCard S ≤ L * gridHCut S`. -/
private theorem gridCard_le_L_mul_hCut_of_no_full_row {L : Nat} (S : GridSite L → Bool)
    (hnoFull : ∀ r : Fin L, rowCard S r < L) :
    gridCard S ≤ L * gridHCut S := by
  unfold gridCard gridHCut
  rw [← natFinSum_mul_left L]
  apply natFinSum_le
  intro r
  by_cases hpos : 0 < rowCard S r
  · have hcut : 1 ≤ rowHCut S r := rowHCut_pos_of_mixed S r hpos (hnoFull r)
    calc rowCard S r ≤ L := Nat.le_of_lt (hnoFull r)
      _ = L * 1 := (Nat.mul_one L).symm
      _ ≤ L * rowHCut S r := Nat.mul_le_mul_left L hcut
  · have hz : rowCard S r = 0 := by omega
    rw [hz]; exact Nat.zero_le _

/-- Column-by-column bound when both an all-`true` row and an all-`false` row exist:
    every column has `≥ 1` vertical cut edge, so `L ≤ gridVCut S`. -/
theorem gridVCut_ge_L_of_full_and_empty_row {L : Nat} (S : GridSite L → Bool)
    (rFull rEmpty : Fin L) (hFull : rowCard S rFull = L) (hEmpty : rowCard S rEmpty = 0) :
    L ≤ gridVCut S := by
  have hallTrue : ∀ c : Fin L, S (rFull, c) = true := by
    intro c
    have hc0 : finCount (fun x : Fin L => !(S (rFull, x))) = 0 := by
      have hcomp := finCount_compl (fun x : Fin L => S (rFull, x))
      unfold rowCard at hFull; omega
    have hf := (finCount_eq_zero_iff _).mp hc0 c
    cases hs : S (rFull, c) with
    | false => rw [hs] at hf; exact absurd hf (by decide)
    | true => rfl
  have hallFalse : ∀ c : Fin L, S (rEmpty, c) = false :=
    (finCount_eq_zero_iff (fun x : Fin L => S (rEmpty, x))).mp hEmpty
  unfold gridVCut
  calc L = natFinSum (fun _ : Fin L => 1) := by rw [natFinSum_const, Nat.mul_one]
    _ ≤ natFinSum (fun c : Fin L => colVCut S c) :=
        natFinSum_le (fun c => lineCutCount_pos_of_mixed rFull rEmpty (hallTrue c) (hallFalse c))

/-- **Discrete 2D Grid Edge-Isoperimetric Inequality (`grid2D_isoperimetric_lower_bound`)**:
    Constructively (zero `Classical.choice`) for EVERY `L : Nat` and EVERY subset
    `S : GridSite L → Bool` on the `L × L` square lattice,
    `min(|S|, L^2 - |S|) ≤ L * gridCutCount S`. -/
theorem grid2D_isoperimetric_lower_bound {L : Nat} (S : GridSite L → Bool) :
    Nat.min (gridCard S) (L * L - gridCard S) ≤ L * gridCutCount S := by
  cases L with
  | zero => simp [gridCard, natFinSum]
  | succ n =>
      let L' := n + 1
      let fullPred : Fin L' → Bool := fun r => decide (rowCard S r = L')
      let emptyPred : Fin L' → Bool := fun r => decide (rowCard S r = 0)
      by_cases hFullPos : 0 < finCount fullPred
      · by_cases hEmptyPos : 0 < finCount emptyPred
        · obtain ⟨rF, hrF⟩ := exists_true_of_finCount_pos hFullPos
          obtain ⟨rE, hrE⟩ := exists_true_of_finCount_pos hEmptyPos
          have hv : L' ≤ gridVCut S :=
            gridVCut_ge_L_of_full_and_empty_row S rF rE
              (of_decide_eq_true hrF) (of_decide_eq_true hrE)
          have hcut : L' ≤ gridCutCount S := by unfold gridCutCount; omega
          have hsq : L' * L' ≤ L' * gridCutCount S := Nat.mul_le_mul_left L' hcut
          have hcard : gridCard S ≤ L' * L' := gridCard_le_sq S
          have hmin : Nat.min (gridCard S) (L' * L' - gridCard S) ≤ gridCard S :=
            Nat.min_le_left _ _
          exact Nat.le_trans hmin (Nat.le_trans hcard hsq)
        · have hnoEmpty : ∀ r : Fin L', rowCard S r ≠ 0 := by
            have hz : finCount emptyPred = 0 := by omega
            intro r hr0
            have hf := (finCount_eq_zero_iff emptyPred).mp hz r
            have ht : emptyPred r = true := decide_eq_true hr0
            rw [ht] at hf; cases hf
          have hnoFullCompl : ∀ r : Fin L', rowCard (complGrid S) r < L' := by
            intro r
            have hc : finCount (fun c : Fin L' => !(S (r, c))) +
                finCount (fun c : Fin L' => S (r, c)) = L' :=
              finCount_compl (fun c : Fin L' => S (r, c))
            have hpos_r : 0 < finCount (fun c : Fin L' => S (r, c)) :=
              Nat.pos_of_ne_zero (hnoEmpty r)
            change finCount (fun c : Fin L' => !(S (r, c))) < L'
            omega
          have hbound := gridCard_le_L_mul_hCut_of_no_full_row (complGrid S) hnoFullCompl
          rw [gridCard_compl] at hbound
          have hcut : L' * gridHCut (complGrid S) ≤ L' * gridCutCount S := by
            rw [← gridCutCount_compl S]
            exact Nat.mul_le_mul_left L' (Nat.le_add_right _ _)
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hbound hcut)
      · have hnoFull : ∀ r : Fin L', rowCard S r < L' := by
          have hz : finCount fullPred = 0 := by omega
          intro r
          have hle := rowCard_le S r
          have hne : rowCard S r ≠ L' := by
            intro heq
            have hf := (finCount_eq_zero_iff fullPred).mp hz r
            have ht : fullPred r = true := decide_eq_true heq
            rw [ht] at hf; cases hf
          omega
        have hbound := gridCard_le_L_mul_hCut_of_no_full_row S hnoFull
        have hcut : L' * gridHCut S ≤ L' * gridCutCount S :=
          Nat.mul_le_mul_left L' (Nat.le_add_right _ _)
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hbound hcut)

/-- **Row-Dichotomy Lower Bound (`grid2D_monochromatic_or_mixed_dichotomy`)**:
    For every non-empty proper subset `S` (`0 < gridCard S < L * L`), EITHER every row is
    monochromatic and `L ≤ gridCutCount S`, OR `m ≥ 1` rows are mixed with `m ≤ gridHCut S`. -/
theorem grid2D_monochromatic_or_mixed_dichotomy {L : Nat} (S : GridSite L → Bool)
    (hpos : 0 < gridCard S) (hlt : gridCard S < L * L) :
    (finCount (isMixedRow S) = 0 ∧ L ≤ gridVCut S ∧ L ≤ gridCutCount S) ∨
    (1 ≤ finCount (isMixedRow S) ∧ finCount (isMixedRow S) ≤ gridHCut S) := by
  by_cases hm : finCount (isMixedRow S) = 0
  · left
    have hnomix : ∀ r : Fin L, rowCard S r = 0 ∨ rowCard S r = L := by
      intro r
      have hf := (finCount_eq_zero_iff (isMixedRow S)).mp hm r
      have hle := rowCard_le S r
      by_cases hr0 : rowCard S r = 0
      · exact Or.inl hr0
      · by_cases hrL : rowCard S r = L
        · exact Or.inr hrL
        · have h1 : decide (0 < rowCard S r) = true := decide_eq_true_eq.mpr (by omega)
          have h2 : decide (rowCard S r < L) = true := decide_eq_true_eq.mpr (by omega)
          unfold isMixedRow at hf
          rw [h1, h2] at hf; cases hf
    have hexFull : ∃ r : Fin L, rowCard S r = L := by
      have hpos' : 0 < finCount (fun r : Fin L => decide (rowCard S r = L)) := by
        by_cases hc : 0 < finCount (fun r : Fin L => decide (rowCard S r = L))
        · exact hc
        · have hz : ∀ r : Fin L, rowCard S r = 0 := by
            intro r
            rcases hnomix r with h0 | hL
            · exact h0
            · have hf := (finCount_eq_zero_iff (fun r : Fin L => decide (rowCard S r = L))).mp
                (by omega) r
              have ht : decide (rowCard S r = L) = true := decide_eq_true_eq.mpr hL
              rw [ht] at hf; cases hf
          have hcard0 : gridCard S = 0 := by
            unfold gridCard
            rw [natFinSum_congr hz, natFinSum_const, Nat.mul_zero]
          omega
      obtain ⟨r, hr⟩ := exists_true_of_finCount_pos hpos'
      exact ⟨r, decide_eq_true_eq.mp hr⟩
    have hexEmpty : ∃ r : Fin L, rowCard S r = 0 := by
      clear hexFull
      have hpos' : 0 < finCount (fun r : Fin L => decide (rowCard S r = 0)) := by
        by_cases hc : 0 < finCount (fun r : Fin L => decide (rowCard S r = 0))
        · exact hc
        · have hallL : ∀ r : Fin L, rowCard S r = L := by
            intro r
            rcases hnomix r with h0 | hL
            · have hf := (finCount_eq_zero_iff (fun r : Fin L => decide (rowCard S r = 0))).mp
                (by omega) r
              have ht : decide (rowCard S r = 0) = true := decide_eq_true_eq.mpr h0
              rw [ht] at hf; cases hf
            · exact hL
          have hcardL : gridCard S = L * L := by
            unfold gridCard
            rw [natFinSum_congr hallL, natFinSum_const]
          omega
      obtain ⟨r, hr⟩ := exists_true_of_finCount_pos hpos'
      exact ⟨r, decide_eq_true_eq.mp hr⟩
    obtain ⟨rF, hrF⟩ := hexFull
    obtain ⟨rE, hrE⟩ := hexEmpty
    have hv := gridVCut_ge_L_of_full_and_empty_row S rF rE hrF hrE
    exact ⟨hm, hv, by unfold gridCutCount; omega⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [finCount_eq_natFinSum]
    unfold gridHCut
    apply natFinSum_le
    intro r
    cases hmr : isMixedRow S r
    · exact Nat.zero_le _
    · simp only [↓reduceIte]
      unfold isMixedRow at hmr
      obtain ⟨h0, hl⟩ := Bool.and_eq_true_iff.mp hmr
      exact rowHCut_pos_of_mixed S r (decide_eq_true_eq.mp h0) (decide_eq_true_eq.mp hl)

/-- Canonical top-half slab `r < K` on the `(2 * K) × (2 * K)` grid. -/
def topHalfGrid (K : Nat) : GridSite (2 * K) → Bool :=
  fun p => decide (p.1.val < K)

theorem topHalfGrid_card_and_cut {K : Nat} (hK : 1 ≤ K) :
    gridCard (topHalfGrid K) = 2 * K * K ∧
    gridCutCount (topHalfGrid K) = 2 * K := by
  have hrowCard : ∀ r : Fin (2 * K),
      rowCard (topHalfGrid K) r = if r.val < K then 2 * K else 0 := by
    intro r
    unfold rowCard topHalfGrid
    by_cases hr : r.val < K
    · rw [show (fun c : Fin (2 * K) => decide (r.val < K)) = (fun _ => true) from
        funext (fun _ => decide_eq_true hr)]
      have hc := finCount_compl (fun _ : Fin (2 * K) => true)
      have hz : finCount (fun _ : Fin (2 * K) => !true) = 0 :=
        (finCount_eq_zero_iff _).mpr (fun _ => rfl)
      simp only [hr, ↓reduceIte]; omega
    · rw [show (fun c : Fin (2 * K) => decide (r.val < K)) = (fun _ => false) from
        funext (fun _ => decide_eq_false hr)]
      simp only [hr, ↓reduceIte]
      exact (finCount_eq_zero_iff _).mpr (fun _ => rfl)
  have hcard : gridCard (topHalfGrid K) = 2 * K * K := by
    unfold gridCard
    have hcongr : (fun r : Fin (2 * K) => rowCard (topHalfGrid K) r) =
        (fun r : Fin (2 * K) => (2 * K) * (if decide (r.val ≤ K - 1) then 1 else 0)) := by
      funext r; rw [hrowCard r]
      by_cases hr : r.val < K
      · have hr' : r.val ≤ K - 1 := by omega
        simp [hr, hr']
      · have hr' : ¬ (r.val ≤ K - 1) := by omega
        simp [hr, hr']
    rw [hcongr, natFinSum_mul_left, ← finCount_eq_natFinSum]
    change (2 * K) * finCount (prefixCut1D (N := 2 * K) (K - 1)) = 2 * K * K
    rw [finCount_prefixCut1D (by omega), show K - 1 + 1 = K by omega]
  have hhcut : gridHCut (topHalfGrid K) = 0 := by
    unfold gridHCut
    have hz : ∀ r : Fin (2 * K), rowHCut (topHalfGrid K) r = 0 := by
      intro r; unfold rowHCut topHalfGrid
      obtain ⟨m, hm⟩ : ∃ m, 2 * K = m + 1 := ⟨2 * K - 1, by omega⟩
      revert r
      rw [hm]
      intro r
      simp only [lineCutCount]
      exact (finCount_eq_zero_iff _).mpr (fun _ => by simp [xor])
    rw [natFinSum_congr hz, natFinSum_const, Nat.mul_zero]
  have hvcut : gridVCut (topHalfGrid K) = 2 * K := by
    unfold gridVCut
    have hcol : ∀ c : Fin (2 * K), colVCut (topHalfGrid K) c = 1 := by
      intro c; unfold colVCut topHalfGrid
      obtain ⟨m, hm⟩ : ∃ m, 2 * K = m + 1 := ⟨2 * K - 1, by omega⟩
      have hfn : ∀ (L : Nat) (hL : 2 ≤ L) (k : Nat) (hk : 1 ≤ k) (hkL : k < L),
          lineCutCount (fun r : Fin L => decide (r.val < k)) = 1 := by
        intro L hL k hk hkL
        cases L with
        | zero => omega
        | succ M =>
            have heq : (fun r : Fin (M + 1) => decide (r.val < k)) =
                prefixCut1D (N := M + 1) (k - 1) := by
              funext r; unfold prefixCut1D
              by_cases h1 : r.val < k
              · simp [h1, show r.val ≤ k - 1 by omega]
              · simp [h1, show ¬ (r.val ≤ k - 1) by omega]
            rw [heq]
            exact chain1D_prefix_cut_eq_one (by omega)
      exact hfn (2 * K) (by omega) K hK (by omega)
    rw [natFinSum_congr hcol, natFinSum_const, Nat.mul_one]
  exact ⟨hcard, by unfold gridCutCount; rw [hhcut, hvcut, Nat.zero_add]⟩

/-- **`grid2D_balanced_cut_lower_bound`**:
    1. For EVERY subset `S : GridSite (2 * K) → Bool` (`K ≥ 1`) of exact balanced size
       `gridCard S = 2 * K * K` (`= L^2 / 2`), `K ≤ gridCutCount S` (`= L / 2`);
    2. For EVERY row-monochromatic proper cut (`0 < gridCard S < L * L`), `L ≤ gridCutCount S`;
    3. `topHalfGrid K` achieves balanced cardinality `2 * K * K` with cut size `2 * K = L`;
    4. By contrast, on the `4 * K^2`-site 1D chain, the balanced prefix bisection of size
       `2 * K * K` cuts **exact `1`** wire! -/
theorem grid2D_balanced_cut_lower_bound {K : Nat} (hK : 1 ≤ K) :
    (∀ S : GridSite (2 * K) → Bool, gridCard S = 2 * K * K → K ≤ gridCutCount S) ∧
    (∀ (L : Nat) (S : GridSite L → Bool),
      0 < gridCard S → gridCard S < L * L → finCount (isMixedRow S) = 0 → L ≤ gridCutCount S) ∧
    (gridCard (topHalfGrid K) = 2 * K * K ∧ gridCutCount (topHalfGrid K) = 2 * K) ∧
    (finCount (prefixCut1D (N := (2 * K) * (2 * K)) (2 * K * K - 1)) = 2 * K * K ∧
     lineCutCount (prefixCut1D (N := (2 * K) * (2 * K)) (2 * K * K - 1)) = 1) := by
  refine ⟨?_, ?_, topHalfGrid_card_and_cut hK, ?_⟩
  · intro S hcard
    have hiso := grid2D_isoperimetric_lower_bound S
    have h4 : (2 * K) * (2 * K) = 2 * K * K + 2 * K * K := by
      calc (2 * K) * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K (2 * K)
        _ = 2 * (2 * (K * K)) := by rw [Nat.mul_left_comm K 2 K]
        _ = 2 * (2 * K * K) := by rw [Nat.mul_assoc 2 K K]
        _ = 2 * K * K + 2 * K * K := Nat.two_mul _
    have hcomp : (2 * K) * (2 * K) - 2 * K * K = 2 * K * K := by omega
    have hmin_self : Nat.min (2 * K * K) (2 * K * K) = 2 * K * K := by
      simp
    rw [hcard, hcomp, hmin_self] at hiso
    have hmul : (2 * K) * K ≤ (2 * K) * gridCutCount S := hiso
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · intro L S hpos hlt hm0
    rcases grid2D_monochromatic_or_mixed_dichotomy S hpos hlt with ⟨_, _, hge⟩ | ⟨h1, _⟩
    · exact hge
    · omega
  · have h4 : (2 * K) * (2 * K) = 2 * K * K + 2 * K * K := by
      calc (2 * K) * (2 * K) = 2 * (K * (2 * K)) := Nat.mul_assoc 2 K (2 * K)
        _ = 2 * (2 * (K * K)) := by rw [Nat.mul_left_comm K 2 K]
        _ = 2 * (2 * K * K) := by rw [Nat.mul_assoc 2 K K]
        _ = 2 * K * K + 2 * K * K := Nat.two_mul _
    have hkk : 1 ≤ K * K := by simpa using Nat.mul_le_mul hK hK
    have h2kk : 2 ≤ 2 * K * K := by rw [Nat.mul_assoc]; omega
    constructor
    · rw [finCount_prefixCut1D (by omega), show 2 * K * K - 1 + 1 = 2 * K * K by omega]
    · obtain ⟨M, hM⟩ : ∃ M, (2 * K) * (2 * K) = M + 1 := ⟨(2 * K) * (2 * K) - 1, by omega⟩
      rw [hM]
      exact chain1D_prefix_cut_eq_one (by omega)

/-- **1D Planar Matchgate (`VBP`/`Det`) vs. 2D Bosonic Grid (`VNP`/`BQP`) Synthesis**:
    Combines 1D `O(1)` prefix cut width + fermionic `fSWAP` matchgate Pfaffian closure
    (`KoszulGoI.fswap_is_matchgate`) against 2D `Ω(L)` balanced grid boundary + bosonic `SWAP`/`CZ`
    matchgate violation (`KoszulGoI.bosonic_swap_breaks_matchgate`). -/
theorem matchgate_1D_vs_grid_2D_crossing_synthesis {R : Type} [LinearOrderedCommRing R]
    {K : Nat} (hK : 1 ≤ K) :
    IsMatchgate (fSWAP (R := R)) ∧
    (¬ IsMatchgate (bosonicSWAP (R := R)) ∧ ¬ IsMatchgate (czGate4 (R := R))) ∧
    lineCutCount (prefixCut1D (N := (2 * K) * (2 * K)) (2 * K * K - 1)) = 1 ∧
    (∀ S : GridSite (2 * K) → Bool, gridCard S = 2 * K * K → K ≤ gridCutCount S) :=
  ⟨(fswap_is_matchgate (R := R)).2.2,
   bosonic_swap_breaks_matchgate (R := R),
   (grid2D_balanced_cut_lower_bound hK).2.2.2.2,
   (grid2D_balanced_cut_lower_bound hK).1⟩

/-! ### Part 3: Permanent vs. Determinant & Boolean Idempotence (`x^2 = x`) Shield -/

/-- Minor submatrix alias matching `eraseRowCol A r0 c0` from `PositivMonotone.lean`. -/
abbrev minorMat {n : Nat} {R : Type} (r0 c0 : Fin (n + 1)) (A : Mat (n + 1) (n + 1) R) :
    Mat n n R :=
  eraseRowCol A r0 c0

/-- Exact `N × N` matrix permanent via Laplace expansion along row `0`, dual to `matDet`
    with all permutation signs set to `+1`. -/
def matPerm {R : Type} [Zero R] [One R] [Add R] [Mul R] : {N : Nat} → Mat N N R → R
  | 0, _ => 1
  | n + 1, A => finSum (fun j : Fin (n + 1) => A 0 j * matPerm (minorMat 0 j A))

/-- Concrete characteristic-2 field `GF(2)` instantiating `CommRingOps` with `1 + 1 = 0`. -/
structure GF2Ring where
  bit : Bool
  deriving DecidableEq, Repr

namespace GF2Ring

instance : Zero GF2Ring := ⟨⟨false⟩⟩
instance : One GF2Ring := ⟨⟨true⟩⟩
instance : Add GF2Ring := ⟨fun a b => ⟨xor a.bit b.bit⟩⟩
instance : Neg GF2Ring := ⟨fun a => a⟩
instance : Sub GF2Ring := ⟨fun a b => ⟨xor a.bit b.bit⟩⟩
instance : Mul GF2Ring := ⟨fun a b => ⟨a.bit && b.bit⟩⟩

instance : CommRingOps GF2Ring where
  add_comm := fun ⟨a⟩ ⟨b⟩ => by cases a <;> cases b <;> rfl
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun ⟨a⟩ => by cases a <;> rfl
  add_neg := fun ⟨a⟩ => by cases a <;> rfl
  sub_eq_add_neg := fun _ _ => rfl
  mul_comm := fun ⟨a⟩ ⟨b⟩ => by cases a <;> cases b <;> rfl
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun ⟨a⟩ => by cases a <;> rfl
  left_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => by cases a <;> cases b <;> cases c <;> rfl

theorem two_eq_zero : (1 + 1 : GF2Ring) = 0 := rfl

end GF2Ring

section PermVsDet

variable {R : Type} [CommRingOps R]

@[simp] theorem matPerm_zero (A : Mat 0 0 R) : matPerm A = 1 := rfl

theorem matPerm_one (A : Mat 1 1 R) : matPerm A = A 0 0 := by
  simp only [matPerm, finSum, Fin.last_zero]
  change 0 + A 0 0 * 1 = A 0 0
  poly_ring_r

theorem matPerm_two (A : Mat 2 2 R) : matPerm A = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  conv => lhs; unfold matPerm
  rw [finSum_succ, finSum_succ]
  have hf0 : finSum (fun i : Fin 0 =>
      A 0 i.succ.succ * matPerm (minorMat 0 i.succ.succ A)) = 0 := rfl
  rw [hf0, add_zero, matPerm_one, matPerm_one]
  have he0 : minorMat 0 0 A 0 0 = A 1 1 := rfl
  have he1 : minorMat 0 1 A 0 0 = A 1 0 := rfl
  have hs01 : ((0 : Fin 1).succ : Fin 2) = 1 := rfl
  simp only [hs01, he0, he1]

theorem matPerm_three (A : Mat 3 3 R) :
    matPerm A =
      A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
  conv => lhs; unfold matPerm
  rw [finSum_succ, finSum_succ, finSum_succ]
  have hf0 : finSum (fun i : Fin 0 =>
      A 0 i.succ.succ.succ * matPerm (minorMat 0 i.succ.succ.succ A)) = 0 := rfl
  rw [hf0, add_zero, matPerm_two, matPerm_two, matPerm_two]
  have hs1 : ((0 : Fin 2).succ : Fin 3) = 1 := rfl
  have hs2 : ((0 : Fin 1).succ.succ : Fin 3) = 2 := rfl
  simp only [hs1, hs2]
  change A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
    (A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
     A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0)) = _
  poly_ring_r

theorem matDet_three (A : Mat 3 3 R) :
    matDet A =
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) := by
  conv => lhs; unfold matDet
  rw [finSum_succ, finSum_succ, finSum_succ]
  have hf0 : finSum (fun i : Fin 0 =>
      altSign i.succ.succ.succ.val * A 0 i.succ.succ.succ *
        matDet (eraseRowCol A 0 i.succ.succ.succ)) = 0 := rfl
  rw [hf0, add_zero, matDet_two, matDet_two, matDet_two]
  have hs1 : ((0 : Fin 2).succ : Fin 3) = 1 := rfl
  have hs2 : ((0 : Fin 1).succ.succ : Fin 3) = 2 := rfl
  simp only [hs1, hs2]
  change 1 * A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) +
    (-1 * A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
     1 * A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) = _
  poly_ring_r

theorem matPerm_lowerTriangular_unit : {N : Nat} → (L : Mat N N R) →
    (∀ i : Fin N, L i i = 1) → (∀ i j : Fin N, i.val < j.val → L i j = 0) → matPerm L = 1
  | 0, _, _, _ => rfl
  | n + 1, L, hdiag, hupper => by
      unfold matPerm; rw [finSum_succ, hdiag 0]
      have herase : matPerm (minorMat 0 0 L) = 1 :=
        matPerm_lowerTriangular_unit (minorMat 0 0 L)
          (fun i => by simp [minorMat, eraseRowCol, skipIdx_zero, hdiag i.succ])
          (fun i j hij => by
            simp only [minorMat, eraseRowCol, skipIdx_zero]
            exact hupper i.succ j.succ (Nat.succ_lt_succ hij))
      have htail : finSum (fun k : Fin n => L 0 k.succ * matPerm (minorMat 0 k.succ L)) = 0 :=
        finSum_eq_zero (fun k => by rw [hupper 0 k.succ (Nat.succ_pos k.val), zero_mul])
      rw [herase, htail]; poly_ring_r

theorem matPerm_id (N : Nat) : matPerm (matId N : Mat N N R) = 1 :=
  matPerm_lowerTriangular_unit (matId N)
    (fun i => by simp [matId])
    (fun i j hij => by simp [matId, show i ≠ j from fun h => Nat.ne_of_lt hij (congrArg Fin.val h)])

/-- **Characteristic-2 Permanent-Determinant Collapse (`matPerm_eq_matDet_of_char_two`)**:
    Over EVERY `CommRingOps R` with `(1 + 1 : R) = 0`, `matPerm A = matDet A` for all `N` and `A`. -/
theorem matPerm_eq_matDet_of_char_two (htwo : (1 + 1 : R) = 0) :
    {N : Nat} → (A : Mat N N R) → matPerm A = matDet A
  | 0, _ => rfl
  | n + 1, A => by
      have hneg1 : (-1 : R) = 1 := by
        apply add_left_cancel (a := (1 : R))
        rw [add_neg, htwo]
      have halt : ∀ k : Nat, (altSign k : R) = 1 := by
        intro k; unfold altSign
        split
        · rfl
        · exact hneg1
      unfold matPerm matDet
      apply finSum_congr
      intro j
      rw [halt j.val, one_mul, matPerm_eq_matDet_of_char_two htwo (eraseRowCol A 0 j)]

/-- Concrete instantiation over `GF2Ring`. -/
theorem matPerm_eq_matDet_gf2 {N : Nat} (A : Mat N N GF2Ring) : matPerm A = matDet A :=
  matPerm_eq_matDet_of_char_two GF2Ring.two_eq_zero A

/-- Structural factorial `N!`. -/
def natFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFactorial n

theorem natFactorial_pos : (N : Nat) → 0 < natFactorial N
  | 0 => Nat.succ_pos 0
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (natFactorial_pos n)

/-- All-ones `N × N` matrix `J_N`. -/
def allOnesMat (N : Nat) {S : Type} [One S] : Mat N N S :=
  fun _ _ => 1

/-- **Symmetric / Rank-1 Permanent Collapse (`matPerm_allOnes_eq_factorial`)**:
    Evaluating the `N!`-monomial permanent polynomial on constant `1`s yields `N!`. -/
theorem matPerm_allOnes_eq_factorial : {N : Nat} →
    matPerm (allOnesMat N : Mat N N R) = natCast (natFactorial N)
  | 0 => natCast_one.symm
  | n + 1 => by
      unfold matPerm
      have hminor : ∀ j : Fin (n + 1), minorMat 0 j (allOnesMat (n + 1) : Mat (n + 1) (n + 1) R) =
          allOnesMat n := fun _ => rfl
      have hcongr : (fun j : Fin (n + 1) =>
          (allOnesMat (n + 1) : Mat (n + 1) (n + 1) R) 0 j *
            matPerm (minorMat 0 j (allOnesMat (n + 1)))) =
          (fun _ : Fin (n + 1) => (natCast (natFactorial n) : R)) := by
        funext j
        rw [hminor j, matPerm_allOnes_eq_factorial]
        exact one_mul _
      rw [hcongr, finSum_const, ← natCast_mul]
      rfl

/-- All-ones determinant vanishes for every dimension `m + 2 ≥ 2`. -/
theorem matDet_allOnes_eq_zero (m : Nat) :
    matDet (allOnesMat (m + 2) : Mat (m + 2) (m + 2) R) = 0 :=
  matDet_eq_zero_of_row_eq (allOnesMat (m + 2)) (r := 0) (i := 1)
    (fun h => by have hv := congrArg Fin.val h; simp at hv) rfl

/-- Entrywise (Hadamard) matrix product `(S ⊙ A)_{i, j} = S_{i, j} * A_{i, j}`. -/
def hadamardMul {m n : Nat} (S A : Mat m n R) : Mat m n R :=
  fun i j => S i j * A i j

/-- Pólya's `2 × 2` signing `[[1, -1], [1, 1]]`: for `2 × 2` (planar `K_{2,2} = C_4`),
    `matPerm A` DOES equal `matDet (poylaSign2 ⊙ A)`. -/
def polyaSign2 : Mat 2 2 R :=
  fun i j => if i.val = 0 ∧ j.val = 1 then -1 else 1

theorem polya_2x2_signed_det_eq_perm (A : Mat 2 2 R) :
    matDet (hadamardMul polyaSign2 A) = matPerm A := by
  rw [matDet_two, matPerm_two]
  unfold hadamardMul polyaSign2
  change (1 * A 0 0) * (1 * A 1 1) - (-1 * A 0 1) * (1 * A 1 0) =
    A 0 0 * A 1 1 + A 0 1 * A 1 0
  poly_ring_r

end PermVsDet

section OrderedPermSeparation

/-- Universal separation `matPerm J_{m+2} ≠ matDet J_{m+2}` over ANY `LinearOrderedCommRing`. -/
theorem matPerm_ne_matDet_allOnes_ordered {R : Type} [LinearOrderedCommRing R] (m : Nat) :
    matPerm (allOnesMat (m + 2) : Mat (m + 2) (m + 2) R) ≠
      matDet (allOnesMat (m + 2) : Mat (m + 2) (m + 2) R) := by
  rw [matPerm_allOnes_eq_factorial, matDet_allOnes_eq_zero]
  have hpos : (0 : R) < natCast (natFactorial (m + 2)) :=
    locr_natCast_pos (natFactorial_pos (m + 2))
  exact (ne_of_lt hpos).symm

/-- **`matPerm_ne_matDet_int_2x2`**: Over `Int` and `DyadicQ`, `matPerm J_2 = 2 ≠ 0 = matDet J_2`. -/
theorem matPerm_ne_matDet_int_2x2 :
    matPerm (allOnesMat 2 : Mat 2 2 Int) = 2 ∧
    matDet (allOnesMat 2 : Mat 2 2 Int) = 0 ∧
    matPerm (allOnesMat 2 : Mat 2 2 Int) ≠ matDet (allOnesMat 2 : Mat 2 2 Int) ∧
    matPerm (allOnesMat 2 : Mat 2 2 DyadicQ) = intCast 2 ∧
    matDet (allOnesMat 2 : Mat 2 2 DyadicQ) = 0 ∧
    matPerm (allOnesMat 2 : Mat 2 2 DyadicQ) ≠ matDet (allOnesMat 2 : Mat 2 2 DyadicQ) := by
  refine ⟨by decide, by decide, by decide, ?_, matDet_allOnes_eq_zero 0,
    matPerm_ne_matDet_allOnes_ordered 0⟩
  rw [matPerm_allOnes_eq_factorial]; rfl

/-- **`matPerm_ne_matDet_int_3x3`**: Over `Int` and `DyadicQ`, `matPerm J_3 = 6 ≠ 0 = matDet J_3`. -/
theorem matPerm_ne_matDet_int_3x3 :
    matPerm (allOnesMat 3 : Mat 3 3 Int) = 6 ∧
    matDet (allOnesMat 3 : Mat 3 3 Int) = 0 ∧
    matPerm (allOnesMat 3 : Mat 3 3 Int) ≠ matDet (allOnesMat 3 : Mat 3 3 Int) ∧
    matPerm (allOnesMat 3 : Mat 3 3 DyadicQ) = intCast 6 ∧
    matDet (allOnesMat 3 : Mat 3 3 DyadicQ) = 0 ∧
    matPerm (allOnesMat 3 : Mat 3 3 DyadicQ) ≠ matDet (allOnesMat 3 : Mat 3 3 DyadicQ) := by
  refine ⟨by decide, by decide, by decide, ?_, matDet_allOnes_eq_zero 1,
    matPerm_ne_matDet_allOnes_ordered 1⟩
  rw [matPerm_allOnes_eq_factorial]; rfl

/-- Lift a Boolean `{0, 1}` matrix into any ring `R`. -/
def boolMat {m n : Nat} {R : Type} [Zero R] [One R] (B : Mat m n Bool) : Mat m n R :=
  fun i j => if B i j then 1 else 0

/-- **Pólya's `3 × 3` (`K_{3,3}`) Permanent-vs-Determinant Obstruction
    (`polya_3x3_no_hadamard_det_eq_perm`)**:
    Over ANY `LinearOrderedCommRing R`, NO entrywise multiplier mask `S : Mat 3 3 R` can make
    `matDet (S ⊙ B) = matPerm B` hold even across the six `{0, 1}` Boolean permutation matrices! -/
theorem polya_3x3_no_hadamard_det_eq_perm {R : Type} [LinearOrderedCommRing R]
    (S : Mat 3 3 R) :
    ¬ (∀ B : Mat 3 3 Bool, matDet (hadamardMul S (boolMat B)) = matPerm (boolMat (R := R) B)) := by
  intro hall
  let pId : Mat 3 3 Bool := fun i j => decide (i = j)
  let pC1 : Mat 3 3 Bool := fun i j => decide ((i.val + 1) % 3 = j.val)
  let pC2 : Mat 3 3 Bool := fun i j => decide ((i.val + 2) % 3 = j.val)
  let pS01 : Mat 3 3 Bool := fun i j =>
    decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 2))
  let pS12 : Mat 3 3 Bool := fun i j =>
    decide ((i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1))
  let pS02 : Mat 3 3 Bool := fun i j =>
    decide ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 0))
  have hd_id : matDet (hadamardMul S (boolMat pId)) = S 0 0 * S 1 1 * S 2 2 := by
    rw [matDet_three]; unfold hadamardMul boolMat pId
    change (S 0 0 * 1) * ((S 1 1 * 1) * (S 2 2 * 1) - (S 1 2 * 0) * (S 2 1 * 0)) -
      (S 0 1 * 0) * ((S 1 0 * 0) * (S 2 2 * 1) - (S 1 2 * 0) * (S 2 0 * 0)) +
      (S 0 2 * 0) * ((S 1 0 * 0) * (S 2 1 * 0) - (S 1 1 * 1) * (S 2 0 * 0)) = _
    poly_ring_r
  have hp_id : matPerm (boolMat (R := R) pId) = 1 := by
    rw [matPerm_three]; unfold boolMat pId
    change (1 : R) * (1 * 1 + 0 * 0) + 0 * (0 * 1 + 0 * 0) + 0 * (0 * 0 + 1 * 0) = 1
    poly_ring_r
  have hd_c1 : matDet (hadamardMul S (boolMat pC1)) = S 0 1 * S 1 2 * S 2 0 := by
    rw [matDet_three]; unfold hadamardMul boolMat pC1
    change (S 0 0 * 0) * ((S 1 1 * 0) * (S 2 2 * 0) - (S 1 2 * 1) * (S 2 1 * 0)) -
      (S 0 1 * 1) * ((S 1 0 * 0) * (S 2 2 * 0) - (S 1 2 * 1) * (S 2 0 * 1)) +
      (S 0 2 * 0) * ((S 1 0 * 0) * (S 2 1 * 0) - (S 1 1 * 0) * (S 2 0 * 1)) = _
    poly_ring_r
  have hp_c1 : matPerm (boolMat (R := R) pC1) = 1 := by
    rw [matPerm_three]; unfold boolMat pC1
    change (0 : R) * (0 * 0 + 1 * 0) + 1 * (0 * 0 + 1 * 1) + 0 * (0 * 0 + 0 * 1) = 1
    poly_ring_r
  have hd_c2 : matDet (hadamardMul S (boolMat pC2)) = S 0 2 * S 1 0 * S 2 1 := by
    rw [matDet_three]; unfold hadamardMul boolMat pC2
    change (S 0 0 * 0) * ((S 1 1 * 0) * (S 2 2 * 0) - (S 1 2 * 0) * (S 2 1 * 1)) -
      (S 0 1 * 0) * ((S 1 0 * 1) * (S 2 2 * 0) - (S 1 2 * 0) * (S 2 0 * 0)) +
      (S 0 2 * 1) * ((S 1 0 * 1) * (S 2 1 * 1) - (S 1 1 * 0) * (S 2 0 * 0)) = _
    poly_ring_r
  have hp_c2 : matPerm (boolMat (R := R) pC2) = 1 := by
    rw [matPerm_three]; unfold boolMat pC2
    change (0 : R) * (0 * 0 + 0 * 1) + 0 * (1 * 0 + 0 * 0) + 1 * (1 * 1 + 0 * 0) = 1
    poly_ring_r
  have hd_s01 : matDet (hadamardMul S (boolMat pS01)) = -(S 0 1 * S 1 0 * S 2 2) := by
    rw [matDet_three]; unfold hadamardMul boolMat pS01
    change (S 0 0 * 0) * ((S 1 1 * 0) * (S 2 2 * 1) - (S 1 2 * 0) * (S 2 1 * 0)) -
      (S 0 1 * 1) * ((S 1 0 * 1) * (S 2 2 * 1) - (S 1 2 * 0) * (S 2 0 * 0)) +
      (S 0 2 * 0) * ((S 1 0 * 1) * (S 2 1 * 0) - (S 1 1 * 0) * (S 2 0 * 0)) = _
    poly_ring_r
  have hp_s01 : matPerm (boolMat (R := R) pS01) = 1 := by
    rw [matPerm_three]; unfold boolMat pS01
    change (0 : R) * (0 * 1 + 0 * 0) + 1 * (1 * 1 + 0 * 0) + 0 * (1 * 0 + 0 * 0) = 1
    poly_ring_r
  have hd_s12 : matDet (hadamardMul S (boolMat pS12)) = -(S 0 0 * S 1 2 * S 2 1) := by
    rw [matDet_three]; unfold hadamardMul boolMat pS12
    change (S 0 0 * 1) * ((S 1 1 * 0) * (S 2 2 * 0) - (S 1 2 * 1) * (S 2 1 * 1)) -
      (S 0 1 * 0) * ((S 1 0 * 0) * (S 2 2 * 0) - (S 1 2 * 1) * (S 2 0 * 0)) +
      (S 0 2 * 0) * ((S 1 0 * 0) * (S 2 1 * 1) - (S 1 1 * 0) * (S 2 0 * 0)) = _
    poly_ring_r
  have hp_s12 : matPerm (boolMat (R := R) pS12) = 1 := by
    rw [matPerm_three]; unfold boolMat pS12
    change (1 : R) * (0 * 0 + 1 * 1) + 0 * (0 * 0 + 1 * 0) + 0 * (0 * 1 + 0 * 0) = 1
    poly_ring_r
  have hd_s02 : matDet (hadamardMul S (boolMat pS02)) = -(S 0 2 * S 1 1 * S 2 0) := by
    rw [matDet_three]; unfold hadamardMul boolMat pS02
    change (S 0 0 * 0) * ((S 1 1 * 1) * (S 2 2 * 0) - (S 1 2 * 0) * (S 2 1 * 0)) -
      (S 0 1 * 0) * ((S 1 0 * 0) * (S 2 2 * 0) - (S 1 2 * 0) * (S 2 0 * 1)) +
      (S 0 2 * 1) * ((S 1 0 * 0) * (S 2 1 * 0) - (S 1 1 * 1) * (S 2 0 * 1)) = _
    poly_ring_r
  have hp_s02 : matPerm (boolMat (R := R) pS02) = 1 := by
    rw [matPerm_three]; unfold boolMat pS02
    change (0 : R) * (1 * 0 + 0 * 0) + 0 * (0 * 0 + 0 * 1) + 1 * (0 * 0 + 1 * 1) = 1
    poly_ring_r
  have e1 : S 0 0 * S 1 1 * S 2 2 = 1 := hd_id.symm.trans ((hall pId).trans hp_id)
  have e2 : S 0 1 * S 1 2 * S 2 0 = 1 := hd_c1.symm.trans ((hall pC1).trans hp_c1)
  have e3 : S 0 2 * S 1 0 * S 2 1 = 1 := hd_c2.symm.trans ((hall pC2).trans hp_c2)
  have o1 : -(S 0 1 * S 1 0 * S 2 2) = 1 := hd_s01.symm.trans ((hall pS01).trans hp_s01)
  have o2 : -(S 0 0 * S 1 2 * S 2 1) = 1 := hd_s12.symm.trans ((hall pS12).trans hp_s12)
  have o3 : -(S 0 2 * S 1 1 * S 2 0) = 1 := hd_s02.symm.trans ((hall pS02).trans hp_s02)
  have heven : (S 0 0 * S 1 1 * S 2 2) * (S 0 1 * S 1 2 * S 2 0) * (S 0 2 * S 1 0 * S 2 1) = 1 := by
    rw [e1, e2, e3, mul_one, mul_one]
  have hodd : (-(S 0 1 * S 1 0 * S 2 2)) * (-(S 0 0 * S 1 2 * S 2 1)) *
      (-(S 0 2 * S 1 1 * S 2 0)) = 1 := by
    rw [o1, o2, o3, mul_one, mul_one]
  have hsum_id : (S 0 0 * S 1 1 * S 2 2) * (S 0 1 * S 1 2 * S 2 0) * (S 0 2 * S 1 0 * S 2 1) +
      (-(S 0 1 * S 1 0 * S 2 2)) * (-(S 0 0 * S 1 2 * S 2 1)) *
        (-(S 0 2 * S 1 1 * S 2 0)) = 0 := by
    poly_ring_r
  rw [heven, hodd] at hsum_id
  have h2pos : (0 : R) < (1 : R) + 1 := add_pos zero_lt_one zero_lt_one
  exact ne_of_lt h2pos hsum_id.symm

end OrderedPermSeparation

/-! #### Formal Multivariate Polynomials vs. Boolean Hypercube (`x^2 = x`) Quotient -/

/-- Formal `n`-variate polynomial of individual degree `≤ d` over `R`:
    table of monomial coefficients indexed by exponent vectors `Fin n → Fin (d + 1)`. -/
abbrev FormalPoly (n d : Nat) (R : Type) : Type :=
  (Fin n → Fin (d + 1)) → R

/-- Structural iterated sum over all `(d + 1)^n` multi-indices `Fin n → Fin (d + 1)`. -/
def multiIdxSum {R : Type} [Zero R] [Add R] (d : Nat) :
    {n : Nat} → ((Fin n → Fin (d + 1)) → R) → R
  | 0, F => F (fun i => i.elim0)
  | n + 1, F =>
      finSum (fun e0 : Fin (d + 1) =>
        multiIdxSum d (fun rest : Fin n → Fin (d + 1) => F (Fin.cases e0 rest)))

/-- Structural Boolean support counter over all `(d + 1)^n` multi-indices. -/
def multiIdxCount (d : Nat) : {n : Nat} → ((Fin n → Fin (d + 1)) → Bool) → Nat
  | 0, p => if p (fun i => i.elim0) then 1 else 0
  | n + 1, p =>
      natFinSum (fun e0 : Fin (d + 1) =>
        multiIdxCount d (fun rest : Fin n → Fin (d + 1) => p (Fin.cases e0 rest)))

/-- Decidable equality test on multi-indices `Fin n → Fin (d + 1)` (zero `Classical.choice`). -/
def multiIdxEq : {n d : Nat} → (Fin n → Fin (d + 1)) → (Fin n → Fin (d + 1)) → Bool
  | 0, _, _, _ => true
  | n + 1, _, e1, e2 =>
      decide (e1 0 = e2 0) &&
        multiIdxEq (fun i : Fin n => e1 i.succ) (fun i : Fin n => e2 i.succ)

theorem multiIdxEq_iff : {n d : Nat} → (e1 e2 : Fin n → Fin (d + 1)) →
    (multiIdxEq e1 e2 = true ↔ e1 = e2)
  | 0, _, e1, e2 => ⟨fun _ => funext (fun i => i.elim0), fun _ => rfl⟩
  | n + 1, _, e1, e2 => by
      simp only [multiIdxEq, Bool.and_eq_true, decide_eq_true_eq]
      rw [multiIdxEq_iff (fun i : Fin n => e1 i.succ) (fun i : Fin n => e2 i.succ)]
      constructor
      · rintro ⟨h0, hsucc⟩
        funext k
        exact Fin.cases h0 (fun i => congrFun hsucc i) k
      · intro heq; subst heq; exact ⟨rfl, rfl⟩

/-- Monomial evaluation `∏_{i < n} x_i^{e_i}` in any `CommRingOps R`. -/
def evalMonomial {R : Type} [CommRingOps R] :
    {n d : Nat} → (Fin n → Fin (d + 1)) → (Fin n → R) → R
  | 0, _, _, _ => 1
  | n + 1, _, e, x =>
      npow (x 0) (e 0).val *
        evalMonomial (fun i : Fin n => e i.succ) (fun i : Fin n => x i.succ)

/-- Formal evaluation `P(x) = ∑_e P(e) x^e` over any `CommRingOps R`. -/
def evalFormal {n d : Nat} {R : Type} [CommRingOps R]
    (P : FormalPoly n d R) (x : Fin n → R) : R :=
  multiIdxSum d (fun e => P e * evalMonomial e x)

/-- Canonical `{0, 1} ⊆ R` embedding of a Boolean point `b : Fin n → Bool`. -/
def boolVal {R : Type} [Zero R] [One R] {n : Nat} (b : Fin n → Bool) : Fin n → R :=
  fun i => if b i then 1 else 0

/-- Evaluation of a formal polynomial on the Boolean hypercube `{0, 1}^n`. -/
def evalBoolPoly {n d : Nat} {R : Type} [CommRingOps R]
    (P : FormalPoly n d R) (b : Fin n → Bool) : R :=
  evalFormal P (boolVal b)

/-- Exponent idempotence collapse `0 ↦ 0` and `k ≥ 1 ↦ 1` (`x^k ≡ x (mod x^2 - x)`). -/
def collapseExp : {d : Nat} → Fin (d + 1) → Fin (d + 1)
  | 0, k => k
  | d' + 1, k =>
      if k.val = 0 then ⟨0, Nat.succ_pos _⟩
      else ⟨1, Nat.succ_lt_succ (Nat.succ_pos d')⟩

/-- Coordinatewise exponent collapse on `Fin n → Fin (d + 1)`. -/
def collapseMultiExp {n d : Nat} (e : Fin n → Fin (d + 1)) : Fin n → Fin (d + 1) :=
  fun i => collapseExp (e i)

/-- Multilinearization quotient map `R[x_0,...,x_{n-1}]_{≤ d} → R[x_0,...,x_{n-1}]_{≤ 1}`
    accumulating all formal coefficients `P(e)` with identical positive-exponent support. -/
def multilinearize {n d : Nat} {R : Type} [CommRingOps R]
    (P : FormalPoly n d R) : FormalPoly n d R :=
  fun m => multiIdxSum d (fun e => if multiIdxEq (collapseMultiExp e) m then P e else 0)

/-- Predicate that `P : FormalPoly n d R` is supported purely on multilinear exponents `{0, 1}^n`. -/
def IsMultilinearPoly {n d : Nat} {R : Type} [Zero R] (P : FormalPoly n d R) : Prop :=
  ∀ m : Fin n → Fin (d + 1), (∃ i : Fin n, 1 < (m i).val) → P m = 0

section MultiIdxAlgebra

variable {R : Type} [CommRingOps R]

theorem multiIdxSum_congr {n d : Nat} {F G : (Fin n → Fin (d + 1)) → R}
    (h : ∀ e, F e = G e) : multiIdxSum d F = multiIdxSum d G := by
  rw [funext h]

theorem multiIdxSum_eq_zero {n d : Nat} {F : (Fin n → Fin (d + 1)) → R}
    (h : ∀ e, F e = 0) : multiIdxSum d F = 0 := by
  induction n with
  | zero => exact h _
  | succ n ih =>
      simp only [multiIdxSum]
      exact finSum_eq_zero (fun e0 => ih (h := fun rest => h (Fin.cases e0 rest)))

theorem multiIdxSum_add : {n d : Nat} → (F G : (Fin n → Fin (d + 1)) → R) →
    multiIdxSum d (fun e => F e + G e) = multiIdxSum d F + multiIdxSum d G
  | 0, _, _, _ => rfl
  | n + 1, d, F, G => by
      simp only [multiIdxSum]
      rw [← finSum_add]
      exact finSum_congr (fun e0 => multiIdxSum_add _ _)

theorem multiIdxSum_mul_left (c : R) : {n d : Nat} → (F : (Fin n → Fin (d + 1)) → R) →
    multiIdxSum d (fun e => c * F e) = c * multiIdxSum d F
  | 0, _, _ => rfl
  | n + 1, d, F => by
      simp only [multiIdxSum]
      rw [← finSum_mul_left]
      exact finSum_congr (fun e0 => multiIdxSum_mul_left c _)

theorem multiIdxSum_mul_right (c : R) : {n d : Nat} → (F : (Fin n → Fin (d + 1)) → R) →
    multiIdxSum d (fun e => F e * c) = multiIdxSum d F * c
  | 0, _, _ => rfl
  | n + 1, d, F => by
      simp only [multiIdxSum]
      rw [← finSum_mul_right]
      exact finSum_congr (fun e0 => multiIdxSum_mul_right c _)

theorem multiIdxSum_comm : {n d : Nat} →
    (F : (Fin n → Fin (d + 1)) → (Fin n → Fin (d + 1)) → R) →
    multiIdxSum d (fun e => multiIdxSum d (fun m => F e m)) =
      multiIdxSum d (fun m => multiIdxSum d (fun e => F e m))
  | 0, _, _ => rfl
  | n + 1, d, F => by
      simp only [multiIdxSum]
      calc finSum (fun e0 => multiIdxSum d (fun er =>
              finSum (fun m0 => multiIdxSum d (fun mr => F (Fin.cases e0 er) (Fin.cases m0 mr)))))
          = finSum (fun e0 => finSum (fun m0 =>
              multiIdxSum d (fun er => multiIdxSum d (fun mr =>
                F (Fin.cases e0 er) (Fin.cases m0 mr))))) := by
              apply finSum_congr; intro e0
              -- push `finSum` out of `multiIdxSum`
              have hpush : ∀ {k : Nat} (H : (Fin k → Fin (d + 1)) → Fin (d + 1) → R),
                  multiIdxSum d (fun er => finSum (fun m0 => H er m0)) =
                    finSum (fun m0 => multiIdxSum d (fun er => H er m0)) := by
                intro k
                induction k with
                | zero => intro _; rfl
                | succ k ihk =>
                    intro H
                    simp only [multiIdxSum]
                    rw [finSum_congr (fun a => ihk (fun rest m0 => H (Fin.cases a rest) m0)),
                        finSum_comm]
              exact hpush _
        _ = finSum (fun m0 => finSum (fun e0 =>
              multiIdxSum d (fun mr => multiIdxSum d (fun er =>
                F (Fin.cases e0 er) (Fin.cases m0 mr))))) := by
              rw [finSum_comm]
              exact finSum_congr (fun m0 => finSum_congr (fun e0 =>
                multiIdxSum_comm (fun er mr => F (Fin.cases e0 er) (Fin.cases m0 mr))))
        _ = finSum (fun m0 => multiIdxSum d (fun mr =>
              finSum (fun e0 => multiIdxSum d (fun er =>
                F (Fin.cases e0 er) (Fin.cases m0 mr))))) := by
              apply finSum_congr; intro m0
              have hpush : ∀ {k : Nat} (H : (Fin k → Fin (d + 1)) → Fin (d + 1) → R),
                  finSum (fun e0 => multiIdxSum d (fun mr => H mr e0)) =
                    multiIdxSum d (fun mr => finSum (fun e0 => H mr e0)) := by
                intro k
                induction k with
                | zero => intro _; rfl
                | succ k ihk =>
                    intro H
                    simp only [multiIdxSum]
                    rw [finSum_comm]
                    exact finSum_congr (fun a => ihk (fun rest e0 => H (Fin.cases a rest) e0))
              exact hpush _

theorem multiIdxSum_single : {n d : Nat} → (target : Fin n → Fin (d + 1)) → (v : R) →
    multiIdxSum d (fun m => if multiIdxEq target m then v else 0) = v
  | 0, _, _, v => rfl
  | n + 1, d, target, v => by
      simp only [multiIdxSum]
      have hcongr : (fun m0 : Fin (d + 1) =>
          multiIdxSum d (fun mr : Fin n → Fin (d + 1) =>
            if multiIdxEq target (Fin.cases m0 mr) then v else 0)) =
          (fun m0 : Fin (d + 1) => if m0 = target 0 then v else 0) := by
        funext m0
        by_cases hm0 : m0 = target 0
        · subst hm0
          simp only [↓reduceIte]
          have hinner : (fun mr : Fin n → Fin (d + 1) =>
              if multiIdxEq target (Fin.cases (target 0) mr) then v else 0) =
              (fun mr : Fin n → Fin (d + 1) =>
                if multiIdxEq (fun i : Fin n => target i.succ) mr then v else 0) := by
            funext mr
            simp [multiIdxEq]
          rw [hinner]
          exact multiIdxSum_single (fun i : Fin n => target i.succ) v
        · simp only [hm0, ↓reduceIte]
          apply multiIdxSum_eq_zero
          intro mr
          have hne : target 0 ≠ m0 := fun h => hm0 h.symm
          simp only [multiIdxEq, Fin.cases_zero, hne, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
      rw [hcongr]
      exact finSum_single (target 0) v

theorem collapseExp_le_one : {d : Nat} → (k : Fin (d + 1)) → (collapseExp k).val ≤ 1
  | 0, k => by have := k.isLt; omega
  | _ + 1, k => by
      simp only [collapseExp]
      by_cases hk : k.val = 0 <;> simp [hk]

theorem collapseExp_idem : {d : Nat} → (k : Fin (d + 1)) →
    collapseExp (collapseExp k) = collapseExp k
  | 0, _ => rfl
  | _ + 1, k => by
      simp only [collapseExp]
      by_cases hk : k.val = 0 <;> simp [hk]

theorem npow_one (m : Nat) : npow (1 : R) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => show npow (1 : R) m * 1 = 1; rw [ih, mul_one]

theorem npow_zero_succ (m : Nat) : npow (0 : R) (m + 1) = 0 :=
  mul_zero _

/-- Boolean idempotence identity `(b : R)^k = (b : R)^{collapseExp k}` for `b ∈ {0, 1}`. -/
theorem npow_bool_eq_collapseExp {d : Nat} (b : Bool) (k : Fin (d + 1)) :
    npow (if b then (1 : R) else 0) k.val =
      npow (if b then (1 : R) else 0) (collapseExp k).val := by
  cases d with
  | zero => rfl
  | succ d' =>
      unfold collapseExp
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · simp only [hk0, ↓reduceIte]
        obtain ⟨m, hm⟩ : ∃ m, k.val = m + 1 := ⟨k.val - 1, by omega⟩
        rw [hm]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, npow_zero_succ]
        · simp only [↓reduceIte, npow_one]

theorem evalMonomial_collapseMultiExp_boolVal : {n d : Nat} →
    (e : Fin n → Fin (d + 1)) → (b : Fin n → Bool) →
    evalMonomial (R := R) (collapseMultiExp e) (boolVal b) =
      evalMonomial (R := R) e (boolVal b)
  | 0, _, _, _ => rfl
  | n + 1, _, e, b => by
      simp only [evalMonomial]
      have h0 : npow (boolVal (R := R) b 0) (collapseMultiExp e 0).val =
          npow (boolVal (R := R) b 0) (e 0).val :=
        (npow_bool_eq_collapseExp (b 0) (e 0)).symm
      have hrest : evalMonomial (R := R) (fun i : Fin n => collapseMultiExp e i.succ)
            (fun i : Fin n => boolVal b i.succ) =
          evalMonomial (R := R) (fun i : Fin n => e i.succ)
            (fun i : Fin n => boolVal b i.succ) :=
        evalMonomial_collapseMultiExp_boolVal (fun i : Fin n => e i.succ) (fun i : Fin n => b i.succ)
      rw [h0, hrest]

/-- **`evalFormal_boolean_eq_multilinearize`**:
    Over EVERY `CommRingOps R`, evaluating ANY formal polynomial `P : FormalPoly n d R` on ANY
    Boolean point `b : Fin n → Bool` agrees identically with its multilinear quotient
    `multilinearize P`. -/
theorem evalFormal_boolean_eq_multilinearize {n d : Nat}
    (P : FormalPoly n d R) (b : Fin n → Bool) :
    evalFormal P (boolVal b) = evalFormal (multilinearize P) (boolVal b) := by
  unfold evalFormal multilinearize
  have hexpand : multiIdxSum d (fun m =>
      multiIdxSum d (fun e => if multiIdxEq (collapseMultiExp e) m then P e else 0) *
        evalMonomial m (boolVal b)) =
      multiIdxSum d (fun e =>
        multiIdxSum d (fun m =>
          if multiIdxEq (collapseMultiExp e) m then P e * evalMonomial m (boolVal b) else 0)) := by
    rw [← multiIdxSum_comm]
    apply multiIdxSum_congr; intro m
    rw [← multiIdxSum_mul_right]
    apply multiIdxSum_congr; intro e
    cases multiIdxEq (collapseMultiExp e) m
    · simp [zero_mul]
    · simp
  rw [hexpand]
  apply multiIdxSum_congr; intro e
  have hsingle : multiIdxSum d (fun m =>
      if multiIdxEq (collapseMultiExp e) m then P e * evalMonomial m (boolVal b) else 0) =
      P e * evalMonomial (collapseMultiExp e) (boolVal b) := by
    have hcongr : (fun m =>
        if multiIdxEq (collapseMultiExp e) m then P e * evalMonomial m (boolVal b) else 0) =
        (fun m =>
          if multiIdxEq (collapseMultiExp e) m then
            P e * evalMonomial (collapseMultiExp e) (boolVal b)
          else 0) := by
      funext m
      cases hme : multiIdxEq (collapseMultiExp e) m
      · rfl
      · rw [(multiIdxEq_iff _ _).mp hme]
    rw [hcongr]
    exact multiIdxSum_single (collapseMultiExp e) _
  rw [hsingle, evalMonomial_collapseMultiExp_boolVal]

theorem multilinearize_isMultilinear {n d : Nat} (P : FormalPoly n d R) :
    IsMultilinearPoly (multilinearize P) := by
  intro m ⟨i, hi⟩
  unfold multilinearize
  apply multiIdxSum_eq_zero
  intro e
  cases heq : multiIdxEq (collapseMultiExp e) m
  · rfl
  · have hm := congrFun ((multiIdxEq_iff _ _).mp heq) i
    have hle := collapseExp_le_one (e i)
    unfold collapseMultiExp at hm
    rw [hm] at hle
    exact False.elim (by omega)

theorem multilinearize_idem {n d : Nat} (P : FormalPoly n d R) :
    multilinearize (multilinearize P) = multilinearize P := by
  funext m
  unfold multilinearize
  have hswap : multiIdxSum d (fun e1 =>
      if multiIdxEq (collapseMultiExp e1) m then
        multiIdxSum d (fun e2 => if multiIdxEq (collapseMultiExp e2) e1 then P e2 else 0)
      else 0) =
      multiIdxSum d (fun e2 =>
        multiIdxSum d (fun e1 =>
          if multiIdxEq (collapseMultiExp e2) e1 then
            (if multiIdxEq (collapseMultiExp e1) m then P e2 else 0)
          else 0)) := by
    rw [← multiIdxSum_comm]
    apply multiIdxSum_congr; intro e1
    cases multiIdxEq (collapseMultiExp e1) m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (multiIdxSum_eq_zero (fun _ => by split <;> rfl)).symm
    · simp only [↓reduceIte]
  rw [hswap]
  apply multiIdxSum_congr; intro e2
  have hcollapse : collapseMultiExp (collapseMultiExp e2) = collapseMultiExp e2 :=
    funext (fun i => collapseExp_idem (e2 i))
  have hcongr : (fun e1 =>
      if multiIdxEq (collapseMultiExp e2) e1 then
        (if multiIdxEq (collapseMultiExp e1) m then P e2 else 0)
      else 0) =
      (fun e1 =>
        if multiIdxEq (collapseMultiExp e2) e1 then
          (if multiIdxEq (collapseMultiExp e2) m then P e2 else 0)
        else 0) := by
    funext e1
    cases he1 : multiIdxEq (collapseMultiExp e2) e1
    · rfl
    · rw [← (multiIdxEq_iff _ _).mp he1, hcollapse]
  rw [hcongr]
  exact multiIdxSum_single (collapseMultiExp e2) _

/-- **Möbius Uniqueness on the Boolean Hypercube (`multilinear_poly_unique_on_cube`)**:
    Every multilinear polynomial `Q : FormalPoly n d R` (`IsMultilinearPoly Q`) vanishing on all
    `2^n` Boolean inputs `b : Fin n → Bool` is the identically zero formal polynomial `Q = 0`. -/
theorem multilinear_poly_unique_on_cube : {n d : Nat} → {Q : FormalPoly n d R} →
    IsMultilinearPoly Q → (∀ b : Fin n → Bool, evalBoolPoly Q b = 0) →
    ∀ m : Fin n → Fin (d + 1), Q m = 0
  | 0, _, Q, _, hzero, m => by
      have hm : m = (fun i => i.elim0) := funext (fun i => i.elim0)
      subst hm
      have hz := hzero (fun i => i.elim0)
      unfold evalBoolPoly evalFormal multiIdxSum evalMonomial at hz
      dsimp only at hz
      rwa [mul_one] at hz
  | n + 1, d, Q, hml, hzero, m => by
      let Q0 : FormalPoly n d R := fun mr => Q (Fin.cases 0 mr)
      have hml0 : IsMultilinearPoly Q0 := fun mr ⟨i, hi⟩ =>
        hml (Fin.cases 0 mr) ⟨i.succ, by simpa only [Fin.cases_succ] using hi⟩
      have heval0 : ∀ b' : Fin n → Bool, evalBoolPoly Q0 b' = evalBoolPoly Q (Fin.cases false b') := by
        intro b'
        unfold evalBoolPoly evalFormal
        conv => rhs; unfold multiIdxSum; rw [finSum_succ]
        have htail : finSum (fun k : Fin d =>
            multiIdxSum d (fun rest : Fin n → Fin (d + 1) =>
              Q (Fin.cases k.succ rest) *
                evalMonomial (Fin.cases k.succ rest) (boolVal (Fin.cases false b')))) = 0 := by
          apply finSum_eq_zero; intro k
          apply multiIdxSum_eq_zero; intro rest
          simp only [evalMonomial, Fin.cases_zero, Fin.val_succ, boolVal,
            Bool.false_eq_true, ↓reduceIte, npow_zero_succ, zero_mul, mul_zero]
        rw [htail, add_zero]
        apply multiIdxSum_congr; intro rest
        simp only [evalMonomial, Fin.cases_zero, Fin.val_zero, npow, one_mul]
        rfl
      have hQ0_zero : ∀ mr : Fin n → Fin (d + 1), Q (Fin.cases 0 mr) = 0 :=
        multilinear_poly_unique_on_cube hml0 (fun b' => (heval0 b').trans (hzero _))
      have hm_decomp : m = Fin.cases (m 0) (fun i : Fin n => m i.succ) :=
        funext (fun k => Fin.cases rfl (fun _ => rfl) k)
      rw [hm_decomp]
      by_cases hm0 : (m 0).val = 0
      · have h0eq : m 0 = 0 := Fin.ext hm0
        rw [h0eq]; exact hQ0_zero _
      · by_cases hm1 : (m 0).val = 1
        · cases d with
          | zero => exact False.elim (by have := (m 0).isLt; omega)
          | succ d' =>
              let oneIdx : Fin (d' + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos d')⟩
              have hone : m 0 = oneIdx := Fin.ext hm1
              rw [hone]
              let Q1 : FormalPoly n (d' + 1) R := fun mr => Q (Fin.cases oneIdx mr)
              have hml1 : IsMultilinearPoly Q1 := fun mr ⟨i, hi⟩ =>
                hml (Fin.cases oneIdx mr) ⟨i.succ, by simpa only [Fin.cases_succ] using hi⟩
              have hQ1_eval : ∀ b' : Fin n → Bool,
                  evalBoolPoly Q1 b' = evalBoolPoly Q (Fin.cases true b') := by
                intro b'
                unfold evalBoolPoly evalFormal
                conv => rhs; unfold multiIdxSum; rw [finSum_succ, finSum_succ]
                have hz0 : multiIdxSum (d' + 1) (fun rest =>
                    Q (Fin.cases 0 rest) *
                      evalMonomial (Fin.cases 0 rest) (boolVal (Fin.cases true b'))) = 0 :=
                  multiIdxSum_eq_zero (fun rest => by rw [hQ0_zero rest, zero_mul])
                have hhi : finSum (fun k : Fin d' =>
                    multiIdxSum (d' + 1) (fun rest =>
                      Q (Fin.cases k.succ.succ rest) *
                        evalMonomial (Fin.cases k.succ.succ rest)
                          (boolVal (Fin.cases true b')))) = 0 := by
                  apply finSum_eq_zero; intro k
                  apply multiIdxSum_eq_zero; intro rest
                  have hgt : 1 < (k.succ.succ : Fin (d' + 2)).val := by simp
                  rw [hml (Fin.cases k.succ.succ rest)
                        ⟨0, by simpa only [Fin.cases_zero] using hgt⟩, zero_mul]
                have hs1 : ((0 : Fin (d' + 1)).succ : Fin (d' + 2)) = oneIdx := rfl
                rw [hz0, zero_add, hhi, add_zero, hs1]
                apply multiIdxSum_congr; intro rest
                simp only [evalMonomial, Fin.cases_zero, boolVal, ↓reduceIte]
                have hpow1 : npow (1 : R) oneIdx.val = 1 := npow_one _
                rw [hpow1, one_mul]
                rfl
              exact multilinear_poly_unique_on_cube hml1
                (fun b' => (hQ1_eval b').trans (hzero _)) _
        · have hgt1 : 1 < (m 0).val := by omega
          exact hml _ ⟨0, hgt1⟩

/-- **Exact Boolean Quotient Characterization (`evalBoolPoly_eq_iff_multilinearize_eq`)**:
    Two formal polynomials `P, Q : FormalPoly n d R` agree on ALL `2^n` Boolean inputs iff
    their multilinearizations are identical coefficient-by-coefficient. -/
theorem evalBoolPoly_eq_iff_multilinearize_eq {n d : Nat} (P Q : FormalPoly n d R) :
    (∀ b : Fin n → Bool, evalBoolPoly P b = evalBoolPoly Q b) ↔
      multilinearize P = multilinearize Q := by
  constructor
  · intro heval
    let D : FormalPoly n d R := fun m => multilinearize P m - multilinearize Q m
    have hmlD : IsMultilinearPoly D := by
      intro m hm
      unfold D
      rw [multilinearize_isMultilinear P m hm, multilinearize_isMultilinear Q m hm, sub_self]
    have hzeroD : ∀ b : Fin n → Bool, evalBoolPoly D b = 0 := by
      intro b
      have hsub : evalBoolPoly D b =
          evalBoolPoly (multilinearize P) b - evalBoolPoly (multilinearize Q) b := by
        unfold evalBoolPoly evalFormal D
        have hlin : ∀ {k : Nat} (A B : (Fin k → Fin (d + 1)) → R),
            multiIdxSum d (fun e => A e - B e) = multiIdxSum d A - multiIdxSum d B := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
              intro A B; simp only [multiIdxSum, ← finSum_sub]
              exact finSum_congr (fun e0 => ihk _ _)
        rw [← hlin]
        exact multiIdxSum_congr (fun e => sub_mul _ _ _)
      rw [hsub]
      unfold evalBoolPoly at heval ⊢
      rw [← evalFormal_boolean_eq_multilinearize P b,
          ← evalFormal_boolean_eq_multilinearize Q b, heval b, sub_self]
    funext m
    exact (sub_eq_zero_iff _ _).mp (multilinear_poly_unique_on_cube hmlD hzeroD m)
  · intro hml b
    unfold evalBoolPoly
    rw [evalFormal_boolean_eq_multilinearize P b,
        evalFormal_boolean_eq_multilinearize Q b, hml]

end MultiIdxAlgebra

/-! #### Exponential Formal-Support Idempotence-Vanishing Family `∏_{i < n} (x_i^2 - x_i)` -/

/-- Univariate factor coefficients of `x^2 - x` in `Fin 3 → R`: `0 ↦ 0`, `1 ↦ -1`, `2 ↦ +1`. -/
def idempFactorCoeff {R : Type} [CommRingOps R] (k : Fin 3) : R :=
  if k.val = 0 then 0 else if k.val = 1 then -1 else 1

/-- Formal degree-2-per-variable polynomial `∏_{i < n} (x_i^2 - x_i)` in `FormalPoly n 2 R`. -/
def idempVanishPoly {R : Type} [CommRingOps R] : {n : Nat} → FormalPoly n 2 R
  | 0, _ => 1
  | n + 1, e => idempFactorCoeff (e 0) * idempVanishPoly (fun i : Fin n => e i.succ)

/-- Structural product over `Fin n` in `R` (named distinctly from `MetaCAPP.finProd`). -/
def ringFinProd {R : Type} [One R] [Mul R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => f 0 * ringFinProd (fun i : Fin n => f i.succ)

section IdempVanishProperties

variable {R : Type} [CommRingOps R]

/-- **Factored Formal Evaluation (`evalFormal_idempVanishPoly_eq_prod`)**:
    `evalFormal idempVanishPoly x = ∏_{i < n} (x_i^2 - x_i)` for EVERY `x : Fin n → R`. -/
theorem evalFormal_idempVanishPoly_eq_prod : {n : Nat} → (x : Fin n → R) →
    evalFormal (idempVanishPoly (n := n)) x = ringFinProd (fun i : Fin n => x i * x i - x i)
  | 0, _ => by
      unfold evalFormal multiIdxSum idempVanishPoly evalMonomial ringFinProd
      exact mul_one 1
  | n + 1, x => by
      unfold evalFormal
      simp only [multiIdxSum, idempVanishPoly, evalMonomial, Fin.cases_zero, Fin.cases_succ]
      have hfactor : ∀ e0 : Fin 3,
          multiIdxSum 2 (fun rest : Fin n → Fin 3 =>
            (idempFactorCoeff e0 * idempVanishPoly rest) *
              (npow (x 0) e0.val * evalMonomial rest (fun i : Fin n => x i.succ))) =
          (idempFactorCoeff e0 * npow (x 0) e0.val) *
            evalFormal (idempVanishPoly (n := n)) (fun i : Fin n => x i.succ) := by
        intro e0
        unfold evalFormal
        rw [← multiIdxSum_mul_left]
        apply multiIdxSum_congr; intro rest
        poly_ring_r
      rw [finSum_congr hfactor, finSum_mul_right,
          evalFormal_idempVanishPoly_eq_prod (fun i : Fin n => x i.succ)]
      have huniv : finSum (fun e0 : Fin 3 => idempFactorCoeff (R := R) e0 * npow (x 0) e0.val) =
          x 0 * x 0 - x 0 := by
        rw [finSum_succ, finSum_succ, finSum_succ]
        have hf0 : finSum (fun i : Fin 0 =>
            idempFactorCoeff (R := R) i.succ.succ.succ * npow (x 0) i.succ.succ.succ.val) = 0 := rfl
        rw [hf0, add_zero]
        change (0 : R) * 1 + (-1 * (1 * x 0) + 1 * (1 * x 0 * x 0)) = x 0 * x 0 - x 0
        poly_ring_r
      rw [huniv]; rfl

/-- Evaluation of `idempVanishPoly` at `x = (2, ..., 2)` equals `2^n` (`(2^2 - 2)^n`). -/
theorem idempVanishPoly_eval_two_eq_two_pow : {n : Nat} →
    evalFormal (idempVanishPoly (n := n) (R := R)) (fun _ => intCast 2) = natCast (2 ^ n)
  | 0 => by rw [evalFormal_idempVanishPoly_eq_prod]; exact natCast_one.symm
  | n + 1 => by
      rw [evalFormal_idempVanishPoly_eq_prod]
      simp only [ringFinProd]
      have hstep : ringFinProd (fun _ : Fin n => (intCast 2 : R) * intCast 2 - intCast 2) =
          natCast (2 ^ n) := by
        rw [← evalFormal_idempVanishPoly_eq_prod (fun _ : Fin n => (intCast 2 : R)),
            idempVanishPoly_eval_two_eq_two_pow]
      have h2sq : (intCast 2 : R) * intCast 2 - intCast 2 = natCast 2 := by poly_ring_r
      rw [hstep, h2sq, ← natCast_mul, Nat.pow_succ, Nat.mul_comm]

/-- For every `n + 1 ≥ 1`, `idempVanishPoly` evaluates identically to `0` on `{0, 1}^{n+1}`
    AND its multilinearization is the identically zero polynomial. -/
theorem idempVanishPoly_zero_on_cube_and_multilinearize (n : Nat) :
    (∀ b : Fin (n + 1) → Bool, evalBoolPoly (idempVanishPoly (n := n + 1) (R := R)) b = 0) ∧
    multilinearize (idempVanishPoly (n := n + 1) (R := R)) = (fun _ => 0) := by
  have hcube : ∀ b : Fin (n + 1) → Bool,
      evalBoolPoly (idempVanishPoly (n := n + 1) (R := R)) b = 0 := by
    intro b
    unfold evalBoolPoly
    rw [evalFormal_idempVanishPoly_eq_prod]
    simp only [ringFinProd]
    have hb0 : boolVal (R := R) b 0 * boolVal b 0 - boolVal b 0 = 0 := by
      unfold boolVal
      cases b 0 <;> simp <;> poly_ring_r
    rw [hb0, zero_mul]
  refine ⟨hcube, ?_⟩
  have hz_ml : multilinearize (fun _ : Fin (n + 1) → Fin 3 => (0 : R)) = (fun _ => 0) :=
    funext (fun _ => multiIdxSum_eq_zero (fun _ => by split <;> rfl))
  rw [← hz_ml]
  apply (evalBoolPoly_eq_iff_multilinearize_eq _ _).mp
  intro b
  rw [hcube b]
  exact (multiIdxSum_eq_zero (fun _ => zero_mul _)).symm

end IdempVanishProperties

/-- Exact support count: over `Int`, `idempVanishPoly` has **exact `2^n` nonzero formal monomials**
    out of `3^n` multi-indices `Fin n → Fin 3`. -/
theorem idempVanishPoly_support_card_int : {n : Nat} →
    multiIdxCount 2 (fun e : Fin n → Fin 3 =>
      decide (idempVanishPoly (R := Int) e ≠ 0)) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp only [multiIdxCount]
      have hsum3 : ∀ g : Fin 3 → Nat, natFinSum g = g 0 + g 1 + g 2 := by
        intro g
        simp only [natFinSum]
        change ((0 + g 0) + g 1) + g 2 = g 0 + g 1 + g 2
        omega
      rw [hsum3]
      have hz0 : ∀ {k : Nat} (p : (Fin k → Fin 3) → Bool),
          (∀ e, p e = false) → multiIdxCount 2 p = 0 := by
        intro k
        induction k with
        | zero => intro p hp; simp [multiIdxCount, hp]
        | succ k ihk =>
            intro p hp
            simp only [multiIdxCount]
            rw [natFinSum_congr (fun e0 => ihk _ (fun r => hp (Fin.cases e0 r))),
                natFinSum_const, Nat.mul_zero]
      have h0 : multiIdxCount 2 (fun rest : Fin n → Fin 3 =>
          decide (idempVanishPoly (R := Int) (Fin.cases 0 rest) ≠ 0)) = 0 :=
        hz0 _ (fun rest => by simp [idempVanishPoly, idempFactorCoeff])
      have h1 : (fun rest : Fin n → Fin 3 =>
          decide (idempVanishPoly (R := Int) (Fin.cases 1 rest) ≠ 0)) =
          (fun rest : Fin n → Fin 3 => decide (idempVanishPoly (R := Int) rest ≠ 0)) := by
        funext rest
        simp only [idempVanishPoly, Fin.cases_zero]
        change decide ((-1 : Int) * idempVanishPoly rest ≠ 0) =
          decide (idempVanishPoly (R := Int) rest ≠ 0)
        by_cases hr : idempVanishPoly (R := Int) rest = 0 <;> simp [hr]
      have h2 : (fun rest : Fin n → Fin 3 =>
          decide (idempVanishPoly (R := Int) (Fin.cases 2 rest) ≠ 0)) =
          (fun rest : Fin n → Fin 3 => decide (idempVanishPoly (R := Int) rest ≠ 0)) := by
        funext rest
        simp only [idempVanishPoly, Fin.cases_zero]
        change decide ((1 : Int) * idempVanishPoly rest ≠ 0) =
          decide (idempVanishPoly (R := Int) rest ≠ 0)
        rw [Int.one_mul]
      rw [h0, h1, h2, idempVanishPoly_support_card_int, Nat.zero_add, Nat.pow_succ, Nat.mul_two]

/-- **Flagship Boolean Idempotence Collapse Theorem
    (`idempVanishPoly_nonzero_formal_yet_zero_on_cube`)**:
    For every `m : Nat` (`n = m + 1 ≥ 1` variables), `idempVanishPoly` over `Int` possesses:
    1. Exponentially many (`2^{m+1}`) nonzero formal monomials;
    2. Exponentially large formal evaluation `2^{m+1} > 0` at `x = (2, ..., 2)`;
    3. Identical vanishing `0` on ALL `2^{m+1}` Boolean hypercube inputs `b ∈ {0, 1}^{m+1}`;
    4. Identically zero multilinearization `multilinearize idempVanishPoly = 0`. -/
theorem idempVanishPoly_nonzero_formal_yet_zero_on_cube (m : Nat) :
    multiIdxCount 2 (fun e : Fin (m + 1) → Fin 3 =>
      decide (idempVanishPoly (R := Int) e ≠ 0)) = 2 ^ (m + 1) ∧
    evalFormal (idempVanishPoly (n := m + 1) (R := Int)) (fun _ => 2) =
      ((2 ^ (m + 1) : Nat) : Int) ∧
    0 < evalFormal (idempVanishPoly (n := m + 1) (R := Int)) (fun _ => 2) ∧
    (∀ b : Fin (m + 1) → Bool,
      evalBoolPoly (idempVanishPoly (n := m + 1) (R := Int)) b = 0) ∧
    multilinearize (idempVanishPoly (n := m + 1) (R := Int)) = (fun _ => 0) := by
  have heval2 : evalFormal (idempVanishPoly (n := m + 1) (R := Int)) (fun _ => 2) =
      ((2 ^ (m + 1) : Nat) : Int) := by
    have h := idempVanishPoly_eval_two_eq_two_pow (R := Int) (n := m + 1)
    rwa [show (fun _ : Fin (m + 1) => (intCast 2 : Int)) = (fun _ => (2 : Int)) from rfl,
         ← intCast_ofNat, CommRingOps.intCast_int] at h
  have hpos : (0 : Int) < ((2 ^ (m + 1) : Nat) : Int) := by
    have := Nat.two_pow_pos (m + 1); omega
  obtain ⟨hcube, hml⟩ := idempVanishPoly_zero_on_cube_and_multilinearize (R := Int) m
  exact ⟨idempVanishPoly_support_card_int, heval2, heval2 ▸ hpos, hcube, hml⟩

end PvPCore
