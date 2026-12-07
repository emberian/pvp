/-
  PvPCore/BaryogenesisTsirelsonFirewall.lean
  Exact constructive mechanization (Classical.choice-free, zero `sorryAx`, zero `Lean.ofReduceBool`) of:

  1. Baryogenesis vs. Rung-3 Local Gauss Lock, Sakharov Unitarity/CPT Cancellation,
     & Nanopoulos–Weinberg Two-Path Quantum Interference:
     - Closed-graph local `U(1)` & `Z_2` Gauss-law net-charge exclusions and marginal-catalytic
       all-moments lock (linking directly to `u1_closed_graph_total_charge_zero`,
       `z2_closed_graph_total_parity_false`, and `rung3_local_gauss_marginal_catalysis_locks_all_moments`),
       showing that generating nonzero net cosmic baryon charge `B > 0` algebraically forbids `B`
       from being an unbroken local Gauss-law charge.
     - Toussaint–Treiman–Wilczek–Zee (1979) doubly-stochastic unitarity theorem: every unitary
       scattering matrix `S` (`S† S = I` and `S S† = I`) yields a doubly-stochastic transition kernel
       `P(i -> f) = |S_{f,i}|^2`, killing uniform/max-entropy and energy-shell thermal baryogenesis
       even under arbitrary `B`- and `CP`-violation.
     - Sakharov's three algebraic necessary conditions (Condition 1: `B`-conservation kills `ΔB`;
       Condition 2: `CP`-invariance kills `ΔB` even out of equilibrium; Condition 3: stochastic
       `CPT`-reciprocity automatically implies double stochasticity and kills thermal Boltzmann
       baryogenesis), paired with an explicit 6-state `CPT`-reciprocal `B`- and `CP`-violating
       witness separating equilibrium (`ΔB = 0`) from out-of-equilibrium decay (`ΔB = p - q > 0`).
     - Nanopoulos–Weinberg (1979) exact tree-level vanishing and two-path / general `K`-path
       quantum interference identity
         `|g1 A1 + g2 A2|^2 - |conj g1 A1 + conj g2 A2|^2 = -4 * Im(g1 * conj g2) * Im(A1 * conj A2)`.

  2. Concrete Standard Model Chiral Anomaly Table (`SM15` vs. `SM16` with `ν_R^c`):
     - Cleared-integer left-handed Weyl representation table (`Y_6 = 6Y`, `B_3 = 3B`, `L_3 = 3L`).
     - Exact verification that `SM15` cancels all four hypercharge gauge/gravitational anomalies
       (`SU(3)^2 U(1)_Y`, `SU(2)^2 U(1)_Y`, `Grav^2 U(1)_Y`, `U(1)_Y^3`), color `SU(3)^3`,
       Witten `SU(2)_L` doublet parity, and the mixed `U(1)_Y^2 U(1)_{B-L}` & `U(1)_Y U(1)_{B-L}^2`
       anomalies; that `B + L` has non-vanishing `SU(2)_L^2 U(1)_{B+L} = +12 ≠ 0` sphaleron anomaly;
       and that `SM15` fails `Grav^2 U(1)_{B-L} = -3 ≠ 0` and `U(1)_{B-L}^3 = -27 ≠ 0`.
     - Exact verification that `SM16 = SM15 + ν_R^c` (`Y_6 = 0, (B-L)_3 = +3`) cancels all eight
       gauge/gravitational anomalies simultaneously, together with constructive integer uniqueness:
       `(B-L)_3 = +3` is the unique `SM`-neutral singlet charge solving either the linear or cubic
       anomaly equation (`-27 + 3^3 = 0`).

  3. Nonlocality Firewall: Landau–Tsirelson `2 * sqrt(2)` Sum-of-Squares vs. van Dam `PR-Box`
     1-Bit Holographic Communication Collapse:
     - Landau's exact operator identity `C^2 = 4 I_n - [A_0, A_1] [B_0, B_1]` over any
       `CommRingOps R`, yielding the commuting Bell bound `⟨ψ, C ψ⟩^2 ≤ 4 ‖ψ‖^4`.
     - Tsirelson's exact sum-of-squares decomposition `S_0^T S_0 + S_1^T S_1 = 4 I_n - sqrt(2) C`,
       yielding `sqrt(2) ⟨ψ, C ψ⟩ ≤ 4 ‖ψ‖^2` and `⟨ψ, C ψ⟩^2 ≤ 8 ‖ψ‖^4` over any
       `LinearOrderedCommRing R`, plus concrete `4 × 4` two-qubit Bell-pair saturation over
       `DyadicQ = Z[1/sqrt(2)]` achieving `⟨Φ^+, C Φ^+⟩ = 2 * sqrt(2)` (`2 < 2 * sqrt(2) < 4`).
     - Popescu–Rohrlich (`PR-box`) exact marginal no-signaling (single-box and `N`-box product)
       and `CHSH = 4`, van Dam's (2005) 1-bit exact `IP_2` and universal Boolean-function collapse,
       contrasted with the classical 1-way `N`-bit lower bound and with the quantum one: for any
       1-way entanglement-assisted quantum protocol (`BtfOneWayQuantumIP2Protocol`) with `q`
       transmitted qubits, no-signaling is derived from Alice's orthogonal operation, Bob's
       acceptance observable is turned into phase-kickback operators, Walsh orthogonality makes
       their signed sums a scaled POVM, and the entanglement-assisted capacity bound (`K ≤ d_M^2`)
       gives `(1 - 2 ε)^2 2^N ≤ 2^(2 q)` with error `ε`, hence `N ≤ 2 q` for exact protocols.
-/

import PvPCore.BaryonicPhysicsBounds
import PvPCore.MetaCAPP
import PvPCore.Syntax

namespace PvPCore

/-! ### Part 0: Shared Involution, Matrix, & Quadratic-Form Helpers (`btf_` prefix) -/

section BtfHelpers

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- Promote any involution `σ : Fin n → Fin n` (`σ (σ i) = i`) to a permutation `Perm n`. -/
def btf_involutionPerm {n : Nat} (σ : Fin n → Fin n) (hInv : ∀ i : Fin n, σ (σ i) = i) : Perm n where
  toFun := σ
  invFun := σ
  left_inv := hInv
  right_inv := hInv

/-- Reindexing a finite sum by an involution leaves the sum invariant. -/
theorem btf_finSum_involution {n : Nat} (σ : Fin n → Fin n) (hInv : ∀ i : Fin n, σ (σ i) = i)
    (f : Fin n → R) :
    finSum (fun i : Fin n => f (σ i)) = finSum f :=
  finSum_perm (btf_involutionPerm σ hInv) f

/-- Reindexing a double finite sum by an involution on both indices preserves the sum. -/
theorem btf_finSum_involution_pair {n : Nat} (σ : Fin n → Fin n) (hInv : ∀ i : Fin n, σ (σ i) = i)
    (F : Fin n → Fin n → R) :
    finSum (fun i : Fin n => finSum (fun j : Fin n => F (σ i) (σ j))) =
      finSum (fun i : Fin n => finSum (fun j : Fin n => F i j)) := by
  calc finSum (fun i => finSum (fun j => F (σ i) (σ j)))
      = finSum (fun i => finSum (fun j => F (σ i) j)) :=
          finSum_congr (fun i => btf_finSum_involution σ hInv (fun j => F (σ i) j))
    _ = finSum (fun i => finSum (fun j => F i j)) :=
          btf_finSum_involution σ hInv (fun i => finSum (fun j => F i j))

/-- Reindexing a double finite sum by `(i, j) ↦ (σ j, σ i)` preserves the sum. -/
theorem btf_finSum_involution_swap {n : Nat} (σ : Fin n → Fin n) (hInv : ∀ i : Fin n, σ (σ i) = i)
    (F : Fin n → Fin n → R) :
    finSum (fun i : Fin n => finSum (fun j : Fin n => F (σ j) (σ i))) =
      finSum (fun i : Fin n => finSum (fun j : Fin n => F i j)) := by
  rw [finSum_comm]
  exact btf_finSum_involution_pair σ hInv F

/-- Finite universal elimination on `Fin 4` (without Mathlib `fin_cases`). -/
theorem btf_forall_fin4 {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- Finite universal elimination on `Fin 6` (without Mathlib `fin_cases`). -/
theorem btf_forall_fin6 {P : Fin 6 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) : ∀ i : Fin 6, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- Cast `finSum` along an index-dimension equality `h : m = n`. -/
theorem btf_finSum_cast {m n : Nat} (h : m = n) (f : Fin n → R) :
    finSum (fun i : Fin m => f (Fin.cast h i)) = finSum f := by
  subst h; rfl

/-- Split `finBoolXor` at `0` and `Fin.succ` (matching `Fin.cases` / `basisBits`). -/
theorem btf_finBoolXor_succ : ∀ {n : Nat} (f : Fin (n + 1) → Bool),
    finBoolXor f = xor (f 0) (finBoolXor (fun i : Fin n => f i.succ))
  | 0, f => by
      change xor false (f (Fin.last 0)) = xor (f 0) false
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, Bool.false_xor, Bool.xor_false]
  | n + 1, f => by
      change xor (finBoolXor (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) =
        xor (f 0) (xor (finBoolXor (fun i : Fin n => f i.castSucc.succ)) (f (Fin.last n).succ))
      rw [btf_finBoolXor_succ (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = 0 := rfl
      have hcs : ∀ i : Fin n, (i.succ.castSucc : Fin (n + 2)) = i.castSucc.succ := fun _ => rfl
      have hlast : (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ := rfl
      rw [h0, hlast, Bool.xor_assoc, finBoolXor_congr (fun i => congrArg f (hcs i))]

/-- Algebraic `natCast 4 = 1 + 1 + 1 + 1` helper over any `CommRingOps R`. -/
theorem btf_natCast_four : (natCast 4 : R) = 1 + 1 + 1 + 1 := by
  show ((((0 : R) + 1) + 1) + 1) + 1 = 1 + 1 + 1 + 1
  rw [zero_add]

/-- Matrix addition is commutative. -/
theorem btf_matAdd_comm {m n : Nat} (A B : Mat m n R) : matAdd A B = matAdd B A :=
  funext (fun i => funext (fun j => add_comm (A i j) (B i j)))

/-- Matrix addition is associative. -/
theorem btf_matAdd_assoc {m n : Nat} (A B C : Mat m n R) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) :=
  funext (fun i => funext (fun j => add_assoc (A i j) (B i j) (C i j)))

/-- Right identity for matrix addition. -/
theorem btf_matAdd_zero_right {m n : Nat} (A : Mat m n R) : matAdd A (matZero m n) = A :=
  funext (fun i => funext (fun j => add_zero (A i j)))

/-- Matrix subtraction is `A + (-B)`. -/
theorem btf_matSub_eq_add_neg {m n : Nat} (A B : Mat m n R) : matSub A B = matAdd A (matNeg B) :=
  funext (fun i => funext (fun j => sub_eq_add_neg (A i j) (B i j)))

/-- Scalar multiplication distributes over matrix addition. -/
theorem btf_matScale_add {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matAdd A B) = matAdd (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => left_distrib c (A i j) (B i j)))

/-- Scalar multiplication distributes over matrix subtraction. -/
theorem btf_matScale_sub {m n : Nat} (c : R) (A B : Mat m n R) :
    matScale c (matSub A B) = matSub (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => mul_sub c (A i j) (B i j)))

/-- Sum of scalar multiples of the same matrix. -/
theorem btf_matScale_add_left {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale (a + b) A = matAdd (matScale a A) (matScale b A) :=
  funext (fun i => funext (fun j => right_distrib a b (A i j)))

/-- Scaling by `1` is the identity. -/
theorem btf_matScale_one {m n : Nat} (A : Mat m n R) : matScale (1 : R) A = A :=
  funext (fun i => funext (fun j => one_mul (A i j)))

/-- Scaling by `0` gives the zero matrix. -/
theorem btf_matScale_zero {m n : Nat} (A : Mat m n R) : matScale (0 : R) A = matZero m n :=
  funext (fun i => funext (fun j => zero_mul (A i j)))

/-- Nested scalar multiplication multiplies scalars. -/
theorem btf_matScale_mul {m n : Nat} (a b : R) (A : Mat m n R) :
    matScale a (matScale b A) = matScale (a * b) A :=
  funext (fun i => funext (fun j => (mul_assoc a b (A i j)).symm))

/-- Transpose distributes over matrix addition. -/
theorem btf_transpose_add {m n : Nat} (A B : Mat m n R) :
    transpose (matAdd A B) = matAdd (transpose A) (transpose B) := rfl

/-- Transpose distributes over matrix subtraction. -/
theorem btf_transpose_sub {m n : Nat} (A B : Mat m n R) :
    transpose (matSub A B) = matSub (transpose A) (transpose B) := rfl

/-- Transpose commutes with scalar multiplication. -/
theorem btf_transpose_scale {m n : Nat} (c : R) (A : Mat m n R) :
    transpose (matScale c A) = matScale c (transpose A) := rfl

/-- Real inner product `⟨u, v⟩ = ∑_i u_i v_i` over any `CommRingOps R`. -/
def btf_vecInner {n : Nat} (u v : Fin n → R) : R :=
  finSum (fun i : Fin n => u i * v i)

/-- Squared Euclidean norm `‖u‖^2 = ⟨u, u⟩ = ∑_i u_i^2`. -/
def btf_vecNormSq {n : Nat} (u : Fin n → R) : R :=
  btf_vecInner u u

/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j`. -/
def btf_matVec {m n : Nat} (A : Mat m n R) (v : Fin n → R) : Fin m → R :=
  fun i => finSum (fun j : Fin n => A i j * v j)

/-- Matrix quadratic form `⟨v, A v⟩ = ∑_i v_i (A v)_i`. -/
def btf_quadForm {n : Nat} (A : Mat n n R) (v : Fin n → R) : R :=
  btf_vecInner v (btf_matVec A v)

theorem btf_vecInner_comm {n : Nat} (u v : Fin n → R) :
    btf_vecInner u v = btf_vecInner v u :=
  finSum_congr (fun i => mul_comm (u i) (v i))

theorem btf_vecInner_add_right {n : Nat} (u v w : Fin n → R) :
    btf_vecInner u (fun i => v i + w i) = btf_vecInner u v + btf_vecInner u w := by
  unfold btf_vecInner
  rw [← finSum_add]
  exact finSum_congr (fun i => left_distrib (u i) (v i) (w i))

theorem btf_vecInner_sub_right {n : Nat} (u v w : Fin n → R) :
    btf_vecInner u (fun i => v i - w i) = btf_vecInner u v - btf_vecInner u w := by
  unfold btf_vecInner
  rw [← finSum_sub]
  exact finSum_congr (fun i => mul_sub (u i) (v i) (w i))

theorem btf_vecInner_scale_right {n : Nat} (c : R) (u v : Fin n → R) :
    btf_vecInner u (fun i => c * v i) = c * btf_vecInner u v := by
  unfold btf_vecInner
  rw [← finSum_mul_left]
  exact finSum_congr (fun i => mul_left_comm (u i) c (v i))

theorem btf_matVec_id {n : Nat} (v : Fin n → R) :
    btf_matVec (matId n) v = v := by
  funext i
  unfold btf_matVec matId
  rw [finSum_eq_single i (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp [one_mul]

theorem btf_matVec_add {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    btf_matVec (matAdd A B) v = fun i => btf_matVec A v i + btf_matVec B v i := by
  funext i
  unfold btf_matVec matAdd
  rw [← finSum_add]
  exact finSum_congr (fun j => right_distrib (A i j) (B i j) (v j))

theorem btf_matVec_sub {m n : Nat} (A B : Mat m n R) (v : Fin n → R) :
    btf_matVec (matSub A B) v = fun i => btf_matVec A v i - btf_matVec B v i := by
  funext i
  unfold btf_matVec matSub
  rw [← finSum_sub]
  exact finSum_congr (fun j => sub_mul (A i j) (B i j) (v j))

theorem btf_matVec_scale {m n : Nat} (c : R) (A : Mat m n R) (v : Fin n → R) :
    btf_matVec (matScale c A) v = fun i => c * btf_matVec A v i := by
  funext i
  unfold btf_matVec matScale
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => mul_assoc c (A i j) (v j))

theorem btf_matVec_mul {m k n : Nat} (A : Mat m k R) (B : Mat k n R) (v : Fin n → R) :
    btf_matVec (matMul A B) v = btf_matVec A (btf_matVec B v) := by
  funext i
  unfold btf_matVec matMul
  calc finSum (fun j => finSum (fun l => A i l * B l j) * v j)
      = finSum (fun j => finSum (fun l => A i l * (B l j * v j))) :=
          finSum_congr (fun j => by
            rw [← finSum_mul_right]
            exact finSum_congr (fun l => mul_assoc _ _ _))
    _ = finSum (fun l => finSum (fun j => A i l * (B l j * v j))) := finSum_comm _
    _ = finSum (fun l => A i l * finSum (fun j => B l j * v j)) :=
          finSum_congr (fun l => finSum_mul_left _ _)

theorem btf_vecInner_matVec_transpose {m n : Nat} (A : Mat m n R) (u : Fin m → R) (v : Fin n → R) :
    btf_vecInner u (btf_matVec A v) = btf_vecInner (btf_matVec (transpose A) u) v := by
  unfold btf_vecInner btf_matVec transpose
  calc finSum (fun i => u i * finSum (fun j => A i j * v j))
      = finSum (fun i => finSum (fun j => u i * (A i j * v j))) :=
          finSum_congr (fun i => (finSum_mul_left _ _).symm)
    _ = finSum (fun j => finSum (fun i => u i * (A i j * v j))) := finSum_comm _
    _ = finSum (fun j => finSum (fun i => A i j * u i) * v j) :=
          finSum_congr (fun j => by
            rw [← finSum_mul_right]
            exact finSum_congr (fun i => by poly_ring_r))

theorem btf_quadForm_id {n : Nat} (v : Fin n → R) :
    btf_quadForm (matId n) v = btf_vecNormSq v := by
  unfold btf_quadForm btf_vecNormSq
  rw [btf_matVec_id]

theorem btf_quadForm_add {n : Nat} (A B : Mat n n R) (v : Fin n → R) :
    btf_quadForm (matAdd A B) v = btf_quadForm A v + btf_quadForm B v := by
  unfold btf_quadForm
  rw [btf_matVec_add, btf_vecInner_add_right]

theorem btf_quadForm_sub {n : Nat} (A B : Mat n n R) (v : Fin n → R) :
    btf_quadForm (matSub A B) v = btf_quadForm A v - btf_quadForm B v := by
  unfold btf_quadForm
  rw [btf_matVec_sub, btf_vecInner_sub_right]

theorem btf_quadForm_scale {n : Nat} (c : R) (A : Mat n n R) (v : Fin n → R) :
    btf_quadForm (matScale c A) v = c * btf_quadForm A v := by
  unfold btf_quadForm
  rw [btf_matVec_scale, btf_vecInner_scale_right]

/-- Exact sum-of-squares quadratic form identity: `⟨v, A^T A v⟩ = ‖A v‖^2`. -/
theorem btf_quadForm_transpose_mul {m n : Nat} (A : Mat m n R) (v : Fin n → R) :
    btf_quadForm (matMul (transpose A) A) v = btf_vecNormSq (btf_matVec A v) := by
  unfold btf_quadForm btf_vecNormSq
  rw [btf_matVec_mul, btf_vecInner_matVec_transpose, transpose_transpose]

theorem btf_vecNormSq_zero {n : Nat} : btf_vecNormSq (fun _ : Fin n => (0 : R)) = 0 :=
  finSum_eq_zero (fun _ => mul_zero 0)

end BtfHelpers

section BtfOrderedHelpers

open CommRingOps LinearOrderedCommRing

variable {R : Type} [LinearOrderedCommRing R]

theorem btf_vecNormSq_nonneg {n : Nat} (u : Fin n → R) : le 0 (btf_vecNormSq u) :=
  finSum_nonneg (fun i => mul_self_nonneg (u i))

theorem btf_quadForm_transpose_mul_nonneg {m n : Nat} (A : Mat m n R) (v : Fin n → R) :
    le 0 (btf_quadForm (matMul (transpose A) A) v) := by
  rw [btf_quadForm_transpose_mul]
  exact btf_vecNormSq_nonneg (btf_matVec A v)

theorem btf_vecInner_cauchy_schwarz {n : Nat} (u v : Fin n → R) :
    le (btf_vecInner u v * btf_vecInner u v) (btf_vecNormSq u * btf_vecNormSq v) :=
  finSum_cauchy_schwarz u v

/-- Over any `LinearOrderedCommRing R`, `2 * x = 0` implies `x = 0`. -/
theorem btf_eq_zero_of_two_mul_eq_zero {x : R} (h : natCast 2 * x = 0) : x = 0 := by
  rcases mul_eq_zero h with h2 | hx
  · exact absurd h2 (ne_of_lt zero_lt_two_bp).symm
  · exact hx

end BtfOrderedHelpers

/-! ### Part 1: Baryogenesis vs. Rung-3 Local Gauss Lock, Sakharov Unitarity/CPT, & Nanopoulos–Weinberg -/

/-! #### Part 1A: Local Lattice Gauss-Law Exclusion for Net Baryon Generation -/

section BtfLocalGaussExclusion

open CommRingOps

/-- **Local `U(1)` Gauss Exclusion (`btf_local_gauss_forbids_net_charge_and_moment_generation`)**:
    Synthesizing `u1_closed_graph_total_charge_zero` and
    `rung3_local_gauss_marginal_catalysis_locks_all_moments`:
    1. On any finite closed spatial lattice `G : LatticeGraph V E`, any integer charge profile `q`
       satisfying local `U(1)` Gauss's law at every vertex has total charge `∑_v q_v = 0` and
       exact region-complement cancellation `Q_R = -Q_{R̄}`.
    2. Contrapositively, any nonzero net cosmic baryon number (`∑_v q_v ≠ 0`, in particular
       `0 < ∑_v q_v` as required for a massive 3D bulk matter sector) algebraically forbids `q`
       from obeying an unbroken local `U(1)` Gauss law on `G`.
    3. On any physical local-Gauss subspace `S : U1GaugeSubspace V E dInt dExt`, any gauge-invariant
       unitary `W` (including arbitrary Wilson lines crossing `∂R`) restoring exterior/boundary
       marginal diagonals locks every observable `⟨f(Q_R)⟩`, every moment `⟨Q_R^k⟩`, and every
       charge-eigenvalue probability `p(Q_R = q_0)` identically. -/
theorem btf_local_gauss_forbids_net_charge_and_moment_generation
    {R : Type} [CommRingOps R]
    {V E dInt dExt : Nat}
    (G : LatticeGraph V E) (q : Fin V → Int)
    (S : U1GaugeSubspace V E dInt dExt)
    (W ρ : Mat (dInt * dExt) (dInt * dExt) R)
    (hRestoreDiag : ∀ x : Fin dExt,
      partialTraceSys (matMul (matMul W ρ) (transpose W)) x x = partialTraceSys ρ x x) :
    ((∀ flux : Fin E → Int, (∀ v : Fin V, u1GaussAt G q flux v) →
        finSum q = 0 ∧
        ∀ inR : Fin V → Bool, u1RegionCharge inR q = -u1RegionCharge (fun v => !inR v) q) ∧
     (finSum q ≠ 0 → ¬ ∃ flux : Fin E → Int, ∀ v : Fin V, u1GaussAt G q flux v)) ∧
    let ρ' := matMul (matMul W ρ) (transpose W)
    ((∀ f : Int → R, matTrace (matMul (chargeFnOp S f) ρ') = matTrace (matMul (chargeFnOp S f) ρ)) ∧
     (∀ k : Nat,
       matTrace (matMul (chargeFnOp S (fun z => ringPow (intCast z) k)) ρ') =
       matTrace (matMul (chargeFnOp S (fun z => ringPow (intCast z) k)) ρ)) ∧
     (∀ q0 : Int,
       matTrace (matMul (chargeFnOp S (fun z => if z = q0 then 1 else 0)) ρ') =
       matTrace (matMul (chargeFnOp S (fun z => if z = q0 then 1 else 0)) ρ))) := by
  refine ⟨⟨fun flux hG => u1_closed_graph_total_charge_zero G q flux hG, fun hne ⟨flux, hG⟩ => ?_⟩,
    rung3_local_gauss_marginal_catalysis_locks_all_moments S W ρ hRestoreDiag⟩
  exact hne (u1_closed_graph_total_charge_zero G q flux hG).1

/-- Positive net cosmic baryon charge `0 < ∑_v B_v` excludes any unbroken local `U(1)` Gauss law. -/
theorem btf_nonzero_net_baryon_excludes_unbroken_local_gauss {V E : Nat}
    (G : LatticeGraph V E) (B : Fin V → Int) (hPos : 0 < finSum B) :
    ¬ ∃ flux : Fin E → Int, ∀ v : Fin V, u1GaussAt G B flux v := by
  rintro ⟨flux, hG⟩
  have h0 := (u1_closed_graph_total_charge_zero G B flux hG).1
  omega

/-- Local `Z_2` Gauss exclusion: odd total baryon parity (`finBoolXor q = true`) on a closed spatial
    graph admits no local `Z_2` Gauss-law link configuration, and on any `Z2GaugeSubspace`,
    boundary-restoring gauge-invariant dynamics freezes `⟨P_R⟩`. -/
theorem btf_local_z2_gauss_forbids_odd_net_parity
    {R : Type} [CommRingOps R]
    {V E dInt dExt : Nat}
    (G : LatticeGraph V E) (q : Fin V → Bool)
    (S : Z2GaugeSubspace V E dInt dExt)
    (W ρ : Mat (dInt * dExt) (dInt * dExt) R)
    (hRestoreDiag : ∀ x : Fin dExt,
      partialTraceSys (matMul (matMul W ρ) (transpose W)) x x = partialTraceSys ρ x x) :
    (finBoolXor q = true → ¬ ∃ link : Fin E → Bool, ∀ v : Fin V, z2GaussAt G q link v) ∧
    matTrace (matMul (z2ParityOp S) (matMul (matMul W ρ) (transpose W))) =
      matTrace (matMul (z2ParityOp S) ρ) := by
  refine ⟨fun hOdd ⟨link, hG⟩ => ?_, rung3_local_z2_gauss_locks_parity S W ρ hRestoreDiag⟩
  have hFalse := z2_closed_graph_total_parity_false G q link hG
  rw [hOdd] at hFalse
  cases hFalse

end BtfLocalGaussExclusion

/-! #### Part 1B: Toussaint–Treiman–Wilczek–Zee Doubly-Stochastic Unitarity & Sakharov CPT Laws -/

section BtfSakharovUnitarityCPT

open CommRingOps ComplexPair

variable {R : Type} [CommRingOps R]

/-- Transition probability `P_{i → f} = |⟨f | S | i⟩|^2 = |S_{f,i}|^2` extracted from a complex
    scattering matrix `S : Mat n n (ComplexPair R)`. -/
def btf_transProb {n : Nat} (S : Mat n n (ComplexPair R)) (i f : Fin n) : R :=
  normSq (S f i)

/-- **Outgoing probability conservation (`S† S = I_n`)**: for every initial state `i`,
    `∑_f P_{i → f} = 1`. -/
theorem btf_unitary_transProb_col_sum {n : Nat} (S : Mat n n (ComplexPair R))
    (hLeft : matMul (cAdjoint S) S = matId n) (i : Fin n) :
    finSum (fun f : Fin n => btf_transProb S i f) = 1 := by
  apply ofReal_injective
  have hdiag := congrFun (congrFun hLeft i) i
  simp only [matMul, cAdjoint, matId, ↓reduceIte] at hdiag
  rw [ofReal_finSum, ofReal_one]
  calc finSum (fun f : Fin n => ofReal (btf_transProb S i f))
      = finSum (fun f : Fin n => conj (S f i) * S f i) :=
          finSum_congr (fun f => (conj_mul_self (S f i)).symm)
    _ = 1 := hdiag

/-- **Incoming unitarity sum (`S S† = I_n`)**: for every final state `f`,
    `∑_i P_{i → f} = 1`. -/
theorem btf_unitary_transProb_row_sum {n : Nat} (S : Mat n n (ComplexPair R))
    (hRight : matMul S (cAdjoint S) = matId n) (f : Fin n) :
    finSum (fun i : Fin n => btf_transProb S i f) = 1 := by
  apply ofReal_injective
  have hdiag := congrFun (congrFun hRight f) f
  simp only [matMul, cAdjoint, matId, ↓reduceIte] at hdiag
  rw [ofReal_finSum, ofReal_one]
  calc finSum (fun i : Fin n => ofReal (btf_transProb S i f))
      = finSum (fun i : Fin n => S f i * conj (S f i)) :=
          finSum_congr (fun i => (mul_conj (S f i)).symm)
    _ = 1 := hdiag

/-- **Doubly-Stochastic Unitarity Theorem**: for any unitary matrix `S`, `P_{i → f} = |S_{f,i}|^2`
    is doubly stochastic (`∑_f P_{i → f} = 1` and `∑_i P_{i → f} = 1`). -/
theorem btf_unitary_transProb_doubly_stochastic {n : Nat} (S : Mat n n (ComplexPair R))
    (hU : IsUnitaryMat S) :
    (∀ i : Fin n, finSum (fun f : Fin n => btf_transProb S i f) = 1) ∧
    (∀ f : Fin n, finSum (fun i : Fin n => btf_transProb S i f) = 1) :=
  ⟨btf_unitary_transProb_col_sum S hU.1, btf_unitary_transProb_row_sum S hU.2⟩

/-- **CPT-Odd Charge Total Sum Vanishes (`btf_cpt_odd_total_charge_zero`)**:
    For any involution `conjState` (`conjState (conjState i) = i`) and any `CPT`-odd charge
    `B (conjState i) = -B i`, we have `2 * ∑_i B_i = 0` over any `CommRingOps R`. -/
theorem btf_cpt_odd_total_charge_zero {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (B : Fin n → R) (hOdd : ∀ i : Fin n, B (conjState i) = -B i) :
    natCast 2 * finSum B = 0 := by
  rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
  conv => lhs; rhs; rw [← btf_finSum_involution conjState hInv B]
  rw [← finSum_add]
  exact finSum_eq_zero (fun i => by rw [hOdd i, add_neg])

/-- Weighted `CPT`-odd sum vanishes whenever `w` is `CPT`-even (`w (conjState i) = w i`). -/
theorem btf_cpt_odd_weighted_charge_zero {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (w B : Fin n → R)
    (hW : ∀ i : Fin n, w (conjState i) = w i)
    (hOdd : ∀ i : Fin n, B (conjState i) = -B i) :
    natCast 2 * finSum (fun i : Fin n => w i * B i) = 0 :=
  btf_cpt_odd_total_charge_zero conjState hInv (fun i => w i * B i)
    (fun i => by rw [hW i, hOdd i, mul_neg])

/-- **Sakharov Condition 1 (`btf_sakharov1_b_conservation_kills_baryogenesis`)**:
    If every active transition conserves `B` (`∀ i f, P i f * (B f - B i) = 0`), then net baryon
    change vanishes for any initial ensemble `w` (even arbitrarily far from equilibrium and even
    with arbitrary `CP`-violation). -/
theorem btf_sakharov1_b_conservation_kills_baryogenesis {n : Nat}
    (P : Fin n → Fin n → R) (w B : Fin n → R)
    (hCons : ∀ i f : Fin n, P i f * (B f - B i) = 0) :
    finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * (B f - B i))) = 0 := by
  refine finSum_eq_zero (fun i => finSum_eq_zero (fun f => ?_))
  rw [mul_assoc, hCons i f, mul_zero]

/-- **Sakharov Condition 2 (`btf_sakharov2_cp_invariance_kills_baryogenesis`)**:
    If `CP`-invariance holds (`P_{i → f} = P_{ī → f̄}`) and the initial ensemble is `CP`-symmetric
    (`w(ī) = w(i)`), then EVEN OUT OF EQUILIBRIUM (no energy-shell balance and no unitarity
    required), net baryon generation vanishes identically:
      `2 * ∑_{i, f} w(i) P_{i → f} (B(f) - B(i)) = 0`. -/
theorem btf_sakharov2_cp_invariance_kills_baryogenesis {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (P : Fin n → Fin n → R) (w B : Fin n → R)
    (hW : ∀ i : Fin n, w (conjState i) = w i)
    (hOdd : ∀ i : Fin n, B (conjState i) = -B i)
    (hCP : ∀ i f : Fin n, P (conjState i) (conjState f) = P i f) :
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * (B f - B i))) = 0 := by
  let F : Fin n → Fin n → R := fun i f => w i * P i f * (B f - B i)
  change natCast 2 * finSum (fun i => finSum (fun f => F i f)) = 0
  rw [natCast_two_eq_one_add_one, right_distrib, one_mul]
  conv => lhs; rhs; rw [← btf_finSum_involution_pair conjState hInv F]
  rw [← finSum_add]
  refine finSum_eq_zero (fun i => ?_)
  rw [← finSum_add]
  refine finSum_eq_zero (fun f => ?_)
  change w i * P i f * (B f - B i) +
    w (conjState i) * P (conjState i) (conjState f) * (B (conjState f) - B (conjState i)) = 0
  rw [hW i, hCP i f, hOdd f, hOdd i]
  poly_ring_r

/-- **Unitarity Alone Kills Max-Entropy Baryogenesis (`btf_unitarity_alone_kills_maxent_baryogenesis`)**:
    Without assuming `CP`-invariance (`P_{i → f} ≠ P_{ī → f̄}` allowed) and without assuming
    `B`-conservation, any unitary `S` (`S S† = I_n`) annihilates uniform-equilibrium final baryon
    expectation:
      `2 * ∑_{i, f} P_{i → f} B(f) = 2 * ∑_f B(f) (∑_i P_{i → f}) = 2 * ∑_f B(f) = 0`. -/
theorem btf_unitarity_alone_kills_maxent_baryogenesis {n : Nat}
    (S : Mat n n (ComplexPair R)) (hRight : matMul S (cAdjoint S) = matId n)
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (B : Fin n → R) (hOdd : ∀ i : Fin n, B (conjState i) = -B i) :
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => btf_transProb S i f * B f)) = 0 := by
  have hRow := btf_unitary_transProb_row_sum S hRight
  have hRed : finSum (fun i : Fin n => finSum (fun f : Fin n => btf_transProb S i f * B f)) =
      finSum B := by
    rw [finSum_comm]
    refine finSum_congr (fun f => ?_)
    rw [finSum_mul_right, hRow f, one_mul]
  rw [hRed]
  exact btf_cpt_odd_total_charge_zero conjState hInv B hOdd

/-- **Toussaint–Treiman–Wilczek–Zee Doubly-Stochastic Unitarity Zero-Baryogenesis Theorem
    (`btf_unitarity_doubly_stochastic_zero_baryogenesis`)**:
    For any unitary `S` (`IsUnitaryMat S`) — even with arbitrary `B`-violation and arbitrary
    `CP`-violation — `P_{i → f} = |S_{f,i}|^2` is doubly stochastic and:
    1. Uniform-ensemble net baryon change vanishes identically: `∑_{i, f} P_{i → f} (B(f) - B(i)) = 0`.
    2. Uniform-ensemble final baryon expectation vanishes: `2 * ∑_{i, f} P_{i → f} B(f) = 0`.
    3. For any energy-shell Boltzmann weights (`∀ i f, w i * P_{i → f} = w f * P_{i → f}`) with
       `CPT`-invariant masses (`w (conjState i) = w i`), both net baryon change
       `∑_{i, f} w(i) P_{i → f} (B(f) - B(i)) = 0` and final baryon expectation
       `2 * ∑_{i, f} w(i) P_{i → f} B(f) = 0` vanish identically -/
theorem btf_unitarity_doubly_stochastic_zero_baryogenesis {n : Nat}
    (S : Mat n n (ComplexPair R)) (hU : IsUnitaryMat S)
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (w B : Fin n → R)
    (hW : ∀ i : Fin n, w (conjState i) = w i)
    (hOdd : ∀ i : Fin n, B (conjState i) = -B i)
    (hShell : ∀ i f : Fin n, w i * btf_transProb S i f = w f * btf_transProb S i f) :
    (∀ i : Fin n, finSum (fun f : Fin n => btf_transProb S i f) = 1) ∧
    (∀ f : Fin n, finSum (fun i : Fin n => btf_transProb S i f) = 1) ∧
    finSum (fun i : Fin n => finSum (fun f : Fin n => btf_transProb S i f * (B f - B i))) = 0 ∧
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => btf_transProb S i f * B f)) = 0 ∧
    finSum (fun i : Fin n => finSum (fun f : Fin n => w i * btf_transProb S i f * (B f - B i))) = 0 ∧
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * btf_transProb S i f * B f)) = 0 := by
  have hCol := btf_unitary_transProb_col_sum S hU.1
  have hRow := btf_unitary_transProb_row_sum S hU.2
  have hUnifDelta : finSum (fun i => finSum (fun f => btf_transProb S i f * (B f - B i))) = 0 := by
    have hExp : ∀ i f : Fin n,
        btf_transProb S i f * (B f - B i) = btf_transProb S i f * B f - btf_transProb S i f * B i :=
      fun i f => mul_sub _ _ _
    rw [finSum_congr (fun i => finSum_congr (fun f => hExp i f)),
        finSum_congr (fun i => finSum_sub _ _), finSum_sub]
    have h1 : finSum (fun i => finSum (fun f => btf_transProb S i f * B f)) = finSum B := by
      rw [finSum_comm]
      exact finSum_congr (fun f => by rw [finSum_mul_right, hRow f, one_mul])
    have h2 : finSum (fun i => finSum (fun f => btf_transProb S i f * B i)) = finSum B :=
      finSum_congr (fun i => by rw [finSum_mul_right, hCol i, one_mul])
    rw [h1, h2, sub_self]
  have hThermFinal :
      finSum (fun i => finSum (fun f => w i * btf_transProb S i f * B f)) =
      finSum (fun f => w f * B f) := by
    calc finSum (fun i => finSum (fun f => w i * btf_transProb S i f * B f))
        = finSum (fun i => finSum (fun f => w f * btf_transProb S i f * B f)) :=
            finSum_congr (fun i => finSum_congr (fun f => by rw [hShell i f]))
      _ = finSum (fun f => finSum (fun i => btf_transProb S i f * (w f * B f))) := by
            rw [finSum_comm]
            exact finSum_congr (fun f => finSum_congr (fun i => by poly_ring_r))
      _ = finSum (fun f => w f * B f) :=
            finSum_congr (fun f => by rw [finSum_mul_right, hRow f, one_mul])
  have hThermInit :
      finSum (fun i => finSum (fun f => w i * btf_transProb S i f * B i)) =
      finSum (fun i => w i * B i) := by
    refine finSum_congr (fun i => ?_)
    calc finSum (fun f => w i * btf_transProb S i f * B i)
        = finSum (fun f => btf_transProb S i f * (w i * B i)) :=
            finSum_congr (fun f => by poly_ring_r)
      _ = finSum (fun f => btf_transProb S i f) * (w i * B i) := finSum_mul_right _ _
      _ = w i * B i := by rw [hCol i, one_mul]
  have hThermDelta :
      finSum (fun i => finSum (fun f => w i * btf_transProb S i f * (B f - B i))) = 0 := by
    have hExp : ∀ i f : Fin n,
        w i * btf_transProb S i f * (B f - B i) =
          w i * btf_transProb S i f * B f - w i * btf_transProb S i f * B i :=
      fun i f => mul_sub _ _ _
    rw [finSum_congr (fun i => finSum_congr (fun f => hExp i f)),
        finSum_congr (fun i => finSum_sub _ _), finSum_sub, hThermFinal, hThermInit, sub_self]
  refine ⟨hCol, hRow, hUnifDelta,
    btf_unitarity_alone_kills_maxent_baryogenesis S hU.2 conjState hInv B hOdd,
    hThermDelta, ?_⟩
  rw [hThermFinal]
  exact btf_cpt_odd_weighted_charge_zero conjState hInv w B hW hOdd

/-- **Stochastic + `CPT`-Reciprocity Automatically Implies Double Stochasticity
    (`btf_stochastic_cpt_implies_doubly_stochastic`)**:
    Even without explicit complex amplitudes, if a transition kernel `P` conserves total outgoing
    probability (`∀ i, ∑_f P_{i → f} = 1`) and obeys `CPT` reciprocity (`P_{i → f} = P_{f̄ → ī}`),
    then every incoming row sum equals `1`: `∀ f, ∑_i P_{i → f} = 1`. -/
theorem btf_stochastic_cpt_implies_doubly_stochastic {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (P : Fin n → Fin n → R)
    (hCol : ∀ i : Fin n, finSum (fun f : Fin n => P i f) = 1)
    (hCPT : ∀ i f : Fin n, P i f = P (conjState f) (conjState i)) (f : Fin n) :
    finSum (fun i : Fin n => P i f) = 1 := by
  calc finSum (fun i => P i f)
      = finSum (fun i => P (conjState f) (conjState i)) :=
          finSum_congr (fun i => hCPT i f)
    _ = finSum (fun j => P (conjState f) j) :=
          btf_finSum_involution conjState hInv (fun j => P (conjState f) j)
    _ = 1 := hCol (conjState f)

/-- **Thermal Boltzmann `CPT`-Reciprocity Cancellation
    (`btf_cpt_reciprocity_boltzmann_zero_baryogenesis`)**:
    Under probability conservation (`∑_f P_{i → f} = 1`), `CPT`-reciprocity (`P_{i → f} = P_{f̄ → ī}`),
    `CPT`-even Boltzmann weights (`w(ī) = w(i)`), `CPT`-odd baryon number (`B(ī) = -B(i)`), and
    energy-shell detailed balance (`w(i) P_{i → f} = w(f̄) P_{f̄ → ī}`), net thermal baryon change
    and final baryon expectation vanish identically:
      `2 * ∑_{i, f} w(i) P_{i → f} (B(f) - B(i)) = 0` and
      `2 * ∑_{i, f} w(i) P_{i → f} B(f) = 0`.
    Consequently, **non-unital out-of-equilibrium entropy export (`w(i) ≠ w(f)`) is algebraically
    mandatory for `⟨ΔB⟩ ≠ 0`**. -/
theorem btf_cpt_reciprocity_boltzmann_zero_baryogenesis {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (P : Fin n → Fin n → R) (w B : Fin n → R)
    (hCol : ∀ i : Fin n, finSum (fun f : Fin n => P i f) = 1)
    (hW : ∀ i : Fin n, w (conjState i) = w i)
    (hOdd : ∀ i : Fin n, B (conjState i) = -B i)
    (hCPT : ∀ i f : Fin n, P i f = P (conjState f) (conjState i))
    (hShell : ∀ i f : Fin n, w i * P i f = w (conjState f) * P (conjState f) (conjState i)) :
    finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * (B f - B i))) = 0 ∧
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * (B f - B i))) = 0 ∧
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * B f)) = 0 := by
  have hRow : ∀ f : Fin n, finSum (fun i : Fin n => P i f) = 1 :=
    btf_stochastic_cpt_implies_doubly_stochastic conjState hInv P hCol hCPT
  have hShellEq : ∀ i f : Fin n, w i * P i f = w f * P i f := fun i f => by
    rw [hShell i f, hW f, ← hCPT i f]
  have hFinal :
      finSum (fun i => finSum (fun f => w i * P i f * B f)) = finSum (fun f => w f * B f) := by
    calc finSum (fun i => finSum (fun f => w i * P i f * B f))
        = finSum (fun i => finSum (fun f => w f * P i f * B f)) :=
            finSum_congr (fun i => finSum_congr (fun f => by rw [hShellEq i f]))
      _ = finSum (fun f => finSum (fun i => P i f * (w f * B f))) := by
            rw [finSum_comm]
            exact finSum_congr (fun f => finSum_congr (fun i => by poly_ring_r))
      _ = finSum (fun f => w f * B f) :=
            finSum_congr (fun f => by rw [finSum_mul_right, hRow f, one_mul])
  have hInit :
      finSum (fun i => finSum (fun f => w i * P i f * B i)) = finSum (fun i => w i * B i) := by
    refine finSum_congr (fun i => ?_)
    calc finSum (fun f => w i * P i f * B i)
        = finSum (fun f => P i f * (w i * B i)) := finSum_congr (fun f => by poly_ring_r)
      _ = finSum (fun f => P i f) * (w i * B i) := finSum_mul_right _ _
      _ = w i * B i := by rw [hCol i, one_mul]
  have hDelta :
      finSum (fun i => finSum (fun f => w i * P i f * (B f - B i))) = 0 := by
    have hExp : ∀ i f : Fin n, w i * P i f * (B f - B i) = w i * P i f * B f - w i * P i f * B i :=
      fun i f => mul_sub _ _ _
    rw [finSum_congr (fun i => finSum_congr (fun f => hExp i f)),
        finSum_congr (fun i => finSum_sub _ _), finSum_sub, hFinal, hInit, sub_self]
  refine ⟨hDelta, by rw [hDelta, mul_zero], ?_⟩
  rw [hFinal]
  exact btf_cpt_odd_weighted_charge_zero conjState hInv w B hW hOdd

/-- Convenience alias (`btf_cpt_boltzmann_equilibrium_zero_baryogenesis`) for degenerate-shell
    Boltzmann weights `w i = w f` on transitions. -/
theorem btf_cpt_boltzmann_equilibrium_zero_baryogenesis {n : Nat}
    (conjState : Fin n → Fin n) (hInv : ∀ i : Fin n, conjState (conjState i) = i)
    (P : Fin n → Fin n → R) (w B : Fin n → R)
    (hCol : ∀ i : Fin n, finSum (fun f : Fin n => P i f) = 1)
    (hW : ∀ i : Fin n, w (conjState i) = w i)
    (hOdd : ∀ i : Fin n, B (conjState i) = -B i)
    (hCPT : ∀ i f : Fin n, P i f = P (conjState f) (conjState i))
    (hDegShell : ∀ i f : Fin n, w i * P i f = w f * P i f) :
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * (B f - B i))) = 0 ∧
    natCast 2 * finSum (fun i : Fin n => finSum (fun f : Fin n => w i * P i f * B f)) = 0 := by
  have hRes := btf_cpt_reciprocity_boltzmann_zero_baryogenesis conjState hInv P w B hCol hW hOdd hCPT
    (fun i f => by rw [hDegShell i f, hW f, ← hCPT i f])
  exact ⟨hRes.2.1, hRes.2.2⟩

/-- Concrete 6-state `CPT`-involution (`0 ↔ 1`, `2 ↔ 3`, `4 ↔ 5`) modeling `(X, X̄, f1, f̄1, f2, f̄2)`. -/
def btf_sakharovConj6 (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨5, by decide⟩
  | _ => ⟨4, by decide⟩

/-- `CPT`-odd baryon assignment on the 6-state decay system: `B(f1) = +1`, `B(f̄1) = -1`, others `0`. -/
def btf_sakharovB6 (i : Fin 6) : R :=
  match i.val with
  | 2 => 1
  | 3 => -1
  | _ => 0

/-- Parametric 6-state doubly-stochastic `CPT`-reciprocal transition matrix with `B`- and `CP`-violation
    (branching ratios `p` for `X → f1`, `q` for `X̄ → f̄1`, plus the unitarity-mandated `f1 → f2`
    scattering channel `p - q` of Weinberg / Kolb–Wolfram). -/
def btf_sakharovP6 (p q : R) (i f : Fin 6) : R :=
  match i.val, f.val with
  | 0, 2 => p
  | 0, 4 => 1 - p
  | 1, 3 => q
  | 1, 5 => 1 - q
  | 2, 0 => q
  | 2, 2 => 1 - p
  | 2, 4 => p - q
  | 3, 1 => p
  | 3, 3 => 1 - p
  | 4, 0 => 1 - q
  | 4, 4 => q
  | 5, 1 => 1 - p
  | 5, 3 => p - q
  | 5, 5 => q
  | _, _ => 0

/-- **Non-Vacuity & Out-of-Equilibrium Witness (`btf_sakharov_out_of_equilibrium_witness`)**:
    The 6-state `btf_sakharovP6 p q` kernel is stochastic (`∑_f P_{i → f} = 1`) and exact
    `CPT`-reciprocal (`P_{i → f} = P_{f̄ → ī}`), yields `⟨ΔB⟩ = 0` in uniform thermal equilibrium
    `w_eq = (1, 1, 1, 1, 1, 1)`, yet generates exact net baryon asymmetry `⟨ΔB⟩ = p - q` under
    out-of-equilibrium `CP`-symmetric heavy-boson decay `w_neq = (1, 1, 0, 0, 0, 0)` -/
theorem btf_sakharov_out_of_equilibrium_witness (p q : R) :
    (∀ i : Fin 6, btf_sakharovConj6 (btf_sakharovConj6 i) = i) ∧
    (∀ i : Fin 6, btf_sakharovB6 (R := R) (btf_sakharovConj6 i) = -btf_sakharovB6 i) ∧
    (∀ i : Fin 6, finSum (fun f : Fin 6 => btf_sakharovP6 p q i f) = 1) ∧
    (∀ i f : Fin 6,
      btf_sakharovP6 p q i f = btf_sakharovP6 p q (btf_sakharovConj6 f) (btf_sakharovConj6 i)) ∧
    finSum (fun i : Fin 6 => finSum (fun f : Fin 6 =>
      (1 : R) * btf_sakharovP6 p q i f * (btf_sakharovB6 f - btf_sakharovB6 i))) = 0 ∧
    let wNeq : Fin 6 → R := fun i => if i.val < 2 then 1 else 0
    finSum (fun i : Fin 6 => finSum (fun f : Fin 6 =>
      wNeq i * btf_sakharovP6 p q i f * (btf_sakharovB6 f - btf_sakharovB6 i))) = p - q := by
  have hInv : ∀ i : Fin 6, btf_sakharovConj6 (btf_sakharovConj6 i) = i :=
    btf_forall_fin6 rfl rfl rfl rfl rfl rfl
  have hOdd : ∀ i : Fin 6, btf_sakharovB6 (R := R) (btf_sakharovConj6 i) = -btf_sakharovB6 i :=
    btf_forall_fin6
      (by change (0 : R) = -0; poly_ring_r)
      (by change (0 : R) = -0; poly_ring_r)
      (by change (-1 : R) = -1; rfl)
      (by change (1 : R) = -(-1); poly_ring_r)
      (by change (0 : R) = -0; poly_ring_r)
      (by change (0 : R) = -0; poly_ring_r)
  have hCol : ∀ i : Fin 6, finSum (fun f : Fin 6 => btf_sakharovP6 p q i f) = 1 :=
    btf_forall_fin6
      (by change ((((((0 : R) + 0) + 0) + p) + 0) + (1 - p)) + 0 = 1; poly_ring_r)
      (by change ((((((0 : R) + 0) + 0) + 0) + q) + 0) + (1 - q) = 1; poly_ring_r)
      (by change ((((((0 : R) + q) + 0) + (1 - p)) + 0) + (p - q)) + 0 = 1; poly_ring_r)
      (by change ((((((0 : R) + 0) + p) + 0) + (1 - p)) + 0) + 0 = 1; poly_ring_r)
      (by change ((((((0 : R) + (1 - q)) + 0) + 0) + 0) + q) + 0 = 1; poly_ring_r)
      (by change ((((((0 : R) + 0) + (1 - p)) + 0) + (p - q)) + 0) + q = 1; poly_ring_r)
  have hCPT : ∀ i f : Fin 6,
      btf_sakharovP6 p q i f = btf_sakharovP6 p q (btf_sakharovConj6 f) (btf_sakharovConj6 i) :=
    btf_forall_fin6
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
      (btf_forall_fin6 rfl rfl rfl rfl rfl rfl)
  have hEq0 :
      finSum (fun i : Fin 6 => finSum (fun f : Fin 6 =>
        (1 : R) * btf_sakharovP6 p q i f * (btf_sakharovB6 f - btf_sakharovB6 i))) = 0 :=
    (btf_cpt_reciprocity_boltzmann_zero_baryogenesis btf_sakharovConj6 hInv
      (btf_sakharovP6 p q) (fun _ => 1) btf_sakharovB6 hCol (fun _ => rfl) hOdd hCPT
      (fun i f => by rw [hCPT i f])).1
  refine ⟨hInv, hOdd, hCol, hCPT, hEq0, ?_⟩
  simp only [finSum, btf_sakharovP6, btf_sakharovB6, Fin.val_castSucc, Fin.val_last]
  simp only [show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
    show ¬ (2 : Nat) < 2 by decide, show ¬ (3 : Nat) < 2 by decide,
    show ¬ (4 : Nat) < 2 by decide, show ¬ (5 : Nat) < 2 by decide, ↓reduceIte]
  poly_ring_r

end BtfSakharovUnitarityCPT

/-! #### Part 1C: Nanopoulos–Weinberg (1979) Two-Path & Multi-Path Quantum Interference Laws -/

section BtfNanopoulosWeinberg

open CommRingOps ComplexPair

variable {R : Type} [CommRingOps R]

/-- **Tree-Level / Single-Path `CP` Asymmetry Vanishes (`btf_tree_level_cp_asymmetry_zero`)**:
    A single decay diagram with coupling `g` and kinematic amplitude `A` has identically zero
    `CP` rate asymmetry: `|g A|^2 - |conj g * A|^2 = 0`. -/
theorem btf_tree_level_cp_asymmetry_zero (g A : ComplexPair R) :
    normSq (g * A) - normSq (conj g * A) = 0 := by
  simp only [normSq, mul_re, mul_im, conj_re, conj_im]
  poly_ring_r

/-- **Nanopoulos–Weinberg (1979) Exact Two-Path Quantum Interference Law
    (`btf_two_path_cp_asymmetry_interference_law`)**:
    For process amplitude `A_{i → f} = g_1 A_1 + g_2 A_2` and `CP`-conjugate amplitude
    `A_{ī → f̄} = conj g_1 * A_1 + conj g_2 * A_2`:
      `|g_1 A_1 + g_2 A_2|^2 - |conj g_1 A_1 + conj g_2 A_2|^2
        = -4 * Im(g_1 * conj g_2) * Im(A_1 * conj A_2)`. -/
theorem btf_two_path_cp_asymmetry_interference_law (g1 g2 A1 A2 : ComplexPair R) :
    normSq (g1 * A1 + g2 * A2) - normSq (conj g1 * A1 + conj g2 * A2) =
      -(natCast 4) * (g1 * conj g2).im * (A1 * conj A2).im := by
  rw [btf_natCast_four]
  simp only [normSq, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  poly_ring_r

/-- Pairwise bilinear antisymmetric identity behind general `K`-path `CP` interference. -/
private theorem btf_cross_term_cp_diff (ga gb Aa Ab : ComplexPair R) :
    ((ga * Aa) * conj (gb * Ab) - (conj ga * Aa) * conj (conj gb * Ab)).re =
      -(natCast 2) * (ga * conj gb).im * (Aa * conj Ab).im := by
  rw [natCast_two_eq_one_add_one]
  simp only [sub_re, mul_re, mul_im, conj_re, conj_im]
  poly_ring_r

/-- Real part of `normSq (∑_a z_a)` expands as `∑_{a, b} Re(z_a * conj z_b)`. -/
theorem btf_normSq_finSum_eq_double_re {K : Nat} (z : Fin K → ComplexPair R) :
    normSq (finSum z) = finSum (fun a : Fin K => finSum (fun b : Fin K => (z a * conj (z b)).re)) := by
  have h1 : ofReal (normSq (finSum z)) =
      finSum (fun a : Fin K => finSum (fun b : Fin K => z a * conj (z b))) := by
    rw [← mul_conj, conj_finSum, ← finSum_mul_right]
    exact finSum_congr (fun a => (finSum_mul_left (z a) (fun b => conj (z b))).symm)
  have hre := congrArg ComplexPair.re h1
  simp only [ofReal_re] at hre
  have hFinRe : ∀ {m : Nat} (w : Fin m → ComplexPair R),
      (finSum w).re = finSum (fun i : Fin m => (w i).re) := by
    intro m w
    induction m with
    | zero => rfl
    | succ m ih => simp only [finSum, add_re, ih]
  rw [hre, hFinRe]
  exact finSum_congr (fun a => hFinRe (fun b => z a * conj (z b)))

/-- **General `K`-Path Nanopoulos–Weinberg Quantum Interference Law
    (`btf_multi_path_cp_asymmetry_interference_law`)**:
    For any number `K` of interfering Feynman diagrams:
      `|∑_a g_a A_a|^2 - |∑_a conj g_a * A_a|^2 = -2 * ∑_{a, b} Im(g_a conj g_b) Im(A_a conj A_b)`. -/
theorem btf_multi_path_cp_asymmetry_interference_law {K : Nat}
    (g A : Fin K → ComplexPair R) :
    normSq (finSum (fun a : Fin K => g a * A a)) -
      normSq (finSum (fun a : Fin K => conj (g a) * A a)) =
      -(natCast 2) * finSum (fun a : Fin K => finSum (fun b : Fin K =>
        (g a * conj (g b)).im * (A a * conj (A b)).im)) := by
  rw [btf_normSq_finSum_eq_double_re, btf_normSq_finSum_eq_double_re, ← finSum_sub]
  calc finSum (fun a => finSum (fun b => (g a * A a * conj (g b * A b)).re) -
          finSum (fun b => (conj (g a) * A a * conj (conj (g b) * A b)).re))
      = finSum (fun a => finSum (fun b =>
          (g a * A a * conj (g b * A b) - conj (g a) * A a * conj (conj (g b) * A b)).re)) :=
          finSum_congr (fun a => by rw [← finSum_sub]; rfl)
    _ = finSum (fun a => finSum (fun b =>
          -(natCast 2) * ((g a * conj (g b)).im * (A a * conj (A b)).im))) :=
          finSum_congr (fun a => finSum_congr (fun b => by
            rw [btf_cross_term_cp_diff, mul_assoc]))
    _ = -(natCast 2) * finSum (fun a => finSum (fun b =>
          (g a * conj (g b)).im * (A a * conj (A b)).im)) := by
          rw [finSum_congr (fun a => finSum_mul_left _ _), finSum_mul_left]

/-- **Necessary Conditions for Two-Path `CP` Asymmetry (`btf_two_path_cp_asymmetry_requires_both_phases`)**:
    Over any `LinearOrderedCommRing R`, a nonzero two-path `CP` rate asymmetry requires both a
    complex relative weak/coupling phase (`Im(g1 * conj g2) ≠ 0`) and a nontrivial absorptive
    quantum loop phase (`Im(A1 * conj A2) ≠ 0`). -/
theorem btf_two_path_cp_asymmetry_requires_both_phases
    {S : Type} [LinearOrderedCommRing S] (g1 g2 A1 A2 : ComplexPair S)
    (hNe : normSq (g1 * A1 + g2 * A2) ≠ normSq (conj g1 * A1 + conj g2 * A2)) :
    (g1 * conj g2).im ≠ 0 ∧ (A1 * conj A2).im ≠ 0 := by
  have hDiff : normSq (g1 * A1 + g2 * A2) - normSq (conj g1 * A1 + conj g2 * A2) ≠ 0 :=
    fun h => hNe ((sub_eq_zero_iff _ _).mp h)
  rw [btf_two_path_cp_asymmetry_interference_law] at hDiff
  constructor
  · intro hg
    apply hDiff
    rw [hg, mul_zero, zero_mul]
  · intro hA
    apply hDiff
    rw [hA, mul_zero]

/-- Explicit integer witness saturating two-path interference: `g1 = 1, g2 = i, A1 = 1, A2 = i`
    gives `|1 + i^2|^2 - |1 - i^2|^2 = 0 - 4 = -4 ≠ 0`. -/
theorem btf_two_path_cp_asymmetry_witness :
    let g1 : ComplexPair Int := ⟨1, 0⟩
    let g2 : ComplexPair Int := ⟨0, 1⟩
    let A1 : ComplexPair Int := ⟨1, 0⟩
    let A2 : ComplexPair Int := ⟨0, 1⟩
    normSq (g1 * A1 + g2 * A2) - normSq (conj g1 * A1 + conj g2 * A2) = -4 := by
  decide

end BtfNanopoulosWeinberg

/-! ### Part 2: Exact `15`-Fermion (`SM15`) vs. `16`-Fermion (`SM16` + `ν_R^c`) Chiral Anomaly Table -/

section BtfStandardModelAnomalies

/-- Left-handed Weyl fermion multiplet under `SU(3)_c × SU(2)_L × U(1)_Y` with cleared-integer
    hypercharge `y6 = 6 Y`, baryon number `b3 = 3 B`, and lepton number `l3 = 3 L`. -/
structure BtfWeylMultiplet where
  colorDim    : Int  -- SU(3)_c representation dimension (3 or 1)
  colorIdx    : Int  -- 2 * T(R_3): 1 for 3 or 3bar, 0 for singlet
  colorChiral : Int  -- cubic SU(3)^3 chiral index: +1 for 3, -1 for 3bar, 0 for singlet
  weakDim     : Int  -- SU(2)_L representation dimension (2 or 1)
  weakIdx     : Int  -- 2 * T(R_2): 1 for doublet 2, 0 for singlet
  y6          : Int  -- 6 * Y
  b3          : Int  -- 3 * B
  l3          : Int  -- 3 * L
  deriving Repr, DecidableEq

/-- Total number of left-handed Weyl states in the multiplet (`colorDim * weakDim`). -/
def BtfWeylMultiplet.mult (m : BtfWeylMultiplet) : Int := m.colorDim * m.weakDim

/-- Cleared integer `3 * (B - L)`. -/
def BtfWeylMultiplet.bl3 (m : BtfWeylMultiplet) : Int := m.b3 - m.l3

/-- Cleared integer `3 * (B + L)`. -/
def BtfWeylMultiplet.bpl3 (m : BtfWeylMultiplet) : Int := m.b3 + m.l3

/-- One generation of `15` Standard Model left-handed Weyl fermions:
    `Q_L (3,2,+1/6)`, `u_R^c (3bar,1,-2/3)`, `d_R^c (3bar,1,+1/3)`,
    `L_L (1,2,-1/2)`, `e_R^c (1,1,+1)`. -/
def btf_sm15Reps : List BtfWeylMultiplet :=
  [ { colorDim := 3, colorIdx := 1, colorChiral :=  1, weakDim := 2, weakIdx := 1, y6 :=  1, b3 :=  1, l3 :=  0 } -- Q_L
  , { colorDim := 3, colorIdx := 1, colorChiral := -1, weakDim := 1, weakIdx := 0, y6 := -4, b3 := -1, l3 :=  0 } -- u_R^c
  , { colorDim := 3, colorIdx := 1, colorChiral := -1, weakDim := 1, weakIdx := 0, y6 :=  2, b3 := -1, l3 :=  0 } -- d_R^c
  , { colorDim := 1, colorIdx := 0, colorChiral :=  0, weakDim := 2, weakIdx := 1, y6 := -3, b3 :=  0, l3 :=  3 } -- L_L
  , { colorDim := 1, colorIdx := 0, colorChiral :=  0, weakDim := 1, weakIdx := 0, y6 :=  6, b3 :=  0, l3 := -3 } -- e_R^c
  ]

/-- Right-handed sterile neutrino `ν_R^c` (`SU(3)×SU(2)×U(1)_Y` singlet with `L = -1`, `(B-L)_3 = +3`). -/
def btf_nuRRep : BtfWeylMultiplet :=
  { colorDim := 1, colorIdx := 0, colorChiral := 0, weakDim := 1, weakIdx := 0, y6 := 0, b3 := 0, l3 := -3 }

/-- Arbitrary `SU(3)_c × SU(2)_L × U(1)_Y`-neutral Weyl singlet with `(B-L)_3 = q` (`b3 = q, l3 = 0`
    or equivalently `b3 = 0, l3 = -q`; we parameterize directly via `l3 = -q`). -/
def btf_smNeutralSinglet (q : Int) : BtfWeylMultiplet :=
  { colorDim := 1, colorIdx := 0, colorChiral := 0, weakDim := 1, weakIdx := 0, y6 := 0, b3 := 0, l3 := -q }

/-- One generation of `16` left-handed Weyl fermions (`SM15 + ν_R^c`, matching the `SO(10)` spinor `16`). -/
def btf_sm16Reps : List BtfWeylMultiplet := btf_sm15Reps ++ [btf_nuRRep]

/-- Structural integer sum over a list of Weyl multiplets. -/
def btf_repSum (reps : List BtfWeylMultiplet) (f : BtfWeylMultiplet → Int) : Int :=
  reps.foldl (fun acc m => acc + f m) 0

theorem btf_repSum_append (xs ys : List BtfWeylMultiplet) (f : BtfWeylMultiplet → Int) :
    btf_repSum (xs ++ ys) f = btf_repSum xs f + btf_repSum ys f := by
  unfold btf_repSum
  have hshift : ∀ (zs : List BtfWeylMultiplet) (a : Int),
      zs.foldl (fun acc m => acc + f m) a = a + zs.foldl (fun acc m => acc + f m) 0 := by
    intro zs
    induction zs with
    | nil => intro a; simp
    | cons z zs ih =>
        intro a
        simp only [List.foldl]
        rw [ih (a + f z), ih (0 + f z)]
        omega
  rw [List.foldl_append, hshift]

/-- Total Weyl fermion count `∑ mult`. -/
def btf_weylCount (reps : List BtfWeylMultiplet) : Int :=
  btf_repSum reps (fun m => m.mult)

/-- Mixed `SU(3)_c^2 U(1)_Q` anomaly coefficient: `∑ (colorIdx * weakDim) * Q`. -/
def btf_su3SqAnomaly (reps : List BtfWeylMultiplet) (q : BtfWeylMultiplet → Int) : Int :=
  btf_repSum reps (fun m => m.colorIdx * m.weakDim * q m)

/-- Mixed `SU(2)_L^2 U(1)_Q` anomaly coefficient (summed over all left-handed doublet states):
    `∑ (colorDim * weakDim * weakIdx) * Q`. -/
def btf_su2SqAnomaly (reps : List BtfWeylMultiplet) (q : BtfWeylMultiplet → Int) : Int :=
  btf_repSum reps (fun m => m.colorDim * m.weakDim * m.weakIdx * q m)

/-- Gravitational `Grav^2 U(1)_Q` linear anomaly coefficient: `∑ mult * Q`. -/
def btf_gravAnomaly (reps : List BtfWeylMultiplet) (q : BtfWeylMultiplet → Int) : Int :=
  btf_repSum reps (fun m => m.mult * q m)

/-- Cubic `U(1)_Q^3` anomaly coefficient: `∑ mult * Q^3`. -/
def btf_cubicAnomaly (reps : List BtfWeylMultiplet) (q : BtfWeylMultiplet → Int) : Int :=
  btf_repSum reps (fun m => m.mult * (q m * q m * q m))

/-- Mixed `U(1)_A^2 U(1)_B` anomaly coefficient: `∑ mult * A^2 * B`. -/
def btf_mixedU1Anomaly (reps : List BtfWeylMultiplet)
    (qA qB : BtfWeylMultiplet → Int) : Int :=
  btf_repSum reps (fun m => m.mult * (qA m * qA m) * qB m)

/-- Pure `SU(3)_c^3` chiral color anomaly coefficient: `∑ colorChiral * weakDim`. -/
def btf_su3CubicAnomaly (reps : List BtfWeylMultiplet) : Int :=
  btf_repSum reps (fun m => m.colorChiral * m.weakDim)

/-- Number of left-handed `SU(2)_L` doublets (must be even to avoid Witten's global `SU(2)` anomaly). -/
def btf_su2DoubletCount (reps : List BtfWeylMultiplet) : Int :=
  btf_repSum reps (fun m => m.colorDim * m.weakIdx)

/-- **`SM15` Exact Hypercharge Anomaly Cancellation (`btf_sm15_all_hypercharge_anomalies_vanish`)**:
    In the 15-fermion Standard Model generation (`∑ mult = 15`), all four hypercharge gauge and
    gravitational anomaly traces vanish identically:
    `SU(3)^2 U(1)_Y = 0`, `SU(2)^2 U(1)_Y = 0`, `Grav^2 U(1)_Y = 0`, `U(1)_Y^3 = 0`. -/
theorem btf_sm15_all_hypercharge_anomalies_vanish :
    btf_weylCount btf_sm15Reps = 15 ∧
    btf_su3SqAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_su2SqAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_gravAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_cubicAnomaly btf_sm15Reps (fun m => m.y6) = 0 := by
  decide

/-- Alias for `btf_sm15_all_hypercharge_anomalies_vanish`. -/
theorem btf_sm15_hypercharge_anomaly_free :
    btf_su3SqAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_su2SqAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_gravAnomaly btf_sm15Reps (fun m => m.y6) = 0 ∧
    btf_cubicAnomaly btf_sm15Reps (fun m => m.y6) = 0 :=
  ⟨btf_sm15_all_hypercharge_anomalies_vanish.2.1,
   btf_sm15_all_hypercharge_anomalies_vanish.2.2.1,
   btf_sm15_all_hypercharge_anomalies_vanish.2.2.2.1,
   btf_sm15_all_hypercharge_anomalies_vanish.2.2.2.2⟩

/-- `SM15` is also free of `SU(3)_c^3` chiral color anomalies and Witten's global `SU(2)_L` anomaly
    (`4` doublets, even), and cancels both mixed `U(1)_Y^2 U(1)_{B-L}` and `U(1)_Y U(1)_{B-L}^2`. -/
theorem btf_sm15_su3_cubic_witten_and_mixed_y_bl_free :
    btf_su3CubicAnomaly btf_sm15Reps = 0 ∧
    btf_su2DoubletCount btf_sm15Reps = 4 ∧
    btf_mixedU1Anomaly btf_sm15Reps (fun m => m.y6) (fun m => m.bl3) = 0 ∧
    btf_mixedU1Anomaly btf_sm15Reps (fun m => m.bl3) (fun m => m.y6) = 0 := by
  decide

/-- **Electroweak Sphaleron Anomaly (`btf_sm_b_plus_l_su2_sphaleron_anomaly`)**:
    In both `SM15` and `SM16`, `B + L` has non-vanishing `SU(2)_L^2 U(1)_{B+L}` anomaly
    `6 * (+1) + 2 * (+3) = +12 ≠ 0` (while `SU(3)_c^2 U(1)_{B+L} = 0`), whereas `B - L` cancels
    both `SU(3)_c^2` and `SU(2)_L^2` (`6 * (+1) + 2 * (-3) = 0`). Thus electroweak sphalerons
    violate `B + L` (escaping Rung-3 local Gauss locking on `B`) while conserving `B - L`. -/
theorem btf_sm_b_plus_l_su2_sphaleron_anomaly :
    btf_su2SqAnomaly btf_sm15Reps (fun m => m.bpl3) = 12 ∧
    btf_su2SqAnomaly btf_sm15Reps (fun m => m.bpl3) ≠ 0 ∧
    btf_su2SqAnomaly btf_sm16Reps (fun m => m.bpl3) = 12 ∧
    btf_su3SqAnomaly btf_sm15Reps (fun m => m.bpl3) = 0 ∧
    btf_su3SqAnomaly btf_sm15Reps (fun m => m.bl3) = 0 ∧
    btf_su2SqAnomaly btf_sm15Reps (fun m => m.bl3) = 0 := by
  decide

/-- **`SM15` Fails `B - L` Gravitational & Cubic Anomalies (`btf_sm15_bl_grav_and_cubic_anomalous`)**:
    Although `B - L` cancels `SU(3)_c^2` and `SU(2)_L^2` in `SM15`, it fails both
    `Grav^2 U(1)_{B-L} = -3 ≠ 0` and `U(1)_{B-L}^3 = -27 ≠ 0` -/
theorem btf_sm15_bl_grav_and_cubic_anomalous :
    btf_gravAnomaly btf_sm15Reps (fun m => m.bl3) = -3 ∧
    btf_gravAnomaly btf_sm15Reps (fun m => m.bl3) ≠ 0 ∧
    btf_cubicAnomaly btf_sm15Reps (fun m => m.bl3) = -27 ∧
    btf_cubicAnomaly btf_sm15Reps (fun m => m.bl3) ≠ 0 := by
  decide

/-- Alias for `btf_sm15_bl_grav_and_cubic_anomalous`. -/
theorem btf_sm15_bl_anomalous :
    btf_gravAnomaly btf_sm15Reps (fun m => m.bl3) ≠ 0 ∧
    btf_cubicAnomaly btf_sm15Reps (fun m => m.bl3) ≠ 0 :=
  ⟨btf_sm15_bl_grav_and_cubic_anomalous.2.1, btf_sm15_bl_grav_and_cubic_anomalous.2.2.2⟩

/-- **`SM16 = SM15 + ν_R^c` Exact All-Anomaly Cancellation (`btf_sm16_nuR_cancels_all_anomalies`)**:
    Adjoining a single sterile right-handed neutrino `ν_R^c` (`Y_6 = 0, (B-L)_3 = +3`) yields `16`
    Weyl fermions per generation and simultaneously cancels all gauge, mixed, and gravitational
    anomalies of `SU(3)_c × SU(2)_L × U(1)_Y × U(1)_{B-L}` -/
theorem btf_sm16_nuR_cancels_all_anomalies :
    btf_weylCount btf_sm16Reps = 16 ∧
    btf_su3CubicAnomaly btf_sm16Reps = 0 ∧
    btf_su2DoubletCount btf_sm16Reps = 4 ∧
    btf_su3SqAnomaly btf_sm16Reps (fun m => m.y6) = 0 ∧
    btf_su2SqAnomaly btf_sm16Reps (fun m => m.y6) = 0 ∧
    btf_gravAnomaly btf_sm16Reps (fun m => m.y6) = 0 ∧
    btf_cubicAnomaly btf_sm16Reps (fun m => m.y6) = 0 ∧
    btf_su3SqAnomaly btf_sm16Reps (fun m => m.bl3) = 0 ∧
    btf_su2SqAnomaly btf_sm16Reps (fun m => m.bl3) = 0 ∧
    btf_gravAnomaly btf_sm16Reps (fun m => m.bl3) = 0 ∧
    btf_cubicAnomaly btf_sm16Reps (fun m => m.bl3) = 0 ∧
    btf_mixedU1Anomaly btf_sm16Reps (fun m => m.y6) (fun m => m.bl3) = 0 ∧
    btf_mixedU1Anomaly btf_sm16Reps (fun m => m.bl3) (fun m => m.y6) = 0 := by
  decide

/-- Constructive integer cubic uniqueness: `q^3 = 27 ↔ q = 3` (via `4(q^2 + 3q + 9) = (2q + 3)^2 + 27 > 0`). -/
theorem btf_int_cube_eq_27_iff (q : Int) : q * q * q = 27 ↔ q = 3 := by
  constructor
  · intro h
    have hFact : (q - 3) * (q * q + 3 * q + 9) = 0 := by
      have hId : (q - 3) * (q * q + 3 * q + 9) = q * q * q - 27 := by poly_ring_r
      rw [hId, h]
      omega
    have hPos : 0 < q * q + 3 * q + 9 := by
      have h4 : 4 * (q * q + 3 * q + 9) = (2 * q + 3) * (2 * q + 3) + 27 := by poly_ring_r
      have hSq : 0 ≤ (2 * q + 3) * (2 * q + 3) := by
        rcases Int.le_total 0 (2 * q + 3) with hp | hn
        · exact Int.mul_nonneg hp hp
        · have hneg : 0 ≤ -(2 * q + 3) := by omega
          have hm := Int.mul_nonneg hneg hneg
          have heq : (-(2 * q + 3)) * (-(2 * q + 3)) = (2 * q + 3) * (2 * q + 3) := by poly_ring_r
          omega
      omega
    rcases Int.mul_eq_zero.mp hFact with h1 | h2
    · omega
    · omega
  · intro h; rw [h]; decide

/-- **Exact Uniqueness of `ν_R^c` Completing `SM15 → SM16` (`btf_unique_singlet_completing_sm16`)**:
    Among all `SU(3)_c × SU(2)_L × U(1)_Y`-neutral left-handed Weyl singlets (`Y_6 = 0`) with
    arbitrary integer `(B-L)_3` charge `q ∈ Z`, extending `SM15` by `btf_smNeutralSinglet q` gives:
    - `Grav^2 U(1)_{B-L} = -3 + q`,
    - `U(1)_{B-L}^3 = -27 + q^3`.
    Therefore `q = +3` (`ν_R^c`, i.e. right-handed `ν_R` with `B - L = -1`) is the unique
    integer charge solving the gravitational anomaly, and the unique integer charge solving
    the cubic anomaly — automatically synchronizing both via the exact cubic coincidence
    `(-27) + 3^3 = 0` -/
theorem btf_unique_singlet_completing_sm16 (q : Int) :
    let ext := btf_sm15Reps ++ [btf_smNeutralSinglet q]
    btf_gravAnomaly ext (fun m => m.bl3) = -3 + q ∧
    btf_cubicAnomaly ext (fun m => m.bl3) = -27 + q * q * q ∧
    (btf_gravAnomaly ext (fun m => m.bl3) = 0 ↔ q = 3) ∧
    (btf_cubicAnomaly ext (fun m => m.bl3) = 0 ↔ q = 3) ∧
    (btf_gravAnomaly ext (fun m => m.bl3) = 0 ↔ btf_cubicAnomaly ext (fun m => m.bl3) = 0) := by
  intro ext
  have hGrav : btf_gravAnomaly ext (fun m => m.bl3) = -3 + q := by
    unfold ext btf_gravAnomaly
    rw [btf_repSum_append]
    have h15 : btf_repSum btf_sm15Reps (fun m => m.mult * m.bl3) = -3 :=
      btf_sm15_bl_grav_and_cubic_anomalous.1
    rw [h15]
    simp [btf_repSum, btf_smNeutralSinglet, BtfWeylMultiplet.mult, BtfWeylMultiplet.bl3]
  have hCubic : btf_cubicAnomaly ext (fun m => m.bl3) = -27 + q * q * q := by
    unfold ext btf_cubicAnomaly
    rw [btf_repSum_append]
    have h15 : btf_repSum btf_sm15Reps (fun m => m.mult * (m.bl3 * m.bl3 * m.bl3)) = -27 :=
      btf_sm15_bl_grav_and_cubic_anomalous.2.2.1
    rw [h15]
    simp [btf_repSum, btf_smNeutralSinglet, BtfWeylMultiplet.mult, BtfWeylMultiplet.bl3]
  have hGravIff : btf_gravAnomaly ext (fun m => m.bl3) = 0 ↔ q = 3 := by
    rw [hGrav]
    constructor
    · intro h; omega
    · intro h; rw [h]; decide
  have hCubicIff : btf_cubicAnomaly ext (fun m => m.bl3) = 0 ↔ q = 3 := by
    rw [hCubic]
    constructor
    · intro h; exact (btf_int_cube_eq_27_iff q).mp (by omega)
    · intro h; rw [h]; decide
  exact ⟨hGrav, hCubic, hGravIff, hCubicIff, hGravIff.trans hCubicIff.symm⟩

/-- Parametric `15`-fermion `SU(3)_c × SU(2)_L` left-handed Weyl generation
    `(3,2) ⊕ (3bar,1) ⊕ (3bar,1) ⊕ (1,2) ⊕ (1,1)` with symbolic integer hypercharges
    `(yQ, yu, yd, yL, ye)`. -/
def btf_sm15ParametricReps (yQ yu yd yL ye : Int) : List BtfWeylMultiplet :=
  [ { colorDim := 3, colorIdx := 1, colorChiral :=  1, weakDim := 2, weakIdx := 1, y6 := yQ, b3 :=  1, l3 :=  0 }
  , { colorDim := 3, colorIdx := 1, colorChiral := -1, weakDim := 1, weakIdx := 0, y6 := yu, b3 := -1, l3 :=  0 }
  , { colorDim := 3, colorIdx := 1, colorChiral := -1, weakDim := 1, weakIdx := 0, y6 := yd, b3 := -1, l3 :=  0 }
  , { colorDim := 1, colorIdx := 0, colorChiral :=  0, weakDim := 2, weakIdx := 1, y6 := yL, b3 :=  0, l3 :=  3 }
  , { colorDim := 1, colorIdx := 0, colorChiral :=  0, weakDim := 1, weakIdx := 0, y6 := ye, b3 :=  0, l3 := -3 }
  ]

theorem btf_sm15ParametricReps_sm :
    btf_sm15ParametricReps 1 (-4) 2 (-3) 6 = btf_sm15Reps := rfl

/-- **Geng–Marshak (`1989`) `SM15` Hypercharge Uniqueness (`btf_geng_marshak_sm15_hypercharge_uniqueness`)**:
    For symbolic integer hypercharges `(yQ, yu, yd, yL, ye)` on the five `SU(3)_c × SU(2)_L`
    multiplets `(3,2), (3bar,1), (3bar,1), (1,2), (1,1)`, the four gauge and gravitational
    hypercharge anomaly conditions (`SU(3)^2 U(1)_Y = 0`, `SU(2)^2 U(1)_Y = 0`,
    `Grav^2 U(1)_Y = 0`, `U(1)_Y^3 = 0`) vanish simultaneously if and only if `(yQ, yu, yd, yL, ye)`
    lies on one of three algebraic branches:
    1. Degenerate vectorlike branch: `yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yd = -yu`,
    2. Standard Model chiral branch: `yu = -4 * yQ ∧ yd = 2 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ`,
    3. `u_R^c ↔ d_R^c` swapped Standard Model branch:
       `yu = 2 * yQ ∧ yd = -4 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ`. -/
theorem btf_geng_marshak_sm15_hypercharge_uniqueness (yQ yu yd yL ye : Int) :
    let reps := btf_sm15ParametricReps yQ yu yd yL ye
    (btf_su3SqAnomaly reps (fun m => m.y6) = 0 ∧
     btf_su2SqAnomaly reps (fun m => m.y6) = 0 ∧
     btf_gravAnomaly reps (fun m => m.y6) = 0 ∧
     btf_cubicAnomaly reps (fun m => m.y6) = 0) ↔
    ((yQ = 0 ∧ yL = 0 ∧ ye = 0 ∧ yd = -yu) ∨
     (yu = -4 * yQ ∧ yd = 2 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ) ∨
     (yu = 2 * yQ ∧ yd = -4 * yQ ∧ yL = -3 * yQ ∧ ye = 6 * yQ)) := by
  intro reps
  have hSu3Eq : btf_su3SqAnomaly reps (fun m => m.y6) = 2 * yQ + yu + yd := by
    change ((((0 + 1 * 2 * yQ) + 1 * 1 * yu) + 1 * 1 * yd) + 0 * 2 * yL) + 0 * 1 * ye = _
    poly_ring_r
  have hSu2Eq : btf_su2SqAnomaly reps (fun m => m.y6) = 6 * yQ + 2 * yL := by
    change ((((0 + 3 * 2 * 1 * yQ) + 3 * 1 * 0 * yu) + 3 * 1 * 0 * yd) + 1 * 2 * 1 * yL) + 1 * 1 * 0 * ye = _
    poly_ring_r
  have hGravEq : btf_gravAnomaly reps (fun m => m.y6) = 6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye := by
    change ((((0 + 3 * 2 * yQ) + 3 * 1 * yu) + 3 * 1 * yd) + 1 * 2 * yL) + 1 * 1 * ye = _
    poly_ring_r
  have hCubEq : btf_cubicAnomaly reps (fun m => m.y6) =
      6 * (yQ * yQ * yQ) + 3 * (yu * yu * yu) + 3 * (yd * yd * yd) +
      2 * (yL * yL * yL) + (ye * ye * ye) := by
    change ((((0 + (3 * 2) * (yQ * yQ * yQ)) + (3 * 1) * (yu * yu * yu)) + (3 * 1) * (yd * yd * yd)) +
      (1 * 2) * (yL * yL * yL)) + (1 * 1) * (ye * ye * ye) = _
    poly_ring_r
  rw [hSu3Eq, hSu2Eq, hGravEq, hCubEq]
  constructor
  · rintro ⟨h3, h2, hg, hc⟩
    have hyd : yd = -2 * yQ - yu := by
      calc yd = (2 * yQ + yu + yd) - 2 * yQ - yu := by poly_ring_r
        _ = 0 - 2 * yQ - yu := by rw [h3]
        _ = -2 * yQ - yu := by poly_ring_r
    have hyL : yL = -3 * yQ := by
      have h2f : (2 : Int) * (yL + 3 * yQ) = 0 := by
        calc (2 : Int) * (yL + 3 * yQ) = 6 * yQ + 2 * yL := by poly_ring_r
          _ = 0 := h2
      rcases Int.mul_eq_zero.mp h2f with h2z | hL0
      · exact absurd h2z (by decide)
      · calc yL = (yL + 3 * yQ) - 3 * yQ := by poly_ring_r
          _ = 0 - 3 * yQ := by rw [hL0]
          _ = -3 * yQ := by poly_ring_r
    have hye : ye = 6 * yQ := by
      calc ye = (6 * yQ + 3 * yu + 3 * yd + 2 * yL + ye) -
            3 * (2 * yQ + yu + yd) - (6 * yQ + 2 * yL) + 6 * yQ := by poly_ring_r
        _ = 0 - 3 * 0 - 0 + 6 * yQ := by rw [hg, h3, h2]
        _ = 6 * yQ := by poly_ring_r
    rw [hyd, hyL, hye] at hc
    have hPoly :
        6 * (yQ * yQ * yQ) + 3 * (yu * yu * yu) +
        3 * ((-2 * yQ - yu) * (-2 * yQ - yu) * (-2 * yQ - yu)) +
        2 * ((-3 * yQ) * (-3 * yQ) * (-3 * yQ)) +
        ((6 * yQ) * (6 * yQ) * (6 * yQ)) =
        (-18 * yQ) * (yu + 4 * yQ) * (yu - 2 * yQ) := by
      poly_ring_r
    rw [hPoly] at hc
    rcases Int.mul_eq_zero.mp hc with h12 | h3f
    · rcases Int.mul_eq_zero.mp h12 with h1 | h2f
      · left
        rcases Int.mul_eq_zero.mp h1 with h18 | hyQ
        · exact absurd h18 (by decide)
        · refine ⟨hyQ, ?_, ?_, ?_⟩
          · rw [hyL, hyQ]; poly_ring_r
          · rw [hye, hyQ]; poly_ring_r
          · rw [hyd, hyQ]; poly_ring_r
      · right; left
        have hyu : yu = -4 * yQ := by
          calc yu = (yu + 4 * yQ) - 4 * yQ := by poly_ring_r
            _ = 0 - 4 * yQ := by rw [h2f]
            _ = -4 * yQ := by poly_ring_r
        refine ⟨hyu, ?_, hyL, hye⟩
        rw [hyd, hyu]; poly_ring_r
    · right; right
      have hyu : yu = 2 * yQ := by
        calc yu = (yu - 2 * yQ) + 2 * yQ := by poly_ring_r
          _ = 0 + 2 * yQ := by rw [h3f]
          _ = 2 * yQ := by poly_ring_r
      refine ⟨hyu, ?_, hyL, hye⟩
      rw [hyd, hyu]; poly_ring_r
  · rintro (⟨hyQ, hyL, hye, hyd⟩ | ⟨hyu, hyd, hyL, hye⟩ | ⟨hyu, hyd, hyL, hye⟩)
    · subst hyQ hyL hye hyd
      refine ⟨by poly_ring_r, by poly_ring_r, by poly_ring_r, by poly_ring_r⟩
    · subst hyu hyd hyL hye
      refine ⟨by poly_ring_r, by poly_ring_r, by poly_ring_r, by poly_ring_r⟩
    · subst hyu hyd hyL hye
      refine ⟨by poly_ring_r, by poly_ring_r, by poly_ring_r, by poly_ring_r⟩

/-- Structural ascending enumeration of `Fin n` without external dependencies. -/
def btf_finRange : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (btf_finRange n).map Fin.castSucc ++ [Fin.last n]

/-- `k`-th fermion occupation bit (`0` or `1` as `Int`) in the 5-fermion `Spin(10)` Fock space `Fin 32`. -/
def btf_spin10Bit (b : Fin 32) (k : Nat) : Int :=
  if decide ((b.val / (2 ^ k)) % 2 = 1) then 1 else 0

/-- Color occupation weight `b_0 + b_1 + b_2 ∈ {0, 1, 2, 3}` on `Fin 32`. -/
def btf_spin10ColorWt (b : Fin 32) : Int :=
  btf_spin10Bit b 0 + btf_spin10Bit b 1 + btf_spin10Bit b 2

/-- Weak occupation weight `b_3 + b_4 ∈ {0, 1, 2}` on `Fin 32`. -/
def btf_spin10WeakWt (b : Fin 32) : Int :=
  btf_spin10Bit b 3 + btf_spin10Bit b 4

/-- Even-parity chiral projector `(cWt + wWt) mod 2 = 0` cutting out `Λ^{even}(C^5) ⊂ Λ^*(C^5)`. -/
def btf_spin10IsEven (b : Fin 32) : Bool :=
  decide ((btf_spin10ColorWt b + btf_spin10WeakWt b) % 2 = 0)

/-- Explicit 16-state chiral spinor basis `Λ^{even}(C^5)` of `Spin(10)`. -/
def btf_spin10EvenSpinor : List (Fin 32) :=
  (btf_finRange 32).filter btf_spin10IsEven

/-- Cleared hypercharge Cartan generator `Y_6 = -2 * cWt + 3 * wWt` from traceless `SU(5) ⊂ Spin(10)`. -/
def btf_spin10_y6 (b : Fin 32) : Int :=
  -2 * btf_spin10ColorWt b + 3 * btf_spin10WeakWt b

/-- Cleared `3(B - L) = 3 - 2 * cWt` Cartan generator commuting with `SU(5)` inside `Spin(10)`. -/
def btf_spin10_bl3 (b : Fin 32) : Int :=
  3 - 2 * btf_spin10ColorWt b

/-- Integer sum over the even-parity `Spin(10)` chiral spinor `Λ^{even}(C^5)`. -/
def btf_spin10EvenSum (f : Fin 32 → Int) : Int :=
  btf_spin10EvenSpinor.foldl (fun acc b => acc + f b) 0

/-- Multiplicity of the `(cWt, wWt)` occupation sector inside `Λ^{even}(C^5)`. -/
def btf_spin10SectorCount (cWt wWt : Int) : Int :=
  btf_spin10EvenSum (fun b =>
    if decide (btf_spin10ColorWt b = cWt ∧ btf_spin10WeakWt b = wWt) then 1 else 0)

/-- The six occupation sectors `(cWt, wWt)` of `Λ^{even}(C^5)` ordered as `[Q_L, u_R^c, d_R^c, L_L, e_R^c, ν_R^c]`. -/
def btf_spin10EvenSectors : List (Int × Int) :=
  [(1, 1), (2, 0), (2, 2), (3, 1), (0, 2), (0, 0)]

/-- **`Spin(10)` Chiral Spinor `Λ^{even}(C^5)` Generates `SM16` (`btf_spin10_even_spinor_generates_sm16`)**:
    Filtering the 5-fermion Fock basis `Fin 32` (`3` color bits + `2` weak bits) to even total
    occupation `(cWt + wWt) % 2 == 0` produces an exact 16-dimensional chiral spinor whose
    Cartan generators `Y_6 = -2 cWt + 3 wWt` and `(B - L)_3 = 3 - 2 cWt` decompose into the six
    sectors `(1,1), (2,0), (2,2), (3,1), (0,2), (0,0)` with multiplicities `[6, 3, 3, 2, 1, 1]`
    and charges matching `[Q_L, u_R^c, d_R^c, L_L, e_R^c, ν_R^c]` of `btf_sm16Reps` entry-for-entry,
    with identical gravitational, cubic, and mixed `U(1)_Y × U(1)_{B-L}` anomaly traces. -/
theorem btf_spin10_even_spinor_generates_sm16 :
    btf_spin10EvenSpinor.length = 16 ∧
    btf_spin10EvenSectors.map (fun p => btf_spin10SectorCount p.1 p.2) = [6, 3, 3, 2, 1, 1] ∧
    btf_spin10EvenSectors.map (fun p =>
      (btf_spin10SectorCount p.1 p.2, -2 * p.1 + 3 * p.2, 3 - 2 * p.1)) =
      btf_sm16Reps.map (fun m => (m.mult, m.y6, m.bl3)) ∧
    btf_spin10EvenSum (fun _ => 1) = btf_weylCount btf_sm16Reps ∧
    btf_spin10EvenSum btf_spin10_y6 = btf_gravAnomaly btf_sm16Reps (fun m => m.y6) ∧
    btf_spin10EvenSum (fun b => btf_spin10_y6 b * btf_spin10_y6 b * btf_spin10_y6 b) =
      btf_cubicAnomaly btf_sm16Reps (fun m => m.y6) ∧
    btf_spin10EvenSum btf_spin10_bl3 = btf_gravAnomaly btf_sm16Reps (fun m => m.bl3) ∧
    btf_spin10EvenSum (fun b => btf_spin10_bl3 b * btf_spin10_bl3 b * btf_spin10_bl3 b) =
      btf_cubicAnomaly btf_sm16Reps (fun m => m.bl3) ∧
    btf_spin10EvenSum (fun b => (btf_spin10_y6 b * btf_spin10_y6 b) * btf_spin10_bl3 b) =
      btf_mixedU1Anomaly btf_sm16Reps (fun m => m.y6) (fun m => m.bl3) ∧
    btf_spin10EvenSum (fun b => btf_spin10_y6 b * (btf_spin10_bl3 b * btf_spin10_bl3 b)) =
      btf_mixedU1Anomaly btf_sm16Reps (fun m => m.bl3) (fun m => m.y6) := by
  decide

end BtfStandardModelAnomalies

/-! ### Part 3: The Nature of Nonlocality — Landau–Tsirelson `2 * sqrt(2)` vs. van Dam `PR-Box` Firewall -/

/-! #### Part 3A: Landau's Exact Operator Identity & Classical Commuting Bell Bound -/

section BtfLandauTsirelson

open CommRingOps

variable {R : Type} [CommRingOps R]

/-- The CHSH Bell operator `C = A_0 B_0 + A_0 B_1 + A_1 B_0 - A_1 B_1`. -/
def btf_chshOp {n : Nat} (A0 A1 B0 B1 : Mat n n R) : Mat n n R :=
  matSub (matAdd (matAdd (matMul A0 B0) (matMul A0 B1)) (matMul A1 B0)) (matMul A1 B1)

/-- Matrix additive commutator `[X, Y] = X Y - Y X`. -/
def btf_matComm {n : Nat} (X Y : Mat n n R) : Mat n n R :=
  matSub (matMul X Y) (matMul Y X)

/-- Under symmetric observables with microcausality `[A_i, B_j] = 0`, the CHSH operator `C` is
    symmetric: `C^T = C`. -/
theorem btf_chshOp_symm {n : Nat} (A0 A1 B0 B1 : Mat n n R)
    (hA0s : transpose A0 = A0) (hA1s : transpose A1 = A1)
    (hB0s : transpose B0 = B0) (hB1s : transpose B1 = B1)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1) :
    transpose (btf_chshOp A0 A1 B0 B1) = btf_chshOp A0 A1 B0 B1 := by
  unfold btf_chshOp
  rw [btf_transpose_sub, btf_transpose_add, btf_transpose_add,
      transpose_matMul, transpose_matMul, transpose_matMul, transpose_matMul,
      hA0s, hA1s, hB0s, hB1s, ← h00, ← h01, ← h10, ← h11]

/-- Helper: if `A^2 = I`, `B^2 = I`, and `A B = B A`, then `(A B)^2 = I`. -/
private theorem btf_comm_involution_sq {n : Nat} (A B : Mat n n R)
    (hA2 : matMul A A = matId n) (hB2 : matMul B B = matId n) (hAB : matMul A B = matMul B A) :
    matMul (matMul A B) (matMul A B) = matId n := by
  calc matMul (matMul A B) (matMul A B)
      = matMul A (matMul (matMul B A) B) := by simp only [matMul_assoc]
    _ = matMul A (matMul (matMul A B) B) := by rw [← hAB]
    _ = matMul (matMul A A) (matMul B B) := by simp only [matMul_assoc]
    _ = matId n := by rw [hA2, hB2, matMul_id_left]

/-- Helper: `(A B_1) (A B_2) = B_1 B_2` when `A^2 = I` and `[A, B_1] = 0`. -/
private theorem btf_same_left_prod {n : Nat} (A B1 B2 : Mat n n R)
    (hA2 : matMul A A = matId n) (hAB1 : matMul A B1 = matMul B1 A) :
    matMul (matMul A B1) (matMul A B2) = matMul B1 B2 := by
  calc matMul (matMul A B1) (matMul A B2)
      = matMul (matMul B1 A) (matMul A B2) := by rw [hAB1]
    _ = matMul B1 (matMul (matMul A A) B2) := by simp only [matMul_assoc]
    _ = matMul B1 B2 := by rw [hA2, matMul_id_left]

/-- Helper: `(A_1 B) (A_2 B) = A_1 A_2` when `B^2 = I` and `[A_2, B] = 0`. -/
private theorem btf_same_right_prod {n : Nat} (A1 A2 B : Mat n n R)
    (hB2 : matMul B B = matId n) (hA2B : matMul A2 B = matMul B A2) :
    matMul (matMul A1 B) (matMul A2 B) = matMul A1 A2 := by
  calc matMul (matMul A1 B) (matMul A2 B)
      = matMul A1 (matMul (matMul B A2) B) := by simp only [matMul_assoc]
    _ = matMul A1 (matMul (matMul A2 B) B) := by rw [← hA2B]
    _ = matMul (matMul A1 A2) (matMul B B) := by simp only [matMul_assoc]
    _ = matMul A1 A2 := by rw [hB2, matMul_id_right]

/-- Helper: `(A_1 B_1) (A_2 B_2) = (A_1 A_2) (B_1 B_2)` when `[A_2, B_1] = 0`. -/
private theorem btf_cross_prod {n : Nat} (A1 A2 B1 B2 : Mat n n R)
    (hA2B1 : matMul A2 B1 = matMul B1 A2) :
    matMul (matMul A1 B1) (matMul A2 B2) = matMul (matMul A1 A2) (matMul B1 B2) := by
  calc matMul (matMul A1 B1) (matMul A2 B2)
      = matMul A1 (matMul (matMul B1 A2) B2) := by simp only [matMul_assoc]
    _ = matMul A1 (matMul (matMul A2 B1) B2) := by rw [← hA2B1]
    _ = matMul (matMul A1 A2) (matMul B1 B2) := by simp only [matMul_assoc]

/-- **Landau's Exact Operator Identity (`btf_landau_chsh_sq_identity`)**:
    Over any `CommRingOps R`, for any involutions `A_0^2 = A_1^2 = B_0^2 = B_1^2 = I_n` satisfying
    bipartite microcausality `[A_i, B_j] = 0`:
      `C^2 = 4 I_n - (A_0 A_1 - A_1 A_0)(B_0 B_1 - B_1 B_0)`. -/
theorem btf_landau_chsh_sq_identity {n : Nat} (A0 A1 B0 B1 : Mat n n R)
    (hA0 : matMul A0 A0 = matId n) (hA1 : matMul A1 A1 = matId n)
    (hB0 : matMul B0 B0 = matId n) (hB1 : matMul B1 B1 = matId n)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1) :
    let C := btf_chshOp A0 A1 B0 B1
    matMul C C = matSub (matScale (natCast 4) (matId n))
      (matMul (btf_matComm A0 A1) (btf_matComm B0 B1)) := by
  intro C
  have h11s := btf_comm_involution_sq A0 B0 hA0 hB0 h00
  have h22s := btf_comm_involution_sq A0 B1 hA0 hB1 h01
  have h33s := btf_comm_involution_sq A1 B0 hA1 hB0 h10
  have h44s := btf_comm_involution_sq A1 B1 hA1 hB1 h11
  have h12 := btf_same_left_prod A0 B0 B1 hA0 h00
  have h21 := btf_same_left_prod A0 B1 B0 hA0 h01
  have h34 := btf_same_left_prod A1 B0 B1 hA1 h10
  have h43 := btf_same_left_prod A1 B1 B0 hA1 h11
  have h13 := btf_same_right_prod A0 A1 B0 hB0 h10
  have h31 := btf_same_right_prod A1 A0 B0 hB0 h00
  have h24 := btf_same_right_prod A0 A1 B1 hB1 h11
  have h42 := btf_same_right_prod A1 A0 B1 hB1 h01
  have h14 := btf_cross_prod A0 A1 B0 B1 h10
  have h41 := btf_cross_prod A1 A0 B1 B0 h01
  have h23 := btf_cross_prod A0 A1 B1 B0 h11
  have h32 := btf_cross_prod A1 A0 B0 B1 h00
  have hLHS : matMul C C =
      matSub
        (matAdd
          (matAdd
            (matSub (matAdd (matAdd (matId n) (matMul B0 B1)) (matMul A0 A1))
              (matMul (matMul A0 A1) (matMul B0 B1)))
            (matSub (matAdd (matAdd (matMul B1 B0) (matId n))
              (matMul (matMul A0 A1) (matMul B1 B0))) (matMul A0 A1)))
          (matSub (matAdd (matAdd (matMul A1 A0) (matMul (matMul A1 A0) (matMul B0 B1)))
            (matId n)) (matMul B0 B1)))
        (matSub (matAdd (matAdd (matMul (matMul A1 A0) (matMul B1 B0)) (matMul A1 A0))
          (matMul B1 B0)) (matId n)) := by
    dsimp only [C, btf_chshOp]
    rw [matMul_sub_left, matMul_add_left, matMul_add_left,
        matMul_sub_right, matMul_add_right, matMul_add_right,
        matMul_sub_right, matMul_add_right, matMul_add_right,
        matMul_sub_right, matMul_add_right, matMul_add_right,
        matMul_sub_right, matMul_add_right, matMul_add_right,
        h11s, h22s, h33s, h44s, h12, h21, h34, h43, h13, h31, h24, h42, h14, h41, h23, h32]
  have hRHS : matMul (btf_matComm A0 A1) (btf_matComm B0 B1) =
      matSub
        (matSub (matMul (matMul A0 A1) (matMul B0 B1)) (matMul (matMul A0 A1) (matMul B1 B0)))
        (matSub (matMul (matMul A1 A0) (matMul B0 B1)) (matMul (matMul A1 A0) (matMul B1 B0))) := by
    unfold btf_matComm
    rw [matMul_sub_left, matMul_sub_right, matMul_sub_right]
  rw [hLHS, hRHS]
  funext i j
  simp only [matAdd, matSub, matScale, btf_natCast_four]
  poly_ring_r

/-- **Classical Commuting Bell Bound (`btf_classical_commuting_chsh_le_two`)**:
    Over any `LinearOrderedCommRing R`, if Alice's observables commute (`A_0 A_1 = A_1 A_0`) or
    Bob's observables commute (`B_0 B_1 = B_1 B_0`), then `C^2 = 4 I_n` and for every state vector
    `ψ : Fin n → R`:
      `⟨ψ, C ψ⟩^2 ≤ 4 * ‖ψ‖^4`.
    Thus violating Bell's bound `2` requires non-commuting observables on both wings simultaneously. -/
theorem btf_classical_commuting_chsh_le_two
    {S : Type} [LinearOrderedCommRing S] {n : Nat} (A0 A1 B0 B1 : Mat n n S)
    (hA0s : transpose A0 = A0) (hA1s : transpose A1 = A1)
    (hB0s : transpose B0 = B0) (hB1s : transpose B1 = B1)
    (hA0 : matMul A0 A0 = matId n) (hA1 : matMul A1 A1 = matId n)
    (hB0 : matMul B0 B0 = matId n) (hB1 : matMul B1 B1 = matId n)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1)
    (hComm : matMul A0 A1 = matMul A1 A0 ∨ matMul B0 B1 = matMul B1 B0)
    (ψ : Fin n → S) :
    let C := btf_chshOp A0 A1 B0 B1
    matMul C C = matScale (natCast 4) (matId n) ∧
    LinearOrderedCommRing.le
      (btf_quadForm C ψ * btf_quadForm C ψ)
      (natCast 4 * (btf_vecNormSq ψ * btf_vecNormSq ψ)) := by
  intro C
  have hLandau := btf_landau_chsh_sq_identity A0 A1 B0 B1 hA0 hA1 hB0 hB1 h00 h01 h10 h11
  have hCommZero : matMul (btf_matComm A0 A1) (btf_matComm B0 B1) = matZero n n := by
    rcases hComm with hA | hB
    · have h0 : btf_matComm A0 A1 = matZero n n := by
        unfold btf_matComm; rw [hA]
        funext i j; exact sub_self _
      rw [h0, matMul_zero_left]
    · have h0 : btf_matComm B0 B1 = matZero n n := by
        unfold btf_matComm; rw [hB]
        funext i j; exact sub_self _
      rw [h0, matMul_zero_right]
  have hC2 : matMul C C = matScale (natCast 4) (matId n) := by
    rw [hLandau, hCommZero]
    funext i j; exact sub_zero _
  refine ⟨hC2, ?_⟩
  have hCs : transpose C = C := btf_chshOp_symm A0 A1 B0 B1 hA0s hA1s hB0s hB1s h00 h01 h10 h11
  have hNormC : btf_vecNormSq (btf_matVec C ψ) = natCast 4 * btf_vecNormSq ψ := by
    calc btf_vecNormSq (btf_matVec C ψ)
        = btf_quadForm (matMul (transpose C) C) ψ := (btf_quadForm_transpose_mul C ψ).symm
      _ = btf_quadForm (matMul C C) ψ := by rw [hCs]
      _ = btf_quadForm (matScale (natCast 4) (matId n)) ψ := by rw [hC2]
      _ = natCast 4 * btf_vecNormSq ψ := by rw [btf_quadForm_scale, btf_quadForm_id]
  have hCS := btf_vecInner_cauchy_schwarz ψ (btf_matVec C ψ)
  rw [hNormC] at hCS
  have hEq : btf_vecNormSq ψ * (natCast 4 * btf_vecNormSq ψ) =
      natCast 4 * (btf_vecNormSq ψ * btf_vecNormSq ψ) := by poly_ring_r
  rwa [hEq] at hCS

/-! #### Part 3B: Tsirelson's Exact Sum-of-Squares Decomposition & Concrete Bell-Pair Saturation -/

/-- First Tsirelson SOS witness operator `S_0 = A_0 - (sqrt2 * inv2) (B_0 + B_1)`. -/
def btf_tsirelsonS0 {n : Nat} (s2 inv2 : R) (A0 B0 B1 : Mat n n R) : Mat n n R :=
  matSub A0 (matScale (s2 * inv2) (matAdd B0 B1))

/-- Second Tsirelson SOS witness operator `S_1 = A_1 - (sqrt2 * inv2) (B_0 - B_1)`. -/
def btf_tsirelsonS1 {n : Nat} (s2 inv2 : R) (A1 B0 B1 : Mat n n R) : Mat n n R :=
  matSub A1 (matScale (s2 * inv2) (matSub B0 B1))

/-- Negated-sign Tsirelson SOS witnesses `S_0^- = A_0 + (sqrt2 * inv2)(B_0 + B_1)` and
    `S_1^- = A_1 + (sqrt2 * inv2)(B_0 - B_1)` for the lower bound `-2*sqrt(2)`. -/
def btf_tsirelsonS0Neg {n : Nat} (s2 inv2 : R) (A0 B0 B1 : Mat n n R) : Mat n n R :=
  matAdd A0 (matScale (s2 * inv2) (matAdd B0 B1))

def btf_tsirelsonS1Neg {n : Nat} (s2 inv2 : R) (A1 B0 B1 : Mat n n R) : Mat n n R :=
  matAdd A1 (matScale (s2 * inv2) (matSub B0 B1))

/-- **Tsirelson's Exact Sum-of-Squares Operator Identity (`btf_tsirelson_sum_of_squares`)**:
    Over any `CommRingOps R` with `s2 * s2 = 2` and `2 * inv2 = 1`, for any symmetric involutions
    `A_0, A_1, B_0, B_1` with microcausality `[A_i, B_j] = 0`:
      `S_0^T S_0 + S_1^T S_1 = 4 I_n - s2 * C`,
    where `S_0 = A_0 - (s2 * inv2)(B_0 + B_1)` and `S_1 = A_1 - (s2 * inv2)(B_0 - B_1)`. -/
theorem btf_tsirelson_sum_of_squares {n : Nat} (s2 inv2 : R)
    (hs2 : s2 * s2 = natCast 2) (hinv2 : natCast 2 * inv2 = 1)
    (A0 A1 B0 B1 : Mat n n R)
    (hA0s : transpose A0 = A0) (hA1s : transpose A1 = A1)
    (hB0s : transpose B0 = B0) (hB1s : transpose B1 = B1)
    (hA0 : matMul A0 A0 = matId n) (hA1 : matMul A1 A1 = matId n)
    (hB0 : matMul B0 B0 = matId n) (hB1 : matMul B1 B1 = matId n)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1) :
    let S0 := btf_tsirelsonS0 s2 inv2 A0 B0 B1
    let S1 := btf_tsirelsonS1 s2 inv2 A1 B0 B1
    let C := btf_chshOp A0 A1 B0 B1
    matAdd (matMul (transpose S0) S0) (matMul (transpose S1) S1) =
      matSub (matScale (natCast 4) (matId n)) (matScale s2 C) := by
  intro S0 S1 C
  let r := s2 * inv2
  have hr2 : natCast 2 * (r * r) = 1 := by
    dsimp only [r]
    calc natCast 2 * ((s2 * inv2) * (s2 * inv2))
        = (s2 * s2) * (inv2 * (natCast 2 * inv2)) := by poly_ring_r
      _ = natCast 2 * (inv2 * 1) := by rw [hs2, hinv2]
      _ = 1 := by rw [mul_one, hinv2]
  have h2r : natCast 2 * r = s2 := by
    dsimp only [r]
    calc natCast 2 * (s2 * inv2)
        = s2 * (natCast 2 * inv2) := by poly_ring_r
      _ = s2 := by rw [hinv2, mul_one]
  have hS0T : transpose S0 = S0 := by
    dsimp only [S0, btf_tsirelsonS0]
    rw [btf_transpose_sub, btf_transpose_scale, btf_transpose_add, hA0s, hB0s, hB1s]
  have hS1T : transpose S1 = S1 := by
    dsimp only [S1, btf_tsirelsonS1]
    rw [btf_transpose_sub, btf_transpose_scale, btf_transpose_sub, hA1s, hB0s, hB1s]
  have hS0sq : matMul (transpose S0) S0 =
      matAdd
        (matSub (matSub (matId n) (matScale r (matAdd (matMul A0 B0) (matMul A0 B1))))
          (matScale r (matAdd (matMul A0 B0) (matMul A0 B1))))
        (matScale (r * r) (matAdd (matAdd (matId n) (matMul B0 B1)) (matAdd (matMul B1 B0) (matId n)))) := by
    rw [hS0T]
    dsimp only [S0, r, btf_tsirelsonS0]
    simp only [matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
      matMul_add_left, matMul_add_right, hA0, hB0, hB1, ← h00, ← h01]
    funext i j
    simp only [matAdd, matSub, matScale]
    poly_ring_r
  have hS1sq : matMul (transpose S1) S1 =
      matAdd
        (matSub (matSub (matId n) (matScale r (matSub (matMul A1 B0) (matMul A1 B1))))
          (matScale r (matSub (matMul A1 B0) (matMul A1 B1))))
        (matScale (r * r) (matSub (matSub (matId n) (matMul B0 B1)) (matSub (matMul B1 B0) (matId n)))) := by
    rw [hS1T]
    dsimp only [S1, r, btf_tsirelsonS1]
    simp only [matMul_sub_left, matMul_sub_right, matMul_scale_left, matMul_scale_right,
      hA1, hB0, hB1, ← h10, ← h11]
    funext i j
    simp only [matAdd, matSub, matScale]
    poly_ring_r
  rw [hS0sq, hS1sq]
  have h1r : r + r = s2 := by
    rw [← h2r, natCast_two_eq_one_add_one, right_distrib, one_mul]
  have hrr2 : r * r + r * r = 1 := by
    rw [← hr2, natCast_two_eq_one_add_one, right_distrib, one_mul]
  funext i j
  dsimp only [C, btf_chshOp]
  simp only [matAdd, matSub, matScale, btf_natCast_four]
  calc (matId n i j - r * (matMul A0 B0 i j + matMul A0 B1 i j) -
          r * (matMul A0 B0 i j + matMul A0 B1 i j) +
          r * r * (matId n i j + matMul B0 B1 i j + (matMul B1 B0 i j + matId n i j))) +
        (matId n i j - r * (matMul A1 B0 i j - matMul A1 B1 i j) -
          r * (matMul A1 B0 i j - matMul A1 B1 i j) +
          r * r * (matId n i j - matMul B0 B1 i j - (matMul B1 B0 i j - matId n i j)))
      = (1 + 1 + (r * r + r * r) + (r * r + r * r)) * matId n i j -
          (r + r) * (matMul A0 B0 i j + matMul A0 B1 i j + matMul A1 B0 i j - matMul A1 B1 i j) := by
          poly_ring_r
    _ = (1 + 1 + 1 + 1) * matId n i j -
          s2 * (matMul A0 B0 i j + matMul A0 B1 i j + matMul A1 B0 i j - matMul A1 B1 i j) := by
          rw [hrr2, h1r]

/-- Negated-sign Tsirelson SOS identity: `(S_0^-)^T S_0^- + (S_1^-)^T S_1^- = 4 I_n + s2 * C`. -/
theorem btf_tsirelson_sum_of_squares_neg {n : Nat} (s2 inv2 : R)
    (hs2 : s2 * s2 = natCast 2) (hinv2 : natCast 2 * inv2 = 1)
    (A0 A1 B0 B1 : Mat n n R)
    (hA0s : transpose A0 = A0) (hA1s : transpose A1 = A1)
    (hB0s : transpose B0 = B0) (hB1s : transpose B1 = B1)
    (hA0 : matMul A0 A0 = matId n) (hA1 : matMul A1 A1 = matId n)
    (hB0 : matMul B0 B0 = matId n) (hB1 : matMul B1 B1 = matId n)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1) :
    let S0m := btf_tsirelsonS0Neg s2 inv2 A0 B0 B1
    let S1m := btf_tsirelsonS1Neg s2 inv2 A1 B0 B1
    let C := btf_chshOp A0 A1 B0 B1
    matAdd (matMul (transpose S0m) S0m) (matMul (transpose S1m) S1m) =
      matAdd (matScale (natCast 4) (matId n)) (matScale s2 C) := by
  intro S0m S1m C
  have hs2' : (-s2) * (-s2) = natCast 2 := by rw [neg_mul_neg]; exact hs2
  have hMain := btf_tsirelson_sum_of_squares (-s2) inv2 hs2' hinv2 A0 A1 B0 B1
    hA0s hA1s hB0s hB1s hA0 hA1 hB0 hB1 h00 h01 h10 h11
  have hE0 : btf_tsirelsonS0 (-s2) inv2 A0 B0 B1 = S0m := by
    funext i j; simp only [btf_tsirelsonS0, S0m, btf_tsirelsonS0Neg, matSub, matAdd, matScale]
    poly_ring_r
  have hE1 : btf_tsirelsonS1 (-s2) inv2 A1 B0 B1 = S1m := by
    funext i j; simp only [btf_tsirelsonS1, S1m, btf_tsirelsonS1Neg, matSub, matAdd, matScale]
    poly_ring_r
  rw [hE0, hE1] at hMain
  rw [hMain]
  funext i j; simp only [matSub, matAdd, matScale]; poly_ring_r

/-- **Tsirelson Quadratic Bound (`btf_tsirelson_quadratic_bound`)**:
    Over any `LinearOrderedCommRing S` with `s2 * s2 = 2`, `2 * inv2 = 1`, and `0 < s2`:
    1. Exact SOS gap: `4 ‖ψ‖^2 - s2 ⟨ψ, C ψ⟩ = ‖S_0 ψ‖^2 + ‖S_1 ψ‖^2 ≥ 0`.
    2. Signed Tsirelson upper bound: `s2 * ⟨ψ, C ψ⟩ ≤ 4 * ‖ψ‖^2`, equivalently
       `⟨ψ, C ψ⟩ ≤ (2 * s2) * ‖ψ‖^2`.
    3. Two-sided squared Tsirelson bound: `⟨ψ, C ψ⟩^2 ≤ 8 * ‖ψ‖^4` (strictly below the `PR-box`
       value `4^2 = 16`). -/
theorem btf_tsirelson_quadratic_bound
    {S : Type} [LinearOrderedCommRing S] {n : Nat} (s2 inv2 : S)
    (hs2 : s2 * s2 = natCast 2) (hinv2 : natCast 2 * inv2 = 1) (hs2Pos : (0 : S) < s2)
    (A0 A1 B0 B1 : Mat n n S)
    (hA0s : transpose A0 = A0) (hA1s : transpose A1 = A1)
    (hB0s : transpose B0 = B0) (hB1s : transpose B1 = B1)
    (hA0 : matMul A0 A0 = matId n) (hA1 : matMul A1 A1 = matId n)
    (hB0 : matMul B0 B0 = matId n) (hB1 : matMul B1 B1 = matId n)
    (h00 : matMul A0 B0 = matMul B0 A0) (h01 : matMul A0 B1 = matMul B1 A0)
    (h10 : matMul A1 B0 = matMul B0 A1) (h11 : matMul A1 B1 = matMul B1 A1)
    (ψ : Fin n → S) :
    let C := btf_chshOp A0 A1 B0 B1
    let S0 := btf_tsirelsonS0 s2 inv2 A0 B0 B1
    let S1 := btf_tsirelsonS1 s2 inv2 A1 B0 B1
    natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ =
      btf_vecNormSq (btf_matVec S0 ψ) + btf_vecNormSq (btf_matVec S1 ψ) ∧
    LinearOrderedCommRing.le (s2 * btf_quadForm C ψ) (natCast 4 * btf_vecNormSq ψ) ∧
    LinearOrderedCommRing.le (btf_quadForm C ψ) ((natCast 2 * s2) * btf_vecNormSq ψ) ∧
    LinearOrderedCommRing.le (btf_quadForm C ψ * btf_quadForm C ψ)
      (natCast 8 * (btf_vecNormSq ψ * btf_vecNormSq ψ)) := by
  intro C S0 S1
  have hSOS := btf_tsirelson_sum_of_squares s2 inv2 hs2 hinv2 A0 A1 B0 B1
    hA0s hA1s hB0s hB1s hA0 hA1 hB0 hB1 h00 h01 h10 h11
  have hSOSNeg := btf_tsirelson_sum_of_squares_neg s2 inv2 hs2 hinv2 A0 A1 B0 B1
    hA0s hA1s hB0s hB1s hA0 hA1 hB0 hB1 h00 h01 h10 h11
  have hGap : natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ =
      btf_vecNormSq (btf_matVec S0 ψ) + btf_vecNormSq (btf_matVec S1 ψ) := by
    calc natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ
        = btf_quadForm (matSub (matScale (natCast 4) (matId n)) (matScale s2 C)) ψ := by
            rw [btf_quadForm_sub, btf_quadForm_scale, btf_quadForm_id, btf_quadForm_scale]
      _ = btf_quadForm (matAdd (matMul (transpose S0) S0) (matMul (transpose S1) S1)) ψ := by
            rw [← hSOS]
      _ = btf_vecNormSq (btf_matVec S0 ψ) + btf_vecNormSq (btf_matVec S1 ψ) := by
            rw [btf_quadForm_add, btf_quadForm_transpose_mul, btf_quadForm_transpose_mul]
  have hUpperNN : LinearOrderedCommRing.le 0 (natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ) := by
    rw [hGap]
    exact LinearOrderedCommRing.add_nonneg (btf_vecNormSq_nonneg _) (btf_vecNormSq_nonneg _)
  have hUpper : LinearOrderedCommRing.le (s2 * btf_quadForm C ψ) (natCast 4 * btf_vecNormSq ψ) :=
    le_iff_sub_nonneg_bp.mpr hUpperNN
  have hLin : LinearOrderedCommRing.le (btf_quadForm C ψ) ((natCast 2 * s2) * btf_vecNormSq ψ) := by
    apply le_of_mul_le_mul_pos_left_bp hs2Pos
    have h4eq : s2 * ((natCast 2 * s2) * btf_vecNormSq ψ) = natCast 4 * btf_vecNormSq ψ := by
      have h4 : (natCast 4 : S) = natCast 2 * natCast 2 := by rw [← natCast_mul]
      calc s2 * ((natCast 2 * s2) * btf_vecNormSq ψ)
          = (natCast 2 * (s2 * s2)) * btf_vecNormSq ψ := by poly_ring_r
        _ = (natCast 2 * natCast 2) * btf_vecNormSq ψ := by rw [hs2]
        _ = natCast 4 * btf_vecNormSq ψ := by rw [h4]
    rwa [h4eq]
  have hLowerNN : LinearOrderedCommRing.le 0 (natCast 4 * btf_vecNormSq ψ + s2 * btf_quadForm C ψ) := by
    have hGapNeg : natCast 4 * btf_vecNormSq ψ + s2 * btf_quadForm C ψ =
        btf_vecNormSq (btf_matVec (btf_tsirelsonS0Neg s2 inv2 A0 B0 B1) ψ) +
        btf_vecNormSq (btf_matVec (btf_tsirelsonS1Neg s2 inv2 A1 B0 B1) ψ) := by
      calc natCast 4 * btf_vecNormSq ψ + s2 * btf_quadForm C ψ
          = btf_quadForm (matAdd (matScale (natCast 4) (matId n)) (matScale s2 C)) ψ := by
              rw [btf_quadForm_add, btf_quadForm_scale, btf_quadForm_id, btf_quadForm_scale]
        _ = btf_quadForm (matAdd (matMul (transpose _) _) (matMul (transpose _) _)) ψ := by
              rw [← hSOSNeg]
        _ = _ := by
              rw [btf_quadForm_add, btf_quadForm_transpose_mul, btf_quadForm_transpose_mul]
    rw [hGapNeg]
    exact LinearOrderedCommRing.add_nonneg (btf_vecNormSq_nonneg _) (btf_vecNormSq_nonneg _)
  have hSq : LinearOrderedCommRing.le (btf_quadForm C ψ * btf_quadForm C ψ)
      (natCast 8 * (btf_vecNormSq ψ * btf_vecNormSq ψ)) := by
    rw [le_iff_sub_nonneg_bp]
    apply nonneg_of_two_mul_nonneg
    have hProd := LinearOrderedCommRing.mul_nonneg hUpperNN hLowerNN
    have h16 : (natCast 4 : S) * natCast 4 = natCast 2 * natCast 8 := by
      rw [← natCast_mul, ← natCast_mul]
    have hId : (natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ) *
        (natCast 4 * btf_vecNormSq ψ + s2 * btf_quadForm C ψ) =
        natCast 2 * (natCast 8 * (btf_vecNormSq ψ * btf_vecNormSq ψ) -
          btf_quadForm C ψ * btf_quadForm C ψ) := by
      calc (natCast 4 * btf_vecNormSq ψ - s2 * btf_quadForm C ψ) *
            (natCast 4 * btf_vecNormSq ψ + s2 * btf_quadForm C ψ)
          = (natCast 4 * natCast 4) * (btf_vecNormSq ψ * btf_vecNormSq ψ) -
            (s2 * s2) * (btf_quadForm C ψ * btf_quadForm C ψ) := by poly_ring_r
        _ = (natCast 2 * natCast 8) * (btf_vecNormSq ψ * btf_vecNormSq ψ) -
            natCast 2 * (btf_quadForm C ψ * btf_quadForm C ψ) := by rw [h16, hs2]
        _ = natCast 2 * (natCast 8 * (btf_vecNormSq ψ * btf_vecNormSq ψ) -
            btf_quadForm C ψ * btf_quadForm C ψ) := by poly_ring_r
    rwa [hId] at hProd
  exact ⟨hGap, hUpper, hLin, hSq⟩

end BtfLandauTsirelson

section BtfTsirelsonBellWitness

open CommRingOps

/-- `1/2 ∈ DyadicQ = Z[1/sqrt(2)]`. -/
def btf_dyadicHalf : DyadicQ := DyadicQ.invSqrt2 * DyadicQ.invSqrt2

theorem btf_dyadic_sqrt2_sq : DyadicQ.sqrt2 * DyadicQ.sqrt2 = natCast 2 := by
  decide

theorem btf_dyadic_two_mul_half : (natCast 2 : DyadicQ) * btf_dyadicHalf = 1 := by
  decide

theorem btf_dyadic_sqrt2_pos : (0 : DyadicQ) < DyadicQ.sqrt2 := by
  decide

/-- Single-qubit real Pauli `Z` over `DyadicQ`. -/
def btf_pauliZ2 : Mat 2 2 DyadicQ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | _, _ => 0

/-- Single-qubit real Pauli `X` over `DyadicQ`. -/
def btf_pauliX2 : Mat 2 2 DyadicQ
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

/-- `45°`-rotated Bob observable `H = (Z + X)/sqrt(2)` over `DyadicQ`. -/
def btf_bobH2 : Mat 2 2 DyadicQ
  | ⟨0, _⟩, ⟨0, _⟩ => DyadicQ.invSqrt2
  | ⟨0, _⟩, ⟨1, _⟩ => DyadicQ.invSqrt2
  | ⟨1, _⟩, ⟨0, _⟩ => DyadicQ.invSqrt2
  | ⟨1, _⟩, ⟨1, _⟩ => -DyadicQ.invSqrt2

/-- `-45°`-rotated Bob observable `K = (Z - X)/sqrt(2)` over `DyadicQ`. -/
def btf_bobK2 : Mat 2 2 DyadicQ
  | ⟨0, _⟩, ⟨0, _⟩ => DyadicQ.invSqrt2
  | ⟨0, _⟩, ⟨1, _⟩ => -DyadicQ.invSqrt2
  | ⟨1, _⟩, ⟨0, _⟩ => -DyadicQ.invSqrt2
  | ⟨1, _⟩, ⟨1, _⟩ => -DyadicQ.invSqrt2

/-- Explicit `4 × 4` two-qubit Tsirelson observables `A_0 = Z ⊗ I`, `A_1 = X ⊗ I`,
    `B_0 = I ⊗ (Z+X)/√2`, `B_1 = I ⊗ (Z-X)/√2` over `DyadicQ`. -/
def btf_bellA0 : Mat 4 4 DyadicQ := matKron btf_pauliZ2 (matId 2)
def btf_bellA1 : Mat 4 4 DyadicQ := matKron btf_pauliX2 (matId 2)
def btf_bellB0 : Mat 4 4 DyadicQ := matKron (matId 2) btf_bobH2
def btf_bellB1 : Mat 4 4 DyadicQ := matKron (matId 2) btf_bobK2

/-- Normalized two-qubit maximally entangled Bell state `|Φ^+⟩ = (|00⟩ + |11⟩)/√2 ∈ DyadicQ^4`. -/
def btf_bellPsi : Fin 4 → DyadicQ
  | ⟨0, _⟩ => DyadicQ.invSqrt2
  | ⟨3, _⟩ => DyadicQ.invSqrt2
  | _ => 0

/-- **Concrete `4 × 4` Bell-Pair Saturation of Tsirelson's Bound (`btf_tsirelson_bell_pair_saturation`)**:
    Over `DyadicQ = Z[1/sqrt(2)]`, the two-qubit observables `A_0 = Z ⊗ I`, `A_1 = X ⊗ I`,
    `B_0 = I ⊗ (Z+X)/√2`, `B_1 = I ⊗ (Z-X)/√2` are symmetric commuting involutions, and the
    normalized Bell state `|Φ^+⟩` annihilates both Tsirelson SOS operators (`S_0 |Φ^+⟩ = 0` and
    `S_1 |Φ^+⟩ = 0`), saturating Tsirelson's bound identically:
      `‖|Φ^+⟩‖^2 = 1`, `√2 ⟨Φ^+, C Φ^+⟩ = 4`, `⟨Φ^+, C Φ^+⟩ = 2 √2`,
    strictly separating classical locality (`2 < 2√2`) from super-quantum `PR-boxes` (`2√2 < 4`) -/
theorem btf_tsirelson_bell_pair_saturation :
    let C := btf_chshOp btf_bellA0 btf_bellA1 btf_bellB0 btf_bellB1
    let S0 := btf_tsirelsonS0 DyadicQ.sqrt2 btf_dyadicHalf btf_bellA0 btf_bellB0 btf_bellB1
    let S1 := btf_tsirelsonS1 DyadicQ.sqrt2 btf_dyadicHalf btf_bellA1 btf_bellB0 btf_bellB1
    (transpose btf_bellA0 = btf_bellA0 ∧ transpose btf_bellA1 = btf_bellA1 ∧
     transpose btf_bellB0 = btf_bellB0 ∧ transpose btf_bellB1 = btf_bellB1) ∧
    (matMul btf_bellA0 btf_bellA0 = matId 4 ∧ matMul btf_bellA1 btf_bellA1 = matId 4 ∧
     matMul btf_bellB0 btf_bellB0 = matId 4 ∧ matMul btf_bellB1 btf_bellB1 = matId 4) ∧
    (matMul btf_bellA0 btf_bellB0 = matMul btf_bellB0 btf_bellA0 ∧
     matMul btf_bellA0 btf_bellB1 = matMul btf_bellB1 btf_bellA0 ∧
     matMul btf_bellA1 btf_bellB0 = matMul btf_bellB0 btf_bellA1 ∧
     matMul btf_bellA1 btf_bellB1 = matMul btf_bellB1 btf_bellA1) ∧
    btf_vecNormSq btf_bellPsi = 1 ∧
    (∀ i : Fin 4, btf_matVec S0 btf_bellPsi i = 0) ∧
    (∀ i : Fin 4, btf_matVec S1 btf_bellPsi i = 0) ∧
    DyadicQ.sqrt2 * btf_quadForm C btf_bellPsi = natCast 4 * btf_vecNormSq btf_bellPsi ∧
    btf_quadForm C btf_bellPsi = natCast 2 * DyadicQ.sqrt2 ∧
    (natCast 2 : DyadicQ) < btf_quadForm C btf_bellPsi ∧
    btf_quadForm C btf_bellPsi < (natCast 4 : DyadicQ) := by
  have hMatEq : ∀ (M N : Mat 4 4 DyadicQ),
      (∀ i j : Fin 4, M i j = N i j) → M = N := fun _ _ h => funext (fun i => funext (fun j => h i j))
  have hSymm :
      transpose btf_bellA0 = btf_bellA0 ∧ transpose btf_bellA1 = btf_bellA1 ∧
      transpose btf_bellB0 = btf_bellB0 ∧ transpose btf_bellB1 = btf_bellB1 := by
    refine ⟨hMatEq _ _ (by decide), hMatEq _ _ (by decide),
      hMatEq _ _ (by decide), hMatEq _ _ (by decide)⟩
  have hInv :
      matMul btf_bellA0 btf_bellA0 = matId 4 ∧ matMul btf_bellA1 btf_bellA1 = matId 4 ∧
      matMul btf_bellB0 btf_bellB0 = matId 4 ∧ matMul btf_bellB1 btf_bellB1 = matId 4 := by
    refine ⟨hMatEq _ _ (by decide), hMatEq _ _ (by decide),
      hMatEq _ _ (by decide), hMatEq _ _ (by decide)⟩
  have hComm :
      matMul btf_bellA0 btf_bellB0 = matMul btf_bellB0 btf_bellA0 ∧
      matMul btf_bellA0 btf_bellB1 = matMul btf_bellB1 btf_bellA0 ∧
      matMul btf_bellA1 btf_bellB0 = matMul btf_bellB0 btf_bellA1 ∧
      matMul btf_bellA1 btf_bellB1 = matMul btf_bellB1 btf_bellA1 := by
    refine ⟨hMatEq _ _ (by decide), hMatEq _ _ (by decide),
      hMatEq _ _ (by decide), hMatEq _ _ (by decide)⟩
  have hNorm : btf_vecNormSq btf_bellPsi = 1 := by decide
  have hS0 : ∀ i : Fin 4,
      btf_matVec (btf_tsirelsonS0 DyadicQ.sqrt2 btf_dyadicHalf btf_bellA0 btf_bellB0 btf_bellB1)
        btf_bellPsi i = 0 := by decide
  have hS1 : ∀ i : Fin 4,
      btf_matVec (btf_tsirelsonS1 DyadicQ.sqrt2 btf_dyadicHalf btf_bellA1 btf_bellB0 btf_bellB1)
        btf_bellPsi i = 0 := by decide
  have hVal : btf_quadForm (btf_chshOp btf_bellA0 btf_bellA1 btf_bellB0 btf_bellB1) btf_bellPsi =
      natCast 2 * DyadicQ.sqrt2 := by decide
  have hSat : DyadicQ.sqrt2 *
      btf_quadForm (btf_chshOp btf_bellA0 btf_bellA1 btf_bellB0 btf_bellB1) btf_bellPsi =
      natCast 4 * btf_vecNormSq btf_bellPsi := by decide
  have hGt2 : (natCast 2 : DyadicQ) <
      btf_quadForm (btf_chshOp btf_bellA0 btf_bellA1 btf_bellB0 btf_bellB1) btf_bellPsi := by
    rw [hVal]; decide
  have hLt4 :
      btf_quadForm (btf_chshOp btf_bellA0 btf_bellA1 btf_bellB0 btf_bellB1) btf_bellPsi <
      (natCast 4 : DyadicQ) := by
    rw [hVal]; decide
  exact ⟨hSymm, hInv, hComm, hNorm, hS0, hS1, hSat, hVal, hGt2, hLt4⟩

end BtfTsirelsonBellWitness

/-! #### Part 3C: Popescu–Rohrlich (`PR-Box`) No-Signaling, van Dam 1-Bit `IP_2` Collapse,
    & Exact Classical + Quantum Entanglement-Assisted Communication Lower Bounds -/

section BtfPRBoxAndVanDamFirewall

open CommRingOps

/-- Popescu–Rohrlich correlation box probability kernel (cleared of `1/2`):
    `2 * P_PR(a, b | x, y) = 1[a ⊕ b = x ∧ y]`. -/
def btf_prBoxProb2 (a b x y : Bool) : Int :=
  if xor a b = (x && y) then 1 else 0

/-- Exact `DyadicQ` probability distribution of a single `PR-box`: `P_PR(a, b | x, y) ∈ {0, 1/2}`. -/
def btf_prBoxProbDyadic (a b x y : Bool) : DyadicQ :=
  if xor a b = (x && y) then btf_dyadicHalf else 0

/-- Signed correlator (cleared of `1/2`): `2 * E_PR(x, y) = ∑_{a, b} (-1)^{a ⊕ b} · 2 P(a, b | x, y)`. -/
def btf_prBoxCorr2 (x y : Bool) : Int :=
  (if xor false false then (-1 : Int) else 1) * btf_prBoxProb2 false false x y +
  (if xor false true  then (-1 : Int) else 1) * btf_prBoxProb2 false true  x y +
  (if xor true  false then (-1 : Int) else 1) * btf_prBoxProb2 true  false x y +
  (if xor true  true  then (-1 : Int) else 1) * btf_prBoxProb2 true  true  x y

/-- **Popescu–Rohrlich Box Exact No-Signaling & `CHSH = 4` (`btf_prbox_exact_nosignaling`)**:
    1. Exact normalization: `∀ x y, ∑_{a, b} 2 P(a, b | x, y) = 2` (and `∑_{a, b} P_Dyadic = 1`).
    2. Exact Alice marginal no-signaling: `∀ x y1 y2 a, ∑_b 2 P(a, b | x, y1) = 1 = ∑_b 2 P(a, b | x, y2)`.
    3. Exact Bob marginal no-signaling: `∀ x1 x2 y b, ∑_a 2 P(a, b | x1, y) = 1 = ∑_a 2 P(a, b | x2, y)`.
    4. Exact algebraic `CHSH = 4` (`2 * CHSH = 8`), maximally violating Tsirelson's `2√2` bound. -/
theorem btf_prbox_exact_nosignaling :
    (∀ x y : Bool,
      btf_prBoxProb2 false false x y + btf_prBoxProb2 false true x y +
      btf_prBoxProb2 true false x y + btf_prBoxProb2 true true x y = 2) ∧
    (∀ x y1 y2 a : Bool,
      btf_prBoxProb2 a false x y1 + btf_prBoxProb2 a true x y1 = 1 ∧
      btf_prBoxProb2 a false x y1 + btf_prBoxProb2 a true x y1 =
        btf_prBoxProb2 a false x y2 + btf_prBoxProb2 a true x y2) ∧
    (∀ x1 x2 y b : Bool,
      btf_prBoxProb2 false b x1 y + btf_prBoxProb2 true b x1 y = 1 ∧
      btf_prBoxProb2 false b x1 y + btf_prBoxProb2 true b x1 y =
        btf_prBoxProb2 false b x2 y + btf_prBoxProb2 true b x2 y) ∧
    (btf_prBoxCorr2 false false + btf_prBoxCorr2 false true +
      btf_prBoxCorr2 true false - btf_prBoxCorr2 true true = 8) ∧
    (∀ x y : Bool,
      btf_prBoxProbDyadic false false x y + btf_prBoxProbDyadic false true x y +
      btf_prBoxProbDyadic true false x y + btf_prBoxProbDyadic true true x y = 1) := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro x y; cases x <;> cases y <;> decide
  · intro x y1 y2 a; cases x <;> cases y1 <;> cases y2 <;> cases a <;> decide
  · intro x1 x2 y b; cases x1 <;> cases x2 <;> cases y <;> cases b <;> decide
  · intro x y; cases x <;> cases y <;> decide

/-- `N`-bit mod-2 inner product `IP_2(x, y) = ⊕_{j : Fin N} (x_j ∧ y_j)`. -/
def btf_ip2 {N : Nat} (x y : Fin N → Bool) : Bool :=
  finBoolXor (fun j : Fin N => x j && y j)

/-- Joint outcome validity for `N` shared independent Popescu–Rohrlich correlation boxes:
    `∀ j : Fin N, a_j ⊕ b_j = x_j ∧ y_j`. -/
def btf_prBoxValid {N : Nat} (x y a b : Fin N → Bool) : Prop :=
  ∀ j : Fin N, xor (a j) (b j) = (x j && y j)

/-- Exact `N`-box product no-signaling: for any `N`, any inputs `x, y`, and any Alice outcome tuple
    `a : Fin N → Bool`, there exists a unique valid Bob outcome tuple `b` (`b j = a j ⊕ (x j ∧ y j)`),
    and symmetrically for any Bob outcome tuple `b`, there exists a unique valid Alice tuple `a`.
    Hence Alice's `N`-box marginal distribution is strictly uniform `2^{-N}` independent of `y` -/
theorem btf_prbox_n_tuple_exact_nosignaling {N : Nat} (x y : Fin N → Bool) :
    (∀ a : Fin N → Bool, ∃ b : Fin N → Bool, btf_prBoxValid x y a b ∧
      ∀ b' : Fin N → Bool, btf_prBoxValid x y a b' → b' = b) ∧
    (∀ b : Fin N → Bool, ∃ a : Fin N → Bool, btf_prBoxValid x y a b ∧
      ∀ a' : Fin N → Bool, btf_prBoxValid x y a' b → a' = a) := by
  constructor
  · intro a
    refine ⟨fun j => xor (a j) (x j && y j), ?_, ?_⟩
    · intro j; dsimp only; cases a j <;> cases x j <;> cases y j <;> rfl
    · intro b' hb'
      funext j
      have hj := hb' j
      cases ha : a j <;> cases hb : b' j <;> cases hx : x j <;> cases hy : y j <;>
        simp [ha, hb, hx, hy] at hj ⊢
  · intro b
    refine ⟨fun j => xor (b j) (x j && y j), ?_, ?_⟩
    · intro j; dsimp only; cases b j <;> cases x j <;> cases y j <;> rfl
    · intro a' ha'
      funext j
      have hj := ha' j
      cases ha : a' j <;> cases hb : b j <;> cases hx : x j <;> cases hy : y j <;>
        simp [ha, hb, hx, hy] at hj ⊢

/-- Alice's single-bit (`1`-bit) van Dam message `m(a) = ⊕_{j : Fin N} a_j : Bool`. -/
def btf_vanDamAliceMsg {N : Nat} (a : Fin N → Bool) : Bool :=
  finBoolXor a

/-- Bob's local decoder `m ⊕ (⊕_{j : Fin N} b_j) : Bool`. -/
def btf_vanDamBobDecode {N : Nat} (m : Bool) (b : Fin N → Bool) : Bool :=
  xor m (finBoolXor b)

/-- **van Dam's (2005) Exact 1-Bit `PR-Box` Collapse of `IP_2` (`btf_vandam_prbox_1bit_ip2_exact`)**:
    For every `N : Nat`, every input pair `x, y : Fin N → Bool`, and every valid `N`-PR-box outcome
    tuple `(a, b)`, transmitting only the single classical bit `m = ⊕_j a_j` allows Bob to output
    `m ⊕ (⊕_j b_j) = IP_2(x, y)` with certainty -/
theorem btf_vandam_prbox_1bit_ip2_exact {N : Nat} (x y a b : Fin N → Bool)
    (hValid : btf_prBoxValid x y a b) :
    btf_vanDamBobDecode (btf_vanDamAliceMsg a) b = btf_ip2 x y := by
  unfold btf_vanDamBobDecode btf_vanDamAliceMsg btf_ip2
  rw [← finBoolXor_xor]
  exact finBoolXor_congr hValid

/-- **van Dam's (2005) Universal 1-Bit Boolean Function Collapse
    (`btf_vandam_prbox_1bit_universal_boolean_eval`)**:
    For any finite domains `Fin M`, `Fin K` and any distributed Boolean function
    `F : Fin M → Fin K → Bool`, feeding Alice's one-hot indicator `e_x(i) = (i == x)` and Bob's
    truth-table slice `t_y(i) = F i y` into `M` shared `PR-boxes` computes `F x y` with
    certainty using a single classical bit of communication -/
theorem btf_vandam_prbox_1bit_universal_boolean_eval {M K : Nat}
    (F : Fin M → Fin K → Bool) (x : Fin M) (y : Fin K)
    (a b : Fin M → Bool)
    (hValid : btf_prBoxValid (fun i => decide (i = x)) (fun i => F i y) a b) :
    btf_vanDamBobDecode (btf_vanDamAliceMsg a) b = F x y := by
  rw [btf_vandam_prbox_1bit_ip2_exact _ _ a b hValid]
  unfold btf_ip2
  rw [finBoolXor_eq_single x (fun i hne => by simp [hne])]
  simp

/-! ##### Classical 1-Way `N`-Bit Lower Bound & Exact Algebraic Quantum Entanglement-Assisted
    Superdense-Coding (`K ≤ d_M^2`, hence `N ≤ 2 q` qubits) Lower Bound for `IP_2` -/

/-- Cardinality pigeonhole for injective maps `Fin A → Fin B` (constructive, `Choice`-free). -/
private theorem btf_nat_le_of_fin_inj :
    ∀ {A B : Nat} (f : Fin A → Fin B), (∀ x y : Fin A, f x = f y → x = y) → A ≤ B := by
  intro A
  induction A with
  | zero => intro B _ _; exact Nat.zero_le B
  | succ A ih =>
      intro B f hInj
      cases B with
      | zero => exact Fin.elim0 (f (Fin.last A))
      | succ B =>
          let y0 : Fin (B + 1) := f (Fin.last A)
          -- Remove `y0` from `Fin (B + 1)` cleanly by shifting indices above `y0` down by 1.
          let g : Fin A → Fin B := fun x =>
            let y := f x.castSucc
            if hlt : y.val < y0.val then
              ⟨y.val, by omega⟩
            else
              ⟨y.val - 1, by
                have hne : y ≠ y0 := fun heq =>
                  Fin.castSucc_ne_last x (hInj x.castSucc (Fin.last A) heq)
                have hvne : y.val ≠ y0.val := fun heq => hne (Fin.ext heq)
                omega⟩
          have hgInj : ∀ x1 x2 : Fin A, g x1 = g x2 → x1 = x2 := by
            intro x1 x2 hEq
            have hVal := congrArg Fin.val hEq
            dsimp only [g, y0] at hVal
            have hne1 : (f x1.castSucc).val ≠ (f (Fin.last A)).val := fun heq =>
              Fin.castSucc_ne_last x1 (hInj x1.castSucc (Fin.last A) (Fin.ext heq))
            have hne2 : (f x2.castSucc).val ≠ (f (Fin.last A)).val := fun heq =>
              Fin.castSucc_ne_last x2 (hInj x2.castSucc (Fin.last A) (Fin.ext heq))
            split at hVal <;> split at hVal <;> simp only [] at hVal
            · exact Fin.castSucc_inj.mp (hInj _ _ (Fin.ext hVal))
            · omega
            · omega
            · exact Fin.castSucc_inj.mp (hInj _ _ (Fin.ext (by omega)))
          exact Nat.succ_le_succ (ih g hgInj)

/-- Constructive monotonicity of `2^n`: `a < b → 2^a < 2^b` (zero `Classical.choice`). -/
private theorem btf_pow2_lt_of_lt : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b := by
  intro a b hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero =>
      rw [Nat.add_zero, Nat.pow_succ]
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
      omega
  | succ d ih =>
      rw [← Nat.add_assoc, Nat.pow_succ]
      exact Nat.lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

/-- Constructive inversion of `2^a ≤ 2^b → a ≤ b` (zero `Classical.choice`). -/
private theorem btf_le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hgt | hle
  · exfalso
    exact Nat.not_le_of_gt (btf_pow2_lt_of_lt hgt) h
  · exact hle

/-- **Classical 1-Way Exact `IP_2` Requires At Least `N` Bits (`btf_ip2_classical_1way_needs_N_bits`)**:
    Any deterministic 1-way protocol with `c`-bit message `msg : (Fin N → Bool) → Fin (2^c)` and
    decoder `dec` computing `IP_2(x, y)` exactly on all `x, y : Fin N → Bool` must have injective
    `msg`, hence `2^N ≤ 2^c` and `N ≤ c` -/
theorem btf_ip2_classical_1way_needs_N_bits {N c : Nat}
    (msg : (Fin N → Bool) → Fin (2 ^ c))
    (dec : Fin (2 ^ c) → (Fin N → Bool) → Bool)
    (hCorrect : ∀ x y : Fin N → Bool, dec (msg x) y = btf_ip2 x y) :
    2 ^ N ≤ 2 ^ c ∧ N ≤ c := by
  have hInjBits : ∀ x1 x2 : Fin N → Bool, msg x1 = msg x2 → x1 = x2 := by
    intro x1 x2 hMsg
    funext j
    let ej : Fin N → Bool := fun i => decide (i = j)
    have h1 := hCorrect x1 ej
    have h2 := hCorrect x2 ej
    rw [hMsg] at h1
    have hIp : btf_ip2 x1 ej = btf_ip2 x2 ej := h1.symm.trans h2
    have hEval : ∀ x : Fin N → Bool, btf_ip2 x ej = x j := fun x => by
      unfold btf_ip2 ej
      rw [finBoolXor_eq_single j (fun i hne => by simp [hne])]
      simp
    rwa [hEval x1, hEval x2] at hIp
  let f : Fin (2 ^ N) → Fin (2 ^ c) := fun idx => msg (basisBits idx)
  have hfInj : ∀ i1 i2 : Fin (2 ^ N), f i1 = f i2 → i1 = i2 := by
    intro i1 i2 hEq
    have hBits := hInjBits _ _ hEq
    have := congrArg basisIndex hBits
    rwa [basisIndex_basisBits, basisIndex_basisBits] at this
  have hPow : 2 ^ N ≤ 2 ^ c := btf_nat_le_of_fin_inj f hfInj
  exact ⟨hPow, btf_le_of_pow2_le hPow⟩

/-- **Entanglement-assisted channel capacity bound
    (`btf_quantum_entanglement_assisted_channel_capacity_le_dM_sq`).**
    Over any `LinearOrderedCommRing S`: Alice and Bob share an entangled state of arbitrary finite
    dimension `dB`, with Bob's reduced density matrix `ρB : Mat dB dB S` independent of Alice's
    message. Alice sends a quantum message of dimension `dM` (`q` qubits: `dM = 2^q`), producing
    for each message `x : Fin K` the Kraus-ensemble state
      `ρ_x = ∑_{e : Fin dE} |ψ_{x,e}⟩⟨ψ_{x,e}|` on `H_M ⊗ H_B`
    with no-signaling `Tr_M(ρ_x) = ρB`. Bob measures with operators
      `Π_x = ∑_{r : Fin dR} |v_{x,r}⟩⟨v_{x,r}|` satisfying the scaled completeness relation
      `∑_x Π_x = c I_{dM * dB}`
    (`c = 1` is an ordinary POVM), with decoding weights `p_x = ∑_{r, e} ⟨v_{x,r}, ψ_{x,e}⟩^2`.
    Then, without spectral theory or logarithms,
      `∑_{x : Fin K} p_x ≤ c dM^2 Tr(ρB)`.
    With `c = 1`, `Tr(ρB) = 1` and perfect decoding this gives `K ≤ dM^2`; the scaled form is what
    `btf_oneway_quantum_ip2_bounded_error_qubit_bound` uses for the Walsh decoders. -/
theorem btf_quantum_entanglement_assisted_channel_capacity_le_dM_sq
    {S : Type} [LinearOrderedCommRing S]
    {K dM dB dE dR : Nat}
    (ψ : Fin K → Fin dE → Fin (dM * dB) → S)
    (v : Fin K → Fin dR → Fin (dM * dB) → S)
    (ρB : Mat dB dB S)
    (hNoSig : ∀ (x : Fin K) (b1 b2 : Fin dB),
      finSum (fun e : Fin dE => finSum (fun m : Fin dM =>
        ψ x e (encodePair (m, b1)) * ψ x e (encodePair (m, b2)))) = ρB b1 b2)
    (c : S)
    (hPOVM : ∀ (i j : Fin (dM * dB)),
      finSum (fun x : Fin K => finSum (fun r : Fin dR => v x r i * v x r j)) =
        c * matId (dM * dB) i j) :
    LinearOrderedCommRing.le
      (finSum (fun x : Fin K => finSum (fun r : Fin dR => finSum (fun e : Fin dE =>
        btf_vecInner (v x r) (ψ x e) * btf_vecInner (v x r) (ψ x e)))))
      (c * ((natCast dM * natCast dM) * matTrace ρB)) := by
  -- Step 1: Single-branch operator Cauchy-Schwarz on `M`-slices `⟨v, ψ⟩^2 ≤ dM * ∑_m ⟨v_m, ψ_m⟩^2`.
  have hSingle : ∀ (u w : Fin (dM * dB) → S),
      LinearOrderedCommRing.le
        (btf_vecInner u w * btf_vecInner u w)
        (natCast dM * finSum (fun m : Fin dM =>
          let um : Fin dB → S := fun b => u (encodePair (m, b))
          let wm : Fin dB → S := fun b => w (encodePair (m, b))
          btf_vecInner um wm * btf_vecInner um wm)) := by
    intro u w
    have hSplit : btf_vecInner u w = finSum (fun m : Fin dM =>
        btf_vecInner (fun b : Fin dB => u (encodePair (m, b)))
          (fun b : Fin dB => w (encodePair (m, b)))) := by
      unfold btf_vecInner
      exact finSum_prod_encodePair (fun idx : Fin (dM * dB) => u idx * w idx)
    rw [hSplit]
    have hCS := finSum_cauchy_schwarz
      (fun _ : Fin dM => (1 : S))
      (fun m : Fin dM => btf_vecInner (fun b : Fin dB => u (encodePair (m, b)))
        (fun b : Fin dB => w (encodePair (m, b))))
    have hOnes : finSum (fun _ : Fin dM => (1 : S) * 1) = natCast dM := by
      rw [finSum_congr (fun _ => one_mul 1), finSum_one]
    have hOneMul : finSum (fun m : Fin dM => (1 : S) * btf_vecInner
        (fun b : Fin dB => u (encodePair (m, b))) (fun b : Fin dB => w (encodePair (m, b)))) =
        finSum (fun m : Fin dM => btf_vecInner
          (fun b : Fin dB => u (encodePair (m, b))) (fun b : Fin dB => w (encodePair (m, b)))) :=
      finSum_congr (fun _ => one_mul _)
    rwa [hOnes, hOneMul] at hCS
  -- Step 2: For each `(x, r)`, summing over Kraus branches `e` bounds by `dM * ∑_m ⟨v_m, ρB v_m⟩`.
  have hBranch : ∀ (x : Fin K) (r : Fin dR),
      LinearOrderedCommRing.le
        (finSum (fun e : Fin dE =>
          btf_vecInner (v x r) (ψ x e) * btf_vecInner (v x r) (ψ x e)))
        (natCast dM * finSum (fun m : Fin dM =>
          btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b))))) := by
    intro x r
    have h1 := finSum_le_bp (fun e : Fin dE => hSingle (v x r) (ψ x e))
    have h2 : finSum (fun e : Fin dE => natCast dM * finSum (fun m : Fin dM =>
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))) *
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))))) =
        natCast dM * finSum (fun m : Fin dM => finSum (fun e : Fin dE =>
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))) *
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))))) := by
      rw [finSum_mul_left, finSum_comm]
    rw [h2] at h1
    -- For each `(m, e)`, `⟨v_m, ψ_{e,m}⟩^2 ≤ ∑_{m'} ⟨v_m, ψ_{e,m'}⟩^2`.
    have hAddM' : ∀ (m : Fin dM) (e : Fin dE),
        LinearOrderedCommRing.le
          (btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))) *
           btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))))
          (finSum (fun m' : Fin dM =>
            btf_vecInner (fun b => v x r (encodePair (m, b)))
              (fun b => ψ x e (encodePair (m', b))) *
            btf_vecInner (fun b => v x r (encodePair (m, b)))
              (fun b => ψ x e (encodePair (m', b))))) := by
      intro m e
      let f : Fin dM → S := fun m' =>
        btf_vecInner (fun b => v x r (encodePair (m, b)))
          (fun b => ψ x e (encodePair (m', b))) *
        btf_vecInner (fun b => v x r (encodePair (m, b)))
          (fun b => ψ x e (encodePair (m', b)))
      have hSingleEq : f m = finSum (fun m' : Fin dM => if m' = m then f m else 0) :=
        (finSum_single m (f m)).symm
      change LinearOrderedCommRing.le (f m) (finSum f)
      rw [hSingleEq]
      exact finSum_le_bp (fun m' => by
        by_cases hm : m' = m
        · subst hm; simp only [↓reduceIte]; exact LinearOrderedCommRing.le_refl _
        · simp only [hm, ↓reduceIte]; exact LinearOrderedCommRing.mul_self_nonneg _)
    -- Identify `∑_{e, m'} ⟨u, ψ_{e,m'}⟩^2 = ⟨u, ρB u⟩` via `hNoSig`.
    have hQuadEq : ∀ (m : Fin dM),
        finSum (fun e : Fin dE => finSum (fun m' : Fin dM =>
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m', b))) *
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m', b))))) =
        btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b))) := by
      intro m
      let u : Fin dB → S := fun b => v x r (encodePair (m, b))
      have hExp : ∀ (e : Fin dE) (m' : Fin dM),
          btf_vecInner u (fun b => ψ x e (encodePair (m', b))) *
          btf_vecInner u (fun b => ψ x e (encodePair (m', b))) =
          finSum (fun b1 : Fin dB => finSum (fun b2 : Fin dB =>
            u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)) := by
        intro e m'
        unfold btf_vecInner
        rw [← finSum_mul_right]
        refine finSum_congr (fun b1 => ?_)
        rw [← finSum_mul_left]
        exact finSum_congr (fun b2 => by poly_ring_r)
      calc finSum (fun e => finSum (fun m' =>
              btf_vecInner u (fun b => ψ x e (encodePair (m', b))) *
              btf_vecInner u (fun b => ψ x e (encodePair (m', b)))))
          = finSum (fun e => finSum (fun m' => finSum (fun b1 => finSum (fun b2 =>
              u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)))) :=
              finSum_congr (fun e => finSum_congr (fun m' => hExp e m'))
        _ = finSum (fun e => finSum (fun b1 => finSum (fun m' => finSum (fun b2 =>
              u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)))) :=
              finSum_congr (fun e => finSum_comm _)
        _ = finSum (fun b1 => finSum (fun e => finSum (fun m' => finSum (fun b2 =>
              u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)))) :=
              finSum_comm _
        _ = finSum (fun b1 => finSum (fun e => finSum (fun b2 => finSum (fun m' =>
              u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)))) :=
              finSum_congr (fun b1 => finSum_congr (fun e => finSum_comm _))
        _ = finSum (fun b1 => finSum (fun b2 => finSum (fun e => finSum (fun m' =>
              u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)))) :=
              finSum_congr (fun b1 => finSum_comm _)
        _ = finSum (fun b1 => finSum (fun b2 =>
              u b1 * (finSum (fun e => finSum (fun m' =>
                ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2)))) * u b2))) := by
              refine finSum_congr (fun b1 => finSum_congr (fun b2 => ?_))
              calc finSum (fun e => finSum (fun m' =>
                      u b1 * (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2))
                  = finSum (fun e => finSum (fun m' =>
                      u b1 * ((ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2))) :=
                      finSum_congr (fun e => finSum_congr (fun m' => mul_assoc _ _ _))
                _ = u b1 * finSum (fun e => finSum (fun m' =>
                      (ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2))) * u b2)) := by
                      rw [finSum_congr (fun e => finSum_mul_left _ _), finSum_mul_left]
                _ = u b1 * (finSum (fun e => finSum (fun m' =>
                      ψ x e (encodePair (m', b1)) * ψ x e (encodePair (m', b2)))) * u b2) := by
                      rw [finSum_congr (fun e => finSum_mul_right _ _), finSum_mul_right]
        _ = finSum (fun b1 => finSum (fun b2 => u b1 * (ρB b1 b2 * u b2))) :=
              finSum_congr (fun b1 => finSum_congr (fun b2 => by rw [hNoSig x b1 b2]))
        _ = btf_quadForm ρB u := by
              unfold btf_quadForm btf_vecInner btf_matVec
              exact finSum_congr (fun b1 => finSum_mul_left (u b1) (fun b2 => ρB b1 b2 * u b2))
    have hSumLe : LinearOrderedCommRing.le
        (finSum (fun m : Fin dM => finSum (fun e : Fin dE =>
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))) *
          btf_vecInner (fun b => v x r (encodePair (m, b)))
            (fun b => ψ x e (encodePair (m, b))))))
        (finSum (fun m : Fin dM =>
          btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b))))) := by
      refine finSum_le_bp (fun m => ?_)
      rw [← hQuadEq m]
      exact finSum_le_bp (fun e => hAddM' m e)
    exact LinearOrderedCommRing.le_trans h1
      (mul_le_mul_of_nonneg_left_bp (natCast_nonneg_bp dM) hSumLe)
  -- Step 3: Sum over `(x, r)` and collapse `∑_{x, r} v_{x,r} v_{x,r}^T = c I_{dM * dB}` via `hPOVM`.
  have hTotalLe := finSum_le_bp (fun x : Fin K => finSum_le_bp (fun r : Fin dR => hBranch x r))
  have hRHS :
      finSum (fun x : Fin K => finSum (fun r : Fin dR =>
        natCast dM * finSum (fun m : Fin dM =>
          btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b)))))) =
      c * ((natCast dM * natCast dM) * matTrace ρB) := by
    rw [finSum_congr (fun x => finSum_mul_left _ _), finSum_mul_left]
    have hInner :
        finSum (fun x : Fin K => finSum (fun r : Fin dR => finSum (fun m : Fin dM =>
          btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b)))))) =
        c * (natCast dM * matTrace ρB) := by
      have hExpand : ∀ (x : Fin K) (r : Fin dR) (m : Fin dM),
          btf_quadForm ρB (fun b : Fin dB => v x r (encodePair (m, b))) =
          finSum (fun b1 : Fin dB => finSum (fun b2 : Fin dB =>
            (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2)) := by
        intro x r m
        unfold btf_quadForm btf_vecInner btf_matVec
        refine finSum_congr (fun b1 => ?_)
        rw [← finSum_mul_left]
        exact finSum_congr (fun b2 => by poly_ring_r)
      calc finSum (fun x => finSum (fun r => finSum (fun m =>
              btf_quadForm ρB (fun b => v x r (encodePair (m, b))))))
          = finSum (fun x => finSum (fun m => finSum (fun r =>
              btf_quadForm ρB (fun b => v x r (encodePair (m, b)))))) :=
              finSum_congr (fun x => finSum_comm _)
        _ = finSum (fun m => finSum (fun x => finSum (fun r =>
              btf_quadForm ρB (fun b => v x r (encodePair (m, b)))))) :=
              finSum_comm _
        _ = finSum (fun m => finSum (fun x => finSum (fun r =>
              finSum (fun b1 => finSum (fun b2 =>
                (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2))))) :=
              finSum_congr (fun m => finSum_congr (fun x => finSum_congr (fun r => hExpand x r m)))
        _ = finSum (fun m => finSum (fun x => finSum (fun b1 => finSum (fun r => finSum (fun b2 =>
              (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2))))) :=
              finSum_congr (fun m => finSum_congr (fun x => finSum_comm _))
        _ = finSum (fun m => finSum (fun b1 => finSum (fun x => finSum (fun r => finSum (fun b2 =>
              (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2))))) :=
              finSum_congr (fun m => finSum_comm _)
        _ = finSum (fun m => finSum (fun b1 => finSum (fun x => finSum (fun b2 => finSum (fun r =>
              (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2))))) :=
              finSum_congr (fun m => finSum_congr (fun b1 => finSum_congr (fun x => finSum_comm _)))
        _ = finSum (fun m => finSum (fun b1 => finSum (fun b2 => finSum (fun x => finSum (fun r =>
              (v x r (encodePair (m, b1)) * v x r (encodePair (m, b2))) * ρB b1 b2))))) :=
              finSum_congr (fun m => finSum_congr (fun b1 => finSum_comm _))
        _ = finSum (fun m => finSum (fun b1 => finSum (fun b2 =>
              (c * matId (dM * dB) (encodePair (m, b1)) (encodePair (m, b2))) * ρB b1 b2))) := by
              refine finSum_congr (fun m => finSum_congr (fun b1 => finSum_congr (fun b2 => ?_)))
              rw [finSum_congr (fun x => finSum_mul_right _ _), finSum_mul_right, hPOVM]
        _ = finSum (fun m => finSum (fun b1 => c * ρB b1 b1)) := by
              refine finSum_congr (fun m => finSum_congr (fun b1 => ?_))
              rw [finSum_eq_single b1 (fun b2 hne => by
                have hneP : encodePair (m, b1) ≠ encodePair (m, b2) := fun h =>
                  hne (congrArg Prod.snd (encodePair_inj h)).symm
                simp [matId, hneP, zero_mul, mul_zero])]
              simp [matId, mul_one]
        _ = finSum (fun _ : Fin dM => c * matTrace ρB) :=
              finSum_congr (fun m => finSum_mul_left c (fun b1 => ρB b1 b1))
        _ = c * (natCast dM * matTrace ρB) := by
              rw [finSum_const dM (c * matTrace ρB)]; poly_ring_r
    rw [hInner]; poly_ring_r
  rwa [hRHS] at hTotalLe

/-- **Walsh–Hadamard orthogonality for `IP_2` (`btf_ip2_walsh_orthogonality`).**
    Over any `CommRingOps R`, summing `(-1)^{IP_2(x, y) ⊕ IP_2(z, y)}` over all `y ∈ {0,1}^N`
    yields `2^N` if `x = z` and `0` if `x ≠ z`. This is the completeness relation behind the Walsh
    decoders of `btf_oneway_walshDecoder_completeness`, which recover `x` from Bob's side of any
    1-way quantum `IP_2` protocol by phase kickback. -/
theorem btf_ip2_walsh_orthogonality {R : Type} [CommRingOps R] :
    ∀ {N : Nat} (x z : Fin N → Bool),
      finSum (fun idx : Fin (2 ^ N) =>
        (if xor (btf_ip2 x (basisBits idx)) (btf_ip2 z (basisBits idx)) then (-1 : R) else 1)) =
      if basisIndex x = basisIndex z then natCast (2 ^ N) else 0 := by
  intro N
  induction N with
  | zero =>
      intro x z
      have hxz : basisIndex x = basisIndex z := by
        have hEq : x = z := funext (fun i => Fin.elim0 i)
        rw [hEq]
      simp only [hxz, ↓reduceIte, Nat.pow_zero]
      change (0 : R) + (if xor false false then (-1 : R) else 1) = (0 : R) + 1
      simp
  | succ N ih =>
      intro x z
      have hPow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
      let f : Fin (2 ^ (N + 1)) → R := fun idx =>
        if xor (btf_ip2 x (basisBits idx)) (btf_ip2 z (basisBits idx)) then (-1 : R) else 1
      have hCast : finSum f =
          finSum (fun idx : Fin (2 ^ N + 2 ^ N) => f (Fin.cast hPow.symm idx)) :=
        (btf_finSum_cast hPow.symm f).symm
      rw [hCast, finSum_split]
      let xTail : Fin N → Bool := fun i => x i.succ
      let zTail : Fin N → Bool := fun i => z i.succ
      have hLowBits : ∀ idx : Fin (2 ^ N),
          basisBits (Fin.cast hPow.symm (Fin.castAdd (2 ^ N) idx)) =
            Fin.cases false (basisBits idx) := by
        intro idx
        conv => lhs; unfold basisBits
        have hlt : (Fin.cast hPow.symm (Fin.castAdd (2 ^ N) idx)).val < 2 ^ N := idx.isLt
        simp only [hlt, ↓reduceDIte]
        rfl
      have hHighBits : ∀ idx : Fin (2 ^ N),
          basisBits (Fin.cast hPow.symm (Fin.natAdd (2 ^ N) idx)) =
            Fin.cases true (basisBits idx) := by
        intro idx
        conv => lhs; unfold basisBits
        have hnotlt : ¬ (Fin.cast hPow.symm (Fin.natAdd (2 ^ N) idx)).val < 2 ^ N := by
          simp only [Fin.val_cast, Fin.val_natAdd]; omega
        simp only [hnotlt, ↓reduceDIte]
        have hsub : (⟨(Fin.cast hPow.symm (Fin.natAdd (2 ^ N) idx)).val - 2 ^ N,
            by simp only [Fin.val_cast, Fin.val_natAdd]; omega⟩ : Fin (2 ^ N)) = idx := by
          apply Fin.ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
        rw [hsub]
      have hIpLow : ∀ (idx : Fin (2 ^ N)) (w : Fin (N + 1) → Bool),
          btf_ip2 w (basisBits (Fin.cast hPow.symm (Fin.castAdd (2 ^ N) idx))) =
            btf_ip2 (fun i : Fin N => w i.succ) (basisBits idx) := by
        intro idx w
        unfold btf_ip2
        rw [hLowBits idx, btf_finBoolXor_succ]
        simp only [Fin.cases_zero, Bool.and_false, Bool.false_xor]
        exact finBoolXor_congr (fun i => by simp only [Fin.cases_succ])
      have hIpHigh : ∀ (idx : Fin (2 ^ N)) (w : Fin (N + 1) → Bool),
          btf_ip2 w (basisBits (Fin.cast hPow.symm (Fin.natAdd (2 ^ N) idx))) =
            xor (w 0) (btf_ip2 (fun i : Fin N => w i.succ) (basisBits idx)) := by
        intro idx w
        unfold btf_ip2
        rw [hHighBits idx, btf_finBoolXor_succ]
        simp only [Fin.cases_zero, Bool.and_true]
        congr 1
      have hSumLow :
          finSum (fun idx : Fin (2 ^ N) => f (Fin.cast hPow.symm (Fin.castAdd (2 ^ N) idx))) =
          if basisIndex xTail = basisIndex zTail then (natCast (2 ^ N) : R) else 0 := by
        dsimp only [f]
        rw [finSum_congr (fun idx => by rw [hIpLow idx x, hIpLow idx z])]
        exact ih xTail zTail
      have hHeadSign : ∀ (c1 c2 b1 b2 : Bool),
          (if xor (xor c1 b1) (xor c2 b2) then (-1 : R) else 1) =
          (if xor c1 c2 then (-1 : R) else 1) * (if xor b1 b2 then (-1 : R) else 1) := by
        intro c1 c2 b1 b2
        cases c1 <;> cases c2 <;> cases b1 <;> cases b2 <;> simp [one_mul, mul_one, neg_mul_neg]
      have hSumHigh :
          finSum (fun idx : Fin (2 ^ N) => f (Fin.cast hPow.symm (Fin.natAdd (2 ^ N) idx))) =
          (if xor (x 0) (z 0) then (-1 : R) else 1) *
            (if basisIndex xTail = basisIndex zTail then (natCast (2 ^ N) : R) else 0) := by
        dsimp only [f]
        rw [finSum_congr (fun idx => by rw [hIpHigh idx x, hIpHigh idx z, hHeadSign]),
            finSum_mul_left, ih xTail zTail]
      rw [hSumLow, hSumHigh]
      have hIdxEqIff : ∀ {m : Nat} (a b : Fin m → Bool), basisIndex a = basisIndex b ↔ a = b := by
        intro m a b
        constructor
        · intro h
          have := congrArg basisBits h
          rwa [basisBits_basisIndex, basisBits_basisIndex] at this
        · intro h; rw [h]
      by_cases hTail : basisIndex xTail = basisIndex zTail
      · have hTailEq : xTail = zTail := (hIdxEqIff xTail zTail).mp hTail
        by_cases hHead : x 0 = z 0
        · have hEq : x = z := by
            funext j
            refine Fin.cases hHead (fun i => congrFun hTailEq i) j
          have hIdxEq : basisIndex x = basisIndex z := (hIdxEqIff x z).mpr hEq
          simp only [hTail, hIdxEq, hHead, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, one_mul]
          rw [hPow, natCast_add]
        · have hNe : basisIndex x ≠ basisIndex z := fun h =>
            hHead (congrFun ((hIdxEqIff x z).mp h) 0)
          have hXor : xor (x 0) (z 0) = true := by
            cases hx : x 0 <;> cases hz : z 0 <;> simp [hx, hz] at hHead ⊢
          simp only [hTail, hNe, hXor, ↓reduceIte]
          rw [neg_mul, one_mul, add_neg]
      · have hNe : basisIndex x ≠ basisIndex z := fun h =>
          hTail ((hIdxEqIff xTail zTail).mpr (funext (fun i => congrFun ((hIdxEqIff x z).mp h) i.succ)))
        simp only [hTail, hNe, ↓reduceIte, mul_zero, add_zero]

end BtfPRBoxAndVanDamFirewall

/-! ##### 1-Way Entanglement-Assisted Quantum `IP_2` Protocols and the Phase-Kickback Bound -/

/-- A 1-way entanglement-assisted quantum protocol for `N`-bit `IP_2` with `q` transmitted qubits,
    over a real scalar ring `S`. The registers are Alice's private register `A` (dimension `dA`),
    the message register `M` (dimension `2 ^ q`) and Bob's private register `B` (dimension `dB`).
    The shared prior state `ψ0` is an arbitrary unit vector on `A ⊗ (M ⊗ B)`. On input `x` Alice
    applies the orthogonal operator `UA x` to `A ⊗ M` and sends `M` to Bob; on input `y` Bob applies
    the orthogonal operator `VB y` to `M ⊗ B`, measures in the computational basis and outputs `1`
    exactly on the outcomes `k` with `isAcc k = true`. -/
structure BtfOneWayQuantumIP2Protocol (N q dA dB : Nat) (S : Type) [CommRingOps S] where
  ψ0 : Fin (dA * ((2 ^ q) * dB)) → S
  ψ0_norm : btf_vecInner ψ0 ψ0 = 1
  UA : (Fin N → Bool) → Mat (dA * 2 ^ q) (dA * 2 ^ q) S
  UA_orth : ∀ x, IsOrthogonalMat (UA x)
  VB : (Fin N → Bool) → Mat ((2 ^ q) * dB) ((2 ^ q) * dB) S
  VB_orth : ∀ y, IsOrthogonalMat (VB y)
  isAcc : Fin ((2 ^ q) * dB) → Bool

namespace BtfOneWayQuantumIP2Protocol

open CommRingOps

variable {S : Type} [CommRingOps S] {N q dA dB : Nat}

/-- The slice `ψ0(·, ·, b)` of the shared state, as a vector on Alice's side `A ⊗ M`. -/
def sharedSlice (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (b : Fin dB) :
    Fin (dA * 2 ^ q) → S :=
  fun j => P.ψ0 (encodePair ((splitIdx j).1, encodePair ((splitIdx j).2, b)))

/-- After Alice applies `UA x` and keeps `A`, Bob holds the mixture
    `∑_{a : Fin dA} |bobBranch x a⟩⟨bobBranch x a|` on `M ⊗ B`. -/
def bobBranch (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (x : Fin N → Bool) (a : Fin dA) :
    Fin ((2 ^ q) * dB) → S :=
  fun mb => btf_matVec (P.UA x) (P.sharedSlice (splitIdx mb).2) (encodePair (a, (splitIdx mb).1))

/-- Bob's reduced density matrix `Tr_{A M}(|ψ0⟩⟨ψ0|)` of the shared prior state. -/
def bobMarginal (P : BtfOneWayQuantumIP2Protocol N q dA dB S) : Mat dB dB S :=
  fun b1 b2 => finSum (fun a : Fin dA => finSum (fun m : Fin (2 ^ q) =>
    P.ψ0 (encodePair (a, encodePair (m, b1))) * P.ψ0 (encodePair (a, encodePair (m, b2)))))

/-- Probability that Bob outputs `1` on inputs `(x, y)`. -/
def acceptProb (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (x y : Fin N → Bool) : S :=
  finSum (fun a : Fin dA => finSum (fun k : Fin ((2 ^ q) * dB) =>
    if P.isAcc k then
      btf_matVec (P.VB y) (P.bobBranch x a) k * btf_matVec (P.VB y) (P.bobBranch x a) k
    else 0))

/-- The acceptance-sign observable `Z_acc = diag((-1)^{isAcc k})`. -/
def accSign (P : BtfOneWayQuantumIP2Protocol N q dA dB S) : Mat ((2 ^ q) * dB) ((2 ^ q) * dB) S :=
  fun i j => if i = j then (if P.isAcc i then -1 else 1) else 0

/-- Bob's phase-kickback operator `W(y) = VB(y)^T Z_acc VB(y)`. -/
def kickback (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (y : Fin N → Bool) :
    Mat ((2 ^ q) * dB) ((2 ^ q) * dB) S :=
  matMul (transpose (P.VB y)) (matMul P.accSign (P.VB y))

/-- The Walsh-combined kickback decoder `D(z) = ∑_y (-1)^{IP_2(z, y)} W(y)`. -/
def walshDecoder (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (z : Fin N → Bool) :
    Mat ((2 ^ q) * dB) ((2 ^ q) * dB) S :=
  fun r i => finSum (fun idx : Fin (2 ^ N) =>
    (if btf_ip2 z (basisBits idx) then (-1 : S) else 1) * P.kickback (basisBits idx) r i)

end BtfOneWayQuantumIP2Protocol

section BtfOneWayQuantumIP2

open CommRingOps BtfOneWayQuantumIP2Protocol

variable {S : Type} [CommRingOps S] {N q dA dB : Nat}

/-- `IP_2` is symmetric in its two arguments. -/
theorem btf_ip2_comm {N : Nat} (x y : Fin N → Bool) : btf_ip2 x y = btf_ip2 y x := by
  unfold btf_ip2
  exact finBoolXor_congr (fun j => Bool.and_comm _ _)

/-- **No-signaling of a 1-way quantum protocol.** Whatever orthogonal operation Alice applies to
    `A ⊗ M`, the reduced state of Bob's private register `B` equals the reduced state of the shared
    prior state; it does not depend on `x`. -/
theorem btf_oneway_quantum_ip2_nosignaling (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (x : Fin N → Bool) (b1 b2 : Fin dB) :
    finSum (fun a : Fin dA => finSum (fun m : Fin (2 ^ q) =>
      P.bobBranch x a (encodePair (m, b1)) * P.bobBranch x a (encodePair (m, b2)))) =
      P.bobMarginal b1 b2 := by
  unfold bobBranch
  simp only [splitIdx_encodePair]
  let U := P.UA x
  let χ1 := P.sharedSlice b1
  let χ2 := P.sharedSlice b2
  have hL : finSum (fun a : Fin dA => finSum (fun m : Fin (2 ^ q) =>
      btf_matVec U χ1 (encodePair (a, m)) * btf_matVec U χ2 (encodePair (a, m)))) =
      btf_vecInner (btf_matVec U χ1) (btf_matVec U χ2) := by
    unfold btf_vecInner
    exact (finSum_prod_encodePair (R := S) (fun i : Fin (dA * 2 ^ q) => btf_matVec U χ1 i * btf_matVec U χ2 i)).symm
  have hU : btf_vecInner (btf_matVec U χ1) (btf_matVec U χ2) = btf_vecInner χ1 χ2 := by
    rw [btf_vecInner_matVec_transpose, ← btf_matVec_mul, (P.UA_orth x).1, btf_matVec_id]
  have hR : btf_vecInner χ1 χ2 = P.bobMarginal b1 b2 := by
    unfold btf_vecInner bobMarginal
    rw [finSum_prod_encodePair (R := S) (fun j : Fin (dA * 2 ^ q) => χ1 j * χ2 j)]
    simp only [χ1, χ2, sharedSlice, splitIdx_encodePair]
  exact hL.trans (hU.trans hR)

/-- The reduced state of the shared prior state has unit trace. -/
theorem btf_oneway_quantum_ip2_bobMarginal_trace (P : BtfOneWayQuantumIP2Protocol N q dA dB S) :
    matTrace P.bobMarginal = 1 := by
  rw [← P.ψ0_norm]
  unfold matTrace bobMarginal btf_vecInner
  rw [finSum_prod_encodePair (fun idx : Fin (dA * ((2 ^ q) * dB)) => P.ψ0 idx * P.ψ0 idx)]
  rw [finSum_congr (fun a => finSum_prod_encodePair
    (fun mb : Fin ((2 ^ q) * dB) => P.ψ0 (encodePair (a, mb)) * P.ψ0 (encodePair (a, mb))))]
  exact (finSum_comm _).trans (finSum_congr (fun a => finSum_comm _))

/-- Bob's branches carry total squared norm `1` for every input `x`. -/
theorem btf_oneway_quantum_ip2_branch_norm (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (x : Fin N → Bool) :
    finSum (fun a : Fin dA => btf_vecNormSq (P.bobBranch x a)) = 1 := by
  rw [← btf_oneway_quantum_ip2_bobMarginal_trace P]
  unfold matTrace btf_vecNormSq btf_vecInner
  rw [finSum_congr (fun b => (btf_oneway_quantum_ip2_nosignaling P x b b).symm)]
  rw [finSum_congr (fun a => finSum_prod_encodePair
    (fun mb : Fin ((2 ^ q) * dB) => P.bobBranch x a mb * P.bobBranch x a mb))]
  exact ((finSum_congr (fun a => finSum_comm _)).trans (finSum_comm _))


/-- The acceptance-sign observable acts diagonally: `(Z_acc u)_k = (-1)^{isAcc k} u_k`. -/
theorem btf_oneway_accSign_matVec (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (u : Fin ((2 ^ q) * dB) → S) :
    btf_matVec P.accSign u = fun k => (if P.isAcc k then (-1 : S) else 1) * u k := by
  funext k
  unfold btf_matVec accSign
  rw [finSum_eq_single k (fun j hne => by simp [Ne.symm hne, zero_mul])]
  simp

/-- `Z_acc` is symmetric. -/
theorem btf_oneway_accSign_transpose (P : BtfOneWayQuantumIP2Protocol N q dA dB S) :
    transpose P.accSign = P.accSign := by
  funext i j
  unfold transpose accSign
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- `Z_acc` is an involution: `Z_acc Z_acc = I`. -/
theorem btf_oneway_accSign_sq (P : BtfOneWayQuantumIP2Protocol N q dA dB S) :
    matMul P.accSign P.accSign = matId ((2 ^ q) * dB) := by
  funext i j
  unfold matMul accSign matId
  rw [finSum_eq_single i (fun l hne => by simp [Ne.symm hne, zero_mul])]
  by_cases h : i = j
  · subst h
    cases P.isAcc i <;> simp [neg_mul_neg, one_mul]
  · simp [h, mul_zero]

/-- Each kickback operator `W(y) = VB(y)^T Z_acc VB(y)` is orthogonal: `W(y)^T W(y) = I`. -/
theorem btf_oneway_kickback_orthogonal (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (y : Fin N → Bool) :
    matMul (transpose (P.kickback y)) (P.kickback y) = matId ((2 ^ q) * dB) := by
  unfold kickback
  have hV1 := (P.VB_orth y).1
  have hV2 := (P.VB_orth y).2
  rw [transpose_matMul, transpose_matMul, transpose_transpose, btf_oneway_accSign_transpose,
    matMul_assoc, matMul_assoc, ← matMul_assoc (P.VB y) (transpose (P.VB y)), hV2,
    matMul_id_left, ← matMul_assoc P.accSign P.accSign, btf_oneway_accSign_sq, matMul_id_left, hV1]

/-- Orthogonal operators preserve squared norms. -/
theorem btf_orth_normSq {n : Nat} (V : Mat n n S) (hV : IsOrthogonalMat V) (φ : Fin n → S) :
    btf_vecNormSq (btf_matVec V φ) = btf_vecNormSq φ := by
  rw [← btf_quadForm_transpose_mul, hV.1, btf_quadForm_id]

/-- **Kickback expectation.** Summed over Alice's private branches, the expectation of Bob's
    kickback operator equals `1 - 2 Pr[accept]`. -/
theorem btf_oneway_kickback_expectation (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (x y : Fin N → Bool) :
    finSum (fun a : Fin dA =>
      btf_vecInner (P.bobBranch x a) (btf_matVec (P.kickback y) (P.bobBranch x a))) =
      1 - natCast 2 * P.acceptProb x y := by
  have hk : ∀ a : Fin dA,
      btf_vecInner (P.bobBranch x a) (btf_matVec (P.kickback y) (P.bobBranch x a)) =
      btf_vecNormSq (P.bobBranch x a) - natCast 2 * finSum (fun k : Fin ((2 ^ q) * dB) =>
        if P.isAcc k then
          btf_matVec (P.VB y) (P.bobBranch x a) k * btf_matVec (P.VB y) (P.bobBranch x a) k
        else 0) := by
    intro a
    unfold kickback
    rw [btf_matVec_mul, btf_matVec_mul, btf_vecInner_matVec_transpose, transpose_transpose,
      btf_oneway_accSign_matVec, ← btf_orth_normSq (P.VB y) (P.VB_orth y) (P.bobBranch x a)]
    unfold btf_vecNormSq btf_vecInner
    rw [← finSum_mul_left, ← finSum_sub]
    refine finSum_congr (fun k => ?_)
    cases hk : P.isAcc k
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]; poly_ring_r
    · simp only [hk, ↓reduceIte]; rw [natCast_two_eq_one_add_one]; poly_ring_r
  rw [finSum_congr hk, finSum_sub, btf_oneway_quantum_ip2_branch_norm, finSum_mul_left]
  rfl

/-- The Walsh decoder acts as the signed sum of the kickback operators. -/
theorem btf_oneway_walshDecoder_matVec (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (z : Fin N → Bool) (φ : Fin ((2 ^ q) * dB) → S) :
    btf_matVec (P.walshDecoder z) φ = fun r => finSum (fun idx : Fin (2 ^ N) =>
      (if btf_ip2 z (basisBits idx) then (-1 : S) else 1) *
        btf_matVec (P.kickback (basisBits idx)) φ r) := by
  funext r
  unfold btf_matVec walshDecoder
  rw [finSum_congr (fun i => (finSum_mul_right _ _).symm), finSum_comm]
  refine finSum_congr (fun idx => ?_)
  rw [← finSum_mul_left]
  exact finSum_congr (fun i => mul_assoc _ _ _)

/-- **Walsh expectation of the decoder.** For every pair `(x, z)`,
    `∑_a ⟨φ_{x,a}, D(z) φ_{x,a}⟩ = ∑_y (-1)^{IP_2(z, y)} (1 - 2 Pr[accept | x, y])`. -/
theorem btf_oneway_walshDecoder_expectation (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (x z : Fin N → Bool) :
    finSum (fun a : Fin dA =>
      btf_vecInner (P.bobBranch x a) (btf_matVec (P.walshDecoder z) (P.bobBranch x a))) =
      finSum (fun idx : Fin (2 ^ N) => (if btf_ip2 z (basisBits idx) then (-1 : S) else 1) *
        (1 - natCast 2 * P.acceptProb x (basisBits idx))) := by
  have hA : ∀ a : Fin dA,
      btf_vecInner (P.bobBranch x a) (btf_matVec (P.walshDecoder z) (P.bobBranch x a)) =
      finSum (fun idx : Fin (2 ^ N) => (if btf_ip2 z (basisBits idx) then (-1 : S) else 1) *
        btf_vecInner (P.bobBranch x a)
          (btf_matVec (P.kickback (basisBits idx)) (P.bobBranch x a))) := by
    intro a
    rw [btf_oneway_walshDecoder_matVec]
    unfold btf_vecInner
    rw [finSum_congr (fun r => (finSum_mul_left _ _).symm), finSum_comm]
    refine finSum_congr (fun idx => ?_)
    rw [← finSum_mul_left]
    exact finSum_congr (fun r => mul_left_comm _ _ _)
  rw [finSum_congr hA, finSum_comm]
  refine finSum_congr (fun idx => ?_)
  rw [finSum_mul_left, btf_oneway_kickback_expectation]

/-- Walsh character orthogonality in the form used by the decoder:
    `∑_z (-1)^{IP_2(z, y) ⊕ IP_2(z, y')} = 2^N [y = y']`, from `btf_ip2_walsh_orthogonality`. -/
theorem btf_ip2_walsh_pair {N : Nat} (yi yi' : Fin (2 ^ N)) :
    finSum (fun zi : Fin (2 ^ N) =>
      (if btf_ip2 (basisBits zi) (basisBits yi) then (-1 : S) else 1) *
      (if btf_ip2 (basisBits zi) (basisBits yi') then (-1 : S) else 1)) =
      if yi = yi' then natCast (2 ^ N) else 0 := by
  have hW := btf_ip2_walsh_orthogonality (R := S) (basisBits yi) (basisBits yi')
  simp only [basisIndex_basisBits] at hW
  rw [← hW]
  refine finSum_congr (fun zi => ?_)
  rw [btf_ip2_comm (basisBits zi) (basisBits yi), btf_ip2_comm (basisBits zi) (basisBits yi')]
  cases btf_ip2 (basisBits yi) (basisBits zi) <;> cases btf_ip2 (basisBits yi') (basisBits zi) <;>
    simp [neg_mul_neg, one_mul, mul_one]

/-- **Scaled completeness of the Walsh decoders.** The rows of the `2^N` decoders `D(z)` form a
    POVM up to the scalar `4^N`: `∑_z D(z)^T D(z) = 2^N 2^N I`. -/
theorem btf_oneway_walshDecoder_completeness (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (i j : Fin ((2 ^ q) * dB)) :
    finSum (fun zi : Fin (2 ^ N) => finSum (fun r : Fin ((2 ^ q) * dB) =>
      P.walshDecoder (basisBits zi) r i * P.walshDecoder (basisBits zi) r j)) =
      (natCast (2 ^ N) * natCast (2 ^ N)) * matId ((2 ^ q) * dB) i j := by
  let s : Fin (2 ^ N) → Fin (2 ^ N) → S := fun zi yi =>
    if btf_ip2 (basisBits zi) (basisBits yi) then (-1 : S) else 1
  let W : Fin (2 ^ N) → Mat ((2 ^ q) * dB) ((2 ^ q) * dB) S := fun yi =>
    P.kickback (basisBits yi)
  have hProd : ∀ (zi : Fin (2 ^ N)) (r : Fin ((2 ^ q) * dB)),
      P.walshDecoder (basisBits zi) r i * P.walshDecoder (basisBits zi) r j =
      finSum (fun yi : Fin (2 ^ N) => finSum (fun yi' : Fin (2 ^ N) =>
        (s zi yi * s zi yi') * (W yi r i * W yi' r j))) := by
    intro zi r
    unfold walshDecoder
    rw [← finSum_mul_right]
    refine finSum_congr (fun yi => ?_)
    rw [← finSum_mul_left]
    refine finSum_congr (fun yi' => ?_)
    simp only [s, W]
    poly_ring_r
  calc finSum (fun zi : Fin (2 ^ N) => finSum (fun r : Fin ((2 ^ q) * dB) =>
          P.walshDecoder (basisBits zi) r i * P.walshDecoder (basisBits zi) r j))
      = finSum (fun zi => finSum (fun r => finSum (fun yi => finSum (fun yi' =>
          (s zi yi * s zi yi') * (W yi r i * W yi' r j))))) :=
        finSum_congr (fun zi => finSum_congr (fun r => hProd zi r))
    _ = finSum (fun zi => finSum (fun yi => finSum (fun yi' => finSum (fun r =>
          (s zi yi * s zi yi') * (W yi r i * W yi' r j))))) := by
        refine finSum_congr (fun zi => ?_)
        rw [finSum_comm]
        exact finSum_congr (fun yi => finSum_comm _)
    _ = finSum (fun yi => finSum (fun yi' => finSum (fun zi => finSum (fun r =>
          (s zi yi * s zi yi') * (W yi r i * W yi' r j))))) := by
        rw [finSum_comm]
        exact finSum_congr (fun yi => finSum_comm _)
    _ = finSum (fun yi => finSum (fun yi' =>
          (if yi = yi' then natCast (2 ^ N) else 0) *
            finSum (fun r => W yi r i * W yi' r j))) := by
        refine finSum_congr (fun yi => finSum_congr (fun yi' => ?_))
        rw [← btf_ip2_walsh_pair yi yi', ← finSum_mul_right]
        exact finSum_congr (fun zi => finSum_mul_left _ _)
    _ = finSum (fun yi => natCast (2 ^ N) * finSum (fun r => W yi r i * W yi r j)) := by
        refine finSum_congr (fun yi => ?_)
        rw [finSum_eq_single yi (fun yi' hne => by simp [Ne.symm hne, zero_mul])]
        simp
    _ = finSum (fun _ : Fin (2 ^ N) => natCast (2 ^ N) * matId ((2 ^ q) * dB) i j) := by
        refine finSum_congr (fun yi => ?_)
        have hO := congrFun (congrFun (btf_oneway_kickback_orthogonal P (basisBits yi)) i) j
        unfold matMul transpose at hO
        rw [← hO]
    _ = (natCast (2 ^ N) * natCast (2 ^ N)) * matId ((2 ^ q) * dB) i j := by
        rw [finSum_const]; poly_ring_r

end BtfOneWayQuantumIP2

section BtfOneWayQuantumIP2Bounds

open CommRingOps LinearOrderedCommRing BtfOneWayQuantumIP2Protocol

/-- Cauchy–Schwarz for doubly indexed sums over `Fin dA × Fin n`. -/
theorem btf_finSum2_cauchy_schwarz {S : Type} [LinearOrderedCommRing S] {dA n : Nat}
    (f g : Fin dA → Fin n → S) :
    le (finSum (fun a => finSum (fun i => f a i * g a i)) *
        finSum (fun a => finSum (fun i => f a i * g a i)))
      (finSum (fun a => finSum (fun i => f a i * f a i)) *
        finSum (fun a => finSum (fun i => g a i * g a i))) := by
  have h := finSum_cauchy_schwarz (fun j : Fin (dA * n) => f (splitIdx j).1 (splitIdx j).2)
    (fun j : Fin (dA * n) => g (splitIdx j).1 (splitIdx j).2)
  simp only [finSum_prod_encodePair (R := S) (dS := dA) (dC := n), splitIdx_encodePair] at h
  exact h

/-- **Bounded-error phase-kickback bound for 1-way entanglement-assisted quantum `IP_2`.**
    Let `P` be any 1-way protocol with `q` transmitted qubits and arbitrary prior entanglement
    that outputs `IP_2(x, y)` with error at most `ε` on every input pair, `2 ε ≤ 1`. Bob's kickback
    operators `W(y) = VB(y)^T Z_acc VB(y)`, combined with Walsh signs into
    `D(z) = ∑_y (-1)^{IP_2(z, y)} W(y)`, satisfy `∑_z D(z)^T D(z) = 4^N I`
    (`btf_oneway_walshDecoder_completeness`, via `btf_ip2_walsh_orthogonality`) and recover `z`
    from Bob's state with weight at least `4^N (1 - 2 ε)^2` (Cauchy–Schwarz against
    `btf_oneway_walshDecoder_expectation`). The no-signaling identity
    `btf_oneway_quantum_ip2_nosignaling` then feeds
    `btf_quantum_entanglement_assisted_channel_capacity_le_dM_sq`, giving
    `(1 - 2 ε)^2 2^N ≤ 2^(2 q)`. -/
theorem btf_oneway_quantum_ip2_bounded_error_qubit_bound
    {S : Type} [LinearOrderedCommRing S] {N q dA dB : Nat}
    (P : BtfOneWayQuantumIP2Protocol N q dA dB S) (ε : S)
    (hε : le (natCast 2 * ε) 1)
    (hCorr : ∀ x y : Fin N → Bool,
      (btf_ip2 x y = true → le (1 - ε) (P.acceptProb x y)) ∧
      (btf_ip2 x y = false → le (P.acceptProb x y) ε)) :
    le ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N))
      (natCast (2 ^ (2 * q))) := by
  have hδ : le 0 (1 - natCast 2 * ε) := le_iff_sub_nonneg_bp.mp hε
  have hPowPos : (0 : S) < natCast (2 ^ N) := natCast_pos_bp (Nat.pow_pos (by decide))
  have hcPos : (0 : S) < natCast (2 ^ N) * natCast (2 ^ N) := mul_pos hPowPos hPowPos
  -- Each Walsh term contributes at least `1 - 2 ε`.
  have hTerm : ∀ (z : Fin N → Bool) (idx : Fin (2 ^ N)),
      le (1 - natCast 2 * ε)
        ((if btf_ip2 z (basisBits idx) then (-1 : S) else 1) *
          (1 - natCast 2 * P.acceptProb z (basisBits idx))) := by
    intro z idx
    cases h : btf_ip2 z (basisBits idx)
    · have hA := (hCorr z (basisBits idx)).2 h
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [le_iff_sub_nonneg_bp] at hA ⊢
      rw [show (1 : S) * (1 - natCast 2 * P.acceptProb z (basisBits idx)) - (1 - natCast 2 * ε) =
        natCast 2 * (ε - P.acceptProb z (basisBits idx)) by poly_ring_r]
      exact mul_nonneg (natCast_nonneg_bp 2) hA
    · have hA := (hCorr z (basisBits idx)).1 h
      simp only [↓reduceIte]
      rw [le_iff_sub_nonneg_bp] at hA ⊢
      rw [show (-1 : S) * (1 - natCast 2 * P.acceptProb z (basisBits idx)) - (1 - natCast 2 * ε) =
        natCast 2 * (P.acceptProb z (basisBits idx) - (1 - ε)) by
          rw [natCast_two_eq_one_add_one]; poly_ring_r]
      exact mul_nonneg (natCast_nonneg_bp 2) hA
  -- Per-`z` lower bound on the decoded weight.
  have hLower : ∀ z : Fin N → Bool,
      le ((natCast (2 ^ N) * natCast (2 ^ N)) * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε)))
        (finSum (fun a : Fin dA =>
          btf_vecNormSq (btf_matVec (P.walshDecoder z) (P.bobBranch z a)))) := by
    intro z
    let G : S := finSum (fun a : Fin dA =>
      btf_vecInner (P.bobBranch z a) (btf_matVec (P.walshDecoder z) (P.bobBranch z a)))
    have hG : le (natCast (2 ^ N) * (1 - natCast 2 * ε)) G := by
      have h1 := finSum_le_bp (hTerm z)
      rw [finSum_const] at h1
      change le _ (finSum _)
      rw [btf_oneway_walshDecoder_expectation]
      exact h1
    have hG0 : le 0 (natCast (2 ^ N) * (1 - natCast 2 * ε)) :=
      mul_nonneg (natCast_nonneg_bp _) hδ
    have hSq : le ((natCast (2 ^ N) * (1 - natCast 2 * ε)) * (natCast (2 ^ N) * (1 - natCast 2 * ε)))
        (G * G) :=
      le_trans (mul_le_mul_of_nonneg_left_bp hG0 hG)
        (mul_le_mul_of_nonneg_right_bp hG (le_trans hG0 hG))
    have hCS := btf_finSum2_cauchy_schwarz (fun a i => P.bobBranch z a i)
      (fun a i => btf_matVec (P.walshDecoder z) (P.bobBranch z a) i)
    have hNorm := btf_oneway_quantum_ip2_branch_norm P z
    unfold btf_vecNormSq btf_vecInner at hNorm
    rw [hNorm, one_mul] at hCS
    have hEq : (natCast (2 ^ N) * natCast (2 ^ N)) * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε)) =
        (natCast (2 ^ N) * (1 - natCast 2 * ε)) * (natCast (2 ^ N) * (1 - natCast 2 * ε)) := by
      poly_ring_r
    rw [hEq]
    exact le_trans hSq hCS
  -- Feed the decoders into the entanglement-assisted capacity bound.
  have hCap := btf_quantum_entanglement_assisted_channel_capacity_le_dM_sq
    (fun (zi : Fin (2 ^ N)) (a : Fin dA) => P.bobBranch (basisBits zi) a)
    (fun (zi : Fin (2 ^ N)) (r : Fin ((2 ^ q) * dB)) (i : Fin ((2 ^ q) * dB)) =>
      P.walshDecoder (basisBits zi) r i)
    P.bobMarginal
    (fun zi b1 b2 => btf_oneway_quantum_ip2_nosignaling P (basisBits zi) b1 b2)
    (natCast (2 ^ N) * natCast (2 ^ N))
    (fun i j => btf_oneway_walshDecoder_completeness P i j)
  rw [btf_oneway_quantum_ip2_bobMarginal_trace, mul_one] at hCap
  have hLHS : finSum (fun zi : Fin (2 ^ N) => finSum (fun r : Fin ((2 ^ q) * dB) =>
      finSum (fun a : Fin dA =>
        btf_vecInner (fun i => P.walshDecoder (basisBits zi) r i) (P.bobBranch (basisBits zi) a) *
        btf_vecInner (fun i => P.walshDecoder (basisBits zi) r i) (P.bobBranch (basisBits zi) a)))) =
      finSum (fun zi : Fin (2 ^ N) => finSum (fun a : Fin dA =>
        btf_vecNormSq (btf_matVec (P.walshDecoder (basisBits zi)) (P.bobBranch (basisBits zi) a)))) :=
    finSum_congr (fun zi => finSum_comm _)
  rw [hLHS] at hCap
  have hSum := finSum_le_bp (fun zi : Fin (2 ^ N) => hLower (basisBits zi))
  rw [finSum_const] at hSum
  have hTot := le_trans hSum hCap
  have hQ : (natCast (2 ^ q) : S) * natCast (2 ^ q) = natCast (2 ^ (2 * q)) := by
    rw [← natCast_mul, ← Nat.pow_add, show q + q = 2 * q by omega]
  rw [hQ] at hTot
  refine le_of_mul_le_mul_pos_left_bp hcPos ?_
  have hRe : natCast (2 ^ N) *
        ((natCast (2 ^ N) * natCast (2 ^ N)) * ((1 - natCast 2 * ε) * (1 - natCast 2 * ε))) =
      (natCast (2 ^ N) * natCast (2 ^ N)) *
        ((1 - natCast 2 * ε) * (1 - natCast 2 * ε) * natCast (2 ^ N)) := by poly_ring_r
  rw [← hRe]
  exact hTot

/-- **Exact 1-way entanglement-assisted quantum `IP_2` needs `N / 2` qubits
    (Cleve–van Dam–Nielsen–Tapp).** If a 1-way protocol `P` with `q` transmitted qubits and
    arbitrary prior entanglement outputs `IP_2(x, y)` with certainty on every input pair, then
    `2^N ≤ 2^(2 q)` and `N ≤ 2 q`. This is the `ε = 0` case of
    `btf_oneway_quantum_ip2_bounded_error_qubit_bound`. -/
theorem btf_oneway_quantum_ip2_requires_half_N_qubits
    {S : Type} [LinearOrderedCommRing S] {N q dA dB : Nat}
    (P : BtfOneWayQuantumIP2Protocol N q dA dB S)
    (hExact : ∀ x y : Fin N → Bool, P.acceptProb x y = if btf_ip2 x y then 1 else 0) :
    2 ^ N ≤ 2 ^ (2 * q) ∧ N ≤ 2 * q := by
  have hB := btf_oneway_quantum_ip2_bounded_error_qubit_bound P 0
    (by rw [mul_zero]; exact Or.inl zero_lt_one)
    (fun x y => ⟨fun h => by rw [hExact x y, h, sub_zero]; exact le_refl _,
      fun h => by rw [hExact x y, h]; exact le_refl _⟩)
  rw [mul_zero, sub_zero, one_mul, one_mul] at hB
  have hPow : 2 ^ N ≤ 2 ^ (2 * q) := by
    rcases Nat.lt_or_ge (2 ^ (2 * q)) (2 ^ N) with hgt | hle
    · exfalso
      have hlt : (natCast (2 ^ (2 * q)) : S) < natCast (2 ^ N) := natCast_lt_natCast_bp hgt
      exact lt_irrefl _ (lt_of_le_of_lt hB hlt)
    · exact hle
  exact ⟨hPow, btf_le_of_pow2_le hPow⟩

end BtfOneWayQuantumIP2Bounds

section BtfPRBoxAndVanDamFirewallSynthesis

open CommRingOps

/-- **Nonlocality firewall synthesis for `IP_2` (`btf_vandam_prbox_1bit_ip2_collapse`).**
    For `N ≥ 7`:
    1. Every single `PR-box` satisfies exact marginal no-signaling (`btf_prbox_exact_nosignaling`)
       while achieving `CHSH = 4` (`2 * CHSH = 8`, above Tsirelson's `2√2`).
    2. `N` shared `PR-boxes` and one classical bit compute `IP_2(x, y)` with certainty on every
       valid outcome tuple (`btf_vandam_prbox_1bit_ip2_exact`).
    3. Every exact classical 1-way protocol for `IP_2` sends at least `7` bits
       (`btf_ip2_classical_1way_needs_N_bits`).
    4. Every exact 1-way entanglement-assisted quantum protocol for `IP_2`, over any ordered scalar
       ring and with prior entanglement of any dimension, sends at least `4` qubits
       (`btf_oneway_quantum_ip2_requires_half_N_qubits`). -/
theorem btf_vandam_prbox_1bit_ip2_collapse {N : Nat} (hN7 : 7 ≤ N) :
    (∀ x y1 y2 a : Bool,
      btf_prBoxProb2 a false x y1 + btf_prBoxProb2 a true x y1 = 1 ∧
      btf_prBoxProb2 a false x y1 + btf_prBoxProb2 a true x y1 =
        btf_prBoxProb2 a false x y2 + btf_prBoxProb2 a true x y2) ∧
    (btf_prBoxCorr2 false false + btf_prBoxCorr2 false true +
      btf_prBoxCorr2 true false - btf_prBoxCorr2 true true = 8) ∧
    (∀ x y a b : Fin N → Bool, btf_prBoxValid x y a b →
      btf_vanDamBobDecode (btf_vanDamAliceMsg a) b = btf_ip2 x y) ∧
    (∀ (c : Nat) (msg : (Fin N → Bool) → Fin (2 ^ c)) (dec : Fin (2 ^ c) → (Fin N → Bool) → Bool),
      (∀ x y : Fin N → Bool, dec (msg x) y = btf_ip2 x y) → 7 ≤ c) ∧
    (∀ (S : Type) [LinearOrderedCommRing S] (q dA dB : Nat)
      (P : BtfOneWayQuantumIP2Protocol N q dA dB S),
      (∀ x y : Fin N → Bool, P.acceptProb x y = if btf_ip2 x y then 1 else 0) → 4 ≤ q) := by
  refine ⟨btf_prbox_exact_nosignaling.2.1,
    btf_prbox_exact_nosignaling.2.2.2.1,
    fun x y a b hV => btf_vandam_prbox_1bit_ip2_exact x y a b hV,
    fun c msg dec hC => Nat.le_trans hN7 (btf_ip2_classical_1way_needs_N_bits msg dec hC).2,
    fun S _ q dA dB P hP => ?_⟩
  have hQ := (btf_oneway_quantum_ip2_requires_half_N_qubits P hP).2
  omega

end BtfPRBoxAndVanDamFirewallSynthesis

end PvPCore
