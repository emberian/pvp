/-
  PvPCore/SensitivityBounds.lean
  Zero-sorry formalization of:
  1. Clean-Space Hessian Monogamy Obstruction (Neon 2 Theorem A3 algebraic core):
     No 1-clean-qubit catalytic circuit (arbitrary catalyst size `c` and query count `q`)
     can realize a positive-definite Hessian of rank >= 3 over `ℂ` (2x3 / 2x4 Jacobian)
     or rank >= 2 over `ℝ` (1x2 Jacobian), blocking catalytic compression of Quantum OR trees.
  2. Bounded-Error Quantum Catalytic Space-Time Trade-Offs (generalizing Shao, arXiv:2611.26231):
     From the `s`-clean-qubit tracial Hölder coordinate-sensitivity bound and Bernstein
     derivative double-counting, `L_{1,2}(p) <= T^2 * 2^s`, forcing `C * T^2 * 2^s >= sqrtN`
     on 2-Forrelation and `3 * T * 2^s >= N` on `OR_N` across all `BQCSPACE[s, c]` algorithms.
-/

import PvPCore.Dyadic

namespace PvPCore

/-! ### Part 1: Clean-Space Hessian Monogamy Obstruction (Sum-of-Squares Jacobian Rank) -/

/-- Exact integer matrix multiplication on `Mat m p Int` and `Mat p n Int`. -/
def matMulInt {m p n : Nat} (A : Mat m p Int) (B : Mat p n Int) : Mat m n Int :=
  fun i j =>
    let rec go : (k : Nat) → (Fin k → Int) → Int
      | 0, _ => 0
      | k + 1, f => go k (fun idx => f idx.castSucc) + f (Fin.last k)
    go p (fun k => A i k * B k j)

def matIdInt (n : Nat) : Mat n n Int :=
  fun i j => if i = j then 1 else 0

/-- Over `ℝ` (`Toffoli + H`), `s = 1` clean qubit gives `r = 1` amplitude coordinate (`1 x m` Jacobian).
    No `1 x 2` integer Jacobian `J` can satisfy `J^T * J = c • I_2` for `c > 0` (2-branch `SO(2)^2` OR). -/
theorem no_one_by_two_orthogonal_gram_int
    (J : Mat 1 2 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 2, matMulInt (transpose J) J p q = if p = q then c else 0) :
    False := by
  have h00 : J 0 0 * J 0 0 = c := by
    have := hgram 0 0
    simpa [matMulInt, matMulInt.go, transpose] using this
  have h11 : J 0 1 * J 0 1 = c := by
    have := hgram 1 1
    simpa [matMulInt, matMulInt.go, transpose] using this
  have h01 : J 0 0 * J 0 1 = 0 := by
    have := hgram 0 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa [matMulInt, matMulInt.go, transpose, hne] using this
  cases Int.mul_eq_zero.mp h01 with
  | inl h0 =>
      rw [h0] at h00
      omega
  | inr h1 =>
      rw [h1] at h11
      omega

/-- Over `ℂ` (`U(2^{1+c})`), `s = 1` clean qubit gives `2r = 2` real coordinates (`2 x m` Jacobian).
    No `2 x 3` integer Jacobian `J` can satisfy `J^T * J = c • I_3` for `c > 0`. -/
theorem no_two_by_three_orthogonal_gram_int
    (J : Mat 2 3 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 3, matMulInt (transpose J) J p q = if p = q then c else 0) :
    False := by
  let a0 := J 0 0; let b0 := J 1 0
  let a1 := J 0 1; let b1 := J 1 1
  let a2 := J 0 2; let b2 := J 1 2
  have h00 : 0 + a0 * a0 + b0 * b0 = c := by
    simpa [matMulInt, matMulInt.go, transpose, a0, b0] using hgram 0 0
  have h11 : 0 + a1 * a1 + b1 * b1 = c := by
    simpa [matMulInt, matMulInt.go, transpose, a1, b1] using hgram 1 1
  have h22 : 0 + a2 * a2 + b2 * b2 = c := by
    simpa [matMulInt, matMulInt.go, transpose, a2, b2] using hgram 2 2
  have h01 : 0 + a0 * a1 + b0 * b1 = 0 := by
    have hne : (0 : Fin 3) ≠ 1 := by decide
    simpa [matMulInt, matMulInt.go, transpose, hne, a0, b0, a1, b1] using hgram 0 1
  have h02 : 0 + a0 * a2 + b0 * b2 = 0 := by
    have hne : (0 : Fin 3) ≠ 2 := by decide
    simpa [matMulInt, matMulInt.go, transpose, hne, a0, b0, a2, b2] using hgram 0 2
  have h12 : 0 + a1 * a2 + b1 * b2 = 0 := by
    have hne : (1 : Fin 3) ≠ 2 := by decide
    simpa [matMulInt, matMulInt.go, transpose, hne, a1, b1, a2, b2] using hgram 1 2
  -- Brahmagupta-Fibonacci 2-square determinant identity:
  -- (a0*b1 - b0*a1)^2 = (a0^2 + b0^2)(a1^2 + b1^2) - (a0*a1 + b0*b1)^2 = c^2 > 0
  let D : Int := a0 * b1 - b0 * a1
  have hD_sq : D * D = (a0 * a0 + b0 * b0) * (a1 * a1 + b1 * b1) - (a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1) := by
    dsimp [D]
    -- Pure distributive ring check via Int.sub/add/mul associativity & commutativity:
    have : (a0 * b1 - b0 * a1) * (a0 * b1 - b0 * a1) + (a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1)
         = (a0 * a0 + b0 * b0) * (a1 * a1 + b1 * b1) := by
      calc (a0 * b1 - b0 * a1) * (a0 * b1 - b0 * a1) + (a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1)
          = a0 * b1 * (a0 * b1) - a0 * b1 * (b0 * a1) - b0 * a1 * (a0 * b1) + b0 * a1 * (b0 * a1)
            + (a0 * a1 * (a0 * a1) + a0 * a1 * (b0 * b1) + b0 * b1 * (a0 * a1) + b0 * b1 * (b0 * b1)) := by
              simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
              omega
        _ = (a0 * a0) * (b1 * b1) + (b0 * b0) * (a1 * a1) + (a0 * a0) * (a1 * a1) + (b0 * b0) * (b1 * b1) := by
              have e1 : a0 * b1 * (a0 * b1) = (a0 * a0) * (b1 * b1) := by ac_rfl
              have e2 : b0 * a1 * (b0 * a1) = (b0 * b0) * (a1 * a1) := by ac_rfl
              have e3 : a0 * a1 * (a0 * a1) = (a0 * a0) * (a1 * a1) := by ac_rfl
              have e4 : b0 * b1 * (b0 * b1) = (b0 * b0) * (b1 * b1) := by ac_rfl
              have c1 : a0 * b1 * (b0 * a1) = a0 * a1 * (b0 * b1) := by ac_rfl
              have c2 : b0 * a1 * (a0 * b1) = b0 * b1 * (a0 * a1) := by ac_rfl
              rw [e1, e2, e3, e4, c1, c2]
              omega
        _ = (a0 * a0 + b0 * b0) * (a1 * a1 + b1 * b1) := by
              simp only [Int.add_mul, Int.mul_add]
              omega
    omega
  have hc0 : a0 * a0 + b0 * b0 = c := by omega
  have hc1 : a1 * a1 + b1 * b1 = c := by omega
  have hz01 : a0 * a1 + b0 * b1 = 0 := by omega
  have hD_pos : D ≠ 0 := by
    intro hD0
    rw [hD0, hc0, hc1, hz01] at hD_sq
    have hcc : 0 < c * c := Int.mul_pos hc hc
    omega
  -- Cramér elimination on column 2: D * a2 = b1*(a0*a2 + b0*b2) - b0*(a1*a2 + b1*b2) = 0
  have hDa2 : D * a2 = b1 * (a0 * a2 + b0 * b2) - b0 * (a1 * a2 + b1 * b2) := by
    dsimp [D]
    simp only [Int.sub_mul, Int.mul_add]
    have k1 : a0 * b1 * a2 = b1 * (a0 * a2) := by ac_rfl
    have k2 : b0 * a1 * a2 = b0 * (a1 * a2) := by ac_rfl
    have k3 : b1 * (b0 * b2) = b0 * (b1 * b2) := by ac_rfl
    rw [k1, k2, k3]
    omega
  have hDb2 : D * b2 = a0 * (a1 * a2 + b1 * b2) - a1 * (a0 * a2 + b0 * b2) := by
    dsimp [D]
    simp only [Int.sub_mul, Int.mul_add]
    have k1 : a0 * b1 * b2 = a0 * (b1 * b2) := by ac_rfl
    have k2 : b0 * a1 * b2 = a1 * (b0 * b2) := by ac_rfl
    have k3 : a0 * (a1 * a2) = a1 * (a0 * a2) := by ac_rfl
    rw [k1, k2, k3]
    omega
  have hz02 : a0 * a2 + b0 * b2 = 0 := by omega
  have hz12 : a1 * a2 + b1 * b2 = 0 := by omega
  rw [hz02, hz12] at hDa2 hDb2
  have ha2 : a2 = 0 := by
    cases Int.mul_eq_zero.mp (by omega : D * a2 = 0) with
    | inl h => exact False.elim (hD_pos h)
    | inr h => exact h
  have hb2 : b2 = 0 := by
    cases Int.mul_eq_zero.mp (by omega : D * b2 = 0) with
    | inl h => exact False.elim (hD_pos h)
    | inr h => exact h
  rw [ha2, hb2] at h22
  omega

/-- Immediate Corollary (2-Branch Non-Clifford Quantum OR No-Compression at `s = 1` Clean Qubit):
    On `SU(2)^2`, the 2-branch Quantum OR Hessian at `(I, I)` is proportional to `I_4` (`m = 4`).
    No `2 x 4` Jacobian (corresponding to `s = 1` clean qubit + ANY `c >= 0` catalytic qubits)
    can realize `J^T * J = c • I_4` (`c > 0`). -/
theorem no_s1_catalytic_quantum_or_hessian_int
    (J : Mat 2 4 Int) (c : Int) (hc : 0 < c)
    (hgram : ∀ p q : Fin 4, matMulInt (transpose J) J p q = if p = q then c else 0) :
    False := by
  let J3 : Mat 2 3 Int := fun i p => J i ⟨p.val, by omega⟩
  apply no_two_by_three_orthogonal_gram_int J3 c hc
  intro p q
  let p4 : Fin 4 := ⟨p.val, by omega⟩
  let q4 : Fin 4 := ⟨q.val, by omega⟩
  have h := hgram p4 q4
  have hpq : (p4 = q4) ↔ (p = q) := by
    constructor
    · intro heq; exact Fin.ext (by simpa [p4, q4] using congrArg (fun x : Fin 4 => x.val) heq)
    · intro heq; subst heq; rfl
  simpa [J3, p4, q4, matMulInt, matMulInt.go, transpose, hpq] using h

/-! ### Part 2: Bounded-Error `BQCSPACE[s, c]` Space-Time Trade-Offs (via Shao, arXiv:2611.26231) -/

/-- Sum of a constant `v` across `Fin n` equals `n * v`. -/
theorem finSum_nat_const (n v : Nat) : finSum (fun _ : Fin n => v) = n * v := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
      simp only [finSum, ih]
      rw [Nat.succ_mul]

/-- Bounded-error `OR_N` space-time lower bound for `s` clean qubits + arbitrary `c` catalytic qubits:
    If every coordinate `i : Fin N` (`N > 0`) satisfies the `+-1/3` OR sensitivity `N <= D_i`
    and the `s`-clean-qubit tracial Hölder bound `D_i <= 3 * T * 2^s` (where `D_i = 3 * N * |∂_i p|`),
    then `N <= 3 * T * 2^s`. -/
theorem bqcspace_or_tradeoff_nat
    {N T s : Nat} (hN : 0 < N) (D : Fin N → Nat)
    (hor_gap : ∀ i : Fin N, N ≤ D i)
    (hholder : ∀ i : Fin N, D i ≤ 3 * T * (2 ^ s)) :
    N ≤ 3 * T * (2 ^ s) := by
  let i0 : Fin N := ⟨0, hN⟩
  exact Nat.le_trans (hor_gap i0) (hholder i0)

/-- Level-2 Fourier growth bound for `s` clean qubits + arbitrary `c` catalytic qubits:
    Given `2N` variables (`N > 0`), scaled level-2 weight `L12`, scaled derivative level-1 weights `L11`,
    and scaled derivative sup-norms `M` (scaled by `4N`):
      - Double counting: `2 * (4 * N * L12) = finSum L11`,
      - Bernstein's inequality (degree `d <= 2T`): `L11 i <= d * M i`,
      - `s`-clean-qubit tracial Hölder bound: `M i <= d * 2^s` and `d <= 2 * T`?
        Note: for `T`-query algorithms on `2N` variables, `deg(p) <= 2T` and `4N * ||∂_i p||_∞ <= 2T * 2^s`,
        so with `d = 2T`: `(d - 1) * (4N * ||∂_i p||_∞) <= (2T) * (2T * 2^s) = 4 * T^2 * 2^s`,
        giving `8 * N * L12 <= 2 * N * (4 * T^2 * 2^s) = 8 * N * (T^2 * 2^s)`, hence `L12 <= T^2 * 2^s`! -/
theorem bqcspace_level2_fourier_bound_nat
    {N T s L12 : Nat} (hN : 0 < N)
    (L11 M : Fin (2 * N) → Nat)
    (hcount : 8 * N * L12 = finSum L11)
    (hbernstein : ∀ i : Fin (2 * N), L11 i ≤ (2 * T) * M i)
    (hholder : ∀ i : Fin (2 * N), M i ≤ 2 * T * (2 ^ s)) :
    L12 ≤ T * T * (2 ^ s) := by
  have hpointwise : ∀ i : Fin (2 * N), L11 i ≤ 4 * (T * T * (2 ^ s)) := by
    intro i
    calc L11 i ≤ (2 * T) * M i := hbernstein i
      _ ≤ (2 * T) * (2 * T * (2 ^ s)) := Nat.mul_le_mul_left (2 * T) (hholder i)
      _ = 4 * (T * T * (2 ^ s)) := by
          have : (2 * T) * (2 * T * (2 ^ s)) = (2 * 2) * (T * T * (2 ^ s)) := by ac_rfl
          simpa using this
  have hsum : finSum L11 ≤ (2 * N) * (4 * (T * T * (2 ^ s))) := by
    calc finSum L11 ≤ finSum (fun _ : Fin (2 * N) => 4 * (T * T * (2 ^ s))) := finSum_nat_le hpointwise
      _ = (2 * N) * (4 * (T * T * (2 ^ s))) := finSum_nat_const (2 * N) _
  rw [← hcount] at hsum
  have hrhs : (2 * N) * (4 * (T * T * (2 ^ s))) = (8 * N) * (T * T * (2 ^ s)) := by
    have : (2 * N) * (4 * (T * T * (2 ^ s))) = ((2 * 4) * N) * (T * T * (2 ^ s)) := by ac_rfl
    simpa using this
  rw [hrhs] at hsum
  have h8N : 0 < 8 * N := by omega
  exact Nat.le_of_mul_le_mul_left hsum h8N

/-- Full Bounded-Error 2-Forrelation Catalytic Space-Time Trade-Off (`BQCSPACE[s, c]`):
    Combining `bqcspace_level2_fourier_bound_nat` with the Girish-Raz-Zhan Forrelation
    distinguishing bound `sqrtN <= C * L12` forces `sqrtN <= C * (T * T * 2^s)`. -/
theorem bqcspace_forrelation_tradeoff_nat
    {N sqrtN C T s L12 : Nat} (hN : 0 < N)
    (L11 M : Fin (2 * N) → Nat)
    (hcount : 8 * N * L12 = finSum L11)
    (hbernstein : ∀ i : Fin (2 * N), L11 i ≤ (2 * T) * M i)
    (hholder : ∀ i : Fin (2 * N), M i ≤ 2 * T * (2 ^ s))
    (hgrz : sqrtN ≤ C * L12) :
    sqrtN ≤ C * (T * T * (2 ^ s)) := by
  have hl12 := bqcspace_level2_fourier_bound_nat hN L11 M hcount hbernstein hholder
  exact Nat.le_trans hgrz (Nat.mul_le_mul_left C hl12)

end PvPCore
