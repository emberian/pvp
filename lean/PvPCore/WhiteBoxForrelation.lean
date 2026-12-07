/-
  PvPCore/WhiteBoxForrelation.lean
  Universal `PromiseBQP`-Completeness of Explicit White-Box Forrelation (`k`-Fold & Folded
  Cubic `2`-Forrelation) and `Gap-CubicPhase` over `{H, X, Z, CNOT, Toffoli}` (`Classical.choice`-Free).

  Main machine-checked theorems:
  1. **Bit-Reversal & `Syntax ↔ CubicPhase` Bridge**:
     - `decodeBits_eq_rev_basisBits`, `bitVecDot_revBits`,
       `evalCircuitMat_hadamardAll_eq_hadamardCubeQ`, `hadamardCubeQ_sq`.
  2. **Part 1 — Universal Echo Reduction (Marginal Born Readout → Single `⟨0^n|E|0^n⟩` Entry)**:
     - `two_mul_bornAcceptProb_eq_one_sub_echo` & `two_mul_bornAcceptWire_eq_one_sub_echo`:
       `2 * bornAcceptProb c q = 1 - evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)`.
     - `pathGapMat_echoCircuit_eq_scaled_mass` & `promiseBQP_iff_echo_amplitude_gap`:
       `bornAcceptProb ≥ 2/3 ↔ echo ≤ -1/3` and `bornAcceptProb ≤ 1/3 ↔ echo ≥ 1/3`.
  3. **Part 2 — Universal `{H, X, Z, CNOT, Toffoli}` → Degree-`≤ 3` `Gap-CubicPhase` Compiler**:
     - `evalHDiagCircuitMat_rewrite`: exact multi-qubit `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ}`
       compilation over `DyadicQ`.
     - `circuit_reduces_to_cubic_phase_sum`, `echo_reduces_to_cubic_phase_sum`, and
       `promiseBQP_iff_cubic_phase_gap`: every `CircuitCode n` compiles to an explicit
       `CubicHypergraph` of `≤ 2 * c.length + n` variables (and `echoCircuit` to a pure
       `halfQ`-scaled cubic sum with zero `√2` factor and exact `2/3` promise gap).
  4. **Part 3 — Aaronson–Ambainis `PromiseBQP`-Completeness of Explicit `k`-Fold White-Box Forrelation**:
     - `kForrMat_append_const0` (monoid composition law) and `kForrMat_cz_triple`
       (the 2-qubit `(H^{⊗2} CZ)^3 H^{⊗2} = SWAP · H^{⊗2}` Hadamard-isolation gadget on `m` wires).
     - `circuit_reduces_to_whitebox_kforrelation`, `echo_reduces_to_whitebox_kforrelation`,
       `promiseBQP_iff_kforrelation_gap`, and `kforrelation_in_circuitCode`: exact scale-`1`
       reduction `kForrAmplitude (compileEchoToKForr c q) = 1 - 2 * bornAcceptProb c q`
       using explicit degree-`≤ 3` `Junta3Gate` functions on `n + 1` bits, plus converse inclusion.
  5. **Part 4 — Self-Dual Bent Parity-Flip, Suffix-XOR `2`-Forrelation Folding & Contragredient Invariance**:
     - `selfDualBent_hadamard_eigenstate` & `kForr_bent_parity_flip`: exact `k ↦ k + 1` parity
       flip on `2r` bits via the self-dual quadratic bent eigenstate of `H^{⊗2r}`.
     - `kForr_even_folds_to_2forrelation`, `circuit_reduces_to_whitebox_2forrelation`,
       `echo_reduces_to_whitebox_2forrelation`: exact suffix-XOR linear bijection folding any
       `2K`-fold Forrelation (and any `CircuitCode n`) into a single cubic `2`-Forrelation pair
       `(F_even, G_odd)` on `M = K * m` bits with exact depth-folding scale `(1/√2)^{(K-1)m}`.
     - `forrelation_contragredient_invariance`: exact invariance of `2`-Forrelation under
       contragredient `GL(M, F_2)` masks `(A, A^{-T})` and affine phase shifts.
-/

import PvPCore.Syntax
import PvPCore.CubicPhase
import PvPCore.QuantumMCSP
import PvPCore.MetaCAPP

namespace PvPCore

open CommRingOps LinearOrderedCommRing

/-! ### Section 1: Bit-Reversal & Exact `Syntax ↔ CubicPhase` Matrix Bridge -/

/-- Bit-reversal involution on `Fin n → Bool`, bridging big-endian `Syntax.basisBits`
    and little-endian `CubicPhase.decodeBits`. -/
def revBits {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun q => x q.rev

theorem revBits_involutive {n : Nat} (x : Fin n → Bool) : revBits (revBits x) = x := by
  funext q
  simp only [revBits, Fin.rev_rev]

theorem revBits_zero {n : Nat} : revBits (fun _ : Fin n => false) = (fun _ => false) := rfl

private theorem fin_rev_last (n : Nat) : (Fin.last n).rev = (0 : Fin (n + 1)) := by
  ext; simp [Fin.rev, Fin.last]

private theorem fin_rev_castSucc {n : Nat} (j : Fin n) :
    j.castSucc.rev = j.rev.succ := by
  ext; simp [Fin.rev, Fin.castSucc, Fin.succ]; omega

/-- Exact alignment between little-endian `CubicPhase.decodeBits` and bit-reversed big-endian
    `Syntax.basisBits`. -/
theorem decodeBits_eq_rev_basisBits :
    {n : Nat} → (idx : Fin (2 ^ n)) → decodeBits idx = revBits (basisBits idx)
  | 0, _ => funext (fun q => q.elim0)
  | n + 1, idx => by
      by_cases hlt : idx.val < 2 ^ n
      · rw [decodeBits_succ_lt idx hlt]
        have hbb : basisBits idx = Fin.cases false (basisBits ⟨idx.val, hlt⟩) := by
          conv => lhs; unfold basisBits
          simp [hlt]
        rw [hbb]
        funext q
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [bsnoc_last]; unfold revBits; rw [fin_rev_last]; rfl
        · rw [bsnoc_castSucc]; unfold revBits; rw [fin_rev_castSucc]
          exact congrFun (decodeBits_eq_rev_basisBits ⟨idx.val, hlt⟩) j
      · rw [decodeBits_succ_ge idx hlt]
        have hsub_lt : idx.val - 2 ^ n < 2 ^ n := by
          have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
          have := idx.isLt; omega
        have hbb : basisBits idx = Fin.cases true (basisBits ⟨idx.val - 2 ^ n, hsub_lt⟩) := by
          conv => lhs; unfold basisBits
          simp [hlt]
        rw [hbb]
        funext q
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [bsnoc_last]; unfold revBits; rw [fin_rev_last]; rfl
        · rw [bsnoc_castSucc]; unfold revBits; rw [fin_rev_castSucc]
          exact congrFun (decodeBits_eq_rev_basisBits ⟨idx.val - 2 ^ n, hsub_lt⟩) j

theorem basisBits_eq_rev_decodeBits {n : Nat} (idx : Fin (2 ^ n)) :
    basisBits idx = revBits (decodeBits idx) := by
  rw [decodeBits_eq_rev_basisBits, revBits_involutive]

private theorem finXor_succ_front {n : Nat} (f : Fin (n + 1) → Bool) :
    finXor f = xor (f 0) (finXor (fun j : Fin n => f j.succ)) := by
  induction n with
  | zero =>
      simp only [finXor]
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0]; cases f 0 <;> rfl
  | succ n ih =>
      conv => lhs; unfold finXor
      rw [ih (fun i : Fin (n + 1) => f i.castSucc)]
      conv => rhs; rhs; unfold finXor
      have h0 : f (0 : Fin (n + 1)).castSucc = f 0 := rfl
      have hlast : f (Fin.last (n + 1)) = f (Fin.last n).succ := rfl
      have hmid : (fun j : Fin n => f j.succ.castSucc) = (fun j : Fin n => f j.castSucc.succ) := by
        funext j; rfl
      dsimp only
      rw [h0, hlast, hmid]
      cases f 0 <;> cases finXor (fun j : Fin n => f j.castSucc.succ) <;> cases f (Fin.last n).succ <;> rfl

theorem finXor_rev : {n : Nat} → (f : Fin n → Bool) → finXor (fun i => f i.rev) = finXor f
  | 0, _ => rfl
  | n + 1, f => by
      conv => lhs; unfold finXor
      dsimp only
      rw [fin_rev_last, finXor_succ_front f]
      have hsub : (fun i : Fin n => f i.castSucc.rev) = (fun i : Fin n => (fun j : Fin n => f j.succ) i.rev) := by
        funext i; rw [fin_rev_castSucc]
      rw [hsub, finXor_rev (fun j : Fin n => f j.succ)]
      cases f 0 <;> cases finXor (fun j : Fin n => f j.succ) <;> rfl

/-- Bit-reversal is an exact isometry of the `F_2` inner product `bitVecDot`. -/
theorem bitVecDot_revBits {n : Nat} (x y : Fin n → Bool) :
    bitVecDot (revBits x) (revBits y) = bitVecDot x y := by
  unfold bitVecDot revBits
  exact finXor_rev (fun i => x i && y i)

/-- `CubicPhase.walshMat n` equals `(-1)^{basisBits i · basisBits j}` in big-endian `Syntax` order. -/
theorem walshMat_eq_basisBits {R : Type} [CommRingOps R] (n : Nat) (i j : Fin (2 ^ n)) :
    (walshMat n i j : R) = phaseR (bitVecDot (basisBits i) (basisBits j)) := by
  unfold walshMat
  rw [decodeBits_eq_rev_basisBits, decodeBits_eq_rev_basisBits, bitVecDot_revBits]

theorem hadamardCubeQ_entry (n : Nat) (i j : Fin (2 ^ n)) :
    hadamardCubeQ n i j = npow invSqrt2Q n * phaseR (bitVecDot (basisBits i) (basisBits j)) := by
  unfold hadamardCubeQ matScale
  rw [walshMat_eq_basisBits]

theorem invSqrt2Q_eq_dyadicQ : invSqrt2Q = DyadicQ.invSqrt2 := rfl

theorem npow_eq_dyadicQ_pow (x : DyadicQ) : (k : Nat) → npow x k = x ^ k
  | 0 => rfl
  | k + 1 => by
      change npow x k * x = (x ^ k) * x
      rw [npow_eq_dyadicQ_pow x k]

/-- Circuit applying single-qubit `H` to wires `0, 1, …, k - 1` inside an `n`-qubit system. -/
def hadamardPrefixCircuit {n : Nat} : (k : Nat) → (k ≤ n) → CircuitCode n
  | 0, _ => []
  | k + 1, hk => hadamardPrefixCircuit k (Nat.le_of_succ_le hk) ++ [.hadamard ⟨k, hk⟩]

/-- Full `n`-qubit transversal Hadamard circuit `H^{⊗n}` in `Syntax.CircuitCode n`. -/
def hadamardAllCircuit (n : Nat) : CircuitCode n :=
  hadamardPrefixCircuit n (Nat.le_refl n)

theorem hadamardPrefixCircuit_length {n : Nat} :
    (k : Nat) → (hk : k ≤ n) → (hadamardPrefixCircuit k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      simp [hadamardPrefixCircuit, hadamardPrefixCircuit_length k (Nat.le_of_succ_le hk)]

theorem hadamardAllCircuit_length (n : Nat) : (hadamardAllCircuit n).length = n :=
  hadamardPrefixCircuit_length n (Nat.le_refl n)

private def prefixDot {n : Nat} (k : Nat) (x y : Fin n → Bool) : Bool :=
  finXor (fun q : Fin n => if q.val < k then x q && y q else false)

private theorem prefixDot_zero {n : Nat} (x y : Fin n → Bool) : prefixDot 0 x y = false := by
  unfold prefixDot
  have h : (fun q : Fin n => if q.val < 0 then x q && y q else false) = (fun _ => false) := by
    funext q; simp
  rw [h, finXor_const_false]

private theorem prefixDot_succ {n : Nat} {k : Nat} (hk : k < n) (x y : Fin n → Bool) :
    prefixDot (k + 1) x y = xor (prefixDot k x y) (x ⟨k, hk⟩ && y ⟨k, hk⟩) := by
  unfold prefixDot
  have hsplit : (fun q : Fin n => if q.val < k + 1 then x q && y q else false) =
      (fun q : Fin n => xor (if q.val < k then x q && y q else false)
        (if q = ⟨k, hk⟩ then x ⟨k, hk⟩ && y ⟨k, hk⟩ else false)) := by
    funext q
    by_cases hq : q.val < k
    · have hne : q ≠ ⟨k, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
      have hlt : q.val < k + 1 := by omega
      simp [hq, hne, hlt]
    · by_cases heq : q = ⟨k, hk⟩
      · subst heq; simp
      · have hnlt : ¬ (q.val < k + 1) := by
          intro hlt; apply heq; ext; dsimp; omega
        simp [hq, heq, hnlt]
  rw [hsplit, finXor_xor, finXor_single]

private theorem prefixDot_full {n : Nat} (x y : Fin n → Bool) :
    prefixDot n x y = bitVecDot x y := by
  unfold prefixDot bitVecDot
  apply finXor_congr; intro q; simp [q.isLt]

private theorem evalCircuitMat_hadamardPrefix {n : Nat} :
    (k : Nat) → (hk : k ≤ n) → (i j : Fin (2 ^ n)) →
    evalCircuitMat (hadamardPrefixCircuit k hk) i j =
      if ∀ q : Fin n, k ≤ q.val → basisBits i q = basisBits j q then
        npow invSqrt2Q k * phaseR (prefixDot k (basisBits i) (basisBits j))
      else 0
  | 0, _, i, j => by
      simp only [hadamardPrefixCircuit, evalCircuitMat, matId, npow, prefixDot_zero, phaseR_false,
        one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (∀ q : Fin n, 0 ≤ q.val → basisBits i q = basisBits j q) := fun hall =>
          hij (basisBits_injective (funext fun q => hall q (Nat.zero_le _)))
        simp only [hij, hne, ↓reduceIte]
  | k + 1, hk, i, j => by
      let qk : Fin n := ⟨k, hk⟩
      simp only [hadamardPrefixCircuit, evalCircuitMat_append, evalCircuitMat, matMul_id_left]
      change finSum (fun l : Fin (2 ^ n) =>
        evalGateMat (.hadamard qk) i l *
          evalCircuitMat (hadamardPrefixCircuit k (Nat.le_of_succ_le hk)) l j) = _
      have hsupp : ∀ l : Fin (2 ^ n), l ≠ i → l ≠ toggleBasisWire qk i →
          evalGateMat (.hadamard qk) i l *
            evalCircuitMat (hadamardPrefixCircuit k (Nat.le_of_succ_le hk)) l j = 0 := by
        intro l hli hltog
        have hil : i ≠ l := Ne.symm hli
        have hit : i ≠ toggleBasisWire qk l := fun h =>
          hltog (by rw [h, toggleBasisWire_involutive])
        have hz : evalGateMat (.hadamard qk) i l = 0 := by
          unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
          simp [GateCode.isHadamard, hil, hit, intCast_zero, mul_zero]
        rw [hz, zero_mul]
      rw [finSum_pair_distinct (toggleBasisWire_ne qk i).symm hsupp]
      have hdiag : evalGateMat (.hadamard qk) i i =
          invSqrt2Q * phaseR (basisBits i qk) := by
        unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
        simp only [GateCode.isHadamard, ↓reduceIte]
        cases basisBits i qk
        · simp only [Bool.false_eq_true, ↓reduceIte, intCast_one]; rfl
        · simp only [↓reduceIte]
          change invSqrt2Q * intCast (-1) = invSqrt2Q * (-1)
          rw [show (intCast (-1) : DyadicQ) = -1 from by show -(natCast 1 : DyadicQ) = -1; rw [natCast_one]]
      have hoff : evalGateMat (.hadamard qk) i (toggleBasisWire qk i) = invSqrt2Q := by
        unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
        have hne : i ≠ toggleBasisWire qk i := (toggleBasisWire_ne qk i).symm
        simp only [GateCode.isHadamard, hne, toggleBasisWire_involutive, ↓reduceIte, intCast_one, mul_one]
        rfl
      rw [hdiag, hoff,
          evalCircuitMat_hadamardPrefix k (Nat.le_of_succ_le hk) i j,
          evalCircuitMat_hadamardPrefix k (Nat.le_of_succ_le hk) (toggleBasisWire qk i) j]
      have hpref_tog : prefixDot k (basisBits (toggleBasisWire qk i)) (basisBits j) =
          prefixDot k (basisBits i) (basisBits j) := by
        unfold prefixDot
        apply finXor_congr; intro q
        by_cases hq : q.val < k
        · have hnq : q ≠ qk := fun h => by have hv := congrArg Fin.val h; dsimp [qk] at hv; omega
          simp only [hq, ↓reduceIte, basisBits_toggleBasisWire, toggleWireBit, hnq]
        · simp only [hq, ↓reduceIte]
      by_cases htail : ∀ q : Fin n, k + 1 ≤ q.val → basisBits i q = basisBits j q
      · rw [ite_eq_left htail]
        by_cases hqk : basisBits i qk = basisBits j qk
        · have htail_k : ∀ q : Fin n, k ≤ q.val → basisBits i q = basisBits j q := by
            intro q hq
            by_cases heq : q.val = k
            · have : q = qk := by ext; exact heq
              rw [this]; exact hqk
            · exact htail q (by omega)
          have hntail_tog : ¬ (∀ q : Fin n, k ≤ q.val →
              basisBits (toggleBasisWire qk i) q = basisBits j q) := by
            intro hall
            have h1 := hall qk (Nat.le_refl k)
            rw [basisBits_toggleBasisWire, toggleWireBit] at h1
            simp only [↓reduceIte] at h1
            rw [hqk] at h1
            cases hbj : basisBits j qk <;> rw [hbj] at h1 <;> cases h1
          rw [ite_eq_left htail_k, ite_eq_right hntail_tog, mul_zero, add_zero]
          rw [prefixDot_succ hk, phaseR_xor]
          change invSqrt2Q * phaseR (basisBits i qk) * (npow invSqrt2Q k * _) =
            (npow invSqrt2Q k * invSqrt2Q) * _
          have hbi : (basisBits i qk && basisBits j qk) = basisBits i qk := by
            rw [← hqk]; cases basisBits i qk <;> rfl
          rw [hbi]; poly_ring_r
        · have hntail_k : ¬ (∀ q : Fin n, k ≤ q.val → basisBits i q = basisBits j q) :=
            fun hall => hqk (hall qk (Nat.le_refl k))
          have htail_tog : ∀ q : Fin n, k ≤ q.val →
              basisBits (toggleBasisWire qk i) q = basisBits j q := by
            intro q hq
            rw [basisBits_toggleBasisWire, toggleWireBit]
            by_cases heq : q = qk
            · subst heq; simp only [↓reduceIte]
              cases h1 : basisBits i qk <;> cases h2 : basisBits j qk
              · exact absurd (h1.trans h2.symm) hqk
              · rfl
              · rfl
              · exact absurd (h1.trans h2.symm) hqk
            · simp only [heq, ↓reduceIte]
              apply htail q
              have : q.val ≠ k := fun hv => heq (by ext; exact hv)
              omega
          rw [ite_eq_right hntail_k, ite_eq_left htail_tog, mul_zero, zero_add, hpref_tog]
          rw [prefixDot_succ hk, phaseR_xor]
          have hbi : (basisBits i qk && basisBits j qk) = false := by
            cases h1 : basisBits i qk <;> cases h2 : basisBits j qk
            · rfl
            · rfl
            · rfl
            · exact absurd (h1.trans h2.symm) hqk
          rw [hbi, phaseR_false]
          change invSqrt2Q * (npow invSqrt2Q k * _) = (npow invSqrt2Q k * invSqrt2Q) * _
          poly_ring_r
      · simp only [htail, ↓reduceIte]
        have hn1 : ¬ (∀ q : Fin n, k ≤ q.val → basisBits i q = basisBits j q) :=
          fun hall => htail (fun q hq => hall q (by omega))
        have hn2 : ¬ (∀ q : Fin n, k ≤ q.val →
            basisBits (toggleBasisWire qk i) q = basisBits j q) := by
          intro hall; apply htail; intro q hq
          have hne : q ≠ qk := fun h => by have hv := congrArg Fin.val h; dsimp [qk] at hv; omega
          have h1 := hall q (by omega)
          rw [basisBits_toggleBasisWire, toggleWireBit] at h1
          simpa [hne] using h1
        simp only [hn1, hn2, ↓reduceIte, mul_zero, add_zero]

/-- **Exact `Syntax ↔ CubicPhase` Transversal Hadamard Bridge**:
    `evalCircuitMat (hadamardAllCircuit n) = hadamardCubeQ n` in `Mat (2^n) (2^n) DyadicQ`. -/
theorem evalCircuitMat_hadamardAll_eq_hadamardCubeQ (n : Nat) :
    evalCircuitMat (hadamardAllCircuit n) = hadamardCubeQ n := by
  funext i j
  rw [hadamardAllCircuit, evalCircuitMat_hadamardPrefix n (Nat.le_refl n) i j, hadamardCubeQ_entry]
  have hvac : ∀ q : Fin n, n ≤ q.val → basisBits i q = basisBits j q :=
    fun q hq => absurd hq (Nat.not_le.mpr q.isLt)
  rw [ite_eq_left hvac, prefixDot_full]

theorem hadamardCubeQ_symm (n : Nat) : transpose (hadamardCubeQ n) = hadamardCubeQ n := by
  funext i j
  simp only [transpose, hadamardCubeQ_entry, bitVecDot_comm]

theorem hadamardCubeQ_sq (n : Nat) :
    matMul (hadamardCubeQ n) (hadamardCubeQ n) = matId (2 ^ n) := by
  have horth := (evalCircuitMat_orthogonal (hadamardAllCircuit n)).1
  rwa [evalCircuitMat_hadamardAll_eq_hadamardCubeQ, hadamardCubeQ_symm] at horth

/-! ### Section 2: Part 1 — Universal Echo Reduction (`bornAcceptProb` → `⟨0^n|E(c, w)|0^n⟩`) -/

/-- Exact marginal Born probability of measuring `1` on wire `q : Fin n` after running `c` on `|0^n⟩`. -/
def bornAcceptProb {n : Nat} (c : CircuitCode n) (q : Fin n) : DyadicQ :=
  finSum (fun r : Fin (2 ^ n) =>
    if basisBits r q then
      evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n)
    else 0)

/-- Exact marginal Born probability of measuring `1` on 1-qubit register `w : QReg 1 n`. -/
def bornAcceptWire {n : Nat} (w : QReg 1 n) (c : CircuitCode n) : DyadicQ :=
  bornAcceptProb c (w.wires ⟨0, by decide⟩)

/-- Exact marginal Born probability of measuring `0` on wire `q : Fin n` after running `c` on `|0^n⟩`. -/
def bornRejectProb {n : Nat} (c : CircuitCode n) (q : Fin n) : DyadicQ :=
  finSum (fun r : Fin (2 ^ n) =>
    if !(basisBits r q) then
      evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n)
    else 0)

/-- Integer-scaled (`× 2^{hadamardCount c}`) marginal Born acceptance mass on wire `q`. -/
def bornAcceptScaledMass {n : Nat} (c : CircuitCode n) (q : Fin n) : Int :=
  finSum (fun r : Fin (2 ^ n) =>
    if basisBits r q then
      pathGapMat c r (zeroBasis n) * pathGapMat c r (zeroBasis n)
    else 0)

/-- Universal uncomputation echo circuit `E(c, q) = c ++ [Z_q] ++ c.reverse` on `n` qubits. -/
def echoCircuit {n : Nat} (c : CircuitCode n) (q : Fin n) : CircuitCode n :=
  c ++ [.pauliZ q] ++ c.reverse

/-- Register-indexed echo circuit `E(c, w)` for `w : QReg 1 n`. -/
def echoCircuitReg {n : Nat} (c : CircuitCode n) (w : QReg 1 n) : CircuitCode n :=
  echoCircuit c (w.wires ⟨0, by decide⟩)

theorem echoCircuit_length {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (echoCircuit c q).length = 2 * c.length + 1 := by
  unfold echoCircuit
  simp [List.length_append, List.length_reverse]
  omega

theorem hadamardCount_append {n : Nat} (c1 c2 : CircuitCode n) :
    hadamardCount (c1 ++ c2) = hadamardCount c1 + hadamardCount c2 := by
  induction c1 with
  | nil => simp [hadamardCount]
  | cons g gs ih => simp only [List.cons_append, hadamardCount, ih]; omega

theorem hadamardCount_reverse {n : Nat} (c : CircuitCode n) :
    hadamardCount c.reverse = hadamardCount c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.reverse_cons, hadamardCount_append, hadamardCount, ih]
      omega

theorem hadamardCount_echoCircuit {n : Nat} (c : CircuitCode n) (q : Fin n) :
    hadamardCount (echoCircuit c q) = 2 * hadamardCount c := by
  unfold echoCircuit
  rw [hadamardCount_append, hadamardCount_append, hadamardCount_reverse]
  simp only [hadamardCount, GateCode.isHadamard, Bool.false_eq_true, ↓reduceIte]
  omega

theorem bornAcceptProb_add_rejectProb {n : Nat} (c : CircuitCode n) (q : Fin n) :
    bornAcceptProb c q + bornRejectProb c q = 1 := by
  unfold bornAcceptProb bornRejectProb
  rw [← finSum_add]
  have hcongr : (fun r : Fin (2 ^ n) =>
      (if basisBits r q = true then evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n) else 0) +
      (if (!basisBits r q) = true then evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n) else 0)) =
      (fun r : Fin (2 ^ n) => evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n)) := by
    funext r
    cases basisBits r q <;> simp [add_zero, zero_add]
  rw [hcongr]
  have horth := congrFun (congrFun (evalCircuitMat_orthogonal c).1 (zeroBasis n)) (zeroBasis n)
  simpa [matMul, transpose, matId] using horth

/-- Exact `⟨0^n | E(c, q) | 0^n⟩ = bornRejectProb c q - bornAcceptProb c q`. -/
theorem evalCircuitMat_echoCircuit_eq_diff {n : Nat} (c : CircuitCode n) (q : Fin n) :
    evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) =
      bornRejectProb c q - bornAcceptProb c q := by
  unfold echoCircuit
  rw [evalCircuitMat_append, evalCircuitMat_append, evalCircuitMat_reverse_eq_transpose]
  have hsingle : evalCircuitMat [.pauliZ q] = evalGateMat (.pauliZ q) := by
    simp only [evalCircuitMat]; exact matMul_id_left _
  rw [hsingle]
  change finSum (fun r : Fin (2 ^ n) =>
    transpose (evalCircuitMat c) (zeroBasis n) r *
      matMul (evalGateMat (.pauliZ q)) (evalCircuitMat c) r (zeroBasis n)) = _
  have hterm : ∀ r : Fin (2 ^ n),
      transpose (evalCircuitMat c) (zeroBasis n) r *
        matMul (evalGateMat (.pauliZ q)) (evalCircuitMat c) r (zeroBasis n) =
      (if !(basisBits r q) then evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n) else 0) -
      (if basisBits r q then evalCircuitMat c r (zeroBasis n) * evalCircuitMat c r (zeroBasis n) else 0) := by
    intro r
    have hZ : matMul (evalGateMat (.pauliZ q)) (evalCircuitMat c) r (zeroBasis n) =
        phaseR (basisBits r q) * evalCircuitMat c r (zeroBasis n) := by
      unfold matMul evalGateMat matScale intCastMat gateIntMat diagSignIntMat
      simp only [GateCode.isHadamard, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [finSum_eq_single r (fun l hl => by
        have hrl : r ≠ l := Ne.symm hl
        simp [hrl, intCast_zero, zero_mul])]
      simp only [↓reduceIte]
      have hsign : ∀ b : Bool, (intCast (if b = true then -1 else 1) : DyadicQ) = phaseR b := by
        intro b; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, intCast_one]; rfl
        · simp only [↓reduceIte]
          show -(natCast 1 : DyadicQ) = -1; rw [natCast_one]
      rw [hsign]
    rw [hZ]
    simp only [transpose]
    cases basisBits r q with
    | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, phaseR_false]
        poly_ring_r
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, phaseR_true]
        poly_ring_r
  rw [finSum_congr hterm]
  unfold bornRejectProb bornAcceptProb
  have hsub : ∀ {N : Nat} (f g : Fin N → DyadicQ),
      finSum (fun i => f i - g i) = finSum f - finSum g := by
    intro N f g
    induction N with
    | zero => simp [finSum, sub_zero]
    | succ N ih =>
        simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
        poly_ring_r
  exact hsub _ _

/-- **Universal Echo Identity (`two_mul_bornAcceptProb_eq_one_sub_echo`)**:
    `2 * bornAcceptProb c q = 1 - evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)`. -/
theorem two_mul_bornAcceptProb_eq_one_sub_echo {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (intCast 2 : DyadicQ) * bornAcceptProb c q =
      1 - evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) := by
  have hsum := bornAcceptProb_add_rejectProb c q
  have hdiff := evalCircuitMat_echoCircuit_eq_diff c q
  have hrej : bornRejectProb c q = 1 - bornAcceptProb c q := by
    rw [← hsum]; poly_ring_r
  rw [hdiff, hrej]
  have h2 : (intCast 2 : DyadicQ) = 1 + 1 := rfl
  rw [h2]; poly_ring_r

/-- Register-indexed Echo Identity (`two_mul_bornAcceptWire_eq_one_sub_echo`). -/
theorem two_mul_bornAcceptWire_eq_one_sub_echo {n : Nat} (c : CircuitCode n) (w : QReg 1 n) :
    (intCast 2 : DyadicQ) * bornAcceptWire w c =
      1 - evalCircuitMat (echoCircuitReg c w) (zeroBasis n) (zeroBasis n) :=
  two_mul_bornAcceptProb_eq_one_sub_echo c (w.wires ⟨0, by decide⟩)

theorem evalCircuitMat_echoCircuit_eq_one_sub_two_born {n : Nat} (c : CircuitCode n) (q : Fin n) :
    evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) =
      1 - (intCast 2 : DyadicQ) * bornAcceptProb c q := by
  have h := two_mul_bornAcceptProb_eq_one_sub_echo c q
  calc evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)
      = 1 - (1 - evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)) := by poly_ring_r
    _ = 1 - intCast 2 * bornAcceptProb c q := by rw [h]

/-- Exact integer scaling of `bornAcceptProb` via `bornAcceptScaledMass`:
    `2^{hadamardCount c} * bornAcceptProb c q = intCast (bornAcceptScaledMass c q)`. -/
theorem bornAcceptProb_eq_scaled_mass {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (intCast ((2 ^ hadamardCount c : Nat) : Int) : DyadicQ) * bornAcceptProb c q =
      intCast (bornAcceptScaledMass c q) := by
  unfold bornAcceptProb bornAcceptScaledMass
  rw [finSum_intCast, ← finSum_mul_left]
  apply finSum_congr; intro r
  cases basisBits r q with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, intCast_zero]
  | true =>
      simp only [↓reduceIte]
      exact (evalCircuitMat_born_scaled_int_bound c r (zeroBasis n)).1

/-- Exact integer path-gap formula for `echoCircuit` (NO `√2` because `hadamardCount` doubles!):
    `pathGapMat (echoCircuit c q) 0 0 = 2^{hadamardCount c} - 2 * bornAcceptScaledMass c q`. -/
theorem pathGapMat_echoCircuit_eq_scaled_mass {n : Nat} (c : CircuitCode n) (q : Fin n) :
    pathGapMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) =
      ((2 ^ hadamardCount c : Nat) : Int) - 2 * bornAcceptScaledMass c q := by
  apply intCast_dyadicQ_inj
  have hscale := evalCircuitMat_eq_scaled_intPathGap (echoCircuit c q) (zeroBasis n) (zeroBasis n)
  rw [hadamardCount_echoCircuit] at hscale
  have h2pow : DyadicQ.sqrt2 ^ (2 * hadamardCount c) =
      intCast ((2 ^ hadamardCount c : Nat) : Int) := by
    have hmul : 2 * hadamardCount c = hadamardCount c + hadamardCount c := by omega
    rw [hmul, ← npow_eq_dyadicQ_pow, npow_add, npow_eq_dyadicQ_pow, DyadicQ.sqrt2_pow_sq]
  rw [h2pow] at hscale
  rw [← hscale, evalCircuitMat_echoCircuit_eq_one_sub_two_born,
      intCast_sub, intCast_mul, ← bornAcceptProb_eq_scaled_mass c q]
  poly_ring_r
where
  intCast_dyadicQ_inj {a b : Int} (hab : (intCast a : DyadicQ) = intCast b) : a = b := by
    rw [intCast_dyadicQ a, intCast_dyadicQ b, DyadicQ.mk_eq_mk_iff, Dyadic.equiv_ofInt_iff] at hab
    exact hab

/-- **Exact `PromiseBQP` Echo Gap Equivalence (`promiseBQP_iff_echo_amplitude_gap`)**:
    over `LinearOrderedCommRing DyadicQ`:
    - `bornAcceptProb c q ≥ 2/3  ↔  evalCircuitMat (echoCircuit c q) 0 0 ≤ -1/3`
    - `bornAcceptProb c q ≤ 1/3  ↔  evalCircuitMat (echoCircuit c q) 0 0 ≥ +1/3`. -/
theorem promiseBQP_iff_echo_amplitude_gap {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      le (intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)) (-1)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      le (1 : DyadicQ) (intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n))) := by
  have heq := evalCircuitMat_echoCircuit_eq_one_sub_two_born c q
  have h2 : (intCast 2 : DyadicQ) = natCast 2 := rfl
  have h3 : (intCast 3 : DyadicQ) = natCast 3 := rfl
  have hpos2 : (0 : DyadicQ) < natCast 2 := natCast_pos (by decide)
  constructor
  · rw [heq, le_iff_sub_nonneg (intCast 2), le_iff_sub_nonneg (intCast 3 * _)]
    have hdiff : (-1 : DyadicQ) - intCast 3 * (1 - intCast 2 * bornAcceptProb c q) =
        natCast 2 * (intCast 3 * bornAcceptProb c q - intCast 2) := by
      rw [h2, h3]; poly_ring_r
    rw [hdiff]
    exact ⟨fun h => mul_nonneg (Or.inl hpos2) h,
      fun h => le_of_mul_le_mul_left_pos hpos2 (by rwa [mul_zero])⟩
  · rw [heq, le_iff_sub_nonneg (intCast 3 * bornAcceptProb c q), le_iff_sub_nonneg (1 : DyadicQ)]
    have hdiff : intCast 3 * (1 - intCast 2 * bornAcceptProb c q) - (1 : DyadicQ) =
        natCast 2 * (1 - intCast 3 * bornAcceptProb c q) := by
      rw [h2, h3]; poly_ring_r
    rw [hdiff]
    exact ⟨fun h => mul_nonneg (Or.inl hpos2) h,
      fun h => le_of_mul_le_mul_left_pos hpos2 (by rwa [mul_zero])⟩

/-- Helper: prepare computational basis state `|x, 0⟩ ⊗ |0^a⟩` from `|0^{(n+1)+a}⟩` using `≤ n` `X` gates. -/
def prepInputPrefix {n a : Nat} (x : Fin n → Bool) : (k : Nat) → (k ≤ n) → CircuitCode ((n + 1) + a)
  | 0, _ => []
  | k + 1, hk =>
      prepInputPrefix x k (Nat.le_of_succ_le hk) ++
        if x ⟨k, hk⟩ then [.pauliX ⟨k, by omega⟩] else []

def prepInputCircuit {n a : Nat} (x : Fin n → Bool) : CircuitCode ((n + 1) + a) :=
  prepInputPrefix x n (Nat.le_refl n)

theorem prepInputCircuit_length_le {n a : Nat} (x : Fin n → Bool) :
    (prepInputCircuit (a := a) x).length ≤ n := by
  have hrec : ∀ (k : Nat) (hk : k ≤ n), (prepInputPrefix (a := a) x k hk).length ≤ k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.le_refl 0
    | succ k ih =>
        intro hk
        simp only [prepInputPrefix, List.length_append]
        have := ih (Nat.le_of_succ_le hk)
        cases x ⟨k, hk⟩ <;> simp <;> omega
  exact hrec n (Nat.le_refl n)

theorem prepInputCircuit_isClassical {n a : Nat} (x : Fin n → Bool) :
    IsClassicalCircuit (prepInputCircuit (a := a) x) = true := by
  have hrec : ∀ (k : Nat) (hk : k ≤ n), IsClassicalCircuit (prepInputPrefix (a := a) x k hk) = true := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [prepInputPrefix, IsClassicalCircuit_append, ih (Nat.le_of_succ_le hk), Bool.true_and]
        cases x ⟨k, hk⟩ <;> rfl
  exact hrec n (Nat.le_refl n)

theorem evalClassicalCircuitBits_prepInput {n a : Nat} (x : Fin n → Bool) :
    evalClassicalCircuitBits (prepInputCircuit (a := a) x) (fun _ => false) =
      basisBits (cleanBoolInputIdx (a := a) x) := by
  have hrec : ∀ (k : Nat) (hk : k ≤ n) (i : Fin ((n + 1) + a)),
      evalClassicalCircuitBits (prepInputPrefix (a := a) x k hk) (fun _ => false) i =
        if hi : i.val < k then x ⟨i.val, by omega⟩ else false := by
    intro k
    induction k with
    | zero =>
        intro _ i; simp [prepInputPrefix, evalClassicalCircuitBits]
    | succ k ih =>
        intro hk i
        have happ : ∀ (c1 c2 : CircuitCode ((n + 1) + a)) (v : Fin ((n + 1) + a) → Bool),
            evalClassicalCircuitBits (c1 ++ c2) v =
              evalClassicalCircuitBits c2 (evalClassicalCircuitBits c1 v) := by
          intro c1 c2
          induction c1 with
          | nil => intro _; rfl
          | cons g gs ih1 => intro v; exact ih1 (evalClassicalGateBits g v)
        simp only [prepInputPrefix, happ]
        cases hxk : x ⟨k, hk⟩ with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalClassicalCircuitBits,
              ih (Nat.le_of_succ_le hk) i]
            by_cases hi : i.val < k
            · simp only [hi, show i.val < k + 1 by omega, ↓reduceDIte]
            · by_cases hi' : i.val < k + 1
              · have heq : (⟨i.val, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; dsimp; omega
                simp only [hi, hi', ↓reduceDIte, heq, hxk]
              · simp only [hi, hi', ↓reduceDIte]
        | true =>
            simp only [↓reduceIte]
            change toggleWireBit (evalClassicalCircuitBits (prepInputPrefix x k (Nat.le_of_succ_le hk))
              (fun _ => false)) ⟨k, by omega⟩ i = _
            unfold toggleWireBit
            by_cases heq : i = ⟨k, by omega⟩
            · subst heq
              simp only [↓reduceIte, ih (Nat.le_of_succ_le hk)]
              simp only [Nat.lt_irrefl, ↓reduceDIte, Bool.not_false, show k < k + 1 by omega]
              exact hxk.symm
            · simp only [heq, ↓reduceIte, ih (Nat.le_of_succ_le hk) i]
              by_cases hi : i.val < k
              · simp only [hi, show i.val < k + 1 by omega, ↓reduceDIte]
              · have hnlt : ¬ (i.val < k + 1) := by
                  intro hlt; apply heq; ext; dsimp; omega
                simp only [hi, hnlt, ↓reduceDIte]
  funext i
  rw [prepInputCircuit, hrec n (Nat.le_refl n) i]
  unfold cleanBoolInputIdx packCleanIdx
  rw [basisBits_basisIndex, joinBits]
  by_cases h1 : i.val < n + 1
  · simp only [h1, ↓reduceDIte, basisBits_basisIndex, joinBits]
  · have h2 : ¬ (i.val < n) := by omega
    simp only [h1, h2, ↓reduceDIte, basisBits_zeroBasis]

/-- Exact bridge to `QuantumMCSP.bornScaledMass`: prepending `prepInputCircuit x` converts
    `bornScaledMass c x true` on wire `Fin.last n` into `bornAcceptScaledMass` on `|0^N⟩`. -/
theorem bornAcceptScaledMass_prepInput_eq_bornScaledMass {n a : Nat}
    (c : CircuitCode ((n + 1) + a)) (x : Fin n → Bool) :
    bornAcceptScaledMass (prepInputCircuit (a := a) x ++ c) ⟨n, by omega⟩ =
      bornScaledMass c x true := by
  have hcol : ∀ r : Fin (2 ^ ((n + 1) + a)),
      pathGapMat (prepInputCircuit (a := a) x ++ c) r (zeroBasis ((n + 1) + a)) =
        pathGapMat c r (cleanBoolInputIdx (a := a) x) := by
    intro r
    have hcl := prepInputCircuit_isClassical (a := a) x
    have hh0 : hadamardCount (prepInputCircuit (a := a) x) = 0 :=
      hadamardCount_eq_zero_of_isClassical hcl
    have hmul : evalCircuitMat (prepInputCircuit (a := a) x ++ c) r (zeroBasis ((n + 1) + a)) =
        evalCircuitMat c r (cleanBoolInputIdx (a := a) x) := by
      rw [evalCircuitMat_append]
      unfold matMul
      rw [finSum_eq_single (cleanBoolInputIdx (a := a) x)]
      · rw [evalCircuitMat_of_isClassicalCircuit hcl, basisBits_zeroBasis,
            evalClassicalCircuitBits_prepInput, basisIndex_basisBits]
        simp [mul_one]
      · intro l hl
        rw [evalCircuitMat_of_isClassicalCircuit hcl, basisBits_zeroBasis,
            evalClassicalCircuitBits_prepInput, basisIndex_basisBits]
        simp [hl, mul_zero]
    have hsc1 := evalCircuitMat_eq_scaled_intPathGap (prepInputCircuit (a := a) x ++ c) r (zeroBasis ((n + 1) + a))
    have hsc2 := evalCircuitMat_eq_scaled_intPathGap c r (cleanBoolInputIdx (a := a) x)
    rw [hadamardCount_append, hh0, Nat.zero_add, hmul, hsc2] at hsc1
    rw [intCast_dyadicQ, intCast_dyadicQ, DyadicQ.mk_eq_mk_iff, Dyadic.equiv_ofInt_iff] at hsc1
    exact hsc1.symm
  unfold bornAcceptScaledMass bornScaledMass
  dsimp only
  apply finSum_congr; intro r
  rw [hcol r]
  have hbit : cleanBoolOutputBit (n := n) (a := a) r = basisBits r ⟨n, by omega⟩ := by
    unfold cleanBoolOutputBit unpackCleanIdx
    rw [basisBits_basisIndex]
    rfl
  rw [hbit]
  cases basisBits r ⟨n, by omega⟩ <;> rfl

/-! ### Section 3: Part 2 — Universal `{H, X, Z, CNOT, Toffoli}` → Degree-`≤ 3` `Gap-CubicPhase` Compiler -/

/-- Elementary Hadamard-plus-diagonal-cubic gate set `{H, Z, CZ, CCZ}` on `n` wires. -/
inductive HDiagGate (n : Nat) where
  | h (q : Fin n)
  | z (a : Fin n)
  | cz (a b : Fin n)
  | ccz (a b c : Fin n)

def HDiagGate.isH {n : Nat} : HDiagGate n → Bool
  | .h _ => true
  | _ => false

def hDiagHCount {n : Nat} : List (HDiagGate n) → Nat
  | [] => 0
  | g :: gs => (if g.isH then 1 else 0) + hDiagHCount gs

theorem hDiagHCount_append {n : Nat} (gs1 gs2 : List (HDiagGate n)) :
    hDiagHCount (gs1 ++ gs2) = hDiagHCount gs1 + hDiagHCount gs2 := by
  induction gs1 with
  | nil => simp [hDiagHCount]
  | cons g gs ih => simp only [List.cons_append, hDiagHCount, ih]; omega

/-- Big-endian (`basisBits`) integer diagonal sign matrix `diag((-1)^{p(basisBits i)})`. -/
def diagBasisIntMat {n : Nat} (p : (Fin n → Bool) → Bool) : Mat (2 ^ n) (2 ^ n) Int :=
  diagSignIntMat (fun idx => p (basisBits idx))

/-- Big-endian (`basisBits`) `DyadicQ` diagonal phase matrix `diag((-1)^{p(basisBits i)})`. -/
def diagBasisQ {n : Nat} (p : (Fin n → Bool) → Bool) : Mat (2 ^ n) (2 ^ n) DyadicQ :=
  intCastMat (diagBasisIntMat p)

theorem diagBasisQ_eq_diagPhaseQ {n : Nat} (p : (Fin n → Bool) → Bool) :
    diagBasisQ p = diagPhaseQ (fun x => p (revBits x)) := by
  funext i j
  unfold diagBasisQ intCastMat diagBasisIntMat diagSignIntMat diagPhaseQ diagPhaseMat
  dsimp only
  rw [← basisBits_eq_rev_decodeBits i]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact (phaseR_eq_intCast (p (basisBits i))).symm
  · simp only [hij, ↓reduceIte, intCast_zero]

/-- Unnormalized integer transition matrix of a single `HDiagGate n`. -/
def hDiagGateIntMat {n : Nat} : HDiagGate n → Mat (2 ^ n) (2 ^ n) Int
  | .h q => hadamardIntMat q
  | .z a => diagBasisIntMat (fun x => x a)
  | .cz a b => diagBasisIntMat (fun x => x a && x b)
  | .ccz a b c => diagBasisIntMat (fun x => x a && x b && x c)

/-- Exact `DyadicQ` matrix semantics of a single `HDiagGate n`. -/
def evalHDiagGateMat {n : Nat} (g : HDiagGate n) : Mat (2 ^ n) (2 ^ n) DyadicQ :=
  matScale (if g.isH then invSqrt2Q else 1) (intCastMat (hDiagGateIntMat g))

/-- Sequential `DyadicQ` matrix semantics of an `{H, Z, CZ, CCZ}` gate list. -/
def evalHDiagCircuitMat {n : Nat} : List (HDiagGate n) → Mat (2 ^ n) (2 ^ n) DyadicQ
  | [] => matId (2 ^ n)
  | g :: gs => matMul (evalHDiagCircuitMat gs) (evalHDiagGateMat g)

/-- Unnormalized integer path-gap matrix of an `{H, Z, CZ, CCZ}` gate list. -/
def hDiagPathGapMat {n : Nat} : List (HDiagGate n) → Mat (2 ^ n) (2 ^ n) Int
  | [] => matId (2 ^ n)
  | g :: gs => matMul (hDiagPathGapMat gs) (hDiagGateIntMat g)

theorem evalHDiagCircuitMat_append {n : Nat} (gs1 gs2 : List (HDiagGate n)) :
    evalHDiagCircuitMat (gs1 ++ gs2) =
      matMul (evalHDiagCircuitMat gs2) (evalHDiagCircuitMat gs1) := by
  induction gs1 with
  | nil => simp only [List.nil_append, evalHDiagCircuitMat]; exact (matMul_id_right _).symm
  | cons g gs ih => simp only [List.cons_append, evalHDiagCircuitMat, ih, matMul_assoc]

theorem hDiagPathGapMat_append {n : Nat} (gs1 gs2 : List (HDiagGate n)) :
    hDiagPathGapMat (gs1 ++ gs2) =
      matMul (hDiagPathGapMat gs2) (hDiagPathGapMat gs1) := by
  induction gs1 with
  | nil => simp only [List.nil_append, hDiagPathGapMat]; exact (matMul_id_right _).symm
  | cons g gs ih => simp only [List.cons_append, hDiagPathGapMat, ih, matMul_assoc]

theorem evalHDiagCircuitMat_eq_pathGap {n : Nat} (gs : List (HDiagGate n)) :
    evalHDiagCircuitMat gs =
      matScale (npow invSqrt2Q (hDiagHCount gs)) (intCastMat (hDiagPathGapMat gs)) := by
  induction gs with
  | nil =>
      funext x y
      simp [evalHDiagCircuitMat, hDiagPathGapMat, hDiagHCount, npow, matScale, one_mul]
  | cons g gs ih =>
      simp only [evalHDiagCircuitMat, hDiagPathGapMat, hDiagHCount]
      rw [ih, evalHDiagGateMat, matMul_scale_left, matMul_scale_right, ← intCastMat_mul]
      funext x y; simp only [matScale]
      cases hg : g.isH with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul]
      | true =>
          simp only [↓reduceIte]
          have hpow : npow invSqrt2Q (1 + hDiagHCount gs) =
              npow invSqrt2Q (hDiagHCount gs) * invSqrt2Q := by
            rw [Nat.add_comm]; rfl
          rw [hpow, mul_assoc]

/-- Universal multi-qubit Hadamard conjugation law:
    `H_q · diag((-1)^{cond(x) ∧ x_q}) · H_q = ctrlX(cond, q)` whenever `cond` does not depend on wire `q`. -/
theorem h_diag_h_eq_ctrlX {n : Nat} (q : Fin n) (cond : (Fin n → Bool) → Bool)
    (hindep : ∀ x : Fin n → Bool, cond (toggleWireBit x q) = cond x) :
    matMul (evalGateMat (.hadamard q))
      (matMul (diagBasisQ (fun x => cond x && x q)) (evalGateMat (.hadamard q))) =
      intCastMat (involIntMat (fun idx =>
        basisIndex (if cond (basisBits idx) then toggleWireBit (basisBits idx) q else basisBits idx))) := by
  have h1 : ∀ M : Mat (2 ^ n) (2 ^ n) DyadicQ,
      matMul (diagBasisQ (fun x => cond x && x q)) M =
        fun i j => phaseR (cond (basisBits i) && basisBits i q) * M i j := by
    intro M; funext i j
    rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left]
    rw [← basisBits_eq_rev_decodeBits i]
  rw [h1]
  funext i j
  change finSum (fun l : Fin (2 ^ n) =>
    evalGateMat (.hadamard q) i l *
      (phaseR (cond (basisBits l) && basisBits l q) * evalGateMat (.hadamard q) l j)) = _
  have hsupp : ∀ l : Fin (2 ^ n), l ≠ i → l ≠ toggleBasisWire q i →
      evalGateMat (.hadamard q) i l *
        (phaseR (cond (basisBits l) && basisBits l q) * evalGateMat (.hadamard q) l j) = 0 := by
    intro l hli hltog
    have hil : i ≠ l := Ne.symm hli
    have hit : i ≠ toggleBasisWire q l := fun h => hltog (by rw [h, toggleBasisWire_involutive])
    have hz : evalGateMat (.hadamard q) i l = 0 := by
      unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
      simp [GateCode.isHadamard, hil, hit, intCast_zero, mul_zero]
    rw [hz, zero_mul]
  rw [finSum_pair_distinct (toggleBasisWire_ne q i).symm hsupp]
  have hEntry : ∀ a b : Fin (2 ^ n), evalGateMat (.hadamard q) a b =
      if a = b then invSqrt2Q * phaseR (basisBits a q)
      else if a = toggleBasisWire q b then invSqrt2Q else 0 := by
    intro a b
    unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
    simp only [GateCode.isHadamard, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      cases basisBits a q
      · simp only [Bool.false_eq_true, ↓reduceIte, intCast_one]; rfl
      · simp only [↓reduceIte]
        change invSqrt2Q * intCast (-1) = invSqrt2Q * (-1)
        rw [show (intCast (-1) : DyadicQ) = -1 from by show -(natCast 1 : DyadicQ) = -1; rw [natCast_one]]
    · simp only [hab, ↓reduceIte]
      by_cases ht : a = toggleBasisWire q b
      · simp only [ht, ↓reduceIte, intCast_one, mul_one]; rfl
      · simp only [ht, ↓reduceIte, intCast_zero, mul_zero]
  have hcond_tog : cond (basisBits (toggleBasisWire q i)) = cond (basisBits i) := by
    rw [basisBits_toggleBasisWire]; exact hindep _
  have hbit_tog : basisBits (toggleBasisWire q i) q = !(basisBits i q) := by
    rw [basisBits_toggleBasisWire]; unfold toggleWireBit; simp
  have hne_it : i ≠ toggleBasisWire q i := (toggleBasisWire_ne q i).symm
  have hhi : evalGateMat (.hadamard q) i i = invSqrt2Q * phaseR (basisBits i q) := by
    rw [hEntry]; simp
  have hht : evalGateMat (.hadamard q) i (toggleBasisWire q i) = invSqrt2Q := by
    rw [hEntry, ite_eq_right hne_it, ite_eq_left (toggleBasisWire_involutive q i).symm]
  rw [hhi, hht, hcond_tog, hbit_tog, hEntry i j, hEntry (toggleBasisWire q i) j]
  have hinv2 : invSqrt2Q * invSqrt2Q = halfQ := invSqrt2Q_sq
  have h2half : halfQ + halfQ = 1 := by
    show DyadicQ.mk Dyadic.half + DyadicQ.mk Dyadic.half = 1
    rw [← DyadicQ.mk_add, ← DyadicQ.mk_one]
    exact Quotient.sound (by decide)
  have hcond_j : cond (basisBits i) = true →
      (if i = basisIndex (if cond (basisBits j) then toggleWireBit (basisBits j) q else basisBits j)
       then (1 : Int) else 0) = if i = toggleBasisWire q j then 1 else 0 := by
    intro hci
    by_cases hij : i = toggleBasisWire q j
    · subst hij
      have hcj : cond (basisBits j) = true := by
        rw [basisBits_toggleBasisWire, hindep] at hci; exact hci
      simp only [hcj, ↓reduceIte, toggleBasisWire]
    · have hne2 : i ≠ basisIndex (if cond (basisBits j) then toggleWireBit (basisBits j) q else basisBits j) := by
        intro heq
        cases hcj : cond (basisBits j) with
        | true => simp only [hcj, ↓reduceIte] at heq; exact hij heq
        | false =>
            simp only [hcj, Bool.false_eq_true, ↓reduceIte, basisIndex_basisBits] at heq
            subst heq; rw [hcj] at hci; cases hci
      simp only [hij, hne2, ↓reduceIte]
  have hcond_j_false : cond (basisBits i) = false →
      (if i = basisIndex (if cond (basisBits j) then toggleWireBit (basisBits j) q else basisBits j)
       then (1 : Int) else 0) = if i = j then 1 else 0 := by
    intro hci
    by_cases hij : i = j
    · subst hij; simp only [hci, Bool.false_eq_true, ↓reduceIte, basisIndex_basisBits]
    · have hne2 : i ≠ basisIndex (if cond (basisBits j) then toggleWireBit (basisBits j) q else basisBits j) := by
        intro heq
        cases hcj : cond (basisBits j) with
        | false =>
            simp only [hcj, Bool.false_eq_true, ↓reduceIte, basisIndex_basisBits] at heq
            exact hij heq
        | true =>
            simp only [hcj, ↓reduceIte] at heq
            have hci' : cond (basisBits i) = true := by
              rw [heq, basisBits_basisIndex, hindep]; exact hcj
            rw [hci] at hci'; cases hci'
      simp only [hij, hne2, ↓reduceIte]
  unfold intCastMat involIntMat
  cases hci : cond (basisBits i) with
  | false =>
      rw [hcond_j_false hci]
      simp only [Bool.false_and, phaseR_false, one_mul]
      by_cases hij : i = j
      · subst hij
        have h1' : toggleBasisWire q i ≠ i := toggleBasisWire_ne q i
        simp only [↓reduceIte, h1', intCast_one]
        cases basisBits i q <;> simp only [phaseR_false, phaseR_true]
        · calc invSqrt2Q * 1 * (invSqrt2Q * 1) + invSqrt2Q * invSqrt2Q
              = (invSqrt2Q * invSqrt2Q) + (invSqrt2Q * invSqrt2Q) := by poly_ring_r
            _ = 1 := by rw [hinv2, h2half]
        · calc invSqrt2Q * -1 * (invSqrt2Q * -1) + invSqrt2Q * invSqrt2Q
              = (invSqrt2Q * invSqrt2Q) + (invSqrt2Q * invSqrt2Q) := by poly_ring_r
            _ = 1 := by rw [hinv2, h2half]
      · simp only [hij, ↓reduceIte, intCast_zero]
        by_cases ht : i = toggleBasisWire q j
        · subst ht
          have h1' : toggleBasisWire q (toggleBasisWire q j) = j := toggleBasisWire_involutive q j
          simp only [h1', ↓reduceIte]
          have hbit_j : basisBits (toggleBasisWire q j) q = !(basisBits j q) := by
            rw [basisBits_toggleBasisWire]; unfold toggleWireBit; simp
          rw [hbit_j]
          cases basisBits j q <;> simp only [Bool.not_false, Bool.not_true, phaseR_false, phaseR_true] <;> poly_ring_r
        · have h2' : toggleBasisWire q i ≠ j := fun h => ht (by rw [← h, toggleBasisWire_involutive])
          have h3' : toggleBasisWire q i ≠ toggleBasisWire q j := fun h =>
            hij (by rw [← toggleBasisWire_involutive q i, h, toggleBasisWire_involutive])
          simp only [ht, h2', h3', ↓reduceIte, mul_zero, add_zero]
  | true =>
      rw [hcond_j hci]
      simp only [Bool.true_and]
      by_cases hij : i = j
      · subst hij
        have h1' : toggleBasisWire q i ≠ i := toggleBasisWire_ne q i
        simp only [↓reduceIte, h1', hne_it, intCast_zero]
        cases basisBits i q <;> simp only [Bool.not_false, Bool.not_true, phaseR_false, phaseR_true] <;> poly_ring_r
      · simp only [hij, ↓reduceIte]
        by_cases ht : i = toggleBasisWire q j
        · subst ht
          have h1' : toggleBasisWire q (toggleBasisWire q j) = j := toggleBasisWire_involutive q j
          simp only [h1', ↓reduceIte, intCast_one]
          have hbit_j : basisBits (toggleBasisWire q j) q = !(basisBits j q) := by
            rw [basisBits_toggleBasisWire]; unfold toggleWireBit; simp
          rw [hbit_j]
          cases basisBits j q <;> simp only [Bool.not_false, Bool.not_true, phaseR_false, phaseR_true]
          · calc invSqrt2Q * -1 * (-1 * invSqrt2Q) + invSqrt2Q * (1 * (invSqrt2Q * 1))
                = (invSqrt2Q * invSqrt2Q) + (invSqrt2Q * invSqrt2Q) := by poly_ring_r
              _ = 1 := by rw [hinv2, h2half]
          · calc invSqrt2Q * 1 * (1 * invSqrt2Q) + invSqrt2Q * (-1 * (invSqrt2Q * -1))
                = (invSqrt2Q * invSqrt2Q) + (invSqrt2Q * invSqrt2Q) := by poly_ring_r
              _ = 1 := by rw [hinv2, h2half]
        · have h2' : toggleBasisWire q i ≠ j := fun h => ht (by rw [← h, toggleBasisWire_involutive])
          have h3' : toggleBasisWire q i ≠ toggleBasisWire q j := fun h =>
            hij (by rw [← toggleBasisWire_involutive q i, h, toggleBasisWire_involutive])
          simp only [ht, h2', h3', ↓reduceIte, intCast_zero, mul_zero, add_zero]

/-- Exact gatewise rewrite `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ}`. -/
def rewriteGateToHDiag {n : Nat} : GateCode n → List (HDiagGate n)
  | .hadamard q => [.h q]
  | .pauliZ q => [.z q]
  | .pauliX q => [.h q, .z q, .h q]
  | .cnot c t _ => [.h t, .cz c t, .h t]
  | .toffoli c1 c2 t _ _ _ => [.h t, .ccz c1 c2 t, .h t]

/-- Exact circuit compiler `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ}`. -/
def rewriteCircuitToHDiag {n : Nat} (c : CircuitCode n) : List (HDiagGate n) :=
  c.flatMap rewriteGateToHDiag

theorem rewriteCircuitToHDiag_append {n : Nat} (c1 c2 : CircuitCode n) :
    rewriteCircuitToHDiag (c1 ++ c2) = rewriteCircuitToHDiag c1 ++ rewriteCircuitToHDiag c2 :=
  List.flatMap_append

theorem hDiagHCount_rewriteGate_le {n : Nat} (g : GateCode n) :
    hDiagHCount (rewriteGateToHDiag g) ≤ 2 := by
  cases g <;> simp [rewriteGateToHDiag, hDiagHCount, HDiagGate.isH]

theorem hDiagHCount_rewrite_le {n : Nat} (c : CircuitCode n) :
    hDiagHCount (rewriteCircuitToHDiag c) ≤ 2 * c.length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      have happ : rewriteCircuitToHDiag (g :: gs) =
          rewriteGateToHDiag g ++ rewriteCircuitToHDiag gs := rfl
      rw [happ, hDiagHCount_append, List.length_cons]
      have hg := hDiagHCount_rewriteGate_le g
      omega

theorem hDiagHCount_rewrite_reverse {n : Nat} (c : CircuitCode n) :
    hDiagHCount (rewriteCircuitToHDiag c.reverse) = hDiagHCount (rewriteCircuitToHDiag c) := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.reverse_cons, rewriteCircuitToHDiag_append, hDiagHCount_append, ih]
      simp only [rewriteCircuitToHDiag, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hDiagHCount_append]
      omega

theorem hDiagHCount_rewrite_echo {n : Nat} (c : CircuitCode n) (q : Fin n) :
    hDiagHCount (rewriteCircuitToHDiag (echoCircuit c q)) =
      2 * hDiagHCount (rewriteCircuitToHDiag c) := by
  unfold echoCircuit
  rw [rewriteCircuitToHDiag_append, rewriteCircuitToHDiag_append,
      hDiagHCount_append, hDiagHCount_append, hDiagHCount_rewrite_reverse]
  have hz : hDiagHCount (rewriteCircuitToHDiag [.pauliZ q]) = 0 := rfl
  rw [hz]; omega

/-- **Exact `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ}` Gate Rewrite Soundness**:
    for every `g : GateCode n`, `evalHDiagCircuitMat (rewriteGateToHDiag g) = evalGateMat g`. -/
theorem evalHDiagCircuitMat_rewriteGate {n : Nat} (g : GateCode n) :
    evalHDiagCircuitMat (rewriteGateToHDiag g) = evalGateMat g := by
  have h1 : ∀ M : Mat (2 ^ n) (2 ^ n) DyadicQ, matScale (1 : DyadicQ) M = M :=
    fun _ => funext (fun _ => funext (fun _ => one_mul _))
  cases g with
  | hadamard q =>
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      rfl
  | pauliZ q =>
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      rfl
  | pauliX q =>
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      have hH : evalHDiagGateMat (.h q) = evalGateMat (.hadamard q) := rfl
      have hZ : evalHDiagGateMat (.z q) = diagBasisQ (fun x => true && x q) := by
        unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
        simp only [Bool.false_eq_true, ↓reduceIte, h1, Bool.true_and]
      rw [hH, hZ, matMul_assoc, h_diag_h_eq_ctrlX q (fun _ => true) (fun _ => rfl)]
      unfold evalGateMat GateCode.isHadamard gateIntMat
      simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rfl
  | cnot c t hne =>
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      have hH : evalHDiagGateMat (.h t) = evalGateMat (.hadamard t) := rfl
      have hCZ : evalHDiagGateMat (.cz c t) = diagBasisQ (fun x => x c && x t) := by
        unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rw [hH, hCZ, matMul_assoc,
          h_diag_h_eq_ctrlX t (fun x => x c) (fun x => by unfold toggleWireBit; simp [hne])]
      unfold evalGateMat GateCode.isHadamard gateIntMat
      simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rfl
  | toffoli c1 c2 t _ h1t h2t =>
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      have hH : evalHDiagGateMat (.h t) = evalGateMat (.hadamard t) := rfl
      have hCCZ : evalHDiagGateMat (.ccz c1 c2 t) = diagBasisQ (fun x => (x c1 && x c2) && x t) := by
        unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rw [hH, hCCZ, matMul_assoc,
          h_diag_h_eq_ctrlX t (fun x => x c1 && x c2)
            (fun x => by unfold toggleWireBit; simp [h1t, h2t])]
      unfold evalGateMat GateCode.isHadamard gateIntMat
      simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rfl

/-- **Exact `{H, X, Z, CNOT, Toffoli} → {H, Z, CZ, CCZ}` Circuit Rewrite Soundness**:
    `evalHDiagCircuitMat (rewriteCircuitToHDiag c) = evalCircuitMat c`. -/
theorem evalHDiagCircuitMat_rewrite {n : Nat} (c : CircuitCode n) :
    evalHDiagCircuitMat (rewriteCircuitToHDiag c) = evalCircuitMat c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [rewriteCircuitToHDiag, List.flatMap_cons, evalHDiagCircuitMat_append,
        evalHDiagCircuitMat_rewriteGate, evalCircuitMat]
      exact congrArg (fun M => matMul M (evalGateMat g)) ih

/-! #### Symbolic `CubicHypergraph` Path-Sum Compiler (`compileCircuitToCubic` & `compileEchoToCubic`) -/

/-- Symbolic state during `{H, Z, CZ, CCZ}` path-sum compilation on `n` qubits with `v` path bits. -/
structure PathCubicState (n v : Nat) where
  poly : CubicHypergraph v
  wireVar : Fin n → Option (Fin v)

def PathCubicState.init (n : Nat) : PathCubicState n 0 :=
  ⟨CubicHypergraph.empty 0, fun _ => none⟩

/-- Evaluate a wire slot `Option (Fin v)` on path assignment `y : Fin v → Bool` (`none` = constant `0`). -/
def evalWireOpt {v : Nat} (o : Option (Fin v)) (y : Fin v → Bool) : Bool :=
  match o with
  | none => false
  | some i => y i

/-- Current `n`-bit computational basis state encoded by `wireVar` on path assignment `y`. -/
def evalWireVec {n v : Nat} (w : Fin n → Option (Fin v)) (y : Fin v → Bool) : Fin n → Bool :=
  fun q => evalWireOpt (w q) y

/-- Lift a `CubicHypergraph v` to `v + 1` variables (independent of the fresh variable `Fin.last v`). -/
def liftCubicHypergraph {v : Nat} (H : CubicHypergraph v) : CubicHypergraph (v + 1) where
  c0 := H.c0
  lin := fun i => if h : i.val < v then H.lin ⟨i.val, h⟩ else false
  quad := fun i j =>
    if hi : i.val < v then
      if hj : j.val < v then H.quad ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false
  cub := fun i j k =>
    if hi : i.val < v then
      if hj : j.val < v then
        if hk : k.val < v then H.cub ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ else false
      else false
    else false

theorem liftCubicHypergraph_eval {v : Nat} (H : CubicHypergraph v) (y : Fin v → Bool) (b : Bool) :
    (liftCubicHypergraph H).eval (bsnoc y b) = H.eval y := by
  unfold liftCubicHypergraph CubicHypergraph.eval evalCubic evalLin evalQuad evalCubHomog
  dsimp only
  have hlast_nlt : ¬ ((Fin.last v).val < v) := Nat.lt_irrefl v
  have hcast_lt : ∀ i : Fin v, i.castSucc.val < v := fun i => i.isLt
  have hlin : finXor (fun i : Fin (v + 1) =>
      (if h : i.val < v then H.lin ⟨i.val, h⟩ else false) && bsnoc y b i) =
      finXor (fun i : Fin v => H.lin i && y i) := by
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and, Bool.xor_false]
    rfl
  have hquad : finXor (fun i : Fin (v + 1) => finXor (fun j : Fin (v + 1) =>
      (if hi : i.val < v then
        if hj : j.val < v then H.quad ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
       else false) && bsnoc y b i && bsnoc y b j)) =
      finXor (fun i : Fin v => finXor (fun j : Fin v => H.quad i j && y i && y j)) := by
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and,
      finXor_const_false, Bool.xor_false]
    apply finXor_congr; intro i
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and, Bool.xor_false]
    rfl
  have hcub : finXor (fun i : Fin (v + 1) => finXor (fun j : Fin (v + 1) => finXor (fun k : Fin (v + 1) =>
      (if hi : i.val < v then
        if hj : j.val < v then
          if hk : k.val < v then H.cub ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ else false
        else false
       else false) && bsnoc y b i && bsnoc y b j && bsnoc y b k))) =
      finXor (fun i : Fin v => finXor (fun j : Fin v => finXor (fun k : Fin v =>
        H.cub i j k && y i && y j && y k))) := by
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and,
      finXor_const_false, Bool.xor_false]
    apply finXor_congr; intro i
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and,
      finXor_const_false, Bool.xor_false]
    apply finXor_congr; intro j
    conv => lhs; unfold finXor
    simp only [hlast_nlt, hcast_lt, ↓reduceDIte, bsnoc_castSucc, Bool.false_and, Bool.xor_false]
    rfl
  rw [hlin, hquad, hcub]

/-- Accumulator Hadamard count matching the exact variable dimension of `compileHDiagAcc`
    with zero dependent type casts. -/
def hDiagHCountAcc {n : Nat} (v : Nat) : List (HDiagGate n) → Nat
  | [] => v
  | g :: gs => hDiagHCountAcc (if g.isH then v + 1 else v) gs

theorem hDiagHCountAcc_eq {n : Nat} :
    (v : Nat) → (gs : List (HDiagGate n)) → hDiagHCountAcc v gs = v + hDiagHCount gs
  | v, [] => (Nat.add_zero v).symm
  | v, g :: gs => by
      simp only [hDiagHCountAcc, hDiagHCount]
      rw [hDiagHCountAcc_eq _ gs]
      cases g.isH <;> simp <;> omega

/-- Single-gate symbolic update of `PathCubicState`:
    - `Z / CZ / CCZ` toggles at most one hyperedge of degree `≤ 3` in `poly`;
    - `H(q)` allocates 1 fresh path variable `Fin.last v`, couples it quadratically to the prior
      variable on wire `q`, and moves `wireVar q` to `some (Fin.last v)`. -/
def stepPathCubic {n v : Nat} (g : HDiagGate n) (st : PathCubicState n v) :
    PathCubicState n (if g.isH then v + 1 else v) :=
  match g with
  | .h q =>
      let lifted := liftCubicHypergraph st.poly
      let poly' := match st.wireVar q with
        | none => lifted
        | some i => stepDiagHypergraph (.cz i.castSucc (Fin.last v)) lifted
      let w' : Fin n → Option (Fin (v + 1)) := fun r =>
        if r = q then some (Fin.last v) else (st.wireVar r).map Fin.castSucc
      ⟨poly', w'⟩
  | .z a =>
      let poly' := match st.wireVar a with
        | none => st.poly
        | some i => stepDiagHypergraph (.z i) st.poly
      ⟨poly', st.wireVar⟩
  | .cz a b =>
      let poly' := match st.wireVar a, st.wireVar b with
        | some i, some j => stepDiagHypergraph (.cz i j) st.poly
        | _, _ => st.poly
      ⟨poly', st.wireVar⟩
  | .ccz a b c =>
      let poly' := match st.wireVar a, st.wireVar b, st.wireVar c with
        | some i, some j, some k => stepDiagHypergraph (.ccz i j k) st.poly
        | _, _, _ => st.poly
      ⟨poly', st.wireVar⟩

/-- Exact `O(|gs|)` symbolic compiler from `{H, Z, CZ, CCZ}` gate lists to `PathCubicState`. -/
def compileHDiagAcc {n v : Nat} (st : PathCubicState n v) :
    (gs : List (HDiagGate n)) → PathCubicState n (hDiagHCountAcc v gs)
  | [] => st
  | g :: gs => compileHDiagAcc (stepPathCubic g st) gs

/-- Integer path-sum state vector represented by `st : PathCubicState n v`. -/
def pathVec {n v : Nat} (st : PathCubicState n v) : Fin (2 ^ n) → Int :=
  fun idx => cubeSum (fun y : Fin v → Bool =>
    if evalWireVec st.wireVar y = basisBits idx then bsign (st.poly.eval y) else 0)

/-- Integer matrix-vector multiplication on `Fin N → Int`. -/
def matVecInt {N : Nat} (M : Mat N N Int) (u : Fin N → Int) : Fin N → Int :=
  fun i => finSum (fun j : Fin N => M i j * u j)

theorem matVecInt_mul {N : Nat} (A B : Mat N N Int) (u : Fin N → Int) :
    matVecInt (matMul A B) u = matVecInt A (matVecInt B u) := by
  funext i
  unfold matVecInt matMul
  have h1 : (fun j : Fin N => finSum (fun l : Fin N => A i l * B l j) * u j) =
      (fun j : Fin N => finSum (fun l : Fin N => A i l * (B l j * u j))) := by
    funext j; rw [← finSum_mul_right]; exact finSum_congr (fun l => Int.mul_assoc _ _ _)
  rw [h1, finSum_comm]
  apply finSum_congr; intro l
  rw [← finSum_mul_left]

theorem pathVec_init (n : Nat) (idx : Fin (2 ^ n)) :
    pathVec (PathCubicState.init n) idx = if idx = zeroBasis n then 1 else 0 := by
  unfold pathVec PathCubicState.init
  simp only [cubeSum]
  have hpoly : (CubicHypergraph.empty 0).eval (fun i : Fin 0 => i.elim0) = false := by
    unfold CubicHypergraph.empty CubicHypergraph.eval evalCubic evalLin evalQuad evalCubHomog
    rfl
  rw [hpoly]
  have hw : evalWireVec (fun _ : Fin n => (none : Option (Fin 0))) (fun i => i.elim0) =
      basisBits (zeroBasis n) := by
    rw [basisBits_zeroBasis]; rfl
  rw [hw]
  by_cases h : idx = zeroBasis n
  · subst h; simp [bsign]
  · have hne : basisBits (zeroBasis n) ≠ basisBits idx := fun heq => h (basisBits_injective heq).symm
    rw [ite_eq_right hne, ite_eq_right h]

private theorem cubeSum_eq_sum_idx_indicator {n v : Nat} (w : Fin n → Option (Fin v))
    (f : (Fin v → Bool) → Int) :
    finSum (fun idx : Fin (2 ^ n) =>
      cubeSum (fun y : Fin v → Bool => if evalWireVec w y = basisBits idx then f y else 0)) =
      cubeSum f := by
  have hcomm : ∀ {N : Nat} (G : Fin N → (Fin v → Bool) → Int),
      finSum (fun idx : Fin N => cubeSum (fun y => G idx y)) =
        cubeSum (fun y => finSum (fun idx : Fin N => G idx y)) := by
    intro N G
    induction N with
    | zero => exact (cubeSum_zero_const (R := Int)).symm
    | succ N ih =>
        simp only [finSum]
        rw [ih (fun idx => G idx.castSucc), ← cubeSum_add]
  rw [hcomm]
  congr 1; funext y
  rw [finSum_eq_single (basisIndex (evalWireVec w y))]
  · rw [basisBits_basisIndex]; simp
  · intro idx hidx
    have hne : evalWireVec w y ≠ basisBits idx := fun heq =>
      hidx (by rw [← basisIndex_basisBits idx, ← heq])
    simp [hne]

/-- Summing all basis entries of `pathVec st` recovers `phaseSum st.poly.eval` identically. -/
theorem finSum_pathVec {n v : Nat} (st : PathCubicState n v) :
    finSum (pathVec st) = phaseSum st.poly.eval :=
  cubeSum_eq_sum_idx_indicator st.wireVar (fun y => bsign (st.poly.eval y))

private theorem pathVec_step_diag {n v : Nat} (p : (Fin n → Bool) → Bool)
    (st st' : PathCubicState n v) (hw : st'.wireVar = st.wireVar)
    (hp : ∀ y : Fin v → Bool, st'.poly.eval y = xor (p (evalWireVec st.wireVar y)) (st.poly.eval y)) :
    matVecInt (diagBasisIntMat p) (pathVec st) = pathVec st' := by
  funext idx
  unfold matVecInt diagBasisIntMat diagSignIntMat pathVec
  rw [finSum_eq_single idx (fun l hl => by
    have hil : idx ≠ l := Ne.symm hl; simp [hil])]
  simp only [↓reduceIte, hw]
  rw [← cubeSum_mul_left]
  congr 1; funext y
  by_cases hy : evalWireVec st.wireVar y = basisBits idx
  · rw [hy, ite_eq_left rfl, ite_eq_left rfl, hp y, hy, bsign_xor]
    rfl
  · simp only [hy, ↓reduceIte, Int.mul_zero]

private theorem stepPathCubic_sound {n v : Nat} (g : HDiagGate n) (st : PathCubicState n v) :
    matVecInt (hDiagGateIntMat g) (pathVec st) = pathVec (stepPathCubic g st) := by
  cases g with
  | z a =>
      apply pathVec_step_diag (fun x => x a) st (stepPathCubic (.z a) st) rfl
      intro y
      simp only [stepPathCubic, evalWireVec, evalWireOpt]
      cases hwa : st.wireVar a with
      | none => simp
      | some i => exact stepDiagHypergraph_eval (.z i) st.poly y
  | cz a b =>
      apply pathVec_step_diag (fun x => x a && x b) st (stepPathCubic (.cz a b) st) rfl
      intro y
      simp only [stepPathCubic, evalWireVec, evalWireOpt]
      cases hwa : st.wireVar a <;> cases hwb : st.wireVar b <;>
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
      exact stepDiagHypergraph_eval (.cz _ _) st.poly y
  | ccz a b c =>
      apply pathVec_step_diag (fun x => x a && x b && x c) st (stepPathCubic (.ccz a b c) st) rfl
      intro y
      simp only [stepPathCubic, evalWireVec, evalWireOpt]
      cases hwa : st.wireVar a <;> cases hwb : st.wireVar b <;> cases hwc : st.wireVar c <;>
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
      exact stepDiagHypergraph_eval (.ccz _ _ _) st.poly y
  | h q =>
      funext idx
      unfold matVecInt hDiagGateIntMat hadamardIntMat
      have hsupp : ∀ l : Fin (2 ^ n), l ≠ idx → l ≠ toggleBasisWire q idx →
          (if idx = l then (if basisBits l q = true then -1 else 1)
           else if idx = toggleBasisWire q l then 1 else 0) * pathVec st l = 0 := by
        intro l hli hltog
        have hil : idx ≠ l := Ne.symm hli
        have hit : idx ≠ toggleBasisWire q l := fun h => hltog (by rw [h, toggleBasisWire_involutive])
        simp [hil, hit]
      rw [finSum_pair_distinct (toggleBasisWire_ne q idx).symm hsupp]
      have hne_it : idx ≠ toggleBasisWire q idx := (toggleBasisWire_ne q idx).symm
      have hdiag : (if idx = idx then (if basisBits idx q = true then (-1 : Int) else 1)
           else if idx = toggleBasisWire q idx then 1 else 0) = bsign (basisBits idx q) := by
        simp [bsign]
      have hoff : (if idx = toggleBasisWire q idx then (if basisBits (toggleBasisWire q idx) q = true then (-1 : Int) else 1)
           else if idx = toggleBasisWire q (toggleBasisWire q idx) then 1 else 0) = 1 := by
        rw [ite_eq_right hne_it, ite_eq_left (toggleBasisWire_involutive q idx).symm]
      rw [hdiag, hoff, Int.one_mul]
      let pNext : CubicHypergraph (v + 1) := match st.wireVar q with
        | none => liftCubicHypergraph st.poly
        | some i => stepDiagHypergraph (.cz i.castSucc (Fin.last v)) (liftCubicHypergraph st.poly)
      let wNext : Fin n → Option (Fin (v + 1)) := fun r =>
        if r = q then some (Fin.last v) else (st.wireVar r).map Fin.castSucc
      have hrhs_eq : pathVec (stepPathCubic (.h q) st) idx =
          cubeSum (fun y : Fin v → Bool =>
            if evalWireVec wNext (bsnoc y false) = basisBits idx then bsign (pNext.eval (bsnoc y false)) else 0) +
          cubeSum (fun y : Fin v → Bool =>
            if evalWireVec wNext (bsnoc y true) = basisBits idx then bsign (pNext.eval (bsnoc y true)) else 0) :=
        rfl
      rw [hrhs_eq]
      unfold pathVec
      have hpoly_b : ∀ (y : Fin v → Bool) (b : Bool),
          pNext.eval (bsnoc y b) = xor (evalWireOpt (st.wireVar q) y && b) (st.poly.eval y) := by
        intro y b
        dsimp only [pNext]
        cases hwq : st.wireVar q with
        | none =>
            simp only [evalWireOpt, Bool.false_and, Bool.false_xor]
            exact liftCubicHypergraph_eval st.poly y b
        | some i =>
            simp only [evalWireOpt]
            rw [stepDiagHypergraph_eval (.cz i.castSucc (Fin.last v)) (liftCubicHypergraph st.poly) (bsnoc y b)]
            dsimp only
            rw [bsnoc_castSucc, bsnoc_last, liftCubicHypergraph_eval]
      have hwire_b : ∀ (y : Fin v → Bool) (b : Bool),
          evalWireVec wNext (bsnoc y b) =
            fun r => if r = q then b else evalWireVec st.wireVar y r := by
        intro y b; funext r
        unfold evalWireVec evalWireOpt
        dsimp only [wNext]
        by_cases hr : r = q
        · subst hr; simp [bsnoc_last]
        · simp only [hr, ↓reduceIte]
          cases st.wireVar r with
          | none => rfl
          | some i => simp [bsnoc_castSucc]
      have hmatch : ∀ (y : Fin v → Bool) (b : Bool),
          ((fun r => if r = q then b else evalWireVec st.wireVar y r) = basisBits idx) ↔
          (b = basisBits idx q ∧
            (evalWireVec st.wireVar y = basisBits idx ∨
             evalWireVec st.wireVar y = basisBits (toggleBasisWire q idx))) := by
        intro y b
        constructor
        · intro heq
          have hq : b = basisBits idx q := by
            have := congrFun heq q; simpa using this
          refine ⟨hq, ?_⟩
          cases hwy : evalWireVec st.wireVar y q == basisBits idx q with
          | true =>
              left; funext r
              by_cases hr : r = q
              · subst hr; exact eq_of_beq hwy
              · have := congrFun heq r; simpa [hr] using this
          | false =>
              right; funext r
              rw [basisBits_toggleBasisWire]; unfold toggleWireBit
              by_cases hr : r = q
              · subst hr; simp only [↓reduceIte]
                cases h1 : evalWireVec st.wireVar y r <;> cases h2 : basisBits idx r <;>
                  simp [h1, h2] at hwy ⊢
              · simp only [hr, ↓reduceIte]
                have := congrFun heq r; simpa [hr] using this
        · rintro ⟨hb, h1 | h2⟩
          · funext r
            by_cases hr : r = q
            · subst hr; simp [hb]
            · simp [hr, congrFun h1 r]
          · funext r
            by_cases hr : r = q
            · subst hr; simp [hb]
            · have hr2 := congrFun h2 r
              rw [basisBits_toggleBasisWire] at hr2; unfold toggleWireBit at hr2
              simp [hr] at hr2 ⊢; exact hr2
      rw [← cubeSum_mul_left, ← cubeSum_add]
      -- Combine the two `b = false / true` sums on the RHS into one `cubeSum` over `y`
      rw [← cubeSum_add]
      congr 1; funext y
      simp only [hwire_b, hpoly_b]
      by_cases hy1 : evalWireVec st.wireVar y = basisBits idx
      · have hy2 : evalWireVec st.wireVar y ≠ basisBits (toggleBasisWire q idx) := fun h =>
          hne_it (basisBits_injective (hy1.symm.trans h))
        have hqval : evalWireOpt (st.wireVar q) y = basisBits idx q := congrFun hy1 q
        rw [ite_eq_left hy1, ite_eq_right hy2, Int.add_zero]
        have hf_iff : ((fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx) ↔
            basisBits idx q = false := by
          rw [hmatch y false]; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hy1⟩⟩
        have ht_iff : ((fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx) ↔
            basisBits idx q = true := by
          rw [hmatch y true]; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hy1⟩⟩
        cases hbq : basisBits idx q with
        | false =>
            have hf1 : (fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx :=
              hf_iff.mpr hbq
            have ht0 : ¬ ((fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx) :=
              fun h => by have := ht_iff.mp h; rw [hbq] at this; cases this
            rw [ite_eq_left hf1, ite_eq_right ht0, Int.add_zero, Bool.and_false, Bool.false_xor]
            exact Int.one_mul _
        | true =>
            have hf0 : ¬ ((fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx) :=
              fun h => by have := hf_iff.mp h; rw [hbq] at this; cases this
            have ht1 : (fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx :=
              ht_iff.mpr hbq
            rw [ite_eq_right hf0, ite_eq_left ht1, Int.zero_add, hqval, hbq, Bool.and_true, bsign_xor]
      · by_cases hy2 : evalWireVec st.wireVar y = basisBits (toggleBasisWire q idx)
        · have hqval : evalWireOpt (st.wireVar q) y = !(basisBits idx q) := by
            have := congrFun hy2 q
            rw [basisBits_toggleBasisWire] at this; unfold toggleWireBit at this
            simpa [evalWireVec] using this
          rw [ite_eq_right hy1, ite_eq_left hy2, Int.mul_zero, Int.zero_add]
          have hf_iff : ((fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx) ↔
              basisBits idx q = false := by
            rw [hmatch y false]; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr hy2⟩⟩
          have ht_iff : ((fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx) ↔
              basisBits idx q = true := by
            rw [hmatch y true]; exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inr hy2⟩⟩
          cases hbq : basisBits idx q with
          | false =>
              have hf1 : (fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx :=
                hf_iff.mpr hbq
              have ht0 : ¬ ((fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx) :=
                fun h => by have := ht_iff.mp h; rw [hbq] at this; cases this
              rw [ite_eq_left hf1, ite_eq_right ht0, Int.add_zero, Bool.and_false, Bool.false_xor]
          | true =>
              have hf0 : ¬ ((fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx) :=
                fun h => by have := hf_iff.mp h; rw [hbq] at this; cases this
              have ht1 : (fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx :=
                ht_iff.mpr hbq
              rw [ite_eq_right hf0, ite_eq_left ht1, Int.zero_add, hqval, hbq, Bool.not_true,
                Bool.false_and, Bool.false_xor]
        · have hf0 : ¬ ((fun r => if r = q then false else evalWireVec st.wireVar y r) = basisBits idx) := by
            intro h; rcases (hmatch y false).mp h with ⟨_, h1 | h2⟩
            · exact hy1 h1
            · exact hy2 h2
          have ht0 : ¬ ((fun r => if r = q then true else evalWireVec st.wireVar y r) = basisBits idx) := by
            intro h; rcases (hmatch y true).mp h with ⟨_, h1 | h2⟩
            · exact hy1 h1
            · exact hy2 h2
          rw [ite_eq_right hy1, ite_eq_right hy2, ite_eq_right hf0, ite_eq_right ht0,
              Int.mul_zero, Int.add_zero]

theorem compileHDiagAcc_sound {n v : Nat} (st : PathCubicState n v) :
    (gs : List (HDiagGate n)) →
    matVecInt (hDiagPathGapMat gs) (pathVec st) = pathVec (compileHDiagAcc st gs)
  | [] => by
      funext idx
      unfold matVecInt hDiagPathGapMat matId compileHDiagAcc
      rw [finSum_eq_single idx (fun l hl => by
        have hil : idx ≠ l := Ne.symm hl; simp [hil])]
      simp only [↓reduceIte, Int.one_mul]
      rfl
  | g :: gs => by
      simp only [hDiagPathGapMat, compileHDiagAcc, matVecInt_mul, stepPathCubic_sound]
      exact compileHDiagAcc_sound (stepPathCubic g st) gs

/-- Transversal Hadamard layer `H^{⊗n}` as a list of `n` `HDiagGate`s. -/
def hadamardAllHDiag (n : Nat) : List (HDiagGate n) :=
  rewriteCircuitToHDiag (hadamardAllCircuit n)

theorem hDiagHCount_hadamardAllHDiag (n : Nat) :
    hDiagHCount (hadamardAllHDiag n) = n := by
  have hrec : ∀ (k : Nat) (hk : k ≤ n),
      hDiagHCount (rewriteCircuitToHDiag (hadamardPrefixCircuit k hk)) = k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [hadamardPrefixCircuit, rewriteCircuitToHDiag_append, hDiagHCount_append,
          ih (Nat.le_of_succ_le hk)]
        rfl
  exact hrec n (Nat.le_refl n)

/-- Universal `CircuitCode n → CubicHypergraph` compiler: compiles `c` (followed by `H^{⊗n}`)
    into an explicit degree-`≤ 3` `F_2` polynomial on `hDiagHCountAcc 0 (rewriteCircuitToHDiag c ++ hadamardAllHDiag n)` variables. -/
def compileCircuitToCubic {n : Nat} (c : CircuitCode n) :
    CubicHypergraph (hDiagHCountAcc 0 (rewriteCircuitToHDiag c ++ hadamardAllHDiag n)) :=
  (compileHDiagAcc (PathCubicState.init n) (rewriteCircuitToHDiag c ++ hadamardAllHDiag n)).poly

theorem compileCircuitToCubic_vars {n : Nat} (c : CircuitCode n) :
    hDiagHCountAcc 0 (rewriteCircuitToHDiag c ++ hadamardAllHDiag n) =
      hDiagHCount (rewriteCircuitToHDiag c) + n := by
  rw [hDiagHCountAcc_eq, Nat.zero_add, hDiagHCount_append, hDiagHCount_hadamardAllHDiag]

theorem compileCircuitToCubic_vars_le {n : Nat} (c : CircuitCode n) :
    hDiagHCountAcc 0 (rewriteCircuitToHDiag c ++ hadamardAllHDiag n) ≤ 2 * c.length + n := by
  rw [compileCircuitToCubic_vars]
  have := hDiagHCount_rewrite_le c
  omega

/-- **Universal `{H, X, Z, CNOT, Toffoli} → Gap-CubicPhase` Reduction (`circuit_reduces_to_cubic_phase_sum`)**:
    for EVERY `c : CircuitCode n`, `evalCircuitMat c 0 0` equals `(1/√2)^{h' + 2n}` times the exact
    integer cubic phase sum `phaseSum (compileCircuitToCubic c).eval`, where `h' = hDiagHCount (rewriteCircuitToHDiag c) ≤ 2 |c|`. -/
theorem circuit_reduces_to_cubic_phase_sum {n : Nat} (c : CircuitCode n) :
    evalCircuitMat c (zeroBasis n) (zeroBasis n) =
      npow invSqrt2Q (hDiagHCount (rewriteCircuitToHDiag c) + 2 * n) *
        intCast (phaseSum (compileCircuitToCubic c).eval) := by
  let gs := rewriteCircuitToHDiag c ++ hadamardAllHDiag n
  have hU_eq : evalCircuitMat c =
      matMul (hadamardCubeQ n) (evalHDiagCircuitMat gs) := by
    dsimp only [gs]
    rw [evalHDiagCircuitMat_append, evalHDiagCircuitMat_rewrite,
        hadamardAllHDiag, evalHDiagCircuitMat_rewrite,
        evalCircuitMat_hadamardAll_eq_hadamardCubeQ,
        ← matMul_assoc, hadamardCubeQ_sq, matMul_id_left]
  have h00 : evalCircuitMat c (zeroBasis n) (zeroBasis n) =
      npow invSqrt2Q n * finSum (fun r : Fin (2 ^ n) => evalHDiagCircuitMat gs r (zeroBasis n)) := by
    rw [hU_eq]
    change finSum (fun r : Fin (2 ^ n) =>
      hadamardCubeQ n (zeroBasis n) r * evalHDiagCircuitMat gs r (zeroBasis n)) = _
    rw [← finSum_mul_left]
    apply finSum_congr; intro r
    rw [hadamardCubeQ_entry, basisBits_zeroBasis]
    have hdot : bitVecDot (fun _ : Fin n => false) (basisBits r) = false := bitVecDot_zero_left _
    rw [hdot, phaseR_false, mul_one]
  rw [h00, evalHDiagCircuitMat_eq_pathGap gs]
  have hsum_scale : finSum (fun r : Fin (2 ^ n) =>
      matScale (npow invSqrt2Q (hDiagHCount gs)) (intCastMat (hDiagPathGapMat gs)) r (zeroBasis n)) =
      npow invSqrt2Q (hDiagHCount gs) *
        intCast (finSum (fun r : Fin (2 ^ n) => hDiagPathGapMat gs r (zeroBasis n))) := by
    simp only [matScale, intCastMat]
    rw [finSum_mul_left, finSum_intCast]
  rw [hsum_scale]
  have hcol : (fun r : Fin (2 ^ n) => hDiagPathGapMat gs r (zeroBasis n)) =
      matVecInt (hDiagPathGapMat gs) (pathVec (PathCubicState.init n)) := by
    funext r; unfold matVecInt
    rw [finSum_eq_single (zeroBasis n) (fun l hl => by
      rw [pathVec_init, ite_eq_right hl, Int.mul_zero])]
    rw [pathVec_init, ite_eq_left rfl, Int.mul_one]
  rw [hcol, compileHDiagAcc_sound (PathCubicState.init n) gs, finSum_pathVec]
  have hh_gs : hDiagHCount gs = hDiagHCount (rewriteCircuitToHDiag c) + n := by
    dsimp only [gs]; rw [hDiagHCount_append, hDiagHCount_hadamardAllHDiag]
  have hexp : hDiagHCount (rewriteCircuitToHDiag c) + 2 * n = n + hDiagHCount gs := by
    rw [hh_gs]; omega
  rw [hexp, npow_add, mul_assoc]
  rfl

/-- **Universal Echo → Pure-Dyadic `Gap-CubicPhase` Reduction (`echo_reduces_to_cubic_phase_sum`)**:
    for EVERY `c : CircuitCode n` and wire `q : Fin n`, `compileCircuitToCubic (echoCircuit c q)`
    has an EVEN Hadamard normalization exponent `2 * (h' + n)`, so the `√2` cancels completely:
    `1 - 2 * bornAcceptProb c q = (1/2)^{h' + n} * phaseSum (compileCircuitToCubic (echoCircuit c q)).eval`! -/
theorem echo_reduces_to_cubic_phase_sum {n : Nat} (c : CircuitCode n) (q : Fin n) :
    1 - (intCast 2 : DyadicQ) * bornAcceptProb c q =
      npow halfQ (hDiagHCount (rewriteCircuitToHDiag c) + n) *
        intCast (phaseSum (compileCircuitToCubic (echoCircuit c q)).eval) := by
  rw [← evalCircuitMat_echoCircuit_eq_one_sub_two_born,
      circuit_reduces_to_cubic_phase_sum (echoCircuit c q),
      hDiagHCount_rewrite_echo]
  have h2e : 2 * hDiagHCount (rewriteCircuitToHDiag c) + 2 * n =
      (hDiagHCount (rewriteCircuitToHDiag c) + n) + (hDiagHCount (rewriteCircuitToHDiag c) + n) := by
    omega
  rw [h2e, npow_add, invSqrt2Q_npow_sq]

/-- **Exact `PromiseBQP` ↔ `Gap-CubicPhase` Integer Threshold Equivalence (`promiseBQP_iff_cubic_phase_gap`)**:
    writing `K := hDiagHCount (rewriteCircuitToHDiag c) + n` and `S := phaseSum (compileCircuitToCubic (echoCircuit c q)).eval`:
    - `bornAcceptProb c q ≥ 2/3  ↔  3 * S ≤ -(2^K)`
    - `bornAcceptProb c q ≤ 1/3  ↔  2^K ≤ 3 * S`. -/
theorem promiseBQP_iff_cubic_phase_gap {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let K := hDiagHCount (rewriteCircuitToHDiag c) + n
    let S := phaseSum (compileCircuitToCubic (echoCircuit c q)).eval
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      3 * S ≤ -((2 ^ K : Nat) : Int)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      ((2 ^ K : Nat) : Int) ≤ 3 * S) := by
  intro K S
  have heq : evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) =
      npow halfQ K * intCast S := by
    rw [evalCircuitMat_echoCircuit_eq_one_sub_two_born]
    exact echo_reduces_to_cubic_phase_sum c q
  have hgap := promiseBQP_iff_echo_amplitude_gap c q
  have h2pow_half : ∀ m : Nat, (intCast ((2 ^ m : Nat) : Int) : DyadicQ) * npow halfQ m = 1 := by
    intro m
    induction m with
    | zero =>
        change (intCast 1 : DyadicQ) * 1 = 1
        rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
          show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]
          exact Quotient.sound (by decide)
        rw [hnp]
        calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
            = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
                ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have h2K : (intCast ((2 ^ K : Nat) : Int) : DyadicQ) * npow halfQ K = 1 := h2pow_half K
  have hpos2K : (0 : DyadicQ) < intCast ((2 ^ K : Nat) : Int) := by
    have hnat : (intCast ((2 ^ K : Nat) : Int) : DyadicQ) = natCast (2 ^ K) := rfl
    rw [hnat]
    exact natCast_pos (Nat.two_pow_pos K)
  have hpos_half : ∀ m : Nat, (0 : DyadicQ) < npow halfQ m := by
    have hhalf_pos : (0 : DyadicQ) < halfQ := by
      have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
        show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
        rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]
        exact Quotient.sound (by decide)
      have h2pos : (0 : DyadicQ) < intCast ((2 : Nat) : Int) := natCast_pos (by decide)
      rcases LinearOrderedCommRing.lt_trichotomy (0 : DyadicQ) halfQ with hlt | heq | hgt
      · exact hlt
      · exfalso
        rw [← heq, mul_zero] at h2h
        have h01 : (0 : DyadicQ) < 1 := LinearOrderedCommRing.zero_lt_one
        rw [← h2h] at h01
        exact LinearOrderedCommRing.lt_irrefl 0 h01
      · exfalso
        have hneg : (0 : DyadicQ) < -halfQ := (neg_pos_iff halfQ).mpr hgt
        have hp : (0 : DyadicQ) < (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) :=
          LinearOrderedCommRing.mul_pos h2pos hneg
        have hneg1 : (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ) = -1 := by
          calc (intCast ((2 : Nat) : Int) : DyadicQ) * (-halfQ)
              = -((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
            _ = -1 := by rw [h2h]
        rw [hneg1] at hp
        have hlt1 : (1 : DyadicQ) < 0 := (neg_pos_iff 1).mp hp
        exact LinearOrderedCommRing.lt_irrefl 0 (LinearOrderedCommRing.lt_trans LinearOrderedCommRing.zero_lt_one hlt1)
    intro m
    induction m with
    | zero => exact LinearOrderedCommRing.zero_lt_one
    | succ k ih =>
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        rw [hnp]
        exact LinearOrderedCommRing.mul_pos ih hhalf_pos
  have hint_le_iff : ∀ a b : Int,
      le (intCast a : DyadicQ) (intCast b : DyadicQ) ↔ a ≤ b := by
    intro a b
    rw [le_iff_sub_nonneg, ← intCast_sub]
    constructor
    · intro h
      have hge : 0 ≤ b - a := by
        cases hba : b - a with
        | ofNat m => exact Int.natCast_nonneg m
        | negSucc m =>
            exfalso
            have hneg : (intCast (Int.negSucc m) : DyadicQ) < 0 := by
              show -(natCast (m + 1) : DyadicQ) < 0
              have hp : (0 : DyadicQ) < natCast (m + 1) := natCast_pos (Nat.succ_pos m)
              rw [← sub_pos_iff, show (0 : DyadicQ) - -(natCast (m + 1) : DyadicQ) = natCast (m + 1) by poly_ring_r]
              exact hp
            rw [hba] at h
            exact not_le_of_lt_ord hneg h
      exact Int.le_of_sub_nonneg hge
    · intro hab
      cases hba : b - a with
      | ofNat m =>
          cases m with
          | zero => exact le_refl 0
          | succ m => exact Or.inl (natCast_pos (Nat.succ_pos m))
      | negSucc m =>
          have hge : 0 ≤ b - a := Int.sub_nonneg.mpr hab
          rw [hba] at hge
          exact absurd hge (by intro h; cases h)
  have hmul_S : (intCast ((2 ^ K : Nat) : Int) : DyadicQ) *
      (intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n)) =
      intCast (3 * S) := by
    rw [heq, intCast_mul]
    calc (intCast ((2 ^ K : Nat) : Int) : DyadicQ) * (intCast 3 * (npow halfQ K * intCast S))
        = intCast 3 * (((intCast ((2 ^ K : Nat) : Int) : DyadicQ) * npow halfQ K) * intCast S) := by poly_ring_r
      _ = intCast 3 * intCast S := by rw [h2K, one_mul]
  constructor
  · rw [hgap.1]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left_ord (Or.inl hpos2K) h
      rw [hmul_S] at hm
      have hneg : (intCast ((2 ^ K : Nat) : Int) : DyadicQ) * (-1) = intCast (-((2 ^ K : Nat) : Int)) := by
        rw [intCast_neg]; poly_ring_r
      rw [hneg] at hm
      exact (hint_le_iff _ _).mp hm
    · intro h
      have hm := mul_le_mul_of_nonneg_left_ord (Or.inl (hpos_half K)) ((hint_le_iff _ _).mpr h)
      have hneg : (intCast ((2 ^ K : Nat) : Int) : DyadicQ) * (-1) = intCast (-((2 ^ K : Nat) : Int)) := by
        rw [intCast_neg]; poly_ring_r
      rw [← hneg, ← hmul_S] at hm
      have hl : npow halfQ K * (intCast ((2 ^ K : Nat) : Int) * (intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n))) =
          intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) := by
        rw [← mul_assoc, mul_comm (npow halfQ K), h2K, one_mul]
      have hr : npow halfQ K * (intCast ((2 ^ K : Nat) : Int) * (-1)) = -1 := by
        rw [← mul_assoc, mul_comm (npow halfQ K), h2K, one_mul]
      rw [hl, hr] at hm
      exact hm
  · rw [hgap.2]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left_ord (Or.inl hpos2K) h
      rw [hmul_S, mul_one] at hm
      exact (hint_le_iff _ _).mp hm
    · intro h
      have hm := mul_le_mul_of_nonneg_left_ord (Or.inl (hpos_half K)) ((hint_le_iff _ _).mpr h)
      rw [← hmul_S] at hm
      have hl : npow halfQ K * (intCast ((2 ^ K : Nat) : Int) * (intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n))) =
          intCast 3 * evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) := by
        rw [← mul_assoc, mul_comm (npow halfQ K), h2K, one_mul]
      have hr : npow halfQ K * intCast ((2 ^ K : Nat) : Int) = 1 := by
        rw [mul_comm, h2K]
      rw [hl, hr] at hm
      exact hm

/-! ### Section 4: Part 3 — Aaronson–Ambainis `PromiseBQP`-Completeness of Explicit `k`-Fold White-Box Forrelation -/

/-- Explicit degree-`≤ 3`, `≤ 3`-junta phase gate on `m` wires (`const0`, `Z`, `CZ`, `CCZ`). -/
inductive Junta3Gate (m : Nat) where
  | const0
  | z (a : Fin m)
  | cz (a b : Fin m)
  | ccz (a b c : Fin m)
  deriving DecidableEq

/-- Classical Boolean evaluation of a `Junta3Gate m` on big-endian wire assignments `Fin m → Bool`. -/
def Junta3Gate.eval {m : Nat} : Junta3Gate m → (Fin m → Bool) → Bool
  | .const0, _ => false
  | .z a, x => x a
  | .cz a b, x => x a && x b
  | .ccz a b c, x => x a && x b && x c

/-- Unnormalized integer `k`-fold Forrelation matrix
    `W_m · D_{f_k} · W_m · ⋯ · D_{f_1} · W_m` (`f_1` at head acts first). -/
def kForrWalshMat {m : Nat} : List ((Fin m → Bool) → Bool) → Mat (2 ^ m) (2 ^ m) Int
  | [] => walshMat m
  | f :: fs => matMul (kForrWalshMat fs) (matMul (diagBasisIntMat f) (walshMat m))

/-- Normalized `DyadicQ` `k`-fold Forrelation unitary
    `H^{⊗m} · D_{f_k} · H^{⊗m} · ⋯ · D_{f_1} · H^{⊗m}` (`f_1` at head acts first). -/
def kForrMat {m : Nat} : List ((Fin m → Bool) → Bool) → Mat (2 ^ m) (2 ^ m) DyadicQ
  | [] => hadamardCubeQ m
  | f :: fs => matMul (kForrMat fs) (matMul (diagBasisQ f) (hadamardCubeQ m))

/-- Exact `k`-fold Forrelation amplitude `Φ(f_1, …, f_k) = ⟨0^m | kForrMat fs | 0^m⟩ ∈ DyadicQ`. -/
def kForrAmplitude {m : Nat} (fs : List ((Fin m → Bool) → Bool)) : DyadicQ :=
  kForrMat fs (zeroBasis m) (zeroBasis m)

/-- Exact `k`-fold Forrelation amplitude of an explicit list of `Junta3Gate m` phase gates. -/
def kForrJuntaAmplitude {m : Nat} (gs : List (Junta3Gate m)) : DyadicQ :=
  kForrAmplitude (gs.map Junta3Gate.eval)

/-- Exact `2`-Forrelation amplitude `Φ(f, g) = (1/√2)^{3m} ∑_{x, y} (-1)^{f(x) ⊕ x·y ⊕ g(y)}`. -/
def twoForrAmplitude {m : Nat} (f g : (Fin m → Bool) → Bool) : DyadicQ :=
  npow invSqrt2Q (3 * m) * intCast (phaseSum (forrelationPhase f g))

theorem kForrMat_eq_walsh {m : Nat} (fs : List ((Fin m → Bool) → Bool)) :
    kForrMat fs =
      matScale (npow invSqrt2Q ((fs.length + 1) * m)) (intCastMat (kForrWalshMat fs)) := by
  induction fs with
  | nil =>
      simp only [kForrMat, kForrWalshMat, List.length_nil, Nat.zero_add, Nat.one_mul]
      funext i j
      unfold hadamardCubeQ matScale intCastMat walshMat
      rw [phaseR_eq_intCast]
      have hphase : (phaseR (bitVecDot (decodeBits i) (decodeBits j)) : Int) =
          bsign (bitVecDot (decodeBits i) (decodeBits j)) := by
        cases bitVecDot (decodeBits i) (decodeBits j) <;> rfl
      rw [hphase]
  | cons f fs ih =>
      simp only [kForrMat, kForrWalshMat, List.length_cons]
      rw [ih, diagBasisQ]
      have hH : hadamardCubeQ m = matScale (npow invSqrt2Q m) (intCastMat (walshMat m)) := by
        funext i j; unfold hadamardCubeQ matScale intCastMat walshMat
        rw [phaseR_eq_intCast]
        have hphase : (phaseR (bitVecDot (decodeBits i) (decodeBits j)) : Int) =
            bsign (bitVecDot (decodeBits i) (decodeBits j)) := by
          cases bitVecDot (decodeBits i) (decodeBits j) <;> rfl
        rw [hphase]
      rw [hH, matMul_scale_right, matMul_scale_left, matMul_scale_right,
          ← intCastMat_mul, ← intCastMat_mul]
      funext i j; simp only [matScale]
      have hexp : (fs.length + 1 + 1) * m = (fs.length + 1) * m + m := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hexp, npow_add, mul_assoc]

/-- Exact alignment between `kForrAmplitude [f, g]` and `twoForrAmplitude f g`. -/
theorem kForrAmplitude_two_eq_twoForr {m : Nat} (f g : (Fin m → Bool) → Bool) :
    kForrAmplitude [f, g] = twoForrAmplitude f g := by
  simp only [kForrAmplitude, kForrMat, twoForrAmplitude]
  rw [diagBasisQ_eq_diagPhaseQ, diagBasisQ_eq_diagPhaseQ,
      ← matMul_assoc, ← matMul_assoc]
  have h0 : zeroBasis m = zeroIdx m := rfl
  rw [h0, two_sandwich_cubic_forrelation (fun x => f (revBits x)) (fun y => g (revBits y))]
  congr 2
  have hrev_inv : ∀ z : Fin (m + m) → Bool,
      appendVec (revBits (splitLeft z)) (revBits (splitRight z)) =
        fun k : Fin (m + m) =>
          if h : k.val < m then z (Fin.castAdd m (⟨k.val, h⟩ : Fin m).rev)
          else z (Fin.natAdd m (⟨k.val - m, by omega⟩ : Fin m).rev) := by
    intro z; funext k
    unfold appendVec revBits splitLeft splitRight
    rfl
  let σ : (Fin (m + m) → Bool) → (Fin (m + m) → Bool) :=
    fun z => appendVec (revBits (splitLeft z)) (revBits (splitRight z))
  have hσ_inv : ∀ z : Fin (m + m) → Bool, σ (σ z) = z := by
    intro z
    dsimp only [σ]
    rw [splitLeft_appendVec, splitRight_appendVec, revBits_involutive, revBits_involutive]
    funext k
    unfold appendVec splitLeft splitRight Fin.castAdd Fin.natAdd
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceDIte]
      congr 1
    · simp only [hk, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  have hσ_eval : ∀ z : Fin (m + m) → Bool,
      forrelationPhase (fun x => f (revBits x)) (fun y => g (revBits y)) z =
        forrelationPhase f g (σ z) := by
    intro z
    unfold forrelationPhase; dsimp only [σ]
    rw [splitLeft_appendVec, splitRight_appendVec, bitVecDot_revBits]
  unfold phaseSum
  have hcongr : (fun z => bsign (forrelationPhase (fun x => f (revBits x)) (fun y => g (revBits y)) z)) =
      (fun z => bsign (forrelationPhase f g (σ z))) := funext (fun z => by rw [hσ_eval])
  rw [hcongr]
  exact cubeSum_involution σ hσ_inv (fun z => bsign (forrelationPhase f g z))

theorem diagBasisQ_false (m : Nat) :
    diagBasisQ (fun _ : Fin m → Bool => false) = matId (2 ^ m) := by
  rw [diagBasisQ_eq_diagPhaseQ]
  exact diagPhaseMat_false

/-- **Monoid Composition Law for `k`-Fold Forrelation (`kForrMat_append_const0`)**:
    inserting one constant-`false` separator between `fs1` and `fs2` implements exact matrix
    multiplication `kForrMat (fs1 ++ [false] ++ fs2) = matMul (kForrMat fs2) (kForrMat fs1)`! -/
theorem kForrMat_append_const0 {m : Nat} (fs1 fs2 : List ((Fin m → Bool) → Bool)) :
    kForrMat (fs1 ++ [fun _ => false] ++ fs2) = matMul (kForrMat fs2) (kForrMat fs1) := by
  induction fs1 with
  | nil =>
      simp only [List.nil_append, List.singleton_append, kForrMat, diagBasisQ_false, matMul_id_left]
  | cons f rest ih =>
      simp only [List.cons_append, kForrMat]
      rw [ih, matMul_assoc]

/-- Identity block: `kForrMat [false] = matId (2^m)`. -/
theorem kForrMat_const0 (m : Nat) :
    kForrMat [fun _ : Fin m → Bool => false] = matId (2 ^ m) := by
  simp only [kForrMat, diagBasisQ_false, matMul_id_left, hadamardCubeQ_sq]

/-- Diagonal block: `kForrMat [false, f, false] = diagBasisQ f`. -/
theorem kForrMat_diag_block {m : Nat} (f : (Fin m → Bool) → Bool) :
    kForrMat [fun _ => false, f, fun _ => false] = diagBasisQ f := by
  simp only [kForrMat, diagBasisQ_false, matMul_id_left, ← matMul_assoc, hadamardCubeQ_sq]
  rw [matMul_assoc, hadamardCubeQ_sq, matMul_id_right]

/-! #### Aaronson–Ambainis 2-Qubit Hadamard-Swap Gadget `(H^{⊗m} CZ_{ab})^3 H^{⊗m} = SWAP_{ab} H_a H_b` -/

/-- Wire swap on `Fin m → Bool` exchanging coordinates `a` and `b`. -/
def swapWireBits {m : Nat} (a b : Fin m) (x : Fin m → Bool) : Fin m → Bool :=
  fun q => if q = a then x b else if q = b then x a else x q

theorem swapWireBits_involutive {m : Nat} (a b : Fin m) (x : Fin m → Bool) :
    swapWireBits a b (swapWireBits a b x) = x := by
  funext q; unfold swapWireBits
  by_cases ha : q = a
  · subst ha; by_cases hab : q = b
    · subst hab; simp
    · simp [Ne.symm hab]
  · by_cases hb : q = b
    · subst hb; simp [ha]
    · simp [ha, hb]

/-- Computational basis index swap exchanging wires `a` and `b`. -/
def swapBasisIdx {m : Nat} (a b : Fin m) (idx : Fin (2 ^ m)) : Fin (2 ^ m) :=
  basisIndex (swapWireBits a b (basisBits idx))

theorem swapBasisIdx_involutive {m : Nat} (a b : Fin m) (idx : Fin (2 ^ m)) :
    swapBasisIdx a b (swapBasisIdx a b idx) = idx := by
  unfold swapBasisIdx
  rw [basisBits_basisIndex, swapWireBits_involutive, basisIndex_basisBits]

/-- `2^m × 2^m` `SWAP(a, b)` permutation matrix in `DyadicQ`. -/
def swapBasisMat {m : Nat} (a b : Fin m) : Mat (2 ^ m) (2 ^ m) DyadicQ :=
  intCastMat (involIntMat (swapBasisIdx a b))

private theorem phaseSum_cz_shift_eval {m : Nat} {a b : Fin m} (hab : a ≠ b)
    (d : Fin m → Bool) (hout : ∀ q : Fin m, q ≠ a → q ≠ b → d q = false) :
    2 * phaseSum (fun x : Fin m → Bool => xor (x a && x b) (bitVecDot x d)) =
      bsign (d a && d b) * (2 ^ m : Int) := by
  let P : (Fin m → Bool) → Bool := fun x => xor (x a && x b) (bitVecDot x d)
  have hP_eq : ∀ x : Fin m → Bool,
      P x = xor (x a && x b) (xor (x a && d a) (x b && d b)) := by
    intro x; dsimp only [P]
    have hdot : bitVecDot x d = xor (x a && d a) (x b && d b) := by
      unfold bitVecDot
      have hsplit : (fun q : Fin m => x q && d q) =
          (fun q : Fin m => xor (if q = a then x a && d a else false)
            (if q = b then x b && d b else false)) := by
        funext q
        by_cases hqa : q = a
        · subst hqa; simp [hab]
        · by_cases hqb : q = b
          · subst hqb; simp [hqa]
          · simp [hqa, hqb, hout q hqa hqb]
      rw [hsplit, finXor_xor, finXor_single, finXor_single]
    rw [hdot]
  let fa : (Fin m → Bool) → (Fin m → Bool) := fun x => toggleWireBit x a
  let fb : (Fin m → Bool) → (Fin m → Bool) := fun x => toggleWireBit x b
  let fab : (Fin m → Bool) → (Fin m → Bool) := fun x => toggleWireBit (toggleWireBit x a) b
  have hfa : ∀ x, fa (fa x) = x := fun x => toggleWireBit_involutive x a
  have hfb : ∀ x, fb (fb x) = x := fun x => toggleWireBit_involutive x b
  have hfab_comm : ∀ x, toggleWireBit (toggleWireBit x a) b = toggleWireBit (toggleWireBit x b) a := by
    intro x; funext q; unfold toggleWireBit
    by_cases hqa : q = a
    · subst hqa; simp [hab]
    · by_cases hqb : q = b
      · subst hqb; simp [hqa]
      · simp [hqa, hqb]
  have hfab : ∀ x, fab (fab x) = x := by
    intro x; dsimp only [fab]
    rw [hfab_comm (toggleWireBit (toggleWireBit x a) b), toggleWireBit_involutive, toggleWireBit_involutive]
  have h4 : 4 * phaseSum P =
      cubeSum (fun x : Fin m → Bool =>
        bsign (P x) + bsign (P (fa x)) + bsign (P (fb x)) + bsign (P (fab x))) := by
    have h1 := cubeSum_involution fa hfa (fun x => bsign (P x))
    have h2 := cubeSum_involution fb hfb (fun x => bsign (P x))
    have h3 := cubeSum_involution fab hfab (fun x => bsign (P x))
    unfold phaseSum
    rw [cubeSum_add, cubeSum_add, cubeSum_add, h1, h2, h3]
    omega
  have hpt : ∀ x : Fin m → Bool,
      bsign (P x) + bsign (P (fa x)) + bsign (P (fb x)) + bsign (P (fab x)) =
        2 * bsign (d a && d b) := by
    intro x
    rw [hP_eq x, hP_eq (fa x), hP_eq (fb x), hP_eq (fab x)]
    have hfa_a : fa x a = !(x a) := by simp [fa, toggleWireBit]
    have hfa_b : fa x b = x b := by simp [fa, toggleWireBit, Ne.symm hab]
    have hfb_a : fb x a = x a := by simp [fb, toggleWireBit, hab]
    have hfb_b : fb x b = !(x b) := by simp [fb, toggleWireBit]
    have hfab_a : fab x a = !(x a) := by simp [fab, toggleWireBit, hab]
    have hfab_b : fab x b = !(x b) := by simp [fab, toggleWireBit, Ne.symm hab]
    rw [hfa_a, hfa_b, hfb_a, hfb_b, hfab_a, hfab_b]
    cases x a <;> cases x b <;> cases d a <;> cases d b <;> rfl
  have hsum_const : cubeSum (fun _ : Fin m → Bool => 2 * bsign (d a && d b)) =
      (2 * bsign (d a && d b)) * (2 ^ m : Int) := by
    have h1 : (fun _ : Fin m → Bool => 2 * bsign (d a && d b)) =
        (fun _ => (2 * bsign (d a && d b)) * bsign false) := by funext _; simp [bsign]
    rw [h1, cubeSum_mul_left]
    change (2 * bsign (d a && d b)) * phaseSum (fun _ : Fin m → Bool => false) = _
    rw [phaseSum_const_false m]
  have heq4 : 4 * phaseSum P = 2 * (bsign (d a && d b) * (2 ^ m : Int)) := by
    rw [h4, show (fun x => bsign (P x) + bsign (P (fa x)) + bsign (P (fb x)) + bsign (P (fab x))) =
      (fun _ => 2 * bsign (d a && d b)) from funext hpt, hsum_const, Int.mul_assoc]
  change 2 * phaseSum P = _
  omega

/-- Exact closed-form matrix of `H^{⊗m} · CZ_{a, b} · H^{⊗m}` for arbitrary `m` and `a ≠ b`:
    supported strictly on basis pairs agreeing outside `{a, b}`, with entries
    `±1/2 = halfQ * (-1)^{(i_a ⊕ j_a) ∧ (i_b ⊕ j_b)}`. -/
theorem hadamardCubeQ_cz_hadamardCubeQ {m : Nat} {a b : Fin m} (hab : a ≠ b) (i j : Fin (2 ^ m)) :
    matMul (hadamardCubeQ m) (matMul (diagBasisQ (fun x => x a && x b)) (hadamardCubeQ m)) i j =
      if ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q then
        halfQ * phaseR (xor (basisBits i a) (basisBits j a) && xor (basisBits i b) (basisBits j b))
      else 0 := by
  have hsum_eq :
      matMul (hadamardCubeQ m) (matMul (diagBasisQ (fun x => x a && x b)) (hadamardCubeQ m)) i j =
        npow halfQ m *
          intCast (phaseSum (fun x : Fin m → Bool =>
            xor (x a && x b) (bitVecDot x (vecXor (basisBits i) (basisBits j))))) := by
    change finSum (fun l : Fin (2 ^ m) =>
      hadamardCubeQ m i l *
        matMul (diagBasisQ (fun x => x a && x b)) (hadamardCubeQ m) l j) = _
    have hdiag_l : ∀ l : Fin (2 ^ m),
        matMul (diagBasisQ (fun x => x a && x b)) (hadamardCubeQ m) l j =
          phaseR (basisBits l a && basisBits l b) * hadamardCubeQ m l j := by
      intro l
      rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left]
      rw [← basisBits_eq_rev_decodeBits l]
    have hterm : ∀ l : Fin (2 ^ m),
        hadamardCubeQ m i l * matMul (diagBasisQ (fun x => x a && x b)) (hadamardCubeQ m) l j =
          npow halfQ m *
            phaseR (xor (basisBits l a && basisBits l b)
              (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j)))) := by
      intro l
      rw [hdiag_l l, hadamardCubeQ_entry, hadamardCubeQ_entry,
          bitVecDot_xor_right, bitVecDot_comm (basisBits l) (basisBits i),
          phaseR_xor, phaseR_xor, ← invSqrt2Q_npow_sq]
      poly_ring_r
    rw [finSum_congr hterm, finSum_mul_left]
    congr 1
    have hfin_cube : finSum (fun l : Fin (2 ^ m) =>
        (phaseR (xor (basisBits l a && basisBits l b)
          (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j)))) : DyadicQ)) =
        intCast (phaseSum (fun x : Fin m → Bool =>
          xor (x a && x b) (bitVecDot x (vecXor (basisBits i) (basisBits j))))) := by
      have hcast : (fun l : Fin (2 ^ m) =>
          (phaseR (xor (basisBits l a && basisBits l b)
            (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j)))) : DyadicQ)) =
          (fun l : Fin (2 ^ m) =>
            (intCast (bsign (xor (basisBits l a && basisBits l b)
              (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j))))) : DyadicQ)) :=
        funext (fun l => phaseR_eq_intCast _)
      rw [hcast, ← finSum_intCast]
      congr 1
      unfold phaseSum
      rw [cubeSum_eq_finSum (R := Int)]
      let π : Fin (2 ^ m) → Fin (2 ^ m) := fun l => encodeBits (basisBits l)
      let τ : Fin (2 ^ m) → Fin (2 ^ m) := fun k => basisIndex (decodeBits k)
      have hcongr : (fun l : Fin (2 ^ m) =>
          bsign (xor (basisBits l a && basisBits l b)
            (bitVecDot (basisBits l) (vecXor (basisBits i) (basisBits j))))) =
          (fun l : Fin (2 ^ m) =>
            bsign (xor (decodeBits (π l) a && decodeBits (π l) b)
              (bitVecDot (decodeBits (π l)) (vecXor (basisBits i) (basisBits j))))) := by
        funext l; dsimp only [π]; rw [decodeBits_encodeBits]
      rw [hcongr]
      have hbij := finSum_bijection (R := Int) π τ
        (fun l => by dsimp only [π, τ]; rw [decodeBits_encodeBits, basisIndex_basisBits])
        (fun k => by dsimp only [π, τ]; rw [basisBits_basisIndex, encodeBits_decodeBits])
        (fun idx => bsign (xor (decodeBits idx a && decodeBits idx b)
          (bitVecDot (decodeBits idx) (vecXor (basisBits i) (basisBits j)))))
      exact hbij
    rw [hfin_cube]
  rw [hsum_eq]
  let d : Fin m → Bool := vecXor (basisBits i) (basisBits j)
  by_cases hagree : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q
  · rw [ite_eq_left hagree]
    have hout : ∀ q : Fin m, q ≠ a → q ≠ b → d q = false := by
      intro q hqa hqb; dsimp only [d, vecXor]; rw [hagree q hqa hqb]; cases basisBits j q <;> rfl
    have h2S := phaseSum_cz_shift_eval hab d hout
    have h2pow_half_all : ∀ r : Nat, (intCast ((2 ^ r : Nat) : Int) : DyadicQ) * npow halfQ r = 1 := by
      intro r
      induction r with
      | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
      | succ k ih =>
          rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
          have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
          have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
            show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
            rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
          rw [hnp]
          calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
              = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
                  ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
            _ = 1 := by rw [ih, h2h, one_mul]
    have h2pow_half : (intCast ((2 ^ m : Nat) : Int) : DyadicQ) * npow halfQ m = 1 := h2pow_half_all m
    have h2h : (intCast 2 : DyadicQ) * halfQ = 1 := by
      show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
      rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
    have hcast : (intCast (2 * phaseSum (fun x => xor (x a && x b) (bitVecDot x d))) : DyadicQ) =
        intCast (bsign (d a && d b) * ((2 ^ m : Nat) : Int)) := congrArg intCast h2S
    rw [intCast_mul, intCast_mul, ← phaseR_eq_intCast] at hcast
    calc npow halfQ m * intCast (phaseSum (fun x => xor (x a && x b) (bitVecDot x d)))
        = halfQ * (npow halfQ m * (intCast 2 * intCast (phaseSum (fun x => xor (x a && x b) (bitVecDot x d))))) := by
            calc _ = (intCast 2 * halfQ) * (npow halfQ m * intCast (phaseSum (fun x => xor (x a && x b) (bitVecDot x d)))) := by
                      rw [h2h, one_mul]
              _ = _ := by poly_ring_r
      _ = halfQ * (npow halfQ m * (phaseR (d a && d b) * intCast ((2 ^ m : Nat) : Int))) := by rw [hcast]
      _ = halfQ * (phaseR (d a && d b) * ((intCast ((2 ^ m : Nat) : Int) : DyadicQ) * npow halfQ m)) := by poly_ring_r
      _ = halfQ * phaseR (d a && d b) := by rw [h2pow_half, mul_one]
  · rw [ite_eq_right hagree]
    have hex : ∃ q : Fin m, q ≠ a ∧ q ≠ b ∧ d q = true := by
      have hdec : ¬ (∀ q : Fin m, (q ≠ a → q ≠ b → basisBits i q = basisBits j q)) := hagree
      -- Constructive search over `Fin m` via `List.finRange` (zero `Classical.choice`!)
      let p : Fin m → Bool := fun q => decide (q ≠ a) && decide (q ≠ b) && decide (basisBits i q ≠ basisBits j q)
      have hnotall : ¬ (∀ q : Fin m, p q = false) := by
        intro hall; apply hdec; intro q hqa hqb
        have hpq := hall q
        dsimp only [p] at hpq
        by_cases heq : basisBits i q = basisBits j q
        · exact heq
        · simp [hqa, hqb, heq] at hpq
      have hfind : ∀ (L : List (Fin m)), (¬ ∀ q ∈ L, p q = false) → ∃ q ∈ L, p q = true := by
        intro L
        induction L with
        | nil => intro hn; exfalso; exact hn (fun _ h => nomatch h)
        | cons x xs ih =>
            intro hn
            cases hpx : p x with
            | true => exact ⟨x, List.mem_cons_self .., hpx⟩
            | false =>
                have hxs : ¬ ∀ q ∈ xs, p q = false := fun hall => hn (fun q hq => by
                  rcases List.mem_cons.mp hq with rfl | hmem
                  · exact hpx
                  · exact hall q hmem)
                obtain ⟨q, hqm, hpq⟩ := ih hxs
                exact ⟨q, List.mem_cons_of_mem x hqm, hpq⟩
      obtain ⟨q, _, hpq⟩ := hfind (List.finRange m) (fun hall => hnotall (fun q => hall q (List.mem_finRange q)))
      dsimp only [p] at hpq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpq
      refine ⟨q, hpq.1.1, hpq.1.2, ?_⟩
      dsimp only [d, vecXor]
      cases h1 : basisBits i q <;> cases h2 : basisBits j q
      · exact absurd (h1.trans h2.symm) hpq.2
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) hpq.2
    obtain ⟨q, hqa, hqb, hdq⟩ := hex
    have hzero : phaseSum (fun x : Fin m → Bool => xor (x a && x b) (bitVecDot x d)) = 0 := by
      apply phaseSum_eq_zero_of_shift_flip (singleMask q)
      intro x
      have hxa : vecXor x (singleMask q) a = x a := by
        unfold vecXor singleMask; simp [Ne.symm hqa]
      have hxb : vecXor x (singleMask q) b = x b := by
        unfold vecXor singleMask; simp [Ne.symm hqb]
      rw [hxa, hxb, bitVecDot_xor_left, bitVecDot_singleMask_left, hdq]
      cases (x a && x b) <;> cases bitVecDot x d <;> rfl
    rw [hzero, intCast_zero, mul_zero]

private theorem finSum_quad_distinct {N : Nat} {R : Type} [CommRingOps R]
    {a b c d : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {f : Fin N → R} (hz : ∀ k : Fin N, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = 0) :
    finSum f = f a + f b + f c + f d := by
  have hdecomp : ∀ k : Fin N, f k =
      ((if k = a then f a else 0) + (if k = b then f b else 0)) +
      ((if k = c then f c else 0) + (if k = d then f d else 0)) := by
    intro k
    by_cases ha : k = a
    · subst ha; simp [hab, hac, had, add_zero]
    · by_cases hb : k = b
      · subst hb; simp [ha, hbc, hbd, zero_add, add_zero]
      · by_cases hc : k = c
        · subst hc; simp [ha, hb, hcd, zero_add, add_zero]
        · by_cases hd : k = d
          · subst hd; simp [ha, hb, hc, zero_add]
          · simp [ha, hb, hc, hd, hz k ha hb hc hd, add_zero]
  rw [finSum_congr hdecomp, finSum_add, finSum_add, finSum_add,
      finSum_single, finSum_single, finSum_single, finSum_single]
  poly_ring_r

/-- **Aaronson–Ambainis 2-Qubit Hadamard-Isolation Gadget (`kForrMat_cz_triple`)**:
    for ANY `m : Nat` and distinct wires `a ≠ b : Fin m`,
    `H^{⊗m} · CZ_{a,b} · H^{⊗m} · CZ_{a,b} · H^{⊗m} · CZ_{a,b} · H^{⊗m} = SWAP(a, b) · H_a · H_b`! -/
theorem kForrMat_cz_triple {m : Nat} {a b : Fin m} (hab : a ≠ b) :
    kForrMat [fun x : Fin m → Bool => x a && x b,
              fun x : Fin m → Bool => x a && x b,
              fun x : Fin m → Bool => x a && x b] =
      matMul (swapBasisMat a b) (matMul (evalGateMat (.hadamard a)) (evalGateMat (.hadamard b))) := by
  let cz : (Fin m → Bool) → Bool := fun x => x a && x b
  let G : Mat (2 ^ m) (2 ^ m) DyadicQ :=
    matMul (hadamardCubeQ m) (matMul (diagBasisQ cz) (hadamardCubeQ m))
  have hlhs_decomp : kForrMat [cz, cz, cz] = matMul G (matMul (diagBasisQ cz) G) := by
    simp only [kForrMat]; dsimp only [G]
    simp only [matMul_assoc]
  rw [hlhs_decomp]
  have hdiag_G : ∀ l j : Fin (2 ^ m),
      matMul (diagBasisQ cz) G l j = phaseR (basisBits l a && basisBits l b) * G l j := by
    intro l j
    rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left]
    rw [← basisBits_eq_rev_decodeBits l]
  -- Evaluate the RHS `(SWAP(a,b) · H_a · H_b)_{i, j}` in closed form
  have hrhs_entry : ∀ i j : Fin (2 ^ m),
      matMul (swapBasisMat a b) (matMul (evalGateMat (.hadamard a)) (evalGateMat (.hadamard b))) i j =
        if ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q then
          halfQ * phaseR (xor (basisBits i b && basisBits j a) (basisBits i a && basisBits j b))
        else 0 := by
    intro i j
    let s := swapBasisIdx a b i
    have hsw : matMul (swapBasisMat a b)
        (matMul (evalGateMat (.hadamard a)) (evalGateMat (.hadamard b))) i j =
        matMul (evalGateMat (.hadamard a)) (evalGateMat (.hadamard b)) s j := by
      unfold matMul swapBasisMat intCastMat involIntMat
      rw [finSum_eq_single s]
      · dsimp only [s]; rw [swapBasisIdx_involutive, ite_eq_left rfl, intCast_one, one_mul]
      · intro l hl
        have hne : i ≠ swapBasisIdx a b l := fun h => hl (by dsimp only [s]; rw [h, swapBasisIdx_involutive])
        rw [ite_eq_right hne, intCast_zero, zero_mul]
    rw [hsw]
    have hEntryH : ∀ (q : Fin m) (u v : Fin (2 ^ m)), evalGateMat (.hadamard q) u v =
        if u = v then invSqrt2Q * phaseR (basisBits u q)
        else if u = toggleBasisWire q v then invSqrt2Q else 0 := by
      intro q u v
      unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
      simp only [GateCode.isHadamard, ↓reduceIte]
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte]
        exact congrArg (invSqrt2Q * ·) (phaseR_eq_intCast (basisBits u q)).symm
      · simp only [huv, ↓reduceIte]
        by_cases ht : u = toggleBasisWire q v
        · simp only [ht, ↓reduceIte, intCast_one, mul_one]; rfl
        · simp only [ht, ↓reduceIte, intCast_zero, mul_zero]
    have hHb : ∀ (u v : Fin (2 ^ m)),
        matMul (evalGateMat (.hadamard a)) (evalGateMat (.hadamard b)) u v =
          if ∀ q : Fin m, q ≠ a → q ≠ b → basisBits u q = basisBits v q then
            halfQ * phaseR (xor (basisBits u a && basisBits v a) (basisBits u b && basisBits v b))
          else 0 := by
      intro u v
      change finSum (fun l => evalGateMat (.hadamard a) u l * evalGateMat (.hadamard b) l v) = _
      have hsupp : ∀ l : Fin (2 ^ m), l ≠ u → l ≠ toggleBasisWire a u →
          evalGateMat (.hadamard a) u l * evalGateMat (.hadamard b) l v = 0 := by
        intro l hlu hlt
        rw [hEntryH a u l, ite_eq_right (Ne.symm hlu),
            ite_eq_right (fun h => hlt (by rw [h, toggleBasisWire_involutive])), zero_mul]
      rw [finSum_pair_distinct (toggleBasisWire_ne a u).symm hsupp]
      rw [hEntryH a u u, ite_eq_left rfl,
          hEntryH a u (toggleBasisWire a u), ite_eq_right (toggleBasisWire_ne a u).symm,
          ite_eq_left (toggleBasisWire_involutive a u).symm,
          hEntryH b u v, hEntryH b (toggleBasisWire a u) v]
      by_cases hagree : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits u q = basisBits v q
      · rw [ite_eq_left hagree]
        have hba : basisBits (toggleBasisWire a u) a = !(basisBits u a) := by
          rw [basisBits_toggleBasisWire]; simp [toggleWireBit]
        have hbb : basisBits (toggleBasisWire a u) b = basisBits u b := by
          rw [basisBits_toggleBasisWire]; simp [toggleWireBit, Ne.symm hab]
        by_cases ha_eq : basisBits u a = basisBits v a
        · have hne2 : toggleBasisWire a u ≠ v := fun h => by
            have := congrFun (congrArg basisBits h) a
            rw [hba, ha_eq] at this; cases hbv : basisBits v a <;> rw [hbv] at this <;> cases this
          have hne3 : toggleBasisWire a u ≠ toggleBasisWire b v := fun h => by
            have := congrFun (congrArg basisBits h) a
            rw [hba, basisBits_toggleBasisWire] at this; simp only [toggleWireBit, hab, ↓reduceIte] at this
            rw [ha_eq] at this; cases hbv : basisBits v a <;> rw [hbv] at this <;> cases this
          rw [ite_eq_right hne2, ite_eq_right hne3, mul_zero, add_zero]
          by_cases hb_eq : basisBits u b = basisBits v b
          · have huv : u = v := basisBits_injective (funext fun q => by
              by_cases hqa : q = a
              · subst hqa; exact ha_eq
              · by_cases hqb : q = b
                · subst hqb; exact hb_eq
                · exact hagree q hqa hqb)
            rw [ite_eq_left huv, ← invSqrt2Q_sq, phaseR_xor]
            have h1 : (basisBits u a && basisBits v a) = basisBits u a := by
              rw [← ha_eq]; cases basisBits u a <;> rfl
            have h2 : (basisBits u b && basisBits v b) = basisBits u b := by
              rw [← hb_eq]; cases basisBits u b <;> rfl
            rw [h1, h2]; poly_ring_r
          · have huv : u ≠ v := fun h => hb_eq (by rw [h])
            have htog : u = toggleBasisWire b v := basisBits_injective (funext fun q => by
              rw [basisBits_toggleBasisWire]; unfold toggleWireBit
              by_cases hqb : q = b
              · subst hqb; simp only [↓reduceIte]
                cases h1 : basisBits u q <;> cases h2 : basisBits v q
                · exact absurd (h1.trans h2.symm) hb_eq
                · rfl
                · rfl
                · exact absurd (h1.trans h2.symm) hb_eq
              · simp only [hqb, ↓reduceIte]
                by_cases hqa : q = a
                · subst hqa; exact ha_eq
                · exact hagree q hqa hqb)
            rw [ite_eq_right huv, ite_eq_left htog, ← invSqrt2Q_sq, phaseR_xor]
            have h1 : (basisBits u a && basisBits v a) = basisBits u a := by
              rw [← ha_eq]; cases basisBits u a <;> rfl
            have h2 : (basisBits u b && basisBits v b) = false := by
              cases h1' : basisBits u b <;> cases h2' : basisBits v b
              · rfl
              · rfl
              · rfl
              · exact absurd (h1'.trans h2'.symm) hb_eq
            rw [h1, h2, phaseR_false]; poly_ring_r
        · have hne0 : u ≠ v := fun h => ha_eq (by rw [h])
          have hne1 : u ≠ toggleBasisWire b v := fun h => by
            have := congrFun (congrArg basisBits h) a
            rw [basisBits_toggleBasisWire] at this; simp only [toggleWireBit, hab, ↓reduceIte] at this
            exact ha_eq this
          rw [ite_eq_right hne0, ite_eq_right hne1, mul_zero, zero_add]
          have h1 : (basisBits u a && basisBits v a) = false := by
            cases h1' : basisBits u a <;> cases h2' : basisBits v a
            · rfl
            · rfl
            · rfl
            · exact absurd (h1'.trans h2'.symm) ha_eq
          by_cases hb_eq : basisBits u b = basisBits v b
          · have htu : toggleBasisWire a u = v := basisBits_injective (funext fun q => by
              rw [basisBits_toggleBasisWire]; unfold toggleWireBit
              by_cases hqa : q = a
              · subst hqa; simp only [↓reduceIte]
                cases h1' : basisBits u q <;> cases h2' : basisBits v q
                · exact absurd (h1'.trans h2'.symm) ha_eq
                · rfl
                · rfl
                · exact absurd (h1'.trans h2'.symm) ha_eq
              · simp only [hqa, ↓reduceIte]
                by_cases hqb : q = b
                · subst hqb; exact hb_eq
                · exact hagree q hqa hqb)
            rw [ite_eq_left htu, hbb, ← invSqrt2Q_sq, phaseR_xor, h1, phaseR_false]
            have h2 : (basisBits u b && basisBits v b) = basisBits u b := by
              rw [← hb_eq]; cases basisBits u b <;> rfl
            rw [h2]; poly_ring_r
          · have htu : toggleBasisWire a u ≠ v := fun h => hb_eq (by rw [← h, hbb])
            have htog : toggleBasisWire a u = toggleBasisWire b v := basisBits_injective (funext fun q => by
              rw [basisBits_toggleBasisWire, basisBits_toggleBasisWire]; unfold toggleWireBit
              by_cases hqa : q = a
              · subst hqa; simp only [hab, ↓reduceIte]
                cases h1' : basisBits u q <;> cases h2' : basisBits v q
                · exact absurd (h1'.trans h2'.symm) ha_eq
                · rfl
                · rfl
                · exact absurd (h1'.trans h2'.symm) ha_eq
              · by_cases hqb : q = b
                · subst hqb; simp only [hqa, ↓reduceIte]
                  cases h1' : basisBits u q <;> cases h2' : basisBits v q
                  · exact absurd (h1'.trans h2'.symm) hb_eq
                  · rfl
                  · rfl
                  · exact absurd (h1'.trans h2'.symm) hb_eq
                · simp only [hqa, hqb, ↓reduceIte]; exact hagree q hqa hqb)
            rw [ite_eq_right htu, ite_eq_left htog, ← invSqrt2Q_sq, phaseR_xor, h1, phaseR_false]
            have h2 : (basisBits u b && basisBits v b) = false := by
              cases h1' : basisBits u b <;> cases h2' : basisBits v b
              · rfl
              · rfl
              · rfl
              · exact absurd (h1'.trans h2'.symm) hb_eq
            rw [h2, phaseR_false]; poly_ring_r
      · rw [ite_eq_right hagree]
        have hfail : ∀ (w : Fin (2 ^ m)),
            (∀ q : Fin m, q ≠ a → q ≠ b → basisBits w q = basisBits u q) →
            w ≠ v ∧ w ≠ toggleBasisWire b v := by
          intro w hw
          constructor
          · intro h; apply hagree; intro q hqa hqb; rw [← hw q hqa hqb, h]
          · intro h; apply hagree; intro q hqa hqb
            rw [← hw q hqa hqb, h, basisBits_toggleBasisWire]; unfold toggleWireBit; simp [hqb]
        have hf1 := hfail u (fun _ _ _ => rfl)
        have hf2 := hfail (toggleBasisWire a u) (fun q hqa _ => by
          rw [basisBits_toggleBasisWire]; unfold toggleWireBit; simp [hqa])
        rw [ite_eq_right hf1.1, ite_eq_right hf1.2, ite_eq_right hf2.1, ite_eq_right hf2.2,
            mul_zero, mul_zero, add_zero]
    rw [hHb s j]
    have hs_out : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits s q = basisBits i q := by
      intro q hqa hqb; dsimp only [s, swapBasisIdx]; rw [basisBits_basisIndex]
      unfold swapWireBits; simp [hqa, hqb]
    have hs_a : basisBits s a = basisBits i b := by
      dsimp only [s, swapBasisIdx]; rw [basisBits_basisIndex]; unfold swapWireBits; simp
    have hs_b : basisBits s b = basisBits i a := by
      dsimp only [s, swapBasisIdx]; rw [basisBits_basisIndex]; unfold swapWireBits; simp [Ne.symm hab]
    have hiff : (∀ q : Fin m, q ≠ a → q ≠ b → basisBits s q = basisBits j q) ↔
        (∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q) :=
      ⟨fun h q hqa hqb => by rw [← hs_out q hqa hqb]; exact h q hqa hqb,
       fun h q hqa hqb => by rw [hs_out q hqa hqb]; exact h q hqa hqb⟩
    by_cases hagree : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q
    · rw [ite_eq_left hagree, ite_eq_left (hiff.mpr hagree), hs_a, hs_b]
    · rw [ite_eq_right hagree, ite_eq_right (fun h => hagree (hiff.mp h))]
  -- Now compare LHS `(G · CZ · G)_{i, j}` with RHS entrywise!
  funext i j
  rw [hrhs_entry i j]
  change finSum (fun l : Fin (2 ^ m) => G i l * matMul (diagBasisQ cz) G l j) = _
  -- Four indices differing from `i` only on `{a, b}`
  let l0 : Fin (2 ^ m) := i
  let l1 : Fin (2 ^ m) := toggleBasisWire a i
  let l2 : Fin (2 ^ m) := toggleBasisWire b i
  let l3 : Fin (2 ^ m) := toggleBasisWire b (toggleBasisWire a i)
  have hbit_l1_a : basisBits l1 a = !(basisBits i a) := by
    dsimp only [l1]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit]
  have hbit_l1_b : basisBits l1 b = basisBits i b := by
    dsimp only [l1]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit, Ne.symm hab]
  have hbit_l2_a : basisBits l2 a = basisBits i a := by
    dsimp only [l2]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit, hab]
  have hbit_l2_b : basisBits l2 b = !(basisBits i b) := by
    dsimp only [l2]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit]
  have hbit_l3_a : basisBits l3 a = !(basisBits i a) := by
    dsimp only [l3]; rw [basisBits_toggleBasisWire, basisBits_toggleBasisWire]
    simp [toggleWireBit, hab]
  have hbit_l3_b : basisBits l3 b = !(basisBits i b) := by
    dsimp only [l3]; rw [basisBits_toggleBasisWire, basisBits_toggleBasisWire]
    simp [toggleWireBit, Ne.symm hab]
  have hd01 : l0 ≠ l1 := (toggleBasisWire_ne a i).symm
  have hd02 : l0 ≠ l2 := (toggleBasisWire_ne b i).symm
  have hd03 : l0 ≠ l3 := fun h => by
    have := congrFun (congrArg basisBits h) a; rw [hbit_l3_a] at this
    cases hbi : basisBits i a <;> rw [hbi] at this <;> cases this
  have hd12 : l1 ≠ l2 := fun h => by
    have := congrFun (congrArg basisBits h) a; rw [hbit_l1_a, hbit_l2_a] at this
    cases hbi : basisBits i a <;> rw [hbi] at this <;> cases this
  have hd13 : l1 ≠ l3 := (toggleBasisWire_ne b l1).symm
  have hd23 : l2 ≠ l3 := fun h => by
    have := congrFun (congrArg basisBits h) a; rw [hbit_l2_a, hbit_l3_a] at this
    cases hbi : basisBits i a <;> rw [hbi] at this <;> cases this
  have hsupp : ∀ l : Fin (2 ^ m), l ≠ l0 → l ≠ l1 → l ≠ l2 → l ≠ l3 →
      G i l * matMul (diagBasisQ cz) G l j = 0 := by
    intro l h0 h1 h2 h3
    have hna : ¬ (∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l q) := by
      intro hall
      have hcase : ∀ (ba bb : Bool), (basisBits l a = ba) → (basisBits l b = bb) → False := by
        intro ba bb hla hlb
        cases ha : (ba == basisBits i a) <;> cases hb : (bb == basisBits i b)
        · apply h3; apply basisBits_injective; funext q
          by_cases hqa : q = a
          · subst hqa; rw [hbit_l3_a, hla]; cases h1' : ba <;> cases h2' : basisBits i q <;> simp [h1', h2'] at ha ⊢
          · by_cases hqb : q = b
            · subst hqb; rw [hbit_l3_b, hlb]; cases h1' : bb <;> cases h2' : basisBits i q <;> simp [h1', h2'] at hb ⊢
            · dsimp only [l3]; rw [basisBits_toggleBasisWire, basisBits_toggleBasisWire]
              simp only [toggleWireBit, hqa, hqb, ↓reduceIte]; exact (hall q hqa hqb).symm
        · apply h1; apply basisBits_injective; funext q
          by_cases hqa : q = a
          · subst hqa; rw [hbit_l1_a, hla]; cases h1' : ba <;> cases h2' : basisBits i q <;> simp [h1', h2'] at ha ⊢
          · by_cases hqb : q = b
            · subst hqb; rw [hbit_l1_b, hlb]; exact eq_of_beq hb
            · dsimp only [l1]; rw [basisBits_toggleBasisWire]
              simp only [toggleWireBit, hqa, ↓reduceIte]; exact (hall q hqa hqb).symm
        · apply h2; apply basisBits_injective; funext q
          by_cases hqa : q = a
          · subst hqa; rw [hbit_l2_a, hla]; exact eq_of_beq ha
          · by_cases hqb : q = b
            · subst hqb; rw [hbit_l2_b, hlb]; cases h1' : bb <;> cases h2' : basisBits i q <;> simp [h1', h2'] at hb ⊢
            · dsimp only [l2]; rw [basisBits_toggleBasisWire]
              simp only [toggleWireBit, hqb, ↓reduceIte]; exact (hall q hqa hqb).symm
        · apply h0; apply basisBits_injective; funext q
          by_cases hqa : q = a
          · subst hqa; rw [hla]; exact eq_of_beq ha
          · by_cases hqb : q = b
            · subst hqb; rw [hlb]; exact eq_of_beq hb
            · exact (hall q hqa hqb).symm
      exact hcase (basisBits l a) (basisBits l b) rfl rfl
    rw [show G i l = 0 from by dsimp only [G]; rw [hadamardCubeQ_cz_hadamardCubeQ hab, ite_eq_right hna], zero_mul]
  rw [finSum_quad_distinct hd01 hd02 hd03 hd12 hd13 hd23 hsupp]
  have hout0 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l0 q := fun _ _ _ => rfl
  have hout1 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l1 q := fun q hqa _ => by
    dsimp only [l1]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit, hqa]
  have hout2 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l2 q := fun q _ hqb => by
    dsimp only [l2]; rw [basisBits_toggleBasisWire]; simp [toggleWireBit, hqb]
  have hout3 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l3 q := fun q hqa hqb => by
    dsimp only [l3]; rw [basisBits_toggleBasisWire, basisBits_toggleBasisWire]; simp [toggleWireBit, hqa, hqb]
  by_cases hagree : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits j q
  · rw [ite_eq_left hagree]
    have ha0 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits l0 q = basisBits j q := hagree
    have ha1 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits l1 q = basisBits j q := fun q hqa hqb => by
      rw [← hout1 q hqa hqb]; exact hagree q hqa hqb
    have ha2 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits l2 q = basisBits j q := fun q hqa hqb => by
      rw [← hout2 q hqa hqb]; exact hagree q hqa hqb
    have ha3 : ∀ q : Fin m, q ≠ a → q ≠ b → basisBits l3 q = basisBits j q := fun q hqa hqb => by
      rw [← hout3 q hqa hqb]; exact hagree q hqa hqb
    simp only [hdiag_G]
    dsimp only [G]
    rw [hadamardCubeQ_cz_hadamardCubeQ hab i l0, ite_eq_left hout0,
        hadamardCubeQ_cz_hadamardCubeQ hab l0 j, ite_eq_left ha0,
        hadamardCubeQ_cz_hadamardCubeQ hab i l1, ite_eq_left hout1,
        hadamardCubeQ_cz_hadamardCubeQ hab l1 j, ite_eq_left ha1,
        hadamardCubeQ_cz_hadamardCubeQ hab i l2, ite_eq_left hout2,
        hadamardCubeQ_cz_hadamardCubeQ hab l2 j, ite_eq_left ha2,
        hadamardCubeQ_cz_hadamardCubeQ hab i l3, ite_eq_left hout3,
        hadamardCubeQ_cz_hadamardCubeQ hab l3 j, ite_eq_left ha3,
        hbit_l1_a, hbit_l1_b, hbit_l2_a, hbit_l2_b, hbit_l3_a, hbit_l3_b]
    have h2h : halfQ * halfQ + halfQ * halfQ = halfQ := by
      show DyadicQ.mk Dyadic.half * DyadicQ.mk Dyadic.half +
        DyadicQ.mk Dyadic.half * DyadicQ.mk Dyadic.half = DyadicQ.mk Dyadic.half
      rw [← DyadicQ.mk_mul, ← DyadicQ.mk_add]
      exact Quotient.sound (by decide)
    have h4 : ∀ (s0 s1 s2 s3 s : Bool),
        (bsign s0 + bsign s1 + bsign s2 + bsign s3 = 2 * bsign s) →
        halfQ * phaseR s0 * (halfQ * 1) + halfQ * phaseR s1 * (halfQ * 1) +
        halfQ * phaseR s2 * (halfQ * 1) + halfQ * phaseR s3 * (halfQ * 1) =
        halfQ * phaseR s := by
      intro s0 s1 s2 s3 s hs
      cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s <;>
        simp only [bsign] at hs <;> try omega
      all_goals
        simp only [phaseR_false, phaseR_true]
        first
        | (calc _ = (halfQ * halfQ + halfQ * halfQ) := by poly_ring_r
                _ = halfQ * 1 := by rw [h2h, mul_one])
        | (calc _ = -(halfQ * halfQ + halfQ * halfQ) := by poly_ring_r
                _ = halfQ * -1 := by rw [h2h]; poly_ring_r)
    have hrew : ∀ (p q r : Bool),
        halfQ * phaseR p * (phaseR q * (halfQ * phaseR r)) =
          halfQ * phaseR (xor (xor p q) r) * (halfQ * 1) := by
      intro p q r; rw [phaseR_xor, phaseR_xor]; poly_ring_r
    rw [hrew, hrew, hrew, hrew]
    apply h4
    cases basisBits i a <;> cases basisBits i b <;> cases basisBits j a <;> cases basisBits j b <;> rfl
  · rw [ite_eq_right hagree]
    have hna : ∀ l : Fin (2 ^ m), (∀ q : Fin m, q ≠ a → q ≠ b → basisBits i q = basisBits l q) →
        ¬ (∀ q : Fin m, q ≠ a → q ≠ b → basisBits l q = basisBits j q) := fun l hl hlj =>
      hagree (fun q hqa hqb => (hl q hqa hqb).trans (hlj q hqa hqb))
    simp only [hdiag_G]
    dsimp only [G]
    rw [hadamardCubeQ_cz_hadamardCubeQ hab l0 j, ite_eq_right (hna l0 hout0),
        hadamardCubeQ_cz_hadamardCubeQ hab l1 j, ite_eq_right (hna l1 hout1),
        hadamardCubeQ_cz_hadamardCubeQ hab l2 j, ite_eq_right (hna l2 hout2),
        hadamardCubeQ_cz_hadamardCubeQ hab l3 j, ite_eq_right (hna l3 hout3)]
    simp only [mul_zero, add_zero]

/-! #### Permutation-Tracked Aaronson–Ambainis `HDiagGate n → List (Junta3Gate (n + 1))` Compiler -/

/-- Explicit wire bijection on `Fin m` with constructive two-sided inverse. -/
structure WirePerm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ q, invFun (toFun q) = q
  right_inv : ∀ p, toFun (invFun p) = p

def WirePerm.id (m : Nat) : WirePerm m := ⟨fun q => q, fun p => p, fun _ => rfl, fun _ => rfl⟩

/-- Swap the physical images of logical wires `a` and `b` (post-composing with physical `SWAP(σ a, σ b)`). -/
def WirePerm.swapLogical {m : Nat} (σ : WirePerm m) (a b : Fin m) : WirePerm m where
  toFun q := if q = a then σ.toFun b else if q = b then σ.toFun a else σ.toFun q
  invFun p := if p = σ.toFun a then b else if p = σ.toFun b then a else σ.invFun p
  left_inv q := by
    by_cases hqa : q = a
    · subst hqa; by_cases hab : q = b
      · subst hab; simp
      · have hne : σ.toFun b ≠ σ.toFun q := fun h =>
          hab ((Eq.symm (σ.left_inv b)).trans ((congrArg σ.invFun h).trans (σ.left_inv q))).symm
        simp [hne]
    · by_cases hqb : q = b
      · subst hqb; simp [hqa]
      · have hne1 : σ.toFun q ≠ σ.toFun a := fun h => hqa (by rw [← σ.left_inv q, h, σ.left_inv])
        have hne2 : σ.toFun q ≠ σ.toFun b := fun h => hqb (by rw [← σ.left_inv q, h, σ.left_inv])
        simp [hqa, hqb, hne1, hne2, σ.left_inv]
  right_inv p := by
    by_cases hpa : p = σ.toFun a
    · subst hpa; by_cases hab : a = b
      · subst hab; simp
      · simp [Ne.symm hab]
    · by_cases hpb : p = σ.toFun b
      · subst hpb; simp [hpa]
      · have hne1 : σ.invFun p ≠ a := fun h => hpa (by rw [← σ.right_inv p, h])
        have hne2 : σ.invFun p ≠ b := fun h => hpb (by rw [← σ.right_inv p, h])
        simp [hpa, hpb, hne1, hne2, σ.right_inv]

/-- Computational basis permutation induced by `σ : WirePerm m`: physical bit `p` receives logical bit `σ.invFun p`. -/
def permBasisIdx {m : Nat} (σ : WirePerm m) (idx : Fin (2 ^ m)) : Fin (2 ^ m) :=
  basisIndex (fun p => basisBits idx (σ.invFun p))

theorem permBasisIdx_id {m : Nat} (idx : Fin (2 ^ m)) :
    permBasisIdx (WirePerm.id m) idx = idx := basisIndex_basisBits idx

theorem permBasisIdx_zero {m : Nat} (σ : WirePerm m) :
    permBasisIdx σ (zeroBasis m) = zeroBasis m := by
  unfold permBasisIdx
  have h : (fun p : Fin m => basisBits (zeroBasis m) (σ.invFun p)) = basisBits (zeroBasis m) := by
    funext p; rw [basisBits_zeroBasis]
  rw [h, basisIndex_basisBits]

theorem permBasisIdx_swapLogical {m : Nat} (σ : WirePerm m) (a b : Fin m) (idx : Fin (2 ^ m)) :
    swapBasisIdx (σ.toFun a) (σ.toFun b) (permBasisIdx σ idx) =
      permBasisIdx (σ.swapLogical a b) idx := by
  unfold swapBasisIdx permBasisIdx
  congr 1; funext p
  rw [basisBits_basisIndex]
  unfold swapWireBits WirePerm.swapLogical
  by_cases hpa : p = σ.toFun a
  · subst hpa; simp [σ.left_inv]
  · by_cases hpb : p = σ.toFun b
    · subst hpb; simp [hpa, σ.left_inv]
    · simp [hpa, hpb]

/-- `2^m × 2^m` permutation matrix `P_σ` sending `|x⟩ ↦ |x ∘ σ⁻¹⟩`. -/
def wirePermMat {m : Nat} (σ : WirePerm m) : Mat (2 ^ m) (2 ^ m) DyadicQ :=
  fun r c => if r = permBasisIdx σ c then 1 else 0

theorem wirePermMat_id (m : Nat) : wirePermMat (WirePerm.id m) = matId (2 ^ m) := by
  funext r c; unfold wirePermMat matId; rw [permBasisIdx_id]

theorem wirePermMat_swapLogical {m : Nat} (σ : WirePerm m) (a b : Fin m) :
    matMul (swapBasisMat (σ.toFun a) (σ.toFun b)) (wirePermMat σ) =
      wirePermMat (σ.swapLogical a b) := by
  funext r c
  unfold matMul wirePermMat swapBasisMat intCastMat involIntMat
  rw [finSum_eq_single (permBasisIdx σ c) (fun l hl => by
    rw [ite_eq_right hl, mul_zero])]
  rw [ite_eq_left rfl, mul_one, permBasisIdx_swapLogical]
  by_cases h : r = permBasisIdx (σ.swapLogical a b) c
  · simp [h, intCast_one]
  · simp [h, intCast_zero]

/-- Tensor embedding `U ⊗ H^{hPar}` on `n` system wires plus `1` dummy wire (`n + 1` wires total). -/
def embedDummyMat {n : Nat} (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (hPar : Bool) :
    Mat (2 ^ (n + 1)) (2 ^ (n + 1)) DyadicQ :=
  fun r c =>
    U (unpackCleanIdx (k := n) (a := 1) r).1 (unpackCleanIdx (k := n) (a := 1) c).1 *
      (if hPar then evalGateMat (.hadamard (0 : Fin 1))
          (unpackCleanIdx (k := n) (a := 1) r).2 (unpackCleanIdx (k := n) (a := 1) c).2
       else matId 2 (unpackCleanIdx (k := n) (a := 1) r).2 (unpackCleanIdx (k := n) (a := 1) c).2)

private theorem embedDummyMat_id (n : Nat) :
    embedDummyMat (matId (2 ^ n)) false = matId (2 ^ (n + 1)) := by
  funext r c
  unfold embedDummyMat
  simp only [Bool.false_eq_true, ↓reduceIte, matId]
  by_cases hrc : r = c
  · subst hrc; simp [one_mul]
  · have hne : (unpackCleanIdx (k := n) (a := 1) r).1 ≠ (unpackCleanIdx (k := n) (a := 1) c).1 ∨
        (unpackCleanIdx (k := n) (a := 1) r).2 ≠ (unpackCleanIdx (k := n) (a := 1) c).2 := by
      by_cases h1 : (unpackCleanIdx (k := n) (a := 1) r).1 = (unpackCleanIdx (k := n) (a := 1) c).1
      · right; intro h2; apply hrc
        rw [← packCleanIdx_unpackCleanIdx (k := n) (a := 1) r,
            ← packCleanIdx_unpackCleanIdx (k := n) (a := 1) c, h1, h2]
      · left; exact h1
    rcases hne with h1 | h2
    · simp [hrc, h1, zero_mul]
    · simp [hrc, h2, mul_zero]

private theorem unpackCleanIdx_zeroBasis (n : Nat) :
    unpackCleanIdx (k := n) (a := 1) (zeroBasis (n + 1)) = (zeroBasis n, zeroBasis 1) := by
  have h : packCleanIdx (zeroBasis n) (zeroBasis 1) = zeroBasis (n + 1) := by
    unfold packCleanIdx
    have hbits : joinBits (basisBits (zeroBasis n)) (basisBits (zeroBasis 1)) =
        basisBits (zeroBasis (n + 1)) := by
      funext i; rw [basisBits_zeroBasis]; unfold joinBits
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte, basisBits_zeroBasis]
      · simp only [hi, ↓reduceDIte, basisBits_zeroBasis]
    rw [hbits, basisIndex_basisBits]
  rw [← h, unpackCleanIdx_packCleanIdx]

private theorem basisBits_packCleanIdx_left {n : Nat} (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)) (q : Fin n) :
    basisBits (packCleanIdx x d) q.castSucc = basisBits x q := by
  unfold packCleanIdx; rw [basisBits_basisIndex]; unfold joinBits
  simp [Fin.castSucc, q.isLt]

private theorem basisBits_packCleanIdx_last {n : Nat} (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)) :
    basisBits (packCleanIdx x d) (Fin.last n) = basisBits d (0 : Fin 1) := by
  unfold packCleanIdx; rw [basisBits_basisIndex]; unfold joinBits
  simp [Fin.last]

private theorem toggleBasisWire_packCleanIdx_left {n : Nat} (q : Fin n) (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)) :
    toggleBasisWire q.castSucc (packCleanIdx x d) = packCleanIdx (toggleBasisWire q x) d := by
  apply basisBits_injective; funext i
  rw [basisBits_toggleBasisWire]; unfold toggleWireBit
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [(Fin.castSucc_ne_last q).symm, ↓reduceIte, basisBits_packCleanIdx_last]
  · simp only [basisBits_packCleanIdx_left]
    by_cases hj : j = q
    · subst hj; simp only [↓reduceIte, basisBits_toggleBasisWire, toggleWireBit]
    · have hne : j.castSucc ≠ q.castSucc := fun h => hj (Fin.castSucc_inj.mp h)
      simp only [hne, ↓reduceIte, basisBits_toggleBasisWire, toggleWireBit, hj]

private theorem toggleBasisWire_packCleanIdx_last {n : Nat} (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)) :
    toggleBasisWire (Fin.last n) (packCleanIdx x d) = packCleanIdx x (toggleBasisWire (0 : Fin 1) d) := by
  apply basisBits_injective; funext i
  rw [basisBits_toggleBasisWire]; unfold toggleWireBit
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [↓reduceIte, basisBits_packCleanIdx_last, basisBits_toggleBasisWire, toggleWireBit]
  · simp only [Fin.castSucc_ne_last j, ↓reduceIte, basisBits_packCleanIdx_left]

private theorem diagBasisQ_conj_wirePermMat {m : Nat} (σ : WirePerm m) (p : (Fin m → Bool) → Bool) :
    matMul (diagBasisQ (fun x => p (fun q => x (σ.toFun q)))) (wirePermMat σ) =
      matMul (wirePermMat σ) (diagBasisQ p) := by
  funext r c
  rw [diagBasisQ_eq_diagPhaseQ, diagBasisQ_eq_diagPhaseQ, diagPhaseQ, diagPhaseQ,
      matMul_diagPhaseMat_left, matMul_diagPhaseMat_right]
  rw [← basisBits_eq_rev_decodeBits r, ← basisBits_eq_rev_decodeBits c]
  unfold wirePermMat
  by_cases h : r = permBasisIdx σ c
  · subst h
    simp only [↓reduceIte, mul_one, one_mul]
    congr 2; funext q
    unfold permBasisIdx; rw [basisBits_basisIndex, σ.left_inv]
  · simp only [h, ↓reduceIte, mul_zero, zero_mul]

private theorem hadamard_conj_wirePermMat {m : Nat} (σ : WirePerm m) (q : Fin m) :
    matMul (evalGateMat (.hadamard (σ.toFun q))) (wirePermMat σ) =
      matMul (wirePermMat σ) (evalGateMat (.hadamard q)) := by
  funext r c
  unfold matMul wirePermMat
  rw [finSum_eq_single (permBasisIdx σ c) (fun l hl => by rw [ite_eq_right hl, mul_zero]),
      ite_eq_left rfl, mul_one]
  let c' := basisIndex (fun j => basisBits r (σ.toFun j))
  have hrc' : permBasisIdx σ c' = r := by
    unfold permBasisIdx c'; apply basisBits_injective; funext p
    rw [basisBits_basisIndex, basisBits_basisIndex, σ.right_inv]
  rw [finSum_eq_single c' (fun l hl => by
    have hne : r ≠ permBasisIdx σ l := fun h => hl (by
      rw [← basisIndex_basisBits l]; apply congrArg basisIndex; funext j
      have := congrFun (congrArg basisBits h) (σ.toFun j)
      unfold permBasisIdx at this; rw [basisBits_basisIndex, σ.left_inv] at this
      exact this.symm)
    rw [ite_eq_right hne, zero_mul]),
      ite_eq_left hrc'.symm, one_mul]
  have hbit_eq : basisBits (permBasisIdx σ c) (σ.toFun q) = basisBits c q := by
    unfold permBasisIdx; rw [basisBits_basisIndex, σ.left_inv]
  have hiff_eq : (r = permBasisIdx σ c) ↔ (c' = c) := by
    constructor
    · intro h; subst h; unfold c'; apply basisBits_injective; funext j
      rw [basisBits_basisIndex]; unfold permBasisIdx; rw [basisBits_basisIndex, σ.left_inv]
    · intro h; subst h; exact hrc'.symm
  have hiff_tog : (r = toggleBasisWire (σ.toFun q) (permBasisIdx σ c)) ↔
      (c' = toggleBasisWire q c) := by
    have htog : toggleBasisWire (σ.toFun q) (permBasisIdx σ c) = permBasisIdx σ (toggleBasisWire q c) := by
      apply basisBits_injective; funext p
      rw [basisBits_toggleBasisWire]; unfold permBasisIdx
      rw [basisBits_basisIndex, basisBits_basisIndex, basisBits_toggleBasisWire]
      unfold toggleWireBit
      by_cases hp : p = σ.toFun q
      · subst hp; simp [σ.left_inv]
      · have hne : σ.invFun p ≠ q := fun h => hp (by rw [← h, σ.right_inv])
        simp [hp, hne]
    rw [htog]
    constructor
    · intro h; apply basisBits_injective; funext j
      unfold c'; rw [basisBits_basisIndex, h]; unfold permBasisIdx; rw [basisBits_basisIndex, σ.left_inv]
    · intro h; rw [← hrc', h]
  unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
  simp only [GateCode.isHadamard, ↓reduceIte, hbit_eq]
  by_cases h1 : c' = c
  · rw [ite_eq_left h1, ite_eq_left (hiff_eq.mpr h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hiff_eq.mp h))]
    by_cases h2 : c' = toggleBasisWire q c
    · rw [ite_eq_left h2, ite_eq_left (hiff_tog.mpr h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff_tog.mp h))]

private theorem diagBasisQ_mul_embedDummy {n : Nat} (p : (Fin n → Bool) → Bool)
    (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (hPar : Bool) :
    matMul (diagBasisQ (fun x : Fin (n + 1) → Bool => p (fun q : Fin n => x q.castSucc)))
      (embedDummyMat U hPar) =
      embedDummyMat (matMul (diagBasisQ p) U) hPar := by
  funext r c
  rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left, ← basisBits_eq_rev_decodeBits r]
  unfold embedDummyMat
  rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
      ← basisBits_eq_rev_decodeBits (unpackCleanIdx (k := n) (a := 1) r).1]
  have hbits : (fun q : Fin n => basisBits r q.castSucc) =
      basisBits (unpackCleanIdx (k := n) (a := 1) r).1 := by
    have hr := (packCleanIdx_unpackCleanIdx (k := n) (a := 1) r).symm
    funext q; conv => lhs; rw [hr]
    exact basisBits_packCleanIdx_left _ _ q
  rw [hbits, mul_assoc]

private theorem hadamard_pair_mul_embedDummy {n : Nat} (q : Fin n)
    (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (hPar : Bool) :
    matMul (matMul (evalGateMat (.hadamard q.castSucc)) (evalGateMat (.hadamard (Fin.last n))))
      (embedDummyMat U hPar) =
      embedDummyMat (matMul (evalGateMat (.hadamard q)) U) (!hPar) := by
  funext r c
  let rx := (unpackCleanIdx (k := n) (a := 1) r).1
  let rd := (unpackCleanIdx (k := n) (a := 1) r).2
  let cx := (unpackCleanIdx (k := n) (a := 1) c).1
  let cd := (unpackCleanIdx (k := n) (a := 1) c).2
  have hr_eq : r = packCleanIdx rx rd := (packCleanIdx_unpackCleanIdx (k := n) (a := 1) r).symm
  have hc_eq : c = packCleanIdx cx cd := (packCleanIdx_unpackCleanIdx (k := n) (a := 1) c).symm
  have h1 : ∀ (M : Mat (2 ^ (n + 1)) (2 ^ (n + 1)) DyadicQ) (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)),
      matMul (evalGateMat (.hadamard q.castSucc)) M (packCleanIdx x d) c =
        finSum (fun lx : Fin (2 ^ n) => evalGateMat (.hadamard q) x lx * M (packCleanIdx lx d) c) := by
    intro M x d
    unfold matMul
    rw [finSum_packCleanIdx]
    apply finSum_congr; intro lx
    rw [finSum_eq_single d]
    · congr 1
      unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
      simp only [GateCode.isHadamard, ↓reduceIte, basisBits_packCleanIdx_left, toggleBasisWire_packCleanIdx_left]
      by_cases hx : x = lx
      · subst hx; simp
      · have hp1 : packCleanIdx x d ≠ packCleanIdx lx d := fun h => hx (packCleanIdx_injective h).1
        rw [ite_eq_right hx, ite_eq_right hp1]
        by_cases ht : x = toggleBasisWire q lx
        · subst ht; simp
        · have hp2 : packCleanIdx x d ≠ packCleanIdx (toggleBasisWire q lx) d :=
            fun h => ht (packCleanIdx_injective h).1
          rw [ite_eq_right ht, ite_eq_right hp2]
    · intro ld hld
      have hne1 : packCleanIdx x d ≠ packCleanIdx lx ld := fun h => hld (packCleanIdx_injective h).2.symm
      have hne2 : packCleanIdx x d ≠ toggleBasisWire q.castSucc (packCleanIdx lx ld) := by
        rw [toggleBasisWire_packCleanIdx_left]
        exact fun h => hld (packCleanIdx_injective h).2.symm
      have hz : evalGateMat (.hadamard q.castSucc) (packCleanIdx x d) (packCleanIdx lx ld) = 0 := by
        unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
        simp [GateCode.isHadamard, hne1, hne2, intCast_zero, mul_zero]
      rw [hz, zero_mul]
  have h2 : ∀ (x : Fin (2 ^ n)) (d : Fin (2 ^ 1)),
      matMul (evalGateMat (.hadamard (Fin.last n))) (embedDummyMat U hPar) (packCleanIdx x d) c =
        U x cx *
          (if !hPar then evalGateMat (.hadamard (0 : Fin 1)) d cd else matId 2 d cd) := by
    intro x d
    unfold matMul
    rw [finSum_packCleanIdx, finSum_eq_single x]
    · have hinner : ∀ ld : Fin (2 ^ 1),
          evalGateMat (.hadamard (Fin.last n)) (packCleanIdx x d) (packCleanIdx x ld) *
            embedDummyMat U hPar (packCleanIdx x ld) c =
          U x cx * (evalGateMat (.hadamard (0 : Fin 1)) d ld *
            (if hPar then evalGateMat (.hadamard (0 : Fin 1)) ld cd else matId 2 ld cd)) := by
        intro ld
        have hH : evalGateMat (.hadamard (Fin.last n)) (packCleanIdx x d) (packCleanIdx x ld) =
            evalGateMat (.hadamard (0 : Fin 1)) d ld := by
          unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
          simp only [GateCode.isHadamard, ↓reduceIte, basisBits_packCleanIdx_last, toggleBasisWire_packCleanIdx_last]
          by_cases hd : d = ld
          · subst hd; simp
          · have hp1 : packCleanIdx x d ≠ packCleanIdx x ld := fun h => hd (packCleanIdx_injective h).2
            rw [ite_eq_right hd, ite_eq_right hp1]
            by_cases ht : d = toggleBasisWire (0 : Fin 1) ld
            · subst ht; simp
            · have hp2 : packCleanIdx x d ≠ packCleanIdx x (toggleBasisWire (0 : Fin 1) ld) :=
                fun h => ht (packCleanIdx_injective h).2
              rw [ite_eq_right ht, ite_eq_right hp2]
        rw [hH]
        unfold embedDummyMat
        rw [unpackCleanIdx_packCleanIdx]
        dsimp only [cx, cd]
        poly_ring_r
      rw [finSum_congr hinner, finSum_mul_left]
      congr 1
      cases hPar with
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact congrFun (congrFun (matMul_id_right (evalGateMat (.hadamard (0 : Fin 1)))) d) cd
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact congrFun (congrFun (evalGateMat_sq (.hadamard (0 : Fin 1))) d) cd
    · intro lx hlx
      apply finSum_eq_zero; intro ld
      have hne1 : packCleanIdx x d ≠ packCleanIdx lx ld := fun h => hlx (packCleanIdx_injective h).1.symm
      have hne2 : packCleanIdx x d ≠ toggleBasisWire (Fin.last n) (packCleanIdx lx ld) := by
        rw [toggleBasisWire_packCleanIdx_last]
        exact fun h => hlx (packCleanIdx_injective h).1.symm
      have hz : evalGateMat (.hadamard (Fin.last n)) (packCleanIdx x d) (packCleanIdx lx ld) = 0 := by
        unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
        simp [GateCode.isHadamard, hne1, hne2, intCast_zero, mul_zero]
      rw [hz, zero_mul]
  rw [matMul_assoc, hr_eq, h1]
  simp only [h2]
  rw [finSum_congr (fun lx => (mul_assoc _ _ _).symm), finSum_mul_right]
  unfold embedDummyMat
  rw [unpackCleanIdx_packCleanIdx]
  rfl

/-- One-gate Aaronson–Ambainis `k`-fold Forrelation compiler step on `n + 1` wires,
    returning `(newPerm, emittedJunta3Block)`. -/
def stepKForrGate {n : Nat} (σ : WirePerm (n + 1)) (g : HDiagGate n) :
    WirePerm (n + 1) × List (Junta3Gate (n + 1)) :=
  match g with
  | .z a => (σ, [.const0, .z (σ.toFun a.castSucc), .const0])
  | .cz a b => (σ, [.const0, .cz (σ.toFun a.castSucc) (σ.toFun b.castSucc), .const0])
  | .ccz a b c =>
      (σ, [.const0, .ccz (σ.toFun a.castSucc) (σ.toFun b.castSucc) (σ.toFun c.castSucc), .const0])
  | .h q =>
      let a := σ.toFun q.castSucc
      let b := σ.toFun (Fin.last n)
      (σ.swapLogical q.castSucc (Fin.last n), [.cz a b, .cz a b, .cz a b])

/-- Sequential Aaronson–Ambainis compiler accumulating `(σ, fs)` from `gs : List (HDiagGate n)`. -/
def compileHDiagToKForrAux {n : Nat} (σ : WirePerm (n + 1)) (acc : List (Junta3Gate (n + 1))) :
    List (HDiagGate n) → WirePerm (n + 1) × List (Junta3Gate (n + 1))
  | [] => (σ, acc)
  | g :: gs =>
      let (σ', blk) := stepKForrGate σ g
      compileHDiagToKForrAux σ' (acc ++ [.const0] ++ blk) gs

/-- Compile an `{H, Z, CZ, CCZ}` circuit on `n` qubits into a `k`-fold Forrelation list of
    `Junta3Gate (n + 1)` phase functions. -/
def compileHDiagToKForr {n : Nat} (gs : List (HDiagGate n)) : List (Junta3Gate (n + 1)) :=
  (compileHDiagToKForrAux (WirePerm.id (n + 1)) [.const0] gs).2

/-- Compile an arbitrary `{H, X, Z, CNOT, Toffoli}` circuit `c : CircuitCode n` into an explicit
    `k`-fold White-Box Forrelation instance on `n + 1` bits. -/
def compileCircuitToKForr {n : Nat} (c : CircuitCode n) : List (Junta3Gate (n + 1)) :=
  compileHDiagToKForr (rewriteCircuitToHDiag c)

/-- Compile the echo circuit `echoCircuit c q` into an explicit `k`-fold White-Box Forrelation
    instance on `n + 1` bits (exact scale `1`, zero gap decay!). -/
def compileEchoToKForr {n : Nat} (c : CircuitCode n) (q : Fin n) : List (Junta3Gate (n + 1)) :=
  compileCircuitToKForr (echoCircuit c q)

theorem compileHDiagToKForrAux_length {n : Nat} (σ : WirePerm (n + 1))
    (acc : List (Junta3Gate (n + 1))) (gs : List (HDiagGate n)) :
    (compileHDiagToKForrAux σ acc gs).2.length = acc.length + 4 * gs.length := by
  induction gs generalizing σ acc with
  | nil => simp [compileHDiagToKForrAux]
  | cons g gs ih =>
      simp only [compileHDiagToKForrAux, List.length_cons]
      have hblk : (stepKForrGate σ g).2.length = 3 := by cases g <;> rfl
      rw [ih, List.length_append, List.length_append, hblk]
      simp; omega

theorem compileHDiagToKForr_length {n : Nat} (gs : List (HDiagGate n)) :
    (compileHDiagToKForr gs).length = 1 + 4 * gs.length := by
  unfold compileHDiagToKForr
  rw [compileHDiagToKForrAux_length]
  rfl

theorem compileCircuitToKForr_length_le {n : Nat} (c : CircuitCode n) :
    (compileCircuitToKForr c).length ≤ 1 + 12 * c.length := by
  unfold compileCircuitToKForr
  rw [compileHDiagToKForr_length]
  have hlen : (rewriteCircuitToHDiag c).length ≤ 3 * c.length := by
    induction c with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        have happ : rewriteCircuitToHDiag (g :: gs) =
            rewriteGateToHDiag g ++ rewriteCircuitToHDiag gs := rfl
        rw [happ, List.length_append, List.length_cons]
        have hg : (rewriteGateToHDiag g).length ≤ 3 := by cases g <;> simp [rewriteGateToHDiag]
        omega
  omega

private theorem compileHDiagToKForrAux_sound {n : Nat} (gs : List (HDiagGate n)) :
    ∀ (σ : WirePerm (n + 1)) (acc : List (Junta3Gate (n + 1)))
      (U : Mat (2 ^ n) (2 ^ n) DyadicQ) (hPar : Bool),
      kForrMat (acc.map Junta3Gate.eval) = matMul (wirePermMat σ) (embedDummyMat U hPar) →
      let res := compileHDiagToKForrAux σ acc gs
      kForrMat (res.2.map Junta3Gate.eval) =
        matMul (wirePermMat res.1)
          (embedDummyMat (matMul (evalHDiagCircuitMat gs) U)
            (xor hPar (hDiagHCount gs % 2 == 1))) := by
  induction gs with
  | nil =>
      intro σ acc U hPar hacc
      simp only [compileHDiagToKForrAux, evalHDiagCircuitMat, matMul_id_left, hDiagHCount]
      have h0 : xor hPar (0 % 2 == 1) = hPar := by cases hPar <;> rfl
      rw [h0]; exact hacc
  | cons g gs ih =>
      intro σ acc U hPar hacc
      simp only [compileHDiagToKForrAux, evalHDiagCircuitMat, hDiagHCount]
      have h1 : ∀ M : Mat (2 ^ n) (2 ^ n) DyadicQ, matScale (1 : DyadicQ) M = M :=
        fun _ => funext (fun _ => funext (fun _ => one_mul _))
      have hstep : kForrMat ((acc ++ [Junta3Gate.const0] ++ (stepKForrGate σ g).2).map Junta3Gate.eval) =
          matMul (wirePermMat (stepKForrGate σ g).1)
            (embedDummyMat (matMul (evalHDiagGateMat g) U) (xor hPar g.isH)) := by
        rw [List.map_append, List.map_append, List.map_singleton]
        change kForrMat (acc.map Junta3Gate.eval ++ [fun _ => false] ++ (stepKForrGate σ g).2.map Junta3Gate.eval) = _
        rw [kForrMat_append_const0, hacc]
        cases g with
        | z a =>
            simp only [stepKForrGate, List.map_cons, List.map_nil, HDiagGate.isH, Bool.xor_false]
            change matMul (kForrMat [fun _ => false, fun x => x (σ.toFun a.castSucc), fun _ => false]) _ = _
            rw [kForrMat_diag_block, ← matMul_assoc,
                diagBasisQ_conj_wirePermMat σ (fun x => x a.castSucc), matMul_assoc,
                diagBasisQ_mul_embedDummy (fun x => x a)]
            congr 2; congr 1
            unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
            simp only [Bool.false_eq_true, ↓reduceIte, h1]
        | cz a b =>
            simp only [stepKForrGate, List.map_cons, List.map_nil, HDiagGate.isH, Bool.xor_false]
            change matMul (kForrMat [fun _ => false, fun x => x (σ.toFun a.castSucc) && x (σ.toFun b.castSucc), fun _ => false]) _ = _
            rw [kForrMat_diag_block, ← matMul_assoc,
                diagBasisQ_conj_wirePermMat σ (fun x => x a.castSucc && x b.castSucc), matMul_assoc,
                diagBasisQ_mul_embedDummy (fun x => x a && x b)]
            congr 2; congr 1
            unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
            simp only [Bool.false_eq_true, ↓reduceIte, h1]
        | ccz a b c =>
            simp only [stepKForrGate, List.map_cons, List.map_nil, HDiagGate.isH, Bool.xor_false]
            change matMul (kForrMat [fun _ => false, fun x => x (σ.toFun a.castSucc) && x (σ.toFun b.castSucc) && x (σ.toFun c.castSucc), fun _ => false]) _ = _
            rw [kForrMat_diag_block, ← matMul_assoc,
                diagBasisQ_conj_wirePermMat σ (fun x => x a.castSucc && x b.castSucc && x c.castSucc),
                matMul_assoc, diagBasisQ_mul_embedDummy (fun x => x a && x b && x c)]
            congr 2; congr 1
            unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
            simp only [Bool.false_eq_true, ↓reduceIte, h1]
        | h q =>
            simp only [stepKForrGate, List.map_cons, List.map_nil, HDiagGate.isH, Bool.xor_true]
            have hne : σ.toFun q.castSucc ≠ σ.toFun (Fin.last n) := fun heq =>
              Fin.castSucc_ne_last q (by rw [← σ.left_inv q.castSucc, heq, σ.left_inv])
            change matMul (kForrMat [fun x => x (σ.toFun q.castSucc) && x (σ.toFun (Fin.last n)),
              fun x => x (σ.toFun q.castSucc) && x (σ.toFun (Fin.last n)),
              fun x => x (σ.toFun q.castSucc) && x (σ.toFun (Fin.last n))]) _ = _
            rw [kForrMat_cz_triple hne]
            have hcomm : matMul (matMul (swapBasisMat (σ.toFun q.castSucc) (σ.toFun (Fin.last n)))
                (matMul (evalGateMat (.hadamard (σ.toFun q.castSucc))) (evalGateMat (.hadamard (σ.toFun (Fin.last n))))))
                (matMul (wirePermMat σ) (embedDummyMat U hPar)) =
                matMul (wirePermMat (σ.swapLogical q.castSucc (Fin.last n)))
                  (matMul (matMul (evalGateMat (.hadamard q.castSucc)) (evalGateMat (.hadamard (Fin.last n))))
                    (embedDummyMat U hPar)) := by
              calc matMul (matMul (swapBasisMat (σ.toFun q.castSucc) (σ.toFun (Fin.last n)))
                      (matMul (evalGateMat (.hadamard (σ.toFun q.castSucc))) (evalGateMat (.hadamard (σ.toFun (Fin.last n))))))
                      (matMul (wirePermMat σ) (embedDummyMat U hPar))
                  = matMul (swapBasisMat (σ.toFun q.castSucc) (σ.toFun (Fin.last n)))
                      (matMul (evalGateMat (.hadamard (σ.toFun q.castSucc)))
                        (matMul (matMul (evalGateMat (.hadamard (σ.toFun (Fin.last n)))) (wirePermMat σ))
                          (embedDummyMat U hPar))) := by simp only [matMul_assoc]
                _ = matMul (swapBasisMat (σ.toFun q.castSucc) (σ.toFun (Fin.last n)))
                      (matMul (matMul (evalGateMat (.hadamard (σ.toFun q.castSucc))) (wirePermMat σ))
                        (matMul (evalGateMat (.hadamard (Fin.last n))) (embedDummyMat U hPar))) := by
                      rw [hadamard_conj_wirePermMat σ (Fin.last n)]; simp only [matMul_assoc]
                _ = matMul (matMul (swapBasisMat (σ.toFun q.castSucc) (σ.toFun (Fin.last n))) (wirePermMat σ))
                      (matMul (matMul (evalGateMat (.hadamard q.castSucc)) (evalGateMat (.hadamard (Fin.last n))))
                        (embedDummyMat U hPar)) := by
                      rw [hadamard_conj_wirePermMat σ q.castSucc]; simp only [matMul_assoc]
                _ = _ := by rw [wirePermMat_swapLogical]
            rw [hcomm, hadamard_pair_mul_embedDummy]
            rfl
      have hres := ih (stepKForrGate σ g).1 (acc ++ [.const0] ++ (stepKForrGate σ g).2)
        (matMul (evalHDiagGateMat g) U) (xor hPar g.isH) hstep
      dsimp only at hres ⊢
      rw [hres, matMul_assoc]
      congr 2
      have hpar : xor (xor hPar g.isH) (hDiagHCount gs % 2 == 1) =
          xor hPar (((if g.isH = true then 1 else 0) + hDiagHCount gs) % 2 == 1) := by
        have hmod : hDiagHCount gs % 2 = 0 ∨ hDiagHCount gs % 2 = 1 := by
          have hlt : hDiagHCount gs % 2 < 2 := Nat.mod_lt _ (by decide)
          cases hm : hDiagHCount gs % 2 with
          | zero => exact Or.inl rfl
          | succ k =>
              cases k with
              | zero => exact Or.inr rfl
              | succ _ => rw [hm] at hlt; exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
        cases g.isH <;> cases hPar <;> rcases hmod with hm | hm
        all_goals
          first
          | (rw [Nat.add_mod, hm]; rfl)
          | (simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hm]; rfl)
          | (simp only [↓reduceIte, Nat.add_mod, hm]; rfl)
      rw [hpar]

/-- **Universal Aaronson–Ambainis `CircuitCode → Explicit k-Fold White-Box Forrelation` Theorem**:
    for EVERY `c : CircuitCode n`, `kForrJuntaAmplitude (compileCircuitToKForr c)` equals
    `(1/√2)^{odd(h')} * evalCircuitMat c 0 0` using `≤ 1 + 12 * c.length` explicit `Junta3Gate`
    functions on `n + 1` bits! -/
theorem circuit_reduces_to_whitebox_kforrelation {n : Nat} (c : CircuitCode n) :
    kForrJuntaAmplitude (compileCircuitToKForr c) =
      (if hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1 then invSqrt2Q else 1) *
        evalCircuitMat c (zeroBasis n) (zeroBasis n) := by
  unfold kForrJuntaAmplitude kForrAmplitude compileCircuitToKForr compileHDiagToKForr
  have hbase : kForrMat ([Junta3Gate.const0 (m := n + 1)].map Junta3Gate.eval) =
      matMul (wirePermMat (WirePerm.id (n + 1))) (embedDummyMat (matId (2 ^ n)) false) := by
    rw [wirePermMat_id, embedDummyMat_id, matMul_id_left]
    exact kForrMat_const0 (n + 1)
  have hmain := compileHDiagToKForrAux_sound (rewriteCircuitToHDiag c)
    (WirePerm.id (n + 1)) [.const0] (matId (2 ^ n)) false hbase
  dsimp only at hmain
  rw [hmain, matMul_id_right, evalHDiagCircuitMat_rewrite, Bool.false_xor]
  let σ := (compileHDiagToKForrAux (WirePerm.id (n + 1)) [.const0] (rewriteCircuitToHDiag c)).1
  change matMul (wirePermMat σ)
      (embedDummyMat (evalCircuitMat c) (hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1))
      (zeroBasis (n + 1)) (zeroBasis (n + 1)) = _
  unfold matMul
  rw [finSum_eq_single (zeroBasis (n + 1)) (fun l hl => by
    unfold wirePermMat
    have hne : zeroBasis (n + 1) ≠ permBasisIdx σ l := fun heq => hl (by
      rw [← permBasisIdx_zero σ] at heq
      apply basisBits_injective; funext q
      have := congrFun (congrArg basisBits heq) (σ.toFun q)
      unfold permBasisIdx at this; rw [basisBits_basisIndex, basisBits_basisIndex, σ.left_inv] at this
      exact this.symm)
    rw [ite_eq_right hne, zero_mul])]
  unfold wirePermMat
  rw [permBasisIdx_zero, ite_eq_left rfl, one_mul]
  unfold embedDummyMat
  rw [unpackCleanIdx_zeroBasis]
  dsimp only
  have hH00 : evalGateMat (.hadamard (0 : Fin 1)) (zeroBasis 1) (zeroBasis 1) = invSqrt2Q := by
    unfold evalGateMat matScale intCastMat gateIntMat hadamardIntMat
    simp only [GateCode.isHadamard, ↓reduceIte, basisBits_zeroBasis, Bool.false_eq_true, intCast_one, mul_one]
    rfl
  have hI00 : (matId 2 : Mat 2 2 DyadicQ) (zeroBasis 1) (zeroBasis 1) = 1 := rfl
  cases hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hI00, mul_one, one_mul]
  | true => simp only [↓reduceIte, hH00, mul_comm]

/-- **Flagship Scale-`1` Aaronson–Ambainis Echo → `k`-Fold White-Box Forrelation Reduction**:
    for EVERY `c : CircuitCode n` and readout wire `q : Fin n`,
    `kForrJuntaAmplitude (compileEchoToKForr c q) = 1 - 2 * bornAcceptProb c q`
    with **ZERO** gap decay (scale factor `= 1`) and `≤ 13 + 24 * c.length` degree-`≤ 3` functions! -/
theorem echo_reduces_to_whitebox_kforrelation {n : Nat} (c : CircuitCode n) (q : Fin n) :
    kForrJuntaAmplitude (compileEchoToKForr c q) =
      1 - (intCast 2 : DyadicQ) * bornAcceptProb c q := by
  unfold compileEchoToKForr
  rw [circuit_reduces_to_whitebox_kforrelation, hDiagHCount_rewrite_echo,
      evalCircuitMat_echoCircuit_eq_one_sub_two_born]
  have heven : (2 * hDiagHCount (rewriteCircuitToHDiag c)) % 2 = 0 := by omega
  simp [heven, one_mul]

/-- **Exact `PromiseBQP` ↔ Explicit `k`-Fold White-Box Forrelation Gap Equivalence**:
    - `bornAcceptProb c q ≥ 2/3  ↔  kForrJuntaAmplitude (compileEchoToKForr c q) ≤ -1/3`
    - `bornAcceptProb c q ≤ 1/3  ↔  kForrJuntaAmplitude (compileEchoToKForr c q) ≥ +1/3`. -/
theorem promiseBQP_iff_kforrelation_gap {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      le (intCast 3 * kForrJuntaAmplitude (compileEchoToKForr c q)) (-1)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      le (1 : DyadicQ) (intCast 3 * kForrJuntaAmplitude (compileEchoToKForr c q))) := by
  rw [echo_reduces_to_whitebox_kforrelation, ← evalCircuitMat_echoCircuit_eq_one_sub_two_born]
  exact promiseBQP_iff_echo_amplitude_gap c q

/-! #### Converse Inclusion: Explicit `k`-Fold Forrelation Compiles Back to `Syntax.CircuitCode` -/

/-- Compile a single `Junta3Gate m` into `≤ 3` gates of `Syntax.CircuitCode m`. -/
def junta3ToCircuit {m : Nat} : Junta3Gate m → CircuitCode m
  | .const0 => []
  | .z a => [.pauliZ a]
  | .cz a b =>
      if h : a = b then [.pauliZ a]
      else [.hadamard b, .cnot a b h, .hadamard b]
  | .ccz a b c =>
      if hab : a = b then junta3ToCircuit (.cz a c)
      else if hac : a = c then junta3ToCircuit (.cz a b)
      else if hbc : b = c then junta3ToCircuit (.cz a b)
      else [.hadamard c, .toffoli a b c hab hac hbc, .hadamard c]

theorem junta3ToCircuit_length_le {m : Nat} (g : Junta3Gate m) :
    (junta3ToCircuit g).length ≤ 3 := by
  have hcz : ∀ a b : Fin m, (junta3ToCircuit (.cz a b)).length ≤ 3 := by
    intro a b; unfold junta3ToCircuit
    by_cases h : a = b <;> simp [h]
  cases g with
  | const0 => simp [junta3ToCircuit]
  | z a => simp [junta3ToCircuit]
  | cz a b => exact hcz a b
  | ccz a b c =>
      unfold junta3ToCircuit
      by_cases hab : a = b
      · subst hab; simp only [↓reduceDIte]; exact hcz a c
      · simp only [hab, ↓reduceDIte]
        by_cases hac : a = c
        · subst hac; simp only [↓reduceDIte]; exact hcz a b
        · simp only [hac, ↓reduceDIte]
          by_cases hbc : b = c
          · subst hbc; simp only [↓reduceDIte]; exact hcz a b
          · simp [hbc]

theorem evalCircuitMat_junta3ToCircuit {m : Nat} (g : Junta3Gate m) :
    evalCircuitMat (junta3ToCircuit g) = diagBasisQ g.eval := by
  have h1 : ∀ M : Mat (2 ^ m) (2 ^ m) DyadicQ, matScale (1 : DyadicQ) M = M :=
    fun _ => funext (fun _ => funext (fun _ => one_mul _))
  have hZ : ∀ a : Fin m, evalCircuitMat [.pauliZ a] = diagBasisQ (fun x => x a) := by
    intro a; simp only [evalCircuitMat, matMul_id_left]
    unfold evalGateMat GateCode.isHadamard gateIntMat diagBasisQ diagBasisIntMat
    simp only [Bool.false_eq_true, ↓reduceIte, h1]
  have hCZ : ∀ (a b : Fin m), evalCircuitMat (junta3ToCircuit (.cz a b)) =
      diagBasisQ (fun x => x a && x b) := by
    intro a b
    unfold junta3ToCircuit
    by_cases hab : a = b
    · subst hab; simp only [↓reduceDIte, hZ]
      congr 1; funext x; cases x a <;> rfl
    · simp only [hab, ↓reduceDIte]
      have hHCNOTH : evalCircuitMat [.hadamard b, .cnot a b hab, .hadamard b] =
          matMul (evalGateMat (.hadamard b))
            (matMul (evalGateMat (.cnot a b hab)) (evalGateMat (.hadamard b))) := by
        simp only [evalCircuitMat, matMul_id_left, matMul_assoc]
      rw [hHCNOTH, ← evalHDiagCircuitMat_rewriteGate (.cnot a b hab)]
      simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
      have hH : evalHDiagGateMat (.h b) = evalGateMat (.hadamard b) := rfl
      have hD : evalHDiagGateMat (.cz a b) = diagBasisQ (fun x => x a && x b) := by
        unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
        simp only [Bool.false_eq_true, ↓reduceIte, h1]
      rw [hH, hD]
      calc matMul (evalGateMat (.hadamard b))
              (matMul (matMul (matMul (evalGateMat (.hadamard b)) (diagBasisQ (fun x => x a && x b)))
                (evalGateMat (.hadamard b))) (evalGateMat (.hadamard b)))
          = matMul (matMul (evalGateMat (.hadamard b)) (evalGateMat (.hadamard b)))
              (matMul (diagBasisQ (fun x => x a && x b))
                (matMul (evalGateMat (.hadamard b)) (evalGateMat (.hadamard b)))) := by simp only [matMul_assoc]
        _ = diagBasisQ (fun x => x a && x b) := by
              rw [evalGateMat_sq, matMul_id_left, matMul_id_right]
  cases g with
  | const0 =>
      simp only [junta3ToCircuit, evalCircuitMat]
      rw [show Junta3Gate.eval (.const0 : Junta3Gate m) = fun _ => false from funext (fun _ => rfl)]
      exact (diagBasisQ_false m).symm
  | z a =>
      simp only [junta3ToCircuit]
      rw [show Junta3Gate.eval (.z a) = fun x => x a from funext (fun _ => rfl)]
      exact hZ a
  | cz a b =>
      rw [show Junta3Gate.eval (.cz a b) = fun x => x a && x b from funext (fun _ => rfl)]
      exact hCZ a b
  | ccz a b c =>
      unfold junta3ToCircuit
      by_cases hab : a = b
      · subst hab; simp only [↓reduceDIte, hCZ]
        congr 1; funext x; dsimp only [Junta3Gate.eval]; cases x a <;> cases x c <;> rfl
      · simp only [hab, ↓reduceDIte]
        by_cases hac : a = c
        · subst hac; simp only [↓reduceDIte, hCZ]
          congr 1; funext x; dsimp only [Junta3Gate.eval]; cases x a <;> cases x b <;> rfl
        · simp only [hac, ↓reduceDIte]
          by_cases hbc : b = c
          · subst hbc; simp only [↓reduceDIte, hCZ]
            congr 1; funext x; dsimp only [Junta3Gate.eval]; cases x a <;> cases x b <;> rfl
          · simp only [hbc, ↓reduceDIte]
            have hHTOFH : evalCircuitMat [.hadamard c, .toffoli a b c hab hac hbc, .hadamard c] =
                matMul (evalGateMat (.hadamard c))
                  (matMul (evalGateMat (.toffoli a b c hab hac hbc)) (evalGateMat (.hadamard c))) := by
              simp only [evalCircuitMat, matMul_id_left, matMul_assoc]
            rw [hHTOFH, ← evalHDiagCircuitMat_rewriteGate (.toffoli a b c hab hac hbc)]
            simp only [rewriteGateToHDiag, evalHDiagCircuitMat, matMul_id_left]
            have hH : evalHDiagGateMat (.h c) = evalGateMat (.hadamard c) := rfl
            have hD : evalHDiagGateMat (.ccz a b c) = diagBasisQ (fun x => x a && x b && x c) := by
              unfold evalHDiagGateMat HDiagGate.isH hDiagGateIntMat diagBasisQ
              simp only [Bool.false_eq_true, ↓reduceIte, h1]
            rw [hH, hD]
            calc matMul (evalGateMat (.hadamard c))
                    (matMul (matMul (matMul (evalGateMat (.hadamard c)) (diagBasisQ (fun x => x a && x b && x c)))
                      (evalGateMat (.hadamard c))) (evalGateMat (.hadamard c)))
                = matMul (matMul (evalGateMat (.hadamard c)) (evalGateMat (.hadamard c)))
                    (matMul (diagBasisQ (fun x => x a && x b && x c))
                      (matMul (evalGateMat (.hadamard c)) (evalGateMat (.hadamard c)))) := by simp only [matMul_assoc]
              _ = diagBasisQ (fun x => x a && x b && x c) := by
                    rw [evalGateMat_sq, matMul_id_left, matMul_id_right]

/-- Compile any explicit `k`-fold Forrelation list `gs : List (Junta3Gate m)` into a `CircuitCode m`. -/
def kForrToCircuit {m : Nat} : List (Junta3Gate m) → CircuitCode m
  | [] => hadamardAllCircuit m
  | g :: gs => hadamardAllCircuit m ++ junta3ToCircuit g ++ kForrToCircuit gs

theorem kForrToCircuit_length_le {m : Nat} (gs : List (Junta3Gate m)) :
    (kForrToCircuit gs).length ≤ (m + 3) * gs.length + m := by
  induction gs with
  | nil => simp [kForrToCircuit, hadamardAllCircuit_length]
  | cons g gs ih =>
      simp only [kForrToCircuit, List.length_append, List.length_cons, hadamardAllCircuit_length]
      have hg := junta3ToCircuit_length_le g
      have hmul : (m + 3) * (gs.length + 1) = (m + 3) * gs.length + (m + 3) := Nat.mul_succ _ _
      omega

/-- **Converse Inclusion (`kforrelation_in_circuitCode`)**:
    every explicit `k`-fold White-Box Forrelation list `gs : List (Junta3Gate m)` compiles to a
    `Syntax.CircuitCode m` of length `≤ (m + 3) * gs.length + m` whose `(0, 0)` matrix entry
    equals `kForrJuntaAmplitude gs` identically. -/
theorem kforrelation_in_circuitCode {m : Nat} (gs : List (Junta3Gate m)) :
    evalCircuitMat (kForrToCircuit gs) = kForrMat (gs.map Junta3Gate.eval) ∧
    evalCircuitMat (kForrToCircuit gs) (zeroBasis m) (zeroBasis m) = kForrJuntaAmplitude gs := by
  have hmat : evalCircuitMat (kForrToCircuit gs) = kForrMat (gs.map Junta3Gate.eval) := by
    induction gs with
    | nil => exact evalCircuitMat_hadamardAll_eq_hadamardCubeQ m
    | cons g gs ih =>
        simp only [kForrToCircuit, List.map_cons, kForrMat, evalCircuitMat_append, ih,
          evalCircuitMat_hadamardAll_eq_hadamardCubeQ, evalCircuitMat_junta3ToCircuit]
  exact ⟨hmat, by unfold kForrJuntaAmplitude kForrAmplitude; rw [hmat]⟩

/-! ### Section 5: Part 4 — Self-Dual Bent Parity-Flip, Suffix-XOR `2`-Forrelation Folding & Contragredient Invariance -/

/-- Canonical self-dual quadratic bent function on `2 * r` bits:
    `selfDualBent r x = ⨁_{i : Fin r} x_{2i} ∧ x_{2i+1}`. -/
def selfDualBent (r : Nat) (x : Fin (2 * r) → Bool) : Bool :=
  finXor (fun i : Fin r => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩)

private theorem selfDualBent_succ (r : Nat) (x : Fin (2 * r) → Bool) (b0 b1 : Bool) :
    selfDualBent (r + 1) (bsnoc (bsnoc x b0) b1) =
      xor (selfDualBent r x) (b0 && b1) := by
  unfold selfDualBent
  conv => lhs; unfold finXor
  congr 1
  · apply finXor_congr; intro i
    dsimp only [Fin.castSucc]
    simp only [Fin.val_castAdd]
    have h1 : bsnoc (bsnoc x b0) b1 ⟨2 * i.val, by omega⟩ = x ⟨2 * i.val, by omega⟩ := by
      unfold bsnoc
      have ha : 2 * i.val < 2 * r + 1 := by omega
      have hb : 2 * i.val < 2 * r := by omega
      simp [ha, hb]
    have h2 : bsnoc (bsnoc x b0) b1 ⟨2 * i.val + 1, by omega⟩ = x ⟨2 * i.val + 1, by omega⟩ := by
      unfold bsnoc
      have ha : 2 * i.val + 1 < 2 * r + 1 := by omega
      have hb : 2 * i.val + 1 < 2 * r := by omega
      simp [ha, hb]
    rw [h1, h2]
  · have h1 : bsnoc (bsnoc x b0) b1 ⟨2 * r, by omega⟩ = b0 := by
      unfold bsnoc
      have ha : 2 * r < 2 * r + 1 := by omega
      have hb : ¬ (2 * r < 2 * r) := Nat.lt_irrefl _
      simp [ha, hb]
    have h2 : bsnoc (bsnoc x b0) b1 ⟨2 * r + 1, by omega⟩ = b1 := by
      unfold bsnoc
      have ha : ¬ (2 * r + 1 < 2 * r + 1) := Nat.lt_irrefl _
      simp [ha]
    simp only [Fin.val_last]
    rw [h1, h2]

private theorem bitVecDot_bsnoc2 (m : Nat) (x y : Fin m → Bool) (b0 b1 c0 c1 : Bool) :
    bitVecDot (bsnoc (bsnoc x b0) b1) (bsnoc (bsnoc y c0) c1) =
      xor (bitVecDot x y) (xor (b0 && c0) (b1 && c1)) := by
  unfold bitVecDot
  conv => lhs; unfold finXor
  simp only [bsnoc_last, bsnoc_castSucc]
  conv => lhs; lhs; unfold finXor
  simp only [bsnoc_last, bsnoc_castSucc]
  cases finXor (fun i : Fin m => x i && y i) <;> cases (b0 && c0) <;> cases (b1 && c1) <;> rfl

/-- Exact Walsh-Hadamard transform of `selfDualBent r`:
    `∑_x (-1)^{b_r(x) ⊕ x · y} = 2^r · (-1)^{b_r(y)}` for every `y ∈ F_2^{2r}`. -/
theorem selfDualBent_walsh_sum :
    (r : Nat) → (y : Fin (2 * r) → Bool) →
    cubeSum (fun x : Fin (2 * r) → Bool => bsign (xor (selfDualBent r x) (bitVecDot x y))) =
      ((2 ^ r : Nat) : Int) * bsign (selfDualBent r y)
  | 0, y => by
      simp only [cubeSum, selfDualBent, bitVecDot, finXor, Nat.pow_zero]
      rfl
  | r + 1, y => by
      let y1 : Fin (2 * r + 1) → Bool := fun i => y i.castSucc
      let c1 : Bool := y (Fin.last (2 * r + 1))
      let y0 : Fin (2 * r) → Bool := fun i => y1 i.castSucc
      let c0 : Bool := y1 (Fin.last (2 * r))
      have hy_eta : bsnoc (bsnoc y0 c0) c1 = y := by
        have h1 : bsnoc y0 c0 = y1 := bsnoc_eta y1
        rw [h1]; exact bsnoc_eta y
      rw [← hy_eta, selfDualBent_succ]
      change cubeSum (fun z : Fin (2 * r + 1) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc z false)) (bitVecDot (bsnoc z false) (bsnoc (bsnoc y0 c0) c1)))) +
        cubeSum (fun z : Fin (2 * r + 1) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc z true)) (bitVecDot (bsnoc z true) (bsnoc (bsnoc y0 c0) c1)))) = _
      change (cubeSum (fun x : Fin (2 * r) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x false) false)) (bitVecDot (bsnoc (bsnoc x false) false) (bsnoc (bsnoc y0 c0) c1)))) +
        cubeSum (fun x : Fin (2 * r) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x true) false)) (bitVecDot (bsnoc (bsnoc x true) false) (bsnoc (bsnoc y0 c0) c1))))) +
        (cubeSum (fun x : Fin (2 * r) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x false) true)) (bitVecDot (bsnoc (bsnoc x false) true) (bsnoc (bsnoc y0 c0) c1)))) +
        cubeSum (fun x : Fin (2 * r) → Bool =>
          bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x true) true)) (bitVecDot (bsnoc (bsnoc x true) true) (bsnoc (bsnoc y0 c0) c1))))) = _
      have hterm : ∀ b0 b1 : Bool,
          cubeSum (fun x : Fin (2 * r) → Bool =>
            bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x b0) b1))
                       (bitVecDot (bsnoc (bsnoc x b0) b1) (bsnoc (bsnoc y0 c0) c1)))) =
          bsign (xor (b0 && b1) (xor (b0 && c0) (b1 && c1))) *
            (((2 ^ r : Nat) : Int) * bsign (selfDualBent r y0)) := by
        intro b0 b1
        have hcongr : (fun x : Fin (2 * r) → Bool =>
            bsign (xor (selfDualBent (r + 1) (bsnoc (bsnoc x b0) b1))
                       (bitVecDot (bsnoc (bsnoc x b0) b1) (bsnoc (bsnoc y0 c0) c1)))) =
            (fun x : Fin (2 * r) → Bool =>
              bsign (xor (b0 && b1) (xor (b0 && c0) (b1 && c1))) *
                bsign (xor (selfDualBent r x) (bitVecDot x y0))) := by
          funext x
          rw [selfDualBent_succ, bitVecDot_bsnoc2, ← bsign_xor]
          congr 1
          cases selfDualBent r x <;> cases (b0 && b1) <;>
            cases bitVecDot x y0 <;> cases (b0 && c0) <;> cases (b1 && c1) <;> rfl
        rw [hcongr, cubeSum_mul_left, selfDualBent_walsh_sum r y0]
      rw [hterm false false, hterm true false, hterm false true, hterm true true]
      have h4 : bsign (xor (false && false) (xor (false && c0) (false && c1))) +
                bsign (xor (true && false) (xor (true && c0) (false && c1))) +
                bsign (xor (false && true) (xor (false && c0) (true && c1))) +
                bsign (xor (true && true) (xor (true && c0) (true && c1))) =
                2 * bsign (c0 && c1) := by
        cases c0 <;> cases c1 <;> rfl
      have hfactor : ∀ (a0 a1 a2 a3 B : Int),
          (a0 * B + a1 * B) + (a2 * B + a3 * B) = (a0 + a1 + a2 + a3) * B := by
        intro a0 a1 a2 a3 B; poly_ring_r
      rw [hfactor, h4, bsign_xor, Nat.pow_succ, Int.natCast_mul]
      have h2nat : ((2 : Nat) : Int) = 2 := rfl
      rw [h2nat]; poly_ring_r

/-- **Self-Dual Bent `+1`-Eigenstate of `H^{⊗2r}` (`selfDualBent_hadamard_eigenstate`)**:
    `(H^{⊗2r} · D_{b_r} · H^{⊗2r}) |0^{2r}⟩ = (D_{b_r} · H^{⊗2r}) |0^{2r}⟩` in `DyadicQ`! -/
theorem selfDualBent_hadamard_eigenstate (r : Nat) (i : Fin (2 ^ (2 * r))) :
    matMul (hadamardCubeQ (2 * r))
      (matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r))) i (zeroBasis (2 * r)) =
    matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r)) i (zeroBasis (2 * r)) := by
  have hdiag_col : ∀ l : Fin (2 ^ (2 * r)),
      matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r)) l (zeroBasis (2 * r)) =
        npow invSqrt2Q (2 * r) * phaseR (selfDualBent r (basisBits l)) := by
    intro l
    rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
        ← basisBits_eq_rev_decodeBits l, hadamardCubeQ_entry, basisBits_zeroBasis]
    have hdot : bitVecDot (basisBits l) (fun _ : Fin (2 * r) => false) = false := bitVecDot_zero_right _
    rw [hdot, phaseR_false, mul_one, mul_comm]
  rw [hdiag_col i]
  change finSum (fun l : Fin (2 ^ (2 * r)) =>
    hadamardCubeQ (2 * r) i l *
      matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r)) l (zeroBasis (2 * r))) = _
  have hterm : ∀ l : Fin (2 ^ (2 * r)),
      hadamardCubeQ (2 * r) i l *
        matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r)) l (zeroBasis (2 * r)) =
      npow halfQ (2 * r) *
        intCast (bsign (xor (selfDualBent r (basisBits l)) (bitVecDot (basisBits l) (basisBits i)))) := by
    intro l
    rw [hdiag_col l, hadamardCubeQ_entry, bitVecDot_comm (basisBits i) (basisBits l),
        ← invSqrt2Q_npow_sq, ← phaseR_eq_intCast, phaseR_xor]
    poly_ring_r
  rw [finSum_congr hterm, finSum_mul_left, ← finSum_intCast]
  have hfin_cube : finSum (fun l : Fin (2 ^ (2 * r)) =>
      bsign (xor (selfDualBent r (basisBits l)) (bitVecDot (basisBits l) (basisBits i)))) =
      cubeSum (fun x : Fin (2 * r) → Bool => bsign (xor (selfDualBent r x) (bitVecDot x (basisBits i)))) := by
    rw [cubeSum_eq_finSum (R := Int)]
    let π : Fin (2 ^ (2 * r)) → Fin (2 ^ (2 * r)) := fun l => encodeBits (basisBits l)
    let τ : Fin (2 ^ (2 * r)) → Fin (2 ^ (2 * r)) := fun k => basisIndex (decodeBits k)
    have hcongr : (fun l : Fin (2 ^ (2 * r)) =>
        bsign (xor (selfDualBent r (basisBits l)) (bitVecDot (basisBits l) (basisBits i)))) =
        (fun l => bsign (xor (selfDualBent r (decodeBits (π l))) (bitVecDot (decodeBits (π l)) (basisBits i)))) := by
      funext l; dsimp only [π]; rw [decodeBits_encodeBits]
    rw [hcongr]
    have hbij := finSum_bijection (R := Int) π τ
      (fun l => by dsimp only [π, τ]; rw [decodeBits_encodeBits, basisIndex_basisBits])
      (fun k => by dsimp only [π, τ]; rw [basisBits_basisIndex, encodeBits_decodeBits])
      (fun idx => bsign (xor (selfDualBent r (decodeBits idx)) (bitVecDot (decodeBits idx) (basisBits i))))
    exact hbij
  rw [hfin_cube, selfDualBent_walsh_sum r (basisBits i), intCast_mul, ← phaseR_eq_intCast]
  have hscale : npow halfQ (2 * r) * intCast ((2 ^ r : Nat) : Int) = npow invSqrt2Q (2 * r) := by
    clear hdiag_col hterm hfin_cube i
    induction r with
    | zero =>
        change 1 * (intCast 1 : DyadicQ) = 1
        rw [intCast_one, one_mul]
    | succ k ih =>
        have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h2k, npow_add, npow_add, Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have h2h : npow halfQ 2 * (intCast ((2 : Nat) : Int) : DyadicQ) = npow invSqrt2Q 2 := by
          show (1 * halfQ * halfQ) * DyadicQ.mk (Dyadic.ofInt 2) = 1 * invSqrt2Q * invSqrt2Q
          rw [one_mul, one_mul, invSqrt2Q_sq]
          show DyadicQ.mk Dyadic.half * DyadicQ.mk Dyadic.half * DyadicQ.mk (Dyadic.ofInt 2) = DyadicQ.mk Dyadic.half
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_mul]
          exact Quotient.sound (by decide)
        calc npow halfQ (2 * k) * npow halfQ 2 * (intCast ((2 ^ k : Nat) : Int) * intCast ((2 : Nat) : Int))
            = (npow halfQ (2 * k) * intCast ((2 ^ k : Nat) : Int)) * (npow halfQ 2 * intCast ((2 : Nat) : Int)) := by
                poly_ring_r
          _ = npow invSqrt2Q (2 * k) * npow invSqrt2Q 2 := by rw [ih, h2h]
  calc npow halfQ (2 * r) * (intCast ((2 ^ r : Nat) : Int) * phaseR (selfDualBent r (basisBits i)))
      = (npow halfQ (2 * r) * intCast ((2 ^ r : Nat) : Int)) * phaseR (selfDualBent r (basisBits i)) := by poly_ring_r
    _ = npow invSqrt2Q (2 * r) * phaseR (selfDualBent r (basisBits i)) := by rw [hscale]

/-- **Exact `k ↦ k + 1` Bent Parity-Flip Theorem (`kForr_bent_parity_flip`)**:
    prepending `selfDualBent r` and XORing `selfDualBent r` into `f0` increases the fold count
    by `1` (turning odd-`k` into even-`k`) while preserving `kForrAmplitude` **identically**! -/
theorem kForr_bent_parity_flip (r : Nat)
    (f0 : (Fin (2 * r) → Bool) → Bool) (fs : List ((Fin (2 * r) → Bool) → Bool)) :
    kForrAmplitude (selfDualBent r :: (fun x => xor (f0 x) (selfDualBent r x)) :: fs) =
      kForrAmplitude (f0 :: fs) := by
  simp only [kForrAmplitude, kForrMat]
  have hlhs : matMul (matMul (kForrMat fs) (matMul (diagBasisQ (fun x => xor (f0 x) (selfDualBent r x))) (hadamardCubeQ (2 * r))))
      (matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r))) =
      matMul (kForrMat fs)
        (matMul (diagBasisQ (fun x => xor (f0 x) (selfDualBent r x)))
          (matMul (hadamardCubeQ (2 * r)) (matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r))))) := by
    simp only [matMul_assoc]
  rw [hlhs]
  change finSum (fun l : Fin (2 ^ (2 * r)) =>
    kForrMat fs (zeroBasis (2 * r)) l *
      matMul (diagBasisQ (fun x => xor (f0 x) (selfDualBent r x)))
        (matMul (hadamardCubeQ (2 * r)) (matMul (diagBasisQ (selfDualBent r)) (hadamardCubeQ (2 * r))))
        l (zeroBasis (2 * r))) =
    finSum (fun l : Fin (2 ^ (2 * r)) =>
      kForrMat fs (zeroBasis (2 * r)) l *
        matMul (diagBasisQ f0) (hadamardCubeQ (2 * r)) l (zeroBasis (2 * r)))
  apply finSum_congr; intro l
  congr 1
  rw [diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
      selfDualBent_hadamard_eigenstate r l,
      diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
      diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
      ← mul_assoc, ← phaseR_xor]
  congr 1
  congr 1
  rw [← basisBits_eq_rev_decodeBits l]
  cases f0 (basisBits l) <;> cases selfDualBent r (basisBits l) <;> rfl

/-- Lift a Boolean function on `m` bits to `m + 1` bits (ignoring the last wire `Fin.last m`). -/
def padFn1 {m : Nat} (f : (Fin m → Bool) → Bool) (x : Fin (m + 1) → Bool) : Bool :=
  f (fun q : Fin m => x q.castSucc)

private theorem hadamardCubeQ_succ_pack {m : Nat} (x1 x2 : Fin (2 ^ m)) (d1 d2 : Fin (2 ^ 1)) :
    hadamardCubeQ (m + 1) (packCleanIdx x1 d1) (packCleanIdx x2 d2) =
      hadamardCubeQ m x1 x2 * hadamardCubeQ 1 d1 d2 := by
  rw [hadamardCubeQ_entry, hadamardCubeQ_entry, hadamardCubeQ_entry]
  have hdot : bitVecDot (basisBits (packCleanIdx x1 d1)) (basisBits (packCleanIdx x2 d2)) =
      xor (bitVecDot (basisBits x1) (basisBits x2)) (bitVecDot (basisBits d1) (basisBits d2)) := by
    unfold bitVecDot
    conv => lhs; unfold finXor
    have h1 : (fun i : Fin m => basisBits (packCleanIdx x1 d1) i.castSucc &&
        basisBits (packCleanIdx x2 d2) i.castSucc) =
        (fun i : Fin m => basisBits x1 i && basisBits x2 i) := by
      funext i; rw [basisBits_packCleanIdx_left, basisBits_packCleanIdx_left]
    have h2 : (basisBits (packCleanIdx x1 d1) (Fin.last m) && basisBits (packCleanIdx x2 d2) (Fin.last m)) =
        finXor (fun i : Fin 1 => basisBits d1 i && basisBits d2 i) := by
      rw [basisBits_packCleanIdx_last, basisBits_packCleanIdx_last]
      simp only [finXor]
      have h0 : Fin.last 0 = (0 : Fin 1) := rfl
      rw [h0]; cases (basisBits d1 0 && basisBits d2 0) <;> rfl
    dsimp only
    rw [h1, h2]
  rw [hdot, phaseR_xor, npow_add]
  poly_ring_r

private theorem kForrMat_padFn1 {m : Nat} (fs : List ((Fin m → Bool) → Bool)) :
    ∀ (x1 x2 : Fin (2 ^ m)) (d1 d2 : Fin (2 ^ 1)),
    kForrMat (fs.map padFn1) (packCleanIdx x1 d1) (packCleanIdx x2 d2) =
      kForrMat fs x1 x2 *
        (if fs.length % 2 == 1 then matId 2 d1 d2 else hadamardCubeQ 1 d1 d2) := by
  induction fs with
  | nil =>
      intro x1 x2 d1 d2
      simp only [List.map_nil, kForrMat, List.length_nil]
      have h0 : ¬ ((0 % 2 == 1) = true) := by decide
      rw [ite_eq_right h0]
      exact hadamardCubeQ_succ_pack x1 x2 d1 d2
  | cons f fs ih =>
      intro x1 x2 d1 d2
      simp only [List.map_cons, kForrMat, List.length_cons]
      change finSum (fun l : Fin (2 ^ (m + 1)) =>
        kForrMat (fs.map padFn1) (packCleanIdx x1 d1) l *
          matMul (diagBasisQ (padFn1 f)) (hadamardCubeQ (m + 1)) l (packCleanIdx x2 d2)) = _
      rw [finSum_packCleanIdx]
      have hinner : ∀ lx : Fin (2 ^ m),
          finSum (fun ld : Fin (2 ^ 1) =>
            kForrMat (fs.map padFn1) (packCleanIdx x1 d1) (packCleanIdx lx ld) *
              matMul (diagBasisQ (padFn1 f)) (hadamardCubeQ (m + 1)) (packCleanIdx lx ld) (packCleanIdx x2 d2)) =
          (kForrMat fs x1 lx * matMul (diagBasisQ f) (hadamardCubeQ m) lx x2) *
            (if (fs.length + 1) % 2 == 1 then matId 2 d1 d2 else hadamardCubeQ 1 d1 d2) := by
        intro lx
        have hstep : ∀ ld : Fin (2 ^ 1),
            kForrMat (fs.map padFn1) (packCleanIdx x1 d1) (packCleanIdx lx ld) *
              matMul (diagBasisQ (padFn1 f)) (hadamardCubeQ (m + 1)) (packCleanIdx lx ld) (packCleanIdx x2 d2) =
            (kForrMat fs x1 lx * matMul (diagBasisQ f) (hadamardCubeQ m) lx x2) *
              ((if fs.length % 2 == 1 then matId 2 d1 ld else hadamardCubeQ 1 d1 ld) *
                hadamardCubeQ 1 ld d2) := by
          intro ld
          rw [ih x1 lx d1 ld,
              diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
              ← basisBits_eq_rev_decodeBits (packCleanIdx lx ld),
              hadamardCubeQ_succ_pack lx x2 ld d2,
              diagBasisQ_eq_diagPhaseQ, diagPhaseQ, matMul_diagPhaseMat_left,
              ← basisBits_eq_rev_decodeBits lx]
          have hpad : padFn1 f (basisBits (packCleanIdx lx ld)) = f (basisBits lx) := by
            unfold padFn1; congr 1; funext q; exact basisBits_packCleanIdx_left lx ld q
          rw [hpad]; poly_ring_r
        rw [finSum_congr hstep, finSum_mul_left]
        congr 1
        have hmod : fs.length % 2 = 0 ∨ fs.length % 2 = 1 := by
          have hlt : fs.length % 2 < 2 := Nat.mod_lt _ (by decide)
          cases hm : fs.length % 2 with
          | zero => exact Or.inl rfl
          | succ k =>
              cases k with
              | zero => exact Or.inr rfl
              | succ _ => rw [hm] at hlt; exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
        rcases hmod with hm | hm
        · have h1 : ¬ ((fs.length % 2 == 1) = true) := by rw [hm]; decide
          have h2 : ((fs.length + 1) % 2 == 1) = true := by rw [Nat.add_mod, hm]; rfl
          simp only [h1, h2, ↓reduceIte]
          exact congrFun (congrFun (hadamardCubeQ_sq 1) d1) d2
        · have h1 : (fs.length % 2 == 1) = true := by rw [hm]; rfl
          have h2 : ¬ (((fs.length + 1) % 2 == 1) = true) := by rw [Nat.add_mod, hm]; decide
          simp only [h1, h2, ↓reduceIte]
          exact congrFun (congrFun (matMul_id_left (hadamardCubeQ 1)) d1) d2
      rw [finSum_congr hinner, finSum_mul_right]
      rfl

/-- Padding an odd-length `k`-fold Forrelation list with 1 unused wire leaves `kForrAmplitude` invariant! -/
theorem kForrAmplitude_padFn1_of_odd {m : Nat} (fs : List ((Fin m → Bool) → Bool))
    (hodd : fs.length % 2 = 1) :
    kForrAmplitude (fs.map padFn1) = kForrAmplitude fs := by
  unfold kForrAmplitude
  have hz : packCleanIdx (zeroBasis m) (zeroBasis 1) = zeroBasis (m + 1) := by
    have hu := unpackCleanIdx_zeroBasis m
    calc packCleanIdx (zeroBasis m) (zeroBasis 1)
        = packCleanIdx (unpackCleanIdx (zeroBasis (m + 1))).1 (unpackCleanIdx (zeroBasis (m + 1))).2 := by
            rw [hu]
      _ = zeroBasis (m + 1) := packCleanIdx_unpackCleanIdx (zeroBasis (m + 1))
  rw [← hz, kForrMat_padFn1]
  have hb : (fs.length % 2 == 1) = true := by rw [hodd]; rfl
  rw [ite_eq_left hb]
  have hi : (matId 2 : Mat 2 2 DyadicQ) (zeroBasis 1) (zeroBasis 1) = 1 := rfl
  rw [hi, mul_one]

/-! #### Exact Invertible Suffix-XOR Bijection & Folding `2K`-Fold Forrelation → Cubic `2`-Forrelation -/

/-- Forward adjacent-block XOR map on `K` blocks of `m` bits (`Fin (m * K) → Bool`, where
    `m * (K + 1) = m * K + m` definitionally):
    `(adjXor w)_j = w_j ⊕ w_{j+1}` for `j < K - 1`, and `(adjXor w)_{K-1} = w_{K-1}`. -/
def adjXor {m K : Nat} (w : Fin (m * K) → Bool) : Fin (m * K) → Bool :=
  fun idx => if h : idx.val + m < m * K then xor (w idx) (w ⟨idx.val + m, h⟩) else w idx

/-- Fuel-bounded suffix-XOR map (`fuel = K` gives the exact two-sided inverse of `adjXor`). -/
def suffixXorAux {m K : Nat} (w : Fin (m * K) → Bool) : Nat → Fin (m * K) → Bool
  | 0, idx => w idx
  | fuel + 1, idx =>
      if h : idx.val + m < m * K then xor (w idx) (suffixXorAux w fuel ⟨idx.val + m, h⟩)
      else w idx

/-- Exact two-sided inverse of `adjXor`: `(suffixXor w)_j = ⨁_{r = j}^{K - 1} w_r`. -/
def suffixXor {m K : Nat} (w : Fin (m * K) → Bool) : Fin (m * K) → Bool :=
  suffixXorAux w K

private theorem suffixXorAux_extra {m K : Nat} (w : Fin (m * K) → Bool) :
    (fuel : Nat) → (idx : Fin (m * K)) → (m * K ≤ idx.val + m * fuel) →
    suffixXorAux w (fuel + 1) idx = suffixXorAux w fuel idx
  | 0, idx, h => by
      simp only [Nat.mul_zero, Nat.add_zero] at h
      exact absurd idx.isLt (Nat.not_lt.mpr h)
  | fuel + 1, idx, h => by
      unfold suffixXorAux
      by_cases hlt : idx.val + m < m * K
      · simp only [hlt, ↓reduceDIte]
        congr 1
        apply suffixXorAux_extra w fuel ⟨idx.val + m, hlt⟩
        have hmul : m * (fuel + 1) = m * fuel + m := Nat.mul_succ m fuel
        dsimp only; omega
      · simp only [hlt, ↓reduceDIte]

theorem adjXor_suffixXor {m K : Nat} (w : Fin (m * K) → Bool) :
    adjXor (suffixXor w) = w := by
  funext idx
  unfold adjXor suffixXor
  by_cases hlt : idx.val + m < m * K
  · simp only [hlt, ↓reduceDIte]
    have hstep : suffixXorAux w K idx =
        xor (w idx) (suffixXorAux w K ⟨idx.val + m, hlt⟩) := by
      cases K with
      | zero => exact absurd hlt (by simp)
      | succ K' =>
          have h1 : suffixXorAux w (K' + 1) idx =
              xor (w idx) (suffixXorAux w K' ⟨idx.val + m, hlt⟩) := by
            conv => lhs; unfold suffixXorAux
            simp only [hlt, ↓reduceDIte]
          rw [h1]
          congr 1
          symm
          apply suffixXorAux_extra w K' ⟨idx.val + m, hlt⟩
          have hmul : m * (K' + 1) = m * K' + m := Nat.mul_succ m K'
          dsimp only; omega
    rw [hstep]
    cases w idx <;> cases suffixXorAux w K ⟨idx.val + m, hlt⟩ <;> rfl
  · simp only [hlt, ↓reduceDIte]
    cases K with
    | zero => rfl
    | succ K' =>
        conv => lhs; unfold suffixXorAux
        simp only [hlt, ↓reduceDIte]

theorem suffixXor_adjXor {m K : Nat} (w : Fin (m * K) → Bool) :
    suffixXor (adjXor w) = w := by
  have hrec : ∀ (fuel : Nat) (idx : Fin (m * K)),
      (m * K ≤ idx.val + m * fuel) → suffixXorAux (adjXor w) fuel idx = w idx := by
    intro fuel
    induction fuel with
    | zero =>
        intro idx h
        simp only [Nat.mul_zero, Nat.add_zero] at h
        exact absurd idx.isLt (Nat.not_lt.mpr h)
    | succ fuel ih =>
        intro idx h
        conv => lhs; unfold suffixXorAux
        by_cases hlt : idx.val + m < m * K
        · simp only [hlt, ↓reduceDIte]
          have hnext : suffixXorAux (adjXor w) fuel ⟨idx.val + m, hlt⟩ = w ⟨idx.val + m, hlt⟩ := by
            apply ih ⟨idx.val + m, hlt⟩
            have hmul : m * (fuel + 1) = m * fuel + m := Nat.mul_succ m fuel
            dsimp only; omega
          rw [hnext]
          unfold adjXor; simp only [hlt, ↓reduceDIte]
          cases w idx <;> cases w ⟨idx.val + m, hlt⟩ <;> rfl
        · simp only [hlt, ↓reduceDIte]
          unfold adjXor; simp only [hlt, ↓reduceDIte]
  funext idx
  apply hrec K idx
  omega

/-- Adjacent-block XOR with final target vector `y : Fin m → Bool` XORed onto the last block. -/
def adjXorWithY {m K : Nat} (w : Fin (m * K) → Bool) (y : Fin m → Bool) : Fin (m * K) → Bool :=
  fun idx =>
    if h : idx.val + m < m * K then xor (w idx) (w ⟨idx.val + m, h⟩)
    else xor (w idx) (y ⟨idx.val + m - m * K, by
      have hlt := idx.isLt; omega⟩)

theorem adjXorWithY_zero {m K : Nat} (w : Fin (m * K) → Bool) :
    adjXorWithY w vecZero = adjXor w := by
  funext idx; unfold adjXorWithY adjXor
  by_cases h : idx.val + m < m * K
  · simp [h]
  · simp [h, vecZero, zeroVec]

private theorem kForrWalshMat_snoc {m : Nat} (fs : List ((Fin m → Bool) → Bool))
    (f : (Fin m → Bool) → Bool) :
    kForrWalshMat (fs ++ [f]) =
      matMul (walshMat m) (matMul (diagBasisIntMat f) (kForrWalshMat fs)) := by
  induction fs with
  | nil => simp [kForrWalshMat]
  | cons g gs ih =>
      simp only [List.cons_append, kForrWalshMat, ih, matMul_assoc]

/-- Extract the even-indexed functions (`f_1, f_3, …` 0-indexed) summed over `K` blocks of `m` bits. -/
def foldEvenF {m : Nat} : (K : Nat) → List ((Fin m → Bool) → Bool) → (Fin (m * K) → Bool) → Bool
  | 0, _, _ => false
  | K + 1, fs, u =>
      let prev := fs.take (2 * K)
      let fEven := fs.getD (2 * K + 1) (fun _ => false)
      xor (foldEvenF K prev (splitLeft (m := m * K) (n := m) u))
          (fEven (splitRight (m := m * K) (n := m) u))

/-- Extract the odd-indexed functions (`f_0, f_2, …` 0-indexed) before suffix-XOR reparameterization. -/
def foldOddRaw {m : Nat} : (K : Nat) → List ((Fin m → Bool) → Bool) → (Fin (m * K) → Bool) → Bool
  | 0, _, _ => false
  | K + 1, fs, w =>
      let prev := fs.take (2 * K)
      let fOdd := fs.getD (2 * K) (fun _ => false)
      xor (foldOddRaw K prev (splitLeft (m := m * K) (n := m) w))
          (fOdd (splitRight (m := m * K) (n := m) w))

/-- Final folded right-side function `G_odd(w̃) = foldOddRaw K fs (suffixXor w̃)` for `2`-Forrelation! -/
def foldOddG {m : Nat} (K : Nat) (fs : List ((Fin m → Bool) → Bool))
    (w : Fin (m * K) → Bool) : Bool :=
  foldOddRaw K fs (suffixXor w)

private theorem bitVecDot_appendVec {m n : Nat} (u1 w1 : Fin m → Bool) (u2 w2 : Fin n → Bool) :
    bitVecDot (appendVec u1 u2) (appendVec w1 w2) =
      xor (bitVecDot u1 w1) (bitVecDot u2 w2) := by
  unfold bitVecDot
  induction n with
  | zero =>
      have h1 : (fun i : Fin (m + 0) => appendVec u1 u2 i && appendVec w1 w2 i) =
          (fun i : Fin m => u1 i && w1 i) := by
        funext i; unfold appendVec; simp
      rw [h1]; simp [finXor]
  | succ n ih =>
      conv => lhs; unfold finXor
      conv => rhs; rhs; unfold finXor
      have hlast : (appendVec u1 u2 (Fin.last (m + n)) && appendVec w1 w2 (Fin.last (m + n))) =
          (u2 (Fin.last n) && w2 (Fin.last n)) := by
        unfold appendVec
        have hn : ¬ ((Fin.last (m + n)).val < m) := by simp [Fin.val_last]
        simp only [hn, ↓reduceDIte]
        have heq : (⟨(Fin.last (m + n)).val - m, by simp [Fin.val_last]⟩ : Fin (n + 1)) = Fin.last n := by
          ext; simp [Fin.val_last]
        rw [heq]
      have hpref : (fun i : Fin (m + n) => appendVec u1 u2 i.castSucc && appendVec w1 w2 i.castSucc) =
          (fun i : Fin (m + n) =>
            appendVec u1 (fun j : Fin n => u2 j.castSucc) i &&
            appendVec w1 (fun j : Fin n => w2 j.castSucc) i) := by
        funext i; unfold appendVec
        by_cases hi : i.val < m
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte]
        · simp only [Fin.val_castSucc, hi, ↓reduceDIte]; rfl
      dsimp only
      change (finXor (fun i : Fin (m + n) => appendVec u1 u2 i.castSucc && appendVec w1 w2 i.castSucc) ^^
          (appendVec u1 u2 (Fin.last (m + n)) && appendVec w1 w2 (Fin.last (m + n)))) = _
      rw [hlast, hpref, ih (fun j => u2 j.castSucc) (fun j => w2 j.castSucc)]
      cases finXor (fun i : Fin m => u1 i && w1 i) <;>
        cases finXor (fun j : Fin n => u2 j.castSucc && w2 j.castSucc) <;>
        cases (u2 (Fin.last n) && w2 (Fin.last n)) <;> rfl

private theorem adjXorWithY_appendVec {m K : Nat} (wPrev : Fin (m * K) → Bool) (wLast y : Fin m → Bool) :
    adjXorWithY (m := m) (K := K + 1) (appendVec wPrev wLast) y =
      appendVec (adjXorWithY (m := m) (K := K) wPrev wLast) (vecXor wLast y) := by
  funext idx
  unfold adjXorWithY appendVec vecXor
  have hKm : m * (K + 1) = m * K + m := Nat.mul_succ m K
  have hmul : m.mul K = m * K := rfl
  by_cases hlt : idx.val < m * K
  · have hlt2 : idx.val + m < m * (K + 1) := by omega
    simp only [hmul, hlt, hlt2, ↓reduceDIte]
    by_cases hlt3 : idx.val + m < m * K
    · simp only [hlt3, ↓reduceDIte]
    · simp only [hlt3, ↓reduceDIte]
  · have hnlt2 : ¬ (idx.val + m < m * (K + 1)) := by omega
    simp only [hmul, hlt, hnlt2, ↓reduceDIte]
    congr 1
    congr 1
    ext; dsimp; omega

private theorem kForrWalshMat_even_with_y {m : Nat} :
    (K : Nat) → (fs : List ((Fin m → Bool) → Bool)) → (fs.length = 2 * K) →
    (y : Fin m → Bool) →
    kForrWalshMat fs (basisIndex y) (zeroBasis m) =
      cubeSum (fun u : Fin (m * K) → Bool =>
        cubeSum (fun w : Fin (m * K) → Bool =>
          bsign (xor (xor (foldEvenF K fs u) (bitVecDot u (adjXorWithY w y)))
                     (foldOddRaw K fs w))))
  | 0, fs, hlen, y => by
      cases fs with
      | nil =>
          simp only [kForrWalshMat, walshMat_eq_basisBits, basisBits_zeroBasis]
          have hdot : bitVecDot (basisBits (basisIndex y)) (fun _ : Fin m => false) = false :=
            bitVecDot_zero_right _
          rw [hdot, phaseR_false]
          change (1 : Int) = cubeSum (fun _ : Fin 0 → Bool => cubeSum (fun _ : Fin 0 → Bool => bsign false))
          rfl
      | cons _ _ => simp at hlen
  | K + 1, fs, hlen, y => by
      let prev := fs.take (2 * K)
      let fOdd := fs.getD (2 * K) (fun _ => false)
      let fEven := fs.getD (2 * K + 1) (fun _ => false)
      have hlen_prev : prev.length = 2 * K := by
        dsimp only [prev]; rw [List.length_take]; omega
      have hgetD : ∀ (i : Nat) (hi : i < fs.length), fs.getD i (fun _ => false) = fs[i] := by
        intro i hi
        simp [List.getD, hi]
      have hfs_eq : fs = prev ++ [fOdd, fEven] := by
        apply List.ext_getElem
        · rw [List.length_append, hlen_prev, hlen]; simp; omega
        · intro i h1 h2
          by_cases hi : i < 2 * K
          · rw [List.getElem_append_left (by omega)]
            dsimp only [prev]; simp
          · rw [List.getElem_append_right (by omega)]
            by_cases hi0 : i = 2 * K
            · subst hi0
              simp only [hlen_prev, Nat.sub_self, List.getElem_cons_zero]
              exact (hgetD (2 * K) (by omega)).symm
            · have hi1 : i = 2 * K + 1 := by omega
              subst hi1
              have hsub : 2 * K + 1 - prev.length = 1 := by omega
              simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
              exact (hgetD (2 * K + 1) (by omega)).symm
      have hsnoc2 : kForrWalshMat (prev ++ [fOdd, fEven]) =
          matMul (walshMat m) (matMul (diagBasisIntMat fEven)
            (matMul (walshMat m) (matMul (diagBasisIntMat fOdd) (kForrWalshMat prev)))) := by
        have hsp : prev ++ [fOdd, fEven] = (prev ++ [fOdd]) ++ [fEven] := by simp
        rw [hsp, kForrWalshMat_snoc, kForrWalshMat_snoc]
      have hstep_val : kForrWalshMat fs (basisIndex y) (zeroBasis m) =
          cubeSum (fun uLast : Fin m → Bool =>
            cubeSum (fun wLast : Fin m → Bool =>
              bsign (xor (xor (fEven uLast) (bitVecDot uLast (vecXor wLast y))) (fOdd wLast)) *
                kForrWalshMat prev (basisIndex wLast) (zeroBasis m))) := by
        conv => lhs; rw [hfs_eq, hsnoc2]
        have hdiag_int : ∀ (g : (Fin m → Bool) → Bool) (M : Mat (2 ^ m) (2 ^ m) Int) (i j : Fin (2 ^ m)),
            matMul (diagBasisIntMat g) M i j = bsign (g (basisBits i)) * M i j := by
          intro g M i j
          unfold matMul diagBasisIntMat diagSignIntMat
          rw [finSum_eq_single i (fun l hl => by
            have hil : i ≠ l := Ne.symm hl; simp [hil])]
          simp [bsign]
        have hfin_cube : ∀ (F : (Fin m → Bool) → Int),
            finSum (fun idx : Fin (2 ^ m) => F (basisBits idx)) = cubeSum F := by
          intro F
          rw [cubeSum_eq_finSum (R := Int)]
          let π : Fin (2 ^ m) → Fin (2 ^ m) := fun l => encodeBits (basisBits l)
          let τ : Fin (2 ^ m) → Fin (2 ^ m) := fun k => basisIndex (decodeBits k)
          have hcongr : (fun idx : Fin (2 ^ m) => F (basisBits idx)) =
              (fun idx => F (decodeBits (π idx))) := by
            funext idx; dsimp only [π]; rw [decodeBits_encodeBits]
          rw [hcongr]
          have hbij := finSum_bijection (R := Int) π τ
            (fun l => by dsimp only [π, τ]; rw [decodeBits_encodeBits, basisIndex_basisBits])
            (fun k => by dsimp only [π, τ]; rw [basisBits_basisIndex, encodeBits_decodeBits])
            (fun idx => F (decodeBits idx))
          exact hbij
        change finSum (fun iu : Fin (2 ^ m) =>
          walshMat m (basisIndex y) iu *
            matMul (diagBasisIntMat fEven)
              (matMul (walshMat m) (matMul (diagBasisIntMat fOdd) (kForrWalshMat prev)))
              iu (zeroBasis m)) = _
        have hrew : (fun iu : Fin (2 ^ m) =>
            walshMat m (basisIndex y) iu *
              matMul (diagBasisIntMat fEven)
                (matMul (walshMat m) (matMul (diagBasisIntMat fOdd) (kForrWalshMat prev)))
                iu (zeroBasis m)) =
            (fun iu : Fin (2 ^ m) =>
              cubeSum (fun wLast : Fin m → Bool =>
                bsign (xor (xor (fEven (basisBits iu)) (bitVecDot (basisBits iu) (vecXor wLast y))) (fOdd wLast)) *
                  kForrWalshMat prev (basisIndex wLast) (zeroBasis m))) := by
          funext iu
          rw [hdiag_int, walshMat_eq_basisBits, basisBits_basisIndex]
          change phaseR (bitVecDot y (basisBits iu)) *
              (bsign (fEven (basisBits iu)) *
                finSum (fun iw : Fin (2 ^ m) =>
                  walshMat m iu iw *
                    matMul (diagBasisIntMat fOdd) (kForrWalshMat prev) iw (zeroBasis m))) = _
          rw [← Int.mul_assoc, ← finSum_mul_left]
          have hinner : (fun iw : Fin (2 ^ m) =>
              (phaseR (bitVecDot y (basisBits iu)) * bsign (fEven (basisBits iu))) *
                (walshMat m iu iw * matMul (diagBasisIntMat fOdd) (kForrWalshMat prev) iw (zeroBasis m))) =
              (fun iw : Fin (2 ^ m) =>
                bsign (xor (xor (fEven (basisBits iu)) (bitVecDot (basisBits iu) (vecXor (basisBits iw) y)))
                           (fOdd (basisBits iw))) *
                  kForrWalshMat prev (basisIndex (basisBits iw)) (zeroBasis m)) := by
            funext iw
            rw [hdiag_int, walshMat_eq_basisBits, basisIndex_basisBits,
                bitVecDot_xor_right, bitVecDot_comm y (basisBits iu), bsign_xor, bsign_xor, bsign_xor]
            have hp_eq : ∀ b : Bool, (phaseR b : Int) = bsign b := fun b => by cases b <;> rfl
            rw [hp_eq, hp_eq]; poly_ring_r
          rw [hinner]
          exact hfin_cube (fun wLast =>
            bsign (xor (xor (fEven (basisBits iu)) (bitVecDot (basisBits iu) (vecXor wLast y))) (fOdd wLast)) *
              kForrWalshMat prev (basisIndex wLast) (zeroBasis m))
        rw [hrew]
        exact hfin_cube (fun uLast =>
          cubeSum (fun wLast : Fin m → Bool =>
            bsign (xor (xor (fEven uLast) (bitVecDot uLast (vecXor wLast y))) (fOdd wLast)) *
              kForrWalshMat prev (basisIndex wLast) (zeroBasis m)))
      rw [hstep_val]
      have hih : ∀ wLast : Fin m → Bool,
          kForrWalshMat prev (basisIndex wLast) (zeroBasis m) =
            cubeSum (fun uPrev : Fin (m * K) → Bool =>
              cubeSum (fun wPrev : Fin (m * K) → Bool =>
                bsign (xor (xor (foldEvenF K prev uPrev) (bitVecDot uPrev (adjXorWithY wPrev wLast)))
                           (foldOddRaw K prev wPrev)))) :=
        fun wLast => kForrWalshMat_even_with_y K prev hlen_prev wLast
      simp only [hih]
      let G (uPrev : Fin (m * K) → Bool) (uLast : Fin m → Bool)
          (wPrev : Fin (m * K) → Bool) (wLast : Fin m → Bool) : Int :=
        bsign (xor (xor (foldEvenF (K + 1) fs (appendVec uPrev uLast))
                        (bitVecDot (appendVec uPrev uLast) (adjXorWithY (m := m) (K := K + 1) (appendVec wPrev wLast) y)))
                   (foldOddRaw (K + 1) fs (appendVec wPrev wLast)))
      have hlhs_expand :
          cubeSum (fun uLast : Fin m → Bool =>
            cubeSum (fun wLast : Fin m → Bool =>
              bsign (xor (xor (fEven uLast) (bitVecDot uLast (vecXor wLast y))) (fOdd wLast)) *
                cubeSum (fun uPrev : Fin (m * K) → Bool =>
                  cubeSum (fun wPrev : Fin (m * K) → Bool =>
                    bsign (xor (xor (foldEvenF K prev uPrev) (bitVecDot uPrev (adjXorWithY wPrev wLast)))
                               (foldOddRaw K prev wPrev)))))) =
          cubeSum (fun uPrev : Fin (m * K) → Bool =>
            cubeSum (fun uLast : Fin m → Bool =>
              cubeSum (fun wPrev : Fin (m * K) → Bool =>
                cubeSum (fun wLast : Fin m → Bool => G uPrev uLast wPrev wLast)))) := by
        have hxor6 : ∀ a b c d e f : Bool,
            xor (xor (xor a b) c) (xor (xor d e) f) = xor (xor (xor d a) (xor e b)) (xor f c) := by
          decide
        have hpull : ∀ (uLast wLast : Fin m → Bool),
            bsign (xor (xor (fEven uLast) (bitVecDot uLast (vecXor wLast y))) (fOdd wLast)) *
              cubeSum (fun uPrev : Fin (m * K) → Bool =>
                cubeSum (fun wPrev : Fin (m * K) → Bool =>
                  bsign (xor (xor (foldEvenF K prev uPrev) (bitVecDot uPrev (adjXorWithY wPrev wLast)))
                             (foldOddRaw K prev wPrev)))) =
            cubeSum (fun uPrev : Fin (m * K) → Bool =>
              cubeSum (fun wPrev : Fin (m * K) → Bool => G uPrev uLast wPrev wLast)) := by
          intro uLast wLast
          rw [← cubeSum_mul_left]
          congr 1; funext uPrev
          rw [← cubeSum_mul_left]
          congr 1; funext wPrev
          rw [← bsign_xor]
          dsimp only [G]
          congr 1
          simp only [foldEvenF, foldOddRaw, splitLeft_appendVec, splitRight_appendVec,
            adjXorWithY_appendVec, bitVecDot_appendVec]
          exact hxor6 _ _ _ _ _ _
        simp only [hpull]
        rw [cubeSum_comm (fun uLast wLast => cubeSum (fun uPrev => cubeSum (fun wPrev => G uPrev uLast wPrev wLast)))]
        have h1 : ∀ wLast : Fin m → Bool,
            cubeSum (fun uLast : Fin m → Bool => cubeSum (fun uPrev : Fin (m * K) → Bool => cubeSum (fun wPrev : Fin (m * K) → Bool => G uPrev uLast wPrev wLast))) =
            cubeSum (fun uPrev : Fin (m * K) → Bool => cubeSum (fun uLast : Fin m → Bool => cubeSum (fun wPrev : Fin (m * K) → Bool => G uPrev uLast wPrev wLast))) :=
          fun wLast => cubeSum_comm (fun uLast uPrev => cubeSum (fun wPrev => G uPrev uLast wPrev wLast))
        simp only [h1]
        rw [cubeSum_comm (fun wLast uPrev => cubeSum (fun uLast => cubeSum (fun wPrev => G uPrev uLast wPrev wLast)))]
        congr 1; funext uPrev
        rw [cubeSum_comm (fun wLast uLast => cubeSum (fun wPrev => G uPrev uLast wPrev wLast))]
        congr 1; funext uLast
        exact cubeSum_comm (fun wLast wPrev => G uPrev uLast wPrev wLast)
      rw [hlhs_expand]
      dsimp only [G]
      have hsplit_u : ∀ F : (Fin (m * (K + 1)) → Bool) → Int,
          cubeSum (fun uPrev : Fin (m * K) → Bool => cubeSum (fun uLast : Fin m → Bool => F (appendVec uPrev uLast))) =
            cubeSum F := by
        intro F
        rw [← cubeSum_appendVec (m := m * K) (n := m) (fun uPrev uLast => F (appendVec uPrev uLast))]
        congr 1; funext z
        congr 1; funext idx
        unfold appendVec splitLeft splitRight Fin.castAdd Fin.natAdd
        have hmul : m.mul K = m * K := rfl
        by_cases hi : idx.val < m * K
        · simp only [hmul, hi, ↓reduceDIte]
          congr 1
        · simp only [hmul, hi, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      rw [hsplit_u (fun u => cubeSum (fun wPrev : Fin (m * K) → Bool => cubeSum (fun wLast : Fin m → Bool =>
            bsign (xor (xor (foldEvenF (K + 1) fs u)
                            (bitVecDot u (adjXorWithY (m := m) (K := K + 1) (appendVec wPrev wLast) y)))
                       (foldOddRaw (K + 1) fs (appendVec wPrev wLast))))))]
      congr 1; funext u
      exact hsplit_u (fun w => bsign (xor (xor (foldEvenF (K + 1) fs u) (bitVecDot u (adjXorWithY w y))) (foldOddRaw (K + 1) fs w)))

/-- **Exact Suffix-XOR `2K`-Fold → `2`-Forrelation Integer Phase-Sum Theorem**:
    for ANY `2K` Boolean functions `fs : List ((Fin m → Bool) → Bool)`, the unnormalized `2K`-fold
    Forrelation integer sum equals `phaseSum (forrelationPhase (foldEvenF K fs) (foldOddG K fs))`
    on `M = m * K` bits with **ZERO** extra ancilla splitting! -/
theorem kForrWalshMat_even_eq_twoForr_phaseSum {m K : Nat}
    (fs : List ((Fin m → Bool) → Bool)) (hlen : fs.length = 2 * K) :
    kForrWalshMat fs (zeroBasis m) (zeroBasis m) =
      phaseSum (forrelationPhase (foldEvenF K fs) (foldOddG K fs)) := by
  have hz : basisIndex (vecZero (v := m)) = zeroBasis m := by
    unfold vecZero zeroVec
    rw [← basisBits_zeroBasis (n := m), basisIndex_basisBits]
  have hmain : kForrWalshMat fs (basisIndex (vecZero (v := m))) (zeroBasis m) =
      cubeSum (fun u : Fin (m * K) → Bool =>
        cubeSum (fun w : Fin (m * K) → Bool =>
          bsign (xor (xor (foldEvenF K fs u) (bitVecDot u (adjXorWithY w vecZero)))
                     (foldOddRaw K fs w)))) :=
    kForrWalshMat_even_with_y K fs hlen vecZero
  rw [hz] at hmain
  rw [hmain]
  unfold phaseSum
  have hsplit : cubeSum (fun z : Fin (m * K + m * K) → Bool =>
      bsign (forrelationPhase (foldEvenF K fs) (foldOddG K fs) z)) =
      cubeSum (fun u : Fin (m * K) → Bool =>
        cubeSum (fun w : Fin (m * K) → Bool =>
          bsign (xor (xor (foldEvenF K fs u) (bitVecDot u w)) (foldOddG K fs w)))) := by
    exact cubeSum_appendVec (fun u w =>
      bsign (xor (xor (foldEvenF K fs u) (bitVecDot u w)) (foldOddG K fs w)))
  rw [hsplit]
  congr 1; funext u
  rw [← cubeSum_bijection (suffixXor (m := m) (K := K)) (adjXor (m := m) (K := K))
      adjXor_suffixXor suffixXor_adjXor
      (fun w => bsign (xor (xor (foldEvenF K fs u) (bitVecDot u (adjXorWithY w vecZero))) (foldOddRaw K fs w)))]
  congr 1; funext wtilde
  rw [adjXorWithY_zero, adjXor_suffixXor]
  rfl

/-- **Exact Normalized `2K`-Fold → `2`-Forrelation Depth-Folding Law (`kForr_even_folds_to_2forrelation`)**:
    for ANY `2K` functions `fs` on `m` bits (`1 ≤ K`),
    `twoForrAmplitude (foldEvenF K fs) (foldOddG K fs) = (1/√2)^{(K - 1) * m} * kForrAmplitude fs`! -/
theorem kForr_even_folds_to_2forrelation {m K : Nat} (hK : 1 ≤ K)
    (fs : List ((Fin m → Bool) → Bool)) (hlen : fs.length = 2 * K) :
    twoForrAmplitude (foldEvenF K fs) (foldOddG K fs) =
      npow invSqrt2Q ((K - 1) * m) * kForrAmplitude fs := by
  unfold twoForrAmplitude kForrAmplitude
  rw [kForrMat_eq_walsh, hlen]
  simp only [matScale, intCastMat]
  rw [kForrWalshMat_even_eq_twoForr_phaseSum fs hlen, ← mul_assoc, ← npow_add]
  have hexp : 3 * (m * K) = (K - 1) * m + (2 * K + 1) * m := by
    have h1 : (K - 1) * m + (2 * K + 1) * m = ((K - 1) + (2 * K + 1)) * m := (Nat.add_mul _ _ _).symm
    have h2 : (K - 1) + (2 * K + 1) = 3 * K := by omega
    rw [h1, h2, Nat.mul_comm m K, Nat.mul_assoc]
  rw [hexp]

/-! #### End-to-End `CircuitCode n → White-Box Cubic 2-Forrelation (wbForrF c, wbForrG c)` -/

/-- Even half-width `r` such that `2 * r ≥ n + 1` (`2 * r = n + 1` if `n` odd, `n + 2` if `n` even). -/
def wbHalfWidth (n : Nat) : Nat := (n + 2) / 2

/-- Even-padded wire count `2 * wbHalfWidth n ∈ {n + 1, n + 2}`. -/
abbrev wbEvenWidth (n : Nat) : Nat := 2 * wbHalfWidth n

/-- Even-length (`2 * K`) list of degree-`≤ 3` phase functions on `wbEvenWidth n` bits
    representing `c : CircuitCode n` via Aaronson–Ambainis + self-dual bent parity-flip. -/
def compileCircuitToEvenKForr {n : Nat} (c : CircuitCode n) :
    List ((Fin (wbEvenWidth n) → Bool) → Bool) :=
  let raw : List ((Fin (n + 1) → Bool) → Bool) := (compileCircuitToKForr c).map Junta3Gate.eval
  let lifted : List ((Fin (wbEvenWidth n) → Bool) → Bool) :=
    if h : n + 1 = wbEvenWidth n then
      raw.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        f (fun q => x ⟨q.val, by omega⟩))
    else
      raw.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        padFn1 f (fun q => x ⟨q.val, by unfold wbEvenWidth wbHalfWidth at *; omega⟩))
  match lifted with
  | [] => []
  | f0 :: rest => selfDualBent (wbHalfWidth n) :: (fun x => xor (f0 x) (selfDualBent (wbHalfWidth n) x)) :: rest

/-- Number of paired blocks `K = (compileCircuitToEvenKForr c).length / 2 ≥ 1`. -/
def wbFoldBlocks {n : Nat} (c : CircuitCode n) : Nat :=
  1 + 2 * (rewriteCircuitToHDiag c).length

/-- Total bit-width `M = wbEvenWidth n * wbFoldBlocks c` of the folded `2`-Forrelation pair `(wbForrF c, wbForrG c)`. -/
abbrev wbForrWidth {n : Nat} (c : CircuitCode n) : Nat :=
  wbEvenWidth n * wbFoldBlocks c

/-- Explicit left Boolean function `wbForrF c : (Fin (wbForrWidth c) → Bool) → Bool` (degree `≤ 3`). -/
def wbForrF {n : Nat} (c : CircuitCode n) : (Fin (wbForrWidth c) → Bool) → Bool :=
  foldEvenF (wbFoldBlocks c) (compileCircuitToEvenKForr c)

/-- Explicit right Boolean function `wbForrG c : (Fin (wbForrWidth c) → Bool) → Bool` (degree `≤ 3`). -/
def wbForrG {n : Nat} (c : CircuitCode n) : (Fin (wbForrWidth c) → Bool) → Bool :=
  foldOddG (wbFoldBlocks c) (compileCircuitToEvenKForr c)

private theorem kForrAmplitude_cast_eq {m1 m2 : Nat} (heq : m1 = m2)
    (fs : List ((Fin m1 → Bool) → Bool)) :
    kForrAmplitude (fs.map (fun (f : (Fin m1 → Bool) → Bool) (x : Fin m2 → Bool) =>
        f (fun q => x ⟨q.val, heq ▸ q.isLt⟩))) =
      kForrAmplitude fs := by
  subst heq
  have hmap : fs.map (fun (f : (Fin m1 → Bool) → Bool) (x : Fin m1 → Bool) =>
      f (fun q => x ⟨q.val, q.isLt⟩)) = fs := by
    induction fs with
    | nil => rfl
    | cons f rest ih => simp [ih]
  rw [hmap]

theorem compileCircuitToEvenKForr_length {n : Nat} (c : CircuitCode n) :
    (compileCircuitToEvenKForr c).length = 2 * wbFoldBlocks c := by
  have hraw : ((compileCircuitToKForr c).map Junta3Gate.eval).length =
      1 + 4 * (rewriteCircuitToHDiag c).length := by
    rw [List.length_map]; exact compileHDiagToKForr_length (rewriteCircuitToHDiag c)
  unfold compileCircuitToEvenKForr wbFoldBlocks
  dsimp only
  by_cases h : n + 1 = wbEvenWidth n
  · simp only [h, ↓reduceDIte]
    generalize hl : List.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        f (fun q => x ⟨q.val, by omega⟩)) ((compileCircuitToKForr c).map Junta3Gate.eval) = lifted
    cases lifted with
    | nil =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw] at hlen; simp at hlen
    | cons f0 rest =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw, List.length_cons] at hlen
        simp only [List.length_cons]; omega
  · simp only [h, ↓reduceDIte]
    generalize hl : List.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        padFn1 f (fun q => x ⟨q.val, by unfold wbEvenWidth wbHalfWidth at *; omega⟩))
        ((compileCircuitToKForr c).map Junta3Gate.eval) = lifted
    cases lifted with
    | nil =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw] at hlen; simp at hlen
    | cons f0 rest =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw, List.length_cons] at hlen
        simp only [List.length_cons]; omega

theorem kForrAmplitude_compileCircuitToEvenKForr {n : Nat} (c : CircuitCode n) :
    kForrAmplitude (compileCircuitToEvenKForr c) =
      kForrJuntaAmplitude (compileCircuitToKForr c) := by
  have hraw_len : ((compileCircuitToKForr c).map Junta3Gate.eval).length =
      1 + 4 * (rewriteCircuitToHDiag c).length := by
    rw [List.length_map]; exact compileHDiagToKForr_length (rewriteCircuitToHDiag c)
  have hodd : ((compileCircuitToKForr c).map Junta3Gate.eval).length % 2 = 1 := by
    rw [hraw_len]; omega
  unfold compileCircuitToEvenKForr kForrJuntaAmplitude
  dsimp only
  by_cases h : n + 1 = wbEvenWidth n
  · simp only [h, ↓reduceDIte]
    generalize hl : List.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        f (fun q => x ⟨q.val, by omega⟩)) ((compileCircuitToKForr c).map Junta3Gate.eval) = lifted
    cases lifted with
    | nil =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw_len] at hlen; simp at hlen
    | cons f0 rest =>
        dsimp only
        rw [kForr_bent_parity_flip, ← hl]
        exact kForrAmplitude_cast_eq h _
  · simp only [h, ↓reduceDIte]
    have h2 : n + 2 = wbEvenWidth n := by unfold wbEvenWidth wbHalfWidth at *; omega
    generalize hl : List.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
        padFn1 f (fun q => x ⟨q.val, by unfold wbEvenWidth wbHalfWidth at *; omega⟩))
        ((compileCircuitToKForr c).map Junta3Gate.eval) = lifted
    cases lifted with
    | nil =>
        have hlen := congrArg List.length hl
        rw [List.length_map, hraw_len] at hlen; simp at hlen
    | cons f0 rest =>
        dsimp only
        rw [kForr_bent_parity_flip, ← hl]
        have hcomp : List.map (fun (f : (Fin (n + 1) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
              padFn1 f (fun q => x ⟨q.val, by unfold wbEvenWidth wbHalfWidth at *; omega⟩))
            ((compileCircuitToKForr c).map Junta3Gate.eval) =
            (((compileCircuitToKForr c).map Junta3Gate.eval).map padFn1).map
              (fun (g : (Fin (n + 2) → Bool) → Bool) (x : Fin (wbEvenWidth n) → Bool) =>
                g (fun q => x ⟨q.val, h2 ▸ q.isLt⟩)) := by
          symm
          rw [List.map_map]
          rfl
        rw [hcomp, kForrAmplitude_cast_eq h2, kForrAmplitude_padFn1_of_odd _ hodd]

/-- **Universal `CircuitCode → White-Box Cubic 2-Forrelation` Theorem (`circuit_reduces_to_whitebox_2forrelation`)**:
    for EVERY `c : CircuitCode n`, the explicit degree-`≤ 3` pair `(wbForrF c, wbForrG c)` on
    `M = wbForrWidth c` bits satisfies
    `twoForrAmplitude (wbForrF c) (wbForrG c) = (1/√2)^{(K-1) * m_even} * (1/√2)^{odd(h')} * evalCircuitMat c 0 0`. -/
theorem circuit_reduces_to_whitebox_2forrelation {n : Nat} (c : CircuitCode n) :
    twoForrAmplitude (wbForrF c) (wbForrG c) =
      npow invSqrt2Q ((wbFoldBlocks c - 1) * wbEvenWidth n) *
        ((if hDiagHCount (rewriteCircuitToHDiag c) % 2 == 1 then invSqrt2Q else 1) *
          evalCircuitMat c (zeroBasis n) (zeroBasis n)) := by
  unfold wbForrF wbForrG
  have hK : 1 ≤ wbFoldBlocks c := by unfold wbFoldBlocks; omega
  rw [kForr_even_folds_to_2forrelation hK (compileCircuitToEvenKForr c) (compileCircuitToEvenKForr_length c),
      kForrAmplitude_compileCircuitToEvenKForr,
      circuit_reduces_to_whitebox_kforrelation]

/-- **Universal Echo → White-Box Cubic 2-Forrelation Theorem (`echo_reduces_to_whitebox_2forrelation`)**:
    for EVERY `c : CircuitCode n` and wire `q : Fin n`, writing `ec := echoCircuit c q`:
    `twoForrAmplitude (wbForrF ec) (wbForrG ec) = (1/√2)^{(wbFoldBlocks ec - 1) * wbEvenWidth n} * (1 - 2 * bornAcceptProb c q)`!
    Equivalently, the exact integer `2`-Forrelation phase sum scales with pure dyadic factor
    `halfQ^{((wbFoldBlocks ec - 1) * wbEvenWidth n) / 2}` (no `√2` at all since `wbEvenWidth n` is even!). -/
theorem echo_reduces_to_whitebox_2forrelation {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let ec := echoCircuit c q
    twoForrAmplitude (wbForrF ec) (wbForrG ec) =
      npow halfQ ((wbFoldBlocks ec - 1) * wbHalfWidth n) *
        (1 - (intCast 2 : DyadicQ) * bornAcceptProb c q) := by
  intro ec
  unfold wbForrF wbForrG
  have hK : 1 ≤ wbFoldBlocks ec := by unfold wbFoldBlocks; omega
  rw [kForr_even_folds_to_2forrelation hK (compileCircuitToEvenKForr ec) (compileCircuitToEvenKForr_length ec),
      kForrAmplitude_compileCircuitToEvenKForr]
  change npow invSqrt2Q ((wbFoldBlocks ec - 1) * wbEvenWidth n) * kForrJuntaAmplitude (compileEchoToKForr c q) = _
  rw [echo_reduces_to_whitebox_kforrelation]
  congr 1
  unfold wbEvenWidth
  have hexp : (wbFoldBlocks ec - 1) * (2 * wbHalfWidth n) =
      (wbFoldBlocks ec - 1) * wbHalfWidth n + (wbFoldBlocks ec - 1) * wbHalfWidth n := by
    have h1 : (wbFoldBlocks ec - 1) * (2 * wbHalfWidth n) =
        2 * ((wbFoldBlocks ec - 1) * wbHalfWidth n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (wbFoldBlocks ec - 1) 2, Nat.mul_assoc]
    omega
  rw [hexp, npow_add, invSqrt2Q_npow_sq]

/-- **Exact Scaled `2`-Forrelation Promise Gap Equivalence (`echo_2forrelation_gap_iff`)**:
    writing `ec := echoCircuit c q` and `E := (wbFoldBlocks ec - 1) * wbHalfWidth n`:
    - `bornAcceptProb c q ≥ 2/3  ↔  3 * 2^E * twoForrAmplitude (wbForrF ec) (wbForrG ec) ≤ -1`
    - `bornAcceptProb c q ≤ 1/3  ↔  1 ≤ 3 * 2^E * twoForrAmplitude (wbForrF ec) (wbForrG ec)`. -/
theorem echo_2forrelation_gap_iff {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let ec := echoCircuit c q
    let E := (wbFoldBlocks ec - 1) * wbHalfWidth n
    (le (intCast 2 : DyadicQ) (intCast 3 * bornAcceptProb c q) ↔
      le (intCast 3 * ((intCast ((2 ^ E : Nat) : Int) : DyadicQ) * twoForrAmplitude (wbForrF ec) (wbForrG ec))) (-1)) ∧
    (le (intCast 3 * bornAcceptProb c q) (1 : DyadicQ) ↔
      le (1 : DyadicQ) (intCast 3 * ((intCast ((2 ^ E : Nat) : Int) : DyadicQ) * twoForrAmplitude (wbForrF ec) (wbForrG ec)))) := by
  intro ec E
  have h2pow_half : ∀ r : Nat, (intCast ((2 ^ r : Nat) : Int) : DyadicQ) * npow halfQ r = 1 := by
    intro r
    induction r with
    | zero => change (intCast 1 : DyadicQ) * 1 = 1; rw [intCast_one, one_mul]
    | succ k ih =>
        rw [Nat.pow_succ, Int.natCast_mul, intCast_mul]
        have hnp : npow halfQ (k + 1) = npow halfQ k * halfQ := rfl
        have h2h : (intCast ((2 : Nat) : Int) : DyadicQ) * halfQ = 1 := by
          show DyadicQ.mk (Dyadic.ofInt 2) * DyadicQ.mk Dyadic.half = 1
          rw [← DyadicQ.mk_mul, ← DyadicQ.mk_one]; exact Quotient.sound (by decide)
        rw [hnp]
        calc (intCast ((2 ^ k : Nat) : Int) : DyadicQ) * intCast ((2 : Nat) : Int) * (npow halfQ k * halfQ)
            = ((intCast ((2 ^ k : Nat) : Int) : DyadicQ) * npow halfQ k) *
                ((intCast ((2 : Nat) : Int) : DyadicQ) * halfQ) := by poly_ring_r
          _ = 1 := by rw [ih, h2h, one_mul]
  have hres : (intCast ((2 ^ E : Nat) : Int) : DyadicQ) * twoForrAmplitude (wbForrF ec) (wbForrG ec) =
      evalCircuitMat (echoCircuit c q) (zeroBasis n) (zeroBasis n) := by
    rw [echo_reduces_to_whitebox_2forrelation c q, ← mul_assoc, h2pow_half E, one_mul,
        evalCircuitMat_echoCircuit_eq_one_sub_two_born]
  rw [hres]
  exact promiseBQP_iff_echo_amplitude_gap c q

/-! #### Exact Contragredient `GL(M, F_2)` Affine-Mask Invariance of `2`-Forrelation -/

/-- Matrix transpose over `F_2`. -/
def transposeF2 {m n : Nat} (A : Fin m → Fin n → Bool) : Fin n → Fin m → Bool :=
  fun i j => A j i

theorem bitVecDot_matVecF2_transpose {m n : Nat} (A : Fin m → Fin n → Bool)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    bitVecDot (matVecF2 A x) y = bitVecDot x (matVecF2 (transposeF2 A) y) := by
  unfold bitVecDot matVecF2 transposeF2
  have h1 : (fun i : Fin m => finXor (fun j : Fin n => A i j && x j) && y i) =
      (fun i : Fin m => finXor (fun j : Fin n => x j && (A i j && y i))) := by
    funext i; rw [and_finXor_left]; apply finXor_congr; intro j
    cases A i j <;> cases x j <;> cases y i <;> rfl
  rw [h1, finXor_comm]
  apply finXor_congr; intro j
  rw [and_finXor_right]

/-- **Exact Contragredient `GL(M, F_2)` Affine-Mask Invariance Theorem (`forrelation_contragredient_invariance`)**:
    for ANY invertible `M × M` `F_2` matrix pair `(A, A_inv)` (`A · A_inv = I`, `A_inv · A = I`),
    affine shifts `c, a : Fin M → Bool`, global phase bit `α : Bool`, and Boolean functions `f, g`:
    `f'(z) = f(A z ⊕ c) ⊕ (a · z) ⊕ α`,
    `g'(w) = g(A_inv^T (w ⊕ a)) ⊕ ((w ⊕ a) · A_inv c) ⊕ α`
    preserve `phaseSum (forrelationPhase f' g') = phaseSum (forrelationPhase f g)` and
    `twoForrAmplitude f' g' = twoForrAmplitude f g` **identically**! -/
theorem forrelation_contragredient_invariance {M : Nat}
    (A A_inv : Fin M → Fin M → Bool)
    (hL : matMulF2 A_inv A = matIdF2 M) (hR : matMulF2 A A_inv = matIdF2 M)
    (c a : Fin M → Bool) (α : Bool) (f g : (Fin M → Bool) → Bool) :
    let f' : (Fin M → Bool) → Bool :=
      fun z => xor (xor (f (vecXor (matVecF2 A z) c)) (bitVecDot a z)) α
    let g' : (Fin M → Bool) → Bool :=
      fun w => xor (xor (g (matVecF2 (transposeF2 A_inv) (vecXor w a)))
                        (bitVecDot (vecXor w a) (matVecF2 A_inv c))) α
    phaseSum (forrelationPhase f' g') = phaseSum (forrelationPhase f g) ∧
    twoForrAmplitude f' g' = twoForrAmplitude f g := by
  intro f' g'
  have hsum : phaseSum (forrelationPhase f' g') = phaseSum (forrelationPhase f g) := by
    unfold phaseSum
    have hsplit : ∀ (p q : (Fin M → Bool) → Bool),
        cubeSum (fun z : Fin (M + M) → Bool => bsign (forrelationPhase p q z)) =
          cubeSum (fun x : Fin M → Bool => cubeSum (fun y : Fin M → Bool =>
            bsign (xor (xor (p x) (bitVecDot x y)) (q y)))) :=
      fun p q => cubeSum_appendVec (fun x y => bsign (xor (xor (p x) (bitVecDot x y)) (q y)))
    rw [hsplit f' g', hsplit f g]
    let σz : (Fin M → Bool) → (Fin M → Bool) := fun z => vecXor (matVecF2 A z) c
    let ρz : (Fin M → Bool) → (Fin M → Bool) := fun x => matVecF2 A_inv (vecXor x c)
    have hσz_L : ∀ z, ρz (σz z) = z := by
      intro z; dsimp only [σz, ρz]
      rw [vecXor_cancel_right, matVecF2_comp, hL, matVecF2_id]
    have hσz_R : ∀ x, σz (ρz x) = x := by
      intro x; dsimp only [σz, ρz]
      rw [matVecF2_comp, hR, matVecF2_id, vecXor_cancel_right]
    let σw : (Fin M → Bool) → (Fin M → Bool) := fun w => matVecF2 (transposeF2 A_inv) (vecXor w a)
    let ρw : (Fin M → Bool) → (Fin M → Bool) := fun y => vecXor (matVecF2 (transposeF2 A) y) a
    have hmul_T : ∀ (P Q : Fin M → Fin M → Bool),
        matMulF2 (transposeF2 P) (transposeF2 Q) = transposeF2 (matMulF2 Q P) := by
      intro P Q; funext i j; unfold matMulF2 transposeF2
      apply finXor_congr; intro l; exact Bool.and_comm _ _
    have hid_T : transposeF2 (matIdF2 M) = matIdF2 M := by
      funext i j; unfold transposeF2 matIdF2
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    have hσw_L : ∀ w, ρw (σw w) = w := by
      intro w; dsimp only [σw, ρw]
      rw [matVecF2_comp, hmul_T, hL, hid_T, matVecF2_id, vecXor_cancel_right]
    have hσw_R : ∀ y, σw (ρw y) = y := by
      intro y; dsimp only [σw, ρw]
      rw [vecXor_cancel_right, matVecF2_comp, hmul_T, hR, hid_T, matVecF2_id]
    rw [← cubeSum_bijection ρz σz hσz_R hσz_L]
    congr 1; funext x
    rw [← cubeSum_bijection ρw σw hσw_R hσw_L]
    congr 1; funext y
    congr 1
    dsimp only [f', g']
    have hx_eq : vecXor (matVecF2 A (ρz x)) c = x := hσz_R x
    have hy_eq : matVecF2 (transposeF2 A_inv) (vecXor (ρw y) a) = y := hσw_R y
    have hwa : vecXor (ρw y) a = matVecF2 (transposeF2 A) y := vecXor_cancel_right _ a
    rw [hx_eq, hy_eq, hwa]
    have hdot1 : bitVecDot (ρz x) (ρw y) =
        xor (bitVecDot (ρz x) (matVecF2 (transposeF2 A) y)) (bitVecDot (ρz x) a) :=
      bitVecDot_xor_right _ _ _
    have hdot2 : bitVecDot (ρz x) (matVecF2 (transposeF2 A) y) =
        xor (bitVecDot x y) (bitVecDot c y) := by
      rw [← bitVecDot_matVecF2_transpose A (ρz x) y]
      dsimp only [ρz]
      rw [matVecF2_comp, hR, matVecF2_id, bitVecDot_xor_left]
    have hdot3 : bitVecDot (matVecF2 (transposeF2 A) y) (matVecF2 A_inv c) = bitVecDot c y := by
      rw [bitVecDot_comm, ← bitVecDot_matVecF2_transpose A (matVecF2 A_inv c) y,
          matVecF2_comp, hR, matVecF2_id]
    have hdot4 : bitVecDot a (ρz x) = bitVecDot (ρz x) a := bitVecDot_comm _ _
    rw [hdot1, hdot2, hdot3, hdot4]
    cases f x <;> cases g y <;> cases bitVecDot x y <;>
      cases bitVecDot c y <;> cases bitVecDot (ρz x) a <;> cases α <;> rfl
  exact ⟨hsum, by unfold twoForrAmplitude; rw [hsum]⟩

end PvPCore
