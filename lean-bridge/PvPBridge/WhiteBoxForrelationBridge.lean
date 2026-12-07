/-
  PvPBridge/WhiteBoxForrelationBridge.lean
  Dual-layer formal bridge connecting `PvPCore.WhiteBoxForrelation` (universal Echo Reduction,
  `Gap-CubicPhase` compiler, Aaronson-Ambainis `PromiseBQP`-completeness of explicit `k`-fold
  White-Box Forrelation, self-dual bent parity-flip + suffix-XOR `2`-Forrelation depth folding,
  and exact `GL(M, F_2)` contragredient invariance) with `CslibFrontier`'s promise complexity
  classes (`Cslib.Complexity.PromiseProblem`, `PromiseP`, `PromiseProblem.PolyTimeReducible`,
  `PromiseProblem.SolvedBy`) and `PvPBridge.QuantumMCSPBridge` (`Cslib.MCSP`):

  1. Five Concrete `Cslib.Complexity.PromiseProblem` Instances (with proved `disjoint` fields):
     - `PromiseCircuitAccept`: universal `{H, X, Z, CNOT, Toffoli}` Born acceptance (`≥ 2/3` vs `≤ 1/3`)
     - `PromiseEchoAmp`: universal single-amplitude echo (`⟨0^n|U|0^n⟩ ≤ -1/3` vs `≥ +1/3`)
     - `PromiseWBKForr`: explicit `k`-fold White-Box Forrelation (`Junta3Gate` layers, exact scale `1`)
     - `PromiseGapCubicPhase`: degree-`≤ 3` `F_2` phase-hypergraph integer sum gap (`3 * S ≤ -2^K` vs `≥ 2^K`)
     - `PromiseScaledWB2Forr`: folded White-Box `2`-Forrelation with dyadic scale exponent `E`
  2. Exact Gap-Preserving Reductions (`Set.MapsTo` on `.yes` and `.no`) & Converse Embedding:
     - `reduceCircuitToEcho`, `reduceCircuitToWBKForr`, `reduceWBKForrToEcho` (converse!),
       `reduceCircuitToGapCubic`, `reduceCircuitToScaled2Forr`, plus exact `GL(M, F_2)`
       contragredient automorphism `contragredientMaskInstance_preserves_PromiseScaledWB2Forr`.
  3. `Cslib.Complexity.PromiseProblem.PolyTimeReducible` & `PromiseP` Collapse Equivalences:
     - `wbKForr_in_PromiseP_implies_circuitAccept_in_PromiseP` (+ contrapositive hardness transfer),
     - `echoAmp_in_PromiseP_implies_wbKForr_in_PromiseP` (converse containment),
     - `gapCubic_in_PromiseP_implies_circuitAccept_in_PromiseP`,
     - `scaled2Forr_in_PromiseP_implies_circuitAccept_in_PromiseP`.
  4. Point-by-Point `PvPCore.InMQCSP` / `Cslib.MCSP` Collapse:
     - `bornComputesBool_reduces_to_PromiseWBKForr` / `GapCubic` / `ScaledWB2Forr`,
     - `wbKForr_decider_evaluates_all_MQCSP`: any decider solving `PromiseWBKForr` (or
       `PromiseGapCubicPhase` or `PromiseScaledWB2Forr`) computes `PvPCore.mqcspEval n a c`
       exactly on every bounded-error quantum circuit in `PvPCore.InMQCSP n a s`.
-/

import PvPCore.WhiteBoxForrelation
import PvPBridge.MathlibExports
import PvPBridge.QuantumMCSPBridge
import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

namespace PvPBridge

open Cslib Cslib.Complexity Cslib.Complexity.PromiseProblem Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Helper Abbreviations for `PvPCore.DyadicQ` Order & Scaling -/

/-- Local abbreviation for the ordered-ring `≤` on `PvPCore.DyadicQ`. -/
abbrev dyadicLe (a b : PvPCore.DyadicQ) : Prop :=
  PvPCore.LinearOrderedCommRing.le a b

/-- Local abbreviation for integer embedding into `PvPCore.DyadicQ`. -/
abbrev dyadicInt (z : ℤ) : PvPCore.DyadicQ :=
  PvPCore.CommRingOps.intCast z

private theorem dyadic_le_trans {a b c : PvPCore.DyadicQ}
    (hab : dyadicLe a b) (hbc : dyadicLe b c) : dyadicLe a c := by
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (PvPCore.LinearOrderedCommRing.lt_trans h1 h2)
    · exact Or.inl h1
  · exact hbc

private theorem dyadic_not_two_le_one : ¬ dyadicLe (dyadicInt 2) (1 : PvPCore.DyadicQ) := by
  intro h
  have h12 : (1 : PvPCore.DyadicQ) < dyadicInt 2 := by
    rw [← PvPCore.LinearOrderedCommRing.sub_pos_iff]
    have hsub : dyadicInt 2 - (1 : PvPCore.DyadicQ) = 1 := by
      show PvPCore.DyadicQ.mk (PvPCore.Dyadic.ofInt 2) - PvPCore.DyadicQ.mk PvPCore.Dyadic.one =
        PvPCore.DyadicQ.mk PvPCore.Dyadic.one
      rw [← PvPCore.DyadicQ.mk_sub]
      exact Quotient.sound (by decide)
    rw [hsub]
    exact PvPCore.LinearOrderedCommRing.zero_lt_one
  exact PvPCore.not_le_of_lt_ord h12 h

private theorem dyadic_not_one_le_neg_one : ¬ dyadicLe (1 : PvPCore.DyadicQ) (-1 : PvPCore.DyadicQ) := by
  intro h
  have hlt : (-1 : PvPCore.DyadicQ) < 1 := by
    rw [← PvPCore.LinearOrderedCommRing.sub_pos_iff]
    have hsub : (1 : PvPCore.DyadicQ) - (-1 : PvPCore.DyadicQ) = dyadicInt 2 := by
      show PvPCore.DyadicQ.mk PvPCore.Dyadic.one - -PvPCore.DyadicQ.mk PvPCore.Dyadic.one =
        PvPCore.DyadicQ.mk (PvPCore.Dyadic.ofInt 2)
      rw [← PvPCore.DyadicQ.mk_neg, ← PvPCore.DyadicQ.mk_sub]
      exact Quotient.sound (by decide)
    rw [hsub]
    exact PvPCore.LinearOrderedCommRing.natCast_pos (by decide : 0 < 2)
  exact PvPCore.not_le_of_lt_ord hlt h

private theorem dyadic_halfQ_pos : (0 : PvPCore.DyadicQ) < PvPCore.halfQ := by
  have h2h : dyadicInt 2 * PvPCore.halfQ = 1 := by
    show PvPCore.DyadicQ.mk (PvPCore.Dyadic.ofInt 2) * PvPCore.DyadicQ.mk PvPCore.Dyadic.half = 1
    rw [← PvPCore.DyadicQ.mk_mul, ← PvPCore.DyadicQ.mk_one]
    exact Quotient.sound (by decide)
  have h2pos : (0 : PvPCore.DyadicQ) < dyadicInt 2 :=
    PvPCore.LinearOrderedCommRing.natCast_pos (by decide : 0 < 2)
  rcases PvPCore.LinearOrderedCommRing.lt_trichotomy (0 : PvPCore.DyadicQ) PvPCore.halfQ with
      hlt | heq | hgt
  · exact hlt
  · exfalso
    rw [← heq, PvPCore.CommRingOps.mul_zero] at h2h
    have h01 : (0 : PvPCore.DyadicQ) < 1 := PvPCore.LinearOrderedCommRing.zero_lt_one
    rw [← h2h] at h01
    exact PvPCore.LinearOrderedCommRing.lt_irrefl 0 h01
  · exfalso
    have hneg : (0 : PvPCore.DyadicQ) < -PvPCore.halfQ :=
      (PvPCore.LinearOrderedCommRing.neg_pos_iff PvPCore.halfQ).mpr hgt
    have hp : (0 : PvPCore.DyadicQ) < dyadicInt 2 * (-PvPCore.halfQ) :=
      PvPCore.LinearOrderedCommRing.mul_pos h2pos hneg
    have hneg1 : dyadicInt 2 * (-PvPCore.halfQ) = -1 := by
      calc dyadicInt 2 * (-PvPCore.halfQ)
          = -(dyadicInt 2 * PvPCore.halfQ) := by
              rw [PvPCore.CommRingOps.mul_neg]
        _ = -1 := by rw [h2h]
    rw [hneg1] at hp
    have hlt1 : (1 : PvPCore.DyadicQ) < 0 :=
      (PvPCore.LinearOrderedCommRing.neg_pos_iff 1).mp hp
    exact PvPCore.LinearOrderedCommRing.lt_irrefl 0
      (PvPCore.LinearOrderedCommRing.lt_trans PvPCore.LinearOrderedCommRing.zero_lt_one hlt1)

private theorem dyadic_npow_halfQ_pos (k : ℕ) :
    (0 : PvPCore.DyadicQ) < PvPCore.npow PvPCore.halfQ k := by
  induction k with
  | zero => exact PvPCore.LinearOrderedCommRing.zero_lt_one
  | succ k ih =>
      exact PvPCore.LinearOrderedCommRing.mul_pos ih dyadic_halfQ_pos

private theorem dyadic_twoPow_mul_npow_halfQ (k : ℕ) :
    dyadicInt ((2 ^ k : ℕ) : ℤ) * PvPCore.npow PvPCore.halfQ k = 1 := by
  induction k with
  | zero =>
      unfold dyadicInt
      change (PvPCore.CommRingOps.intCast 1 : PvPCore.DyadicQ) * 1 = 1
      rw [PvPCore.CommRingOps.intCast_one, PvPCore.CommRingOps.one_mul]
  | succ k ih =>
      unfold dyadicInt at ih ⊢
      rw [Nat.pow_succ, Int.natCast_mul, PvPCore.CommRingOps.intCast_mul]
      have h2h : (PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ) : PvPCore.DyadicQ) * PvPCore.halfQ = 1 := by
        show PvPCore.DyadicQ.mk (PvPCore.Dyadic.ofInt 2) * PvPCore.DyadicQ.mk PvPCore.Dyadic.half = 1
        rw [← PvPCore.DyadicQ.mk_mul, ← PvPCore.DyadicQ.mk_one]
        exact Quotient.sound (by decide)
      change ((PvPCore.CommRingOps.intCast ((2 ^ k : ℕ) : ℤ) : PvPCore.DyadicQ) *
          PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ)) *
          (PvPCore.npow PvPCore.halfQ k * PvPCore.halfQ) = 1
      calc ((PvPCore.CommRingOps.intCast ((2 ^ k : ℕ) : ℤ) : PvPCore.DyadicQ) *
              PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ)) *
              (PvPCore.npow PvPCore.halfQ k * PvPCore.halfQ)
          = ((PvPCore.CommRingOps.intCast ((2 ^ k : ℕ) : ℤ) : PvPCore.DyadicQ) *
              PvPCore.npow PvPCore.halfQ k) *
              ((PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ) : PvPCore.DyadicQ) * PvPCore.halfQ) := by
                rw [PvPCore.CommRingOps.mul_assoc,
                    ← PvPCore.CommRingOps.mul_assoc (PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ)),
                    PvPCore.CommRingOps.mul_comm (PvPCore.CommRingOps.intCast ((2 : ℕ) : ℤ)) (PvPCore.npow PvPCore.halfQ k),
                    PvPCore.CommRingOps.mul_assoc, ← PvPCore.CommRingOps.mul_assoc]
        _ = 1 := by rw [ih, h2h, PvPCore.CommRingOps.one_mul]

private theorem dyadic_intCast_le_of_int_le {a b : ℤ} (hab : a ≤ b) :
    dyadicLe (dyadicInt a) (dyadicInt b) := by
  unfold dyadicLe dyadicInt
  rw [PvPCore.le_iff_sub_nonneg, ← PvPCore.CommRingOps.intCast_sub]
  cases hba : b - a with
  | ofNat m =>
      cases m with
      | zero => exact PvPCore.LinearOrderedCommRing.le_refl 0
      | succ m => exact Or.inl (PvPCore.LinearOrderedCommRing.natCast_pos (Nat.succ_pos m))
  | negSucc m =>
      omega

/-! ### Section 1: Concrete `Cslib.Complexity.PromiseProblem` Formulations -/

/-- Instance of universal `{H, X, Z, CNOT, Toffoli}` Born-acceptance (`(n, c, q)`). -/
abbrev CircuitAcceptInstance := (n : ℕ) × (PvPCore.CircuitCode n × Fin n)

/-- Universal `PromiseBQP` Born-acceptance promise problem (`Pr[accept] ≥ 2/3` vs `≤ 1/3`). -/
def PromiseCircuitAccept : PromiseProblem CircuitAcceptInstance where
  yes := {inst | dyadicLe (dyadicInt 2) (dyadicInt 3 * PvPCore.bornAcceptProb inst.2.1 inst.2.2)}
  no := {inst | dyadicLe (dyadicInt 3 * PvPCore.bornAcceptProb inst.2.1 inst.2.2) 1}
  disjoint := Set.disjoint_left.2 fun _ hyes hno =>
    dyadic_not_two_le_one (dyadic_le_trans hyes hno)

/-- Instance of universal single-entry circuit amplitude estimation (`(n, c)`). -/
abbrev EchoAmpInstance := (n : ℕ) × PvPCore.CircuitCode n

/-- Universal single-amplitude echo promise problem (`⟨0^n|U(c)|0^n⟩ ≤ -1/3` vs `≥ +1/3`). -/
def PromiseEchoAmp : PromiseProblem EchoAmpInstance where
  yes := {inst | dyadicLe (dyadicInt 3 * PvPCore.evalCircuitMat inst.2 (PvPCore.zeroBasis inst.1)
    (PvPCore.zeroBasis inst.1)) (-1)}
  no := {inst | dyadicLe 1 (dyadicInt 3 * PvPCore.evalCircuitMat inst.2 (PvPCore.zeroBasis inst.1)
    (PvPCore.zeroBasis inst.1))}
  disjoint := Set.disjoint_left.2 fun _ hyes hno =>
    dyadic_not_one_le_neg_one (dyadic_le_trans hno hyes)

/-- Instance of explicit `k`-fold White-Box Forrelation (`m` wires + `List (Junta3Gate m)`). -/
abbrev WBKForrInstance := (m : ℕ) × List (PvPCore.Junta3Gate m)

/-- **White-Box `k`-Fold Forrelation Promise Problem (`PromiseWBKForr`)**:
    explicit degree-`≤ 3`, `≤ 3`-junta layers with constant `1/3` gap at exact scale `1`. -/
def PromiseWBKForr : PromiseProblem WBKForrInstance where
  yes := {inst | dyadicLe (dyadicInt 3 * PvPCore.kForrJuntaAmplitude inst.2) (-1)}
  no := {inst | dyadicLe 1 (dyadicInt 3 * PvPCore.kForrJuntaAmplitude inst.2)}
  disjoint := Set.disjoint_left.2 fun _ hyes hno =>
    dyadic_not_one_le_neg_one (dyadic_le_trans hno hyes)

/-- Instance of `Gap-CubicPhase` (`v` variables, degree-`≤ 3` hypergraph `H`, dyadic scale `K`). -/
abbrev GapCubicInstance := (v : ℕ) × (PvPCore.CubicHypergraph v × ℕ)

/-- **`Gap-CubicPhase` Promise Problem (`PromiseGapCubicPhase`)**:
    integer cubic `F_2` phase-sum gap `3 * phaseSum H.eval ≤ -2^K` vs `≥ +2^K`. -/
def PromiseGapCubicPhase : PromiseProblem GapCubicInstance where
  yes := {inst | 3 * PvPCore.phaseSum inst.2.1.eval ≤ -((2 ^ inst.2.2 : ℕ) : ℤ)}
  no := {inst | ((2 ^ inst.2.2 : ℕ) : ℤ) ≤ 3 * PvPCore.phaseSum inst.2.1.eval}
  disjoint := Set.disjoint_left.2 fun inst hyes hno => by
    simp only [Set.mem_ofPred_eq] at hyes hno
    have hpos : (0 : ℤ) < ((2 ^ inst.2.2 : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.two_pow_pos inst.2.2)
    omega

/-- Instance of scaled White-Box `2`-Forrelation (`M` bits, explicit pair `(f, g)`, scale exponent `E`). -/
abbrev ScaledWB2ForrInstance :=
  (M : ℕ) × ((((Fin M → Bool) → Bool) × ((Fin M → Bool) → Bool)) × ℕ)

/-- **Scaled White-Box `2`-Forrelation Promise Problem (`PromiseScaledWB2Forr`)**:
    folded `2`-Forrelation gap `3 * 2^E * twoForrAmplitude f g ≤ -1` vs `≥ +1`. -/
def PromiseScaledWB2Forr : PromiseProblem ScaledWB2ForrInstance where
  yes := {inst | dyadicLe
    (dyadicInt 3 * (dyadicInt ((2 ^ inst.2.2 : ℕ) : ℤ) * PvPCore.twoForrAmplitude inst.2.1.1 inst.2.1.2))
    (-1)}
  no := {inst | dyadicLe 1
    (dyadicInt 3 * (dyadicInt ((2 ^ inst.2.2 : ℕ) : ℤ) * PvPCore.twoForrAmplitude inst.2.1.1 inst.2.1.2))}
  disjoint := Set.disjoint_left.2 fun _ hyes hno =>
    dyadic_not_one_le_neg_one (dyadic_le_trans hno hyes)

/-! ### Section 2: Exact Gap-Preserving Compilers & Converse Reduction -/

/-- Echo reduction map `CircuitAcceptInstance → EchoAmpInstance`. -/
def reduceCircuitToEcho (inst : CircuitAcceptInstance) : EchoAmpInstance :=
  ⟨inst.1, PvPCore.echoCircuit inst.2.1 inst.2.2⟩

/-- Aaronson-Ambainis `k`-fold White-Box Forrelation compiler `CircuitAcceptInstance → WBKForrInstance`. -/
def reduceCircuitToWBKForr (inst : CircuitAcceptInstance) : WBKForrInstance :=
  ⟨inst.1 + 1, PvPCore.compileEchoToKForr inst.2.1 inst.2.2⟩

/-- Converse compiler `WBKForrInstance → EchoAmpInstance` via `PvPCore.kForrToCircuit`. -/
def reduceWBKForrToEcho (inst : WBKForrInstance) : EchoAmpInstance :=
  ⟨inst.1, PvPCore.kForrToCircuit inst.2⟩

/-- Universal `Gap-CubicPhase` compiler `CircuitAcceptInstance → GapCubicInstance`. -/
def reduceCircuitToGapCubic (inst : CircuitAcceptInstance) : GapCubicInstance :=
  let ec := PvPCore.echoCircuit inst.2.1 inst.2.2
  ⟨_, PvPCore.compileCircuitToCubic ec,
    PvPCore.hDiagHCount (PvPCore.rewriteCircuitToHDiag inst.2.1) + inst.1⟩

/-- Universal folded White-Box `2`-Forrelation compiler `CircuitAcceptInstance → ScaledWB2ForrInstance`. -/
def reduceCircuitToScaled2Forr (inst : CircuitAcceptInstance) : ScaledWB2ForrInstance :=
  let ec := PvPCore.echoCircuit inst.2.1 inst.2.2
  ⟨PvPCore.wbForrWidth ec,
    ((PvPCore.wbForrF ec, PvPCore.wbForrG ec),
     (PvPCore.wbFoldBlocks ec - 1) * PvPCore.wbHalfWidth inst.1)⟩

theorem reduceCircuitToEcho_mapsTo :
    Set.MapsTo reduceCircuitToEcho PromiseCircuitAccept.yes PromiseEchoAmp.yes ∧
    Set.MapsTo reduceCircuitToEcho PromiseCircuitAccept.no PromiseEchoAmp.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · exact (PvPCore.promiseBQP_iff_echo_amplitude_gap inst.2.1 inst.2.2).1.mp h
  · exact (PvPCore.promiseBQP_iff_echo_amplitude_gap inst.2.1 inst.2.2).2.mp h

theorem reduceCircuitToWBKForr_mapsTo :
    Set.MapsTo reduceCircuitToWBKForr PromiseCircuitAccept.yes PromiseWBKForr.yes ∧
    Set.MapsTo reduceCircuitToWBKForr PromiseCircuitAccept.no PromiseWBKForr.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · exact (PvPCore.promiseBQP_iff_kforrelation_gap inst.2.1 inst.2.2).1.mp h
  · exact (PvPCore.promiseBQP_iff_kforrelation_gap inst.2.1 inst.2.2).2.mp h

theorem reduceCircuitToWBKForr_length_le (inst : CircuitAcceptInstance) :
    (reduceCircuitToWBKForr inst).2.length ≤ 1 + 12 * (2 * inst.2.1.length + 1) := by
  have h1 := PvPCore.compileCircuitToKForr_length_le (PvPCore.echoCircuit inst.2.1 inst.2.2)
  rw [PvPCore.echoCircuit_length] at h1
  exact h1

theorem reduceWBKForrToEcho_mapsTo :
    Set.MapsTo reduceWBKForrToEcho PromiseWBKForr.yes PromiseEchoAmp.yes ∧
    Set.MapsTo reduceWBKForrToEcho PromiseWBKForr.no PromiseEchoAmp.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · change dyadicLe (dyadicInt 3 * PvPCore.evalCircuitMat (PvPCore.kForrToCircuit inst.2)
      (PvPCore.zeroBasis inst.1) (PvPCore.zeroBasis inst.1)) (-1)
    rw [(PvPCore.kforrelation_in_circuitCode inst.2).2]
    exact h
  · change dyadicLe 1 (dyadicInt 3 * PvPCore.evalCircuitMat (PvPCore.kForrToCircuit inst.2)
      (PvPCore.zeroBasis inst.1) (PvPCore.zeroBasis inst.1))
    rw [(PvPCore.kforrelation_in_circuitCode inst.2).2]
    exact h

theorem reduceCircuitToGapCubic_mapsTo :
    Set.MapsTo reduceCircuitToGapCubic PromiseCircuitAccept.yes PromiseGapCubicPhase.yes ∧
    Set.MapsTo reduceCircuitToGapCubic PromiseCircuitAccept.no PromiseGapCubicPhase.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · exact (PvPCore.promiseBQP_iff_cubic_phase_gap inst.2.1 inst.2.2).1.mp h
  · exact (PvPCore.promiseBQP_iff_cubic_phase_gap inst.2.1 inst.2.2).2.mp h

theorem reduceCircuitToScaled2Forr_mapsTo :
    Set.MapsTo reduceCircuitToScaled2Forr PromiseCircuitAccept.yes PromiseScaledWB2Forr.yes ∧
    Set.MapsTo reduceCircuitToScaled2Forr PromiseCircuitAccept.no PromiseScaledWB2Forr.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · exact (PvPCore.echo_2forrelation_gap_iff inst.2.1 inst.2.2).1.mp h
  · exact (PvPCore.echo_2forrelation_gap_iff inst.2.1 inst.2.2).2.mp h

/-- Contragredient `GL(M, F_2)` + affine masking is an exact YES/NO-preserving automorphism
    of `PromiseScaledWB2Forr` (`PvPCore.forrelation_contragredient_invariance`). -/
theorem contragredientMask_preserves_PromiseScaledWB2Forr {M : ℕ}
    (A A_inv : Fin M → Fin M → Bool)
    (hL : PvPCore.matMulF2 A_inv A = PvPCore.matIdF2 M)
    (hR : PvPCore.matMulF2 A A_inv = PvPCore.matIdF2 M)
    (c a : Fin M → Bool) (α : Bool)
    (f g : (Fin M → Bool) → Bool) (E : ℕ) :
    let f' : (Fin M → Bool) → Bool :=
      fun z => xor (xor (f (PvPCore.vecXor (PvPCore.matVecF2 A z) c)) (PvPCore.bitVecDot a z)) α
    let g' : (Fin M → Bool) → Bool :=
      fun w => xor (xor (g (PvPCore.matVecF2 (PvPCore.transposeF2 A_inv) (PvPCore.vecXor w a)))
                        (PvPCore.bitVecDot (PvPCore.vecXor w a) (PvPCore.matVecF2 A_inv c))) α
    ((⟨M, ((f', g'), E)⟩ : ScaledWB2ForrInstance) ∈ PromiseScaledWB2Forr.yes ↔
      (⟨M, ((f, g), E)⟩ : ScaledWB2ForrInstance) ∈ PromiseScaledWB2Forr.yes) ∧
    ((⟨M, ((f', g'), E)⟩ : ScaledWB2ForrInstance) ∈ PromiseScaledWB2Forr.no ↔
      (⟨M, ((f, g), E)⟩ : ScaledWB2ForrInstance) ∈ PromiseScaledWB2Forr.no) := by
  intro f' g'
  have hinv := (PvPCore.forrelation_contragredient_invariance A A_inv hL hR c a α f g).2
  constructor
  · change dyadicLe (dyadicInt 3 * (dyadicInt ((2 ^ E : ℕ) : ℤ) * PvPCore.twoForrAmplitude f' g')) (-1) ↔ _
    rw [hinv]; rfl
  · change dyadicLe 1 (dyadicInt 3 * (dyadicInt ((2 ^ E : ℕ) : ℤ) * PvPCore.twoForrAmplitude f' g')) ↔ _
    rw [hinv]; rfl

/-! ### Section 3: `Cslib.Complexity.PromiseProblem.PolyTimeReducible` & `PromiseP` Collapse -/

/-- Universal `PromiseCircuitAccept` reduces in polynomial time to `PromiseEchoAmp`. -/
theorem circuitAccept_polyTimeReducible_echoAmp
    (encC : CircuitAcceptInstance ↪ List Bool) (encE : EchoAmpInstance ↪ List Bool)
    (hpoly : ComputableInPolyTime reduceCircuitToEcho encC encE) :
    PolyTimeReducible encC encE PromiseCircuitAccept PromiseEchoAmp :=
  ⟨reduceCircuitToEcho, hpoly, reduceCircuitToEcho_mapsTo.1, reduceCircuitToEcho_mapsTo.2⟩

/-- **Aaronson-Ambainis White-Box `k`-Forrelation Hardness Reduction**:
    universal `PromiseCircuitAccept` reduces in polynomial time to `PromiseWBKForr`. -/
theorem circuitAccept_polyTimeReducible_wbKForr
    (encC : CircuitAcceptInstance ↪ List Bool) (encK : WBKForrInstance ↪ List Bool)
    (hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK) :
    PolyTimeReducible encC encK PromiseCircuitAccept PromiseWBKForr :=
  ⟨reduceCircuitToWBKForr, hpoly, reduceCircuitToWBKForr_mapsTo.1, reduceCircuitToWBKForr_mapsTo.2⟩

/-- **Converse Containment Reduction**: explicit `k`-fold White-Box Forrelation reduces back to
    single-amplitude quantum circuit evaluation (`PromiseEchoAmp`). -/
theorem wbKForr_polyTimeReducible_echoAmp
    (encK : WBKForrInstance ↪ List Bool) (encE : EchoAmpInstance ↪ List Bool)
    (hpoly : ComputableInPolyTime reduceWBKForrToEcho encK encE) :
    PolyTimeReducible encK encE PromiseWBKForr PromiseEchoAmp :=
  ⟨reduceWBKForrToEcho, hpoly, reduceWBKForrToEcho_mapsTo.1, reduceWBKForrToEcho_mapsTo.2⟩

/-- Universal `PromiseCircuitAccept` reduces in polynomial time to `PromiseGapCubicPhase`. -/
theorem circuitAccept_polyTimeReducible_gapCubic
    (encC : CircuitAcceptInstance ↪ List Bool) (encG : GapCubicInstance ↪ List Bool)
    (hpoly : ComputableInPolyTime reduceCircuitToGapCubic encC encG) :
    PolyTimeReducible encC encG PromiseCircuitAccept PromiseGapCubicPhase :=
  ⟨reduceCircuitToGapCubic, hpoly, reduceCircuitToGapCubic_mapsTo.1, reduceCircuitToGapCubic_mapsTo.2⟩

/-- Universal `PromiseCircuitAccept` reduces in polynomial time to `PromiseScaledWB2Forr`. -/
theorem circuitAccept_polyTimeReducible_scaled2Forr
    (encC : CircuitAcceptInstance ↪ List Bool) (enc2 : ScaledWB2ForrInstance ↪ List Bool)
    (hpoly : ComputableInPolyTime reduceCircuitToScaled2Forr encC enc2) :
    PolyTimeReducible encC enc2 PromiseCircuitAccept PromiseScaledWB2Forr :=
  ⟨reduceCircuitToScaled2Forr, hpoly, reduceCircuitToScaled2Forr_mapsTo.1, reduceCircuitToScaled2Forr_mapsTo.2⟩

/-- **`PromiseP` Collapse Law for White-Box `k`-Forrelation**:
    if `PromiseWBKForr ∈ PromiseP encK`, then `PromiseCircuitAccept ∈ PromiseP encC`;
    contrapositively, separating universal quantum circuit acceptance from `PromiseP`
    separates `PromiseWBKForr` from `PromiseP`. -/
theorem wbKForr_in_PromiseP_implies_circuitAccept_in_PromiseP
    {encC : CircuitAcceptInstance ↪ List Bool} {encK : WBKForrInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK)
    (hK : PromiseWBKForr ∈ PromiseP encK) :
    PromiseCircuitAccept ∈ PromiseP encC :=
  (circuitAccept_polyTimeReducible_wbKForr encC encK hpoly).mem_PromiseP hK

theorem circuitAccept_notMem_PromiseP_implies_wbKForr_notMem_PromiseP
    {encC : CircuitAcceptInstance ↪ List Bool} {encK : WBKForrInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK)
    (hhard : PromiseCircuitAccept ∉ PromiseP encC) :
    PromiseWBKForr ∉ PromiseP encK :=
  fun hK => hhard (wbKForr_in_PromiseP_implies_circuitAccept_in_PromiseP hpoly hK)

/-- **Converse `PromiseP` Collapse Law**: if `PromiseEchoAmp ∈ PromiseP encE`, then
    `PromiseWBKForr ∈ PromiseP encK`. -/
theorem echoAmp_in_PromiseP_implies_wbKForr_in_PromiseP
    {encK : WBKForrInstance ↪ List Bool} {encE : EchoAmpInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceWBKForrToEcho encK encE)
    (hE : PromiseEchoAmp ∈ PromiseP encE) :
    PromiseWBKForr ∈ PromiseP encK :=
  (wbKForr_polyTimeReducible_echoAmp encK encE hpoly).mem_PromiseP hE

/-- **`PromiseP` Collapse Law for `Gap-CubicPhase`**. -/
theorem gapCubic_in_PromiseP_implies_circuitAccept_in_PromiseP
    {encC : CircuitAcceptInstance ↪ List Bool} {encG : GapCubicInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToGapCubic encC encG)
    (hG : PromiseGapCubicPhase ∈ PromiseP encG) :
    PromiseCircuitAccept ∈ PromiseP encC :=
  (circuitAccept_polyTimeReducible_gapCubic encC encG hpoly).mem_PromiseP hG

/-- **`PromiseP` Collapse Law for Scaled White-Box `2`-Forrelation**. -/
theorem scaled2Forr_in_PromiseP_implies_circuitAccept_in_PromiseP
    {encC : CircuitAcceptInstance ↪ List Bool} {enc2 : ScaledWB2ForrInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToScaled2Forr encC enc2)
    (h2 : PromiseScaledWB2Forr ∈ PromiseP enc2) :
    PromiseCircuitAccept ∈ PromiseP encC :=
  (circuitAccept_polyTimeReducible_scaled2Forr encC enc2 hpoly).mem_PromiseP h2

/-! ### Section 4: Point-by-Point `PvPCore.InMQCSP` & `Cslib.MCSP` Evaluation Collapse -/

/-- Compile a bounded-error quantum circuit `c` evaluated at Boolean input `x : BitString n`
    into a `CircuitAcceptInstance` by prepending classical input preparation `prepInputCircuit x`. -/
def mqcspPointInstance {n a : ℕ} (c : PvPCore.CircuitCode ((n + 1) + a)) (x : BitString n) :
    CircuitAcceptInstance :=
  ⟨(n + 1) + a, PvPCore.prepInputCircuit (a := a) x ++ c, ⟨n, by omega⟩⟩

/-- Point-by-point reduction of `PvPCore.BornComputesBool` into `PromiseCircuitAccept`:
    - `f x = true  → mqcspPointInstance c x ∈ PromiseCircuitAccept.yes`
    - `f x = false → mqcspPointInstance c x ∈ PromiseCircuitAccept.no`. -/
theorem bornComputesBool_reduces_to_PromiseCircuitAccept {n a : ℕ}
    {c : PvPCore.CircuitCode ((n + 1) + a)} {f : BooleanFunction n}
    (hborn : PvPCore.BornComputesBool n a c f) (x : BitString n) :
    (f x = true → mqcspPointInstance c x ∈ PromiseCircuitAccept.yes) ∧
    (f x = false → mqcspPointInstance c x ∈ PromiseCircuitAccept.no) := by
  let c' := PvPCore.prepInputCircuit (a := a) x ++ c
  let q : Fin ((n + 1) + a) := ⟨n, by omega⟩
  have hcl := PvPCore.prepInputCircuit_isClassical (a := a) x
  have hh_eq : PvPCore.hadamardCount c' = PvPCore.hadamardCount c := by
    change PvPCore.hadamardCount (PvPCore.prepInputCircuit (a := a) x ++ c) = _
    rw [PvPCore.hadamardCount_append, PvPCore.hadamardCount_eq_zero_of_isClassical hcl, Nat.zero_add]
  have hmass_eq : PvPCore.bornAcceptScaledMass c' q = PvPCore.bornScaledMass c x true :=
    PvPCore.bornAcceptScaledMass_prepInput_eq_bornScaledMass c x
  have hprob : PvPCore.bornAcceptProb c' q =
      PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        dyadicInt (PvPCore.bornScaledMass c x true) := by
    have hmul_eq := PvPCore.bornAcceptProb_eq_scaled_mass c' q
    rw [hh_eq, hmass_eq] at hmul_eq
    have h2pow_h := dyadic_twoPow_mul_npow_halfQ (PvPCore.hadamardCount c)
    calc PvPCore.bornAcceptProb c' q
        = (dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) *
            PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c)) *
            PvPCore.bornAcceptProb c' q := by
              rw [h2pow_h, PvPCore.CommRingOps.one_mul]
      _ = PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
            (dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) *
              PvPCore.bornAcceptProb c' q) := by
              rw [PvPCore.CommRingOps.mul_comm (dyadicInt _) (PvPCore.npow PvPCore.halfQ _),
                  PvPCore.CommRingOps.mul_assoc]
      _ = PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
            dyadicInt (PvPCore.bornScaledMass c x true) := by
              rw [hmul_eq]
  have hpos_half : (0 : PvPCore.DyadicQ) < PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) :=
    dyadic_npow_halfQ_pos (PvPCore.hadamardCount c)
  have h2pow_half : dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) *
      PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) = 1 :=
    dyadic_twoPow_mul_npow_halfQ (PvPCore.hadamardCount c)
  have hx := hborn x
  have hsum := PvPCore.bornScaledMass_sum c x
  constructor
  · intro hfx
    rw [hfx] at hx
    change dyadicLe (dyadicInt 2) (dyadicInt 3 * PvPCore.bornAcceptProb c' q)
    rw [hprob]
    have hle_int : dyadicLe (dyadicInt (2 * ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ)))
        (dyadicInt (3 * PvPCore.bornScaledMass c x true)) :=
      dyadic_intCast_le_of_int_le hx
    have hmul := PvPCore.mul_le_mul_of_nonneg_left_ord (Or.inl hpos_half) hle_int
    unfold dyadicInt at hmul
    rw [PvPCore.CommRingOps.intCast_mul, PvPCore.CommRingOps.intCast_mul] at hmul
    have hl : PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 2 * dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ)) = dyadicInt 2 := by
      calc PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
              (dyadicInt 2 * dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ))
          = dyadicInt 2 * (dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) *
              PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c)) := by
                rw [PvPCore.CommRingOps.mul_comm (PvPCore.npow PvPCore.halfQ _),
                    PvPCore.CommRingOps.mul_assoc]
        _ = dyadicInt 2 := by rw [h2pow_half, PvPCore.CommRingOps.mul_one]
    have hr : PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 3 * dyadicInt (PvPCore.bornScaledMass c x true)) =
        dyadicInt 3 * (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
          dyadicInt (PvPCore.bornScaledMass c x true)) := by
      rw [← PvPCore.CommRingOps.mul_assoc,
          PvPCore.CommRingOps.mul_comm (PvPCore.npow PvPCore.halfQ _) (dyadicInt 3),
          PvPCore.CommRingOps.mul_assoc]
    change dyadicLe (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 2 * dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ)))
        (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 3 * dyadicInt (PvPCore.bornScaledMass c x true))) at hmul
    rw [hl, hr] at hmul
    exact hmul
  · intro hfx
    rw [hfx] at hx
    have hle_z : 3 * PvPCore.bornScaledMass c x true ≤ ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) := by
      omega
    change dyadicLe (dyadicInt 3 * PvPCore.bornAcceptProb c' q) 1
    rw [hprob]
    have hle_int : dyadicLe (dyadicInt (3 * PvPCore.bornScaledMass c x true))
        (dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ)) :=
      dyadic_intCast_le_of_int_le hle_z
    have hmul := PvPCore.mul_le_mul_of_nonneg_left_ord (Or.inl hpos_half) hle_int
    unfold dyadicInt at hmul
    rw [PvPCore.CommRingOps.intCast_mul] at hmul
    have hl : PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 3 * dyadicInt (PvPCore.bornScaledMass c x true)) =
        dyadicInt 3 * (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
          dyadicInt (PvPCore.bornScaledMass c x true)) := by
      rw [← PvPCore.CommRingOps.mul_assoc,
          PvPCore.CommRingOps.mul_comm (PvPCore.npow PvPCore.halfQ _) (dyadicInt 3),
          PvPCore.CommRingOps.mul_assoc]
    have hr : PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) = 1 := by
      rw [PvPCore.CommRingOps.mul_comm, h2pow_half]
    change dyadicLe (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        (dyadicInt 3 * dyadicInt (PvPCore.bornScaledMass c x true)))
        (PvPCore.npow PvPCore.halfQ (PvPCore.hadamardCount c) *
        dyadicInt ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ)) at hmul
    rw [hl, hr] at hmul
    exact hmul

/-- **Exact `InMQCSP` Evaluation Collapse via White-Box `k`-Forrelation**:
    ANY decider `D : WBKForrInstance → Bool` solving `PromiseWBKForr` evaluates EVERY bounded-error
    quantum circuit `c` (`PvPCore.BornComputesBool n a c f`) identically to `f` (and to
    `PvPCore.mqcspEval n a c`) at every input `x : BitString n`! -/
theorem wbKForr_decider_evaluates_all_MQCSP {n a : ℕ}
    {D : WBKForrInstance → Bool} (hD : PromiseWBKForr.SolvedBy D)
    {c : PvPCore.CircuitCode ((n + 1) + a)} {f : BooleanFunction n}
    (hborn : PvPCore.BornComputesBool n a c f) :
    (fun x : BitString n => D (reduceCircuitToWBKForr (mqcspPointInstance c x))) = f ∧
    (fun x : BitString n => D (reduceCircuitToWBKForr (mqcspPointInstance c x))) =
      PvPCore.mqcspEval n a c := by
  have heq : (fun x : BitString n => D (reduceCircuitToWBKForr (mqcspPointInstance c x))) = f := by
    funext x
    have hpt := bornComputesBool_reduces_to_PromiseCircuitAccept hborn x
    cases hfx : f x with
    | true =>
        exact hD.1 _ (reduceCircuitToWBKForr_mapsTo.1 (hpt.1 hfx))
    | false =>
        exact hD.2 _ (reduceCircuitToWBKForr_mapsTo.2 (hpt.2 hfx))
  exact ⟨heq, heq.trans hborn.eq_mqcspEval.symm⟩

/-- **Exact `InMQCSP` Evaluation Collapse via `Gap-CubicPhase`**. -/
theorem gapCubic_decider_evaluates_all_MQCSP {n a : ℕ}
    {D : GapCubicInstance → Bool} (hD : PromiseGapCubicPhase.SolvedBy D)
    {c : PvPCore.CircuitCode ((n + 1) + a)} {f : BooleanFunction n}
    (hborn : PvPCore.BornComputesBool n a c f) :
    (fun x : BitString n => D (reduceCircuitToGapCubic (mqcspPointInstance c x))) = f ∧
    (fun x : BitString n => D (reduceCircuitToGapCubic (mqcspPointInstance c x))) =
      PvPCore.mqcspEval n a c := by
  have heq : (fun x : BitString n => D (reduceCircuitToGapCubic (mqcspPointInstance c x))) = f := by
    funext x
    have hpt := bornComputesBool_reduces_to_PromiseCircuitAccept hborn x
    cases hfx : f x with
    | true =>
        exact hD.1 _ (reduceCircuitToGapCubic_mapsTo.1 (hpt.1 hfx))
    | false =>
        exact hD.2 _ (reduceCircuitToGapCubic_mapsTo.2 (hpt.2 hfx))
  exact ⟨heq, heq.trans hborn.eq_mqcspEval.symm⟩

/-- **Exact `InMQCSP` Evaluation Collapse via Scaled White-Box `2`-Forrelation**. -/
theorem scaled2Forr_decider_evaluates_all_MQCSP {n a : ℕ}
    {D : ScaledWB2ForrInstance → Bool} (hD : PromiseScaledWB2Forr.SolvedBy D)
    {c : PvPCore.CircuitCode ((n + 1) + a)} {f : BooleanFunction n}
    (hborn : PvPCore.BornComputesBool n a c f) :
    (fun x : BitString n => D (reduceCircuitToScaled2Forr (mqcspPointInstance c x))) = f ∧
    (fun x : BitString n => D (reduceCircuitToScaled2Forr (mqcspPointInstance c x))) =
      PvPCore.mqcspEval n a c := by
  have heq : (fun x : BitString n => D (reduceCircuitToScaled2Forr (mqcspPointInstance c x))) = f := by
    funext x
    have hpt := bornComputesBool_reduces_to_PromiseCircuitAccept hborn x
    cases hfx : f x with
    | true =>
        exact hD.1 _ (reduceCircuitToScaled2Forr_mapsTo.1 (hpt.1 hfx))
    | false =>
        exact hD.2 _ (reduceCircuitToScaled2Forr_mapsTo.2 (hpt.2 hfx))
  exact ⟨heq, heq.trans hborn.eq_mqcspEval.symm⟩

/-- **Combined `InMQCSP` + `PromiseP` Collapse Theorem**:
    if `PromiseWBKForr ∈ PromiseP encK`, then there exists a polynomial-time decider `D` solving
    `PromiseWBKForr` whose induced evaluator `(c, x) ↦ D (reduceCircuitToWBKForr (mqcspPointInstance c x))`
    agrees with EVERY `f` in `PvPCore.InMQCSP n a s` (hence captures the entire bounded-error
    quantum circuit class `quantumComputableSet (PvPCore.mqcspEval n a) s` on all promise circuits). -/
theorem promiseP_wbKForr_yields_polyTime_MQCSP_evaluator
    {encK : WBKForrInstance ↪ List Bool}
    (hK : PromiseWBKForr ∈ PromiseP encK) :
    ∃ D : WBKForrInstance → Bool,
      Turing.MultiTapeTM.ComputableInPolyTime D encK Turing.MultiTapeTM.encBool ∧
      PromiseWBKForr.SolvedBy D ∧
      ∀ (n a : ℕ) (c : PvPCore.CircuitCode ((n + 1) + a)) (f : BooleanFunction n),
        PvPCore.BornComputesBool n a c f →
          (fun x : BitString n => D (reduceCircuitToWBKForr (mqcspPointInstance c x))) = f := by
  obtain ⟨D, hDpoly, hDyes, hDno⟩ := mem_PromiseP_iff.1 hK
  refine ⟨D, hDpoly, ⟨hDyes, hDno⟩, fun n a c f hborn =>
    (wbKForr_decider_evaluates_all_MQCSP ⟨hDyes, hDno⟩ hborn).1⟩

end PvPBridge
