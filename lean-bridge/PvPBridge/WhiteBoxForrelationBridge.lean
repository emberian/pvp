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
     - `PromiseSemanticScaled2Forr`: semantic folded `2`-Forrelation over raw Boolean functions
       `(Fin M → Bool) → Bool` with dyadic scale exponent `E` (explicitly semantic; no
       `ComputableInPolyTime` claim is made for raw exponential truth tables)
  2. Exact Gap-Preserving Reductions (`Set.MapsTo` on `.yes` and `.no`) & Converse Embedding:
     - `reduceCircuitToEcho`, `reduceCircuitToWBKForr`, `reduceWBKForrToEcho` (converse),
       `reduceCircuitToGapCubic`, `reduceCircuitToSemanticScaled2Forr`, plus exact `GL(M, F_2)`
       contragredient automorphism `contragredientMask_preserves_PromiseSemanticScaled2Forr`.
  3. Conditional `PromiseP` Collapse Transfers (for syntactic reductions, given an explicit
     `ComputableInPolyTime` encoding hypothesis `hpoly`):
     - `wbKForr_in_PromiseP_implies_circuitAccept_of_polyTime` (+ contrapositive hardness transfer),
     - `echoAmp_in_PromiseP_implies_wbKForr_of_polyTime` (converse containment),
     - `gapCubic_in_PromiseP_implies_circuitAccept_of_polyTime`.
  4. Point-by-Point `PvPCore.InMQCSP` / `Cslib.MCSP` Collapse:
     - `bornComputesBool_reduces_to_PromiseCircuitAccept`,
     - `wbKForr_decider_evaluates_all_MQCSP`, `gapCubic_decider_evaluates_all_MQCSP`,
       `semanticScaled2Forr_decider_evaluates_all_MQCSP`, and
       `promiseP_wbKForr_yields_polyTime_MQCSP_evaluator`.
-/

import PvPCore.WhiteBoxForrelation
import PvPBridge.FrontierAssuranceBridge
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

private theorem dyadicLe_iff_real (a b : PvPCore.DyadicQ) :
    dyadicLe a b ↔ dyadicQToReal a ≤ dyadicQToReal b :=
  dyadicQToReal_le_iff a b

private theorem dyadic_le_trans {a b c : PvPCore.DyadicQ}
    (hab : dyadicLe a b) (hbc : dyadicLe b c) : dyadicLe a c := by
  rw [dyadicLe_iff_real] at hab hbc ⊢
  linarith

private theorem dyadic_not_two_le_one : ¬ dyadicLe (dyadicInt 2) (1 : PvPCore.DyadicQ) := by
  rw [dyadicLe_iff_real]
  change ¬ dyadicQToReal ((2 : ℤ) : PvPCore.DyadicQ) ≤ dyadicQToReal 1
  rw [map_intCast, map_one]
  norm_num

private theorem dyadic_not_one_le_neg_one : ¬ dyadicLe (1 : PvPCore.DyadicQ) (-1 : PvPCore.DyadicQ) := by
  rw [dyadicLe_iff_real, map_one, map_neg, map_one]
  norm_num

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

/-- Semantic instance of scaled `2`-Forrelation (`M` bits, raw Boolean functions `(f, g)`, scale
    exponent `E`). Because `(f, g)` are uncompressed semantic functions rather than poly-size
    circuit syntax, this carrier is used strictly for semantic gap-preserving maps and deciders,
    never for polynomial-time encoding reductions (`ComputableInPolyTime`). -/
abbrev SemanticScaled2ForrInstance :=
  (M : ℕ) × ((((Fin M → Bool) → Bool) × ((Fin M → Bool) → Bool)) × ℕ)

/-- **Semantic Scaled `2`-Forrelation Promise Problem (`PromiseSemanticScaled2Forr`)**:
    folded `2`-Forrelation gap `3 * 2^E * twoForrAmplitude f g ≤ -1` vs `≥ +1`. -/
def PromiseSemanticScaled2Forr : PromiseProblem SemanticScaled2ForrInstance where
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

/-- Semantic folded `2`-Forrelation map `CircuitAcceptInstance → SemanticScaled2ForrInstance`. -/
def reduceCircuitToSemanticScaled2Forr (inst : CircuitAcceptInstance) : SemanticScaled2ForrInstance :=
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

theorem reduceCircuitToSemanticScaled2Forr_mapsTo :
    Set.MapsTo reduceCircuitToSemanticScaled2Forr PromiseCircuitAccept.yes PromiseSemanticScaled2Forr.yes ∧
    Set.MapsTo reduceCircuitToSemanticScaled2Forr PromiseCircuitAccept.no PromiseSemanticScaled2Forr.no := by
  refine ⟨fun inst h => ?_, fun inst h => ?_⟩
  · exact (PvPCore.echo_2forrelation_gap_iff inst.2.1 inst.2.2).1.mp h
  · exact (PvPCore.echo_2forrelation_gap_iff inst.2.1 inst.2.2).2.mp h

/-- Contragredient `GL(M, F_2)` + affine masking is an exact YES/NO-preserving automorphism
    of `PromiseSemanticScaled2Forr` (`PvPCore.forrelation_contragredient_invariance`). -/
theorem contragredientMask_preserves_PromiseSemanticScaled2Forr {M : ℕ}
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
    ((⟨M, ((f', g'), E)⟩ : SemanticScaled2ForrInstance) ∈ PromiseSemanticScaled2Forr.yes ↔
      (⟨M, ((f, g), E)⟩ : SemanticScaled2ForrInstance) ∈ PromiseSemanticScaled2Forr.yes) ∧
    ((⟨M, ((f', g'), E)⟩ : SemanticScaled2ForrInstance) ∈ PromiseSemanticScaled2Forr.no ↔
      (⟨M, ((f, g), E)⟩ : SemanticScaled2ForrInstance) ∈ PromiseSemanticScaled2Forr.no) := by
  intro f' g'
  have hinv := (PvPCore.forrelation_contragredient_invariance A A_inv hL hR c a α f g).2
  constructor
  · change dyadicLe (dyadicInt 3 * (dyadicInt ((2 ^ E : ℕ) : ℤ) * PvPCore.twoForrAmplitude f' g')) (-1) ↔ _
    rw [hinv]; rfl
  · change dyadicLe 1 (dyadicInt 3 * (dyadicInt ((2 ^ E : ℕ) : ℤ) * PvPCore.twoForrAmplitude f' g')) ↔ _
    rw [hinv]; rfl

/-! ### Section 3: Conditional `PromiseP` Collapse Transfers (Given Explicit Encoding Witnesses) -/

/-- **Conditional `PromiseP` Collapse Transfer for White-Box `k`-Forrelation**:
    Given an encoding witness `hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK`,
    `PromiseWBKForr ∈ PromiseP encK` transfers via `reduceCircuitToWBKForr_mapsTo` to
    `PromiseCircuitAccept ∈ PromiseP encC`. (Polynomial-time Turing-machine computability of
    `reduceCircuitToWBKForr` under concrete encodings `(encC, encK)` is taken as an explicit
    hypothesis `hpoly`, not proved here.) -/
theorem wbKForr_in_PromiseP_implies_circuitAccept_of_polyTime
    {encC : CircuitAcceptInstance ↪ List Bool} {encK : WBKForrInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK)
    (hK : PromiseWBKForr ∈ PromiseP encK) :
    PromiseCircuitAccept ∈ PromiseP encC :=
  PolyTimeReducible.mem_PromiseP
    ⟨reduceCircuitToWBKForr, hpoly,
      reduceCircuitToWBKForr_mapsTo.1, reduceCircuitToWBKForr_mapsTo.2⟩ hK

theorem circuitAccept_notMem_PromiseP_implies_wbKForr_of_polyTime
    {encC : CircuitAcceptInstance ↪ List Bool} {encK : WBKForrInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToWBKForr encC encK)
    (hhard : PromiseCircuitAccept ∉ PromiseP encC) :
    PromiseWBKForr ∉ PromiseP encK :=
  fun hK => hhard (wbKForr_in_PromiseP_implies_circuitAccept_of_polyTime hpoly hK)

/-- **Conditional Converse `PromiseP` Transfer**: given an encoding witness
    `hpoly : ComputableInPolyTime reduceWBKForrToEcho encK encE`, `PromiseEchoAmp ∈ PromiseP encE`
    implies `PromiseWBKForr ∈ PromiseP encK`. -/
theorem echoAmp_in_PromiseP_implies_wbKForr_of_polyTime
    {encK : WBKForrInstance ↪ List Bool} {encE : EchoAmpInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceWBKForrToEcho encK encE)
    (hE : PromiseEchoAmp ∈ PromiseP encE) :
    PromiseWBKForr ∈ PromiseP encK :=
  PolyTimeReducible.mem_PromiseP
    ⟨reduceWBKForrToEcho, hpoly,
      reduceWBKForrToEcho_mapsTo.1, reduceWBKForrToEcho_mapsTo.2⟩ hE

/-- **Conditional `PromiseP` Collapse Transfer for `Gap-CubicPhase`**: given an encoding witness
    `hpoly : ComputableInPolyTime reduceCircuitToGapCubic encC encG`,
    `PromiseGapCubicPhase ∈ PromiseP encG` implies `PromiseCircuitAccept ∈ PromiseP encC`. -/
theorem gapCubic_in_PromiseP_implies_circuitAccept_of_polyTime
    {encC : CircuitAcceptInstance ↪ List Bool} {encG : GapCubicInstance ↪ List Bool}
    (hpoly : ComputableInPolyTime reduceCircuitToGapCubic encC encG)
    (hG : PromiseGapCubicPhase ∈ PromiseP encG) :
    PromiseCircuitAccept ∈ PromiseP encC :=
  PolyTimeReducible.mem_PromiseP
    ⟨reduceCircuitToGapCubic, hpoly,
      reduceCircuitToGapCubic_mapsTo.1, reduceCircuitToGapCubic_mapsTo.2⟩ hG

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
  have hmul_eq := PvPCore.bornAcceptProb_eq_scaled_mass c' q
  rw [hh_eq, hmass_eq] at hmul_eq
  have hreal_eq : (2 : ℝ) ^ PvPCore.hadamardCount c * dyadicQToReal (PvPCore.bornAcceptProb c' q) =
      (PvPCore.bornScaledMass c x true : ℝ) := by
    have hr := congrArg dyadicQToReal hmul_eq
    rw [map_mul] at hr
    change dyadicQToReal (((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) : PvPCore.DyadicQ) *
        dyadicQToReal (PvPCore.bornAcceptProb c' q) =
        dyadicQToReal ((PvPCore.bornScaledMass c x true : ℤ) : PvPCore.DyadicQ) at hr
    rw [map_intCast, map_intCast] at hr
    simpa using hr
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ PvPCore.hadamardCount c := by positivity
  have hx := hborn x
  have hsum := PvPCore.bornScaledMass_sum c x
  constructor
  · intro hfx
    rw [hfx] at hx
    change dyadicLe (dyadicInt 2) (dyadicInt 3 * PvPCore.bornAcceptProb c' q)
    rw [dyadicLe_iff_real]
    change dyadicQToReal ((2 : ℤ) : PvPCore.DyadicQ) ≤
      dyadicQToReal (((3 : ℤ) : PvPCore.DyadicQ) * PvPCore.bornAcceptProb c' q)
    rw [map_mul, map_intCast, map_intCast]
    push_cast
    have hxR : (2 : ℝ) * (2 : ℝ) ^ PvPCore.hadamardCount c ≤
        3 * (PvPCore.bornScaledMass c x true : ℝ) := by exact_mod_cast hx
    nlinarith
  · intro hfx
    rw [hfx] at hx
    have hle_z : 3 * PvPCore.bornScaledMass c x true ≤ ((2 ^ PvPCore.hadamardCount c : ℕ) : ℤ) := by
      omega
    change dyadicLe (dyadicInt 3 * PvPCore.bornAcceptProb c' q) 1
    rw [dyadicLe_iff_real]
    change dyadicQToReal (((3 : ℤ) : PvPCore.DyadicQ) * PvPCore.bornAcceptProb c' q) ≤
      dyadicQToReal 1
    rw [map_mul, map_intCast, map_one]
    push_cast
    have hxR : (3 : ℝ) * (PvPCore.bornScaledMass c x true : ℝ) ≤
        (2 : ℝ) ^ PvPCore.hadamardCount c := by exact_mod_cast hle_z
    nlinarith

/-- **Exact `InMQCSP` Evaluation Collapse via White-Box `k`-Forrelation**:
    any decider `D : WBKForrInstance → Bool` solving `PromiseWBKForr` evaluates every bounded-error
    quantum circuit `c` (`PvPCore.BornComputesBool n a c f`) identically to `f` (and to
    `PvPCore.mqcspEval n a c`) at every input `x : BitString n`. -/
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

/-- **Exact Semantic `InMQCSP` Evaluation Collapse via `PromiseSemanticScaled2Forr`**. -/
theorem semanticScaled2Forr_decider_evaluates_all_MQCSP {n a : ℕ}
    {D : SemanticScaled2ForrInstance → Bool} (hD : PromiseSemanticScaled2Forr.SolvedBy D)
    {c : PvPCore.CircuitCode ((n + 1) + a)} {f : BooleanFunction n}
    (hborn : PvPCore.BornComputesBool n a c f) :
    (fun x : BitString n => D (reduceCircuitToSemanticScaled2Forr (mqcspPointInstance c x))) = f ∧
    (fun x : BitString n => D (reduceCircuitToSemanticScaled2Forr (mqcspPointInstance c x))) =
      PvPCore.mqcspEval n a c := by
  have heq : (fun x : BitString n => D (reduceCircuitToSemanticScaled2Forr (mqcspPointInstance c x))) = f := by
    funext x
    have hpt := bornComputesBool_reduces_to_PromiseCircuitAccept hborn x
    cases hfx : f x with
    | true =>
        exact hD.1 _ (reduceCircuitToSemanticScaled2Forr_mapsTo.1 (hpt.1 hfx))
    | false =>
        exact hD.2 _ (reduceCircuitToSemanticScaled2Forr_mapsTo.2 (hpt.2 hfx))
  exact ⟨heq, heq.trans hborn.eq_mqcspEval.symm⟩

/-- **Combined `InMQCSP` + `PromiseP` Collapse Theorem**:
    if `PromiseWBKForr ∈ PromiseP encK`, then there exists a polynomial-time decider `D` solving
    `PromiseWBKForr` whose induced evaluator `(c, x) ↦ D (reduceCircuitToWBKForr (mqcspPointInstance c x))`
    agrees with every `f` in `PvPCore.InMQCSP n a s` (hence captures the entire bounded-error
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
