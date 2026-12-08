/-
  PvPCore/GoldenVectorAssurance.lean
  Mechanized Lean-to-Rust Golden-Vector Parity Suite (prefix `gva_`).

  Locks exact, kernel-checked (`decide`-certified, fully constructive)
  integer and bitmask golden vectors across seven load-bearing subsystems, paired 1-to-1
  with `rust/tests/test_lean_golden_vectors.rs`:

  1. `GF(16)` and `GF(32)` finite-field arithmetic and prime-5 Kloosterman matrix entries
     (`gva_gf16_gf32_kloosterman_vectors`).
  2. Permuted ROBP `2`-Forrelation non-involution `π = [1, 2, 0, 3]` (`π ≠ π⁻¹ = [2, 0, 1, 3]`)
     direction and transpose/inverse convention pin (`gva_permuted_robp_convention_vector`).
  3. ROBP Walsh transfer, `O(w^2)` quadratic-form prefix marginals, and `2`-, `3`-, `4`-Forrelation
     sums (`gva_robp_kforr_vectors`).
  4. Width-3 `11/4` tight 3-step `L_1` contraction witness trajectory and `n = 3` reversible
     Toffoli circuit certificates for `AND_3` and `MAJ_3` (`gva_width3_and_mcsp_vectors`).
  5. Characteristic-2 Frobenius-truncated jet ring `J_2(4)` multiplication, `GL(4, F_2)` action,
     and `F_4`-even quadratic-form projection (`gva_kasami_jet_vectors`).
  6. 3D cubical torus homology (`d = 3, ℓ = 4, m = 2`) Ising droplet volume (`8`), coboundary
     surface-tension weight (`24`), nilpotency (`δ^2 = 0`), and Poincare-Hodge duality
     (`gva_homological_vectors`).
  7. 4-pass reversible catalytic `IP_2` streaming trajectory (`N = 4`) across all intermediate
     passes (`gva_catalytic_ip2_vectors`).
-/

import PvPCore.QuantumMCSP
import PvPCore.Width3ExtremalForrelation
import PvPCore.ScrambledExtremalAndKloosterman
import PvPCore.PrimeKloostermanScrambling
import PvPCore.CrossedROBPk4Cliff
import PvPCore.KasamiFrobeniusJets
import PvPCore.HomologicalCatalyticWindow
import PvPCore.ThermodynamicCatalyticInversion

namespace PvPCore

open CommRingOps

/-! ### Section 1: `GF(16)` & `GF(32)` Arithmetic and Prime-5 Kloosterman Entries -/

/-- Packs a 16-point Boolean predicate on `Fin 16` into a 16-bit natural number (`bit x = P x`). -/
def gva_packMask16 (P : Fin 16 → Bool) : Nat :=
  finSum (fun x : Fin 16 => if P x then 2 ^ x.val else 0)

/-- Packs a 32-point Boolean predicate on `Fin 32` into a 32-bit natural number (`bit x = P x`). -/
def gva_packMask32 (P : Fin 32 → Bool) : Nat :=
  finSum (fun x : Fin 32 => if P x then 2 ^ x.val else 0)

/-- Packed 16-bit trace mask of `Tr_{F_16/F_2}` over `F_2[t]/(t^4 + t + 1)` (`modPoly = 19`). -/
def gva_gf16TraceMask : Nat :=
  gva_packMask16 sek_gf16_trace

/-- Packed 32-bit trace mask of `Tr_{F_32/F_2}` over `F_2[x]/(x^5 + x^2 + 1)` (`modPoly = 37`). -/
def gva_gf32TraceMask : Nat :=
  gva_packMask32 pks_gf32_trace

/-- **Subsystem 1 Golden Vectors (`gva_gf16_gf32_kloosterman_vectors`)**:
    Exact multiplication, inversion, and trace tables in `F_16` (`modPoly = 0x13 = 19`) and
    `F_32` (`modPoly = 0x25 = 37`), together with exact scaled entries of `8 · W_base` and
    `8 · W_sb` (and raw 32-scaled Kloosterman sums) at six concrete `(u, v)` coordinates. -/
theorem gva_gf16_gf32_kloosterman_vectors :
    -- GF(16) multiplication triples
    sek_gf16_mul ⟨3, by decide⟩ ⟨5, by decide⟩ = ⟨15, by decide⟩ ∧
    sek_gf16_mul ⟨7, by decide⟩ ⟨11, by decide⟩ = ⟨4, by decide⟩ ∧
    sek_gf16_mul ⟨9, by decide⟩ ⟨13, by decide⟩ = ⟨15, by decide⟩ ∧
    sek_gf16_mul ⟨6, by decide⟩ ⟨7, by decide⟩ = ⟨1, by decide⟩ ∧
    -- GF(16) inversion pairs
    sek_gf16_inv ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    sek_gf16_inv ⟨3, by decide⟩ = ⟨14, by decide⟩ ∧
    sek_gf16_inv ⟨6, by decide⟩ = ⟨7, by decide⟩ ∧
    sek_gf16_inv ⟨11, by decide⟩ = ⟨5, by decide⟩ ∧
    sek_gf16_inv ⟨15, by decide⟩ = ⟨8, by decide⟩ ∧
    -- GF(16) trace mask and sample points
    gva_gf16TraceMask = 0xff00 ∧
    sek_gf16_trace ⟨3, by decide⟩ = false ∧
    sek_gf16_trace ⟨6, by decide⟩ = false ∧
    sek_gf16_trace ⟨8, by decide⟩ = true ∧
    sek_gf16_trace ⟨15, by decide⟩ = true ∧
    -- GF(32) multiplication triples
    pks_gf32_mul ⟨3, by decide⟩ ⟨7, by decide⟩ = ⟨9, by decide⟩ ∧
    pks_gf32_mul ⟨13, by decide⟩ ⟨19, by decide⟩ = ⟨25, by decide⟩ ∧
    pks_gf32_mul ⟨21, by decide⟩ ⟨26, by decide⟩ = ⟨1, by decide⟩ ∧
    pks_gf32_mul ⟨29, by decide⟩ ⟨31, by decide⟩ = ⟨9, by decide⟩ ∧
    -- GF(32) inversion pairs
    pks_gf32_inv ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧
    pks_gf32_inv ⟨2, by decide⟩ = ⟨18, by decide⟩ ∧
    pks_gf32_inv ⟨5, by decide⟩ = ⟨23, by decide⟩ ∧
    pks_gf32_inv ⟨21, by decide⟩ = ⟨26, by decide⟩ ∧
    pks_gf32_inv ⟨27, by decide⟩ = ⟨31, by decide⟩ ∧
    -- GF(32) trace mask
    gva_gf32TraceMask = 0x55aa55aa ∧
    -- 6 concrete coordinates of 8 * W_base (and 32 * W_base) on F_32
    pks_k32_base8_tab ⟨0, by decide⟩ ⟨0, by decide⟩ = 8 ∧
    pks_k32_base8_tab ⟨1, by decide⟩ ⟨19, by decide⟩ = 3 ∧
    pks_k32_base8_tab ⟨4, by decide⟩ ⟨8, by decide⟩ = 1 ∧
    pks_k32_base8_tab ⟨10, by decide⟩ ⟨1, by decide⟩ = -1 ∧
    pks_k32_base8_tab ⟨26, by decide⟩ ⟨7, by decide⟩ = 1 ∧
    pks_k32_base8_tab ⟨31, by decide⟩ ⟨21, by decide⟩ = 3 ∧
    pks_kloosterman32_base ⟨1, by decide⟩ ⟨19, by decide⟩ = 12 ∧
    pks_kloosterman32_base ⟨10, by decide⟩ ⟨1, by decide⟩ = -4 ∧
    -- 6 concrete coordinates of 8 * W_sb (and 32 * W_sb) on F_32
    pks_k32_sb8_tab ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
    pks_k32_sb8_tab ⟨1, by decide⟩ ⟨19, by decide⟩ = 2 ∧
    pks_k32_sb8_tab ⟨4, by decide⟩ ⟨8, by decide⟩ = 4 ∧
    pks_k32_sb8_tab ⟨10, by decide⟩ ⟨1, by decide⟩ = -4 ∧
    pks_k32_sb8_tab ⟨26, by decide⟩ ⟨7, by decide⟩ = -5 ∧
    pks_k32_sb8_tab ⟨31, by decide⟩ ⟨21, by decide⟩ = -1 ∧
    pks_kloosterman32_semibent ⟨26, by decide⟩ ⟨7, by decide⟩ = -20 ∧
    pks_kloosterman32_semibent ⟨4, by decide⟩ ⟨8, by decide⟩ = 16 := by
  decide

/-! ### Section 2: Permuted ROBP `2-Forrelation` Non-Involution `π` Direction Pin -/

/-- Decodes a 4-bit natural number `mask` into `Fin 4 → Bool` (`i ↦ bit i of mask`). -/
def gva_bitVec4OfMask (mask : Nat) : Fin 4 → Bool :=
  fun i => Nat.testBit mask i.val

/-- Packs `x : Fin 4 → Bool` into its 4-bit little-endian integer `0..15`. -/
def gva_maskOfBitVec4 (x : Fin 4 → Bool) : Nat :=
  (if x ⟨0, by decide⟩ then 1 else 0) +
  (if x ⟨1, by decide⟩ then 2 else 0) +
  (if x ⟨2, by decide⟩ then 4 else 0) +
  (if x ⟨3, by decide⟩ then 8 else 0)

/-- Packs the 16-entry truth table of `f : (Fin 4 → Bool) → Bool` into a 16-bit integer
    where bit `m` (`0..15`) equals `f (gva_bitVec4OfMask m)`. -/
def gva_packTruthTable4 (f : (Fin 4 → Bool) → Bool) : Nat :=
  gva_packMask16 (fun m => f (gva_bitVec4OfMask m.val))

/-- Explicit non-involution 3-cycle wire permutation `π = [1, 2, 0, 3]` on `Fin 4`. -/
def gva_perm3Cycle : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | _ => ⟨3, by decide⟩

/-- Inverse 3-cycle wire permutation `π⁻¹ = [2, 0, 1, 3]` on `Fin 4` (`π ≠ π⁻¹`). -/
def gva_perm3CycleInv : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | _ => ⟨3, by decide⟩

/-- Asymmetric test function `g_1(x) = (x_0 ∧ x_1) ⊕ x_2` on 4 bits. -/
def gva_asymG1 (x : Fin 4 → Bool) : Bool :=
  xor (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) (x ⟨2, by decide⟩)

/-- Asymmetric discriminator `g_2(x) = (x_0 ∧ x_3) ⊕ x_1` on 4 bits, whose `2`-Forrelation
    against `(bentMatchingROBP 2).eval (x ∘ π)` (`+32`) strictly differs from its
    `2`-Forrelation against `(bentMatchingROBP 2).eval (x ∘ π⁻¹)` (`+16`). -/
def gva_asymG2 (x : Fin 4 → Bool) : Bool :=
  xor (x ⟨0, by decide⟩ && x ⟨3, by decide⟩) (x ⟨1, by decide⟩)

/-- **Subsystem 2 Golden Vector (`gva_permuted_robp_convention_vector`)** [Audit `P3-1`]:
    Locks the exact variable-permutation direction between Lean's `fun x => P.eval (fun i => x (π i))`
    and Rust's `Robp::with_order` on `[1, 2, 0, 3]` (where layer `i` reads input bit `order[i] = π(i)`):
    1. `π = [1, 2, 0, 3]` and `π⁻¹ = [2, 0, 1, 3]` are strict mutual inverses with `π 0 ≠ π⁻¹ 0`.
    2. `f_π(x) = P.eval (x ∘ π)` has packed truth table `0x6ac0` (`(x_1 ∧ x_2) ⊕ (x_0 ∧ x_3)`),
       strictly distinct from `f_{π⁻¹}(x) = P.eval (x ∘ π⁻¹)` with truth table `0x6ca0`.
    3. Exact unnormalized `2`-Forrelation integer sums:
       `S(f_π, g_1) = 16`, `S(f_π, g_2) = 32`, and `S(f_{π⁻¹}, g_2) = 16` (`32 ≠ 16`). -/
theorem gva_permuted_robp_convention_vector :
    let fPi : (Fin 4 → Bool) → Bool :=
      fun x => (bentMatchingROBP 2).eval (fun i => x (gva_perm3Cycle i))
    let fPiInv : (Fin 4 → Bool) → Bool :=
      fun x => (bentMatchingROBP 2).eval (fun i => x (gva_perm3CycleInv i))
    (∀ i : Fin 4, gva_perm3CycleInv (gva_perm3Cycle i) = i) ∧
    (∀ i : Fin 4, gva_perm3Cycle (gva_perm3CycleInv i) = i) ∧
    gva_perm3Cycle ⟨0, by decide⟩ ≠ gva_perm3CycleInv ⟨0, by decide⟩ ∧
    gva_packTruthTable4 fPi = 0x6ac0 ∧
    gva_packTruthTable4 fPiInv = 0x6ca0 ∧
    phaseSum (forrelationPhase fPi gva_asymG1) = 16 ∧
    phaseSum (forrelationPhase fPi gva_asymG2) = 32 ∧
    phaseSum (forrelationPhase fPiInv gva_asymG2) = 16 := by
  decide

/-! ### Section 3: ROBP Walsh Transfer, `O(w^2)` Prefix Marginals, and `2`-, `3`-, `4`-Forrelation -/

/-- Clause-start markers `[true, false, true, false]` for the 2-clause read-once 2-CNF
    `(x_0 ∨ ¬x_1) ∧ (x_2 ∨ x_3)` on `n = 4` bits. -/
def gva_cnfClauseStart4 : Fin 4 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | _ => false

/-- Literal-negation markers `[false, true, false, false]` for `(x_0 ∨ ¬x_1) ∧ (x_2 ∨ x_3)`. -/
def gva_cnfNeg4 : Fin 4 → Bool
  | ⟨1, _⟩ => true
  | _ => false

/-- Concrete width-3 ROBP on `n = 4` wires computing `(x_0 ∨ ¬x_1) ∧ (x_2 ∨ x_3)`. -/
def gva_cnfWidth3ROBP4 : ROBP 4 3 :=
  crk4_readOnceCNFROBP3 gva_cnfClauseStart4 gva_cnfNeg4

/-- Concrete 4-bit frequency path `y = [true, false, true, true]` (mask `0b1101 = 13`). -/
def gva_prefixPath4 : Fin 4 → Bool :=
  gva_bitVec4OfMask 13

/-- **Subsystem 3 Golden Vectors (`gva_robp_kforr_vectors`)**:
    Locks exact `boolWalshInt` values at four masks (`0, 3, 5, 15`), `O(n w^2)` quadratic-form
    prefix marginals `robpk_quadPrefixMarginal` for `k = 0..4` along `y = [true, false, true, true]`,
    and exact `2`-, `3`-, and `4`-Forrelation sums (including `crk4_rightHalfAmpInt`). -/
theorem gva_robp_kforr_vectors :
    let B4 := bentMatchingROBP 2
    let C4 := gva_cnfWidth3ROBP4
    -- Walsh spectrum samples on width-4 bentMatchingROBP 2 and width-3 readOnceCNFROBP3
    boolWalshInt B4.eval (gva_bitVec4OfMask 0) = 4 ∧
    boolWalshInt B4.eval (gva_bitVec4OfMask 3) = -4 ∧
    boolWalshInt B4.eval (gva_bitVec4OfMask 5) = 4 ∧
    boolWalshInt B4.eval (gva_bitVec4OfMask 15) = 4 ∧
    boolWalshInt C4.eval (gva_bitVec4OfMask 0) = -2 ∧
    boolWalshInt C4.eval (gva_bitVec4OfMask 3) = -6 ∧
    boolWalshInt C4.eval (gva_bitVec4OfMask 5) = -2 ∧
    boolWalshInt C4.eval (gva_bitVec4OfMask 15) = 2 ∧
    -- O(n w^2) quadratic-form prefix marginals at k = 0, 1, 2, 3, 4 along y = [1, 0, 1, 1]
    robpk_quadPrefixMarginal B4 0 (by decide) (robpk_prefixOf gva_prefixPath4 0 (by decide)) = 256 ∧
    robpk_quadPrefixMarginal B4 1 (by decide) (robpk_prefixOf gva_prefixPath4 1 (by decide)) = 128 ∧
    robpk_quadPrefixMarginal B4 2 (by decide) (robpk_prefixOf gva_prefixPath4 2 (by decide)) = 64 ∧
    robpk_quadPrefixMarginal B4 3 (by decide) (robpk_prefixOf gva_prefixPath4 3 (by decide)) = 32 ∧
    robpk_quadPrefixMarginal B4 4 (by decide) (robpk_prefixOf gva_prefixPath4 4 (by decide)) = 16 ∧
    robpk_quadPrefixMarginal C4 0 (by decide) (robpk_prefixOf gva_prefixPath4 0 (by decide)) = 256 ∧
    robpk_quadPrefixMarginal C4 1 (by decide) (robpk_prefixOf gva_prefixPath4 1 (by decide)) = 96 ∧
    robpk_quadPrefixMarginal C4 2 (by decide) (robpk_prefixOf gva_prefixPath4 2 (by decide)) = 48 ∧
    robpk_quadPrefixMarginal C4 3 (by decide) (robpk_prefixOf gva_prefixPath4 3 (by decide)) = 8 ∧
    robpk_quadPrefixMarginal C4 4 (by decide) (robpk_prefixOf gva_prefixPath4 4 (by decide)) = 4 ∧
    -- 2-Forrelation, 3-Forrelation, right-half 4-Forrelation amplitudes, and 4-Forrelation sum
    phaseSum (forrelationPhase B4.eval C4.eval) = 8 ∧
    robpk_threeForrSum B4.eval C4.eval B4.eval = -32 ∧
    robpk_threeForrSum C4.eval B4.eval C4.eval = 80 ∧
    crk4_rightHalfAmpInt C4.eval B4.eval (gva_bitVec4OfMask 0) = 8 ∧
    crk4_rightHalfAmpInt C4.eval B4.eval (gva_bitVec4OfMask 3) = -8 ∧
    crk4_rightHalfAmpInt C4.eval B4.eval (gva_bitVec4OfMask 5) = 8 ∧
    crk4_rightHalfAmpInt C4.eval B4.eval (gva_bitVec4OfMask 13) = 8 ∧
    robpk_fourForrSum B4.eval C4.eval C4.eval B4.eval = -320 := by
  dsimp only
  rw [robpk_threeForrSum_eq_walsh_sum, robpk_threeForrSum_eq_walsh_sum,
      crk4_fourForrSum_eq_rightHalf]
  simp only [crk4_rightHalfAmpInt_eq_walsh]
  decide

/-! ### Section 4: Width-3 `11/4` Tight 3-Step Witness & `MCSP` Reversible Toffoli Certificates -/

/-- Tight 3-step witness layer 1: `L_1 = ((0, 1, 0), (0, 2, 0))`. -/
def gva_w3Layer1 : W3efLayer3 :=
  { m0 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    m1 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩ }

/-- Tight 3-step witness layer 2: `L_2 = ((0, 1, 1), (2, 0, 1))`. -/
def gva_w3Layer2 : W3efLayer3 :=
  { m0 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    m1 := ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩⟩ }

/-- Tight 3-step witness layer 3: `L_3 = ((0, 1, 2), (1, 2, 0))`. -/
def gva_w3Layer3 : W3efLayer3 :=
  { m0 := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    m1 := ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩ }

/-- `AND_3(x_0, x_1, x_2) = x_0 ∧ x_1 ∧ x_2` (`u8` truth table `0x80`). -/
def gva_and3Fn (x : Fin 3 → Bool) : Bool :=
  x ⟨0, by decide⟩ && x ⟨1, by decide⟩ && x ⟨2, by decide⟩

/-- `MAJ_3(x_0, x_1, x_2) = (x_0 ∧ x_1) ⊕ (x_0 ∧ x_2) ⊕ (x_1 ∧ x_2)` (`u8` truth table `0xE8`). -/
def gva_maj3Fn (x : Fin 3 → Bool) : Bool :=
  xor (xor (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) (x ⟨0, by decide⟩ && x ⟨2, by decide⟩))
      (x ⟨1, by decide⟩ && x ⟨2, by decide⟩)

/-- Minimal 3-gate 4-wire output-bit reversible circuit for `AND_3` on `|x_0, x_1, x_2, 0⟩`:
    `[Toffoli(0, 1, 3), Toffoli(2, 3, 0), Toffoli(0, 1, 3)]`, producing wire truth tables
    `(0x2A, 0xCC, 0xF0, 0x80)`. -/
def gva_and3OutCircuit4 : CircuitCode 4 :=
  [ GateCode.toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) ]

/-- Minimal 3-gate 4-wire clean-oracle reversible circuit for `MAJ_3` on `|x_0, x_1, x_2, b⟩`:
    `[Toffoli(0, 1, 3), Toffoli(0, 2, 3), Toffoli(1, 2, 3)]`, mapping `|x, b⟩ ↦ |x, b ⊕ MAJ_3(x)⟩`
    with wire truth tables `(0xAA, 0xCC, 0xF0, 0xE8)` at `b = false`. -/
def gva_maj3CleanCircuit4 : CircuitCode 4 :=
  [ GateCode.toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) ]

/-- Minimal 4-gate 5-wire Barenco catalytic clean-oracle circuit for `AND_3` on `|x_0, x_1, x_2, b, τ⟩`:
    `[Toffoli(0, 1, 4), Toffoli(2, 4, 3), Toffoli(0, 1, 4), Toffoli(2, 4, 3)]`. -/
def gva_and3CatCircuit5 : CircuitCode 5 :=
  [ GateCode.toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide),
    GateCode.toffoli ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) ]

/-- Packs an 8-point Boolean function on `Fin 3 → Bool` (`x_0` = bit 0, `x_1` = bit 1, `x_2` = bit 2)
    into an 8-bit integer `0..255` matching `mcsp_quantum.rs` `u8` truth tables. -/
def gva_packTruthTable3 (f : (Fin 3 → Bool) → Bool) : Nat :=
  finSum (fun m : Fin 8 =>
    let x : Fin 3 → Bool := fun i => Nat.testBit m.val i.val
    if f x then 2 ^ m.val else 0)

/-- Embeds `(x : Fin 3 → Bool, b : Bool)` into `Fin 4 → Bool`. -/
def gva_embed4 (x : Fin 3 → Bool) (b : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => x ⟨0, by decide⟩
  | ⟨1, _⟩ => x ⟨1, by decide⟩
  | ⟨2, _⟩ => x ⟨2, by decide⟩
  | _ => b

/-- Embeds `(x : Fin 3 → Bool, b : Bool, τ : Bool)` into `Fin 5 → Bool`. -/
def gva_embed5 (x : Fin 3 → Bool) (b τ : Bool) : Fin 5 → Bool
  | ⟨0, _⟩ => x ⟨0, by decide⟩
  | ⟨1, _⟩ => x ⟨1, by decide⟩
  | ⟨2, _⟩ => x ⟨2, by decide⟩
  | ⟨3, _⟩ => b
  | _ => τ

/-- **Subsystem 4 Golden Vectors (`gva_width3_and_mcsp_vectors`)** [Audit `P3-2 & P3-3`]:
    Pins the exact intermediate branch vectors and `L_1` sums (`6, 16, 44`) of the width-3
    tight `11/4 = 44/16` 3-step witness starting from `u_A = (1, -1, 0)`, together with the
    exact reversible Toffoli circuit certificates for `AND_3` (`0x80`) and `MAJ_3` (`0xE8`). -/
theorem gva_width3_and_mcsp_vectors :
    let p0 := w3ef_step0 gva_w3Layer1 w3ef_uA
    let p1 := w3ef_step1 gva_w3Layer1 w3ef_uA
    let q0 := w3ef_step0 gva_w3Layer2 p0
    let q1 := w3ef_step1 gva_w3Layer2 p0
    let q2 := w3ef_step0 gva_w3Layer2 p1
    let q3 := w3ef_step1 gva_w3Layer2 p1
    let r0 := w3ef_step0 gva_w3Layer3 q0
    let r1 := w3ef_step1 gva_w3Layer3 q0
    let r2 := w3ef_step0 gva_w3Layer3 q1
    let r3 := w3ef_step1 gva_w3Layer3 q1
    let r4 := w3ef_step0 gva_w3Layer3 q2
    let r5 := w3ef_step1 gva_w3Layer3 q2
    let r6 := w3ef_step0 gva_w3Layer3 q3
    let r7 := w3ef_step1 gva_w3Layer3 q3
    -- Step 1, Step 2, Step 3 exact vectors and scaled L1 totals (6, 16, 44)
    p0 = ⟨2, -1, -1⟩ ∧ p1 = ⟨0, -1, 1⟩ ∧
    w3ef_step1L1 gva_w3Layer1 w3ef_uA = 6 ∧
    q0 = ⟨1, -3, 2⟩ ∧ q1 = ⟨3, -1, -2⟩ ∧ q2 = ⟨-1, 1, 0⟩ ∧ q3 = ⟨1, -1, 0⟩ ∧
    w3ef_step2L1 gva_w3Layer1 gva_w3Layer2 w3ef_uA = 16 ∧
    r0 = ⟨3, -2, -1⟩ ∧ r1 = ⟨-1, -4, 5⟩ ∧ r2 = ⟨1, 2, -3⟩ ∧ r3 = ⟨5, -4, -1⟩ ∧
    r4 = ⟨-1, 0, 1⟩ ∧ r5 = ⟨-1, 2, -1⟩ ∧ r6 = ⟨1, 0, -1⟩ ∧ r7 = ⟨1, -2, 1⟩ ∧
    w3ef_step3L1 gva_w3Layer1 gva_w3Layer2 gva_w3Layer3 w3ef_uA = 44 ∧
    -- MCSP n = 3 reversible circuit certificates (AND_3 = 0x80, MAJ_3 = 0xE8)
    gva_packTruthTable3 gva_and3Fn = 0x80 ∧
    gva_packTruthTable3 gva_maj3Fn = 0xE8 ∧
    gva_and3OutCircuit4.length = 3 ∧
    IsClassicalCircuit gva_and3OutCircuit4 = true ∧
    gva_packTruthTable3 (fun x => evalClassicalCircuitBits gva_and3OutCircuit4 (gva_embed4 x false) ⟨0, by decide⟩) = 0x2A ∧
    gva_packTruthTable3 (fun x => evalClassicalCircuitBits gva_and3OutCircuit4 (gva_embed4 x false) ⟨1, by decide⟩) = 0xCC ∧
    gva_packTruthTable3 (fun x => evalClassicalCircuitBits gva_and3OutCircuit4 (gva_embed4 x false) ⟨2, by decide⟩) = 0xF0 ∧
    gva_packTruthTable3 (fun x => evalClassicalCircuitBits gva_and3OutCircuit4 (gva_embed4 x false) ⟨3, by decide⟩) = 0x80 ∧
    gva_maj3CleanCircuit4.length = 3 ∧
    IsClassicalCircuit gva_maj3CleanCircuit4 = true ∧
    (∀ (x : Fin 3 → Bool) (b : Bool),
      evalClassicalCircuitBits gva_maj3CleanCircuit4 (gva_embed4 x b) =
        gva_embed4 x (xor b (gva_maj3Fn x))) ∧
    gva_and3CatCircuit5.length = 4 ∧
    IsClassicalCircuit gva_and3CatCircuit5 = true ∧
    (∀ (x : Fin 3 → Bool) (b τ : Bool),
      evalClassicalCircuitBits gva_and3CatCircuit5 (gva_embed5 x b τ) =
        gva_embed5 x (xor b (gva_and3Fn x)) τ) := by
  decide

/-! ### Section 5: Characteristic-2 Frobenius-Truncated Jet `J_2(4)` & `F_4`-Even Projection -/

/-- Builds a jet `f ∈ J_2(4)` from its 16-bit monomial support mask (`bit m = f m`). -/
def gva_jetOfMask4 (mask : Nat) : kfj_Jet2 4 :=
  fun m => Nat.testBit mask m.val

/-- Packs a jet `f ∈ J_2(4)` into its 16-bit monomial support mask (`0..65535`). -/
def gva_packJet4 (f : kfj_Jet2 4) : Nat :=
  gva_packMask16 f

/-- Builds a `4 × 4` matrix over `F_2` from four 4-bit row masks `r0, r1, r2, r3`. -/
def gva_mat4OfRows (r0 r1 r2 r3 : Nat) : Fin 4 → Fin 4 → Bool :=
  fun i j =>
    let row := match i.val with
      | 0 => r0
      | 1 => r1
      | 2 => r2
      | _ => r3
    Nat.testBit row j.val

/-- Packs row `i` of a `4 × 4` `F_2` matrix into a 4-bit integer `0..15`. -/
def gva_rowMask4 (M : Fin 4 → Fin 4 → Bool) (i : Fin 4) : Nat :=
  gva_maskOfBitVec4 (M i)

/-- Concrete jet `f = 1 + z_0 + z_1 z_2 ∈ J_2(4)` (monomials `{0, 1, 6}`, mask `67 = 0x0043`). -/
def gva_jetF4 : kfj_Jet2 4 :=
  gva_jetOfMask4 67

/-- Concrete jet `g = z_1 + z_2 + z_0 z_3 ∈ J_2(4)` (monomials `{2, 4, 9}`, mask `532 = 0x0214`). -/
def gva_jetG4 : kfj_Jet2 4 :=
  gva_jetOfMask4 532

/-- Invertible upper-triangular `4 × 4` matrix `A ∈ GL(4, F_2)` with rows `[3, 6, 12, 8]`. -/
def gva_glMatA4 : Fin 4 → Fin 4 → Bool :=
  gva_mat4OfRows 3 6 12 8

/-- Exact inverse `A⁻¹ ∈ GL(4, F_2)` with rows `[15, 14, 12, 8]`. -/
def gva_glMatA4Inv : Fin 4 → Fin 4 → Bool :=
  gva_mat4OfRows 15 14 12 8

/-- `F_4`-generator matrix `M_ω` on `F_2^4` with rows `[2, 3, 12, 4]`, satisfying `M_ω^2 ⊕ M_ω ⊕ I_4 = 0`. -/
def gva_f4OmegaMat4 : Fin 4 → Fin 4 → Bool :=
  gva_mat4OfRows 2 3 12 4

/-- Symmetric hollow bilinear form `Q` on `F_2^4` with rows `[14, 1, 9, 5]`. -/
def gva_quadFormQ4 : Fin 4 → Fin 4 → Bool :=
  gva_mat4OfRows 14 1 9 5

/-- **Subsystem 5 Golden Vectors (`gva_kasami_jet_vectors`)**:
    Locks `kfj_jetMul` and `kfj_jetAction A` on all 16 monomial bitmasks `0..15` of `J_2(4)`,
    verifies `A · A⁻¹ = I_4` and `M_ω^2 ⊕ M_ω ⊕ I_4 = 0`, and pins every row bitmask of
    `Δ_{M_ω}(Q)` (`[10, 13, 10, 7]`) and `Π_even(M_ω, Q)` (`[4, 12, 3, 2]`), along with
    idempotence and kernel annihilation `Δ_{M_ω}(Π_even(M_ω, Q)) = 0`. -/
theorem gva_kasami_jet_vectors :
    let prod := kfj_jetMul gva_jetF4 gva_jetG4
    let act := kfj_jetAction gva_glMatA4 gva_jetF4
    let dQ := kfj_quadLieAct gva_f4OmegaMat4 gva_quadFormQ4
    let qEven := kfj_f4EvenProj gva_f4OmegaMat4 gva_quadFormQ4
    (∀ i j : Fin 4, matMulF2 gva_glMatA4 gva_glMatA4Inv i j = matIdF2 4 i j) ∧
    (∀ i j : Fin 4, matMulF2 gva_glMatA4Inv gva_glMatA4 i j = matIdF2 4 i j) ∧
    (∀ m : Fin 16, prod m = gva_jetOfMask4 33340 m) ∧
    gva_packJet4 prod = 33340 ∧
    (∀ m : Fin 16, act m = gva_jetOfMask4 5191 m) ∧
    gva_packJet4 act = 5191 ∧
    (∀ m : Fin 16, kfj_jetAction gva_glMatA4Inv act m = gva_jetF4 m) ∧
    (∀ i j : Fin 4,
      kfj_matXor (kfj_matXor (matMulF2 gva_f4OmegaMat4 gva_f4OmegaMat4) gva_f4OmegaMat4)
        (matIdF2 4) i j = false) ∧
    gva_rowMask4 dQ ⟨0, by decide⟩ = 10 ∧
    gva_rowMask4 dQ ⟨1, by decide⟩ = 13 ∧
    gva_rowMask4 dQ ⟨2, by decide⟩ = 10 ∧
    gva_rowMask4 dQ ⟨3, by decide⟩ = 7 ∧
    gva_rowMask4 qEven ⟨0, by decide⟩ = 4 ∧
    gva_rowMask4 qEven ⟨1, by decide⟩ = 12 ∧
    gva_rowMask4 qEven ⟨2, by decide⟩ = 3 ∧
    gva_rowMask4 qEven ⟨3, by decide⟩ = 2 ∧
    (∀ i j : Fin 4, kfj_f4EvenProj gva_f4OmegaMat4 qEven i j = qEven i j) ∧
    (∀ i j : Fin 4, kfj_quadLieAct gva_f4OmegaMat4 qEven i j = false) := by
  dsimp only
  have hmul1 : matMulF2 gva_glMatA4 gva_glMatA4Inv = matIdF2 4 :=
    funext (fun i => funext (fun j => by revert i j; decide))
  have hf_decomp : gva_jetF4 =
      kfj_jetAdd (kfj_jetAdd kfj_jetOne (kfj_jetVar ⟨0, by decide⟩))
        (kfj_jetMul (kfj_jetVar ⟨1, by decide⟩) (kfj_jetVar ⟨2, by decide⟩)) :=
    funext (by decide)
  have hact_eq : kfj_jetAction gva_glMatA4 gva_jetF4 =
      kfj_jetAdd (kfj_jetAdd kfj_jetOne (kfj_linearJet (gva_glMatA4 ⟨0, by decide⟩)))
        (kfj_jetMul (kfj_linearJet (gva_glMatA4 ⟨1, by decide⟩))
                    (kfj_linearJet (gva_glMatA4 ⟨2, by decide⟩))) := by
    rw [hf_decomp, kfj_jetAction_add, kfj_jetAction_add, kfj_jetAction_one,
        kfj_jetAction_var, kfj_jetAction_mul, kfj_jetAction_var, kfj_jetAction_var]
  have hact_pts : ∀ m : Fin 16,
      kfj_jetAction gva_glMatA4 gva_jetF4 m = gva_jetOfMask4 5191 m := by
    rw [hact_eq]; decide
  have hact_pack : gva_packJet4 (kfj_jetAction gva_glMatA4 gva_jetF4) = 5191 := by
    rw [hact_eq]; decide
  have hinv_act : ∀ m : Fin 16,
      kfj_jetAction gva_glMatA4Inv (kfj_jetAction gva_glMatA4 gva_jetF4) m = gva_jetF4 m := by
    intro m
    rw [kfj_jetAction_comp, hmul1, kfj_jetAction_id]
  exact ⟨by decide, by decide, by decide, by decide, hact_pts, hact_pack, hinv_act,
         by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Section 6: Cubical Homology & Ising Droplet Boundary Surface Tension -/

/-- Helper constructor for a 3D torus vertex `(x, y, z) ∈ (Fin 4)^3`. -/
def gva_torusVertex3_4 (x y z : Fin 4) : Fin 3 → Fin 4
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | _ => z

/-- Helper constructor for a 3D cell direction mask `(mx, my, mz) ∈ Bool^3`. -/
def gva_cellMask3 (mx my mz : Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => mx
  | ⟨1, _⟩ => my
  | _ => mz

/-- **Subsystem 6 Golden Vectors (`gva_homological_vectors`)**:
    On the 3D cubical torus `T_4^3` (`d = 3, ℓ = 4`) with droplet side `m = 2`:
    - Droplet volume weight `|D_{3,4,2}| = m^3 = 8`,
    - Coboundary surface-tension weight `|δ D_{3,4,2}| = 6 m^2 = 24`,
    - Exact nilpotency `|δ(δ D_{3,4,2})| = 0`,
    - Poincare-Hodge dual volume `|★ D_{3,4,2}| = 8` and boundary weight `|∂(★ D_{3,4,2})| = 24`,
    - Pointwise cell checks on interior edge `(1, 0, 0)` at `(0, 0, 0)` (`false`, cancels mod 2)
      vs. boundary edge `(1, 0, 0)` at `(1, 0, 0)` and `(3, 0, 0)` (`true`). -/
theorem gva_homological_vectors :
    let D := hpw_isingDroplet 3 4 2
    let dD := hpw_coboundary D
    let dualD := hpw_dualChain D
    hpw_weight D = 8 ∧
    hpw_weight dD = 24 ∧
    hpw_weight (hpw_coboundary dD) = 0 ∧
    hpw_weight dualD = 8 ∧
    hpw_weight (hpw_boundary dualD) = 24 ∧
    D ⟨gva_cellMask3 false false false,
       gva_torusVertex3_4 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩⟩ = true ∧
    D ⟨gva_cellMask3 false false false,
       gva_torusVertex3_4 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩⟩ = false ∧
    dD ⟨gva_cellMask3 true false false,
        gva_torusVertex3_4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩⟩ = false ∧
    dD ⟨gva_cellMask3 true false false,
        gva_torusVertex3_4 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩⟩ = true ∧
    dD ⟨gva_cellMask3 true false false,
        gva_torusVertex3_4 ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩⟩ = true := by
  decide

/-! ### Section 7: 4-Pass Reversible Catalytic `IP_2` Streaming Trajectory -/

/-- Case 0 (`IP_2 = false` with non-zero intermediate catalyst bias cancelled at Pass 4):
    `x = 11 (0b1011)`, `y = 13 (0b1101)`, `τ_0 = 6 (0b0110)`. -/
def gva_ip2X_case0 : Fin 4 → Bool := gva_bitVec4OfMask 11
def gva_ip2Y_case0 : Fin 4 → Bool := gva_bitVec4OfMask 13
def gva_ip2Tau0_case0 : Fin 4 → Bool := gva_bitVec4OfMask 6

/-- Case 1 (`IP_2 = true` with catalyst restoration at Pass 3 and Pass 4):
    `x = 3 (0b0011)`, `y = 13 (0b1101)`, `τ_0 = 11 (0b1011)`. -/
def gva_ip2X_case1 : Fin 4 → Bool := gva_bitVec4OfMask 3
def gva_ip2Y_case1 : Fin 4 → Bool := gva_bitVec4OfMask 13
def gva_ip2Tau0_case1 : Fin 4 → Bool := gva_bitVec4OfMask 11

/-- **Subsystem 7 Golden Vectors (`gva_catalytic_ip2_vectors`)**:
    Locks the exact `(τ, acc)` state after Pass 1 (`CNOT`), Pass 2 (`Toffoli`), Pass 3 (`CNOT`),
    and Pass 4 (`Toffoli`), plus `tci_fourPassCatIP2` and `bitVecDot`, across two `N = 4`
    trajectories (`IP_2 = false` and `IP_2 = true`). -/
theorem gva_catalytic_ip2_vectors :
    let s1_0 := tci_passCNOT gva_ip2X_case0 (gva_ip2Tau0_case0, false)
    let s2_0 := tci_passToffoli gva_ip2Y_case0 s1_0
    let s3_0 := tci_passCNOT gva_ip2X_case0 s2_0
    let s4_0 := tci_passToffoli gva_ip2Y_case0 s3_0
    let sfull_0 := tci_fourPassCatIP2 gva_ip2X_case0 gva_ip2Y_case0 (gva_ip2Tau0_case0, false)
    let s1_1 := tci_passCNOT gva_ip2X_case1 (gva_ip2Tau0_case1, false)
    let s2_1 := tci_passToffoli gva_ip2Y_case1 s1_1
    let s3_1 := tci_passCNOT gva_ip2X_case1 s2_1
    let s4_1 := tci_passToffoli gva_ip2Y_case1 s3_1
    let sfull_1 := tci_fourPassCatIP2 gva_ip2X_case1 gva_ip2Y_case1 (gva_ip2Tau0_case1, false)
    -- Case 0: P1=(13, false), P2=(13, true), P3=(6, true), P4=(6, false), ip2=false
    gva_maskOfBitVec4 s1_0.1 = 13 ∧ s1_0.2 = false ∧
    gva_maskOfBitVec4 s2_0.1 = 13 ∧ s2_0.2 = true ∧
    gva_maskOfBitVec4 s3_0.1 = 6 ∧ s3_0.2 = true ∧
    gva_maskOfBitVec4 s4_0.1 = 6 ∧ s4_0.2 = false ∧
    s4_0.1 = gva_ip2Tau0_case0 ∧
    sfull_0 = s4_0 ∧
    bitVecDot gva_ip2X_case0 gva_ip2Y_case0 = false ∧
    -- Case 1: P1=(8, false), P2=(8, true), P3=(11, true), P4=(11, true), ip2=true
    gva_maskOfBitVec4 s1_1.1 = 8 ∧ s1_1.2 = false ∧
    gva_maskOfBitVec4 s2_1.1 = 8 ∧ s2_1.2 = true ∧
    gva_maskOfBitVec4 s3_1.1 = 11 ∧ s3_1.2 = true ∧
    gva_maskOfBitVec4 s4_1.1 = 11 ∧ s4_1.2 = true ∧
    s4_1.1 = gva_ip2Tau0_case1 ∧
    sfull_1 = s4_1 ∧
    bitVecDot gva_ip2X_case1 gva_ip2Y_case1 = true := by
  decide

/-! ### Section 8: Umbrella Golden-Vector Assurance Conjunction -/

/-- Master conjunction combining all seven mechanized golden-vector parity theorems. -/
theorem gva_all_golden_vectors_assured :
    (gva_gf16TraceMask = 0xff00 ∧ gva_gf32TraceMask = 0x55aa55aa) ∧
    (gva_packTruthTable4 (fun x => (bentMatchingROBP 2).eval (fun i => x (gva_perm3Cycle i))) = 0x6ac0 ∧
     gva_packTruthTable4 (fun x => (bentMatchingROBP 2).eval (fun i => x (gva_perm3CycleInv i))) = 0x6ca0) ∧
    (robpk_threeForrSum (bentMatchingROBP 2).eval gva_cnfWidth3ROBP4.eval (bentMatchingROBP 2).eval = -32 ∧
     robpk_fourForrSum (bentMatchingROBP 2).eval gva_cnfWidth3ROBP4.eval gva_cnfWidth3ROBP4.eval (bentMatchingROBP 2).eval = -320) ∧
    (w3ef_step3L1 gva_w3Layer1 gva_w3Layer2 gva_w3Layer3 w3ef_uA = 44 ∧
     gva_packTruthTable3 gva_and3Fn = 0x80 ∧
     gva_packTruthTable3 gva_maj3Fn = 0xE8) ∧
    (gva_packJet4 (kfj_jetMul gva_jetF4 gva_jetG4) = 33340 ∧
     gva_packJet4 (kfj_jetAction gva_glMatA4 gva_jetF4) = 5191) ∧
    (hpw_weight (hpw_isingDroplet 3 4 2) = 8 ∧
     hpw_weight (hpw_coboundary (hpw_isingDroplet 3 4 2)) = 24) ∧
    (bitVecDot gva_ip2X_case0 gva_ip2Y_case0 = false ∧
     bitVecDot gva_ip2X_case1 gva_ip2Y_case1 = true) :=
  ⟨⟨gva_gf16_gf32_kloosterman_vectors.2.2.2.2.2.2.2.2.2.1,
    gva_gf16_gf32_kloosterman_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨gva_permuted_robp_convention_vector.2.2.2.1,
    gva_permuted_robp_convention_vector.2.2.2.2.1⟩,
   ⟨gva_robp_kforr_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gva_robp_kforr_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   ⟨gva_width3_and_mcsp_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gva_width3_and_mcsp_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gva_width3_and_mcsp_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨gva_kasami_jet_vectors.2.2.2.1,
    gva_kasami_jet_vectors.2.2.2.2.2.1⟩,
   ⟨gva_homological_vectors.1,
    gva_homological_vectors.2.1⟩,
   ⟨gva_catalytic_ip2_vectors.2.2.2.2.2.2.2.2.2.2.1,
    gva_catalytic_ip2_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end PvPCore
