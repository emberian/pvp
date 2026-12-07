/-
  PvPBridge/CatalyticQuantumBridge.lean
  BCKLS14 transparent register programs over `PvPCore.ZSqrt2`, total quadratic-extension
  register-splitting compilation into `ℤ`-register programs on `ρ × Fin 2`, `+1`/`-1` Hadamard
  catalyst eigenstate orthogonality & `RealEncoding` simulation, and contrast between Kitaev's
  eigenstate-specific controlled Hadamard and `PvPCore.CatalyticMonogamy` basis-universal
  2-wire commutator trees.
-/

import PvPCore.CatalyticMonogamy
import PvPBridge.DyadicCrtBQL
import PaperLib.Computability.Complexity.Catalytic.Defs
import PaperLib.Computability.Quantum.CatalystGate
import CslibFrontier.Computability.Circuit.Quantum.RealEncoding

namespace PvPBridge

open PaperLib.Computability.Catalytic
open PaperLib.Computability.Quantum
open Cslib.Quantum Cslib.Quantum.GateCode Finset

/-! ### Part 1: BCKLS14 Transparent Register Programs over `PvPCore.ZSqrt2` -/

section ZSqrt2CatalyticPrograms

variable {ι ρ : Type*} [DecidableEq ρ]

/-- Syntactic left-invertibility of `PaperLib` transparent register programs instantiated
directly over `PvPCore.ZSqrt2`. -/
theorem zsqrt2_program_exec_inv_left
    (P : Program PvPCore.ZSqrt2 ι ρ)
    (x : ι → PvPCore.ZSqrt2) (τ : ρ → PvPCore.ZSqrt2) :
    P.inv.exec x (P.exec x τ) = τ :=
  Program.exec_inv_left P x τ

/-- Syntactic right-invertibility of `PaperLib` transparent register programs instantiated
directly over `PvPCore.ZSqrt2`. -/
theorem zsqrt2_program_exec_inv_right
    (P : Program PvPCore.ZSqrt2 ι ρ)
    (x : ι → PvPCore.ZSqrt2) (τ : ρ → PvPCore.ZSqrt2) :
    P.exec x (P.inv.exec x τ) = τ :=
  Program.exec_inv_right P x τ

/-- Every transparent `PvPCore.ZSqrt2` register program induces an explicit permutation of the
register state space `ρ → PvPCore.ZSqrt2`. -/
def zsqrt2ProgramPerm
    (P : Program PvPCore.ZSqrt2 ι ρ) (x : ι → PvPCore.ZSqrt2) :
    Equiv.Perm (ρ → PvPCore.ZSqrt2) :=
  P.execEquiv x

/-- Ben-Or--Cleve / BCKLS14 8-instruction bilinear commutator program on `Fin 3` registers over
`PvPCore.ZSqrt2`, transparently adding `c * (x 0 * x 1)` into register `0` while using arbitrary
dirty catalytic contents in registers `1` and `2`. -/
def zsqrt2BilinearCommProg (c : PvPCore.ZSqrt2) :
    Program PvPCore.ZSqrt2 (Fin 2) (Fin 3) :=
  ⟨[ .addInput 1 c 0,
     .addMul 0 .neg 1 2 (by decide) (by decide),
     .addInput 2 1 1,
     .addMul 0 .pos 1 2 (by decide) (by decide),
     .addInput 1 (-c) 0,
     .addMul 0 .neg 1 2 (by decide) (by decide),
     .addInput 2 (-1) 1,
     .addMul 0 .pos 1 2 (by decide) (by decide) ]⟩

/-- Exact transparent computation & catalyst restoration for `zsqrt2BilinearCommProg`:
for every scalar `c : PvPCore.ZSqrt2`, input `x : Fin 2 → PvPCore.ZSqrt2`, and arbitrary initial
catalyst state `τ : Fin 3 → PvPCore.ZSqrt2`, register `0` becomes `τ 0 + c * (x 0 * x 1)` and
registers `1, 2` are restored identically to `τ 1, τ 2`. -/
theorem zsqrt2BilinearCommProg_computes (c : PvPCore.ZSqrt2) :
    (zsqrt2BilinearCommProg c).Computes 0 (fun x => c * (x 0 * x 1)) := by
  intro x τ
  funext r
  fin_cases r
  · simp [zsqrt2BilinearCommProg, Program.exec]
    ring
  · simp [zsqrt2BilinearCommProg, Program.exec]
  · simp [zsqrt2BilinearCommProg, Program.exec]

end ZSqrt2CatalyticPrograms

/-! ### Part 2: Quadratic-Extension Register-Splitting Compiler (`ZSqrt2` → `ℤ` on `ρ × Fin 2`) -/

section QuadraticExtensionCompiler

/-- Split a `PvPCore.ZSqrt2`-valued vector into doubled `ℤ`-coordinates `(r, 0) ↦ a`, `(r, 1) ↦ b`. -/
def splitZSqrt2Vec {α : Type*} (v : α → PvPCore.ZSqrt2) : α × Fin 2 → ℤ :=
  fun p => if p.2 = 0 then (v p.1).a else (v p.1).b

/-- Reassemble a `PvPCore.ZSqrt2`-valued vector from doubled `ℤ`-coordinates on `α × Fin 2`. -/
def mergeZSqrt2Vec {α : Type*} (w : α × Fin 2 → ℤ) : α → PvPCore.ZSqrt2 :=
  fun r => ⟨w (r, 0), w (r, 1)⟩

@[simp]
theorem splitZSqrt2Vec_zero {α : Type*} (v : α → PvPCore.ZSqrt2) (r : α) :
    splitZSqrt2Vec v (r, 0) = (v r).a := rfl

@[simp]
theorem splitZSqrt2Vec_one {α : Type*} (v : α → PvPCore.ZSqrt2) (r : α) :
    splitZSqrt2Vec v (r, 1) = (v r).b := rfl

@[simp]
theorem merge_splitZSqrt2Vec {α : Type*} (v : α → PvPCore.ZSqrt2) :
    mergeZSqrt2Vec (splitZSqrt2Vec v) = v := by
  funext r
  ext <;> rfl

@[simp]
theorem split_mergeZSqrt2Vec {α : Type*} (w : α × Fin 2 → ℤ) :
    splitZSqrt2Vec (mergeZSqrt2Vec w) = w := by
  funext ⟨r, b⟩
  fin_cases b <;> rfl

/-- Compile any elementary transparent `PvPCore.ZSqrt2` instruction (`addConst`, `addReg`,
`addInput`, and `addMul`) into a sequence of transparent `ℤ`-instructions on doubled registers
`ρ × Fin 2` using the regular representation `(a + b√2)(u + v√2) = (au + 2bv) + (av + bu)√2`. -/
def compileZSqrt2Instr {ι ρ : Type*} :
    Instr PvPCore.ZSqrt2 ι ρ → List (Instr ℤ (ι × Fin 2) (ρ × Fin 2))
  | .addConst i c =>
      [ .addConst (i, 0) c.a,
        .addConst (i, 1) c.b ]
  | .addReg i c j hij =>
      have h00 : (i, (0 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      have h01 : (i, (0 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      have h10 : (i, (1 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      have h11 : (i, (1 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      [ .addReg (i, 0) c.a (j, 0) h00,
        .addReg (i, 0) (2 * c.b) (j, 1) h01,
        .addReg (i, 1) c.b (j, 0) h10,
        .addReg (i, 1) c.a (j, 1) h11 ]
  | .addInput i c k =>
      [ .addInput (i, 0) c.a (k, 0),
        .addInput (i, 0) (2 * c.b) (k, 1),
        .addInput (i, 1) c.b (k, 0),
        .addInput (i, 1) c.a (k, 1) ]
  | .addMul i s j k hij hik =>
      have hj00 : (i, (0 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      have hj01 : (i, (0 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      have hj10 : (i, (1 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      have hj11 : (i, (1 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      have hk00 : (i, (0 : Fin 2)) ≠ (k, 0) := fun h => hik (congrArg Prod.fst h)
      have hk01 : (i, (0 : Fin 2)) ≠ (k, 1) := fun h => hik (congrArg Prod.fst h)
      have hk10 : (i, (1 : Fin 2)) ≠ (k, 0) := fun h => hik (congrArg Prod.fst h)
      have hk11 : (i, (1 : Fin 2)) ≠ (k, 1) := fun h => hik (congrArg Prod.fst h)
      [ .addMul (i, 0) s (j, 0) (k, 0) hj00 hk00,
        .addMul (i, 0) s (j, 1) (k, 1) hj01 hk01,
        .addMul (i, 0) s (j, 1) (k, 1) hj01 hk01,
        .addMul (i, 1) s (j, 0) (k, 1) hj10 hk11,
        .addMul (i, 1) s (j, 1) (k, 0) hj11 hk10 ]

/-- Compile an entire transparent `PvPCore.ZSqrt2` register program into a transparent
`ℤ`-register program on doubled registers `ρ × Fin 2`. -/
def compileZSqrt2Program {ι ρ : Type*}
    (P : Program PvPCore.ZSqrt2 ι ρ) : Program ℤ (ι × Fin 2) (ρ × Fin 2) :=
  ⟨P.instrs.flatMap compileZSqrt2Instr⟩

private theorem exec_compileZSqrt2Instr_step {ι ρ : Type*} [DecidableEq ρ]
    (ins : Instr PvPCore.ZSqrt2 ι ρ)
    (x : ι → PvPCore.ZSqrt2) (τ : ρ → PvPCore.ZSqrt2) :
    (compileZSqrt2Instr ins).foldl
        (fun s i => i.exec (splitZSqrt2Vec x) s) (splitZSqrt2Vec τ) =
      splitZSqrt2Vec (ins.exec x τ) := by
  cases ins with
  | addConst i c =>
    funext ⟨r, b⟩
    by_cases hri : r = i
    · subst hri
      fin_cases b <;> simp [compileZSqrt2Instr, Instr.exec]
    · have ne0 : (r, b) ≠ (i, 0) := fun h => hri (congrArg Prod.fst h)
      have ne1 : (r, b) ≠ (i, 1) := fun h => hri (congrArg Prod.fst h)
      simp [compileZSqrt2Instr, Instr.exec, splitZSqrt2Vec, ne0, ne1, hri]
  | addReg i c j hij =>
    have hji : j ≠ i := hij.symm
    have hj0_i0 : (j, (0 : Fin 2)) ≠ (i, 0) := fun h => hji (congrArg Prod.fst h)
    have hj1_i0 : (j, (1 : Fin 2)) ≠ (i, 0) := fun h => hji (congrArg Prod.fst h)
    have hj1_i1 : (j, (1 : Fin 2)) ≠ (i, 1) := fun h => hji (congrArg Prod.fst h)
    funext ⟨r, b⟩
    by_cases hri : r = i
    · subst hri
      fin_cases b <;>
        (simp [compileZSqrt2Instr, Instr.exec, hj0_i0, hj1_i0, hj1_i1]; ring)
    · have ne0 : (r, b) ≠ (i, 0) := fun h => hri (congrArg Prod.fst h)
      have ne1 : (r, b) ≠ (i, 1) := fun h => hri (congrArg Prod.fst h)
      simp [compileZSqrt2Instr, Instr.exec, splitZSqrt2Vec, ne0, ne1, hri]
  | addInput i c k =>
    funext ⟨r, b⟩
    by_cases hri : r = i
    · subst hri
      fin_cases b <;>
        (simp [compileZSqrt2Instr, Instr.exec]; ring)
    · have ne0 : (r, b) ≠ (i, 0) := fun h => hri (congrArg Prod.fst h)
      have ne1 : (r, b) ≠ (i, 1) := fun h => hri (congrArg Prod.fst h)
      simp [compileZSqrt2Instr, Instr.exec, splitZSqrt2Vec, ne0, ne1, hri]
  | addMul i s j k hij hik =>
    have hji : j ≠ i := hij.symm
    have hki : k ≠ i := hik.symm
    have hj0_i0 : (j, (0 : Fin 2)) ≠ (i, 0) := fun h => hji (congrArg Prod.fst h)
    have hj1_i0 : (j, (1 : Fin 2)) ≠ (i, 0) := fun h => hji (congrArg Prod.fst h)
    have hj1_i1 : (j, (1 : Fin 2)) ≠ (i, 1) := fun h => hji (congrArg Prod.fst h)
    have hk0_i0 : (k, (0 : Fin 2)) ≠ (i, 0) := fun h => hki (congrArg Prod.fst h)
    have hk1_i0 : (k, (1 : Fin 2)) ≠ (i, 0) := fun h => hki (congrArg Prod.fst h)
    have hk0_i1 : (k, (0 : Fin 2)) ≠ (i, 1) := fun h => hki (congrArg Prod.fst h)
    funext ⟨r, b⟩
    by_cases hri : r = i
    · subst hri
      cases s <;> fin_cases b <;>
        (simp [compileZSqrt2Instr, Instr.exec,
          hj0_i0, hj1_i0, hj1_i1, hk0_i0, hk1_i0, hk0_i1]; ring)
    · have ne0 : (r, b) ≠ (i, 0) := fun h => hri (congrArg Prod.fst h)
      have ne1 : (r, b) ≠ (i, 1) := fun h => hri (congrArg Prod.fst h)
      simp [compileZSqrt2Instr, Instr.exec, splitZSqrt2Vec, ne0, ne1, hri]

/-- **Quadratic-Extension Register-Splitting Simulation Theorem**:
Executing `compileZSqrt2Program P` over `ℤ` on doubled registers `ρ × Fin 2` commutes
identically with executing `P` over `PvPCore.ZSqrt2`. -/
theorem exec_compileZSqrt2Program {ι ρ : Type*} [DecidableEq ρ]
    (P : Program PvPCore.ZSqrt2 ι ρ)
    (x : ι → PvPCore.ZSqrt2) (τ : ρ → PvPCore.ZSqrt2) :
    (compileZSqrt2Program P).exec (splitZSqrt2Vec x) (splitZSqrt2Vec τ) =
      splitZSqrt2Vec (P.exec x τ) := by
  rcases P with ⟨l⟩
  induction l generalizing τ with
  | nil => rfl
  | cons ins rest ih =>
    simp only [compileZSqrt2Program, Program.exec_def, List.flatMap_cons, List.foldl_append]
    rw [exec_compileZSqrt2Instr_step]
    exact ih (ins.exec x τ)

/-- **Exact Catalyst Restoration under `ZSqrt2 → ℤ` Register Splitting**:
If `P : Program PvPCore.ZSqrt2 ι ρ` transparently computes `f` into register `o`, then for every
arbitrary `ℤ`-register catalyst state `σ : ρ × Fin 2 → ℤ`:
- `(o, 0)` becomes `σ (o, 0) + (f x).a`,
- `(o, 1)` becomes `σ (o, 1) + (f x).b`, and
- every auxiliary `ℤ`-register `(r, b)` with `r ≠ o` is restored identically to `σ (r, b)`. -/
theorem compileZSqrt2Program_preserves_catalytic_restoration {ι ρ : Type*} [DecidableEq ρ]
    {P : Program PvPCore.ZSqrt2 ι ρ} {o : ρ}
    {f : (ι → PvPCore.ZSqrt2) → PvPCore.ZSqrt2}
    (hP : P.Computes o f)
    (x : ι → PvPCore.ZSqrt2) (σ : ρ × Fin 2 → ℤ) :
    (compileZSqrt2Program P).exec (splitZSqrt2Vec x) σ (o, 0) = σ (o, 0) + (f x).a ∧
      (compileZSqrt2Program P).exec (splitZSqrt2Vec x) σ (o, 1) = σ (o, 1) + (f x).b ∧
      ∀ (r : ρ) (b : Fin 2), r ≠ o →
        (compileZSqrt2Program P).exec (splitZSqrt2Vec x) σ (r, b) = σ (r, b) := by
  have hexec :
      (compileZSqrt2Program P).exec (splitZSqrt2Vec x) σ =
        splitZSqrt2Vec (P.exec x (mergeZSqrt2Vec σ)) := by
    conv_lhs => rw [← split_mergeZSqrt2Vec σ]
    exact exec_compileZSqrt2Program P x (mergeZSqrt2Vec σ)
  rw [hexec, hP x (mergeZSqrt2Vec σ)]
  refine ⟨?_, ?_, ?_⟩
  · simp [mergeZSqrt2Vec]
  · simp [mergeZSqrt2Vec]
  · intro r b hro
    fin_cases b <;> simp [Function.update_of_ne hro, mergeZSqrt2Vec]

end QuadraticExtensionCompiler

/-! ### Part 3: Hadamard Catalyst Eigenstates (`+1` vs `-1`), `RealEncoding`, & 2-Wire Contrast -/

section QuantumCatalystBridge

/-- The single-qubit Hadamard circuit `[(true, 0, [])]` on `Qubits 1`. -/
noncomputable def hadamard1Circuit : Circuit 1 :=
  Circuit.ofCodes 1 [(true, 0, [])]

/-- Unnormalized `-1`-eigenvector `|0⟩ - H |0⟩` of the single-qubit Hadamard gate. -/
noncomputable def rawAntiCatalyst : Qubits 1 :=
  ket (fun _ => false) - Circuit.eval hadamard1Circuit (ket (fun _ => false))

private theorem rawAntiCatalyst_ne_zero : rawAntiCatalyst ≠ 0 := by
  intro h
  have h1 : rawAntiCatalyst.ofLp (fun _ => true) = 0 := by
    rw [h]
    rfl
  obtain ⟨pg, hpg⟩ : ∃ pg, toPlacedGate? 1 (true, 0, []) = some pg :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨by omega, rfl⟩)
  have heval : Circuit.eval hadamard1Circuit (ket (fun _ => false)) =
      pg.eval (ket (fun _ => false)) := by
    simp [hadamard1Circuit, Circuit.ofCodes, hpg]
  have hket_ne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
    intro heq
    have := congrFun heq 0
    exact Bool.noConfusion this
  have hupd_t : Function.update (fun _ : Fin 1 => false) 0 true = (fun _ => true) := by
    funext i; fin_cases i; rfl
  simp [rawAntiCatalyst, heval, eval_toPlacedGate_hadamard_ket hpg (by omega),
    hupd_t, ket_apply, hket_ne] at h1

/-- Normalized orthogonal partner `(|0⟩ - H |0⟩) / ‖|0⟩ - H |0⟩‖` on `Qubits 1`. -/
noncomputable def antiCatalystQubit : Qubits 1 :=
  ((‖rawAntiCatalyst‖⁻¹ : ℝ) : ℂ) • rawAntiCatalyst

/-- `antiCatalystQubit` has unit Euclidean norm. -/
@[simp]
theorem norm_antiCatalystQubit : ‖antiCatalystQubit‖ = 1 := by
  have hne : ‖rawAntiCatalyst‖ ≠ 0 := norm_ne_zero_iff.mpr rawAntiCatalyst_ne_zero
  rw [antiCatalystQubit, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_norm, inv_mul_cancel₀ hne]

/-- `antiCatalystQubit` is a `-1`-eigenvector of the single-qubit Hadamard gate
(`H |cat⊥⟩ = -|cat⊥⟩`), complementing `eval_hadamard_catalystQubit` (`H |cat⟩ = +|cat⟩`). -/
@[simp]
theorem eval_hadamard_antiCatalystQubit :
    Circuit.eval hadamard1Circuit antiCatalystQubit = -antiCatalystQubit := by
  have hwf : ∀ g ∈ ([(true, 0, [])] : List GateCode), WellFormed 1 g := by
    simp [WellFormed]
  have hinv := Circuit.eval_ofCodes_reverse hwf (ket (fun _ => false))
  simp only [List.reverse_singleton] at hinv
  change Circuit.eval (Circuit.ofCodes 1 [(true, 0, [])]) antiCatalystQubit = -antiCatalystQubit
  rw [antiCatalystQubit, map_smul, rawAntiCatalyst, map_sub, hadamard1Circuit, hinv,
    ← smul_neg, neg_sub]

/-- **Spectral Decomposition of the Hadamard Catalyst Pair**:
`catalystQubit` (`+1`-eigenstate) and `antiCatalystQubit` (`-1`-eigenstate) are unit-norm and
mutually orthogonal (`⟪catalystQubit, antiCatalystQubit⟫_ℂ = 0`) in `Qubits 1`. -/
theorem catalystQubit_spectral_orthogonality :
    ‖catalystQubit‖ = 1 ∧
      ‖antiCatalystQubit‖ = 1 ∧
      Circuit.eval hadamard1Circuit catalystQubit = catalystQubit ∧
      Circuit.eval hadamard1Circuit antiCatalystQubit = -antiCatalystQubit ∧
      inner ℂ catalystQubit antiCatalystQubit = 0 := by
  refine ⟨norm_catalystQubit, norm_antiCatalystQubit, eval_hadamard_catalystQubit,
    eval_hadamard_antiCatalystQubit, ?_⟩
  have hiso := (Circuit.eval hadamard1Circuit).inner_map_map catalystQubit antiCatalystQubit
  rw [show Circuit.eval hadamard1Circuit catalystQubit = catalystQubit from
        eval_hadamard_catalystQubit,
      eval_hadamard_antiCatalystQubit, inner_neg_right] at hiso
  have htwo : (2 : ℂ) * inner ℂ catalystQubit antiCatalystQubit = 0 := by
    calc (2 : ℂ) * inner ℂ catalystQubit antiCatalystQubit
        = inner ℂ catalystQubit antiCatalystQubit +
            inner ℂ catalystQubit antiCatalystQubit := two_mul _
      _ = -inner ℂ catalystQubit antiCatalystQubit +
            inner ℂ catalystQubit antiCatalystQubit := by
          conv_lhs => arg 1; rw [← hiso]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Through `CslibFrontier`'s Bernstein--Vazirani / Aharonov `realEncode`, every placed single-qubit
Hadamard gate has purely real matrix entries and therefore self-simulates on the `(m + 1)`-qubit
real encoding (`PlacedGate.realSimulates_mapWires_castSuccEmb`). -/
theorem hadamard_placedGate_realSimulates {m : ℕ} (w : Fin 1 ↪ Fin m) :
    let pg : PlacedGate m := ⟨1, Gate.hadamard, w⟩
    Circuit.RealSimulates [pg.mapWires Fin.castSuccEmb] [pg] := by
  refine PlacedGate.realSimulates_mapWires_castSuccEmb _ (fun y x => ?_)
  rw [Gate.hadamard_apply]
  cases y 0 && x 0 <;> simp

/-- **Kitaev Clean-Controlled Catalytic Hadamard vs `PvPCore` 2-Wire Commutator-Tree Catalysis**:
1. Over `CslibFrontier`/`PaperLib`, `controlledGateCodes 1 2 3 (true, 0, [])` on `Wtot = 4` wires
   uses `catalystQubit` (`H |cat⟩ = |cat⟩`) and a clean `0`-scratch wire to conditionally apply
   `H` on wire `0` while leaving `catalystQubit` unentangled (`eval_controlledGateCodes`).
2. Over `PvPCore.Dyadic` (`ℤ[1/√2]`), `chAndTree` and `chOrTree` achieve **basis-universal**
   catalysis (`IsScalarCatalytic4`, restoring every catalyst basis state with phase `+1`) on just
   **2 wires total** (`s = 1` clean, `c = 1` catalyst) for arbitrary-depth `2^h`-leaf `AND`/`OR`
   trees, whereas no classical 2-wire `S_4` program can compute `AND` catalytically. -/
theorem kitaev_eigenstate_vs_pvpcore_commutator_catalysis
    (aux : Fin 4 → Bool) (hand : aux 2 = false) (ψ : Qubits 1)
    (h : ℕ) (leaves : Fin (2 ^ h) → Bool)
    (prog : List PvPCore.Step2) (v : Fin 4) :
    (let eSim : Fin 1 ↪ Fin 4 := Cslib.Quantum.blockEmb 0 (by omega)
     let eCat : Fin 1 ↪ Fin 4 := ⟨![3], fun i j _ => Subsingleton.elim i j⟩
     let lift (φ : Qubits 1) : Qubits 4 :=
       ∑ b : Fin 1 → Bool, catalystQubit.ofLp b • Cslib.Quantum.embedState eSim (glue eCat b aux) φ
     Circuit.eval (Circuit.ofCodes 4 (controlledGateCodes 1 2 3 (true, 0, []))) (lift ψ) =
       if aux 1 then lift (Circuit.eval hadamard1Circuit ψ) else lift ψ) ∧
    (PvPCore.MatEquiv (PvPCore.chAndTree h leaves)
        (PvPCore.kron2 (PvPCore.pauliXBool (PvPCore.treeAnd h leaves)) (PvPCore.matId 2)) ∧
      PvPCore.IsScalarCatalytic4 (PvPCore.chAndTree h leaves) ∧
      PvPCore.IsScalarCatalytic4 (PvPCore.chOrTree h leaves) ∧
      ¬ ∀ x1 x2 : Bool,
          PvPCore.prog2Eval (x1, x2) prog v = if x1 && x2 then PvPCore.flipWire 0 v else v) := by
  have hwf : WellFormed 1 (true, 0, []) := ⟨by omega, rfl⟩
  refine ⟨@eval_controlledGateCodes 1 4 1 2 3 (by omega) (by omega) (by omega) (by omega)
      (true, 0, []) hwf aux hand ψ,
    PvPCore.chAndTree_correct h leaves,
    PvPCore.chAndTree_restores_catalyst h leaves,
    PvPCore.chOrTree_restores_catalyst h leaves,
    PvPCore.no_s4_classical_2wire_catalytic_and prog v⟩

end QuantumCatalystBridge

end PvPBridge
