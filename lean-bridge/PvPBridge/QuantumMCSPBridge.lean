/-
  PvPBridge/QuantumMCSPBridge.lean
  Dual-layer formal bridge connecting `PvPCore.QuantumMCSP` (complete `{H, X, Z, CNOT, Toffoli}`
  circuit enumeration `allCircuitsLe`, polynomial cardinality bounds, constructive Cantor
  diagonalization `hardTable`, bounded-error `MQCSP` / clean / catalytic quantum evaluators)
  with `CslibFrontier`'s Minimum Circuit Size Problem (`Cslib.MCSP`, `Cslib.GapMCSP`,
  `Cslib.SuccinctMCSP`, `Cslib.MCSP.IsAntiChecker`, `exists_card_le_sixteen_mul_eval`, and
  `exists_isAntiChecker_image`):

  1. Finite Quantum Circuit Finsets & Evaluable Sets (`circuitFinsetLe`, `quantumComputableSet`):
     exact membership equivalence `c ∈ circuitFinsetLe w s ↔ c.length ≤ s`, explicit polynomial
     cardinality bound `#(circuitFinsetLe w s) ≤ (1 + 3 * w + w^2 + w^3)^s`, inclusions
     `InMQCSP ⊆ quantumComputableSet (mqcspEval n a)` and `InCMCSP ⊆ quantumComputableSet (cmcspEval n a cat)`,
     and constructive `hardTable` non-membership.
  2. Sparse Quantum Antichecker Certificates (`≤ 16 * b`) via `Cslib.MCSP.exists_isAntiChecker_image`
     and `exists_card_le_sixteen_mul_eval`:
     - `quantum_good_string_sixteenth_refutation`: single-input `1/16` description elimination,
     - `quantum_exists_sparse_antichecker` & `quantum_exists_sparse_antichecker_of_le`: for any
       quantum Boolean evaluator `qEval : CircuitCode w → BitString n → Bool` and any `f` outside
       `m`-wise `strictMajority` of size-`≤ s` circuits, `(allCircuitsLe w s).length < 2^b` yields
       `Y : Finset (BitString n)` of size `#Y ≤ 16 * b` (and `≤ 2^b` yields `#Y ≤ 16 * (b + 1)`)
       refuting every size-`≤ s` quantum circuit on `Y`,
     - `mqcsp_exists_sparse_antichecker` & `cmcsp_exists_sparse_antichecker`: instantiated directly
       for bounded-error `InMQCSP`, clean `InCleanMCSP`, and arbitrary-catalyst `InCMCSP`.
  3. Unconditional Magnification Bridge from `Cslib.GapMCSP.noSet` & `Cslib.SuccinctMCSP`
     (`gapMCSP_noSet_forces_quantum_antichecker`), plus the Sharpness Theorem for OPS19's
     Majority-Non-Closure Hypothesis (`point_indicators_require_full_antichecker`, proving `#Y = 2^n`
     without majority non-closure).
-/

import PvPCore.QuantumMCSP
import PvPBridge.MathlibExports
import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.MCSP.AntiChecker

namespace PvPBridge

open Finset Cslib Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Section 1: Finite Quantum Circuit Finsets, Cardinality Bounds, & `hardTable` Separation -/

/-- The `Finset` of all `{H, X, Z, CNOT, Toffoli}` circuits on `w` qubits of gate length `≤ s`,
    built from `PvPCore.allCircuitsLe`. -/
def circuitFinsetLe (w s : ℕ) : Finset (PvPCore.CircuitCode w) :=
  (PvPCore.allCircuitsLe w s).toFinset

@[simp]
theorem mem_circuitFinsetLe {w s : ℕ} {c : PvPCore.CircuitCode w} :
    c ∈ circuitFinsetLe w s ↔ c.length ≤ s := by
  rw [circuitFinsetLe, List.mem_toFinset, ← PvPCore.mem_allCircuitsLe]

theorem card_circuitFinsetLe_le_length (w s : ℕ) :
    #(circuitFinsetLe w s) ≤ (PvPCore.allCircuitsLe w s).length :=
  List.toFinset_card_le (PvPCore.allCircuitsLe w s)

/-- Explicit polynomial-base upper bound on `#(circuitFinsetLe w s)` from `PvPCore`. -/
theorem card_circuitFinsetLe_poly_bound (w s : ℕ) :
    #(circuitFinsetLe w s) ≤ (1 + (PvPCore.allGateCodes w).length) ^ s ∧
    #(circuitFinsetLe w s) ≤ (1 + 3 * w + w ^ 2 + w ^ 3) ^ s := by
  have hcard := card_circuitFinsetLe_le_length w s
  obtain ⟨hb1, hb2⟩ := PvPCore.length_allCircuitsLe_bound w s
  exact ⟨hcard.trans hb1, hcard.trans hb2⟩

/-- Set of `n`-bit Boolean functions computed by size-`≤ s` `w`-wire quantum circuits under `qEval`. -/
def quantumComputableSet {w n : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool) (s : ℕ) :
    Set (BooleanFunction n) :=
  qEval '' (circuitFinsetLe w s : Set (PvPCore.CircuitCode w))

theorem mem_quantumComputableSet_iff {w n : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool) (s : ℕ)
    (g : BooleanFunction n) :
    g ∈ quantumComputableSet qEval s ↔
      ∃ c : PvPCore.CircuitCode w, c.length ≤ s ∧ qEval c = g := by
  simp only [quantumComputableSet, Set.mem_image, Finset.mem_coe, mem_circuitFinsetLe]

/-- Every bounded-error (`≥ 2/3`) quantum Boolean function in `PvPCore.InMQCSP n a s` (and hence
    every clean quantum function in `PvPCore.InCleanMCSP n a s`) lies in
    `quantumComputableSet (PvPCore.mqcspEval n a) s`. -/
theorem inMQCSP_mem_quantumComputableSet {n a s : ℕ} {f : BooleanFunction n}
    (hf : PvPCore.InMQCSP n a s f) :
    f ∈ quantumComputableSet (PvPCore.mqcspEval n a) s := by
  obtain ⟨c, hlen, hborn⟩ := hf
  exact (mem_quantumComputableSet_iff _ _ _).mpr ⟨c, hlen, hborn.eq_mqcspEval⟩

theorem inCleanMCSP_mem_quantumComputableSet {n a s : ℕ} {f : BooleanFunction n}
    (hf : PvPCore.InCleanMCSP n a s f) :
    f ∈ quantumComputableSet (PvPCore.mqcspEval n a) s :=
  inMQCSP_mem_quantumComputableSet hf.toMQCSP

/-- Every arbitrary-catalyst quantum Boolean function in `PvPCore.InCMCSP n a cat s` lies in
    `quantumComputableSet (PvPCore.cmcspEval n a cat) s`. -/
theorem inCMCSP_mem_quantumComputableSet {n a cat s : ℕ} {f : BooleanFunction n}
    (hf : PvPCore.InCMCSP n a cat s f) :
    f ∈ quantumComputableSet (PvPCore.cmcspEval n a cat) s := by
  obtain ⟨c, hlen, hcat⟩ := hf
  exact (mem_quantumComputableSet_iff _ _ _).mpr ⟨c, hlen, hcat.eq_cmcspEval⟩

/-- `PvPCore.hardTable` produces an explicit Boolean function strictly outside
    `quantumComputableSet qEval s` whenever `(PvPCore.allCircuitsLe w s).length < 2 ^ (2 ^ n)`. -/
theorem hardTable_notMem_quantumComputableSet {w n s : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hlen : (PvPCore.allCircuitsLe w s).length < 2 ^ (2 ^ n)) :
    PvPCore.hardTable (PvPCore.allCircuitsLe w s) qEval ∉
      quantumComputableSet qEval s := by
  rw [mem_quantumComputableSet_iff]
  rintro ⟨c, hclen, heq⟩
  have hc_mem : c ∈ PvPCore.allCircuitsLe w s := (PvPCore.mem_allCircuitsLe c).mp hclen
  exact PvPCore.hardTable_not_computed_by_list (PvPCore.allCircuitsLe w s) qEval hlen c hc_mem heq

/-! ### Section 2: Sparse `≤ 16 * b` Quantum Anticheckers via `Cslib.MCSP` -/

/-- **Single-Step Quantum Good-String Elimination (`quantum_good_string_sixteenth_refutation`)**:
    For any nonempty subset `G ⊆ circuitFinsetLe w s` of quantum circuits, `0 < m`, `n ≤ m`,
    and any `f : BooleanFunction n` not equal to a pointwise `strictMajority m` of circuits in `G`,
    there exists a single input `x : BitString n` refuting at least `1 / 16` of `G`. -/
theorem quantum_good_string_sixteenth_refutation {w n m : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hm : 0 < m) (hnm : n ≤ m)
    {G : Finset (PvPCore.CircuitCode w)} (hG : G.Nonempty)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, g i ∈ G) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f) :
    ∃ x : BitString n, #G ≤ 16 * #{c ∈ G | qEval c x ≠ f x} := by
  have hcard : Fintype.card (BitString n) ≤ 2 ^ m :=
    BitString.card (n := n) ▸ Nat.pow_le_pow_right (by norm_num) hnm
  exact exists_card_le_sixteen_mul_eval qEval hm hcard hG hmaj

/-- **Sparse Quantum Antichecker Theorem (`quantum_exists_sparse_antichecker`, Strict `< 2^b` Form)**:
    For any quantum Boolean evaluator `qEval : CircuitCode w → BitString n → Bool`, `0 < m`, `n ≤ m`,
    and any function `f : BooleanFunction n` not expressible as a pointwise `strictMajority m` of
    size-`≤ s` quantum circuits, if `(allCircuitsLe w s).length < 2 ^ b`, there exists a sparse
    **Quantum Antichecker Set** `Y : Finset (BitString n)` with **`#Y ≤ 16 * b`** witnessing both
    `IsAntiChecker (quantumComputableSet qEval s) f Y` and explicit circuit-wise refutation
    `∀ c : CircuitCode w, c.length ≤ s → ∃ x ∈ Y, qEval c x ≠ f x`. -/
theorem quantum_exists_sparse_antichecker {w n s m b : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hm : 0 < m) (hnm : n ≤ m)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f)
    (hb : (PvPCore.allCircuitsLe w s).length < 2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * b ∧
      IsAntiChecker (quantumComputableSet qEval s) f (Y : Set (BitString n)) ∧
      (∀ c : PvPCore.CircuitCode w, c.length ≤ s → ∃ x ∈ Y, qEval c x ≠ f x) := by
  have hcard : Fintype.card (BitString n) ≤ 2 ^ m :=
    BitString.card (n := n) ▸ Nat.pow_le_pow_right (by norm_num) hnm
  have hfin_lt : #(circuitFinsetLe w s) < 2 ^ b :=
    (card_circuitFinsetLe_le_length w s).trans_lt hb
  have hmaj' : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, g i ∈ circuitFinsetLe w s) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f :=
    fun g hg => hmaj g fun i => mem_circuitFinsetLe.mp (hg i)
  obtain ⟨Y, hY_card, hanti⟩ :=
    exists_isAntiChecker_image qEval hm hcard (circuitFinsetLe w s) hmaj' hfin_lt
  refine ⟨Y, hY_card, hanti, fun c hc => ?_⟩
  have hmem : qEval c ∈ quantumComputableSet qEval s :=
    (mem_quantumComputableSet_iff qEval s (qEval c)).mpr ⟨c, hc, rfl⟩
  obtain ⟨x, hxY, hne⟩ := hanti (qEval c) hmem
  exact ⟨x, hxY, hne⟩

/-- Non-strict `(allCircuitsLe w s).length ≤ 2 ^ b` corollary yielding `#Y ≤ 16 * (b + 1)`, and
    explicit polynomial-base `(1 + 3 * w + w^2 + w^3)^s < 2^b` corollary yielding `#Y ≤ 16 * b`. -/
theorem quantum_exists_sparse_antichecker_of_le {w n s m b : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hm : 0 < m) (hnm : n ≤ m)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f)
    (hb : (PvPCore.allCircuitsLe w s).length ≤ 2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * (b + 1) ∧
      IsAntiChecker (quantumComputableSet qEval s) f (Y : Set (BitString n)) ∧
      (∀ c : PvPCore.CircuitCode w, c.length ≤ s → ∃ x ∈ Y, qEval c x ≠ f x) := by
  have hb_succ : (PvPCore.allCircuitsLe w s).length < 2 ^ (b + 1) := by
    have hpos : 0 < 2 ^ b := pow_pos (by norm_num) b
    rw [pow_succ]
    omega
  exact quantum_exists_sparse_antichecker qEval hm hnm hmaj hb_succ

theorem quantum_exists_sparse_antichecker_poly {w n s m b : ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hm : 0 < m) (hnm : n ≤ m)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f)
    (hpoly : (1 + 3 * w + w ^ 2 + w ^ 3) ^ s < 2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * b ∧
      IsAntiChecker (quantumComputableSet qEval s) f (Y : Set (BitString n)) ∧
      (∀ c : PvPCore.CircuitCode w, c.length ≤ s → ∃ x ∈ Y, qEval c x ≠ f x) :=
  quantum_exists_sparse_antichecker qEval hm hnm hmaj
    ((PvPCore.length_allCircuitsLe_bound w s).2.trans_lt hpoly)

/-- **Concrete Instantiation for Bounded-Error `MQCSP`, Clean `CleanMCSP`, & Catalytic `CMCSP`**:
    1. Under `mqcspEval n a` (`w = (n + 1) + a`), `#Y ≤ 16 * b` certifies that NO quantum circuit `c`
       of size `≤ s` computes any function agreeing with `f` on `Y` with Born probability `≥ 2/3`
       (nor cleanly with amplitude `1`).
    2. Under `cmcspEval n a cat` (`w = (n + 1) + a + cat`), `#Y ≤ 16 * b` certifies that NO
       quantum catalytic circuit `c` of size `≤ s` catalytically computes any function agreeing
       with `f` on `Y`. -/
theorem mqcsp_exists_sparse_antichecker {n a s m b : ℕ}
    (hm : 0 < m) (hnm : n ≤ m)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode ((n + 1) + a), (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => PvPCore.mqcspEval n a (g i) x) ≠ f)
    (hpoly : (1 + 3 * ((n + 1) + a) + ((n + 1) + a) ^ 2 + ((n + 1) + a) ^ 3) ^ s < 2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * b ∧
      (∀ (c : PvPCore.CircuitCode ((n + 1) + a)) (g : BooleanFunction n),
        c.length ≤ s → PvPCore.BornComputesBool n a c g → ∃ x ∈ Y, g x ≠ f x) ∧
      (∀ (c : PvPCore.CircuitCode ((n + 1) + a)) (g : BooleanFunction n),
        c.length ≤ s → PvPCore.ComputesBoolClean n a c g → ∃ x ∈ Y, g x ≠ f x) := by
  obtain ⟨Y, hY, _, hrefute⟩ :=
    quantum_exists_sparse_antichecker_poly (PvPCore.mqcspEval n a) hm hnm hmaj hpoly
  refine ⟨Y, hY, fun c g hc hborn => ?_, fun c g hc hclean => ?_⟩
  · obtain ⟨x, hxY, hne⟩ := hrefute c hc
    rw [hborn.eq_mqcspEval] at hne
    exact ⟨x, hxY, hne⟩
  · obtain ⟨x, hxY, hne⟩ := hrefute c hc
    rw [hclean.toBornComputesBool.eq_mqcspEval] at hne
    exact ⟨x, hxY, hne⟩

theorem cmcsp_exists_sparse_antichecker {n a cat s m b : ℕ}
    (hm : 0 < m) (hnm : n ≤ m)
    {f : BooleanFunction n}
    (hmaj : ∀ g : Fin m → PvPCore.CircuitCode ((n + 1) + a + cat), (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => PvPCore.cmcspEval n a cat (g i) x) ≠ f)
    (hpoly :
      (1 + 3 * ((n + 1) + a + cat) + ((n + 1) + a + cat) ^ 2 + ((n + 1) + a + cat) ^ 3) ^ s <
        2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * b ∧
      (∀ (c : PvPCore.CircuitCode ((n + 1) + a + cat)) (g : BooleanFunction n),
        c.length ≤ s → PvPCore.ComputesBoolCatalytic n a cat c g → ∃ x ∈ Y, g x ≠ f x) := by
  obtain ⟨Y, hY, _, hrefute⟩ :=
    quantum_exists_sparse_antichecker_poly (PvPCore.cmcspEval n a cat) hm hnm hmaj hpoly
  refine ⟨Y, hY, fun c g hc hcat => ?_⟩
  obtain ⟨x, hxY, hne⟩ := hrefute c hc
  rw [hcat.eq_cmcspEval] at hne
  exact ⟨x, hxY, hne⟩

/-! ### Section 3: Magnification Bridge from `Cslib.GapMCSP.noSet` & Majority-Hypothesis Sharpness -/

/-- **Unconditional `GapMCSP.noSet` → Sparse Quantum Antichecker Bridge**:
    Whenever size-`≤ s` quantum circuits under `qEval` admit De Morgan circuit simulations of
    size `≤ S` (`∀ c, c.length ≤ s → qEval c ∈ computableFunctions n S`), any truth table in
    `Cslib.GapMCSP.noSet s₂` with `s₂ n ≥ m * S + complexity(strictMajority m)` automatically
    satisfies `hmaj` (zero majority hypothesis needed) and possesses a `#Y ≤ 16 * b` quantum
    antichecker set `Y` against `quantumComputableSet qEval s`. -/
theorem gapMCSP_noSet_forces_quantum_antichecker {w n s S m b : ℕ} {s₂ : ℕ → ℕ}
    (qEval : PvPCore.CircuitCode w → BitString n → Bool)
    (hm : 0 < m) (hnm : n ≤ m)
    (hsim : ∀ c : PvPCore.CircuitCode w, c.length ≤ s → qEval c ∈ computableFunctions n S)
    {f : BooleanFunction n}
    (hno : List.ofFn (MCSP.truthTable n f) ∈ GapMCSP.noSet s₂)
    (hgap : m * S + complexity interpretation (single (strictMajority m)) ≤ s₂ n)
    (hb : (PvPCore.allCircuitsLe w s).length < 2 ^ b) :
    ∃ Y : Finset (BitString n),
      #Y ≤ 16 * b ∧
      IsAntiChecker (quantumComputableSet qEval s) f (Y : Set (BitString n)) ∧
      (∀ c : PvPCore.CircuitCode w, c.length ≤ s → ∃ x ∈ Y, qEval c x ≠ f x) := by
  rw [GapMCSP.ofFn_mem_noSet_iff, Equiv.symm_apply_apply] at hno
  have hf_hard : m * S + complexity interpretation (single (strictMajority m)) <
      complexity interpretation (single f) := lt_of_le_of_lt hgap hno
  have hmaj : ∀ g : Fin m → PvPCore.CircuitCode w, (∀ i, (g i).length ≤ s) →
      (fun x => strictMajority m fun i => qEval (g i) x) ≠ f :=
    fun g hg => strictMajority_ne_of_lt_complexity hf_hard (fun i => qEval (g i))
      (fun i => hsim (g i) (hg i))
  exact quantum_exists_sparse_antichecker qEval hm hnm hmaj hb

/-- Point-indicator Boolean function `δ_y (x) = decide (x = y)` on `BitString n`. -/
def pointIndicator {n : ℕ} (y : BitString n) : BooleanFunction n :=
  fun x => decide (x = y)

/-- The `Finset` of all `2 ^ n` point-indicator Boolean functions on `BitString n`. -/
def pointIndicatorFinset (n : ℕ) : Finset (BooleanFunction n) :=
  (Finset.univ : Finset (BitString n)).image pointIndicator

/-- **Sharpness of the OPS19 Majority-Non-Closure Hypothesis (`point_indicators_require_full_antichecker`)**:
    Without `hmaj` (requiring only `∀ g ∈ F, g ≠ f`), sparse `16 * b` anticheckers DO NOT EXIST in
    general: the family `pointIndicatorFinset n` has `#F = 2 ^ n < 2 ^ (n + 1)` (`b = n + 1`) and
    never contains `const false`, yet every triple of distinct indicators has `strictMajority 3`
    equal to `const false`, and **every** antichecker `Y` for `const false` against `F` must have
    `Y = Finset.univ` (`#Y = 2 ^ n`, exponentially larger than `16 * (n + 1)`). -/
theorem point_indicators_require_full_antichecker (n : ℕ) :
    #(pointIndicatorFinset n) = 2 ^ n ∧
    #(pointIndicatorFinset n) < 2 ^ (n + 1) ∧
    (∀ g ∈ pointIndicatorFinset n, g ≠ (fun _ => false)) ∧
    (∀ y : Fin 3 → BitString n, Function.Injective y →
      (fun x => strictMajority 3 fun i => pointIndicator (y i) x) = (fun _ => false)) ∧
    (∀ Y : Finset (BitString n),
      IsAntiChecker (pointIndicatorFinset n : Set (BooleanFunction n)) (fun _ => false)
        (Y : Set (BitString n)) →
      Y = Finset.univ ∧ #Y = 2 ^ n) := by
  have hinj : Function.Injective (pointIndicator (n := n)) := by
    intro y1 y2 h
    have hy := congrFun h y1
    simpa [pointIndicator] using hy.symm
  have hcard : #(pointIndicatorFinset n) = 2 ^ n := by
    rw [pointIndicatorFinset, card_image_of_injective _ hinj, card_univ, BitString.card]
  refine ⟨hcard, ?_, ?_, ?_, ?_⟩
  · rw [hcard, pow_succ]
    have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
    omega
  · intro g hg heq
    obtain ⟨y, _, rfl⟩ := mem_image.mp hg
    have hy := congrFun heq y
    simp [pointIndicator] at hy
  · intro y hy_inj
    funext x
    change threshold 3 (3 / 2 + 1) (fun i => decide (x = y i)) = false
    rw [Bool.eq_false_iff, ne_eq, threshold_eq_true_iff]
    have hle1 : BitString.weight (fun i : Fin 3 => decide (x = y i)) ≤ 1 := by
      rw [BitString.weight, card_le_one_iff]
      intro i j hi hj
      simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hi hj
      exact hy_inj (hi.symm.trans hj)
    omega
  · intro Y hanti
    have hY_univ : Y = Finset.univ := by
      ext y
      simp only [mem_univ, iff_true]
      have hmem : pointIndicator y ∈ (pointIndicatorFinset n : Set (BooleanFunction n)) := by
        rw [Finset.mem_coe, pointIndicatorFinset]
        exact mem_image_of_mem _ (mem_univ y)
      obtain ⟨x, hxY, hne⟩ := hanti (pointIndicator y) hmem
      simp only [pointIndicator, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hne
      rwa [← hne]
    exact ⟨hY_univ, by rw [hY_univ, card_univ, BitString.card]⟩

end PvPBridge
