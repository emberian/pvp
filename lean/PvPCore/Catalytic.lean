/-
  PvPCore/Catalytic.lean
  DQC1 tracial collapse of classical reversible permutations on `Fin S × Fin C`
  vs. fractional quantum catalysis over `Dyadic`.
-/

import PvPCore.Dyadic
import PvPCore.FinGoI

namespace PvPCore

/-! ### Part 1: Finite Permutations and Permutation Matrices -/

/-- A bijection on `Fin N`. -/
structure Perm (N : Nat) where
  toFun : Fin N → Fin N
  invFun : Fin N → Fin N
  left_inv : ∀ x : Fin N, invFun (toFun x) = x
  right_inv : ∀ y : Fin N, toFun (invFun y) = y

namespace Perm

def id (N : Nat) : Perm N where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def symm {N : Nat} (P : Perm N) : Perm N where
  toFun := P.invFun
  invFun := P.toFun
  left_inv := P.right_inv
  right_inv := P.left_inv

def comp {N : Nat} (P Q : Perm N) : Perm N where
  toFun := fun x => P.toFun (Q.toFun x)
  invFun := fun y => Q.invFun (P.invFun y)
  left_inv := fun x => by rw [P.left_inv, Q.left_inv]
  right_inv := fun y => by rw [Q.right_inv, P.right_inv]

theorem injective {N : Nat} (P : Perm N) {x y : Fin N} (h : P.toFun x = P.toFun y) : x = y := by
  have := congrArg P.invFun h
  rwa [P.left_inv, P.left_inv] at this

theorem toFun_eq_iff {N : Nat} (P : Perm N) (x y : Fin N) :
    P.toFun x = y ↔ x = P.invFun y := by
  constructor
  · intro h; subst h; exact (P.left_inv x).symm
  · intro h; subst h; exact P.right_inv y

end Perm

/-- Permutation matrix over `Nat`: `(M_P)_{y, x} = 1` iff `P(x) = y`. -/
def permMatNat {N : Nat} (P : Perm N) : Mat N N Nat :=
  fun y x => if P.toFun x = y then 1 else 0

/-- Permutation matrix over `Dyadic`: exact `matOfNat (permMatNat P)`. -/
def permMat {N : Nat} (P : Perm N) : Mat N N Dyadic :=
  matOfNat (permMatNat P)

theorem permMatNat_isSubPerm {N : Nat} (P : Perm N) : IsSubPerm (permMatNat P) := by
  rw [isSubPerm_iff_partialInj]
  refine ⟨fun x => some (P.toFun x), ?_, ?_⟩
  · intro x1 x2 y h1 h2
    exact P.injective (Option.some.inj (h1.trans h2.symm))
  · intro y x
    simp [permMatNat]

theorem transpose_permMatNat {N : Nat} (P : Perm N) :
    transpose (permMatNat P) = permMatNat P.symm := by
  funext x y
  simp only [transpose, permMatNat, Perm.symm]
  by_cases h : P.toFun x = y
  · have h' : P.invFun y = x := ((P.toFun_eq_iff x y).mp h).symm
    simp [h, h']
  · have h' : P.invFun y ≠ x := fun heq => h ((P.toFun_eq_iff x y).mpr heq.symm)
    simp [h, h']

theorem permMatNat_comp {N : Nat} (P Q : Perm N) :
    matMul (permMatNat P) (permMatNat Q) = permMatNat (Perm.comp P Q) := by
  funext y x
  simp only [matMul, permMatNat, Perm.comp]
  have h : (fun l : Fin N => (if P.toFun l = y then 1 else 0) * (if Q.toFun x = l then 1 else 0)) =
      (fun l : Fin N => if l = Q.toFun x then (if P.toFun (Q.toFun x) = y then 1 else 0) else 0) := by
    funext l
    by_cases hl : l = Q.toFun x
    · subst hl; simp
    · have hl' : Q.toFun x ≠ l := fun h => hl h.symm
      simp [hl, hl']
  rw [h]
  exact finSum_nat_single (Q.toFun x) _

theorem permMatNat_orthogonal {N : Nat} (P : Perm N) :
    matMul (transpose (permMatNat P)) (permMatNat P) = matId N := by
  rw [transpose_permMatNat, permMatNat_comp]
  funext x y
  simp only [permMatNat, Perm.comp, Perm.symm, P.left_inv, matId]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun heq => h heq.symm
    simp [h, h']

/-- Exact orthogonality of every permutation matrix over `Dyadic`. -/
theorem permMat_orthogonal {N : Nat} (P : Perm N) :
    matMul (transpose (permMat P)) (permMat P) = matId N := by
  have ht : transpose (permMat P) = matOfNat (transpose (permMatNat P)) := rfl
  rw [ht, permMat, matOfNat_mul, permMatNat_orthogonal, matOfNat_id]

theorem permMat_comp {N : Nat} (P Q : Perm N) :
    matMul (permMat P) (permMat Q) = permMat (Perm.comp P Q) := by
  unfold permMat
  rw [matOfNat_mul, permMatNat_comp]

/-! ### Part 2: Product Register `(clean : Fin S) × (cat : Fin C)` -/

/-- A reversible classical permutation acting on `(clean : Fin S) × (cat : Fin C)`. -/
structure PermProd (S C : Nat) where
  toFun : Fin S × Fin C → Fin S × Fin C
  invFun : Fin S × Fin C → Fin S × Fin C
  left_inv : ∀ p, invFun (toFun p) = p
  right_inv : ∀ q, toFun (invFun q) = q

theorem PermProd.injective {S C : Nat} (P : PermProd S C) {p q : Fin S × Fin C}
    (h : P.toFun p = P.toFun q) : p = q := by
  have := congrArg P.invFun h
  rwa [P.left_inv, P.left_inv] at this

/-- MSB-clean / LSB-catalytic encoding `Fin S × Fin C → Fin (S * C)`. -/
def encodePair {S C : Nat} (p : Fin S × Fin C) : Fin (S * C) :=
  ⟨p.1.val * C + p.2.val, by
    have h1 : p.1.val + 1 ≤ S := p.1.isLt
    have h2 : p.2.val < C := p.2.isLt
    have hmul : (p.1.val + 1) * C ≤ S * C := Nat.mul_le_mul_right C h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Decoding `Fin (S * C) → Fin S × Fin C` for `C > 0`. -/
def decodePair {S C : Nat} (hC : 0 < C) (idx : Fin (S * C)) : Fin S × Fin C :=
  (⟨idx.val / C, (Nat.div_lt_iff_lt_mul hC).mpr idx.isLt⟩,
   ⟨idx.val % C, Nat.mod_lt idx.val hC⟩)

theorem decodePair_encodePair {S C : Nat} (hC : 0 < C) (p : Fin S × Fin C) :
    decodePair hC (encodePair p) = p := by
  rcases p with ⟨⟨b, hb⟩, ⟨t, ht⟩⟩
  unfold decodePair encodePair
  ext
  · dsimp only
    rw [Nat.mul_comm b C, Nat.mul_add_div hC, Nat.div_eq_of_lt ht, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm b C, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem encodePair_decodePair {S C : Nat} (hC : 0 < C) (idx : Fin (S * C)) :
    encodePair (decodePair hC idx) = idx := by
  unfold encodePair decodePair
  ext
  dsimp only
  rw [Nat.mul_comm (idx.val / C) C]
  exact Nat.div_add_mod idx.val C

theorem encodePair_injective {S C : Nat} (hC : 0 < C) {p q : Fin S × Fin C}
    (h : encodePair p = encodePair q) : p = q := by
  have := congrArg (decodePair hC) h
  rwa [decodePair_encodePair hC, decodePair_encodePair hC] at this

/-- Convert `PermProd S C` to a linear `Perm (S * C)` via `encodePair`/`decodePair`. -/
def PermProd.toPerm {S C : Nat} (hC : 0 < C) (P : PermProd S C) : Perm (S * C) where
  toFun := fun idx => encodePair (P.toFun (decodePair hC idx))
  invFun := fun idx => encodePair (P.invFun (decodePair hC idx))
  left_inv := fun idx => by
    rw [decodePair_encodePair hC, P.left_inv, encodePair_decodePair hC]
  right_inv := fun idx => by
    rw [decodePair_encodePair hC, P.right_inv, encodePair_decodePair hC]

/-- Exact `(S * C) × (S * C)` `Dyadic` permutation matrix of `P : PermProd S C`. -/
def permMatProd {S C : Nat} (hC : 0 < C) (P : PermProd S C) : Mat (S * C) (S * C) Dyadic :=
  permMat (P.toPerm hC)

theorem permMatProd_orthogonal {S C : Nat} (hC : 0 < C) (P : PermProd S C) :
    matMul (transpose (permMatProd hC P)) (permMatProd hC P) = matId (S * C) :=
  permMat_orthogonal (P.toPerm hC)

/-! ### Part 3: Exact DQC1 Trace & Combinatorial Event Collapse -/

/-- Exact unnormalized DQC1 acceptance trace for any `(2 * C) × (2 * C)` `Dyadic` matrix `U`
    acting on `|0><0| ⊗ I_C` (1 clean qubit, `C` catalytic states):
    `sum_{tau : Fin C} sum_{y : Fin C} U[enc(1, y), enc(0, tau)]^2`. -/
def dqc1AcceptRaw (C : Nat) (U : Mat (2 * C) (2 * C) Dyadic) : Dyadic :=
  finSum (fun tau : Fin C =>
    finSum (fun y : Fin C =>
      let e := U (encodePair (1, y)) (encodePair (0, tau))
      e * e))

/-- Exact unnormalized DQC1 zero-outcome trace on `|0><0| ⊗ I_C`:
    `sum_{tau : Fin C} sum_{y : Fin C} U[enc(0, y), enc(0, tau)]^2`. -/
def dqc1ZeroRaw (C : Nat) (U : Mat (2 * C) (2 * C) Dyadic) : Dyadic :=
  finSum (fun tau : Fin C =>
    finSum (fun y : Fin C =>
      let e := U (encodePair (0, y)) (encodePair (0, tau))
      e * e))

/-- Exact unnormalized DQC1 `Z_0`-expectation trace `Tr((Z_0 ⊗ I_C) U (|0><0| ⊗ I_C) U^T)`. -/
def dqc1ZTraceRaw (C : Nat) (U : Mat (2 * C) (2 * C) Dyadic) : Dyadic :=
  Dyadic.sub (dqc1ZeroRaw C U) (dqc1AcceptRaw C U)

/-- Normalized DQC1 acceptance probability for `c` catalytic qubits (`C = 2^c`). -/
def dqc1NormAccept (c : Nat) (U : Mat (2 * 2 ^ c) (2 * 2 ^ c) Dyadic) : Dyadic :=
  Dyadic.mul (dqc1AcceptRaw (2 ^ c) U) ⟨1, 0, c⟩

/-- Normalized DQC1 `Z_0`-expectation for `c` catalytic qubits (`C = 2^c`). -/
def dqc1NormZTrace (c : Nat) (U : Mat (2 * 2 ^ c) (2 * 2 ^ c) Dyadic) : Dyadic :=
  Dyadic.mul (dqc1ZTraceRaw (2 ^ c) U) ⟨1, 0, c⟩

/-- Exact classical acceptance count `sum_{tau : Fin C} (if (P (0, tau)).1.val == 1 then 1 else 0)`. -/
def dqc1AcceptCount {C : Nat} (P : PermProd 2 C) : Nat :=
  finSum (fun tau : Fin C => if (P.toFun (0, tau)).1.val == 1 then 1 else 0)

/-- Cardinality of the classical event `{tau : Fin C | (P (0, tau)).1 = 1}` via `List.finRange`. -/
def dqc1EventCard {C : Nat} (P : PermProd 2 C) : Nat :=
  (List.finRange C).countP (fun tau => (P.toFun (0, tau)).1.val == 1)

private theorem finSum_nat_ones (n : Nat) : finSum (fun _ : Fin n => (1 : Nat)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

/-- General bridge: `finSum` of a `{0, 1}` Boolean indicator equals `List.countP` on `List.finRange`. -/
theorem finSum_indicator_eq_countP {n : Nat} (p : Fin n → Bool) :
    finSum (fun i : Fin n => if p i then 1 else 0) = (List.finRange n).countP p := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
      simp only [finSum, Function.comp_def]
      rw [ih (fun i : Fin n => p i.castSucc)]
      cases p (Fin.last n) <;> simp

/-- Exact equality between the DQC1 acceptance sum and the cardinality of the classical event
    `{tau : Fin C | (P (0, tau)).1 = 1}`. -/
theorem dqc1AcceptCount_eq_eventCard {C : Nat} (P : PermProd 2 C) :
    dqc1AcceptCount P = dqc1EventCard P :=
  finSum_indicator_eq_countP (fun tau : Fin C => (P.toFun (0, tau)).1.val == 1)

/-- The classical acceptance count is always bounded in `0 .. C`. -/
theorem dqc1AcceptCount_le {C : Nat} (P : PermProd 2 C) : dqc1AcceptCount P ≤ C := by
  calc dqc1AcceptCount P
      ≤ finSum (fun _ : Fin C => (1 : Nat)) := by
          apply finSum_nat_le
          intro tau
          split <;> omega
    _ = C := finSum_nat_ones C

/-- Helper: for any `b : Fin 2`, the inner Born-probability fiber sum over `y : Fin C` of a
    permutation matrix `permMatProd hC P` collapses to `1` iff `(P (0, tau)).1 == b`, else `0`. -/
private theorem permMatProd_fiber_sum {C : Nat} (hC : 0 < C) (P : PermProd 2 C)
    (b : Fin 2) (tau : Fin C) :
    finSum (fun y : Fin C =>
      let e := permMatProd hC P (encodePair (b, y)) (encodePair (0, tau))
      e * e) =
    Dyadic.ofNat (if (P.toFun (0, tau)).1.val == b.val then 1 else 0) := by
  have hentry : ∀ y : Fin C,
      let e := permMatProd hC P (encodePair (b, y)) (encodePair (0, tau))
      e * e = Dyadic.ofNat (if P.toFun (0, tau) = (b, y) then 1 else 0) := by
    intro y
    simp only [permMatProd, permMat, matOfNat, permMatNat, PermProd.toPerm, decodePair_encodePair hC]
    have hiff : encodePair (P.toFun (0, tau)) = encodePair (b, y) ↔ P.toFun (0, tau) = (b, y) :=
      ⟨encodePair_injective hC, congrArg encodePair⟩
    by_cases h : P.toFun (0, tau) = (b, y)
    · simp only [h, ↓reduceIte]; rfl
    · have he : encodePair (P.toFun (0, tau)) ≠ encodePair (b, y) := fun hx => h (hiff.mp hx)
      simp only [h, he, ↓reduceIte]; rfl
  have hfun : (fun y : Fin C =>
      let e := permMatProd hC P (encodePair (b, y)) (encodePair (0, tau))
      e * e) =
      (fun y : Fin C => Dyadic.ofNat (if P.toFun (0, tau) = (b, y) then 1 else 0)) :=
    funext hentry
  rw [hfun, finSum_dyadic_ofNat]
  congr 1
  rcases hP : P.toFun (0, tau) with ⟨b', y'⟩
  by_cases hb : b' = b
  · subst hb
    have hcond : (fun y : Fin C => if (b', y') = (b', y) then 1 else 0) =
        (fun y : Fin C => if y = y' then 1 else 0) := by
      funext y
      by_cases hy : y = y'
      · subst hy; simp
      · have hy' : y' ≠ y := fun heq => hy heq.symm
        simp [hy, hy']
    rw [hcond, finSum_nat_single y' 1]
    match b' with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · have hzero : (fun y : Fin C => if (b', y') = (b, y) then 1 else 0) = (fun _ => 0) := by
      funext y
      simp [hb]
    rw [hzero, finSum_nat_zero]
    match b', b, hb with
    | ⟨0, _⟩, ⟨0, _⟩, h => exact absurd rfl h
    | ⟨1, _⟩, ⟨1, _⟩, h => exact absurd rfl h
    | ⟨0, _⟩, ⟨1, _⟩, _ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, _ => rfl

/-- Main Theorem 1 (DQC1 Tracial Collapse of Classical Permutations):
    for any classical reversible permutation `P` on `Fin 2 × Fin C` (`C > 0`), the exact
    matrix-level quadratic Born trace `dqc1AcceptRaw C (permMatProd hC P)` collapses identically
    to the integer event cardinality `dqc1EventCard P` in `0 .. C` (zero cross-fiber interference). -/
theorem dqc1AcceptRaw_permMatProd_eq_card {C : Nat} (hC : 0 < C) (P : PermProd 2 C) :
    dqc1AcceptRaw C (permMatProd hC P) = Dyadic.ofNat (dqc1EventCard P) := by
  unfold dqc1AcceptRaw
  have hfun : (fun tau : Fin C =>
      finSum (fun y : Fin C =>
        let e := permMatProd hC P (encodePair (1, y)) (encodePair (0, tau))
        e * e)) =
      (fun tau : Fin C => Dyadic.ofNat (if (P.toFun (0, tau)).1.val == 1 then 1 else 0)) := by
    funext tau
    exact permMatProd_fiber_sum hC P 1 tau
  rw [hfun, finSum_dyadic_ofNat]
  exact congrArg Dyadic.ofNat (dqc1AcceptCount_eq_eventCard P)

/-- Exact zero-outcome count complements acceptance count to `C`. -/
theorem dqc1ZeroRaw_permMatProd_eq {C : Nat} (hC : 0 < C) (P : PermProd 2 C) :
    dqc1ZeroRaw C (permMatProd hC P) = Dyadic.ofNat (C - dqc1AcceptCount P) := by
  unfold dqc1ZeroRaw
  have hfun : (fun tau : Fin C =>
      finSum (fun y : Fin C =>
        let e := permMatProd hC P (encodePair (0, y)) (encodePair (0, tau))
        e * e)) =
      (fun tau : Fin C => Dyadic.ofNat (if (P.toFun (0, tau)).1.val == 0 then 1 else 0)) := by
    funext tau
    exact permMatProd_fiber_sum hC P 0 tau
  rw [hfun, finSum_dyadic_ofNat]
  congr 1
  have hsum : finSum (fun tau : Fin C => if (P.toFun (0, tau)).1.val == 0 then 1 else 0) +
      dqc1AcceptCount P = C := by
    unfold dqc1AcceptCount
    rw [← finSum_nat_add]
    have hall1 : (fun tau : Fin C =>
        (if (P.toFun (0, tau)).1.val == 0 then 1 else 0) +
        (if (P.toFun (0, tau)).1.val == 1 then 1 else 0)) = (fun _ => 1) := by
      funext tau
      match (P.toFun (0, tau)).1 with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rw [hall1]
    exact finSum_nat_ones C
  omega

/-- Exact unnormalized DQC1 `Z_0`-trace for any classical permutation on `Fin 2 × Fin C`:
    `dqc1ZTraceRaw C (permMatProd hC P) = Dyadic.ofInt (C - 2 * dqc1AcceptCount P)`. -/
theorem dqc1ZTraceRaw_permMatProd_eq {C : Nat} (hC : 0 < C) (P : PermProd 2 C) :
    dqc1ZTraceRaw C (permMatProd hC P) =
      Dyadic.ofInt ((C : Int) - 2 * (dqc1AcceptCount P : Int)) := by
  unfold dqc1ZTraceRaw
  rw [dqc1ZeroRaw_permMatProd_eq hC P, dqc1AcceptRaw_permMatProd_eq_card hC P,
      ← dqc1AcceptCount_eq_eventCard P]
  change Dyadic.sub (Dyadic.ofInt ((C - dqc1AcceptCount P : Nat) : Int))
                    (Dyadic.ofInt ((dqc1AcceptCount P : Nat) : Int)) = _
  rw [Dyadic.ofInt_sub]
  have hle := dqc1AcceptCount_le P
  congr 1
  rw [Int.ofNat_sub hle]
  poly_ring_r

/-! ### Part 4: Strict Catalysis Collapse (`0` or `1` Exact Normalized Trace) -/

/-- A classical permutation `P : PermProd 2 C` is strictly catalytic with output `f : Fin 2`
    if it restores the catalyst untouched on all inputs and writes `f` on clean input `0`. -/
def IsStrictlyCatalytic {C : Nat} (P : PermProd 2 C) (f : Fin 2) : Prop :=
  (∀ (b : Fin 2) (tau : Fin C), (P.toFun (b, tau)).2 = tau) ∧
  (∀ tau : Fin C, (P.toFun (0, tau)).1 = f)

/-- Fiber-wise rigidity: a strictly catalytic classical permutation on `Fin 2 × Fin C`
    is completely determined by `f : Fin 2` (either `id` for `f = 0` or `X ⊗ I_C` for `f = 1`). -/
theorem strictlyCatalytic_rigid {C : Nat} (P : PermProd 2 C) (f : Fin 2)
    (hcat : IsStrictlyCatalytic P f) (b : Fin 2) (tau : Fin C) :
    P.toFun (b, tau) = (if b = 0 then f else (if f = 0 then 1 else 0), tau) := by
  rcases hcat with ⟨hrest, hout⟩
  have h2 := hrest b tau
  rcases hP : P.toFun (b, tau) with ⟨b', t'⟩
  simp only [hP] at h2
  rw [h2] at hP ⊢
  congr 1
  by_cases hb : b = 0
  · subst hb
    have h0 := hout tau
    rw [hP] at h0
    simpa using h0
  · have hb1 : b = 1 := by ext; omega
    subst hb1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    have hne : b' ≠ f := by
      intro heq
      have hP0 : P.toFun (0, tau) = (f, tau) := Prod.ext (hout tau) (hrest 0 tau)
      have hEq : P.toFun (1, tau) = P.toFun (0, tau) := by rw [hP, hP0, heq]
      have hcontra := P.injective hEq
      exact h10 (congrArg Prod.fst hcontra)
    by_cases hf : f = 0
    · subst hf
      simp only [↓reduceIte]
      ext; omega
    · simp only [hf, ↓reduceIte]
      have hf1 : f = 1 := by ext; omega
      subst hf1
      ext; omega

/-- Helper: `Dyadic.ofNat (2^c) * ⟨1, 0, c⟩ ≈ Dyadic.one`. -/
private theorem dyadic_pow2_mul_invPow2 (c : Nat) :
    Dyadic.mul (Dyadic.ofNat (2 ^ c)) ⟨1, 0, c⟩ ≈ Dyadic.one := by
  constructor <;> simp [Dyadic.mul, Dyadic.ofNat, Dyadic.one, Dyadic.pow2Int]

private theorem dyadic_neg_pow2_mul_invPow2 (c : Nat) :
    Dyadic.mul (Dyadic.ofInt (-(2 ^ c : Nat))) ⟨1, 0, c⟩ ≈ Dyadic.ofInt (-1) := by
  constructor <;> simp [Dyadic.mul, Dyadic.ofInt, Dyadic.pow2Int]

/-- Main Theorem 2 (Exact Binary DQC1 Normalized Trace for Strictly Catalytic Classical Permutations):
    for any strictly catalytic classical permutation `P` on `1` clean + `c` catalytic qubits (`C = 2^c`)
    with clean output `f : Fin 2`:
    - `dqc1NormAccept c (permMatProd _ P) ≈ Dyadic.ofNat f.val` (exact `0` or `1`), and
    - `dqc1NormZTrace c (permMatProd _ P) ≈ if f = 0 then 1 else -1`. -/
theorem strictlyCatalytic_dqc1_exact (c : Nat) (P : PermProd 2 (2 ^ c)) (f : Fin 2)
    (hcat : IsStrictlyCatalytic P f) :
    (dqc1NormAccept c (permMatProd (Nat.two_pow_pos c) P) ≈ Dyadic.ofNat f.val) ∧
    (dqc1NormZTrace c (permMatProd (Nat.two_pow_pos c) P) ≈
      if f = 0 then Dyadic.one else Dyadic.ofInt (-1)) := by
  have hC : 0 < 2 ^ c := Nat.two_pow_pos c
  have hcount : dqc1AcceptCount P = if f = 0 then 0 else 2 ^ c := by
    unfold dqc1AcceptCount
    have hcongr : (fun tau : Fin (2 ^ c) => if (P.toFun (0, tau)).1.val == 1 then 1 else 0) =
        (fun _ => if f = 0 then 0 else 1) := by
      funext tau
      rw [hcat.2 tau]
      by_cases hf : f = 0
      · subst hf; rfl
      · have hf1 : f = 1 := by ext; omega
        subst hf1; rfl
    rw [hcongr]
    by_cases hf : f = 0
    · subst hf; simpa using finSum_nat_zero (n := 2 ^ c)
    · simpa [hf] using finSum_nat_ones (2 ^ c)
  unfold dqc1NormAccept dqc1NormZTrace
  rw [dqc1AcceptRaw_permMatProd_eq_card hC P, ← dqc1AcceptCount_eq_eventCard P,
      dqc1ZTraceRaw_permMatProd_eq hC P, hcount]
  by_cases hf : f = 0
  · subst hf
    simp only [↓reduceIte]
    constructor
    · exact Dyadic.zero_mul _
    · have hsub : ((2 ^ c : Nat) : Int) - 2 * ((0 : Nat) : Int) = ((2 ^ c : Nat) : Int) :=
        Int.sub_zero _
      rw [hsub]
      exact dyadic_pow2_mul_invPow2 c
  · have hf1 : f = 1 := by ext; omega
    subst hf1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    constructor
    · exact dyadic_pow2_mul_invPow2 c
    · have hsub : ((2 ^ c : Nat) : Int) - 2 * ((2 ^ c : Nat) : Int) = -((2 ^ c : Nat) : Int) := by
        poly_ring_r
      rw [hsub]
      exact dyadic_neg_pow2_mul_invPow2 c

/-! ### Part 5: Quantum Catalysis Contrast Witness (`ctrlH4`) -/

/-- Orthogonal controlled-Hadamard on 1 clean + 1 catalytic qubit (`C = 2`, `4 × 4` over `Dyadic`):
    when catalyst `tau = 0`, applies `I_2` to clean; when `tau = 1`, applies `H` to clean.
    (Basis ordering: `0 = |0,0>`, `1 = |0,1>`, `2 = |1,0>`, `3 = |1,1>`.) -/
def ctrlH4 : Mat (2 * 2 ^ 1) (2 * 2 ^ 1) Dyadic := fun i j =>
  match i.val, j.val with
  | 0, 0 => Dyadic.one
  | 2, 2 => Dyadic.one
  | 1, 1 => Dyadic.invSqrt2
  | 1, 3 => Dyadic.invSqrt2
  | 3, 1 => Dyadic.invSqrt2
  | 3, 3 => Dyadic.neg Dyadic.invSqrt2
  | _, _ => Dyadic.zero

theorem ctrlH4_orthogonal :
    MatEquiv (matMul (transpose ctrlH4) ctrlH4) (matId 4) := by
  decide

/-- Quantum DQC1 witness: `ctrlH4` achieves fractional unnormalized acceptance `1/2`
    (normalized acceptance `1/4`, normalized `Z_0`-trace `1/2`). -/
theorem ctrlH4_dqc1_witness :
    (dqc1AcceptRaw 2 ctrlH4 ≈ Dyadic.half) ∧
    (dqc1NormAccept 1 ctrlH4 ≈ ⟨1, 0, 2⟩) ∧
    (dqc1NormZTrace 1 ctrlH4 ≈ Dyadic.half) := by
  decide

/-- Fractional-amplitude witness at `C = 2` (one clean + one catalytic qubit): every classical
    reversible permutation `P : PermProd 2 2` has an integer unnormalized DQC1 count in
    `{0, 1, 2}`, so none equals the value `1/2` attained by the orthogonal operator `ctrlH4`.
    This separates unnormalized counts only: the normalized acceptance `1/4` of `ctrlH4` is also
    attained classically, and `ctrlH4` is not catalytic (its clean output depends on the
    catalyst state), so this is not a catalytic separation. -/
theorem no_classical_perm_matches_ctrlH4 :
    ¬ ∃ P : PermProd 2 2,
        dqc1AcceptRaw 2 (permMatProd (by omega) P) ≈ Dyadic.half := by
  rintro ⟨P, hP⟩
  rw [dqc1AcceptRaw_permMatProd_eq_card (by omega) P] at hP
  exact Dyadic.equiv_ofNat_half_false (dqc1EventCard P) hP

end PvPCore
