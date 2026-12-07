/-
  PvPCore/Syntax.lean
  Multi-qubit circuit syntax (`QReg`, `GateCode`, `CircuitCode`) over `{H, X, Z, CNOT, Toffoli}`,
  exact orthogonal `DyadicQ` matrix semantics, clean vs. catalytic subroutine contracts
  (`RealizesClean`, `RealizesCatalytic`), Fortnow–Rogers `AWPP` integer path-gap duality,
  the `Z[√2] ↪ Mat_{2M}(Z)` block embedding (`zsqrt2Block`), general Laplace cofactor/adjugate
  inversion, and the Cramer bi-diagonal reduction from `PromiseBQL` circuits to `Int` determinants.
-/

import PvPCore.PositivMonotone

namespace PvPCore

open CommRingOps

/-! ### Section 1: Ordered Wire Registers (`QReg k n`) and Computational Basis Bijection -/

/-- Ordered `k`-qubit register inside an `n`-qubit system (`Fin k ↪ Fin n`). -/
structure QReg (k n : Nat) where
  wires : Fin k → Fin n
  inj : ∀ i j : Fin k, wires i = wires j → i = j

namespace QReg
def whole (n : Nat) : QReg n n := ⟨fun i => i, fun _ _ h => h⟩
def comp {j k n : Nat} (r1 : QReg k n) (r2 : QReg j k) : QReg j n :=
  ⟨fun i => r1.wires (r2.wires i), fun _ _ h => r2.inj _ _ (r1.inj _ _ h)⟩
def Disjoint {k1 k2 n : Nat} (r1 : QReg k1 n) (r2 : QReg k2 n) : Prop :=
  ∀ (i : Fin k1) (j : Fin k2), r1.wires i ≠ r2.wires j
theorem Disjoint.symm {k1 k2 n : Nat} {r1 : QReg k1 n} {r2 : QReg k2 n}
    (h : Disjoint r1 r2) : Disjoint r2 r1 := fun j i heq => h i j heq.symm
@[simp] theorem whole_comp {k n : Nat} (r : QReg k n) : (whole n).comp r = r := rfl
@[simp] theorem comp_whole {k n : Nat} (r : QReg k n) : r.comp (whole k) = r := rfl
theorem comp_assoc {i j k n : Nat} (r1 : QReg k n) (r2 : QReg j k) (r3 : QReg i j) :
    (r1.comp r2).comp r3 = r1.comp (r2.comp r3) := rfl
end QReg

private theorem sub_pow2_lt_of_lt {n m : Nat} (hm : m < 2 ^ (n + 1)) : m - 2 ^ n < 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_two] at hm; omega
private theorem add_pow2_lt_succ {n m : Nat} (hm : m < 2 ^ n) : 2 ^ n + m < 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]; omega
private theorem lt_pow2_succ_of_lt {n m : Nat} (hm : m < 2 ^ n) : m < 2 ^ (n + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Big-endian (wire `0` = MSB) binary decoding `Fin (2^n) → (Fin n → Bool)`. -/
def basisBits : {n : Nat} → Fin (2 ^ n) → (Fin n → Bool)
  | 0, _ => fun i => i.elim0
  | n + 1, idx =>
      if h : idx.val < 2 ^ n then Fin.cases false (basisBits ⟨idx.val, h⟩)
      else Fin.cases true (basisBits ⟨idx.val - 2 ^ n, sub_pow2_lt_of_lt idx.isLt⟩)

private theorem basisBits_succ_lt {n : Nat} (idx : Fin (2 ^ (n + 1))) (hlt : idx.val < 2 ^ n) :
    basisBits idx = Fin.cases false (basisBits ⟨idx.val, hlt⟩) := by
  conv => lhs; unfold basisBits
  split; · rfl
  rename_i hn; exact absurd hlt hn
private theorem basisBits_succ_ge {n : Nat} (idx : Fin (2 ^ (n + 1))) (hnlt : ¬ idx.val < 2 ^ n) :
    basisBits idx = Fin.cases true (basisBits ⟨idx.val - 2 ^ n, sub_pow2_lt_of_lt idx.isLt⟩) := by
  conv => lhs; unfold basisBits
  split
  · rename_i hl; exact absurd hl hnlt
  · rfl

/-- Big-endian (wire `0` = MSB) binary encoding `(Fin n → Bool) → Fin (2^n)`, and `|0^n⟩`. -/
def basisIndex : {n : Nat} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, x =>
      let sub := basisIndex (fun i : Fin n => x i.succ)
      if x 0 then ⟨2 ^ n + sub.val, add_pow2_lt_succ sub.isLt⟩
      else ⟨sub.val, lt_pow2_succ_of_lt sub.isLt⟩

def zeroBasis (n : Nat) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

theorem basisBits_basisIndex : {n : Nat} → (x : Fin n → Bool) → basisBits (basisIndex x) = x
  | 0, _ => funext (fun i => i.elim0)
  | n + 1, x => by
      simp only [basisIndex]
      let sub := basisIndex (fun i : Fin n => x i.succ)
      cases hx0 : x 0 with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [basisBits_succ_lt _ sub.isLt]
          funext k; refine Fin.cases hx0.symm (fun i => ?_) k
          exact congrFun (basisBits_basisIndex (fun j : Fin n => x j.succ)) i
      | true =>
          simp only [↓reduceIte]; rw [basisBits_succ_ge _ (by dsimp only; omega)]
          have hsub : (⟨2 ^ n + sub.val - 2 ^ n, sub_pow2_lt_of_lt (add_pow2_lt_succ sub.isLt)⟩ :
              Fin (2 ^ n)) = sub := by ext; dsimp only; omega
          rw [hsub]; funext k; refine Fin.cases hx0.symm (fun i => ?_) k
          exact congrFun (basisBits_basisIndex (fun j : Fin n => x j.succ)) i

theorem basisIndex_basisBits : {n : Nat} → (idx : Fin (2 ^ n)) → basisIndex (basisBits idx) = idx
  | 0, idx => by ext; dsimp [basisIndex]; have := idx.isLt; omega
  | n + 1, idx => by
      by_cases hlt : idx.val < 2 ^ n
      · rw [basisBits_succ_lt idx hlt]; ext
        simp only [basisIndex, Fin.cases_zero, Bool.false_eq_true, ↓reduceIte]
        rw [show (fun i : Fin n => (Fin.cases false (basisBits ⟨idx.val, hlt⟩) :
            Fin (n + 1) → Bool) i.succ) = basisBits ⟨idx.val, hlt⟩ from rfl, basisIndex_basisBits]
      · rw [basisBits_succ_ge idx hlt]; ext
        simp only [basisIndex, Fin.cases_zero, ↓reduceIte]
        rw [show (fun i : Fin n => (Fin.cases true (basisBits ⟨idx.val - 2 ^ n,
            sub_pow2_lt_of_lt idx.isLt⟩) : Fin (n + 1) → Bool) i.succ) =
            basisBits ⟨idx.val - 2 ^ n, sub_pow2_lt_of_lt idx.isLt⟩ from rfl, basisIndex_basisBits]
        dsimp only; omega

theorem basisIndex_injective {n : Nat} {x y : Fin n → Bool} (h : basisIndex x = basisIndex y) :
    x = y := by rw [← basisBits_basisIndex x, ← basisBits_basisIndex y, h]
theorem basisBits_injective {n : Nat} {i j : Fin (2 ^ n)} (h : basisBits i = basisBits j) :
    i = j := by rw [← basisIndex_basisBits i, ← basisIndex_basisBits j, h]
@[simp] theorem basisBits_zeroBasis : {n : Nat} → basisBits (zeroBasis n) = (fun _ => false)
  | 0 => funext (fun i => i.elim0)
  | n + 1 => by
      rw [basisBits_succ_lt (zeroBasis (n + 1)) (Nat.two_pow_pos n)]
      exact funext (Fin.cases rfl (fun i => congrFun basisBits_zeroBasis i))

def toggleWireBit {n : Nat} (x : Fin n → Bool) (q : Fin n) : Fin n → Bool :=
  fun i => if i = q then !(x i) else x i
theorem toggleWireBit_involutive {n : Nat} (x : Fin n → Bool) (q : Fin n) :
    toggleWireBit (toggleWireBit x q) q = x := by
  funext i; unfold toggleWireBit; by_cases h : i = q <;> simp [h]
def toggleBasisWire {n : Nat} (q : Fin n) (idx : Fin (2 ^ n)) : Fin (2 ^ n) :=
  basisIndex (toggleWireBit (basisBits idx) q)
@[simp] theorem basisBits_toggleBasisWire {n : Nat} (q : Fin n) (idx : Fin (2 ^ n)) :
    basisBits (toggleBasisWire q idx) = toggleWireBit (basisBits idx) q := basisBits_basisIndex _
theorem toggleBasisWire_involutive {n : Nat} (q : Fin n) (idx : Fin (2 ^ n)) :
    toggleBasisWire q (toggleBasisWire q idx) = idx := by
  unfold toggleBasisWire; rw [basisBits_basisIndex, toggleWireBit_involutive, basisIndex_basisBits]
theorem toggleBasisWire_ne {n : Nat} (q : Fin n) (idx : Fin (2 ^ n)) : toggleBasisWire q idx ≠ idx := by
  intro heq; have hbit := congrFun (congrArg basisBits heq) q
  rw [basisBits_toggleBasisWire] at hbit; unfold toggleWireBit at hbit; simp only [↓reduceIte] at hbit
  cases h : basisBits idx q <;> rw [h] at hbit <;> cases hbit

/-! ### Section 2: Multi-Qubit `{H, X, Z, CNOT, Toffoli}` Syntax & Exact Orthogonal Semantics -/

namespace DyadicQ

def invSqrt2 : DyadicQ := mk Dyadic.invSqrt2
def sqrt2 : DyadicQ := mk Dyadic.sqrt2
instance : Pow DyadicQ Nat := ⟨npow⟩

theorem pow_zero (x : DyadicQ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : DyadicQ) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl
theorem sqrt2_mul_invSqrt2 : sqrt2 * invSqrt2 = 1 := Quotient.sound Dyadic.sqrt2_mul_invSqrt2
theorem sqrt2_sq : sqrt2 * sqrt2 = intCast 2 := Quotient.sound Dyadic.sqrt2_sq
theorem invSqrt2_sq_mul_two : (invSqrt2 * invSqrt2) * intCast 2 = 1 :=
  Quotient.sound (by decide :
    Dyadic.mul (Dyadic.mul Dyadic.invSqrt2 Dyadic.invSqrt2) (Dyadic.ofInt 2) ≈ Dyadic.one)
theorem two_mul_invSqrt2_eq_sqrt2 : intCast 2 * invSqrt2 = sqrt2 :=
  Quotient.sound (by decide : Dyadic.mul (Dyadic.ofInt 2) Dyadic.invSqrt2 ≈ Dyadic.sqrt2)

theorem sqrt2_pow_mul_invSqrt2_pow (k : Nat) : (sqrt2 ^ k) * (invSqrt2 ^ k) = 1 := by
  induction k with
  | zero => exact one_mul 1
  | succ k ih =>
      change ((sqrt2 ^ k) * sqrt2) * ((invSqrt2 ^ k) * invSqrt2) = 1
      calc ((sqrt2 ^ k) * sqrt2) * ((invSqrt2 ^ k) * invSqrt2)
          = ((sqrt2 ^ k) * (invSqrt2 ^ k)) * (sqrt2 * invSqrt2) := by poly_ring_r
        _ = 1 := by rw [ih, sqrt2_mul_invSqrt2, one_mul]

theorem sqrt2_pow_sq (k : Nat) : (sqrt2 ^ k) * (sqrt2 ^ k) = intCast ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, Nat.pow_succ, Int.natCast_mul, intCast_mul]
      have h2 : (intCast ((2 : Nat) : Int) : DyadicQ) = intCast 2 := rfl
      rw [h2, ← sqrt2_sq, ← ih]; poly_ring_r

end DyadicQ

section RingMatrixHelpers
variable {R : Type} [CommRingOps R]
def intCastMat {m n : Nat} (M : Mat m n Int) : Mat m n R := fun i j => intCast (M i j)
@[simp] theorem intCastMat_id {n : Nat} : intCastMat (matId n) = (matId n : Mat n n R) := by
  funext i j; simp only [intCastMat, matId]; by_cases h : i = j <;> simp [h, intCast_one, intCast_zero]
theorem intCastMat_scale {m n : Nat} (c : Int) (M : Mat m n Int) :
    intCastMat (matScale c M) = matScale (intCast c) (intCastMat M : Mat m n R) :=
  funext (fun i => funext (fun j => intCast_mul c (M i j)))
theorem finSum_intCast {n : Nat} (f : Fin n → Int) :
    intCast (finSum f) = finSum (fun i => (intCast (f i) : R)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [intCast_add, ih]
theorem intCastMat_mul {m k n : Nat} (A : Mat m k Int) (B : Mat k n Int) :
    intCastMat (matMul A B) = matMul (intCastMat A : Mat m k R) (intCastMat B) := by
  funext i j; simp only [intCastMat, matMul, finSum_intCast]
  exact finSum_congr (fun l => intCast_mul (A i l) (B l j))

theorem finSum_pair_distinct {N : Nat} {a b : Fin N} (hab : a ≠ b) {f : Fin N → R}
    (hz : ∀ k : Fin N, k ≠ a → k ≠ b → f k = 0) : finSum f = f a + f b := by
  have hdecomp : ∀ k : Fin N, f k = (if k = a then f a else 0) + (if k = b then f b else 0) := by
    intro k; by_cases hka : k = a
    · subst hka; simp [hab, add_zero]
    · by_cases hkb : k = b
      · subst hkb; simp [hka, zero_add]
      · simp [hka, hkb, hz k hka hkb, add_zero]
  rw [finSum_congr hdecomp, finSum_add, finSum_single, finSum_single]

theorem finSum_prod_equiv {A B N : Nat}
    (pack : Fin A → Fin B → Fin N) (unpack : Fin N → Fin A × Fin B)
    (hleft : ∀ a b, unpack (pack a b) = (a, b))
    (hright : ∀ k, pack (unpack k).1 (unpack k).2 = k) (f : Fin N → R) :
    finSum f = finSum (fun a : Fin A => finSum (fun b : Fin B => f (pack a b))) := by
  have hinj : ∀ {a1 a2 b1 b2}, pack a1 b1 = pack a2 b2 → a1 = a2 ∧ b1 = b2 := by
    intro a1 a2 b1 b2 h; have hu := congrArg unpack h; rw [hleft, hleft] at hu
    exact ⟨Prod.mk.inj hu |>.1, Prod.mk.inj hu |>.2⟩
  have expand : ∀ idx : Fin N,
      f idx = finSum (fun a : Fin A => finSum (fun b : Fin B =>
        if pack a b = idx then f idx else (0 : R))) := by
    intro idx
    rw [finSum_congr (g := fun a => if a = (unpack idx).1 then f idx else (0 : R)) (fun a => by
      by_cases ha : a = (unpack idx).1
      · subst ha; simp only [↓reduceIte]
        rw [finSum_congr (g := fun b => if b = (unpack idx).2 then f idx else (0 : R)) (fun b => by
          by_cases hb : b = (unpack idx).2
          · subst hb; simp [hright]
          · have hne : pack (unpack idx).1 b ≠ idx :=
              fun heq => hb (hinj (heq.trans (hright idx).symm)).2
            simp [hb, hne])]
        exact finSum_single _ _
      · simp only [ha, ↓reduceIte]
        exact finSum_eq_zero (fun b => by
          have hne : pack a b ≠ idx := fun heq => ha (hinj (heq.trans (hright idx).symm)).1
          simp [hne]))]
    exact (finSum_single _ _).symm
  conv => lhs; rw [finSum_congr expand]
  rw [finSum_comm]; apply finSum_congr; intro a; rw [finSum_comm]; apply finSum_congr; intro b
  rw [finSum_congr (g := fun idx => if idx = pack a b then f (pack a b) else 0) (fun idx => by
    by_cases h : idx = pack a b
    · subst h; simp
    · simp [h, Ne.symm h])]
  exact finSum_single (pack a b) _

end RingMatrixHelpers

/-- Multi-qubit real universal gate syntax `{H, X, Z, CNOT, Toffoli}` on `n` ambient wires. -/
inductive GateCode (n : Nat) where
  | hadamard (q : Fin n)
  | pauliX (q : Fin n)
  | pauliZ (q : Fin n)
  | cnot (c t : Fin n) (hne : c ≠ t)
  | toffoli (c1 c2 t : Fin n) (h12 : c1 ≠ c2) (h1t : c1 ≠ t) (h2t : c2 ≠ t)

def GateCode.isHadamard {n : Nat} : GateCode n → Bool
  | .hadamard _ => true
  | _ => false

def GateCode.mapReg {k n : Nat} (r : QReg k n) : GateCode k → GateCode n
  | .hadamard q => .hadamard (r.wires q)
  | .pauliX q => .pauliX (r.wires q)
  | .pauliZ q => .pauliZ (r.wires q)
  | .cnot c t hne => .cnot (r.wires c) (r.wires t) (fun h => hne (r.inj _ _ h))
  | .toffoli c1 c2 t h12 h1t h2t =>
      .toffoli (r.wires c1) (r.wires c2) (r.wires t)
        (fun h => h12 (r.inj _ _ h)) (fun h => h1t (r.inj _ _ h)) (fun h => h2t (r.inj _ _ h))

/-- Sequential multi-qubit circuit: `[g₀, …, g_{T-1}]` executes `g₀` first, then `g₁`, etc. -/
abbrev CircuitCode (n : Nat) := List (GateCode n)
def CircuitCode.mapReg {k n : Nat} (r : QReg k n) (c : CircuitCode k) : CircuitCode n :=
  c.map (GateCode.mapReg r)

/-- Number of Hadamard gates in `c : CircuitCode n`. -/
def hadamardCount {n : Nat} : CircuitCode n → Nat
  | [] => 0
  | g :: gs => (if g.isHadamard then 1 else 0) + hadamardCount gs
theorem hadamardCount_le_length {n : Nat} (c : CircuitCode n) : hadamardCount c ≤ c.length := by
  induction c with
  | nil => exact Nat.le_refl 0
  | cons g gs ih => simp only [hadamardCount, List.length_cons]; cases g.isHadamard <;> simp <;> omega

def cnotBits {n : Nat} (c t : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  if x c then toggleWireBit x t else x
def toffoliBits {n : Nat} (c1 c2 t : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  if x c1 && x c2 then toggleWireBit x t else x
theorem cnotBits_involutive {n : Nat} (c t : Fin n) (hne : c ≠ t) (x : Fin n → Bool) :
    cnotBits c t (cnotBits c t x) = x := by
  unfold cnotBits; cases hxc : x c with
  | false => simp [hxc]
  | true =>
      simp [show toggleWireBit x t c = true by unfold toggleWireBit; simp [hne, hxc],
        toggleWireBit_involutive]
theorem toffoliBits_involutive {n : Nat} (c1 c2 t : Fin n)
    (h1t : c1 ≠ t) (h2t : c2 ≠ t) (x : Fin n → Bool) :
    toffoliBits c1 c2 t (toffoliBits c1 c2 t x) = x := by
  unfold toffoliBits; cases hcond : (x c1 && x c2) with
  | false => simp [hcond]
  | true =>
      simp [show (toggleWireBit x t c1 && toggleWireBit x t c2) = true by
          unfold toggleWireBit; simp [h1t, h2t, hcond], toggleWireBit_involutive]

def involIntMat {N : Nat} (f : Fin N → Fin N) : Mat N N Int := fun i j => if i = f j then 1 else 0
def diagSignIntMat {N : Nat} (p : Fin N → Bool) : Mat N N Int :=
  fun i j => if i = j then (if p j then -1 else 1) else 0
def hadamardIntMat {n : Nat} (q : Fin n) : Mat (2 ^ n) (2 ^ n) Int :=
  fun i j => if i = j then (if basisBits j q then -1 else 1) else if i = toggleBasisWire q j then 1 else 0

private theorem involIntMat_symm {N : Nat} {f : Fin N → Fin N} (hf : ∀ x, f (f x) = x) :
    transpose (involIntMat f) = involIntMat f := by
  funext i j; simp only [transpose, involIntMat]; by_cases h : j = f i
  · subst h; rw [hf]; simp
  · have h' : i ≠ f j := fun heq => h (by rw [heq, hf]); simp only [h, h', ↓reduceIte]
private theorem involIntMat_sq {N : Nat} {f : Fin N → Fin N} (hf : ∀ x, f (f x) = x) :
    matMul (involIntMat f) (involIntMat f) = matId N := by
  funext i j; simp only [matMul, involIntMat, matId]
  rw [finSum_congr (g := fun l => if l = f j then (if i = f (f j) then 1 else 0) else 0)
    (fun l => if hl : l = f j then by subst hl; simp else by simp [hl]), finSum_single (f j), hf]
private theorem diagSignIntMat_symm {N : Nat} (p : Fin N → Bool) :
    transpose (diagSignIntMat p) = diagSignIntMat p := by
  funext i j; simp only [transpose, diagSignIntMat]; by_cases h : j = i
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]
private theorem diagSignIntMat_sq {N : Nat} (p : Fin N → Bool) :
    matMul (diagSignIntMat p) (diagSignIntMat p) = matId N := by
  funext i j; simp only [matMul, diagSignIntMat, matId]
  rw [finSum_congr (g := fun l =>
      if l = j then (if i = j then (if p j then (-1 : Int) else 1) * (if p j then -1 else 1) else 0) else 0)
    (fun l => if hl : l = j then by subst hl; by_cases hi : i = l <;> simp [hi] else by simp [hl]),
    finSum_single j]
  by_cases hi : i = j
  · subst hi; cases p i <;> rfl
  · simp [hi]
private theorem hadamardIntMat_symm {n : Nat} (q : Fin n) :
    transpose (hadamardIntMat q) = hadamardIntMat q := by
  funext i j; simp only [transpose, hadamardIntMat]; by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij; simp only [hij, hji, ↓reduceIte]
    by_cases hf : j = toggleBasisWire q i
    · subst hf; simp only [toggleBasisWire_involutive, ↓reduceIte]
    · have hf' : i ≠ toggleBasisWire q j := fun heq => hf (by rw [heq, toggleBasisWire_involutive])
      simp only [hf, hf', ↓reduceIte]

private theorem hadamardIntMat_sq {n : Nat} (q : Fin n) :
    matMul (hadamardIntMat q) (hadamardIntMat q) = matScale 2 (matId (2 ^ n)) := by
  funext i j; simp only [matMul, matScale, matId]
  have hsupp : ∀ k : Fin (2 ^ n), k ≠ i → k ≠ toggleBasisWire q i →
      hadamardIntMat q i k * hadamardIntMat q k j = 0 := by
    intro k hki hkflip
    have hik : i ≠ k := Ne.symm hki
    have hiflip : i ≠ toggleBasisWire q k := fun h => hkflip (by rw [h, toggleBasisWire_involutive])
    simp only [hadamardIntMat, hik, hiflip, ↓reduceIte, Int.zero_mul]
  rw [finSum_pair_distinct (toggleBasisWire_ne q i).symm hsupp]
  by_cases hij : i = j
  · subst hij
    have hne1 := toggleBasisWire_ne q i; have hne2 := hne1.symm; have hinv := toggleBasisWire_involutive q i
    simp only [hadamardIntMat, eq_self, hne1, hne2, hinv, ↓reduceIte]
    cases basisBits i q <;> rfl
  · simp only [hij, ↓reduceIte, Int.mul_zero]
    by_cases hflip : j = toggleBasisWire q i
    · subst hflip
      have hne1 := (toggleBasisWire_ne q i).symm; have hinv := toggleBasisWire_involutive q i
      simp only [hadamardIntMat, eq_self, hne1, hinv, ↓reduceIte, basisBits_toggleBasisWire, toggleWireBit]
      cases basisBits i q <;> rfl
    · have h1 : i ≠ toggleBasisWire q j := fun h => hflip (by rw [h, toggleBasisWire_involutive])
      have h2 : toggleBasisWire q i ≠ j := Ne.symm hflip
      have h3 : toggleBasisWire q i ≠ toggleBasisWire q j :=
        fun h => hij (by rw [← toggleBasisWire_involutive q i, h, toggleBasisWire_involutive])
      simp only [hadamardIntMat, hij, h1, h2, h3, ↓reduceIte]; omega

/-- Unnormalized `±1 / 0` integer transition matrix of a single `GateCode n`. -/
def gateIntMat {n : Nat} : GateCode n → Mat (2 ^ n) (2 ^ n) Int
  | .hadamard q => hadamardIntMat q
  | .pauliX q => involIntMat (toggleBasisWire q)
  | .pauliZ q => diagSignIntMat (fun idx => basisBits idx q)
  | .cnot c t _ => involIntMat (fun idx => basisIndex (cnotBits c t (basisBits idx)))
  | .toffoli c1 c2 t _ _ _ =>
      involIntMat (fun idx => basisIndex (toffoliBits c1 c2 t (basisBits idx)))

theorem gateIntMat_symm {n : Nat} (g : GateCode n) : transpose (gateIntMat g) = gateIntMat g := by
  cases g with
  | hadamard q => exact hadamardIntMat_symm q
  | pauliX q => exact involIntMat_symm (toggleBasisWire_involutive q)
  | pauliZ _ => exact diagSignIntMat_symm _
  | cnot c t hne => exact involIntMat_symm (fun _ => by
      rw [basisBits_basisIndex, cnotBits_involutive c t hne, basisIndex_basisBits])
  | toffoli c1 c2 t _ h1t h2t => exact involIntMat_symm (fun _ => by
      rw [basisBits_basisIndex, toffoliBits_involutive c1 c2 t h1t h2t, basisIndex_basisBits])
theorem gateIntMat_mul_self {n : Nat} (g : GateCode n) :
    matMul (gateIntMat g) (gateIntMat g) =
      if g.isHadamard then matScale 2 (matId (2 ^ n)) else matId (2 ^ n) := by
  cases g with
  | hadamard q => exact hadamardIntMat_sq q
  | pauliX q => exact involIntMat_sq (toggleBasisWire_involutive q)
  | pauliZ _ => exact diagSignIntMat_sq _
  | cnot c t hne => exact involIntMat_sq (fun _ => by
      rw [basisBits_basisIndex, cnotBits_involutive c t hne, basisIndex_basisBits])
  | toffoli c1 c2 t _ h1t h2t => exact involIntMat_sq (fun _ => by
      rw [basisBits_basisIndex, toffoliBits_involutive c1 c2 t h1t h2t, basisIndex_basisBits])

/-- Exact `2^n × 2^n` `DyadicQ` matrix semantics of gates and sequential circuits. -/
def evalGateMat {n : Nat} (g : GateCode n) : Mat (2 ^ n) (2 ^ n) DyadicQ :=
  matScale (if g.isHadamard then DyadicQ.invSqrt2 else 1) (intCastMat (gateIntMat g))
def evalCircuitMat {n : Nat} : CircuitCode n → Mat (2 ^ n) (2 ^ n) DyadicQ
  | [] => matId (2 ^ n)
  | g :: gs => matMul (evalCircuitMat gs) (evalGateMat g)
def IsOrthogonalMat {N : Nat} {R : Type} [Zero R] [One R] [Add R] [Mul R] (M : Mat N N R) : Prop :=
  matMul (transpose M) M = matId N ∧ matMul M (transpose M) = matId N
theorem evalGateMat_matches_concrete_gates :
    evalGateMat (.hadamard (0 : Fin 1)) = DyadicQ.matMk hadamard2 ∧
    evalGateMat (.pauliX (0 : Fin 1)) = DyadicQ.matMk pauliX2 ∧
    evalGateMat (.pauliZ (0 : Fin 1)) = DyadicQ.matMk pauliZ2 ∧
    evalGateMat (.cnot (0 : Fin 2) 1 (by decide)) = DyadicQ.matMk cnot4 ∧
    evalGateMat (.toffoli (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)) =
      DyadicQ.matMk toffoli8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i j; revert i j; decide)
theorem evalGateMat_symm {n : Nat} (g : GateCode n) : transpose (evalGateMat g) = evalGateMat g := by
  funext i j; simp only [transpose, evalGateMat, matScale, intCastMat]
  have h := congrFun (congrFun (gateIntMat_symm g) i) j; simp only [transpose] at h; rw [h]
theorem evalGateMat_sq {n : Nat} (g : GateCode n) :
    matMul (evalGateMat g) (evalGateMat g) = matId (2 ^ n) := by
  unfold evalGateMat
  rw [matMul_scale_left, matMul_scale_right, ← intCastMat_mul, gateIntMat_mul_self]
  cases hg : g.isHadamard with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, intCastMat_id]; funext i j; simp [matScale, one_mul]
  | true =>
      simp only [↓reduceIte, intCastMat_scale, intCastMat_id]; funext i j; simp only [matScale]
      calc DyadicQ.invSqrt2 * (DyadicQ.invSqrt2 * (intCast 2 * matId (2 ^ n) i j))
          = ((DyadicQ.invSqrt2 * DyadicQ.invSqrt2) * intCast 2) * matId (2 ^ n) i j := by poly_ring_r
        _ = matId (2 ^ n) i j := by rw [DyadicQ.invSqrt2_sq_mul_two, one_mul]
theorem evalGateMat_orthogonal {n : Nat} (g : GateCode n) : IsOrthogonalMat (evalGateMat g) := by
  rw [IsOrthogonalMat, evalGateMat_symm]; exact ⟨evalGateMat_sq g, evalGateMat_sq g⟩
theorem evalCircuitMat_append {n : Nat} (c1 c2 : CircuitCode n) :
    evalCircuitMat (c1 ++ c2) = matMul (evalCircuitMat c2) (evalCircuitMat c1) := by
  induction c1 with
  | nil => simp only [List.nil_append, evalCircuitMat]; exact (matMul_id_right _).symm
  | cons g gs ih => simp only [List.cons_append, evalCircuitMat, ih, matMul_assoc]
theorem evalCircuitMat_reverse_eq_transpose {n : Nat} (c : CircuitCode n) :
    evalCircuitMat c.reverse = transpose (evalCircuitMat c) := by
  induction c with
  | nil => exact transpose_matId.symm
  | cons g gs ih =>
      simp only [List.reverse_cons, evalCircuitMat_append, evalCircuitMat]
      rw [ih, transpose_matMul, evalGateMat_symm, matMul_id_left]

/-- Every circuit `c : CircuitCode n` evaluates to an exact orthogonal `DyadicQ` matrix. -/
theorem evalCircuitMat_orthogonal {n : Nat} (c : CircuitCode n) :
    IsOrthogonalMat (evalCircuitMat c) := by
  induction c with
  | nil =>
      exact ⟨by rw [evalCircuitMat, transpose_matId, matMul_id_left],
             by rw [evalCircuitMat, transpose_matId, matMul_id_right]⟩
  | cons g gs ih =>
      obtain ⟨hL, hR⟩ := ih; obtain ⟨hgL, hgR⟩ := evalGateMat_orthogonal g
      simp only [evalCircuitMat]
      exact ⟨by rw [transpose_matMul, matMul_assoc, ← matMul_assoc (transpose (evalCircuitMat gs)),
                  hL, matMul_id_left, hgL],
             by rw [transpose_matMul, matMul_assoc, ← matMul_assoc (evalGateMat g),
                  hgR, matMul_id_left, hR]⟩

/-! ### Section 3: Clean vs. Catalytic Subroutine Contracts (`RealizesClean` & `RealizesCatalytic`) -/

def joinBits {k a : Nat} (bx : Fin k → Bool) (bα : Fin a → Bool) : Fin (k + a) → Bool :=
  fun i => if h : i.val < k then bx ⟨i.val, h⟩ else bα ⟨i.val - k, by omega⟩
private def fstBits {k a : Nat} (b : Fin (k + a) → Bool) : Fin k → Bool := fun i => b (Fin.castAdd a i)
private def sndBits {k a : Nat} (b : Fin (k + a) → Bool) : Fin a → Bool := fun j => b (Fin.natAdd k j)
private theorem fstBits_joinBits {k a : Nat} (bx : Fin k → Bool) (bα : Fin a → Bool) :
    fstBits (joinBits bx bα) = bx := by funext i; simp [fstBits, joinBits, i.isLt]
private theorem sndBits_joinBits {k a : Nat} (bx : Fin k → Bool) (bα : Fin a → Bool) :
    sndBits (joinBits bx bα) = bα := by
  funext j; simp only [sndBits, joinBits, Fin.val_natAdd, show ¬ (k + j.val < k) by omega, ↓reduceDIte]
  congr 1; ext; dsimp only; omega
private theorem joinBits_fst_snd {k a : Nat} (b : Fin (k + a) → Bool) :
    joinBits (fstBits b) (sndBits b) = b := by
  funext i; simp only [joinBits, fstBits, sndBits]
  by_cases h : i.val < k <;> simp only [h, ↓reduceDIte]
  · rfl
  · congr 1; ext; simp [Fin.natAdd]; omega

def packCleanIdx {k a : Nat} (x : Fin (2 ^ k)) (α : Fin (2 ^ a)) : Fin (2 ^ (k + a)) :=
  basisIndex (joinBits (basisBits x) (basisBits α))
def unpackCleanIdx {k a : Nat} (idx : Fin (2 ^ (k + a))) : Fin (2 ^ k) × Fin (2 ^ a) :=
  (basisIndex (fstBits (basisBits idx)), basisIndex (sndBits (basisBits idx)))
theorem unpackCleanIdx_packCleanIdx {k a : Nat} (x : Fin (2 ^ k)) (α : Fin (2 ^ a)) :
    unpackCleanIdx (packCleanIdx x α) = (x, α) := by
  unfold unpackCleanIdx packCleanIdx
  rw [basisBits_basisIndex, fstBits_joinBits, sndBits_joinBits,
    basisIndex_basisBits, basisIndex_basisBits]
theorem packCleanIdx_unpackCleanIdx {k a : Nat} (idx : Fin (2 ^ (k + a))) :
    packCleanIdx (unpackCleanIdx idx).1 (unpackCleanIdx idx).2 = idx := by
  unfold packCleanIdx unpackCleanIdx
  rw [basisBits_basisIndex, basisBits_basisIndex, joinBits_fst_snd, basisIndex_basisBits]
theorem packCleanIdx_injective {k a : Nat} {x1 x2 : Fin (2 ^ k)} {α1 α2 : Fin (2 ^ a)}
    (h : packCleanIdx x1 α1 = packCleanIdx x2 α2) : x1 = x2 ∧ α1 = α2 := by
  have hu := congrArg unpackCleanIdx h; rw [unpackCleanIdx_packCleanIdx, unpackCleanIdx_packCleanIdx] at hu
  exact ⟨Prod.mk.inj hu |>.1, Prod.mk.inj hu |>.2⟩

def packCatIdx {k a c : Nat} (x : Fin (2 ^ k)) (α : Fin (2 ^ a)) (τ : Fin (2 ^ c)) :
    Fin (2 ^ (k + a + c)) := packCleanIdx (packCleanIdx x α) τ
theorem packCatIdx_injective {k a c : Nat}
    {x1 x2 : Fin (2 ^ k)} {α1 α2 : Fin (2 ^ a)} {τ1 τ2 : Fin (2 ^ c)}
    (h : packCatIdx x1 α1 τ1 = packCatIdx x2 α2 τ2) : x1 = x2 ∧ α1 = α2 ∧ τ1 = τ2 := by
  obtain ⟨h12, hτ⟩ := packCleanIdx_injective h; obtain ⟨hx, hα⟩ := packCleanIdx_injective h12
  exact ⟨hx, hα, hτ⟩
theorem finSum_packCleanIdx {k a : Nat} {R : Type} [CommRingOps R]
    (f : Fin (2 ^ (k + a)) → R) :
    finSum f = finSum (fun x : Fin (2 ^ k) => finSum (fun α : Fin (2 ^ a) => f (packCleanIdx x α))) :=
  finSum_prod_equiv packCleanIdx unpackCleanIdx unpackCleanIdx_packCleanIdx packCleanIdx_unpackCleanIdx f
theorem finSum_packCatIdx {k a c : Nat} {R : Type} [CommRingOps R]
    (f : Fin (2 ^ (k + a + c)) → R) :
    finSum f = finSum (fun x : Fin (2 ^ k) =>
      finSum (fun α : Fin (2 ^ a) => finSum (fun τ : Fin (2 ^ c) => f (packCatIdx x α τ)))) := by
  rw [finSum_packCleanIdx f, finSum_comm,
      finSum_congr (fun τ => finSum_packCleanIdx (fun u => f (packCleanIdx u τ))),
      finSum_comm, finSum_congr (fun _ => finSum_comm _)]; rfl

/-- Clean-ancilla subroutine contract: `W (|x⟩ ⊗ |0^a⟩) = (U |x⟩) ⊗ |0^a⟩`. -/
def RealizesClean {k a : Nat} {R : Type} [Zero R]
    (U : Mat (2 ^ k) (2 ^ k) R) (W : Mat (2 ^ (k + a)) (2 ^ (k + a)) R) : Prop :=
  ∀ (y x : Fin (2 ^ k)) (α : Fin (2 ^ a)),
    W (packCleanIdx y α) (packCleanIdx x (zeroBasis a)) = if α = zeroBasis a then U y x else 0

/-- Catalytic subroutine contract: `W (|x⟩ ⊗ |0^a⟩ ⊗ |τ⟩) = (U |x⟩) ⊗ |0^a⟩ ⊗ |τ⟩` for all `τ`. -/
def RealizesCatalytic {k a c : Nat} {R : Type} [Zero R]
    (U : Mat (2 ^ k) (2 ^ k) R) (W : Mat (2 ^ (k + a + c)) (2 ^ (k + a + c)) R) : Prop :=
  ∀ (y x : Fin (2 ^ k)) (α : Fin (2 ^ a)) (τ' τ : Fin (2 ^ c)),
    W (packCatIdx y α τ') (packCatIdx x (zeroBasis a) τ) =
      if α = zeroBasis a ∧ τ' = τ then U y x else 0

private theorem packCatIdx_zero {k a : Nat} (x : Fin (2 ^ k)) (α : Fin (2 ^ a)) (τ : Fin (2 ^ 0)) :
    packCatIdx (c := 0) x α τ = packCleanIdx x α := by
  unfold packCatIdx packCleanIdx; apply congrArg basisIndex; funext i
  have hi : i.val < k + a := i.isLt
  simp only [joinBits, hi, ↓reduceDIte, basisBits_basisIndex]

/-- Zero-catalyst embedding: every clean-ancilla subroutine is catalytic at `c = 0`. -/
theorem RealizesClean.toCatalytic {k a : Nat} {R : Type} [Zero R]
    {U : Mat (2 ^ k) (2 ^ k) R} {W : Mat (2 ^ (k + a)) (2 ^ (k + a)) R}
    (h : RealizesClean U W) : RealizesCatalytic (c := 0) U W := by
  intro y x α τ' τ
  rw [packCatIdx_zero, packCatIdx_zero, h y x α]; simp [show τ' = τ by ext; omega]

private theorem RealizesCatalytic.collapse_inner {k a c : Nat} {R : Type} [CommRingOps R]
    {U : Mat (2 ^ k) (2 ^ k) R} {W : Mat (2 ^ (k + a + c)) (2 ^ (k + a + c)) R}
    (hcat : RealizesCatalytic U W) (g : Fin (2 ^ a) → Fin (2 ^ c) → R)
    (z x : Fin (2 ^ k)) (τ : Fin (2 ^ c)) :
    finSum (fun β : Fin (2 ^ a) => finSum (fun σ : Fin (2 ^ c) =>
      g β σ * W (packCatIdx z β σ) (packCatIdx x (zeroBasis a) τ))) =
    g (zeroBasis a) τ * U z x := by
  rw [finSum_congr (g := fun β => if β = zeroBasis a then g (zeroBasis a) τ * U z x else 0) (fun β => by
    by_cases hb : β = zeroBasis a
    · subst hb; simp only [↓reduceIte]
      rw [finSum_congr (g := fun σ => if σ = τ then g (zeroBasis a) τ * U z x else 0) (fun σ => by
        rw [hcat z x (zeroBasis a) σ τ]; by_cases hσ : σ = τ <;> simp [hσ, mul_zero])]
      exact finSum_single τ _
    · simp only [hb, ↓reduceIte]
      exact finSum_eq_zero (fun σ => by rw [hcat z x β σ τ]; simp [hb, mul_zero]))]
  exact finSum_single _ _

/-- Sequential composition of catalytic subroutines sharing `(a, c)` workspace preserves restoration. -/
theorem RealizesCatalytic.seq {k a c : Nat} {R : Type} [CommRingOps R]
    {U1 U2 : Mat (2 ^ k) (2 ^ k) R} {W1 W2 : Mat (2 ^ (k + a + c)) (2 ^ (k + a + c)) R}
    (h1 : RealizesCatalytic U1 W1) (h2 : RealizesCatalytic U2 W2) :
    RealizesCatalytic (matMul U2 U1) (matMul W2 W1) := by
  intro y x α' τ' τ; simp only [matMul]; rw [finSum_packCatIdx]
  rw [finSum_congr (fun z => h1.collapse_inner
    (fun β σ => W2 (packCatIdx y α' τ') (packCatIdx z β σ)) z x τ)]
  by_cases hcond : α' = zeroBasis a ∧ τ' = τ
  · rcases hcond with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    exact finSum_congr (fun z => by rw [h2 y z (zeroBasis a) τ' τ']; simp)
  · simp only [hcond, ↓reduceIte]
    exact finSum_eq_zero (fun z => by rw [h2 y z α' τ' τ]; simp [hcond, zero_mul])

/-- Inverse / uncomputation contract: orthogonal catalytic subroutine `W` has `W^T` realizing `U^T`. -/
theorem RealizesCatalytic.inv {k a c : Nat} {R : Type} [CommRingOps R]
    {U : Mat (2 ^ k) (2 ^ k) R} {W : Mat (2 ^ (k + a + c)) (2 ^ (k + a + c)) R}
    (hcat : RealizesCatalytic U W)
    (hWtW : matMul (transpose W) W = matId (2 ^ (k + a + c)))
    (hUUt : matMul U (transpose U) = matId (2 ^ k)) :
    RealizesCatalytic (transpose U) (transpose W) := by
  intro y x α' τ' τ
  let p := packCatIdx y α' τ'
  have hrow : ∀ z : Fin (2 ^ k),
      finSum (fun w : Fin (2 ^ k) => W (packCatIdx w (zeroBasis a) τ) p * U w z) =
        (if p = packCatIdx z (zeroBasis a) τ then 1 else 0) := by
    intro z; have hent := congrFun (congrFun hWtW p) (packCatIdx z (zeroBasis a) τ)
    simp only [matMul, transpose, matId] at hent
    rwa [finSum_packCatIdx, finSum_congr (fun w =>
      hcat.collapse_inner (fun β σ => W (packCatIdx w β σ) p) w z τ)] at hent
  have hlhs : W (packCatIdx x (zeroBasis a) τ) p =
      finSum (fun z : Fin (2 ^ k) =>
        (if p = packCatIdx z (zeroBasis a) τ then (1 : R) else 0) * U x z) := by
    calc W (packCatIdx x (zeroBasis a) τ) p
        = finSum (fun w : Fin (2 ^ k) =>
            if w = x then W (packCatIdx x (zeroBasis a) τ) p else 0) := (finSum_single x _).symm
      _ = finSum (fun w : Fin (2 ^ k) =>
            W (packCatIdx w (zeroBasis a) τ) p * (matMul U (transpose U) w x)) := by
            rw [hUUt]; exact finSum_congr (fun w =>
              if hwx : w = x then by subst hwx; simp [matId, mul_one]
              else by simp [matId, hwx, mul_zero])
      _ = finSum (fun w : Fin (2 ^ k) => finSum (fun z : Fin (2 ^ k) =>
            W (packCatIdx w (zeroBasis a) τ) p * (U w z * U x z))) :=
            finSum_congr (fun _ => (finSum_mul_left _ _).symm)
      _ = finSum (fun z : Fin (2 ^ k) => finSum (fun w : Fin (2 ^ k) =>
            W (packCatIdx w (zeroBasis a) τ) p * (U w z * U x z))) := finSum_comm _
      _ = finSum (fun z : Fin (2 ^ k) =>
            finSum (fun w : Fin (2 ^ k) => W (packCatIdx w (zeroBasis a) τ) p * U w z) * U x z) :=
            finSum_congr (fun _ => by
              rw [← finSum_mul_right]; exact finSum_congr (fun _ => (mul_assoc _ _ _).symm))
      _ = _ := finSum_congr (fun z => by rw [hrow z])
  simp only [transpose]; change W (packCatIdx x (zeroBasis a) τ) p = _; rw [hlhs]
  by_cases hcond : α' = zeroBasis a ∧ τ' = τ
  · rcases hcond with ⟨hα, hτ⟩; subst hα; subst hτ; simp only [and_self, ↓reduceIte]
    rw [finSum_congr (g := fun z => if z = y then U x y else 0) (fun z => by
      by_cases hzy : z = y
      · subst hzy; dsimp only [p]; simp [one_mul]
      · have hne : p ≠ packCatIdx z (zeroBasis a) τ' := fun h => hzy (packCatIdx_injective h).1.symm
        simp only [hne, hzy, ↓reduceIte, zero_mul])]
    exact finSum_single y _
  · simp only [hcond, ↓reduceIte]
    exact finSum_eq_zero (fun z => by
      have hne : p ≠ packCatIdx z (zeroBasis a) τ :=
        fun h => hcond ⟨(packCatIdx_injective h).2.1, (packCatIdx_injective h).2.2⟩
      simp only [hne, ↓reduceIte, zero_mul])

theorem RealizesCatalytic.circuit_reverse {k a c_cat : Nat}
    {U : Mat (2 ^ k) (2 ^ k) DyadicQ} (hc : CircuitCode (k + a + c_cat))
    (hreal : RealizesCatalytic U (evalCircuitMat hc)) (hU : IsOrthogonalMat U) :
    RealizesCatalytic (transpose U) (evalCircuitMat hc.reverse) := by
  rw [evalCircuitMat_reverse_eq_transpose]
  exact hreal.inv (evalCircuitMat_orthogonal hc).1 hU.2

/-! ### Section 4: Fortnow–Rogers `AWPP` Integer Path-Gap Equivalence -/

/-- Unnormalized integer path-sum / gap matrix `G_{T-1} ⋯ G₀` of `c : CircuitCode n`. -/
def pathGapMat {n : Nat} : CircuitCode n → Mat (2 ^ n) (2 ^ n) Int
  | [] => matId (2 ^ n)
  | g :: gs => matMul (pathGapMat gs) (gateIntMat g)

theorem evalCircuitMat_eq_pathGap {n : Nat} (c : CircuitCode n) :
    evalCircuitMat c =
      matScale (DyadicQ.invSqrt2 ^ hadamardCount c) (intCastMat (pathGapMat c)) := by
  induction c with
  | nil => funext x y; simp [evalCircuitMat, pathGapMat, hadamardCount, DyadicQ.pow_zero, matScale, one_mul]
  | cons g gs ih =>
      simp only [evalCircuitMat, pathGapMat, hadamardCount]
      rw [ih, evalGateMat, matMul_scale_left, matMul_scale_right, ← intCastMat_mul]
      funext x y; simp only [matScale]
      cases hg : g.isHadamard with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul]
      | true =>
          simp only [↓reduceIte]
          have hpow : DyadicQ.invSqrt2 ^ (1 + hadamardCount gs) =
              DyadicQ.invSqrt2 ^ hadamardCount gs * DyadicQ.invSqrt2 := by rw [Nat.add_comm]; rfl
          rw [hpow, mul_assoc]

/-- **Fortnow–Rogers Integer Path-Gap Theorem**:
    `(√2)^{hadamardCount c} * evalCircuitMat c x y = intCast (pathGapMat c x y)`. -/
theorem evalCircuitMat_eq_scaled_intPathGap {n : Nat} (c : CircuitCode n) (x y : Fin (2 ^ n)) :
    (DyadicQ.sqrt2 ^ hadamardCount c) * evalCircuitMat c x y = intCast (pathGapMat c x y) := by
  rw [evalCircuitMat_eq_pathGap]; simp only [matScale]
  calc (DyadicQ.sqrt2 ^ hadamardCount c) * ((DyadicQ.invSqrt2 ^ hadamardCount c) * intCast (pathGapMat c x y))
      = ((DyadicQ.sqrt2 ^ hadamardCount c) * (DyadicQ.invSqrt2 ^ hadamardCount c)) *
          intCast (pathGapMat c x y) := by poly_ring_r
    _ = intCast (pathGapMat c x y) := by rw [DyadicQ.sqrt2_pow_mul_invSqrt2_pow, one_mul]
private theorem dyadicQ_intCast_inj {a b : Int} (hab : (intCast a : DyadicQ) = intCast b) : a = b := by
  have hn : ∀ m : Nat, (natCast m : DyadicQ) = DyadicQ.mk (Dyadic.ofNat m) := fun m => by
    induction m with
    | zero => rfl
    | succ m ihm =>
        rw [natCast_succ, ihm, ← DyadicQ.mk_one, ← Dyadic.ofNat_one, ← DyadicQ.mk_add, Dyadic.ofNat_add]
  have hmk : ∀ z : Int, (intCast z : DyadicQ) = DyadicQ.mk (Dyadic.ofInt z) := fun z =>
    match z with
    | .ofNat m => hn m
    | .negSucc m => by show -(natCast (m + 1) : DyadicQ) = _; rw [hn (m + 1), ← DyadicQ.mk_neg]; rfl
  rwa [hmk a, hmk b, DyadicQ.mk_eq_mk_iff, Dyadic.equiv_ofInt_iff] at hab
theorem pathGapMat_orthogonal {n : Nat} (c : CircuitCode n) :
    matMul (transpose (pathGapMat c)) (pathGapMat c) =
      matScale ((2 ^ hadamardCount c : Nat) : Int) (matId (2 ^ n)) := by
  funext u v; apply dyadicQ_intCast_inj
  have horth := congrFun (congrFun (evalCircuitMat_orthogonal c).1 u) v
  simp only [matMul, transpose, matScale, matId, finSum_intCast]
  calc finSum (fun x : Fin (2 ^ n) => (intCast (pathGapMat c x u * pathGapMat c x v) : DyadicQ))
      = finSum (fun x : Fin (2 ^ n) =>
          ((DyadicQ.sqrt2 ^ hadamardCount c) * evalCircuitMat c x u) *
            ((DyadicQ.sqrt2 ^ hadamardCount c) * evalCircuitMat c x v)) :=
        finSum_congr (fun x => by
          rw [intCast_mul, ← evalCircuitMat_eq_scaled_intPathGap, ← evalCircuitMat_eq_scaled_intPathGap])
    _ = ((DyadicQ.sqrt2 ^ hadamardCount c) * (DyadicQ.sqrt2 ^ hadamardCount c)) *
          finSum (fun x : Fin (2 ^ n) => evalCircuitMat c x u * evalCircuitMat c x v) := by
        rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)
    _ = intCast ((2 ^ hadamardCount c : Nat) : Int) *
          (matMul (transpose (evalCircuitMat c)) (evalCircuitMat c) u v) := by rw [DyadicQ.sqrt2_pow_sq]; rfl
    _ = intCast (((2 ^ hadamardCount c : Nat) : Int) * if u = v then 1 else 0) := by
        rw [horth]; simp only [matId, intCast_mul]; split <;> simp [intCast_one, intCast_zero]
theorem pathGapMat_sq_col_sum {n : Nat} (c : CircuitCode n) (y : Fin (2 ^ n)) :
    finSum (fun x : Fin (2 ^ n) => pathGapMat c x y * pathGapMat c x y) =
      ((2 ^ hadamardCount c : Nat) : Int) := by
  simpa [matMul, transpose, matScale, matId] using congrFun (congrFun (pathGapMat_orthogonal c) y) y
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a :=
  if ha : 0 ≤ a then Int.mul_nonneg ha ha else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
private theorem finSum_int_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i : Fin N, 0 ≤ f i) : 0 ≤ finSum f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih => simp only [finSum]; have := ih (fun i => h i.castSucc); have := h (Fin.last N); omega
private theorem finSum_int_nonneg_elem_le {N : Nat} {f : Fin N → Int}
    (h : ∀ i : Fin N, 0 ≤ f i) (k : Fin N) : f k ≤ finSum f := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
      simp only [finSum]; refine Fin.lastCases ?_ ?_ k
      · have := finSum_int_nonneg (fun i : Fin N => h i.castSucc); omega
      · intro j; have := ih (fun i => h i.castSucc) j; have := h (Fin.last N); omega

/-- Constructive Born-probability scaling & bound certificate:
    `2^{hadamardCount c} * (evalCircuitMat c x y)^2 = (pathGapMat c x y)^2 ∈ [0, 4^{c.length}]`. -/
theorem evalCircuitMat_born_scaled_int_bound {n : Nat} (c : CircuitCode n) (x y : Fin (2 ^ n)) :
    (intCast ((2 ^ hadamardCount c : Nat) : Int) : DyadicQ) *
        (evalCircuitMat c x y * evalCircuitMat c x y) =
      intCast (pathGapMat c x y * pathGapMat c x y) ∧
    0 ≤ pathGapMat c x y * pathGapMat c x y ∧
    pathGapMat c x y * pathGapMat c x y ≤ ((2 ^ hadamardCount c : Nat) : Int) ∧
    pathGapMat c x y * pathGapMat c x y ≤ ((4 ^ c.length : Nat) : Int) := by
  have hle1 : pathGapMat c x y * pathGapMat c x y ≤ ((2 ^ hadamardCount c : Nat) : Int) := by
    rw [← pathGapMat_sq_col_sum c y]; exact finSum_int_nonneg_elem_le (fun _ => int_sq_nonneg _) x
  have hpow : ((2 ^ hadamardCount c : Nat) : Int) ≤ ((4 ^ c.length : Nat) : Int) :=
    Int.ofNat_le.mpr <| Nat.le_trans
      (Nat.pow_le_pow_right (by omega) (hadamardCount_le_length c))
      (Nat.pow_le_pow_left (by omega) c.length)
  refine ⟨?_, int_sq_nonneg _, hle1, by omega⟩
  rw [← DyadicQ.sqrt2_pow_sq, intCast_mul, ← evalCircuitMat_eq_scaled_intPathGap]; poly_ring_r

/-! ### Section 5: `Z[√2] ↪ Mat_{2M}(Z)` Ring-Homomorphism Block Embedding (`zsqrt2Block`) -/

/-- `Z[√2]` block representation `[[A, 2•B], [B, A]]` in `Mat (M + M) (M + M) R`. -/
def zsqrt2Block {M : Nat} {R : Type} [CommRingOps R] (A B : Mat M M R) : Mat (M + M) (M + M) R :=
  fun r c =>
    if hr : r.val < M then
      if hc : c.val < M then A ⟨r.val, hr⟩ ⟨c.val, hc⟩
      else intCast 2 * B ⟨r.val, hr⟩ ⟨c.val - M, by omega⟩
    else
      if hc : c.val < M then B ⟨r.val - M, by omega⟩ ⟨c.val, hc⟩
      else A ⟨r.val - M, by omega⟩ ⟨c.val - M, by omega⟩

section ZSqrt2Block
variable {M : Nat} {R : Type} [CommRingOps R]
private theorem fin_add_or (x : Fin (M + M)) :
    (∃ i : Fin M, x = Fin.castAdd M i) ∨ (∃ j : Fin M, x = Fin.natAdd M j) :=
  if hx : x.val < M then Or.inl ⟨⟨x.val, hx⟩, by ext; rfl⟩
  else Or.inr ⟨⟨x.val - M, by omega⟩, by ext; simp [Fin.natAdd]; omega⟩
@[simp] theorem zsqrt2Block_ul (A B : Mat M M R) (i j : Fin M) :
    zsqrt2Block A B (Fin.castAdd M i) (Fin.castAdd M j) = A i j := by simp [zsqrt2Block, i.isLt, j.isLt]
@[simp] theorem zsqrt2Block_ur (A B : Mat M M R) (i j : Fin M) :
    zsqrt2Block A B (Fin.castAdd M i) (Fin.natAdd M j) = intCast 2 * B i j := by
  unfold zsqrt2Block
  have hi : (Fin.castAdd M i).val < M := i.isLt
  simp only [hi, show ¬ ((Fin.natAdd M j).val < M) by simp [Fin.natAdd], ↓reduceDIte]
  exact congrArg (fun k => intCast 2 * B ⟨(Fin.castAdd M i).val, hi⟩ k) (by ext; simp [Fin.natAdd])
@[simp] theorem zsqrt2Block_ll (A B : Mat M M R) (i j : Fin M) :
    zsqrt2Block A B (Fin.natAdd M i) (Fin.castAdd M j) = B i j := by
  unfold zsqrt2Block
  simp only [show ¬ ((Fin.natAdd M i).val < M) by simp [Fin.natAdd], j.isLt, Fin.val_castAdd, ↓reduceDIte]
  exact congrArg (fun k => B k ⟨j.val, j.isLt⟩) (by ext; simp [Fin.natAdd])
@[simp] theorem zsqrt2Block_lr (A B : Mat M M R) (i j : Fin M) :
    zsqrt2Block A B (Fin.natAdd M i) (Fin.natAdd M j) = A i j := by
  unfold zsqrt2Block
  have hi : ¬ ((Fin.natAdd M i).val < M) := by simp [Fin.natAdd]
  have hj : ¬ ((Fin.natAdd M j).val < M) := by simp [Fin.natAdd]
  simp only [hi, hj, ↓reduceDIte]
  rw [show (⟨(Fin.natAdd M i).val - M, by omega⟩ : Fin M) = i by ext; simp [Fin.natAdd],
      show (⟨(Fin.natAdd M j).val - M, by omega⟩ : Fin M) = j by ext; simp [Fin.natAdd]]

theorem zsqrt2Block_id : zsqrt2Block (matId M : Mat M M R) (matZero M M) = matId (M + M) := by
  funext r c; unfold zsqrt2Block matId matZero
  by_cases hr : r.val < M <;> by_cases hc : c.val < M <;> simp only [hr, hc, ↓reduceDIte]
  · by_cases hrc : r = c
    · subst hrc; simp
    · simp only [show (⟨r.val, hr⟩ : Fin M) ≠ ⟨c.val, hc⟩ from
        fun e => hrc (Fin.ext (Fin.mk.inj e)), hrc, ↓reduceIte]
  · simp only [show r ≠ c from fun e => by subst e; exact hc hr, ↓reduceIte, mul_zero]
  · simp only [show r ≠ c from fun e => by subst e; exact hr hc, ↓reduceIte]
  · by_cases hrc : r = c
    · subst hrc; simp
    · have hne : (⟨r.val - M, by omega⟩ : Fin M) ≠ ⟨c.val - M, by omega⟩ :=
        fun e => by have := Fin.mk.inj e; exact hrc (Fin.ext (by omega))
      simp only [hne, hrc, ↓reduceIte]

theorem zsqrt2Block_add (A1 B1 A2 B2 : Mat M M R) :
    matAdd (zsqrt2Block A1 B1) (zsqrt2Block A2 B2) =
      zsqrt2Block (matAdd A1 A2) (matAdd B1 B2) := by
  funext r c
  rcases fin_add_or r with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin_add_or c with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [matAdd, zsqrt2Block_ul, zsqrt2Block_ur, zsqrt2Block_ll, zsqrt2Block_lr] <;> poly_ring_r

/-- Multiplicative ring-homomorphism law of `zsqrt2Block`. -/
theorem zsqrt2Block_mul (A1 B1 A2 B2 : Mat M M R) :
    matMul (zsqrt2Block A1 B1) (zsqrt2Block A2 B2) =
      zsqrt2Block
        (matAdd (matMul A1 A2) (matScale (intCast 2) (matMul B1 B2)))
        (matAdd (matMul A1 B2) (matMul B1 A2)) := by
  funext r c
  rcases fin_add_or r with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin_add_or c with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [matMul, matAdd, matScale, finSum_split,
      zsqrt2Block_ul, zsqrt2Block_ur, zsqrt2Block_ll, zsqrt2Block_lr]
  · congr 1; rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)
  · rw [left_distrib]; congr 1 <;>
      (rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r))
  · rw [add_comm]
  · rw [add_comm]; congr 1; rw [← finSum_mul_left]; exact finSum_congr (fun _ => by poly_ring_r)

end ZSqrt2Block

def twiceGateA {n : Nat} (g : GateCode n) : Mat (2 ^ n) (2 ^ n) Int :=
  if g.isHadamard then matZero (2 ^ n) (2 ^ n) else matScale 2 (gateIntMat g)
def twiceGateB {n : Nat} (g : GateCode n) : Mat (2 ^ n) (2 ^ n) Int :=
  if g.isHadamard then gateIntMat g else matZero (2 ^ n) (2 ^ n)
def zsqrt2Eval {M : Nat} (A B : Mat M M Int) : Mat M M DyadicQ :=
  matAdd (intCastMat A) (matScale DyadicQ.sqrt2 (intCastMat B))
theorem twiceGate_eval {n : Nat} (g : GateCode n) :
    zsqrt2Eval (twiceGateA g) (twiceGateB g) = matScale (intCast 2) (evalGateMat g) := by
  funext i j; cases hg : g.isHadamard with
  | false =>
      simp only [zsqrt2Eval, twiceGateA, twiceGateB, evalGateMat, hg, Bool.false_eq_true,
        ↓reduceIte, matAdd, matScale, matZero, intCastMat, intCast_zero, mul_zero, add_zero,
        intCast_mul, one_mul]
  | true =>
      simp only [zsqrt2Eval, twiceGateA, twiceGateB, evalGateMat, hg, ↓reduceIte,
        matAdd, matScale, matZero, intCastMat, intCast_zero, zero_add]
      rw [← mul_assoc, DyadicQ.two_mul_invSqrt2_eq_sqrt2]
def twiceCircuitAB {n : Nat} : CircuitCode n → Mat (2 ^ n) (2 ^ n) Int × Mat (2 ^ n) (2 ^ n) Int
  | [] => (matId (2 ^ n), matZero (2 ^ n) (2 ^ n))
  | g :: gs =>
      let p := twiceCircuitAB gs
      (matAdd (matMul p.1 (twiceGateA g)) (matScale 2 (matMul p.2 (twiceGateB g))),
       matAdd (matMul p.1 (twiceGateB g)) (matMul p.2 (twiceGateA g)))
theorem twiceCircuitAB_eval {n : Nat} (c : CircuitCode n) :
    zsqrt2Eval (twiceCircuitAB c).1 (twiceCircuitAB c).2 =
      matScale (intCast ((2 ^ c.length : Nat) : Int)) (evalCircuitMat c) := by
  induction c with
  | nil =>
      funext i j; simp [twiceCircuitAB, zsqrt2Eval, evalCircuitMat, matAdd, matScale,
        intCastMat_id, intCast_one, one_mul]; exact add_zero _
  | cons g gs ih =>
      have hmul : ∀ (A1 B1 A2 B2 : Mat (2 ^ n) (2 ^ n) Int),
          matMul (zsqrt2Eval A1 B1) (zsqrt2Eval A2 B2) =
            zsqrt2Eval (matAdd (matMul A1 A2) (matScale 2 (matMul B1 B2)))
              (matAdd (matMul A1 B2) (matMul B1 A2)) := by
        intro A1 B1 A2 B2; funext i j
        simp only [zsqrt2Eval, matMul, matAdd, matScale, intCastMat,
          intCast_add, intCast_mul, finSum_intCast]
        rw [← finSum_add, ← finSum_mul_left, ← finSum_add, ← finSum_mul_left, ← finSum_add]
        apply finSum_congr; intro l
        rw [← DyadicQ.sqrt2_sq]; poly_ring_r
      simp only [twiceCircuitAB, List.length_cons, evalCircuitMat]
      rw [← hmul, ih, twiceGate_eval, matMul_scale_left, matMul_scale_right]
      funext i j; simp only [matScale, Nat.pow_succ, Int.natCast_mul, intCast_mul]
      have h2 : (intCast ((2 : Nat) : Int) : DyadicQ) = intCast 2 := rfl
      rw [h2]; poly_ring_r

private theorem twiceCircuitAB_disjoint {n : Nat} (c : CircuitCode n) :
    (twiceCircuitAB c).2 = matZero (2 ^ n) (2 ^ n) ∨
      (twiceCircuitAB c).1 = matZero (2 ^ n) (2 ^ n) := by
  induction c with
  | nil => exact Or.inl rfl
  | cons g gs ih =>
      have hadd0 : ∀ M : Mat (2 ^ n) (2 ^ n) Int, matAdd M (matZero _ _) = M :=
        fun _ => funext (fun _ => funext (fun _ => Int.add_zero _))
      have h0add : ∀ M : Mat (2 ^ n) (2 ^ n) Int, matAdd (matZero _ _) M = M :=
        fun _ => funext (fun _ => funext (fun _ => Int.zero_add _))
      have hsc0 : matScale (2 : Int) (matZero (2 ^ n) (2 ^ n)) = matZero _ _ := rfl
      simp only [twiceCircuitAB]
      rcases ih with hB | hA <;> cases hg : g.isHadamard
      · left; simp [twiceGateB, hg, hB, matMul_zero_right, matMul_zero_left, hadd0]
      · right; simp [twiceGateA, hg, hB, matMul_zero_right, matMul_zero_left, hsc0, hadd0]
      · right; simp [twiceGateB, hg, hA, matMul_zero_left, matMul_zero_right, hsc0, h0add]
      · left; simp [twiceGateA, hg, hA, matMul_zero_left, matMul_zero_right, h0add]

/-- Uniform `4^{c.length}` Born-probability formula: `4^T * (evalCircuitMat c x y)^2 = A^2 + 2 B^2`. -/
theorem evalCircuitMat_4pow_sq_eq_zsqrt2 {n : Nat} (c : CircuitCode n) (x y : Fin (2 ^ n)) :
    let A := (twiceCircuitAB c).1 x y
    let B := (twiceCircuitAB c).2 x y
    (intCast ((4 ^ c.length : Nat) : Int) : DyadicQ) *
        (evalCircuitMat c x y * evalCircuitMat c x y) =
      intCast (A * A + 2 * (B * B)) := by
  dsimp only
  have heval := congrFun (congrFun (twiceCircuitAB_eval c) x) y
  simp only [zsqrt2Eval, matAdd, matScale, intCastMat] at heval
  have h4 : ((4 ^ c.length : Nat) : Int) =
      ((2 ^ c.length : Nat) : Int) * ((2 ^ c.length : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.mul_pow]
  have hsq : (intCast ((4 ^ c.length : Nat) : Int) : DyadicQ) *
      (evalCircuitMat c x y * evalCircuitMat c x y) =
      (intCast ((2 ^ c.length : Nat) : Int) * evalCircuitMat c x y) *
        (intCast ((2 ^ c.length : Nat) : Int) * evalCircuitMat c x y) := by
    rw [h4, intCast_mul]; poly_ring_r
  rw [hsq, ← heval]
  rcases twiceCircuitAB_disjoint c with hB | hA
  · rw [hB]; simp only [matZero, intCast_zero, mul_zero, add_zero, intCast_mul]
  · rw [hA]; simp only [matZero, intCast_zero, zero_add, Int.zero_mul, intCast_mul]
    rw [← DyadicQ.sqrt2_sq]; poly_ring_r

/-! ### Section 6: General Cofactor/Adjugate Theorem & Layered Bi-Diagonal Cramer Reduction -/

section CofactorAdjugate
variable {R : Type} [CommRingOps R]
private theorem altSign_succ' (n : Nat) : (altSign (n + 1) : R) = -altSign n := by
  unfold altSign; rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h, show (n + 1) % 2 ≠ 0 by omega]
  · simp [show n % 2 ≠ 0 by omega, show (n + 1) % 2 = 0 by omega, neg_neg]
theorem altSign_add (a b : Nat) : (altSign (a + b) : R) = altSign a * altSign b := by
  induction b with
  | zero => simp [altSign, mul_one]
  | succ b ih => rw [Nat.add_succ, altSign_succ', ih, altSign_succ']; poly_ring_r
theorem altSign_sq (a : Nat) : (altSign a : R) * altSign a = 1 := by
  induction a with
  | zero => exact one_mul 1
  | succ a ih => rw [altSign_succ', neg_mul_neg, ih]
theorem matDet_lowerTriangular_unit : {N : Nat} → (L : Mat N N R) →
    (∀ i : Fin N, L i i = 1) → (∀ i j : Fin N, i.val < j.val → L i j = 0) → matDet L = 1
  | 0, _, _, _ => rfl
  | n + 1, L, hdiag, hupper => by
      unfold matDet; rw [finSum_succ, hdiag 0]
      have herase : matDet (eraseRowCol L 0 0) = 1 :=
        matDet_lowerTriangular_unit (eraseRowCol L 0 0)
          (fun i => by simp [eraseRowCol, skipIdx_zero, hdiag i.succ])
          (fun i j hij => by
            simp only [eraseRowCol, skipIdx_zero]; exact hupper i.succ j.succ (Nat.succ_lt_succ hij))
      have htail : finSum (fun k : Fin n =>
          altSign k.succ.val * L 0 k.succ * matDet (eraseRowCol L 0 k.succ)) = 0 :=
        finSum_eq_zero (fun k => by rw [hupper 0 k.succ (Nat.succ_pos k.val), mul_zero, zero_mul])
      rw [herase, htail]; change (1 : R) * 1 * 1 + 0 = 1; poly_ring_r
private theorem skipIdx_ne_self {n : Nat} (c : Fin (n + 1)) (i : Fin n) : skipIdx c i ≠ c := by
  unfold skipIdx; intro h; have hv := congrArg Fin.val h
  by_cases hi : i.val < c.val <;> simp only [hi, ↓reduceIte] at hv <;> omega
private theorem skipIdx_dualIdx_eq {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    skipIdx (skipIdx j q) (dualIdx j q) = j := by
  unfold skipIdx dualIdx; by_cases h : q.val < j.val <;> simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [show ¬ (j.val - 1 < q.val) by omega, ↓reduceIte]; ext; dsimp only; omega
  · simp only [show j.val < q.val + 1 by omega, ↓reduceIte]
private theorem dualIdx_invol {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    dualIdx (skipIdx j q) (dualIdx j q) = q := by
  unfold skipIdx dualIdx; by_cases h : q.val < j.val <;> simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [show ¬ (j.val - 1 < q.val) by omega, ↓reduceDIte]
  · simp only [show j.val < q.val + 1 by omega, ↓reduceDIte]; ext; dsimp only; omega
private theorem dualIdx_lt_iff' {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (dualIdx j q).val < (skipIdx j q).val ↔ ¬ (q.val < j.val) := by
  have := j.isLt; have := q.isLt; unfold skipIdx dualIdx
  by_cases h : q.val < j.val
  · conv => lhs; simp only [h, ↓reduceIte, ↓reduceDIte]
    change j.val - 1 < q.val ↔ ¬ (q.val < j.val); constructor <;> intro <;> omega
  · conv => lhs; simp only [h, ↓reduceIte, ↓reduceDIte]
    change j.val < q.val + 1 ↔ ¬ (q.val < j.val); constructor <;> intro <;> omega
private theorem skipIdx_comm2 {m' : Nat} (j : Fin (m' + 2)) (q : Fin (m' + 1)) (b : Fin m') :
    skipIdx j (skipIdx q b) = skipIdx (skipIdx j q) (skipIdx (dualIdx j q) b) := by
  unfold skipIdx dualIdx
  by_cases hqj : q.val < j.val <;> by_cases hbq : b.val < q.val <;>
    simp only [hqj, hbq, ↓reduceIte, ↓reduceDIte]
  · simp only [show b.val < j.val by omega, show b.val < j.val - 1 by omega, hbq, ↓reduceIte]
  · by_cases hbj : b.val + 1 < j.val
    · simp only [hbj, show b.val < j.val - 1 by omega, hbq, ↓reduceIte]
    · simp only [hbj, show ¬ (b.val < j.val - 1) by omega, show ¬ (b.val + 1 < q.val) by omega, ↓reduceIte]
  · by_cases hbj : b.val < j.val
    · simp only [hbj, show b.val < q.val + 1 by omega, ↓reduceIte]
    · simp only [hbj, show b.val + 1 < q.val + 1 by omega, ↓reduceIte]
  · simp only [show ¬ (b.val + 1 < j.val) by omega, show ¬ (b.val < j.val) by omega,
      show ¬ (b.val + 1 < q.val + 1) by omega, ↓reduceIte]
private theorem altSign_dual_neg {m : Nat} (j : Fin (m + 1)) (q : Fin m) :
    (altSign (skipIdx j q).val * altSign (dualIdx j q).val : R) =
      -(altSign j.val * altSign q.val) := by
  unfold skipIdx dualIdx; by_cases h : q.val < j.val <;> simp only [h, ↓reduceIte, ↓reduceDIte]
  · conv => rhs; rw [show j.val = (j.val - 1) + 1 by omega, altSign_succ']
    poly_ring_r
  · rw [altSign_succ']; poly_ring_r

private theorem finSum_dual_invol {m : Nat} (G : Fin (m + 1) → Fin m → R) :
    finSum (fun j : Fin (m + 1) => finSum (fun q : Fin m => G (skipIdx j q) (dualIdx j q))) =
      finSum (fun k : Fin (m + 1) => finSum (fun p : Fin m => G k p)) := by
  rcases m with _ | m'
  · simp [finSum]
  · have hm : 0 < m' + 1 := Nat.succ_pos m'
    let inv := fun idx : Fin ((m' + 2) * (m' + 1)) =>
      let pq := decodePair hm idx; encodePair (skipIdx pq.1 pq.2, dualIdx pq.1 pq.2)
    have hinv : ∀ idx, inv (inv idx) = idx := fun idx => by
      dsimp only [inv]
      rw [decodePair_encodePair hm, skipIdx_dualIdx_eq, dualIdx_invol, encodePair_decodePair hm]
    let P : Perm ((m' + 2) * (m' + 1)) := ⟨inv, inv, hinv, hinv⟩
    have h1 := finSum_prod_equiv (fun a b => encodePair (a, b)) (decodePair hm)
      (fun a b => decodePair_encodePair hm (a, b)) (encodePair_decodePair hm)
      (fun idx => let pq := decodePair hm idx; G pq.1 pq.2)
    have h2 := finSum_prod_equiv (fun a b => encodePair (a, b)) (decodePair hm)
      (fun a b => decodePair_encodePair hm (a, b)) (encodePair_decodePair hm)
      (fun idx => let pq := decodePair hm (P.toFun idx); G pq.1 pq.2)
    have hp := finSum_perm P (fun idx => let pq := decodePair hm idx; G pq.1 pq.2)
    rw [h1, h2] at hp; simpa only [P, inv, decodePair_encodePair hm] using hp

private def swapRow01 {m : Nat} (M : Mat (m + 2) (m + 2) R) : Mat (m + 2) (m + 2) R :=
  Fin.cases (M 1) (Fin.cases (M 0) (fun r => M r.succ.succ))
private theorem matDet_expand01 {m : Nat} (M : Mat (m + 2) (m + 2) R) :
    matDet M = finSum (fun j : Fin (m + 2) => finSum (fun q : Fin (m + 1) =>
      altSign j.val * altSign q.val * M 0 j * M 1 (skipIdx j q) *
        matDet (eraseRowCol (eraseRowCol M 0 j) 0 q))) := by
  conv => lhs; unfold matDet
  apply finSum_congr; intro j; conv => lhs; arg 2; unfold matDet
  rw [← finSum_mul_left]; apply finSum_congr; intro q
  rw [show eraseRowCol M 0 j 0 q = M 1 (skipIdx j q) from rfl]; poly_ring_r
omit [CommRingOps R] in
private theorem erase01_comm {m : Nat} (M : Mat (m + 2) (m + 2) R)
    (j : Fin (m + 2)) (q : Fin (m + 1)) :
    eraseRowCol (eraseRowCol M 0 (skipIdx j q)) 0 (dualIdx j q) =
      eraseRowCol (eraseRowCol M 0 j) 0 q := by
  funext a b; simp only [eraseRowCol, skipIdx_zero]; rw [← skipIdx_comm2 j q b]
private theorem matDet_swapRow01 {m : Nat} (M : Mat (m + 2) (m + 2) R) :
    matDet (swapRow01 M) = -matDet M := by
  rw [matDet_expand01 (swapRow01 M), matDet_expand01 M, ← finSum_neg, ← finSum_dual_invol]
  apply finSum_congr; intro j; rw [← finSum_neg]; apply finSum_congr; intro q
  rw [skipIdx_dualIdx_eq,
      show swapRow01 M 0 (skipIdx j q) = M 1 (skipIdx j q) from rfl,
      show swapRow01 M 1 j = M 0 j from rfl,
      show eraseRowCol (eraseRowCol (swapRow01 M) 0 (skipIdx j q)) 0 (dualIdx j q) =
        eraseRowCol (eraseRowCol M 0 j) 0 q by rw [erase01_comm]; rfl]
  calc altSign (skipIdx j q).val * altSign (dualIdx j q).val *
         M 1 (skipIdx j q) * M 0 j * matDet (eraseRowCol (eraseRowCol M 0 j) 0 q)
      = (altSign (skipIdx j q).val * altSign (dualIdx j q).val) *
          (M 0 j * M 1 (skipIdx j q) * matDet (eraseRowCol (eraseRowCol M 0 j) 0 q)) := by poly_ring_r
    _ = _ := by rw [altSign_dual_neg (R := R) j q]; poly_ring_r
private theorem matDet_eq_zero_of_row0_eq_row1 {m : Nat} (M : Mat (m + 2) (m + 2) R)
    (heq : M 0 = M 1) : matDet M = 0 := by
  rw [matDet_expand01 M]
  let term := fun (j : Fin (m + 2)) (q : Fin (m + 1)) =>
    altSign j.val * altSign q.val * M 0 j * M 1 (skipIdx j q) *
      matDet (eraseRowCol (eraseRowCol M 0 j) 0 q)
  have hsplit : finSum (fun j => finSum (fun q => term j q)) =
      finSum (fun j => finSum (fun q => if q.val < j.val then term j q else 0)) +
      finSum (fun j => finSum (fun q => if ¬ (q.val < j.val) then term j q else 0)) := by
    rw [← finSum_add]; apply finSum_congr; intro j; rw [← finSum_add]; apply finSum_congr; intro q
    by_cases hlt : q.val < j.val <;> simp [hlt, add_zero, zero_add]
  change finSum (fun j => finSum (fun q => term j q)) = 0
  rw [hsplit, ← finSum_dual_invol (fun k p => if ¬ (p.val < k.val) then term k p else 0)]
  have hneg : ∀ (j : Fin (m + 2)) (q : Fin (m + 1)),
      (if ¬ ((dualIdx j q).val < (skipIdx j q).val) then term (skipIdx j q) (dualIdx j q) else 0) =
      -(if q.val < j.val then term j q else 0) := by
    intro j q; by_cases hlt : q.val < j.val
    · have hd : ¬ ((dualIdx j q).val < (skipIdx j q).val) := fun hc => (dualIdx_lt_iff' j q).mp hc hlt
      simp only [hlt, hd, ↓reduceIte]; dsimp only [term]
      rw [skipIdx_dualIdx_eq, erase01_comm, ← heq]
      calc altSign (skipIdx j q).val * altSign (dualIdx j q).val *
             M 0 (skipIdx j q) * M 0 j * matDet (eraseRowCol (eraseRowCol M 0 j) 0 q)
          = (altSign (skipIdx j q).val * altSign (dualIdx j q).val) *
              (M 0 j * M 0 (skipIdx j q) * matDet (eraseRowCol (eraseRowCol M 0 j) 0 q)) := by poly_ring_r
        _ = _ := by rw [altSign_dual_neg (R := R) j q]; poly_ring_r
    · simp only [hlt, (dualIdx_lt_iff' j q).mpr hlt, not_true_eq_false, ↓reduceIte, neg_zero]
  rw [finSum_congr (fun j => finSum_congr (fun q => hneg j q)),
      finSum_congr (fun _ => finSum_neg _), finSum_neg, add_neg]
private def moveRowToTop {n : Nat} (A : Mat (n + 1) (n + 1) R) (i : Fin (n + 1)) :
    Mat (n + 1) (n + 1) R := Fin.cases (A i) (fun r => A (skipIdx i r))
private theorem matDet_moveRowToTop : {n : Nat} → (A : Mat (n + 1) (n + 1) R) →
    (i : Fin (n + 1)) → matDet (moveRowToTop A i) = altSign i.val * matDet A
  | n, A, i => by
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [show moveRowToTop A 0 = A from
          funext (fun r => funext (fun _ => Fin.cases rfl (fun k => by simp [moveRowToTop, skipIdx_zero]) r))]
        show matDet A = 1 * matDet A; exact (one_mul _).symm
      · cases n with
        | zero => exact i'.elim0
        | succ m =>
            let C := swapRow01 (moveRowToTop A i'.succ)
            have hswap : swapRow01 C = moveRowToTop A i'.succ :=
              funext (fun r => funext (fun _ => Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) r))
            have hC : matDet C = altSign i'.val * matDet A := by
              unfold matDet; rw [← finSum_mul_left]; apply finSum_congr; intro j
              have hC0 : C 0 j = A 0 j := by
                change A (skipIdx i'.succ 0) j = A 0 j; rw [skipIdx_succ_zero]
              have her : eraseRowCol C 0 j = moveRowToTop (eraseRowCol A 0 j) i' := by
                funext a b; refine Fin.cases rfl (fun r => ?_) a
                change A (skipIdx i'.succ r.succ) (skipIdx j b) = _; rw [skipIdx_succ_succ]; rfl
              rw [hC0, her, matDet_moveRowToTop (eraseRowCol A 0 j) i']; poly_ring_r
            rw [← hswap, matDet_swapRow01, hC, Fin.val_succ, altSign_succ']; poly_ring_r

theorem matDet_eq_zero_of_row_eq {n : Nat} (A : Mat (n + 1) (n + 1) R)
    {r i : Fin (n + 1)} (hne : r ≠ i) (heq : A r = A i) : matDet A = 0 := by
  cases n with
  | zero => exact absurd (by ext; omega : r = i) hne
  | succ m =>
      have hv : r.val ≠ i.val := fun h => hne (Fin.ext h)
      let r0 : Fin (m + 1) :=
        if hr : r.val < i.val then ⟨r.val, by omega⟩ else ⟨r.val - 1, by have := r.isLt; omega⟩
      have hskip : skipIdx i r0 = r := by
        unfold skipIdx r0
        by_cases hr : r.val < i.val <;> simp only [hr, ↓reduceDIte, ↓reduceIte]
        simp only [show ¬ (r.val - 1 < i.val) by omega, ↓reduceIte]; ext; dsimp only; omega
      let B := moveRowToTop A i
      let D : Mat (m + 2) (m + 2) R :=
        Fin.cases (B 0) (Fin.cases (B r0.succ) (fun x : Fin m => B (skipIdx r0 x).succ))
      have hDB : matDet D = altSign r0.val * matDet B := by
        unfold matDet; rw [← finSum_mul_left]; apply finSum_congr; intro j
        have her : eraseRowCol D 0 j = moveRowToTop (eraseRowCol B 0 j) r0 :=
          funext (fun a => funext (fun _ => Fin.cases rfl (fun _ => rfl) a))
        rw [show D 0 j = B 0 j from rfl, her, matDet_moveRowToTop (eraseRowCol B 0 j) r0]; poly_ring_r
      have hD0 : matDet D = 0 := matDet_eq_zero_of_row0_eq_row1 D
        (funext (fun col => by change A i col = A (skipIdx i r0) col; rw [hskip, heq]))
      have hB0 : matDet B = 0 := by
        calc matDet B = (altSign r0.val * altSign r0.val) * matDet B := by rw [altSign_sq, one_mul]
          _ = altSign r0.val * matDet D := by rw [hDB]; poly_ring_r
          _ = 0 := by rw [hD0, mul_zero]
      calc matDet A = (altSign i.val * altSign i.val) * matDet A := by rw [altSign_sq, one_mul]
        _ = altSign i.val * matDet B := by rw [matDet_moveRowToTop A i]; poly_ring_r
        _ = 0 := by rw [hB0, mul_zero]

def cofactor {n : Nat} {R : Type} [Zero R] [One R] [Add R] [Neg R] [Mul R]
    (A : Mat (n + 1) (n + 1) R) (i j : Fin (n + 1)) : R :=
  altSign (i.val + j.val) * matDet (eraseRowCol A i j)
def adjugate {R : Type} [Zero R] [One R] [Add R] [Neg R] [Mul R] : {N : Nat} → Mat N N R → Mat N N R
  | 0, _ => matZero 0 0
  | _ + 1, A => fun j i => cofactor A i j

/-- **General Laplace Cofactor/Adjugate Identity**: `A * adjugate(A) = det(A) • I_N`. -/
theorem matMul_adjugate_right : {N : Nat} → (A : Mat N N R) →
    matMul A (adjugate A) = matScale (matDet A) (matId N)
  | 0, _ => funext (fun r => r.elim0)
  | n + 1, A => by
      funext r i
      let A' : Mat (n + 1) (n + 1) R := fun row col => if row = i then A r col else A row col
      have htop : altSign i.val * matDet (moveRowToTop A' i) = (matMul A (adjugate A)) r i := by
        unfold matDet; rw [← finSum_mul_left]; simp only [matMul, adjugate, cofactor]
        apply finSum_congr; intro j
        have her : eraseRowCol (moveRowToTop A' i) 0 j = eraseRowCol A i j := by
          funext a b; simp only [eraseRowCol, skipIdx_zero, moveRowToTop, Fin.cases_succ, A']
          simp only [skipIdx_ne_self i a, ↓reduceIte]
        rw [show moveRowToTop A' i 0 j = A r j by simp [moveRowToTop, A'], her, altSign_add]; poly_ring_r
      rw [← htop, matDet_moveRowToTop A' i, ← mul_assoc, altSign_sq, one_mul]
      simp only [matScale, matId]
      by_cases hri : r = i
      · subst hri
        rw [show A' = A from funext (fun row => funext (fun _ => by by_cases h : row = r <;> simp [A', h]))]
        simp [mul_one]
      · simp only [hri, ↓reduceIte, mul_zero]
        exact matDet_eq_zero_of_row_eq A' hri (funext (fun _ => by simp [A']))
theorem cramer_unit_det_inv_eq_adjugate {N : Nat} {A B : Mat N N R}
    (hBA : matMul B A = matId N) (hdet : matDet A = 1) : B = adjugate A := by
  have hadj := matMul_adjugate_right A
  rw [hdet, show matScale (1 : R) (matId N) = matId N from
    funext (fun _ => funext (fun _ => one_mul _))] at hadj
  calc B = matMul B (matId N) := (matMul_id_right B).symm
    _ = matMul B (matMul A (adjugate A)) := by rw [hadj]
    _ = matMul (matMul B A) (adjugate A) := (matMul_assoc B A (adjugate A)).symm
    _ = adjugate A := by rw [hBA, matMul_id_left]
theorem cramer_unit_det_entry {n : Nat} {A B : Mat (n + 1) (n + 1) R}
    (hBA : matMul B A = matId (n + 1)) (hdet : matDet A = 1) (r c : Fin (n + 1)) :
    B r c = altSign (c.val + r.val) * matDet (eraseRowCol A c r) := by
  rw [cramer_unit_det_inv_eq_adjugate hBA hdet]; rfl
end CofactorAdjugate

/-! #### Block Matrices, Iterated Matrix Products, & Layered Bi-Diagonal Cramer Reduction -/

def blockIdx {B M : Nat} (b : Fin B) (i : Fin M) : Fin (B * M) := encodePair (b, i)
def blockCoord {B M : Nat} (idx : Fin (B * M)) : Fin B × Fin M :=
  decodePair (by cases M with | zero => exact absurd idx.isLt (by simp) | succ m => exact Nat.succ_pos m) idx
theorem blockCoord_blockIdx {B M : Nat} (b : Fin B) (i : Fin M) :
    blockCoord (blockIdx b i) = (b, i) :=
  decodePair_encodePair (by cases M with | zero => exact i.elim0 | succ m => exact Nat.succ_pos m) (b, i)
theorem blockIdx_blockCoord {B M : Nat} (idx : Fin (B * M)) :
    blockIdx (blockCoord idx).1 (blockCoord idx).2 = idx :=
  encodePair_decodePair
    (by cases M with | zero => exact absurd idx.isLt (by simp) | succ m => exact Nat.succ_pos m) idx
theorem blockIdx_injective {B M : Nat} {b1 b2 : Fin B} {i1 i2 : Fin M}
    (h : blockIdx b1 i1 = blockIdx b2 i2) : b1 = b2 ∧ i1 = i2 := by
  have hu := congrArg blockCoord h; rw [blockCoord_blockIdx, blockCoord_blockIdx] at hu
  exact ⟨Prod.mk.inj hu |>.1, Prod.mk.inj hu |>.2⟩
def ofBlocks {B M : Nat} {R : Type} (F : Fin B → Fin B → Mat M M R) : Mat (B * M) (B * M) R :=
  fun r c => F (blockCoord r).1 (blockCoord c).1 (blockCoord r).2 (blockCoord c).2
@[simp] theorem ofBlocks_blockIdx {B M : Nat} {R : Type}
    (F : Fin B → Fin B → Mat M M R) (a c : Fin B) (i j : Fin M) :
    ofBlocks F (blockIdx a i) (blockIdx c j) = F a c i j := by simp only [ofBlocks, blockCoord_blockIdx]

section BiDiagonalCramer
variable {R : Type} [CommRingOps R]
theorem finSum_blockIdx {B M : Nat} (f : Fin (B * M) → R) :
    finSum f = finSum (fun b : Fin B => finSum (fun i : Fin M => f (blockIdx b i))) :=
  finSum_prod_equiv blockIdx blockCoord blockCoord_blockIdx blockIdx_blockCoord f
theorem ofBlocks_mul_entry {B M : Nat} (F H : Fin B → Fin B → Mat M M R)
    (a c : Fin B) (i j : Fin M) :
    matMul (ofBlocks F) (ofBlocks H) (blockIdx a i) (blockIdx c j) =
      finSum (fun b : Fin B => matMul (F a b) (H b c) i j) := by
  simp only [matMul]; rw [finSum_blockIdx]
  exact finSum_congr (fun _ => finSum_congr (fun _ => by rw [ofBlocks_blockIdx, ofBlocks_blockIdx]))

def rangeProd {T M : Nat} (G : Fin T → Mat M M R) (s : Nat) : (t : Nat) → t ≤ T → Mat M M R
  | 0, _ => matId M
  | t' + 1, ht =>
      if s ≤ t' then matMul (G ⟨t', Nat.lt_of_succ_le ht⟩) (rangeProd G s t' (Nat.le_of_succ_le ht))
      else matId M
def fullIteratedProd {T M : Nat} (G : Fin T → Mat M M R) : Mat M M R := rangeProd G 0 T (Nat.le_refl T)
@[simp] theorem rangeProd_self {T M : Nat} (G : Fin T → Mat M M R) (t : Nat) (ht : t ≤ T) :
    rangeProd G t t ht = matId M := by
  cases t with
  | zero => rfl
  | succ t' => simp [rangeProd, show ¬ (t' + 1 ≤ t') by omega]
theorem rangeProd_step_left {T M : Nat} (G : Fin T → Mat M M R)
    {s t' : Nat} (hle : s ≤ t') (ht : t' + 1 ≤ T) :
    rangeProd G s (t' + 1) ht =
      matMul (G ⟨t', Nat.lt_of_succ_le ht⟩) (rangeProd G s t' (Nat.le_of_succ_le ht)) := by
  simp [rangeProd, hle]
theorem rangeProd_step_right {T M : Nat} (G : Fin T → Mat M M R) :
    ∀ {s t : Nat} (hlt : s < t) (ht : t ≤ T),
      rangeProd G s t ht = matMul (rangeProd G (s + 1) t ht) (G ⟨s, Nat.lt_of_lt_of_le hlt ht⟩)
  | _, 0, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | s, t' + 1, hlt, ht => by
      by_cases heq : s = t'
      · subst heq
        rw [rangeProd_step_left G (Nat.le_refl s) ht, rangeProd_self, rangeProd_self,
          matMul_id_left, matMul_id_right]
      · have hlt' : s < t' := by omega
        rw [rangeProd_step_left G (Nat.le_of_lt hlt') ht, rangeProd_step_left G hlt' ht,
          rangeProd_step_right G hlt' (Nat.le_of_succ_le ht), matMul_assoc]

def bidiagBlock {T M : Nat} (G : Fin T → Mat M M R) (a b : Fin (T + 1)) : Mat M M R :=
  if a.val = b.val then matId M
  else if h : a.val = b.val + 1 then matNeg (G ⟨b.val, by omega⟩)
  else matZero M M
def bidiagMat {T M : Nat} (G : Fin T → Mat M M R) : Mat ((T + 1) * M) ((T + 1) * M) R :=
  ofBlocks (bidiagBlock G)
def bidiagInvBlock {T M : Nat} (G : Fin T → Mat M M R) (a b : Fin (T + 1)) : Mat M M R :=
  if b.val ≤ a.val then rangeProd G b.val a.val (Nat.le_of_lt_succ a.isLt) else matZero M M
def bidiagInv {T M : Nat} (G : Fin T → Mat M M R) : Mat ((T + 1) * M) ((T + 1) * M) R :=
  ofBlocks (bidiagInvBlock G)
theorem bidiagInv_bottomLeft_eq_iteratedProd {T M : Nat} (G : Fin T → Mat M M R) (i j : Fin M) :
    bidiagInv G (blockIdx (Fin.last T) i) (blockIdx ⟨0, Nat.succ_pos T⟩ j) =
      fullIteratedProd G i j := by simp [bidiagInv, bidiagInvBlock, fullIteratedProd]

theorem bidiag_det_eq_one {T M : Nat} (G : Fin T → Mat M M R) : matDet (bidiagMat G) = 1 := by
  apply matDet_lowerTriangular_unit
  · intro idx; rw [← blockIdx_blockCoord idx, bidiagMat, ofBlocks_blockIdx]; simp [bidiagBlock, matId]
  · intro r c hlt
    have hr := blockIdx_blockCoord r; have hc := blockIdx_blockCoord c
    have hval_r : r.val = (blockCoord r).1.val * M + (blockCoord r).2.val := by
      simpa [blockIdx, encodePair] using congrArg Fin.val hr.symm
    have hval_c : c.val = (blockCoord c).1.val * M + (blockCoord c).2.val := by
      simpa [blockIdx, encodePair] using congrArg Fin.val hc.symm
    rw [← hr, ← hc, bidiagMat, ofBlocks_blockIdx]
    generalize (blockCoord r).1 = a at hval_r ⊢; generalize (blockCoord r).2 = i at hval_r ⊢
    generalize (blockCoord c).1 = b at hval_c ⊢; generalize (blockCoord c).2 = j at hval_c ⊢
    have hab : a.val ≤ b.val := Nat.le_of_not_gt (fun hgt => by
      have hgt' : b.val + 1 ≤ a.val := hgt
      have hm := Nat.mul_le_mul_right M hgt'; rw [Nat.add_mul, Nat.one_mul] at hm
      have := j.isLt; omega)
    by_cases heq : a.val = b.val
    · have hij : i ≠ j := fun e => by rw [hval_r, hval_c, heq, e] at hlt; exact Nat.lt_irrefl _ hlt
      simp only [bidiagBlock, heq, ↓reduceIte, matId, hij]
    · simp only [bidiagBlock, heq, show a.val ≠ b.val + 1 by omega, ↓reduceIte, ↓reduceDIte, matZero]

/-- **Bi-Diagonal Two-Sided Inverse Theorem**: `L(G) * L_inv(G) = I ∧ L_inv(G) * L(G) = I`. -/
theorem bidiag_mul_lowerInverse_eq_id {T M : Nat} (G : Fin T → Mat M M R) :
    matMul (bidiagMat G) (bidiagInv G) = matId ((T + 1) * M) ∧
    matMul (bidiagInv G) (bidiagMat G) = matId ((T + 1) * M) := by
  have hRight : matMul (bidiagInv G) (bidiagMat G) = matId ((T + 1) * M) := by
    funext r s; rw [← blockIdx_blockCoord r, ← blockIdx_blockCoord s]
    generalize (blockCoord r).1 = a; generalize (blockCoord r).2 = i
    generalize (blockCoord s).1 = c; generalize (blockCoord s).2 = j
    rw [bidiagMat, bidiagInv, ofBlocks_mul_entry]
    have hid : matId ((T + 1) * M) (blockIdx a i) (blockIdx c j) =
        (if a = c then (matId M i j : R) else 0) := by
      simp only [matId]
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hne : blockIdx a i ≠ blockIdx a j := fun h => hij (blockIdx_injective h).2
          simp only [hne, hij, ↓reduceIte]
      · have hne : blockIdx a i ≠ blockIdx c j := fun h => hac (blockIdx_injective h).1
        simp only [hne, hac, ↓reduceIte]
    rw [hid]
    by_cases hcT : c.val = T
    · rw [finSum_eq_single c (fun b hbc => by
        simp only [bidiagBlock, show b.val ≠ c.val from fun h => hbc (Fin.ext h),
          show b.val ≠ c.val + 1 by have := b.isLt; omega, ↓reduceIte, ↓reduceDIte, matMul_zero_right, matZero])]
      rw [show bidiagBlock G c c = matId M by simp only [bidiagBlock, ↓reduceIte], matMul_id_right]
      by_cases hac : a = c
      · subst hac; simp only [bidiagInvBlock, Nat.le_refl, ↓reduceIte, rangeProd_self]
      · have hnle : ¬ (c.val ≤ a.val) := by
          have : a.val ≠ T := fun h => hac (Fin.ext (h.trans hcT.symm))
          have := a.isLt; omega
        simp only [bidiagInvBlock, hac, hnle, ↓reduceIte, matZero]
    · have hcLt : c.val < T := by have := c.isLt; omega
      let cNext : Fin (T + 1) := ⟨c.val + 1, by omega⟩
      have hne : c ≠ cNext := fun h => by have := congrArg Fin.val h; dsimp [cNext] at this; omega
      rw [finSum_pair_distinct hne (fun b hb1 hb2 => by
        simp only [bidiagBlock, show b.val ≠ c.val from fun h => hb1 (Fin.ext h),
          show b.val ≠ c.val + 1 from fun h => hb2 (Fin.ext h), ↓reduceIte, ↓reduceDIte, matMul_zero_right, matZero])]
      have hbNext : bidiagBlock G cNext c = matNeg (G ⟨c.val, hcLt⟩) := by
        dsimp only [cNext]
        simp only [bidiagBlock, show c.val + 1 ≠ c.val by omega, ↓reduceIte, ↓reduceDIte]
      rw [show bidiagBlock G c c = matId M by simp only [bidiagBlock, ↓reduceIte], hbNext, matMul_id_right]
      have hnegMul : ∀ X : Mat M M R,
          matMul X (matNeg (G ⟨c.val, hcLt⟩)) i j = -(matMul X (G ⟨c.val, hcLt⟩) i j) :=
        fun X => by simp only [matMul, matNeg, ← finSum_neg]; exact finSum_congr (fun _ => mul_neg _ _)
      rw [hnegMul]
      by_cases hac : a = c
      · subst hac; simp only [bidiagInvBlock, Nat.le_refl, show ¬ (cNext.val ≤ a.val) by dsimp [cNext]; omega,
          ↓reduceIte, rangeProd_self, matMul_zero_left, matZero, neg_zero, add_zero]
      · simp only [hac, ↓reduceIte]
        by_cases hca : cNext.val ≤ a.val
        · simp only [bidiagInvBlock, show c.val ≤ a.val by dsimp [cNext] at hca; omega, hca, ↓reduceIte]
          rw [rangeProd_step_right G hca (Nat.le_of_lt_succ a.isLt), add_neg]
        · have hn1 : ¬ (c.val ≤ a.val) := by
            have : a.val ≠ c.val := fun h => hac (Fin.ext h); dsimp [cNext] at hca; omega
          simp only [bidiagInvBlock, hn1, hca, ↓reduceIte, matMul_zero_left, matZero, neg_zero, add_zero]
  refine ⟨?_, hRight⟩
  rw [cramer_unit_det_inv_eq_adjugate hRight (bidiag_det_eq_one G),
    matMul_adjugate_right, bidiag_det_eq_one]
  exact funext (fun _ => funext (fun _ => one_mul _))

/-- **Exact Cramer Bi-Diagonal Iterated-Product Theorem**:
    `(G_{T-1} * ⋯ * G_0)_{i, j}` equals `(-1)^{j + T(m + 1) + i}` times the single minor of
    `bidiagMat G` obtained by erasing row `(0, j)` and column `(T, i)`. -/
theorem bidiag_cramer_iterated_prod {T m : Nat}
    (G : Fin T → Mat (m + 1) (m + 1) R) (i j : Fin (m + 1)) :
    fullIteratedProd G i j =
      altSign (j.val + (T * (m + 1) + i.val)) *
        matDet (eraseRowCol (bidiagMat G)
          (blockIdx ⟨0, Nat.succ_pos T⟩ j)
          (blockIdx (Fin.last T) i)) := by
  have hinv := cramer_unit_det_entry (bidiag_mul_lowerInverse_eq_id G).2 (bidiag_det_eq_one G)
    (blockIdx (Fin.last T) i) (blockIdx ⟨0, Nat.succ_pos T⟩ j)
  rw [bidiagInv_bottomLeft_eq_iteratedProd] at hinv
  have hv0 : (blockIdx (M := m + 1) ⟨0, Nat.succ_pos T⟩ j).val = j.val := by simp [blockIdx, encodePair]
  have hvT : (blockIdx (M := m + 1) (Fin.last T) i).val = T * (m + 1) + i.val := by
    simp [blockIdx, encodePair]
  rwa [hv0, hvT] at hinv

end BiDiagonalCramer

def circuitZSqrt2Blocks {n : Nat} (c : CircuitCode n) :
    Fin c.length → Mat (2 ^ n + 2 ^ n) (2 ^ n + 2 ^ n) Int :=
  fun t => zsqrt2Block (twiceGateA (c.get t)) (twiceGateB (c.get t))

theorem circuitZSqrt2Blocks_iteratedProd {n : Nat} (c : CircuitCode n) :
    fullIteratedProd (circuitZSqrt2Blocks c) =
      zsqrt2Block (twiceCircuitAB c).1 (twiceCircuitAB c).2 := by
  induction c with
  | nil => exact zsqrt2Block_id.symm
  | cons g gs ih =>
      have hstep : fullIteratedProd (circuitZSqrt2Blocks (g :: gs)) =
          matMul (fullIteratedProd (circuitZSqrt2Blocks gs))
            (zsqrt2Block (twiceGateA g) (twiceGateB g)) := by
        unfold fullIteratedProd; simp only [List.length_cons]
        rw [rangeProd_step_right _ (Nat.succ_pos gs.length) (Nat.le_refl _)]
        have hshift : ∀ (t : Nat) (ht : t ≤ gs.length),
            rangeProd (circuitZSqrt2Blocks (g :: gs)) 1 (t + 1) (Nat.succ_le_succ ht) =
              rangeProd (circuitZSqrt2Blocks gs) 0 t ht := by
          intro t ht; induction t with
          | zero => simp [rangeProd]
          | succ t' iht =>
              rw [rangeProd_step_left _ (by omega) (Nat.succ_le_succ ht),
                  rangeProd_step_left _ (Nat.zero_le t') ht, iht (Nat.le_of_succ_le ht)]; rfl
        rw [hshift gs.length (Nat.le_refl _)]; rfl
      rw [hstep, ih, zsqrt2Block_mul]; rfl

def relabelSquareMat {K N : Nat} {R : Type} (h : K = N) (A : Mat N N R) : Mat K K R :=
  fun i j => A (Fin.cast h i) (Fin.cast h j)

theorem relabelSquareMat_iteratedProd {T K N : Nat} {R : Type} [CommRingOps R]
    (h : K = N) (G : Fin T → Mat N N R) (i j : Fin K) :
    fullIteratedProd (fun t => relabelSquareMat h (G t)) i j =
      fullIteratedProd G (Fin.cast h i) (Fin.cast h j) := by subst h; rfl

/-- **End-to-End `BQL → Integer Determinant` Cramer Minor Corollary**:
    Both `Z[√2]` integer components `(A_{x,y}, B_{x,y})` of `2^T • evalCircuitMat c` equal signed
    single `((T + 1)(2^{n+1}) - 1)`-minors of the integer lower-bidiagonal matrix `bidiagMat G`. -/
theorem bql_circuit_cramer_minor {n : Nat} (c : CircuitCode n) (x y : Fin (2 ^ n)) :
    let m := 2 ^ n + 2 ^ n - 1
    let hm : m + 1 = 2 ^ n + 2 ^ n := by have := Nat.two_pow_pos n; omega
    let G : Fin c.length → Mat (m + 1) (m + 1) Int :=
      fun t => relabelSquareMat hm (circuitZSqrt2Blocks c t)
    let ixA : Fin (m + 1) := Fin.cast hm.symm (Fin.castAdd (2 ^ n) x)
    let ixB : Fin (m + 1) := Fin.cast hm.symm (Fin.natAdd (2 ^ n) x)
    let jy  : Fin (m + 1) := Fin.cast hm.symm (Fin.castAdd (2 ^ n) y)
    (twiceCircuitAB c).1 x y =
      altSign (jy.val + (c.length * (m + 1) + ixA.val)) *
        matDet (eraseRowCol (bidiagMat G)
          (blockIdx ⟨0, Nat.succ_pos c.length⟩ jy)
          (blockIdx (Fin.last c.length) ixA)) ∧
    (twiceCircuitAB c).2 x y =
      altSign (jy.val + (c.length * (m + 1) + ixB.val)) *
        matDet (eraseRowCol (bidiagMat G)
          (blockIdx ⟨0, Nat.succ_pos c.length⟩ jy)
          (blockIdx (Fin.last c.length) ixB)) := by
  intro m hm G ixA ixB jy
  have hcast : ∀ u : Fin (2 ^ n + 2 ^ n), Fin.cast hm (Fin.cast hm.symm u) = u :=
    fun _ => Fin.ext rfl
  have hA : fullIteratedProd G ixA jy = (twiceCircuitAB c).1 x y := by
    rw [relabelSquareMat_iteratedProd, hcast, hcast, circuitZSqrt2Blocks_iteratedProd, zsqrt2Block_ul]
  have hB : fullIteratedProd G ixB jy = (twiceCircuitAB c).2 x y := by
    rw [relabelSquareMat_iteratedProd, hcast, hcast, circuitZSqrt2Blocks_iteratedProd, zsqrt2Block_ll]
  constructor
  · rw [← hA, bidiag_cramer_iterated_prod]
  · rw [← hB, bidiag_cramer_iterated_prod]

/-! ### Section 7: Readout Acceptance Numerator as a Sum of Squared Cramer Minors

`twiceCircuitAB_disjoint` shows that, for every circuit, one of the two `Z[√2]` component matrices
of `2^T • evalCircuitMat c` vanishes identically (which one is decided by the parity of the
Hadamard count). Hence every Born weight is `4^{-T} (A^2 + 2 B^2)` with no irrational cross term,
and the acceptance probability on a readout wire is `4^{-T}` times an integer that is a sum of
squared lower-bidiagonal Cramer minors. -/

/-- Inner dimension `m` with `m + 1 = 2^n + 2^n` used by the Cramer bi-diagonal reduction. -/
abbrev bqlCramerDim (n : Nat) : Nat := 2 ^ n + 2 ^ n - 1

theorem bqlCramerDim_succ (n : Nat) : bqlCramerDim n + 1 = 2 ^ n + 2 ^ n := by
  have := Nat.two_pow_pos n; unfold bqlCramerDim; omega

/-- Layer blocks `G_t` of the bi-diagonal matrix (the relabelled `zsqrt2Block` gate images). -/
def bqlCramerBlocks {n : Nat} (c : CircuitCode n) :
    Fin c.length → Mat (bqlCramerDim n + 1) (bqlCramerDim n + 1) Int :=
  fun t => relabelSquareMat (bqlCramerDim_succ n) (circuitZSqrt2Blocks c t)

/-- Cramer minor matrix computing `A_{y, 0}` up to sign: `bidiagMat G` with row `(0, 0^n)` and
    column `(T, y)` erased. -/
def bqlMinorMatA {n : Nat} (c : CircuitCode n) (y : Fin (2 ^ n)) :=
  eraseRowCol (bidiagMat (bqlCramerBlocks c))
    (blockIdx ⟨0, Nat.succ_pos c.length⟩ (Fin.cast (bqlCramerDim_succ n).symm (Fin.castAdd (2 ^ n) (zeroBasis n))))
    (blockIdx (Fin.last c.length) (Fin.cast (bqlCramerDim_succ n).symm (Fin.castAdd (2 ^ n) y)))

/-- Cramer minor matrix computing `B_{y, 0}` up to sign: `bidiagMat G` with row `(0, 0^n)` and
    column `(T, 2^n + y)` erased. -/
def bqlMinorMatB {n : Nat} (c : CircuitCode n) (y : Fin (2 ^ n)) :=
  eraseRowCol (bidiagMat (bqlCramerBlocks c))
    (blockIdx ⟨0, Nat.succ_pos c.length⟩ (Fin.cast (bqlCramerDim_succ n).symm (Fin.castAdd (2 ^ n) (zeroBasis n))))
    (blockIdx (Fin.last c.length) (Fin.cast (bqlCramerDim_succ n).symm (Fin.natAdd (2 ^ n) y)))

/-- Unnormalized integer acceptance numerator `∑_{y : y_q = 1} (A_{y,0}^2 + 2 B_{y,0}^2)`. -/
def bqlAcceptNumerator {n : Nat} (c : CircuitCode n) (q : Fin n) : Int :=
  finSum (fun y : Fin (2 ^ n) =>
    if basisBits y q then
      (twiceCircuitAB c).1 y (zeroBasis n) * (twiceCircuitAB c).1 y (zeroBasis n) +
        2 * ((twiceCircuitAB c).2 y (zeroBasis n) * (twiceCircuitAB c).2 y (zeroBasis n))
    else 0)

theorem twiceCircuitAB_fst_sq_eq_minorA {n : Nat} (c : CircuitCode n) (y : Fin (2 ^ n)) :
    (twiceCircuitAB c).1 y (zeroBasis n) * (twiceCircuitAB c).1 y (zeroBasis n) =
      matDet (bqlMinorMatA c y) * matDet (bqlMinorMatA c y) := by
  have h := (bql_circuit_cramer_minor c y (zeroBasis n)).1
  rw [h]
  calc _ = (altSign _ * altSign _ : Int) * (matDet (bqlMinorMatA c y) * matDet (bqlMinorMatA c y)) := by
          unfold bqlMinorMatA bqlCramerBlocks; poly_ring_r
    _ = _ := by rw [altSign_sq, one_mul]

theorem twiceCircuitAB_snd_sq_eq_minorB {n : Nat} (c : CircuitCode n) (y : Fin (2 ^ n)) :
    (twiceCircuitAB c).2 y (zeroBasis n) * (twiceCircuitAB c).2 y (zeroBasis n) =
      matDet (bqlMinorMatB c y) * matDet (bqlMinorMatB c y) := by
  have h := (bql_circuit_cramer_minor c y (zeroBasis n)).2
  rw [h]
  calc _ = (altSign _ * altSign _ : Int) * (matDet (bqlMinorMatB c y) * matDet (bqlMinorMatB c y)) := by
          unfold bqlMinorMatB bqlCramerBlocks; poly_ring_r
    _ = _ := by rw [altSign_sq, one_mul]

private theorem finSum_int_le_of_le {N : Nat} {f g : Fin N → Int} (h : ∀ i : Fin N, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih => simp only [finSum]; have := ih (fun i => h i.castSucc); have := h (Fin.last N); omega

/-- Full output-column mass: `∑_y (A_{y,0}^2 + 2 B_{y,0}^2) = 4^T` (orthogonality of `evalCircuitMat c`). -/
theorem twiceCircuitAB_col_mass {n : Nat} (c : CircuitCode n) :
    finSum (fun y : Fin (2 ^ n) =>
      (twiceCircuitAB c).1 y (zeroBasis n) * (twiceCircuitAB c).1 y (zeroBasis n) +
        2 * ((twiceCircuitAB c).2 y (zeroBasis n) * (twiceCircuitAB c).2 y (zeroBasis n))) =
      ((4 ^ c.length : Nat) : Int) := by
  apply dyadicQ_intCast_inj
  have horth := congrFun (congrFun (evalCircuitMat_orthogonal c).1 (zeroBasis n)) (zeroBasis n)
  simp only [matMul, transpose, matId, ↓reduceIte] at horth
  rw [finSum_intCast]
  calc finSum (fun y : Fin (2 ^ n) => (intCast
          ((twiceCircuitAB c).1 y (zeroBasis n) * (twiceCircuitAB c).1 y (zeroBasis n) +
            2 * ((twiceCircuitAB c).2 y (zeroBasis n) * (twiceCircuitAB c).2 y (zeroBasis n))) : DyadicQ))
      = finSum (fun y : Fin (2 ^ n) => (intCast ((4 ^ c.length : Nat) : Int) : DyadicQ) *
          (evalCircuitMat c y (zeroBasis n) * evalCircuitMat c y (zeroBasis n))) :=
        finSum_congr (fun y => (evalCircuitMat_4pow_sq_eq_zsqrt2 c y (zeroBasis n)).symm)
    _ = intCast ((4 ^ c.length : Nat) : Int) := by rw [finSum_mul_left, horth, mul_one]

/-- **`PromiseBQL` acceptance numerator as a sum of squared Cramer minors**:
    for every `{H, X, Z, CNOT, Toffoli}` circuit `c` and readout wire `q`,
    `4^T · Pr[q = 1] = ∑_{y_q = 1} (A_{y,0}^2 + 2 B_{y,0}^2)` exactly in `DyadicQ` (no `√2` cross term),
    each `A_{y,0}^2`, `B_{y,0}^2` is the square of a single integer minor of the lower-bidiagonal
    matrix `bidiagMat G`, and the numerator lies in `[0, 4^T]`. The left factor is literally
    `bornAcceptProb c q` of `WhiteBoxForrelation`. -/
theorem bql_circuit_accept_numerator_eq_cramer_minor_sum_sq {n : Nat} (c : CircuitCode n) (q : Fin n) :
    (intCast ((4 ^ c.length : Nat) : Int) : DyadicQ) *
        finSum (fun y : Fin (2 ^ n) =>
          if basisBits y q then evalCircuitMat c y (zeroBasis n) * evalCircuitMat c y (zeroBasis n)
          else 0) =
      intCast (bqlAcceptNumerator c q) ∧
    bqlAcceptNumerator c q =
      finSum (fun y : Fin (2 ^ n) =>
        if basisBits y q then
          matDet (bqlMinorMatA c y) * matDet (bqlMinorMatA c y) +
            2 * (matDet (bqlMinorMatB c y) * matDet (bqlMinorMatB c y))
        else 0) ∧
    0 ≤ bqlAcceptNumerator c q ∧
    bqlAcceptNumerator c q ≤ ((4 ^ c.length : Nat) : Int) := by
  have hnn : ∀ y : Fin (2 ^ n), 0 ≤
      (twiceCircuitAB c).1 y (zeroBasis n) * (twiceCircuitAB c).1 y (zeroBasis n) +
        2 * ((twiceCircuitAB c).2 y (zeroBasis n) * (twiceCircuitAB c).2 y (zeroBasis n)) := fun y => by
    have := int_sq_nonneg ((twiceCircuitAB c).1 y (zeroBasis n))
    have := int_sq_nonneg ((twiceCircuitAB c).2 y (zeroBasis n)); omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← finSum_mul_left, bqlAcceptNumerator, finSum_intCast]
    apply finSum_congr; intro y
    cases basisBits y q
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, intCast_zero]
    · simp only [↓reduceIte]; exact evalCircuitMat_4pow_sq_eq_zsqrt2 c y (zeroBasis n)
  · unfold bqlAcceptNumerator; apply finSum_congr; intro y
    rw [twiceCircuitAB_fst_sq_eq_minorA, twiceCircuitAB_snd_sq_eq_minorB]
  · unfold bqlAcceptNumerator
    exact finSum_int_nonneg (fun y => by
      cases basisBits y q
      · exact Int.le_refl 0
      · exact hnn y)
  · rw [← twiceCircuitAB_col_mass c]; unfold bqlAcceptNumerator
    exact finSum_int_le_of_le (fun y => by
      cases basisBits y q
      · exact hnn y
      · exact Int.le_refl _)

/-! ### Section 8: Order Transfer for the `2/3` vs `1/3` Promise -/

section PromiseOrder
open LinearOrderedCommRing
variable {R : Type} [LinearOrderedCommRing R]

private theorem syn_natCast_nonneg (m : Nat) : le (0 : R) (natCast m) := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih => rw [natCast_succ]; exact Or.inl (add_pos_of_nonneg_of_pos ih zero_lt_one)

private theorem syn_natCast_pos {m : Nat} (hm : 0 < m) : (0 : R) < natCast m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [natCast_succ]; exact add_pos_of_nonneg_of_pos (syn_natCast_nonneg k) zero_lt_one

private theorem syn_le_iff_sub (a b : R) : le a b ↔ le 0 (b - a) := by
  constructor
  · rintro (h | h)
    · exact Or.inl ((sub_pos_iff b a).mpr h)
    · exact Or.inr (by rw [h, sub_self])
  · rintro (h | h)
    · exact Or.inl ((sub_pos_iff b a).mp h)
    · refine Or.inr ?_
      have := sub_add_cancel b a
      rw [← h, zero_add] at this; exact this

private theorem syn_intCast_nonneg_iff (d : Int) : le (0 : R) (intCast d) ↔ 0 ≤ d := by
  cases d with
  | ofNat m => exact ⟨fun _ => Int.natCast_nonneg m, fun _ => syn_natCast_nonneg m⟩
  | negSucc m =>
      refine ⟨fun h => ?_, fun h => absurd h (by intro h'; cases h')⟩
      exfalso
      have hp : (0 : R) < natCast (m + 1) := syn_natCast_pos (Nat.succ_pos m)
      have hn : (-(natCast (m + 1)) : R) < 0 := (neg_pos_iff _).mp (by rw [neg_neg]; exact hp)
      exact lt_irrefl (0 : R) (lt_of_le_of_lt h hn)

private theorem syn_intCast_le_iff (a b : Int) : le (intCast a : R) (intCast b) ↔ a ≤ b := by
  rw [syn_le_iff_sub, ← intCast_sub, syn_intCast_nonneg_iff]; exact Int.sub_nonneg

private theorem syn_le_mul_left_iff {c : R} (hc : 0 < c) (a b : R) : le (c * a) (c * b) ↔ le a b := by
  rw [syn_le_iff_sub (c * a), syn_le_iff_sub a, show c * b - c * a = c * (b - a) by poly_ring_r]
  constructor
  · intro h
    rcases lt_trichotomy 0 (b - a) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exfalso
      have hpos : (0 : R) < c * -(b - a) := mul_pos hc ((neg_pos_iff _).mpr hgt)
      rw [show c * -(b - a) = -(c * (b - a)) by poly_ring_r, neg_pos_iff] at hpos
      exact lt_irrefl (0 : R) (lt_of_le_of_lt h hpos)
  · intro h; exact mul_nonneg (Or.inl hc) h

end PromiseOrder

/-- The `PromiseBQL` thresholds `Pr[q = 1] ≥ 2/3` and `Pr[q = 1] ≤ 1/3` are exactly the integer
    thresholds `3 S ≥ 2 · 4^T` and `3 S ≤ 4^T` on the Cramer-minor numerator `S`. -/
theorem bql_accept_promise_iff_numerator {n : Nat} (c : CircuitCode n) (q : Fin n) :
    let P : DyadicQ := finSum (fun y : Fin (2 ^ n) =>
      if basisBits y q then evalCircuitMat c y (zeroBasis n) * evalCircuitMat c y (zeroBasis n) else 0)
    (LinearOrderedCommRing.le (intCast 2 : DyadicQ) (intCast 3 * P) ↔
      2 * ((4 ^ c.length : Nat) : Int) ≤ 3 * bqlAcceptNumerator c q) ∧
    (LinearOrderedCommRing.le (intCast 3 * P) (1 : DyadicQ) ↔
      3 * bqlAcceptNumerator c q ≤ ((4 ^ c.length : Nat) : Int)) := by
  intro P
  have hS := (bql_circuit_accept_numerator_eq_cramer_minor_sum_sq c q).1
  have hF : (0 : DyadicQ) < intCast ((4 ^ c.length : Nat) : Int) := by
    rw [intCast_ofNat]; exact syn_natCast_pos (Nat.pow_pos (by decide))
  have h3 : (intCast ((4 ^ c.length : Nat) : Int) : DyadicQ) * (intCast 3 * P) =
      intCast (3 * bqlAcceptNumerator c q) := by
    rw [intCast_mul, ← hS]; poly_ring_r
  constructor
  · rw [← syn_le_mul_left_iff hF, h3, ← intCast_mul, syn_intCast_le_iff, Int.mul_comm]
  · rw [← syn_le_mul_left_iff hF, h3, mul_one, syn_intCast_le_iff]

/-! ### Section 9: Catalytic Modular-Determinant Decision Procedure for `PromiseBQL`

A catalytic subroutine computes `det M mod p` into a clean register and returns its catalyst
untouched. Composing it with the Cramer-minor numerator identity yields a procedure that, for each
modulus `p`, computes `S mod p` from the residues of the minors alone, reconstructs `S` by CRT
from moduli whose product exceeds `4^T`, and thresholds `2 S > 4^T`. -/

/-- Contract of a catalytic modular-determinant subroutine with catalyst type `Cat`:
    `(acc, cat) ↦ (det M mod p, cat)`. -/
structure CatalyticModDetSubroutine (Cat : Type) where
  run : {N : Nat} → Mat N N Int → Nat → Int × Cat → Int × Cat
  run_spec : ∀ {N : Nat} (M : Mat N N Int) (p : Nat) (acc : Int) (cat : Cat),
    run M p (acc, cat) = (matDet M % (p : Int), cat)

/-- Inhabitant of the contract: Laplace expansion in clean space, catalyst unused. -/
def CatalyticModDetSubroutine.laplace (Cat : Type) : CatalyticModDetSubroutine Cat where
  run M p st := (matDet M % (p : Int), st.2)
  run_spec _ _ _ _ := rfl

/-- CRT reconstruction contract for moduli `ps`: recovers every `S < ∏ ps` from its residues. -/
structure CRTReconstruction (ps : List Nat) where
  recon : List Int → Nat
  recon_spec : ∀ S : Nat, S < ps.prod → recon (ps.map (fun p : Nat => (S : Int) % (p : Int))) = S

/-- Bounded least witness search: least `k < B` with `pred k`, or `B` if none. -/
def boundedLeast (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | B + 1 =>
      if boundedLeast pred B < B then boundedLeast pred B
      else if pred B then B else B + 1

private theorem boundedLeast_spec (pred : Nat → Bool) (B : Nat) :
    (boundedLeast pred B < B → pred (boundedLeast pred B) = true) ∧
    (∀ k, k < B → pred k = true → boundedLeast pred B ≤ k) ∧ boundedLeast pred B ≤ B := by
  induction B with
  | zero => exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun k hk => absurd hk (Nat.not_lt_zero k),
      Nat.le_refl 0⟩
  | succ B ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [boundedLeast]
      by_cases hb : boundedLeast pred B < B
      · simp only [hb, ↓reduceIte]
        refine ⟨fun _ => h1 hb, fun k hk hp => ?_, by omega⟩
        by_cases hkB : k < B
        · exact h2 k hkB hp
        · omega
      · simp only [hb, ↓reduceIte]
        cases hpB : pred B
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => absurd h (Nat.lt_irrefl _), fun k hk hp => ?_, Nat.le_refl _⟩
          by_cases hkB : k < B
          · have := h2 k hkB hp; omega
          · have hk' : k = B := by omega
            rw [hk', hpB] at hp; exact absurd hp (by decide)
        · simp only [↓reduceIte]
          refine ⟨fun _ => hpB, fun k hk hp => ?_, by omega⟩
          by_cases hkB : k < B
          · have := h2 k hkB hp; omega
          · omega

private theorem syn_coprime_prod (p : Nat) :
    ∀ l : List Nat, (∀ a ∈ l, Nat.Coprime p a) → Nat.Coprime p l.prod
  | [], _ => Nat.coprime_one_right p
  | a :: l, h => by
      rw [List.prod_cons]
      exact Nat.Coprime.mul_right (h a (List.mem_cons_self ..))
        (syn_coprime_prod p l (fun b hb => h b (List.mem_cons_of_mem a hb)))

private theorem syn_prod_dvd_of_residues_eq :
    ∀ ps : List Nat, ps.Pairwise Nat.Coprime → ∀ k S : Nat, k ≤ S →
      ps.map (fun p : Nat => (k : Int) % (p : Int)) = ps.map (fun p : Nat => (S : Int) % (p : Int)) →
      ps.prod ∣ S - k
  | [], _, _, _, _, _ => Nat.one_dvd _
  | p :: ps, hcop, k, S, hkS, hres => by
      rw [List.pairwise_cons] at hcop
      simp only [List.map_cons, List.cons.injEq] at hres
      obtain ⟨hhead, htail⟩ := hres
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hhead
      have hmod : S % p = k % p := (Int.ofNat_inj.mp hhead).symm
      rw [List.prod_cons]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (syn_coprime_prod p ps hcop.1)
        (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod))
        (syn_prod_dvd_of_residues_eq ps hcop.2 k S hkS htail)

/-- Concrete CRT reconstruction for pairwise coprime moduli by least-witness search below `∏ ps`. -/
def CRTReconstruction.search (ps : List Nat) (hcop : ps.Pairwise Nat.Coprime) : CRTReconstruction ps where
  recon rs := boundedLeast (fun k => decide (ps.map (fun p : Nat => (k : Int) % (p : Int)) = rs)) ps.prod
  recon_spec S hS := by
    obtain ⟨h1, h2, _⟩ := boundedLeast_spec
      (fun k => decide (ps.map (fun p : Nat => (k : Int) % (p : Int)) =
        ps.map (fun p : Nat => (S : Int) % (p : Int)))) ps.prod
    have hle := h2 S hS (decide_eq_true rfl)
    have hk := of_decide_eq_true (h1 (Nat.lt_of_le_of_lt hle hS))
    have hdvd := syn_prod_dvd_of_residues_eq ps hcop _ S hle hk
    have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

private theorem syn_emod_combine (X dA dB p : Int) :
    (X % p + (dA % p) * (dA % p) + 2 * ((dB % p) * (dB % p))) % p =
      (X + (dA * dA + 2 * (dB * dB))) % p := by
  rw [Int.emod_def X p, Int.emod_def dA p, Int.emod_def dB p]
  have h : X - p * (X / p) + (dA - p * (dA / p)) * (dA - p * (dA / p)) +
      2 * ((dB - p * (dB / p)) * (dB - p * (dB / p))) =
      (X + (dA * dA + 2 * (dB * dB))) +
        p * (-(X / p) - 2 * (dA * (dA / p)) + p * ((dA / p) * (dA / p)) +
          2 * (-2 * (dB * (dB / p)) + p * ((dB / p) * (dB / p)))) := by poly_ring_r
  rw [h, Int.add_mul_emod_self_left]

/-- One modulus pass: accumulates `∑_{w i} (det(MA i)^2 + 2 det(MB i)^2) mod p` by calling the
    catalytic subroutine twice per selected index, threading the catalyst through every call. -/
def catMinorSqSumLoop {Cat : Type} (D : CatalyticModDetSubroutine Cat) (p : Nat) {K : Nat} :
    {N : Nat} → (Fin N → Bool) → (Fin N → Mat K K Int) → (Fin N → Mat K K Int) → Int × Cat → Int × Cat
  | 0, _, _, _, st => (st.1 % (p : Int), st.2)
  | N + 1, w, MA, MB, st =>
      let st1 := catMinorSqSumLoop D p (fun i => w i.castSucc) (fun i => MA i.castSucc)
        (fun i => MB i.castSucc) st
      if w (Fin.last N) then
        let rA := D.run (MA (Fin.last N)) p (0, st1.2)
        let rB := D.run (MB (Fin.last N)) p (0, rA.2)
        ((st1.1 + rA.1 * rA.1 + 2 * (rB.1 * rB.1)) % (p : Int), rB.2)
      else st1

theorem catMinorSqSumLoop_spec {Cat : Type} (D : CatalyticModDetSubroutine Cat) (p : Nat) {K : Nat} :
    ∀ {N : Nat} (w : Fin N → Bool) (MA MB : Fin N → Mat K K Int) (a : Int) (cat : Cat),
      catMinorSqSumLoop D p w MA MB (a, cat) =
        ((a + finSum (fun i => if w i then
            matDet (MA i) * matDet (MA i) + 2 * (matDet (MB i) * matDet (MB i)) else 0)) % (p : Int), cat)
  | 0, _, _, _, a, cat => by simp only [catMinorSqSumLoop, finSum, Int.add_zero]
  | N + 1, w, MA, MB, a, cat => by
      simp only [catMinorSqSumLoop]
      rw [catMinorSqSumLoop_spec D p (fun i => w i.castSucc) (fun i => MA i.castSucc)
        (fun i => MB i.castSucc) a cat]
      simp only [finSum]
      cases hw : w (Fin.last N)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      · simp only [↓reduceIte, D.run_spec]
        rw [syn_emod_combine, Int.add_assoc]

/-- All modulus passes, threading the catalyst; returns the residue list. -/
def catResidueLoop {Cat : Type} (D : CatalyticModDetSubroutine Cat) {K N : Nat}
    (w : Fin N → Bool) (MA MB : Fin N → Mat K K Int) : List Nat → Cat → List Int × Cat
  | [], cat => ([], cat)
  | p :: ps, cat =>
      let st := catMinorSqSumLoop D p w MA MB (0, cat)
      let rest := catResidueLoop D w MA MB ps st.2
      (st.1 :: rest.1, rest.2)

theorem catResidueLoop_spec {Cat : Type} (D : CatalyticModDetSubroutine Cat) {K N : Nat}
    (w : Fin N → Bool) (MA MB : Fin N → Mat K K Int) :
    ∀ (ps : List Nat) (cat : Cat),
      catResidueLoop D w MA MB ps cat =
        (ps.map (fun p : Nat => finSum (fun i => if w i then
            matDet (MA i) * matDet (MA i) + 2 * (matDet (MB i) * matDet (MB i)) else 0) % (p : Int)), cat)
  | [], _ => rfl
  | p :: ps, cat => by
      simp only [catResidueLoop, catMinorSqSumLoop_spec, Int.zero_add]
      rw [catResidueLoop_spec D w MA MB ps cat]; rfl

/-- Catalytic `PromiseBQL` decision procedure: residues of `S` from catalytic minor determinants,
    CRT reconstruction, and the threshold `2 S > 4^T`. -/
def bqlCatalyticModDetDecide {Cat : Type} (D : CatalyticModDetSubroutine Cat) {ps : List Nat}
    (Rc : CRTReconstruction ps) {n : Nat} (c : CircuitCode n) (q : Fin n) (cat : Cat) : Bool × Cat :=
  let out := catResidueLoop D (fun y => basisBits y q) (bqlMinorMatA c) (bqlMinorMatB c) ps cat
  (decide (4 ^ c.length < 2 * Rc.recon out.1), out.2)

/-- **Catalytic mod-det decision of `PromiseBQL`**: for any catalytic modular-determinant
    subroutine and any CRT reconstruction over moduli with `∏ ps > 4^T`, the composed procedure
    returns the catalyst unchanged, outputs exactly `[2 S > 4^T]` for the Cramer-minor numerator
    `S`, accepts every instance with `Pr[q = 1] ≥ 2/3` and rejects every instance with
    `Pr[q = 1] ≤ 1/3`. -/
theorem bql_catalytic_mod_det_decides_promise {Cat : Type} (D : CatalyticModDetSubroutine Cat)
    {ps : List Nat} (Rc : CRTReconstruction ps) {n : Nat} (c : CircuitCode n) (q : Fin n)
    (hP : 4 ^ c.length < ps.prod) (cat : Cat) :
    let P : DyadicQ := finSum (fun y : Fin (2 ^ n) =>
      if basisBits y q then evalCircuitMat c y (zeroBasis n) * evalCircuitMat c y (zeroBasis n) else 0)
    (bqlCatalyticModDetDecide D Rc c q cat).2 = cat ∧
    (bqlCatalyticModDetDecide D Rc c q cat).1 =
      decide (((4 ^ c.length : Nat) : Int) < 2 * bqlAcceptNumerator c q) ∧
    (LinearOrderedCommRing.le (intCast 2 : DyadicQ) (intCast 3 * P) →
      (bqlCatalyticModDetDecide D Rc c q cat).1 = true) ∧
    (LinearOrderedCommRing.le (intCast 3 * P) (1 : DyadicQ) →
      (bqlCatalyticModDetDecide D Rc c q cat).1 = false) := by
  intro P
  obtain ⟨_, hminor, hnn, hle⟩ := bql_circuit_accept_numerator_eq_cramer_minor_sum_sq c q
  obtain ⟨hyes, hno⟩ := bql_accept_promise_iff_numerator c q
  have hres := catResidueLoop_spec D (fun y => basisBits y q) (bqlMinorMatA c) (bqlMinorMatB c) ps cat
  rw [← hminor] at hres
  have hcast : (((bqlAcceptNumerator c q).toNat : Nat) : Int) = bqlAcceptNumerator c q :=
    Int.toNat_of_nonneg hnn
  have hlt : (bqlAcceptNumerator c q).toNat < ps.prod := by omega
  have hrec := Rc.recon_spec _ hlt
  rw [hcast] at hrec
  have hdec : (bqlCatalyticModDetDecide D Rc c q cat).1 =
      decide (((4 ^ c.length : Nat) : Int) < 2 * bqlAcceptNumerator c q) := by
    simp only [bqlCatalyticModDetDecide, hres, hrec]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  have hF : (1 : Int) ≤ ((4 ^ c.length : Nat) : Int) := by
    have := Nat.pow_pos (n := c.length) (show 0 < 4 by decide); omega
  refine ⟨by simp only [bqlCatalyticModDetDecide, hres], hdec, fun h => ?_, fun h => ?_⟩
  · rw [hdec]; have := hyes.mp h; exact decide_eq_true (by omega)
  · rw [hdec]; have := hno.mp h; exact decide_eq_false (by omega)

end PvPCore
