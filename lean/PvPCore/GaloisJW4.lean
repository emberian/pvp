/-
  PvPCore/GaloisJW4.lean
  Suite 1: Exact 2D `SU(2) <-> SU(1,1)` cell-module braid representation over `Z[zeta_10]`,
           Galois-hyperbolic Solovay-Kitaev trace witnesses in `Z[phi]` (`PvPCore.ZPhi`),
           and universal order-10 Kauffman braid relation in any `Zeta10Algebra`.
  Suite 2: Exact 14-diagram Temperley-Lieb algebra `TL_4(phi)` computed directly from
           topological path-tracing on 8 boundary ports, `Zeta10Algebra TL4`, and
           machine-checked Wenzl `JW_4` idempotence, annihilation, centrality, and
           full two-sided Markov radical certificate.
-/

import PvPCore.ZPhi

namespace PvPCore

/-! ============================================================================
    SUITE 1: Galois-Hyperbolic Cell-Module Braid Representation & Kauffman Braid Relation
    ============================================================================ -/

/-! ### Exact 2D `SU(2) <-> SU(1,1)` Cell-Module Braid Representation over `Z[zeta_10]` -/

/-- `Zeta10.add` and `Zeta10.mul` are the `CommRingOps` operations; rewriting them to notation
    exposes ring identities to `poly_ring_r`. -/
theorem Zeta10.add_eq (x y : Zeta10) : Zeta10.add x y = x + y := rfl
theorem Zeta10.mul_eq (x y : Zeta10) : Zeta10.mul x y = x * y := rfl

/-- Flat 2x2 matrix over `Z[zeta_10]` for exact braid-word evaluation. -/
structure Mat2Z10 where
  a00 : Zeta10
  a01 : Zeta10
  a10 : Zeta10
  a11 : Zeta10
  deriving Repr, DecidableEq

namespace Mat2Z10

def id : Mat2Z10 := ⟨Zeta10.one, Zeta10.zero, Zeta10.zero, Zeta10.one⟩

def add (X Y : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.add X.a00 Y.a00, Zeta10.add X.a01 Y.a01,
   Zeta10.add X.a10 Y.a10, Zeta10.add X.a11 Y.a11⟩

def smul (r : Zeta10) (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.mul r X.a00, Zeta10.mul r X.a01,
   Zeta10.mul r X.a10, Zeta10.mul r X.a11⟩

def mul (X Y : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.add (Zeta10.mul X.a00 Y.a00) (Zeta10.mul X.a01 Y.a10),
   Zeta10.add (Zeta10.mul X.a00 Y.a01) (Zeta10.mul X.a01 Y.a11),
   Zeta10.add (Zeta10.mul X.a10 Y.a00) (Zeta10.mul X.a11 Y.a10),
   Zeta10.add (Zeta10.mul X.a10 Y.a01) (Zeta10.mul X.a11 Y.a11)⟩

def dagger (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.conj X.a00, Zeta10.conj X.a10,
   Zeta10.conj X.a01, Zeta10.conj X.a11⟩

def galoisTau (X : Mat2Z10) : Mat2Z10 :=
  ⟨Zeta10.galoisTau X.a00, Zeta10.galoisTau X.a01,
   Zeta10.galoisTau X.a10, Zeta10.galoisTau X.a11⟩

def trace (X : Mat2Z10) : Zeta10 := Zeta10.add X.a00 X.a11

def det (X : Mat2Z10) : Zeta10 :=
  Zeta10.sub (Zeta10.mul X.a00 X.a11) (Zeta10.mul X.a01 X.a10)

theorem mul_id (X : Mat2Z10) : mul X id = X := by
  cases X
  simp only [mul, id, Zeta10.mul_one, Zeta10.mul_zero, Zeta10.add_zero, Zeta10.zero_add]

theorem mul_assoc (X Y Z : Mat2Z10) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul, Mat2Z10.mk.injEq, Zeta10.add_eq, Zeta10.mul_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> poly_ring_r

theorem dagger_mul (X Y : Mat2Z10) : dagger (mul X Y) = mul (dagger Y) (dagger X) := by
  cases X; cases Y
  simp only [dagger, mul, Zeta10.conj_add, Zeta10.conj_mul, Mat2Z10.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> z10_ring

theorem galoisTau_mul (X Y : Mat2Z10) : galoisTau (mul X Y) = mul (galoisTau X) (galoisTau Y) := by
  cases X; cases Y
  simp only [galoisTau, mul, Zeta10.galoisTau_add, Zeta10.galoisTau_mul]

theorem galoisTau_dagger (X : Mat2Z10) : galoisTau (dagger X) = dagger (galoisTau X) := by
  have hcomm : ∀ z : Zeta10, Zeta10.galoisTau (Zeta10.conj z) = Zeta10.conj (Zeta10.galoisTau z) := by
    intro z; rw [← Zeta10.galoisTau_sq_eq_conj, ← Zeta10.galoisTau_sq_eq_conj]
  cases X; simp only [galoisTau, dagger, hcomm]

theorem galoisTau_trace (X : Mat2Z10) : trace (galoisTau X) = Zeta10.galoisTau (trace X) := by
  cases X; simp only [trace, galoisTau, Zeta10.galoisTau_add]

/-- Exact 2D `TL_3(phi)` cell-module generators over `Z[phi] subset Z[zeta_10]`. -/
def cellE0 : Mat2Z10 := ⟨Zeta10.phi, Zeta10.one, Zeta10.zero, Zeta10.zero⟩
def cellE1 : Mat2Z10 := ⟨Zeta10.zero, Zeta10.zero, Zeta10.one, Zeta10.phi⟩

def cellSigma0 : Mat2Z10 := add (smul Zeta10.kauffmanA id) (smul Zeta10.kauffmanAInv cellE0)
def cellSigma0Inv : Mat2Z10 := add (smul Zeta10.kauffmanAInv id) (smul Zeta10.kauffmanA cellE0)
def cellSigma1 : Mat2Z10 := add (smul Zeta10.kauffmanA id) (smul Zeta10.kauffmanAInv cellE1)
def cellSigma1Inv : Mat2Z10 := add (smul Zeta10.kauffmanAInv id) (smul Zeta10.kauffmanA cellE1)

/-- Compact positive-definite `SU(2)` Hermitian form `H = [[phi, 1], [1, phi]]` (`det H = phi > 0`). -/
def cellH : Mat2Z10 := ⟨Zeta10.phi, Zeta10.one, Zeta10.one, Zeta10.phi⟩

/-- Indefinite signature-`(1,1)` `SU(1,1)` Hermitian form `tau(H) = [[-phi^{-1}, 1], [1, -phi^{-1}]]`
    (`det tau(H) = -phi^{-1} < 0`). -/
def cellHTau : Mat2Z10 := galoisTau cellH

theorem cellH_det_eq_phi : det cellH = ZPhi.toZeta10 ZPhi.phi := rfl
theorem cellHTau_det_eq_neg_phiInv : det cellHTau = ZPhi.toZeta10 (ZPhi.neg ZPhi.phiInv) := rfl
theorem cellH_det_pos : ZPhi.lt ZPhi.zero ZPhi.phi := by decide
theorem cellHTau_det_neg : ZPhi.lt (ZPhi.neg ZPhi.phiInv) ZPhi.zero := by decide

theorem cellE0_sq : mul cellE0 cellE0 = smul Zeta10.phi cellE0 := rfl
theorem cellE1_sq : mul cellE1 cellE1 = smul Zeta10.phi cellE1 := rfl
theorem cell_jones_010 : mul (mul cellE0 cellE1) cellE0 = cellE0 := rfl
theorem cell_jones_101 : mul (mul cellE1 cellE0) cellE1 = cellE1 := rfl

theorem cellSigma0_preserves_H : mul (mul (dagger cellSigma0) cellH) cellSigma0 = cellH := rfl
theorem cellSigma0Inv_preserves_H : mul (mul (dagger cellSigma0Inv) cellH) cellSigma0Inv = cellH := rfl
theorem cellSigma1_preserves_H : mul (mul (dagger cellSigma1) cellH) cellSigma1 = cellH := rfl
theorem cellSigma1Inv_preserves_H : mul (mul (dagger cellSigma1Inv) cellH) cellSigma1Inv = cellH := rfl

/-- Evaluate a 3-strand braid word (`+1, -1` = `sigma_0^{+-1}`, `+2, -2` = `sigma_1^{+-1}`). -/
def evalBraidStep (g : Int) : Mat2Z10 :=
  if g = 1 then cellSigma0
  else if g = -1 then cellSigma0Inv
  else if g = 2 then cellSigma1
  else if g = -2 then cellSigma1Inv
  else id

def evalBraid : List Int → Mat2Z10
  | [] => id
  | g :: gs => mul (evalBraid gs) (evalBraidStep g)

theorem evalBraid_append (u v : List Int) :
    evalBraid (u ++ v) = mul (evalBraid v) (evalBraid u) := by
  induction u with
  | nil => exact (mul_id _).symm
  | cons g us ih =>
      simp only [List.cons_append, evalBraid, ih, mul_assoc]

theorem evalBraidStep_preserves_H (g : Int) :
    mul (mul (dagger (evalBraidStep g)) cellH) (evalBraidStep g) = cellH := by
  unfold evalBraidStep
  split
  · exact cellSigma0_preserves_H
  · split
    · exact cellSigma0Inv_preserves_H
    · split
      · exact cellSigma1_preserves_H
      · split
        · exact cellSigma1Inv_preserves_H
        · rfl

/-- Every 3-strand braid image preserves the compact positive-definite Hermitian form `cellH`. -/
theorem evalBraid_preserves_H (w : List Int) :
    mul (mul (dagger (evalBraid w)) cellH) (evalBraid w) = cellH := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalBraid, dagger_mul]
      calc mul (mul (mul (dagger (evalBraidStep g)) (dagger (evalBraid gs))) cellH)
            (mul (evalBraid gs) (evalBraidStep g))
          = mul (dagger (evalBraidStep g))
              (mul (mul (mul (dagger (evalBraid gs)) cellH) (evalBraid gs)) (evalBraidStep g)) := by
              simp only [mul_assoc]
        _ = mul (dagger (evalBraidStep g)) (mul cellH (evalBraidStep g)) := by rw [ih]
        _ = mul (mul (dagger (evalBraidStep g)) cellH) (evalBraidStep g) := by rw [← mul_assoc]
        _ = cellH := evalBraidStep_preserves_H g

/-- Applying `galoisTau` maps every 3-strand braid image into the indefinite unitary group
    preserving `cellHTau` (signature `(1,1)`, i.e. `U(1,1) / SU(1,1)`). -/
theorem evalBraid_tau_preserves_HTau (w : List Int) :
    mul (mul (dagger (galoisTau (evalBraid w))) cellHTau) (galoisTau (evalBraid w)) = cellHTau := by
  have h := congrArg galoisTau (evalBraid_preserves_H w)
  simpa only [galoisTau_mul, galoisTau_dagger, cellHTau] using h

/-- Concrete 14-letter Solovay-Kitaev near-identity word `w1` in `B_3`. -/
def w1Word : List Int := [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1, -2, -2, -2, -2]

/-- Concrete 20-letter Solovay-Kitaev approximate-inverse product `SK pair0` in `B_3`. -/
def skPair0Word : List Int :=
  [1, -2, -2, 1, -2, -2, -2, 1, -2, -2, -1, 2, 2, -1, 2, 2, 2, -1, 2, 2]

theorem evalBraid_w1Word :
    evalBraid w1Word =
      ⟨⟨-4, 5, 0, -3⟩, ⟨3, 2, -8, 7⟩, ⟨-13, 18, -8, -3⟩, ⟨14, -5, -13, 16⟩⟩ := by
  have h0 : evalBraid ([-1, 2] : List Int) =
      ⟨⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩ := rfl
  have h1 : evalBraid ([2, 1] : List Int) =
      ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, -1, 1, -1⟩⟩ := rfl
  have h2 : evalBraid ([1, 1] : List Int) =
      ⟨⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩⟩ := rfl
  have h3 : evalBraid ([1, 2] : List Int) =
      ⟨⟨1, -1, 1, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩⟩ := rfl
  have h4 : evalBraid ([-1, -1] : List Int) =
      ⟨⟨0, 0, 0, -1⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 1, -1, 1⟩⟩ := rfl
  have h5 : evalBraid ([-2, -2] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩ := rfl
  have h01 : evalBraid ([-1, 2, 2, 1] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 0, -1, 0⟩, ⟨1, -2, 2, -1⟩⟩ := by
    rw [show ([-1, 2, 2, 1] : List Int) = [-1, 2] ++ [2, 1] from rfl, evalBraid_append, h0, h1]; rfl
  have h23 : evalBraid ([1, 1, 1, 2] : List Int) =
      ⟨⟨0, 1, 0, 0⟩, ⟨1, -2, 2, -1⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩⟩ := by
    rw [show ([1, 1, 1, 2] : List Int) = [1, 1] ++ [1, 2] from rfl, evalBraid_append, h2, h3]; rfl
  have h56 : evalBraid ([-2, -2, -2, -2] : List Int) =
      ⟨⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩, ⟨-2, 2, -1, 0⟩, ⟨0, -1, 0, 0⟩⟩ := by
    rw [show ([-2, -2, -2, -2] : List Int) = [-2, -2] ++ [-2, -2] from rfl, evalBraid_append, h5]; rfl
  have h03 : evalBraid ([-1, 2, 2, 1, 1, 1, 1, 2] : List Int) =
      ⟨⟨1, -4, 3, -1⟩, ⟨-4, 4, -2, -1⟩, ⟨2, -2, 1, 1⟩, ⟨-1, 0, 3, -3⟩⟩ := by
    rw [show ([-1, 2, 2, 1, 1, 1, 1, 2] : List Int) = [-1, 2, 2, 1] ++ [1, 1, 1, 2] from rfl,
        evalBraid_append, h01, h23]; rfl
  have h04 : evalBraid ([-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] : List Int) =
      ⟨⟨3, 0, -4, 5⟩, ⟨1, -8, 11, -6⟩, ⟨0, 1, -3, 2⟩, ⟨1, -4, 4, -1⟩⟩ := by
    rw [show ([-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] : List Int) =
          [-1, 2, 2, 1, 1, 1, 1, 2] ++ [-1, -1] from rfl, evalBraid_append, h03, h4]; rfl
  rw [show w1Word = [-1, 2, 2, 1, 1, 1, 1, 2, -1, -1] ++ [-2, -2, -2, -2] from rfl,
      evalBraid_append, h04, h56]
  rfl

theorem evalBraid_skPair0Word :
    evalBraid skPair0Word =
      ⟨⟨-4, -42, 76, -50⟩, ⟨50, -34, -26, 47⟩, ⟨52, -170, 191, -86⟩, ⟨61, 42, -165, 139⟩⟩ := by
  have c0 : evalBraid ([1, -2] : List Int) =
      ⟨⟨0, 0, 0, 1⟩, ⟨-1, 1, -1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, 0, -1, 0⟩⟩ := rfl
  have c1 : evalBraid ([-2, 1] : List Int) =
      ⟨⟨1, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩⟩ := rfl
  have c2 : evalBraid ([-2, -2] : List Int) =
      ⟨⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩ := rfl
  have c5 : evalBraid ([-1, 2] : List Int) =
      ⟨⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 1⟩⟩ := rfl
  have c6 : evalBraid ([2, -1] : List Int) =
      ⟨⟨1, 0, -1, 0⟩, ⟨1, -1, 1, -1⟩, ⟨-1, 1, -1, 1⟩, ⟨0, 0, 0, 1⟩⟩ := rfl
  have c7 : evalBraid ([2, 2] : List Int) =
      ⟨⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩⟩ := rfl
  have p4 : evalBraid ([1, -2, -2, 1] : List Int) =
      ⟨⟨1, -1, 0, 1⟩, ⟨-1, 2, -2, 0⟩, ⟨1, -2, 1, -1⟩, ⟨0, 1, -2, 1⟩⟩ := by
    rw [show ([1, -2, -2, 1] : List Int) = [1, -2] ++ [-2, 1] from rfl, evalBraid_append, c0, c1]; rfl
  have m4 : evalBraid ([-2, -2, -2, 1] : List Int) =
      ⟨⟨-1, 2, -2, 0⟩, ⟨1, -1, 1, -1⟩, ⟨0, 1, -2, 1⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    rw [show ([-2, -2, -2, 1] : List Int) = [-2, -2] ++ [-2, 1] from rfl, evalBraid_append, c2, c1]; rfl
  have p8 : evalBraid ([1, -2, -2, 1, -2, -2, -2, 1] : List Int) =
      ⟨⟨-2, 5, -6, 2⟩, ⟨-2, -2, 5, -4⟩, ⟨1, 2, -4, 4⟩, ⟨-4, 4, 0, -2⟩⟩ := by
    rw [show ([1, -2, -2, 1, -2, -2, -2, 1] : List Int) = [1, -2, -2, 1] ++ [-2, -2, -2, 1] from rfl,
        evalBraid_append, p4, m4]; rfl
  have p10 : evalBraid ([1, -2, -2, 1, -2, -2, -2, 1, -2, -2] : List Int) =
      ⟨⟨-3, 4, 0, -2⟩, ⟨4, -7, 6, -2⟩, ⟨-8, 13, -8, 0⟩, ⟨3, -13, 16, -7⟩⟩ := by
    rw [show ([1, -2, -2, 1, -2, -2, -2, 1, -2, -2] : List Int) =
          [1, -2, -2, 1, -2, -2, -2, 1] ++ [-2, -2] from rfl, evalBraid_append, p8, c2]; rfl
  have q4 : evalBraid ([-1, 2, 2, -1] : List Int) =
      ⟨⟨0, 1, -2, 1⟩, ⟨1, -2, 2, 0⟩, ⟨-1, 2, -1, 1⟩, ⟨1, -1, 0, 1⟩⟩ := by
    rw [show ([-1, 2, 2, -1] : List Int) = [-1, 2] ++ [2, -1] from rfl, evalBraid_append, c5, c6]; rfl
  have n4 : evalBraid ([2, 2, 2, -1] : List Int) =
      ⟨⟨1, -2, 2, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, -1, 0, 1⟩, ⟨-1, 0, 0, 0⟩⟩ := by
    rw [show ([2, 2, 2, -1] : List Int) = [2, 2] ++ [2, -1] from rfl, evalBraid_append, c7, c6]; rfl
  have q8 : evalBraid ([-1, 2, 2, -1, 2, 2, 2, -1] : List Int) =
      ⟨⟨3, -5, 3, 1⟩, ⟨-4, 2, 2, -3⟩, ⟨3, -2, -2, 2⟩, ⟨0, -4, 6, -4⟩⟩ := by
    rw [show ([-1, 2, 2, -1, 2, 2, 2, -1] : List Int) = [-1, 2, 2, -1] ++ [2, 2, 2, -1] from rfl,
        evalBraid_append, q4, n4]; rfl
  have q10 : evalBraid ([-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] : List Int) =
      ⟨⟨1, -4, 6, -4⟩, ⟨-3, 7, -5, 1⟩, ⟨5, -13, 13, -5⟩, ⟨-10, 13, -6, -3⟩⟩ := by
    rw [show ([-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] : List Int) =
          [-1, 2, 2, -1, 2, 2, 2, -1] ++ [2, 2] from rfl, evalBraid_append, q8, c7]; rfl
  rw [show skPair0Word =
        [1, -2, -2, 1, -2, -2, -2, 1, -2, -2] ++ [-1, 2, 2, -1, 2, 2, 2, -1, 2, 2] from rfl,
      evalBraid_append, p10, q10]
  rfl

theorem w1Word_trace_eq :
    trace (evalBraid w1Word) = ZPhi.toZeta10 ZPhi.tr_w1 := by
  rw [evalBraid_w1Word]; rfl

theorem skPair0Word_trace_eq :
    trace (evalBraid skPair0Word) = ZPhi.toZeta10 ZPhi.tr_sk0 := by
  rw [evalBraid_skPair0Word]; rfl

theorem w1Word_tau_trace_eq :
    trace (galoisTau (evalBraid w1Word)) = ZPhi.toZeta10 (ZPhi.conj ZPhi.tr_w1) := by
  rw [galoisTau_trace, w1Word_trace_eq, ZPhi.toZeta10_conj]

theorem skPair0Word_tau_trace_eq :
    trace (galoisTau (evalBraid skPair0Word)) = ZPhi.toZeta10 (ZPhi.conj ZPhi.tr_sk0) := by
  rw [galoisTau_trace, skPair0Word_trace_eq, ZPhi.toZeta10_conj]

end Mat2Z10

/-! ### Universal Order-10 Kauffman Braid Relation in Any `Zeta10Algebra` -/

namespace Zeta10Algebra

variable {α : Type u} [Zeta10Algebra α]

/-- Natural power in any associative unital `Zeta10Algebra`. -/
def pow (x : α) : Nat → α
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Product in the universal 2D quasi-idempotent subalgebra `Z[zeta_10][e] / (e^2 - phi*e)`. -/
def qiMul (p q : Zeta10 × Zeta10) : Zeta10 × Zeta10 :=
  (Zeta10.mul p.1 q.1,
   Zeta10.add (Zeta10.add (Zeta10.mul p.1 q.2) (Zeta10.mul p.2 q.1))
     (Zeta10.mul Zeta10.phi (Zeta10.mul p.2 q.2)))

def qiPow (p : Zeta10 × Zeta10) : Nat → Zeta10 × Zeta10
  | 0 => (Zeta10.one, Zeta10.zero)
  | n + 1 => qiMul (qiPow p n) p

def qiEval (e : α) (p : Zeta10 × Zeta10) : α :=
  add (smul p.1 one) (smul p.2 e)

theorem qiMul_one_right (p : Zeta10 × Zeta10) : qiMul p (Zeta10.one, Zeta10.zero) = p := by
  rcases p with ⟨x, y⟩
  simp only [qiMul, Zeta10.mul_one, Zeta10.mul_zero, Zeta10.add_zero, Zeta10.zero_add]

theorem qiMul_assoc (p q r : Zeta10 × Zeta10) :
    qiMul (qiMul p q) r = qiMul p (qiMul q r) := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩; rcases r with ⟨a3, b3⟩
  simp only [qiMul, Prod.mk.injEq, Zeta10.add_eq, Zeta10.mul_eq]
  exact ⟨by poly_ring_r, by poly_ring_r⟩

theorem qiPow_add (p : Zeta10 × Zeta10) (m n : Nat) :
    qiPow p (m + n) = qiMul (qiPow p m) (qiPow p n) := by
  induction n with
  | zero => exact (qiMul_one_right _).symm
  | succ k ih =>
      change qiMul (qiPow p (m + k)) p = qiMul (qiPow p m) (qiMul (qiPow p k) p)
      rw [ih, qiMul_assoc]

theorem qiEval_mul (e : α) (he : mul e e = smul Zeta10.phi e) (p q : Zeta10 × Zeta10) :
    mul (qiEval e p) (qiEval e q) = qiEval e (qiMul p q) := by
  rcases p with ⟨x1, y1⟩
  rcases q with ⟨x2, y2⟩
  unfold qiEval qiMul
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, one_mul, mul_one, he]
  rw [add_assoc, ← add_smul, ← add_smul]
  congr 2 <;> simp only [Zeta10.add_eq, Zeta10.mul_eq] <;> poly_ring_r

theorem qiEval_pow (e : α) (he : mul e e = smul Zeta10.phi e) (p : Zeta10 × Zeta10) (n : Nat) :
    pow (qiEval e p) n = qiEval e (qiPow p n) := by
  induction n with
  | zero =>
      simp only [pow, qiPow, qiEval, one_smul, zero_smul, add_zero]
  | succ k ih =>
      simp only [pow, qiPow, ih]
      exact qiEval_mul e he (qiPow p k) p

theorem qiPow_kauffman_10 :
    qiPow (Zeta10.kauffmanA, Zeta10.kauffmanAInv) 10 = (Zeta10.one, Zeta10.zero) := by
  let b := (Zeta10.kauffmanA, Zeta10.kauffmanAInv)
  have h1 : qiPow b 1 = b := rfl
  have h2 : qiPow b 2 = (⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 1⟩) :=
    (qiPow_add b 1 1).trans (by rw [h1]; rfl)
  have h4 : qiPow b 4 = (⟨0, 0, 1, 0⟩, ⟨0, -2, 2, -1⟩) :=
    (qiPow_add b 2 2).trans (by rw [h2]; rfl)
  have h5 : qiPow b 5 = (⟨-1, 0, 0, 0⟩, ⟨0, 0, 2, -2⟩) :=
    (qiPow_add b 4 1).trans (by rw [h4, h1]; rfl)
  exact (qiPow_add b 5 5).trans (by rw [h5]; rfl)

theorem qiPow_kauffmanInv_10 :
    qiPow (Zeta10.kauffmanAInv, Zeta10.kauffmanA) 10 = (Zeta10.one, Zeta10.zero) := by
  let b := (Zeta10.kauffmanAInv, Zeta10.kauffmanA)
  have h1 : qiPow b 1 = b := rfl
  have h2 : qiPow b 2 = (⟨-1, 1, -1, 1⟩, ⟨1, 0, -1, 0⟩) :=
    (qiPow_add b 1 1).trans (by rw [h1]; rfl)
  have h4 : qiPow b 4 = (⟨0, 0, 0, -1⟩, ⟨-2, 2, -1, 0⟩) :=
    (qiPow_add b 2 2).trans (by rw [h2]; rfl)
  have h5 : qiPow b 5 = (⟨-1, 0, 0, 0⟩, ⟨0, 0, 2, -2⟩) :=
    (qiPow_add b 4 1).trans (by rw [h4, h1]; rfl)
  exact (qiPow_add b 5 5).trans (by rw [h5]; rfl)

/-- Universal Order-10 Kauffman Braid Theorem:
    in any associative unital `Zeta10Algebra` with `e^2 = phi • e`,
    `(A • 1 + A^{-1} • e)^{10} = 1`. -/
theorem kauffman_sigma_pow10_eq_one (e : α) (he : mul e e = smul Zeta10.phi e) :
    pow (kauffmanSigma e) 10 = one := by
  change pow (qiEval e (Zeta10.kauffmanA, Zeta10.kauffmanAInv)) 10 = one
  rw [qiEval_pow e he, qiPow_kauffman_10]
  simp only [qiEval, one_smul, zero_smul, add_zero]

theorem kauffman_sigmaInv_pow10_eq_one (e : α) (he : mul e e = smul Zeta10.phi e) :
    pow (kauffmanSigmaInv e) 10 = one := by
  change pow (qiEval e (Zeta10.kauffmanAInv, Zeta10.kauffmanA)) 10 = one
  rw [qiEval_pow e he, qiPow_kauffmanInv_10]
  simp only [qiEval, one_smul, zero_smul, add_zero]

/-- If `d * g = phi • d` and `g * j = 0`, then `d * j = 0` (`phi` is a unit). -/
theorem mul_eq_zero_of_mul_left {d g j : α} (hdg : mul d g = smul Zeta10.phi d)
    (hgj : mul g j = zero) : mul d j = zero := by
  have hd : d = smul Zeta10.phiInv (mul d g) := by
    rw [hdg, ← mul_smul, show Zeta10.mul Zeta10.phiInv Zeta10.phi = Zeta10.one from rfl, one_smul]
  rw [hd, smul_mul_assoc, mul_assoc, hgj, mul_zero, smul_zero]

/-- If `g * d = phi • d` and `j * g = 0`, then `j * d = 0` (`phi` is a unit). -/
theorem mul_eq_zero_of_mul_right {d g j : α} (hgd : mul g d = smul Zeta10.phi d)
    (hjg : mul j g = zero) : mul j d = zero := by
  have hd : d = smul Zeta10.phiInv (mul g d) := by
    rw [hgd, ← mul_smul, show Zeta10.mul Zeta10.phiInv Zeta10.phi = Zeta10.one from rfl, one_smul]
  rw [hd, mul_smul_comm, ← mul_assoc, hjg, zero_mul, smul_zero]

end Zeta10Algebra

/-! ============================================================================
    SUITE 2: Exact 14-Diagram Temperley-Lieb Algebra `TL_4(phi)` & `JW_4` Radical Certificate
    ============================================================================ -/

/-- Exact 8-port boundary alphabet: `p0..p3` bottom left-to-right, `p4..p7` top left-to-right. -/
inductive Port8 where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7
  deriving DecidableEq, Repr

def Port8.toFin8 : Port8 → Fin 8
  | .p0 => 0 | .p1 => 1 | .p2 => 2 | .p3 => 3
  | .p4 => 4 | .p5 => 5 | .p6 => 6 | .p7 => 7

def Port8.ofFin8 (x : Fin 8) : Port8 :=
  match x.val with
  | 0 => .p0 | 1 => .p1 | 2 => .p2 | 3 => .p3
  | 4 => .p4 | 5 => .p5 | 6 => .p6 | _ => .p7

/-- Concrete 8-port matching on boundary points `p0..p3` (bottom) and `p4..p7` (top). -/
structure Matching8 where
  f0 : Port8
  f1 : Port8
  f2 : Port8
  f3 : Port8
  f4 : Port8
  f5 : Port8
  f6 : Port8
  f7 : Port8
  deriving Repr, DecidableEq

def Matching8.apply : Matching8 → Port8 → Port8
  | m, .p0 => m.f0 | m, .p1 => m.f1 | m, .p2 => m.f2 | m, .p3 => m.f3
  | m, .p4 => m.f4 | m, .p5 => m.f5 | m, .p6 => m.f6 | m, .p7 => m.f7

/-- Perimeter ordering around the 4-strand tangle rectangle:
    bottom `0,1,2,3` left-to-right, then top `7,6,5,4` right-to-left. -/
def perimPos4 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 4 => 7 | 5 => 6 | 6 => 5 | _ => 4

/-- Decidable check that `m : Fin 8 -> Fin 8` is a fixed-point-free non-crossing involution. -/
def isPlanarMatching4 (m : Fin 8 → Fin 8) : Bool :=
  (List.finRange 8).all fun a =>
    let b := m a
    (b.val != a.val) && ((m b).val == a.val) &&
    (List.finRange 8).all fun c =>
      let d := m c
      let pa := (perimPos4 a).val
      let pb := (perimPos4 b).val
      let pc := (perimPos4 c).val
      let pd := (perimPos4 d).val
      !(pa < pc && pc < pb && pb < pd)

/-- The `C_4 = 14` planar non-crossing matchings on 8 boundary points (`0..3` bottom, `4..7` top). -/
def diag4Matching : Fin 14 → Matching8
  | ⟨0, _⟩  => ⟨.p1, .p0, .p3, .p2, .p5, .p4, .p7, .p6⟩
  | ⟨1, _⟩  => ⟨.p1, .p0, .p3, .p2, .p7, .p6, .p5, .p4⟩
  | ⟨2, _⟩  => ⟨.p1, .p0, .p4, .p5, .p2, .p3, .p7, .p6⟩
  | ⟨3, _⟩  => ⟨.p1, .p0, .p4, .p7, .p2, .p6, .p5, .p3⟩
  | ⟨4, _⟩  => ⟨.p1, .p0, .p6, .p7, .p5, .p4, .p2, .p3⟩  -- e_0
  | ⟨5, _⟩  => ⟨.p3, .p2, .p1, .p0, .p5, .p4, .p7, .p6⟩
  | ⟨6, _⟩  => ⟨.p3, .p2, .p1, .p0, .p7, .p6, .p5, .p4⟩
  | ⟨7, _⟩  => ⟨.p4, .p2, .p1, .p5, .p0, .p3, .p7, .p6⟩
  | ⟨8, _⟩  => ⟨.p4, .p2, .p1, .p7, .p0, .p6, .p5, .p3⟩  -- e_1
  | ⟨9, _⟩  => ⟨.p4, .p5, .p3, .p2, .p0, .p1, .p7, .p6⟩  -- e_2
  | ⟨10, _⟩ => ⟨.p4, .p5, .p6, .p7, .p0, .p1, .p2, .p3⟩  -- 1 (identity)
  | ⟨11, _⟩ => ⟨.p4, .p7, .p3, .p2, .p0, .p6, .p5, .p1⟩
  | ⟨12, _⟩ => ⟨.p6, .p2, .p1, .p7, .p5, .p4, .p0, .p3⟩
  | ⟨13, _⟩ => ⟨.p6, .p7, .p3, .p2, .p5, .p4, .p0, .p1⟩

/-- Functional view `diag4 : Fin 14 -> (Fin 8 -> Fin 8)` of the 14 basis diagrams. -/
def diag4 (d : Fin 14) (x : Fin 8) : Fin 8 :=
  ((diag4Matching d).apply (Port8.ofFin8 x)).toFin8

theorem diag4_isPlanar : ∀ d : Fin 14, isPlanarMatching4 (diag4 d) = true := by
  decide +kernel

theorem diag4_injective :
    ∀ d1 d2 : Fin 14, (∀ x : Fin 8, diag4 d1 x = diag4 d2 x) → d1 = d2 := by
  decide +kernel

/-! ### Topological Path-Tracing Composition & Markov Closure on 8 Boundary Ports -/

/-- Follow a strand through the glued 4-vertex seam between `m1` (top) and `m2` (bottom).
    `fromBot = true` enters `m1`'s bottom port `s in {p0..p3}`;
    `fromBot = false` enters `m2`'s top port `s in {p4..p7}`. -/
def traceSeam4 (m1 m2 : Matching8) : Nat → Bool → Port8 → Port8
  | 0, _, s => s
  | fuel + 1, true, s =>
      match m1.apply s with
      | .p0 => traceSeam4 m1 m2 fuel false .p4
      | .p1 => traceSeam4 m1 m2 fuel false .p5
      | .p2 => traceSeam4 m1 m2 fuel false .p6
      | .p3 => traceSeam4 m1 m2 fuel false .p7
      | p => p
  | fuel + 1, false, s =>
      match m2.apply s with
      | .p4 => traceSeam4 m1 m2 fuel true .p0
      | .p5 => traceSeam4 m1 m2 fuel true .p1
      | .p6 => traceSeam4 m1 m2 fuel true .p2
      | .p7 => traceSeam4 m1 m2 fuel true .p3
      | p => p

/-- Trace the external partner of boundary port `ext : Port8` when stacking `m1` on top of `m2`. -/
def traceExt4 (m1 m2 : Matching8) (ext : Port8) : Port8 :=
  match ext with
  | .p0 | .p1 | .p2 | .p3 =>
      match m2.apply ext with
      | .p4 => traceSeam4 m1 m2 4 true .p0
      | .p5 => traceSeam4 m1 m2 4 true .p1
      | .p6 => traceSeam4 m1 m2 4 true .p2
      | .p7 => traceSeam4 m1 m2 4 true .p3
      | p => p
  | .p4 | .p5 | .p6 | .p7 =>
      match m1.apply ext with
      | .p0 => traceSeam4 m1 m2 4 false .p4
      | .p1 => traceSeam4 m1 m2 4 false .p5
      | .p2 => traceSeam4 m1 m2 4 false .p6
      | .p3 => traceSeam4 m1 m2 4 false .p7
      | p => p

/-- Full 8-port topological composition `m1 ∘ m2` on all 8 external boundary ports. -/
def composeMatching4 (m1 m2 : Matching8) : Matching8 :=
  ⟨traceExt4 m1 m2 .p0, traceExt4 m1 m2 .p1, traceExt4 m1 m2 .p2, traceExt4 m1 m2 .p3,
   traceExt4 m1 m2 .p4, traceExt4 m1 m2 .p5, traceExt4 m1 m2 .p6, traceExt4 m1 m2 .p7⟩

/-- Check whether seam vertex `start in {p0..p3}` is the canonical minimum vertex of a closed
    internal seam loop formed between `m1` (top) and `m2` (bottom). -/
def seamLoopWalk4 (m1 m2 : Matching8) (start : Port8) : Nat → Port8 → Port8 → Bool
  | 0, _, _ => false
  | fuel + 1, cur, minS =>
      match m1.apply cur with
      | .p0 =>
          match m2.apply .p4 with
          | .p4 => start == .p0
          | .p5 => if start == .p1 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p1 .p0
          | .p6 => if start == .p2 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p2 .p0
          | .p7 => if start == .p3 then start == .p0 else seamLoopWalk4 m1 m2 start fuel .p3 .p0
          | _ => false
      | .p1 =>
          let min1 := match minS with | .p0 => .p0 | _ => .p1
          match m2.apply .p5 with
          | .p4 => if start == .p0 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p1 min1
          | .p6 => if start == .p2 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p2 min1
          | .p7 => if start == .p3 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p3 min1
          | _ => false
      | .p2 =>
          let min1 := match minS with | .p0 => .p0 | .p1 => .p1 | _ => .p2
          match m2.apply .p6 with
          | .p4 => if start == .p0 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p1 (match min1 with | .p0 => .p0 | _ => .p1)
          | .p6 => if start == .p2 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p2 min1
          | .p7 => if start == .p3 then min1 == start else seamLoopWalk4 m1 m2 start fuel .p3 min1
          | _ => false
      | .p3 =>
          match m2.apply .p7 with
          | .p4 => if start == .p0 then minS == start else seamLoopWalk4 m1 m2 start fuel .p0 .p0
          | .p5 => if start == .p1 then minS == start else seamLoopWalk4 m1 m2 start fuel .p1 (match minS with | .p0 => .p0 | _ => .p1)
          | .p6 => if start == .p2 then minS == start else seamLoopWalk4 m1 m2 start fuel .p2 (match minS with | .p0 => .p0 | .p1 => .p1 | _ => .p2)
          | .p7 => if start == .p3 then minS == start else seamLoopWalk4 m1 m2 start fuel .p3 minS
          | _ => false
      | _ => false

/-- Exact count of closed internal loops created by stacking `m1` on top of `m2`
    (every closed seam loop has 2 or 4 vertices, so its unique minimum lies in `{p0, p1, p2}`). -/
def countSeamLoops4 (m1 m2 : Matching8) : Nat :=
  (if seamLoopWalk4 m1 m2 .p0 2 .p0 .p0 then 1 else 0) +
  (if seamLoopWalk4 m1 m2 .p1 2 .p1 .p1 then 1 else 0) +
  (if seamLoopWalk4 m1 m2 .p2 2 .p2 .p2 then 1 else 0)

/-- Identify the unique planar basis index of `m1 ∘ m2` by path-tracing distinguishing external ports
    (verified sound on ALL 8 external ports for all 196 diagram pairs by `mulDiag4_sound`). -/
def classifyComposed4 (m1 m2 : Matching8) : Fin 14 :=
  match traceExt4 m1 m2 .p0 with
  | .p1 =>
      match traceExt4 m1 m2 .p2 with
      | .p3 => match traceExt4 m1 m2 .p4 with | .p5 => 0 | _ => 1
      | .p4 => match traceExt4 m1 m2 .p3 with | .p5 => 2 | _ => 3
      | _ => 4
  | .p3 => match traceExt4 m1 m2 .p4 with | .p5 => 5 | _ => 6
  | .p4 =>
      match traceExt4 m1 m2 .p2 with
      | .p1 => match traceExt4 m1 m2 .p3 with | .p5 => 7 | _ => 8
      | .p3 => match traceExt4 m1 m2 .p1 with | .p5 => 9 | _ => 11
      | _ => 10
  | _ => match traceExt4 m1 m2 .p2 with | .p1 => 12 | _ => 13

/-- Diagram multiplication + closed loop count derived directly from topological path-tracing. -/
def mulDiag4 (i j : Fin 14) : Fin 14 × Nat :=
  (classifyComposed4 (diag4Matching i) (diag4Matching j),
   countSeamLoops4 (diag4Matching i) (diag4Matching j))

/-- Markov closure gluing identifying bottom port `i` with top port `i + 4`. -/
def gluePort4 : Port8 → Port8
  | .p0 => .p4 | .p1 => .p5 | .p2 => .p6 | .p3 => .p7
  | .p4 => .p0 | .p5 => .p1 | .p6 => .p2 | .p7 => .p3

def Port8.min (x y : Port8) : Port8 :=
  if x.toFin8.val ≤ y.toFin8.val then x else y

/-- Check whether boundary port `start : Port8` is the canonical minimum vertex of its
    undirected closed loop under Markov closure of `m`. -/
def markovLoopWalk4 (m : Matching8) (start : Port8) : Nat → Port8 → Port8 → Bool
  | 0, _, _ => false
  | fuel + 1, cur, minV =>
      let v := m.apply cur
      let min1 := Port8.min v minV
      let nxt := gluePort4 v
      if nxt == start then min1 == start
      else
        let min2 := Port8.min nxt min1
        markovLoopWalk4 m start fuel nxt min2

/-- Exact closed loop count in the Markov trace closure of diagram `d : Fin 14`,
    computed directly by path-tracing on the 8 boundary ports. -/
def traceLoops4 (d : Fin 14) : Nat :=
  let m := diag4Matching d
  (if markovLoopWalk4 m .p0 8 .p0 .p0 then 1 else 0) +
  (if markovLoopWalk4 m .p1 8 .p1 .p1 then 1 else 0) +
  (if markovLoopWalk4 m .p2 8 .p2 .p2 then 1 else 0) +
  (if markovLoopWalk4 m .p3 8 .p3 .p3 then 1 else 0) +
  (if markovLoopWalk4 m .p4 8 .p4 .p4 then 1 else 0) +
  (if markovLoopWalk4 m .p5 8 .p5 .p5 then 1 else 0) +
  (if markovLoopWalk4 m .p6 8 .p6 .p6 then 1 else 0) +
  (if markovLoopWalk4 m .p7 8 .p7 .p7 then 1 else 0)

/-- Closure soundness: topological composition of any two basis diagrams matches all 8 ports. -/
theorem mulDiag4_sound :
    ∀ i j : Fin 14,
      diag4Matching (mulDiag4 i j).1 = composeMatching4 (diag4Matching i) (diag4Matching j) := by
  decide +kernel

/-- Distinguished basis indices: identity `1`, and Temperley-Lieb generators `e_0, e_1, e_2`. -/
def tl4IdIdx : Fin 14 := ⟨10, by decide⟩
def tl4E0Idx : Fin 14 := ⟨4, by decide⟩
def tl4E1Idx : Fin 14 := ⟨8, by decide⟩
def tl4E2Idx : Fin 14 := ⟨9, by decide⟩

theorem mulDiag4_one_left : ∀ j : Fin 14, mulDiag4 tl4IdIdx j = (j, 0) := by
  decide +kernel

theorem mulDiag4_one_right : ∀ i : Fin 14, mulDiag4 i tl4IdIdx = (i, 0) := by
  decide +kernel

/-- Topological associativity of the 14-diagram planar monoid (diagram + additive loop counts). -/
theorem mulDiag4_assoc :
    ∀ i j k : Fin 14,
      match mulDiag4 i j, mulDiag4 j k with
      | (ij, l1), (jk, r1) =>
          match mulDiag4 ij k, mulDiag4 i jk with
          | (ijk1, l2), (ijk2, r2) => ijk1 = ijk2 ∧ l1 + l2 = r1 + r2 := by
  decide +kernel

/-! ### Bilinear Products from Structure Constants -/

section StructConst

variable {R : Type} [CommRingOps R] {n : Nat}

/-- The bilinear product on `Fin n → R` with structure constants `c`
    (`e_i * e_j = Σ_k c i j k • e_k`). -/
def scMul (c : Fin n → Fin n → Fin n → R) (x y : Fin n → R) : Fin n → R :=
  fun k => finSum fun i => finSum fun j => x i * y j * c i j k

theorem scMul_add_left (c : Fin n → Fin n → Fin n → R) (x y z : Fin n → R) :
    scMul c (fun k => x k + y k) z = fun k => scMul c x z k + scMul c y z k := by
  funext k
  simp only [scMul]
  rw [← finSum_add]
  refine finSum_congr fun i => ?_
  rw [← finSum_add]
  exact finSum_congr fun j => by poly_ring_r

theorem scMul_add_right (c : Fin n → Fin n → Fin n → R) (x y z : Fin n → R) :
    scMul c x (fun k => y k + z k) = fun k => scMul c x y k + scMul c x z k := by
  funext k
  simp only [scMul]
  rw [← finSum_add]
  refine finSum_congr fun i => ?_
  rw [← finSum_add]
  exact finSum_congr fun j => by poly_ring_r

theorem scMul_smul_left (c : Fin n → Fin n → Fin n → R) (r : R) (x y : Fin n → R) :
    scMul c (fun k => r * x k) y = fun k => r * scMul c x y k := by
  funext k
  simp only [scMul]
  rw [← finSum_mul_left]
  refine finSum_congr fun i => ?_
  rw [← finSum_mul_left]
  exact finSum_congr fun j => by poly_ring_r

theorem scMul_smul_right (c : Fin n → Fin n → Fin n → R) (r : R) (x y : Fin n → R) :
    scMul c x (fun k => r * y k) = fun k => r * scMul c x y k := by
  funext k
  simp only [scMul]
  rw [← finSum_mul_left]
  refine finSum_congr fun i => ?_
  rw [← finSum_mul_left]
  exact finSum_congr fun j => by poly_ring_r

theorem scMul_basis_left (c : Fin n → Fin n → Fin n → R) (i : Fin n) (y : Fin n → R) :
    scMul c (fun k => if k = i then 1 else 0) y = fun k => finSum fun j => y j * c i j k := by
  funext k
  simp only [scMul]
  rw [finSum_eq_single i (fun a ha => finSum_eq_zero fun j => by rw [ite_eq_right ha]; poly_ring_r),
    ite_eq_left rfl]
  exact finSum_congr fun j => by poly_ring_r

theorem scMul_basis_right (c : Fin n → Fin n → Fin n → R) (x : Fin n → R) (j : Fin n) :
    scMul c x (fun k => if k = j then 1 else 0) = fun k => finSum fun i => x i * c i j k := by
  funext k
  simp only [scMul]
  refine finSum_congr fun i => ?_
  rw [finSum_eq_single j (fun b hb => by rw [ite_eq_right hb]; poly_ring_r), ite_eq_left rfl]
  poly_ring_r

/-- `scMul` skipping the zero coefficients of both factors. -/
theorem scMul_eq_sparse [DecidableEq R] (c : Fin n → Fin n → Fin n → R) (x y : Fin n → R) :
    scMul c x y = fun k => finSum fun i => if x i = 0 then 0 else
      finSum fun j => if y j = 0 then 0 else x i * y j * c i j k := by
  funext k
  refine finSum_congr fun i => ?_
  by_cases hx : x i = 0
  · rw [ite_eq_left hx]
    exact finSum_eq_zero fun j => by rw [hx]; poly_ring_r
  · rw [ite_eq_right hx]
    refine finSum_congr fun j => ?_
    by_cases hy : y j = 0
    · rw [ite_eq_left hy, hy]; poly_ring_r
    · rw [ite_eq_right hy]

/-- Associativity of `scMul` from the structure-constant identity
    `Σ_a c i j a * c a k m = Σ_b c j k b * c i b m`. -/
theorem scMul_assoc (c : Fin n → Fin n → Fin n → R)
    (hc : ∀ i j k m, finSum (fun a => c i j a * c a k m) = finSum (fun b => c j k b * c i b m))
    (x y z : Fin n → R) :
    scMul c (scMul c x y) z = scMul c x (scMul c y z) := by
  funext m
  simp only [scMul]
  calc finSum (fun a => finSum fun k =>
          finSum (fun i => finSum fun j => x i * y j * c i j a) * z k * c a k m)
      = finSum (fun a => finSum fun i => finSum fun j => finSum fun k =>
          x i * y j * z k * (c i j a * c a k m)) := finSum_congr fun a => by
        rw [finSum_congr (g := fun k => finSum fun i => finSum fun j =>
            x i * y j * z k * (c i j a * c a k m)) fun k => ?_]
        · rw [finSum_comm]
          exact finSum_congr fun i => finSum_comm _
        · rw [CommRingOps.mul_assoc, ← finSum_mul_right]
          exact finSum_congr fun i => by
            rw [← finSum_mul_right]; exact finSum_congr fun j => by poly_ring_r
    _ = finSum (fun i => finSum fun j => finSum fun k =>
          x i * y j * z k * finSum (fun a => c i j a * c a k m)) := by
        rw [finSum_comm]
        refine finSum_congr fun i => ?_
        rw [finSum_comm]
        refine finSum_congr fun j => ?_
        rw [finSum_comm]
        exact finSum_congr fun k => finSum_mul_left _ _
    _ = finSum (fun i => finSum fun j => finSum fun k =>
          x i * y j * z k * finSum (fun b => c j k b * c i b m)) :=
        finSum_congr fun i => finSum_congr fun j => finSum_congr fun k => by rw [hc]
    _ = finSum (fun i => finSum fun b =>
          x i * finSum (fun j => finSum fun k => y j * z k * c j k b) * c i b m) := by
        refine finSum_congr fun i => ?_
        symm
        rw [finSum_congr (g := fun b => finSum fun j => finSum fun k =>
            x i * y j * z k * (c j k b * c i b m)) fun b => ?_]
        · rw [finSum_comm]
          refine finSum_congr fun j => ?_
          rw [finSum_comm]
          exact finSum_congr fun k => finSum_mul_left _ _
        · rw [← finSum_mul_left, ← finSum_mul_right]
          exact finSum_congr fun j => by
            rw [← finSum_mul_left, ← finSum_mul_right]
            exact finSum_congr fun k => by poly_ring_r

end StructConst

/-! ### The 14-Dimensional Temperley-Lieb Algebra `TL_4(phi)` over `Z[zeta_10]` -/

/-- Elements of `TL_4(phi)` over `Z[zeta_10]`, indexed by the `C_4 = 14` planar basis diagrams. -/
abbrev TL4 := Fin 14 → Zeta10

def tl4Zero : TL4 := fun _ => 0

def tl4Basis (d : Fin 14) : TL4 :=
  fun k => if k = d then 1 else 0

def tl4One : TL4 := tl4Basis tl4IdIdx
def tl4E0 : TL4 := tl4Basis tl4E0Idx
def tl4E1 : TL4 := tl4Basis tl4E1Idx
def tl4E2 : TL4 := tl4Basis tl4E2Idx

def tl4Add (x y : TL4) : TL4 := fun k => x k + y k
def tl4Sub (x y : TL4) : TL4 := fun k => x k - y k
def tl4Smul (r : Zeta10) (x : TL4) : TL4 := fun k => r * x k

/-- Structure constants of `TL_4(phi)`: `d_i * d_j = phi^loops • d_{i∘j}`, read off `mulDiag4`. -/
def tl4Const (i j k : Fin 14) : Zeta10 :=
  if (mulDiag4 i j).1 = k then npow Zeta10.phi (mulDiag4 i j).2 else 0

/-- Exact bilinear multiplication in `TL_4(phi)` using `mulDiag4` and loop weight `phi^loops`. -/
def tl4Mul (x y : TL4) : TL4 := scMul tl4Const x y

/-- Unnormalized exact Markov trace on `TL_4(phi)` using `traceLoops4`. -/
def tl4MarkovTrace (x : TL4) : Zeta10 :=
  finSum fun d => x d * npow Zeta10.phi (traceLoops4 d)

/-- `tl4Mul` skipping zero coefficients, for kernel evaluation of products of sparse vectors. -/
private theorem tl4Mul_eq_sparse : tl4Mul = fun x y k => finSum fun i => if x i = 0 then 0 else
    finSum fun j => if y j = 0 then 0 else x i * y j * tl4Const i j k :=
  funext fun x => funext fun y => scMul_eq_sparse tl4Const x y

theorem tl4Mul_basis_left (i : Fin 14) (y : TL4) :
    tl4Mul (tl4Basis i) y = fun k => finSum fun j => y j * tl4Const i j k :=
  scMul_basis_left tl4Const i y

theorem tl4Mul_basis_right (x : TL4) (j : Fin 14) :
    tl4Mul x (tl4Basis j) = fun k => finSum fun i => x i * tl4Const i j k :=
  scMul_basis_right tl4Const x j

theorem tl4Mul_basis (i j : Fin 14) :
    tl4Mul (tl4Basis i) (tl4Basis j) =
      tl4Smul (npow Zeta10.phi (mulDiag4 i j).2) (tl4Basis (mulDiag4 i j).1) := by
  rw [tl4Mul_basis_left]
  funext k
  rw [finSum_eq_single j (fun b hb => by simp only [tl4Basis, ite_eq_right hb]; poly_ring_r)]
  simp only [tl4Basis, tl4Smul, tl4Const, ↓reduceIte]
  by_cases hk : (mulDiag4 i j).1 = k
  · rw [ite_eq_left hk, ite_eq_left hk.symm]; poly_ring_r
  · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk)]; poly_ring_r

/-- The structure constants satisfy the associativity identity, from `mulDiag4_assoc`. -/
theorem tl4Const_assoc (i j k m : Fin 14) :
    finSum (fun a => tl4Const i j a * tl4Const a k m) =
      finSum (fun b => tl4Const j k b * tl4Const i b m) := by
  have hs : ∀ (p : Fin 14 × Nat) (f : Fin 14 → Zeta10),
      finSum (fun a => (if p.1 = a then npow Zeta10.phi p.2 else 0) * f a) =
        npow Zeta10.phi p.2 * f p.1 := fun p f => by
    rw [finSum_eq_single p.1 (fun a ha => by rw [ite_eq_right (Ne.symm ha)]; poly_ring_r), ite_eq_left rfl]
  have hd : (mulDiag4 (mulDiag4 i j).1 k).1 = (mulDiag4 i (mulDiag4 j k).1).1 :=
    (mulDiag4_assoc i j k).1
  have hl : (mulDiag4 i j).2 + (mulDiag4 (mulDiag4 i j).1 k).2 =
      (mulDiag4 j k).2 + (mulDiag4 i (mulDiag4 j k).1).2 :=
    (mulDiag4_assoc i j k).2
  simp only [tl4Const]
  rw [hs, hs, hd]
  by_cases hm : (mulDiag4 i (mulDiag4 j k).1).1 = m
  · rw [ite_eq_left hm, ite_eq_left hm, ← npow_add, ← npow_add, hl]
  · rw [ite_eq_right hm, ite_eq_right hm]; poly_ring_r

theorem tl4Const_one_left (j k : Fin 14) : tl4Const tl4IdIdx j k = if j = k then 1 else 0 := by
  simp only [tl4Const, mulDiag4_one_left]; rfl

theorem tl4Const_one_right (i k : Fin 14) : tl4Const i tl4IdIdx k = if i = k then 1 else 0 := by
  simp only [tl4Const, mulDiag4_one_right]; rfl

/-- Certified `Zeta10Algebra` instance for `TL_4(phi)` derived from `mulDiag4_assoc`,
    automatically endowing `TL_4(phi)` with `kauffman_braid_mul_inv`, `kauffman_artin_braid`,
    `kauffman_far_comm`, `kauffman_sigma_pow10_eq_one`, and `jw2_idempotent`. -/
instance instZeta10AlgebraTL4 : Zeta10Algebra TL4 where
  zero := tl4Zero
  one := tl4One
  add := tl4Add
  mul := tl4Mul
  smul := tl4Smul
  add_assoc x y z := funext fun k => CommRingOps.add_assoc (x k) (y k) (z k)
  add_comm x y := funext fun k => CommRingOps.add_comm (x k) (y k)
  zero_add x := funext fun k => CommRingOps.zero_add (x k)
  mul_assoc := scMul_assoc tl4Const tl4Const_assoc
  one_mul x := by
    show tl4Mul (tl4Basis tl4IdIdx) x = x
    rw [tl4Mul_basis_left]
    funext k
    simp only [tl4Const_one_left]
    rw [finSum_eq_single k (fun j hj => by rw [ite_eq_right hj]; poly_ring_r), ite_eq_left rfl]
    poly_ring_r
  mul_one x := by
    show tl4Mul x (tl4Basis tl4IdIdx) = x
    rw [tl4Mul_basis_right]
    funext k
    simp only [tl4Const_one_right]
    rw [finSum_eq_single k (fun i hi => by rw [ite_eq_right hi]; poly_ring_r), ite_eq_left rfl]
    poly_ring_r
  left_distrib := scMul_add_right tl4Const
  right_distrib := scMul_add_left tl4Const
  smul_zero r := funext fun _ => CommRingOps.mul_zero r
  zero_smul x := funext fun k => CommRingOps.zero_mul (x k)
  one_smul x := funext fun k => CommRingOps.one_mul (x k)
  smul_add r x y := funext fun k => CommRingOps.left_distrib r (x k) (y k)
  add_smul r s x := funext fun k => CommRingOps.right_distrib r s (x k)
  mul_smul r s x := funext fun k => CommRingOps.mul_assoc r s (x k)
  smul_mul_assoc := scMul_smul_left tl4Const
  mul_smul_comm := scMul_smul_right tl4Const

/-! ### Exact Temperley-Lieb Generator Relations in `TL_4(phi)` -/

theorem tl4_e0_sq : tl4Mul tl4E0 tl4E0 = tl4Smul Zeta10.phi tl4E0 := by
  change tl4Mul (tl4Basis tl4E0Idx) (tl4Basis tl4E0Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E0Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e1_sq : tl4Mul tl4E1 tl4E1 = tl4Smul Zeta10.phi tl4E1 := by
  change tl4Mul (tl4Basis tl4E1Idx) (tl4Basis tl4E1Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E1Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e2_sq : tl4Mul tl4E2 tl4E2 = tl4Smul Zeta10.phi tl4E2 := by
  change tl4Mul (tl4Basis tl4E2Idx) (tl4Basis tl4E2Idx) = tl4Smul Zeta10.phi (tl4Basis tl4E2Idx)
  rw [tl4Mul_basis]; rfl

theorem tl4_e_sq :
    tl4Mul tl4E0 tl4E0 = tl4Smul Zeta10.phi tl4E0 ∧
    tl4Mul tl4E1 tl4E1 = tl4Smul Zeta10.phi tl4E1 ∧
    tl4Mul tl4E2 tl4E2 = tl4Smul Zeta10.phi tl4E2 :=
  ⟨tl4_e0_sq, tl4_e1_sq, tl4_e2_sq⟩

/-- A triple basis product with no closed loops whose composite diagram is `d` equals `d`. -/
private theorem tl4_basis_triple (i j k d : Fin 14)
    (h : (mulDiag4 (mulDiag4 i j).1 k).1 = d ∧
      (mulDiag4 i j).2 + (mulDiag4 (mulDiag4 i j).1 k).2 = 0) :
    tl4Mul (tl4Mul (tl4Basis i) (tl4Basis j)) (tl4Basis k) = tl4Basis d := by
  rw [tl4Mul_basis]
  change Zeta10Algebra.mul (Zeta10Algebra.smul _ _) _ = _
  rw [Zeta10Algebra.smul_mul_assoc]
  change tl4Smul _ (tl4Mul (tl4Basis _) (tl4Basis _)) = _
  rw [tl4Mul_basis]
  change Zeta10Algebra.smul _ (Zeta10Algebra.smul _ _) = _
  rw [← Zeta10Algebra.mul_smul, Zeta10.mul_eq, ← npow_add, h.2, h.1]
  exact Zeta10Algebra.one_smul _

theorem tl4_jones_rel :
    tl4Mul (tl4Mul tl4E0 tl4E1) tl4E0 = tl4E0 ∧
    tl4Mul (tl4Mul tl4E1 tl4E0) tl4E1 = tl4E1 ∧
    tl4Mul (tl4Mul tl4E1 tl4E2) tl4E1 = tl4E1 ∧
    tl4Mul (tl4Mul tl4E2 tl4E1) tl4E2 = tl4E2 ∧
    tl4Mul tl4E0 tl4E2 = tl4Mul tl4E2 tl4E0 :=
  ⟨tl4_basis_triple _ _ _ _ (by decide +kernel), tl4_basis_triple _ _ _ _ (by decide +kernel),
   tl4_basis_triple _ _ _ _ (by decide +kernel), tl4_basis_triple _ _ _ _ (by decide +kernel),
   by
    change tl4Mul (tl4Basis tl4E0Idx) (tl4Basis tl4E2Idx) =
      tl4Mul (tl4Basis tl4E2Idx) (tl4Basis tl4E0Idx)
    rw [tl4Mul_basis, tl4Mul_basis,
      show mulDiag4 tl4E0Idx tl4E2Idx = mulDiag4 tl4E2Idx tl4E0Idx by decide +kernel]⟩

/-- Exact topological Markov loop counts on the identity (`4` loops) and generators `e_0, e_1, e_2` (`3` loops each). -/
theorem traceLoops4_id_and_e :
    traceLoops4 tl4IdIdx = 4 ∧
    traceLoops4 tl4E0Idx = 3 ∧
    traceLoops4 tl4E1Idx = 3 ∧
    traceLoops4 tl4E2Idx = 3 := by
  decide +kernel

/-- Concrete 4-strand Kauffman-Artin braid group relations and order-10 torsion in `TL_4(phi)`,
    inherited directly from `instZeta10AlgebraTL4`. -/
theorem tl4_braid_relations :
    let s0 := Zeta10Algebra.kauffmanSigma tl4E0
    let s1 := Zeta10Algebra.kauffmanSigma tl4E1
    let s2 := Zeta10Algebra.kauffmanSigma tl4E2
    tl4Mul (tl4Mul s0 s1) s0 = tl4Mul (tl4Mul s1 s0) s1 ∧
    tl4Mul (tl4Mul s1 s2) s1 = tl4Mul (tl4Mul s2 s1) s2 ∧
    tl4Mul s0 s2 = tl4Mul s2 s0 ∧
    Zeta10Algebra.pow s0 10 = tl4One ∧
    Zeta10Algebra.pow s1 10 = tl4One ∧
    Zeta10Algebra.pow s2 10 = tl4One := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Zeta10Algebra.kauffman_artin_braid tl4E0 tl4E1 tl4_e0_sq tl4_e1_sq
      tl4_jones_rel.1 tl4_jones_rel.2.1
  · exact Zeta10Algebra.kauffman_artin_braid tl4E1 tl4E2 tl4_e1_sq tl4_e2_sq
      tl4_jones_rel.2.2.1 tl4_jones_rel.2.2.2.1
  · exact Zeta10Algebra.kauffman_far_comm tl4E0 tl4E2 tl4_jones_rel.2.2.2.2
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E0 tl4_e0_sq
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E1 tl4_e1_sq
  · exact Zeta10Algebra.kauffman_sigma_pow10_eq_one tl4E2 tl4_e2_sq

/-! ### Exact Wenzl Recursion for `JW_4` & Machine-Checked Kernel Certificate -/

/-- Wenzl recursion step 1: `JW_2 = 1 - phi^{-1} • e_0`. -/
def tl4JW2 : TL4 := tl4Sub tl4One (tl4Smul Zeta10.phiInv tl4E0)

/-- Wenzl recursion step 2: `JW_3 = JW_2 - 1 • (JW_2 * e_1 * JW_2)`. -/
def tl4JW3 : TL4 := tl4Sub tl4JW2 (tl4Mul (tl4Mul tl4JW2 tl4E1) tl4JW2)

/-- Wenzl recursion step 3: `JW_4 = JW_3 - phi • (JW_3 * e_2 * JW_3)`. -/
def jw4 : TL4 := tl4Sub tl4JW3 (tl4Smul Zeta10.phi (tl4Mul (tl4Mul tl4JW3 tl4E2) tl4JW3))

-- Concrete coefficient vectors of the recursion stages, so that each kernel check
-- evaluates one product of explicit vectors instead of re-expanding nested products.

private def jw2Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 4  => Zeta10.neg Zeta10.phiInv
  | 10 => Zeta10.one
  | _  => Zeta10.zero

private def jw2e1Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 8  => Zeta10.one
  | 12 => Zeta10.neg Zeta10.phiInv
  | _  => Zeta10.zero

private def jw3Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 3  => Zeta10.phiInv
  | 4  => Zeta10.neg Zeta10.one
  | 8  => Zeta10.neg Zeta10.one
  | 10 => Zeta10.one
  | 12 => Zeta10.phiInv
  | _  => Zeta10.zero

private def jw3e2Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 0  => Zeta10.neg Zeta10.one
  | 1  => Zeta10.phiInv
  | 9  => Zeta10.one
  | 11 => Zeta10.neg Zeta10.one
  | 13 => Zeta10.phiInv
  | _  => Zeta10.zero

private def jw4Coeffs (k : Fin 14) : Zeta10 :=
  match k.val with
  | 0  => Zeta10.add Zeta10.one Zeta10.phi
  | 1  => Zeta10.neg Zeta10.phi
  | 2  => Zeta10.neg Zeta10.one
  | 3  => Zeta10.phi
  | 4  => Zeta10.neg Zeta10.phi
  | 5  => Zeta10.neg Zeta10.phi
  | 6  => Zeta10.one
  | 7  => Zeta10.phi
  | 8  => Zeta10.neg (Zeta10.add Zeta10.one Zeta10.phi)
  | 9  => Zeta10.neg Zeta10.phi
  | 10 => Zeta10.one
  | 11 => Zeta10.phi
  | 12 => Zeta10.phi
  | _  => Zeta10.neg Zeta10.one

private theorem tl4_ext {x y : TL4} (h : ∀ k, x k = y k) : x = y := funext h

private theorem tl4JW2_eq : tl4JW2 = jw2Coeffs := tl4_ext (by decide +kernel)

private theorem tl4JW3_eq : tl4JW3 = jw3Coeffs := by
  have h : tl4Mul jw2Coeffs tl4E1 = jw2e1Coeffs :=
    tl4_ext (by rw [tl4Mul_eq_sparse]; decide +kernel)
  unfold tl4JW3
  rw [tl4JW2_eq, h]
  exact tl4_ext (by rw [tl4Mul_eq_sparse]; decide +kernel)

private theorem tl4JW4_eq : jw4 = jw4Coeffs := by
  have h : tl4Mul jw3Coeffs tl4E2 = jw3e2Coeffs :=
    tl4_ext (by rw [tl4Mul_eq_sparse]; decide +kernel)
  unfold jw4
  rw [tl4JW3_eq, h]
  exact tl4_ext (by rw [tl4Mul_eq_sparse]; decide +kernel)

/-- Every non-identity planar diagram in `TL_4` has a bottom cup (`d * e_i = phi • d`). -/
theorem tl4_nonid_has_bottom_cup :
    ∀ d : Fin 14, d ≠ tl4IdIdx →
      mulDiag4 d tl4E0Idx = (d, 1) ∨ mulDiag4 d tl4E1Idx = (d, 1) ∨ mulDiag4 d tl4E2Idx = (d, 1) := by
  decide +kernel

/-- Every non-identity planar diagram in `TL_4` has a top cap (`e_j * d = phi • d`). -/
theorem tl4_nonid_has_top_cap :
    ∀ d : Fin 14, d ≠ tl4IdIdx →
      mulDiag4 tl4E0Idx d = (d, 1) ∨ mulDiag4 tl4E1Idx d = (d, 1) ∨ mulDiag4 tl4E2Idx d = (d, 1) := by
  decide +kernel

theorem jw4_annihilates_all_e :
    (tl4Mul tl4E0 jw4 = tl4Zero ∧ tl4Mul tl4E1 jw4 = tl4Zero ∧ tl4Mul tl4E2 jw4 = tl4Zero) ∧
    (tl4Mul jw4 tl4E0 = tl4Zero ∧ tl4Mul jw4 tl4E1 = tl4Zero ∧ tl4Mul jw4 tl4E2 = tl4Zero) := by
  rw [tl4JW4_eq, tl4Mul_eq_sparse]
  exact ⟨⟨tl4_ext (by decide +kernel), tl4_ext (by decide +kernel), tl4_ext (by decide +kernel)⟩,
    ⟨tl4_ext (by decide +kernel), tl4_ext (by decide +kernel), tl4_ext (by decide +kernel)⟩⟩

/-- Every non-identity basis diagram left-annihilates `JW_4`; the identity preserves `JW_4`. -/
theorem jw4_basis_left (d : Fin 14) :
    tl4Mul (tl4Basis d) jw4 = if d = tl4IdIdx then jw4 else tl4Zero := by
  by_cases hd : d = tl4IdIdx
  · rw [ite_eq_left hd, hd]
    exact Zeta10Algebra.one_mul jw4
  · rw [ite_eq_right hd]
    have hcup : ∀ g, mulDiag4 d g = (d, 1) → tl4Mul (tl4Basis g) jw4 = tl4Zero →
        tl4Mul (tl4Basis d) jw4 = tl4Zero := fun g h hg =>
      Zeta10Algebra.mul_eq_zero_of_mul_left (j := jw4)
        (show tl4Mul (tl4Basis d) (tl4Basis g) = tl4Smul Zeta10.phi (tl4Basis d) by
          rw [tl4Mul_basis, h]; rfl) hg
    have ⟨⟨h0, h1, h2⟩, _⟩ := jw4_annihilates_all_e
    rcases tl4_nonid_has_bottom_cup d hd with h | h | h
    · exact hcup _ h h0
    · exact hcup _ h h1
    · exact hcup _ h h2

/-- Every non-identity basis diagram right-annihilates `JW_4`; the identity preserves `JW_4`. -/
theorem jw4_basis_right (d : Fin 14) :
    tl4Mul jw4 (tl4Basis d) = if d = tl4IdIdx then jw4 else tl4Zero := by
  by_cases hd : d = tl4IdIdx
  · rw [ite_eq_left hd, hd]
    exact Zeta10Algebra.mul_one jw4
  · rw [ite_eq_right hd]
    have hcap : ∀ g, mulDiag4 g d = (d, 1) → tl4Mul jw4 (tl4Basis g) = tl4Zero →
        tl4Mul jw4 (tl4Basis d) = tl4Zero := fun g h hg =>
      Zeta10Algebra.mul_eq_zero_of_mul_right (j := jw4)
        (show tl4Mul (tl4Basis g) (tl4Basis d) = tl4Smul Zeta10.phi (tl4Basis d) by
          rw [tl4Mul_basis, h]; rfl) hg
    have ⟨_, ⟨h0, h1, h2⟩⟩ := jw4_annihilates_all_e
    rcases tl4_nonid_has_top_cap d hd with h | h | h
    · exact hcap _ h h0
    · exact hcap _ h h1
    · exact hcap _ h h2

/-- Universal left-absorption: for every `x in TL_4(phi)`, `x * JW_4 = (x id) • JW_4`. -/
theorem jw4_absorbs_left (x : TL4) :
    tl4Mul x jw4 = tl4Smul (x tl4IdIdx) jw4 := by
  funext k
  have hrow : ∀ i, finSum (fun j => x i * jw4 j * tl4Const i j k) =
      x i * tl4Mul (tl4Basis i) jw4 k := fun i => by
    rw [tl4Mul_basis_left, ← finSum_mul_left]
    exact finSum_congr fun j => CommRingOps.mul_assoc _ _ _
  show finSum (fun i => finSum fun j => x i * jw4 j * tl4Const i j k) = x tl4IdIdx * jw4 k
  simp only [hrow, jw4_basis_left]
  rw [finSum_eq_single tl4IdIdx (fun i hi => by rw [ite_eq_right hi]; exact CommRingOps.mul_zero _),
    ite_eq_left rfl]

/-- Universal right-absorption: for every `x in TL_4(phi)`, `JW_4 * x = (x id) • JW_4`. -/
theorem jw4_absorbs_right (x : TL4) :
    tl4Mul jw4 x = tl4Smul (x tl4IdIdx) jw4 := by
  funext k
  have hcol : ∀ j, finSum (fun i => jw4 i * x j * tl4Const i j k) =
      x j * tl4Mul jw4 (tl4Basis j) k := fun j => by
    rw [tl4Mul_basis_right, ← finSum_mul_left]
    exact finSum_congr fun i => by poly_ring_r
  show finSum (fun i => finSum fun j => jw4 i * x j * tl4Const i j k) = x tl4IdIdx * jw4 k
  rw [finSum_comm]
  simp only [hcol, jw4_basis_right]
  rw [finSum_eq_single tl4IdIdx (fun j hj => by rw [ite_eq_right hj]; exact CommRingOps.mul_zero _),
    ite_eq_left rfl]

-- Flagship `JW_4` Kernel Certificates

theorem jw4_id_coeff : jw4 tl4IdIdx = Zeta10.one := by
  rw [tl4JW4_eq]; rfl

theorem jw4_nonzero : jw4 ≠ tl4Zero := by
  intro h
  have h1 := congrFun h tl4IdIdx
  rw [jw4_id_coeff] at h1
  exact (by decide : Zeta10.one ≠ Zeta10.zero) h1

theorem jw4_idempotent : tl4Mul jw4 jw4 = jw4 := by
  rw [jw4_absorbs_left jw4, jw4_id_coeff]
  exact Zeta10Algebra.one_smul jw4

theorem jw4_central (x : TL4) : tl4Mul x jw4 = tl4Mul jw4 x := by
  rw [jw4_absorbs_left x, jw4_absorbs_right x]

/-- Exact Markov trace vanishing `tr_Markov(JW_4) = Delta_4 = 0`. -/
theorem jw4_markov_trace_zero : tl4MarkovTrace jw4 = Zeta10.zero := by
  rw [tl4JW4_eq]
  decide +kernel

/-- Full two-sided Markov radical certificate:
    for every `x in TL_4(phi)`, `tr_Markov(x * JW_4) = 0` and `tr_Markov(JW_4 * x) = 0`. -/
theorem jw4_in_markov_radical (x : TL4) :
    tl4MarkovTrace (tl4Mul x jw4) = Zeta10.zero ∧
    tl4MarkovTrace (tl4Mul jw4 x) = Zeta10.zero := by
  have hsmul : tl4MarkovTrace (tl4Smul (x tl4IdIdx) jw4) = Zeta10.zero := by
    show finSum (fun d => x tl4IdIdx * jw4 d * npow Zeta10.phi (traceLoops4 d)) = 0
    rw [finSum_congr fun d => CommRingOps.mul_assoc _ _ _, finSum_mul_left]
    show x tl4IdIdx * tl4MarkovTrace jw4 = 0
    rw [jw4_markov_trace_zero]
    exact CommRingOps.mul_zero _
  rw [jw4_absorbs_left x, jw4_absorbs_right x]
  exact ⟨hsmul, hsmul⟩

end PvPCore
