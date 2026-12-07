/-
  PvPCore/GoldenTL.lean
  Exact cyclotomic ring Z[zeta_10], Fibonacci quantum dimensions (JW_4 units),
  abstract Kauffman-Artin braid & Jones-Wenzl theorems, and Galois hyperbolic dualization.
-/

import PvPCore.Dyadic

namespace PvPCore

/-- Exact element `c0 + c1*z + c2*z^2 + c3*z^3` in `Z[zeta_10]`,
    where `z = e^{2*pi*i/10}` satisfies `z^4 - z^3 + z^2 - z + 1 = 0` (`z^5 = -1`, `z^6 = -z`). -/
structure Zeta10 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving Repr, DecidableEq

namespace Zeta10

def zero : Zeta10 := ⟨0, 0, 0, 0⟩
def one : Zeta10 := ⟨1, 0, 0, 0⟩
def zeta : Zeta10 := ⟨0, 1, 0, 0⟩

/-- Golden ratio `phi = (1 + sqrt(5))/2 = 2 cos(pi/5) = z + z^{-1} = 1 + z^2 - z^3`. -/
def phi : Zeta10 := ⟨1, 0, 1, -1⟩

/-- Inverse golden ratio `phi^{-1} = phi - 1 = z^2 - z^3`. -/
def phiInv : Zeta10 := ⟨0, 0, 1, -1⟩

/-- Kauffman bracket parameter `A = e^{3*pi*i/5} = z^3`. -/
def kauffmanA : Zeta10 := ⟨0, 0, 0, 1⟩

/-- Inverse Kauffman parameter `A^{-1} = e^{-3*pi*i/5} = -z^2`. -/
def kauffmanAInv : Zeta10 := ⟨0, 0, -1, 0⟩

def add (x y : Zeta10) : Zeta10 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Zeta10) : Zeta10 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Zeta10) : Zeta10 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Exact product reduced modulo `z^4 = z^3 - z^2 + z - 1`, `z^5 = -1`, `z^6 = -z`. -/
def mul (x y : Zeta10) : Zeta10 :=
  let p0 := x.c0 * y.c0
  let p1 := x.c0 * y.c1 + x.c1 * y.c0
  let p2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let p3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let p4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let p5 := x.c2 * y.c3 + x.c3 * y.c2
  let p6 := x.c3 * y.c3
  ⟨p0 - p5 - p4, p1 - p6 + p4, p2 - p4, p3 + p4⟩

/-- Complex conjugation `z |-> z^{-1} = -z^4 = 1 - z + z^2 - z^3`. -/
def conj (x : Zeta10) : Zeta10 :=
  ⟨x.c0 + x.c1, -x.c1, x.c1 - x.c3, -x.c1 - x.c2⟩

/-- Galois automorphism `tau : z |-> z^3` generating `Gal(Q(zeta_10)/Q) ≅ Z/4Z`:
    `tau(1) = 1`, `tau(z) = z^3`, `tau(z^2) = -z`, `tau(z^3) = 1 - z + z^2 - z^3`. -/
def galoisTau (x : Zeta10) : Zeta10 :=
  ⟨x.c0 + x.c3, -x.c2 - x.c3, x.c3, x.c1 - x.c3⟩

instance : Zero Zeta10 := ⟨zero⟩
instance : One Zeta10 := ⟨one⟩
instance : Add Zeta10 := ⟨add⟩
instance : Sub Zeta10 := ⟨sub⟩
instance : Neg Zeta10 := ⟨neg⟩
instance : Mul Zeta10 := ⟨mul⟩

def pow (x : Zeta10) : Nat → Zeta10
  | 0 => one
  | k + 1 => mul (pow x k) x

/-- Componentwise `Zeta10` identities: split every `Zeta10` local into its four `Int`
    coordinates, unfold the operations, and close each coordinate with `poly_ring_r`. -/
macro "z10_ring" : tactic => `(tactic| (
  cases_type Zeta10
  try simp only [Zeta10.add, Zeta10.neg, Zeta10.sub, Zeta10.mul, Zeta10.zero, Zeta10.one,
    Zeta10.conj, Zeta10.galoisTau, Zeta10.mk.injEq]
  repeat' (first | apply And.intro | exact True.intro | poly_ring_r)))

-- Commutative ring axioms for `Zeta10`

theorem add_comm (x y : Zeta10) : add x y = add y x := by
  z10_ring

theorem add_assoc (x y z : Zeta10) : add (add x y) z = add x (add y z) := by
  z10_ring

theorem zero_add (x : Zeta10) : add zero x = x := by
  cases x; simp [add, zero]

theorem add_zero (x : Zeta10) : add x zero = x := by
  cases x; simp [add, zero]

theorem add_neg (x : Zeta10) : add x (neg x) = zero := by
  z10_ring

theorem neg_add (x : Zeta10) : add (neg x) x = zero := by
  z10_ring

theorem mul_comm (x y : Zeta10) : mul x y = mul y x := by
  z10_ring

theorem mul_assoc (x y z : Zeta10) : mul (mul x y) z = mul x (mul y z) := by
  z10_ring

theorem one_mul (x : Zeta10) : mul one x = x := by
  cases x; simp [mul, one]

theorem mul_one (x : Zeta10) : mul x one = x := by
  cases x; simp [mul, one]

theorem zero_mul (x : Zeta10) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem mul_zero (x : Zeta10) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem left_distrib (x y z : Zeta10) : mul x (add y z) = add (mul x y) (mul x z) := by
  z10_ring

theorem right_distrib (x y z : Zeta10) : mul (add x y) z = add (mul x z) (mul y z) := by
  z10_ring

theorem sub_eq_add_neg (x y : Zeta10) : sub x y = add x (neg y) := by z10_ring

end Zeta10

instance : CommRingOps Zeta10 where
  add_comm := Zeta10.add_comm
  add_assoc := Zeta10.add_assoc
  zero_add := Zeta10.zero_add
  add_neg := Zeta10.add_neg
  sub_eq_add_neg := Zeta10.sub_eq_add_neg
  mul_comm := Zeta10.mul_comm
  mul_assoc := Zeta10.mul_assoc
  one_mul := Zeta10.one_mul
  left_distrib := Zeta10.left_distrib

namespace Zeta10

-- Cyclotomic, golden ratio, and Kauffman bracket identities

theorem zeta_cyclotomic :
    add (sub (add (sub (pow zeta 4) (pow zeta 3)) (pow zeta 2)) zeta) one = zero := rfl

theorem zeta_pow5 : pow zeta 5 = neg one := rfl

theorem zeta_pow10 : pow zeta 10 = one := rfl

theorem phi_mul_phiInv : mul phi phiInv = one := rfl

theorem phi_sq : mul phi phi = add phi one := rfl

theorem kauffmanA_mul_inv : mul kauffmanA kauffmanAInv = one := rfl

theorem kauffman_inv_mul_A : mul kauffmanAInv kauffmanA = one := rfl

theorem kauffman_loop_id :
    neg (add (mul kauffmanA kauffmanA) (mul kauffmanAInv kauffmanAInv)) = phi := rfl

theorem kauffman_loop_zero :
    add (add (mul kauffmanA kauffmanA) (mul kauffmanAInv kauffmanAInv)) phi = zero := rfl

theorem kauffman_artin_coeff_zero :
    add (add kauffmanA (mul kauffmanAInv phi)) (pow kauffmanAInv 3) = zero := rfl

-- Complex conjugation homomorphism

theorem conj_involutive (x : Zeta10) : conj (conj x) = x := by
  z10_ring

theorem conj_add (x y : Zeta10) : conj (add x y) = add (conj x) (conj y) := by
  z10_ring

theorem conj_mul (x y : Zeta10) : conj (mul x y) = mul (conj x) (conj y) := by
  z10_ring

theorem conj_phi : conj phi = phi := rfl

theorem conj_kauffmanA : conj kauffmanA = kauffmanAInv := rfl

-- Galois automorphism `galoisTau : z |-> z^3` and compact-to-hyperbolic dualization

theorem galoisTau_zero : galoisTau zero = zero := rfl

theorem galoisTau_one : galoisTau one = one := rfl

theorem galoisTau_zeta : galoisTau zeta = pow zeta 3 := rfl

theorem galoisTau_add (x y : Zeta10) : galoisTau (add x y) = add (galoisTau x) (galoisTau y) := by
  z10_ring

theorem galoisTau_neg (x : Zeta10) : galoisTau (neg x) = neg (galoisTau x) := by
  z10_ring

theorem galoisTau_sub (x y : Zeta10) : galoisTau (sub x y) = sub (galoisTau x) (galoisTau y) := by
  z10_ring

theorem galoisTau_mul (x y : Zeta10) : galoisTau (mul x y) = mul (galoisTau x) (galoisTau y) := by
  z10_ring

theorem galoisTau_sq_eq_conj (x : Zeta10) : galoisTau (galoisTau x) = conj x := by
  z10_ring

theorem galoisTau_pow4 (x : Zeta10) :
    galoisTau (galoisTau (galoisTau (galoisTau x))) = x := by
  rw [galoisTau_sq_eq_conj, galoisTau_sq_eq_conj, conj_involutive]

theorem galoisTau_exact_order4 :
    galoisTau zeta ≠ zeta ∧
    galoisTau (galoisTau zeta) ≠ zeta ∧
    galoisTau (galoisTau (galoisTau zeta)) ≠ zeta := by
  decide

/-- Galois dualization bridge: `tau(phi) = -phi^{-1} = (1 - sqrt(5))/2`,
    mapping compact `SU(2)_3` loop value `phi` to hyperbolic `SU(1,1)` loop value `-phi^{-1}`. -/
theorem galoisTau_phi : galoisTau phi = neg phiInv := rfl

theorem galoisTau_phiInv : galoisTau phiInv = neg phi := rfl

-- Chebyshev quantum dimensions `Delta_m` and exact `JW_4` unit certificate

/-- Quantum dimensions `Delta_m = U_m(phi / 2)`:
    `Delta_0 = 1, Delta_1 = phi, Delta_2 = phi, Delta_3 = 1, Delta_4 = 0`. -/
def qdim : Nat → Zeta10
  | 0 => one
  | 1 => phi
  | m + 2 => sub (mul phi (qdim (m + 1))) (qdim m)

theorem qdim_0 : qdim 0 = one := rfl
theorem qdim_1 : qdim 1 = phi := rfl
theorem qdim_2 : qdim 2 = phi := rfl
theorem qdim_3 : qdim 3 = one := rfl
theorem qdim_4 : qdim 4 = zero := rfl

/-- Every intermediate quantum dimension `Delta_0, Delta_1, Delta_2, Delta_3` in the
    4-strand Wenzl recursion for `JW_4` is a unit in `Z[zeta_10]`, guaranteeing zero denominators,
    while `Delta_4 = 0` certifies that `JW_4` generates the negligible Markov radical. -/
theorem jw4_qdim_units :
    (∃ u, mul (qdim 0) u = one) ∧
    (∃ u, mul (qdim 1) u = one) ∧
    (∃ u, mul (qdim 2) u = one) ∧
    (∃ u, mul (qdim 3) u = one) ∧
    qdim 4 = zero :=
  ⟨⟨one, rfl⟩, ⟨phiInv, rfl⟩, ⟨phiInv, rfl⟩, ⟨one, rfl⟩, rfl⟩

theorem galoisTau_qdim_1 : galoisTau (qdim 1) = neg phiInv := rfl
theorem galoisTau_qdim_4 : galoisTau (qdim 4) = zero := rfl

end Zeta10

/-! ### Abstract Associative `Zeta10`-Algebras, Kauffman-Artin Braids, and Jones-Wenzl Projectors -/

/-- Any associative unital algebra over `Z[zeta_10]` (e.g., `TL_n(phi)` or `Mat d d Zeta10`). -/
class Zeta10Algebra (α : Type u) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  smul : Zeta10 → α → α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_zero : ∀ r, smul r zero = zero
  zero_smul : ∀ x, smul Zeta10.zero x = zero
  one_smul : ∀ x, smul Zeta10.one x = x
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (Zeta10.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (Zeta10.mul r s) x = smul r (smul s x)
  smul_mul_assoc : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  mul_smul_comm : ∀ r x y, mul x (smul r y) = smul r (mul x y)

namespace Zeta10Algebra

variable {α : Type u} [Zeta10Algebra α]

theorem add_zero (x : α) : add x zero = x := by
  rw [add_comm, zero_add]

theorem zero_mul (x : α) : mul zero x = zero := by
  calc mul zero x
      = mul (smul Zeta10.zero one) x := by rw [zero_smul]
    _ = smul Zeta10.zero (mul one x) := smul_mul_assoc _ _ _
    _ = zero := zero_smul _

theorem mul_zero (x : α) : mul x zero = zero := by
  calc mul x zero
      = mul x (smul Zeta10.zero one) := by rw [zero_smul]
    _ = smul Zeta10.zero (mul x one) := mul_smul_comm _ _ _
    _ = zero := zero_smul _

/-- Subtraction via scalar multiplication by `-1`. -/
def sub (x y : α) : α :=
  add x (smul (Zeta10.neg Zeta10.one) y)

/-- Kauffman braid generator `sigma(e) = A * 1 + A^{-1} * e`. -/
def kauffmanSigma (e : α) : α :=
  add (smul Zeta10.kauffmanA one) (smul Zeta10.kauffmanAInv e)

/-- Inverse Kauffman braid generator `sigma^{-1}(e) = A^{-1} * 1 + A * e`. -/
def kauffmanSigmaInv (e : α) : α :=
  add (smul Zeta10.kauffmanAInv one) (smul Zeta10.kauffmanA e)

/-- Abstract Kauffman-Braid Right Invertibility:
    for any `e` in any `Zeta10`-algebra with `e^2 = phi • e`, `sigma(e) * sigma^{-1}(e) = 1`. -/
theorem kauffman_braid_mul_inv (e : α) (he : mul e e = smul Zeta10.phi e) :
    mul (kauffmanSigma e) (kauffmanSigmaInv e) = one := by
  unfold kauffmanSigma kauffmanSigmaInv
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul, one_mul, mul_one, he]
  rw [add_assoc, ← add_smul, ← add_smul]
  have h1 : Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanA = Zeta10.one := rfl
  have h0 : Zeta10.add (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanAInv)
      (Zeta10.add (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanA)
        (Zeta10.mul Zeta10.kauffmanA (Zeta10.mul Zeta10.kauffmanAInv Zeta10.phi))) =
      Zeta10.zero := rfl
  rw [h1, h0, one_smul, zero_smul, add_zero]

/-- Abstract Kauffman-Braid Left Invertibility: `sigma^{-1}(e) * sigma(e) = 1`. -/
theorem kauffman_braid_inv_mul (e : α) (he : mul e e = smul Zeta10.phi e) :
    mul (kauffmanSigmaInv e) (kauffmanSigma e) = one := by
  unfold kauffmanSigma kauffmanSigmaInv
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul, one_mul, mul_one, he]
  rw [add_assoc, ← add_smul, ← add_smul]
  have h1 : Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanAInv = Zeta10.one := rfl
  have h0 : Zeta10.add (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanA)
      (Zeta10.add (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanAInv)
        (Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul Zeta10.kauffmanA Zeta10.phi))) =
      Zeta10.zero := rfl
  rw [h1, h0, one_smul, zero_smul, add_zero]

/-- Far commutativity: commuting TL generators induce commuting braid generators. -/
theorem kauffman_far_comm (e1 e2 : α) (hcomm : mul e1 e2 = mul e2 e1) :
    mul (kauffmanSigma e1) (kauffmanSigma e2) = mul (kauffmanSigma e2) (kauffmanSigma e1) := by
  unfold kauffmanSigma
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul, one_mul, mul_one, hcomm]
  rw [Zeta10.mul_comm Zeta10.kauffmanA Zeta10.kauffmanAInv]
  rw [add_assoc, add_assoc]
  congr 1
  rw [← add_assoc, add_comm (smul _ e1) (smul _ e2), add_assoc]

/-- Symmetric normal form for a triple Kauffman braid product `sigma(x) * sigma(y) * sigma(x)`. -/
private theorem kauffman_triple_normal_form (x y : α)
    (hx : mul x x = smul Zeta10.phi x)
    (hxyx : mul (mul x y) x = x) :
    mul (mul (kauffmanSigma x) (kauffmanSigma y)) (kauffmanSigma x) =
      add (smul (Zeta10.pow Zeta10.kauffmanA 3) one)
        (add (add (smul Zeta10.kauffmanA x) (smul Zeta10.kauffmanA y))
          (add (smul Zeta10.kauffmanAInv (mul x y)) (smul Zeta10.kauffmanAInv (mul y x)))) := by
  unfold kauffmanSigma
  simp only [left_distrib, right_distrib, smul_add, smul_mul_assoc, mul_smul_comm, ← mul_smul,
    one_mul, mul_one, hx, hxyx]
  -- Simplify every concrete `Zeta10` scalar monomial by `rfl`
  have c1 : Zeta10.mul Zeta10.kauffmanA (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanA) =
      Zeta10.pow Zeta10.kauffmanA 3 := rfl
  have c2 : Zeta10.mul Zeta10.kauffmanA (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanAInv) =
      Zeta10.kauffmanA := rfl
  have c3 : Zeta10.mul Zeta10.kauffmanA (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanA) =
      Zeta10.kauffmanA := rfl
  have c4 : Zeta10.mul Zeta10.kauffmanA (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanAInv) =
      Zeta10.kauffmanAInv := rfl
  have c5 : Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanA) =
      Zeta10.kauffmanA := rfl
  have c6 : Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul (Zeta10.mul Zeta10.kauffmanA Zeta10.kauffmanAInv) Zeta10.phi) =
      Zeta10.mul Zeta10.kauffmanAInv Zeta10.phi := rfl
  have c7 : Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanA) =
      Zeta10.kauffmanAInv := rfl
  have hcoeffX :
      Zeta10.add (Zeta10.add Zeta10.kauffmanA Zeta10.kauffmanA)
        (Zeta10.add (Zeta10.mul Zeta10.kauffmanAInv Zeta10.phi)
          (Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanAInv))) =
      Zeta10.kauffmanA := rfl
  rw [c1, c2, c3, c4, c5, c6, c7]
  -- Collect the 8 terms into the symmetric 5-term normal form
  let t1 := smul (Zeta10.pow Zeta10.kauffmanA 3) (one (α := α))
  let tx1 := smul Zeta10.kauffmanA x
  let ty := smul Zeta10.kauffmanA y
  let txy := smul Zeta10.kauffmanAInv (mul x y)
  let tyx := smul Zeta10.kauffmanAInv (mul y x)
  let tx2 := smul (Zeta10.mul Zeta10.kauffmanAInv Zeta10.phi) x
  let tx3 := smul (Zeta10.mul Zeta10.kauffmanAInv (Zeta10.mul Zeta10.kauffmanAInv Zeta10.kauffmanAInv)) x
  change add (add (add t1 tx1) (add ty txy)) (add (add tx1 tx2) (add tyx tx3)) =
    add t1 (add (add tx1 ty) (add txy tyx))
  have hsumX : add (add tx1 tx1) (add tx2 tx3) = tx1 := by
    dsimp only [tx1, tx2, tx3]
    rw [← add_smul, ← add_smul, ← add_smul, hcoeffX]
  calc add (add (add t1 tx1) (add ty txy)) (add (add tx1 tx2) (add tyx tx3))
      = add t1 (add (add tx1 (add ty txy)) (add (add tx1 tx2) (add tyx tx3))) := by
          rw [add_assoc t1 tx1, add_assoc t1]
    _ = add t1 (add (add (add tx1 tx1) (add tx2 tx3)) (add ty (add txy tyx))) := by
          congr 1
          have p1 : add (add tx1 tx2) (add tyx tx3) = add (add tx1 (add tx2 tx3)) tyx := by
            rw [add_comm tyx tx3, ← add_assoc, add_assoc tx1 tx2 tx3]
          rw [p1]
          have p2 : add (add tx1 (add ty txy)) (add (add tx1 (add tx2 tx3)) tyx) =
              add (add tx1 (add tx1 (add tx2 tx3))) (add (add ty txy) tyx) := by
            rw [add_assoc tx1 (add ty txy),
                add_comm (add ty txy) (add (add tx1 (add tx2 tx3)) tyx),
                add_assoc (add tx1 (add tx2 tx3)) tyx (add ty txy),
                ← add_assoc tx1 (add tx1 (add tx2 tx3)),
                add_comm tyx (add ty txy)]
          rw [p2]
          congr 1
          · rw [add_assoc]
          · rw [add_assoc]
    _ = add t1 (add tx1 (add ty (add txy tyx))) := by
          rw [hsumX]
    _ = add t1 (add (add tx1 ty) (add txy tyx)) := by
          rw [← add_assoc tx1 ty]

/-- Abstract Artin Braid Theorem:
    in any associative unital `Zeta10`-algebra, Temperley-Lieb generators `e1, e2`
    (`e_i^2 = phi • e_i`, `e1 e2 e1 = e1`, `e2 e1 e2 = e2`) satisfy the exact
    Artin braid relation `sigma(e1) * sigma(e2) * sigma(e1) = sigma(e2) * sigma(e1) * sigma(e2)`. -/
theorem kauffman_artin_braid (e1 e2 : α)
    (he1 : mul e1 e1 = smul Zeta10.phi e1)
    (he2 : mul e2 e2 = smul Zeta10.phi e2)
    (h121 : mul (mul e1 e2) e1 = e1)
    (h212 : mul (mul e2 e1) e2 = e2) :
    mul (mul (kauffmanSigma e1) (kauffmanSigma e2)) (kauffmanSigma e1) =
    mul (mul (kauffmanSigma e2) (kauffmanSigma e1)) (kauffmanSigma e2) := by
  rw [kauffman_triple_normal_form e1 e2 he1 h121]
  rw [kauffman_triple_normal_form e2 e1 he2 h212]
  rw [add_comm (smul Zeta10.kauffmanA e1) (smul Zeta10.kauffmanA e2)]
  rw [add_comm (smul Zeta10.kauffmanAInv (mul e1 e2)) (smul Zeta10.kauffmanAInv (mul e2 e1))]

/-- Exact zero-denominator 2-strand Jones-Wenzl projector `JW_2 = 1 - phi^{-1} • e1`. -/
def jw2 (e1 : α) : α :=
  sub one (smul Zeta10.phiInv e1)

theorem jw2_annihilate_left (e1 : α) (he1 : mul e1 e1 = smul Zeta10.phi e1) :
    mul e1 (jw2 e1) = zero := by
  unfold jw2 sub
  rw [left_distrib, mul_one, mul_smul_comm, mul_smul_comm, he1, ← mul_smul, ← mul_smul]
  conv => lhs; arg 1; rw [← one_smul e1]
  rw [← add_smul]
  have hzero : Zeta10.add Zeta10.one
      (Zeta10.mul (Zeta10.mul (Zeta10.neg Zeta10.one) Zeta10.phiInv) Zeta10.phi) = Zeta10.zero := rfl
  rw [hzero, zero_smul]

theorem jw2_annihilate_right (e1 : α) (he1 : mul e1 e1 = smul Zeta10.phi e1) :
    mul (jw2 e1) e1 = zero := by
  unfold jw2 sub
  rw [right_distrib, one_mul, smul_mul_assoc, smul_mul_assoc, he1, ← mul_smul, ← mul_smul]
  conv => lhs; arg 1; rw [← one_smul e1]
  rw [← add_smul]
  have hzero : Zeta10.add Zeta10.one
      (Zeta10.mul (Zeta10.mul (Zeta10.neg Zeta10.one) Zeta10.phiInv) Zeta10.phi) = Zeta10.zero := rfl
  rw [hzero, zero_smul]

theorem jw2_idempotent (e1 : α) (he1 : mul e1 e1 = smul Zeta10.phi e1) :
    mul (jw2 e1) (jw2 e1) = jw2 e1 := by
  conv => lhs; arg 1; unfold jw2 sub
  rw [right_distrib, one_mul, smul_mul_assoc, smul_mul_assoc]
  rw [jw2_annihilate_left e1 he1, smul_zero, smul_zero, add_zero]

end Zeta10Algebra

/-! ### Concrete Matrix Algebra Instance `Zeta10Algebra (Mat n n Zeta10)` -/

/-- Every finite square matrix ring `Mat n n Zeta10` is a `Zeta10Algebra`,
    automatically inheriting `kauffman_braid_mul_inv`, `kauffman_artin_braid`, and `jw2_idempotent`. -/
instance instZeta10AlgebraMat (n : Nat) : Zeta10Algebra (Mat n n Zeta10) where
  zero := matZero n n
  one := matId n
  add := matAdd
  mul := matMul
  smul := matScale
  add_assoc A B C := by funext i j; exact Zeta10.add_assoc _ _ _
  add_comm A B := by funext i j; exact Zeta10.add_comm _ _
  zero_add A := by funext i j; exact Zeta10.zero_add _
  mul_assoc := matMul_assoc
  one_mul := matMul_id_left
  mul_one := matMul_id_right
  left_distrib := matMul_add_right
  right_distrib := matMul_add_left
  smul_zero r := by funext i j; exact Zeta10.mul_zero r
  zero_smul A := by funext i j; exact Zeta10.zero_mul (A i j)
  one_smul A := by funext i j; exact Zeta10.one_mul (A i j)
  smul_add r A B := by funext i j; exact Zeta10.left_distrib r (A i j) (B i j)
  add_smul r s A := by funext i j; exact Zeta10.right_distrib r s (A i j)
  mul_smul r s A := by funext i j; exact Zeta10.mul_assoc r s (A i j)
  smul_mul_assoc := matMul_scale_left
  mul_smul_comm := matMul_scale_right

end PvPCore
