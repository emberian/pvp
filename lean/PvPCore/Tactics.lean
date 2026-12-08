/-
  PvPCore/Tactics.lean
  A reflective, `Classical.choice`-free commutative-ring normalizer `poly_ring_r` over any
  `CommRingOps R`: both sides are reified into a sparse multivariate polynomial expression,
  expanded to `(exponent vector, Int coefficient)` monomials, collected, and their difference is
  checked to vanish by kernel evaluation. `cases_type T` splits structure-typed locals, so
  componentwise identities (`z10_ring`, `zphi_ring`) reduce to `Int` instances of `poly_ring_r`;
  `dyadic_ring` (in `Dyadic.lean`) proves identities modulo `≈` through the quotient `DyadicQ`.
-/

import Lean
import PvPCore.Algebra

namespace PvPCore

open CommRingOps

/-! ### Powers -/

/-- Natural powers in a `CommRingOps` ring. -/
def npow {R : Type} [CommRingOps R] (x : R) : Nat → R
  | 0 => 1
  | n + 1 => npow x n * x

theorem npow_add {R : Type} [CommRingOps R] (x : R) (m n : Nat) :
    npow x (m + n) = npow x m * npow x n := by
  induction n with
  | zero => show npow x m = npow x m * 1; rw [mul_one]
  | succ n ih =>
      show npow x (m + n) * x = npow x m * (npow x n * x)
      rw [ih, mul_assoc]

/-- `Int` powers agree with `npow`. -/
theorem int_pow_eq_npow (x : Int) (k : Nat) : x ^ k = npow x k := by
  induction k with
  | zero => exact Int.pow_zero x
  | succ k ih => rw [Int.pow_succ, ih]; rfl

namespace Poly

/-! ### Reflected expressions -/

/-- Syntax of commutative-ring expressions over atoms indexed by `Nat`. -/
inductive PExpr where
  | atom (i : Nat)
  | natCast (n : Nat)
  | intCast (z : Int)
  | ofNatLit (n : Nat)
  | zero
  | one
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | neg (a : PExpr)
  | mul (a b : PExpr)
  | pow (a : PExpr) (k : Nat)

variable {R : Type} [CommRingOps R]

/-- Denotation of a reflected expression, atoms read from `ctx` (default `0`). -/
def PExpr.denote (ctx : List R) : PExpr → R
  | .atom i => ctx.getD i 0
  | .natCast n => CommRingOps.natCast n
  | .intCast z => CommRingOps.intCast z
  | .ofNatLit n => CommRingOps.intCast (n : Int)
  | .zero => 0
  | .one => 1
  | .add a b => a.denote ctx + b.denote ctx
  | .sub a b => a.denote ctx - b.denote ctx
  | .neg a => -a.denote ctx
  | .mul a b => a.denote ctx * b.denote ctx
  | .pow a k => npow (a.denote ctx) k

/-! ### Sparse polynomials: lists of `(exponent vector, coefficient)` -/

abbrev Mono := List Nat
abbrev SPoly := List (Mono × Int)

/-- Product of monomials: pointwise sum of exponent vectors. -/
def monoMul : Mono → Mono → Mono
  | [], m => m
  | m, [] => m
  | a :: m, b :: m' => (a + b) :: monoMul m m'

/-- Monomial of the `i`-th atom. -/
def monoAtom : Nat → Mono
  | 0 => [1]
  | i + 1 => 0 :: monoAtom i

def evalMono : List R → Mono → R
  | _, [] => 1
  | ctx, e :: m => npow (ctx.headD 0) e * evalMono ctx.tail m

/-- Horner-free evaluation of a sparse polynomial. -/
def evalPolyR (ctx : List R) : SPoly → R
  | [] => 0
  | (m, c) :: p => intCast c * evalMono ctx m + evalPolyR ctx p

/-- Choice-free Boolean zero test on `Int`. -/
def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

theorem intIsZero_eq_true {z : Int} (h : intIsZero z = true) : z = 0 := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

/-- Choice-free Boolean equality on `Nat`. -/
private theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- Fast Boolean equality on exponent vectors (`Mono = List Nat`). -/
def monoEq : Mono → Mono → Bool
  | [], [] => true
  | a :: m, b :: m' => Nat.beq a b && monoEq m m'
  | _, _ => false

theorem monoEq_iff (m1 m2 : Mono) : monoEq m1 m2 = true ↔ m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
      cases m2 with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | cons _ _ => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | cons a m ih =>
      cases m2 with
      | nil => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | cons b m' =>
          simp only [monoEq, Bool.and_eq_true, nat_beq_iff, ih m']
          exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => ⟨(List.cons.inj h).1, (List.cons.inj h).2⟩⟩

/-- Insert a term, merging with an equal monomial. -/
def insertTerm (t : Mono × Int) : SPoly → SPoly
  | [] => if intIsZero t.2 then [] else [t]
  | s :: p =>
      if monoEq s.1 t.1 then
        let c' := s.2 + t.2
        if intIsZero c' then p else (s.1, c') :: p
      else s :: insertTerm t p

/-- Tail-recursive implementation of `insertTerm` (`O(1)` kernel WHNF stack depth). -/
def insertTermAux (t : Mono × Int) : SPoly → SPoly → SPoly
  | acc, [] => if intIsZero t.2 then acc.reverseAux [] else acc.reverseAux [t]
  | acc, s :: p =>
      if monoEq s.1 t.1 then
        let c' := s.2 + t.2
        if intIsZero c' then acc.reverseAux p else acc.reverseAux ((s.1, c') :: p)
      else insertTermAux t (s :: acc) p

theorem insertTermAux_eq (t : Mono × Int) :
    ∀ (p acc : SPoly), insertTermAux t acc p = acc.reverseAux (insertTerm t p)
  | [], acc => by unfold insertTermAux insertTerm; cases intIsZero t.2 <;> rfl
  | s :: p, acc => by
      unfold insertTermAux insertTerm
      cases monoEq s.1 t.1 with
      | true => dsimp only; cases intIsZero (s.2 + t.2) <;> rfl
      | false => exact insertTermAux_eq t p (s :: acc)

/-- Tail-recursive monomial collection and zero pruning. -/
def collectAux : SPoly → SPoly → SPoly
  | acc, [] => acc
  | acc, t :: p => collectAux (insertTermAux t [] acc) p

def collect (p : SPoly) : SPoly := collectAux [] p

/-- Tail-recursive `scale` (`O(1)` stack depth). -/
def scaleAcc (c : Int) : SPoly → SPoly → SPoly
  | acc, [] => acc
  | acc, t :: p => scaleAcc c (insertTermAux (t.1, c * t.2) [] acc) p

/-- Tail-recursive `mulMono` + `pmul` (`O(1)` stack depth, zero intermediate lists). -/
def mulMonoAcc (m : Mono) (c : Int) : SPoly → SPoly → SPoly
  | acc, [] => acc
  | acc, t :: q => mulMonoAcc m c (insertTermAux (monoMul m t.1, c * t.2) [] acc) q

def pmulAcc : SPoly → SPoly → SPoly → SPoly
  | acc, [], _ => acc
  | acc, (m, c) :: p, q => pmulAcc (mulMonoAcc m c acc q) p q

def ppowCol (p : SPoly) : Nat → SPoly
  | 0 => [([], 1)]
  | k + 1 => pmulAcc [] (ppowCol p k) p

/-- Eagerly collected, 100% tail-recursive expansion of a reflected expression. -/
def PExpr.toPoly : PExpr → SPoly
  | .atom i => [(monoAtom i, 1)]
  | .natCast n => match n with | 0 => [] | _ => [([], (n : Int))]
  | .intCast z => if intIsZero z then [] else [([], z)]
  | .ofNatLit n => match n with | 0 => [] | _ => [([], (n : Int))]
  | .zero => []
  | .one => [([], 1)]
  | .add a b => collectAux a.toPoly b.toPoly
  | .sub a b => scaleAcc (-1) a.toPoly b.toPoly
  | .neg a => scaleAcc (-1) [] a.toPoly
  | .mul a b => pmulAcc [] a.toPoly b.toPoly
  | .pow a k => ppowCol a.toPoly k

/-- The decision procedure: `e1 - e2` collects to the zero polynomial. -/
def check (e1 e2 : PExpr) : Bool :=
  (scaleAcc (-1) e1.toPoly e2.toPoly).all (fun t => decide (t.2 = 0))

/-! ### Soundness -/

theorem evalMono_monoMul (ctx : List R) (m m' : Mono) :
    evalMono ctx (monoMul m m') = evalMono ctx m * evalMono ctx m' := by
  induction m generalizing ctx m' with
  | nil => exact (one_mul _).symm
  | cons a m ih =>
      cases m' with
      | nil => exact (mul_one _).symm
      | cons b m' =>
          show npow _ (a + b) * evalMono _ (monoMul m m') = (npow _ a * _) * (npow _ b * _)
          rw [npow_add, ih, mul_assoc, mul_assoc, mul_left_comm (evalMono _ m)]

theorem evalMono_monoAtom (ctx : List R) (i : Nat) : evalMono ctx (monoAtom i) = ctx.getD i 0 := by
  induction i generalizing ctx with
  | zero =>
      show npow (ctx.headD 0) 1 * 1 = _
      rw [mul_one]
      show 1 * ctx.headD 0 = _
      rw [one_mul]
      cases ctx <;> rfl
  | succ i ih =>
      show npow (ctx.headD 0) 0 * evalMono ctx.tail (monoAtom i) = _
      rw [ih]
      show 1 * _ = _
      rw [one_mul]
      cases ctx <;> rfl

theorem evalPolyR_insertTerm (ctx : List R) (t : Mono × Int) (p : SPoly) :
    evalPolyR ctx (insertTerm t p) = evalPolyR ctx (t :: p) := by
  induction p with
  | nil =>
      unfold insertTerm
      cases hc : intIsZero t.2 with
      | true =>
          have hz : t.2 = 0 := intIsZero_eq_true hc
          show (0 : R) = intCast t.2 * evalMono ctx t.1 + 0
          rw [hz, intCast_zero, zero_mul, add_zero]
      | false => rfl
  | cons s p ih =>
      unfold insertTerm
      cases hm : monoEq s.1 t.1 with
      | true =>
          have hmeq : s.1 = t.1 := (monoEq_iff s.1 t.1).mp hm
          dsimp only
          cases hc : intIsZero (s.2 + t.2) with
          | true =>
              have hcz : s.2 + t.2 = 0 := intIsZero_eq_true hc
              show evalPolyR ctx p =
                intCast t.2 * evalMono ctx t.1 + (intCast s.2 * evalMono ctx s.1 + evalPolyR ctx p)
              rw [← hmeq, ← add_assoc, add_comm (intCast t.2 * _), ← right_distrib, ← intCast_add,
                  hcz, intCast_zero, zero_mul, zero_add]
          | false =>
              show intCast (s.2 + t.2) * evalMono ctx s.1 + evalPolyR ctx p =
                intCast t.2 * evalMono ctx t.1 + (intCast s.2 * evalMono ctx s.1 + evalPolyR ctx p)
              rw [hmeq, intCast_add, right_distrib, add_comm (intCast s.2 * _), add_assoc]
      | false =>
          dsimp only
          show intCast s.2 * evalMono ctx s.1 + evalPolyR ctx (insertTerm t p) =
            intCast t.2 * evalMono ctx t.1 + (intCast s.2 * evalMono ctx s.1 + evalPolyR ctx p)
          rw [ih]
          exact add_left_comm _ _ _

theorem evalPolyR_insertTermAux_nil (ctx : List R) (t : Mono × Int) (acc : SPoly) :
    evalPolyR ctx (insertTermAux t [] acc) = intCast t.2 * evalMono ctx t.1 + evalPolyR ctx acc := by
  rw [insertTermAux_eq, List.reverseAux, evalPolyR_insertTerm]; rfl

theorem evalPolyR_collectAux (ctx : List R) (acc p : SPoly) :
    evalPolyR ctx (collectAux acc p) = evalPolyR ctx acc + evalPolyR ctx p := by
  induction p generalizing acc with
  | nil => exact (add_zero _).symm
  | cons t p ih =>
      unfold collectAux
      rw [ih, evalPolyR_insertTermAux_nil]
      show (intCast t.2 * evalMono ctx t.1 + evalPolyR ctx acc) + evalPolyR ctx p =
        evalPolyR ctx acc + (intCast t.2 * evalMono ctx t.1 + evalPolyR ctx p)
      rw [add_comm (intCast t.2 * _), add_assoc]

theorem evalPolyR_scaleAcc (ctx : List R) (c : Int) (acc p : SPoly) :
    evalPolyR ctx (scaleAcc c acc p) = evalPolyR ctx acc + intCast c * evalPolyR ctx p := by
  induction p generalizing acc with
  | nil => show evalPolyR ctx acc = evalPolyR ctx acc + intCast c * 0; rw [mul_zero, add_zero]
  | cons t p ih =>
      unfold scaleAcc
      rw [ih, evalPolyR_insertTermAux_nil]
      show (intCast (c * t.2) * evalMono ctx t.1 + evalPolyR ctx acc) + intCast c * evalPolyR ctx p =
        evalPolyR ctx acc + intCast c * (intCast t.2 * evalMono ctx t.1 + evalPolyR ctx p)
      rw [intCast_mul, mul_assoc, left_distrib, add_comm (intCast c * (_ * _)), add_assoc]

theorem evalPolyR_mulMonoAcc (ctx : List R) (m : Mono) (c : Int) (acc q : SPoly) :
    evalPolyR ctx (mulMonoAcc m c acc q) =
      evalPolyR ctx acc + intCast c * evalMono ctx m * evalPolyR ctx q := by
  induction q generalizing acc with
  | nil => show evalPolyR ctx acc = evalPolyR ctx acc + _ * 0; rw [mul_zero, add_zero]
  | cons t q ih =>
      unfold mulMonoAcc
      rw [ih, evalPolyR_insertTermAux_nil]
      show (intCast (c * t.2) * evalMono ctx (monoMul m t.1) + evalPolyR ctx acc) + _ =
        evalPolyR ctx acc + intCast c * evalMono ctx m * (intCast t.2 * evalMono ctx t.1 + evalPolyR ctx q)
      rw [intCast_mul, evalMono_monoMul, left_distrib]
      have hterm : (intCast c * intCast t.2) * (evalMono ctx m * evalMono ctx t.1) =
          (intCast c * evalMono ctx m) * (intCast t.2 * evalMono ctx t.1) := by
        rw [mul_assoc, mul_assoc, mul_left_comm (intCast t.2) (evalMono ctx m)]
      rw [hterm, add_comm ((intCast c * evalMono ctx m) * _), add_assoc]

theorem evalPolyR_pmulAcc (ctx : List R) (acc p q : SPoly) :
    evalPolyR ctx (pmulAcc acc p q) = evalPolyR ctx acc + evalPolyR ctx p * evalPolyR ctx q := by
  induction p generalizing acc with
  | nil => show evalPolyR ctx acc = evalPolyR ctx acc + 0 * _; rw [zero_mul, add_zero]
  | cons t p ih =>
      rcases t with ⟨m, c⟩
      unfold pmulAcc
      rw [ih, evalPolyR_mulMonoAcc]
      show (evalPolyR ctx acc + intCast c * evalMono ctx m * evalPolyR ctx q) +
          evalPolyR ctx p * evalPolyR ctx q =
        evalPolyR ctx acc + (intCast c * evalMono ctx m + evalPolyR ctx p) * evalPolyR ctx q
      rw [right_distrib, add_assoc]

theorem evalPolyR_ppowCol (ctx : List R) (p : SPoly) (k : Nat) :
    evalPolyR ctx (ppowCol p k) = npow (evalPolyR ctx p) k := by
  induction k with
  | zero =>
      show intCast 1 * 1 + 0 = (1 : R)
      rw [add_zero, mul_one, intCast_one]
  | succ k ih =>
      unfold ppowCol
      rw [evalPolyR_pmulAcc]
      dsimp only [evalPolyR]
      rw [zero_add, ih]
      rfl

theorem toPoly_sound (ctx : List R) (e : PExpr) : evalPolyR ctx e.toPoly = e.denote ctx := by
  induction e with
  | atom i =>
      show intCast 1 * evalMono ctx (monoAtom i) + 0 = _
      rw [add_zero, intCast_one, one_mul, evalMono_monoAtom]; rfl
  | natCast n =>
      unfold PExpr.toPoly
      cases n with
      | zero => rfl
      | succ k =>
          show intCast ((k + 1 : Nat) : Int) * 1 + 0 = _
          rw [add_zero, mul_one]; rfl
  | intCast z =>
      unfold PExpr.toPoly
      cases hz : intIsZero z with
      | true =>
          have h0 : z = 0 := intIsZero_eq_true hz
          subst h0; exact intCast_zero.symm
      | false =>
          show intCast z * 1 + 0 = _
          rw [add_zero, mul_one]; rfl
  | ofNatLit n =>
      unfold PExpr.toPoly
      cases n with
      | zero => exact intCast_zero.symm
      | succ k =>
          show intCast ((k + 1 : Nat) : Int) * 1 + 0 = _
          rw [add_zero, mul_one]; rfl
  | zero => rfl
  | one =>
      show intCast 1 * 1 + 0 = (1 : R)
      rw [add_zero, mul_one, intCast_one]
  | add a b iha ihb =>
      unfold PExpr.toPoly
      rw [evalPolyR_collectAux, iha, ihb]; rfl
  | sub a b iha ihb =>
      unfold PExpr.toPoly
      rw [evalPolyR_scaleAcc, iha, ihb, intCast_neg, intCast_one,
        ← neg_eq_neg_one_mul, ← sub_eq_add_neg]; rfl
  | neg a iha =>
      unfold PExpr.toPoly
      rw [evalPolyR_scaleAcc]
      dsimp only [evalPolyR]
      rw [zero_add, iha, intCast_neg, intCast_one, ← neg_eq_neg_one_mul]; rfl
  | mul a b iha ihb =>
      unfold PExpr.toPoly
      rw [evalPolyR_pmulAcc]
      dsimp only [evalPolyR]
      rw [zero_add, iha, ihb]; rfl
  | pow a k iha =>
      unfold PExpr.toPoly
      rw [evalPolyR_ppowCol, iha]; rfl

theorem evalPolyR_eq_zero_of_all (ctx : List R) (p : SPoly)
    (h : p.all (fun t => decide (t.2 = 0)) = true) : evalPolyR ctx p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
      have h' : (decide (t.2 = 0) && p.all (fun t => decide (t.2 = 0))) = true := h
      cases ht : decide (t.2 = 0) with
      | false => rw [ht] at h'; exact Bool.noConfusion h'
      | true =>
          rw [ht] at h'
          show intCast t.2 * _ + evalPolyR ctx p = 0
          rw [of_decide_eq_true ht, ih h', intCast_zero, zero_mul, add_zero]

/-- Soundness of the decision procedure. -/
theorem PExpr.eq_of_check (ctx : List R) (e1 e2 : PExpr) (h : check e1 e2 = true) :
    e1.denote ctx = e2.denote ctx := by
  have h0 := evalPolyR_eq_zero_of_all ctx _ h
  rw [evalPolyR_scaleAcc, toPoly_sound, toPoly_sound,
    intCast_neg, intCast_one, ← neg_eq_neg_one_mul, ← sub_eq_add_neg, sub_eq_zero_iff] at h0
  exact h0

/-! ### Reification -/

open Lean Meta Elab Tactic

/-- Reify a ring expression, collecting atoms up to reducible defeq. -/
partial def reify (e : Expr) : StateT (Array Expr) MetaM Expr := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst ``PExpr.add) (← reify a) (← reify b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst ``PExpr.sub) (← reify a) (← reify b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return mkApp2 (mkConst ``PExpr.mul) (← reify a) (← reify b)
  | (``Neg.neg, #[_, _, a]) =>
      return mkApp (mkConst ``PExpr.neg) (← reify a)
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      match k.nat? with
      | some n => return mkApp2 (mkConst ``PExpr.pow) (← reify a) (mkNatLit n)
      | none => atom e
  | (``PvPCore.npow, #[_, _, a, k]) =>
      match k.nat? with
      | some n => return mkApp2 (mkConst ``PExpr.pow) (← reify a) (mkNatLit n)
      | none => atom e
  | (``OfNat.ofNat, #[_, n, _]) =>
      match n.rawNatLit? with
      | some 0 => return mkConst ``PExpr.zero
      | some 1 => return mkConst ``PExpr.one
      | some k => return mkApp (mkConst ``PExpr.ofNatLit) (mkNatLit k)
      | none => atom e
  | (``Zero.zero, #[_, _]) => return mkConst ``PExpr.zero
  | (``One.one, #[_, _]) => return mkConst ``PExpr.one
  | (``CommRingOps.natCast, #[_, _, n]) =>
      match n.nat? with
      | some k => return mkApp (mkConst ``PExpr.natCast) (mkNatLit k)
      | none => atom e
  | (``CommRingOps.intCast, #[_, _, z]) =>
      match z.int? with
      | some k => return mkApp (mkConst ``PExpr.intCast) (toExpr k)
      | none => atom e
  | _ => atom e
where
  atom (e : Expr) : StateT (Array Expr) MetaM Expr := do
    let atoms ← get
    for h : i in [0:atoms.size] do
      if ← withReducible (isDefEq atoms[i] e) then
        return mkApp (mkConst ``PExpr.atom) (mkNatLit i)
    set (atoms.push e)
    return mkApp (mkConst ``PExpr.atom) (mkNatLit atoms.size)

/-- Core of `poly_ring_r` (no preprocessing). -/
elab "poly_ring_core" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  let some (ty, lhs, rhs) := tgt.eq? | throwError "poly_ring_r: goal is not an equality"
  let ((e1, e2), atoms) ← (do return (← reify lhs, ← reify rhs)).run #[]
  let ctx ← mkListLit ty atoms.toList
  let inst ← synthInstance (mkApp (mkConst ``CommRingOps) ty)
  let chk := mkApp2 (mkConst ``check) e1 e2
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  unless ← withAtLeastTransparency .default (isDefEq chk (mkConst ``Bool.true)) do
    throwError "poly_ring_r: the two sides are not equal as polynomials"
  let pf := mkAppN (mkConst ``PExpr.eq_of_check) #[ty, inst, ctx, e1, e2, hchk]
  let pfTy ← inferType pf
  unless ← isDefEq pfTy tgt do
    throwError "poly_ring_r: reified identity does not match the goal{indentExpr pfTy}"
  goal.assign pf

end Poly

/-- Close a goal `lhs = rhs` in any `CommRingOps` ring by reflective normalization. Literal
    `Int` powers `x ^ k` are first unfolded into products. -/
macro "poly_ring_r" : tactic =>
  `(tactic| ((try simp only [int_pow_eq_npow]); poly_ring_core))

/-! ### Structure-componentwise and setoid ring tactics -/

open Lean Meta Elab Tactic

/-- Split every local hypothesis of structure type `T` into its fields. -/
elab "cases_type " t:ident : tactic => do
  let n ← realizeGlobalConstNoOverload t
  let rec loop (fuel : Nat) (g : MVarId) : MetaM MVarId := do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      let found ← g.withContext do
        let mut r : Option FVarId := none
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let ty ← whnfR (← instantiateMVars ldecl.type)
          if ty.isConstOf n then
            r := some ldecl.fvarId
            break
        return r
      match found with
      | none => return g
      | some fv =>
          let subgoals ← g.cases fv
          if h : subgoals.size = 1 then loop fuel subgoals[0].mvarId else return g
  let g ← loop 64 (← getMainGoal)
  replaceMainGoal [g]

/-! ### Componentwise, Boolean truth-table, finite-delta, and `Fin` arithmetic tactics -/

/-- Split a structure equality into components and close each component by
    reflective commutative-ring normalization. -/
macro "ext_ring" : tactic =>
  `(tactic| (ext <;> simp <;> poly_ring_r))

open Lean Elab Tactic in
partial def evalBoolCases : List (TSyntax `term) → TacticM Unit
  | [] => do evalTactic (← `(tactic| rfl))
  | x :: xs => do
      evalTactic (← `(tactic| cases bool_cases_eqn : $x))
      let goals ← getUnsolvedGoals
      let mut remaining : List MVarId := []
      for goal in goals do
        setGoals [goal]
        evalBoolCases xs
        remaining := remaining ++ (← getUnsolvedGoals)
      setGoals remaining

/-- Split a goal over the full truth table of one or more arbitrary Boolean terms. -/
elab "bool_cases " xs:term,+ : tactic =>
  evalBoolCases xs.getElems.toList

/-- Left identity-matrix delta collapse in a finite sum over any commutative ring. -/
theorem finSum_matId_mul {n : Nat} {R : Type} [CommRingOps R] (i : Fin n) (f : Fin n → R) :
    finSum (fun l : Fin n => (if i = l then 1 else 0) * f l) = f i := by
  rw [finSum_congr (g := fun l : Fin n => if i = l then f i else 0)
    (fun l => by
      by_cases h : i = l
      · subst h
        simp only [↓reduceIte]
        rw [one_mul]
      · simp only [h, ↓reduceIte]
        rw [zero_mul])]
  exact finSum_single_right i (f i)

/-- Right identity-matrix delta collapse in a finite sum over any commutative ring. -/
theorem finSum_mul_matId {n : Nat} {R : Type} [CommRingOps R] (j : Fin n) (f : Fin n → R) :
    finSum (fun l : Fin n => f l * (if l = j then 1 else 0)) = f j := by
  rw [finSum_congr (g := fun l : Fin n => if l = j then f j else 0)
    (fun l => by
      by_cases h : l = j
      · subst h
        simp only [↓reduceIte]
        rw [mul_one]
      · simp only [h, ↓reduceIte]
        rw [mul_zero])]
  exact finSum_single j (f j)

/-- Repeatedly collapse finite sums over Kronecker-delta matrix entries. -/
macro "finsum_delta" : tactic =>
  `(tactic| (
    repeat' (first
      | rw [finSum_matId_mul]
      | rw [finSum_mul_matId]
      | rw [finSum_single]
      | rw [finSum_single_right])
    try simp only [one_mul, mul_one, zero_mul, mul_zero]))

/-- Reduce equality of finite types to integer arithmetic on their underlying values. -/
macro "fin_omega" : tactic =>
  `(tactic| (apply Fin.ext; omega))


end PvPCore
