/-
  PvPBridge/DyadicCrtBQL.lean
  Exact `ZSqrt2` & `DyadicQ` Mathlib `CommRing` bridges, faithful `2 × 2` integer matrix
  homomorphism, `(T + 1)`-step block lower bi-diagonal Cramer cofactor minor identity over
  Mathlib `Matrix`, and Chiu-Davida-Litow primorial CRT reconstruction for `PromiseBQL ⊆ PromiseCLP`.
-/

import PvPCore.Dyadic
import PvPBridge.MathlibExports
import PaperLib.RingTheory.Ideal.ChineseRemainder.PrimorialCrt

open scoped Matrix Function

namespace PvPCore

/-- Exact element `a + b * √2` in the quadratic integer subring `ℤ[√2] ⊂ ℤ[1/√2]`. -/
@[ext]
structure ZSqrt2 where
  a : ℤ
  b : ℤ
  deriving Repr, DecidableEq

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def ofInt (n : ℤ) : ZSqrt2 := ⟨n, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩

/-- Galois conjugate `a - b * √2` over `ℚ(√2)/ℚ`. -/
def conj (z : ZSqrt2) : ZSqrt2 := ⟨z.a, -z.b⟩

/-- Algebraic field norm `N(a + b√2) = a² - 2b²`. -/
def norm (z : ZSqrt2) : ℤ := z.a * z.a - 2 * z.b * z.b

/-- Canonical zero-exponent representation in `PvPCore.Dyadic`. -/
def toDyadic (z : ZSqrt2) : Dyadic := ⟨z.a, z.b, 0⟩

instance : Zero ZSqrt2 := ⟨⟨0, 0⟩⟩
instance : One ZSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add ZSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg ZSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub ZSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul ZSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : NatCast ZSqrt2 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast ZSqrt2 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : ZSqrt2).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZSqrt2).b = 0 := rfl
@[simp] theorem one_a : (1 : ZSqrt2).a = 1 := rfl
@[simp] theorem one_b : (1 : ZSqrt2).b = 0 := rfl
@[simp] theorem add_a (x y : ZSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : ZSqrt2) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZSqrt2) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : ZSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : ZSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : ZSqrt2).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : ZSqrt2).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : ZSqrt2).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : ZSqrt2).b = 0 := rfl

instance : CommRing ZSqrt2 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  npow := npowRec
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm x y := by ext <;> simp <;> ring

theorem mul_conj_eq_norm (z : ZSqrt2) : z * z.conj = ⟨z.norm, 0⟩ := by
  ext <;> simp [conj, norm] <;> ring

theorem norm_mul (x y : ZSqrt2) : (x * y).norm = x.norm * y.norm := by
  simp only [norm, mul_a, mul_b]
  ring

theorem sqrt2_sq : sqrt2 * sqrt2 = (2 : ZSqrt2) := by
  ext <;> rfl

end ZSqrt2

/-- Bridge `PvPCore.DyadicQ` (`ℤ[1/√2]`) into Mathlib's `CommRing` hierarchy. -/
instance instCommRingDyadicQ : CommRing DyadicQ where
  add_assoc := CommRingOps.add_assoc
  zero_add := CommRingOps.zero_add
  add_zero := CommRingOps.add_zero
  nsmul := nsmulRec
  add_comm := CommRingOps.add_comm
  sub_eq_add_neg := CommRingOps.sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel := CommRingOps.neg_add
  left_distrib := CommRingOps.left_distrib
  right_distrib := CommRingOps.right_distrib
  zero_mul := CommRingOps.zero_mul
  mul_zero := CommRingOps.mul_zero
  mul_assoc := CommRingOps.mul_assoc
  one_mul := CommRingOps.one_mul
  mul_one := CommRingOps.mul_one
  npow := npowRec
  natCast n := DyadicQ.mk (Dyadic.ofNat n)
  natCast_zero := rfl
  natCast_succ n := by
    change DyadicQ.mk (Dyadic.ofNat (n + 1)) =
      DyadicQ.mk (Dyadic.ofNat n) + DyadicQ.mk (Dyadic.ofNat 1)
    rw [← DyadicQ.mk_add, Dyadic.ofNat_add]
  intCast z := DyadicQ.mk (Dyadic.ofInt z)
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
  mul_comm := CommRingOps.mul_comm

end PvPCore

namespace PvPBridge

/-! ### Part 1: Exact `ZSqrt2` Ring Embeddings into `DyadicQ` and `Matrix (Fin 2) (Fin 2) ℤ` -/

/-- Exact ring homomorphism embedding `PvPCore.ZSqrt2` (`ℤ[√2]`) into `PvPCore.DyadicQ`
(`ℤ[1/√2]`), landing on elements of smallest denominator exponent `0`. -/
def zsqrt2ToDyadicQ : PvPCore.ZSqrt2 →+* PvPCore.DyadicQ where
  toFun z := PvPCore.DyadicQ.mk z.toDyadic
  map_one' := rfl
  map_mul' x y := by
    rw [← PvPCore.DyadicQ.mk_mul]
    rfl
  map_zero' := rfl
  map_add' x y := by
    rw [← PvPCore.DyadicQ.mk_add]
    apply (PvPCore.DyadicQ.mk_eq_mk_iff _ _).mpr
    refine PvPCore.Dyadic.equiv_symm (PvPCore.Dyadic.equiv_trans (PvPCore.Dyadic.add_spec _ _) ?_)
    constructor <;> simp [PvPCore.ZSqrt2.toDyadic, PvPCore.Dyadic.pow2Int_zero]

theorem zsqrt2ToDyadicQ_injective : Function.Injective zsqrt2ToDyadicQ := by
  intro x y h
  have heq := (PvPCore.DyadicQ.mk_eq_mk_iff _ _).mp h
  rcases heq with ⟨ha, hb⟩
  simp only [PvPCore.ZSqrt2.toDyadic, PvPCore.Dyadic.pow2Int_zero, mul_one] at ha hb
  exact PvPCore.ZSqrt2.ext ha hb

/-- The image of `zsqrt2ToDyadicQ` in `DyadicQ` is precisely the subring of integral dyadics
(`sde = 0`). -/
theorem range_zsqrt2ToDyadicQ_eq_isIntegral :
    Set.range zsqrt2ToDyadicQ =
      {q : PvPCore.DyadicQ | ∃ x : PvPCore.Dyadic, q = PvPCore.DyadicQ.mk x ∧ x.IsIntegral} := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.toDyadic, rfl, z.a, z.b, PvPCore.Dyadic.equiv_refl _⟩
  · rintro ⟨x, rfl, a, b, hab⟩
    exact ⟨⟨a, b⟩, (PvPCore.DyadicQ.mk_eq_mk_iff _ _).mpr (PvPCore.Dyadic.equiv_symm hab)⟩

/-- Faithful regular-representation ring homomorphism `ℤ[√2] →+* M₂(ℤ)` mapping
`a + b√2 ↦ !![a, 2b; b, a]` in the basis `(1, √2)`. -/
def zsqrt2ToMat2 : PvPCore.ZSqrt2 →+* Matrix (Fin 2) (Fin 2) ℤ where
  toFun z := !![z.a, 2 * z.b; z.b, z.a]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]

theorem zsqrt2ToMat2_injective : Function.Injective zsqrt2ToMat2 := by
  intro x y h
  have h00 : zsqrt2ToMat2 x 0 0 = zsqrt2ToMat2 y 0 0 := congrFun (congrFun h 0) 0
  have h10 : zsqrt2ToMat2 x 1 0 = zsqrt2ToMat2 y 1 0 := congrFun (congrFun h 1) 0
  exact PvPCore.ZSqrt2.ext h00 h10

@[simp]
theorem det_zsqrt2ToMat2 (z : PvPCore.ZSqrt2) :
    (zsqrt2ToMat2 z).det = z.norm := by
  simp only [zsqrt2ToMat2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two_of, PvPCore.ZSqrt2.norm]

@[simp]
theorem trace_zsqrt2ToMat2 (z : PvPCore.ZSqrt2) :
    (zsqrt2ToMat2 z).trace = 2 * z.a := by
  simp only [zsqrt2ToMat2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Part 2: `(T + 1)`-Step Block Lower Bi-Diagonal Cramer Minors -/

section BiDiagonalMinors

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Ordered `T`-step matrix product `M_{T-1} * ⋯ * M_0` (step `0` applied first). -/
def orderedStepProd : (T : ℕ) → (Fin T → Matrix ι ι R) → Matrix ι ι R
  | 0, _ => 1
  | T + 1, M => M (Fin.last T) * orderedStepProd T (fun t => M t.castSucc)

/-- Interval product of `d` consecutive transitions starting at step `r`:
`M_{r + d - 1} * ⋯ * M_r`. -/
def pathProd {T : ℕ} (M : Fin T → Matrix ι ι R) (r : ℕ) : ℕ → Matrix ι ι R
  | 0 => 1
  | d + 1 => (if h : r + d < T then M ⟨r + d, h⟩ else 1) * pathProd M r d

@[simp]
theorem pathProd_zero {T : ℕ} (M : Fin T → Matrix ι ι R) (r : ℕ) :
    pathProd M r 0 = 1 := rfl

theorem pathProd_succ_top {T : ℕ} (M : Fin T → Matrix ι ι R) (r d : ℕ) (h : r + d < T) :
    pathProd M r (d + 1) = M ⟨r + d, h⟩ * pathProd M r d := by
  simp [pathProd, h]

theorem pathProd_succ_bottom {T : ℕ} (M : Fin T → Matrix ι ι R) (r d : ℕ) :
    pathProd M r (d + 1) =
      pathProd M (r + 1) d * (if h : r < T then M ⟨r, h⟩ else 1) := by
  induction d with
  | zero =>
    simp [pathProd]
  | succ d ih =>
    have hstep1 : pathProd M r (d + 2) =
        (if h : r + (d + 1) < T then M ⟨r + (d + 1), h⟩ else 1) * pathProd M r (d + 1) := rfl
    have hstep2 : pathProd M (r + 1) (d + 1) =
        (if h : (r + 1) + d < T then M ⟨(r + 1) + d, h⟩ else 1) * pathProd M (r + 1) d := rfl
    have hidx :
        (if h : r + (d + 1) < T then M ⟨r + (d + 1), h⟩ else 1) =
          (if h : (r + 1) + d < T then M ⟨(r + 1) + d, h⟩ else 1) := by
      have heq : r + (d + 1) = (r + 1) + d := by omega
      by_cases hlt : r + (d + 1) < T
      · have hlt' : (r + 1) + d < T := heq ▸ hlt
        simp only [hlt, hlt', ↓reduceDIte]
        congr 1
        ext
        exact heq
      · have hlt' : ¬ ((r + 1) + d < T) := heq ▸ hlt
        simp [hlt, hlt']
    rw [hstep1, ih, hstep2, hidx, Matrix.mul_assoc]

private theorem pathProd_castSucc_prefix {T : ℕ} (M : Fin (T + 1) → Matrix ι ι R) :
    ∀ d : ℕ, d ≤ T → pathProd M 0 d = pathProd (fun t : Fin T => M t.castSucc) 0 d
  | 0, _ => rfl
  | d + 1, hd => by
    have h1 : 0 + d < T + 1 := by omega
    have h2 : 0 + d < T := by omega
    rw [pathProd_succ_top M 0 d h1, pathProd_succ_top _ 0 d h2,
      pathProd_castSucc_prefix M d (by omega)]
    rfl

/-- `pathProd M 0 T` coincides identically with `orderedStepProd T M = M_{T-1} * ⋯ * M_0`. -/
theorem pathProd_zero_eq_orderedStepProd :
    ∀ (T : ℕ) (M : Fin T → Matrix ι ι R), pathProd M 0 T = orderedStepProd T M
  | 0, _ => rfl
  | T + 1, M => by
    have hlt : 0 + T < T + 1 := by omega
    have hlast : (⟨0 + T, hlt⟩ : Fin (T + 1)) = Fin.last T := by
      ext
      simp
    rw [pathProd_succ_top M 0 T hlt, hlast, pathProd_castSucc_prefix M T (le_refl T),
      pathProd_zero_eq_orderedStepProd T]
    rfl

/-- Assemble a `(T + 1) × (T + 1)` family of `ι × ι` blocks into a matrix on `Fin (T + 1) × ι`. -/
def ofTimeBlocks {T : ℕ} (B : Fin (T + 1) → Fin (T + 1) → Matrix ι ι R) :
    Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
  Matrix.of fun p q => B p.1 q.1 p.2 q.2

omit [DecidableEq ι] in
theorem ofTimeBlocks_mul {T : ℕ} (A B : Fin (T + 1) → Fin (T + 1) → Matrix ι ι R) :
    ofTimeBlocks A * ofTimeBlocks B =
      ofTimeBlocks (fun s r => ∑ k : Fin (T + 1), A s k * B k r) := by
  ext ⟨s, u⟩ ⟨r, v⟩
  simp only [ofTimeBlocks, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]

omit [Fintype ι] in
theorem ofTimeBlocks_id {T : ℕ} :
    ofTimeBlocks (fun s r : Fin (T + 1) => if s = r then (1 : Matrix ι ι R) else 0) = 1 := by
  ext ⟨s, u⟩ ⟨r, v⟩
  simp only [ofTimeBlocks, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hsr : s = r
  · subst hsr
    simp [Matrix.one_apply]
  · simp [hsr]

/-- `(s, r)` block of the `(T + 1)`-step lower bi-diagonal transition matrix `L`:
`1` on diagonal `(t, t)`, `-M t` on subdiagonal `(t + 1, t)`, and `0` elsewhere. -/
def bqlHistoryBlk {T : ℕ} (M : Fin T → Matrix ι ι R) (s r : Fin (T + 1)) : Matrix ι ι R :=
  if s = r then 1
  else if h : s.val = r.val + 1 then -M ⟨r.val, by omega⟩
  else 0

/-- `(s, r)` block of the explicit lower-triangular inverse `L⁻¹`:
`M_{s-1} ⋯ M_r` for `r ≤ s`, and `0` for `s < r`. -/
def bqlHistoryInvBlk {T : ℕ} (M : Fin T → Matrix ι ι R) (s r : Fin (T + 1)) : Matrix ι ι R :=
  if r.val ≤ s.val then pathProd M r.val (s.val - r.val) else 0

/-- `(T + 1)`-step block lower bi-diagonal Feynman-clock transition matrix `L`. -/
def bqlHistoryMat {T : ℕ} (M : Fin T → Matrix ι ι R) :
    Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
  ofTimeBlocks (bqlHistoryBlk M)

/-- Explicit block lower-triangular inverse `L⁻¹` of `bqlHistoryMat M`. -/
def bqlHistoryInv {T : ℕ} (M : Fin T → Matrix ι ι R) :
    Matrix (Fin (T + 1) × ι) (Fin (T + 1) × ι) R :=
  ofTimeBlocks (bqlHistoryInvBlk M)

/-- The bottom-left `(T, 0)` block of `bqlHistoryInv M` equals `M_{T-1} ⋯ M_0`. -/
theorem bqlHistoryInv_last_zero {T : ℕ} (M : Fin T → Matrix ι ι R) (u v : ι) :
    bqlHistoryInv M (Fin.last T, u) (0, v) = orderedStepProd T M u v := by
  simp only [bqlHistoryInv, ofTimeBlocks, Matrix.of_apply, bqlHistoryInvBlk,
    Fin.val_zero, Fin.val_last, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    pathProd_zero_eq_orderedStepProd]

/-- Right-inverse identity `L * L⁻¹ = 1` over any commutative ring `R`. -/
theorem bqlHistoryMat_mul_inv {T : ℕ} (M : Fin T → Matrix ι ι R) :
    bqlHistoryMat M * bqlHistoryInv M = 1 := by
  rw [bqlHistoryMat, bqlHistoryInv, ofTimeBlocks_mul, ← ofTimeBlocks_id]
  congr 1
  funext s r
  rcases s with ⟨sv, hsv⟩
  cases sv with
  | zero =>
    have hs0 : (⟨0, hsv⟩ : Fin (T + 1)) = 0 := rfl
    rw [hs0, Finset.sum_eq_single 0]
    · simp only [bqlHistoryBlk, ↓reduceIte, one_mul, bqlHistoryInvBlk]
      by_cases h0r : (0 : Fin (T + 1)) = r
      · subst h0r
        simp
      · have hrpos : ¬ (r.val ≤ (0 : Fin (T + 1)).val) := by
          intro hle
          apply h0r
          ext
          simp only [Fin.val_zero] at hle ⊢
          omega
        simp only [h0r, hrpos, ↓reduceIte]
    · intro k _ hk
      have hne : (0 : Fin (T + 1)) ≠ k := hk.symm
      have hnot : ¬ ((0 : Fin (T + 1)).val = k.val + 1) := by simp
      simp only [bqlHistoryBlk, hne, hnot, ↓reduceIte, ↓reduceDIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  | succ s' =>
    let sFin : Fin (T + 1) := ⟨s' + 1, hsv⟩
    let pFin : Fin (T + 1) := ⟨s', by omega⟩
    have hs_val : sFin.val = s' + 1 := rfl
    have hp_val : pFin.val = s' := rfl
    have hsp : sFin ≠ pFin := by
      intro h
      have := congrArg Fin.val h
      omega
    have hsum :
        (∑ k : Fin (T + 1), bqlHistoryBlk M sFin k * bqlHistoryInvBlk M k r) =
          bqlHistoryBlk M sFin sFin * bqlHistoryInvBlk M sFin r +
            bqlHistoryBlk M sFin pFin * bqlHistoryInvBlk M pFin r := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sFin),
        ← Finset.add_sum_erase (Finset.univ.erase sFin) _
          (Finset.mem_erase.mpr ⟨hsp.symm, Finset.mem_univ pFin⟩)]
      have hrest :
          (∑ k ∈ (Finset.univ.erase sFin).erase pFin,
              bqlHistoryBlk M sFin k * bqlHistoryInvBlk M k r) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkp : k ≠ pFin := (Finset.mem_erase.mp hk).1
        have hks : k ≠ sFin := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hnot : ¬ (sFin.val = k.val + 1) := by
          rw [hs_val]
          intro he
          apply hkp
          ext
          omega
        simp only [bqlHistoryBlk, hks.symm, hnot, ↓reduceIte, ↓reduceDIte, zero_mul]
      rw [hrest, add_zero]
    change (∑ k : Fin (T + 1), bqlHistoryBlk M sFin k * bqlHistoryInvBlk M k r) =
      if sFin = r then 1 else 0
    rw [hsum]
    have hdiag : bqlHistoryBlk M sFin sFin = 1 := by simp [bqlHistoryBlk]
    have hsub : bqlHistoryBlk M sFin pFin = -M ⟨s', by omega⟩ := by
      have hsucc : sFin.val = pFin.val + 1 := by rw [hs_val, hp_val]
      simp only [bqlHistoryBlk, hsp, ↓reduceIte, hsucc, ↓reduceDIte]
      rfl
    rw [hdiag, hsub, one_mul]
    rcases lt_trichotomy r.val (s' + 1) with hlt | heq | hgt
    · have hrs : sFin ≠ r := by
        intro h
        have : s' + 1 = r.val := congrArg Fin.val h
        omega
      have hle1 : r.val ≤ sFin.val := by rw [hs_val]; omega
      have hle2 : r.val ≤ pFin.val := by rw [hp_val]; omega
      have hd : sFin.val - r.val = (pFin.val - r.val) + 1 := by rw [hs_val, hp_val]; omega
      simp only [hrs, ↓reduceIte, bqlHistoryInvBlk, hle1, hle2, hd]
      rw [pathProd_succ_top M r.val (pFin.val - r.val) (by rw [hp_val]; omega)]
      have hm : (⟨r.val + (pFin.val - r.val), by rw [hp_val]; omega⟩ : Fin T) =
          ⟨s', by omega⟩ := by
        ext
        change r.val + (pFin.val - r.val) = s'
        rw [hp_val]
        omega
      rw [hm, neg_mul, add_neg_cancel]
    · have hrs : sFin = r := by
        ext
        rw [hs_val]
        exact heq.symm
      subst hrs
      have hnle : ¬ (sFin.val ≤ pFin.val) := by rw [hs_val, hp_val]; omega
      have hself : sFin.val ≤ sFin.val := le_refl _
      simp only [↓reduceIte, bqlHistoryInvBlk, hself, hnle, Nat.sub_self, pathProd_zero,
        mul_zero, add_zero]
    · have hrs : sFin ≠ r := by
        intro h
        have : s' + 1 = r.val := congrArg Fin.val h
        omega
      have hnle1 : ¬ (r.val ≤ sFin.val) := by rw [hs_val]; omega
      have hnle2 : ¬ (r.val ≤ pFin.val) := by rw [hp_val]; omega
      simp only [hrs, ↓reduceIte, bqlHistoryInvBlk, hnle1, hnle2, mul_zero, add_zero]

/-- Left-inverse identity `L⁻¹ * L = 1` over any commutative ring `R`. -/
theorem bqlHistoryInv_mul_mat {T : ℕ} (M : Fin T → Matrix ι ι R) :
    bqlHistoryInv M * bqlHistoryMat M = 1 :=
  mul_eq_one_comm.mp (bqlHistoryMat_mul_inv M)

/-- The Feynman-clock transition matrix `L` is unimodular (`det L = 1`) for every gate sequence. -/
theorem det_bqlHistoryMat {T : ℕ} (M : Fin T → Matrix ι ι R) :
    (bqlHistoryMat M).det = 1 := by
  let e : (Fin (T + 1) × ι) ≃ (Fin (T + 1) ×ₗ Fin (Fintype.card ι)) :=
    ((Equiv.refl (Fin (T + 1))).prodCongr (Fintype.equivFin ι)).trans toLex
  let U : Matrix (Fin (T + 1) ×ₗ Fin (Fintype.card ι))
      (Fin (T + 1) ×ₗ Fin (Fintype.card ι)) R :=
    (bqlHistoryMat M)ᵀ.reindex e e
  have hdet_eq : (bqlHistoryMat M).det = U.det := by
    rw [← Matrix.det_transpose (bqlHistoryMat M)]
    exact (Matrix.det_reindex_self e (bqlHistoryMat M)ᵀ).symm
  have hupper : U.IsUpperTriangular := by
    intro p q hpq
    simp only [U, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      bqlHistoryMat, ofTimeBlocks, Matrix.of_apply, bqlHistoryBlk]
    rcases Prod.Lex.lt_iff.mp hpq with hlt1 | ⟨heq1, hlt2⟩
    · have h1 : (e.symm q).1 < (e.symm p).1 := by
        simpa [e] using hlt1
      have hne : (e.symm q).1 ≠ (e.symm p).1 := ne_of_lt h1
      have hnsucc : ¬ ((e.symm q).1.val = (e.symm p).1.val + 1) := by
        have hlt_val : (e.symm q).1.val < (e.symm p).1.val := h1
        omega
      simp [hne, hnsucc]
    · have h1 : (e.symm q).1 = (e.symm p).1 := by
        simpa [e] using heq1
      have h2 : (e.symm q).2 ≠ (e.symm p).2 := by
        intro heq2
        have hfin : Fintype.equivFin ι (e.symm q).2 = Fintype.equivFin ι (e.symm p).2 :=
          congrArg _ heq2
        have hfin' : (ofLex q).2 = (ofLex p).2 := by simpa [e] using hfin
        exact ne_of_lt hlt2 hfin'
      simp [h1, h2]
  have hdiag : ∀ p, U p p = 1 := by
    intro p
    simp [U, Matrix.reindex_apply, bqlHistoryMat, ofTimeBlocks, bqlHistoryBlk, Function.swap_def]
  rw [hdet_eq, Matrix.det_of_isUpperTriangular hupper]
  simp [hdiag]

/-- Because `L * L⁻¹ = 1` and `det L = 1`, the adjugate matrix `L.adjugate` equals `L⁻¹`
identically over any commutative ring `R`. -/
theorem adjugate_bqlHistoryMat {T : ℕ} (M : Fin T → Matrix ι ι R) :
    (bqlHistoryMat M).adjugate = bqlHistoryInv M := by
  have hmul_adj : bqlHistoryMat M * (bqlHistoryMat M).adjugate = 1 := by
    rw [Matrix.mul_adjugate, det_bqlHistoryMat, one_smul]
  calc
    (bqlHistoryMat M).adjugate
      = 1 * (bqlHistoryMat M).adjugate := (Matrix.one_mul _).symm
    _ = (bqlHistoryInv M * bqlHistoryMat M) * (bqlHistoryMat M).adjugate := by
          rw [bqlHistoryInv_mul_mat]
    _ = bqlHistoryInv M * (bqlHistoryMat M * (bqlHistoryMat M).adjugate) :=
          Matrix.mul_assoc _ _ _
    _ = bqlHistoryInv M * 1 := by rw [hmul_adj]
    _ = bqlHistoryInv M := Matrix.mul_one _

/-- **Cramer Adjugate Identity for Multi-Step Gate Products**: every `(u, v)` entry of the
`T`-step product `M_{T-1} ⋯ M_0` equals the `((Fin.last T, u), (0, v))` cofactor entry of
`(bqlHistoryMat M).adjugate`. -/
theorem stepProd_eq_bqlHistoryMat_adjugate {T : ℕ} (M : Fin T → Matrix ι ι R) (u v : ι) :
    orderedStepProd T M u v = (bqlHistoryMat M).adjugate (Fin.last T, u) (0, v) := by
  rw [adjugate_bqlHistoryMat, bqlHistoryInv_last_zero]

end BiDiagonalMinors

section FlatBiDiagonalMinors

variable {R : Type*} [CommRing R]

/-- Flattened `N × N` (`N = (T + 1) * (d + 1)`) integer transition matrix indexed by `Fin N`. -/
def flatBqlHistoryMat {T d : ℕ} (M : Fin T → Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    Matrix (Fin ((T * (d + 1) + d).succ)) (Fin ((T * (d + 1) + d).succ)) R :=
  have hN : (T + 1) * (d + 1) = (T * (d + 1) + d).succ := by
    show (T + 1) * (d + 1) = T * (d + 1) + d + 1
    ring
  (bqlHistoryMat M).reindex (finProdFinEquiv.trans (finCongr hN))
    (finProdFinEquiv.trans (finCongr hN))

/-- **Explicit Signed `(N - 1) × (N - 1)` Cofactor Minor Formula**: for `ι = Fin (d + 1)`,
every entry `(M_{T-1} ⋯ M_0) u v` equals `(-1)^(j + i) * det (A.submatrix j.succAbove i.succAbove)`
of the flattened `N × N` bi-diagonal matrix `A = flatBqlHistoryMat M`. -/
theorem stepProd_eq_signed_submatrix_det {T d : ℕ}
    (M : Fin T → Matrix (Fin (d + 1)) (Fin (d + 1)) R) (u v : Fin (d + 1)) :
    let hN : (T + 1) * (d + 1) = (T * (d + 1) + d).succ := by
      show (T + 1) * (d + 1) = T * (d + 1) + d + 1
      ring
    let emb := finProdFinEquiv.trans (finCongr hN)
    let i := emb (Fin.last T, u)
    let j := emb (0, v)
    orderedStepProd T M u v =
      (-1) ^ ((j : ℕ) + (i : ℕ)) *
        ((flatBqlHistoryMat M).submatrix j.succAbove i.succAbove).det := by
  intro hN emb i j
  have hadj_re :
      (flatBqlHistoryMat M).adjugate i j =
        (bqlHistoryMat M).adjugate (Fin.last T, u) (0, v) := by
    change ((bqlHistoryMat M).reindex emb emb).adjugate (emb (Fin.last T, u)) (emb (0, v)) = _
    rw [Matrix.adjugate_reindex]
    simp [Matrix.reindex_apply]
  rw [stepProd_eq_bqlHistoryMat_adjugate, ← hadj_re, Matrix.adjugate_fin_succ_eq_det_submatrix]

end FlatBiDiagonalMinors

/-! ### Part 3: Signed Minor CRT Recovery & `PromiseBQL` Acceptance Threshold Equivalence -/

/-- Prime basis bounded by `max 25000 (4 * K + 4)` from `PaperLib.Nat.primesUpTo`. -/
abbrev crtPrimeBound (K : ℕ) : ℕ := max 25000 (4 * K + 4)

/-- Number of primes `≤ max 25000 (4 * K + 4)`. -/
abbrev crtNumPrimes (K : ℕ) : ℕ := (PaperLib.Nat.primesUpTo (crtPrimeBound K)).length

/-- Indexed prime modulus `q_k ≤ max 25000 (4 * K + 4)`. -/
abbrev crtPrimeMod (K : ℕ) (k : Fin (crtNumPrimes K)) : ℕ :=
  (PaperLib.Nat.primesUpTo (crtPrimeBound K))[k]

/-- **Exact Primorial CRT Recovery of Signed Bounded Integer Minors (`|m| < B`)**:
For any signed integer minor `m : ℤ` (such as a cofactor minor of `flatBqlHistoryMat M` or a sum
of squared minors) satisfying `|m| < B` with `8 * B ≤ 2 ^ K`, shifting to the non-negative integer
`S = (m + B).toNat` places `4 * S < ∏_k q_k` over primes `q_k ≤ max 25000 (4 * K + 4)`.
Consequently, `PaperLib.Ring.crtQuotient_nat_exact` recovers the exact Chiu-Davida-Litow quotient
`K_quot` and `PaperLib.Ring.crtReconstruct_mod_two_pow` recovers `m` exactly without overflow! -/
theorem signed_minor_primorial_crt_exact
    {m : ℤ} {B K t W : ℕ}
    (habs : |m| < (B : ℤ))
    (hBK : 8 * B ≤ 2 ^ K)
    (ht2 : 2 ≤ t)
    (htr : 4 * crtNumPrimes K < 2 ^ t)
    (hW : crtNumPrimes K * (∏ k : Fin (crtNumPrimes K), crtPrimeMod K k) < 2 ^ W) :
    let q := crtPrimeMod K
    let S : ℕ := (m + B).toNat
    (∀ k : Fin (crtNumPrimes K), (q k).Prime ∧ q k ≤ max 25000 (4 * K + 4)) ∧
      ∃ y : Fin (crtNumPrimes K) → ℕ,
        (∀ k, (PaperLib.Ring.crtCofactor Finset.univ q k * y k) % q k = 1) ∧
        (let M := ∏ k : Fin (crtNumPrimes K), q k
         let u := fun k => (S % q k * y k) % q k
         let T_sum := ∑ k : Fin (crtNumPrimes K), u k * PaperLib.Ring.crtCofactor Finset.univ q k
         let K_quot := T_sum / M
         ((∑ k : Fin (crtNumPrimes K), (2 ^ t * u k) / q k) + 2 ^ (t - 1)) / 2 ^ t = K_quot ∧
           ((((T_sum + (2 ^ W - K_quot * M)) % 2 ^ W : ℕ) : ℤ) - B) = m) := by
  intro q S
  have hm_bounds : -(B : ℤ) < m ∧ m < (B : ℤ) := abs_lt.mp habs
  have hS_nonneg : 0 ≤ m + (B : ℤ) := by omega
  have hS_cast : (S : ℤ) = m + B := Int.toNat_of_nonneg hS_nonneg
  have hS_lt_2B : S < 2 * B := by
    have : (S : ℤ) < 2 * (B : ℤ) := by omega
    exact_mod_cast this
  have hcop : Pairwise (Nat.Coprime on q) :=
    PaperLib.Nat.pairwise_coprime_primesUpTo_getElem (crtPrimeBound K)
  have hprime : ∀ k : Fin (crtNumPrimes K), (q k).Prime ∧ q k ≤ max 25000 (4 * K + 4) :=
    fun k => ⟨PaperLib.Nat.primesUpTo_getElem_prime k, PaperLib.Nat.primesUpTo_getElem_le k⟩
  have hq_two : ∀ k : Fin (crtNumPrimes K), 2 ≤ q k := fun k => (hprime k).1.two_le
  have hprim : 2 ^ K ≤ ∏ k : Fin (crtNumPrimes K), q k :=
    PaperLib.Nat.two_pow_le_prod_primesUpTo K
  have h4S : 4 * S < ∏ k : Fin (crtNumPrimes K), q k := by omega
  have hS_lt_M : S < ∏ k : Fin (crtNumPrimes K), q k := by omega
  have hex_inv : ∀ k : Fin (crtNumPrimes K),
      ∃ yk : ℕ, (PaperLib.Ring.crtCofactor Finset.univ q k * yk) % q k = 1 :=
    fun k => let ⟨yk, _, hyk⟩ := PaperLib.Ring.exists_crtInverse hcop hq_two k; ⟨yk, hyk⟩
  choose y hy using hex_inv
  refine ⟨hprime, y, hy, ?_⟩
  dsimp only
  have hquot := PaperLib.Ring.crtQuotient_nat_exact hcop hq_two hy h4S ht2 htr
  have hrec := PaperLib.Ring.crtReconstruct_mod_two_pow hcop hq_two hy hS_lt_M hW
  refine ⟨hquot, ?_⟩
  rw [hrec, hS_cast]
  ring

/-- **`PromiseBQL` Acceptance Gap Equivalence (`[2/3, 1/3]` vs Exact Integer Threshold)**:
When a `T`-pair integer-scaled circuit produces real amplitudes `ψ x = (v x : ℝ) / 2 ^ T` on basis
states `x : ι` with integer numerator vector `v : ι → ℤ` (recovered from cofactor minors of
`bqlHistoryMat`), the squared-norm acceptance probability `∑_{x ∈ Acc} (ψ x)²` equals
`(S_acc : ℝ) / 4 ^ T` where `S_acc = ∑_{x ∈ Acc} (v x)² : ℤ`, reducing the `[2/3, 1/3]` promise gap
to the exact integer comparison `2 * 4 ^ T ≤ 3 * S_acc` vs `3 * S_acc ≤ 4 ^ T`. -/
theorem promiseBQL_acceptance_threshold_iff
    {ι : Type*} (Acc : Finset ι) (T : ℕ) (v : ι → ℤ) :
    let ψ : ι → ℝ := fun x => (v x : ℝ) / (2 : ℝ) ^ T
    let S_acc : ℤ := ∑ x ∈ Acc, (v x) ^ 2
    ((2 : ℝ) / 3 ≤ ∑ x ∈ Acc, (ψ x) ^ 2 ↔ 2 * (4 : ℤ) ^ T ≤ 3 * S_acc) ∧
      (∑ x ∈ Acc, (ψ x) ^ 2 ≤ (1 : ℝ) / 3 ↔ 3 * S_acc ≤ (4 : ℤ) ^ T) := by
  intro ψ S_acc
  have h4T_pos : (0 : ℝ) < (4 : ℝ) ^ T := by positivity
  have h2sq : ((2 : ℝ) ^ T) ^ 2 = (4 : ℝ) ^ T := by
    rw [← pow_mul, mul_comm T 2, pow_mul]
    norm_num
  have hsum : (∑ x ∈ Acc, (ψ x) ^ 2) = (S_acc : ℝ) / (4 : ℝ) ^ T := by
    simp only [ψ, div_pow, h2sq, ← Finset.sum_div, S_acc, Int.cast_sum, Int.cast_pow]
  rw [hsum]
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h4T_pos]
    constructor
    · intro h
      have h' : ((2 * (4 : ℤ) ^ T : ℤ) : ℝ) ≤ ((3 * S_acc : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    · intro h
      have h' : ((2 * (4 : ℤ) ^ T : ℤ) : ℝ) ≤ ((3 * S_acc : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
  · rw [div_le_div_iff₀ h4T_pos (by norm_num : (0 : ℝ) < 3)]
    constructor
    · intro h
      have h' : ((3 * S_acc : ℤ) : ℝ) ≤ (((4 : ℤ) ^ T : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h'
    · intro h
      have h' : ((3 * S_acc : ℤ) : ℝ) ≤ (((4 : ℤ) ^ T : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith

end PvPBridge
