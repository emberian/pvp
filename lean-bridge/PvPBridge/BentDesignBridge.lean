/-
  PvPBridge/BentDesignBridge.lean
  Universal directional-derivative Walsh hyperplane vanishing & Wiener-Khinchin derivative
  characterization over `PaperLib`'s `BooleanFunction.IsBentFunction` for arbitrary `m : ℕ`,
  plus `CommRing PvPCore.ZPhi`, the faithful real golden-ratio embedding `zphiToReal : ZPhi →+* ℝ`,
  and the binary icosahedral `2I` 5-design Catalan bridge to `PaperLib`'s `Matrix.haarFramePotential`
  and `Matrix.unitaryFramePotential`.
-/

import PvPCore.ZPhi
import PvPCore.ExactSpaceCollapse
import PvPBridge.MathlibExports
import PaperLib.Combinatorics.BooleanFunction.BentFunction
import PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative
import PaperLib.InformationTheory.UnitaryDesign.FramePotential

namespace PvPCore

/-- Register `PvPCore.ZPhi` (`ℤ[φ]`) as a genuine Mathlib `CommRing`, reusing `PvPCore.ZPhi`'s
existing `Zero, One, Add, Neg, Sub, Mul` instances. -/
instance instCommRingZPhi : CommRing ZPhi where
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
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by
    change (⟨((n + 1 : ℕ) : ℤ), 0⟩ : ZPhi) = ⟨(n : ℤ) + 1, 0 + 0⟩
    simp
  intCast z := ⟨z, 0⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    change (⟨Int.negSucc n, 0⟩ : ZPhi) = ⟨-(((n + 1 : ℕ) : ℤ)), -0⟩
    simp [Int.negSucc_eq]
  mul_comm := CommRingOps.mul_comm

end PvPCore

namespace PvPBridge

open BooleanFunction Finset

/-! ### Part 1: Universal Bent Directional-Derivative Hyperplane Law on `PaperLib.BooleanFunction` -/

section BentHyperplaneLaw

/-- Boolean directional derivative `D_z f (x) = (f x != f (x ⊕ z))` on `Fin m → Bool`, using
`PvPCore.xorVec` (`x ⊕ z`). -/
def boolDirDeriv {m : ℕ} (z : Fin m → Bool) (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) : Bool :=
  bne (f x) (f (PvPCore.xorVec x z))

private theorem boolEquivZMod2_bne (a b : Bool) :
    boolEquivZMod2 (bne a b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

private theorem boolEquivZMod2_and (a b : Bool) :
    boolEquivZMod2 (a && b) = boolEquivZMod2 a * boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

/-- `PvPCore.boolParity` translates under `boolEquivZMod2` to the coordinate sum in `ZMod 2`. -/
theorem boolEquivZMod2_boolParity :
    ∀ {m : ℕ} (g : Fin m → Bool),
      boolEquivZMod2 (PvPCore.boolParity g) = ∑ i : Fin m, boolEquivZMod2 (g i)
  | 0, _ => rfl
  | m + 1, g => by
    unfold PvPCore.boolParity PvPCore.finXor
    rw [Fin.sum_univ_castSucc, ← boolEquivZMod2_boolParity (fun j : Fin m => g j.castSucc)]
    unfold PvPCore.boolParity
    generalize PvPCore.finXor (fun j : Fin m => g j.castSucc) = a
    cases a <;> cases g (Fin.last m) <;> decide

/-- Exact bridge between `PvPCore.dotBool z ω` and `dotProduct` over `ZMod 2` via
`BooleanFunction.boolFunEquivZMod2`. -/
theorem boolEquivZMod2_dotBool {m : ℕ} (z ω : Fin m → Bool) :
    boolEquivZMod2 (PvPCore.dotBool z ω) =
      dotProduct (boolFunEquivZMod2 (Fin m) z) (boolFunEquivZMod2 (Fin m) ω) := by
  unfold PvPCore.dotBool PvPCore.bitVecDot
  change boolEquivZMod2 (PvPCore.boolParity (fun i => z i && ω i)) = _
  rw [boolEquivZMod2_boolParity, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boolFunEquivZMod2_apply, boolFunEquivZMod2_apply, boolEquivZMod2_and]

theorem dotBool_eq_true_iff_dotProduct_eq_one {m : ℕ} (z ω : Fin m → Bool) :
    PvPCore.dotBool z ω = true ↔
      dotProduct (boolFunEquivZMod2 (Fin m) z) (boolFunEquivZMod2 (Fin m) ω) = 1 := by
  rw [← boolEquivZMod2_dotBool]
  cases PvPCore.dotBool z ω <;> decide

/-- `PvPCore.xorVec` corresponds under `boolFunEquivZMod2` to vector addition in `Fin m → ZMod 2`. -/
theorem boolFunEquivZMod2_xorVec {m : ℕ} (x z : Fin m → Bool) :
    boolFunEquivZMod2 (Fin m) (PvPCore.xorVec x z) =
      boolFunEquivZMod2 (Fin m) x + boolFunEquivZMod2 (Fin m) z := by
  ext i
  simp only [boolFunEquivZMod2_apply, PvPCore.xorVec, PvPCore.vecXor, Pi.add_apply]
  cases x i <;> cases z i <;> decide

/-- `boolDirDeriv z f` corresponds under `boolFunEquivZMod2` to `BooleanFunction.firstDeriv`. -/
theorem boolDirDeriv_toZMod2_eq_firstDeriv {m : ℕ} (z : Fin m → Bool)
    (f : (Fin m → Bool) → Bool) :
    (fun u : Fin m → ZMod 2 =>
        boolEquivZMod2 (boolDirDeriv z f ((boolFunEquivZMod2 (Fin m)).symm u))) =
      firstDeriv (boolFunEquivZMod2 (Fin m) z)
        (fun u => boolEquivZMod2 (f ((boolFunEquivZMod2 (Fin m)).symm u))) := by
  ext u
  have hxor :
      PvPCore.xorVec ((boolFunEquivZMod2 (Fin m)).symm u) z =
        (boolFunEquivZMod2 (Fin m)).symm (u + boolFunEquivZMod2 (Fin m) z) := by
    apply (boolFunEquivZMod2 (Fin m)).injective
    rw [boolFunEquivZMod2_xorVec, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [boolDirDeriv, boolEquivZMod2_bne, hxor, firstDeriv_apply, add_comm]

private theorem add_self_fin_zmod2 {m : ℕ} (u : Fin m → ZMod 2) : u + u = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (u i)

/-- **ZMod 2 Odd-Parity Hyperplane Vanishing**: for every `F : (Fin m → ZMod 2) → ZMod 2`,
direction `z`, and frequency `ω` with `dotProduct z ω = 1`, `walshHadamardInt (firstDeriv z F) ω = 0`. -/
theorem walshHadamardInt_firstDeriv_eq_zero_of_dotProduct_eq_one {m : ℕ}
    (F : (Fin m → ZMod 2) → ZMod 2) {z ω : Fin m → ZMod 2}
    (hzω : dotProduct z ω = 1) :
    walshHadamardInt (firstDeriv z F) ω = 0 := by
  have hshift :
      (∑ x : Fin m → ZMod 2, zmod2SignInt (firstDeriv z F (x + z) + dotProduct ω (x + z))) =
        walshHadamardInt (firstDeriv z F) ω :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
  have hneg :
      (∑ x : Fin m → ZMod 2, zmod2SignInt (firstDeriv z F (x + z) + dotProduct ω (x + z))) =
        -walshHadamardInt (firstDeriv z F) ω := by
    rw [walshHadamardInt_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hderiv : firstDeriv z F (x + z) = firstDeriv z F x := by
      rw [firstDeriv_apply, firstDeriv_apply, add_assoc x z z, add_self_fin_zmod2, add_zero,
        add_comm]
    have hωz : dotProduct ω z = 1 := by rwa [dotProduct_comm]
    rw [hderiv, dotProduct_add, hωz, ← add_assoc, zmod2SignInt_add, zmod2SignInt_one,
      mul_neg_one]
  omega

/-- **Wiener--Khinchin / Parseval Derivative Characterization of `IsBentZMod2`** (for ALL `m : ℕ`):
`F : (Fin m → ZMod 2) → ZMod 2` is bent iff for every nonzero shift `z ≠ 0`, its directional
derivative `firstDeriv z F` is balanced (`walshHadamardInt (firstDeriv z F) 0 = 0`). -/
theorem isBentZMod2_iff_forall_ne_zero_walshHadamardInt_firstDeriv_zero {m : ℕ}
    (F : (Fin m → ZMod 2) → ZMod 2) :
    IsBentZMod2 F ↔ ∀ z : Fin m → ZMod 2, z ≠ 0 → walshHadamardInt (firstDeriv z F) 0 = 0 := by
  constructor
  · intro hbent z hz
    have hplanch := sum_walshHadamardInt_mul F (translateMap z F)
    have htrans_walsh : ∀ ξ : Fin m → ZMod 2,
        walshHadamardInt (translateMap z F) ξ =
          zmod2SignInt (dotProduct z ξ) * walshHadamardInt F ξ := by
      intro ξ
      have hfun : translateMap z F =
          fun x => F ((LinearEquiv.refl (ZMod 2) (Fin m → ZMod 2)) x + z) + dotProduct 0 x + 0 := by
        ext x
        simp [translateMap_apply]
      rw [hfun, walshHadamardInt_comp_linearEquiv_add]
      have hdot : dotProduct ((0 : Fin m → ZMod 2) + ξ) z + 0 = dotProduct z ξ := by
        rw [zero_add, add_zero, dotProduct_comm]
      have hadj : dotProductAdjoint (LinearEquiv.refl (ZMod 2) (Fin m → ZMod 2)) (0 + ξ) = ξ := by
        ext i
        have h1 : ∀ u : Fin m → ZMod 2,
            dotProduct u (dotProductAdjoint (LinearEquiv.refl (ZMod 2) (Fin m → ZMod 2)) (0 + ξ)) =
              dotProduct u ξ := by
          intro u
          rw [← dotProduct_apply_eq_dotProduct_dotProductAdjoint]
          simp
        simpa [dotProduct, Pi.single_apply] using h1 (Pi.single i 1)
      simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply, hdot, hadj]
    have hlhs :
        (∑ ξ : Fin m → ZMod 2, walshHadamardInt F ξ * walshHadamardInt (translateMap z F) ξ) = 0 := by
      have hcongr :
          (∑ ξ : Fin m → ZMod 2, walshHadamardInt F ξ * walshHadamardInt (translateMap z F) ξ) =
            (2 : ℤ) ^ m * ∑ ξ : Fin m → ZMod 2, zmod2SignInt (dotProduct z ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [htrans_walsh ξ,
          show walshHadamardInt F ξ * (zmod2SignInt (dotProduct z ξ) * walshHadamardInt F ξ) =
            (walshHadamardInt F ξ) ^ 2 * zmod2SignInt (dotProduct z ξ) by ring,
          hbent ξ]
      rw [hcongr, sum_zmod2SignInt_dotProduct z, ite_eq_right hz, mul_zero]
    have hrhs :
        (∑ y : Fin m → ZMod 2, zmod2SignInt (F y + translateMap z F y)) =
          walshHadamardInt (firstDeriv z F) 0 := by
      rw [walshHadamardInt_def]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [firstDeriv_apply, translateMap_apply, add_comm]
    rw [hlhs, hrhs] at hplanch
    exact (mul_eq_zero.mp hplanch.symm).resolve_left (by positivity : (2 : ℤ) ^ m ≠ 0)
  · intro hbal ω
    have hexpand :
        (∑ z : Fin m → ZMod 2, walshHadamardInt (firstDeriv z F) 0 * zmod2SignInt (dotProduct ω z)) =
          (walshHadamardInt F ω) ^ 2 := by
      simp only [walshHadamardInt_def, zero_dotProduct, add_zero, firstDeriv_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ x : Fin m → ZMod 2,
          (∑ z : Fin m → ZMod 2, zmod2SignInt (F (x + z) + F x) * zmod2SignInt (dotProduct ω z)) =
            zmod2SignInt (F x + dotProduct ω x) *
              ∑ u : Fin m → ZMod 2, zmod2SignInt (F u + dotProduct ω u) := by
        intro x
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => ?_
        have hlin :
            zmod2SignInt (F (x + z) + F x) * zmod2SignInt (dotProduct ω z) =
              zmod2SignInt (F x + dotProduct ω x) * zmod2SignInt (F (x + z) + dotProduct ω (x + z)) := by
          rw [← zmod2SignInt_add, ← zmod2SignInt_add]
          congr 1
          rw [dotProduct_add]
          calc
            F (x + z) + F x + dotProduct ω z
              = F (x + z) + F x + dotProduct ω z + (dotProduct ω x + dotProduct ω x) := by
                  have hself : dotProduct ω x + dotProduct ω x = 0 :=
                    CharTwo.add_self_eq_zero _
                  rw [hself, add_zero]
            _ = F x + dotProduct ω x + (F (x + z) + (dotProduct ω x + dotProduct ω z)) := by ring
        exact hlin
      simp_rw [hinner, ← Finset.sum_mul, ← sq]
    have hlhs :
        (∑ z : Fin m → ZMod 2, walshHadamardInt (firstDeriv z F) 0 * zmod2SignInt (dotProduct ω z)) =
          (2 : ℤ) ^ m := by
      rw [Finset.sum_eq_single 0
        (fun z _ hz => by rw [hbal z hz, zero_mul])
        (fun h => absurd (Finset.mem_univ 0) h)]
      simp only [dotProduct_zero, zmod2SignInt_zero, mul_one, walshHadamardInt_def,
        firstDeriv_apply, add_zero, zero_dotProduct]
      simp_rw [CharTwo.add_self_eq_zero, zmod2SignInt_zero]
      simp
    rw [← hexpand, hlhs]

/-- **Universal Odd-Parity Hyperplane Vanishing on `PaperLib.BooleanFunction`**:
For any dimension `m : ℕ`, any `f : (Fin m → Bool) → Bool` (bent or not), and any `z, ω` with
`PvPCore.dotBool z ω = true` (`z · ω = 1 mod 2`),
`BooleanFunction.walshHadamardTransform (boolDirDeriv z f) ω = 0`. -/
theorem walshHadamardTransform_boolDirDeriv_eq_zero_of_dotBool {m : ℕ}
    (f : (Fin m → Bool) → Bool) {z ω : Fin m → Bool}
    (hzω : PvPCore.dotBool z ω = true) :
    walshHadamardTransform (boolDirDeriv z f) ω = 0 := by
  have hdot : dotProduct (boolFunEquivZMod2 (Fin m) z) (boolFunEquivZMod2 (Fin m) ω) = 1 :=
    (dotBool_eq_true_iff_dotProduct_eq_one z ω).mp hzω
  rw [walshHadamardTransform_eq_walshHadamardNorm, boolDirDeriv_toZMod2_eq_firstDeriv,
    walshHadamardNorm_def, walshHadamardInt_firstDeriv_eq_zero_of_dotProduct_eq_one _ hdot,
    Int.cast_zero, mul_zero]

/-- **Wiener--Khinchin / Parseval Derivative Law on `BooleanFunction.IsBentFunction`**:
For any dimension `m : ℕ`, `BooleanFunction.IsBentFunction f` holds iff for every nonzero shift
`z ≠ (fun _ => false)`, `walshHadamardTransform (boolDirDeriv z f) (fun _ => false) = 0`. -/
theorem isBentFunction_iff_forall_ne_zero_walshHadamardTransform_boolDirDeriv_zero {m : ℕ}
    (f : (Fin m → Bool) → Bool) :
    IsBentFunction f ↔
      ∀ z : Fin m → Bool, z ≠ (fun _ => false) →
        walshHadamardTransform (boolDirDeriv z f) (fun _ => false) = 0 := by
  let F : (Fin m → ZMod 2) → ZMod 2 :=
    fun u => boolEquivZMod2 (f ((boolFunEquivZMod2 (Fin m)).symm u))
  have hf_eq : f = fun x => boolEquivZMod2.symm (F (boolFunEquivZMod2 (Fin m) x)) := by
    ext x
    simp only [F, Equiv.symm_apply_apply]
  have hbent_iff : IsBentFunction f ↔ IsBentZMod2 F := by
    conv_lhs => rw [hf_eq]
    exact (isBentZMod2_iff_isBentFunction F).symm
  rw [hbent_iff, isBentZMod2_iff_forall_ne_zero_walshHadamardInt_firstDeriv_zero]
  have hzero_map : boolFunEquivZMod2 (Fin m) (fun _ => false) = 0 := by
    ext i
    rfl
  have hrpow_ne : (2 : ℝ) ^ (-(m : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  constructor
  · intro h z hz
    have hz' : boolFunEquivZMod2 (Fin m) z ≠ 0 := by
      intro h0
      apply hz
      apply (boolFunEquivZMod2 (Fin m)).injective
      rw [h0, hzero_map]
    rw [walshHadamardTransform_eq_walshHadamardNorm, boolDirDeriv_toZMod2_eq_firstDeriv,
      hzero_map, walshHadamardNorm_def, h _ hz', Int.cast_zero, mul_zero]
  · intro h z' hz'
    let z : Fin m → Bool := (boolFunEquivZMod2 (Fin m)).symm z'
    have hz : z ≠ (fun _ => false) := by
      intro heq
      apply hz'
      rw [← (boolFunEquivZMod2 (Fin m)).apply_symm_apply z', show (boolFunEquivZMod2 (Fin m)).symm z' = z from rfl,
        heq, hzero_map]
    have hw := h z hz
    rw [walshHadamardTransform_eq_walshHadamardNorm, boolDirDeriv_toZMod2_eq_firstDeriv,
      Equiv.apply_symm_apply, hzero_map, walshHadamardNorm_def, mul_eq_zero] at hw
    have hw0 : (walshHadamardInt (firstDeriv z' F) 0 : ℝ) = 0 := hw.resolve_left hrpow_ne
    exact_mod_cast hw0

/-- **Combined Universal Bent Directional-Derivative Hyperplane Vanishing Theorem**:
For any `m : ℕ`, any bent function `f : (Fin m → Bool) → Bool` (`IsBentFunction f`), and any
nonzero shift `z ≠ 0`, `walshHadamardTransform (boolDirDeriv z f) ω = 0` whenever EITHER
`PvPCore.dotBool z ω = true` (`z · ω = 1`) OR `ω = 0`. -/
theorem bent_boolDirDeriv_walsh_vanishes_hyperplane_and_zero {m : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsBentFunction f)
    {z ω : Fin m → Bool} (hz : z ≠ (fun _ => false))
    (hω : PvPCore.dotBool z ω = true ∨ ω = (fun _ => false)) :
    walshHadamardTransform (boolDirDeriv z f) ω = 0 := by
  rcases hω with hodd | rfl
  · exact walshHadamardTransform_boolDirDeriv_eq_zero_of_dotBool f hodd
  · exact (isBentFunction_iff_forall_ne_zero_walshHadamardTransform_boolDirDeriv_zero f).mp hf z hz

end BentHyperplaneLaw

/-! ### Part 2: `zphiToReal : PvPCore.ZPhi →+* ℝ` & Binary Icosahedral `2I` 5-Design Bridge -/

section ZPhiAndUnitaryDesigns

/-- Exact real golden ratio `φ = (1 + √5) / 2 ∈ ℝ`. -/
noncomputable def goldenRatioReal : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Minimal polynomial identity `φ² = φ + 1` in `ℝ`. -/
theorem goldenRatioReal_sq : goldenRatioReal ^ 2 = goldenRatioReal + 1 := by
  unfold goldenRatioReal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Faithful ring homomorphism `zphiToReal : PvPCore.ZPhi →+* ℝ` sending
`⟨a, b⟩ ↦ a + b * ((1 + √5) / 2)`. -/
noncomputable def zphiToReal : PvPCore.ZPhi →+* ℝ where
  toFun z := (z.a : ℝ) + (z.b : ℝ) * goldenRatioReal
  map_one' := by
    change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * goldenRatioReal = 1
    simp
  map_mul' x y := by
    change ((x.a * y.a + x.b * y.b : ℤ) : ℝ) +
        ((x.a * y.b + x.b * y.a + x.b * y.b : ℤ) : ℝ) * goldenRatioReal =
      ((x.a : ℝ) + (x.b : ℝ) * goldenRatioReal) *
        ((y.a : ℝ) + (y.b : ℝ) * goldenRatioReal)
    push_cast
    linear_combination (-(x.b : ℝ) * (y.b : ℝ)) * goldenRatioReal_sq
  map_zero' := by
    change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * goldenRatioReal = 0
    simp
  map_add' x y := by
    change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * goldenRatioReal =
      ((x.a : ℝ) + (x.b : ℝ) * goldenRatioReal) + ((y.a : ℝ) + (y.b : ℝ) * goldenRatioReal)
    push_cast
    ring

@[simp]
theorem zphiToReal_apply (z : PvPCore.ZPhi) :
    zphiToReal z = (z.a : ℝ) + (z.b : ℝ) * ((1 + Real.sqrt 5) / 2) := rfl

@[simp]
theorem zphiToReal_ofInt (n : ℤ) :
    zphiToReal (PvPCore.ZPhi.ofInt n) = (n : ℝ) := by
  simp [PvPCore.ZPhi.ofInt]

@[simp]
theorem zphiToReal_phi :
    zphiToReal PvPCore.ZPhi.phi = goldenRatioReal := by
  change ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * goldenRatioReal = goldenRatioReal
  ring

@[simp]
theorem zphiToReal_phiSq :
    zphiToReal PvPCore.ZPhi.phiSq = goldenRatioReal ^ 2 := by
  have h : PvPCore.ZPhi.phiSq = PvPCore.ZPhi.phi * PvPCore.ZPhi.phi := rfl
  rw [h, map_mul, zphiToReal_phi, sq]

/-- Injectivity of `zphiToReal : PvPCore.ZPhi →+* ℝ`, proved directly from `PvPCore`'s mod-5
infinite-descent irrationality theorem `PvPCore.ZPhi.int_sq_eq_five_mul_sq`. -/
theorem zphiToReal_injective : Function.Injective zphiToReal := by
  intro x y h
  have hsub : zphiToReal (x - y) = 0 := by rw [map_sub, h, sub_self]
  set d : PvPCore.ZPhi := x - y
  have hd_eq : (2 * d.a + d.b : ℝ) = -(d.b : ℝ) * Real.sqrt 5 := by
    have h0 : (d.a : ℝ) + (d.b : ℝ) * ((1 + Real.sqrt 5) / 2) = 0 := hsub
    linarith
  have hsq_real : ((2 * d.a + d.b : ℤ) : ℝ) ^ 2 = 5 * ((d.b : ℤ) : ℝ) ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    push_cast
    calc
      (2 * (d.a : ℝ) + (d.b : ℝ)) ^ 2 = (-(d.b : ℝ) * Real.sqrt 5) ^ 2 := by rw [hd_eq]
      _ = (d.b : ℝ) ^ 2 * Real.sqrt 5 ^ 2 := by ring
      _ = 5 * (d.b : ℝ) ^ 2 := by rw [h5]; ring
  have hsq_int : (2 * d.a + d.b) * (2 * d.a + d.b) = 5 * (d.b * d.b) := by
    have hcast : (2 * d.a + d.b) ^ 2 = 5 * d.b ^ 2 := by exact_mod_cast hsq_real
    linarith
  obtain ⟨hu, hb⟩ := PvPCore.ZPhi.int_sq_eq_five_mul_sq (2 * d.a + d.b) d.b hsq_int
  have ha : d.a = 0 := by omega
  have hd0 : x - y = 0 := by
    cases x; cases y
    dsimp [d, PvPCore.ZPhi.sub_def, PvPCore.ZPhi.sub] at ha hb
    change (⟨_, _⟩ : PvPCore.ZPhi) = ⟨0, 0⟩
    rw [ha, hb]
  exact sub_eq_zero.mp hd0

/-- **Exact Real Embedding of Binary Icosahedral `2I` Frame-Potential Moments & `k = 6` Snap**:
Pushing `PvPCore.twoI_exact_5design_and_k6_snap_zphi` through `zphiToReal : PvPCore.ZPhi →+* ℝ`
proves in `ℝ` that `(1/60) * zphiToReal (twoIFrameSumZPhi k)` equals the Catalan Haar moments
`1, 2, 5, 14, 42` for `k = 1..5` and snaps to `133 > 132` at `k = 6`, alongside `PaperLib`'s
universal Hilbert--Schmidt lower bound `Matrix.haarFramePotential_le_unitaryFramePotential` and
exact `k`-design criterion `Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign`. -/
theorem twoI_real_catalan_moments_and_design_bridge
    {d : Type*} [Fintype d] [DecidableEq d]
    {S : Finset (Matrix d d ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) :
    (zphiToReal (PvPCore.twoIFrameSumZPhi 1) / 60 = 1 ∧
      zphiToReal (PvPCore.twoIFrameSumZPhi 2) / 60 = 2 ∧
      zphiToReal (PvPCore.twoIFrameSumZPhi 3) / 60 = 5 ∧
      zphiToReal (PvPCore.twoIFrameSumZPhi 4) / 60 = 14 ∧
      zphiToReal (PvPCore.twoIFrameSumZPhi 5) / 60 = 42 ∧
      zphiToReal (PvPCore.twoIFrameSumZPhi 6) / 60 = 133 ∧
      (PvPCore.catalanSU2Haar 6 : ℝ) < zphiToReal (PvPCore.twoIFrameSumZPhi 6) / 60) ∧
    (∀ k : ℕ,
      Matrix.haarFramePotential k d ≤ Matrix.unitaryFramePotential k S ∧
      (Matrix.unitaryFramePotential k S = Matrix.haarFramePotential k d ↔
        Matrix.IsUnitaryDesign k S)) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, _⟩ := PvPCore.twoI_exact_5design_and_k6_snap_zphi
  have c1 : PvPCore.catalanSU2Haar 1 = 1 := rfl
  have c2 : PvPCore.catalanSU2Haar 2 = 2 := rfl
  have c3 : PvPCore.catalanSU2Haar 3 = 5 := rfl
  have c4 : PvPCore.catalanSU2Haar 4 = 14 := rfl
  have c5 : PvPCore.catalanSU2Haar 5 = 42 := rfl
  have c6 : PvPCore.catalanSU2Haar 6 = 132 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun k =>
    ⟨Matrix.haarFramePotential_le_unitaryFramePotential k hS hU,
      Matrix.unitaryFramePotential_eq_haarFramePotential_iff_isUnitaryDesign k hS hU⟩⟩
  · rw [h1, c1, zphiToReal_ofInt]; norm_num
  · rw [h2, c2, zphiToReal_ofInt]; norm_num
  · rw [h3, c3, zphiToReal_ofInt]; norm_num
  · rw [h4, c4, zphiToReal_ofInt]; norm_num
  · rw [h5, c5, zphiToReal_ofInt]; norm_num
  · rw [h6, zphiToReal_ofInt]; norm_num
  · rw [h6, c6, zphiToReal_ofInt]; norm_num

/-- **Unconditional `2I` Design/Non-Design Dichotomy for Ensembles Realizing `twoIFrameSumZPhi`**:
For any nonempty finite unitary ensemble `S ⊆ U(2)` whose `k`-th frame potential equals
`zphiToReal (PvPCore.twoIFrameSumZPhi k) / 60` against Catalan `SU(2)`/`U(2)` Haar moments
`Matrix.haarFramePotential k (Fin 2) = PvPCore.catalanSU2Haar k` (`k = 1..6`), `S` is an exact
unitary `k`-design for `k = 1, 2, 3, 4, 5` and strictly fails to be a unitary `6`-design. -/
theorem twoI_ensemble_is_5design_not_6design
    {S : Finset (Matrix (Fin 2) (Fin 2) ℂ)} (hS : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hHaar : ∀ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      Matrix.haarFramePotential k (Fin 2) = (PvPCore.catalanSU2Haar k : ℝ))
    (hEns : ∀ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      Matrix.unitaryFramePotential k S = zphiToReal (PvPCore.twoIFrameSumZPhi k) / 60) :
    Matrix.IsUnitaryDesign 1 S ∧
      Matrix.IsUnitaryDesign 2 S ∧
      Matrix.IsUnitaryDesign 3 S ∧
      Matrix.IsUnitaryDesign 4 S ∧
      Matrix.IsUnitaryDesign 5 S ∧
      ¬ Matrix.IsUnitaryDesign 6 S := by
  obtain ⟨⟨m1, m2, m3, m4, m5, m6, _⟩, hDesign⟩ :=
    twoI_real_catalan_moments_and_design_bridge hS hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hDesign 1).2.mp ?_
    rw [hEns 1 (by decide), hHaar 1 (by decide), m1]
    rfl
  · refine (hDesign 2).2.mp ?_
    rw [hEns 2 (by decide), hHaar 2 (by decide), m2]
    norm_num [PvPCore.catalanSU2Haar]
  · refine (hDesign 3).2.mp ?_
    rw [hEns 3 (by decide), hHaar 3 (by decide), m3]
    norm_num [PvPCore.catalanSU2Haar]
  · refine (hDesign 4).2.mp ?_
    rw [hEns 4 (by decide), hHaar 4 (by decide), m4]
    norm_num [PvPCore.catalanSU2Haar]
  · refine (hDesign 5).2.mp ?_
    rw [hEns 5 (by decide), hHaar 5 (by decide), m5]
    norm_num [PvPCore.catalanSU2Haar]
  · intro h6
    have heq := (hDesign 6).2.mpr h6
    rw [hEns 6 (by decide), hHaar 6 (by decide), m6] at heq
    norm_num [PvPCore.catalanSU2Haar] at heq

end ZPhiAndUnitaryDesigns

end PvPBridge
