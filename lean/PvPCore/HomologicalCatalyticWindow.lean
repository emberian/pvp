/-
  PvPCore/HomologicalCatalyticWindow.lean
  Homological Poincaré–Peierls d ∈ {2, 3} Catalytic Window, Cubical (d, k) Toric vs. Ising
  Surface Tension, 4D (2, 2) Toric Meta-Check Loop Rigidity, & Finite-Scale BDL26 de Sitter Audit:

    1. Arbitrary-dimension cubical chain complex C_*(T_ℓ^d; F_2) on the d-torus (Fin ℓ)^d:
       exact adjointness ⟨∂ c, c'⟩ = ⟨c, δ c'⟩, exact ∂^2 = 0 and δ^2 = 0 over F_2 for all
       d ≥ 1, ℓ ≥ 1, commuting CSS stabilizer codes (H_X = ∂_k, H_Z = δ_k) for all 1 ≤ k ≤ d - 1,
       cubical Poincaré–Hodge duality ★ intertwining ∂ and δ, and exact single k-cell boundary
       and coboundary weights (2k and 2(d - k)).
    2. Classical 0-form Ising droplet exact surface-tension law:
       weight(D_{d,ℓ,m}) = m^d and weight(δ_0(D_{d,ℓ,m})) = 2 d m^{d-1} for all d ≥ 1, 1 ≤ m < ℓ,
       yielding constant barrier 2 in d = 1 vs. unbounded Peierls surface tension (4m in d = 2,
       6m^2 in d = 3) for all d ≥ 2.
    3. Quantum (d, k) Toric Code string barrier (d ≤ 3) vs. 4D (2, 2) membrane perimeter & girth-4
       meta-check rigidity:
       - Open k = 1 string γ_m of length m has exact ∂-syndrome weight 2 for all 1 ≤ m < ℓ,
         closes to a non-trivial homology class γ_ℓ ∈ ker ∂_1 \ im ∂_2 witnessed by the dual
         sheet cocycle S_0^* ∈ ker δ_1 (⟨γ_ℓ, S_0^*⟩ = true, ⟨∂ b, S_0^*⟩ = false).
       - By cubical Poincaré duality, every (d, d - 1) Toric Code admits the mirror weight-2
         dual-string path to a non-trivial cohomology class, so every cubical (d, k) Toric Code
         in d ∈ {2, 3} has an energy-2 single-cell logical trajectory.
       - For every d ≥ 4 at k = 2, every single-cell trajectory to a non-trivial logical class
         hits syndrome weight ≥ 4 > 2; in 4D (d = 4, k = 2, ℓ ≥ 4), the m × m open membrane M_m
         (and dual Z-membrane M_m^*) have exact perimeter loop syndrome weight 4m, obey exact
         loop meta-checks ∂_1(∂_2 e_X) = 0 and δ_3(δ_2 e_Z) = 0, and satisfy the girth-4
         minimum nonzero syndrome bound weight(s) ≥ 4 for every nonzero 1-cycle s.
       - Unique Poincaré–Peierls catalytic window: unbounded Ising surface tension AND
         universal barrier-2 cubical Toric Codes hold simultaneously IF AND only IF d ∈ {2, 3}.
    4. Post-May-2026 finite-scale cosmological audit of translation-breaking 3D self-correcting
       codes (Balasubramanian–Davydova–Lin, arXiv:2605.10943 §3.4, λ = 5.4 × 10^24):
       a single (R_Z ∘ R_X) barrier-doubling round scales 3D embedding volume by (λ^3)^2 > 10^148
       > 10^122 (exceeding the de Sitter horizon entropy and triggering
       `no_unbounded_baryonic_qubits_in_desitter`), and subdivides squares by (λ^2)^2 > 10^98
       > 10^80, whereas homogeneous 3D Ising achieves surface barrier 600 inside 1000 spins.

  100% Classical.choice-free, zero `sorryAx`, zero `Lean.ofReduceBool`.
-/

import PvPCore.BaryonicPhysicsBounds

namespace PvPCore

/-! ### Part 0: Constructive Cyclic Fin Arithmetic, Tuple Operations, & Finite F_2 / Nat Sums -/

/-- Cyclic increment `(a + 1) mod ℓ` on `Fin ℓ` without division/modulo overhead. -/
def hpw_incFin {ℓ : Nat} (a : Fin ℓ) : Fin ℓ :=
  if h : a.val + 1 < ℓ then ⟨a.val + 1, h⟩
  else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩

/-- Cyclic decrement `(a - 1) mod ℓ` on `Fin ℓ`. -/
def hpw_decFin {ℓ : Nat} (a : Fin ℓ) : Fin ℓ :=
  if h : 0 < a.val then ⟨a.val - 1, by have := a.isLt; omega⟩
  else ⟨ℓ - 1, by have := a.isLt; omega⟩

/-- Orientation reversal `a ↦ (ℓ - 1) - a` on `Fin ℓ` (used for cubical Poincaré duality). -/
def hpw_revFin {ℓ : Nat} (a : Fin ℓ) : Fin ℓ :=
  ⟨ℓ - 1 - a.val, by have := a.isLt; omega⟩

theorem hpw_incFin_val_eq_mod {ℓ : Nat} (a : Fin ℓ) :
    (hpw_incFin a).val = (a.val + 1) % ℓ := by
  unfold hpw_incFin
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt h).symm
  · rename_i h
    have hlt := a.isLt
    have heq : a.val + 1 = ℓ := by omega
    rw [heq, Nat.mod_self]

theorem hpw_incFin_decFin {ℓ : Nat} (a : Fin ℓ) : hpw_incFin (hpw_decFin a) = a := by
  apply Fin.ext
  unfold hpw_incFin hpw_decFin
  have hlt := a.isLt
  by_cases h0 : 0 < a.val
  · simp only [h0, ↓reduceDIte]
    have h1 : a.val - 1 + 1 < ℓ := by omega
    simp only [h1, ↓reduceDIte]
    omega
  · simp only [h0, ↓reduceDIte]
    have h1 : ¬ (ℓ - 1 + 1 < ℓ) := by omega
    simp only [h1, ↓reduceDIte]
    omega

theorem hpw_decFin_incFin {ℓ : Nat} (a : Fin ℓ) : hpw_decFin (hpw_incFin a) = a := by
  apply Fin.ext
  unfold hpw_incFin hpw_decFin
  have hlt := a.isLt
  by_cases h1 : a.val + 1 < ℓ
  · simp only [h1, ↓reduceDIte]
    have h0 : 0 < a.val + 1 := by omega
    simp only [h0, ↓reduceDIte]
    omega
  · simp only [h1, ↓reduceDIte]
    have h0 : ¬ (0 < (0 : Nat)) := by omega
    simp only [h0, ↓reduceDIte]
    omega

theorem hpw_revFin_revFin {ℓ : Nat} (a : Fin ℓ) : hpw_revFin (hpw_revFin a) = a := by
  apply Fin.ext
  unfold hpw_revFin
  have hlt := a.isLt
  dsimp only
  omega

theorem hpw_revFin_incFin {ℓ : Nat} (a : Fin ℓ) :
    hpw_revFin (hpw_incFin a) = hpw_decFin (hpw_revFin a) := by
  apply Fin.ext
  unfold hpw_revFin hpw_incFin hpw_decFin
  have hlt := a.isLt
  by_cases h1 : a.val + 1 < ℓ
  · simp only [h1, ↓reduceDIte]
    have h0 : 0 < ℓ - 1 - a.val := by omega
    simp only [h0, ↓reduceDIte]
    omega
  · simp only [h1, ↓reduceDIte]
    have h0 : ¬ (0 < ℓ - 1 - a.val) := by omega
    simp only [h0, ↓reduceDIte]
    omega

theorem hpw_revFin_decFin {ℓ : Nat} (a : Fin ℓ) :
    hpw_revFin (hpw_decFin a) = hpw_incFin (hpw_revFin a) := by
  have h := congrArg hpw_revFin (hpw_revFin_incFin (hpw_revFin a))
  rw [hpw_revFin_revFin, hpw_revFin_revFin] at h
  exact h.symm

theorem hpw_incFin_ne_self {ℓ : Nat} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : hpw_incFin a ≠ a := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold hpw_incFin at hv
  have hlt := a.isLt
  split at hv <;> dsimp only at hv <;> omega

theorem hpw_decFin_ne_self {ℓ : Nat} (hℓ : 2 ≤ ℓ) (a : Fin ℓ) : hpw_decFin a ≠ a := by
  intro heq
  have := congrArg hpw_incFin heq
  rw [hpw_incFin_decFin] at this
  exact hpw_incFin_ne_self hℓ a this.symm

theorem hpw_incFin_ne_decFin {ℓ : Nat} (hℓ : 3 ≤ ℓ) (a : Fin ℓ) :
    hpw_incFin a ≠ hpw_decFin a := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold hpw_incFin hpw_decFin at hv
  have hlt := a.isLt
  split at hv <;> split at hv <;> dsimp only at hv <;> omega

theorem hpw_incFin_incFin_ne_decFin {ℓ : Nat} (hℓ : 4 ≤ ℓ) (a : Fin ℓ) :
    hpw_incFin (hpw_incFin a) ≠ hpw_decFin a := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold hpw_incFin hpw_decFin at hv
  have hlt := a.isLt
  by_cases h1 : a.val + 1 < ℓ
  · simp only [h1, ↓reduceDIte] at hv
    by_cases h2 : a.val + 1 + 1 < ℓ
    · simp only [h2, ↓reduceDIte] at hv
      by_cases h3 : 0 < a.val
      · simp only [h3, ↓reduceDIte] at hv; omega
      · simp only [h3, ↓reduceDIte] at hv; omega
    · simp only [h2, ↓reduceDIte] at hv
      by_cases h3 : 0 < a.val
      · simp only [h3, ↓reduceDIte] at hv; omega
      · simp only [h3, ↓reduceDIte] at hv; omega
  · simp only [h1, ↓reduceDIte] at hv
    have h2 : (0 : Nat) + 1 < ℓ := by omega
    simp only [h2, ↓reduceDIte] at hv
    have h3 : 0 < a.val := by omega
    simp only [h3, ↓reduceDIte] at hv
    omega

theorem hpw_decFin_decFin_ne_incFin {ℓ : Nat} (hℓ : 4 ≤ ℓ) (a : Fin ℓ) :
    hpw_decFin (hpw_decFin a) ≠ hpw_incFin a := by
  intro heq
  have h1 := congrArg hpw_incFin heq
  rw [hpw_incFin_decFin] at h1
  have h2 := congrArg hpw_incFin h1
  rw [hpw_incFin_decFin] at h2
  have h3 := congrArg hpw_decFin h2
  rw [hpw_decFin_incFin] at h3
  exact hpw_incFin_incFin_ne_decFin hℓ a h3.symm

/-- Prepend a head coordinate to a `Fin d → α` tuple. -/
def hpw_cons {α : Type} {d : Nat} (a : α) (rest : Fin d → α) : Fin (d + 1) → α
  | ⟨0, _⟩ => a
  | ⟨k + 1, h⟩ => rest ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Tail of a `Fin (d + 1) → α` tuple. -/
def hpw_tail {α : Type} {d : Nat} (x : Fin (d + 1) → α) : Fin d → α :=
  fun i => x i.succ

@[simp] theorem hpw_cons_zero {α : Type} {d : Nat} (a : α) (rest : Fin d → α) :
    hpw_cons a rest ⟨0, Nat.zero_lt_succ d⟩ = a := rfl

@[simp] theorem hpw_cons_succ {α : Type} {d : Nat} (a : α) (rest : Fin d → α) (i : Fin d) :
    hpw_cons a rest i.succ = rest i := rfl

theorem hpw_cons_eta {α : Type} {d : Nat} (x : Fin (d + 1) → α) :
    hpw_cons (x ⟨0, Nat.zero_lt_succ d⟩) (hpw_tail x) = x := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

/-- Pointwise coordinate update on `Fin d → α`. -/
def hpw_update {α : Type} {d : Nat} (f : Fin d → α) (i : Fin d) (v : α) : Fin d → α :=
  fun j => if j = i then v else f j

@[simp] theorem hpw_update_same {α : Type} {d : Nat} (f : Fin d → α) (i : Fin d) (v : α) :
    hpw_update f i v i = v := by simp [hpw_update]

theorem hpw_update_other {α : Type} {d : Nat} (f : Fin d → α) {i j : Fin d} (h : j ≠ i) (v : α) :
    hpw_update f i v j = f j := by simp [hpw_update, h]

theorem hpw_update_self {α : Type} {d : Nat} (f : Fin d → α) (i : Fin d) :
    hpw_update f i (f i) = f := by
  funext j
  unfold hpw_update
  split
  · rename_i h; rw [h]
  · rfl

theorem hpw_update_overwrite {α : Type} {d : Nat} (f : Fin d → α) (i : Fin d) (u v : α) :
    hpw_update (hpw_update f i u) i v = hpw_update f i v := by
  funext j
  unfold hpw_update
  by_cases h : j = i <;> simp [h]

theorem hpw_update_comm {α : Type} {d : Nat} (f : Fin d → α) {i j : Fin d} (hij : i ≠ j)
    (u v : α) :
    hpw_update (hpw_update f i u) j v = hpw_update (hpw_update f j v) i u := by
  funext k
  unfold hpw_update
  by_cases hki : k = i
  · subst hki
    have hkj : k ≠ j := hij
    simp [hkj]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

theorem hpw_update_cons_zero {α : Type} {d : Nat} (a : α) (rest : Fin d → α) (v : α) :
    hpw_update (hpw_cons a rest) ⟨0, Nat.zero_lt_succ d⟩ v = hpw_cons v rest := by
  funext ⟨k, hk⟩
  cases k with
  | zero => simp [hpw_update, hpw_cons]
  | succ k =>
      have hne : (⟨k + 1, hk⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ := by
        intro h; have hv : k + 1 = 0 := congrArg Fin.val h; omega
      unfold hpw_update
      simp only [hne, ↓reduceIte]
      rfl

theorem hpw_update_cons_succ {α : Type} {d : Nat} (a : α) (rest : Fin d → α) (i : Fin d) (v : α) :
    hpw_update (hpw_cons a rest) i.succ v = hpw_cons a (hpw_update rest i v) := by
  funext ⟨k, hk⟩
  cases k with
  | zero =>
      have hne : (⟨0, hk⟩ : Fin (d + 1)) ≠ i.succ := by
        intro h; have hv : 0 = i.val + 1 := congrArg Fin.val h; omega
      unfold hpw_update
      simp only [hne, ↓reduceIte]
      rfl
  | succ k =>
      unfold hpw_update
      dsimp only [hpw_cons]
      have hiff : (⟨k + 1, hk⟩ : Fin (d + 1)) = i.succ ↔
          (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin d) = i := by
        constructor
        · intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_succ] at hv
          exact Fin.ext (by show k = i.val; omega)
        · intro h
          have hv : k = i.val := congrArg Fin.val h
          exact Fin.ext (by simp only [Fin.val_succ]; omega)
      by_cases h : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin d) = i
      · have h' := hiff.mpr h
        simp only [h, h', ↓reduceIte]
      · have h' : (⟨k + 1, hk⟩ : Fin (d + 1)) ≠ i.succ := fun heq => h (hiff.mp heq)
        simp only [h, h', ↓reduceIte]

/-- Computable universal `Bool` conjunction over `Fin n`. -/
def hpw_allFin : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => hpw_allFin (fun i : Fin n => f i.castSucc) && f (Fin.last n)

theorem hpw_allFin_eq_true_iff :
    ∀ {n : Nat} (f : Fin n → Bool), hpw_allFin f = true ↔ ∀ i, f i = true
  | 0, _ => by
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; rfl
  | n + 1, f => by
      simp only [hpw_allFin, Bool.and_eq_true, hpw_allFin_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩ ⟨k, hk⟩
        by_cases hlast : k = n
        · subst hlast; exact h2
        · exact h1 ⟨k, by omega⟩
      · intro h
        exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩

/-- Computable boolean equality on `Fin d → α` (zero `Classical.choice`). -/
def hpw_finFunBeq {α : Type} [DecidableEq α] {d : Nat} (f g : Fin d → α) : Bool :=
  hpw_allFin (fun i => decide (f i = g i))

theorem hpw_finFunBeq_eq_true_iff {α : Type} [DecidableEq α] {d : Nat} (f g : Fin d → α) :
    hpw_finFunBeq f g = true ↔ f = g := by
  unfold hpw_finFunBeq
  rw [hpw_allFin_eq_true_iff]
  constructor
  · intro h; funext i; exact of_decide_eq_true (h i)
  · intro h i; subst h; exact decide_eq_true rfl

/-- Constructive `DecidableEq` on `Fin d → α`. -/
def hpw_decEqFinFun {α : Type} [DecidableEq α] {d : Nat} (f g : Fin d → α) : Decidable (f = g) :=
  if h : hpw_finFunBeq f g = true then
    isTrue ((hpw_finFunBeq_eq_true_iff f g).mp h)
  else
    isFalse (fun heq => h ((hpw_finFunBeq_eq_true_iff f g).mpr heq))

/-- Structural `Nat` sum over `Fin n`. -/
def hpw_finNatSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => hpw_finNatSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Structural `Nat` product over `Fin n`. -/
def hpw_finNatProd : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => hpw_finNatProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

/-- Structural `F_2` (`Bool` XOR) sum over `Fin n`. -/
def hpw_finXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (hpw_finXor (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-! #### Basic Lemmas for `hpw_finNatSum`, `hpw_finNatProd`, and `hpw_finXor` -/

theorem hpw_finNatSum_zero {n : Nat} : hpw_finNatSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hpw_finNatSum, ih]

theorem hpw_finNatSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    hpw_finNatSum f = hpw_finNatSum g := by
  have : f = g := funext h; rw [this]

theorem hpw_finNatSum_add {n : Nat} (f g : Fin n → Nat) :
    hpw_finNatSum (fun i => f i + g i) = hpw_finNatSum f + hpw_finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hpw_finNatSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem hpw_finNatSum_const {n : Nat} (c : Nat) :
    hpw_finNatSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [hpw_finNatSum]
  | succ n ih =>
      simp only [hpw_finNatSum, ih, Nat.succ_mul]

theorem hpw_finNatSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    hpw_finNatSum (fun i => c * f i) = c * hpw_finNatSum f := by
  induction n with
  | zero => simp [hpw_finNatSum]
  | succ n ih =>
      simp only [hpw_finNatSum, ih (fun i => f i.castSucc), Nat.mul_add]

theorem hpw_finNatSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    hpw_finNatSum (fun i => f i * c) = hpw_finNatSum f * c := by
  induction n with
  | zero => simp [hpw_finNatSum]
  | succ n ih =>
      simp only [hpw_finNatSum, ih (fun i => f i.castSucc), Nat.add_mul]

theorem hpw_finNatSum_single {n : Nat} (j : Fin n) (c : Nat) :
    hpw_finNatSum (fun i : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      rw [hpw_finNatSum]
      by_cases hlast : j = Fin.last n
      · subst hlast
        have h0 : hpw_finNatSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
          rw [hpw_finNatSum_congr (g := fun _ => 0) (fun i => by simp [Fin.castSucc_ne_last i]), hpw_finNatSum_zero]
        simp [h0]
      · have hj : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin n := ⟨j.val, hj⟩
        have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
        have hcast : ∀ i : Fin n, (i.castSucc = j) ↔ (i = j') := by
          intro i; constructor
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
        rw [hpw_finNatSum_congr (g := fun i => if i = j' then c else 0) (fun i => by simp [hcast i]), ih j']
        simp [hlast_ne]

theorem hpw_finNatSum_succ_zero {n : Nat} (f : Fin (n + 1) → Nat) :
    hpw_finNatSum f = f ⟨0, Nat.zero_lt_succ n⟩ + hpw_finNatSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero => simp [hpw_finNatSum]
  | succ n ih =>
      rw [hpw_finNatSum]
      rw [ih (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc =
          (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) := rfl
      have hs : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
      have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
      have hstep : hpw_finNatSum (fun i : Fin (n + 1) => f i.succ) =
          hpw_finNatSum (fun i : Fin n => f i.castSucc.succ) + f (Fin.last n).succ := rfl
      rw [h0, hpw_finNatSum_congr (fun i => congrArg f (hs i)), ← hl, hstep]
      omega

theorem hpw_finNatSum_eq_zero_iff {n : Nat} (f : Fin n → Nat) :
    hpw_finNatSum f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; rfl
  | succ n ih =>
      simp only [hpw_finNatSum, Nat.add_eq_zero_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ ⟨k, hk⟩
        by_cases hlast : k = n
        · subst hlast; exact h2
        · exact h1 ⟨k, by omega⟩
      · intro h
        exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩

theorem hpw_finNatSum_le_of_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    hpw_finNatSum f ≤ hpw_finNatSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [hpw_finNatSum]
      exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem hpw_finNatProd_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    hpw_finNatProd f = hpw_finNatProd g := by
  have : f = g := funext h; rw [this]

theorem hpw_finNatProd_succ_zero {n : Nat} (f : Fin (n + 1) → Nat) :
    hpw_finNatProd f = f ⟨0, Nat.zero_lt_succ n⟩ * hpw_finNatProd (fun i : Fin n => f i.succ) := by
  induction n with
  | zero => simp [hpw_finNatProd]
  | succ n ih =>
      rw [hpw_finNatProd]
      rw [ih (fun i : Fin (n + 1) => f i.castSucc)]
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc =
          (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) := rfl
      have hs : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
      have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
      have hstep : hpw_finNatProd (fun i : Fin (n + 1) => f i.succ) =
          hpw_finNatProd (fun i : Fin n => f i.castSucc.succ) * f (Fin.last n).succ := rfl
      rw [h0, hpw_finNatProd_congr (fun i => congrArg f (hs i)), ← hl, hstep, Nat.mul_assoc]

theorem hpw_finNatProd_const {n : Nat} (c : Nat) :
    hpw_finNatProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hpw_finNatProd, ih, Nat.pow_succ]

theorem hpw_finNatProd_single_replace {n : Nat} (j : Fin n) (a b : Nat) :
    hpw_finNatProd (fun i : Fin n => if i = j then a else b) = a * b ^ (n - 1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      rw [hpw_finNatProd, Nat.add_sub_cancel]
      by_cases hlast : j = Fin.last n
      · subst hlast
        have hrest : hpw_finNatProd (fun i : Fin n => if i.castSucc = Fin.last n then a else b) =
            b ^ n := by
          rw [hpw_finNatProd_congr (g := fun _ => b) (fun i => by simp [Fin.castSucc_ne_last i]), hpw_finNatProd_const]
        simp [hrest, Nat.mul_comm]
      · have hj : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin n := ⟨j.val, hj⟩
        have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
        have hcast : ∀ i : Fin n, (i.castSucc = j) ↔ (i = j') := by
          intro i; constructor
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
        rw [hpw_finNatProd_congr (g := fun i => if i = j' then a else b) (fun i => by simp [hcast i]), ih j']
        simp only [hlast_ne, ↓reduceIte]
        have hn : (n - 1).succ = n := by omega
        rw [Nat.mul_assoc, ← Nat.pow_succ, hn]

theorem hpw_finXor_false {n : Nat} : hpw_finXor (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hpw_finXor, ih]

theorem hpw_finXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    hpw_finXor f = hpw_finXor g := by
  have : f = g := funext h; rw [this]

theorem hpw_finXor_xor {n : Nat} (f g : Fin n → Bool) :
    hpw_finXor (fun i => xor (f i) (g i)) = xor (hpw_finXor f) (hpw_finXor g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hpw_finXor]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      cases hpw_finXor (fun i : Fin n => f i.castSucc) <;>
      cases hpw_finXor (fun i : Fin n => g i.castSucc) <;>
      cases f (Fin.last n) <;> cases g (Fin.last n) <;> rfl

theorem hpw_finXor_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    hpw_finXor (fun i => a && f i) = (a && hpw_finXor f) := by
  cases a
  · simp [hpw_finXor_false]
  · simp

theorem hpw_finXor_and_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    hpw_finXor (fun i => f i && a) = (hpw_finXor f && a) := by
  cases a
  · simp [hpw_finXor_false]
  · simp

theorem hpw_finXor_single {n : Nat} (j : Fin n) (b : Bool) :
    hpw_finXor (fun i : Fin n => if i = j then b else false) = b := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      rw [hpw_finXor]
      by_cases hlast : j = Fin.last n
      · subst hlast
        have h0 : hpw_finXor (fun i : Fin n => if i.castSucc = Fin.last n then b else false) = false := by
          rw [hpw_finXor_congr (g := fun _ => false) (fun i => by simp [Fin.castSucc_ne_last i]), hpw_finXor_false]
        rw [h0]; simp
      · have hj : j.val < n := by
          have := j.isLt
          have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
          omega
        let j' : Fin n := ⟨j.val, hj⟩
        have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
        have hcast : ∀ i : Fin n, (i.castSucc = j) ↔ (i = j') := by
          intro i; constructor
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [j'] using congrArg Fin.val h)
        rw [hpw_finXor_congr (g := fun i => if i = j' then b else false) (fun i => by simp [hcast i]), ih j']
        simp [hlast_ne]

theorem hpw_finXor_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    hpw_finXor (fun i => hpw_finXor (fun j => f i j)) =
    hpw_finXor (fun j => hpw_finXor (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [hpw_finXor]
      exact hpw_finXor_false.symm
  | succ m ih =>
      simp only [hpw_finXor]
      rw [ih (fun i j => f i.castSucc j), ← hpw_finXor_xor]

/-- Key algebraic core for `∂^2 = 0`: any symmetric zero-diagonal `F_2` double sum vanishes identically. -/
theorem hpw_finXor_symm_zero_diag {n : Nat} (f : Fin n → Fin n → Bool)
    (hdiag : ∀ i, f i i = false) (hsymm : ∀ i j, f i j = f j i) :
    hpw_finXor (fun i => hpw_finXor (fun j => f i j)) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hpw_finXor]
      rw [hpw_finXor_xor]
      have hsub : hpw_finXor (fun i : Fin n => hpw_finXor (fun j : Fin n => f i.castSucc j.castSucc)) =
          false :=
        ih (fun i j => f i.castSucc j.castSucc)
           (fun i => hdiag i.castSucc)
           (fun i j => hsymm i.castSucc j.castSucc)
      have hlastDiag : f (Fin.last n) (Fin.last n) = false := hdiag (Fin.last n)
      have hpair : hpw_finXor (fun i : Fin n => f i.castSucc (Fin.last n)) =
          hpw_finXor (fun j : Fin n => f (Fin.last n) j.castSucc) :=
        hpw_finXor_congr (fun i => hsymm i.castSucc (Fin.last n))
      rw [hsub, hlastDiag, hpair, Bool.false_xor, Bool.xor_false, Bool.xor_self]

theorem hpw_finXor_eq_false_of_all_false {n : Nat} {f : Fin n → Bool} (h : ∀ i, f i = false) :
    hpw_finXor f = false := by
  rw [hpw_finXor_congr h, hpw_finXor_false]

/-- Constructive even-degree parity lemma: if an `F_2` sum vanishes and one term is `true`,
    there exists a distinct index whose term is also `true`. -/
theorem hpw_exists_other_true_of_xor_false :
    ∀ {n : Nat} (f : Fin n → Bool) (a : Fin n),
      hpw_finXor f = false → f a = true → ∃ b : Fin n, b ≠ a ∧ f b = true
  | 0, _, a, _, _ => Fin.elim0 a
  | n + 1, f, a, hxor, ha => by
      simp only [hpw_finXor] at hxor
      by_cases hlast : a = Fin.last n
      · subst hlast
        rw [ha] at hxor
        have hprev : hpw_finXor (fun i : Fin n => f i.castSucc) = true := by
          cases h : hpw_finXor (fun i : Fin n => f i.castSucc) <;> simp [h] at hxor ⊢
        -- Find a `true` entry in `Fin n` constructively
        have hfind : ∀ {m : Nat} (g : Fin m → Bool), hpw_finXor g = true → ∃ i : Fin m, g i = true := by
          intro m
          induction m with
          | zero => intro g hg; simp [hpw_finXor] at hg
          | succ m ih =>
              intro g hg
              simp only [hpw_finXor] at hg
              cases hgl : g (Fin.last m)
              · rw [hgl, Bool.xor_false] at hg
                obtain ⟨i, hi⟩ := ih (fun i => g i.castSucc) hg
                exact ⟨i.castSucc, hi⟩
              · exact ⟨Fin.last m, hgl⟩
        obtain ⟨i, hi⟩ := hfind (fun i : Fin n => f i.castSucc) hprev
        exact ⟨i.castSucc, Fin.castSucc_ne_last i, hi⟩
      · have ha' : a.val < n := by
          have := a.isLt
          have hne : a.val ≠ n := fun hv => hlast (Fin.ext hv)
          omega
        let a' : Fin n := ⟨a.val, ha'⟩
        have ha'_eq : a'.castSucc = a := Fin.ext rfl
        cases hfl : f (Fin.last n)
        · rw [hfl, Bool.xor_false] at hxor
          obtain ⟨b', hb'_ne, hb'_true⟩ :=
            hpw_exists_other_true_of_xor_false (fun i : Fin n => f i.castSucc) a' hxor (by rwa [ha'_eq])
          refine ⟨b'.castSucc, ?_, hb'_true⟩
          intro heq
          apply hb'_ne
          apply Fin.ext
          have := congrArg Fin.val heq
          simpa [a'] using this
        · exact ⟨Fin.last n, fun h => hlast h.symm, hfl⟩

/-! #### Bijection Invariance for `hpw_finNatSum` and `hpw_finXor` (Choice-Free) -/

/-- Skip index `k` in `Fin (n + 1)`. -/
def hpw_skip {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩
  else ⟨i.val + 1, by have := i.isLt; omega⟩

/-- Inverse of `hpw_skip k` on elements `x ≠ k`. -/
def hpw_unskip {n : Nat} (k x : Fin (n + 1)) (hx : x ≠ k) : Fin n :=
  if h : x.val < k.val then ⟨x.val, by have := k.isLt; omega⟩
  else ⟨x.val - 1, by
    have hlt := x.isLt
    have hne : x.val ≠ k.val := fun hv => hx (Fin.ext hv)
    omega⟩

theorem hpw_skip_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : hpw_skip k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  unfold hpw_skip at hv
  split at hv <;> dsimp only at hv <;> omega

theorem hpw_skip_unskip {n : Nat} (k x : Fin (n + 1)) (hx : x ≠ k) :
    hpw_skip k (hpw_unskip k x hx) = x := by
  apply Fin.ext
  unfold hpw_skip hpw_unskip
  have hne : x.val ≠ k.val := fun hv => hx (Fin.ext hv)
  by_cases h : x.val < k.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have h2 : ¬ (x.val - 1 < k.val) := by omega
    simp only [h2, ↓reduceDIte]
    omega

theorem hpw_unskip_skip {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    hpw_unskip k (hpw_skip k i) (hpw_skip_ne k i) = i := by
  apply Fin.ext
  unfold hpw_skip hpw_unskip
  by_cases h : i.val < k.val
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have h2 : ¬ (i.val + 1 < k.val) := by omega
    simp only [h2, ↓reduceDIte]
    omega

theorem hpw_finNatSum_skip :
    ∀ {n : Nat} (f : Fin (n + 1) → Nat) (k : Fin (n + 1)),
      hpw_finNatSum f = f k + hpw_finNatSum (fun i : Fin n => f (hpw_skip k i))
  | 0, f, k => by
      have hk : k = Fin.last 0 := Fin.ext (by omega)
      subst hk; simp [hpw_finNatSum]
  | n + 1, f, k => by
      by_cases hlast : k = Fin.last (n + 1)
      · subst hlast
        have hskip : ∀ i : Fin (n + 1), hpw_skip (Fin.last (n + 1)) i = i.castSucc := by
          intro i; apply Fin.ext; unfold hpw_skip
          simp [i.isLt]
        rw [hpw_finNatSum, hpw_finNatSum_congr (fun i => congrArg f (hskip i)), Nat.add_comm]
      · have hk : k.val < n + 1 := by
          have := k.isLt
          have hne : k.val ≠ n + 1 := fun hv => hlast (Fin.ext hv)
          omega
        let k' : Fin (n + 1) := ⟨k.val, hk⟩
        have hkeq : k'.castSucc = k := Fin.ext rfl
        have hskip_last : hpw_skip k (Fin.last n) = Fin.last (n + 1) := by
          apply Fin.ext; unfold hpw_skip
          have hnot : ¬ (n < k.val) := by omega
          simp [Fin.last, hnot]
        have hskip_cast : ∀ i : Fin n, hpw_skip k i.castSucc = (hpw_skip k' i).castSucc := by
          intro i; apply Fin.ext; unfold hpw_skip
          by_cases h : i.val < k.val
          · simp [h, k']
          · simp [h, k']
        have hLstep : hpw_finNatSum f = hpw_finNatSum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) := rfl
        have hRstep : hpw_finNatSum (fun i : Fin (n + 1) => f (hpw_skip k i)) =
            hpw_finNatSum (fun i : Fin n => f (hpw_skip k i.castSucc)) + f (hpw_skip k (Fin.last n)) := rfl
        rw [hLstep, hRstep, hpw_finNatSum_skip (fun i : Fin (n + 1) => f i.castSucc) k', hkeq, hskip_last,
            hpw_finNatSum_congr (fun i => congrArg f (hskip_cast i))]
        omega

theorem hpw_finXor_skip :
    ∀ {n : Nat} (f : Fin (n + 1) → Bool) (k : Fin (n + 1)),
      hpw_finXor f = xor (f k) (hpw_finXor (fun i : Fin n => f (hpw_skip k i)))
  | 0, f, k => by
      have hk : k = Fin.last 0 := Fin.ext (by omega)
      subst hk; simp [hpw_finXor]
  | n + 1, f, k => by
      by_cases hlast : k = Fin.last (n + 1)
      · subst hlast
        have hskip : ∀ i : Fin (n + 1), hpw_skip (Fin.last (n + 1)) i = i.castSucc := by
          intro i; apply Fin.ext; unfold hpw_skip
          simp [i.isLt]
        rw [hpw_finXor, hpw_finXor_congr (fun i => congrArg f (hskip i)), Bool.xor_comm]
      · have hk : k.val < n + 1 := by
          have := k.isLt
          have hne : k.val ≠ n + 1 := fun hv => hlast (Fin.ext hv)
          omega
        let k' : Fin (n + 1) := ⟨k.val, hk⟩
        have hkeq : k'.castSucc = k := Fin.ext rfl
        have hskip_last : hpw_skip k (Fin.last n) = Fin.last (n + 1) := by
          apply Fin.ext; unfold hpw_skip
          have hnot : ¬ (n < k.val) := by omega
          simp [Fin.last, hnot]
        have hskip_cast : ∀ i : Fin n, hpw_skip k i.castSucc = (hpw_skip k' i).castSucc := by
          intro i; apply Fin.ext; unfold hpw_skip
          by_cases h : i.val < k.val
          · simp [h, k']
          · simp [h, k']
        have hLstep : hpw_finXor f = xor (hpw_finXor (fun i : Fin (n + 1) => f i.castSucc)) (f (Fin.last (n + 1))) := rfl
        have hRstep : hpw_finXor (fun i : Fin (n + 1) => f (hpw_skip k i)) =
            xor (hpw_finXor (fun i : Fin n => f (hpw_skip k i.castSucc))) (f (hpw_skip k (Fin.last n))) := rfl
        rw [hLstep, hRstep, hpw_finXor_skip (fun i : Fin (n + 1) => f i.castSucc) k', hkeq, hskip_last,
            hpw_finXor_congr (fun i => congrArg f (hskip_cast i)), Bool.xor_assoc]

theorem hpw_finNatSum_bijection :
    ∀ {n : Nat} (e eInv : Fin n → Fin n),
      (∀ i, eInv (e i) = i) → (∀ j, e (eInv j) = j) → ∀ (f : Fin n → Nat),
      hpw_finNatSum (fun i => f (e i)) = hpw_finNatSum f
  | 0, _, _, _, _, _ => rfl
  | n + 1, e, eInv, hL, hR, f => by
      let k := e (Fin.last n)
      have he_ne : ∀ i : Fin n, e i.castSucc ≠ k := by
        intro i h
        have := congrArg eInv h
        rw [hL, hL] at this
        exact Fin.castSucc_ne_last i this
      have heInv_lt : ∀ j : Fin n, (eInv (hpw_skip k j)).val < n := by
        intro j
        have hne : eInv (hpw_skip k j) ≠ Fin.last n := by
          intro h
          have := congrArg e h
          rw [hR] at this
          exact hpw_skip_ne k j this
        have hlt := (eInv (hpw_skip k j)).isLt
        have hval : (eInv (hpw_skip k j)).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let e' : Fin n → Fin n := fun i => hpw_unskip k (e i.castSucc) (he_ne i)
      let eInv' : Fin n → Fin n := fun j => ⟨(eInv (hpw_skip k j)).val, heInv_lt j⟩
      have hL' : ∀ i : Fin n, eInv' (e' i) = i := by
        intro i; apply Fin.ext
        change (eInv (hpw_skip k (hpw_unskip k (e i.castSucc) (he_ne i)))).val = i.val
        rw [hpw_skip_unskip, hL]; rfl
      have hR' : ∀ j : Fin n, e' (eInv' j) = j := by
        intro j
        have hcast : (eInv' j).castSucc = eInv (hpw_skip k j) := Fin.ext rfl
        show hpw_unskip k (e (eInv' j).castSucc) (he_ne (eInv' j)) = j
        have heq : e (eInv' j).castSucc = hpw_skip k j := by rw [hcast, hR]
        have hsub : ∀ (x y : Fin (n + 1)) (hx : x ≠ k) (hy : y ≠ k), x = y →
            hpw_unskip k x hx = hpw_unskip k y hy := by
          intro x y _ _ hxy; subst hxy; rfl
        rw [hsub _ _ _ (hpw_skip_ne k j) heq, hpw_unskip_skip]
      have hcomp : ∀ i : Fin n, f (e i.castSucc) = f (hpw_skip k (e' i)) := by
        intro i; rw [hpw_skip_unskip]
      rw [hpw_finNatSum_skip f k]
      simp only [hpw_finNatSum]
      rw [hpw_finNatSum_congr hcomp,
          hpw_finNatSum_bijection e' eInv' hL' hR' (fun j => f (hpw_skip k j)),
          Nat.add_comm]

theorem hpw_finXor_bijection :
    ∀ {n : Nat} (e eInv : Fin n → Fin n),
      (∀ i, eInv (e i) = i) → (∀ j, e (eInv j) = j) → ∀ (f : Fin n → Bool),
      hpw_finXor (fun i => f (e i)) = hpw_finXor f
  | 0, _, _, _, _, _ => rfl
  | n + 1, e, eInv, hL, hR, f => by
      let k := e (Fin.last n)
      have he_ne : ∀ i : Fin n, e i.castSucc ≠ k := by
        intro i h
        have := congrArg eInv h
        rw [hL, hL] at this
        exact Fin.castSucc_ne_last i this
      have heInv_lt : ∀ j : Fin n, (eInv (hpw_skip k j)).val < n := by
        intro j
        have hne : eInv (hpw_skip k j) ≠ Fin.last n := by
          intro h
          have := congrArg e h
          rw [hR] at this
          exact hpw_skip_ne k j this
        have hlt := (eInv (hpw_skip k j)).isLt
        have hval : (eInv (hpw_skip k j)).val ≠ n := fun hv => hne (Fin.ext hv)
        omega
      let e' : Fin n → Fin n := fun i => hpw_unskip k (e i.castSucc) (he_ne i)
      let eInv' : Fin n → Fin n := fun j => ⟨(eInv (hpw_skip k j)).val, heInv_lt j⟩
      have hL' : ∀ i : Fin n, eInv' (e' i) = i := by
        intro i; apply Fin.ext
        change (eInv (hpw_skip k (hpw_unskip k (e i.castSucc) (he_ne i)))).val = i.val
        rw [hpw_skip_unskip, hL]; rfl
      have hR' : ∀ j : Fin n, e' (eInv' j) = j := by
        intro j
        have hcast : (eInv' j).castSucc = eInv (hpw_skip k j) := Fin.ext rfl
        show hpw_unskip k (e (eInv' j).castSucc) (he_ne (eInv' j)) = j
        have heq : e (eInv' j).castSucc = hpw_skip k j := by rw [hcast, hR]
        have hsub : ∀ (x y : Fin (n + 1)) (hx : x ≠ k) (hy : y ≠ k), x = y →
            hpw_unskip k x hx = hpw_unskip k y hy := by
          intro x y _ _ hxy; subst hxy; rfl
        rw [hsub _ _ _ (hpw_skip_ne k j) heq, hpw_unskip_skip]
      have hcomp : ∀ i : Fin n, f (e i.castSucc) = f (hpw_skip k (e' i)) := by
        intro i; rw [hpw_skip_unskip]
      rw [hpw_finXor_skip f k]
      simp only [hpw_finXor]
      rw [hpw_finXor_congr hcomp,
          hpw_finXor_bijection e' eInv' hL' hR' (fun j => f (hpw_skip k j)),
          Bool.xor_comm]

/-! #### Structural Sums over the `d`-Torus `(Fin ℓ)^d` and Direction Masks `(Fin d → Bool)` -/

/-- Structural `Nat` sum over all coordinate tuples `x : Fin d → Fin ℓ`. -/
def hpw_torusNatSum (ℓ : Nat) : {d : Nat} → ((Fin d → Fin ℓ) → Nat) → Nat
  | 0, f => f Fin.elim0
  | d + 1, f => hpw_finNatSum (fun a : Fin ℓ =>
      hpw_torusNatSum ℓ (fun rest : Fin d → Fin ℓ => f (hpw_cons a rest)))

/-- Structural `F_2` XOR sum over all coordinate tuples `x : Fin d → Fin ℓ`. -/
def hpw_torusXor (ℓ : Nat) : {d : Nat} → ((Fin d → Fin ℓ) → Bool) → Bool
  | 0, f => f Fin.elim0
  | d + 1, f => hpw_finXor (fun a : Fin ℓ =>
      hpw_torusXor ℓ (fun rest : Fin d → Fin ℓ => f (hpw_cons a rest)))

/-- Structural `Nat` sum over all direction masks `m : Fin d → Bool`. -/
def hpw_maskNatSum : {d : Nat} → ((Fin d → Bool) → Nat) → Nat
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      hpw_maskNatSum (fun rest => f (hpw_cons false rest)) +
      hpw_maskNatSum (fun rest => f (hpw_cons true rest))

/-- Structural `F_2` XOR sum over all direction masks `m : Fin d → Bool`. -/
def hpw_maskXor : {d : Nat} → ((Fin d → Bool) → Bool) → Bool
  | 0, f => f Fin.elim0
  | _ + 1, f =>
      xor (hpw_maskXor (fun rest => f (hpw_cons false rest)))
          (hpw_maskXor (fun rest => f (hpw_cons true rest)))

/-- Coordinate shift `+1 mod ℓ` along axis `i`. -/
def hpw_shiftPlus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) : Fin d → Fin ℓ :=
  hpw_update x i (hpw_incFin (x i))

/-- Coordinate shift `-1 mod ℓ` along axis `i`. -/
def hpw_shiftMinus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) : Fin d → Fin ℓ :=
  hpw_update x i (hpw_decFin (x i))

/-- Reversal of every coordinate `x_i ↦ (ℓ - 1) - x_i` on the torus. -/
def hpw_revVec {d ℓ : Nat} (x : Fin d → Fin ℓ) : Fin d → Fin ℓ :=
  fun i => hpw_revFin (x i)

/-- Bitwise complement of a direction mask. -/
def hpw_notMask {d : Nat} (m : Fin d → Bool) : Fin d → Bool :=
  fun i => !m i

/-- Single-bit flip of a direction mask at axis `i`. -/
def hpw_flipMask {d : Nat} (m : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  hpw_update m i (!m i)

theorem hpw_shiftPlus_shiftMinus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) :
    hpw_shiftPlus (hpw_shiftMinus x i) i = x := by
  unfold hpw_shiftPlus hpw_shiftMinus
  rw [hpw_update_same, hpw_incFin_decFin, hpw_update_overwrite, hpw_update_self]

theorem hpw_shiftMinus_shiftPlus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) :
    hpw_shiftMinus (hpw_shiftPlus x i) i = x := by
  unfold hpw_shiftPlus hpw_shiftMinus
  rw [hpw_update_same, hpw_decFin_incFin, hpw_update_overwrite, hpw_update_self]

theorem hpw_shiftMinus_comm {d ℓ : Nat} (x : Fin d → Fin ℓ) {i j : Fin d} (hij : i ≠ j) :
    hpw_shiftMinus (hpw_shiftMinus x i) j = hpw_shiftMinus (hpw_shiftMinus x j) i := by
  unfold hpw_shiftMinus
  rw [hpw_update_other x hij.symm, hpw_update_other x hij, hpw_update_comm x hij]

theorem hpw_shiftPlus_comm {d ℓ : Nat} (x : Fin d → Fin ℓ) {i j : Fin d} (hij : i ≠ j) :
    hpw_shiftPlus (hpw_shiftPlus x i) j = hpw_shiftPlus (hpw_shiftPlus x j) i := by
  unfold hpw_shiftPlus
  rw [hpw_update_other x hij.symm, hpw_update_other x hij, hpw_update_comm x hij]

theorem hpw_revVec_revVec {d ℓ : Nat} (x : Fin d → Fin ℓ) :
    hpw_revVec (hpw_revVec x) = x := by
  funext i; exact hpw_revFin_revFin (x i)

theorem hpw_revVec_shiftPlus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) :
    hpw_revVec (hpw_shiftPlus x i) = hpw_shiftMinus (hpw_revVec x) i := by
  funext j
  unfold hpw_revVec hpw_shiftPlus hpw_shiftMinus hpw_update
  by_cases h : j = i
  · subst h; simp [hpw_revFin_incFin]
  · simp [h]

theorem hpw_revVec_shiftMinus {d ℓ : Nat} (x : Fin d → Fin ℓ) (i : Fin d) :
    hpw_revVec (hpw_shiftMinus x i) = hpw_shiftPlus (hpw_revVec x) i := by
  funext j
  unfold hpw_revVec hpw_shiftPlus hpw_shiftMinus hpw_update
  by_cases h : j = i
  · subst h; simp [hpw_revFin_decFin]
  · simp [h]

theorem hpw_notMask_notMask {d : Nat} (m : Fin d → Bool) :
    hpw_notMask (hpw_notMask m) = m := by
  funext i; simp [hpw_notMask]

theorem hpw_notMask_update {d : Nat} (m : Fin d → Bool) (i : Fin d) (b : Bool) :
    hpw_notMask (hpw_update m i b) = hpw_update (hpw_notMask m) i (!b) := by
  funext j
  unfold hpw_notMask hpw_update
  by_cases h : j = i <;> simp [h]

theorem hpw_shiftPlus_cons_zero {d ℓ : Nat} (a : Fin ℓ) (rest : Fin d → Fin ℓ) :
    hpw_shiftPlus (hpw_cons a rest) ⟨0, Nat.zero_lt_succ d⟩ = hpw_cons (hpw_incFin a) rest := by
  unfold hpw_shiftPlus
  rw [hpw_cons_zero, hpw_update_cons_zero]

theorem hpw_shiftPlus_cons_succ {d ℓ : Nat} (a : Fin ℓ) (rest : Fin d → Fin ℓ) (i : Fin d) :
    hpw_shiftPlus (hpw_cons a rest) i.succ = hpw_cons a (hpw_shiftPlus rest i) := by
  unfold hpw_shiftPlus
  rw [hpw_cons_succ, hpw_update_cons_succ]

theorem hpw_revVec_cons {d ℓ : Nat} (a : Fin ℓ) (rest : Fin d → Fin ℓ) :
    hpw_revVec (hpw_cons a rest) = hpw_cons (hpw_revFin a) (hpw_revVec rest) := by
  funext ⟨k, hk⟩
  cases k <;> rfl

theorem hpw_notMask_cons {d : Nat} (b : Bool) (rest : Fin d → Bool) :
    hpw_notMask (hpw_cons b rest) = hpw_cons (!b) (hpw_notMask rest) := by
  funext ⟨k, hk⟩
  cases k <;> rfl

/-! #### Torus and Mask Sum Algebra -/

theorem hpw_torusNatSum_congr {d ℓ : Nat} {f g : (Fin d → Fin ℓ) → Nat} (h : ∀ x, f x = g x) :
    hpw_torusNatSum ℓ f = hpw_torusNatSum ℓ g := by
  have : f = g := funext h; rw [this]

theorem hpw_torusNatSum_zero {d ℓ : Nat} :
    hpw_torusNatSum ℓ (fun _ : Fin d → Fin ℓ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [hpw_torusNatSum, ih, hpw_finNatSum_zero]

theorem hpw_torusNatSum_add {d ℓ : Nat} (f g : (Fin d → Fin ℓ) → Nat) :
    hpw_torusNatSum ℓ (fun x => f x + g x) = hpw_torusNatSum ℓ f + hpw_torusNatSum ℓ g := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_torusNatSum]
      rw [hpw_finNatSum_congr (fun a => ih (fun r => f (hpw_cons a r)) (fun r => g (hpw_cons a r))),
          hpw_finNatSum_add]

theorem hpw_torusNatSum_mul_left {d ℓ : Nat} (c : Nat) (f : (Fin d → Fin ℓ) → Nat) :
    hpw_torusNatSum ℓ (fun x => c * f x) = c * hpw_torusNatSum ℓ f := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_torusNatSum]
      rw [hpw_finNatSum_congr (fun a => ih (fun r => f (hpw_cons a r))), hpw_finNatSum_mul_left]

/-- Exact separable-product evaluation on the `d`-torus `(Fin ℓ)^d`:
    `∑_{x ∈ (Fin ℓ)^d} ∏_i g_i(x_i) = ∏_i ∑_{a ∈ Fin ℓ} g_i(a)`. -/
theorem hpw_torusNatSum_prod (ℓ : Nat) :
    ∀ {d : Nat} (g : Fin d → Fin ℓ → Nat),
      hpw_torusNatSum ℓ (fun x => hpw_finNatProd (fun i => g i (x i))) =
      hpw_finNatProd (fun i => hpw_finNatSum (fun a => g i a))
  | 0, _ => rfl
  | d + 1, g => by
      simp only [hpw_torusNatSum]
      rw [hpw_finNatProd_succ_zero]
      have hstep : ∀ a : Fin ℓ,
          hpw_torusNatSum ℓ (fun rest : Fin d → Fin ℓ =>
            hpw_finNatProd (fun i : Fin (d + 1) => g i (hpw_cons a rest i))) =
          g ⟨0, Nat.zero_lt_succ d⟩ a *
            hpw_finNatProd (fun i : Fin d => hpw_finNatSum (fun b => g i.succ b)) := by
        intro a
        have hrew : ∀ rest : Fin d → Fin ℓ,
            hpw_finNatProd (fun i : Fin (d + 1) => g i (hpw_cons a rest i)) =
            g ⟨0, Nat.zero_lt_succ d⟩ a * hpw_finNatProd (fun i : Fin d => g i.succ (rest i)) :=
          fun rest => hpw_finNatProd_succ_zero (fun i => g i (hpw_cons a rest i))
        rw [hpw_torusNatSum_congr hrew,
            hpw_torusNatSum_mul_left,
            hpw_torusNatSum_prod ℓ (fun i => g i.succ)]
      rw [hpw_finNatSum_congr hstep, hpw_finNatSum_mul_right]

theorem hpw_torusNatSum_single {d ℓ : Nat} (x₀ : Fin d → Fin ℓ) (c : Nat) :
    hpw_torusNatSum ℓ (fun x => if hpw_finFunBeq x x₀ then c else 0) = c := by
  induction d with
  | zero =>
      simp only [hpw_torusNatSum]
      have heq : (Fin.elim0 : Fin 0 → Fin ℓ) = x₀ := funext (fun i => Fin.elim0 i)
      have hbeq : hpw_finFunBeq Fin.elim0 x₀ = true := (hpw_finFunBeq_eq_true_iff _ _).mpr heq
      simp [hbeq]
  | succ d ih =>
      simp only [hpw_torusNatSum]
      let a₀ := x₀ ⟨0, Nat.zero_lt_succ d⟩
      let r₀ := hpw_tail x₀
      have hstep : ∀ a : Fin ℓ,
          hpw_torusNatSum ℓ (fun rest : Fin d → Fin ℓ =>
            if hpw_finFunBeq (hpw_cons a rest) x₀ then c else 0) =
          if a = a₀ then c else 0 := by
        intro a
        by_cases ha : a = a₀
        · have hcongr : ∀ rest : Fin d → Fin ℓ,
              hpw_finFunBeq (hpw_cons a rest) x₀ = hpw_finFunBeq rest r₀ := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons a rest) x₀ <;>
            cases h2 : hpw_finFunBeq rest r₀
            · rfl
            · have hr := (hpw_finFunBeq_eq_true_iff _ _).mp h2
              have hall : hpw_cons a rest = x₀ := by
                rw [ha, hr]; exact hpw_cons_eta x₀
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hall
              rw [this] at h1; cases h1
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have hr : rest = r₀ := by
                funext i; exact congrFun hall i.succ
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hr
              rw [this] at h2; cases h2
            · rfl
          rw [hpw_torusNatSum_congr (fun rest => by rw [hcongr rest]), ih r₀]
          simp [ha]
        · have hzero : ∀ rest : Fin d → Fin ℓ,
              hpw_finFunBeq (hpw_cons a rest) x₀ = false := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons a rest) x₀
            · rfl
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have h0 := congrFun hall ⟨0, Nat.zero_lt_succ d⟩
              exact absurd h0 ha
          rw [hpw_torusNatSum_congr (g := fun _ => 0) (fun rest => by simp [hzero rest]), hpw_torusNatSum_zero]
          simp [ha]
      rw [hpw_finNatSum_congr hstep, hpw_finNatSum_single]

theorem hpw_torusNatSum_revVec {d ℓ : Nat} (f : (Fin d → Fin ℓ) → Nat) :
    hpw_torusNatSum ℓ (fun x => f (hpw_revVec x)) = hpw_torusNatSum ℓ f := by
  induction d with
  | zero =>
      simp only [hpw_torusNatSum]
      have h : hpw_revVec (Fin.elim0 : Fin 0 → Fin ℓ) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [h]
  | succ d ih =>
      simp only [hpw_torusNatSum]
      rw [hpw_finNatSum_congr (fun a => by
            rw [hpw_torusNatSum_congr (fun rest => congrArg f (hpw_revVec_cons a rest)),
                ih (fun rest => f (hpw_cons (hpw_revFin a) rest))])]
      exact hpw_finNatSum_bijection hpw_revFin hpw_revFin hpw_revFin_revFin hpw_revFin_revFin
        (fun a => hpw_torusNatSum ℓ (fun rest => f (hpw_cons a rest)))

theorem hpw_torusNatSum_eq_zero_iff {d ℓ : Nat} (f : (Fin d → Fin ℓ) → Nat) :
    hpw_torusNatSum ℓ f = 0 ↔ ∀ x, f x = 0 := by
  induction d with
  | zero =>
      simp only [hpw_torusNatSum]
      constructor
      · intro h x
        have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
        rw [hx]; exact h
      · intro h; exact h Fin.elim0
  | succ d ih =>
      simp only [hpw_torusNatSum, hpw_finNatSum_eq_zero_iff, ih]
      constructor
      · intro h x
        rw [← hpw_cons_eta x]
        exact h (x ⟨0, Nat.zero_lt_succ d⟩) (hpw_tail x)
      · intro h a rest; exact h (hpw_cons a rest)

theorem hpw_torusNatSum_le_of_le {d ℓ : Nat} {f g : (Fin d → Fin ℓ) → Nat} (h : ∀ x, f x ≤ g x) :
    hpw_torusNatSum ℓ f ≤ hpw_torusNatSum ℓ g := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
      simp only [hpw_torusNatSum]
      exact hpw_finNatSum_le_of_le (fun a => ih (fun rest => h (hpw_cons a rest)))

theorem hpw_torusXor_congr {d ℓ : Nat} {f g : (Fin d → Fin ℓ) → Bool} (h : ∀ x, f x = g x) :
    hpw_torusXor ℓ f = hpw_torusXor ℓ g := by
  have : f = g := funext h; rw [this]

theorem hpw_torusXor_false {d ℓ : Nat} :
    hpw_torusXor ℓ (fun _ : Fin d → Fin ℓ => false) = false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [hpw_torusXor, ih, hpw_finXor_false]

theorem hpw_torusXor_xor {d ℓ : Nat} (f g : (Fin d → Fin ℓ) → Bool) :
    hpw_torusXor ℓ (fun x => xor (f x) (g x)) = xor (hpw_torusXor ℓ f) (hpw_torusXor ℓ g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_torusXor]
      rw [hpw_finXor_congr (fun a => ih (fun r => f (hpw_cons a r)) (fun r => g (hpw_cons a r))),
          hpw_finXor_xor]

theorem hpw_torusXor_swap_fin {d ℓ n : Nat} (f : (Fin d → Fin ℓ) → Fin n → Bool) :
    hpw_torusXor ℓ (fun x => hpw_finXor (fun i => f x i)) =
    hpw_finXor (fun i => hpw_torusXor ℓ (fun x => f x i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_torusXor]
      rw [hpw_finXor_congr (fun a => ih (fun r i => f (hpw_cons a r) i)), hpw_finXor_swap]

theorem hpw_torusXor_shiftPlus {d ℓ : Nat} (i : Fin d) (f : (Fin d → Fin ℓ) → Bool) :
    hpw_torusXor ℓ (fun x => f (hpw_shiftPlus x i)) = hpw_torusXor ℓ f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
      cases i using Fin.cases with
      | zero =>
          simp only [hpw_torusXor]
          have h0 : (0 : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
          rw [hpw_finXor_congr (fun a =>
                hpw_torusXor_congr (fun rest => by rw [h0, hpw_shiftPlus_cons_zero a rest]))]
          exact hpw_finXor_bijection hpw_incFin hpw_decFin hpw_decFin_incFin hpw_incFin_decFin
            (fun a => hpw_torusXor ℓ (fun rest => f (hpw_cons a rest)))
      | succ i' =>
          simp only [hpw_torusXor]
          exact hpw_finXor_congr (fun a => by
            rw [hpw_torusXor_congr (fun rest => congrArg f (hpw_shiftPlus_cons_succ a rest i'))]
            exact ih i' (fun rest => f (hpw_cons a rest)))

theorem hpw_torusXor_revVec {d ℓ : Nat} (f : (Fin d → Fin ℓ) → Bool) :
    hpw_torusXor ℓ (fun x => f (hpw_revVec x)) = hpw_torusXor ℓ f := by
  induction d with
  | zero =>
      simp only [hpw_torusXor]
      have h : hpw_revVec (Fin.elim0 : Fin 0 → Fin ℓ) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [h]
  | succ d ih =>
      simp only [hpw_torusXor]
      rw [hpw_finXor_congr (fun a => by
            rw [hpw_torusXor_congr (fun rest => congrArg f (hpw_revVec_cons a rest)),
                ih (fun rest => f (hpw_cons (hpw_revFin a) rest))])]
      exact hpw_finXor_bijection hpw_revFin hpw_revFin hpw_revFin_revFin hpw_revFin_revFin
        (fun a => hpw_torusXor ℓ (fun rest => f (hpw_cons a rest)))

theorem hpw_torusXor_single {d ℓ : Nat} (x₀ : Fin d → Fin ℓ) (b : Bool) :
    hpw_torusXor ℓ (fun x => if hpw_finFunBeq x x₀ then b else false) = b := by
  induction d with
  | zero =>
      simp only [hpw_torusXor]
      have heq : (Fin.elim0 : Fin 0 → Fin ℓ) = x₀ := funext (fun i => Fin.elim0 i)
      have hbeq : hpw_finFunBeq Fin.elim0 x₀ = true := (hpw_finFunBeq_eq_true_iff _ _).mpr heq
      simp [hbeq]
  | succ d ih =>
      simp only [hpw_torusXor]
      let a₀ := x₀ ⟨0, Nat.zero_lt_succ d⟩
      let r₀ := hpw_tail x₀
      have hstep : ∀ a : Fin ℓ,
          hpw_torusXor ℓ (fun rest : Fin d → Fin ℓ =>
            if hpw_finFunBeq (hpw_cons a rest) x₀ then b else false) =
          if a = a₀ then b else false := by
        intro a
        by_cases ha : a = a₀
        · have hcongr : ∀ rest : Fin d → Fin ℓ,
              hpw_finFunBeq (hpw_cons a rest) x₀ = hpw_finFunBeq rest r₀ := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons a rest) x₀ <;>
            cases h2 : hpw_finFunBeq rest r₀
            · rfl
            · have hr := (hpw_finFunBeq_eq_true_iff _ _).mp h2
              have hall : hpw_cons a rest = x₀ := by rw [ha, hr]; exact hpw_cons_eta x₀
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hall
              rw [this] at h1; cases h1
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have hr : rest = r₀ := by funext i; exact congrFun hall i.succ
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hr
              rw [this] at h2; cases h2
            · rfl
          rw [hpw_torusXor_congr (fun rest => by rw [hcongr rest]), ih r₀]
          simp [ha]
        · have hzero : ∀ rest : Fin d → Fin ℓ,
              hpw_finFunBeq (hpw_cons a rest) x₀ = false := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons a rest) x₀
            · rfl
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have h0 := congrFun hall ⟨0, Nat.zero_lt_succ d⟩
              exact absurd h0 ha
          rw [hpw_torusXor_congr (g := fun _ => false) (fun rest => by simp [hzero rest]), hpw_torusXor_false]
          simp [ha]
      rw [hpw_finXor_congr hstep, hpw_finXor_single]

theorem hpw_maskNatSum_congr {d : Nat} {f g : (Fin d → Bool) → Nat} (h : ∀ m, f m = g m) :
    hpw_maskNatSum f = hpw_maskNatSum g := by
  have : f = g := funext h; rw [this]

theorem hpw_maskNatSum_zero {d : Nat} : hpw_maskNatSum (fun _ : Fin d → Bool => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [hpw_maskNatSum, ih]

theorem hpw_maskNatSum_add {d : Nat} (f g : (Fin d → Bool) → Nat) :
    hpw_maskNatSum (fun m => f m + g m) = hpw_maskNatSum f + hpw_maskNatSum g := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_maskNatSum]
      rw [ih (fun r => f (hpw_cons false r)) (fun r => g (hpw_cons false r)),
          ih (fun r => f (hpw_cons true r)) (fun r => g (hpw_cons true r))]
      omega

theorem hpw_maskNatSum_single {d : Nat} (m₀ : Fin d → Bool) (c : Nat) :
    hpw_maskNatSum (fun m => if hpw_finFunBeq m m₀ then c else 0) = c := by
  induction d with
  | zero =>
      simp only [hpw_maskNatSum]
      have heq : (Fin.elim0 : Fin 0 → Bool) = m₀ := funext (fun i => Fin.elim0 i)
      have hbeq : hpw_finFunBeq Fin.elim0 m₀ = true := (hpw_finFunBeq_eq_true_iff _ _).mpr heq
      simp [hbeq]
  | succ d ih =>
      simp only [hpw_maskNatSum]
      let b₀ := m₀ ⟨0, Nat.zero_lt_succ d⟩
      let r₀ := hpw_tail m₀
      have hbranch : ∀ b : Bool,
          hpw_maskNatSum (fun rest : Fin d → Bool =>
            if hpw_finFunBeq (hpw_cons b rest) m₀ then c else 0) =
          if b = b₀ then c else 0 := by
        intro b
        by_cases hb : b = b₀
        · have hcongr : ∀ rest : Fin d → Bool,
              hpw_finFunBeq (hpw_cons b rest) m₀ = hpw_finFunBeq rest r₀ := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons b rest) m₀ <;>
            cases h2 : hpw_finFunBeq rest r₀
            · rfl
            · have hr := (hpw_finFunBeq_eq_true_iff _ _).mp h2
              have hall : hpw_cons b rest = m₀ := by rw [hb, hr]; exact hpw_cons_eta m₀
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hall
              rw [this] at h1; cases h1
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have hr : rest = r₀ := by funext i; exact congrFun hall i.succ
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hr
              rw [this] at h2; cases h2
            · rfl
          rw [hpw_maskNatSum_congr (fun rest => by rw [hcongr rest]), ih r₀]
          simp [hb]
        · have hzero : ∀ rest : Fin d → Bool,
              hpw_finFunBeq (hpw_cons b rest) m₀ = false := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons b rest) m₀
            · rfl
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have h0 := congrFun hall ⟨0, Nat.zero_lt_succ d⟩
              exact absurd h0 hb
          rw [hpw_maskNatSum_congr (g := fun _ => 0) (fun rest => by simp [hzero rest]), hpw_maskNatSum_zero]
          simp [hb]
      rw [hbranch false, hbranch true]
      cases b₀ <;> simp

theorem hpw_maskNatSum_notMask {d : Nat} (f : (Fin d → Bool) → Nat) :
    hpw_maskNatSum (fun m => f (hpw_notMask m)) = hpw_maskNatSum f := by
  induction d with
  | zero =>
      simp only [hpw_maskNatSum]
      have h : hpw_notMask (Fin.elim0 : Fin 0 → Bool) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [h]
  | succ d ih =>
      simp only [hpw_maskNatSum]
      rw [hpw_maskNatSum_congr (fun r => congrArg f (hpw_notMask_cons false r)),
          hpw_maskNatSum_congr (fun r => congrArg f (hpw_notMask_cons true r))]
      simp only [Bool.not_false, Bool.not_true]
      rw [ih (fun r => f (hpw_cons true r)),
          ih (fun r => f (hpw_cons false r)),
          Nat.add_comm]

theorem hpw_maskNatSum_eq_zero_iff {d : Nat} (f : (Fin d → Bool) → Nat) :
    hpw_maskNatSum f = 0 ↔ ∀ m, f m = 0 := by
  induction d with
  | zero =>
      simp only [hpw_maskNatSum]
      constructor
      · intro h m
        have hm : m = Fin.elim0 := funext (fun i => Fin.elim0 i)
        rw [hm]; exact h
      · intro h; exact h Fin.elim0
  | succ d ih =>
      simp only [hpw_maskNatSum, Nat.add_eq_zero_iff, ih]
      constructor
      · rintro ⟨hF, hT⟩ m
        rw [← hpw_cons_eta m]
        cases m ⟨0, Nat.zero_lt_succ d⟩
        · exact hF (hpw_tail m)
        · exact hT (hpw_tail m)
      · intro h
        exact ⟨fun r => h (hpw_cons false r), fun r => h (hpw_cons true r)⟩

theorem hpw_maskNatSum_le_of_le {d : Nat} {f g : (Fin d → Bool) → Nat} (h : ∀ m, f m ≤ g m) :
    hpw_maskNatSum f ≤ hpw_maskNatSum g := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
      simp only [hpw_maskNatSum]
      exact Nat.add_le_add (ih (fun r => h (hpw_cons false r))) (ih (fun r => h (hpw_cons true r)))

theorem hpw_maskXor_congr {d : Nat} {f g : (Fin d → Bool) → Bool} (h : ∀ m, f m = g m) :
    hpw_maskXor f = hpw_maskXor g := by
  have : f = g := funext h; rw [this]

theorem hpw_maskXor_false {d : Nat} : hpw_maskXor (fun _ : Fin d → Bool => false) = false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [hpw_maskXor, ih]

theorem hpw_maskXor_xor {d : Nat} (f g : (Fin d → Bool) → Bool) :
    hpw_maskXor (fun m => xor (f m) (g m)) = xor (hpw_maskXor f) (hpw_maskXor g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_maskXor]
      rw [ih (fun r => f (hpw_cons false r)) (fun r => g (hpw_cons false r)),
          ih (fun r => f (hpw_cons true r)) (fun r => g (hpw_cons true r))]
      cases hpw_maskXor (fun r => f (hpw_cons false r)) <;>
      cases hpw_maskXor (fun r => g (hpw_cons false r)) <;>
      cases hpw_maskXor (fun r => f (hpw_cons true r)) <;>
      cases hpw_maskXor (fun r => g (hpw_cons true r)) <;> rfl

theorem hpw_maskXor_swap_fin {d n : Nat} (f : (Fin d → Bool) → Fin n → Bool) :
    hpw_maskXor (fun m => hpw_finXor (fun i => f m i)) =
    hpw_finXor (fun i => hpw_maskXor (fun m => f m i)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [hpw_maskXor]
      rw [ih (fun r i => f (hpw_cons false r) i),
          ih (fun r i => f (hpw_cons true r) i),
          ← hpw_finXor_xor]

theorem hpw_maskXor_flipMask {d : Nat} (i : Fin d) (f : (Fin d → Bool) → Bool) :
    hpw_maskXor (fun m => f (hpw_flipMask m i)) = hpw_maskXor f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
      cases i using Fin.cases with
      | zero =>
          simp only [hpw_maskXor]
          have hF : ∀ r : Fin d → Bool, hpw_flipMask (hpw_cons false r) 0 =
              hpw_cons true r := by
            intro r; unfold hpw_flipMask; exact hpw_update_cons_zero false r true
          have hT : ∀ r : Fin d → Bool, hpw_flipMask (hpw_cons true r) 0 =
              hpw_cons false r := by
            intro r; unfold hpw_flipMask; exact hpw_update_cons_zero true r false
          rw [hpw_maskXor_congr (fun r => congrArg f (hF r)),
              hpw_maskXor_congr (fun r => congrArg f (hT r)),
              Bool.xor_comm]
      | succ i' =>
          simp only [hpw_maskXor]
          have hStep : ∀ (b : Bool) (r : Fin d → Bool),
              hpw_flipMask (hpw_cons b r) i'.succ = hpw_cons b (hpw_flipMask r i') := by
            intro b r; unfold hpw_flipMask; rw [hpw_cons_succ]; exact hpw_update_cons_succ b r i' (!r i')
          rw [hpw_maskXor_congr (fun r => congrArg f (hStep false r)),
              hpw_maskXor_congr (fun r => congrArg f (hStep true r)),
              ih i' (fun r => f (hpw_cons false r)),
              ih i' (fun r => f (hpw_cons true r))]

theorem hpw_maskXor_notMask {d : Nat} (f : (Fin d → Bool) → Bool) :
    hpw_maskXor (fun m => f (hpw_notMask m)) = hpw_maskXor f := by
  induction d with
  | zero =>
      simp only [hpw_maskXor]
      have h : hpw_notMask (Fin.elim0 : Fin 0 → Bool) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [h]
  | succ d ih =>
      simp only [hpw_maskXor]
      rw [hpw_maskXor_congr (fun r => congrArg f (hpw_notMask_cons false r)),
          hpw_maskXor_congr (fun r => congrArg f (hpw_notMask_cons true r))]
      simp only [Bool.not_false, Bool.not_true]
      rw [ih (fun r => f (hpw_cons true r)),
          ih (fun r => f (hpw_cons false r)),
          Bool.xor_comm]

theorem hpw_maskXor_single {d : Nat} (m₀ : Fin d → Bool) (b : Bool) :
    hpw_maskXor (fun m => if hpw_finFunBeq m m₀ then b else false) = b := by
  induction d with
  | zero =>
      simp only [hpw_maskXor]
      have heq : (Fin.elim0 : Fin 0 → Bool) = m₀ := funext (fun i => Fin.elim0 i)
      have hbeq : hpw_finFunBeq Fin.elim0 m₀ = true := (hpw_finFunBeq_eq_true_iff _ _).mpr heq
      simp [hbeq]
  | succ d ih =>
      simp only [hpw_maskXor]
      let b₀ := m₀ ⟨0, Nat.zero_lt_succ d⟩
      let r₀ := hpw_tail m₀
      have hbranch : ∀ x : Bool,
          hpw_maskXor (fun rest : Fin d → Bool =>
            if hpw_finFunBeq (hpw_cons x rest) m₀ then b else false) =
          if x = b₀ then b else false := by
        intro x
        by_cases hx : x = b₀
        · have hcongr : ∀ rest : Fin d → Bool,
              hpw_finFunBeq (hpw_cons x rest) m₀ = hpw_finFunBeq rest r₀ := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons x rest) m₀ <;>
            cases h2 : hpw_finFunBeq rest r₀
            · rfl
            · have hr := (hpw_finFunBeq_eq_true_iff _ _).mp h2
              have hall : hpw_cons x rest = m₀ := by rw [hx, hr]; exact hpw_cons_eta m₀
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hall
              rw [this] at h1; cases h1
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have hr : rest = r₀ := by funext i; exact congrFun hall i.succ
              have := (hpw_finFunBeq_eq_true_iff _ _).mpr hr
              rw [this] at h2; cases h2
            · rfl
          rw [hpw_maskXor_congr (fun rest => by rw [hcongr rest]), ih r₀]
          simp [hx]
        · have hzero : ∀ rest : Fin d → Bool,
              hpw_finFunBeq (hpw_cons x rest) m₀ = false := by
            intro rest
            cases h1 : hpw_finFunBeq (hpw_cons x rest) m₀
            · rfl
            · have hall := (hpw_finFunBeq_eq_true_iff _ _).mp h1
              have h0 := congrFun hall ⟨0, Nat.zero_lt_succ d⟩
              exact absurd h0 hx
          rw [hpw_maskXor_congr (g := fun _ => false) (fun rest => by simp [hzero rest]), hpw_maskXor_false]
          simp [hx]
      rw [hbranch false, hbranch true]
      cases b₀ <;> simp

/-! ### Part 1: Arbitrary-Dimension Cubical Chain Complex, ∂^2 = 0, CSS Orthogonality, & Poincaré Duality -/

/-- A cubical cell on the `d`-dimensional torus `T_ℓ^d = (Fin ℓ)^d`, specified by its active
    direction mask (`mask : Fin d → Bool`) and base vertex (`base : Fin d → Fin ℓ`). -/
structure HpwCell (d ℓ : Nat) where
  mask : Fin d → Bool
  base : Fin d → Fin ℓ

/-- Computable boolean equality on `HpwCell d ℓ`. -/
def hpw_cellBeq {d ℓ : Nat} (c₁ c₂ : HpwCell d ℓ) : Bool :=
  hpw_finFunBeq c₁.mask c₂.mask && hpw_finFunBeq c₁.base c₂.base

theorem hpw_cellBeq_eq_true_iff {d ℓ : Nat} (c₁ c₂ : HpwCell d ℓ) :
    hpw_cellBeq c₁ c₂ = true ↔ c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [hpw_cellBeq, Bool.and_eq_true, hpw_finFunBeq_eq_true_iff, HpwCell.mk.injEq]

/-- Dimension `k` of a cubical cell (number of active `true` directions in `mask`). -/
def hpw_cellDim {d : Nat} (mask : Fin d → Bool) : Nat :=
  hpw_finNatSum (fun i => if mask i then 1 else 0)

/-- The all-false 0-cell mask. -/
def hpw_allFalse (d : Nat) : Fin d → Bool := fun _ => false

/-- The 1-cell unit mask along axis `i`. -/
def hpw_unitMask {d : Nat} (i : Fin d) : Fin d → Bool :=
  fun j => decide (j = i)

/-- The 2-cell plaquette mask in the plane spanned by axes `i` and `j`. -/
def hpw_pairMask {d : Nat} (i j : Fin d) : Fin d → Bool :=
  fun r => decide (r = i ∨ r = j)

/-- An `F_2` cubical chain on `T_ℓ^d = (Fin ℓ)^d`. -/
abbrev HpwChain (d ℓ : Nat) := HpwCell d ℓ → Bool

/-- Zero chain. -/
def hpw_zeroChain {d ℓ : Nat} : HpwChain d ℓ := fun _ => false

/-- Pointwise `F_2` addition (XOR) of two chains. -/
def hpw_chainAdd {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) : HpwChain d ℓ :=
  fun cell => xor (c₁ cell) (c₂ cell)

/-- Indicator (basis) chain `1_σ` supported on a single cell `σ`. -/
def hpw_deltaChain {d ℓ : Nat} (σ : HpwCell d ℓ) : HpwChain d ℓ :=
  fun cell => hpw_cellBeq cell σ

/-- A chain `c` is homogeneous of cell dimension `k` (`c ∈ C_k(T_ℓ^d)`). -/
def hpw_isKChain {d ℓ : Nat} (k : Nat) (c : HpwChain d ℓ) : Prop :=
  ∀ cell : HpwCell d ℓ, c cell = true → hpw_cellDim cell.mask = k

/-- Total `F_2` XOR sum over all cubical cells on `T_ℓ^d`. -/
def hpw_chainXor {d ℓ : Nat} (f : HpwCell d ℓ → Bool) : Bool :=
  hpw_maskXor (fun m => hpw_torusXor ℓ (fun x => f ⟨m, x⟩))

/-- Total `Nat` sum over all cubical cells on `T_ℓ^d`. -/
def hpw_chainNatSum {d ℓ : Nat} (f : HpwCell d ℓ → Nat) : Nat :=
  hpw_maskNatSum (fun m => hpw_torusNatSum ℓ (fun x => f ⟨m, x⟩))

/-- Exact Hamming weight (number of active cells) of a chain `c`. -/
def hpw_weight {d ℓ : Nat} (c : HpwChain d ℓ) : Nat :=
  hpw_chainNatSum (fun cell => if c cell then 1 else 0)

/-- Standard `F_2` inner product `⟨c₁, c₂⟩` on `C_*(T_ℓ^d)`. -/
def hpw_inner {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) : Bool :=
  hpw_chainXor (fun cell => c₁ cell && c₂ cell)

/-- Cubical boundary operator `∂ : C_k(T_ℓ^d) → C_{k-1}(T_ℓ^d)` over `F_2`.
    On basis cells, `∂(1_{(m, y)}) = ∑_{i : m i = true} (1_{(m \ {i}, y)} + 1_{(m \ {i}, y + e_i)})`. -/
def hpw_boundary {d ℓ : Nat} (c : HpwChain d ℓ) : HpwChain d ℓ :=
  fun cell =>
    hpw_finXor (fun i : Fin d =>
      if cell.mask i = false then
        xor (c ⟨hpw_update cell.mask i true, cell.base⟩)
            (c ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩)
      else false)

/-- Cubical coboundary operator `δ = ∂^T : C_k(T_ℓ^d) → C_{k+1}(T_ℓ^d)` over `F_2`.
    On basis cells, `δ(1_{(m, x)}) = ∑_{i : m i = false} (1_{(m ∪ {i}, x)} + 1_{(m ∪ {i}, x - e_i)})`. -/
def hpw_coboundary {d ℓ : Nat} (c : HpwChain d ℓ) : HpwChain d ℓ :=
  fun cell =>
    hpw_finXor (fun i : Fin d =>
      if cell.mask i = true then
        xor (c ⟨hpw_update cell.mask i false, cell.base⟩)
            (c ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩)
      else false)

/-- Cubical Poincaré–Hodge cell duality `★(m, x) = (¬m, revVec x)`. -/
def hpw_dualCell {d ℓ : Nat} (cell : HpwCell d ℓ) : HpwCell d ℓ :=
  ⟨hpw_notMask cell.mask, hpw_revVec cell.base⟩

/-- Induced Poincaré–Hodge duality isomorphism `★ : C_k(T_ℓ^d) → C_{d-k}(T_ℓ^d)`. -/
def hpw_dualChain {d ℓ : Nat} (c : HpwChain d ℓ) : HpwChain d ℓ :=
  fun cell => c (hpw_dualCell cell)

/-! #### Cell-Dimension & Mask Classification Lemmas -/

theorem hpw_cellDim_allFalse (d : Nat) : hpw_cellDim (hpw_allFalse d) = 0 := by
  unfold hpw_cellDim hpw_allFalse
  simp [hpw_finNatSum_zero]

theorem hpw_cellDim_unitMask {d : Nat} (i : Fin d) : hpw_cellDim (hpw_unitMask i) = 1 := by
  unfold hpw_cellDim hpw_unitMask
  rw [hpw_finNatSum_congr (g := fun j => if j = i then 1 else 0) (fun j => by by_cases h : j = i <;> simp [h])]
  exact hpw_finNatSum_single i 1

theorem hpw_cellDim_pairMask {d : Nat} {i j : Fin d} (hij : i ≠ j) :
    hpw_cellDim (hpw_pairMask i j) = 2 := by
  unfold hpw_cellDim hpw_pairMask
  have hsplit : ∀ r : Fin d,
      (if decide (r = i ∨ r = j) = true then 1 else 0) =
      (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri; simp [hij]
    · by_cases hrj : r = j
      · subst hrj; simp [hri]
      · simp [hri, hrj]
  rw [hpw_finNatSum_congr hsplit, hpw_finNatSum_add,
      hpw_finNatSum_single i 1, hpw_finNatSum_single j 1]

theorem hpw_cellDim_update_true {d : Nat} (m : Fin d → Bool) (i : Fin d) (h : m i = false) :
    hpw_cellDim (hpw_update m i true) = hpw_cellDim m + 1 := by
  unfold hpw_cellDim
  have hsplit : ∀ j : Fin d,
      (if hpw_update m i true j = true then 1 else 0) =
      (if m j = true then 1 else 0) + (if j = i then 1 else 0) := by
    intro j; unfold hpw_update
    by_cases hj : j = i
    · subst hj; simp [h]
    · simp [hj]
  rw [hpw_finNatSum_congr hsplit, hpw_finNatSum_add, hpw_finNatSum_single i 1]

theorem hpw_cellDim_update_false {d : Nat} (m : Fin d → Bool) (i : Fin d) (h : m i = true) :
    hpw_cellDim (hpw_update m i false) + 1 = hpw_cellDim m := by
  have h1 := hpw_cellDim_update_true (hpw_update m i false) i (by simp)
  rw [hpw_update_overwrite, ← h, hpw_update_self] at h1
  exact h1.symm

theorem hpw_cellDim_add_notMask {d : Nat} (m : Fin d → Bool) :
    hpw_cellDim m + hpw_cellDim (hpw_notMask m) = d := by
  unfold hpw_cellDim hpw_notMask
  rw [← hpw_finNatSum_add]
  rw [hpw_finNatSum_congr (g := fun _ => 1) (fun i => by cases m i <;> rfl), hpw_finNatSum_const, Nat.mul_one]

theorem hpw_cellDim_notMask {d : Nat} (m : Fin d → Bool) :
    hpw_cellDim (hpw_notMask m) = d - hpw_cellDim m := by
  have := hpw_cellDim_add_notMask m; omega

theorem hpw_cellDim_eq_zero_iff {d : Nat} (m : Fin d → Bool) :
    hpw_cellDim m = 0 ↔ m = hpw_allFalse d := by
  unfold hpw_cellDim hpw_allFalse
  rw [hpw_finNatSum_eq_zero_iff]
  constructor
  · intro h; funext i
    have hi := h i
    cases hm : m i
    · rfl
    · simp [hm] at hi
  · intro h i; rw [h]; rfl

theorem hpw_cellDim_eq_one_iff {d : Nat} (m : Fin d → Bool) :
    hpw_cellDim m = 1 ↔ ∃ i : Fin d, m = hpw_unitMask i := by
  constructor
  · intro h
    -- Constructively find the unique index `i` with `m i = true`
    have hex : ∀ {n : Nat} (g : Fin n → Bool),
        hpw_finNatSum (fun j => if g j then 1 else 0) = 1 → ∃ i : Fin n, g = hpw_unitMask i := by
      intro n
      induction n with
      | zero => intro g hg; simp [hpw_finNatSum] at hg
      | succ n ih =>
          intro g hg
          simp only [hpw_finNatSum] at hg
          cases hgl : g (Fin.last n)
          · simp only [hgl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hg
            obtain ⟨i, hi⟩ := ih (fun j => g j.castSucc) hg
            refine ⟨i.castSucc, ?_⟩
            funext ⟨k, hk⟩
            by_cases hkn : k = n
            · have hfl : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hkn
              rw [hfl]
              have hne : Fin.last n ≠ i.castSucc := fun heq => Fin.castSucc_ne_last i heq.symm
              simp [hpw_unitMask, hne, hgl]
            · let j : Fin n := ⟨k, by omega⟩
              have hj := congrFun hi j
              have hiff : (j.castSucc = i.castSucc) ↔ (j = i) := by
                constructor
                · intro h'; exact Fin.ext (by simpa using congrArg Fin.val h')
                · intro h'; subst h'; rfl
              show g j.castSucc = decide (j.castSucc = i.castSucc)
              rw [hj]; unfold hpw_unitMask
              by_cases hji : j = i <;> simp [hji, hiff]
          · simp only [hgl, ↓reduceIte] at hg
            have h0 : hpw_finNatSum (fun j : Fin n => if g j.castSucc then 1 else 0) = 0 := by omega
            have hall0 := (hpw_finNatSum_eq_zero_iff _).mp h0
            refine ⟨Fin.last n, ?_⟩
            funext ⟨k, hk⟩
            by_cases hkn : k = n
            · have hfl : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hkn
              rw [hfl]; simp [hpw_unitMask, hgl]
            · let j : Fin n := ⟨k, by omega⟩
              have hj := hall0 j
              have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
              have hgf : g j.castSucc = false := by
                cases hgv : g j.castSucc
                · rfl
                · simp [hgv] at hj
              show g j.castSucc = decide (j.castSucc = Fin.last n)
              simp [hgf, hne]
    exact hex m h
  · rintro ⟨i, rfl⟩
    exact hpw_cellDim_unitMask i

theorem hpw_unitMask_inj {d : Nat} {i j : Fin d} (h : hpw_unitMask i = hpw_unitMask j) : i = j := by
  have hi := congrFun h i
  simp [hpw_unitMask] at hi
  exact hi

theorem hpw_maskNatSum_unit_supported {d : Nat} (f : (Fin d → Bool) → Nat)
    (hsupp : ∀ m, hpw_cellDim m ≠ 1 → f m = 0) :
    hpw_maskNatSum f = hpw_finNatSum (fun i : Fin d => f (hpw_unitMask i)) := by
  induction d with
  | zero =>
      simp only [hpw_maskNatSum, hpw_finNatSum]
      exact hsupp Fin.elim0 (by simp [hpw_cellDim, hpw_finNatSum])
  | succ d ih =>
      simp only [hpw_maskNatSum]
      rw [hpw_finNatSum_succ_zero]
      have hdim_cons : ∀ (b : Bool) (r : Fin d → Bool),
          hpw_cellDim (hpw_cons b r) = (if b then 1 else 0) + hpw_cellDim r := by
        intro b r
        unfold hpw_cellDim
        rw [hpw_finNatSum_succ_zero]
        rfl
      have hF : hpw_maskNatSum (fun r => f (hpw_cons false r)) =
          hpw_finNatSum (fun i : Fin d => f (hpw_unitMask i.succ)) := by
        have hsub : hpw_maskNatSum (fun r => f (hpw_cons false r)) =
            hpw_finNatSum (fun i : Fin d => f (hpw_cons false (hpw_unitMask i))) :=
          ih (fun r => f (hpw_cons false r)) (fun r hr => hsupp (hpw_cons false r) (by
            rw [hdim_cons]; simp [hr]))
        rw [hsub]
        apply hpw_finNatSum_congr
        intro i; congr 1
        funext ⟨k, hk⟩
        cases k with
        | zero =>
            have hne : (⟨0, hk⟩ : Fin (d + 1)) ≠ i.succ := by
              intro h; have hv : 0 = i.val + 1 := congrArg Fin.val h; omega
            show false = decide ((⟨0, hk⟩ : Fin (d + 1)) = i.succ)
            rw [decide_eq_false hne]
        | succ k =>
            simp only [hpw_cons, hpw_unitMask]
            have hiff : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin d) = i ↔
                (⟨k + 1, hk⟩ : Fin (d + 1)) = i.succ := by
              constructor
              · intro h; have hv : k = i.val := congrArg Fin.val h; exact Fin.ext (by simp only [Fin.val_succ]; omega)
              · intro h; have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; exact Fin.ext (by show k = i.val; omega)
            by_cases h : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin d) = i
            · rw [decide_eq_true h, decide_eq_true (hiff.mp h)]
            · rw [decide_eq_false h, decide_eq_false (fun heq => h (hiff.mpr heq))]
      have hT : hpw_maskNatSum (fun r => f (hpw_cons true r)) =
          f (hpw_unitMask ⟨0, Nat.zero_lt_succ d⟩) := by
        have hzero : ∀ r : Fin d → Bool,
            f (hpw_cons true r) =
            if hpw_finFunBeq r (hpw_allFalse d) then f (hpw_unitMask ⟨0, Nat.zero_lt_succ d⟩) else 0 := by
          intro r
          cases hbeq : hpw_finFunBeq r (hpw_allFalse d)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hne : r ≠ hpw_allFalse d := fun heq => by
              have := (hpw_finFunBeq_eq_true_iff r _).mpr heq; rw [this] at hbeq; cases hbeq
            have hdim_ne : hpw_cellDim r ≠ 0 := fun h0 => hne ((hpw_cellDim_eq_zero_iff r).mp h0)
            exact hsupp (hpw_cons true r) (by rw [hdim_cons]; simp only [↓reduceIte]; omega)
          · simp only [↓reduceIte]
            have hr := (hpw_finFunBeq_eq_true_iff r _).mp hbeq
            rw [hr]; congr 1
            funext ⟨k, hk⟩
            cases k with
            | zero => simp [hpw_cons, hpw_unitMask]
            | succ k =>
                have hne : (⟨k + 1, hk⟩ : Fin (d + 1)) ≠ ⟨0, Nat.zero_lt_succ d⟩ := by
                  intro h; have hv : k + 1 = 0 := congrArg Fin.val h; omega
                show false = decide ((⟨k + 1, hk⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩)
                rw [decide_eq_false hne]
        rw [hpw_maskNatSum_congr hzero, hpw_maskNatSum_single]
      rw [hF, hT, Nat.add_comm]

/-! #### Chain Algebra, Weight Lemmas, Inner Product, & Adjointness -/

theorem hpw_chainNatSum_congr {d ℓ : Nat} {f g : HpwCell d ℓ → Nat} (h : ∀ c, f c = g c) :
    hpw_chainNatSum f = hpw_chainNatSum g := by
  have : f = g := funext h; rw [this]

theorem hpw_chainNatSum_add {d ℓ : Nat} (f g : HpwCell d ℓ → Nat) :
    hpw_chainNatSum (fun c => f c + g c) = hpw_chainNatSum f + hpw_chainNatSum g := by
  unfold hpw_chainNatSum
  rw [hpw_maskNatSum_congr (fun m => hpw_torusNatSum_add (fun x => f ⟨m, x⟩) (fun x => g ⟨m, x⟩)),
      hpw_maskNatSum_add]

theorem hpw_chainNatSum_single {d ℓ : Nat} (σ : HpwCell d ℓ) (v : Nat) :
    hpw_chainNatSum (fun cell => if hpw_cellBeq cell σ then v else 0) = v := by
  unfold hpw_chainNatSum
  have hstep : ∀ m : Fin d → Bool,
      hpw_torusNatSum ℓ (fun x => if hpw_cellBeq ⟨m, x⟩ σ then v else 0) =
      if hpw_finFunBeq m σ.mask then v else 0 := by
    intro m
    cases hm : hpw_finFunBeq m σ.mask
    · simp only [hpw_cellBeq, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hpw_torusNatSum_zero
    · simp only [hpw_cellBeq, hm, Bool.true_and, ↓reduceIte]
      exact hpw_torusNatSum_single σ.base v
  rw [hpw_maskNatSum_congr hstep, hpw_maskNatSum_single]

theorem hpw_chainXor_congr {d ℓ : Nat} {f g : HpwCell d ℓ → Bool} (h : ∀ c, f c = g c) :
    hpw_chainXor f = hpw_chainXor g := by
  have : f = g := funext h; rw [this]

theorem hpw_chainXor_false {d ℓ : Nat} : hpw_chainXor (fun _ : HpwCell d ℓ => false) = false := by
  unfold hpw_chainXor
  rw [hpw_maskXor_congr (fun _ => hpw_torusXor_false), hpw_maskXor_false]

theorem hpw_chainXor_xor {d ℓ : Nat} (f g : HpwCell d ℓ → Bool) :
    hpw_chainXor (fun c => xor (f c) (g c)) = xor (hpw_chainXor f) (hpw_chainXor g) := by
  unfold hpw_chainXor
  rw [hpw_maskXor_congr (fun m => hpw_torusXor_xor (fun x => f ⟨m, x⟩) (fun x => g ⟨m, x⟩)),
      hpw_maskXor_xor]

theorem hpw_chainXor_single {d ℓ : Nat} (σ : HpwCell d ℓ) (b : Bool) :
    hpw_chainXor (fun cell => if hpw_cellBeq cell σ then b else false) = b := by
  unfold hpw_chainXor
  have hstep : ∀ m : Fin d → Bool,
      hpw_torusXor ℓ (fun x => if hpw_cellBeq ⟨m, x⟩ σ then b else false) =
      if hpw_finFunBeq m σ.mask then b else false := by
    intro m
    cases hm : hpw_finFunBeq m σ.mask
    · simp only [hpw_cellBeq, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hpw_torusXor_false
    · simp only [hpw_cellBeq, hm, Bool.true_and, ↓reduceIte]
      exact hpw_torusXor_single σ.base b
  rw [hpw_maskXor_congr hstep, hpw_maskXor_single]

theorem hpw_weight_congr {d ℓ : Nat} {c₁ c₂ : HpwChain d ℓ} (h : ∀ cell, c₁ cell = c₂ cell) :
    hpw_weight c₁ = hpw_weight c₂ := by
  have : c₁ = c₂ := funext h; rw [this]

theorem hpw_weight_zeroChain {d ℓ : Nat} : hpw_weight (hpw_zeroChain (d := d) (ℓ := ℓ)) = 0 := by
  unfold hpw_weight hpw_chainNatSum hpw_zeroChain
  simp [hpw_torusNatSum_zero, hpw_maskNatSum_zero]

theorem hpw_weight_deltaChain {d ℓ : Nat} (σ : HpwCell d ℓ) :
    hpw_weight (hpw_deltaChain σ) = 1 :=
  hpw_chainNatSum_single σ 1

theorem hpw_weight_eq_zero_iff {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_weight c = 0 ↔ c = hpw_zeroChain := by
  unfold hpw_weight hpw_chainNatSum
  rw [hpw_maskNatSum_eq_zero_iff]
  constructor
  · intro h
    funext ⟨m, x⟩
    have hm := (hpw_torusNatSum_eq_zero_iff _).mp (h m) x
    cases hc : c ⟨m, x⟩
    · rfl
    · simp [hc] at hm
  · intro h m
    rw [hpw_torusNatSum_eq_zero_iff]
    intro x; rw [h]; rfl

theorem hpw_weight_ge_of_four_distinct {d ℓ : Nat} (c : HpwChain d ℓ)
    (σ₀ σ₁ σ₂ σ₃ : HpwCell d ℓ)
    (h01 : σ₀ ≠ σ₁) (h02 : σ₀ ≠ σ₂) (h03 : σ₀ ≠ σ₃)
    (h12 : σ₁ ≠ σ₂) (h13 : σ₁ ≠ σ₃) (h23 : σ₂ ≠ σ₃)
    (hc0 : c σ₀ = true) (hc1 : c σ₁ = true) (hc2 : c σ₂ = true) (hc3 : c σ₃ = true) :
    4 ≤ hpw_weight c := by
  let ind (σ : HpwCell d ℓ) : HpwCell d ℓ → Nat := fun cell => if hpw_cellBeq cell σ then 1 else 0
  have hle : ∀ cell : HpwCell d ℓ,
      ind σ₀ cell + ind σ₁ cell + ind σ₂ cell + ind σ₃ cell ≤ (if c cell then 1 else 0) := by
    intro cell
    dsimp only [ind]
    cases b0 : hpw_cellBeq cell σ₀ <;>
    cases b1 : hpw_cellBeq cell σ₁ <;>
    cases b2 : hpw_cellBeq cell σ₂ <;>
    cases b3 : hpw_cellBeq cell σ₃ <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      try omega
      try (have e0 := (hpw_cellBeq_eq_true_iff _ _).mp b0; subst e0)
      try (have e1 := (hpw_cellBeq_eq_true_iff _ _).mp b1; subst e1)
      try (have e2 := (hpw_cellBeq_eq_true_iff _ _).mp b2; subst e2)
      try (have e3 := (hpw_cellBeq_eq_true_iff _ _).mp b3; subst e3)
      try (first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h03
                 | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23)
      try (simp [hc0])
      try (simp [hc1])
      try (simp [hc2])
      try (simp [hc3])
  have hsum : hpw_chainNatSum (fun cell => ind σ₀ cell + ind σ₁ cell + ind σ₂ cell + ind σ₃ cell) = 4 := by
    rw [hpw_chainNatSum_add, hpw_chainNatSum_add, hpw_chainNatSum_add]
    rw [hpw_chainNatSum_single σ₀ 1, hpw_chainNatSum_single σ₁ 1,
        hpw_chainNatSum_single σ₂ 1, hpw_chainNatSum_single σ₃ 1]
  rw [← hsum]
  exact hpw_maskNatSum_le_of_le (fun m => hpw_torusNatSum_le_of_le (fun x => hle ⟨m, x⟩))

/-- Extract the unique cell of a weight-1 chain constructively. -/
theorem hpw_exists_delta_of_weight_one {d ℓ : Nat} (c : HpwChain d ℓ) (hw : hpw_weight c = 1) :
    ∃ σ : HpwCell d ℓ, c = hpw_deltaChain σ := by
  -- Helper: find unique `Fin n` index where `f i = 1` if `finNatSum f = 1`
  have hfin : ∀ {n : Nat} (f : Fin n → Nat), hpw_finNatSum f = 1 →
      ∃ i : Fin n, f i = 1 ∧ ∀ j, j ≠ i → f j = 0 := by
    intro n
    induction n with
    | zero => intro f hf; simp [hpw_finNatSum] at hf
    | succ n ih =>
        intro f hf
        simp only [hpw_finNatSum] at hf
        by_cases hfl : f (Fin.last n) = 1
        · have h0 : hpw_finNatSum (fun i : Fin n => f i.castSucc) = 0 := by omega
          have hall0 := (hpw_finNatSum_eq_zero_iff _).mp h0
          refine ⟨Fin.last n, hfl, fun j hj => ?_⟩
          have hjlt : j.val < n := by
            have := j.isLt; have hne : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
          exact hall0 ⟨j.val, hjlt⟩
        · have hfl0 : f (Fin.last n) = 0 := by omega
          have h1 : hpw_finNatSum (fun i : Fin n => f i.castSucc) = 1 := by omega
          obtain ⟨i, hi1, hi0⟩ := ih (fun i => f i.castSucc) h1
          refine ⟨i.castSucc, hi1, fun j hj => ?_⟩
          by_cases hjl : j = Fin.last n
          · subst hjl; exact hfl0
          · have hjlt : j.val < n := by
              have := j.isLt; have hne : j.val ≠ n := fun hv => hjl (Fin.ext hv); omega
            let j' : Fin n := ⟨j.val, hjlt⟩
            have hjne : j' ≠ i := fun heq => hj (by rw [← heq]; exact Fin.ext rfl)
            exact hi0 j' hjne
  have htorus : ∀ {k : Nat} (g : (Fin k → Fin ℓ) → Nat), hpw_torusNatSum ℓ g = 1 →
      ∃ x₀ : Fin k → Fin ℓ, g x₀ = 1 ∧ ∀ x, x ≠ x₀ → g x = 0 := by
    intro k
    induction k with
    | zero =>
        intro g hg
        refine ⟨Fin.elim0, hg, fun x hx => absurd (funext (fun i => Fin.elim0 i)) hx⟩
    | succ k ih =>
        intro g hg
        simp only [hpw_torusNatSum] at hg
        obtain ⟨a₀, ha1, ha0⟩ := hfin _ hg
        obtain ⟨r₀, hr1, hr0⟩ := ih (fun r => g (hpw_cons a₀ r)) ha1
        refine ⟨hpw_cons a₀ r₀, hr1, fun x hx => ?_⟩
        by_cases ha : x ⟨0, Nat.zero_lt_succ k⟩ = a₀
        · have htail_ne : hpw_tail x ≠ r₀ := fun heq => hx (by
            rw [← hpw_cons_eta x, ha, heq])
          rw [← hpw_cons_eta x, ha]
          exact hr0 (hpw_tail x) htail_ne
        · have hzero := (hpw_torusNatSum_eq_zero_iff _).mp (ha0 (x ⟨0, Nat.zero_lt_succ k⟩) ha) (hpw_tail x)
          rwa [hpw_cons_eta x] at hzero
  have hmask : ∀ {k : Nat} (g : (Fin k → Bool) → Nat), hpw_maskNatSum g = 1 →
      ∃ m₀ : Fin k → Bool, g m₀ = 1 ∧ ∀ m, m ≠ m₀ → g m = 0 := by
    intro k
    induction k with
    | zero =>
        intro g hg
        refine ⟨Fin.elim0, hg, fun m hm => absurd (funext (fun i => Fin.elim0 i)) hm⟩
    | succ k ih =>
        intro g hg
        simp only [hpw_maskNatSum] at hg
        by_cases hF : hpw_maskNatSum (fun r => g (hpw_cons false r)) = 1
        · have hT0 : hpw_maskNatSum (fun r => g (hpw_cons true r)) = 0 := by omega
          have hallT := (hpw_maskNatSum_eq_zero_iff _).mp hT0
          obtain ⟨r₀, hr1, hr0⟩ := ih (fun r => g (hpw_cons false r)) hF
          refine ⟨hpw_cons false r₀, hr1, fun m hm => ?_⟩
          rw [← hpw_cons_eta m]
          cases hb : m ⟨0, Nat.zero_lt_succ k⟩
          · have htne : hpw_tail m ≠ r₀ := fun heq => hm (by rw [← hpw_cons_eta m, hb, heq])
            exact hr0 (hpw_tail m) htne
          · exact hallT (hpw_tail m)
        · have hF0 : hpw_maskNatSum (fun r => g (hpw_cons false r)) = 0 := by omega
          have hT1 : hpw_maskNatSum (fun r => g (hpw_cons true r)) = 1 := by omega
          have hallF := (hpw_maskNatSum_eq_zero_iff _).mp hF0
          obtain ⟨r₀, hr1, hr0⟩ := ih (fun r => g (hpw_cons true r)) hT1
          refine ⟨hpw_cons true r₀, hr1, fun m hm => ?_⟩
          rw [← hpw_cons_eta m]
          cases hb : m ⟨0, Nat.zero_lt_succ k⟩
          · exact hallF (hpw_tail m)
          · have htne : hpw_tail m ≠ r₀ := fun heq => hm (by rw [← hpw_cons_eta m, hb, heq])
            exact hr0 (hpw_tail m) htne
  unfold hpw_weight hpw_chainNatSum at hw
  obtain ⟨m₀, hm1, hm0⟩ := hmask _ hw
  obtain ⟨x₀, hx1, hx0⟩ := htorus _ hm1
  refine ⟨⟨m₀, x₀⟩, ?_⟩
  funext ⟨m, x⟩
  unfold hpw_deltaChain
  cases hbeq : hpw_cellBeq ⟨m, x⟩ ⟨m₀, x₀⟩
  · have hne : (⟨m, x⟩ : HpwCell d ℓ) ≠ ⟨m₀, x₀⟩ := fun heq => by
      have := (hpw_cellBeq_eq_true_iff _ _).mpr heq; rw [this] at hbeq; cases hbeq
    cases hmbeq : hpw_finFunBeq m m₀
    · have hmeq : m ≠ m₀ := fun heq => by
        have := (hpw_finFunBeq_eq_true_iff _ _).mpr heq; rw [this] at hmbeq; cases hmbeq
      have h0 := (hpw_torusNatSum_eq_zero_iff _).mp (hm0 m hmeq) x
      cases hc : c ⟨m, x⟩
      · rfl
      · simp [hc] at h0
    · have hmeq := (hpw_finFunBeq_eq_true_iff _ _).mp hmbeq
      subst hmeq
      have hxne : x ≠ x₀ := fun heq => hne (by rw [heq])
      have h0 := hx0 x hxne
      cases hc : c ⟨m, x⟩
      · rfl
      · simp [hc] at h0
  · have heq := (hpw_cellBeq_eq_true_iff _ _).mp hbeq
    rw [heq]
    cases hc : c ⟨m₀, x₀⟩
    · simp [hc] at hx1
    · rfl

theorem hpw_inner_comm {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) :
    hpw_inner c₁ c₂ = hpw_inner c₂ c₁ :=
  hpw_chainXor_congr (fun cell => Bool.and_comm (c₁ cell) (c₂ cell))

theorem hpw_inner_zero_left {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_inner hpw_zeroChain c = false := by
  unfold hpw_inner hpw_zeroChain
  simp [hpw_chainXor_false]

theorem hpw_inner_zero_right {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_inner c hpw_zeroChain = false := by
  rw [hpw_inner_comm]; exact hpw_inner_zero_left c

theorem hpw_inner_delta_left {d ℓ : Nat} (σ : HpwCell d ℓ) (c : HpwChain d ℓ) :
    hpw_inner (hpw_deltaChain σ) c = c σ := by
  unfold hpw_inner hpw_deltaChain
  rw [hpw_chainXor_congr (g := fun cell => if hpw_cellBeq cell σ then c σ else false) (fun cell => by
    cases hb : hpw_cellBeq cell σ
    · rfl
    · have heq := (hpw_cellBeq_eq_true_iff _ _).mp hb; subst heq; simp)]
  exact hpw_chainXor_single σ (c σ)

theorem hpw_inner_delta_right {d ℓ : Nat} (c : HpwChain d ℓ) (σ : HpwCell d ℓ) :
    hpw_inner c (hpw_deltaChain σ) = c σ := by
  rw [hpw_inner_comm]; exact hpw_inner_delta_left σ c

theorem hpw_boundary_zero {d ℓ : Nat} :
    hpw_boundary (hpw_zeroChain (d := d) (ℓ := ℓ)) = hpw_zeroChain := by
  funext cell
  unfold hpw_boundary hpw_zeroChain
  exact hpw_finXor_eq_false_of_all_false (fun i => by split <;> rfl)

theorem hpw_coboundary_zero {d ℓ : Nat} :
    hpw_coboundary (hpw_zeroChain (d := d) (ℓ := ℓ)) = hpw_zeroChain := by
  funext cell
  unfold hpw_coboundary hpw_zeroChain
  exact hpw_finXor_eq_false_of_all_false (fun i => by split <;> rfl)

theorem hpw_boundary_add {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) :
    hpw_boundary (hpw_chainAdd c₁ c₂) = hpw_chainAdd (hpw_boundary c₁) (hpw_boundary c₂) := by
  funext cell
  unfold hpw_boundary hpw_chainAdd
  rw [← hpw_finXor_xor]
  apply hpw_finXor_congr
  intro i
  split
  · cases c₁ ⟨hpw_update cell.mask i true, cell.base⟩ <;>
    cases c₂ ⟨hpw_update cell.mask i true, cell.base⟩ <;>
    cases c₁ ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩ <;>
    cases c₂ ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩ <;> rfl
  · rfl

theorem hpw_coboundary_add {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) :
    hpw_coboundary (hpw_chainAdd c₁ c₂) = hpw_chainAdd (hpw_coboundary c₁) (hpw_coboundary c₂) := by
  funext cell
  unfold hpw_coboundary hpw_chainAdd
  rw [← hpw_finXor_xor]
  apply hpw_finXor_congr
  intro i
  split
  · cases c₁ ⟨hpw_update cell.mask i false, cell.base⟩ <;>
    cases c₂ ⟨hpw_update cell.mask i false, cell.base⟩ <;>
    cases c₁ ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩ <;>
    cases c₂ ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩ <;> rfl
  · rfl

/-- Boundary lowers cell degree by 1: `c ∈ C_{k+1} → ∂ c ∈ C_k`. -/
theorem hpw_boundary_isKChain {d ℓ k : Nat} (c : HpwChain d ℓ) (hc : hpw_isKChain (k + 1) c) :
    hpw_isKChain k (hpw_boundary c) := by
  intro cell hcell
  -- If `cellDim cell.mask ≠ k`, every summand in `hpw_boundary c cell` is `false`
  by_cases hdim : hpw_cellDim cell.mask = k
  · exact hdim
  · exfalso
    have hall : ∀ i : Fin d,
        (if cell.mask i = false then
          xor (c ⟨hpw_update cell.mask i true, cell.base⟩)
              (c ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩)
        else false) = false := by
      intro i
      split
      · rename_i hm
        have hdim' : hpw_cellDim (hpw_update cell.mask i true) ≠ k + 1 := by
          rw [hpw_cellDim_update_true cell.mask i hm]; omega
        have h1 : c ⟨hpw_update cell.mask i true, cell.base⟩ = false := by
          cases hv : c ⟨hpw_update cell.mask i true, cell.base⟩
          · rfl
          · exact absurd (hc _ hv) hdim'
        have h2 : c ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩ = false := by
          cases hv : c ⟨hpw_update cell.mask i true, hpw_shiftMinus cell.base i⟩
          · rfl
          · exact absurd (hc _ hv) hdim'
        simp [h1, h2]
      · rfl
    unfold hpw_boundary at hcell
    rw [hpw_finXor_eq_false_of_all_false hall] at hcell
    cases hcell

/-- Coboundary raises cell degree by 1: `c ∈ C_k → δ c ∈ C_{k+1}`. -/
theorem hpw_coboundary_isKChain {d ℓ k : Nat} (c : HpwChain d ℓ) (hc : hpw_isKChain k c) :
    hpw_isKChain (k + 1) (hpw_coboundary c) := by
  intro cell hcell
  by_cases hdim : hpw_cellDim cell.mask = k + 1
  · exact hdim
  · exfalso
    have hall : ∀ i : Fin d,
        (if cell.mask i = true then
          xor (c ⟨hpw_update cell.mask i false, cell.base⟩)
              (c ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩)
        else false) = false := by
      intro i
      split
      · rename_i hm
        have hdim' : hpw_cellDim (hpw_update cell.mask i false) ≠ k := by
          have := hpw_cellDim_update_false cell.mask i hm; omega
        have h1 : c ⟨hpw_update cell.mask i false, cell.base⟩ = false := by
          cases hv : c ⟨hpw_update cell.mask i false, cell.base⟩
          · rfl
          · exact absurd (hc _ hv) hdim'
        have h2 : c ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩ = false := by
          cases hv : c ⟨hpw_update cell.mask i false, hpw_shiftPlus cell.base i⟩
          · rfl
          · exact absurd (hc _ hv) hdim'
        simp [h1, h2]
      · rfl
    unfold hpw_coboundary at hcell
    rw [hpw_finXor_eq_false_of_all_false hall] at hcell
    cases hcell

/-- **Theorem 1.1 — Exact Adjointness (`hpw_inner_boundary_eq_coboundary`)**:
    Over `F_2` on any `d`-dimensional cubical torus `T_ℓ^d`, `δ = ∂^T`:
    `⟨∂ c, c'⟩ = ⟨c, δ c'⟩` for all chains `c, c'`. -/
theorem hpw_inner_boundary_eq_coboundary {d ℓ : Nat} (c c' : HpwChain d ℓ) :
    hpw_inner (hpw_boundary c) c' = hpw_inner c (hpw_coboundary c') := by
  unfold hpw_inner hpw_chainXor hpw_boundary hpw_coboundary
  -- Pull `hpw_finXor` over `i : Fin d` to the outside on both sides
  have hL :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        hpw_finXor (fun i : Fin d =>
          if m i = false then
            xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
          else false) && c' ⟨m, x⟩)) =
      hpw_finXor (fun i : Fin d =>
        hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
          (if m i = false then
            xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
          else false) && c' ⟨m, x⟩))) := by
    calc
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        hpw_finXor (fun i : Fin d =>
          if m i = false then
            xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
          else false) && c' ⟨m, x⟩))
      _ = hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            hpw_finXor (fun i : Fin d =>
              (if m i = false then
                xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
              else false) && c' ⟨m, x⟩))) :=
        hpw_maskXor_congr (fun m => hpw_torusXor_congr (fun x => (hpw_finXor_and_right _ (c' ⟨m, x⟩)).symm))
      _ = hpw_maskXor (fun m => hpw_finXor (fun i : Fin d =>
            hpw_torusXor ℓ (fun x =>
              (if m i = false then
                xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
              else false) && c' ⟨m, x⟩))) :=
        hpw_maskXor_congr (fun m => hpw_torusXor_swap_fin _)
      _ = _ := hpw_maskXor_swap_fin _
  have hR :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        c ⟨m, x⟩ && hpw_finXor (fun i : Fin d =>
          if m i = true then
            xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
          else false))) =
      hpw_finXor (fun i : Fin d =>
        hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
          c ⟨m, x⟩ && (if m i = true then
            xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
          else false)))) := by
    calc
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        c ⟨m, x⟩ && hpw_finXor (fun i : Fin d =>
          if m i = true then
            xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
          else false)))
      _ = hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            hpw_finXor (fun i : Fin d =>
              c ⟨m, x⟩ && (if m i = true then
                xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
              else false)))) :=
        hpw_maskXor_congr (fun m => hpw_torusXor_congr (fun x => (hpw_finXor_and_left (c ⟨m, x⟩) _).symm))
      _ = hpw_maskXor (fun m => hpw_finXor (fun i : Fin d =>
            hpw_torusXor ℓ (fun x =>
              c ⟨m, x⟩ && (if m i = true then
                xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
              else false)))) :=
        hpw_maskXor_congr (fun m => hpw_torusXor_swap_fin _)
      _ = _ := hpw_maskXor_swap_fin _
  rw [hL, hR]
  apply hpw_finXor_congr
  intro i
  -- Split each side into back-face XOR front-face, then apply `flipMask i` (+ `shiftPlus i` on front)
  have hsplitL : ∀ (m : Fin d → Bool) (x : Fin d → Fin ℓ),
      ((if m i = false then
          xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
        else false) && c' ⟨m, x⟩) =
      xor (if m i = false then c ⟨hpw_update m i true, x⟩ && c' ⟨m, x⟩ else false)
          (if m i = false then c ⟨hpw_update m i true, hpw_shiftMinus x i⟩ && c' ⟨m, x⟩ else false) := by
    intro m x
    cases m i
    · cases c ⟨hpw_update m i true, x⟩ <;>
      cases c ⟨hpw_update m i true, hpw_shiftMinus x i⟩ <;>
      cases c' ⟨m, x⟩ <;> rfl
    · rfl
  have hsplitR : ∀ (m : Fin d → Bool) (x : Fin d → Fin ℓ),
      (c ⟨m, x⟩ && (if m i = true then
          xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
        else false)) =
      xor (if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, x⟩ else false)
          (if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩ else false) := by
    intro m x
    cases m i
    · cases c ⟨m, x⟩ <;> rfl
    · cases c ⟨m, x⟩ <;>
      cases c' ⟨hpw_update m i false, x⟩ <;>
      cases c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩ <;> rfl
  have hLsplit :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        (if m i = false then
          xor (c ⟨hpw_update m i true, x⟩) (c ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
        else false) && c' ⟨m, x⟩)) =
      xor (hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            if m i = false then c ⟨hpw_update m i true, x⟩ && c' ⟨m, x⟩ else false)))
          (hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            if m i = false then c ⟨hpw_update m i true, hpw_shiftMinus x i⟩ && c' ⟨m, x⟩ else false))) := by
    rw [hpw_maskXor_congr (fun m => by
          rw [hpw_torusXor_congr (fun x => hsplitL m x), hpw_torusXor_xor]),
        hpw_maskXor_xor]
  have hRsplit :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        c ⟨m, x⟩ && (if m i = true then
          xor (c' ⟨hpw_update m i false, x⟩) (c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩)
        else false))) =
      xor (hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, x⟩ else false)))
          (hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
            if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩ else false))) := by
    rw [hpw_maskXor_congr (fun m => by
          rw [hpw_torusXor_congr (fun x => hsplitR m x), hpw_torusXor_xor]),
        hpw_maskXor_xor]
  rw [hLsplit, hRsplit]
  have hBack :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        if m i = false then c ⟨hpw_update m i true, x⟩ && c' ⟨m, x⟩ else false)) =
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, x⟩ else false)) := by
    rw [← hpw_maskXor_flipMask i (fun m => hpw_torusXor ℓ (fun x =>
          if m i = false then c ⟨hpw_update m i true, x⟩ && c' ⟨m, x⟩ else false))]
    apply hpw_maskXor_congr; intro m
    apply hpw_torusXor_congr; intro x
    unfold hpw_flipMask
    rw [hpw_update_same, hpw_update_overwrite]
    cases hm : m i
    · rfl
    · simp only [Bool.not_true, ↓reduceIte]
      have hself : hpw_update m i true = m := by rw [← hm, hpw_update_self]
      rw [hself]
  have hFront :
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        if m i = false then c ⟨hpw_update m i true, hpw_shiftMinus x i⟩ && c' ⟨m, x⟩ else false)) =
      hpw_maskXor (fun m => hpw_torusXor ℓ (fun x =>
        if m i = true then c ⟨m, x⟩ && c' ⟨hpw_update m i false, hpw_shiftPlus x i⟩ else false)) := by
    rw [← hpw_maskXor_flipMask i (fun m => hpw_torusXor ℓ (fun x =>
          if m i = false then c ⟨hpw_update m i true, hpw_shiftMinus x i⟩ && c' ⟨m, x⟩ else false))]
    apply hpw_maskXor_congr; intro m
    rw [← hpw_torusXor_shiftPlus i]
    apply hpw_torusXor_congr; intro x
    unfold hpw_flipMask
    rw [hpw_update_same, hpw_update_overwrite, hpw_shiftMinus_shiftPlus]
    cases hm : m i
    · rfl
    · simp only [Bool.not_true, ↓reduceIte]
      have hself : hpw_update m i true = m := by rw [← hm, hpw_update_self]
      rw [hself]
  rw [hBack, hFront]

/-- **Theorem 1.2 — Exact Cubical Chain Complex `∂^2 = 0` (`hpw_cubical_boundary_sq_zero`)**:
    For ALL spatial dimensions `d`, ALL torus lengths `ℓ`, and ALL `F_2` chains `c`,
    `∂(∂ c) = 0` identically. Proved by pairing ordered active-axis steps `(i, j)` vs `(j, i)`. -/
theorem hpw_cubical_boundary_sq_zero {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_boundary (hpw_boundary c) = hpw_zeroChain := by
  funext ⟨m, x⟩
  unfold hpw_boundary hpw_zeroChain
  -- Define the symmetric zero-diagonal `Fin d → Fin d → Bool` summand `T i j`
  let T : Fin d → Fin d → Bool := fun i j =>
    if m i = false then
      let m' := hpw_update m i true
      if m' j = false then
        let m'' := hpw_update m' j true
        xor (xor (c ⟨m'', x⟩) (c ⟨m'', hpw_shiftMinus x j⟩))
            (xor (c ⟨m'', hpw_shiftMinus x i⟩) (c ⟨m'', hpw_shiftMinus (hpw_shiftMinus x i) j⟩))
      else false
    else false
  have hrewrite :
      hpw_finXor (fun i : Fin d =>
        if m i = false then
          let m' := hpw_update m i true
          xor (hpw_finXor (fun j : Fin d =>
                if m' j = false then
                  let m'' := hpw_update m' j true
                  xor (c ⟨m'', x⟩) (c ⟨m'', hpw_shiftMinus x j⟩)
                else false))
              (hpw_finXor (fun j : Fin d =>
                if m' j = false then
                  let m'' := hpw_update m' j true
                  xor (c ⟨m'', hpw_shiftMinus x i⟩) (c ⟨m'', hpw_shiftMinus (hpw_shiftMinus x i) j⟩)
                else false))
        else false) =
      hpw_finXor (fun i : Fin d => hpw_finXor (fun j : Fin d => T i j)) := by
    apply hpw_finXor_congr; intro i
    dsimp only [T]
    by_cases hmi : m i = false
    · simp only [hmi, ↓reduceIte]
      rw [← hpw_finXor_xor]
      apply hpw_finXor_congr; intro j
      by_cases hmj : hpw_update m i true j = false <;> simp [hmj]
    · simp only [hmi]
      exact hpw_finXor_false.symm
  rw [hrewrite]
  apply hpw_finXor_symm_zero_diag T
  · -- Diagonal `T i i = false`: `(update m i true) i = true ≠ false`
    intro i
    dsimp only [T]
    by_cases hmi : m i = false
    · simp [hmi]
    · simp [hmi]
  · -- Symmetry `T i j = T j i`: commuting updates & shifts + XOR symmetry
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · dsimp only [T]
      have hji : j ≠ i := fun h => hij h.symm
      rw [hpw_update_other m hji, hpw_update_other m hij]
      cases hmi : m i <;> cases hmj : m j
      · simp only [↓reduceIte]
        have hmEq : hpw_update (hpw_update m i true) j true =
                    hpw_update (hpw_update m j true) i true := hpw_update_comm m hij true true
        have hxEq : hpw_shiftMinus (hpw_shiftMinus x i) j =
                    hpw_shiftMinus (hpw_shiftMinus x j) i := hpw_shiftMinus_comm x hij
        rw [hmEq, hxEq]
        cases c ⟨hpw_update (hpw_update m j true) i true, x⟩ <;>
        cases c ⟨hpw_update (hpw_update m j true) i true, hpw_shiftMinus x j⟩ <;>
        cases c ⟨hpw_update (hpw_update m j true) i true, hpw_shiftMinus x i⟩ <;>
        cases c ⟨hpw_update (hpw_update m j true) i true, hpw_shiftMinus (hpw_shiftMinus x j) i⟩ <;>
        rfl
      · simp
      · simp
      · simp

/-- **Theorem 1.3 — Exact Cubical Cochain Complex `δ^2 = 0` (`hpw_cubical_coboundary_sq_zero`)**:
    Deduced immediately from `∂^2 = 0` via exact adjointness and delta-chain evaluation. -/
theorem hpw_cubical_coboundary_sq_zero {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_coboundary (hpw_coboundary c) = hpw_zeroChain := by
  funext σ
  rw [← hpw_inner_delta_left σ (hpw_coboundary (hpw_coboundary c)),
      ← hpw_inner_boundary_eq_coboundary,
      ← hpw_inner_boundary_eq_coboundary, hpw_cubical_boundary_sq_zero, hpw_inner_zero_left]
  rfl

/-- **Theorem 1.4 — Universal CSS Stabilizer Orthogonality (`hpw_css_orthogonality_all_d_k`)**:
    For every dimension `d ≥ 2`, every intermediate cell degree `1 ≤ k ≤ d - 1`, and every
    torus length `ℓ ≥ 1`, defining `H_X = ∂_k` (rows = coboundaries `δ(1_α)` of `(k-1)`-cells `α`)
    and `H_Z = δ_k` (rows = boundaries `∂(1_β)` of `(k+1)`-cells `β`) yields a genuine commuting
    CSS stabilizer code:
    1. Every `X`-check row `δ(1_α)` is a `k`-chain and every `Z`-check row `∂(1_β)` is a `k`-chain.
    2. `(H_X H_Z^T)_{α, β} = ⟨δ(1_α), ∂(1_β)⟩ = false` identically for ALL `(k-1)`-cells `α` and
       `(k+1)`-cells `β`.
    3. Every boundary `∂ b` (`b ∈ C_{k+1}`) lies in `ker ∂_k` and every coboundary `δ a`
       (`a ∈ C_{k-1}`) lies in `ker δ_k` and commutes with every boundary (`⟨δ a, ∂ b⟩ = false`). -/
theorem hpw_css_orthogonality_all_d_k {d ℓ k : Nat} (_hd : 2 ≤ d) (hk1 : 1 ≤ k) (_hk2 : k ≤ d - 1) :
    (∀ α : HpwCell d ℓ, hpw_cellDim α.mask = k - 1 → hpw_isKChain k (hpw_coboundary (hpw_deltaChain α))) ∧
    (∀ β : HpwCell d ℓ, hpw_cellDim β.mask = k + 1 → hpw_isKChain k (hpw_boundary (hpw_deltaChain β))) ∧
    (∀ (α β : HpwCell d ℓ),
      hpw_inner (hpw_coboundary (hpw_deltaChain α)) (hpw_boundary (hpw_deltaChain β)) = false) ∧
    (∀ (a b : HpwChain d ℓ),
      hpw_boundary (hpw_boundary b) = hpw_zeroChain ∧
      hpw_coboundary (hpw_coboundary a) = hpw_zeroChain ∧
      hpw_inner (hpw_coboundary a) (hpw_boundary b) = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    have hδ : hpw_isKChain (k - 1) (hpw_deltaChain α) := by
      intro cell hcell
      have heq := (hpw_cellBeq_eq_true_iff cell α).mp hcell
      rw [heq]; exact hα
    have h := hpw_coboundary_isKChain (hpw_deltaChain α) hδ
    have hkEq : k - 1 + 1 = k := by omega
    rwa [hkEq] at h
  · intro β hβ
    have hδ : hpw_isKChain (k + 1) (hpw_deltaChain β) := by
      intro cell hcell
      have heq := (hpw_cellBeq_eq_true_iff cell β).mp hcell
      rw [heq]; exact hβ
    exact hpw_boundary_isKChain (hpw_deltaChain β) hδ
  · intro α β
    rw [hpw_inner_comm, hpw_inner_boundary_eq_coboundary,
        hpw_cubical_coboundary_sq_zero, hpw_inner_zero_right]
  · intro a b
    refine ⟨hpw_cubical_boundary_sq_zero b, hpw_cubical_coboundary_sq_zero a, ?_⟩
    rw [hpw_inner_comm, hpw_inner_boundary_eq_coboundary,
        hpw_cubical_coboundary_sq_zero, hpw_inner_zero_right]

/-! #### Exact Cubical Poincaré–Hodge Duality (`★`) -/

theorem hpw_dualCell_invol {d ℓ : Nat} (cell : HpwCell d ℓ) :
    hpw_dualCell (hpw_dualCell cell) = cell := by
  cases cell
  simp [hpw_dualCell, hpw_notMask_notMask, hpw_revVec_revVec]

theorem hpw_dualChain_invol {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_dualChain (hpw_dualChain c) = c := by
  funext cell; simp [hpw_dualChain, hpw_dualCell_invol]

theorem hpw_dualChain_zero {d ℓ : Nat} :
    hpw_dualChain (hpw_zeroChain (d := d) (ℓ := ℓ)) = hpw_zeroChain := rfl

theorem hpw_dualChain_add {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) :
    hpw_dualChain (hpw_chainAdd c₁ c₂) = hpw_chainAdd (hpw_dualChain c₁) (hpw_dualChain c₂) := rfl

theorem hpw_dualChain_isKChain {d ℓ k : Nat} (c : HpwChain d ℓ) (hk : k ≤ d)
    (hc : hpw_isKChain k c) :
    hpw_isKChain (d - k) (hpw_dualChain c) := by
  intro cell hcell
  have h1 := hc (hpw_dualCell cell) hcell
  have h2 := hpw_cellDim_add_notMask cell.mask
  dsimp [hpw_dualCell] at h1
  omega

theorem hpw_dualChain_weight {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_weight (hpw_dualChain c) = hpw_weight c := by
  unfold hpw_weight hpw_chainNatSum hpw_dualChain hpw_dualCell
  rw [hpw_maskNatSum_congr (fun m => hpw_torusNatSum_revVec (fun x => if c ⟨hpw_notMask m, x⟩ then 1 else 0))]
  exact hpw_maskNatSum_notMask (fun m => hpw_torusNatSum ℓ (fun x => if c ⟨m, x⟩ then 1 else 0))

theorem hpw_dualChain_inner {d ℓ : Nat} (c₁ c₂ : HpwChain d ℓ) :
    hpw_inner (hpw_dualChain c₁) (hpw_dualChain c₂) = hpw_inner c₁ c₂ := by
  unfold hpw_inner hpw_chainXor hpw_dualChain hpw_dualCell
  rw [hpw_maskXor_congr (fun m => hpw_torusXor_revVec (fun x => c₁ ⟨hpw_notMask m, x⟩ && c₂ ⟨hpw_notMask m, x⟩))]
  exact hpw_maskXor_notMask (fun m => hpw_torusXor ℓ (fun x => c₁ ⟨m, x⟩ && c₂ ⟨m, x⟩))

/-- Exact Poincaré–Hodge intertwining: `★(∂ c) = δ(★ c)`. -/
theorem hpw_dual_boundary_eq_coboundary {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_dualChain (hpw_boundary c) = hpw_coboundary (hpw_dualChain c) := by
  funext ⟨m, x⟩
  unfold hpw_dualChain hpw_dualCell hpw_boundary hpw_coboundary
  dsimp only
  apply hpw_finXor_congr; intro i
  by_cases hmi : m i = true
  · have hnot : hpw_notMask m i = false := by simp [hpw_notMask, hmi]
    simp only [hnot, hmi, ↓reduceIte]
    have hmEq : hpw_update (hpw_notMask m) i true = hpw_notMask (hpw_update m i false) := by
      rw [hpw_notMask_update]; rfl
    have hxEq : hpw_shiftMinus (hpw_revVec x) i = hpw_revVec (hpw_shiftPlus x i) :=
      (hpw_revVec_shiftPlus x i).symm
    rw [hmEq, hxEq]
  · have hmf : m i = false := by cases hm : m i <;> simp_all
    have hnot : hpw_notMask m i = true := by simp [hpw_notMask, hmf]
    simp [hnot, hmf]

/-- Exact Poincaré–Hodge intertwining: `★(δ c) = ∂(★ c)`. -/
theorem hpw_dual_coboundary_eq_boundary {d ℓ : Nat} (c : HpwChain d ℓ) :
    hpw_dualChain (hpw_coboundary c) = hpw_boundary (hpw_dualChain c) := by
  have h := congrArg hpw_dualChain (hpw_dual_boundary_eq_coboundary (hpw_dualChain c))
  rw [hpw_dualChain_invol, hpw_dualChain_invol] at h
  exact h.symm

/-! #### Exact Single `k`-Cell Boundary Weight `2k` & Coboundary Weight `2(d - k)` -/

/-- Exact Hamming weight of `∂(1_σ)` for any single `k`-cell `σ` on `T_ℓ^d` (`ℓ ≥ 2`): `2k`. -/
theorem hpw_single_kcell_boundary_weight {d ℓ : Nat} (hℓ : 2 ≤ ℓ) (σ : HpwCell d ℓ) :
    hpw_weight (hpw_boundary (hpw_deltaChain σ)) = 2 * hpw_cellDim σ.mask := by
  -- Evaluate `∂(1_σ)` explicitly on any cell `(m, x)`
  have hface_ne : ∀ (i : Fin d), hpw_shiftPlus σ.base i ≠ σ.base := by
    intro i h
    have hi := congrFun h i
    unfold hpw_shiftPlus at hi
    rw [hpw_update_same] at hi
    exact hpw_incFin_ne_self hℓ (σ.base i) hi
  have heval : ∀ (cell : HpwCell d ℓ),
      (if hpw_boundary (hpw_deltaChain σ) cell then 1 else 0) =
      hpw_finNatSum (fun i : Fin d =>
        if σ.mask i = true then
          (if hpw_cellBeq cell ⟨hpw_update σ.mask i false, σ.base⟩ then 1 else 0) +
          (if hpw_cellBeq cell ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ then 1 else 0)
        else 0) := by
    intro ⟨m, x⟩
    -- Notice: for each `i`, `update m i true = σ.mask` with `m i = false` uniquely determines `i`.
    have hterm : ∀ i : Fin d,
        (if m i = false then
          xor (hpw_deltaChain σ ⟨hpw_update m i true, x⟩)
              (hpw_deltaChain σ ⟨hpw_update m i true, hpw_shiftMinus x i⟩)
        else false) =
        if σ.mask i = true then
          xor (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩)
              (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩)
        else false := by
      intro i
      -- Equivalence: `m i = false ∧ update m i true = σ.mask ↔ σ.mask i = true ∧ m = update σ.mask i false`
      have hm_iff : (m i = false ∧ hpw_update m i true = σ.mask) ↔
          (σ.mask i = true ∧ m = hpw_update σ.mask i false) := by
        constructor
        · rintro ⟨hmi, heq⟩
          refine ⟨by rw [← heq, hpw_update_same], ?_⟩
          rw [← heq, hpw_update_overwrite, ← hmi, hpw_update_self]
        · rintro ⟨hσi, rfl⟩
          refine ⟨by simp, ?_⟩
          rw [hpw_update_overwrite, ← hσi, hpw_update_self]
      have hx_iff : hpw_shiftMinus x i = σ.base ↔ x = hpw_shiftPlus σ.base i := by
        constructor
        · intro h; rw [← h, hpw_shiftPlus_shiftMinus]
        · intro h; rw [h, hpw_shiftMinus_shiftPlus]
      -- Compare both sides as booleans using `Bool.eq_iff_iff`
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hL
        by_cases hmi : m i = false
        · simp only [hmi, ↓reduceIte] at hL
          have hdisj : hpw_deltaChain σ ⟨hpw_update m i true, x⟩ = true ∨
              hpw_deltaChain σ ⟨hpw_update m i true, hpw_shiftMinus x i⟩ = true := by
            cases h1 : hpw_deltaChain σ ⟨hpw_update m i true, x⟩ <;>
            cases h2 : hpw_deltaChain σ ⟨hpw_update m i true, hpw_shiftMinus x i⟩ <;>
            simp [h1, h2] at hL ⊢
          have hupd : hpw_update m i true = σ.mask := by
            rcases hdisj with h1 | h2
            · exact (congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp h1))
            · exact (congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp h2))
          obtain ⟨hσi, hmEq⟩ := hm_iff.mp ⟨hmi, hupd⟩
          simp only [hσi, ↓reduceIte]
          have hb1 : hpw_deltaChain σ ⟨hpw_update m i true, x⟩ =
              hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ := by
            apply Bool.eq_iff_iff.mpr
            unfold hpw_deltaChain
            rw [hpw_cellBeq_eq_true_iff, hpw_cellBeq_eq_true_iff, hupd, hmEq]
            cases σ; simp
          have hb2 : hpw_deltaChain σ ⟨hpw_update m i true, hpw_shiftMinus x i⟩ =
              hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ := by
            apply Bool.eq_iff_iff.mpr
            unfold hpw_deltaChain
            rw [hpw_cellBeq_eq_true_iff, hpw_cellBeq_eq_true_iff, hupd, hmEq]
            cases σ; simp [HpwCell.mk.injEq, hx_iff]
          rwa [hb1, hb2] at hL
        · simp [hmi] at hL
      · intro hR
        by_cases hσi : σ.mask i = true
        · simp only [hσi, ↓reduceIte] at hR
          have hdisj : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ = true ∨
              hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ = true := by
            cases h1 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ <;>
            cases h2 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ <;>
            simp [h1, h2] at hR ⊢
          have hmEq : m = hpw_update σ.mask i false := by
            rcases hdisj with h1 | h2
            · exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp h1)
            · exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp h2)
          obtain ⟨hmi, hupd⟩ := hm_iff.mpr ⟨hσi, hmEq⟩
          simp only [hmi, ↓reduceIte]
          have hb1 : hpw_deltaChain σ ⟨hpw_update m i true, x⟩ =
              hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ := by
            apply Bool.eq_iff_iff.mpr
            unfold hpw_deltaChain
            rw [hpw_cellBeq_eq_true_iff, hpw_cellBeq_eq_true_iff, hupd, hmEq]
            cases σ; simp
          have hb2 : hpw_deltaChain σ ⟨hpw_update m i true, hpw_shiftMinus x i⟩ =
              hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ := by
            apply Bool.eq_iff_iff.mpr
            unfold hpw_deltaChain
            rw [hpw_cellBeq_eq_true_iff, hpw_cellBeq_eq_true_iff, hupd, hmEq]
            cases σ; simp [HpwCell.mk.injEq, hx_iff]
          rwa [hb1, hb2]
        · simp [hσi] at hR
    -- At most ONE index `i : Fin d` can match `m = hpw_update σ.mask i false` (with `σ.mask i = true`)
    have huniq : ∀ i j : Fin d, σ.mask i = true → σ.mask j = true →
        hpw_update σ.mask i false = hpw_update σ.mask j false → i = j := by
      intro i j _ hσj heq
      by_cases hij : i = j
      · exact hij
      · have hval := congrFun heq j
        rw [hpw_update_other σ.mask (fun h => hij h.symm), hpw_update_same, hσj] at hval
        cases hval
    unfold hpw_boundary
    rw [hpw_finXor_congr hterm]
    -- Case split: does there exist `i` with `σ.mask i = true` and `m = hpw_update σ.mask i false`?
    -- Compute directly by testing all `i` using `hpw_finNatSum` and `hpw_finXor`
    have haux : ∀ (i : Fin d),
        (if σ.mask i = true then
          xor (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩)
              (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩)
        else false) = true →
        (if σ.mask i = true then
          (if hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ then 1 else 0) +
          (if hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ then 1 else 0)
        else 0) = 1 := by
      intro i hi
      by_cases hσi : σ.mask i = true
      · simp only [hσi, ↓reduceIte] at hi ⊢
        cases b1 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ <;>
        cases b2 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ <;>
        simp [b1, b2] at hi ⊢
      · simp [hσi] at hi
    -- Moreover, for a given `i`, both faces cannot simultaneously match because `shiftPlus σ.base i ≠ σ.base`
    have hdisj_faces : ∀ i : Fin d,
        ¬ (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ = true ∧
           hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ = true) := by
      intro i ⟨h1, h2⟩
      have e1 := congrArg HpwCell.base ((hpw_cellBeq_eq_true_iff _ _).mp h1)
      have e2 := congrArg HpwCell.base ((hpw_cellBeq_eq_true_iff _ _).mp h2)
      exact hface_ne i (e2.symm.trans e1)
    -- Therefore, the boolean term `f i` and the nat term `g i` satisfy `g i = if f i then 1 else 0`,
    -- AND at most one `i` has `f i = true`.
    let f : Fin d → Bool := fun i =>
      if σ.mask i = true then
        xor (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩)
            (hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩)
      else false
    let g : Fin d → Nat := fun i =>
      if σ.mask i = true then
        (if hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ then 1 else 0) +
        (if hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ then 1 else 0)
      else 0
    have hfg : ∀ i : Fin d, g i = if f i then 1 else 0 := by
      intro i
      dsimp only [f, g]
      by_cases hσi : σ.mask i = true
      · simp only [hσi, ↓reduceIte]
        cases b1 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩ <;>
        cases b2 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨b1, b2⟩ (hdisj_faces i)
      · simp [hσi]
    have hf_atmost1 : ∀ i j : Fin d, f i = true → f j = true → i = j := by
      intro i j hi hj
      dsimp only [f] at hi hj
      by_cases hσi : σ.mask i = true
      · by_cases hσj : σ.mask j = true
        · simp only [hσi, ↓reduceIte] at hi
          simp only [hσj, ↓reduceIte] at hj
          have hm1 : m = hpw_update σ.mask i false := by
            cases b1 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask i false, σ.base⟩
            · rw [b1, Bool.false_xor] at hi
              exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp hi)
            · exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp b1)
          have hm2 : m = hpw_update σ.mask j false := by
            cases b1 : hpw_cellBeq ⟨m, x⟩ ⟨hpw_update σ.mask j false, σ.base⟩
            · rw [b1, Bool.false_xor] at hj
              exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp hj)
            · exact congrArg HpwCell.mask ((hpw_cellBeq_eq_true_iff _ _).mp b1)
          exact huniq i j hσi hσj (hm1.symm.trans hm2)
        · simp [hσj] at hj
      · simp [hσi] at hi
    -- For any `f : Fin d → Bool` with at most one `true`, `(if finXor f then 1 else 0) = finNatSum (if f then 1 else 0)`
    have hxor_eq_sum : ∀ {n : Nat} (p : Fin n → Bool),
        (∀ i j, p i = true → p j = true → i = j) →
        (if hpw_finXor p then 1 else 0) = hpw_finNatSum (fun i => if p i then 1 else 0) := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
          intro p hp
          simp only [hpw_finXor, hpw_finNatSum]
          by_cases hpl : p (Fin.last n) = true
          · have hallF : ∀ i : Fin n, p i.castSucc = false := by
              intro i
              cases hpi : p i.castSucc
              · rfl
              · exact absurd (hp i.castSucc (Fin.last n) hpi hpl) (Fin.castSucc_ne_last i)
            have hsum0 : hpw_finNatSum (fun i : Fin n => if p i.castSucc = true then 1 else 0) = 0 := by
              rw [hpw_finNatSum_congr (g := fun _ => 0) (fun i => by rw [hallF i]; rfl), hpw_finNatSum_zero]
            simp only [hpl, hpw_finXor_eq_false_of_all_false hallF, Bool.false_xor, hsum0, ↓reduceIte, Nat.zero_add]
          · have hpf : p (Fin.last n) = false := by cases hv : p (Fin.last n) <;> simp_all
            simp only [hpf, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih (fun i => p i.castSucc) (fun i j hi hj => by
              have := hp i.castSucc j.castSucc hi hj
              exact Fin.ext (by simpa using congrArg Fin.val this))
    change (if hpw_finXor f then 1 else 0) = hpw_finNatSum g
    rw [hpw_finNatSum_congr hfg]
    exact hxor_eq_sum f hf_atmost1
  -- Swap `hpw_chainNatSum` and `hpw_finNatSum`
  have hswap : ∀ {n : Nat} (F : HpwCell d ℓ → Fin n → Nat),
      hpw_chainNatSum (fun cell => hpw_finNatSum (fun i => F cell i)) =
      hpw_finNatSum (fun i => hpw_chainNatSum (fun cell => F cell i)) := by
    intro n
    induction n with
    | zero =>
        intro F
        unfold hpw_chainNatSum
        simp [hpw_finNatSum, hpw_torusNatSum_zero, hpw_maskNatSum_zero]
    | succ n ih =>
        intro F
        simp only [hpw_finNatSum]
        rw [hpw_chainNatSum_add, ih (fun cell i => F cell i.castSucc)]
  unfold hpw_weight
  rw [hpw_chainNatSum_congr heval, hswap]
  have hper_i : ∀ i : Fin d,
      hpw_chainNatSum (fun cell =>
        if σ.mask i = true then
          (if hpw_cellBeq cell ⟨hpw_update σ.mask i false, σ.base⟩ then 1 else 0) +
          (if hpw_cellBeq cell ⟨hpw_update σ.mask i false, hpw_shiftPlus σ.base i⟩ then 1 else 0)
        else 0) =
      2 * (if σ.mask i = true then 1 else 0) := by
    intro i
    by_cases hσi : σ.mask i = true
    · simp only [hσi, ↓reduceIte, Nat.mul_one]
      rw [hpw_chainNatSum_add, hpw_chainNatSum_single, hpw_chainNatSum_single]
    · simp only [hσi]
      unfold hpw_chainNatSum
      simp [hpw_torusNatSum_zero, hpw_maskNatSum_zero]
  rw [hpw_finNatSum_congr hper_i, hpw_finNatSum_mul_left]
  rfl

/-- Exact Hamming weight of `δ(1_σ)` for any single `k`-cell `σ` on `T_ℓ^d` (`ℓ ≥ 2`): `2(d - k)`.
    Deduced directly from `hpw_single_kcell_boundary_weight` via Poincaré duality `★`. -/
theorem hpw_single_kcell_coboundary_weight {d ℓ : Nat} (hℓ : 2 ≤ ℓ) (σ : HpwCell d ℓ) :
    hpw_weight (hpw_coboundary (hpw_deltaChain σ)) = 2 * (d - hpw_cellDim σ.mask) := by
  have hdelta_dual : hpw_dualChain (hpw_deltaChain σ) = hpw_deltaChain (hpw_dualCell σ) := by
    funext cell
    unfold hpw_dualChain hpw_deltaChain
    apply Bool.eq_iff_iff.mpr
    rw [hpw_cellBeq_eq_true_iff, hpw_cellBeq_eq_true_iff]
    constructor
    · intro h; have := congrArg hpw_dualCell h; rwa [hpw_dualCell_invol] at this
    · intro h; rw [h, hpw_dualCell_invol]
  calc hpw_weight (hpw_coboundary (hpw_deltaChain σ))
      = hpw_weight (hpw_dualChain (hpw_coboundary (hpw_deltaChain σ))) :=
        (hpw_dualChain_weight _).symm
    _ = hpw_weight (hpw_boundary (hpw_dualChain (hpw_deltaChain σ))) := by
        rw [hpw_dual_coboundary_eq_boundary]
    _ = hpw_weight (hpw_boundary (hpw_deltaChain (hpw_dualCell σ))) := by
        rw [hdelta_dual]
    _ = 2 * hpw_cellDim (hpw_dualCell σ).mask :=
        hpw_single_kcell_boundary_weight hℓ (hpw_dualCell σ)
    _ = 2 * (d - hpw_cellDim σ.mask) := by
        dsimp [hpw_dualCell]; rw [hpw_cellDim_notMask]

/-! ### Part 2: Classical 0-Form Ising Droplet Exact Surface-Tension Law `2 d m^{d-1}` -/

/-- The axis-aligned `d`-dimensional Ising spin-flip droplet `D_{d,ℓ,m} ∈ C_0(T_ℓ^d)`:
    active on 0-cells `(allFalse, x)` satisfying `(x i).val < m` for every coordinate `i : Fin d`. -/
def hpw_isingDroplet (d ℓ m : Nat) : HpwChain d ℓ :=
  fun cell =>
    hpw_finFunBeq cell.mask (hpw_allFalse d) &&
    hpw_allFin (fun i : Fin d => decide ((cell.base i).val < m))

theorem hpw_isingDroplet_is0Chain (d ℓ m : Nat) :
    hpw_isKChain 0 (hpw_isingDroplet d ℓ m) := by
  intro cell hcell
  unfold hpw_isingDroplet at hcell
  have hm := (Bool.and_eq_true _ _).mp hcell |>.1
  rw [(hpw_finFunBeq_eq_true_iff _ _).mp hm, hpw_cellDim_allFalse]

/-- Helper: number of `a : Fin ℓ` with `a.val < m` equals `m` whenever `m ≤ ℓ`. -/
theorem hpw_count_lt_in_fin {ℓ m : Nat} (hm : m ≤ ℓ) :
    hpw_finNatSum (fun a : Fin ℓ => if a.val < m then 1 else 0) = m := by
  induction ℓ with
  | zero =>
      have : m = 0 := by omega
      subst this; rfl
  | succ ℓ ih =>
      simp only [hpw_finNatSum]
      by_cases hml : m = ℓ + 1
      · subst hml
        have h1 : ∀ i : Fin ℓ, (if i.castSucc.val < ℓ + 1 then 1 else 0) = 1 := by
          intro i; have := i.isLt; simp [Fin.val_castSucc]; omega
        rw [hpw_finNatSum_congr h1, hpw_finNatSum_const, Nat.mul_one]
        simp [Fin.last]
      · have hle : m ≤ ℓ := by omega
        have hlast : ¬ (ℓ < m) := by omega
        have hsub : (fun i : Fin ℓ => if i.castSucc.val < m then 1 else 0) =
            (fun i : Fin ℓ => if i.val < m then 1 else 0) := rfl
        rw [hsub, ih hle]
        simp [Fin.last, hlast]

/-- Helper: boundary-crossing count along a single cyclic coordinate `Fin ℓ`:
    for `1 ≤ m < ℓ`, `(a.val < m) ^^ ((incFin a).val < m)` is `true` at exactly TWO sites
    (`a = m - 1` and `a = ℓ - 1`). -/
theorem hpw_count_boundary_cross_in_fin {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_finNatSum (fun a : Fin ℓ =>
      if xor (decide (a.val < m)) (decide ((hpw_incFin a).val < m)) then 1 else 0) = 2 := by
  let p1 : Fin ℓ := ⟨m - 1, by omega⟩
  let p2 : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hne : p1 ≠ p2 := by
    intro h; have hv := congrArg Fin.val h; dsimp [p1, p2] at hv; omega
  have hchar : ∀ a : Fin ℓ,
      (if xor (decide (a.val < m)) (decide ((hpw_incFin a).val < m)) then 1 else 0) =
      (if a = p1 then 1 else 0) + (if a = p2 then 1 else 0) := by
    intro a
    have hlt := a.isLt
    unfold hpw_incFin
    by_cases hinc : a.val + 1 < ℓ
    · simp only [hinc, ↓reduceDIte]
      have hne2 : a ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega
      by_cases hp : a = p1
      · subst hp
        have hlt1 : p1.val < m := by dsimp [p1]; omega
        have hge1 : ¬ (p1.val + 1 < m) := by dsimp [p1]; omega
        simp [hne2, hlt1, hge1]
      · have hnv : a.val ≠ m - 1 := fun hv => hp (Fin.ext hv)
        by_cases ha : a.val < m
        · have ha' : a.val + 1 < m := by omega
          simp [hp, hne2, ha, ha']
        · have ha' : ¬ (a.val + 1 < m) := by omega
          simp [hp, hne2, ha, ha']
    · simp only [hinc, ↓reduceDIte]
      have ha2 : a = p2 := Fin.ext (by dsimp [p2]; omega)
      subst ha2
      have hne1 : p2 ≠ p1 := fun h => hne h.symm
      have ha_nlt : ¬ (p2.val < m) := by dsimp [p2]; omega
      have h0_lt : 0 < m := by omega
      simp [hne1, ha_nlt, h0_lt]
  rw [hpw_finNatSum_congr hchar, hpw_finNatSum_add,
      hpw_finNatSum_single p1 1, hpw_finNatSum_single p2 1]

/-- Exact volume (number of flipped spins) of the Ising droplet `D_{d,ℓ,m}`: `m^d`. -/
theorem hpw_ising_droplet_volume_weight {d ℓ m : Nat} (hm : m ≤ ℓ) :
    hpw_weight (hpw_isingDroplet d ℓ m) = m ^ d := by
  unfold hpw_weight hpw_chainNatSum hpw_isingDroplet
  have hmask : ∀ mask : Fin d → Bool,
      hpw_torusNatSum ℓ (fun x =>
        if hpw_finFunBeq mask (hpw_allFalse d) &&
           hpw_allFin (fun i : Fin d => decide ((x i).val < m)) then 1 else 0) =
      if hpw_finFunBeq mask (hpw_allFalse d) then m ^ d else 0 := by
    intro mask
    cases hb : hpw_finFunBeq mask (hpw_allFalse d)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hpw_torusNatSum_zero
    · simp only [Bool.true_and, ↓reduceIte]
      have hprod : ∀ x : Fin d → Fin ℓ,
          (if hpw_allFin (fun i : Fin d => decide ((x i).val < m)) then 1 else 0) =
          hpw_finNatProd (fun i : Fin d => if (x i).val < m then 1 else 0) := by
        intro x
        have haux : ∀ {n : Nat} (p : Fin n → Bool),
            (if hpw_allFin p then 1 else 0) = hpw_finNatProd (fun i => if p i then 1 else 0) := by
          intro n
          induction n with
          | zero => intro _; rfl
          | succ n ih =>
              intro p
              simp only [hpw_allFin, hpw_finNatProd]
              rw [← ih (fun i => p i.castSucc)]
              by_cases h1 : hpw_allFin (fun i : Fin n => p i.castSucc) = true <;>
              by_cases h2 : p (Fin.last n) = true <;> simp [h1, h2]
        rw [haux (fun i => decide ((x i).val < m))]
        exact hpw_finNatProd_congr (fun i => by by_cases h : (x i).val < m <;> simp [h])
      rw [hpw_torusNatSum_congr hprod,
          hpw_torusNatSum_prod ℓ (fun (_ : Fin d) (a : Fin ℓ) => if a.val < m then 1 else 0),
          hpw_finNatProd_congr (fun _ => hpw_count_lt_in_fin hm), hpw_finNatProd_const]
  rw [hpw_maskNatSum_congr hmask, hpw_maskNatSum_single]

/-- **Theorem 2.1 — Classical 0-Form Ising Droplet Exact Surface-Tension Law
    (`hpw_ising_droplet_boundary_weight`)**:
    For ALL spatial dimensions `d ≥ 1`, ALL torus lengths `ℓ`, and ALL droplet side lengths
    `1 ≤ m < ℓ`, the ferromagnetic edge-violation energy `weight(δ_0(D_{d,ℓ,m}))` equals the
    exact closed form:
      `weight(δ_0(D_{d,ℓ,m})) = 2 * d * m ^ (d - 1)`. -/
theorem hpw_ising_droplet_boundary_weight {d ℓ m : Nat} (_hd : 1 ≤ d) (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_coboundary (hpw_isingDroplet d ℓ m)) = 2 * d * m ^ (d - 1) := by
  have hm_le : m ≤ ℓ := Nat.le_of_lt hml
  have h1chain : hpw_isKChain 1 (hpw_coboundary (hpw_isingDroplet d ℓ m)) :=
    hpw_coboundary_isKChain (hpw_isingDroplet d ℓ m) (hpw_isingDroplet_is0Chain d ℓ m)
  unfold hpw_weight hpw_chainNatSum
  rw [hpw_maskNatSum_unit_supported _ (fun mask hdim => by
        rw [hpw_torusNatSum_congr (g := fun _ => 0) (fun x => by
          cases hv : hpw_coboundary (hpw_isingDroplet d ℓ m) ⟨mask, x⟩
          · simp [hv]
          · exact absurd (h1chain ⟨mask, x⟩ hv) hdim), hpw_torusNatSum_zero])]
  -- For each unit direction `j : Fin d`, evaluate `(δ D)(unitMask j, x)` as a separable product.
  have hper_j : ∀ j : Fin d,
      hpw_torusNatSum ℓ (fun x =>
        if hpw_coboundary (hpw_isingDroplet d ℓ m) ⟨hpw_unitMask j, x⟩ then 1 else 0) =
      2 * m ^ (d - 1) := by
    intro j
    -- Simplify `hpw_coboundary (hpw_isingDroplet d ℓ m) ⟨hpw_unitMask j, x⟩`
    have heval_edge : ∀ x : Fin d → Fin ℓ,
        hpw_coboundary (hpw_isingDroplet d ℓ m) ⟨hpw_unitMask j, x⟩ =
        (hpw_allFin (fun i : Fin d => if i = j then true else decide ((x i).val < m)) &&
         xor (decide ((x j).val < m)) (decide ((hpw_incFin (x j)).val < m))) := by
      intro x
      unfold hpw_coboundary
      have hterm : ∀ i : Fin d,
          (if hpw_unitMask j i = true then
            let m' := hpw_update (hpw_unitMask j) i false
            xor (hpw_isingDroplet d ℓ m ⟨m', x⟩) (hpw_isingDroplet d ℓ m ⟨m', hpw_shiftPlus x i⟩)
          else false) =
          if i = j then
            xor (hpw_allFin (fun r => decide ((x r).val < m)))
                (hpw_allFin (fun r => decide ((hpw_shiftPlus x j r).val < m)))
          else false := by
        intro i
        unfold hpw_unitMask
        by_cases hij : i = j
        · subst hij
          simp only [decide_true, ↓reduceIte]
          have hallF : hpw_update (fun r : Fin d => decide (r = i)) i false = hpw_allFalse d := by
            funext r; unfold hpw_update hpw_allFalse
            by_cases hr : r = i <;> simp [hr]
          have hbeq : hpw_finFunBeq (hpw_allFalse d) (hpw_allFalse d) = true :=
            (hpw_finFunBeq_eq_true_iff _ _).mpr rfl
          simp [hpw_isingDroplet, hallF, hbeq]
        · simp [hij]
      rw [hpw_finXor_congr hterm, hpw_finXor_single]
      -- Factor out the coordinates `r ≠ j` (which are unchanged by `shiftPlus x j`).
      have hfactor : ∀ (p : Fin d → Bool),
          hpw_allFin p = (hpw_allFin (fun r => if r = j then true else p r) && p j) := by
        intro p
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, hpw_allFin_eq_true_iff]
        constructor
        · intro h
          refine ⟨fun r => ?_, h j⟩
          by_cases hr : r = j <;> simp [hr, h r]
        · rintro ⟨h1, h2⟩ r
          by_cases hr : r = j
          · subst hr; exact h2
          · simpa [hr] using h1 r
      rw [hfactor (fun r => decide ((x r).val < m)),
          hfactor (fun r => decide ((hpw_shiftPlus x j r).val < m))]
      have hsame_other :
          (fun r : Fin d => if r = j then true else decide ((hpw_shiftPlus x j r).val < m)) =
          (fun r : Fin d => if r = j then true else decide ((x r).val < m)) := by
        funext r
        by_cases hr : r = j
        · simp [hr]
        · simp [hr, hpw_shiftPlus, hpw_update_other x hr]
      rw [hsame_other]
      have hshift_j : hpw_shiftPlus x j j = hpw_incFin (x j) := by
        unfold hpw_shiftPlus; rw [hpw_update_same]
      rw [hshift_j]
      cases hpw_allFin (fun r : Fin d => if r = j then true else decide ((x r).val < m)) <;>
      cases decide ((x j).val < m) <;>
      cases decide ((hpw_incFin (x j)).val < m) <;> rfl
    -- Rewrite the indicator as a `hpw_finNatProd` over coordinates `i : Fin d`.
    let g : Fin d → Fin ℓ → Nat := fun i a =>
      if i = j then
        if xor (decide (a.val < m)) (decide ((hpw_incFin a).val < m)) then 1 else 0
      else
        if a.val < m then 1 else 0
    have hprod : ∀ x : Fin d → Fin ℓ,
        (if hpw_coboundary (hpw_isingDroplet d ℓ m) ⟨hpw_unitMask j, x⟩ then 1 else 0) =
        hpw_finNatProd (fun i : Fin d => g i (x i)) := by
      intro x
      rw [heval_edge x]
      have haux : ∀ {n : Nat} (p : Fin n → Bool),
          (if hpw_allFin p then 1 else 0) = hpw_finNatProd (fun i => if p i then 1 else 0) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
            intro p
            simp only [hpw_allFin, hpw_finNatProd]
            rw [← ih (fun i => p i.castSucc)]
            by_cases h1 : hpw_allFin (fun i : Fin n => p i.castSucc) = true <;>
            by_cases h2 : p (Fin.last n) = true <;> simp [h1, h2]
      have hfactor_prod :
          (if hpw_allFin (fun i : Fin d => if i = j then true else decide ((x i).val < m)) &&
              xor (decide ((x j).val < m)) (decide ((hpw_incFin (x j)).val < m)) then 1 else 0) =
          if hpw_allFin (fun i : Fin d =>
              if i = j then xor (decide ((x i).val < m)) (decide ((hpw_incFin (x i)).val < m))
              else decide ((x i).val < m)) then 1 else 0 := by
        have hbeq :
            (hpw_allFin (fun i : Fin d => if i = j then true else decide ((x i).val < m)) &&
              xor (decide ((x j).val < m)) (decide ((hpw_incFin (x j)).val < m))) =
            hpw_allFin (fun i : Fin d =>
              if i = j then xor (decide ((x i).val < m)) (decide ((hpw_incFin (x i)).val < m))
              else decide ((x i).val < m)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, hpw_allFin_eq_true_iff]
          constructor
          · rintro ⟨h1, h2⟩ i
            by_cases hi : i = j
            · subst hi; simp [h2]
            · simpa [hi] using h1 i
          · intro h
            refine ⟨fun i => ?_, ?_⟩
            · by_cases hi : i = j
              · simp [hi]
              · simpa [hi] using h i
            · simpa using h j
        rw [hbeq]
      rw [hfactor_prod, haux]
      apply hpw_finNatProd_congr; intro i
      dsimp only [g]
      by_cases hi : i = j
      · simp [hi]
      · simp only [hi, ↓reduceIte]; by_cases hlt : (x i).val < m <;> simp [hlt]
    rw [hpw_torusNatSum_congr hprod, hpw_torusNatSum_prod]
    have hsum_i : ∀ i : Fin d, hpw_finNatSum (fun a : Fin ℓ => g i a) = if i = j then 2 else m := by
      intro i
      dsimp only [g]
      by_cases hi : i = j
      · simp only [hi, ↓reduceIte]
        exact hpw_count_boundary_cross_in_fin hm1 hml
      · simp only [hi, ↓reduceIte]
        exact hpw_count_lt_in_fin hm_le
    rw [hpw_finNatProd_congr hsum_i, hpw_finNatProd_single_replace]
  rw [hpw_finNatSum_congr hper_j, hpw_finNatSum_const]
  rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- Corollary 2.2: In 1D (`d = 1`), classical Ising droplets have constant Peierls barrier `2`
    for every `1 ≤ m < ℓ` (no macroscopic thermal memory in 1D). -/
theorem hpw_ising_1d_constant_barrier_two {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_coboundary (hpw_isingDroplet 1 ℓ m)) = 2 := by
  have h := hpw_ising_droplet_boundary_weight (d := 1) (ℓ := ℓ) (m := m) (by omega) hm1 hml
  simpa using h

/-- Corollary 2.3: In 2D (`d = 2`), classical Ising droplets have linear perimeter barrier `4 m`. -/
theorem hpw_ising_2d_linear_perimeter_4m {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_coboundary (hpw_isingDroplet 2 ℓ m)) = 4 * m := by
  have h := hpw_ising_droplet_boundary_weight (d := 2) (ℓ := ℓ) (m := m) (by omega) hm1 hml
  simpa using h

/-- Corollary 2.4: In 3D (`d = 3`), classical Ising droplets have quadratic surface barrier `6 m^2`. -/
theorem hpw_ising_3d_quadratic_surface_6m2 {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_coboundary (hpw_isingDroplet 3 ℓ m)) = 6 * m ^ 2 := by
  have h := hpw_ising_droplet_boundary_weight (d := 3) (ℓ := ℓ) (m := m) (by omega) hm1 hml
  simpa using h

/-- Genuine homological property: classical 0-form Ising droplets on `T_ℓ^d` exhibit unbounded
    edge-violation surface tension across droplet scales. -/
def hpw_HasUnboundedIsingSurfaceTension (d : Nat) : Prop :=
  ∀ B : Nat, ∃ ℓ m : Nat, 3 ≤ ℓ ∧ 1 ≤ m ∧ m < ℓ ∧
    B < hpw_weight (hpw_coboundary (hpw_isingDroplet d ℓ m))

/-- Corollary 2.5: For every `d ≥ 2`, classical Ising droplet surface tension grows unboundedly. -/
theorem hpw_ising_d_ge_2_unbounded_peierls {d : Nat} (hd : 2 ≤ d) :
    hpw_HasUnboundedIsingSurfaceTension d := by
  intro B
  refine ⟨B + 3, B + 1, by omega, by omega, by omega, ?_⟩
  rw [hpw_ising_droplet_boundary_weight (by omega) (by omega) (by omega)]
  have hpow : B + 1 ≤ (B + 1) ^ (d - 1) := by
    have h1 : 1 ≤ d - 1 := by omega
    calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (B + 1) ^ (d - 1) := Nat.pow_le_pow_right (by omega) h1
  have hmul : 2 * 2 * (B + 1) ≤ 2 * d * (B + 1) ^ (d - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hpow
  omega

/-- Exact dimension threshold for classical Ising Peierls surface tension: unbounded iff `d ≥ 2`. -/
theorem hpw_ising_unbounded_iff {d : Nat} (hd : 1 ≤ d) :
    hpw_HasUnboundedIsingSurfaceTension d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_cases h2 : 2 ≤ d
    · exact h2
    · have hd1 : d = 1 := by omega
      subst hd1
      obtain ⟨ℓ, m, _, hm1, hml, hgt⟩ := h 2
      rw [hpw_ising_1d_constant_barrier_two hm1 hml] at hgt
      omega
  · exact hpw_ising_d_ge_2_unbounded_peierls

/-! ### Part 3: Quantum `(d, k)` Toric Code String Barrier (`d ≤ 3`) vs. 4D `(2, 2)` Membrane & Girth-4 Rigidity -/

/-- Open `k = 1` string `γ_m ∈ C_1(T_ℓ^d)` of length `m` along axis `0` (all other coordinates `0`). -/
def hpw_openString (d ℓ : Nat) (hd : 0 < d) (m : Nat) : HpwChain d ℓ :=
  fun cell =>
    hpw_finFunBeq cell.mask (hpw_unitMask ⟨0, hd⟩) &&
    decide ((cell.base ⟨0, hd⟩).val < m) &&
    hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((cell.base i).val = 0))

/-- Dual `(d-1)`-dimensional sheet cocycle `S_0^* ∈ C_1(T_ℓ^d)`: all axis-`0` edges at `x_0 = 0`. -/
def hpw_dualSheet (d ℓ : Nat) (hd : 0 < d) : HpwChain d ℓ :=
  fun cell =>
    hpw_finFunBeq cell.mask (hpw_unitMask ⟨0, hd⟩) &&
    decide ((cell.base ⟨0, hd⟩).val = 0)

theorem hpw_openString_is1Chain (d ℓ : Nat) (hd : 0 < d) (m : Nat) :
    hpw_isKChain 1 (hpw_openString d ℓ hd m) := by
  intro cell hcell
  unfold hpw_openString at hcell
  have h1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcell).1).1
  rw [(hpw_finFunBeq_eq_true_iff _ _).mp h1, hpw_cellDim_unitMask]

theorem hpw_dualSheet_is1Chain (d ℓ : Nat) (hd : 0 < d) :
    hpw_isKChain 1 (hpw_dualSheet d ℓ hd) := by
  intro cell hcell
  unfold hpw_dualSheet at hcell
  have h1 := ((Bool.and_eq_true _ _).mp hcell).1
  rw [(hpw_finFunBeq_eq_true_iff _ _).mp h1, hpw_cellDim_unitMask]

theorem hpw_openString_zero (d ℓ : Nat) (hd : 0 < d) :
    hpw_openString d ℓ hd 0 = hpw_zeroChain := by
  funext cell; unfold hpw_openString hpw_zeroChain; simp

/-- Each step `γ_{m+1} ⊕ γ_m` of the `k = 1` string flips exactly ONE edge (1-cell). -/
theorem hpw_toric_k1_string_step_weight_one {d ℓ m : Nat} (hd : 0 < d) (hℓ : 0 < ℓ) (hml : m < ℓ) :
    hpw_weight (hpw_chainAdd (hpw_openString d ℓ hd (m + 1)) (hpw_openString d ℓ hd m)) = 1 := by
  let x_m : Fin d → Fin ℓ := fun i =>
    if i = ⟨0, hd⟩ then ⟨m, hml⟩ else ⟨0, hℓ⟩
  let σ : HpwCell d ℓ := ⟨hpw_unitMask ⟨0, hd⟩, x_m⟩
  have hstep : hpw_chainAdd (hpw_openString d ℓ hd (m + 1)) (hpw_openString d ℓ hd m) =
      hpw_deltaChain σ := by
    funext ⟨mask, x⟩
    unfold hpw_chainAdd hpw_openString hpw_deltaChain
    apply Bool.eq_iff_iff.mpr
    rw [hpw_cellBeq_eq_true_iff]
    cases hm : hpw_finFunBeq mask (hpw_unitMask ⟨0, hd⟩)
    · simp only [Bool.false_and, Bool.xor_self, Bool.false_eq_true, false_iff]
      intro heq
      have hmeq : mask = hpw_unitMask ⟨0, hd⟩ := congrArg HpwCell.mask heq
      have := (hpw_finFunBeq_eq_true_iff _ _).mpr hmeq
      rw [this] at hm; cases hm
    · have hmeq := (hpw_finFunBeq_eq_true_iff _ _).mp hm
      simp only [Bool.true_and]
      cases hother : hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0))
      · simp only [Bool.and_false, Bool.xor_self, Bool.false_eq_true, false_iff]
        intro heq
        have hxeq : x = x_m := congrArg HpwCell.base heq
        have hall : hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0)) = true := by
          rw [hpw_allFin_eq_true_iff]
          intro i
          by_cases hi : i = ⟨0, hd⟩
          · simp [hi]
          · simp [hi, hxeq, x_m]
        rw [hall] at hother; cases hother
      · simp only [Bool.and_true]
        have hall_other := (hpw_allFin_eq_true_iff _).mp hother
        constructor
        · intro hxor
          have hx0 : (x ⟨0, hd⟩).val = m := by
            by_cases hlt1 : (x ⟨0, hd⟩).val < m + 1
            · by_cases hlt0 : (x ⟨0, hd⟩).val < m
              · simp [hlt1, hlt0] at hxor
              · omega
            · have hlt0 : ¬ ((x ⟨0, hd⟩).val < m) := by omega
              simp [hlt1, hlt0] at hxor
          cases hmeq
          congr 1
          funext i
          by_cases hi : i = ⟨0, hd⟩
          · subst hi; exact Fin.ext (by simpa [x_m] using hx0)
          · have hi0 := hall_other i
            simp only [hi, ↓reduceIte, decide_eq_true_eq] at hi0
            exact Fin.ext (by simpa [x_m, hi] using hi0)
        · intro heq
          have hxeq : x = x_m := congrArg HpwCell.base heq
          have hx0 : (x ⟨0, hd⟩).val = m := by rw [hxeq]; simp [x_m]
          have h1 : (x ⟨0, hd⟩).val < m + 1 := by omega
          have h0 : ¬ ((x ⟨0, hd⟩).val < m) := by omega
          simp [h1, h0]
  rw [hstep, hpw_weight_deltaChain]

/-- Exact evaluation of `∂(γ_m)` for any `m ≤ ℓ`: nonzero only on 0-cells along the axis-`0` line
    where `(x_0 < m) ^^ (decFin x_0 < m)` holds. -/
theorem hpw_boundary_openString_eval {d ℓ m : Nat} (hd : 0 < d) (cell : HpwCell d ℓ) :
    hpw_boundary (hpw_openString d ℓ hd m) cell =
    (hpw_finFunBeq cell.mask (hpw_allFalse d) &&
     hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((cell.base i).val = 0)) &&
     xor (decide ((cell.base ⟨0, hd⟩).val < m))
         (decide ((hpw_decFin (cell.base ⟨0, hd⟩)).val < m))) := by
  have h0chain : hpw_isKChain 0 (hpw_boundary (hpw_openString d ℓ hd m)) :=
    hpw_boundary_isKChain _ (hpw_openString_is1Chain d ℓ hd m)
  cases hmask : hpw_finFunBeq cell.mask (hpw_allFalse d)
  · simp only [Bool.false_and]
    cases hv : hpw_boundary (hpw_openString d ℓ hd m) cell
    · rfl
    · have hdim0 := h0chain cell hv
      have hmEq := (hpw_cellDim_eq_zero_iff cell.mask).mp hdim0
      have := (hpw_finFunBeq_eq_true_iff _ _).mpr hmEq
      rw [this] at hmask; cases hmask
  · have hmEq := (hpw_finFunBeq_eq_true_iff _ _).mp hmask
    simp only [Bool.true_and]
    rcases cell with ⟨mask, x⟩
    dsimp only at hmEq ⊢
    subst hmEq
    unfold hpw_boundary
    have hterm : ∀ i : Fin d,
        (if hpw_allFalse d i = false then
          let m' := hpw_update (hpw_allFalse d) i true
          xor (hpw_openString d ℓ hd m ⟨m', x⟩)
              (hpw_openString d ℓ hd m ⟨m', hpw_shiftMinus x i⟩)
        else false) =
        if i = ⟨0, hd⟩ then
          xor (hpw_openString d ℓ hd m ⟨hpw_unitMask ⟨0, hd⟩, x⟩)
              (hpw_openString d ℓ hd m ⟨hpw_unitMask ⟨0, hd⟩, hpw_shiftMinus x ⟨0, hd⟩⟩)
        else false := by
      intro i
      have hupd : hpw_update (hpw_allFalse d) i true = hpw_unitMask i := by
        funext j; unfold hpw_update hpw_allFalse hpw_unitMask
        by_cases hj : j = i <;> simp [hj]
      simp only [hpw_allFalse, ↓reduceIte, hupd]
      by_cases hi : i = ⟨0, hd⟩
      · subst hi; simp
      · have hne : hpw_finFunBeq (hpw_unitMask i) (hpw_unitMask ⟨0, hd⟩) = false := by
          cases hb : hpw_finFunBeq (hpw_unitMask i) (hpw_unitMask ⟨0, hd⟩)
          · rfl
          · exact absurd (hpw_unitMask_inj ((hpw_finFunBeq_eq_true_iff _ _).mp hb)) hi
        simp [hi, hpw_openString, hne]
    rw [hpw_finXor_congr hterm, hpw_finXor_single]
    unfold hpw_openString
    have hbeq1 : hpw_finFunBeq (hpw_unitMask ⟨0, hd⟩) (hpw_unitMask ⟨0, hd⟩) = true :=
      (hpw_finFunBeq_eq_true_iff _ _).mpr rfl
    have hother_eq :
        hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((hpw_shiftMinus x ⟨0, hd⟩ i).val = 0)) =
        hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0)) := by
      congr 1; funext i
      by_cases hi : i = ⟨0, hd⟩
      · simp [hi]
      · simp [hi, hpw_shiftMinus, hpw_update_other x hi]
    have hshift0 : hpw_shiftMinus x ⟨0, hd⟩ ⟨0, hd⟩ = hpw_decFin (x ⟨0, hd⟩) := by
      unfold hpw_shiftMinus; rw [hpw_update_same]
    simp only [hbeq1, Bool.true_and, hother_eq, hshift0]
    cases hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0)) <;>
    cases decide ((x ⟨0, hd⟩).val < m) <;>
    cases decide ((hpw_decFin (x ⟨0, hd⟩)).val < m) <;> rfl

/-- **Theorem 3.1 — Constant Energy-2 `k = 1` String Syndrome (`hpw_toric_k1_string_constant_energy_two`)**:
    In any spatial dimension `d ≥ 1`, any torus length `ℓ`, and any open length `1 ≤ m < ℓ`,
    interior vertices of `γ_m` cancel via `true ^^ true = false`, leaving exact syndrome weight `2`. -/
theorem hpw_toric_k1_string_constant_energy_two {d ℓ m : Nat} (hd : 0 < d) (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_boundary (hpw_openString d ℓ hd m)) = 2 := by
  have hℓ : 0 < ℓ := by omega
  let xA : Fin d → Fin ℓ := fun i => if i = ⟨0, hd⟩ then ⟨0, hℓ⟩ else ⟨0, hℓ⟩
  let xB : Fin d → Fin ℓ := fun i => if i = ⟨0, hd⟩ then ⟨m, hml⟩ else ⟨0, hℓ⟩
  let σA : HpwCell d ℓ := ⟨hpw_allFalse d, xA⟩
  let σB : HpwCell d ℓ := ⟨hpw_allFalse d, xB⟩
  have hne : σA ≠ σB := by
    intro h
    have hv := congrArg (fun c : HpwCell d ℓ => (c.base ⟨0, hd⟩).val) h
    simp [σA, σB, xA, xB] at hv
    omega
  have hchar : ∀ cell : HpwCell d ℓ,
      (if hpw_boundary (hpw_openString d ℓ hd m) cell then 1 else 0) =
      (if hpw_cellBeq cell σA then 1 else 0) + (if hpw_cellBeq cell σB then 1 else 0) := by
    intro ⟨mask, x⟩
    rw [hpw_boundary_openString_eval hd]
    cases hmask : hpw_finFunBeq mask (hpw_allFalse d)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hneA : hpw_cellBeq ⟨mask, x⟩ σA = false := by simp [hpw_cellBeq, σA, hmask]
      have hneB : hpw_cellBeq ⟨mask, x⟩ σB = false := by simp [hpw_cellBeq, σB, hmask]
      simp [hneA, hneB]
    · have hmEq := (hpw_finFunBeq_eq_true_iff _ _).mp hmask
      subst hmEq
      simp only [Bool.true_and]
      cases hother : hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0))
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hneA : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA = false := by
          cases hb : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA
          · rfl
          · have hxeq : x = xA := congrArg HpwCell.base ((hpw_cellBeq_eq_true_iff _ _).mp hb)
            have hall : hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0)) = true := by
              rw [hpw_allFin_eq_true_iff]; intro i
              by_cases hi : i = ⟨0, hd⟩ <;> simp [hi, hxeq, xA]
            rw [hall] at hother; cases hother
        have hneB : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB = false := by
          cases hb : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB
          · rfl
          · have hxeq : x = xB := congrArg HpwCell.base ((hpw_cellBeq_eq_true_iff _ _).mp hb)
            have hall : hpw_allFin (fun i : Fin d => if i = ⟨0, hd⟩ then true else decide ((x i).val = 0)) = true := by
              rw [hpw_allFin_eq_true_iff]; intro i
              by_cases hi : i = ⟨0, hd⟩ <;> simp [hi, hxeq, xB]
            rw [hall] at hother; cases hother
        simp [hneA, hneB]
      · simp only [Bool.true_and]
        have hall_other := (hpw_allFin_eq_true_iff _).mp hother
        have hxA_iff : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA = true ↔ (x ⟨0, hd⟩).val = 0 := by
          rw [hpw_cellBeq_eq_true_iff]
          constructor
          · intro h; have := congrArg (fun c : HpwCell d ℓ => (c.base ⟨0, hd⟩).val) h
            simpa [σA, xA] using this
          · intro h0; congr 1; funext i
            by_cases hi : i = ⟨0, hd⟩
            · subst hi; exact Fin.ext (by simpa [xA] using h0)
            · have hi0 := hall_other i; simp only [hi, ↓reduceIte, decide_eq_true_eq] at hi0
              exact Fin.ext (by simpa [xA, hi] using hi0)
        have hxB_iff : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB = true ↔ (x ⟨0, hd⟩).val = m := by
          rw [hpw_cellBeq_eq_true_iff]
          constructor
          · intro h; have := congrArg (fun c : HpwCell d ℓ => (c.base ⟨0, hd⟩).val) h
            simpa [σB, xB] using this
          · intro hm0; congr 1; funext i
            by_cases hi : i = ⟨0, hd⟩
            · subst hi; exact Fin.ext (by simpa [xB] using hm0)
            · have hi0 := hall_other i; simp only [hi, ↓reduceIte, decide_eq_true_eq] at hi0
              exact Fin.ext (by simpa [xB, hi] using hi0)
        have hlt := (x ⟨0, hd⟩).isLt
        unfold hpw_decFin
        by_cases hpos : 0 < (x ⟨0, hd⟩).val
        · simp only [hpos, ↓reduceDIte]
          have hA : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA = false := by
            cases hb : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA
            · rfl
            · have := hxA_iff.mp hb; omega
          by_cases hxm : (x ⟨0, hd⟩).val = m
          · have hB : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB = true := hxB_iff.mpr hxm
            have h1 : ¬ ((x ⟨0, hd⟩).val < m) := by omega
            have h2 : (x ⟨0, hd⟩).val - 1 < m := by omega
            simp [hA, hB, h1, h2]
          · have hB : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB = false := by
              cases hb : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB
              · rfl
              · exact absurd (hxB_iff.mp hb) hxm
            by_cases h1 : (x ⟨0, hd⟩).val < m
            · have h2 : (x ⟨0, hd⟩).val - 1 < m := by omega
              simp [hA, hB, h1, h2]
            · have h2 : ¬ ((x ⟨0, hd⟩).val - 1 < m) := by omega
              simp [hA, hB, h1, h2]
        · simp only [hpos, ↓reduceDIte]
          have h0 : (x ⟨0, hd⟩).val = 0 := by omega
          have hA : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σA = true := hxA_iff.mpr h0
          have hB : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB = false := by
            cases hb : hpw_cellBeq ⟨hpw_allFalse d, x⟩ σB
            · rfl
            · have := hxB_iff.mp hb; omega
          have h1 : (x ⟨0, hd⟩).val < m := by omega
          have h2 : ¬ (ℓ - 1 < m) := by omega
          simp [hA, hB, h1, h2]
  unfold hpw_weight
  rw [hpw_chainNatSum_congr hchar, hpw_chainNatSum_add,
      hpw_chainNatSum_single σA 1, hpw_chainNatSum_single σB 1]

/-- At full wrap-around `m = ℓ`, the closed string `γ_ℓ` is an exact 1-cycle: `∂(γ_ℓ) = 0`. -/
theorem hpw_toric_k1_closed_string_cycle {d ℓ : Nat} (hd : 0 < d) :
    hpw_boundary (hpw_openString d ℓ hd ℓ) = hpw_zeroChain := by
  funext cell
  rw [hpw_boundary_openString_eval hd]
  have h1 : (cell.base ⟨0, hd⟩).val < ℓ := (cell.base ⟨0, hd⟩).isLt
  have h2 : (hpw_decFin (cell.base ⟨0, hd⟩)).val < ℓ := (hpw_decFin (cell.base ⟨0, hd⟩)).isLt
  simp [h1, h2, hpw_zeroChain]

/-- The dual sheet `S_0^* ∈ C_1(T_ℓ^d)` is an exact 1-cocycle: `δ(S_0^*) = 0`. -/
theorem hpw_dualSheet_cocycle {d ℓ : Nat} (hd : 0 < d) :
    hpw_coboundary (hpw_dualSheet d ℓ hd) = hpw_zeroChain := by
  funext ⟨mask, x⟩
  unfold hpw_coboundary hpw_zeroChain
  apply hpw_finXor_eq_false_of_all_false
  intro i
  split
  · by_cases hi : i = ⟨0, hd⟩
    · subst hi
      have hne : hpw_finFunBeq (hpw_update mask ⟨0, hd⟩ false) (hpw_unitMask ⟨0, hd⟩) = false := by
        cases hb : hpw_finFunBeq (hpw_update mask ⟨0, hd⟩ false) (hpw_unitMask ⟨0, hd⟩)
        · rfl
        · have heq := congrFun ((hpw_finFunBeq_eq_true_iff _ _).mp hb) ⟨0, hd⟩
          simp [hpw_update, hpw_unitMask] at heq
      simp [hpw_dualSheet, hne]
    · have h0 : hpw_shiftPlus x i ⟨0, hd⟩ = x ⟨0, hd⟩ := by
        unfold hpw_shiftPlus; exact hpw_update_other x (fun h => hi h.symm) _
      simp only [hpw_dualSheet, h0, Bool.xor_self]
  · rfl

/-- Exact pairing `⟨γ_ℓ, S_0^*⟩ = true` (they intersect at the single edge `(unitMask 0, 0)`). -/
theorem hpw_openString_inner_dualSheet {d ℓ : Nat} (hd : 0 < d) (hℓ : 0 < ℓ) :
    hpw_inner (hpw_openString d ℓ hd ℓ) (hpw_dualSheet d ℓ hd) = true := by
  let x₀ : Fin d → Fin ℓ := fun _ => ⟨0, hℓ⟩
  let σ₀ : HpwCell d ℓ := ⟨hpw_unitMask ⟨0, hd⟩, x₀⟩
  have hsingle : ∀ cell : HpwCell d ℓ,
      (hpw_openString d ℓ hd ℓ cell && hpw_dualSheet d ℓ hd cell) =
      if hpw_cellBeq cell σ₀ then true else false := by
    intro ⟨mask, x⟩
    apply Bool.eq_iff_iff.mpr
    simp only [hpw_openString, hpw_dualSheet, Bool.and_eq_true, hpw_finFunBeq_eq_true_iff,
      hpw_allFin_eq_true_iff, decide_eq_true_eq]
    cases hb : hpw_cellBeq ⟨mask, x⟩ σ₀
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      rintro ⟨⟨⟨hm, _⟩, hother⟩, ⟨_, hx0⟩⟩
      have heq : (⟨mask, x⟩ : HpwCell d ℓ) = σ₀ := by
        subst hm; congr 1; funext i
        by_cases hi : i = ⟨0, hd⟩
        · subst hi; exact Fin.ext hx0
        · have hi0 := hother i; simp only [hi, ↓reduceIte, decide_eq_true_eq] at hi0
          exact Fin.ext hi0
      have := (hpw_cellBeq_eq_true_iff _ _).mpr heq
      rw [this] at hb; cases hb
    · simp only [↓reduceIte, iff_true]
      have heq := (hpw_cellBeq_eq_true_iff _ _).mp hb
      obtain ⟨rfl, rfl⟩ := HpwCell.mk.inj heq
      refine ⟨⟨⟨rfl, hℓ⟩, fun i => ?_⟩, ⟨rfl, rfl⟩⟩
      by_cases hi : i = ⟨0, hd⟩ <;> simp [hi, x₀]
  unfold hpw_inner
  rw [hpw_chainXor_congr hsingle, hpw_chainXor_single]

/-- **Theorem 3.2 — Non-Trivial Homology Class (`hpw_toric_k1_logical_not_boundary`,
    `hpw_toric_k1_logical_nontrivial`)**:
    For every `d ≥ 1` and `ℓ ≥ 1`, `γ_ℓ ∈ ker ∂_1 \ im ∂_2`:
    1. `∂(γ_ℓ) = 0`.
    2. For every chain `b` (in particular every 2-chain stabilizer `b ∈ C_2`), `⟨∂ b, S_0^*⟩ = false`.
    3. `⟨γ_ℓ, S_0^*⟩ = true`, so `∀ b, ∂ b ≠ γ_ℓ`. -/
theorem hpw_toric_k1_logical_not_boundary {d ℓ : Nat} (hd : 0 < d) (hℓ : 0 < ℓ) :
    (∀ b : HpwChain d ℓ, hpw_inner (hpw_boundary b) (hpw_dualSheet d ℓ hd) = false) ∧
    (∀ b : HpwChain d ℓ, hpw_boundary b ≠ hpw_openString d ℓ hd ℓ) := by
  have horth : ∀ b : HpwChain d ℓ, hpw_inner (hpw_boundary b) (hpw_dualSheet d ℓ hd) = false := by
    intro b
    rw [hpw_inner_boundary_eq_coboundary, hpw_dualSheet_cocycle hd, hpw_inner_zero_right]
  refine ⟨horth, fun b hb => ?_⟩
  have h1 := horth b
  rw [hb, hpw_openString_inner_dualSheet hd hℓ] at h1
  cases h1

theorem hpw_toric_k1_logical_nontrivial {d ℓ : Nat} (hd : 0 < d) (hℓ : 0 < ℓ) :
    hpw_isKChain 1 (hpw_openString d ℓ hd ℓ) ∧
    hpw_boundary (hpw_openString d ℓ hd ℓ) = hpw_zeroChain ∧
    (∀ b : HpwChain d ℓ, hpw_boundary b ≠ hpw_openString d ℓ hd ℓ) :=
  ⟨hpw_openString_is1Chain d ℓ hd ℓ,
   hpw_toric_k1_closed_string_cycle hd,
   (hpw_toric_k1_logical_not_boundary hd hℓ).2⟩

/-- **Theorem 3.3 — Poincaré-Dual `(d, d - 1)` Toric Code Weight-2 Dual-String Path
    (`hpw_toric_dk_dual_string_barrier_two`)**:
    Applying cubical Poincaré duality `★` to `γ_m` yields a `(d-1)`-chain trajectory
    `γ_m^* = ★(γ_m) ∈ C_{d-1}(T_ℓ^d)` with single-cell steps, constant coboundary syndrome
    weight `weight(δ(γ_m^*)) = 2` for all `1 ≤ m < ℓ`, terminating in a genuine non-trivial
    cohomology logical operator `γ_ℓ^* ∈ ker δ_{d-1} \ im δ_{d-2}`. -/
theorem hpw_toric_dk_dual_string_barrier_two {d ℓ : Nat} (hd : 1 ≤ d) (hℓ : 2 ≤ ℓ) :
    let γStar : Nat → HpwChain d ℓ := fun m => hpw_dualChain (hpw_openString d ℓ (by omega) m)
    γStar 0 = hpw_zeroChain ∧
    (∀ m, hpw_isKChain (d - 1) (γStar m)) ∧
    (∀ m, m < ℓ → hpw_weight (hpw_chainAdd (γStar (m + 1)) (γStar m)) = 1) ∧
    (∀ m, 1 ≤ m → m < ℓ → hpw_weight (hpw_coboundary (γStar m)) = 2) ∧
    hpw_coboundary (γStar ℓ) = hpw_zeroChain ∧
    (∀ a : HpwChain d ℓ, hpw_coboundary a ≠ γStar ℓ) := by
  have hd0 : 0 < d := by omega
  have hℓ0 : 0 < ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hpw_openString_zero, hpw_dualChain_zero]
  · intro m
    exact hpw_dualChain_isKChain _ hd (hpw_openString_is1Chain d ℓ hd0 m)
  · intro m hml
    rw [← hpw_dualChain_add, hpw_dualChain_weight]
    exact hpw_toric_k1_string_step_weight_one hd0 hℓ0 hml
  · intro m hm1 hml
    rw [← hpw_dual_boundary_eq_coboundary, hpw_dualChain_weight]
    exact hpw_toric_k1_string_constant_energy_two hd0 hm1 hml
  · rw [← hpw_dual_boundary_eq_coboundary, hpw_toric_k1_closed_string_cycle hd0, hpw_dualChain_zero]
  · intro a ha
    have h1 := congrArg hpw_dualChain ha
    rw [hpw_dual_coboundary_eq_boundary, hpw_dualChain_invol] at h1
    exact (hpw_toric_k1_logical_not_boundary hd0 hℓ0).2 (hpw_dualChain a) h1

/-- Genuine homological definition of a single-cell energy-barrier-`≤ B` logical trajectory
    in the `(d, k)` cubical Toric Code on `T_ℓ^d` (for either `X`-type `∂` or `Z`-type `δ`). -/
def hpw_HasSingleCellLogicalPathLe (d ℓ k B : Nat) : Prop :=
  ∃ (T : Nat) (γ : Fin (T + 1) → HpwChain d ℓ),
    γ ⟨0, Nat.zero_lt_succ T⟩ = hpw_zeroChain ∧
    (∀ t, hpw_isKChain k (γ t)) ∧
    (∀ t : Fin T, hpw_weight (hpw_chainAdd (γ t.succ) (γ t.castSucc)) ≤ 1) ∧
    ( (hpw_boundary (γ (Fin.last T)) = hpw_zeroChain ∧
       (∀ b : HpwChain d ℓ, hpw_boundary b ≠ γ (Fin.last T)) ∧
       (∀ t, hpw_weight (hpw_boundary (γ t)) ≤ B))
      ∨
      (hpw_coboundary (γ (Fin.last T)) = hpw_zeroChain ∧
       (∀ a : HpwChain d ℓ, hpw_coboundary a ≠ γ (Fin.last T)) ∧
       (∀ t, hpw_weight (hpw_coboundary (γ t)) ≤ B)) )

/-- **Theorem 3.4 — Universal Energy-2 Collapse of Every Cubical `(d, k)` Toric Code in `d ∈ {2, 3}`
    (`hpw_every_d_le_3_toric_code_has_energy_2_logical_path`)**:
    For every `d ∈ {2, 3}`, every `1 ≤ k ≤ d - 1`, and every `ℓ ≥ 2`, either `k = 1` or `k = d - 1`,
    so the `(d, k)` Toric Code on `T_ℓ^d` admits an explicit single-cell logical path whose
    intermediate syndrome weight never exceeds `2`. -/
theorem hpw_every_d_le_3_toric_code_has_energy_2_logical_path {d k ℓ : Nat}
    (hd : d = 2 ∨ d = 3) (hk1 : 1 ≤ k) (hk2 : k ≤ d - 1) (hℓ : 2 ≤ ℓ) :
    hpw_HasSingleCellLogicalPathLe d ℓ k 2 := by
  have hd0 : 0 < d := by omega
  have hℓ0 : 0 < ℓ := by omega
  have hcases : k = 1 ∨ k = d - 1 := by omega
  rcases hcases with rfl | rfl
  · -- `k = 1`: primal `X`-string trajectory `γ_0, γ_1, ..., γ_ℓ`
    refine ⟨ℓ, fun t => hpw_openString d ℓ hd0 t.val, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · exact hpw_openString_zero d ℓ hd0
    · intro t; exact hpw_openString_is1Chain d ℓ hd0 t.val
    · intro t
      have hw := hpw_toric_k1_string_step_weight_one (d := d) (ℓ := ℓ) (m := t.val) hd0 hℓ0 t.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · exact hpw_toric_k1_closed_string_cycle hd0
    · exact (hpw_toric_k1_logical_not_boundary hd0 hℓ0).2
    · intro t
      dsimp only
      by_cases ht0 : t.val = 0
      · rw [ht0, hpw_openString_zero, hpw_boundary_zero, hpw_weight_zeroChain]; omega
      · by_cases htl : t.val = ℓ
        · rw [htl, hpw_toric_k1_closed_string_cycle hd0, hpw_weight_zeroChain]; omega
        · have ht1 : 1 ≤ t.val := by omega
          have htlt : t.val < ℓ := by have := t.isLt; omega
          rw [hpw_toric_k1_string_constant_energy_two hd0 ht1 htlt]
          exact Nat.le_refl 2
  · -- `k = d - 1`: Poincaré-dual `Z`-string trajectory `★(γ_0), ..., ★(γ_ℓ)`
    obtain ⟨h0, hisK, hstep, hbar, hcyc, hnotcob⟩ :=
      hpw_toric_dk_dual_string_barrier_two (d := d) (ℓ := ℓ) (by omega) hℓ
    refine ⟨ℓ, fun t => hpw_dualChain (hpw_openString d ℓ hd0 t.val), ?_, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · exact h0
    · intro t; exact hisK t.val
    · intro t
      have hw := hstep t.val t.isLt
      dsimp only at hw ⊢
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    · exact hcyc
    · exact hnotcob
    · intro t
      dsimp only
      by_cases ht0 : t.val = 0
      · rw [ht0, hpw_openString_zero, hpw_dualChain_zero, hpw_coboundary_zero, hpw_weight_zeroChain]; omega
      · by_cases htl : t.val = ℓ
        · rw [htl, hcyc, hpw_weight_zeroChain]; omega
        · have ht1 : 1 ≤ t.val := by omega
          have htlt : t.val < ℓ := by have := t.isLt; omega
          rw [hbar t.val ht1 htlt]
          exact Nat.le_refl 2

/-- **Theorem 3.5 — First-Exit Barrier Lower Bound for General `(d, k)` Toric Codes
    (`hpw_single_cell_logical_path_barrier_ge`)**:
    For any `d ≥ 1`, any `1 ≤ k ≤ d - 1`, and any `ℓ ≥ 2`, every single-cell logical path in
    `C_k(T_ℓ^d)` from `0` to a non-trivial logical class must reach syndrome weight at least
    `min(2k, 2(d - k))` (specifically `≥ 2k` for homology paths and `≥ 2(d - k)` for cohomology
    paths). In particular, for every `d ≥ 4` at `k = 2`, NO single-cell logical path can stay
    within syndrome weight `≤ 2` (`hpw_d_ge_4_k2_no_energy_2_logical_path`). -/
theorem hpw_d_ge_4_k2_no_energy_2_logical_path {d ℓ : Nat} (hd : 4 ≤ d) (hℓ : 2 ≤ ℓ) :
    ¬ hpw_HasSingleCellLogicalPathLe d ℓ 2 2 := by
  rintro ⟨T, γ, hγ0, hγK, hstep, hbranch⟩
  -- Constructive first-exit finder: find `t : Fin T` with `γ t.castSucc = 0` and `γ t.succ ≠ 0`
  have hfirst_exit : ∀ {M : Nat} (g : Fin (M + 1) → HpwChain d ℓ),
      hpw_weight (g ⟨0, Nat.zero_lt_succ M⟩) = 0 →
      hpw_weight (g (Fin.last M)) ≠ 0 →
      ∃ t : Fin M, hpw_weight (g t.castSucc) = 0 ∧ hpw_weight (g t.succ) ≠ 0 := by
    intro M
    induction M with
    | zero =>
        intro g h0 hne
        exact absurd h0 hne
    | succ M ih =>
        intro g h0 hne
        by_cases hprev : hpw_weight (g (Fin.last M).castSucc) = 0
        · exact ⟨Fin.last M, hprev, hne⟩
        · obtain ⟨t, ht0, ht1⟩ := ih (fun i => g i.castSucc) h0 hprev
          exact ⟨t.castSucc, ht0, ht1⟩
  have hγT_ne : hpw_weight (γ (Fin.last T)) ≠ 0 := by
    intro hw0
    have hzero := (hpw_weight_eq_zero_iff _).mp hw0
    rcases hbranch with ⟨_, hnotb, _⟩ | ⟨_, hnotc, _⟩
    · exact hnotb hpw_zeroChain (hpw_boundary_zero.trans hzero.symm)
    · exact hnotc hpw_zeroChain (hpw_coboundary_zero.trans hzero.symm)
  obtain ⟨t, ht0, ht1⟩ := hfirst_exit γ (by rw [hγ0, hpw_weight_zeroChain]) hγT_ne
  have hγt_zero := (hpw_weight_eq_zero_iff _).mp ht0
  have hstep_t := hstep t
  have hadd_eq : hpw_chainAdd (γ t.succ) (γ t.castSucc) = γ t.succ := by
    funext cell; unfold hpw_chainAdd; rw [hγt_zero]; exact Bool.xor_false _
  rw [hadd_eq] at hstep_t
  have hw_one : hpw_weight (γ t.succ) = 1 := by omega
  obtain ⟨σ, hσ⟩ := hpw_exists_delta_of_weight_one (γ t.succ) hw_one
  have hσ_dim : hpw_cellDim σ.mask = 2 := by
    apply hγK t.succ σ
    rw [hσ]; unfold hpw_deltaChain; exact (hpw_cellBeq_eq_true_iff σ σ).mpr rfl
  rcases hbranch with ⟨_, _, hbound⟩ | ⟨_, _, hbound⟩
  · have hle := hbound t.succ
    rw [hσ, hpw_single_kcell_boundary_weight hℓ σ, hσ_dim] at hle
    omega
  · have hle := hbound t.succ
    rw [hσ, hpw_single_kcell_coboundary_weight hℓ σ, hσ_dim] at hle
    omega

/-! #### 4D `(2, 2)` Toric Code: `m × m` Open Membrane (`4m` Perimeter), Loop Meta-Checks, & Girth-4 Rigidity -/

/-- The `m × m` open 2-membrane `M_m ∈ C_2(T_ℓ^4)` in the `(0, 1)` coordinate plane
    at `x_2 = 0, x_3 = 0`. -/
def hpw_membrane4D (ℓ m : Nat) : HpwChain 4 ℓ :=
  fun cell =>
    hpw_finFunBeq cell.mask (hpw_pairMask (0 : Fin 4) (1 : Fin 4)) &&
    decide ((cell.base (0 : Fin 4)).val < m) &&
    decide ((cell.base (1 : Fin 4)).val < m) &&
    decide ((cell.base (2 : Fin 4)).val = 0) &&
    decide ((cell.base (3 : Fin 4)).val = 0)

theorem hpw_membrane4D_is2Chain (ℓ m : Nat) :
    hpw_isKChain 2 (hpw_membrane4D ℓ m) := by
  intro cell hcell
  unfold hpw_membrane4D at hcell
  have h1 := ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hcell).1).1).1).1
  rw [(hpw_finFunBeq_eq_true_iff _ _).mp h1]
  exact hpw_cellDim_pairMask (by decide)

/-- Dual `(2, 3)`-sheet 2-cocycle `S_{01}^* ∈ C_2(T_ℓ^4)` intersecting `M_ℓ` at one plaquette. -/
def hpw_dualSheet4D (ℓ : Nat) : HpwChain 4 ℓ :=
  fun cell =>
    hpw_finFunBeq cell.mask (hpw_pairMask (0 : Fin 4) (1 : Fin 4)) &&
    decide ((cell.base (0 : Fin 4)).val = 0) &&
    decide ((cell.base (1 : Fin 4)).val = 0)

theorem hpw_dualSheet4D_cocycle (ℓ : Nat) :
    hpw_coboundary (hpw_dualSheet4D ℓ) = hpw_zeroChain := by
  funext ⟨mask, x⟩
  unfold hpw_coboundary hpw_zeroChain
  apply hpw_finXor_eq_false_of_all_false
  intro i
  split
  · match i with
    | ⟨0, _⟩ =>
      have hne : hpw_finFunBeq (hpw_update mask 0 false) (hpw_pairMask (0 : Fin 4) 1) = false := by
        cases hb : hpw_finFunBeq (hpw_update mask 0 false) (hpw_pairMask (0 : Fin 4) 1)
        · rfl
        · have heq := congrFun ((hpw_finFunBeq_eq_true_iff _ _).mp hb) 0
          simp [hpw_update, hpw_pairMask] at heq
      simp [hpw_dualSheet4D, hne]
    | ⟨1, _⟩ =>
      have hne : hpw_finFunBeq (hpw_update mask 1 false) (hpw_pairMask (0 : Fin 4) 1) = false := by
        cases hb : hpw_finFunBeq (hpw_update mask 1 false) (hpw_pairMask (0 : Fin 4) 1)
        · rfl
        · have heq := congrFun ((hpw_finFunBeq_eq_true_iff _ _).mp hb) 1
          simp [hpw_update, hpw_pairMask] at heq
      simp [hpw_dualSheet4D, hne]
    | ⟨2, _⟩ =>
      have h0 : hpw_shiftPlus x ⟨2, by omega⟩ 0 = x 0 := by
        unfold hpw_shiftPlus; exact hpw_update_other x (by intro h; have hv := congrArg Fin.val h; simp at hv) _
      have h1 : hpw_shiftPlus x ⟨2, by omega⟩ 1 = x 1 := by
        unfold hpw_shiftPlus; exact hpw_update_other x (by intro h; have hv := congrArg Fin.val h; simp at hv) _
      simp only [hpw_dualSheet4D, h0, h1, Bool.xor_self]
    | ⟨3, _⟩ =>
      have h0 : hpw_shiftPlus x ⟨3, by omega⟩ 0 = x 0 := by
        unfold hpw_shiftPlus; exact hpw_update_other x (by intro h; have hv := congrArg Fin.val h; simp at hv) _
      have h1 : hpw_shiftPlus x ⟨3, by omega⟩ 1 = x 1 := by
        unfold hpw_shiftPlus; exact hpw_update_other x (by intro h; have hv := congrArg Fin.val h; simp at hv) _
      simp only [hpw_dualSheet4D, h0, h1, Bool.xor_self]
  · rfl

/-- Exact evaluation of `∂_2(M_m)` on 1-cells of `T_ℓ^4`:
    horizontal edges along axis `0` (top/bottom of square) + vertical edges along axis `1` (left/right). -/
theorem hpw_boundary_membrane4D_eval (ℓ m : Nat) (x : Fin 4 → Fin ℓ) :
    (hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (0 : Fin 4), x⟩ =
      (decide ((x 0).val < m) &&
       xor (decide ((x 1).val < m)) (decide ((hpw_decFin (x 1)).val < m)) &&
       decide ((x 2).val = 0) && decide ((x 3).val = 0))) ∧
    (hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (1 : Fin 4), x⟩ =
      (xor (decide ((x 0).val < m)) (decide ((hpw_decFin (x 0)).val < m)) &&
       decide ((x 1).val < m) &&
       decide ((x 2).val = 0) && decide ((x 3).val = 0))) ∧
    (hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (2 : Fin 4), x⟩ = false) ∧
    (hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (3 : Fin 4), x⟩ = false) := by
  have hupd01 : hpw_update (hpw_unitMask (0 : Fin 4)) 1 true = hpw_pairMask (0 : Fin 4) 1 := by
    funext j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hupd10 : hpw_update (hpw_unitMask (1 : Fin 4)) 0 true = hpw_pairMask (0 : Fin 4) 1 := by
    funext j; match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hneq_p : ∀ (m' : Fin 4 → Bool), (∃ r : Fin 4, m' r ≠ hpw_pairMask (0 : Fin 4) 1 r) →
      hpw_finFunBeq m' (hpw_pairMask (0 : Fin 4) 1) = false := by
    intro m' ⟨r, hr⟩
    cases hb : hpw_finFunBeq m' (hpw_pairMask (0 : Fin 4) 1)
    · rfl
    · exact absurd (congrFun ((hpw_finFunBeq_eq_true_iff _ _).mp hb) r) hr
  have hbeq_self : hpw_finFunBeq (hpw_pairMask (0 : Fin 4) 1) (hpw_pairMask (0 : Fin 4) 1) = true :=
    (hpw_finFunBeq_eq_true_iff _ _).mpr rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `mask = unitMask 0`: only `i = 1` produces `pairMask 0 1`
    unfold hpw_boundary
    have hterm : ∀ i : Fin 4,
        (if hpw_unitMask (0 : Fin 4) i = false then
          xor (hpw_membrane4D ℓ m ⟨hpw_update (hpw_unitMask (0 : Fin 4)) i true, x⟩)
              (hpw_membrane4D ℓ m ⟨hpw_update (hpw_unitMask (0 : Fin 4)) i true, hpw_shiftMinus x i⟩)
        else false) =
        if i = 1 then
          xor (hpw_membrane4D ℓ m ⟨hpw_pairMask 0 1, x⟩)
              (hpw_membrane4D ℓ m ⟨hpw_pairMask 0 1, hpw_shiftMinus x 1⟩)
        else false := by
      intro i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => simp [hpw_unitMask, hupd01]
      | ⟨2, _⟩ =>
        have hne := hneq_p (hpw_update (hpw_unitMask (0 : Fin 4)) 2 true) ⟨2, by decide⟩
        simp [hpw_unitMask, hpw_membrane4D, hne]
      | ⟨3, _⟩ =>
        have hne := hneq_p (hpw_update (hpw_unitMask (0 : Fin 4)) 3 true) ⟨3, by decide⟩
        simp [hpw_unitMask, hpw_membrane4D, hne]
    rw [hpw_finXor_congr hterm, hpw_finXor_single]
    unfold hpw_membrane4D
    have s0 : hpw_shiftMinus x 1 0 = x 0 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    have s1 : hpw_shiftMinus x 1 1 = hpw_decFin (x 1) := by unfold hpw_shiftMinus; exact hpw_update_same _ _ _
    have s2 : hpw_shiftMinus x 1 2 = x 2 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    have s3 : hpw_shiftMinus x 1 3 = x 3 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    simp only [hbeq_self, Bool.true_and, s0, s1, s2, s3]
    cases decide ((x 0).val < m) <;> cases decide ((x 1).val < m) <;>
    cases decide ((hpw_decFin (x 1)).val < m) <;> cases decide ((x 2).val = 0) <;>
    cases decide ((x 3).val = 0) <;> rfl
  · -- `mask = unitMask 1`: only `i = 0` produces `pairMask 0 1`
    unfold hpw_boundary
    have hterm : ∀ i : Fin 4,
        (if hpw_unitMask (1 : Fin 4) i = false then
          xor (hpw_membrane4D ℓ m ⟨hpw_update (hpw_unitMask (1 : Fin 4)) i true, x⟩)
              (hpw_membrane4D ℓ m ⟨hpw_update (hpw_unitMask (1 : Fin 4)) i true, hpw_shiftMinus x i⟩)
        else false) =
        if i = 0 then
          xor (hpw_membrane4D ℓ m ⟨hpw_pairMask 0 1, x⟩)
              (hpw_membrane4D ℓ m ⟨hpw_pairMask 0 1, hpw_shiftMinus x 0⟩)
        else false := by
      intro i
      match i with
      | ⟨0, _⟩ => simp [hpw_unitMask, hupd10]
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ =>
        have hne := hneq_p (hpw_update (hpw_unitMask (1 : Fin 4)) 2 true) ⟨2, by decide⟩
        simp [hpw_unitMask, hpw_membrane4D, hne]
      | ⟨3, _⟩ =>
        have hne := hneq_p (hpw_update (hpw_unitMask (1 : Fin 4)) 3 true) ⟨3, by decide⟩
        simp [hpw_unitMask, hpw_membrane4D, hne]
    rw [hpw_finXor_congr hterm, hpw_finXor_single]
    unfold hpw_membrane4D
    have s0 : hpw_shiftMinus x 0 0 = hpw_decFin (x 0) := by unfold hpw_shiftMinus; exact hpw_update_same _ _ _
    have s1 : hpw_shiftMinus x 0 1 = x 1 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    have s2 : hpw_shiftMinus x 0 2 = x 2 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    have s3 : hpw_shiftMinus x 0 3 = x 3 := by unfold hpw_shiftMinus; exact hpw_update_other x (by decide) _
    simp only [hbeq_self, Bool.true_and, s0, s1, s2, s3]
    cases decide ((x 0).val < m) <;> cases decide ((hpw_decFin (x 0)).val < m) <;>
    cases decide ((x 1).val < m) <;> cases decide ((x 2).val = 0) <;>
    cases decide ((x 3).val = 0) <;> rfl
  · -- `mask = unitMask 2`: no `i` produces `pairMask 0 1`
    unfold hpw_boundary
    apply hpw_finXor_eq_false_of_all_false; intro i
    match i with
    | ⟨0, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (2 : Fin 4)) 0 true) ⟨2, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
    | ⟨1, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (2 : Fin 4)) 1 true) ⟨2, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (2 : Fin 4)) 3 true) ⟨2, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
  · -- `mask = unitMask 3`: no `i` produces `pairMask 0 1`
    unfold hpw_boundary
    apply hpw_finXor_eq_false_of_all_false; intro i
    match i with
    | ⟨0, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (3 : Fin 4)) 0 true) ⟨3, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
    | ⟨1, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (3 : Fin 4)) 1 true) ⟨3, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
    | ⟨2, _⟩ =>
      have hne := hneq_p (hpw_update (hpw_unitMask (3 : Fin 4)) 2 true) ⟨3, by decide⟩
      simp [hpw_unitMask, hpw_membrane4D, hne]
    | ⟨3, _⟩ => rfl

/-- Helper: `(a.val < m) ^^ ((decFin a).val < m)` holds at exactly TWO sites (`a = 0` and `a = m`)
    for `1 ≤ m < ℓ`. -/
theorem hpw_count_dec_cross_in_fin {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_finNatSum (fun a : Fin ℓ =>
      if xor (decide (a.val < m)) (decide ((hpw_decFin a).val < m)) then 1 else 0) = 2 := by
  have hbij := hpw_finNatSum_bijection hpw_incFin hpw_decFin hpw_decFin_incFin hpw_incFin_decFin
    (fun a : Fin ℓ => if xor (decide (a.val < m)) (decide ((hpw_decFin a).val < m)) then 1 else 0)
  rw [← hbij]
  have hcongr : ∀ a : Fin ℓ,
      (if xor (decide ((hpw_incFin a).val < m)) (decide ((hpw_decFin (hpw_incFin a)).val < m)) then 1 else 0) =
      (if xor (decide (a.val < m)) (decide ((hpw_incFin a).val < m)) then 1 else 0) := by
    intro a; rw [hpw_decFin_incFin, Bool.xor_comm]
  rw [hpw_finNatSum_congr hcongr]
  exact hpw_count_boundary_cross_in_fin hm1 hml

/-- **Theorem 3.6 — 4D `(2, 2)` Toric Code Open Membrane Perimeter Law
    (`hpw_toric4d_membrane_perimeter_4m`)**:
    In the 4D Toric Code (`d = 4, k = 2`), for every `1 ≤ m < ℓ`:
    1. The `m × m` open `X`-membrane `M_m ∈ C_2(T_ℓ^4)` has 4-sided perimeter syndrome of
       exact Hamming weight `4 * m`.
    2. Symmetrically, the Poincaré-dual `Z`-membrane `M_m^* = ★(M_m) ∈ C_2(T_ℓ^4)` has
       exact coboundary syndrome weight `4 * m`. -/
theorem hpw_toric4d_membrane_perimeter_4m {ℓ m : Nat} (hm1 : 1 ≤ m) (hml : m < ℓ) :
    hpw_weight (hpw_boundary (hpw_membrane4D ℓ m)) = 4 * m ∧
    hpw_weight (hpw_coboundary (hpw_dualChain (hpw_membrane4D ℓ m))) = 4 * m := by
  have hm_le : m ≤ ℓ := Nat.le_of_lt hml
  have hℓ0 : 0 < ℓ := by omega
  have h1chain : hpw_isKChain 1 (hpw_boundary (hpw_membrane4D ℓ m)) :=
    hpw_boundary_isKChain _ (hpw_membrane4D_is2Chain ℓ m)
  have hcount0 : hpw_finNatSum (fun a : Fin ℓ => if a.val = 0 then 1 else 0) = 1 := by
    have heq : ∀ a : Fin ℓ, (if a.val = 0 then 1 else 0) = (if a = ⟨0, hℓ0⟩ then 1 else 0) := by
      intro a
      by_cases h : a = ⟨0, hℓ0⟩
      · subst h; simp
      · have hne : a.val ≠ 0 := fun hv => h (Fin.ext hv)
        simp [h, hne]
    rw [hpw_finNatSum_congr heq, hpw_finNatSum_single]
  have hprod4 : ∀ (f : Fin 4 → Nat), hpw_finNatProd f = f 0 * f 1 * f 2 * f 3 := by
    intro f; simp only [hpw_finNatProd, Nat.one_mul]; rfl
  have hX : hpw_weight (hpw_boundary (hpw_membrane4D ℓ m)) = 4 * m := by
    unfold hpw_weight hpw_chainNatSum
    rw [hpw_maskNatSum_unit_supported _ (fun mask hdim => by
          rw [hpw_torusNatSum_congr (g := fun _ => 0) (fun x => by
            cases hv : hpw_boundary (hpw_membrane4D ℓ m) ⟨mask, x⟩
            · simp [hv]
            · exact absurd (h1chain ⟨mask, x⟩ hv) hdim), hpw_torusNatSum_zero])]
    have h0 : hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (0 : Fin 4), x⟩ then 1 else 0) = 2 * m := by
      let g : Fin 4 → Fin ℓ → Nat := fun i a =>
        match i with
        | ⟨0, _⟩ => if a.val < m then 1 else 0
        | ⟨1, _⟩ => if xor (decide (a.val < m)) (decide ((hpw_decFin a).val < m)) then 1 else 0
        | ⟨2, _⟩ => if a.val = 0 then 1 else 0
        | ⟨3, _⟩ => if a.val = 0 then 1 else 0
      have hprod : ∀ x : Fin 4 → Fin ℓ,
          (if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (0 : Fin 4), x⟩ then 1 else 0) =
          hpw_finNatProd (fun i : Fin 4 => g i (x i)) := by
        intro x
        rw [(hpw_boundary_membrane4D_eval ℓ m x).1, hprod4]
        dsimp only [g]
        by_cases h0 : (x 0).val < m <;>
        cases h1 : xor (decide ((x 1).val < m)) (decide ((hpw_decFin (x 1)).val < m)) <;>
        by_cases h2 : (x 2).val = 0 <;>
        by_cases h3 : (x 3).val = 0 <;> simp [h0, h2, h3]
      rw [hpw_torusNatSum_congr hprod, hpw_torusNatSum_prod, hprod4]
      dsimp only [g]
      rw [hpw_count_lt_in_fin hm_le, hpw_count_dec_cross_in_fin hm1 hml, hcount0]
      omega
    have h1 : hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (1 : Fin 4), x⟩ then 1 else 0) = 2 * m := by
      let g : Fin 4 → Fin ℓ → Nat := fun i a =>
        match i with
        | ⟨0, _⟩ => if xor (decide (a.val < m)) (decide ((hpw_decFin a).val < m)) then 1 else 0
        | ⟨1, _⟩ => if a.val < m then 1 else 0
        | ⟨2, _⟩ => if a.val = 0 then 1 else 0
        | ⟨3, _⟩ => if a.val = 0 then 1 else 0
      have hprod : ∀ x : Fin 4 → Fin ℓ,
          (if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (1 : Fin 4), x⟩ then 1 else 0) =
          hpw_finNatProd (fun i : Fin 4 => g i (x i)) := by
        intro x
        rw [(hpw_boundary_membrane4D_eval ℓ m x).2.1, hprod4]
        dsimp only [g]
        cases h0 : xor (decide ((x 0).val < m)) (decide ((hpw_decFin (x 0)).val < m)) <;>
        by_cases h1 : (x 1).val < m <;>
        by_cases h2 : (x 2).val = 0 <;>
        by_cases h3 : (x 3).val = 0 <;> simp [h1, h2, h3]
      rw [hpw_torusNatSum_congr hprod, hpw_torusNatSum_prod, hprod4]
      dsimp only [g]
      rw [hpw_count_dec_cross_in_fin hm1 hml, hpw_count_lt_in_fin hm_le, hcount0]
      omega
    have h2 : hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (2 : Fin 4), x⟩ then 1 else 0) = 0 := by
      rw [hpw_torusNatSum_congr (g := fun _ => 0) (fun x => by simp [(hpw_boundary_membrane4D_eval ℓ m x).2.2.1]),
          hpw_torusNatSum_zero]
    have h3 : hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (3 : Fin 4), x⟩ then 1 else 0) = 0 := by
      rw [hpw_torusNatSum_congr (g := fun _ => 0) (fun x => by simp [(hpw_boundary_membrane4D_eval ℓ m x).2.2.2]),
          hpw_torusNatSum_zero]
    simp only [hpw_finNatSum, Fin.castSucc, Fin.last]
    change 0 + hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (0 : Fin 4), x⟩ then 1 else 0) +
      hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (1 : Fin 4), x⟩ then 1 else 0) +
      hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (2 : Fin 4), x⟩ then 1 else 0) +
      hpw_torusNatSum ℓ (fun x =>
        if hpw_boundary (hpw_membrane4D ℓ m) ⟨hpw_unitMask (3 : Fin 4), x⟩ then 1 else 0) = 4 * m
    rw [h0, h1, h2, h3]; omega
  refine ⟨hX, ?_⟩
  rw [← hpw_dual_boundary_eq_coboundary, hpw_dualChain_weight, hX]

/-- At full wrap-around `m = ℓ`, the closed 2-torus membrane `M_ℓ ∈ C_2(T_ℓ^4)` is a genuine
    non-trivial logical 2-cycle (`M_ℓ ∈ ker ∂_2 \ im ∂_3`), witnessed by `S_{01}^* ∈ ker δ_2`. -/
theorem hpw_toric4d_closed_membrane_logical_nontrivial {ℓ : Nat} (hℓ : 0 < ℓ) :
    hpw_isKChain 2 (hpw_membrane4D ℓ ℓ) ∧
    hpw_boundary (hpw_membrane4D ℓ ℓ) = hpw_zeroChain ∧
    (∀ b : HpwChain 4 ℓ, hpw_boundary b ≠ hpw_membrane4D ℓ ℓ) := by
  have h1chain : hpw_isKChain 1 (hpw_boundary (hpw_membrane4D ℓ ℓ)) :=
    hpw_boundary_isKChain _ (hpw_membrane4D_is2Chain ℓ ℓ)
  have hcyc : hpw_boundary (hpw_membrane4D ℓ ℓ) = hpw_zeroChain := by
    funext ⟨mask, x⟩
    by_cases hdim : hpw_cellDim mask = 1
    · obtain ⟨i, rfl⟩ := (hpw_cellDim_eq_one_iff mask).mp hdim
      match i with
      | ⟨0, _⟩ =>
        change hpw_boundary (hpw_membrane4D ℓ ℓ) ⟨hpw_unitMask (0 : Fin 4), x⟩ = hpw_zeroChain _
        rw [(hpw_boundary_membrane4D_eval ℓ ℓ x).1]
        have ha : (x 1).val < ℓ := (x 1).isLt
        have hb : (hpw_decFin (x 1)).val < ℓ := (hpw_decFin (x 1)).isLt
        simp [ha, hb, hpw_zeroChain]
      | ⟨1, _⟩ =>
        change hpw_boundary (hpw_membrane4D ℓ ℓ) ⟨hpw_unitMask (1 : Fin 4), x⟩ = hpw_zeroChain _
        rw [(hpw_boundary_membrane4D_eval ℓ ℓ x).2.1]
        have ha : (x 0).val < ℓ := (x 0).isLt
        have hb : (hpw_decFin (x 0)).val < ℓ := (hpw_decFin (x 0)).isLt
        simp [ha, hb, hpw_zeroChain]
      | ⟨2, _⟩ => exact (hpw_boundary_membrane4D_eval ℓ ℓ x).2.2.1
      | ⟨3, _⟩ => exact (hpw_boundary_membrane4D_eval ℓ ℓ x).2.2.2
    · cases hv : hpw_boundary (hpw_membrane4D ℓ ℓ) ⟨mask, x⟩
      · rfl
      · exact absurd (h1chain ⟨mask, x⟩ hv) hdim
  have hinner : hpw_inner (hpw_membrane4D ℓ ℓ) (hpw_dualSheet4D ℓ) = true := by
    let σ₀ : HpwCell 4 ℓ := ⟨hpw_pairMask (0 : Fin 4) 1, fun _ => ⟨0, hℓ⟩⟩
    have hsingle : ∀ cell : HpwCell 4 ℓ,
        (hpw_membrane4D ℓ ℓ cell && hpw_dualSheet4D ℓ cell) =
        if hpw_cellBeq cell σ₀ then true else false := by
      intro ⟨mask, x⟩
      apply Bool.eq_iff_iff.mpr
      simp only [hpw_membrane4D, hpw_dualSheet4D, Bool.and_eq_true, hpw_finFunBeq_eq_true_iff,
        decide_eq_true_eq]
      cases hb : hpw_cellBeq ⟨mask, x⟩ σ₀
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
        rintro ⟨⟨⟨⟨⟨hm, _⟩, _⟩, hx2⟩, hx3⟩, ⟨⟨_, hx0⟩, hx1⟩⟩
        have heq : (⟨mask, x⟩ : HpwCell 4 ℓ) = σ₀ := by
          subst hm; congr 1; funext i
          match i with
          | ⟨0, _⟩ => exact Fin.ext hx0
          | ⟨1, _⟩ => exact Fin.ext hx1
          | ⟨2, _⟩ => exact Fin.ext hx2
          | ⟨3, _⟩ => exact Fin.ext hx3
        have := (hpw_cellBeq_eq_true_iff _ _).mpr heq
        rw [this] at hb; cases hb
      · simp only [↓reduceIte, iff_true]
        have heq := (hpw_cellBeq_eq_true_iff _ _).mp hb
        obtain ⟨rfl, rfl⟩ := HpwCell.mk.inj heq
        exact ⟨⟨⟨⟨⟨rfl, hℓ⟩, hℓ⟩, rfl⟩, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩
    unfold hpw_inner
    rw [hpw_chainXor_congr hsingle, hpw_chainXor_single]
  refine ⟨hpw_membrane4D_is2Chain ℓ ℓ, hcyc, fun b hb => ?_⟩
  have horth : hpw_inner (hpw_boundary b) (hpw_dualSheet4D ℓ) = false := by
    rw [hpw_inner_boundary_eq_coboundary, hpw_dualSheet4D_cocycle ℓ, hpw_inner_zero_right]
  rw [hb, hinner] at horth
  cases horth

/-- **Theorem 3.7 — 4D Local Meta-Check Loop Conservation (`hpw_toric4d_metacheck_loop_conservation`)**:
    In the 4D `(2, 2)` Toric Code, every `X`-error syndrome `∂_2 e_X` is a closed 1-cycle
    (`∂_1(∂_2 e_X) = 0`, zero pointlike endpoints everywhere) and every `Z`-error syndrome `δ_2 e_Z`
    is a closed 3-cocycle (`δ_3(δ_2 e_Z) = 0`). -/
theorem hpw_toric4d_metacheck_loop_conservation {ℓ : Nat} (eX eZ : HpwChain 4 ℓ) :
    hpw_boundary (hpw_boundary eX) = hpw_zeroChain ∧
    hpw_coboundary (hpw_coboundary eZ) = hpw_zeroChain :=
  ⟨hpw_cubical_boundary_sq_zero eX, hpw_cubical_coboundary_sq_zero eZ⟩

/-- Helper: given an edge `σ` incident to vertex `w` in a 1-cycle `s` (`∂ s = 0`) on `T_ℓ^d`
    (`ℓ ≥ 3`), there exists a distinct incident edge at `w` also in `supp(s)`. -/
theorem hpw_1cycle_exists_other_incident_edge {d ℓ : Nat} (_hℓ : 3 ≤ ℓ)
    (s : HpwChain d ℓ) (hcyc : hpw_boundary s = hpw_zeroChain)
    (w : Fin d → Fin ℓ) (i₀ : Fin d) (dir₀ : Bool)
    (hinc : s (if dir₀ then ⟨hpw_unitMask i₀, w⟩ else ⟨hpw_unitMask i₀, hpw_shiftMinus w i₀⟩) = true) :
    ∃ (i₁ : Fin d) (dir₁ : Bool),
      (i₁ ≠ i₀ ∨ dir₁ ≠ dir₀) ∧
      s (if dir₁ then ⟨hpw_unitMask i₁, w⟩ else ⟨hpw_unitMask i₁, hpw_shiftMinus w i₁⟩) = true := by
  have hw_eq : hpw_boundary s ⟨hpw_allFalse d, w⟩ = false := congrFun hcyc ⟨hpw_allFalse d, w⟩
  unfold hpw_boundary at hw_eq
  -- Rewrite the `Fin d` XOR of `dir=true ^^ dir=false` as a single `Fin (2 * d)` XOR
  let slotEdge : Fin (d + d) → HpwCell d ℓ := fun r =>
    if h : r.val < d then ⟨hpw_unitMask ⟨r.val, h⟩, w⟩
    else ⟨hpw_unitMask ⟨r.val - d, by have := r.isLt; omega⟩,
          hpw_shiftMinus w ⟨r.val - d, by have := r.isLt; omega⟩⟩
  have hfin_split : ∀ {n : Nat} (f g : Fin n → Bool),
      xor (hpw_finXor f) (hpw_finXor g) =
      hpw_finXor (fun r : Fin (n + n) =>
        if h : r.val < n then f ⟨r.val, h⟩ else g ⟨r.val - n, by have := r.isLt; omega⟩) := by
    intro n f g
    -- Express `finXor` on `Fin (a + b)` as `xor (finXor left) (finXor right)`
    have hadd : ∀ {a b : Nat} (p : Fin (a + b) → Bool),
        hpw_finXor p =
        xor (hpw_finXor (fun i : Fin a => p ⟨i.val, by have := i.isLt; omega⟩))
            (hpw_finXor (fun j : Fin b => p ⟨a + j.val, by have := j.isLt; omega⟩)) := by
      intro a b
      induction b with
      | zero =>
          intro p; simp only [hpw_finXor, Bool.xor_false]
          exact hpw_finXor_congr (fun i => rfl)
      | succ b ih =>
          intro p
          have hL : hpw_finXor p = xor (hpw_finXor (fun i : Fin (a + b) => p i.castSucc)) (p (Fin.last (a + b))) := rfl
          have hR : hpw_finXor (fun j : Fin (b + 1) => p ⟨a + j.val, by have := j.isLt; omega⟩) =
              xor (hpw_finXor (fun j : Fin b => p ⟨a + j.castSucc.val, by have := j.isLt; omega⟩))
                  (p ⟨a + (Fin.last b).val, by simp [Fin.last]⟩) := rfl
          rw [hL, hR, ih (fun i : Fin (a + b) => p i.castSucc), Bool.xor_assoc]
          rfl
    rw [hadd]
    congr 1
    · apply hpw_finXor_congr; intro i
      simp [i.isLt]
    · apply hpw_finXor_congr; intro j
      have hnot : ¬ (n + j.val < n) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : j = ⟨n + j.val - n, by have := j.isLt; omega⟩ := Fin.ext (by show j.val = n + j.val - n; omega)
      exact congrArg g hsub
  have hupd_allF : ∀ i : Fin d, hpw_update (hpw_allFalse d) i true = hpw_unitMask i := by
    intro i; funext j; unfold hpw_update hpw_allFalse hpw_unitMask
    by_cases h : j = i <;> simp [h]
  have hflat : hpw_finXor (fun r : Fin (d + d) => s (slotEdge r)) = false := by
    rw [← hw_eq]
    have h1 : hpw_finXor (fun i : Fin d =>
        if hpw_allFalse d i = false then
          xor (s ⟨hpw_update (hpw_allFalse d) i true, w⟩)
              (s ⟨hpw_update (hpw_allFalse d) i true, hpw_shiftMinus w i⟩)
        else false) =
      xor (hpw_finXor (fun i : Fin d => s ⟨hpw_unitMask i, w⟩))
          (hpw_finXor (fun i : Fin d => s ⟨hpw_unitMask i, hpw_shiftMinus w i⟩)) := by
      rw [← hpw_finXor_xor]
      apply hpw_finXor_congr; intro i
      simp [hpw_allFalse, hupd_allF i]
    rw [h1, hfin_split]
    apply hpw_finXor_congr; intro r
    dsimp only [slotEdge]
    split <;> rfl
  let r₀ : Fin (d + d) :=
    if dir₀ then ⟨i₀.val, by have := i₀.isLt; omega⟩
    else ⟨d + i₀.val, by have := i₀.isLt; omega⟩
  have hr₀_true : s (slotEdge r₀) = true := by
    cases dir₀
    · dsimp only [r₀, slotEdge]
      have hnot : ¬ (d + i₀.val < d) := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]
      have heq : (⟨d + i₀.val - d, by have := i₀.isLt; omega⟩ : Fin d) = i₀ :=
        Fin.ext (by show d + i₀.val - d = i₀.val; omega)
      simpa [heq] using hinc
    · dsimp only [r₀, slotEdge]
      have hlt : i₀.val < d := i₀.isLt
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      simpa using hinc
  obtain ⟨r₁, hr₁_ne, hr₁_true⟩ := hpw_exists_other_true_of_xor_false _ r₀ hflat hr₀_true
  by_cases hlt1 : r₁.val < d
  · refine ⟨⟨r₁.val, hlt1⟩, true, ?_, ?_⟩
    · cases dir₀
      · exact Or.inr (by decide)
      · left; intro heq
        apply hr₁_ne; apply Fin.ext
        have := congrArg Fin.val heq
        simpa [r₀] using this
    · dsimp only [slotEdge] at hr₁_true
      simpa [hlt1] using hr₁_true
  · refine ⟨⟨r₁.val - d, by have := r₁.isLt; omega⟩, false, ?_, ?_⟩
    · cases dir₀
      · left; intro heq
        apply hr₁_ne; apply Fin.ext
        have hv : r₁.val - d = i₀.val := congrArg Fin.val heq
        have hr0val : r₀.val = d + i₀.val := by simp [r₀]
        omega
      · exact Or.inr (by decide)
    · dsimp only [slotEdge] at hr₁_true
      simpa [hlt1] using hr₁_true

/-- **Theorem 3.8 — Girth-4 Minimum Nonzero 1-Cycle Weight (`hpw_toric_1cycle_min_weight_ge_4`)**:
    On any cubical torus `T_ℓ^d` with `ℓ ≥ 4` (simple and triangle-free, girth 4), every nonzero
    1-cycle `s ∈ C_1(T_ℓ^d)` (`∂ s = 0`, `∃ σ₀, s σ₀ = true`) has exact Hamming weight `≥ 4`.
    Constructively exhibits 4 pairwise distinct active edges in `supp(s)`. -/
theorem hpw_toric_1cycle_min_weight_ge_4 {d ℓ : Nat} (hℓ : 4 ≤ ℓ)
    (s : HpwChain d ℓ) (hs1 : hpw_isKChain 1 s) (hcyc : hpw_boundary s = hpw_zeroChain)
    (σ₀ : HpwCell d ℓ) (hσ₀ : s σ₀ = true) :
    4 ≤ hpw_weight s := by
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ3 : 3 ≤ ℓ := by omega
  obtain ⟨i₀, hmask₀⟩ := (hpw_cellDim_eq_one_iff σ₀.mask).mp (hs1 σ₀ hσ₀)
  let u := σ₀.base
  let v := hpw_shiftPlus u i₀
  have hσ₀_eq : σ₀ = ⟨hpw_unitMask i₀, u⟩ := by
    cases σ₀ with
    | mk m b => exact congrArg (fun m' => HpwCell.mk m' b) hmask₀
  have hs0 : s ⟨hpw_unitMask i₀, u⟩ = true := by rwa [← hσ₀_eq]
  -- 1. Find a second edge `σ₁ ≠ σ₀` incident to `u`
  obtain ⟨i₁, dir₁, hne1, hs1_true⟩ :=
    hpw_1cycle_exists_other_incident_edge hℓ3 s hcyc u i₀ true (by simpa using hs0)
  let σ₁ : HpwCell d ℓ :=
    if dir₁ then ⟨hpw_unitMask i₁, u⟩ else ⟨hpw_unitMask i₁, hpw_shiftMinus u i₁⟩
  let w₁ : Fin d → Fin ℓ := if dir₁ then hpw_shiftPlus u i₁ else hpw_shiftMinus u i₁
  -- 2. Find a third edge `σ₂ ≠ σ₀` incident to `v = shiftPlus u i₀`
  have hs0_at_v : s ⟨hpw_unitMask i₀, hpw_shiftMinus v i₀⟩ = true := by
    rwa [hpw_shiftMinus_shiftPlus]
  obtain ⟨i₂, dir₂, hne2, hs2_true⟩ :=
    hpw_1cycle_exists_other_incident_edge hℓ3 s hcyc v i₀ false (by simpa using hs0_at_v)
  let σ₂ : HpwCell d ℓ :=
    if dir₂ then ⟨hpw_unitMask i₂, v⟩ else ⟨hpw_unitMask i₂, hpw_shiftMinus v i₂⟩
  -- 3. Find a fourth edge `σ₃ ≠ σ₁` incident to `w₁` (other endpoint of `σ₁`)
  have hσ₁_at_w1 :
      (if !dir₁ then ⟨hpw_unitMask i₁, w₁⟩ else ⟨hpw_unitMask i₁, hpw_shiftMinus w₁ i₁⟩) = σ₁ := by
    cases dir₁
    · simp [σ₁, w₁]
    · simp [σ₁, w₁, hpw_shiftMinus_shiftPlus]
  obtain ⟨i₃, dir₃, hne3, hs3_true⟩ :=
    hpw_1cycle_exists_other_incident_edge hℓ3 s hcyc w₁ i₁ (!dir₁) (by rw [hσ₁_at_w1]; exact hs1_true)
  let σ₃ : HpwCell d ℓ :=
    if dir₃ then ⟨hpw_unitMask i₃, w₁⟩ else ⟨hpw_unitMask i₃, hpw_shiftMinus w₁ i₃⟩
  -- Helper: check two vertices at distance 1 along `(a, dA)` and `(b, dB)` from a base `p`
  have hshift_ne_self : ∀ (p : Fin d → Fin ℓ) (a : Fin d),
      hpw_shiftPlus p a ≠ p ∧ hpw_shiftMinus p a ≠ p := by
    intro p a
    refine ⟨fun h => hpw_incFin_ne_self hℓ2 (p a) (by simpa [hpw_shiftPlus] using congrFun h a),
            fun h => hpw_decFin_ne_self hℓ2 (p a) (by simpa [hpw_shiftMinus] using congrFun h a)⟩
  -- Helper: `σ₁ ≠ σ₀`
  have h01 : ⟨hpw_unitMask i₀, u⟩ ≠ σ₁ := by
    intro h
    cases dir₁
    · dsimp only [σ₁] at h
      have hm := hpw_unitMask_inj (congrArg HpwCell.mask h)
      have hb := congrArg HpwCell.base h
      subst hm
      exact (hshift_ne_self u i₀).2 hb.symm
    · dsimp only [σ₁] at h
      have hm := hpw_unitMask_inj (congrArg HpwCell.mask h)
      rcases hne1 with hne | hne
      · exact hne hm.symm
      · exact hne rfl
  -- Helper: `σ₂ ≠ σ₀`
  have h02 : ⟨hpw_unitMask i₀, u⟩ ≠ σ₂ := by
    intro h
    cases dir₂
    · dsimp only [σ₂] at h
      have hm := hpw_unitMask_inj (congrArg HpwCell.mask h)
      have hb := congrArg HpwCell.base h
      subst hm
      have hv_eq : hpw_shiftMinus v i₀ = u := hpw_shiftMinus_shiftPlus u i₀
      rcases hne2 with hne | hne
      · exact hne rfl
      · exact hne rfl
    · dsimp only [σ₂] at h
      have hm := hpw_unitMask_inj (congrArg HpwCell.mask h)
      have hb := congrArg HpwCell.base h
      subst hm
      exact (hshift_ne_self u i₀).1 hb.symm
  -- Helper: `w₁ ≠ u` and `w₁ ≠ v`
  have hw1_ne_u : w₁ ≠ u := by
    cases dir₁
    · exact (hshift_ne_self u i₁).2
    · exact (hshift_ne_self u i₁).1
  have hw1_ne_v : w₁ ≠ v := by
    intro heq
    cases dir₁
    · dsimp only [w₁, v] at heq
      by_cases hi : i₁ = i₀
      · subst hi
        have hv := congrFun heq i₁
        simp [hpw_shiftMinus, hpw_shiftPlus] at hv
        exact hpw_incFin_ne_decFin hℓ3 (u i₁) hv.symm
      · have hv := congrFun heq i₀
        simp [hpw_shiftMinus, hpw_shiftPlus, hpw_update_other u (fun h => hi h.symm)] at hv
        exact hpw_incFin_ne_self hℓ2 (u i₀) hv.symm
    · dsimp only [w₁, v] at heq
      by_cases hi : i₁ = i₀
      · rcases hne1 with hne | hne
        · exact hne hi
        · exact hne rfl
      · have hv := congrFun heq i₀
        simp [hpw_shiftPlus, hpw_update_other u (fun h => hi h.symm)] at hv
        exact hpw_incFin_ne_self hℓ2 (u i₀) hv.symm
  -- Helper: an edge `(unitMask a, p)` has endpoints `{p, shiftPlus p a}`; so `p` can only equal a vertex
  -- if that vertex is one of its endpoints.
  -- Show `σ₁ ≠ σ₂`: if equal, both endpoints of `σ₁` are `{u, w₁}` and both endpoints of `σ₂` are `{v, w₂}`
  have h12 : σ₁ ≠ σ₂ := by
    intro h
    -- The two endpoints of `σ₁` are `{u, w₁}`; the base of `σ₁` is `u` (if `dir₁=true`) or `w₁` (if `dir₁=false`),
    -- and `shiftPlus base maskAxis` is the other one (`w₁` or `u`).
    -- Meanwhile `v` is one of the two endpoints of `σ₂` (`base` if `dir₂=true`, `shiftPlus base maskAxis` if `dir₂=false`).
    -- Therefore `v ∈ {u, w₁}`, contradicting `v ≠ u` and `w₁ ≠ v`.
    have hv_in : v = σ₂.base ∨ v = hpw_shiftPlus σ₂.base i₂ := by
      cases dir₂
      · right; simp [σ₂, hpw_shiftPlus_shiftMinus]
      · left; simp [σ₂]
    have hmask12 : i₁ = i₂ := by
      have hm := congrArg HpwCell.mask h
      cases dir₁ <;> cases dir₂ <;> exact hpw_unitMask_inj hm
    have hbase12 : σ₁.base = σ₂.base := congrArg HpwCell.base h
    have hσ1_ends : (σ₁.base = u ∧ hpw_shiftPlus σ₁.base i₁ = w₁) ∨
        (σ₁.base = w₁ ∧ hpw_shiftPlus σ₁.base i₁ = u) := by
      cases dir₁
      · right; simp [σ₁, w₁, hpw_shiftPlus_shiftMinus]
      · left; simp [σ₁, w₁]
    rw [← hbase12, ← hmask12] at hv_in
    rcases hσ1_ends with ⟨hb, he⟩ | ⟨hb, he⟩
    · rcases hv_in with hv1 | hv2
      · exact (hshift_ne_self u i₀).1 (hv1.trans hb)
      · exact hw1_ne_v (he.symm.trans hv2.symm)
    · rcases hv_in with hv1 | hv2
      · exact hw1_ne_v (hb.symm.trans hv1.symm)
      · exact (hshift_ne_self u i₀).1 (hv2.trans he)
  -- Show `σ₃ ≠ σ₁`
  have h13 : σ₁ ≠ σ₃ := by
    intro h
    have hmask13 : i₁ = i₃ := by
      have hm := congrArg HpwCell.mask h
      cases dir₁ <;> cases dir₃ <;> exact hpw_unitMask_inj hm
    have hbase13 : σ₁.base = σ₃.base := congrArg HpwCell.base h
    cases dir₁
    · -- `dir₁ = false`, so `!dir₁ = true`, `σ₁.base = shiftMinus u i₁ = w₁`
      cases dir₃
      · -- `dir₃ = false`: `σ₃.base = shiftMinus w₁ i₃ = shiftMinus w₁ i₁ ≠ w₁ = σ₁.base`
        dsimp only [σ₁, σ₃, w₁] at hbase13
        rw [← hmask13] at hbase13
        exact (hshift_ne_self (hpw_shiftMinus u i₁) i₁).2 hbase13.symm
      · -- `dir₃ = true`: contradicts `hne3 : i₃ ≠ i₁ ∨ true ≠ true`
        rcases hne3 with hne | hne
        · exact hne hmask13.symm
        · exact hne rfl
    · -- `dir₁ = true`, so `!dir₁ = false`, `w₁ = shiftPlus u i₁`, `σ₁.base = u = shiftMinus w₁ i₁`
      cases dir₃
      · -- `dir₃ = false`: contradicts `hne3 : i₃ ≠ i₁ ∨ false ≠ false`
        rcases hne3 with hne | hne
        · exact hne hmask13.symm
        · exact hne rfl
      · -- `dir₃ = true`: `σ₃.base = w₁ = shiftPlus u i₁ ≠ u = σ₁.base`
        dsimp only [σ₁, σ₃, w₁] at hbase13
        exact (hshift_ne_self u i₁).1 hbase13.symm
  -- Show `σ₃ ≠ σ₀`: `w₁` is an endpoint of `σ₃`, whereas endpoints of `σ₀` are `{u, v}` and `w₁ ∉ {u, v}`.
  have h03 : ⟨hpw_unitMask i₀, u⟩ ≠ σ₃ := by
    intro h
    have hmask03 : i₀ = i₃ := by
      have hm := congrArg HpwCell.mask h
      cases dir₃ <;> exact hpw_unitMask_inj hm
    have hbase03 : u = σ₃.base := by simpa using congrArg HpwCell.base h
    have hw1_in : w₁ = σ₃.base ∨ w₁ = hpw_shiftPlus σ₃.base i₃ := by
      cases dir₃
      · right; simp [σ₃, hpw_shiftPlus_shiftMinus]
      · left; simp [σ₃]
    rw [← hbase03, ← hmask03] at hw1_in
    rcases hw1_in with h1 | h2
    · exact hw1_ne_u h1
    · exact hw1_ne_v h2
  -- Show `σ₂ ≠ σ₃` using GIRTH-4 (triangle-freeness when `ℓ ≥ 4`):
  -- If `σ₂ = σ₃`, then `v` and `w₁` are endpoints of the SAME edge, hence adjacent in `T_ℓ^d`.
  have h23 : σ₂ ≠ σ₃ := by
    intro h
    have hmask23 : i₂ = i₃ := by
      have hm := congrArg HpwCell.mask h
      cases dir₂ <;> cases dir₃ <;> exact hpw_unitMask_inj hm
    have hbase23 : σ₂.base = σ₃.base := congrArg HpwCell.base h
    -- Deduce that `v` and `w₁` are adjacent along axis `i₂` (or equal, which we already ruled out)
    have hadj : w₁ = hpw_shiftPlus v i₂ ∨ w₁ = hpw_shiftMinus v i₂ := by
      have hv_in : v = σ₂.base ∨ v = hpw_shiftPlus σ₂.base i₂ := by
        cases dir₂
        · right; simp [σ₂, hpw_shiftPlus_shiftMinus]
        · left; simp [σ₂]
      have hw_in : w₁ = σ₂.base ∨ w₁ = hpw_shiftPlus σ₂.base i₂ := by
        rw [hbase23, hmask23]
        cases dir₃
        · right; simp [σ₃, hpw_shiftPlus_shiftMinus]
        · left; simp [σ₃]
      rcases hv_in with hv1 | hv2 <;> rcases hw_in with hw1 | hw2
      · exact absurd (hw1.trans hv1.symm) hw1_ne_v
      · left; rw [hw2, ← hv1]
      · right; rw [hw1, hv2, hpw_shiftMinus_shiftPlus]
      · exact absurd (hw2.trans hv2.symm) hw1_ne_v
    -- Now check: `v = shiftPlus u i₀`, `w₁ = shift± u i₁`, and `w₁ = shift± v i₂`.
    -- Case 1: `i₁ ≠ i₀` (so `v` and `w₁` differ in BOTH coordinate `i₀` AND coordinate `i₁`)
    by_cases hi10 : i₁ = i₀
    · -- `i₁ = i₀`: since `(i₁, dir₁) ≠ (i₀, true)`, we must have `dir₁ = false`, so `w₁ = shiftMinus u i₀`.
      subst hi10
      have hdir1F : dir₁ = false := by
        cases dir₁
        · rfl
        · rcases hne1 with hne | hne
          · exact absurd rfl hne
          · exact absurd rfl hne
      have hw1_eq : w₁ = hpw_shiftMinus u i₁ := by simp [w₁, hdir1F]
      -- Can `shiftMinus u i₁` equal `shift± (shiftPlus u i₁) i₂`?
      by_cases hi21 : i₂ = i₁
      · subst hi21
        rcases hadj with ha | ha
        · -- `shiftMinus u i₂ = shiftPlus (shiftPlus u i₂) i₂`: impossible for `ℓ ≥ 4`.
          rw [hw1_eq] at ha
          have hc := congrFun ha i₂
          simp [v, hpw_shiftMinus, hpw_shiftPlus] at hc
          exact hpw_incFin_incFin_ne_decFin hℓ (u i₂) hc.symm
        · -- `shiftMinus u i₂ = shiftMinus (shiftPlus u i₂) i₂ = u`: impossible.
          rw [hw1_eq, hpw_shiftMinus_shiftPlus] at ha
          exact (hshift_ne_self u i₂).2 ha
      · -- `i₂ ≠ i₁`: compare coordinate `i₁`.
        rw [hw1_eq] at hadj
        rcases hadj with ha | ha
        · have hc := congrFun ha i₁
          simp [v, hpw_shiftMinus, hpw_shiftPlus, hpw_update_other _ (fun h => hi21 h.symm)] at hc
          exact hpw_incFin_ne_decFin hℓ3 (u i₁) hc.symm
        · have hc := congrFun ha i₁
          simp [v, hpw_shiftMinus, hpw_shiftPlus, hpw_update_other _ (fun h => hi21 h.symm)] at hc
          exact hpw_incFin_ne_decFin hℓ3 (u i₁) hc.symm
    · -- `i₁ ≠ i₀`: `v` differs from `u` only at `i₀`, and `w₁` differs from `u` only at `i₁`.
      -- Shifting `v` along `i₂` changes only coordinate `i₂`, so at least one of `{i₀, i₁}` is untouched.
      by_cases hi20 : i₂ = i₀
      · -- `i₂ = i₀ ≠ i₁`: compare coordinate `i₁`. `v` and `shift± v i₀` equal `u i₁`, while `w₁ i₁ ≠ u i₁`.
        subst hi20
        rcases hadj with ha | ha
        · have hc := congrFun ha i₁
          have hvi1 : v i₁ = u i₁ := by unfold v hpw_shiftPlus; exact hpw_update_other u hi10 _
          have hrhs : hpw_shiftPlus v i₂ i₁ = u i₁ := by
            unfold hpw_shiftPlus; rw [hpw_update_other v hi10, hvi1]
          rw [hrhs] at hc
          cases dir₁
          · simp [w₁, hpw_shiftMinus] at hc; exact hpw_decFin_ne_self hℓ2 (u i₁) hc
          · simp [w₁, hpw_shiftPlus] at hc; exact hpw_incFin_ne_self hℓ2 (u i₁) hc
        · have hc := congrFun ha i₁
          have hvi1 : v i₁ = u i₁ := by unfold v hpw_shiftPlus; exact hpw_update_other u hi10 _
          have hrhs : hpw_shiftMinus v i₂ i₁ = u i₁ := by
            unfold hpw_shiftMinus; rw [hpw_update_other v hi10, hvi1]
          rw [hrhs] at hc
          cases dir₁
          · simp [w₁, hpw_shiftMinus] at hc; exact hpw_decFin_ne_self hℓ2 (u i₁) hc
          · simp [w₁, hpw_shiftPlus] at hc; exact hpw_incFin_ne_self hℓ2 (u i₁) hc
      · -- `i₂ ≠ i₀`: compare coordinate `i₀`. `w₁ i₀ = u i₀`, while `(shift± v i₂) i₀ = v i₀ = incFin (u i₀) ≠ u i₀`.
        have hw1_i0 : w₁ i₀ = u i₀ := by
          cases dir₁
          · simp [w₁, hpw_shiftMinus, hpw_update_other u (fun h => hi10 h.symm)]
          · simp [w₁, hpw_shiftPlus, hpw_update_other u (fun h => hi10 h.symm)]
        have hv_i0 : v i₀ = hpw_incFin (u i₀) := by simp [v, hpw_shiftPlus]
        rcases hadj with ha | ha
        · have hc := congrFun ha i₀
          rw [hw1_i0] at hc
          have hrhs : hpw_shiftPlus v i₂ i₀ = hpw_incFin (u i₀) := by
            unfold hpw_shiftPlus; rw [hpw_update_other v (fun h => hi20 h.symm), hv_i0]
          rw [hrhs] at hc
          exact hpw_incFin_ne_self hℓ2 (u i₀) hc.symm
        · have hc := congrFun ha i₀
          rw [hw1_i0] at hc
          have hrhs : hpw_shiftMinus v i₂ i₀ = hpw_incFin (u i₀) := by
            unfold hpw_shiftMinus; rw [hpw_update_other v (fun h => hi20 h.symm), hv_i0]
          rw [hrhs] at hc
          exact hpw_incFin_ne_self hℓ2 (u i₀) hc.symm
  exact hpw_weight_ge_of_four_distinct s ⟨hpw_unitMask i₀, u⟩ σ₁ σ₂ σ₃
    h01 h02 h03 h12 h13 h23 hs0 hs1_true hs2_true hs3_true

/-- **Theorem 3.9 — 4D Toric Code Girth-4 Minimum Nonzero Syndrome Bound
    (`hpw_toric4d_min_nonzero_syndrome_ge_4`)**:
    In the 4D `(2, 2)` Toric Code on `T_ℓ^4` (`ℓ ≥ 4`):
    1. Every `X`-error `eX ∈ C_2(T_ℓ^4)` with nonzero syndrome `∂ eX ≠ 0` obeys `weight(∂ eX) ≥ 4`.
    2. Symmetrically by Poincaré duality, every `Z`-error `eZ ∈ C_2(T_ℓ^4)` with nonzero
       coboundary syndrome `δ eZ ≠ 0` obeys `weight(δ eZ) ≥ 4`. -/
theorem hpw_toric4d_min_nonzero_syndrome_ge_4 {ℓ : Nat} (hℓ : 4 ≤ ℓ)
    (eX : HpwChain 4 ℓ) (heX : hpw_isKChain 2 eX)
    (σ : HpwCell 4 ℓ) (hσ : hpw_boundary eX σ = true) :
    4 ≤ hpw_weight (hpw_boundary eX) :=
  hpw_toric_1cycle_min_weight_ge_4 hℓ (hpw_boundary eX)
    (hpw_boundary_isKChain eX heX) (hpw_cubical_boundary_sq_zero eX) σ hσ

theorem hpw_toric4d_min_nonzero_dual_syndrome_ge_4 {ℓ : Nat} (hℓ : 4 ≤ ℓ)
    (eZ : HpwChain 4 ℓ) (heZ : hpw_isKChain 2 eZ)
    (σ : HpwCell 4 ℓ) (hσ : hpw_coboundary eZ σ = true) :
    4 ≤ hpw_weight (hpw_coboundary eZ) := by
  have heZ' : hpw_isKChain 2 (hpw_dualChain eZ) :=
    hpw_dualChain_isKChain eZ (by omega) heZ
  have hσ' : hpw_boundary (hpw_dualChain eZ) (hpw_dualCell σ) = true := by
    rw [← hpw_dual_coboundary_eq_boundary]; unfold hpw_dualChain
    rw [hpw_dualCell_invol]; exact hσ
  have hw := hpw_toric4d_min_nonzero_syndrome_ge_4 hℓ (hpw_dualChain eZ) heZ' (hpw_dualCell σ) hσ'
  rwa [← hpw_dual_coboundary_eq_boundary, hpw_dualChain_weight] at hw

/-! #### Unique Homological Poincaré–Peierls Window `d ∈ {2, 3}` -/

/-- Genuine homological property: every cubical `(d, k)` Toric Code (`1 ≤ k ≤ d - 1`) on `T_ℓ^d`
    (`ℓ ≥ 4`) admits a single-cell logical trajectory whose syndrome weight never exceeds `2`. -/
def hpw_EveryCubicalToricCodeHasBarrierTwo (d : Nat) : Prop :=
  ∀ k ℓ : Nat, 1 ≤ k → k ≤ d - 1 → 4 ≤ ℓ → hpw_HasSingleCellLogicalPathLe d ℓ k 2

/-- **Theorem 3.10 — Unique Homological Poincaré–Peierls Window (`hpw_poincare_peierls_unique_window_2_3`)**:
    Across ALL spatial dimensions `d ≥ 1`, the dimensions in which:
      (a) classical 0-form Ising droplets on `T_ℓ^d` have unbounded Peierls surface tension
          (`weight(δ_0 D) = 2 d m^{d-1} → ∞`), AND
      (b) every smooth cubical `(d, k)` Toric Code (`1 ≤ k ≤ d - 1`) has a single-cell logical
          trajectory of constant syndrome barrier `≤ 2`
    are **UNIQUELY `d ∈ {2, 3}`**:
    - `d = 1` fails (a): Ising barrier is constant `2`.
    - `d ≥ 4` fails (b): at `k = 2`, every single-cell logical path hits syndrome weight `≥ 4`
      (and in 4D, membranes pay `4m` perimeter tension + girth-4 loop meta-checks). -/
theorem hpw_poincare_peierls_unique_window_2_3 {d : Nat} (hd : 1 ≤ d) :
    (hpw_HasUnboundedIsingSurfaceTension d ∧ hpw_EveryCubicalToricCodeHasBarrierTwo d) ↔
    (d = 2 ∨ d = 3) := by
  constructor
  · rintro ⟨hIsing, hToric⟩
    have hd2 : 2 ≤ d := (hpw_ising_unbounded_iff hd).mp hIsing
    by_cases h4 : 4 ≤ d
    · exfalso
      have hpath := hToric 2 4 (by omega) (by omega) (by omega)
      exact hpw_d_ge_4_k2_no_energy_2_logical_path h4 (by omega) hpath
    · omega
  · intro hd23
    refine ⟨hpw_ising_d_ge_2_unbounded_peierls (by omega), fun k ℓ hk1 hk2 hℓ => ?_⟩
    exact hpw_every_d_le_3_toric_code_has_energy_2_logical_path hd23 hk1 hk2 (by omega)

/-! ### Part 4: Post-May-2026 Finite-Scale Cosmological Audit of Translation-Breaking 3D Codes (`BDL26`) -/

/-- Explicit linear scaling constant `λ = 5.4 × 10^{24} = 54 × 10^{23}` per step (`R_X` or `R_Z`)
    from Balasubramanian–Davydova–Lin (`arXiv:2605.10943`, May 2026, §3.4 Eq. (115)). -/
def hpw_bdl26Lambda : Nat := 54 * 10 ^ 23

/-- 3D ambient embedding volume factor `λ^3` per single `R_X` or `R_Z` iteration. -/
def hpw_bdl26StepVolumeFactor : Nat := hpw_bdl26Lambda ^ 3

/-- 3D ambient embedding volume factor `(λ^3)^2 = λ^6` for ONE complete `(R_Z ∘ R_X)` round
    (the minimum two-step iteration that doubles both conjugate energy barriers once). -/
def hpw_bdl26RoundVolumeFactor : Nat := (hpw_bdl26Lambda ^ 3) ^ 2

/-- 2D Tanner square subdivision factor `(λ^2)^2 = λ^4` per square for one `(R_Z ∘ R_X)` round. -/
def hpw_bdl26RoundAreaFactor : Nat := (hpw_bdl26Lambda ^ 2) ^ 2

/-- Observable de Sitter Bekenstein–Hawking horizon entropy ceiling `S_dS ~ 10^{122}`. -/
def hpw_deSitterEntropyBound : Nat := 10 ^ 122

/-- Observable cosmic baryon count benchmark `~ 10^{80}`. -/
def hpw_observableBaryonBound : Nat := 10 ^ 80

/-- **Theorem 4.1 — Single `BDL26` Barrier Doubling Exceeds de Sitter Horizon Entropy
    (`hpw_bdl26_first_doubling_exceeds_desitter`)**:
    In exact integer arithmetic (zero floating-point approximations, zero `Lean.ofReduceBool`),
    even ONE `(R_Z ∘ R_X)` two-step round of `arXiv:2605.10943` (§3.4, `λ = 54 × 10^{23}`) requires
    3D ambient volume factor `(λ^3)^2 > 10^{148} > 10^{122}`. -/
theorem hpw_bdl26_first_doubling_exceeds_desitter :
    hpw_deSitterEntropyBound < 10 ^ 148 ∧ 10 ^ 148 < hpw_bdl26RoundVolumeFactor := by
  have h122_148 : 10 ^ 122 < 10 ^ 148 := by
    have hsplit : 10 ^ 148 = 10 ^ 122 * 10 ^ 26 := by rw [← Nat.pow_add]
    have hpos : 0 < 10 ^ 122 := Nat.pow_pos (by decide)
    have hgt1 : 1 < 10 ^ 26 := by
      have : 1 < 10 ^ 1 := by omega
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hsplit]
    calc 10 ^ 122 = 10 ^ 122 * 1 := (Nat.mul_one _).symm
      _ < 10 ^ 122 * 10 ^ 26 := Nat.mul_lt_mul_of_pos_left hgt1 hpos
  have h54_6 : 10 ^ 10 < 54 ^ 6 := by decide
  have h148_vol : 10 ^ 148 < hpw_bdl26RoundVolumeFactor := by
    unfold hpw_bdl26RoundVolumeFactor hpw_bdl26Lambda
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul]
    have h148 : 10 ^ 148 = 10 ^ 10 * 10 ^ (23 * (3 * 2)) := by rw [← Nat.pow_add]
    rw [h148]
    exact Nat.mul_lt_mul_of_pos_right h54_6 (Nat.pow_pos (by decide))
  exact ⟨h122_148, h148_vol⟩

/-- Corollary 4.2: Even the 2D Tanner square subdivision count `(λ^2)^2` per square in ONE
    `(R_Z ∘ R_X)` round exceeds `10^{98} > 10^{80}` (exceeding the observable cosmic baryon count). -/
theorem hpw_bdl26_round_area_exceeds_baryons :
    hpw_observableBaryonBound < 10 ^ 98 ∧ 10 ^ 98 < hpw_bdl26RoundAreaFactor := by
  have h80_98 : 10 ^ 80 < 10 ^ 98 := by
    have hsplit : 10 ^ 98 = 10 ^ 80 * 10 ^ 18 := by rw [← Nat.pow_add]
    have hpos : 0 < 10 ^ 80 := Nat.pow_pos (by decide)
    have hgt1 : 1 < 10 ^ 18 := by
      have : 1 < 10 ^ 1 := by omega
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hsplit]
    calc 10 ^ 80 = 10 ^ 80 * 1 := (Nat.mul_one _).symm
      _ < 10 ^ 80 * 10 ^ 18 := Nat.mul_lt_mul_of_pos_left hgt1 hpos
  have h54_4 : 10 ^ 6 < 54 ^ 4 := by decide
  have h98_area : 10 ^ 98 < hpw_bdl26RoundAreaFactor := by
    unfold hpw_bdl26RoundAreaFactor hpw_bdl26Lambda
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul]
    have h98 : 10 ^ 98 = 10 ^ 6 * 10 ^ (23 * (2 * 2)) := by rw [← Nat.pow_add]
    rw [h98]
    exact Nat.mul_lt_mul_of_pos_right h54_4 (Nat.pow_pos (by decide))
  exact ⟨h80_98, h98_area⟩

/-- **Theorem 4.3a — Parameterized Rescaling vs. de Sitter Horizon Refutation
    (`hpw_parameterized_rescaling_desitter_refutation`)**:
    Over any `LinearOrderedCommRing R`, for arbitrary linear rescaling factor `lam_step`, spatial
    dimension `d`, rescaling step count `r_steps`, and cosmological qubit ceiling `S_cap : Nat`,
    whenever `S_cap < (lam_step ^ d) ^ r_steps`, the cosmological de Sitter horizon cap
    `c^2 R_dS ≤ 2 G m_B · S_cap` refutes every non-black-hole baryonic realization inside `R_dS`
    achieving volume or qubit count `n ≥ (lam_step ^ d) ^ r_steps`. -/
theorem hpw_parameterized_rescaling_desitter_refutation {R : Type} [LinearOrderedCommRing R]
    {lam_step d r_steps S_cap : Nat}
    {n R_ball R_dS c G m_B M : R}
    (hc : (0 : R) < c) (hG : (0 : R) < G) (hmB : (0 : R) < m_B)
    (hMass : LinearOrderedCommRing.le (m_B * n) M)
    (hNoBH : CommRingOps.natCast 2 * G * M < ringPow c 2 * R_ball)
    (hHorizon : LinearOrderedCommRing.le R_ball R_dS)
    (hExceedNat : S_cap < (lam_step ^ d) ^ r_steps)
    (hCosmoCap : LinearOrderedCommRing.le (ringPow c 2 * R_dS)
      (CommRingOps.natCast 2 * G * m_B * CommRingOps.natCast S_cap))
    (hRescale : LinearOrderedCommRing.le (CommRingOps.natCast ((lam_step ^ d) ^ r_steps)) n) :
    False := by
  have hR_lt : (CommRingOps.natCast S_cap : R) < n :=
    LinearOrderedCommRing.lt_of_lt_of_le (natCast_lt_natCast_bp hExceedNat) hRescale
  have hcoeff_pos : (0 : R) < CommRingOps.natCast 2 * G * m_B :=
    LinearOrderedCommRing.mul_pos (LinearOrderedCommRing.mul_pos zero_lt_two_bp hG) hmB
  have hmul_lt : CommRingOps.natCast 2 * G * m_B * CommRingOps.natCast S_cap <
      CommRingOps.natCast 2 * G * m_B * n :=
    mul_lt_mul_of_pos_left_bp hcoeff_pos hR_lt
  have hExceed : LinearOrderedCommRing.le (ringPow c 2 * R_dS) (CommRingOps.natCast 2 * G * m_B * n) :=
    Or.inl (LinearOrderedCommRing.lt_of_le_of_lt hCosmoCap hmul_lt)
  exact no_unbounded_baryonic_qubits_in_desitter hc hG hMass hNoBH hHorizon hExceed

/-- **Theorem 4.3 — Composition with `BaryonicPhysicsBounds.no_unbounded_baryonic_qubits_in_desitter`
    (`hpw_bdl26_desitter_baryonic_refutation`)**:
    Over any `LinearOrderedCommRing R`, whenever the cosmological de Sitter horizon caps baryonic
    qubit count at `10^{122}` (`c^2 R_dS ≤ 2 G m_B · 10^{122}`), NO baryonic realization achieving
    volume/qubit count `n ≥ (λ^3)^2` (even a single `BDL26` barrier-doubling round) can reside
    inside the de Sitter horizon without gravitational collapse inside its Schwarzschild radius. -/
theorem hpw_bdl26_desitter_baryonic_refutation {R : Type} [LinearOrderedCommRing R]
    {n R_ball R_dS c G m_B M : R}
    (hc : (0 : R) < c) (hG : (0 : R) < G) (hmB : (0 : R) < m_B)
    (hMass : LinearOrderedCommRing.le (m_B * n) M)
    (hNoBH : CommRingOps.natCast 2 * G * M < ringPow c 2 * R_ball)
    (hHorizon : LinearOrderedCommRing.le R_ball R_dS)
    (hCosmoCap : LinearOrderedCommRing.le (ringPow c 2 * R_dS)
      (CommRingOps.natCast 2 * G * m_B * CommRingOps.natCast hpw_deSitterEntropyBound))
    (hBDL : LinearOrderedCommRing.le (CommRingOps.natCast hpw_bdl26RoundVolumeFactor) n) :
    False :=
  hpw_parameterized_rescaling_desitter_refutation
    (lam_step := hpw_bdl26Lambda) (d := 3) (r_steps := 2) (S_cap := hpw_deSitterEntropyBound)
    hc hG hmB hMass hNoBH hHorizon
    (Nat.lt_trans hpw_bdl26_first_doubling_exceeds_desitter.1
      hpw_bdl26_first_doubling_exceeds_desitter.2)
    hCosmoCap hBDL

/-- **Theorem 4.4 — Contrast with Compact Homogeneous 3D Ising (`hpw_ising_3d_compact_barrier_600_in_1000_spins`)**:
    In stark contrast to `BDL26`'s `> 10^{148}` single-doubling volume threshold, the homogeneous
    3D Ising droplet `D_{3, ℓ, 10}` (`ℓ ≥ 11`) flips only `10^3 = 1000` spins yet already creates
    exact surface-tension energy barrier `6 * 10^2 = 600`. -/
theorem hpw_ising_3d_compact_barrier_600_in_1000_spins {ℓ : Nat} (hℓ : 11 ≤ ℓ) :
    hpw_weight (hpw_isingDroplet 3 ℓ 10) = 1000 ∧
    hpw_weight (hpw_coboundary (hpw_isingDroplet 3 ℓ 10)) = 600 := by
  refine ⟨?_, ?_⟩
  · rw [hpw_ising_droplet_volume_weight (by omega)]
  · rw [hpw_ising_3d_quadratic_surface_6m2 (by omega) (by omega)]

end PvPCore
