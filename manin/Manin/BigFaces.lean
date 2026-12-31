import Manin.BigCritical
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! §10. The minimal face at the effective threshold is the coordinate
face vanishing on the critical components. Its codimension is the
dimension of the quotient by its real span. -/
namespace Manin

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)

noncomputable def bigFace : Set (J → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ j ∈ bigCritical ℓ κ, x j = 0}

theorem bigFace_convex : Convex ℝ (bigFace ℓ κ) := by
  intro x hx y hy a b ha hb _
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)),
    fun j hj => ?_⟩
  change a * x j + b * y j = 0
  rw [hx.2 j hj,hy.2 j hj,mul_zero,mul_zero,add_zero]

theorem bigFace_extreme : IsExtreme ℝ (Set.Ici (0 : J → ℝ)) (bigFace ℓ κ) := by
  refine ⟨fun _ hx => hx.1,?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,_,he⟩
  have hv (j) (hj : j ∈ bigCritical ℓ κ) : x j = 0 ∧ y j = 0 := by
    have he' : a * x j + b * y j = 0 := (congrFun he j).trans (hz.2 j hj)
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg
      (mul_nonneg ha.le (hx j)) (mul_nonneg hb.le (hy j))).mp he'
    exact ⟨(mul_eq_zero.mp h₁).resolve_left ha.ne',(mul_eq_zero.mp h₂).resolve_left hb.ne'⟩
  exact ⟨⟨hx,fun j hj => (hv j hj).1⟩,⟨hy,fun j hj => (hv j hj).2⟩⟩

theorem bigFace_zero : (0 : J → ℝ) ∈ bigFace ℓ κ :=
  ⟨fun _ => le_rfl,fun _ _ => rfl⟩

theorem bigFace_least (hℓ : ∀ j, 0 < ℓ j) :
    IsLeast {F : Set (J → ℝ) | Convex ℝ F ∧
      IsExtreme ℝ (Set.Ici (0 : J → ℝ)) F ∧ bigSlack ℓ κ ∈ F} (bigFace ℓ κ) := by
  refine ⟨⟨bigFace_convex ℓ κ,bigFace_extreme ℓ κ,bigSlack_nonneg κ hℓ,
    fun j hj => (bigSlack_zero_iff ℓ κ j).mpr hj⟩,?_⟩
  rintro F ⟨_,hF,hs⟩ x hx
  obtain ⟨m,hm⟩ := (big_allowance_iff κ hℓ x).mp (fun j hj => (hx.2 j hj).le)
  let r := (m : ℝ) + 2
  have hr : 1 < r := by dsimp only [r]; linarith only [show 0 ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hr0 : 0 < r := zero_lt_one.trans hr
  let b := 1 - r⁻¹
  have hb : 0 < b := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  let y := b⁻¹ • (bigSlack ℓ κ - r⁻¹ • x)
  have hy : y ∈ Set.Ici (0 : J → ℝ) := by
    intro j
    change 0 ≤ b⁻¹ * (bigSlack ℓ κ j - r⁻¹ * x j)
    apply mul_nonneg (inv_pos.mpr hb).le
    apply sub_nonneg.mpr
    apply (inv_mul_le_iff₀ hr0).mpr
    exact (hm j).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [r]; linarith only [hr]) (bigSlack_nonneg κ hℓ j))
  have he : bigSlack ℓ κ ∈ openSegment ℝ x y := by
    refine ⟨r⁻¹,b,inv_pos.mpr hr0,hb,by dsimp only [b]; abel,?_⟩
    dsimp only [y]
    rw [smul_inv_smul₀ hb.ne']
    abel
  exact (hF.2 hx.1 hy hs he).1

noncomputable def bigCriticalRestriction :
    (J → ℝ) →ₗ[ℝ] (↥(bigCritical ℓ κ) → ℝ) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bigCriticalRestriction_surjective :
    Function.Surjective (bigCriticalRestriction ℓ κ) := by
  classical
  intro y
  refine ⟨fun j => if h : j ∈ bigCritical ℓ κ then y ⟨j,h⟩ else 0,?_⟩
  funext j
  exact dif_pos j.property

theorem bigFace_span :
    Submodule.span ℝ (bigFace ℓ κ) = LinearMap.ker (bigCriticalRestriction ℓ κ) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun j => hx.2 j.val j.property)
  · intro x hx
    have he (j : J) (hj : j ∈ bigCritical ℓ κ) : x j = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
    let u := fun j => max (x j) 0
    let v := fun j => max (-x j) 0
    have hu : u ∈ bigFace ℓ κ :=
      ⟨fun _ => le_max_right _ _,fun j hj => by simp [u,he j hj]⟩
    have hv : v ∈ bigFace ℓ κ :=
      ⟨fun _ => le_max_right _ _,fun j hj => by simp [v,he j hj]⟩
    have huv : u - v = x := funext fun j => max_zero_sub_max_neg_zero_eq_self (x j)
    rw [← huv]
    exact Submodule.sub_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv)

theorem bigFace_codimension :
    Module.finrank ℝ ((J → ℝ) ⧸ Submodule.span ℝ (bigFace ℓ κ)) = bigB ℓ κ := by
  rw [bigFace_span,((bigCriticalRestriction ℓ κ).quotKerEquivOfSurjective
    (bigCriticalRestriction_surjective ℓ κ)).finrank_eq,Module.finrank_pi,Fintype.card_coe,bigB]

end Manin
