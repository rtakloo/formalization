import HilbertTestSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! §23. Normalized averaging over a compact open subgroup.
Its range is exactly the fixed subspace. Symmetry follows from
unitarity and left invariance on that subspace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory LinearMap
variable (D : TestDual) (L : Subgroup D.G)

def invariantSpace (σ : D.Ω) : Submodule ℂ (D.X σ) where
  carrier := {v | ∀ g ∈ L, D.ρ σ g v = v}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv g hg
    rw [map_add,hu g hg,hv g hg]
  smul_mem' := by
    intro a u hu g hg
    rw [map_smul,hu g hg]

variable (hc : IsCompact (L : Set D.G))

def levelAverage (h : IsCompact (L : Set D.G)) : FamilyOp D := fun σ =>
  { toFun := fun v => (D.μ.real L)⁻¹ • ∫ g in L, D.ρ σ g v ∂D.μ
    map_add' := by
      intro u v
      simp only [map_add]
      rw [integral_add ((D.cont σ u).continuousOn.integrableOn_compact h)
        ((D.cont σ v).continuousOn.integrableOn_compact h),smul_add]
    map_smul' := by
      intro a v
      simp only [map_smul,RingHom.id_apply,integral_smul]
      rw [smul_comm] }

theorem level_mem (σ : D.Ω) (v : D.X σ) :
    levelAverage D L hc σ v ∈ invariantSpace D L σ := by
  intro k hk
  let f := (L : Set D.G).indicator (fun g => D.ρ σ g v)
  have he : (∫ g in L, D.ρ σ g v ∂D.μ) = ∫ g, f g ∂D.μ :=
    (integral_indicator hc.measurableSet).symm
  have hf (g) : D.ρ σ k (f g) = f (k*g) := by
    have hh : k*g ∈ L ↔ g ∈ L := L.mul_mem_cancel_left hk
    by_cases hg : g ∈ L
    · rw [show f g = D.ρ σ g v from Set.indicator_of_mem hg _,
        show f (k*g) = D.ρ σ (k*g) v from Set.indicator_of_mem (hh.mpr hg) _,D.rep]
    rw [show f g = 0 from Set.indicator_of_not_mem hg _,map_zero]
    exact (Set.indicator_of_not_mem (mt hh.mp hg) _).symm
  change D.ρ σ k ((D.μ.real L)⁻¹ • ∫ g in L, D.ρ σ g v ∂D.μ) =
    (D.μ.real L)⁻¹ • ∫ g in L, D.ρ σ g v ∂D.μ
  rw [he,← Complex.coe_smul,map_smul,
    ← (D.ρ σ k).integral_comp_comm]
  simp_rw [hf]
  rw [integral_mul_left_eq_self]

variable (hv : 0 < D.μ.real L)
include hv

theorem level_id (σ : D.Ω) (v : D.X σ) (h : v ∈ invariantSpace D L σ) :
    levelAverage D L hc σ v = v := by
  change (D.μ.real L)⁻¹ • (∫ g in L, D.ρ σ g v ∂D.μ) = v
  rw [setIntegral_congr_fun hc.measurableSet (g:=fun _ => v) h,setIntegral_const,
      inv_smul_smul₀ hv.ne']

theorem level_range (σ : D.Ω) : range (levelAverage D L hc σ) = invariantSpace D L σ := by
  ext v
  exact ⟨by rintro ⟨u,rfl⟩; exact level_mem D L hc σ u,fun h => ⟨v,level_id D L hc hv σ v h⟩⟩

theorem level_pair (σ : D.Ω) (a b : D.X σ) (ha : a ∈ invariantSpace D L σ) :
    inner (𝕜:=ℂ) a (levelAverage D L hc σ b) = inner (𝕜:=ℂ) a b := by
  have he (g : D.G) (hg : g ∈ (L : Set D.G)) :
      inner (𝕜:=ℂ) a (D.ρ σ g b) = inner (𝕜:=ℂ) a b := by
    let U : D.X σ →ₗᵢ[ℂ] D.X σ :=
      { (D.ρ σ g).toLinearEquiv.toLinearMap with norm_map' := D.norm σ g }
    have hh : inner (𝕜:=ℂ) (D.ρ σ g a) (D.ρ σ g b) = inner (𝕜:=ℂ) a b := U.inner_map_map a b
    rw [ha g hg] at hh
    exact hh
  change inner (𝕜:=ℂ) a ((D.μ.real L)⁻¹ • ∫ g in L, D.ρ σ g b ∂D.μ) = _
  rw [← Complex.coe_smul,inner_smul_right,
    ← integral_inner ((D.cont σ b).continuousOn.integrableOn_compact hc) a,
    setIntegral_congr_fun hc.measurableSet (g:=fun _ => inner (𝕜:=ℂ) a b) he,
    setIntegral_const,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hv.ne',
    Complex.ofReal_one,one_mul]

theorem level_symmetric (σ : D.Ω) : (levelAverage D L hc σ).IsSymmetric := by
  intro a b
  rw [← level_pair D L hc hv σ _ b (level_mem D L hc σ a),← inner_conj_symm,
    level_pair D L hc hv σ _ a (level_mem D L hc σ b),inner_conj_symm]

end QuadraticTwists.Hilbert.Hecke
