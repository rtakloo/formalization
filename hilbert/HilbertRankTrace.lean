import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! §23. Finite-rank trace on a possibly infinite-dimensional local
representation. Restriction to the image also handles a zero scalar. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open LinearMap
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

def imageTrace (T : X →ₗ[ℂ] X) :=
  LinearMap.trace ℂ (LinearMap.range T)
    (T.rangeRestrict.comp (LinearMap.range T).subtype)

theorem image_rank_one (T : X →ₗ[ℂ] X) (h v : X) (hh : ‖h‖ = 1)
    (ht : ∀ x, T x = inner (𝕜:=ℂ) h x • v) :
    Module.Finite ℂ (LinearMap.range T) ∧ imageTrace T = inner (𝕜:=ℂ) h v := by
  have h0 : inner (𝕜:=ℂ) h h = 1 := by rw [inner_self_eq_norm_sq_to_K,hh]; simp
  have hv : v ∈ LinearMap.range T := ⟨h,by rw [ht,h0,one_smul]⟩
  have he : LinearMap.range T = Submodule.span ℂ {v} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  haveI : Module.Finite ℂ (LinearMap.range T) := by rw [he]; infer_instance
  refine ⟨inferInstance,?_⟩
  let f : LinearMap.range T →ₗ[ℂ] ℂ :=
    (innerSL ℂ h).toLinearMap.comp (LinearMap.range T).subtype
  let g : ℂ →ₗ[ℂ] LinearMap.range T := LinearMap.id.smulRight ⟨v,hv⟩
  have hg : T.rangeRestrict.comp (LinearMap.range T).subtype = g.comp f := by
    ext x
    exact ht x.val
  have hf : f.comp g = inner (𝕜:=ℂ) h v • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    apply LinearMap.ext
    intro z
    change inner (𝕜:=ℂ) h (z • v) = inner (𝕜:=ℂ) h v * z
    rw [inner_smul_right,mul_comm]
  rw [imageTrace,hg,trace_comp_comm',hf,map_smul,trace_id,Module.finrank_self]
  simp

theorem translated_rank_trace (L T U : X →ₗ[ℂ] X) (h : X) (hh : ‖h‖ = 1)
    (a : ℂ) (ht : ∀ x, T x = a • (inner (𝕜:=ℂ) h x • h)) (hl : L = U.comp T) :
    Module.Finite ℂ (LinearMap.range L) ∧ imageTrace L = a * inner (𝕜:=ℂ) h (U h) := by
  have e (x : X) : L x = inner (𝕜:=ℂ) h x • (a • U h) := by
    rw [hl,comp_apply,ht,map_smul,map_smul,smul_comm]
  rw [← inner_smul_right]
  exact image_rank_one L h (a • U h) hh e

end QuadraticTwists.Hilbert.Hecke
