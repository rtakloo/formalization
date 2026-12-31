import Manin.RelativeKernel
import Manin.RelativeTangent

/-! Lemma 9.1. Restriction to a dense smooth affine open suffices for
a tangent witness. Use the actual restrictions of the regular functions
in the weight expansion. -/

namespace Manin
universe u
variable {K Y Z F : Type u} [Field K]
    (A : Subalgebra K (Y → K)) {M : Submodule K (Z → K)}
    (res : M →ₗ[K] A.toSubmodule)

noncomputable def relativeOpenTests : Set (M →ₗ[K] K) :=
  (fun D : A.toSubmodule →ₗ[K] K => D.comp res) '' relativeTangents A

theorem relative_open_one {one : (1 : Z → K) ∈ M}
    (hr : res ⟨1,one⟩ = ⟨1,A.one_mem⟩)
    (D : M →ₗ[K] K) (hD : D ∈ relativeOpenTests A res) :
    D ⟨1,one⟩ = 0 := by
  obtain ⟨d,hd,rfl⟩ := hD
  rw [LinearMap.comp_apply,hr]
  exact relative_tangent_one A d hd

theorem relative_open_detect [IsAlgClosed K] {one : (1 : Z → K) ∈ M}
    (hr : res ⟨1,one⟩ = ⟨1,A.one_mem⟩) (hinj : Function.Injective res)
    [IsDomain A] [Algebra.FormallySmooth K A]
    [Field F] [CharZero F] [Algebra K F] [Algebra A F] [IsScalarTower K A F]
    (hi : Function.Injective (algebraMap A F))
    (hfg : (⊤ : IntermediateField K F).FG)
    (f : M) (hf : ¬ ∃ b, ∀ z, f.val z = b) :
    ∃ D ∈ relativeOpenTests A res, D f ≠ 0 := by
  have hn : ¬ ∃ b, ∀ y, (res f).val y = b := by
    rintro ⟨b,hb⟩
    have he : f = b • (⟨1,one⟩ : M) := by
      apply hinj
      rw [map_smul,hr]
      apply Subtype.ext
      funext y
      change (res f).val y = b * 1
      rw [hb,mul_one]
    apply hf
    refine ⟨b,fun z => ?_⟩
    rw [he]
    exact mul_one b
  obtain ⟨d,hd,hne⟩ := relative_tangent_separation A
    (relative_differential_kernel hi (relative_field_kernel hfg)) (res f) hn
  exact ⟨d.comp res,⟨d,hd,rfl⟩,hne⟩

end Manin
