import Manin.RayAligned

/-! The sign and congruence conditions on the diagonal are exactly
the local conditions on the principal generator of a narrow relation. -/
namespace Manin
open NumberField IsDedekindDomain InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

omit [NumberField K] in
theorem ray_real_place (σ : K →+* ℝ) :
    ∃ v : {v : InfinitePlace K // IsReal v}, embedding_of_isReal v.property = σ := by
  let φ := Complex.ofRealHom.comp σ
  have hr : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact Complex.conj_ofReal _
  refine ⟨⟨InfinitePlace.mk φ,φ,hr,rfl⟩,?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [embedding_of_isReal_apply,embedding_mk_eq_of_isReal hr]
  rfl

theorem ray_diagonal_iff (a : Kˣ) :
    RayAligned q (narrowDiagonal K a) ↔ NarrowLocal q a := by
  have hreal : InfiniteAdeleRing.ringEquiv_mixedSpace K (narrowDiagonal K a).val.1 =
      mixedEmbedding K (a : K) := InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K |>.symm
  have hfin (v : HeightOneSpectrum (𝓞 K)) :
      Valued.v ((narrowDiagonal K a).val.2 v - 1) = v.valuation K ((a : K) - 1) := by
    rw [← v.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap K (v.adicCompletion K) (a : K) - 1) =
      Valued.v (algebraMap K (v.adicCompletion K) ((a : K) - 1))
    rw [map_sub (algebraMap K (v.adicCompletion K)),map_one]
  unfold RayAligned NarrowLocal
  simp only [hreal,hfin,mixedEmbedding.mixedEmbedding_apply_isReal]
  apply and_congr_left
  intro _
  refine ⟨fun h σ => ?_,fun h v => h _⟩
  obtain ⟨v,rfl⟩ := ray_real_place σ
  exact h v

end Manin
