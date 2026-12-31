import Manin.UnitaryArch

/-! Continuity of the archimedean norm and the positive diagonal for
the idèle topology, including the inverse coordinates of the diagonal. -/

namespace Manin

open NumberField InfinitePlace InfinitePlace.Completion IsDedekindDomain

private theorem continuous_mixed (K : Type) [Field K] [NumberField K] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K) := by
  change Continuous (fun x : (v : InfinitePlace K) → v.Completion =>
    ((fun v : {v : InfinitePlace K // IsReal v} => extensionEmbeddingOfIsReal v.2 (x v)),
     (fun v : {v : InfinitePlace K // IsComplex v} => extensionEmbedding v.1 (x v))))
  refine Continuous.prodMk ?_ ?_
  · apply continuous_pi
    intro v
    exact (isometry_extensionEmbedding_of_isReal v.2).continuous.comp
      (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)
  · apply continuous_pi
    intro v
    exact (isometry_extensionEmbedding v.1).continuous.comp
      (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)

theorem unitaryArchNorm_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryArchNorm (K := K)) := by
  have h : Continuous (fun x : NarrowIdele K => x.val.1) :=
    continuous_fst.comp (Units.continuous_val (M := AdeleRing (𝓞 K) K))
  exact (mixedEmbedding.continuous_norm K).comp ((continuous_mixed K).comp h)

private theorem continuous_infinite_diagonal (K : Type) [Field K] [NumberField K] :
    Continuous (fun t : ℝ => (unitaryArch K t).val.1) := by
  let f := fun t : ℝ => (unitaryArch K t).val.1
  have he (t : ℝ) : InfiniteAdeleRing.ringEquiv_mixedSpace K (f t) =
      (fun _ => Real.exp t, fun _ => (Real.exp t : ℂ)) :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply
      (fun _ => Real.exp t, fun _ => (Real.exp t : ℂ))
  change Continuous (fun t : ℝ => (f t : (v : InfinitePlace K) → v.Completion))
  apply continuous_pi
  intro v
  by_cases hv : IsReal v
  · apply (isometry_extensionEmbedding_of_isReal hv).comp_continuous_iff.mp
    have h (t : ℝ) : extensionEmbeddingOfIsReal hv (f t v) = Real.exp t :=
      congrFun (congrArg Prod.fst (he t)) ⟨v, hv⟩
    simp only [Function.comp_def, h]
    exact Real.continuous_exp
  · apply (isometry_extensionEmbedding v).comp_continuous_iff.mp
    have h (t : ℝ) : extensionEmbedding v (f t v) = (Real.exp t : ℂ) :=
      congrFun (congrArg Prod.snd (he t)) ⟨v, not_isReal_iff_isComplex.mp hv⟩
    simp only [Function.comp_def, h]
    exact Complex.continuous_ofReal.comp Real.continuous_exp

theorem unitaryArch_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryArch K) := by
  have h : Continuous (fun t : ℝ => (unitaryArch K t).val) :=
    (continuous_infinite_diagonal K).prodMk (continuous_const (y := (1 : FiniteAdeleRing (𝓞 K) K)))
  exact Units.continuous_iff.mpr ⟨h, h.comp continuous_neg⟩

end Manin
