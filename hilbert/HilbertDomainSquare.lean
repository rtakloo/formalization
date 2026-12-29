import HilbertDomainTranslations

/-! §25. The square of a null-measurable additive domain tiles the
adelic plane for the coordinatewise action. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (F × F)
attribute [local instance] adelicMeas planeAction axisAction

theorem domain_square {μ : Measure U} {s : Set U}
    (h : IsAddFundamentalDomain F s μ) :
    IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ) := by
  refine ⟨h.nullMeasurableSet.prod h.nullMeasurableSet,?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.ae_covers,
       Measure.quasiMeasurePreserving_snd.ae h.ae_covers] with z hz hw
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := hw
    exact ⟨(a,b),ha,hb⟩
  intro a b hab
  by_cases hf : a.1 = b.1
  · have hs : a.2 ≠ b.2 := fun e => hab (Prod.ext hf e)
    have hm (x : G) : x +ᵥ (s ×ˢ s) ⊆ Prod.snd ⁻¹' (x.2 +ᵥ s) := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y.2,hy.2,rfl⟩
    exact ((h.aedisjoint hs).preimage Measure.quasiMeasurePreserving_snd).mono (hm _) (hm _)
  have hm (x : G) : x +ᵥ (s ×ˢ s) ⊆ Prod.fst ⁻¹' (x.1 +ᵥ s) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.1,hy.1,rfl⟩
  exact ((h.aedisjoint hf).preimage Measure.quasiMeasurePreserving_fst).mono (hm _) (hm _)

end QuadraticTwists.Hilbert.Hecke
