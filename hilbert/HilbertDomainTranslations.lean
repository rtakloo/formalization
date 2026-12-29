import HilbertOrbitRep
import HilbertUpperUnfold

/-! §25. Rational corrections after translation on the additive
fundamental domain of the adeles. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv

theorem domain_translations {μ : Measure U} [μ.IsAddLeftInvariant] {s : Set U}
    (hs : IsAddFundamentalDomain F s μ) (h : U) :
    ∃ τ : U → U, MeasurePreserving τ (μ.restrict s) (μ.restrict s) ∧
      ∀ᵐ x ∂μ.restrict s, ∃ b : F, τ x = x + h + algebraMap F U b := by
  have hc (g : F) (x : U) : (g +ᵥ x) + h = g +ᵥ (x + h) :=
    add_assoc (algebraMap F U g) x h
  obtain ⟨τ,hτ,he⟩ := rep_action hs _ (measurePreserving_add_right μ h) hc
  refine ⟨τ,hτ,ae_restrict_of_ae ?_⟩
  filter_upwards [he] with x hx
  obtain ⟨g,hg⟩ := hx
  exact ⟨g,hg.trans (add_comm (algebraMap F U g) (x+h))⟩

end QuadraticTwists.Hilbert.Hecke
