import HilbertMixedAdeleAction

/-! §25, v1 lines 5669–5678. Unfold the mixed kernel on the product of
the two axis domains. The norm integral series is an explicit obligation.
No choice of cutoff passes through the integral or the sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (Additive Fˣ × F)
local notation "ι" => algebraMap F U
attribute [local instance] adelicMeas adelicBorel axisAction addA mixedTorusAction
  mixedTorusVAdd mixedPlaneAction
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable [MeasurableSpace (AdeleRing (𝓞 F) F)ˣ] [MeasurableMul (AdeleRing (𝓞 F) F)ˣ]
variable {μ : Measure (AdeleRing (𝓞 F) F)ˣ} {η : Measure (AdeleRing (𝓞 F) F)} [SFinite μ] [SFinite η]
    [μ.IsMulLeftInvariant] [η.IsAddLeftInvariant]

omit [Countable F] in
theorem mixed_plane_preserving (g : G) :
    MeasurePreserving (fun p : Uˣ × U => g +ᵥ p) (μ.prod η) (μ.prod η) :=
  (measurePreserving_mul_left μ (Units.map (ι).toMonoidHom g.1.toMul)).prod
    (measurePreserving_add_left η (ι g.2))

def mixedDomainTerm (ψ : U → ℂ) (f : Matrix (Fin 2) (Fin 2) U → ℂ)
    (D : Uˣ) (δ : Option F) (p : Uˣ × U) : ℂ :=
  ψ p.2 * f (mixedOrbitMatrix ι p.1 (mixedCell δ) p.2 D)

theorem mixed_domain_integral {s : Set Uˣ} {t : Set U}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ y, ψ (ι y) = 1) (f : Matrix (Fin 2) (Fin 2) U → ℂ) (D : Uˣ)
    (hi : ∀ δ, Integrable (mixedDomainTerm ψ f D δ) (μ.prod η))
    (hm : Summable fun δ => ∫ p, ‖mixedDomainTerm ψ f D δ p‖ ∂μ.prod η) :
    (∫ p in s ×ˢ t, ψ p.2 * (∑' q : RationalPGL F,
      f (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 D)) ∂μ.prod η) =
      ∑' δ, ∫ p, mixedDomainTerm ψ f D δ p ∂μ.prod η := by
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable (Additive Fˣ) := (Additive.toMul : Additive Fˣ ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  letI : MeasurableConstVAdd G (Uˣ × U) :=
    ⟨fun g => (mixed_plane_preserving (μ := μ) (η := η) g).measurable⟩
  letI : MeasurableVAdd G (Uˣ × U) := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G (Uˣ × U) (μ.prod η) :=
    ⟨fun g a h => (mixed_plane_preserving (μ := μ) (η := η) g).measure_preimage h.nullMeasurableSet⟩
  simp_rw [mixed_adele_reindex ψ ha hp f]
  exact unfold_orbits (mixed_domain_prod hs ht) (mixedDomainTerm ψ f D) hi hm

end QuadraticTwists.Hilbert.Hecke
