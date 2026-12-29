import HilbertTranslateTrace

/-! §23. Local Plancherel inversion. The relative input `at_one` is
De la Mora, Explicit Plancherel Measure for PGL₂(F), Thm. 1, p. 584,
applied to the Hecke translates L_g f. The spectral transform on f is
separate test data. We prove the translate identity, finite rank and
trace evaluation, allowing both zero and nonzero multipliers. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

/-- Local group G, Plancherel space Ω and the represented test.
The fields record the required data without constructing the dual. -/
structure LocalPlancherel where
  G : Type
  [grp : Group G]
  [mg : MeasurableSpace G]
  [mm : MeasurableMul G]
  μ : Measure G
  [hμ : μ.IsMulLeftInvariant]
  Ω : Type
  [mo : MeasurableSpace Ω]
  pl : Measure Ω
  X : Ω → Type
  [nr : ∀ σ, NormedAddCommGroup (X σ)]
  [ip : ∀ σ, InnerProductSpace ℂ (X σ)]
  [cp : ∀ σ, CompleteSpace (X σ)]
  ρ : ∀ σ, G → X σ ≃L[ℂ] X σ
  rep : ∀ σ g x v, ρ σ (g*x) v = ρ σ g (ρ σ x v)
  f : G → ℂ
  hf : ∀ σ, testIntegrable μ (ρ σ) f
  A : Ω → ℂ
  h : ∀ σ, X σ
  unit : ∀ σ, ‖h σ‖ = 1
  proj : ∀ σ v, testAction μ (ρ σ) f (hf σ) v =
    A σ • (inner (𝕜:=ℂ) (h σ) v • h σ)
  at_one : ∀ g : G,
    let L := fun σ => testAction μ (ρ σ) (leftTest f g)
      (translated_integrable μ (ρ σ) f (rep σ) (hf σ) g)
    (∀ σ, Module.Finite ℂ (LinearMap.range (L σ))) →
    leftTest f g 1 = ∫ σ, imageTrace (L σ) ∂pl

attribute [instance] LocalPlancherel.grp LocalPlancherel.mg LocalPlancherel.mm
  LocalPlancherel.hμ LocalPlancherel.mo LocalPlancherel.nr LocalPlancherel.ip LocalPlancherel.cp

theorem local_inversion (P : LocalPlancherel) (g : P.G) :
    P.f g = ∫ σ, P.A σ * inner (𝕜:=ℂ) (P.h σ) (P.ρ σ g⁻¹ (P.h σ)) ∂P.pl := by
  have ht (σ) := translated_test_trace P.μ (P.ρ σ) P.f (P.rep σ) (P.hf σ) g
    (P.h σ) (P.unit σ) (P.A σ) (P.proj σ)
  have e := P.at_one g (fun σ => (ht σ).1)
  rw [leftTest,mul_one] at e
  exact e.trans (integral_congr_ae (Filter.Eventually.of_forall fun σ => (ht σ).2))

end QuadraticTwists.Hilbert.Hecke
