import HilbertAdjointHeckeComponents

/-! §29, v1 lines 6845–6855 and 6889–6895. The lift fiber bound with the
twisting characters given as idèle class characters only: each twist has
finite conductor and is unramified outside E ("a quadratic character ν
taking one member to another by twisting must be unramified at every
finite v ∉ S₀"). Its local components and their product formula are
constructed, so no local character data is assumed. The deduction of the
unramifiedness from the principal-series conductor sum is
`adjoint_twist_units`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-- An idèle class character of finite conductor that is unramified
outside E has local components with the spherical conductor pair of
F369 outside E. -/
theorem adjoint_hecke_pair {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) (χ : mellinClass F →* ℂˣ)
    (T : Finset (FinitePlace F)) (n : FinitePlace F → ℕ) (hn : ∀ w ∉ T, n w = 0)
    (fc : ∀ y : (AdeleRing (𝓞 F) F)ˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1)
    (unr : ∀ w ∉ E, ∀ x : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v x).val) →
      ‖(mellinFiniteUnit w x).val‖ = 1 →
      (∀ w' : FinitePlace F, w' ≠ w → mellinFiniteUnit w' x = 1) → χ (x : mellinClass F) = 1) :
    ∃ ν : ∀ w : FinitePlace F, (fieldAt w)ˣ →* ℂˣ,
      (∀ y : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      ∀ w ∉ E, ∃ μ₁ μ₂, adjointCharConductor w μ₁ = 0 ∧ adjointCharConductor w μ₂ = 0 ∧
        adjointCharConductor w (μ₁ * ν w) + adjointCharConductor w (μ₂ * ν w) = 0 := by
  obtain ⟨ν,prod,spec,_⟩ := adjoint_hecke_components χ T n hn fc
  refine ⟨ν,prod,fun w hw => ?_⟩
  have c1 : adjointCharConductor w (1 : (fieldAt w)ˣ →* ℂˣ) = 0 :=
    (adjoint_conductor_zero w 1).mpr fun u _ => rfl
  have cν : adjointCharConductor w (ν w) = 0 := by
    refine (adjoint_conductor_zero w (ν w)).mpr fun u hu => ?_
    obtain ⟨x,hre,hself,hoff⟩ := adjoint_local_idele w u
    have hpos (v : InfinitePlace F) : 0 < (mellinRealUnit v x).val := by
      rw [hre v,Units.val_one]
      exact zero_lt_one
    rw [spec w u x hpos hself hoff]
    exact unr w hw x hpos (by rw [hself]; exact hu.1) hoff
  refine ⟨1,1,c1,c1,?_⟩
  rw [adjoint_conductor_twist w 1 (ν w) c1,cν]

theorem adjoint_lift_fiber_hecke {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F)) :
    ∃ X : Finset (mellinClass F →* ℂˣ), (1 : mellinClass F →* ℂˣ) ∈ X ∧
    ∀ (ι Λ : Type) (Ω D : Finset ι) (lift : ι → Λ)
      (ω : ι → (mellinClass F →* ℂˣ)) (twisted : (mellinClass F →* ℂˣ) → ι → ι → Prop)
      (agree : ι → ι → FinitePlace F → Prop),
    (∀ i ∈ Ω, ∀ j ∈ Ω, ω i = ω j) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i j k, twisted χ i j → twisted χ i k → j = k) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      (∀ x, ω j x = ω i x * χ x ^ 2) ∧
      (∃ (T : Finset (FinitePlace F)) (n : FinitePlace F → ℕ), (∀ w ∉ T, n w = 0) ∧
        ∀ y : (AdeleRing (𝓞 F) F)ˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1) ∧
      ∀ w ∉ E, ∀ x : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v x).val) →
        ‖(mellinFiniteUnit w x).val‖ = 1 →
        (∀ w' : FinitePlace F, w' ≠ w → mellinFiniteUnit w' x = 1) →
        χ (x : mellinClass F) = 1) →
    (∀ i ∈ Ω, ∀ χ, twisted χ i i → χ ∈ X) ∧
    ∃ tw : (mellinClass F →* ℂˣ) → ι → ι,
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      ∀ t : Finset Λ, ((Ω \ D).filter (fun i => lift i ∈ t)).card ≤ t.card * X.card := by
  obtain ⟨X,h1,hX⟩ := adjoint_lift_fiber_narrow E
  refine ⟨X,h1,?_⟩
  intro ι Λ Ω D lift ω twisted agree central same ram unique data
  refine hX ι Λ Ω D lift ω twisted agree central same ram unique ?_
  intro χ i j hi hj ht
  obtain ⟨hω,⟨T,n,hn,fc⟩,unr⟩ := data χ i j hi hj ht
  exact ⟨hω,adjoint_hecke_pair E χ T n hn fc unr⟩

end QuadraticTwists.Hilbert.Hecke
