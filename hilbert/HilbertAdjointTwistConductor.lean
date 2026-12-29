import HilbertAdjointClassQuotient

/-! §29, v1 lines 6845–6855. "The two unramified inducing characters at
such a place would both acquire conductor a(ν_v), giving conductor
2a(ν_v)". For the conductor exponent of F2's AdjointCharConductor, an
unramified twist does not change the conductor, so the conductor sum of
the twisted spherical pair is 2a(ν_v) and its vanishing makes ν_v
unramified. The lift fiber bound of F369 is then stated with no
arithmetic hypothesis: the conductor laws, the finite square classes and
the finite narrow ray quotient are all proved. The principal-series
conductor sum (Schmidt §1.2) and Ramakrishnan's twist remain inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_conductor_twist {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (μ ν : (fieldAt w)ˣ →* ℂˣ) (hμ : adjointCharConductor w μ = 0) :
    adjointCharConductor w (μ * ν) = adjointCharConductor w ν := by
  have hiff (m : ℕ) : (∀ u, adjointRayUnit w m u → (μ * ν) u = 1) ↔
      (∀ u, adjointRayUnit w m u → ν u = 1) := by
    have hu (u : (fieldAt w)ˣ) (h : adjointRayUnit w m u) : (μ * ν) u = ν u := by
      rw [MonoidHom.mul_apply,(adjoint_conductor_zero w μ).mp hμ u
        (adjoint_ray_level_zero w u h.1),one_mul]
    exact ⟨fun H u h => (hu u h).symm.trans (H u h),fun H u h => (hu u h).trans (H u h)⟩
  unfold adjointCharConductor
  by_cases h : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1
  · have h' : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → (μ * ν) u = 1 :=
      h.imp fun m hm => (hiff m).mpr hm
    rw [dif_pos h,dif_pos h']
    exact le_antisymm (Nat.find_min' h' ((hiff _).mpr (Nat.find_spec h)))
      (Nat.find_min' h ((hiff _).mp (Nat.find_spec h')))
  · have h' : ¬ ∃ m : ℕ, ∀ u, adjointRayUnit w m u → (μ * ν) u = 1 :=
      fun ⟨m,hm⟩ => h ⟨m,(hiff m).mp hm⟩
    rw [dif_neg h,dif_neg h']

/-- The conductor of the twisted spherical pair is 2a(ν). -/
theorem adjoint_conductor_pair {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (μ₁ μ₂ ν : (fieldAt w)ˣ →* ℂˣ) (h₁ : adjointCharConductor w μ₁ = 0)
    (h₂ : adjointCharConductor w μ₂ = 0) :
    adjointCharConductor w (μ₁ * ν) + adjointCharConductor w (μ₂ * ν) =
      2 * adjointCharConductor w ν := by
  rw [adjoint_conductor_twist w μ₁ ν h₁,adjoint_conductor_twist w μ₂ ν h₂,two_mul]

/-- A twist between two spherical components is trivial on the units. -/
theorem adjoint_twist_units {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (μ₁ μ₂ ν : (fieldAt w)ˣ →* ℂˣ) (h₁ : adjointCharConductor w μ₁ = 0)
    (h₂ : adjointCharConductor w μ₂ = 0)
    (ht : adjointCharConductor w (μ₁ * ν) + adjointCharConductor w (μ₂ * ν) = 0) :
    ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → ν u = 1 := by
  rw [adjoint_conductor_pair w μ₁ μ₂ ν h₁ h₂] at ht
  have h0 : adjointCharConductor w ν = 0 := by omega
  exact fun u hu => (adjoint_conductor_zero w ν).mp h0 u (adjoint_ray_level_zero w u hu)

/-- The lift fiber bound of F369 with every arithmetic input proved. -/
theorem adjoint_lift_fiber_narrow {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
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
      ∃ ν : ∀ w : FinitePlace F, (fieldAt w)ˣ →* ℂˣ,
        (∀ y : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
          χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
        ∀ w ∉ E, ∃ μ₁ μ₂, adjointCharConductor w μ₁ = 0 ∧ adjointCharConductor w μ₂ = 0 ∧
          adjointCharConductor w (μ₁ * ν w) + adjointCharConductor w (μ₂ * ν w) = 0) →
    (∀ i ∈ Ω, ∀ χ, twisted χ i i → χ ∈ X) ∧
    ∃ tw : (mellinClass F →* ℂˣ) → ι → ι,
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      ∀ t : Finset Λ, ((Ω \ D).filter (fun i => lift i ∈ t)).card ≤ t.card * X.card :=
  adjoint_lift_fiber_conductor E (adjoint_narrow_ray E)

end QuadraticTwists.Hilbert.Hecke
