import HilbertAdjointSquareClass

/-! §29, v1 lines 6841–6855. The conductor exponent of a character of a
finite completion is the least level of ray units on which it is trivial.
Units with ‖u − 1‖ < ‖4‖ are squares, so every quadratic character has a
conductor, bounded by any m with q^(−m) < ‖4‖. This gives the two conductor
laws and the square-class input of `adjoint_lift_fiber` for the actual
conductor. The narrow ray quotient, the principal-series conductor sum
(Schmidt §1.2) and Ramakrishnan's twist remain inputs as in F369. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_near_one_square {K : Type} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (h4 : (4:K) ≠ 0) (u : Kˣ) (h : ‖u.val - 1‖ < ‖(4:K)‖) :
    ∃ y : Kˣ, u = y ^ 2 := by
  have hv : ‖(u.val - 1) * (4:K)⁻¹‖ < 1 := by
    rw [norm_mul,norm_inv,← div_eq_mul_inv,div_lt_one (norm_pos_iff.mpr h4)]
    exact h
  obtain ⟨z,_,hz⟩ := adjoint_unit_square _ hv
  have hI := mul_inv_cancel₀ h4
  have hsq : u.val = (1 + 2 * z) ^ 2 := by
    rw [← hz]
    linear_combination (-(u.val - 1)) * hI
  have hy : 1 + 2 * z ≠ 0 := by
    intro h0
    rw [h0] at hsq
    exact u.ne_zero (hsq.trans (by ring))
  refine ⟨Units.mk0 _ hy,Units.ext ?_⟩
  rw [hsq]
  simp only [Units.val_pow_eq_pow_val,Units.val_mk0]

theorem adjoint_local_four {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (4 : fieldAt w) ≠ 0 := by
  intro h
  apply (show (4:F) ≠ 0 by norm_num)
  apply (algebraMap F (fieldAt w)).injective
  rw [map_ofNat,h,map_zero]

theorem adjoint_quadratic_ray {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (ν : (fieldAt w)ˣ →* ℂˣ) (hν : ∀ x, ν x ^ 2 = 1) (m : ℕ)
    (hm : ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ m < ‖(4 : fieldAt w)‖) :
    ∀ u, adjointRayUnit w m u → ν u = 1 := by
  intro u hu
  obtain ⟨y,rfl⟩ := adjoint_near_one_square (adjoint_local_four w) u (hu.2.trans_lt hm)
  rw [map_pow,hν]

/-- The conductor exponent: the least ray level on which the character
is trivial. The value one is a placeholder for characters trivial on no
ray level, which do not occur among quadratic characters. -/
def adjointCharConductor {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (ν : (fieldAt w)ˣ →* ℂˣ) : ℕ :=
  if h : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1 then Nat.find h else 1

theorem adjoint_conductor_zero {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (ν : (fieldAt w)ˣ →* ℂˣ) :
    adjointCharConductor w ν = 0 ↔ ∀ u, adjointRayUnit w 0 u → ν u = 1 := by
  unfold adjointCharConductor
  constructor
  · intro h
    by_cases he : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1
    · rw [dif_pos he] at h
      exact (Nat.find_eq_zero he).mp h
    · rw [dif_neg he] at h
      exact absurd h one_ne_zero
  · intro h
    have he : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1 := ⟨0,h⟩
    rw [dif_pos he]
    exact (Nat.find_eq_zero he).mpr h

/-- Explicit dyadic depth: a quadratic character has conductor at most
m as soon as q^(−m) < ‖4‖. -/
theorem adjoint_conductor_depth {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (ν : (fieldAt w)ˣ →* ℂˣ) (hν : ∀ x, ν x ^ 2 = 1) (m : ℕ)
    (hm : ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹) ^ m < ‖(4 : fieldAt w)‖) :
    adjointCharConductor w ν ≤ m := by
  have he : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1 :=
    ⟨m,adjoint_quadratic_ray w ν hν m hm⟩
  unfold adjointCharConductor
  rw [dif_pos he]
  exact Nat.find_min' he (adjoint_quadratic_ray w ν hν m hm)

theorem adjoint_conductor_ray {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (ν : (fieldAt w)ˣ →* ℂˣ) (hν : ∀ x, ν x ^ 2 = 1) (m : ℕ)
    (hm : adjointCharConductor w ν ≤ m) :
    ∀ u, adjointRayUnit w m u → ν u = 1 := by
  have hq : (1:ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  obtain ⟨M,hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (adjoint_local_four w))
    (inv_lt_one_of_one_lt₀ hq)
  have he : ∃ m : ℕ, ∀ u, adjointRayUnit w m u → ν u = 1 :=
    ⟨M,adjoint_quadratic_ray w ν hν M hM⟩
  unfold adjointCharConductor at hm
  rw [dif_pos he] at hm
  intro u hu
  refine Nat.find_spec he u ⟨hu.1,hu.2.trans ?_⟩
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans hq.le))
    (inv_le_one_of_one_le₀ hq.le) hm

/-- The lift fiber bound of F369 for the actual conductor exponent: the
conductor laws and the finite local square classes are proved. -/
theorem adjoint_lift_fiber_conductor {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F))
    (ray : ∀ m : FinitePlace F → ℕ, (∀ w ∉ E, m w = 0) →
      ∃ (R : Type) (_ : CommGroup R) (_ : Fintype R) (π : mellinClass F →* R),
        Function.Surjective π ∧ ∀ x, π x = 1 → ∃ y : (AdeleRing (𝓞 F) F)ˣ,
          (y : mellinClass F) = x ∧ (∀ v, 0 < (mellinRealUnit v y).val) ∧
          ∀ w, adjointRayUnit w (m w) (mellinFiniteUnit w y)) :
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
  adjoint_lift_fiber E adjointCharConductor adjoint_conductor_zero adjoint_conductor_ray
    (fun w _ => adjoint_local_square_classes w) ray

end QuadraticTwists.Hilbert.Hecke
