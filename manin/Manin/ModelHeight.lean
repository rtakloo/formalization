import Manin.PlaceEquation

/-! Lemma 6.2. At a first contact with one boundary component,
all other equations are units. Only that component contributes to
the local logarithmic height and its scalar pairing. -/
namespace Manin
open IsDedekindDomain IsLocalRing
open scoped NumberField
universe u
variable {K : Type u} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {ι A : Type u} [CommRing A] [Algebra (MvPolynomial ι (v.adicCompletionIntegers K)) A]
    {g : A →+* (v.adicCompletionIntegers K) ⧸ maximalIdeal (v.adicCompletionIntegers K)}
    {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℝ V]

theorem model_height (t : EtalePoint ι g) (j : J) (a : J → A) (e : J → V) (κ : V →ₗ[ℝ] ℝ)
    (hj : g (a j) = 0)
    (h₂ : (Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ 2)).comp
      t.hom (a j) ≠ 0)
    (hu : ∀ k, k ≠ j → g (a k) ≠ 0) :
    (∀ k, t.hom (a k) ≠ 0) ∧
    (∑ k, Real.log ‖(t.hom (a k) : v.adicCompletion K)‖⁻¹ • e k) =
      Real.log (Ideal.absNorm v.asIdeal) • e j ∧
    Real.exp (κ (∑ k, Real.log ‖(t.hom (a k) : v.adicCompletion K)‖⁻¹ • e k)) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ κ (e j) := by
  have hne (k : J) : t.hom (a k) ≠ 0 := by
    intro h
    by_cases hk : k = j
    · subst k
      exact h₂ (by rw [RingHom.comp_apply, h, map_zero])
    · exact hu k hk (by rw [← t.reduction, h, map_zero])
  have he : (∑ k, Real.log ‖(t.hom (a k) : v.adicCompletion K)‖⁻¹ • e k) =
      Real.log (Ideal.absNorm v.asIdeal) • e j := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [place_etale_contact_norm v t hj h₂, inv_inv]
    · intro k _ hk
      rw [place_etale_frame v t (hu k hk), inv_one, Real.log_one, zero_smul]
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast (zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v))
  exact ⟨hne, he, by rw [he, map_smul, smul_eq_mul, Real.rpow_def_of_pos hq]⟩

end Manin
