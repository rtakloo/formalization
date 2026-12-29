import HilbertIndexRange

/-! §25, regular mixed support. The torus parameter lies in the
inverse of the product of the fixed modulus and the Hecke ideal. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem mixed_denominator (L : Ideal (𝓞 F)) (hl : L ≠ ⊥) (r : Places S K → ℕ) (t : Fˣ)
    (hgood : ∀ q, goodPlace q (t:F) ≤ normP q ^ r q)
    (hrest : ∀ v : HeightOneSpectrum (𝓞 F), (∀ q : Places S K, goodPrime q ≠ v) →
      ∃ n : ℕ, L ≤ v.asIdeal ^ n ∧ FinitePlace.mk v (t:F) ≤ (Ideal.absNorm v.asIdeal:ℝ)^n) :
    (t:F) ∈ (1:J)/((L * idealIndex r : Ideal (𝓞 F)):J) := by
  classical
  have hi : idealIndex r ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  suffices h : ((↑(t⁻¹) : F))⁻¹ ∈ (1:J)/((L * idealIndex r : Ideal (𝓞 F)):J) by
    simpa only [Units.val_inv_eq_inv_val,inv_inv] using h
  apply inverse_local _ (mul_ne_zero hl hi) t⁻¹
  intro v
  have hv : ∃ n : ℕ, L * idealIndex r ≤ v.asIdeal ^ n ∧
      FinitePlace.mk v (t:F) ≤ (Ideal.absNorm v.asIdeal:ℝ)^n := by
    by_cases he : ∃ q : Places S K, goodPrime q = v
    · obtain ⟨q,rfl⟩ := he
      exact ⟨r q,Ideal.mul_le_left.trans (Ideal.dvd_iff_le.mp
        (dvd_prod_of_mem (fun p : Places S K => p.val ^ r p) (mem_univ q))),hgood q⟩
    obtain ⟨n,hn,ht⟩ := hrest v (not_exists.mp he)
    exact ⟨n,Ideal.mul_le_right.trans hn,ht⟩
  obtain ⟨n,hn,ht⟩ := hv
  refine ⟨n,hn,?_⟩
  rw [Units.val_inv_eq_inv_val,map_inv₀,Real.rpow_neg (by positivity),Real.rpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le ((FinitePlace.mk v).val.pos t.ne_zero) ht

end QuadraticTwists.Hilbert.Hecke
