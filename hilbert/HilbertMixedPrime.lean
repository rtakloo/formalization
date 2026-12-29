import HilbertMixedRadical

/-! §25. Charge each active prime to the Hecke ideal and the local
absolute value of the rational parameter. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem mixed_active_prime (E : Finset (FinitePlace F)) (r : Places S K → ℕ)
    (t : Fˣ) (w : FinitePlace F) (hw : w ∈ mixedActive E r t)
    (h : w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w) :
    (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) * w (t:F) ≤
      ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^ mixedPower r w)^2 := by
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  by_cases hr : mixedPower r w = 0
  · have ht : w (t:F) ≠ 1 := by
      rcases mem_union.mp (mem_sdiff.mp hw).1 with hj | ht
      · obtain ⟨j,hfilter,hplace⟩ := mem_image.mp hj
        rw [← hplace,mixed_power_index] at hr
        exact False.elim ((mem_filter.mp hfilter).2 hr)
      exact (FinitePlace.mulSupport_finite t.ne_zero).mem_toFinset.mp ht
    rw [hr,pow_zero] at h
    rw [hr,pow_zero,one_pow]
    have hn : FinitePlace.embedding w.maximalIdeal (t:F) ≠ 0 :=
      (map_ne_zero _).mpr t.ne_zero
    rw [← FinitePlace.norm_embedding_eq] at h
    obtain ⟨i,hi⟩ := integral_order w _ h hn
    rw [FinitePlace.norm_embedding_eq] at hi
    have hpos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr fun e => ht (by simpa [e] using hi)
    rw [hi,Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv,div_le_one (pow_pos hp i)]
    exact le_self_pow₀ hq.le (Nat.ne_of_gt hpos)
  rw [pow_two]
  exact mul_le_mul (le_self_pow₀ hq.le hr) h (w.val.nonneg _) (pow_pos hp _).le

end QuadraticTwists.Hilbert.Hecke
