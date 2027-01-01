import Manin.HomLocalCharacter

/-! Proposition 13.1, local measures. The finite local characters attached to the global
trace multiply to exp(2πi Tr(a)) on the number field. With the archimedean factor
exp(-2πi Tr(a)) this is the relation that makes the product trivial on the number field. -/
namespace Manin
open IsDedekindDomain NumberField
open scoped NumberField FourierTransform

variable {K : Type*} [Field K] [NumberField K]

/-- An element of the number field is integral at all but finitely many finite places. -/
theorem hom_local_poles_finite (a : K) :
    {v : HeightOneSpectrum (𝓞 K) | ¬ v.valuation K a ≤ 1}.Finite := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
  have hs0 := nonZeroDivisors.ne_zero hs
  have h0 : Ideal.span {s} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact hs0
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  by_contra hd
  refine hv ?_
  have h1 : v.valuation K (s : K) = 1 :=
    le_antisymm (v.valuation_le_one s)
      (not_lt.mp fun h => hd ((v.valuation_lt_one_iff_dvd s).mp h))
  rw [map_div₀]
  exact (congrArg _ h1).trans_le ((div_one _).trans_le (v.valuation_le_one r))

/-- The product over the finite places of the local characters at an element a of the number
field is exp(2πi Tr(a)). -/
theorem hom_local_character_product (a : K) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      homLocalCharacter v (algebraMap K (v.adicCompletion K) a) =
        𝐞 ((Algebra.trace ℚ K a : ℚ) : ℝ) := by
  classical
  have hf := hom_local_poles_finite a
  let b : HeightOneSpectrum (𝓞 K) → K := fun v =>
    (hom_local_approx v (algebraMap K (v.adicCompletion K) a)).choose
  have hb (v : HeightOneSpectrum (𝓞 K)) :=
    (hom_local_approx v (algebraMap K (v.adicCompletion K) a)).choose_spec
  have h1 (v : HeightOneSpectrum (𝓞 K)) :
      homLocalCharacter v (algebraMap K (v.adicCompletion K) a) = homLocalPhase (b v) := rfl
  have hsub : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      homLocalCharacter v (algebraMap K (v.adicCompletion K) a)) ⊆ hf.toFinset := by
    intro v hv
    rw [Set.Finite.coe_toFinset]
    intro h
    exact hv (hom_local_character_integer v ((hom_local_valued v a).trans_le h))
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  simp only [h1]
  have hsum (T : Finset (HeightOneSpectrum (𝓞 K))) :
      ∏ v ∈ T, homLocalPhase (b v) = homLocalPhase (∑ v ∈ T, b v) := by
    refine Finset.induction_on T ?_ fun {v T} hv ih => ?_
    · rw [Finset.prod_empty, Finset.sum_empty]
      exact (hom_local_phase_integer (0 : 𝓞 K)).symm.trans (congrArg _ (map_zero _))
    · rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, hom_local_phase_add]
  rw [hsum]
  have hi : ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K (a - ∑ v ∈ hf.toFinset, b v) ≤ 1 := by
    intro w
    by_cases hw : w ∈ hf.toFinset
    · rw [← Finset.add_sum_erase _ _ hw, ← sub_sub]
      refine Valuation.map_sub_le _ ?_ (Valuation.map_sum_le _ fun v hv => ?_)
      · have h2 := (hb w).2
        rw [← map_sub] at h2
        exact (hom_local_valued w _).symm.trans_le h2
      · exact (hb v).1 w (Finset.ne_of_mem_erase hv).symm
    · have hwa : w.valuation K a ≤ 1 := by
        rw [Set.Finite.mem_toFinset] at hw
        exact not_not.mp hw
      refine Valuation.map_sub_le _ hwa (Valuation.map_sum_le _ fun v hv => ?_)
      exact (hb v).1 w fun h => hw (h ▸ hv)
  obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hi
  have h3 : homLocalPhase (a - ∑ v ∈ hf.toFinset, b v) = 1 := by
    rw [← hc]
    exact hom_local_phase_integer c
  have h4 := hom_local_phase_add (a - ∑ v ∈ hf.toFinset, b v) (∑ v ∈ hf.toFinset, b v)
  rw [sub_add_cancel, h3, one_mul] at h4
  exact h4.symm

end Manin
