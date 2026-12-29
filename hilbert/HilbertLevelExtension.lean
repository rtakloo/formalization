import HilbertFiniteLevel

/-! §24. Extending the common level ideal to the ring of integers
of each completion gives exactly the two congruences in the lower
row of a K₁ representative. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

section
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "i" => algebraMap (𝓞 F) O

theorem extend_prime_self : Ideal.map i v.asIdeal = maximalIdeal O := by
  letI := completion_dvr v
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun a ha => (residue_kernel v a).mpr ha
  obtain ⟨a,ha⟩ := v.intValuation_exists_uniformizer
  have hp : Valued.v ((i a):K) = Multiplicative.ofAdd (-1:ℤ) := by
    change Valued.v (algebraMap (𝓞 F) K a) = _
    rw [valuedAdicCompletion_eq_valuation,valuation_eq_intValuationDef,ha]
  have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer (i a)).mp
    (completion_prime v _ hp)
  rw [he,Ideal.span_singleton_le_iff_mem]
  apply Ideal.mem_map_of_mem
  rw [← residue_kernel,he]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem extend_prime_other (u : HeightOneSpectrum (𝓞 F)) (h : u ≠ v) :
    Ideal.map i u.asIdeal = 1 := by
  rw [Ideal.one_eq_top]
  by_contra hn
  have hu := Ideal.map_le_iff_le_comap.mp (le_maximalIdeal hn)
  exact h (HeightOneSpectrum.ext (u.isMaximal.eq_of_le v.isPrime.ne_top
    (fun a ha => (residue_kernel v a).mp (hu ha))))

end

variable (E : Finset (FinitePlace F)) (R : ↥E → ℕ)

def wwLocalIdeal (w : FinitePlace F) : Ideal (w.maximalIdeal.adicCompletionIntegers F) :=
  Ideal.map (algebraMap (𝓞 F) (w.maximalIdeal.adicCompletionIntegers F)) (wwLevelIdeal E R)

theorem wwLocalIdeal_eq (w : FinitePlace F) :
    wwLocalIdeal E R w = (maximalIdeal (w.maximalIdeal.adicCompletionIntegers F)) ^ localExponent (wwLevelIdeal E R) w := by
  rw [wwLevelIdeal_exponent]
  unfold wwLocalIdeal wwLevelIdeal
  rw [show Ideal.map (algebraMap (𝓞 F) (w.maximalIdeal.adicCompletionIntegers F)) _ =
      Ideal.mapHom (algebraMap (𝓞 F) (w.maximalIdeal.adicCompletionIntegers F)) (∏ v : ↥E, v.val.maximalIdeal.asIdeal ^ R v) from rfl,
    map_prod]
  have ht (v : ↥E) (hv : v.val ≠ w) :
      Ideal.mapHom (algebraMap (𝓞 F) (w.maximalIdeal.adicCompletionIntegers F)) (v.val.maximalIdeal.asIdeal ^ R v) = 1 := by
    rw [Ideal.mapHom_apply,Ideal.map_pow,
      extend_prime_other w.maximalIdeal v.val.maximalIdeal
        (fun h => hv (FinitePlace.maximalIdeal_injective h)),one_pow]
  by_cases hw : w ∈ E
  · rw [dif_pos hw,prod_eq_single_of_mem (⟨w,hw⟩ : ↥E) (mem_univ _)]
    · rw [Ideal.mapHom_apply,Ideal.map_pow,extend_prime_self]
    exact fun v _ h => ht v (fun he => h (Subtype.ext he))
  rw [dif_neg hw,pow_zero]
  exact prod_eq_one fun v _ => ht v (fun he => hw (he ▸ v.property))

theorem wwLocalIdeal_rep (w : FinitePlace F) (m : InvertibleAt w) :
    kOneRep w (localExponent (wwLevelIdeal E R) w) m ↔
      ‖m.val.det‖ = 1 ∧ ‖m.val 0 0‖ ≤ 1 ∧ ‖m.val 0 1‖ ≤ 1 ∧
      (∃ x : (w.maximalIdeal.adicCompletionIntegers F), x ∈ wwLocalIdeal E R w ∧ (x:fieldAt w) = m.val 1 0) ∧
      ‖m.val 1 1‖ ≤ 1 ∧
      (∃ y : (w.maximalIdeal.adicCompletionIntegers F), y ∈ wwLocalIdeal E R w ∧ (y:fieldAt w) = m.val 1 1 - 1) := by
  rw [wwLocalIdeal_eq,kOne_congruence]

end QuadraticTwists.Hilbert.Hecke
