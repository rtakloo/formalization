import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Spectrum.Maximal.Localization

/-! §6, Corollary 6.4. On a normal Noetherian affine chart a rational
function outside the coordinate ring fails to be regular at a prime of
height one. The proof uses a maximal denominator ideal and integrality. -/

namespace Manin

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

noncomputable def affineDenominator (R : Type*) [CommRing R] [Algebra R K] (x : K) : Ideal R :=
  (1 : Submodule R K).comap (LinearMap.toSpanSingleton R K x)

theorem mem_affineDenominator {x : K} {a : R} :
    a ∈ affineDenominator R x ↔ ∃ b : R, algebraMap R K b = algebraMap R K a * x := by
  rw [affineDenominator, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
    Submodule.mem_one]

variable [IsNoetherianRing R] {x : K}

theorem exists_prime_affineDenominator (hx : x ∉ Set.range (algebraMap R K)) :
    ∃ y : K, y ∉ Set.range (algebraMap R K) ∧ affineDenominator R x ≤ affineDenominator R y ∧
      (affineDenominator R y).IsPrime := by
  let S : Set (Ideal R) := {P | ∃ y : K, y ∉ Set.range (algebraMap R K) ∧
    affineDenominator R x ≤ P ∧ P = affineDenominator R y}
  have hn : S.Nonempty := ⟨_, x, hx, le_rfl, rfl⟩
  obtain ⟨P, ⟨y, hy, hle, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hn
  refine ⟨y, hy, hle, ?_, ?_⟩
  · apply (Ideal.ne_top_iff_one _).mpr
    simpa only [mem_affineDenominator, map_one, one_mul, Set.mem_range] using hy
  intro a b hab
  by_cases ha : a ∈ affineDenominator R y
  · exact Or.inl ha
  right
  let z := algebraMap R K a * y
  have hsub : affineDenominator R y ≤ affineDenominator R z := by
    intro r hr
    obtain ⟨c,hc⟩ := mem_affineDenominator.mp hr
    exact mem_affineDenominator.mpr ⟨a*c, by rw [map_mul, hc, mul_left_comm]⟩
  have hz : affineDenominator R z ∈ S :=
    ⟨z, fun h => ha (mem_affineDenominator.mpr h), hle.trans hsub, rfl⟩
  have he := hsub.eq_of_not_lt (hmax _ hz)
  rw [he, mem_affineDenominator]
  obtain ⟨c, hc⟩ := mem_affineDenominator.mp hab
  exact ⟨c, by rw [hc, map_mul, mul_comm (algebraMap R K a), mul_assoc]⟩

variable [IsDomain R] [IsFractionRing R K] [IsIntegrallyClosed R]

omit [IsDomain R] in
/-- Multiplication by the fraction preserves any prime strictly below
its denominator ideal. A nonzero such prime would force integrality. -/
theorem prime_below_affineDenominator {Q : Ideal R} (hQ : Q.IsPrime)
    (hx : x ∉ Set.range (algebraMap R K)) (hlt : Q < affineDenominator R x) : Q = ⊥ := by
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := SetLike.exists_of_lt hlt
  obtain ⟨b,hb⟩ := mem_affineDenominator.mp ha
  let M := Submodule.map (Algebra.linearMap R K) Q
  have hM : M ≠ ⊥ := by
    obtain ⟨c,hc,hc'⟩ := (Submodule.ne_bot_iff Q).mp hn
    exact (Submodule.ne_bot_iff _).mpr ⟨_, ⟨c,hc,rfl⟩,
      (IsFractionRing.to_map_eq_zero_iff (K := K)).not.mpr hc'⟩
  apply hx
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine isIntegral_of_smul_mem_submodule M hM
    (Submodule.FG.map (Algebra.linearMap R K) (IsNoetherian.noetherian Q)) x ?_
  rintro _ ⟨c,hc,rfl⟩
  obtain ⟨d,hd⟩ := mem_affineDenominator.mp (hlt.le hc)
  have he : a*d = b*c := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, hb, hd, mul_assoc, mul_comm x]
  have hd' : d ∈ Q := (hQ.mem_or_mem (he.symm ▸ Q.mul_mem_left b hc : a*d ∈ Q)).resolve_left ha'
  exact ⟨d,hd',hd.trans (mul_comm _ _)⟩

omit [IsIntegrallyClosed R] [IsNoetherianRing R] in
theorem affineDenominator_ne_bot (R : Type*) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (x : K) : affineDenominator R x ≠ ⊥ := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hn : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact (Submodule.ne_bot_iff _).mpr ⟨b, mem_affineDenominator.mpr
    ⟨a, (mul_div_cancel₀ _ hn).symm⟩, mem_nonZeroDivisors_iff_ne_zero.mp hb⟩

theorem exists_affine_pole (hx : x ∉ Set.range (algebraMap R K)) :
    ∃ (P : Ideal R) (_ : P.IsPrime), P.height = 1 ∧
      x ∉ Localization.subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors := by
  obtain ⟨y,hy,hle,hP⟩ := exists_prime_affineDenominator hx
  let P := affineDenominator R y
  haveI : P.IsPrime := hP
  refine ⟨P,hP,?_,?_⟩
  · rw [Ideal.height_eq_primeHeight]
    apply le_antisymm
    · rw [Ideal.primeHeight, Order.height_eq_iSup_lt_height]
      refine iSup₂_le fun Q hQ => ?_
      have he : Q.asIdeal = ⊥ := prime_below_affineDenominator Q.isPrime hy hQ
      have hmin : IsMin Q := fun S _ => show Q.asIdeal ≤ S.asIdeal by rw [he]; exact bot_le
      rw [Order.height_eq_zero.mpr hmin, zero_add]
    · have hlt : (⊥ : Ideal R) < P := bot_lt_iff_ne_bot.mpr (affineDenominator_ne_bot R y)
      haveI : (⊥ : Ideal R).IsPrime := Ideal.bot_prime
      exact le_trans le_add_self (Ideal.primeHeight_add_one_le_of_lt hlt)
  · rintro ⟨a,b,hb,rfl⟩
    have hn : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
      fun h => hb (h ▸ P.zero_mem :)
    apply hb
    exact hle (mem_affineDenominator.mpr ⟨a, by rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]⟩)

/-- If the fraction is regular on each principal open indexed by S,
the resulting height-one point lies on their common closed complement.
Regularity here is the explicit condition that a power clears the denominator. -/
theorem exists_affine_boundary_pole (hx : x ∉ Set.range (algebraMap R K))
    {S : Set R} (hreg : ∀ a ∈ S, ∃ n : ℕ, a ^ n ∈ affineDenominator R x) :
    ∃ (P : Ideal R) (_ : P.IsPrime), P.height = 1 ∧ S ⊆ P ∧
      x ∉ Localization.subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors ∧
      ¬ IsIntegral (Localization.subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors) x := by
  obtain ⟨P,hP,hht,hpole⟩ := exists_affine_pole hx
  let A := Localization.subalgebra.ofField K _ P.primeCompl_le_nonZeroDivisors
  refine ⟨P,hP,hht,?_,hpole,?_⟩
  · intro a ha
    obtain ⟨n,hn⟩ := hreg a ha
    apply hP.mem_of_pow_mem n
    by_contra h
    obtain ⟨b,hb⟩ := mem_affineDenominator.mp hn
    have hne : algebraMap R K (a ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr fun he => h (he ▸ P.zero_mem :)
    apply hpole
    refine ⟨b,a ^ n,h,?_⟩
    rw [hb, mul_comm (algebraMap R K (a ^ n)), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  · haveI : IsIntegrallyClosed A :=
      isIntegrallyClosed_of_isLocalization A _ P.primeCompl_le_nonZeroDivisors
    intro hi
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    apply hpole
    change (y : K) = x at hy
    exact hy ▸ y.property

end Manin
