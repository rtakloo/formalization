import Manin.ValuationCompact

/-! §8, Lemma 8.1. The finite part of the adelic test is a locally
constant, compactly supported function on the restricted product. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors

/-- All but finitely many local factors are identically one on the
distinguished open sets. One restricted-product neighborhood controls
all of these coordinates simultaneously. -/
theorem valuation_restricted_finprod {ι : Type*} {R : ι → Type*}
    [∀ i, TopologicalSpace (R i)] {O : ∀ i, Set (R i)} (hO : ∀ i, IsOpen (O i))
    {f : ∀ i, R i → ℂ} (hf : ∀ i, IsLocallyConstant (f i))
    (h1 : ∀ᶠ i in cofinite, ∀ z ∈ O i, f i z = 1) :
    IsLocallyConstant (fun x : RestrictedProduct R O cofinite => ∏ᶠ i, f i (x i)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let good (i : ι) := x i ∈ O i ∧ ∀ z ∈ O i, f i z = 1
  have hgood : ∀ᶠ i in cofinite, good i := x.property.and h1
  have hbad : {i | ¬ good i}.Finite := eventually_cofinite.mp hgood
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i ∈ {i | ¬ good i}, f i (y i) = f i (x i) := by
    refine hbad.eventually_all.mpr fun i _ => ?_
    have he : Continuous (fun y : RestrictedProduct R O cofinite => y i) :=
      (continuous_apply i).comp (RestrictedProduct.continuous_coe (R := R) (A := O) (𝓕 := cofinite))
    exact (he.tendsto x).eventually ((hf i).eventually_eq (x i))
  have hopen := RestrictedProduct.isOpen_forall_imp_mem (R := R) (A := O) (p := good) hO
  have hmem : x ∈ {y : RestrictedProduct R O cofinite | ∀ i, good i → y.1 i ∈ O i} :=
    fun _ hi => hi.1
  filter_upwards [hnear, hopen.mem_nhds hmem] with y hy hy'
  refine finprod_congr fun i => ?_
  by_cases hi : good i
  · exact (hi.2 _ (hy' i hi)).trans (hi.2 _ hi.1).symm
  · exact hy i hi

variable {K : Type} [Field K] [NumberField K]

theorem valuation_finite_test_locally_constant (q : (Ideal (𝓞 K))⁰)
    {χ : NarrowIdele K →* ℂ} (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    IsLocallyConstant (fun x : FiniteAdeleRing (𝓞 K) K =>
      ∏ᶠ v, unitaryLocalTest q χ v (x v)) := by
  refine valuation_restricted_finprod
    (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (O := fun v => v.adicCompletionIntegers K) (f := unitaryLocalTest q χ)
    (fun _ => Valued.valuationSubring_isOpen _) (unitary_test_locally_constant q hc hn) ?_
  have hi : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) :=
    fun _ _ h => HeightOneSpectrum.ext h
  have hfin := (UniqueFactorizationMonoid.factors q.val).toFinset.finite_toSet.preimage hi.injOn
  filter_upwards [hfin.compl_mem_cofinite] with v hv z hz
  have hq : ¬ v.asIdeal ∣ q.val :=
    fun hd => hv ((mem_ideal_prime_factors q _).mpr ⟨v.prime, hd⟩)
  rw [unitary_test_away χ hq, if_pos (show z ∈ v.adicCompletionIntegers K from hz)]

theorem valuation_finite_bruhat (q : (Ideal (𝓞 K))⁰)
    {χ : NarrowIdele K →* ℂ} (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1) :
    IsLocallyConstant (fun x : FiniteAdeleRing (𝓞 K) K =>
      ∏ᶠ v, unitaryLocalTest q χ v (x v)) ∧
    HasCompactSupport (fun x : FiniteAdeleRing (𝓞 K) K =>
      ∏ᶠ v, unitaryLocalTest q χ v (x v)) :=
  ⟨valuation_finite_test_locally_constant q hc hn, valuation_finite_test_compact q χ⟩

end Manin
