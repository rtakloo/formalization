import Manin.UnitaryApplication

/-! A26. The single-tensor case of Poonen, *Tate's thesis*, §5.4, p. 28.
A global Schwartz–Bruhat function is a finite sum of products of local
Schwartz–Bruhat functions with the standard integral indicators almost
everywhere. Here one product suffices. -/

namespace Manin

open NumberField InfinitePlace IsDedekindDomain Filter
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- A pure Schwartz–Bruhat test on the additive adèles. The exceptional
set of finite places is independent of the argument of the test. -/
def UnitaryPureTest (f : AdeleRing (𝓞 K) K → ℂ) : Prop :=
  ∃ (r : {v : InfinitePlace K // IsReal v} → SchwartzMap ℝ ℂ)
    (c : {v : InfinitePlace K // IsComplex v} → SchwartzMap ℂ ℂ)
    (g : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ),
    (∀ v, IsLocallyConstant (g v) ∧ HasCompactSupport (g v)) ∧
    (∀ᶠ v in cofinite, ∀ x, g v x = if x ∈ v.adicCompletionIntegers K then 1 else 0) ∧
    (∀ x : FiniteAdeleRing (𝓞 K) K, (Function.mulSupport (fun v => g v (x v))).Finite) ∧
    ∀ x, f x =
      ((∏ v, r v ((InfiniteAdeleRing.ringEquiv_mixedSpace K x.1).1 v)) *
       (∏ v, c v ((InfiniteAdeleRing.ringEquiv_mixedSpace K x.1).2 v))) *
      ∏ᶠ v, g v (x.2 v)

/-- At zero the omitted prime test vanishes, while the standard test
includes zero among the integral elements. -/
theorem unitary_test_at_zero (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) :
    unitaryLocalTest q χ v 0 = if v.asIdeal ∣ q.val then 0 else 1 := by
  simp [unitaryLocalTest, zero_mem]

theorem unitary_pure_test {q : (Ideal (𝓞 K))⁰} {χ : NarrowIdele K →* ℂ}
    {d : UnitaryArchData K} (hr : UnitaryReady q χ d) (hs : UnitarySchwartzTest d) :
    UnitaryPureTest (unitaryTest q χ d) := by
  choose r hr' using hs.1
  choose c hc using hs.2.1
  obtain ⟨_, _, _, _, _, hl, ha, _⟩ := hr
  refine ⟨r, c, unitaryLocalTest q χ, hl, ?_, unitary_test_support q χ, ?_⟩
  · have hi : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) :=
      fun _ _ h => HeightOneSpectrum.ext h
    have hf := (UniqueFactorizationMonoid.factors q.val).toFinset.finite_toSet.preimage hi.injOn
    filter_upwards [hf.compl_mem_cofinite] with v hv
    exact ha v fun hd => hv ((mem_ideal_prime_factors q _).mpr ⟨v.prime, hd⟩)
  · intro x
    simp only [unitaryTest, unitaryGaussian, hr', hc]

end Manin
