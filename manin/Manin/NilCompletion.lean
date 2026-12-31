import Manin.SplitCompletion
import Manin.SplitIntegers
import Manin.NilSplitting

/-! §6. The entire active family over split rational primes has local degree one. -/
namespace Manin
open IsDedekindDomain
open scoped NumberField

variable {K M T : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem nil_local_completion (v : nilOverPrimes K T (nilSplitPrimes M)) :
    ∃ (w : HeightOneSpectrum (𝓞 K)) (p : ℕ) (_ : Fact p.Prime),
      v.val = .inl w ∧ Ideal.absNorm w.asIdeal = p ∧ nilNorm v.val = (p : ℝ) ∧
      p ∈ nilSplitPrimes M ∧ ∃ e : ℚ_[p] ≃+* w.adicCompletion K, Isometry e ∧
        (∀ r : ℚ, e (r : ℚ_[p]) = (r : w.adicCompletion K)) ∧
        ∃ E : ℤ_[p] ≃+* w.adicCompletionIntegers K,
          ∀ x : ℤ_[p], (E x : w.adicCompletion K) = e (x : ℚ_[p]) := by
  obtain ⟨w,hw,hprime,hs⟩ := v.property
  refine ⟨w,Ideal.absNorm w.asIdeal,⟨hprime⟩,hw,rfl,?_,⟨hprime,hs⟩,?_⟩
  · rw [hw]
    rfl
  · haveI : Fact (Ideal.absNorm w.asIdeal).Prime := ⟨hprime⟩
    obtain ⟨e,he,hr⟩ := completion_of_split_extension (v := w) hs rfl
    exact ⟨e,he,hr,split_integer_identification he⟩

end Manin
