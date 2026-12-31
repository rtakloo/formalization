import Manin.SplitRamification
import Manin.SplitRationals
import Manin.SplitDigits
import Manin.RationalDense
import Manin.PadicComparison

/-! Lemma 6.3. The completion at a prime over a completely split
rational prime is isometrically isomorphic to the rational p-adic field. -/
namespace Manin
open IsDedekindDomain
open scoped NumberField

variable {K M : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 K)}

theorem dense_of_absolute_degree_one (hv : Ideal.absNorm v.asIdeal = p)
    (he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1) :
    DenseRange (algebraMap ℚ (v.adicCompletion K)) := by
  refine rational_dense_of_congruences v
    (exists_int_sub_mem_split_pow hv (norm_nat_split hv he) ?_)
  intro x n hx
  have h := norm_le_of_ideal_pow v hx
  rw [hv, inv_pow, ← zpow_natCast, ← zpow_neg] at h
  exact h

theorem completion_of_absolute_degree_one (hv : Ideal.absNorm v.asIdeal = p)
    (he : Ideal.ramificationIdx (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) v.asIdeal = 1) :
    ∃ e : ℚ_[p] ≃+* v.adicCompletion K, Isometry e ∧
       ∀ r : ℚ, e (r : ℚ_[p]) = (r : v.adicCompletion K) := by
  haveI := charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion K)).injective
  have hd := dense_of_absolute_degree_one hv he
  refine padic_comparison (L := v.adicCompletion K) p ?_ (norm_rat_split hv he)
  convert hd using 2
  exact Subsingleton.elim _ _

theorem completion_of_split_extension [Field M] [NumberField M] [Algebra K M]
    (hs : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = Module.finrank ℚ M)
    (hv : Ideal.absNorm v.asIdeal = p) :
    ∃ e : ℚ_[p] ≃+* v.adicCompletion K, Isometry e ∧
       ∀ r : ℚ, e (r : ℚ_[p]) = (r : v.adicCompletion K) :=
  completion_of_absolute_degree_one hv (ramificationIdx_one_of_split_extension hp.out hs hv)

end Manin
