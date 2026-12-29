import HilbertIdealIndex
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! §28, lines 6567–6569. Integrate the ordinary prime ideal Mertens
estimate in the variable t = log Y. Equal norms retain their multiplicity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def idealPrimePrefix (S : Set (Ideal (𝓞 F))) (Y : ℝ) :=
  ∑ j : Places S Y, log (normP j) / normP j

def primeStep (j : Places S X) :=
  (Set.Icc (log (normP j)) (log X)).indicator (fun _ => log (normP j) / normP j)

theorem idealPrimePrefix_eq (S : Set (Ideal (𝓞 F))) {t : ℝ} (hx : 1 ≤ X)
    (ht : t ≤ log X) :
    idealPrimePrefix S (exp t) = ∑ j : Places S X, primeStep j t := by
  have hy := (le_log_iff_exp_le (by linarith : 0 < X)).mp ht
  have h (j : Places S X) : primeStep j t =
      if normP j ≤ exp t then log (normP j) / normP j else 0 := by
    simp [primeStep,Set.indicator,ht,log_le_iff_le_exp (by linarith [normP_lower j] :
      0 < normP j)]
  simp_rw [h]
  rw [← sum_filter,idealPrimePrefix]
  refine sum_bij (fun j _ => (⟨j.val,j.property.1,j.property.2.1,j.property.2.2.1,
    j.property.2.2.2.trans hy⟩ : Places S X)) ?_ ?_ ?_ ?_
  · intro j _
    exact mem_filter.mpr ⟨mem_univ _,j.property.2.2.2⟩
  · intro i _ j _ he
    exact Subtype.ext (congrArg (fun q : Places S X => q.val) he)
  · intro j hj
    exact ⟨⟨j.val,j.property.1,j.property.2.1,j.property.2.2.1,(mem_filter.mp hj).2⟩,
      mem_univ _,rfl⟩
  · intro j _
    rfl

theorem primeStep_integral (j : Places S X) :
    (∫ t in Set.Icc 0 (log X), primeStep j t) =
      log (normP j) / normP j * log (X / normP j) := by
  have hp : 1 ≤ normP j := by linarith [normP_lower j]
  have hj : normP j ≤ X := j.property.2.2.2
  have hpos : 0 < normP j := by linarith
  rw [primeStep,setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (log_nonneg hp) le_rfl),
    setIntegral_const,volume_real_Icc_of_le (log_le_log hpos hj),smul_eq_mul,
    log_div (by linarith : X ≠ 0) hpos.ne',mul_comm]

theorem weighted_ideal_prime_sum (S : Set (Ideal (𝓞 F))) {M : ℝ}
    (hx : 1 ≤ X) (hm : ∀ Y, 1 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    |2 * (∑ j : Places S X, log (normP j) / normP j * log (X / normP j)) -
      (log X)^2| ≤ 2 * M * log X := by
  have hi (j : Places S X) (_ : j ∈ univ) :
      Integrable (primeStep j) (volume.restrict (Set.Icc 0 (log X))) := by
    exact (integrable_const _).indicator measurableSet_Icc
  have hi' : Integrable (fun x : ℝ => x) (volume.restrict (Set.Icc 0 (log X))) :=
    continuous_id.integrableOn_Icc
  have he := norm_setIntegral_le_of_norm_le_const
    (μ:=volume) (s:=Set.Icc 0 (log X))
    (f:=fun t => (∑ j : Places S X, primeStep j t) - t) (C:=M)
    measure_Icc_lt_top (by
      intro t ht
      dsimp only
      rw [Real.norm_eq_abs,← idealPrimePrefix_eq S hx ht.2]
      have h := hm (exp t) (one_le_exp_iff.mpr ht.1)
        ((le_log_iff_exp_le (by linarith : 0 < X)).mp ht.2)
      rwa [log_exp] at h)
  have h0 := log_nonneg hx
  have hid : (∫ t in Set.Icc 0 (log X), t) = (log X)^2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h0,integral_id]
    ring
  rw [integral_sub (integrable_finset_sum _ hi) hi',integral_finset_sum _ hi,hid,
    Real.norm_eq_abs,volume_real_Icc_of_le h0,sub_zero] at he
  simp_rw [primeStep_integral] at he
  rw [show ∀ u v : ℝ, 2*u-v = 2*(u-v/2) from fun u v => by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end QuadraticTwists.Hilbert.Hecke
