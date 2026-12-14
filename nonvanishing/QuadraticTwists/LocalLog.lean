import QuadraticTwists.NormalizerGrowth
import QuadraticTwists.FirstMoment

/-! # Fixed local logarithms in the sharp second moment

The set of exponents in the local polynomial is fixed, while the
character and the coefficients may vary with the weight. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Real Filter Topology

theorem log_sum_bound (j : Instance) (S : Finset ℕ) {G : ℝ} {γ : ℕ → ℝ}
    (hg : ∀ s, |γ s| ≤ G) :
    |cq j.D * (∑ s ∈ S, γ s * alpha j.D s * tau s * (log s/2))| ≤
      ∑ s ∈ S, G * |tau s| * |log s/2| := by
  have hq : (0:ℝ) < j.D.q := by exact_mod_cast j.D.positive
  have hc : |cq j.D| ≤ 1 := by
    rw [cq,abs_of_nonneg (by positivity),div_le_one hq]
    exact_mod_cast Nat.totient_le _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s _
  rw [abs_mul,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (FirstMoment.character j.D s)).trans (hg s))
    (abs_nonneg _)) (abs_nonneg _)

theorem log_vanish (J : ℕ → Instance) (P S : Finset ℕ) (γ : Instance → ℕ → ℝ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p) {a δ M G : ℝ}
    (ha : 0 < a) (hd : 0 ≤ δ) (hm : 0 < M) (hg : ∀ j s, |γ j s| ≤ G)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Tendsto (fun k => cq (J k).D * (∑ s ∈ S, γ (J k) s * alpha (J k).D s *
      tau s * (log s/2)) / (box (J k) P a).normalizer) atTop (𝓝 0) := by
  have hl := lower_normalizer_excluding J P E hp ha hd hm
    (by norm_num : (0:ℝ) < 1/2) hw hq
  have hn : Tendsto (fun k => (box (J k) P a).normalizer) atTop atTop :=
    tendsto_atTop_mono' atTop hl
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-1/2)).comp (tendsto_log_atTop.comp hw))
  have hb := hn.inv_tendsto_atTop.const_mul (∑ s ∈ S, G * |tau s| * |log s/2|)
  rw [mul_zero] at hb
  apply squeeze_zero_norm' _ hb
  filter_upwards with k
  have hpos := (box (J k) P a).normalizer_pos (valid _ _ ha)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hpos,Pi.inv_apply,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (log_sum_bound (J k) S (hg (J k))) hpos.le

end QuadraticTwists.Arithmetic.Sieve
