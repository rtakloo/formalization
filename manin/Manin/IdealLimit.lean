import Manin.IdealStep
import Manin.IdealVariation
import Manin.ApproxLimit

/-! Lemma 3.3, Step 1. A uniform variation bound promotes the
weighted interval limits to arbitrary compact continuous tests. -/

namespace Manin

open Set Filter MeasureTheory Topology

variable {P : Type*} [DecidableEq P] {N : P → ℝ} {W : ℝ → Finset P}
    {χ : P → ℂ} {ρ : ℂ} {a b c : ℝ} {ψ : ℝ → ℂ}

theorem tendsto_idealTest (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcnt : Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 c))
    (hn : ∀ i, ‖χ i‖ ≤ 1)
    (hχ : Tendsto (fun X : ℝ => (∑ i ∈ W X, χ i) / (X : ℂ)) atTop (𝓝 ρ))
    (hab : a ≤ b) (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (hs : ∀ x, x ∉ Ioc a b → ψ x = 0) :
    Tendsto (idealTest W N χ a b ψ) atTop (𝓝 (ρ * ∫ x, ψ x)) := by
  obtain ⟨M,hM,hm⟩ := ideal_variation_bound hN hW hcnt hn a b
  apply tendsto_of_uniform_approximation hM
    (show 0 ≤ ‖ρ‖ * volume.real (Ioc a b) from mul_nonneg (norm_nonneg _) measureReal_nonneg)
  intro ε he
  obtain ⟨f,⟨hf,ht⟩,hz,hfe⟩ := tendsto_ideal_step hN hW hχ hab hc hs he
  refine ⟨_,_,ht,?_,?_⟩
  · intro t
    rw [idealTest, idealTest, ← Finset.sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i ∈ idealWindow W a b t, ε * ‖χ i / (N i : ℂ)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_sub, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hfe _) (norm_nonneg _)
      _ ≤ ε * M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hm t) he.le
  rw [← mul_sub, norm_mul, ← integral_sub (hc.integrable_of_hasCompactSupport hk) hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)
      (f := fun x => ψ x - f x) (fun x hx => by simp [hs x hx,hz x hx])]
  have hd := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => ψ x - f x)
    (s := Ioc a b) measure_Ioc_lt_top (fun x _ => hfe x)
  exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by ring)

/-- Convergence of the full series. No countability assumption on P
is needed since each test has a finite window of contributing indices. -/
theorem tendsto_ideal_series (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcnt : Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 c))
    (hn : ∀ i, ‖χ i‖ ≤ 1)
    (hχ : Tendsto (fun X : ℝ => (∑ i ∈ W X, χ i) / (X : ℂ)) atTop (𝓝 ρ))
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ t : ℝ, Summable fun i => χ i / (N i : ℂ) * ψ (Real.log (N i) - t)) ∧
    Tendsto (fun t : ℝ => ∑' i, χ i / (N i : ℂ) * ψ (Real.log (N i) - t))
      atTop (𝓝 (ρ * ∫ x, ψ x)) := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport ψ) from hk).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let R := |r| + 1
  have hp : 0 < R := by unfold R; positivity
  have hs (x : ℝ) (hx : x ∉ Ioc (-R) R) : ψ x = 0 := by
    by_contra h
    have hle : ‖x‖ ≤ r := hr x (subset_closure h)
    rw [Real.norm_eq_abs] at hle
    exact hx (Ioo_subset_Ioc_self (abs_lt.mp (hle.trans_lt
      (lt_add_of_le_of_pos (le_abs_self _) one_pos))))
  have ht (t : ℝ) : HasSum (fun i => χ i / (N i : ℂ) * ψ (Real.log (N i) - t))
      (idealTest W N χ (-R) R ψ t) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [mem_idealWindow hN hW] at hi
    simp [hs _ hi]
  exact ⟨fun t => (ht t).summable,
    (tendsto_idealTest hN hW hcnt hn hχ (neg_le_self hp.le) hc hk hs).congr'
      (Eventually.of_forall fun t => (ht t).tsum_eq.symm)⟩

end Manin
