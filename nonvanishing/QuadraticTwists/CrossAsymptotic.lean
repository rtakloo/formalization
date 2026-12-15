import QuadraticTwists.CrossDomination

/-! Normalized weighted F-series asymptotic for moving pairs, §20.3. -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler.MovingPair
open MeasureTheory Filter Topology Complex Exceptions.Laplace DirichletCharacter
open scoped ContDiff

def weighted (a : MovingPair) (U : ℝ) (h : ℝ → ℝ) : ℂ :=
  (LFunction a.ψ 1 / ((U:ℂ)^2 * crossBase a.P a.ψ)) *
      (∑' x : ℕ × ℕ, crossCoeff a.P a.ψ x.1 x.2 * (h (Real.log x.1 / U) : ℂ) *
        (h (Real.log x.2 / U) : ℂ))

theorem weighted_limit (a : ℕ → MovingPair) {C θ : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hg : ∀ᶠ k in atTop, (a k).good θ (K k) (t k))
    (hw : ∀ᶠ k in atTop, (a k).width^2 ≤ θ * Real.log (K k))
    {h : ℝ → ℝ} (hd : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    Tendsto (fun k => (a k).weighted (θ * Real.log (K k)) h) atTop
      (𝓝 (((∫ y in Set.Ioi (0:ℝ), h y : ℝ) : ℂ)^2)) := by
  let U := fun k => θ * Real.log (K k)
  have hu : Tendsto U atTop atTop := (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  let B := 3 * 3 * (2 * Real.exp 48) * growthConstant
  let L := fun x : ℝ => ‖lap h (line x)‖ * (1 + |x|)^352
  let f := fun q : ℝ × ℝ => lap h (line q.1) / line q.1 * (lap h (line q.2) / line q.2)
  have hi : Integrable L := weighted_lap hd hs 352
  have hm : Integrable (fun q : ℝ × ℝ => B * 3^352 * (L q.1 * L q.2)) :=
    (hi.mul_prod hi).const_mul _
  have hh : Tendsto (fun k => ∫ q : ℝ × ℝ, (a k).integrand (U k) h q) atTop
      (𝓝 (∫ q : ℝ × ℝ, f q)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hm ?_
    · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with k hk
      have hc : Continuous (fun t : ℝ => lap h (line t)) := lap_continuous_line hd hs 1
      exact (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).mul
        (kernel_continuous (a k) hk)).aestronglyMeasurable
    · filter_upwards [kernel_growth a hH hθ hK ht htK hg hw] with k hk
      exact Eventually.of_forall (integrand_bound (a k) (U k) h
        (show 0 ≤ B by unfold B growthConstant; positivity) hk)
    · refine Eventually.of_forall fun q => ?_
      have hp (t : ℝ) : 0 < (line t).re := by rw [line_re]; norm_num
      have hl := (kernel_limit a hH hθ hK ht htK hg (width_small a hu hw)
        (hp q.1) (hp q.2)).const_mul (lap h (line q.1) * lap h (line q.2))
      have e : f q = lap h (line q.1) * lap h (line q.2) * ((line q.1)⁻¹ * (line q.2)⁻¹) := by
        unfold f
        simp only [div_eq_mul_inv]
        ac_rfl
      rw [e]
      exact hl
  rw [laplace_recip_sq hd hs (c := 1) one_pos, Complex.ofReal_one]
  apply (hh.const_mul (((1/(2*Real.pi))^2 : ℝ) : ℂ)).congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with k hk
  exact (cross_integral (a k).P (a k).ψ hd hs hk).symm

end QuadraticTwists.Exceptions.PairEuler.MovingPair
