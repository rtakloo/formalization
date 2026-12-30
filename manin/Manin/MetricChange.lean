import Manin.Untwist

/-! §4, p. 30. A change of metric translates the logarithmic height
vector by a continuous displacement and changes the inverse-height
weight by an exponential factor. Compactness gives uniform bounds. -/

namespace Manin

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D D' : CountingData P A V} {m : A → V}

/-- Both heights are paired against the same anticanonical class. -/
theorem inv_height_of_metricChange (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hh' : ∀ x, κ (D'.multiheight x) = Real.log (D'.height x))
    (hd : ∀ x, D'.multiheight x = D.multiheight x + m (D.adelic x)) (x : P) :
    (D'.height x)⁻¹ = Real.exp (-κ (m (D.adelic x))) * (D.height x)⁻¹ := by
  rw [← Real.exp_log (D'.height_pos x), ← hh' x, hd, map_add, hh, Real.exp_add,
    Real.exp_log (D.height_pos x), mul_inv_rev, Real.exp_neg]

/-- The summand for the new metric is the old inverse height times
the shifted joint test on the adelic and height spaces. -/
theorem complexWeight_of_metricChange (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hh' : ∀ x, κ (D'.multiheight x) = Real.log (D'.height x))
    (hd : ∀ x, D'.multiheight x = D.multiheight x + m (D.adelic x))
    (ha : D'.adelic = D.adelic) (φ : A → ℂ) (ψ : V → ℂ) (t : V) (x : P) :
    complexWeight D' φ ψ t x = (φ (D.adelic x) * (Real.exp (-κ (m (D.adelic x))) : ℂ) *
      ψ ((D.multiheight x - t) + m (D.adelic x))) * ((D.height x)⁻¹ : ℝ) := by
  rw [complexWeight, ha, hd, add_sub_right_comm, inv_height_of_metricChange κ hh hh' hd,
    Complex.ofReal_mul]
  ring

/-- Transfer (4.6) by enlarging the radius and bounding the height ratio.
The constants are independent of the center and the finite subsum. -/
theorem boxMass_of_metricChange [TopologicalSpace A] [CompactSpace A] (κ : V →L[ℝ] ℝ)
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hh' : ∀ x, κ (D'.multiheight x) = Real.log (D'.height x))
    (hd : ∀ x, D'.multiheight x = D.multiheight x + m (D.adelic x))
    (hm : Continuous m) (hb : ∀ r, BoxMass D (fun t => Metric.closedBall t r)) :
    ∀ r, BoxMass D' (fun t => Metric.closedBall t r) := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  have hbound (x : P) : ‖m (D.adelic x)‖ ≤ R := hR _ (Set.mem_univ _)
  intro r
  obtain ⟨M, hM0, hM⟩ := hb (R + r)
  refine ⟨Real.exp (‖κ‖ * R) * M, mul_nonneg (Real.exp_pos _).le hM0, ?_⟩
  intro t s hs
  have hs' : ∀ x ∈ s, D.multiheight x ∈ Metric.closedBall t (R + r) := by
    intro x hx
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ (D'.multiheight x) _).trans (add_le_add ?_ (Metric.mem_closedBall.mp (hs x hx)))
    rw [dist_comm, dist_eq_norm, hd, add_sub_cancel_left]
    exact hbound x
  calc
    _ ≤ ∑ x ∈ s, Real.exp (‖κ‖ * R) * (D.height x)⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [inv_height_of_metricChange κ hh hh' hd]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (D.height_pos x).le)
      exact (neg_le_abs _).trans ((κ.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hM t s hs') (Real.exp_pos _).le

/-- Each generator in Lemma 1.3 keeps a lower height bound. The displacement
evaluated on that generator is a continuous real function on compact A. -/
theorem generator_bounds_of_metricChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [TopologicalSpace A] [CompactSpace A]
    {D D' : CountingData P A (E →L[ℝ] ℝ)} {m : A → (E →L[ℝ] ℝ)} {G : Finset E}
    (hd : ∀ x, D'.multiheight x = D.multiheight x + m (D.adelic x))
    (hm : Continuous m) (hL : ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g) :
    ∀ g ∈ G, ∃ L : ℝ, ∀ x, L ≤ D'.multiheight x g := by
  intro g hg
  obtain ⟨L, hLg⟩ := hL g hg
  have hc : Continuous (fun a => m a g) := (ContinuousLinearMap.apply ℝ ℝ g).continuous.comp hm
  obtain ⟨c, hcg⟩ := (isCompact_univ.image hc).bddBelow
  refine ⟨L + c, fun x => ?_⟩
  rw [hd, ContinuousLinearMap.add_apply]
  exact add_le_add (hLg x) (hcg ⟨D.adelic x, Set.mem_univ _, rfl⟩)

end Manin
