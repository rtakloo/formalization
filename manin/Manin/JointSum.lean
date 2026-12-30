import Manin.FormulaFour

/-! General joint tests for a translated discrete sum. Approximation
on a single compact window controls all centers with the same constant. -/

namespace Manin

open Filter MeasureTheory Topology Set

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : CountingData P A V} {κ : V →L[ℝ] ℝ}

noncomputable def jointSum (D : CountingData P A V) (F : A × V → ℂ) (t : V) : ℂ :=
  ∑' x, F (D.adelic x, D.multiheight x - t) * ((D.height x)⁻¹ : ℝ)

/-- A common window gives a uniform estimate on the discrete functional. -/
theorem jointSum_error (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    {L : Set V} (hL : IsCompact L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F G : A × V → ℂ), (∀ a v, v ∉ L → F (a,v) = 0) →
      (∀ a v, v ∉ L → G (a,v) = 0) → ∀ δ : ℝ, 0 ≤ δ →
      (∀ a v, ‖F (a,v) - G (a,v)‖ ≤ δ) → ∀ t, ‖jointSum D F t - jointSum D G t‖ ≤ δ * M := by
  obtain ⟨r, hr⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M, hM, hm⟩ := hb r
  refine ⟨M, hM, fun F G hF hG δ hd he t => ?_⟩
  unfold jointSum
  refine norm_tsum_sub_le_of_ball hh hm t hd ?_ ?_
  · intro x hx
    have hn : D.multiheight x - t ∉ L := fun h => (not_le.mpr hx) (hr _ h)
    simp [hF _ _ hn, hG _ _ hn]
  intro x
  rw [← sub_mul, norm_mul]
  exact mul_le_mul (he _ _) (by simp [abs_of_pos (D.height_pos x)]) (norm_nonneg _) hd

/-- Exchange the finite product approximation and the point sum. -/
theorem jointSum_products (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    {n : ℕ} (φ : Fin n → A → ℂ) (ψ : Fin n → V → ℂ)
    {L : Set V} (hL : IsCompact L) (hs : ∀ i v, v ∉ L → ψ i v = 0) (t : V) :
    jointSum D (fun z => ∑ i, φ i z.1 * ψ i z.2) t =
      ∑ i, ∑' x, complexWeight D (φ i) (ψ i) t x := by
  obtain ⟨r, hr⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨s, hs'⟩ := exists_ball_points hh t r
  have hz : ∀ x ∉ s, ∀ i, ψ i (D.multiheight x - t) = 0 :=
    fun x hx i => hs i _ fun h => hx ((hs' x).mpr (hr _ h))
  unfold jointSum
  rw [tsum_eq_sum (s := s) (fun x hx => by simp [hz x hx])]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (tsum_eq_sum (f := complexWeight D (φ i) (ψ i) t) (s := s)
      (fun x hx => by simp [complexWeight, hz x hx])).symm

end Manin
