import Manin.Translated

/-! Finite sums for translates of bounded height sets. This identifies
the total sum in (4.6) with a finite subsum and gives a common index set
for both terms of the smoothing error. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D : CountingData P A V}

/-- Every bounded translate gives a finite set, even without (4.6). -/
theorem exists_ball_points {κ : V →L[ℝ] ℝ}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) (t : V) (r : ℝ) :
    ∃ s : Finset P, ∀ x, x ∈ s ↔ ‖D.multiheight x - t‖ ≤ r := by
  classical
  refine ⟨(D.window (Real.exp (κ t + ‖κ‖ * r))).filter fun x => ‖D.multiheight x - t‖ ≤ r, ?_⟩
  intro x
  rw [Finset.mem_filter, D.mem_window, and_iff_right_iff_imp]
  intro hx
  rw [← Real.log_le_iff_le_exp (D.height_pos x), ← hh x, add_comm, ← sub_le_iff_le_add,
    ← map_sub]
  exact (le_abs_self _).trans ((κ.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))

/-- Thus (4.6) in finite-subsum form bounds the entire sum over a ball. -/
theorem hasSum_ball_mass {κ : V →L[ℝ] ℝ}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) {r : ℝ}
    (hb : BoxMass D (fun t => Metric.closedBall t r)) :
    ∃ M : ℝ, ∀ t : V, ∃ m : ℝ, m ≤ M ∧
      HasSum (fun x => if ‖D.multiheight x - t‖ ≤ r then (D.height x)⁻¹ else 0) m := by
  obtain ⟨M, _, hM⟩ := hb
  refine ⟨M, fun t => ?_⟩
  obtain ⟨s, hs⟩ := exists_ball_points hh t r
  refine ⟨∑ x ∈ s, (D.height x)⁻¹, hM t s ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hs x).mp hx
  have h : ∑ x ∈ s, (D.height x)⁻¹ =
      ∑ x ∈ s, if ‖D.multiheight x - t‖ ≤ r then (D.height x)⁻¹ else 0 :=
    Finset.sum_congr rfl fun x hx => (if_pos ((hs x).mp hx)).symm
  rw [h]
  exact hasSum_sum_of_ne_finset_zero fun x hx => if_neg (mt (hs x).mpr hx)

/-- The support and error bounds are pointwise. The same finite set
computes both sums, independent of the displacement of the test. -/
theorem norm_tsum_sub_le_of_ball {κ : V →L[ℝ] ℝ}
    (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x)) {r M : ℝ}
    (hm : ∀ (t : V) (s : Finset P), (∀ x ∈ s, D.multiheight x ∈ Metric.closedBall t r) →
      ∑ x ∈ s, (D.height x)⁻¹ ≤ M)
    (t : V) {f g : P → ℂ} {δ : ℝ} (hd : 0 ≤ δ)
    (hz : ∀ x, r < ‖D.multiheight x - t‖ → f x = 0 ∧ g x = 0)
    (he : ∀ x, ‖f x - g x‖ ≤ δ * (D.height x)⁻¹) :
    ‖(∑' x, f x) - ∑' x, g x‖ ≤ δ * M := by
  obtain ⟨s, hs⟩ := exists_ball_points hh t r
  have hf : ∀ x ∉ s, f x = 0 ∧ g x = 0 := fun x hx =>
    hz x (not_le.mp (mt (hs x).mpr hx))
  rw [tsum_eq_sum (s := s) (fun x hx => (hf x hx).1),
    tsum_eq_sum (s := s) (fun x hx => (hf x hx).2), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => he x).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (hm t s ?_) hd
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (hs x).mp hx

end Manin
