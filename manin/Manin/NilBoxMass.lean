import Manin.GroupHeight

/-! Corollary 6.4. A second proof of the bound on translated boxes,
using the box mass bound of §4 and compact representatives. -/

namespace Manin
open Set

variable {K A V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [CompactSpace A] {Γ : Subgroup K} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : K → V} {ξ : K → A} (H : GroupHeight D κ u ξ)

noncomputable def nilBoxTerm (κ : V →L[ℝ] ℝ) (u : K → V) (r : ℝ) (t : V) (k : K) : ℝ :=
  if ‖u k - t‖ ≤ r then Real.exp (-κ (u k)) else 0

include H in
theorem nil_box_compact (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    {L : Set K} (hL : IsCompact L) (r : ℝ) :
    ∃ B : ℝ, ∀ t k, k ∈ L → ∃ b : ℝ, b ≤ B ∧
      HasSum (fun γ : Γ => nilBoxTerm κ u r t ((γ : K) * k)) b := by
  obtain ⟨R,hR⟩ := bounded_variation_of_ratios H.ratios hL
  obtain ⟨M,_,hM⟩ := hb (R+r)
  refine ⟨Real.exp (‖κ‖ * R) * M, fun t k hk => ?_⟩
  obtain ⟨s,hs⟩ := exists_ball_points H.pairing t (R+r)
  have hd (x : Γ) : ‖D.multiheight x - u ((x : K) * k)‖ ≤ R := by
    have h := hR k hk 1 x
    simpa only [one_mul, mul_one, H.rational, norm_sub_rev (u ((x : K) * k))] using h
  have hsub (x : Γ) (hx : ‖u ((x : K) * k) - t‖ ≤ r) : x ∈ s :=
    (hs x).mpr ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hd x) hx))
  refine ⟨∑ x ∈ s, nilBoxTerm κ u r t ((x : K) * k), ?_,
    hasSum_sum_of_ne_finset_zero (fun x hx => if_neg (mt (hsub x) hx))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM t s (fun x hx => ?_)) (Real.exp_pos _).le)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    unfold nilBoxTerm
    split
    · have h := (le_abs_self _).trans ((κ.le_opNorm (D.multiheight x - u ((x : K) * k))).trans
        (mul_le_mul_of_nonneg_left (hd x) (norm_nonneg κ)))
      rw [map_sub, H.pairing] at h
      rw [← Real.exp_log (D.height_pos x), ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
      linarith only [h]
    · exact mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (D.height_pos x).le)
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hs x).mp hx

end Manin
