import Manin.NilShift
import Manin.NilBoxMass

/-! End of §6. Transfer the box bound and generator inequalities to
each right translate. The translate need not be a subgroup. -/

namespace Manin
open Set MeasureTheory Filter

variable {G A V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [CompactSpace A] {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} (H : GroupHeight D κ u ξ)

theorem boxMass_nilShift (hbox : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (k : G) (r : ℝ) :
    BoxMass (nilShift D κ u ξ H k) (fun t => Metric.closedBall t r) := by
  obtain ⟨B,hB⟩ := nil_box_compact H hbox (isCompact_singleton (x := k)) r
  refine ⟨max B 0, le_max_right _ _, fun t s hs => ?_⟩
  obtain ⟨b,hb,hsum⟩ := hB t k (mem_singleton k)
  have hn (x : Γ) : 0 ≤ nilBoxTerm κ u r t ((x : G) * k) := by
    unfold nilBoxTerm
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  refine le_trans ?_ ((sum_le_hasSum s (fun x _ => hn x) hsum).trans
    (hb.trans (le_max_left B 0)))
  apply Finset.sum_le_sum
  intro x hx
  have hv : ‖u ((x : G) * k) - t‖ ≤ r := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,nilShift_multiheight] using hs x hx
  rw [nilShift_height, nilBoxTerm, if_pos hv, Real.exp_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] {D' : CountingData Γ A (E →L[ℝ] ℝ)}
    {κ' : (E →L[ℝ] ℝ) →L[ℝ] ℝ} {u' : G → (E →L[ℝ] ℝ)}
    (H' : GroupHeight D' κ' u' ξ)

theorem lower_nilShift {S : Finset E}
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ x, L ≤ D'.multiheight x g) (k : G) :
    ∀ g ∈ S, ∃ L : ℝ, ∀ x, L ≤ (nilShift D' κ' u' ξ H' k).multiheight x g := by
  obtain ⟨R,hR⟩ := bounded_variation_of_ratios H'.ratios (isCompact_singleton (x := k))
  intro g hg
  obtain ⟨L,hL⟩ := hlow g hg
  refine ⟨L - R * ‖g‖, fun x => ?_⟩
  have hdist : ‖D'.multiheight x - u' ((x : G) * k)‖ ≤ R := by
    simpa only [one_mul, mul_one, H'.rational, norm_sub_rev (u' ((x : G) * k))]
      using hR k (mem_singleton k) 1 x
  have h := (le_abs_self _).trans (((D'.multiheight x - u' ((x : G) * k)).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right hdist (norm_nonneg g)))
  rw [ContinuousLinearMap.sub_apply] at h
  rw [nilShift_multiheight]
  linarith only [h, hL x]

end Manin
