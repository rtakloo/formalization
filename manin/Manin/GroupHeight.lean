import Manin.Transport

/-! §4, case (G). The open orbit is the translating group and the
transported vector of a rational point γ at k is u(γk). -/

namespace Manin

open Set MeasureTheory Filter

variable {K A V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup K}

/-- Input from the group height, the adelic embedding and the local metrics. -/
structure GroupHeight (D : CountingData Γ A V) (κ : V →L[ℝ] ℝ) (u : K → V) (ξ : K → A) : Prop where
  pairing : ∀ x, κ (D.multiheight x) = Real.log (D.height x)
  rational : ∀ x : Γ, u x = D.multiheight x
  adelic : ∀ x : Γ, ξ x = D.adelic x
  continuous : Continuous ξ
  ratios : LocalMetricRatios (fun k (x : Γ) => u ((x : K) * k))
    (fun k (x : Γ) => ξ ((x : K) * k))

variable {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : K → V} {ξ : K → A}
    (H : GroupHeight D κ u ξ)

include H in
theorem groupHeight_one (x : Γ) : u ((x : K) * 1) = D.multiheight x := by
  rw [mul_one, H.rational]

include H in
theorem continuous_groupHeight [LocallyCompactSpace K] : Continuous u := by
  simpa only [Subgroup.coe_one, one_mul] using continuous_transport_of_ratios H.ratios (1 : Γ)

include H in
/-- For a given translate the same finite set works on the entire bump support. -/
theorem groupHeight_window [CompactSpace A] {L : Set K} (hL : IsCompact L)
    {ψ : V → ℝ} (hc : HasCompactSupport ψ) (t : V) :
    ∃ s : Finset Γ, ∀ k ∈ L, ∀ x : Γ, x ∉ s → ψ (u ((x : K) * k) - t) = 0 := by
  obtain ⟨s, hs⟩ := exists_transport_window H.pairing H.ratios (groupHeight_one H) hL
    (fun _ => 1) hc t
  refine ⟨s, fun k hk x hx => ?_⟩
  have he := hs k hk x hx
  simpa [transportedWeight, (Real.exp_pos _).ne'] using he

end Manin
