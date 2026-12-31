import Manin.NilShift
import Manin.NilRatios

/-! §6. Right translations of the counting windows in (5). Small
translations change the cutoff by at most a fixed exponential factor.
Two shifts of the data compose in the order of the translated arguments. -/

namespace Manin

open Filter Topology

/-- The normalized sum on the left of (5). -/
noncomputable def nilAngular {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [SMul ℝ V] (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ) (B : ℝ) : ℂ :=
  (∑ x ∈ D.window B, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x)) /
    (scale D.b B : ℂ)

variable {G Y W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace Y] [CompactSpace Y]
    [MeasurableSpace W] {Γ : Subgroup G} {D : CountingData Γ Y W} {κ : W →L[ℝ] ℝ}
    {u : G → W} {ξ : G → Y} (H : GroupHeight D κ u ξ)

/-- The neighborhood works for all cutoffs. Only the displacement of
the logarithmic height has to be small. -/
theorem nilShift_window_sandwich [LocallyCompactSpace G] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝 (1 : G), ∀ B : ℝ,
      D.window (Real.exp (-δ) * B) ⊆ (nilShift D κ u ξ H h).window B ∧
      (nilShift D κ u ξ H h).window B ⊆ D.window (Real.exp δ * B) := by
  obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.mp (κ.continuous.continuousAt (x := 0)) δ hδ
  filter_upwards [nil_groupHeight_variation H η hη] with h hh
  have hb (γ : Γ) :
      (nilShift D κ u ξ H h).height γ ≤ Real.exp δ * D.height γ ∧
      D.height γ ≤ Real.exp δ * (nilShift D κ u ξ H h).height γ := by
    have hd : dist (u ((γ : G)*h) - u γ) 0 < η := by
      rw [dist_zero_right]
      exact hh γ
    have ht : |κ (u ((γ : G)*h)) - κ (D.multiheight γ)| ≤ δ := by
      simpa only [Real.dist_eq, map_zero, sub_zero, map_sub, H.rational] using (hc hd).le
    obtain ⟨hl, hr⟩ := abs_sub_le_iff.mp ht
    rw [nilShift_height, ← Real.exp_log (D.height_pos γ), ← H.pairing,
      ← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hl),
      Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hr)⟩
  intro B
  constructor
  · intro γ hγ
    rw [D.mem_window] at hγ
    rw [CountingData.mem_window]
    refine (hb γ).1.trans ((mul_le_mul_of_nonneg_left hγ (Real.exp_pos δ).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · intro γ hγ
    rw [CountingData.mem_window] at hγ
    rw [D.mem_window]
    exact (hb γ).2.trans (mul_le_mul_of_nonneg_left hγ (Real.exp_pos δ).le)

theorem nilShift_angular_one (B : ℝ) (φ : Y → ℂ) (ψ : W → ℂ) :
    nilAngular (nilShift D κ u ξ H 1) φ ψ B = nilAngular D φ ψ B := by
  have hw : (nilShift D κ u ξ H 1).window B = D.window B := by
    ext γ
    simp only [CountingData.mem_window, nilShift_height, mul_one, H.rational, H.pairing,
      Real.exp_log (D.height_pos _)]
  simp only [nilAngular, hw, nilShift_adelic, nilShift_multiheight, nilShift_b, mul_one,
    H.rational, H.adelic]

/-- Shifting by k and then by h evaluates the original functions at
(γ h) k. This order matters for noncommutative groups. -/
theorem nilShift_angular_mul [ContinuousMul G] (k h : G) (B : ℝ) (φ : Y → ℂ) (ψ : W → ℂ) :
    nilAngular (nilShift (nilShift D κ u ξ H k) κ (fun g => u (g*k)) (fun g => ξ (g*k))
      (groupHeight_nilShift H k) h) φ ψ B =
      nilAngular (nilShift D κ u ξ H (h*k)) φ ψ B := by
  have hw : (nilShift (nilShift D κ u ξ H k) κ (fun g => u (g*k)) (fun g => ξ (g*k))
      (groupHeight_nilShift H k) h).window B = (nilShift D κ u ξ H (h*k)).window B := by
    ext γ
    simp only [CountingData.mem_window, nilShift_height, mul_assoc]
  simp only [nilAngular, hw, nilShift_adelic, nilShift_multiheight, nilShift_b, mul_assoc]

end Manin
