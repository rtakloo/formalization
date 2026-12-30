import Manin.UnfoldDensity
import Manin.GroupHeight
import Manin.PeriodBound

/-! The group formula (4.3) in the setting of the transported height on
the group. The measure ν is exp(−κ(u(g))) dg as in §2. -/

namespace Manin

open MeasureTheory Set Filter

variable {K A V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [LocallyCompactSpace K] [CompactSpace A]
    {Γ : Subgroup K} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : K → V} {ξ : K → A}
    (H : GroupHeight D κ u ξ) (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] {f : K → ℝ} (hf : Continuous f) (hfn : ∀ k, 0 ≤ f k)
    (hk : HasCompactSupport f) {ν : Measure K}
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))

include H hf hfn hk hν in
/-- Test the complex group formula directly. The exponential density is
absorbed by ν, with one occurrence of the periodized bump. -/
theorem integral_transportedSum_group {φ : A → ℂ} {ψ : V → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : V) :
    (∫ k, transportedSum κ (fun k (x : Γ) => u ((x : K) * k))
      (fun k (x : Γ) => ξ ((x : K) * k)) φ ψ t k ∂bumpMeasure dg f) =
    ∫ g, (periodize Γ f g : ℂ) * φ (ξ g) * (ψ (u g - t) : ℂ) ∂ν := by
  obtain ⟨s, hs⟩ := groupHeight_window H hk hc t
  have hu := continuous_groupHeight H
  have hd : Continuous (fun g => Real.exp (-κ (u g))) :=
    Real.continuous_exp.comp (κ.continuous.comp hu).neg
  have hF : Continuous (fun g => φ (ξ g) * (ψ (u g - t) : ℂ)) :=
    (hφ.comp H.continuous).mul
      (Complex.continuous_ofReal.comp (hψ.comp (hu.sub continuous_const)))
  have hw := integral_period_density dg hf hfn hk hd (fun _ => (Real.exp_pos _).le) hF
    (s := s) (fun k hks x hx => by simp [hs k hks x hx])
  rw [hν]
  simpa only [transportedSum, transportedWeight, Complex.real_smul, mul_assoc, bumpMeasure] using hw.2.2

include H hf hfn hk hν in
/-- Real constant adelic test in (4.3), with integrability and series
convergence on the bump support for the application to Lemma 4.2. -/
theorem groupAverageIdentity_of_height :
    GroupAverageIdentity (bumpMeasure dg f) (fun k (x : Γ) => u ((x : K) * k))
      κ ν u (periodize Γ f) := by
  intro ψ hψ hc _ t
  obtain ⟨s, hs⟩ := groupHeight_window H hk hc t
  have hu := continuous_groupHeight H
  have hd : Continuous (fun g => Real.exp (-κ (u g))) :=
    Real.continuous_exp.comp (κ.continuous.comp hu).neg
  have hF : Continuous (fun g => ψ (u g - t)) := hψ.comp (hu.sub continuous_const)
  have hw := integral_period_density dg hf hfn hk hd (fun _ => (Real.exp_pos _).le) hF (s := s) hs
  simp only [smul_eq_mul] at hw
  refine ⟨_, hw.1, ?_, ?_⟩
  · filter_upwards [ae_mem_tsupport_bumpMeasure (dg := dg) hf] with k hks
    exact (hasSum_sum_of_ne_finset_zero (s := s)
      (f := fun x : Γ => Real.exp (-κ (u ((x : K) * k))) * ψ (u ((x : K) * k) - t))
      (fun x hx => by simp [hs k hks x hx])).summable.hasSum
  rw [hν]
  exact hw.2.2

include H hf hfn hk hν in
/-- (4.3) and the volume bound imply the uniform smoothed estimate in (G). -/
theorem smoothedBound_of_groupHeight [BorelSpace V] [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set K)) (hb : VolumeBoxBound ν u) :
    SmoothedBound (bumpMeasure dg f) (fun k (x : Γ) => u ((x : K) * k)) κ := by
  obtain ⟨R, _, hR⟩ := periodize_bounded hΓ hf hk
  exact smoothedBound_of_groupAverage hb (continuous_groupHeight H).measurable
    (continuous_periodize hΓ hf hk).measurable hR
    (groupAverageIdentity_of_height H dg hf hfn hk hν)

end Manin
