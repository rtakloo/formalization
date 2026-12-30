import Manin.GroupAverage

/-! Full complex product-test form of (4.3), including integrability
of both sides and convergence of the series at each group element. -/

namespace Manin

open MeasureTheory Set Filter

variable {K A V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [LocallyCompactSpace K] [CompactSpace A]
    {Γ : Subgroup K} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ} {u : K → V} {ξ : K → A}
    (H : GroupHeight D κ u ξ)

/-- Complex summand for the transported sum in case (G). -/
noncomputable def groupWeight (κ : V →L[ℝ] ℝ) (u : K → V) (ξ : K → A)
    (φ : A → ℂ) (ψ : V → ℂ) (t : V) (g : K) : ℂ :=
  (Real.exp (-κ (u g)) : ℂ) * φ (ξ g) * ψ (u g - t)

include H in
omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] [LocallyCompactSpace K] in
theorem summable_groupWeight (φ : A → ℂ) {ψ : V → ℂ} (hc : HasCompactSupport ψ)
    (t : V) (k : K) : Summable (fun x : Γ => groupWeight κ u ξ φ ψ t ((x : K) * k)) := by
  obtain ⟨s, hs⟩ := groupHeight_window H (isCompact_singleton (x := k)) hc.norm t
  refine (hasSum_sum_of_ne_finset_zero (s := s) ?_).summable
  intro x hx
  have hz := norm_eq_zero.mp (hs k (mem_singleton k) x hx)
  simp [groupWeight, hz]

include H in
theorem integral_groupWeight (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg]
    {f : K → ℝ} (hf : Continuous f) (hn : ∀ k, 0 ≤ f k) (hk : HasCompactSupport f)
    {ν : Measure K} (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (t : V) :
    Integrable (fun k => ∑' x : Γ, groupWeight κ u ξ φ ψ t ((x : K) * k)) (bumpMeasure dg f) ∧
    Integrable (fun g => (periodize Γ f g : ℂ) * φ (ξ g) * ψ (u g - t)) ν ∧
    (∫ k, (∑' x : Γ, groupWeight κ u ξ φ ψ t ((x : K) * k)) ∂bumpMeasure dg f) =
      ∫ g, (periodize Γ f g : ℂ) * φ (ξ g) * ψ (u g - t) ∂ν := by
  obtain ⟨s, hs⟩ := groupHeight_window H hk hc.norm t
  have hu := continuous_groupHeight H
  have hd : Continuous (fun g => Real.exp (-κ (u g))) :=
    Real.continuous_exp.comp (κ.continuous.comp hu).neg
  have hF : Continuous (fun g => φ (ξ g) * ψ (u g - t)) :=
    (hφ.comp H.continuous).mul (hψ.comp (hu.sub continuous_const))
  have hw := integral_period_density dg hf hn hk hd (fun _ => (Real.exp_pos _).le) hF
    (s := s) (fun k hks x hx => by simp [norm_eq_zero.mp (hs k hks x hx)])
  rw [hν]
  simpa only [groupWeight, Complex.real_smul, mul_assoc, bumpMeasure] using hw

end Manin
