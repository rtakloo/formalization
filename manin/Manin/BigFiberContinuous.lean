import Manin.BigExceptional

/-! §10. The local mass on each fiber varies continuously with the
section. The uniform estimate from the metric ratios controls the
relative change in the density on the whole subgroup. -/

namespace Manin
open MeasureTheory Filter Set Topology

theorem big_integral_continuous_of_relative {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] {μ : Measure X} (F : Y → X → ℝ)
    (hi : ∀ y, Integrable (F y) μ) (hp : ∀ y, 0 < ∫ x, F y x ∂μ)
    (hv : ∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 y, ∀ x, ‖F z x - F y x‖ ≤ ε * F y x) :
    Continuous (fun y => ∫ x, F y x ∂μ) := by
  refine continuous_iff_continuousAt.mpr fun y => Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := ∫ x, F y x ∂μ
  have hC : 0 < C := hp y
  let δ := (ε / 2) / C
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  filter_upwards [hv y δ hδ] with z hz
  rw [dist_eq_norm, ← integral_sub (hi z) (hi y)]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hm : (∫ x, ‖F z x - F y x‖ ∂μ) ≤ ∫ x, δ * F y x ∂μ :=
    integral_mono ((hi z).sub (hi y)).norm ((hi y).const_mul δ) hz
  refine hm.trans_lt ?_
  rw [integral_const_mul]
  change (ε / 2 / C) * C < ε
  rw [div_mul_cancel₀ _ hC.ne']
  exact half_lt_self hε

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [MeasurableSpace N] {M : Subgroup N}
    [TopologicalSpace (BigQuotient M)] {dm : Measure M} {u : N → J → ℝ}
    {A : Type*} [TopologicalSpace A] [CompactSpace A] {ξ : N → A}
    (σ : BigQuotient M → N)

/-- The comparison at a fixed base point only requires its integrable,
positive mass. No choice of a dominating function on the whole base is needed. -/
theorem big_fiber_continuous_of_law (hσ : Continuous σ)
    (hr : LocalMetricRatios (fun g (_ : Unit) => ∑ j, ℓ j * u g j) (fun g _ => ξ g))
    (hlaw : ∀ y, BigExceptionalLaw ℓ κ dm (fun x : M => u ((x : N) * σ y))) :
    Continuous (fun y => (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))).real univ) := by
  let H := fun g => ∑ j, ℓ j * u g j
  let a := -bigA ℓ κ
  let F := fun y (x : M) => (Real.exp (H ((x : N) * σ y))) ^ a
  have he (y) : (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))).real univ =
      ∫ x, F y x ∂dm := by
    rw [measureReal_def,bigBaseWeight,bumpMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact (integral_eq_lintegral_of_nonneg_ae (f := F y)
      (Eventually.of_forall fun _ => Real.rpow_nonneg (Real.exp_pos _).le _)
      (hlaw y).integrable.aestronglyMeasurable).symm
  simp_rw [he]
  refine big_integral_continuous_of_relative F (fun y => (hlaw y).integrable)
    (fun y => (hlaw y).positive) ?_
  intro y ε hε
  have ht : Tendsto (fun z => (σ y)⁻¹ * σ z) (𝓝 y) (𝓝 (1 : N)) := by
    simpa only [inv_mul_cancel] using
      ((continuous_const (y := (σ y)⁻¹)).mul hσ).tendsto y
  have hc : Continuous (fun r : ℝ => Real.exp (r * a)) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
  filter_upwards [ht.eventually (uniform_variation_of_ratios hr hδ)] with z hz x
  have hb : dist (H ((x : N) * σ z) - H ((x : N) * σ y)) 0 < δ := by
    rw [dist_zero_right,big_fiber_translate σ x y z]
    exact hz ((x : N) * σ y) ()
  have hsmall : |Real.exp ((H ((x : N) * σ z) - H ((x : N) * σ y)) * a) - 1| < ε := by
    simpa only [Real.dist_eq,zero_mul,Real.exp_zero] using hd hb
  have hfac (b c : ℝ) : Real.exp (b * a) - Real.exp (c * a) =
      (Real.exp ((b - c) * a) - 1) * Real.exp (c * a) := by
    rw [sub_mul b c,sub_mul,one_mul,← Real.exp_add,sub_add_cancel]
  dsimp only [F]
  rw [← Real.exp_mul,← Real.exp_mul,hfac,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le

variable [MeasurableSpace (BigQuotient M)] {dy : Measure (BigQuotient M)}
    [SFinite dm] [SFinite dy] {dg : Measure N}

theorem big_fiber_continuous (hs : Function.RightInverse σ (bigProjection M))
    {η : Measure N} [IsFiniteMeasure η]
    (hℓ : ∀ j, 0 < ℓ j) (hdg : dg ≠ 0)
    (he : Measurable (bigProduct σ hs)) (hdis : (dm.prod dy).map (bigProduct σ hs) = dg)
    (hu : Measurable u) (hlower : ∀ j, ∃ r : ℝ, ∀ g, r ≤ u g j)
    (hη : η = bumpMeasure dg (fun g => Real.exp (-(∑ j, κ j * u g j))))
    (hr : LocalMetricRatios (fun g (_ : Unit) => ∑ j, ℓ j * u g j) (fun g _ => ξ g))
    (hσ : Continuous σ) :
    Continuous (fun y => (bigBaseWeight ℓ κ dm (fun x : M => u ((x : N) * σ y))).real univ) :=
  big_fiber_continuous_of_law ℓ κ σ hσ hr
    (big_exceptional_of_ratios ℓ κ σ hs hℓ hdg he hdis hu hlower hη hr).2

end Manin
