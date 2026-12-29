import HilbertKernelExpansion
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §24, Hexagon v1, lines 5495–5530. Unfold a right convolution
against compact windows on a left quotient. The measure on the quotient
is the pushforward of Haar restricted to a fundamental domain for the
counting action. The proof uses only left translation on the group. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant]
    {D : Set G}

/-- Multiplicative version of unfold_free for a subgroup acting on the left. -/
theorem unfold_left (hd : IsFundamentalDomain Γ D μ) {f : G → ℂ} (hf : Integrable f μ) :
    (∫ x in D, ∑' γ : Γ, f (γ • x) ∂μ) = ∫ x, f x ∂μ := by
  have hi (γ : Γ) : Integrable (fun x => f (γ • x)) (μ.restrict D) :=
    (((measurePreserving_smul γ μ).integrable_comp hf.aestronglyMeasurable).mpr hf).integrableOn
  have hs : Summable (fun γ : Γ => (∫⁻ x in D, ‖f (γ • x)‖ₑ ∂μ).toReal) :=
    ENNReal.summable_toReal (by
      rw [← hd.lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)]
      exact hf.hasFiniteIntegral.ne)
  have ha : Summable (fun γ : Γ => ∫ x in D, ‖f (γ • x)‖ ∂μ) :=
    hs.congr (fun γ => (integral_norm_eq_lintegral_enorm (hi γ).aestronglyMeasurable).symm)
  exact (integral_tsum_of_summable_integral_norm hi ha).symm.trans (hd.integral_eq_tsum'' f hf).symm

variable {Y : Type} [MeasurableSpace Y] {q : G → Y} {ν : Measure Y}
    {f : G → ℂ} {kernel : Y × Y → ℂ}

/-- Change variables by t = xg and unfold the preimage of the window.
Only a single measurable slice of the descended kernel is needed. -/
theorem group_window_integral (hd : IsFundamentalDomain Γ D μ)
    (hq : MeasurePreserving q (μ.restrict D) ν) (inv : ∀ (γ : Γ) t, q (γ • t) = q t)
    (hf : Integrable f μ) (x : G)
    (period : ∀ t, kernel (q x,q t) = ∑' γ : Γ, f (x⁻¹ * (γ • t)))
    (hm : Measurable (fun y => kernel (q x,y))) {s : Set Y} (hs : MeasurableSet s) :
    (∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (q (x * g)) ∂μ) =
      ∫ y in s, kernel (q x,y) ∂ν := by
  let F := (q ⁻¹' s).indicator (fun t => f (x⁻¹ * t))
  have hF : Integrable F μ :=
    (((measurePreserving_mul_left μ x⁻¹).integrable_comp hf.aestronglyMeasurable).mpr hf).indicator
      (hq.measurable hs)
  calc
    _ = ∫ g, F (x * g) ∂μ := by
      exact integral_congr_ae (Eventually.of_forall fun g => by
        by_cases h : q (x * g) ∈ s <;> simp [F, Set.indicator, h])
    _ = ∫ t, F t ∂μ := integral_mul_left_eq_self F x
    _ = ∫ t in D, ∑' γ : Γ, F (γ • t) ∂μ := (unfold_left hd hF).symm
    _ = ∫ t in D, s.indicator (fun y => kernel (q x,y)) (q t) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases h : q t ∈ s <;> simp [F, Set.indicator, inv, h, period]
    _ = ∫ y, s.indicator (fun y => kernel (q x,y)) y ∂ν := by
      rw [← hq.map_eq, integral_map hq.measurable.aemeasurable
        (hm.indicator hs).aestronglyMeasurable]
    _ = _ := integral_indicator hs

variable [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [FirstCountableTopology Y] [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts ν]

/-- Transfer an almost-everywhere formula on the group to the quotient.
No representative is evaluated pointwise outside an a.e. statement. -/
theorem quotient_window (hd : IsFundamentalDomain Γ D μ)
    (hq : MeasurePreserving q (μ.restrict D) ν) (inv : ∀ (γ : Γ) t, q (γ • t) = q t)
    (hf : Integrable f μ)
    (period : ∀ x t, kernel (q x,q t) = ∑' γ : Γ, f (x⁻¹ * (γ • t)))
    (cont : Continuous kernel)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (right : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂μ.restrict D,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) (q x) =
        ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (q (x * g)) ∂μ)
    (s : Set Y) (hs : IsCompact s) :
    ∀ᵐ y ∂ν, R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) y =
      ∫ t in s, kernel (y,t) ∂ν := by
  let a := R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ))
  have hc : Continuous (fun y => ∫ t in s, kernel (y,t) ∂ν) :=
    continuous_parametric_integral_of_continuous (f := fun y t => kernel (y,t)) cont hs
  have hm := measurableSet_eq_fun (Lp.stronglyMeasurable a).measurable hc.measurable
  have h : ∀ᵐ y ∂Measure.map q (μ.restrict D), a y = ∫ t in s, kernel (y,t) ∂ν := by
    refine (ae_map_iff hq.measurable.aemeasurable hm).mpr ?_
    filter_upwards [right s hs] with x hx
    exact hx.trans (group_window_integral hd hq inv hf x (period x)
      (cont.comp (continuous_const.prodMk continuous_id)).measurable hs.measurableSet)
  rw [hq.map_eq] at h
  exact h

/-- Pointwise quotient kernel formula for an integrable group test. -/
theorem quotient_expansion [ν.IsOpenPosMeasure]
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (hd : IsFundamentalDomain Γ D μ)
    (hq : MeasurePreserving q (μ.restrict D) ν) (inv : ∀ (γ : Γ) t, q (γ • t) = q t)
    (hf : Integrable f μ)
    (period : ∀ x t, kernel (q x,q t) = ∑' γ : Γ, f (x⁻¹ * (γ • t)))
    (cont : Continuous kernel)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (right : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂μ.restrict D,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) (q x) =
        ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (q (x * g)) ∂μ)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ν) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (z : Y × Y) :
    kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)) :=
  kernel_expansion emb basis R op action kill evalAt rep evalCont kernel cont
    (quotient_window hd hq inv hf period cont R right) z

end QuadraticTwists.Hilbert.Hecke
