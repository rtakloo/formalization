import Manin.SlabLimits
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! §4 of arXiv:2612.37749v1, p. 31. Closed intervals in the displacement
variable after localization. Finite measures can have zero mass, so no
normalization to probability measures is used. -/

namespace Manin

open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction

/-- Weak convergence implies convergence on a closed interval if its endpoints
carry no limiting mass. Control both the interval and the complement of its
interior by the closed-set inequality. -/
theorem tendsto_real_Icc_of_weak {ι : Type*} {l : Filter ι}
    {ν : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} (h : Tendsto ν l (𝓝 μ))
    {a b : ℝ} (ha : (μ : Measure ℝ) {a} = 0) (hb : (μ : Measure ℝ) {b} = 0) :
    Tendsto (fun i => (ν i : Measure ℝ).real (Icc a b)) l
      (𝓝 ((μ : Measure ℝ).real (Icc a b))) := by
  have upper (s : Set ℝ) (hs : IsClosed s) (r : ℝ) (hr : (μ : Measure ℝ).real s < r) :
      ∀ᶠ i in l, (ν i : Measure ℝ).real s < r := by
    have hr0 : 0 < r := measureReal_nonneg.trans_lt hr
    have hlim := FiniteMeasure.limsup_measure_closed_le_of_tendsto h hs
    have hlt : (μ : Measure ℝ) s < ENNReal.ofReal r := by
      rw [← ofReal_measureReal (μ := (μ : Measure ℝ)) (s := s)]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
    filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hlt)] with i hi
    rw [← ENNReal.ofReal_lt_ofReal_iff hr0, ofReal_measureReal]
    exact hi
  have htotal : Tendsto (fun i => (ν i : Measure ℝ).real univ) l
      (𝓝 ((μ : Measure ℝ).real univ)) := by
    simpa only [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, Function.comp_def]
      using (NNReal.continuous_coe.tendsto μ.mass).comp h.mass
  refine tendsto_order.2 ⟨?_, upper _ isClosed_Icc⟩
  intro r hr
  have heq : (μ : Measure ℝ).real (Ioo a b) = (μ : Measure ℝ).real (Icc a b) :=
    congrArg ENNReal.toReal (measure_congr (Ioo_ae_eq_Icc' ha hb))
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  have hu := upper (Ioo a b)ᶜ isOpen_Ioo.isClosed_compl
    ((μ : Measure ℝ).real univ - t) (by rw [measureReal_compl measurableSet_Ioo, heq]; linarith)
  filter_upwards [hu, htotal.eventually_const_lt
    (show (μ : Measure ℝ).real univ - t + r < (μ : Measure ℝ).real univ by linarith)]
    with i hi hj
  rw [measureReal_compl measurableSet_Ioo] at hi
  exact lt_of_lt_of_le (show r < (ν i : Measure ℝ).real (Ioo a b) by linarith)
    (measureReal_mono Ioo_subset_Icc_self)

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
  [TopologicalSpace A] [TopologicalSpace V]

/-- Open application of (4.8) to positive continuous tests. Localize in z
by a compact cutoff equal to one on [a,c], then split the complex weight
into a finite combination of nonnegative continuous weights. For each piece
one must supply convergence against bounded continuous functions of z and
absolute continuity of its limit with respect to dz. The two identities are
exact representations on every subinterval, with no convergence assumed
there. The construction of the measures is still required. -/
def LocalizedMeasures (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
    ∀ (a c : ℝ), a < c → ∀ f : ℝ → ℝ, Continuous f →
    ∃ (n : ℕ) (w : Fin n → ℂ) (ν : Fin n → ℝ → FiniteMeasure ℝ) (μ : Fin n → FiniteMeasure ℝ),
      (∀ j, (μ j : Measure ℝ) ≪ volume) ∧
      (∀ j (g : ℝ →ᵇ ℝ), Tendsto (fun B => ∫ z, g z ∂(ν j B : Measure ℝ)) atTop
        (𝓝 (∫ z, g z ∂(μ j : Measure ℝ)))) ∧
      ∀ u v : ℝ, a ≤ u → u < v → v ≤ c →
        (∀ᶠ B in atTop,
          (∑ x ∈ intervalPoints D B u v, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
            ((f (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ)) /
              ((Real.log B ^ (D.b - 1) : ℝ) : ℂ) =
            ∑ j, w j * ((ν j B : Measure ℝ).real (Icc u v) : ℂ)) ∧
        ((∫ z in Icc u v, f z : ℝ) : ℂ) *
          ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * (∫ y, ψ y ∂D.sigma)) =
            ∑ j, w j * ((μ j : Measure ℝ).real (Icc u v) : ℂ)

/-- Transfer localized continuous-test convergence to the sharp interval tests. -/
theorem intervalTests_of_localizedMeasures {D : CountingData P A V}
    (h : LocalizedMeasures D) : IntervalTests D := by
  intro φ ψ hφ hψ hc a c hac f hf
  obtain ⟨n, w, ν, μ, habs, hweak, hrep⟩ := h φ ψ hφ hψ hc a c hac f hf
  obtain ⟨hsum, hint⟩ := hrep a c le_rfl hac le_rfl
  rw [hint]
  apply Tendsto.congr' (EventuallyEq.symm hsum)
  refine tendsto_finset_sum _ fun j _ => ?_
  have hj : Tendsto (ν j) atTop (𝓝 (μ j)) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (hweak j)
  have hnull (z : ℝ) : (μ j : Measure ℝ) {z} = 0 := habs j (measure_singleton z)
  exact tendsto_const_nhds.mul (tendsto_real_Icc_of_weak hj (hnull a) (hnull c)).ofReal

end Manin
