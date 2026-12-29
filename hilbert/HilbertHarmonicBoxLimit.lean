import HilbertHarmonicBoxLaw

/-! §30, lines 7016–7029 (statement at 5114–5123). The limiting mean.
When the masses of products of polynomial squares converge to b times
their model integrals, the same holds for every continuous test and for
every continuity set. The upper bounds come from the lower bounds for
the complementary nonnegative test and the convergence of total mass,
which is the test of the constant polynomial. For the product law ν_P
this gives the limiting mass and the limiting fraction of every box. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1300000

/-- Lower bounds from both sides give convergence. -/
theorem harmonic_tendsto_of_lower {u : ℕ → ℝ} {r : ℝ} (h : Lower u r)
    (h' : Lower (fun n => -u n) (-r)) : Tendsto u atTop (𝓝 r) := by
  refine tendsto_order.mpr ⟨fun t ht => h t ht,fun t ht => ?_⟩
  filter_upwards [h' (-t) (neg_lt_neg ht)] with n hn
  linarith

variable {ι : Type} [Fintype ι]
variable (μ : ℕ → Measure (ι → Set.Icc (-2:ℝ) 2)) [∀ n, IsFiniteMeasure (μ n)]
    (ν : Measure (ι → Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure ν] (b : ℝ) (hb : 0 ≤ b)
    (tests : ∀ p : ι → ℝ[X],
      Tendsto (fun n => ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        atTop (𝓝 (b * ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂ν)))

omit [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν] in
include tests in
/-- Total mass is the test of the constant polynomial one. -/
theorem harmonic_cube_mass_limit :
    Tendsto (fun n => (μ n).real Set.univ) atTop (𝓝 (b * ν.real Set.univ)) := by
  have h := tests (fun _ => 1)
  simpa [integral_const] using h

include hb tests in
/-- The limiting mean of a continuous test of either sign. -/
theorem harmonic_cube_continuous_limit (f : C((ι → Set.Icc (-2:ℝ) 2),ℝ)) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (b * ∫ x, f x ∂ν)) := by
  have hm := harmonic_cube_mass_limit μ ν b tests
  have mass : ∀ᶠ n in atTop, (μ n).real Set.univ ≤ b * ν.real Set.univ + 1 :=
    (hm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have hi (g : C((ι → Set.Icc (-2:ℝ) 2),ℝ)) (ρ : Measure (ι → Set.Icc (-2:ℝ) 2))
      [IsFiniteMeasure ρ] : Integrable g ρ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- one-sided bound for a test shifted to be nonnegative
  have key (g : C((ι → Set.Icc (-2:ℝ) 2),ℝ)) :
      Lower (fun n => ∫ x, g x ∂μ n) (b * ∫ x, g x ∂ν) := by
    let C := ‖g‖
    let k : C((ι → Set.Icc (-2:ℝ) 2),ℝ) := g + ContinuousMap.const _ C
    have hk (x) : 0 ≤ k x := by
      have h := (abs_le.mp (g.norm_coe_le_norm x)).1
      simp only [k,ContinuousMap.add_apply,ContinuousMap.const_apply]
      linarith
    have hl := harmonic_cube_continuous μ ν b hb _ mass
      (fun p => fun t ht => (tests p).eventually_const_lt ht) k hk
    have ek (ρ : Measure (ι → Set.Icc (-2:ℝ) 2)) [IsFiniteMeasure ρ] :
        (∫ x, k x ∂ρ) = (∫ x, g x ∂ρ) + ρ.real Set.univ * C := by
      simp only [k,ContinuousMap.add_apply,ContinuousMap.const_apply]
      rw [integral_add (hi g ρ) (integrable_const _),integral_const,smul_eq_mul]
    intro t ht
    have hc : Tendsto (fun n => (μ n).real Set.univ * C) atTop
        (𝓝 (b * ν.real Set.univ * C)) := hm.mul_const C
    have he : 0 < (b * ∫ x, g x ∂ν) - t := sub_pos.mpr ht
    filter_upwards [hl (t + b * ν.real Set.univ * C + ((b * ∫ x, g x ∂ν) - t)/2)
        (by rw [ek ν]; linarith),
      hc.eventually_lt_const (show b * ν.real Set.univ * C <
        b * ν.real Set.univ * C + ((b * ∫ x, g x ∂ν) - t)/2 by linarith)] with n hn hn'
    rw [ek (μ n)] at hn
    linarith
  apply harmonic_tendsto_of_lower (key f)
  have h := key (-f)
  simp only [ContinuousMap.neg_apply,integral_neg,mul_neg] at h
  exact h

include hb tests in
/-- The limiting mass of a continuity set. -/
theorem harmonic_cube_continuity_set_limit (S : Set (ι → Set.Icc (-2:ℝ) 2))
    (hS : ν (frontier S) = 0) :
    Tendsto (fun n => (μ n).real S) atTop (𝓝 (b * ν.real S)) := by
  have hm := harmonic_cube_mass_limit μ ν b tests
  have mass : ∀ᶠ n in atTop, (μ n).real Set.univ ≤ b * ν.real Set.univ + 1 :=
    (hm.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  have lt : ∀ p : ι → ℝ[X],
      Lower (fun n => ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        (b * ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂ν) :=
    fun p => fun t ht => (tests p).eventually_const_lt ht
  have hci : ν (closure S) ≤ ν (interior S) := by
    rw [closure_eq_interior_union_frontier]
    exact (measure_union_le _ _).trans (by rw [hS,add_zero])
  have e1 : ν.real (interior S) = ν.real S :=
    le_antisymm (measureReal_mono interior_subset)
      ((measureReal_mono subset_closure).trans
        (ENNReal.toReal_mono (measure_ne_top _ _) hci))
  have e2 : ν.real (closure S) = ν.real S :=
    le_antisymm ((ENNReal.toReal_mono (measure_ne_top _ _) hci).trans
      (measureReal_mono interior_subset)) (measureReal_mono subset_closure)
  apply harmonic_tendsto_of_lower
  · intro t ht
    rw [← e1] at ht
    filter_upwards [harmonic_cube_open μ ν b hb _ mass lt (interior S) isOpen_interior t ht]
      with n hn
    exact hn.trans_le (measureReal_mono interior_subset)
  · intro t ht
    have ho := harmonic_cube_open μ ν b hb _ mass lt (closure S)ᶜ isClosed_closure.isOpen_compl
    rw [measureReal_compl isClosed_closure.measurableSet,e2] at ho
    have he : 0 < -(b * ν.real S) - t := sub_pos.mpr ht
    filter_upwards [ho (b * (ν.real Set.univ - ν.real S) - (-(b * ν.real S) - t)/2)
        (by linarith),
      hm.eventually_lt_const (show b * ν.real Set.univ <
        b * ν.real Set.univ + (-(b * ν.real S) - t)/2 by linarith)] with n hn hn'
    rw [measureReal_compl isClosed_closure.measurableSet] at hn
    have hle : (μ n).real S ≤ (μ n).real (closure S) := measureReal_mono subset_closure
    linarith

/-- For the product law ν_P: the mass of a box of intervals converges to
b∏ν_i(J_i), and for b > 0 the fraction of mass in the box converges to
∏ν_i(J_i). -/
theorem harmonic_box_limit (μ : ℕ → Measure (ι → Set.Icc (-2:ℝ) 2)) [∀ n, IsFiniteMeasure (μ n)]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (b : ℝ) (hb : 0 ≤ b)
    (tests : ∀ p : ι → ℝ[X],
      Tendsto (fun n => ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        atTop (𝓝 (b * ∫ x : (ι → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2
          ∂Measure.pi fun i => harmonicModel (q i))))
    (c d : ι → ℝ) (hcd : ∀ i, c i < d i)
    (hc : ∀ i, -2 ≤ c i) (hd : ∀ i, d i ≤ 2) (J : ι → Set (Set.Icc (-2:ℝ) 2))
    (inner : ∀ i, ∀ x : Set.Icc (-2:ℝ) 2, c i < x.val → x.val < d i → x ∈ J i)
    (outer : ∀ i, ∀ x ∈ J i, c i ≤ x.val ∧ x.val ≤ d i) :
    Tendsto (fun n => (μ n).real (Set.pi Set.univ J)) atTop
      (𝓝 (b * ∏ i, (harmonicModel (q i)).real (J i))) ∧
    (0 < b → Tendsto (fun n => (μ n).real (Set.pi Set.univ J) / (μ n).real Set.univ) atTop
      (𝓝 (∏ i, (harmonicModel (q i)).real (J i)))) := by
  haveI (i : ι) : IsProbabilityMeasure (harmonicModel (q i)) := harmonic_model_probability (hq i)
  have hi (i : ι) := harmonic_model_interval (hq i) (hcd i) (hc i) (hd i) (J i) (inner i) (outer i)
  have e : (Measure.pi fun i => harmonicModel (q i)).real (Set.pi Set.univ J) =
      ∏ i, (harmonicModel (q i)).real (J i) := by
    simp only [Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have h := harmonic_cube_continuity_set_limit μ (Measure.pi fun i => harmonicModel (q i)) b hb
    tests (Set.pi Set.univ J) (harmonic_box_frontier _ J fun i => (hi i).1)
  rw [e] at h
  refine ⟨h,fun hp => ?_⟩
  have hm := harmonic_cube_mass_limit μ (Measure.pi fun i => harmonicModel (q i)) b tests
  have e1 : (Measure.pi fun i => harmonicModel (q i)).real Set.univ = 1 := by
    simp [Measure.real]
  rw [e1,mul_one] at hm
  have hdv := h.div hm hp.ne'
  rwa [mul_div_cancel_left₀ _ hp.ne'] at hdv

end QuadraticTwists.Hilbert.Hecke
