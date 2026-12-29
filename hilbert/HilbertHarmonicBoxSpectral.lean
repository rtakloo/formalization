import HilbertHarmonicBoxLimit
import Mathlib.MeasureTheory.Integral.Pi

/-! §30, lines 7016–7029 (statement at 5114–5123). The weighted family
is an atomic measure on the cube of normalized Hecke coordinates. When
both parts of (harm) hold with products of polynomial squares inserted,
with limits b∏ν_v(p_v²) and lower bounds b∏ν_v(p_v²)/4, the same holds
for every continuous test with ν_P(G), the mass of a box of intervals
tends to b ν_P(box), and the fraction of the mass of the box carried by
the event is eventually above every number below one quarter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1300000

theorem harmonic_atomic_finite {X α : Type} [MeasurableSpace X] (t : Finset α)
    (d : α → ℝ) (y : α → X) :
    IsFiniteMeasure (∑ i ∈ t, ENNReal.ofReal (d i) • Measure.dirac (y i)) := by
  constructor
  rw [Measure.finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem harmonic_atomic_measure {X α : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (t : Finset α) (d : α → ℝ) (hd : ∀ i ∈ t, 0 ≤ d i) (y : α → X) (S : Set X) :
    (∑ i ∈ t, ENNReal.ofReal (d i) • Measure.dirac (y i)).real S =
      ∑ i ∈ t.filter (fun i => y i ∈ S), d i := by
  rw [Measure.real,Measure.finset_sum_apply,ENNReal.toReal_sum (fun i _ => by
    rw [Measure.smul_apply,smul_eq_mul]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne),Finset.sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hd i hi),
    Measure.dirac_apply]
  by_cases h : y i ∈ S <;> simp [h]

theorem harmonic_atomic_integral {X α : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (t : Finset α) (d : α → ℝ) (hd : ∀ i ∈ t, 0 ≤ d i) (y : α → X) (f : X → ℝ) :
    (∫ x, f x ∂(∑ i ∈ t, ENNReal.ofReal (d i) • Measure.dirac (y i))) =
      ∑ i ∈ t, d i * f (y i) := by
  rw [integral_finset_sum_measure
    (fun i _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hd i hi),smul_eq_mul]

/-- Products of one-variable polynomial squares integrate to products
against the product law. -/
theorem harmonic_model_product_integral {T : Type} [Fintype T] (q : T → ℕ)
    (hq : ∀ v, 2 ≤ q v) (p : T → ℝ[X]) :
    (∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ v, ((p v).eval (x v : ℝ))^2
        ∂Measure.pi fun v => harmonicModel (q v)) =
      ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v) := by
  have h := @integral_fintype_prod_eq_prod ℝ _ T _ (fun _ => Set.Icc (-2:ℝ) 2)
    (fun v t => ((p v).eval (t : ℝ))^2) (fun v => ⟨harmonicModel (q v)⟩)
    (fun v => by
      haveI := harmonic_model_probability (hq v)
      change SigmaFinite (harmonicModel (q v))
      infer_instance)
  exact h

theorem harmonic_box_spectral {T α : Type} [Fintype T] (Ω Ev : ℕ → Finset α)
    (hE : ∀ k, Ev k ⊆ Ω k) (d : ℕ → α → ℝ) (hd : ∀ k, ∀ i ∈ Ω k, 0 ≤ d k i)
    (y : ℕ → α → T → Set.Icc (-2:ℝ) 2) (q : T → ℕ) (hq : ∀ v, 2 ≤ q v)
    (b : ℝ) (hb : 0 ≤ b)
    (mean : ∀ p : T → ℝ[X],
      Tendsto (fun k => ∑ i ∈ Ω k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2) atTop
        (𝓝 (b * ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v))))
    (event : ∀ p : T → ℝ[X],
      Lower (fun k => ∑ i ∈ Ev k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2)
        (b/4 * ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v))) :
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun k => ∑ i ∈ Ω k, d k i * f (y k i)) atTop
        (𝓝 (b * ∫ x, f x ∂Measure.pi fun v => harmonicModel (q v)))) ∧
    (∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ), (∀ x, 0 ≤ f x) →
      Lower (fun k => ∑ i ∈ Ev k, d k i * f (y k i))
        (b/4 * ∫ x, f x ∂Measure.pi fun v => harmonicModel (q v))) ∧
    ∀ (lo hi : T → ℝ), (∀ v, lo v < hi v) → (∀ v, -2 ≤ lo v) → (∀ v, hi v ≤ 2) →
    ∀ J : T → Set (Set.Icc (-2:ℝ) 2),
    (∀ v, ∀ x : Set.Icc (-2:ℝ) 2, lo v < x.val → x.val < hi v → x ∈ J v) →
    (∀ v, ∀ x ∈ J v, lo v ≤ x.val ∧ x.val ≤ hi v) →
      Tendsto (fun k => ∑ i ∈ (Ω k).filter (fun i => y k i ∈ Set.pi Set.univ J), d k i) atTop
        (𝓝 (b * ∏ v, (harmonicModel (q v)).real (J v))) ∧
      (0 < b → Lower (fun k =>
        (∑ i ∈ (Ev k).filter (fun i => y k i ∈ Set.pi Set.univ J), d k i) /
          ∑ i ∈ (Ω k).filter (fun i => y k i ∈ Set.pi Set.univ J), d k i) (1/4)) := by
  have hdE (k) : ∀ i ∈ Ev k, 0 ≤ d k i := fun i hi => hd k i (hE k hi)
  let μ : ℕ → Measure (T → Set.Icc (-2:ℝ) 2) :=
    fun k => ∑ i ∈ Ω k, ENNReal.ofReal (d k i) • Measure.dirac (y k i)
  let μE : ℕ → Measure (T → Set.Icc (-2:ℝ) 2) :=
    fun k => ∑ i ∈ Ev k, ENNReal.ofReal (d k i) • Measure.dirac (y k i)
  haveI (k : ℕ) : IsFiniteMeasure (μ k) := harmonic_atomic_finite _ _ _
  haveI (k : ℕ) : IsFiniteMeasure (μE k) := harmonic_atomic_finite _ _ _
  haveI (v : T) : IsProbabilityMeasure (harmonicModel (q v)) := harmonic_model_probability (hq v)
  have tests : ∀ p : T → ℝ[X],
      Tendsto (fun n => ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        atTop (𝓝 (b * ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2
          ∂Measure.pi fun i => harmonicModel (q i))) := by
    intro p
    rw [harmonic_model_product_integral q hq p]
    have e : (fun n => ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n) =
        fun k => ∑ i ∈ Ω k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 := by
      funext k
      exact harmonic_atomic_integral (Ω k) (d k) (hd k) (y k) _
    rw [e]
    exact mean p
  have testsE : ∀ p : T → ℝ[X],
      Lower (fun n => ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μE n)
        (b/4 * ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2
          ∂Measure.pi fun i => harmonicModel (q i)) := by
    intro p
    rw [harmonic_model_product_integral q hq p]
    have e : (fun n => ∫ x : (T → Set.Icc (-2:ℝ) 2), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μE n) =
        fun k => ∑ i ∈ Ev k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 := by
      funext k
      exact harmonic_atomic_integral (Ev k) (d k) (hdE k) (y k) _
    rw [e]
    exact event p
  have hmass := harmonic_cube_mass_limit μ (Measure.pi fun v => harmonicModel (q v)) b tests
  have mono (k : ℕ) (S : Set (T → Set.Icc (-2:ℝ) 2)) : (μE k).real S ≤ (μ k).real S := by
    rw [harmonic_atomic_measure (Ev k) (d k) (hdE k),harmonic_atomic_measure (Ω k) (d k) (hd k)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (hE k))
      (fun i hi _ => hd k i (mem_filter.mp hi).1)
  have massE : ∀ᶠ k in atTop, (μE k).real Set.univ ≤
      b * (Measure.pi fun v => harmonicModel (q v)).real Set.univ + 1 :=
    (hmass.eventually_lt_const (lt_add_one _)).mono fun k h => (mono k _).trans h.le
  have hb4 : 0 ≤ b/4 := by positivity
  refine ⟨?_,?_,?_⟩
  · intro f
    have h := harmonic_cube_continuous_limit μ (Measure.pi fun v => harmonicModel (q v)) b hb
      tests f
    have e : (fun n => ∫ x, f x ∂μ n) = fun k => ∑ i ∈ Ω k, d k i * f (y k i) := by
      funext k
      exact harmonic_atomic_integral (Ω k) (d k) (hd k) (y k) _
    rwa [e] at h
  · intro f hf
    have h := harmonic_cube_continuous μE (Measure.pi fun v => harmonicModel (q v)) (b/4) hb4 _
      massE testsE f hf
    have e : (fun n => ∫ x, f x ∂μE n) = fun k => ∑ i ∈ Ev k, d k i * f (y k i) := by
      funext k
      exact harmonic_atomic_integral (Ev k) (d k) (hdE k) (y k) _
    rwa [e] at h
  intro lo hi hlh hlo hhi J inner outer
  have eΩ : (fun k => (μ k).real (Set.pi Set.univ J)) =
      fun k => ∑ i ∈ (Ω k).filter (fun i => y k i ∈ Set.pi Set.univ J), d k i := by
    funext k
    exact harmonic_atomic_measure (Ω k) (d k) (hd k) (y k) _
  have eE : (fun k => (μE k).real (Set.pi Set.univ J)) =
      fun k => ∑ i ∈ (Ev k).filter (fun i => y k i ∈ Set.pi Set.univ J), d k i := by
    funext k
    exact harmonic_atomic_measure (Ev k) (d k) (hdE k) (y k) _
  have lim := (harmonic_box_limit μ q hq b hb tests lo hi hlh hlo hhi J inner outer).1
  refine ⟨by rwa [eΩ] at lim,fun hp => ?_⟩
  have hden : Tendsto (fun k => (μ k).real (Set.pi Set.univ J) / b) atTop
      (𝓝 (∏ v, (harmonicModel (q v)).real (J v))) := by
    have h := lim.div_const b
    rwa [mul_div_cancel_left₀ _ hp.ne'] at h
  have cond := (harmonic_box_conditional μE q hq (b/4) hb4 _ massE testsE lo hi hlh hlo hhi J
    inner outer _ hden).2
  intro t ht
  filter_upwards [cond (t*b) (by nlinarith)] with k hk
  have e1 := congrFun eΩ k
  have e2 := congrFun eE k
  simp only at e1 e2
  rw [← e1,← e2]
  have e3 : (μE k).real (Set.pi Set.univ J) / ((μ k).real (Set.pi Set.univ J) / b) =
      b * ((μE k).real (Set.pi Set.univ J) / (μ k).real (Set.pi Set.univ J)) := by
    rw [div_div_eq_mul_div]
    ring
  rw [e3,mul_comm t b] at hk
  exact lt_of_mul_lt_mul_left hk hp.le

end QuadraticTwists.Hilbert.Hecke
