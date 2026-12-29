import HilbertHarmonicBoxSpectral

/-! §30, lines 6994–6998 and 7016–7029. Divide by a fixed upper bound
where necessary. The convolution tests realize only polynomial squares
normalized by an upper bound M_v on [−2,2]. Every real polynomial has
such a bound, and both parts of (harm) are homogeneous in the test, so
the normalized cases give the cases of all products of polynomial
squares. The conclusions for continuous tests and boxes follow. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial MeasureTheory QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 1300000

theorem harmonic_polynomial_square_bound (p : ℝ[X]) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |t| ≤ 2 → p.eval t ^ 2 ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((p.continuous.pow 2).continuousOn)
  refine ⟨|C|+1,by positivity,fun t ht => ?_⟩
  have h := hC t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self (p.eval t ^ 2),le_abs_self C]

theorem harmonic_lower_const_mul {u : ℕ → ℝ} {r c : ℝ} (hc : 0 < c) (h : Lower u r) :
    Lower (fun n => c * u n) (c * r) := by
  intro t ht
  filter_upwards [h (t / c) ((div_lt_iff₀' hc).mpr ht)] with n hn
  exact (div_lt_iff₀' hc).mp hn

theorem harmonic_box_rescale {T α : Type} [Fintype T] (Ω Ev : ℕ → Finset α)
    (hE : ∀ k, Ev k ⊆ Ω k) (d : ℕ → α → ℝ) (hd : ∀ k, ∀ i ∈ Ω k, 0 ≤ d k i)
    (y : ℕ → α → T → Set.Icc (-2:ℝ) 2) (q : T → ℕ) (hq : ∀ v, 2 ≤ q v)
    (b : ℝ) (hb : 0 ≤ b)
    (normalized : ∀ (p : T → ℝ[X]) (M : T → ℝ), (∀ v, 0 < M v) →
      (∀ v, ∀ t : ℝ, |t| ≤ 2 → (p v).eval t ^ 2 ≤ M v) →
      Tendsto (fun k => ∑ i ∈ Ω k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 / M v) atTop
        (𝓝 (b * ∏ v, (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2
          ∂harmonicModel (q v)) / M v)) ∧
      Lower (fun k => ∑ i ∈ Ev k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 / M v)
        ((b * ∏ v, (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2
          ∂harmonicModel (q v)) / M v) / 4)) :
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
  have key (p : T → ℝ[X]) :
      Tendsto (fun k => ∑ i ∈ Ω k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2) atTop
        (𝓝 (b * ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v))) ∧
      Lower (fun k => ∑ i ∈ Ev k, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2)
        (b/4 * ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v)) := by
    choose M hM hbound using fun v => harmonic_polynomial_square_bound (p v)
    obtain ⟨h1,h2⟩ := normalized p M hM hbound
    have hP : 0 < ∏ v, M v := prod_pos fun v _ => hM v
    have es (t : Finset α) (k : ℕ) :
        (∏ v, M v) * (∑ i ∈ t, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 / M v) =
          ∑ i ∈ t, d k i * ∏ v, ((p v).eval (y k i v : ℝ))^2 := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [prod_div_distrib]
      field_simp
    have el : (∏ v, M v) * (b * ∏ v, (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2
        ∂harmonicModel (q v)) / M v) =
        b * ∏ v, ∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval (t : ℝ))^2 ∂harmonicModel (q v) := by
      rw [prod_div_distrib]
      field_simp
    constructor
    · have h := h1.const_mul (∏ v, M v)
      rw [el] at h
      simpa only [es] using h
    · have h := harmonic_lower_const_mul hP h2
      rw [← mul_div_assoc,el] at h
      simp only [es] at h
      rwa [div_mul_eq_mul_div]
  exact harmonic_box_spectral Ω Ev hE d hd y q hq b hb (fun p => (key p).1) (fun p => (key p).2)

end QuadraticTwists.Hilbert.Hecke
