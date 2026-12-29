import HilbertAdjointSmoothFull
import HilbertAdjointSmoothedTail

/-! §29, lines 6945–6959. Keep the explicit contour bound before passing
to the limit, then add the uniform exponential truncation error. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Set MeasureTheory Filter
open scoped Classical Real Topology
set_option maxHeartbeats 2000000

theorem adjoint_contour_rate {a : ℝ} (hl : -1/8 ≤ a) (ha : a < 0)
    (δ c : ℝ) :
    ∀ᶠ K : ℝ in atTop,
      let T := (Real.log K)^2
      let Y := K^(1/16:ℝ)
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Icc a 1 ×ℂ Icc (-T) T) →
      (∀ s ∈ Icc a 1 ×ℂ Icc (-T) T, ‖F s‖ ≤ K^δ) →
      (∀ t : ℝ, T ≤ |t| → ‖F (1+t*I)‖ ≤ K^c) →
      let f := fun t : ℝ => F (1+t*I) * (Y:ℂ)^((1:ℂ)+t*I) * Gamma (1+t*I)
      Integrable f → ‖(1/(2*π):ℝ) • (∫ t, f t) - F 0‖ ≤ adjointContourError a δ K := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(c+1/16+1))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*(δ+1/16+1)))] with K hk ht hc hd
  intro T Y F hF bound tail f hi
  have hp : 0 < K := by linarith
  have hT : 12 ≤ T := by unfold T; nlinarith
  have hY : 1 ≤ Y := Real.one_le_rpow hk (by norm_num)
  refine (adjoint_contour_bound hl ha hT hY (by positivity : 0 ≤ K^δ)
    F hF bound tail hi).trans ?_
  have e : K^δ * Y^a = K^(δ+a/16) := by
    rw [show Y = _ from rfl,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    congr 1
    ring
  rw [e,adjointContourError,add_mul]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (adjoint_gamma_log_height hk c 1 hc) (by norm_num : (0:ℝ) ≤ 8)
  · simpa only [mul_assoc,mul_comm |1-a|] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (adjoint_gamma_log_height hk δ 1 hd) (abs_nonneg (1-a)))
        (by norm_num : (0:ℝ) ≤ 2)


variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F))
local notation "P" => FinitePlace F

theorem adjoint_smooth_full_rate (η B : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) → (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    let f := adjointSmoothedTerm (S:=mixedPrimeSet E) E a (K^(1/16:ℝ))
    Summable f ∧ ‖(∑' b, f b) - L 1 / adjointZetaDen E 0‖ ≤
      adjointContourError (-η/4) (η/256+η/256) K := by
  let d := η/256
  let r := -η/4
  let C := Real.exp (∑' w : P, adjointZetaMajorant w)
  have hd : 0 < d := by unfold d; positivity
  have hr : -1/8 ≤ r := by unfold r; linarith
  have hn : r < 0 := by unfold r; linarith
  filter_upwards [adjoint_tempered_strip E η B d hη hs hb hd,
    adjoint_contour_rate hr hn (d+d) 1,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C),
    eventually_ge_atTop (Real.exp (adjointLogCap E 2) * C),
    eventually_ge_atTop (1:ℝ)] with K strip shift cap tailCap hk
  intro a L S ha hp diff nz poly f
  let T := (Real.log K)^2
  let Y := K^(1/16:ℝ)
  have hk' : 0 < K := by linarith
  have hy : 0 < Y := by unfold Y; positivity
  have hsub : Icc (1+r) 2 ×ℂ Icc (-T) T ⊆ S := by
    intro z hz
    have ht := abs_le.mpr hz.2
    exact ⟨by unfold r at *; linarith [hz.1.1],ht.trans (by unfold T; nlinarith [sq_nonneg (Real.log K)])⟩
  obtain ⟨hhol,hbound⟩ := adjoint_ratio_rectangle E hr L (diff.mono hsub)
  have bound (s : ℂ) (h : s ∈ Icc r 1 ×ℂ Icc (-T) T) :
      ‖adjointSmoothRatio E L s‖ ≤ K^(d+d) := by
    have hh := strip a L ha hp diff nz poly (1+s)
      (by rw [add_re,one_re]; have := h.1.1; unfold r at this; linarith)
      (by rw [add_im,one_im,zero_add]; exact abs_le.mpr h.2)
    rw [Real.rpow_add hk']
    exact (hbound s h).trans (mul_le_mul hh cap (Real.exp_pos _).le (by positivity))
  have tail (t : ℝ) (_ : T ≤ |t|) : ‖adjointSmoothRatio E L (1+t*I)‖ ≤ K^(1:ℝ) := by
    let s := (1:ℂ)+t*I
    have hs' : (1+s).re = 2 := by simp [s]; norm_num
    have hL := adjoint_right_edge E a ha (1+s) hs' (L (1+s)) (hp _ (by rw [hs']; norm_num))
    have hz := ((adjoint_zeta_strip E).2 s (by simp [s]; norm_num)).2
    rw [adjointSmoothRatio,div_eq_mul_inv,norm_mul,Real.rpow_one]
    exact (mul_le_mul hL hz (norm_nonneg _) (Real.exp_pos _).le).trans tailCap
  obtain ⟨hi,hval⟩ := adjoint_smooth_initial E a L ha hp Y hy
  have hfin := shift (adjointSmoothRatio E L) hhol bound tail hi
  refine ⟨hval.summable,?_⟩
  rw [show (∑' b, f b) = _ from hval.tsum_eq]
  simpa only [adjointSmoothRatio,add_zero] using hfin

theorem adjoint_smooth_rectangle_rate (η B : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) → (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    let f := adjointSmoothedTerm (S:=mixedPrimeSet E) E a (K^(1/16:ℝ))
    Summable f ∧ ‖(∑' b, f b) - L 1 / adjointZetaDen E 0‖ ≤
      adjointContourError (-η/4) (η/256+η/256) K := by
  filter_upwards [adjoint_smooth_full_rate E η B hη hs hb,
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (Real.exp (adjointLogCap E 2)))]
    with K full hk
  intro a L S ha hp diff nz poly f
  have eq (z : ℂ) (hz : 1 < z.re) : L z = Complex.exp (adjointEulerLog E a z) :=
    (hp z hz).unique (adjoint_euler_log_bound E a ha z.re hz z le_rfl).1
  have analytic : DifferentiableOn ℂ L {z : ℂ | 1 < z.re} :=
    (adjoint_log_holomorphic E a ha).cexp.congr eq
  refine full a L ha hp ?_ ?_ ?_
  · intro z hz
    by_cases h : 1 < z.re
    · exact (analytic.differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds h)).differentiableWithinAt
    have hlt : z.re < 2 := by linarith
    refine (diff z ⟨hz.1,hlt.le,hz.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_re continuous_const).mem_nhds hlt)] with w hw h'
    exact ⟨hw.1,le_of_lt h',hw.2⟩
  · intro z hz
    by_cases h : z.re ≤ 2
    · exact nz z ⟨hz.1,h,hz.2⟩
    rw [eq z (by linarith)]
    exact Complex.exp_ne_zero _
  intro z hz
  by_cases h : z.re ≤ 2
  · exact poly z ⟨hz.1,h,hz.2⟩
  rw [eq z (by linarith),Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((re_le_norm _).trans
    (adjoint_euler_log_bound E a ha 2 one_lt_two z (le_of_not_ge h)).2)).trans hk


def adjointShortError (η D K : ℝ) :=
  adjointContourError (-η/4) (η/256+η/256) K + |D| * Real.exp (-(1/2)*K^(1/16:ℝ))

theorem adjoint_short_error_zero (η D : ℝ) (hη : 0 < η) :
    Tendsto (adjointShortError η D) atTop (𝓝 0) := by
  have hc := adjoint_contour_error_zero (-η/4) (η/256+η/256) (by linarith)
  have hr := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  have ht := Real.tendsto_exp_atBot.comp (hr.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0))
  simpa only [mul_zero,add_zero] using hc.add (ht.const_mul |D|)

theorem adjoint_short_approx (η B C : ℝ) (hη : 0 < η) (hs : η < 1/8) (hb : 0 < B)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    ∃ D : ℝ, Tendsto (adjointShortError η D) atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) → (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    ‖L 1 / adjointZetaDen E 0 -
      ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
        adjointSmoothCoeff K m * wwEulerCoeff E (fun w => (a w:ℂ)) (m^2)‖ ≤
      adjointShortError η D K := by
  obtain ⟨D,_,tail⟩ := adjoint_smoothed_tail E C count
  refine ⟨D,adjoint_short_error_zero η D hη,?_⟩
  filter_upwards [tail,adjoint_smooth_rectangle_rate E η B hη hs hb] with K ht hf
  intro a L S ha hp diff nz poly
  have h := (hf a L ha hp diff nz poly).2
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h ((ht a ha).2.trans (mul_le_mul_of_nonneg_right (le_abs_self D)
      (Real.exp_pos _).le)))

theorem adjoint_short_rows {ι : Type} (η B C : ℝ) (hη : 0 < η) (hs : η < 1/8) (hb : 0 < B)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ K : ℝ in atTop, ∀ (Ω X : Finset ι) (a : ι → P → ℂˣ) (W : ι → ℝ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1) →
    (∀ i ∈ Ω \ X, ∃ L : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a i w.val) s) (L s)) ∧
      DifferentiableOn ℂ L S ∧ (∀ z ∈ S, L z ≠ 0) ∧ (∀ z ∈ S, ‖L z‖ ≤ K^B) ∧
      (W i:ℂ) * adjointZetaDen E 0 = L 1) →
    let l := fun i => wwEulerCoeff E (fun w => (a i w:ℂ))
    ∀ i ∈ Ω \ X, ‖(W i:ℂ) - ∑ m ∈ awayIdeals (mixedPrimeSet E) (K^(1/8:ℝ)),
      adjointSmoothCoeff K m * l i (m^2)‖ ≤ e K := by
  obtain ⟨D,hd,bound⟩ := adjoint_short_approx E η B C hη hs hb count
  refine ⟨adjointShortError η D,hd,?_⟩
  filter_upwards [bound] with K hk
  intro Ω X a W S ha good l i hi
  obtain ⟨L,hp,diff,nz,poly,hw⟩ := good i hi
  rw [(eq_div_iff ((adjoint_zeta_strip E).2 0 (by norm_num)).1).mpr hw]
  exact hk (a i) L (ha i (Finset.mem_sdiff.mp hi).1) hp diff nz poly

end QuadraticTwists.Hilbert.Hecke
