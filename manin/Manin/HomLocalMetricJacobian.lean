import Manin.HomRightHaarDisintegration
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The law of the metric measure at one place, from the action on top tangent vectors.

`HomRhdMetric` is the transformation law of ν under right translation, used in the derivation of
(13.5). Here it is derived from data that do not mention ν:

* top tangent vectors m with their norm, the action m ↦ m·g, and the exponent h_z(g) = −log ‖e_z·g‖;
* in a chart, ∂_u·x = det Dτ_x(u) ∂ at τ_x(u), and J = |det Dτ_x(u)|;
* the change of variables v = τ_x(u) for the coordinate measure du.

The image of ν = ‖∂_u‖ du under x then has the density ‖m·x⁻¹‖/‖m‖ = exp(h_z(g) − h_z(g x⁻¹)).

Two cases have no hypothesis on measures left: a differentiable action on a real vector space
(`hom_lmj_real`), and SL₂(K) on the projective line B\SL₂ of TeX 4050–4064, for every locally
compact nontrivially normed field K and every metric (`hom_lmj_line_metric`). In the second case the
Jacobian is |τ′(u)| = |b u + d|⁻², and the stabilizer B acts on the tangent line by a nontrivial
character. For the metric max(|v₁|, |v₂|) the density is not constant, and the law fails for the
exponent −h_z and with x in place of x⁻¹. No adelic group is treated. -/

namespace Manin

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ### The reduction -/

section Reduction

/-- The change of variables v = τ(u) for the coordinate measure μ, off the exceptional set Sᶜ:
∫_S J(u) f(τ(u)) dμ(u) = ∫ f dμ. Only μ occurs here, and no metric. -/
def HomLmjChange {E : Type*} [MeasurableSpace E] (μ : Measure E) (S : Set E) (τ : E → E)
    (J : E → ℝ) : Prop :=
  ∀ f : E → ℝ≥0∞, Measurable f →
    ∫⁻ u in S, ENNReal.ofReal (J u) * f (τ u) ∂μ = ∫⁻ u, f u ∂μ

/-- Nonzero top tangent vectors on an orbit, with their norm, in one chart.

M is the space of top tangent vectors m ≠ 0, p m is the base point, r m g is m·g, N m is the norm,
and `base` is e_z. `ratio x y` is the norm of the action of x on the line over y. In the chart
e : E → Y, s u is the coordinate frame ∂_u, and for u in `good x` right translation by x is
u ↦ τ x u, with absolute Jacobian J x u. The field `tangent` says that ∂_u·x is J times ∂ at τ x u,
in norm, also after a further translation. The field `change` is the change of variables for the
coordinate measure μ. No field mentions the metric measure.
Given the other fields, `change` carries all the analytic content of the law. The structure does not
say that J is a derivative; this is proved in the two instances below. -/
structure HomLmjFrames {G Y E : Type*} [Group G] [MeasurableSpace Y] [MeasurableSpace E]
    (act : G → Y) (μ : Measure E) (M : Type*) where
  p : M → Y
  r : M → G → M
  N : M → ℝ
  base : M
  t : G → Y → Y
  ratio : G → Y → ℝ
  e : E → Y
  s : E → M
  good : G → Set E
  τ : G → E → E
  J : G → E → ℝ
  one : ∀ m, r m 1 = m
  mul : ∀ m g g', r m (g * g') = r (r m g) g'
  pos : ∀ m, 0 < N m
  surjective : Function.Surjective p
  base_act : ∀ g, p (r base g) = act g
  p_act : ∀ m x, p (r m x) = t x (p m)
  ratio_norm : ∀ m x, ratio x (p m) * N m = N (r m x)
  frame : ∀ u, p (s u) = e u
  measurable_t : ∀ x, Measurable (t x)
  measurable_ratio : ∀ x, Measurable (ratio x)
  measurable_e : Measurable e
  measurable_norm : Measurable fun u => N (s u)
  measurable_good : ∀ x, MeasurableSet (good x)
  null : ∀ x, μ (good x)ᶜ = 0
  chart : ∀ x, ∀ u ∈ good x, e (τ x u) = t x (e u)
  tangent : ∀ x, ∀ u ∈ good x, ∀ g, N (r (s u) (x * g)) = J x u * N (r (s (τ x u)) g)
  change : ∀ x, HomLmjChange μ (good x) (τ x) (J x)

namespace HomLmjFrames

variable {G Y E M : Type*} [Group G] [MeasurableSpace Y] [MeasurableSpace E] {act : G → Y}
    {μ : Measure E} (R : HomLmjFrames act μ M)

/-- The metric measure ‖∂_u‖ du of TeX 1191–1197, as a measure on the orbit. -/
noncomputable def measure : Measure Y :=
  (μ.withDensity fun u => ENNReal.ofReal (R.N (R.s u))).map R.e

/-- The exponent h_z(g) = −log ‖e_z·g‖ of TeX 4005–4007. -/
noncomputable def height (g : G) : ℝ := -Real.log (R.N (R.r R.base g))

end HomLmjFrames

variable {G Y E M : Type*} [Group G] [MeasurableSpace Y] [MeasurableSpace E] {act : G → Y}
    {μ : Measure E} (R : HomLmjFrames act μ M)

/-- Integration against the metric measure. -/
theorem hom_lmj_lintegral {f : Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂R.measure = ∫⁻ u, ENNReal.ofReal (R.N (R.s u)) * f (R.e u) ∂μ := by
  rw [HomLmjFrames.measure, lintegral_map hf R.measurable_e,
    lintegral_withDensity_eq_lintegral_mul _ R.measurable_norm.ennreal_ofReal
      (g := fun u => f (R.e u)) (hf.comp R.measurable_e)]
  rfl

/-- The norm ratio is positive. -/
theorem hom_lmj_ratio_pos (x : G) (y : Y) : 0 < R.ratio x y := by
  obtain ⟨m, rfl⟩ := R.surjective y
  exact pos_of_mul_pos_left ((R.ratio_norm m x).symm ▸ R.pos _) (R.pos m).le

/-- The image of the metric measure under right translation by x has the density
‖m·x⁻¹‖/‖m‖ at the point of m. The inverse comes from ‖∂_u‖ = ‖(∂_u·x)·x⁻¹‖. -/
theorem hom_lmj_map (x : G) : R.measure.map (R.t x) =
    R.measure.withDensity fun y => ENNReal.ofReal (R.ratio x⁻¹ y) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hq := (R.measurable_ratio x⁻¹).ennreal_ofReal
  have h1 : Measurable fun v => ENNReal.ofReal (R.N (R.s v)) *
      (ENNReal.ofReal (R.ratio x⁻¹ (R.e v)) * f (R.e v)) :=
    R.measurable_norm.ennreal_ofReal.mul ((hq.comp R.measurable_e).mul (hf.comp R.measurable_e))
  rw [lintegral_map hf (R.measurable_t x),
    hom_lmj_lintegral R (f := fun y => f (R.t x y)) (hf.comp (R.measurable_t x)),
    lintegral_withDensity_eq_lintegral_mul _ hq hf, hom_lmj_lintegral R
      (f := (fun y => ENNReal.ofReal (R.ratio x⁻¹ y)) * f) (hq.mul hf)]
  refine Eq.trans ?_ (R.change x _ h1)
  rw [← setLIntegral_univ, ← setLIntegral_congr (s := R.good x)
    (ae_eq_univ.mpr (R.null x))]
  refine setLIntegral_congr_fun (R.measurable_good x) (Eventually.of_forall fun u hu => ?_)
  have h2 := R.tangent x u hu x⁻¹
  rw [mul_inv_cancel, R.one, ← R.ratio_norm, R.frame] at h2
  have h3 := hom_lmj_ratio_pos R x⁻¹ (R.e (R.τ x u))
  have h4 := R.pos (R.s (R.τ x u))
  have h5 : 0 ≤ R.J x u :=
    (pos_of_mul_pos_left (h2 ▸ R.pos (R.s u)) (mul_pos h3 h4).le).le
  simp only [← R.chart x u hu, Pi.mul_apply, h2, ENNReal.ofReal_mul h5, ENNReal.ofReal_mul h3.le]
  ring

/-- The logarithm of the density is h_z(g) − h_z(g x⁻¹). -/
theorem hom_lmj_log (x g : G) :
    Real.log (R.ratio x⁻¹ (act g)) = R.height g - R.height (g * x⁻¹) := by
  have h1 := R.ratio_norm (R.r R.base g) x⁻¹
  rw [R.base_act, ← R.mul] at h1
  rw [HomLmjFrames.height, HomLmjFrames.height, ← h1,
    Real.log_mul (hom_lmj_ratio_pos R _ _).ne' (R.pos _).ne']
  ring

/-- **The law of the metric measure**, with the exponent h_z(g) = −log ‖e_z·g‖, from the action on
top tangent vectors and the change of variables for the coordinate measure. -/
theorem hom_lmj_metric (hr : MeasurableSet (range act)) :
    HomRhdMetric act R.height R.measure := by
  intro x
  have hat (g : G) : act (g * x) = R.t x (act g) := by
    rw [← R.base_act, R.mul, R.p_act, R.base_act]
  have hpre : R.t x ⁻¹' range act = range act := by
    ext y
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨m, rfl⟩ := R.surjective y
      refine ⟨g * x⁻¹, ?_⟩
      have h1 : act (g * x⁻¹) = R.t x⁻¹ (act g) := by
        rw [← R.base_act, R.mul, R.p_act, R.base_act]
      rw [h1, hg, ← R.p_act, ← R.p_act, ← R.mul, mul_inv_cancel, R.one]
    · rintro ⟨g, rfl⟩
      exact ⟨g * x, hat g⟩
  refine ⟨R.t x, fun y => Real.log (R.ratio x⁻¹ y), R.measurable_t x,
    (R.measurable_ratio x⁻¹).log, hat, hom_lmj_log R x, ?_⟩
  have h1 := Measure.restrict_map (μ := R.measure) (R.measurable_t x) hr
  rw [hpre] at h1
  rw [← h1, hom_lmj_map, restrict_withDensity hr]
  simp only [Real.exp_log (hom_lmj_ratio_pos R _ _)]

end Reduction

/-! ### Differentiable actions on a vector space -/

section Smooth

variable {K : Type*} [NontriviallyNormedField K] {G E : Type*} [Group G] [NormedAddCommGroup E]
    [NormedSpace K E] [MeasurableSpace E]

/-- A right action of G on E by differentiable maps, with derivative D. -/
structure HomLmjAction (K : Type*) [NontriviallyNormedField K] (G E : Type*) [Group G]
    [NormedAddCommGroup E] [NormedSpace K E] where
  t : G → E → E
  D : G → E → E →L[K] E
  one : ∀ y, t 1 y = y
  mul : ∀ g g' y, t (g * g') y = t g' (t g y)
  deriv : ∀ g y, HasFDerivAt (t g) (D g y) y

omit [MeasurableSpace E] in
/-- The chain rule for the top differential. -/
theorem hom_lmj_det_mul (A : HomLmjAction K G E) (g g' : G) (y : E) :
    (A.D (g * g') y).det = (A.D g' (A.t g y)).det * (A.D g y).det := by
  have h1 : A.t (g * g') = A.t g' ∘ A.t g := funext (A.mul g g')
  have h2 := (A.deriv (g * g') y).unique (h1 ▸ (A.deriv g' (A.t g y)).comp y (A.deriv g y))
  rw [h2]
  exact LinearMap.det_comp _ _

omit [MeasurableSpace E] in
/-- The top differential of the identity. -/
theorem hom_lmj_det_one (A : HomLmjAction K G E) (y : E) : (A.D 1 y).det = 1 := by
  have h1 : A.t 1 = id := funext A.one
  rw [(A.deriv 1 y).unique (h1 ▸ hasFDerivAt_id y)]
  exact LinearMap.det_id

omit [MeasurableSpace E] in
/-- The top differential is invertible. -/
theorem hom_lmj_det_ne (A : HomLmjAction K G E) (g : G) (y : E) : (A.D g y).det ≠ 0 := by
  have h1 := hom_lmj_det_mul A g g⁻¹ y
  rw [mul_inv_cancel, hom_lmj_det_one] at h1
  exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)

/-- The data of the reduction for a differentiable action. A top tangent vector is a pair (y, a)
with a ≠ 0, for a ∂_1∧…∧∂_n at y, and g acts by the determinant of the derivative. The metric is
‖∂_1∧…∧∂_n‖ = ρ. The change of variables is the hypothesis `hJ`. -/
noncomputable def homLmjSmooth (A : HomLmjAction K G E) (abs : K →*₀ ℝ) (h0 : ∀ a, 0 ≤ abs a)
    {ρ : E → ℝ} (hρ : ∀ y, 0 < ρ y) (hm : Measurable ρ) (ht : ∀ g, Measurable (A.t g))
    (hD : ∀ g, Measurable fun y => abs (A.D g y).det) (μ : Measure E)
    (hJ : ∀ g, HomLmjChange μ univ (A.t g) fun y => abs (A.D g y).det) (z : E) :
    HomLmjFrames (fun g => A.t g z) μ (E × Kˣ) where
  p m := m.1
  r m g := (A.t g m.1, Units.mk0 _ (hom_lmj_det_ne A g m.1) * m.2)
  N m := abs m.2 * ρ m.1
  base := (z, 1)
  t := A.t
  ratio x y := abs (A.D x y).det * ρ (A.t x y) / ρ y
  e := id
  s u := (u, 1)
  good _ := univ
  τ := A.t
  J g y := abs (A.D g y).det
  one m := Prod.ext (A.one _) (Units.ext (by simp [hom_lmj_det_one]))
  mul m g g' := Prod.ext (A.mul _ _ _) (Units.ext (by simp [hom_lmj_det_mul, mul_assoc]))
  pos m := mul_pos ((h0 _).lt_of_ne' ((map_ne_zero abs).mpr m.2.ne_zero)) (hρ _)
  surjective y := ⟨(y, 1), rfl⟩
  base_act _ := rfl
  p_act _ _ := rfl
  ratio_norm m x := by
    have := (hρ m.1).ne'
    simp only [Units.val_mul, Units.val_mk0, map_mul]
    field_simp
    ring
  frame _ := rfl
  measurable_t := ht
  measurable_ratio x := ((hD x).mul (hm.comp (ht x))).div hm
  measurable_e := measurable_id
  measurable_norm := by simpa using hm
  measurable_good _ := MeasurableSet.univ
  null _ := by simp
  chart _ _ _ := rfl
  tangent x u _ g := by
    simp only [A.mul, hom_lmj_det_mul, Units.val_mul, Units.val_mk0, map_mul, Units.val_one,
      map_one, mul_one]
    ring
  change := hJ

/-- **The law over a field K**, for a differentiable right action on a K-vector space. The exponent
is −log of |det D(t_g)(z)| ρ(z·g), the norm of the transported top tangent vector. The only
hypothesis on measures is the change of variables `hJ` for μ. -/
theorem hom_lmj_smooth (A : HomLmjAction K G E) (abs : K →*₀ ℝ) (h0 : ∀ a, 0 ≤ abs a)
    {ρ : E → ℝ} (hρ : ∀ y, 0 < ρ y) (hm : Measurable ρ) (ht : ∀ g, Measurable (A.t g))
    (hD : ∀ g, Measurable fun y => abs (A.D g y).det) (μ : Measure E)
    (hJ : ∀ g, HomLmjChange μ univ (A.t g) fun y => abs (A.D g y).det) (z : E)
    (hr : MeasurableSet (range fun g => A.t g z)) :
    HomRhdMetric (fun g => A.t g z)
      (fun g => -Real.log (abs (A.D g z).det * ρ (A.t g z)))
      (μ.withDensity fun y => ENNReal.ofReal (ρ y)) := by
  have h1 := hom_lmj_metric (homLmjSmooth A abs h0 hρ hm ht hD μ hJ z) hr
  have h2 : (homLmjSmooth A abs h0 hρ hm ht hD μ hJ z).measure =
      μ.withDensity fun y => ENNReal.ofReal (ρ y) := by
    simp [HomLmjFrames.measure, homLmjSmooth]
  have h3 : (homLmjSmooth A abs h0 hρ hm ht hD μ hJ z).height =
      fun g => -Real.log (abs (A.D g z).det * ρ (A.t g z)) := by
    funext g
    simp [HomLmjFrames.height, homLmjSmooth]
  rwa [h2, h3] at h1

end Smooth

/-- **The law over ℝ, with no hypothesis on measures.** For a differentiable right action on a real
vector space of finite dimension the change of variables is the theorem of Mathlib. The orbit is
assumed measurable. The law has content only if the orbit has positive measure. -/
theorem hom_lmj_real {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (A : HomLmjAction ℝ G E)
    {ρ : E → ℝ} (hρ : ∀ y, 0 < ρ y) (hm : Measurable ρ) (μ : Measure E) [μ.IsAddHaarMeasure]
    (z : E) (hr : MeasurableSet (range fun g => A.t g z)) :
    HomRhdMetric (fun g => A.t g z)
      (fun g => -Real.log (|(A.D g z).det| * ρ (A.t g z)))
      (μ.withDensity fun y => ENNReal.ofReal (ρ y)) := by
  have hinv (g : G) (y : E) : A.t g⁻¹ (A.t g y) = y := by rw [← A.mul, mul_inv_cancel, A.one]
  have hinv' (g : G) (y : E) : A.t g (A.t g⁻¹ y) = y := by rw [← A.mul, inv_mul_cancel, A.one]
  have hD (g : G) : Measurable fun y => |(A.D g y).det| := by
    have h1 : A.D g = fderiv ℝ (A.t g) := funext fun y => (A.deriv g y).fderiv.symm
    rw [h1]
    exact continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _))
  refine hom_lmj_smooth A (absHom : ℝ →*₀ ℝ) abs_nonneg hρ hm
    (fun g => (continuous_iff_continuousAt.mpr fun y => (A.deriv g y).continuousAt).measurable)
    hD μ (fun g f _ => ?_) z hr
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ MeasurableSet.univ
    (fun y _ => (A.deriv g y).hasFDerivWithinAt)
    (Function.LeftInverse.injective (hinv g)).injOn f
  rw [image_univ, (Function.RightInverse.surjective (hinv' g)).range_eq, setLIntegral_univ] at h1
  exact h1.symm

/-! ### The normalized absolute value of a local field -/

section LocalField

open scoped Pointwise

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The normalized absolute value |a| of a locally compact field: multiplication by a multiplies
additive Haar measure by |a|. It is |a| on ℝ (`hom_lmj_abs_real`), the square of the usual absolute
value on ℂ, and q^{−v(a)} on a
nonarchimedean field (these two values are not proved here). -/
noncomputable def homLmjAbs : K →*₀ ℝ where
  toFun a := open Classical in if h : a = 0 then 0 else (distribHaarChar K (Units.mk0 a h) : ℝ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha, hb, Units.mk0_mul]

theorem hom_lmj_abs_unit {a : K} (ha : a ≠ 0) :
    homLmjAbs a = (distribHaarChar K (Units.mk0 a ha) : ℝ) := dif_neg ha

theorem hom_lmj_abs_nonneg (a : K) : 0 ≤ homLmjAbs a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hom_lmj_abs_unit ha]; exact NNReal.coe_nonneg _

theorem hom_lmj_abs_pos {a : K} (ha : a ≠ 0) : 0 < homLmjAbs a :=
  (hom_lmj_abs_nonneg a).lt_of_ne' ((map_ne_zero _).mpr ha)

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- |a| μ(S) = μ(a S). -/
theorem hom_lmj_abs_smul {a : K} (ha : a ≠ 0) (S : Set K) :
    ENNReal.ofReal (homLmjAbs a) * μ S = μ (a • S) := by
  rw [hom_lmj_abs_unit ha, ENNReal.ofReal_coe_nnreal]
  exact distribHaarChar_mul μ (Units.mk0 a ha) S

/-- Balls: μ(B(‖a‖)) = |a| μ(B(1)). -/
theorem hom_lmj_abs_ball (a : K) : μ (Metric.closedBall 0 ‖a‖) =
    ENNReal.ofReal (homLmjAbs a) * μ (Metric.closedBall 0 1) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [hom_lmj_abs_smul μ ha, smul_closedBall' ha, smul_zero, mul_one]

omit [MeasurableSpace K] [BorelSpace K] in
/-- |a| is a monotone function of the norm. -/
theorem hom_lmj_abs_mono {a b : K} (h : ‖a‖ ≤ ‖b‖) : homLmjAbs a ≤ homLmjAbs b := by
  borelize K
  have h1 := measure_mono (μ := (Measure.addHaar : Measure K))
    (Metric.closedBall_subset_closedBall (x := (0 : K)) h)
  rw [hom_lmj_abs_ball, hom_lmj_abs_ball, ENNReal.mul_le_mul_right
    (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (hom_lmj_abs_nonneg b)).mp h1

omit [MeasurableSpace K] [BorelSpace K] in
/-- An element of norm > 1 has |a| > 1. -/
theorem hom_lmj_abs_one_lt {a : K} (h : 1 < ‖a‖) : 1 < homLmjAbs a := by
  borelize K
  have ha : a ≠ 0 := norm_pos_iff.mp (one_pos.trans h)
  refine lt_of_not_ge fun h1 => ?_
  have h2 : homLmjAbs (a * a) ≤ 1 := by
    rw [map_mul]; exact mul_le_one₀ h1 (hom_lmj_abs_nonneg a) h1
  let m : Measure K := Measure.addHaar
  let A : Set K := {x | 1 < ‖x‖ ∧ ‖x‖ < ‖a * a‖}
  have hA : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA1 : 0 < m A := hA.measure_pos m ⟨a, h, by rw [norm_mul]; nlinarith⟩
  have h3 : m (Metric.closedBall 0 1) + m A ≤ m (Metric.closedBall 0 ‖a * a‖) := by
    rw [← measure_union _ hA.measurableSet]
    · refine measure_mono (union_subset (Metric.closedBall_subset_closedBall ?_) fun x hx => ?_)
      · rw [norm_mul]; nlinarith
      · rw [mem_closedBall_zero_iff]; exact hx.2.le
    · exact disjoint_left.mpr fun x hx hx' =>
        (mem_closedBall_zero_iff.mp hx).not_lt hx'.1
  have h4 : m (Metric.closedBall 0 ‖a * a‖) ≤ m (Metric.closedBall 0 1) := by
    rw [hom_lmj_abs_ball]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr h2)
  have h5 : m (Metric.closedBall 0 1) ≠ ∞ := measure_closedBall_lt_top.ne
  exact (ENNReal.lt_add_right h5 hA1.ne').not_le (h3.trans h4)

omit [MeasurableSpace K] [BorelSpace K] in
theorem hom_lmj_abs_le_one {a : K} : homLmjAbs a ≤ 1 ↔ ‖a‖ ≤ 1 :=
  ⟨fun h => le_of_not_gt fun h1 => (hom_lmj_abs_one_lt h1).not_le h,
    fun h => by simpa using hom_lmj_abs_mono (b := (1 : K)) (by simpa using h)⟩

theorem hom_lmj_abs_measurable : Measurable (homLmjAbs : K → ℝ) := by
  let F : ℝ → ℝ≥0∞ := fun r => (Measure.addHaar : Measure K) (Metric.closedBall 0 r)
  have hF : Monotone F := fun r s h => measure_mono (Metric.closedBall_subset_closedBall h)
  let C := (Measure.addHaar : Measure K) (Metric.closedBall 0 1)
  have hC : C ≠ 0 := (Metric.measure_closedBall_pos _ _ one_pos).ne'
  have hC' : C ≠ ∞ := measure_closedBall_lt_top.ne
  have h1 : (homLmjAbs : K → ℝ) = fun a => (F ‖a‖ / C).toReal := by
    funext a
    simp only [F, C]
    rw [hom_lmj_abs_ball, ENNReal.mul_div_cancel_right hC hC',
      ENNReal.toReal_ofReal (hom_lmj_abs_nonneg a)]
  rw [h1]
  exact ((hF.measurable.comp measurable_norm).div_const C).ennreal_toReal

/-- On ℝ the normalized absolute value is the usual one. -/
theorem hom_lmj_abs_real (a : ℝ) : homLmjAbs a = |a| := by
  have h := hom_lmj_abs_ball (volume : Measure ℝ) a
  rw [Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul (hom_lmj_abs_nonneg a),
    ENNReal.ofReal_eq_ofReal_iff (by positivity)
      (mul_nonneg (hom_lmj_abs_nonneg a) (by norm_num)), Real.norm_eq_abs] at h
  linarith

/-- Affine substitution: ∫ f(a u + b) du = |a|⁻¹ ∫ f(u) du. -/
theorem hom_lmj_affine {a : K} (ha : a ≠ 0) (b : K) {f : K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f (u * a + b) ∂μ = ENNReal.ofReal (homLmjAbs a⁻¹) * ∫⁻ u, f u ∂μ := by
  have hm : Measurable fun u : K => u * a := measurable_mul_const a
  have h1 : μ.map (fun u => u * a) = ENNReal.ofReal (homLmjAbs a⁻¹) • μ := by
    ext S hS
    rw [Measure.map_apply hm hS, Measure.smul_apply, smul_eq_mul,
      hom_lmj_abs_smul μ (inv_ne_zero ha)]
    congr 1
    ext u
    rw [mem_inv_smul_set_iff₀ ha, smul_eq_mul, mul_comm]
    rfl
  have h2 : Measurable fun u => f (u + b) := hf.comp (measurable_add_const b)
  rw [← lintegral_map (f := fun u => f (u + b)) h2 hm, h1, lintegral_smul_measure,
    lintegral_add_right_eq_self f b]
  rfl

/-- The product measure on K² is invariant under SL₂(K), here for row vectors. -/
theorem hom_lmj_plane {a b c d : K} (h : a * d - b * c = 1) {Φ : K × K → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ t, ∫⁻ v, Φ (v * a + t * c, v * b + t * d) ∂μ ∂μ = ∫⁻ t, ∫⁻ v, Φ (v, t) ∂μ ∂μ := by
  have hc (x y : K) (hxy : x * y = 1 ∨ x * y = -1) :
      ENNReal.ofReal (homLmjAbs x⁻¹) * ENNReal.ofReal (homLmjAbs y⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (hom_lmj_abs_nonneg _), ← map_mul, ← mul_inv]
    have h1 : homLmjAbs (-1 : K) = 1 := le_antisymm
      (by simpa using hom_lmj_abs_mono (a := (-1 : K)) (b := 1) (by simp))
      (by simpa using hom_lmj_abs_mono (a := (1 : K)) (b := -1) (by simp))
    rcases hxy with h2 | h2 <;> rw [h2] <;> simp [inv_neg, h1]
  by_cases ha : a = 0
  · subst ha
    have hbc : b * c = -1 := by linear_combination -h
    have hb : b ≠ 0 := left_ne_zero_of_mul (hbc ▸ neg_ne_zero.mpr one_ne_zero)
    have hc0 : c ≠ 0 := right_ne_zero_of_mul (hbc ▸ neg_ne_zero.mpr one_ne_zero)
    have h1 (t : K) : ∫⁻ v, Φ (v * 0 + t * c, v * b + t * d) ∂μ =
        ENNReal.ofReal (homLmjAbs b⁻¹) * ∫⁻ v, Φ (t * c + 0, v) ∂μ := by
      rw [← hom_lmj_affine μ hb (t * d) (f := fun v => Φ (t * c + 0, v))
        (hΦ.comp (measurable_const.prodMk measurable_id))]
      simp
    have h2 : Measurable fun t => ∫⁻ v, Φ (t, v) ∂μ := hΦ.lintegral_prod_right'
    simp only [h1]
    have h3 : Measurable fun t => ∫⁻ v, Φ (t * c + 0, v) ∂μ :=
      h2.comp ((measurable_mul_const c).add_const 0)
    have h4 : ∫⁻ t, ∫⁻ v, Φ (t * c + 0, v) ∂μ ∂μ =
        ENNReal.ofReal (homLmjAbs c⁻¹) * ∫⁻ t, ∫⁻ v, Φ (t, v) ∂μ ∂μ := hom_lmj_affine μ hc0 0 h2
    rw [lintegral_const_mul _ h3, h4, ← mul_assoc, hc b c (Or.inr hbc), one_mul]
    exact lintegral_lintegral_swap hΦ.aemeasurable
  · have h1 (t : K) : ∫⁻ v, Φ (v * a + t * c, v * b + t * d) ∂μ =
        ENNReal.ofReal (homLmjAbs a⁻¹) * ∫⁻ v, Φ (v, t * a⁻¹ + v * (b * a⁻¹)) ∂μ := by
      rw [← hom_lmj_affine μ ha (t * c) (f := fun v => Φ (v, t * a⁻¹ + v * (b * a⁻¹)))
        (hΦ.comp (measurable_id.prodMk (by fun_prop)))]
      refine lintegral_congr fun v => congrArg Φ (Prod.ext rfl ?_)
      field_simp
      linear_combination t * h
    have h2 : Measurable fun p : K × K => Φ (p.2, p.1 * a⁻¹ + p.2 * (b * a⁻¹)) :=
      hΦ.comp (by fun_prop)
    simp only [h1]
    rw [lintegral_const_mul _ h2.lintegral_prod_right', lintegral_lintegral_swap h2.aemeasurable]
    have h3 (v : K) : ∫⁻ t, Φ (v, t * a⁻¹ + v * (b * a⁻¹)) ∂μ =
        ENNReal.ofReal (homLmjAbs a⁻¹⁻¹) * ∫⁻ t, Φ (v, t) ∂μ :=
      hom_lmj_affine μ (inv_ne_zero ha) _ (f := fun t => Φ (v, t))
        (hΦ.comp (measurable_const.prodMk measurable_id))
    simp only [h3]
    rw [lintegral_const_mul _ hΦ.lintegral_prod_right', ← mul_assoc,
      hc a a⁻¹ (Or.inl (mul_inv_cancel₀ ha)), one_mul]
    exact lintegral_lintegral_swap hΦ.aemeasurable

/-- **Change of variables for a Möbius map** τ(u) = (a u + c)/(b u + d) with a d − b c = 1, over any
locally compact field: ∫ |b u + d|⁻² f(τ(u)) du = ∫ f(u) du. The factor is |τ′(u)|, see
`hom_lmj_moebius_deriv`. The proof compares both sides with an integral over K². -/
theorem hom_lmj_moebius {a b c d : K} (h : a * d - b * c = 1) :
    HomLmjChange μ {u | u * b + d ≠ 0} (fun u => (u * a + c) / (u * b + d))
      fun u => homLmjAbs (((u * b + d) ^ 2)⁻¹) := by
  intro f hf
  let ψ : K → ℝ≥0∞ := (Metric.closedBall (0 : K) 1).indicator 1
  have hψ : Measurable ψ := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have hA : Measurable fun t : K => ENNReal.ofReal (homLmjAbs t) :=
    hom_lmj_abs_measurable.ennreal_ofReal
  let w : K → ℝ≥0∞ := fun t => ENNReal.ofReal (homLmjAbs t) * ψ t
  have hw : Measurable w := hA.mul hψ
  let C := ∫⁻ t, w t ∂μ
  have hC0 : C ≠ 0 := by
    intro h0
    have h1 := (lintegral_eq_zero_iff hw).mp h0
    have h2 : μ (Metric.closedBall (0 : K) 1) = 0 := by
      refine measure_mono_null (t := {t | w t ≠ 0} ∪ {0}) (fun t ht => ?_)
        (measure_union_null h1 (measure_singleton 0))
      by_cases h3 : t = 0
      · exact Or.inr h3
      · left
        simp only [mem_setOf_eq, w, ψ, indicator_of_mem ht, Pi.one_apply, mul_one]
        exact (ENNReal.ofReal_pos.mpr (hom_lmj_abs_pos h3)).ne'
    exact (Metric.measure_closedBall_pos μ 0 one_pos).ne' h2
  have hC1 : C ≠ ∞ := by
    refine ((lintegral_mono (g := ψ) fun t => ?_).trans_lt ?_).ne
    · by_cases ht : t ∈ Metric.closedBall (0 : K) 1
      · exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
          (hom_lmj_abs_le_one.mpr (mem_closedBall_zero_iff.mp ht)))
      · simp [w, ψ, ht]
    · rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
      exact measure_closedBall_lt_top
  have hne : ∀ᵐ t ∂μ, t ≠ 0 := by simp [ae_iff]
  -- polar coordinates (t u, t) on K²
  have hpol {Φ : K × K → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ t, ∫⁻ v, Φ (v, t) ∂μ ∂μ =
      ∫⁻ t, ENNReal.ofReal (homLmjAbs t) * ∫⁻ u, Φ (u * t + 0, t) ∂μ ∂μ := by
    refine lintegral_congr_ae (hne.mono fun t ht => ?_)
    have h1 : ∫⁻ u, Φ (u * t + 0, t) ∂μ = ENNReal.ofReal (homLmjAbs t⁻¹) * ∫⁻ v, Φ (v, t) ∂μ :=
      hom_lmj_affine μ ht 0 (f := fun v => Φ (v, t))
        (hΦ.comp (measurable_id.prodMk measurable_const))
    beta_reduce
    rw [h1, ← mul_assoc,
      ← ENNReal.ofReal_mul (hom_lmj_abs_nonneg _), ← map_mul, mul_inv_cancel₀ ht, map_one,
      ENNReal.ofReal_one, one_mul]
  let Φ : K × K → ℝ≥0∞ := fun p => f (p.1 / p.2) * ψ p.2
  have hΦ : Measurable Φ :=
    (hf.comp (measurable_fst.div measurable_snd)).mul (hψ.comp measurable_snd)
  have hR : ∫⁻ t, ∫⁻ v, Φ (v, t) ∂μ ∂μ = C * ∫⁻ u, f u ∂μ := by
    rw [hpol hΦ, ← lintegral_mul_const _ hw]
    refine lintegral_congr_ae (hne.mono fun t ht => ?_)
    have h1 (u : K) : Φ (u * t + 0, t) = f u * ψ t := by
      simp only [Φ, add_zero, mul_div_cancel_right₀ u ht]
    simp only [h1, w]
    rw [lintegral_mul_const _ hf]
    ring
  have hS : MeasurableSet {u : K | u * b + d ≠ 0} :=
    (measurableSet_singleton (0 : K)).compl.preimage (by fun_prop : Measurable fun u => u * b + d)
  have hg : Measurable fun u => f ((u * a + c) / (u * b + d)) := hf.comp (by fun_prop)
  have hN : μ {u : K | u * b + d ≠ 0}ᶜ = 0 := by
    refine Set.Subsingleton.measure_zero (fun u hu v hv => ?_) μ
    simp only [mem_compl_iff, mem_setOf_eq, not_not] at hu hv
    have hb : b ≠ 0 := by
      rintro rfl
      rw [mul_zero, zero_add] at hu
      rw [hu] at h
      simp at h
    exact mul_right_cancel₀ hb (by linear_combination hu - hv)
  have hL : ∫⁻ t, ∫⁻ v, Φ (v * a + t * c, v * b + t * d) ∂μ ∂μ =
      C * ∫⁻ u in {u | u * b + d ≠ 0},
        ENNReal.ofReal (homLmjAbs (((u * b + d) ^ 2)⁻¹)) * f ((u * a + c) / (u * b + d)) ∂μ := by
    have hΦ' : Measurable fun p : K × K => Φ (p.1 * a + p.2 * c, p.1 * b + p.2 * d) :=
      hΦ.comp (by fun_prop)
    have hF : Measurable fun p : K × K => ENNReal.ofReal (homLmjAbs p.1) *
        (f ((p.2 * a + c) / (p.2 * b + d)) * ψ (p.1 * (p.2 * b + d) + 0)) :=
      (hA.comp measurable_fst).mul ((hg.comp measurable_snd).mul (hψ.comp (by fun_prop)))
    have h1 : ∫⁻ t, ∫⁻ v, Φ (v * a + t * c, v * b + t * d) ∂μ ∂μ =
        ∫⁻ t, ∫⁻ u, ENNReal.ofReal (homLmjAbs t) *
          (f ((u * a + c) / (u * b + d)) * ψ (t * (u * b + d) + 0)) ∂μ ∂μ := by
      rw [hpol hΦ']
      refine lintegral_congr_ae (hne.mono fun t ht => ?_)
      have h2 : Measurable fun u => Φ ((u * t + 0) * a + t * c, (u * t + 0) * b + t * d) :=
        hΦ.comp (by fun_prop)
      beta_reduce
      rw [← lintegral_const_mul _ h2]
      refine lintegral_congr fun u => ?_
      have e1 : (u * t + 0) * a + t * c = t * (u * a + c) := by ring
      have e2 : (u * t + 0) * b + t * d = t * (u * b + d) := by ring
      have e3 : Φ ((u * t + 0) * a + t * c, (u * t + 0) * b + t * d) =
          f ((u * a + c) / (u * b + d)) * ψ (t * (u * b + d) + 0) := by
        rw [e1, e2, add_zero]
        simp only [Φ, mul_div_mul_left _ _ ht]
      rw [e3]
    have hJ : Measurable fun u : K => ENNReal.ofReal (homLmjAbs (((u * b + d) ^ 2)⁻¹)) :=
      hA.comp (by fun_prop)
    rw [h1, lintegral_lintegral_swap hF.aemeasurable, ← lintegral_const_mul C (hJ.mul hg),
      ← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.mpr hN)]
    refine setLIntegral_congr_fun hS (Eventually.of_forall fun u hu => ?_)
    have hu' : u * b + d ≠ 0 := hu
    have h2 (t : K) : ENNReal.ofReal (homLmjAbs t) *
        (f ((u * a + c) / (u * b + d)) * ψ (t * (u * b + d) + 0)) =
        ENNReal.ofReal (homLmjAbs (u * b + d)⁻¹) * f ((u * a + c) / (u * b + d)) *
          w (t * (u * b + d) + 0) := by
      have h3 : ENNReal.ofReal (homLmjAbs t) = ENNReal.ofReal (homLmjAbs (u * b + d)⁻¹) *
          ENNReal.ofReal (homLmjAbs (t * (u * b + d) + 0)) := by
        rw [← ENNReal.ofReal_mul (hom_lmj_abs_nonneg _), ← map_mul]
        congr 2
        field_simp
      rw [h3]
      simp only [w]
      ring
    have hw2 : Measurable fun t => w (t * (u * b + d) + 0) := hw.comp (by fun_prop)
    simp only [h2]
    rw [lintegral_const_mul _ hw2, hom_lmj_affine μ hu' 0 hw, pow_two,
      mul_inv, map_mul, ENNReal.ofReal_mul (hom_lmj_abs_nonneg _)]
    ring
  exact (ENNReal.mul_right_inj hC0 hC1).mp (hL.symm.trans ((hom_lmj_plane μ h hΦ).trans hR))

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The derivative of the Möbius map, the source of the Jacobian in `hom_lmj_moebius`. -/
theorem hom_lmj_moebius_deriv {a b c d : K} (h : a * d - b * c = 1) {u : K}
    (hu : u * b + d ≠ 0) :
    HasDerivAt (fun u => (u * a + c) / (u * b + d)) ((u * b + d) ^ 2)⁻¹ u := by
  have h1 : HasDerivAt (fun u => u * a + c) (1 * a) u :=
    ((hasDerivAt_id u).mul_const a).add_const c
  have h2 : HasDerivAt (fun u => u * b + d) (1 * b) u :=
    ((hasDerivAt_id u).mul_const b).add_const d
  convert h1.div h2 hu using 1
  field_simp
  linear_combination -h

end LocalField

/-! ### The orbit map of SL₂ on the projective line -/

section Line

open Matrix

variable {K : Type*}

section Algebra

variable [Field K]

/-- The row vector v·g. -/
def homLmjRow (v : K × K) (g : SpecialLinearGroup (Fin 2) K) : K × K :=
  (v.1 * g.1 0 0 + v.2 * g.1 1 0, v.1 * g.1 0 1 + v.2 * g.1 1 1)

theorem hom_lmj_det (g : SpecialLinearGroup (Fin 2) K) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h := g.2
  rwa [det_fin_two] at h

theorem hom_lmj_row_one (v : K × K) : homLmjRow v 1 = v := by
  simp [homLmjRow]

theorem hom_lmj_row_mul (v : K × K) (g g' : SpecialLinearGroup (Fin 2) K) :
    homLmjRow v (g * g') = homLmjRow (homLmjRow v g) g' := by
  simp only [homLmjRow, SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  exact Prod.ext (by ring) (by ring)

theorem hom_lmj_row_smul (a : K) (v : K × K) (g : SpecialLinearGroup (Fin 2) K) :
    homLmjRow (a • v) g = a • homLmjRow v g := by
  simp only [homLmjRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  exact Prod.ext (by ring) (by ring)

theorem hom_lmj_row_ne {v : K × K} (hv : v ≠ 0) (g : SpecialLinearGroup (Fin 2) K) :
    homLmjRow v g ≠ 0 := by
  intro h
  refine hv ?_
  rw [← hom_lmj_row_one v, ← mul_inv_cancel g, hom_lmj_row_mul, h]
  simp [homLmjRow]

theorem hom_lmj_base_ne : ((0, 1) : K × K) ≠ 0 := by simp

theorem hom_lmj_chart_ne (u : K) : ((u, 1) : K × K) ≠ 0 := by simp

/-- The projective line B\SL₂ of row vectors, as in TeX 4050–4053. -/
abbrev HomLmjLine (K : Type*) [Field K] := Projectivization K (K × K)

/-- Right translation by g on the projective line. -/
def homLmjMove (g : SpecialLinearGroup (Fin 2) K) : HomLmjLine K → HomLmjLine K :=
  Projectivization.lift (fun v => Projectivization.mk K (homLmjRow v.1 g) (hom_lmj_row_ne v.2 g))
    fun a b t h => by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨t, by rw [h, hom_lmj_row_smul]⟩

/-- The orbit map g ↦ z·g with z = [0 : 1]. -/
def homLmjOrbit (g : SpecialLinearGroup (Fin 2) K) : HomLmjLine K :=
  Projectivization.mk K (homLmjRow (0, 1) g) (hom_lmj_row_ne hom_lmj_base_ne g)

/-- The stabilizer of z, the upper triangular group B. -/
def homLmjBorel (K : Type*) [Field K] : Subgroup (SpecialLinearGroup (Fin 2) K) where
  carrier := {g | g.1 1 0 = 0}
  mul_mem' := by
    intro g g' h h'
    simp only [mem_setOf_eq] at h h' ⊢
    simp [mul_apply, Fin.sum_univ_two, h, h']
  one_mem' := by simp
  inv_mem' := by
    intro g h
    simp only [mem_setOf_eq] at h ⊢
    simp [SpecialLinearGroup.SL2_inv_expl, h]

/-- The fibers of the orbit map are the cosets B g. -/
theorem hom_lmj_fiber (g g' : SpecialLinearGroup (Fin 2) K) :
    homLmjOrbit g' = homLmjOrbit g ↔ ∃ k : homLmjBorel K, (homLmjBorel K).subtype k * g = g' := by
  rw [homLmjOrbit, homLmjOrbit, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h1 : a * g.1 1 0 = g'.1 1 0 := by simpa [homLmjRow] using congrArg Prod.fst ha
    have h2 : a * g.1 1 1 = g'.1 1 1 := by simpa [homLmjRow] using congrArg Prod.snd ha
    refine ⟨⟨g' * g⁻¹, ?_⟩, inv_mul_cancel_right g' g⟩
    change (g' * g⁻¹).1 1 0 = 0
    rw [SpecialLinearGroup.SL2_inv_expl]
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, ← h1, ← h2]
    simp
    ring
  · rintro ⟨⟨k, hk⟩, rfl⟩
    have hk' : k.1 1 0 = 0 := hk
    refine ⟨k.1 1 1, ?_⟩
    simp [homLmjRow, mul_apply, Fin.sum_univ_two, hk']

theorem hom_lmj_orbit_mul (g x : SpecialLinearGroup (Fin 2) K) :
    homLmjOrbit (g * x) = homLmjMove x (homLmjOrbit g) := by
  simp only [homLmjOrbit, homLmjMove, Projectivization.lift_mk, hom_lmj_row_mul]

open Classical in
/-- A matrix in SL₂ whose last row is a multiple of v: a section of the orbit map. -/
noncomputable def homLmjLift (v : K × K) : SpecialLinearGroup (Fin 2) K :=
  if h : v.2 = 0 then ⟨!![0, -1; 1, 0], by simp⟩ else ⟨!![1, 0; v.1 / v.2, 1], by simp⟩

/-- The section on the projective line. -/
noncomputable def homLmjSection : HomLmjLine K → SpecialLinearGroup (Fin 2) K :=
  Projectivization.lift (fun v => homLmjLift v.1) fun a b t h => by
    have ht : t ≠ 0 := fun h0 => a.2 (by rw [h, h0, zero_smul])
    by_cases hb : b.1.2 = 0
    · simp [homLmjLift, h, hb]
    · simp [homLmjLift, h, hb, ht, mul_div_mul_left _ _ ht]

theorem hom_lmj_section (y : HomLmjLine K) : homLmjOrbit (homLmjSection y) = y := by
  induction y using Projectivization.ind with
  | h v hv =>
    rw [homLmjSection, Projectivization.lift_mk, homLmjOrbit, Projectivization.mk_eq_mk_iff']
    by_cases h : v.2 = 0
    · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
      exact ⟨v.1⁻¹, Prod.ext (by simp [homLmjLift, homLmjRow, h, h1])
        (by simp [homLmjLift, homLmjRow, h])⟩
    · exact ⟨v.2⁻¹, Prod.ext (by simp [homLmjLift, homLmjRow, h, div_eq_inv_mul])
        (by simp [homLmjLift, homLmjRow, h])⟩

theorem hom_lmj_orbit_surjective : Function.Surjective (homLmjOrbit (K := K)) :=
  fun y => ⟨_, hom_lmj_section y⟩

/-- diag(s, s⁻¹). -/
def homLmjDiag {s : K} (hs : s ≠ 0) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![s, 0; 0, s⁻¹], by simp [hs]⟩

end Algebra

section Measurable

variable [Field K] [MeasurableSpace K]

instance : MeasurableSpace (HomLmjLine K) :=
  inferInstanceAs (MeasurableSpace (Quotient (projectivizationSetoid K (K × K))))

/-- The σ-algebra on SL₂(K) generated by the four entries. -/
instance : MeasurableSpace (SpecialLinearGroup (Fin 2) K) :=
  MeasurableSpace.comap (fun g => (fun i j => g.1 i j : Fin 2 → Fin 2 → K)) inferInstance

theorem hom_lmj_entry (i j : Fin 2) :
    Measurable fun g : SpecialLinearGroup (Fin 2) K => g.1 i j := by
  have h1 : Measurable fun g : SpecialLinearGroup (Fin 2) K =>
      (fun i j => g.1 i j : Fin 2 → Fin 2 → K) := comap_measurable _
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h1)

theorem hom_lmj_measurable_group {X : Type*} [MeasurableSpace X]
    {f : X → SpecialLinearGroup (Fin 2) K} (h : ∀ i j, Measurable fun x => (f x).1 i j) :
    Measurable f := by
  rintro _ ⟨T, hT, rfl⟩
  exact (measurable_pi_lambda (fun x => (fun i j => (f x).1 i j : Fin 2 → Fin 2 → K))
    fun i => measurable_pi_lambda _ fun j => h i j) hT

theorem hom_lmj_measurable_line {X : Type*} [MeasurableSpace X] {f : HomLmjLine K → X}
    (h : Measurable fun v : {v : K × K // v ≠ 0} => f (Projectivization.mk K v.1 v.2)) :
    Measurable f := measurable_from_quotient.mpr h

theorem hom_lmj_measurable_mk {X : Type*} [MeasurableSpace X] {f : X → K × K}
    (hf : Measurable f) (h : ∀ x, f x ≠ 0) :
    Measurable fun x => Projectivization.mk K (f x) (h x) :=
  measurable_quotient_mk''.comp (hf.subtype_mk (h := h))

variable [MeasurableMul₂ K] [MeasurableAdd₂ K]

instance : MeasurableMul₂ (SpecialLinearGroup (Fin 2) K) := by
  refine ⟨hom_lmj_measurable_group fun i j => ?_⟩
  simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
  exact (((hom_lmj_entry i 0).comp measurable_fst).mul
    ((hom_lmj_entry 0 j).comp measurable_snd)).add
    (((hom_lmj_entry i 1).comp measurable_fst).mul ((hom_lmj_entry 1 j).comp measurable_snd))

instance [MeasurableNeg K] : MeasurableInv (SpecialLinearGroup (Fin 2) K) := by
  refine ⟨hom_lmj_measurable_group fun i j => ?_⟩
  simp only [SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  · exact hom_lmj_entry 1 1
  · exact (hom_lmj_entry 0 1).neg
  · exact (hom_lmj_entry 1 0).neg
  · exact hom_lmj_entry 0 0

theorem hom_lmj_row_measurable (g : SpecialLinearGroup (Fin 2) K) :
    Measurable fun v : K × K => homLmjRow v g := by
  unfold homLmjRow
  fun_prop

theorem hom_lmj_move_measurable (g : SpecialLinearGroup (Fin 2) K) : Measurable (homLmjMove g) :=
  hom_lmj_measurable_line (hom_lmj_measurable_mk
    ((hom_lmj_row_measurable g).comp measurable_subtype_coe) fun v => hom_lmj_row_ne v.2 g)

omit [MeasurableMul₂ K] [MeasurableAdd₂ K] in
theorem hom_lmj_orbit_measurable : Measurable (homLmjOrbit (K := K)) := by
  have h1 : (fun g : SpecialLinearGroup (Fin 2) K => homLmjRow (0, 1) g) =
      fun g => (g.1 1 0, g.1 1 1) := by
    funext g
    simp [homLmjRow]
  have h2 : Measurable fun g : SpecialLinearGroup (Fin 2) K => homLmjRow (0, 1) g := by
    rw [h1]
    exact (hom_lmj_entry 1 0).prodMk (hom_lmj_entry 1 1)
  exact hom_lmj_measurable_mk h2 _

omit [MeasurableMul₂ K] [MeasurableAdd₂ K] in
open Classical in
theorem hom_lmj_section_measurable [MeasurableSingletonClass K] [MeasurableDiv₂ K] :
    Measurable (homLmjSection (K := K)) := by
  refine hom_lmj_measurable_line (Measurable.comp (g := homLmjLift) ?_ measurable_subtype_coe)
  have h0 : MeasurableSet {v : K × K | v.2 = 0} := measurable_snd (measurableSet_singleton 0)
  have h1 : Measurable fun v : K × K => v.1 / v.2 := measurable_fst.div measurable_snd
  refine hom_lmj_measurable_group fun i j => ?_
  have h2 : (fun v : K × K => (homLmjLift v).1 i j) = fun v => if v.2 = 0 then
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K) i j else
      (!![1, 0; v.1 / v.2, 1] : Matrix (Fin 2) (Fin 2) K) i j := by
    funext v
    by_cases h : v.2 = 0 <;> simp [homLmjLift, h]
  rw [h2]
  refine Measurable.ite h0 measurable_const ?_
  fin_cases i <;> fin_cases j
  · exact measurable_const
  · exact measurable_const
  · exact h1
  · exact measurable_const

omit [MeasurableMul₂ K] [MeasurableAdd₂ K] in
theorem hom_lmj_borel_measurable [MeasurableSingletonClass K] :
    MeasurableSet (homLmjBorel K : Set (SpecialLinearGroup (Fin 2) K)) :=
  hom_lmj_entry 1 0 (measurableSet_singleton 0)

end Measurable

/-! ### The law for SL₂(K) on the projective line -/

variable [NontriviallyNormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A metric on the tautological line bundle of the projective line: H(a v) = |a| H(v). It gives the
metric |s| H(v)⁻² on the tangent bundle, whose vectors are s v^{−2}.
Only measurability is assumed, not continuity. -/
structure HomLmjNorm (H : K × K → ℝ) : Prop where
  measurable : Measurable H
  pos : ∀ v, v ≠ 0 → 0 < H v
  smul : ∀ (a : K) v, H (a • v) = homLmjAbs a * H v

/-- The norm of g on the tangent line over [v] is (H(v)/H(v g))². -/
noncomputable def homLmjRatio {H : K × K → ℝ} (hH : HomLmjNorm H)
    (g : SpecialLinearGroup (Fin 2) K) : HomLmjLine K → ℝ :=
  Projectivization.lift (fun v => (H v.1 / H (homLmjRow v.1 g)) ^ 2) fun a b t h => by
    have ht : t ≠ 0 := fun h0 => a.2 (by rw [h, h0, zero_smul])
    simp only [h, hom_lmj_row_smul, hH.smul,
      mul_div_mul_left _ _ (hom_lmj_abs_pos ht).ne']

/-- The top tangent vectors on the projective line. A pair (v, s) stands for s v^{−2} in the line
T_{[v]} = ℓ^{−2}, ℓ = K v, and g acts by (v, s) ↦ (v g, s), since det g = 1. The coordinate is u at
[u : 1], with frame ∂_u = (u, 1)^{−2}. Translation by g is the Möbius map, with Jacobian |τ′(u)|. -/
noncomputable def homLmjFrames {H : K × K → ℝ} (hH : HomLmjNorm H) (μ : Measure K)
    [μ.IsAddHaarMeasure] :
    HomLmjFrames (homLmjOrbit (K := K)) μ ({v : K × K // v ≠ 0} × Kˣ) where
  p m := Projectivization.mk K m.1.1 m.1.2
  r m g := (⟨homLmjRow m.1.1 g, hom_lmj_row_ne m.1.2 g⟩, m.2)
  N m := homLmjAbs (m.2 : K) * (H m.1.1 ^ 2)⁻¹
  base := (⟨(0, 1), hom_lmj_base_ne⟩, 1)
  t := homLmjMove
  ratio := homLmjRatio hH
  e u := Projectivization.mk K (u, 1) (hom_lmj_chart_ne u)
  s u := (⟨(u, 1), hom_lmj_chart_ne u⟩, 1)
  good g := {u | u * g.1 0 1 + g.1 1 1 ≠ 0}
  τ g u := (u * g.1 0 0 + g.1 1 0) / (u * g.1 0 1 + g.1 1 1)
  J g u := homLmjAbs (((u * g.1 0 1 + g.1 1 1) ^ 2)⁻¹)
  one m := Prod.ext (Subtype.ext (hom_lmj_row_one _)) rfl
  mul m g g' := Prod.ext (Subtype.ext (hom_lmj_row_mul _ _ _)) rfl
  pos m := mul_pos (hom_lmj_abs_pos m.2.ne_zero) (inv_pos.mpr (pow_pos (hH.pos _ m.1.2) 2))
  surjective y := by
    induction y using Projectivization.ind with
    | h v hv => exact ⟨(⟨v, hv⟩, 1), rfl⟩
  base_act _ := rfl
  p_act _ _ := rfl
  ratio_norm m g := by
    have h1 := (hH.pos _ m.1.2).ne'
    have h2 := (hH.pos _ (hom_lmj_row_ne m.1.2 g)).ne'
    simp only [homLmjRatio, Projectivization.lift_mk]
    field_simp
    ring
  frame _ := rfl
  measurable_t := hom_lmj_move_measurable
  measurable_ratio g := hom_lmj_measurable_line (((hH.measurable.comp measurable_subtype_coe).div
    (hH.measurable.comp ((hom_lmj_row_measurable g).comp measurable_subtype_coe))).pow_const 2)
  measurable_e := hom_lmj_measurable_mk (measurable_id.prodMk measurable_const) _
  measurable_norm := by
    have h1 : Measurable fun u : K => H (u, 1) :=
      hH.measurable.comp (measurable_id.prodMk measurable_const)
    exact ((h1.pow_const 2).inv).const_mul (homLmjAbs (((1 : Kˣ)) : K))
  measurable_good g := (measurableSet_singleton (0 : K)).compl.preimage
    (by fun_prop : Measurable fun u => u * g.1 0 1 + g.1 1 1)
  null g := by
    refine Set.Subsingleton.measure_zero (fun u hu v hv => ?_) μ
    simp only [mem_compl_iff, mem_setOf_eq, not_not] at hu hv
    have h := hom_lmj_det g
    have hb : g.1 0 1 ≠ 0 := by
      intro hb
      rw [hb, mul_zero, zero_add] at hu
      rw [hu, hb] at h
      simp at h
    exact mul_right_cancel₀ hb (by linear_combination hu - hv)
  chart g u hu := by
    have hu' : u * g.1 0 1 + g.1 1 1 ≠ 0 := hu
    simp only [homLmjMove, Projectivization.lift_mk]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(u * g.1 0 1 + g.1 1 1)⁻¹, Prod.ext ?_ ?_⟩
    · simp [homLmjRow, div_eq_inv_mul]
    · simp [homLmjRow, hu']
  tangent g u hu g' := by
    have hu' : u * g.1 0 1 + g.1 1 1 ≠ 0 := hu
    have h1 : homLmjRow (u, 1) g = (u * g.1 0 1 + g.1 1 1) •
        (((u * g.1 0 0 + g.1 1 0) / (u * g.1 0 1 + g.1 1 1), 1) : K × K) :=
      Prod.ext (by simp [homLmjRow, mul_div_cancel₀ _ hu']) (by simp [homLmjRow])
    simp only [hom_lmj_row_mul, h1, hom_lmj_row_smul, hH.smul, map_inv₀, map_pow, Units.val_one,
      map_one, one_mul, mul_pow, mul_inv]
  change g := hom_lmj_moebius μ (hom_lmj_det g)

variable {H : K × K → ℝ} (hH : HomLmjNorm H) (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The metric measure H(u, 1)⁻² du on the projective line, as an image from the chart. -/
theorem hom_lmj_line_measure : (homLmjFrames hH μ).measure =
    (μ.withDensity fun u => ENNReal.ofReal ((H (u, 1) ^ 2)⁻¹)).map
      fun u => Projectivization.mk K (u, 1) (hom_lmj_chart_ne u) := by
  simp [HomLmjFrames.measure, homLmjFrames]

/-- The exponent is 2 log H of the last row. -/
theorem hom_lmj_line_height (g : SpecialLinearGroup (Fin 2) K) :
    (homLmjFrames hH μ).height g = 2 * Real.log (H (g.1 1 0, g.1 1 1)) := by
  simp [HomLmjFrames.height, homLmjFrames, homLmjRow]

/-- The exponent is −log ‖τ_g′(0) ∂_u‖ at τ_g(0), the transport of ∂_u at z = [0 : 1] by the
derivative of the action, when z·g is in the chart. -/
theorem hom_lmj_height_deriv {g : SpecialLinearGroup (Fin 2) K} (hg : g.1 1 1 ≠ 0) :
    (homLmjFrames hH μ).height g =
      -Real.log (homLmjAbs (deriv (fun u => (u * g.1 0 0 + g.1 1 0) / (u * g.1 0 1 + g.1 1 1)) 0) *
        (H (g.1 1 0 / g.1 1 1, 1) ^ 2)⁻¹) := by
  have h1 : (0 : K) * g.1 0 1 + g.1 1 1 ≠ 0 := by simpa using hg
  have h2 : ((g.1 1 0, g.1 1 1) : K × K) = g.1 1 1 • ((g.1 1 0 / g.1 1 1, 1) : K × K) :=
    Prod.ext (by simp [mul_div_cancel₀ _ hg]) (by simp)
  rw [(hom_lmj_moebius_deriv (hom_lmj_det g) h1).deriv, hom_lmj_line_height, h2, hH.smul,
    zero_mul, zero_add, map_inv₀, map_pow, ← mul_inv, ← mul_pow, Real.log_inv, Real.log_pow]
  simp

include hH in
/-- **The law of the metric measure for SL₂(K) on B\SL₂**, for every locally compact
(nondiscrete) normed field K and every metric H. No hypothesis on measures is left. -/
theorem hom_lmj_line_metric : HomRhdMetric (homLmjOrbit (K := K))
    (fun g => 2 * Real.log (H (g.1 1 0, g.1 1 1)))
    ((μ.withDensity fun u => ENNReal.ofReal ((H (u, 1) ^ 2)⁻¹)).map
      fun u => Projectivization.mk K (u, 1) (hom_lmj_chart_ne u)) := by
  have h1 := hom_lmj_metric (homLmjFrames hH μ) (by
    rw [hom_lmj_orbit_surjective.range_eq]; exact MeasurableSet.univ)
  rwa [hom_lmj_line_measure, funext (hom_lmj_line_height hH μ)] at h1

omit [MeasurableSpace K] [BorelSpace K] in
/-- The stabilizer acts on the tangent line by a nontrivial character: for h = (a, b; 0, a⁻¹) the
exponent changes by −2 log |a|, as in TeX 4054–4058. -/
theorem hom_lmj_line_shift (hs : ∀ (a : K) v, H (a • v) = homLmjAbs a * H v)
    (hp : ∀ v, v ≠ 0 → 0 < H v) (h : homLmjBorel K) (g : SpecialLinearGroup (Fin 2) K) :
    2 * Real.log (H ((h.1 * g).1 1 0, (h.1 * g).1 1 1)) - 2 * Real.log (H (g.1 1 0, g.1 1 1)) =
      -2 * Real.log (homLmjAbs (h.1.1 0 0)) := by
  have h0 : h.1.1 1 0 = 0 := h.2
  have h1 := hom_lmj_det h.1
  rw [h0, mul_zero, sub_zero] at h1
  have h2 : h.1.1 1 1 = (h.1.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right h1
  have h3 : h.1.1 0 0 ≠ 0 := left_ne_zero_of_mul (h1 ▸ one_ne_zero)
  have h4 : (((h.1 * g).1 1 0, (h.1 * g).1 1 1) : K × K) = (h.1.1 0 0)⁻¹ • (g.1 1 0, g.1 1 1) := by
    rw [← h2]
    simp [mul_apply, Fin.sum_univ_two, h0]
  have h5 : ((g.1 1 0, g.1 1 1) : K × K) ≠ 0 := by
    simpa [homLmjRow] using hom_lmj_row_ne hom_lmj_base_ne g
  rw [h4, hs, map_inv₀, Real.log_mul (inv_ne_zero (hom_lmj_abs_pos h3).ne') (hp _ h5).ne',
    Real.log_inv]
  ring

include hH in
/-- **The exponent in (13.5) is +h_z.** For every s-finite right invariant
measure θ on B(K) the measure
e^{h_z(g)} dν(y) dθ(h), in the coordinates g = h σ(y), is right invariant on SL₂(K). -/
theorem hom_lmj_line_invariant (θ : Measure (homLmjBorel K)) [SFinite θ]
    [θ.IsMulRightInvariant] :
    (((((μ.withDensity fun u => ENNReal.ofReal ((H (u, 1) ^ 2)⁻¹)).map
      fun u => Projectivization.mk K (u, 1) (hom_lmj_chart_ne u)).prod θ).map
        fun p : HomLmjLine K × homLmjBorel K => p.2.1 * homLmjSection p.1).withDensity
      fun g => ENNReal.ofReal (Real.exp
        (2 * Real.log (H (g.1 1 0, g.1 1 1))))).IsMulRightInvariant := by
  have hν := hom_lmj_line_metric hH μ
  haveI : MeasurableMul₂ (homLmjBorel K) := hom_rhd_subgroup_mul _
  have hc : Measurable fun g : SpecialLinearGroup (Fin 2) K =>
      2 * Real.log (H (g.1 1 0, g.1 1 1)) :=
    (hH.measurable.comp ((hom_lmj_entry 1 0).prodMk (hom_lmj_entry 1 1))).log.const_mul 2
  refine hom_rhd_right_invariant (homLmjBorel K).subtype
    (MeasurableEmbedding.subtype_coe hom_lmj_borel_measurable) hom_lmj_orbit_measurable
    hom_lmj_section_measurable hom_lmj_section hom_lmj_fiber hc
    (hom_rhd_metric_shift hom_lmj_fiber hν) _ (fun x => ?_) θ
  obtain ⟨t, j, -, -, hat, hj, h⟩ := hν x
  rw [hom_lmj_orbit_surjective.range_eq, Measure.restrict_univ] at h
  have h1 : (fun y => homLmjOrbit (homLmjSection y * x)) = t :=
    funext fun y => by rw [hat, hom_lmj_section]
  rw [h1, h]
  congr 1
  funext y
  rw [← hj, hom_lmj_section]

end Line

/-! ### Tests: the sign and the inverse -/

section Tests

open Matrix

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The metric max(|v₁|, |v₂|). -/
noncomputable def homLmjMax (v : K × K) : ℝ := max (homLmjAbs v.1) (homLmjAbs v.2)

/-- The density of ν in the chart, max(|u|, 1)⁻², is not constant. -/
theorem hom_lmj_density_nonconstant : ∃ u u' : K,
    (homLmjMax (u, 1) ^ 2)⁻¹ ≠ (homLmjMax (u', 1) ^ 2)⁻¹ := by
  obtain ⟨s, hs⟩ := NormedField.exists_one_lt_norm K
  have h1 := hom_lmj_abs_one_lt hs
  refine ⟨0, s, ?_⟩
  have h2 : homLmjMax ((0, 1) : K × K) = 1 := by simp [homLmjMax]
  have h3 : homLmjMax ((s, 1) : K × K) = homLmjAbs s := by simp [homLmjMax, h1.le]
  rw [h2, h3]
  intro h
  rw [_root_.inv_inj] at h
  nlinarith

/-- The stabilizer character is not trivial. -/
theorem hom_lmj_character_nontrivial : ∃ h : homLmjBorel K,
    -2 * Real.log (homLmjAbs (h.1.1 0 0)) ≠ 0 := by
  obtain ⟨s, hs⟩ := NormedField.exists_one_lt_norm K
  have h1 := Real.log_pos (hom_lmj_abs_one_lt hs)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (one_pos.trans hs)
  exact ⟨⟨homLmjDiag hs0, by simp [homLmjBorel, homLmjDiag]⟩, by
    change -2 * Real.log (homLmjAbs s) ≠ 0
    exact ne_of_lt (by linarith)⟩

variable [MeasurableSpace K] [BorelSpace K]

theorem hom_lmj_max_norm : HomLmjNorm (homLmjMax (K := K)) where
  measurable := (hom_lmj_abs_measurable.comp measurable_fst).max
    (hom_lmj_abs_measurable.comp measurable_snd)
  pos v hv := by
    by_cases h : v.1 = 0
    · exact lt_max_of_lt_right (hom_lmj_abs_pos fun h' => hv (Prod.ext h h'))
    · exact lt_max_of_lt_left (hom_lmj_abs_pos h)
  smul a v := by
    simp only [homLmjMax, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
    exact (mul_max_of_nonneg _ _ (hom_lmj_abs_nonneg a)).symm

variable (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The metric measure max(|u|, 1)⁻² du. -/
noncomputable def homLmjMaxMeasure : Measure (HomLmjLine K) :=
  (μ.withDensity fun u => ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹)).map
    fun u => Projectivization.mk K (u, 1) (hom_lmj_chart_ne u)

/-- The law for the metric max(|v₁|, |v₂|). -/
theorem hom_lmj_max_metric : HomRhdMetric (homLmjOrbit (K := K))
    (fun g => 2 * Real.log (homLmjMax (g.1 1 0, g.1 1 1))) (homLmjMaxMeasure μ) :=
  hom_lmj_line_metric hom_lmj_max_norm μ

/-- For x = diag(s⁻¹, s) with |s| > 1, near z the densities for x⁻¹ and for x are |s|² and |s|⁻². -/
theorem hom_lmj_test_set {s : K} (hs : 1 < ‖s‖) (hs0 : s ≠ 0) :
    ∃ A : Set (HomLmjLine K), MeasurableSet A ∧ homLmjMaxMeasure μ A ≠ 0 ∧
      homLmjMaxMeasure μ A ≠ ∞ ∧ ∀ y ∈ A,
        homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0))⁻¹ y = homLmjAbs s ^ 2 ∧
        homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0)) y = (homLmjAbs s ^ 2)⁻¹ := by
  have h1 := hom_lmj_abs_one_lt hs
  have h0 : 0 < homLmjAbs s := one_pos.trans h1
  let x := homLmjDiag (inv_ne_zero hs0)
  let R := homLmjFrames (hom_lmj_max_norm (K := K)) μ
  let A : Set (HomLmjLine K) := {y | homLmjRatio hom_lmj_max_norm x⁻¹ y = homLmjAbs s ^ 2} ∩
    {y | homLmjRatio hom_lmj_max_norm x y = (homLmjAbs s ^ 2)⁻¹}
  have hA : MeasurableSet A :=
    (R.measurable_ratio x⁻¹ (measurableSet_singleton _)).inter
      (R.measurable_ratio x (measurableSet_singleton _))
  have r1 (u : K) : homLmjRatio hom_lmj_max_norm x⁻¹ (R.e u) =
      (max (homLmjAbs u) 1 / max (homLmjAbs u * homLmjAbs s) (homLmjAbs s)⁻¹) ^ 2 := by
    simp [R, homLmjFrames, homLmjRatio, homLmjRow, homLmjMax, x, homLmjDiag,
      SpecialLinearGroup.SL2_inv_expl]
  have r2 (u : K) : homLmjRatio hom_lmj_max_norm x (R.e u) =
      (max (homLmjAbs u) 1 / max (homLmjAbs u * (homLmjAbs s)⁻¹) (homLmjAbs s)) ^ 2 := by
    simp [R, homLmjFrames, homLmjRatio, homLmjRow, homLmjMax, x, homLmjDiag]
  have hν : homLmjMaxMeasure μ A =
      ∫⁻ u in R.e ⁻¹' A, ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ∂μ := by
    change Measure.map R.e _ A = _
    rw [Measure.map_apply R.measurable_e hA, withDensity_apply _ (R.measurable_e hA)]
  have h2 : 0 < (homLmjAbs s)⁻¹ := inv_pos.mpr h0
  refine ⟨A, hA, ?_, ?_, fun y hy => hy⟩
  · -- the ball |u| ≤ |s|⁻² is in the preimage, and the density is 1 on it
    have hu1 {u : K} (hu : u ∈ Metric.closedBall (0 : K) ‖(s * s)⁻¹‖) :
        homLmjAbs u ≤ (homLmjAbs s)⁻¹ * (homLmjAbs s)⁻¹ := by
      have h3 := hom_lmj_abs_mono (mem_closedBall_zero_iff.mp hu)
      rwa [mul_inv, map_mul, map_inv₀] at h3
    have h3 : (homLmjAbs s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
    have hu2 {u : K} (hu : u ∈ Metric.closedBall (0 : K) ‖(s * s)⁻¹‖) : homLmjAbs u ≤ 1 :=
      (hu1 hu).trans (mul_le_one₀ h3 h2.le h3)
    have hsub : Metric.closedBall (0 : K) ‖(s * s)⁻¹‖ ⊆ R.e ⁻¹' A := by
      intro u hu
      have h4 : homLmjAbs u * homLmjAbs s ≤ (homLmjAbs s)⁻¹ := by
        have := mul_le_mul_of_nonneg_right (hu1 hu) h0.le
        rwa [inv_mul_cancel_right₀ h0.ne'] at this
      have h5 : homLmjAbs u * (homLmjAbs s)⁻¹ ≤ homLmjAbs s :=
        (mul_le_one₀ (hu2 hu) h2.le h3).trans h1.le
      refine ⟨(r1 u).trans ?_, (r2 u).trans ?_⟩
      · rw [max_eq_right (hu2 hu), max_eq_right h4, one_div, inv_inv]
      · rw [max_eq_right (hu2 hu), max_eq_right h5, one_div, inv_pow]
    have h6 : μ (Metric.closedBall (0 : K) ‖(s * s)⁻¹‖) ≤ homLmjMaxMeasure μ A := by
      rw [hν, ← setLIntegral_one]
      refine le_trans (le_of_eq (setLIntegral_congr_fun
        Metric.isClosed_closedBall.measurableSet (Eventually.of_forall fun u hu => ?_)))
        (lintegral_mono_set hsub)
      have h7 : homLmjMax ((u, 1) : K × K) = 1 := by simp [homLmjMax, hu2 hu]
      simp [h7]
    exact ((Metric.measure_closedBall_pos μ 0 (norm_pos_iff.mpr
      (inv_ne_zero (mul_ne_zero hs0 hs0)))).trans_le h6).ne'
  · have hsub : R.e ⁻¹' A ⊆ Metric.closedBall (0 : K) 1 := by
      intro u hu
      rw [mem_closedBall_zero_iff, ← hom_lmj_abs_le_one]
      refine le_of_not_gt fun h3 => ?_
      have h4 := (r1 u).symm.trans hu.1
      have h5 : 0 < homLmjAbs u := one_pos.trans h3
      have h6 : homLmjAbs u < max (homLmjAbs u * homLmjAbs s) (homLmjAbs s)⁻¹ :=
        lt_max_of_lt_left (lt_mul_of_one_lt_right h5 h1)
      rw [max_eq_left h3.le] at h4
      have h7 := (div_lt_one (h5.trans h6)).mpr h6
      have h8 := div_nonneg h5.le (h5.trans h6).le
      nlinarith
    rw [hν]
    refine ((lintegral_mono (g := fun _ => 1) fun u => ?_).trans_lt ?_).ne
    · refine ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
      simp [homLmjMax]
    · rw [setLIntegral_one]
      exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-- Two densities of one measure agree on a set of finite positive measure where they are
constant. -/
theorem hom_lmj_density_eq {X : Type*} [MeasurableSpace X] {m : Measure X} {A : Set X}
    (hA : MeasurableSet A) (h0 : m A ≠ 0) (h1 : m A ≠ ∞) {f g : X → ℝ≥0∞} {a b : ℝ≥0∞}
    (h : m.withDensity f = m.withDensity g) (hf : ∀ y ∈ A, f y = a) (hg : ∀ y ∈ A, g y = b) :
    a = b := by
  have h2 := congrArg (fun n : Measure X => n A) h
  simp only [withDensity_apply _ hA] at h2
  rw [setLIntegral_congr_fun hA (Eventually.of_forall hf),
    setLIntegral_congr_fun hA (Eventually.of_forall hg),
    setLIntegral_const, setLIntegral_const] at h2
  exact (ENNReal.mul_left_inj h0 h1).mp h2

/-- Both tests: a law with the density exp(j) fails if exp(j) is |s|⁻² where it must be |s|². -/
theorem hom_lmj_test {s : K} (hs : 1 < ‖s‖) (hs0 : s ≠ 0) {t : HomLmjLine K → HomLmjLine K}
    {j : HomLmjLine K → ℝ}
    (ht : ∀ g, homLmjOrbit (g * homLmjDiag (inv_ne_zero hs0)) = t (homLmjOrbit g))
    (hj : (∀ y, j y = -Real.log (homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0))⁻¹ y)) ∨
      ∀ y, j y = Real.log (homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0)) y)) :
    (homLmjMaxMeasure μ).map t ≠
      (homLmjMaxMeasure μ).withDensity fun y => ENNReal.ofReal (Real.exp (j y)) := by
  intro h
  obtain ⟨A, hA, h0, h1, hy⟩ := hom_lmj_test_set μ hs hs0
  have h2 : t = homLmjMove (homLmjDiag (inv_ne_zero hs0)) := by
    funext y
    obtain ⟨g, rfl⟩ := hom_lmj_orbit_surjective y
    rw [← ht, hom_lmj_orbit_mul]
  have h3 := hom_lmj_map (homLmjFrames (hom_lmj_max_norm (K := K)) μ) (homLmjDiag (inv_ne_zero hs0))
  rw [hom_lmj_line_measure] at h3
  have h4 := hom_lmj_abs_one_lt hs
  have h5 : 0 < homLmjAbs s ^ 2 := by positivity
  have h6 := hom_lmj_density_eq hA h0 h1 (h3.symm.trans (h2 ▸ h))
    (a := ENNReal.ofReal (homLmjAbs s ^ 2)) (b := ENNReal.ofReal (homLmjAbs s ^ 2)⁻¹)
    (fun y hyA => congrArg ENNReal.ofReal (hy y hyA).1) (fun y hyA => by
      rcases hj with hj | hj
      · rw [hj, (hy y hyA).1, Real.exp_neg, Real.exp_log h5]
      · rw [hj, (hy y hyA).2, Real.exp_log (inv_pos.mpr h5)])
  rw [ENNReal.ofReal_eq_ofReal_iff h5.le (inv_pos.mpr h5).le] at h6
  have h7 : 1 < homLmjAbs s ^ 2 := one_lt_pow₀ h4 two_ne_zero
  have h8 := inv_lt_one_of_one_lt₀ h7
  linarith

/-- **Reversed sign.** The law fails for −h_z, so the exponent is not log ‖e_z·g‖. -/
theorem hom_lmj_reversed_sign : ¬ HomRhdMetric (homLmjOrbit (K := K))
    (fun g => -(2 * Real.log (homLmjMax (g.1 1 0, g.1 1 1)))) (homLmjMaxMeasure μ) := by
  intro h
  obtain ⟨s, hs⟩ := NormedField.exists_one_lt_norm K
  have hs0 : s ≠ 0 := norm_pos_iff.mp (one_pos.trans hs)
  obtain ⟨t, j, -, -, ht, hj, h1⟩ := h (homLmjDiag (inv_ne_zero hs0))
  rw [hom_lmj_orbit_surjective.range_eq, Measure.restrict_univ] at h1
  refine hom_lmj_test μ hs hs0 ht (Or.inl fun y => ?_) h1
  obtain ⟨g, rfl⟩ := hom_lmj_orbit_surjective y
  have h2 := hom_lmj_log (μ := μ) (homLmjFrames (hom_lmj_max_norm (K := K)) μ)
    (homLmjDiag (inv_ne_zero hs0)) g
  rw [hom_lmj_line_height, hom_lmj_line_height] at h2
  change Real.log (homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0))⁻¹
    (homLmjOrbit g)) = _ at h2
  rw [hj, h2]
  ring

/-- **Reversed inverse.** The law fails with x in place of x⁻¹ in the density, that is, with
exp(h_z(g) − h_z(g x)) for the image under right translation by x. -/
theorem hom_lmj_reversed_inverse : ¬ ∀ x : SpecialLinearGroup (Fin 2) K,
    ∃ (t : HomLmjLine K → HomLmjLine K) (j : HomLmjLine K → ℝ), Measurable t ∧ Measurable j ∧
      (∀ g, homLmjOrbit (g * x) = t (homLmjOrbit g)) ∧
      (∀ g, j (homLmjOrbit g) = 2 * Real.log (homLmjMax (g.1 1 0, g.1 1 1)) -
        2 * Real.log (homLmjMax ((g * x).1 1 0, (g * x).1 1 1))) ∧
      (homLmjMaxMeasure μ).map t =
        (homLmjMaxMeasure μ).withDensity fun y => ENNReal.ofReal (Real.exp (j y)) := by
  intro h
  obtain ⟨s, hs⟩ := NormedField.exists_one_lt_norm K
  have hs0 : s ≠ 0 := norm_pos_iff.mp (one_pos.trans hs)
  obtain ⟨t, j, -, -, ht, hj, h1⟩ := h (homLmjDiag (inv_ne_zero hs0))
  refine hom_lmj_test μ hs hs0 ht (Or.inr fun y => ?_) h1
  obtain ⟨g, rfl⟩ := hom_lmj_orbit_surjective y
  have h2 := hom_lmj_log (μ := μ) (homLmjFrames (hom_lmj_max_norm (K := K)) μ)
    (homLmjDiag (inv_ne_zero hs0))⁻¹ g
  rw [hom_lmj_line_height, hom_lmj_line_height, inv_inv] at h2
  change Real.log (homLmjRatio hom_lmj_max_norm (homLmjDiag (inv_ne_zero hs0))
    (homLmjOrbit g)) = _ at h2
  rw [hj, h2]

end Tests

end Manin
