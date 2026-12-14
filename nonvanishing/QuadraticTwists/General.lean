import QuadraticTwists.Overlap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The intersection lemma on general probability spaces

This second proof of (13.1) uses two pointwise supporting inequalities.
It allows a different underlying space in every row and any positive
third-norm bound C. No subsequence extraction or exchange of limits.
-/
open MeasureTheory Filter Topology Real
noncomputable section
namespace QuadraticTwists.General

structure Experiment where
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  x : Ω → ℝ
  y : Ω → ℝ
  t : Ω → ℝ
  mx : Measurable x
  my : Measurable y
  xx : Integrable (fun i => x i ^ 2) μ
  yy : Integrable (fun i => y i ^ 2) μ
  xy : Integrable (fun i => x i * y i) μ
  err : Integrable (fun i => (x i + y i - t i)^2) μ
  third : Integrable (fun i => |t i|^3) μ

attribute [local instance] Experiment.space Experiment.probability

namespace Experiment
variable (r : Experiment)

def good (a : ℝ) : Set r.Ω := {i | a ≤ min |r.x i| |r.y i|}
def mass (a : ℝ) := r.μ.real (r.good a)
def size := 1 + (∫ i, r.x i ^ 2 ∂r.μ) + ∫ i, r.y i ^ 2 ∂r.μ
def mixed := ∫ i, r.x i * r.y i ∂r.μ
def residual := ∫ i, (r.x i + r.y i - r.t i)^2 ∂r.μ
def cube := ∫ i, |r.t i|^3 ∂r.μ

theorem mass_anti : Antitone r.mass := by
  intro a b hab
  exact measureReal_mono (fun _ hi => hab.trans hi)

theorem mass_nonneg (a : ℝ) : 0 ≤ r.mass a := measureReal_nonneg
theorem mass_le (a : ℝ) : r.mass a ≤ 1 :=
  (measureReal_mono (μ := r.μ) (Set.subset_univ (r.good a))).trans_eq
    measureReal_univ_eq_one

private theorem majorant {x y t a z u p : ℝ} (ha : 0 ≤ a) (hz : 0 < z)
    (hu : 0 < u) (hp : p = if a ≤ min |x| |y| then 1 else 0) :
    4 * (x*y) ≤ 4*a*(1 + x^2 + y^2) + (1+z)*(x+y-t)^2 +
      (1+1/z) * (2/(3*u)*|t|^3 + u^2/3*p) := by
  have all : 0 ≤ 4*a*(1+x^2+y^2) := by positivity
  rw [hp]
  split_ifs with h
  · have hu' : t^2 ≤ 2/(3*u)*|t|^3 + u^2/3*1 := by
      have h₁ := mul_nonneg (sq_nonneg (|t|-u)) (show 0 ≤ 2*|t|+u by positivity)
      rw [← sq_abs t]
      field_simp
      rw [le_div_iff₀ (by positivity), ← sq_abs t]
      linarith only [h₁]
    have hz' : (x+y)^2 ≤ (1+z)*(x+y-t)^2 + (1+1/z)*t^2 := by
      field_simp
      rw [le_div_iff₀ hz]
      linarith only [sq_nonneg (z*(x+y-t)-t)]
    linarith only [all, hz', sq_nonneg (x-y),
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ 1+1/z by positivity)]
  · have small : x*y ≤ a*(1+x^2+y^2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      rcases min_lt_iff.mp (lt_of_not_ge h) with h₁|h₂
      · refine (mul_le_mul_of_nonneg_right h₁.le (abs_nonneg _)).trans ?_
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith only [sq_abs y, sq_nonneg (|y|-1), sq_nonneg x, sq_nonneg y]
      · rw [mul_comm]
        refine (mul_le_mul_of_nonneg_right h₂.le (abs_nonneg _)).trans ?_
        apply mul_le_mul_of_nonneg_left _ ha
        nlinarith only [sq_abs x, sq_nonneg (|x|-1), sq_nonneg x, sq_nonneg y]
    have h₁ : 0 ≤ (1+z)*(x+y-t)^2 := by positivity
    have h₂ : 0 ≤ (1+1/z) * (2/(3*u)*|t|^3 + u^2/3*0) := by
      simp only [mul_zero, add_zero]
      positivity
    linarith only [h₁,h₂,small]

theorem estimate {a z u : ℝ} (ha : 0 ≤ a) (hz : 0 < z) (hu : 0 < u) :
    4*r.mixed ≤ 4*a*r.size + (1+z)*r.residual +
       (1+1/z) * (2/(3*u)*r.cube + u^2/3*r.mass a) := by
  have hs : MeasurableSet (r.good a) :=
    measurableSet_le measurable_const
      ((continuous_abs.measurable.comp r.mx).min (continuous_abs.measurable.comp r.my))
  have hi : Integrable ((r.good a).indicator (1 : r.Ω → ℝ)) r.μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h0 := (integrable_const (μ := r.μ) (1:ℝ)).add r.xx
  have h1 := (h0.add r.yy).const_mul (4*a)
  have h2 := r.err.const_mul (1+z)
  have h3 := r.third.const_mul (2/(3*u))
  have h4 := hi.const_mul (u^2/3)
  have h5 := (h3.add h4).const_mul (1+1/z)
  have h := integral_mono (r.xy.const_mul 4) ((h1.add h2).add h5) (by
    intro i
    apply majorant ha hz hu
    rfl)
  rw [integral_const_mul, integral_add' (h1.add h2) h5,
    integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add' h3 h4, integral_const_mul, integral_const_mul, integral_indicator_one hs,
    integral_add' h0 r.yy, integral_add' (integrable_const _) r.xx, integral_const,
    measureReal_univ_eq_one, one_smul] at h
  exact h

end Experiment

/-- Trial values of the two parameters in the pointwise majorant. -/
private theorem optimal {D C q : ℝ} (hD : 0 < D) (hC : 0 < C) (hq : 0 < q) :
    let z := C*q/D
    let u := C/q^2
    (1+z)*D^2 + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) = (D+C*q)^2 := by
  dsimp
  field_simp
  ring

/-- As in §13, the second moments are bounded, the mixed moment tends
to one, and the mean square error converges to d. We use the cubed
form of the L³ bound, permitting an upper envelope converging to C³. -/
structure Estimates (R : ℕ → Experiment) (d C : ℝ) : Prop where
  size : ∃ B, ∀ᶠ k in atTop, (R k).size ≤ B
  mixed : Tendsto (fun k => (R k).mixed) atTop (𝓝 1)
  residual : Tendsto (fun k => (R k).residual) atTop (𝓝 d)
  cube : ∃ U : ℕ → ℝ, Tendsto U atTop (𝓝 (C^3)) ∧
    ∀ᶠ k in atTop, (R k).cube ≤ U k

variable {R : ℕ → Experiment} {C d : ℝ}

theorem threshold (H : Estimates R d C) (hd : 0 < d) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (h : √d + C*q < 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, q^6 < (R k).mass a := by
  let z := C*q/√d
  let u := C/q^2
  have hz : 0 < z := by unfold z; positivity
  have hu : 0 < u := by unfold u; positivity
  have gap : (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) < 4 := by
    have hs := optimal (Real.sqrt_pos_of_pos hd) hC hq
    dsimp only at hs
    rw [Real.sq_sqrt hd.le] at hs
    apply hs.trans_lt
    nlinarith only [h,show (0:ℝ) ≤ √d + C*q by positivity]
  obtain ⟨B,hB⟩ := H.size
  obtain ⟨U,hU,hU'⟩ := H.cube
  have ha' : Tendsto (fun a : ℝ => 4*a*B + (1+z)*d +
      (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6)) (𝓝[>] 0)
      (𝓝 (4*0*B + (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6))) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact (((hi.const_mul 4).mul_const B).add_const _).add_const _
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha₁⟩ := (hp.and (ha'.eventually_lt_const
    (show 4*0*B + (1+z)*d + (1+1/z) * (2/(3*u)*C^3 + u^2/3*q^6) < 4 by
      simpa using gap))).exists
  have ev : ∀ᶠ k in atTop, 4*a*B + (1+z)*(R k).residual +
      (1+1/z) * (2/(3*u)*U k + u^2/3*q^6) < 4*(R k).mixed := by
    apply (((H.residual.const_mul (1+z)).const_add (4*a*B)).add
      (((hU.const_mul (2/(3*u))).add_const (u^2/3*q^6)).const_mul (1+1/z))).eventually_lt
      (H.mixed.const_mul 4)
    simpa using ha₁
  refine ⟨a,ha,?_⟩
  filter_upwards [ev,hB,hU'] with k hk hbk huk
  apply lt_of_not_ge
  intro hm
  have hi := (R k).estimate ha.le hz hu
  exact not_le_of_gt hk (hi.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hbk (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left huk (by positivity))
        (mul_le_mul_of_nonneg_left hm (by positivity))) (by positivity))))

def lower (R : ℕ → Experiment) (a : ℝ) :=
  liminf (fun k => (R k).mass a) atTop

/-- Equation (13.1) for varying probability spaces and arbitrary C > 0.
The article sets C = 10 and d = 2/θ - 2c. -/
theorem intersection_limit (H : Estimates R d C) (hd : 0 < d) (hd' : d < 4)
    (hC : 0 < C) :
    ∃ L, Tendsto (lower R) (𝓝[>] 0) (𝓝 L) ∧ ((2 - √d)/C)^6 ≤ L := by
  have ha : Antitone (lower R) := by
    intro a b hab
    exact liminf_le_liminf (Eventually.of_forall fun k => (R k).mass_anti hab)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).mass_nonneg b))
      (isBoundedUnder_of_eventually_le
        (Eventually.of_forall fun k => (R k).mass_le a)).isCoboundedUnder_ge
  refine ⟨_,ha.tendsto_nhdsGT 0,?_⟩
  have hb : BddAbove (lower R '' Set.Ioi 0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    apply liminf_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => (R k).mass_nonneg a))
    intro b h
    obtain ⟨k,hk⟩ := h.exists
    exact hk.trans ((R k).mass_le a)
  let Q := (2-√d)/C
  have hQ : 0 < Q := div_pos (by nlinarith [sq_sqrt hd.le]) hC
  have hlim : Tendsto (fun q : ℝ => q^6) (𝓝[<] Q) (𝓝 (Q^6)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow 6
  apply le_of_tendsto hlim
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] Q, q < Q := self_mem_nhdsWithin
  have hpos : ∀ᶠ q : ℝ in 𝓝[<] Q, 0 < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hQ)
  filter_upwards [hlt,hpos] with q hq hq'
  have h : √d + C*q < 2 := by linarith only [(lt_div_iff₀ hC).mp hq]
  obtain ⟨a,ha',he⟩ := threshold H hd hC hq' h
  have ht : q^6 ≤ lower R a :=
    mass_liminf (fun k => (R k).mass_nonneg a) (fun k => (R k).mass_le a)
      (he.mono fun _ hk => hk.le)
  exact ht.trans (le_csSup hb ⟨a,ha',rfl⟩)

end QuadraticTwists.General
