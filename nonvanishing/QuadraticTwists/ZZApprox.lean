import Mathlib.Topology.ContinuousMap.Weierstrass
import QuadraticTwists.ZPolynomialMoments

/-! # Removing the endpoint cutoff in the limiting functionals of §21.2

Each smooth profile agrees with its smooth truncation up to a short interval at
the right endpoint. All integrals below are Lebesgue integrals. Control
of the arithmetic samples, including a possible atom at the endpoint,
requires a separate estimate. For a profile continuous only on [0,a],
Weierstrass approximation supplies globally smooth profiles.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Filter Topology MeasureTheory
open scoped ContDiff

def taperWidth (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

theorem taperWidth_pos (l : ℕ) : 0 < taperWidth l := by
  unfold taperWidth
  positivity

theorem taperWidth_top : Tendsto taperWidth atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def tapered (a : ℝ) (g : ℝ → ℝ) (l : ℕ) (x : ℝ) :=
  Rank.Legendre.cut a (a - taperWidth l) x * g x

variable {a x : ℝ} {g f : ℝ → ℝ}

theorem tapered_test (ha : 0 < a) (hg : ContDiff ℝ ∞ g) (l : ℕ) :
    Rank.Test a (tapered a g l) := by
  have hb := sub_lt_self a (taperWidth_pos l)
  refine ⟨(Rank.Legendre.cut_smooth _ _).mul hg, max 0 ((a + (a - taperWidth l))/2),
    max_lt ha (by linarith), fun x hx => ?_⟩
  rw [tapered, Rank.Legendre.cut_right hb ((le_max_right _ _).trans hx), zero_mul]

theorem tapered_abs (a : ℝ) (g : ℝ → ℝ) (l : ℕ) (x : ℝ) :
    |tapered a g l x| ≤ |g x| := by
  rw [tapered, Rank.Legendre.cut, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem tapered_eq (g : ℝ → ℝ) (l : ℕ) (hx : x ≤ a - taperWidth l) :
    tapered a g l x = g x := by
  rw [tapered, Rank.Legendre.cut_left (sub_lt_self a (taperWidth_pos l)) hx, one_mul]

/-- On [0,a] only a uniform bound on the rows and convergence away from a
are needed. Taking a primitive preserves both properties. -/
private structure SmoothRows (a : ℝ) (G : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ∀ l, ContDiff ℝ ∞ (G l)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ l x, x ∈ Set.Icc (0 : ℝ) a → |G l x| ≤ C
  limit : ∀ x, x ∈ Set.Ico (0 : ℝ) a → Tendsto (fun l => G l x) atTop (𝓝 (g x))

namespace SmoothRows
variable {G F : ℕ → ℝ → ℝ}

private theorem of_taper (ha : 0 < a) (hg : ContDiff ℝ ∞ g) :
    SmoothRows a (tapered a g) g := by
  refine ⟨fun l => (tapered_test ha hg l).1, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine ⟨|C|, abs_nonneg _, fun l x hx => (tapered_abs a g l x).trans ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC x hx).trans (le_abs_self C)
  · intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [taperWidth_top.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with l hl
    exact (tapered_eq g l (show x ≤ a - taperWidth l by linarith)).symm

private theorem const (a c : ℝ) :
    SmoothRows a (fun _ _ => c) (fun _ => c) :=
  ⟨fun _ => contDiff_const, ⟨|c|, abs_nonneg _, fun _ _ _ => le_rfl⟩,
   fun _ _ => tendsto_const_nhds⟩

private theorem add (h : SmoothRows a G g) (k : SmoothRows a F f) :
    SmoothRows a (fun l x => G l x + F l x) (fun x => g x + f x) := by
  obtain ⟨C, hC, hc⟩ := h.bound
  obtain ⟨D, hD, hd⟩ := k.bound
  exact ⟨fun l => (h.smooth l).add (k.smooth l),
    ⟨C+D, add_nonneg hC hD, fun l x hx =>
      (abs_add_le _ _).trans (add_le_add (hc l x hx) (hd l x hx))⟩,
    fun x hx => (h.limit x hx).add (k.limit x hx)⟩

private theorem sub (h : SmoothRows a G g) (k : SmoothRows a F f) :
    SmoothRows a (fun l x => G l x - F l x) (fun x => g x - f x) := by
  obtain ⟨C, hC, hc⟩ := h.bound
  obtain ⟨D, hD, hd⟩ := k.bound
  exact ⟨fun l => (h.smooth l).sub (k.smooth l),
    ⟨C+D, add_nonneg hC hD, fun l x hx =>
      (abs_sub _ _).trans (add_le_add (hc l x hx) (hd l x hx))⟩,
    fun x hx => (h.limit x hx).sub (k.limit x hx)⟩

private theorem mul (h : SmoothRows a G g) (k : SmoothRows a F f) :
    SmoothRows a (fun l x => G l x * F l x) (fun x => g x * f x) := by
  obtain ⟨C, hC, hc⟩ := h.bound
  obtain ⟨D, hD, hd⟩ := k.bound
  refine ⟨fun l => (h.smooth l).mul (k.smooth l),
    ⟨C*D, mul_nonneg hC hD, fun l x hx => ?_⟩,
    fun x hx => (h.limit x hx).mul (k.limit x hx)⟩
  rw [abs_mul]
  exact mul_le_mul (hc l x hx) (hd l x hx) (abs_nonneg _) hC

private theorem integral (h : SmoothRows a G g) (hx : x ∈ Set.Icc (0:ℝ) a) :
    Tendsto (fun l => ∫ y in x..a, G l y) atTop (𝓝 (∫ y in x..a, g y)) := by
  obtain ⟨C, _, hc⟩ := h.bound
  simp only [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun l => (h.smooth l).continuous.aestronglyMeasurable)
    (integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)) ?_ ?_
  · intro l
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.norm_eq_abs]
    exact hc l y ⟨hx.1.trans hy.1.le, hy.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact h.limit y ⟨hx.1.trans hy.1.le, hy.2⟩

private theorem primitive (h : SmoothRows a G g) (ha : 0 < a) :
    SmoothRows a (fun l => Rank.J a (G l)) (Rank.J a g) := by
  obtain ⟨C, hC, hc⟩ := h.bound
  refine ⟨fun l => Rank.j_smooth (h.smooth l) a,
    ⟨C*a, mul_nonneg hC ha.le, fun l x hx => ?_⟩,
    fun _ hx => h.integral ⟨hx.1, hx.2.le⟩⟩
  rw [Rank.J, ← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hx.1) hC
  · intro t ht
    rw [Set.uIoc_of_le hx.2] at ht
    rw [Real.norm_eq_abs]
    exact hc l t ⟨hx.1.trans ht.1.le, ht.2⟩

private theorem source (h : SmoothRows a G g) (ha : 0 < a) (m : ℕ) :
    Tendsto (fun l => DiffTrace.sourceTest a (G l) m)
      atTop (𝓝 (DiffTrace.sourceTest a g m)) := by
  exact (((SmoothRows.const a ((0:ℝ)^m)).mul h).sub
    ((SmoothRows.const a ((m:ℝ)*0^(m-1))).mul (h.primitive ha))).integral ⟨le_rfl, ha.le⟩

open Residue in
private theorem coeff (u : SmoothRows a G g) (v : SmoothRows a F f) (ha : 0 < a)
    (m n : ℕ) :
    Tendsto (fun l => DiffTrace.coeffTest a (G l) (F l) m n)
      atTop (𝓝 (DiffTrace.coeffTest a g f m n)) := by
  have h := u.primitive ha
  have j := h.primitive ha
  have r := v.primitive ha
  have k := r.primitive ha
  let Q := DiffTrace.power m n
  have b₀ := (u.mul v).mul (SmoothRows.const a (Q 0 0))
  have b₁ := ((u.mul r).add (h.mul v)).mul (SmoothRows.const a (dx Q 0 0 + dy Q 0 0))
  have b₂ := (h.mul r).mul (SmoothRows.const a (dx (dx Q) 0 0 + dy (dy Q) 0 0))
  have b₃ := (((u.mul k).add (j.mul v)).add (((SmoothRows.const a 2).mul h).mul r)).mul
    (SmoothRows.const a (dx (dy Q) 0 0))
  have b₄ := ((h.mul k).add (j.mul r)).mul
    (SmoothRows.const a (dx (dx (dy Q)) 0 0 + dx (dy (dy Q)) 0 0))
  have b₅ := (j.mul k).mul (SmoothRows.const a (dx (dx (dy (dy Q))) 0 0))
  exact (((((b₀.add b₁).add b₂).add b₃).add b₄).add b₅).integral ⟨le_rfl, ha.le⟩

end SmoothRows

theorem tapered_source (ha : 0 < a) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    Tendsto (fun l => DiffTrace.sourceTest a (tapered a g l) m)
      atTop (𝓝 (DiffTrace.sourceTest a g m)) :=
  (SmoothRows.of_taper ha hg).source ha m

theorem tapered_coeff (ha : 0 < a) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (m n : ℕ) :
    Tendsto (fun l => DiffTrace.coeffTest a (tapered a g l) (tapered a f l) m n)
      atTop (𝓝 (DiffTrace.coeffTest a g f m n)) :=
  (SmoothRows.of_taper ha hg).coeff (SmoothRows.of_taper ha hf) ha m n

open scoped Classical in
/-- Uniform polynomial approximation on the closed interval. -/
def nearby (a : ℝ) (g : ℝ → ℝ) (l : ℕ) : ℝ → ℝ :=
  if h : 0 < a ∧ ContinuousOn g (Set.Icc 0 a) then
    (Classical.choose (exists_polynomial_near_of_continuousOn 0 a g h.2 _ (taperWidth_pos l))).eval
  else fun _ => 0

private theorem polynomial_smooth (p : Polynomial ℝ) : ContDiff ℝ ∞ p.eval := by
  change ContDiff ℝ ∞ (fun x => p.eval x)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

theorem nearby_smooth (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a)) (l : ℕ) :
    ContDiff ℝ ∞ (nearby a g l) := by
  rw [nearby, dif_pos (show 0 < a ∧ ContinuousOn g (Set.Icc 0 a) from ⟨ha,hg⟩)]
  exact polynomial_smooth _

theorem nearby_error (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a)) (l : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 a) : |g x - nearby a g l x| ≤ taperWidth l := by
  rw [nearby, dif_pos (show 0 < a ∧ ContinuousOn g (Set.Icc 0 a) from ⟨ha,hg⟩), abs_sub_comm]
  exact (Classical.choose_spec
    (exists_polynomial_near_of_continuousOn 0 a g hg _ (taperWidth_pos l)) x hx).le

private theorem SmoothRows.of_nearby (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a)) :
    SmoothRows a (nearby a g) g := by
  refine ⟨nearby_smooth ha hg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine ⟨|C| + 1, by positivity, fun l x hx => ?_⟩
    have hl : taperWidth l ≤ 1 := div_le_self zero_le_one
      (by linarith [Nat.cast_nonneg (α := ℝ) l])
    have h₁ : |g x| ≤ |C| := by
      rw [← Real.norm_eq_abs]
      exact (hC x hx).trans (le_abs_self _)
    have h₂ := (nearby_error ha hg l hx).trans hl
    calc
      _ = |g x - (g x - nearby a g l x)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  · intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) taperWidth_top
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact nearby_error ha hg l ⟨hx.1, hx.2.le⟩

theorem nearby_source (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a)) (m : ℕ) :
    Tendsto (fun l => DiffTrace.sourceTest a (nearby a g l) m)
      atTop (𝓝 (DiffTrace.sourceTest a g m)) :=
  (SmoothRows.of_nearby ha hg).source ha m

theorem nearby_coeff (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a))
    (hf : ContinuousOn f (Set.Icc 0 a)) (m n : ℕ) :
    Tendsto (fun l => DiffTrace.coeffTest a (nearby a g l) (nearby a f l) m n)
      atTop (𝓝 (DiffTrace.coeffTest a g f m n)) :=
  (SmoothRows.of_nearby ha hg).coeff (SmoothRows.of_nearby ha hf) ha m n

theorem nearby_polyM (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a))
    (s : Finset ℕ) (r : ℕ → ℝ) :
    Tendsto (fun l => polyM a s r (nearby a g l)) atTop (𝓝 (polyM a s r g)) := by
  have h := (SmoothRows.of_nearby ha hg).primitive ha
  have hx : (0:ℝ) ∈ Set.Ico 0 a := ⟨le_rfl, ha⟩
  exact ((h.limit 0 hx).const_mul (∑ j ∈ s, r j)).add
    (((h.primitive ha).limit 0 hx).const_mul (∑ j ∈ s, r j * j))

/- Integrating out the polynomial variable leaves four fixed constants.
This separates the two interval integrals without a uniformity assumption
on derivatives of the polynomial approximants. -/
private def bracket (A B : ℝ → ℝ) : ℝ := ∫ y in (0:ℝ)..1, A y * B y

private theorem integral_bilinear {A B C D : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) (hD : Continuous D) (u h v k : ℝ) :
    (∫ y in (0:ℝ)..1, (u * A y - h * B y) * (v * C y - k * D y)) =
      u*v * bracket A C - u*k * bracket A D - (h*v * bracket B C - h*k * bracket B D) := by
  have iAC := ((continuous_const (y := u*v)).mul (hA.mul hC)).intervalIntegrable (μ := volume) 0 1
  have iAD := ((continuous_const (y := u*k)).mul (hA.mul hD)).intervalIntegrable (μ := volume) 0 1
  have iBC := ((continuous_const (y := h*v)).mul (hB.mul hC)).intervalIntegrable (μ := volume) 0 1
  have iBD := ((continuous_const (y := h*k)).mul (hB.mul hD)).intervalIntegrable (μ := volume) 0 1
  calc
    _ = ∫ y in (0:ℝ)..1, (u*v * (A y * C y) - u*k * (A y * D y)) -
        (h*v * (B y * C y) - h*k * (B y * D y)) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (iAC.sub iAD) (iBC.sub iBD),
        intervalIntegral.integral_sub iAC iAD, intervalIntegral.integral_sub iBC iBD]
      simp only [intervalIntegral.integral_const_mul, bracket]

private def valuePoly (s : Finset ℕ) (r : ℕ → ℝ) (y : ℝ) := ∑ j ∈ s, r j * y^j
private def secondPoly (s : Finset ℕ) (r : ℕ → ℝ) (y : ℝ) :=
  ∑ j ∈ s, r j * j * ((j-1 : ℕ) : ℝ) * y^(j-2)

private theorem valuePoly_cont (s : Finset ℕ) (r : ℕ → ℝ) : Continuous (valuePoly s r) := by
  unfold valuePoly
  exact continuous_finset_sum _ fun _ _ => by fun_prop

private theorem secondPoly_cont (s : Finset ℕ) (r : ℕ → ℝ) : Continuous (secondPoly s r) := by
  unfold secondPoly
  exact continuous_finset_sum _ fun _ _ => by fun_prop

private theorem inner_formula (a : ℝ) (s : Finset ℕ) (r t : ℕ → ℝ) (g f : ℝ → ℝ) :
    Rank.inner a (polyE a s r g) (polyE a s t f) =
      ∫ x in (0:ℝ)..a,
        g x * f x * bracket (valuePoly s r) (valuePoly s t) -
          g x * Rank.J a (Rank.J a f) x * bracket (valuePoly s r) (secondPoly s t) -
          (Rank.J a (Rank.J a g) x * f x * bracket (secondPoly s r) (valuePoly s t) -
            Rank.J a (Rank.J a g) x * Rank.J a (Rank.J a f) x *
              bracket (secondPoly s r) (secondPoly s t)) := by
  unfold Rank.inner
  apply intervalIntegral.integral_congr
  intro x _
  simp only [polyE_formula]
  exact integral_bilinear (valuePoly_cont s r) (secondPoly_cont s r)
    (valuePoly_cont s t) (secondPoly_cont s t) (g x) (Rank.J a (Rank.J a g) x)
      (f x) (Rank.J a (Rank.J a f) x)

theorem nearby_inner (ha : 0 < a) (hg : ContinuousOn g (Set.Icc 0 a))
    (hf : ContinuousOn f (Set.Icc 0 a)) (s : Finset ℕ) (r t : ℕ → ℝ) :
    Tendsto (fun l => Rank.inner a (polyE a s r (nearby a g l)) (polyE a s t (nearby a f l)))
      atTop (𝓝 (Rank.inner a (polyE a s r g) (polyE a s t f))) := by
  simp only [inner_formula]
  have u := SmoothRows.of_nearby ha hg
  have v := SmoothRows.of_nearby ha hf
  have h := (u.primitive ha).primitive ha
  have k := (v.primitive ha).primitive ha
  have z₀ := (u.mul v).mul (SmoothRows.const a (bracket (valuePoly s r) (valuePoly s t)))
  have z₁ := (u.mul k).mul (SmoothRows.const a (bracket (valuePoly s r) (secondPoly s t)))
  have z₂ := (h.mul v).mul (SmoothRows.const a (bracket (secondPoly s r) (valuePoly s t)))
  have z₃ := (h.mul k).mul (SmoothRows.const a (bracket (secondPoly s r) (secondPoly s t)))
  exact ((z₀.sub z₁).sub (z₂.sub z₃)).integral ⟨le_rfl, ha.le⟩

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
