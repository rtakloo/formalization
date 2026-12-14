import QuadraticTwists.ActiveBasic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Uniform partial Fourier transform estimates for §6
Each parameter derivative is transformed separately. Integration by parts
in the other coordinate gives the seminorms with no loss at frequency zero.
-/
noncomputable section
namespace QuadraticTwists.Active
open Real MeasureTheory Filter Set Topology Saddle

namespace Partial

abbrev Family := ℕ → ℕ → ℝ → ℝ → ℂ

structure Test (F : Family) (D : ℕ → ℕ → ℝ) (R : ℝ) : Prop where
  cont : ∀ i j, Continuous (Function.uncurry (F i j))
  supp : ∀ i j w h, F i j w h ≠ 0 → (1/2:ℝ) ≤ w ∧ w ≤ 2 ∧ |h| ≤ R
  first : ∀ i j w h, HasDerivAt (fun x => F i j x h) (F (i+1) j w h) w
  second : ∀ i j w h, HasDerivAt (F i j w) (F i (j+1) w h) h
  estimate : ∀ i j w h, ‖F i j w h‖ ≤ D i j

variable {F : Family} {D : ℕ → ℕ → ℝ} {R : ℝ}

def elem (F : Family) (i j : ℕ) (y w h : ℝ) :=
  F i j w h * wave (h*y)

theorem Test.out (T : Test F D R) (i j : ℕ) (w : ℝ) {h : ℝ} (hh : h ∉ Icc (-R) R) :
    F i j w h = 0 := by_contra fun hn => hh (abs_le.mp (T.supp i j w h hn).2.2)

theorem Test.compact (T : Test F D R) (i j : ℕ) (w : ℝ) :
    HasCompactSupport (F i j w) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) (fun h hh => abs_le.mp (T.supp i j w h hh).2.2)

theorem Test.elem_int (T : Test F D R) (i j : ℕ) (y w : ℝ) : Integrable (elem F i j y w) := by
  have hc : Continuous (F i j w) := (T.cont i j).comp (continuous_const.prodMk continuous_id)
  have he : Continuous (elem F i j y w) := hc.mul (by unfold wave; fun_prop)
  exact he.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -R) (b:=R))
      (fun h hh => abs_le.mp (T.supp i j w h (left_ne_zero_of_mul hh)).2.2))

theorem Test.deriv (T : Test F D R) (i j : ℕ) (w y : ℝ) :
    HasDerivAt (fun x => fourier (F i j x) y) (fourier (F (i+1) j w) y) w := by
  let B := (Icc (-R) R).indicator (fun _ : ℝ => D (i+1) j)
  have hi : Integrable B := by
    unfold B
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuousOn_const.integrableOn_Icc
  have hb (h x : ℝ) (_ : x ∈ Metric.ball w 1) : ‖elem F (i+1) j y x h‖ ≤ B h := by
    by_cases hh : h ∈ Icc (-R) R
    · rw [elem,norm_mul,wave_norm,mul_one,show B h = D (i+1) j from indicator_of_mem hh _]
      exact T.estimate _ _ _ _
    · rw [elem,T.out _ _ _ hh,zero_mul,norm_zero,show B h = 0 from indicator_of_not_mem hh _]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := elem F i j y) (F' := elem F (i+1) j y) (x₀ := w)
    (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun x => (T.elem_int i j y x).aestronglyMeasurable)
    (T.elem_int i j y w) (T.elem_int (i+1) j y w).aestronglyMeasurable
    (Eventually.of_forall hb) hi
    (Eventually.of_forall fun h x _ => (T.first i j x h).mul_const (wave (h*y)))).2

theorem Test.joint (T : Test F D R) (i j : ℕ) :
    Continuous (fun p : ℝ × ℝ => fourier (F i j p.1) (-p.2)) := by
  let g := fun (p : ℝ × ℝ) (h : ℝ) => F i j p.1 h * wave (h*(-p.2))
  have hg : Continuous (Function.uncurry g) :=
    ((T.cont i j).comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (by unfold wave; fun_prop)
  have he : (fun p : ℝ × ℝ => fourier (F i j p.1) (-p.2)) =
      (fun p => ∫ h in Icc (-R) R, g p h) := by
    funext p
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun h hh => ?_)).symm
    simp [g,T.out i j _ hh]
  rw [he]
  exact continuous_parametric_integral_of_continuous hg isCompact_Icc

theorem Test.ibp (T : Test F D R) (i j : ℕ) (w y : ℝ) :
    fourier (F i j w) y * ((y:ℂ)*Complex.I) = -fourier (F i (j+1) w) y := by
  let f := F i j w
  let g := fun h : ℝ => wave (h*y)
  let g' := fun h => g h * ((y:ℂ)*Complex.I)
  have hg (h : ℝ) : HasDerivAt g (g' h) h := by
    simpa [g,g',wave] using
      (((hasDerivAt_id' h).mul_const y).ofReal_comp.mul_const Complex.I).cexp
  have hb : Tendsto (f * g) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-R)] with h hh
    rw [Pi.mul_apply,show f h = 0 from T.out i j w (fun h₀ => not_le.mpr hh h₀.1),zero_mul]
  have ht : Tendsto (f * g) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with h hh
    rw [Pi.mul_apply,show f h = 0 from T.out i j w (fun h₀ => not_le.mpr hh h₀.2),zero_mul]
  have he : f * g' = fun h => elem F i j y w h * ((y:ℂ)*Complex.I) := by
    funext h
    simp only [f,g,g',Pi.mul_apply,elem,mul_assoc]
  have hi : Integrable (f * g') := by
    rw [he]
    exact (T.elem_int i j y w).mul_const _
  have e := integral_mul_deriv_eq_deriv_mul (T.second i j w) hg hi (T.elem_int i (j+1) y w) hb ht
  change (∫ h : ℝ, (f*g') h) = 0-0 - _ at e
  rw [he,sub_self,zero_sub,integral_mul_const] at e
  exact e

def cost (D : ℕ → ℕ → ℝ) (R : ℝ) (i : ℕ) : ℕ → ℕ → ℝ
  | j, 0 => D i j * max (R - -R) 0
  | j, m+1 => cost D R i j m + cost D R i (j+1) m

theorem Test.bound (T : Test F D R) (i j m : ℕ) (w y : ℝ) :
    ‖fourier (F i j w) y‖ * (1+|y|)^m ≤ cost D R i j m := by
  induction m generalizing j with
  | zero =>
    have hv (h : ℝ) (hh : h ∉ Icc (-R) R) : elem F i j y w h = 0 := by
      rw [elem,T.out i j w hh,zero_mul]
    have hu (h : ℝ) (_ : h ∈ Icc (-R) R) : ‖elem F i j y w h‖ ≤ D i j := by
      rw [elem,norm_mul,wave_norm,mul_one]
      exact T.estimate i j w h
    rw [pow_zero,mul_one,cost]
    change ‖∫ h, elem F i j y w h‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hv]
    exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hu).trans_eq
      (by rw [Real.volume_real_Icc])
  | succ m ih =>
    have he := congrArg norm (T.ibp i j w y)
    rw [norm_mul,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at he
    rw [cost,pow_succ' _ m,← mul_assoc,mul_add,mul_one,he,add_mul]
    exact add_le_add (ih j) (ih (j+1))

end Partial

theorem partial_transform : ∀ (D : ℕ → ℕ → ℝ) (R : ℝ),
    ∃ P : ℕ → ℕ → ℝ, ∀ f, SmoothFamily f D R → Rapid f P := by
  intro D R
  let c := ((2*π:ℝ):ℂ)⁻¹
  refine ⟨fun i m => ‖c‖ * Partial.cost D R i 0 m,?_⟩
  intro f hf
  obtain ⟨F,rfl,hc,hs,h₁,h₂,hb⟩ := hf
  have T : Partial.Test F D R := ⟨hc,hs,h₁,h₂,hb⟩
  refine ⟨fun i w => hat (F i 0 w), rfl,?_,?_,?_,?_⟩
  · intro n
    exact continuous_const.mul (T.joint n 0)
  · intro n w y h
    by_contra hn
    have hz (x : ℝ) : F n 0 w x = 0 := by
      by_contra hh
      exact hn ⟨(hs n 0 w x hh).1,(hs n 0 w x hh).2.1⟩
    exact h (by simp [hat,fourier,hz])
  · intro n w y
    exact (T.deriv n 0 w (-y)).const_mul c
  · intro n m w y
    change ‖hat (F n 0 w) y‖ * (1+|y|)^m ≤ _
    rw [hat,norm_mul,mul_assoc]
    simpa only [abs_neg] using
      (mul_le_mul_of_nonneg_left (T.bound n 0 m w (-y)) (norm_nonneg c))

end QuadraticTwists.Active
