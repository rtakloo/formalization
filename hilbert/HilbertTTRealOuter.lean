import HilbertTTRealDiagonal
import HilbertTTLineProduct

/-! §27, v1 lines 6037–6058. Both signs on each real unit group.
The outer integral is iterated, in the order a then b. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1400000

theorem tt_real_reflect {h : ℕ} (hh : 2 ≤ h) (t a b : ℝ) :
    ttRealKernel h t (-a) (-b) = conj (ttRealKernel h t a b) := by
  by_cases hd : 0 < a*b*(1-t)
  · rw [tt_real_kernel_pos hh (show 0 < -a * -b * (1-t) by simpa),
      tt_real_kernel_pos hh hd]
    simp only [neg_mul_neg,map_div₀,map_pow,map_neg,conj_ofReal,(tt_real_beta_props hh).2,
      map_add,map_sub,map_mul,conj_I,ofReal_neg]
    rw [show I - -(b:ℂ) + -(a:ℂ)*(t+I * -(b:ℂ)) =
      -(-I-b+(a:ℂ)*(t+ -I*b)) by ring,Even.neg_pow (even_two_mul h)]
  rw [tt_real_kernel_zero h (show -a * -b * (1-t) ≤ 0 by simpa using le_of_not_gt hd),
    tt_real_kernel_zero h (le_of_not_gt hd),map_zero]

local instance : BorelSpace ℝˣ := by
  constructor
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℝ) = borel ℝˣ
  rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
    ← (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.eq_induced]

variable (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
include hρ

theorem tt_real_density (g : ℝ → ℂ) :
    (∫ a : ℝˣ, g a.val ∂ρ) = ∫ x : ℝ, g x / ↑|x| := by
  rw [mixed_real_unit_window_unique ρ hρ]
  let f := fun y : ℝ => ENNReal.ofReal (|y|⁻¹)
  have hm : Measurable f := by unfold f; fun_prop
  have ht : ∀ᵐ y : ℝ ∂volume, f y < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [← mixed_real_val_embedding.integral_map (μ := mixedRealUnitsMeasure) g,
    mixed_real_units_map,integral_withDensity_eq_integral_toReal_smul hm ht]
  simp_rw [show ∀ y : ℝ, (f y).toReal = |y|⁻¹ from fun y =>
    ENNReal.toReal_ofReal (by positivity),Complex.real_smul,ofReal_inv,div_eq_mul_inv,mul_comm]

def ttRealSlice (μ : Measure ℝˣ) (h : ℕ) (t b : ℝ) :=
  ∫ a : ℝˣ, ttRealKernel h t a.val b ∂μ

theorem tt_real_slice {h : ℕ} (hh : 2 ≤ h) {t b : ℝ} (ht : t ≠ 1) (hb : 0 < b) :
    ttRealSlice ρ h t b = ((↑(1-t):ℂ) / (↑(1+t) + I * (↑(b-t/b) : ℂ)))^h := by
  let σ := (1-t)/|1-t|
  let u := Units.mk0 σ (div_ne_zero (sub_ne_zero.mpr ht.symm) (abs_ne_zero.mpr (sub_ne_zero.mpr ht.symm)))
  rw [ttRealSlice,← integral_mul_left_eq_self (μ:=ρ) (fun a : ℝˣ => ttRealKernel h t a.val b) u]
  change (∫ a : ℝˣ, ttRealKernel h t (σ*a.val) b ∂ρ) = _
  rw [tt_real_density ρ hρ (fun x => ttRealKernel h t (σ*x) b),
    ← (tt_real_inner hh ht hb).2,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx),abs_of_pos hx]
  rw [indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from hx)]
  have hd : σ*x*b*(1-t) ≤ 0 := by
    rw [show σ*x*b*(1-t) = σ*(1-t)*b*x by ring,show σ*(1-t) = _ from tt_sign_identity ht]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hx)
  rw [tt_real_kernel_zero h hd,zero_div]

omit hρ in
theorem tt_real_slice_neg {h : ℕ} (hh : 2 ≤ h) (t b : ℝ) :
    ttRealSlice ρ h t (-b) = conj (ttRealSlice ρ h t b) := by
  rw [ttRealSlice,← integral_mul_left_eq_self (μ:=ρ)
    (fun a : ℝˣ => ttRealKernel h t a.val (-b)) (-1)]
  simp only [Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul,tt_real_reflect hh,
    integral_conj,ttRealSlice]

omit hρ in
theorem tt_real_split (g : ℝ → ℂ) (hz : g 0 = 0) (hs : ∀ x, g (-x) = conj (g x)) :
    (∫ x : ℝ, g x) = (∫ x in Ioi (0:ℝ), g x) + conj (∫ x in Ioi (0:ℝ), g x) := by
  let p := (Ioi (0:ℝ)).indicator g
  let q := fun x => conj (p (-x))
  have he : g = fun x => p x + q x := by
    funext x
    rcases lt_trichotomy x 0 with h|rfl|h
    · simp [p,q,h,not_lt.mpr h.le,hs]
    · simp [p,q,hz]
    simp [p,q,h,not_lt.mpr h.le]
  have hq : (∫ x, q x) = conj (∫ x, p x) := by
    unfold q
    rw [integral_conj,integral_neg_eq_self]
  rw [← integral_indicator measurableSet_Ioi,← hq]
  by_cases h : Integrable g
  · have hp : Integrable p := h.indicator measurableSet_Ioi
    have hi : Integrable q := by
      have e : q = fun x => g x - p x := by
        funext x
        rw [congrFun he x,add_sub_cancel_left]
      rw [e]
      exact h.sub hp
    exact (congrArg (fun f : ℝ → ℂ => ∫ x, f x) he).trans (integral_add hp hi)
  have hp : (∫ x, p x) = 0 := by
    by_contra hn
    have hi := Integrable.of_integral_ne_zero hn
    have hj := Integrable.of_integral_ne_zero (hq.trans_ne (by simpa using hn))
    exact h (he.symm ▸ hi.add hj)
  rw [integral_undef h,hq,hp,map_zero,zero_add]

omit hρ in
theorem tt_real_log_change (g : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioi (0:ℝ), g x / ↑|x|) = ∫ s : ℝ, g (r * Real.exp s) := by
  let f := fun s => r*Real.exp s
  have hd : ∀ s ∈ univ, HasDerivWithinAt f (f s) univ s :=
    fun s _ => ((Real.hasDerivAt_exp s).const_mul r).hasDerivWithinAt
  have hi : InjOn f univ := fun _ _ _ _ e =>
    Real.exp_injective (mul_left_cancel₀ hr.ne' e)
  have hp (s) : 0 < f s := mul_pos hr (Real.exp_pos _)
  have he : f '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s,_,rfl⟩
      exact hp s
    intro hx
    exact ⟨Real.log (x/r),mem_univ _,by
      unfold f
      rw [Real.exp_log (div_pos (mem_Ioi.mp hx) hr),mul_div_cancel₀ _ hr.ne']⟩
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi
    (fun x => g x / ↑|x|)
  rw [he,setIntegral_univ] at e
  rw [e]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [real_smul,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (abs_ne_zero.mpr (hp s).ne'))]

theorem tt_real_outer {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : t ≠ 1) (ht0 : t ≠ 0) :
    (∫ b : ℝˣ, ttRealSlice ρ h t b.val ∂ρ) = ttLinePair h t := by
  have hr := Real.sqrt_pos.mpr (abs_pos.mpr ht0)
  have he : (∫ x in Ioi (0:ℝ), ttRealSlice ρ h t x / ↑|x|) = ttOriginalLine h t := by
    rw [tt_real_log_change _ hr,ttOriginalLine]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => tt_real_slice ρ hρ hh ht (mul_pos hr (Real.exp_pos s))
  rw [tt_real_density ρ hρ,tt_real_split _ (by simp) (by
    intro x
    simp only [tt_real_slice_neg ρ hh,abs_neg,map_div₀,conj_ofReal]),he,ttLinePair]

theorem tt_real_iterated {h : ℕ} (hh : 2 ≤ h) {t : ℝ} (ht : t ≠ 1) (ht0 : t ≠ 0) :
    (∫ b : ℝˣ, ∫ a : ℝˣ, realProjector (2*h-1) (ttRegularMatrix t (a,b)) ∂ρ ∂ρ) /
      (∫ y : ℝˣ, realProjector (2*h-1) !![y.val,0;0,1] ∂ρ) = ttLinePair h t := by
  have e := tt_real_outer ρ hρ hh ht ht0
  unfold ttRealSlice at e
  simp only [tt_real_kernel_units h t (Prod.mk _ _),integral_conj,integral_div] at e
  rw [(tt_real_diagonal ρ hρ hh).2]
  have e' := congrArg (starRingEnd ℂ) e
  simpa [ttLinePair,add_comm] using e'

end QuadraticTwists.Hilbert.Hecke
