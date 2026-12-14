import QuadraticTwists.PartialTransform
import QuadraticTwists.Chirp
import QuadraticTwists.SaddleSum
import QuadraticTwists.ShortArc

/-! # Fourier analysis of the quadratic coordinate in §6
The two transform conventions differ in sign and in normalization.
Only general Fourier results are supplied as hypotheses.
-/
noncomputable section
namespace QuadraticTwists.Active
open Real MeasureTheory Set Saddle
open scoped ContDiff

structure Fourier : Prop where
  inverse : ∀ g : ℝ → ℂ, Continuous g → Integrable g → Integrable (fourier g) →
    InversePair (fourier g) g
  fresnel : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∀ σ a : ℝ, σ = 1 ∨ σ = -1 → 0 < a →
    (∫ h, g h * wave (-σ*a*h^2)) = wave (-σ*π/4) * ((√(π/a):ℝ):ℂ) *
      (∫ y, hat g y * wave (σ*y^2/(4*a)))

structure FresnelData (E : ℝ) (f : ℝ → ℝ → ℂ) (σ U ν d : ℝ) : Prop where
  decay : ∀ s : ℝ, ‖fourier (radial f σ U) s‖ ≤ E/√U/(1+|s|)^18
  inv : InversePair (fourier (radial f σ U)) (radial f σ U)
  gaussian : radial f σ U (ν/d) = wave (-σ*π/4) * ((SaddleSum.radial d U ν:ℝ):ℂ) *
    (∫ s : ℝ, hat (f (ν/d)) s * wave (σ*s^2/(4*U*(ν/d))))
  inversion : (∫ s : ℝ, hat (f (ν/d)) s) = f (ν/d) 0
  fourier : Integrable (hat (f (ν/d)))
  second : Integrable (fun s : ℝ => ‖hat (f (ν/d)) s‖*s^2)
  moment_bound : (∫ s : ℝ, ‖hat (f (ν/d)) s‖*s^2) ≤ E
  fourier_moment : (∫ s : ℝ, ‖hat (f (ν/d)) s‖*s^2) ≤ 4*(ν/d)*E


variable {D P : ℕ → ℕ → ℝ} {f : ℝ → ℝ → ℂ} {R σ U ν d : ℝ}

theorem SmoothFamily.continuous (hf : SmoothFamily f D R) :
    Continuous (Function.uncurry f) := by
  obtain ⟨F,rfl,h,_⟩ := hf
  exact h 0 0

theorem SmoothFamily.support (hf : SmoothFamily f D R) :
    ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R := by
  obtain ⟨F,rfl,_,h,_⟩ := hf
  exact h 0 0

theorem SmoothFamily.smooth (hf : SmoothFamily f D R) (w : ℝ) :
    ContDiff ℝ ∞ (f w) := by
  obtain ⟨F,rfl,_,_,_,h,_⟩ := hf
  have hi (j : ℕ) : iteratedDeriv j (F 0 0 w) = F 0 j w := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun x => (h 0 j w x).deriv
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [hi]
  exact fun x => (h 0 j w x).differentiableAt

theorem SmoothFamily.compact (hf : SmoothFamily f D R) (w : ℝ) :
    HasCompactSupport (f w) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -R) (b := R)) (fun _ hh => abs_le.mp (hf.support _ _ hh).2.2)

theorem SmoothFamily.gaussian (hf : SmoothFamily f D R) (H : Fourier)
    (hσ : σ = 1 ∨ σ = -1) (hU : 0 < U) {w : ℝ} (hw : 0 < w) :
    radial f σ U w = wave (-σ*π/4) * ((√(π/(U*w)):ℝ):ℂ) *
      (∫ s : ℝ, hat (f w) s * wave (σ*s^2/(4*U*w))) := by
  unfold radial
  simpa only [← mul_assoc] using H.fresnel (f w) (hf.smooth w) (hf.compact w) σ (U*w)
    hσ (mul_pos hU hw)

theorem invert_hat (H : Fourier) {g : ℝ → ℂ} (hc : Continuous g)
    (hi : Integrable g) (hh : Integrable (hat g)) :
    (∫ s, hat g s) = g 0 := by
  have hp : ((2*π:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : fourier g = fun s => ((2*π:ℝ):ℂ) * hat g (-s) := by
    funext s
    rw [hat,neg_neg,mul_inv_cancel_left₀ hp]
  have ht : Integrable (fourier g) := by rw [he]; exact hh.comp_neg.const_mul _
  have hv := H.inverse g hc hi ht 0
  simp only [neg_zero,zero_mul,show wave 0 = 1 by simp [wave],one_mul] at hv
  rw [he,integral_const_mul,integral_neg_eq_self] at hv
  exact mul_left_cancel₀ hp hv

theorem Rapid.hat_bound (h : Rapid f P) (w : ℝ) :
    Integrable (hat (f w)) ∧ Integrable (fun s : ℝ => ‖hat (f w) s‖ * s^2) ∧
    (∫ s : ℝ, ‖hat (f w) s‖ * s^2) ≤ |P 0 4| * π := by
  obtain ⟨G,e,hc,_,_,hg⟩ := h
  have cont : Continuous (hat (f w)) := by
    change Continuous ((fun x => hat (f x)) w)
    rw [← e]
    exact (hc 0).comp (continuous_const.prodMk continuous_id)
  have hb (s : ℝ) : ‖hat (f w) s‖ ≤ |P 0 4|/(1+|s|)^(2+2:ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [e] using (hg 0 4 w s).trans (le_abs_self _)
  have he := abs_nonneg (P 0 4)
  have ht := integrable_inv_one_add_sq.const_mul |P 0 4|
  have hu (s : ℝ) : ‖hat (f w) s‖ * s^2 ≤ |P 0 4| * (1+s^2)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (ShortArc.major (j:=2) he hb s) (sq_nonneg _)).trans ?_
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs s,abs_nonneg s]) he
  have hi : Integrable (fun s : ℝ => ‖hat (f w) s‖ * s^2) := by
    refine ht.mono' ((show Continuous (fun s : ℝ => ‖hat (f w) s‖ * s^2) by fun_prop).aestronglyMeasurable) (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hu s
  refine ⟨ShortArc.integrable_transform (j:=2) cont he hb,hi,(integral_mono hi ht hu).trans_eq ?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_sq]


/-- Pull the complete square factor and U^(-1/2) outside the
w-integral. Only the positive half-line contributes. -/
theorem scale_chirp (hf : SmoothFamily f D R) (H : Fourier)
    (hσ : σ = 1 ∨ σ = -1) (hU : 0 < U) (s : ℝ) :
    fourier (radial f σ U) s =
      ((√U:ℂ)⁻¹ * wave (-σ*π/4)) *
        ∫ w in Ioi (0:ℝ), ((√(π/w):ℝ):ℂ) *
          (∫ y, hat (f w) y * wave (σ/(4*U)*y^2/w)) * wave (w*s) := by
  have hi : (∫ w in Ioi (0:ℝ), radial f σ U w * wave (w*s)) =
      fourier (radial f σ U) s := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => ?_)
    have hz : radial f σ U w = 0 := by
      by_contra h
      exact hw ((by norm_num : (0:ℝ) < 1/2).trans_le (radial_support hf.support σ U h).1)
    rw [hz,zero_mul]
  rw [← hi,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun w hw => ?_)
  have hw' : 0 < w := hw
  have hv (y : ℝ) : σ*y^2/(4*U*w) = σ/(4*U)*y^2/w := by field_simp
  have he : √(π/(U*w)) = √(π/w)/√U := by
    rw [show π/(U*w) = (π/w)/U by rw [div_div,mul_comm w U], Real.sqrt_div (by positivity)]
  rw [hf.gaussian H hσ hU hw',he,Complex.ofReal_div]
  simp_rw [hv]
  ring

theorem Rapid.moment (h : Rapid f P) {w E : ℝ} (hw : 0 < w) (he : |P 0 4| * π ≤ E) :
    (∫ s : ℝ, ‖hat (f w) s‖ * s^2) ≤ 4*w*E := by
  have hp : 0 ≤ E := le_trans (by positivity) he
  by_cases hl : 1/2 ≤ w
  · exact ((h.hat_bound w).2.2.trans he).trans (le_mul_of_one_le_left hp (by linarith))
  obtain ⟨G,e,_,hs,_⟩ := h
  have hz (s : ℝ) : hat (f w) s = 0 := by
    by_contra h'
    exact hl (hs 0 w s (by rwa [e])).1
  simp only [hz,norm_zero,zero_mul,integral_zero]
  positivity


theorem uniform_chirp (H : Fourier) (D P : ℕ → ℕ → ℝ) (R : ℝ) (j : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ f, SmoothFamily f D R → Rapid f P → ∀ σ U : ℝ,
      σ = 1 ∨ σ = -1 → 1 ≤ U → ∀ s : ℝ,
      ‖fourier (radial f σ U) s‖ ≤ E/√U/(1+|s|)^j := by
  obtain ⟨E,hE,h⟩ := Chirp.decay P j
  refine ⟨E,hE,?_⟩
  intro f hf hr σ U hσ hU s
  have hp := zero_lt_one.trans_le hU
  obtain ⟨G,he,hc,hs,hd,hg⟩ := hr
  have hb : |σ/(4*U)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*U),div_le_iff₀ (by positivity)]
    rcases hσ with rfl|rfl <;> norm_num <;> linarith
  have hu := h G hc hs hd hg _ hb s
  rw [he] at hu
  rw [scale_chirp hf H hσ hp,norm_mul,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < √U),wave_norm,mul_one]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (√U)⁻¹)).trans_eq ?_
  ring

/-- Uniform control for every smooth family with fixed derivative bounds
and support radius. The constant precedes the signs and all frequencies. -/
theorem fresnel (H : Fourier) (D : ℕ → ℕ → ℝ) (R : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ f, SmoothFamily f D R → ∀ σ U ν d : ℝ,
      σ = 1 ∨ σ = -1 → 1 ≤ U → 0 < ν → 0 < d → FresnelData E f σ U ν d := by
  obtain ⟨P,hP⟩ := partial_transform D R
  obtain ⟨B,hB,h⟩ := uniform_chirp H D P R 18
  let E := B + |P 0 4| * π
  have he : 0 < E := by unfold E; positivity
  have ht : |P 0 4| * π ≤ E := le_add_of_nonneg_left hB.le
  refine ⟨E,he,?_⟩
  intro f hf σ U ν d hσ hU hν hd
  have hp := zero_lt_one.trans_le hU
  have hw : 0 < ν/d := by positivity
  have hr := hP f hf
  have hs (s : ℝ) : ‖fourier (radial f σ U) s‖ ≤ E/√U/(1+|s|)^18 :=
    (h f hf hr σ U hσ hU s).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ |P 0 4| * π))
        (by positivity)) (by positivity))
  have hi := radial_integrable hf.continuous hf.support σ U
  have hi' := ShortArc.integrable_transform (j:=16) (fourier_continuous hi)
    (by positivity : 0 ≤ E/√U) hs
  obtain ⟨ha,hb,hc⟩ := hr.hat_bound (ν/d)
  refine ⟨hs,H.inverse _ (radial_continuous hf.continuous hf.support σ U) hi hi',
    ?_,?_,ha,hb,hc.trans ht,hr.moment hw ht⟩
  · rw [hf.gaussian H hσ hp hw, SaddleSum.radial,show π/(U*(ν/d)) = π*d/(U*ν) by field_simp]
  · have hh := (hf.smooth (ν/d)).continuous
    exact invert_hat H hh (hh.integrable_of_hasCompactSupport (hf.compact _)) ha

end QuadraticTwists.Active
