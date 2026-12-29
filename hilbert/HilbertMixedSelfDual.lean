import HilbertMixedTraceExact
import HilbertMaskInversion

/-! §§24–25, v1 lines 5405–5414, 5669–5678. Fourier inversion for
every locally constant compactly supported function with the exact
trace character and differentScale. Adapt HilbertMaskInversion by
proving support of the full transform before the Fubini step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μv" => localHaar w.maximalIdeal
local notation "d" => localExponent (differentIdeal ℤ (𝓞 F)) w
local notation "χ" => mixedTraceChar w
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_trace_support (f : K → ℂ) (r : ℕ)
    (hr : ∀ x y, ‖y‖ ≤ (q^r)⁻¹ → f (x+y) = f x) (y : K)
    (hy : q^(d+r) < ‖y‖) : inverseMask w χ f y = 0 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp := (pow_pos hq _).trans hy
  obtain ⟨z,hz,hne⟩ := (mixed_trace_exact w).witness
  let a := -(z/y)
  have ha : ‖a‖ ≤ (q^r)⁻¹ := by
    rw [show a = -(z/y) from rfl,norm_neg,norm_div,div_le_iff₀ hp,le_inv_mul_iff₀ (pow_pos hq r)]
    refine (mul_le_mul_of_nonneg_left hz (pow_pos hq r).le).trans ?_
    rw [← pow_add,show r+(d+1) = d+r+1 by omega]
    exact radius_jump w y _ hy
  have e (u : K) : f (u+a) * χ (-(u+a)*y) = f u * χ (-u*y) * χ z := by
    rw [hr u a ha,neg_add,add_mul,mixed_trace_char_add,
      show -a*y = z by rw [show a = -(z/y) from rfl,neg_neg,div_mul_cancel₀ _ (norm_pos_iff.mp hp)],
      mul_assoc]
  have h := integral_add_right_eq_self (μ:=μv) (fun u => f u * χ (-u*y)) a
  simp only [e,integral_mul_const] at h
  exact (mul_eq_zero.mp (show inverseMask w χ f y * (χ z-1) = 0 by
    rw [mul_sub,mul_one,inverseMask,h,sub_self])).resolve_right (sub_ne_zero.mpr hne)

theorem mixed_trace_inner (f : K → ℂ) (r : ℕ)
    (hr : ∀ x y, ‖y‖ ≤ (q^r)⁻¹ → f (x+y) = f x) (x : K) :
    (∫ u, f u * (∫ y in Metric.closedBall (0:K) (q^(d+r)), χ ((x-u)*y) ∂μv) ∂μv) =
      (↑(q^d):ℂ) * f x := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hb (z : K) :
      (∫ y in Metric.closedBall (0:K) (q^(d+r)), χ (z*y) ∂μv) =
        if ‖z‖ ≤ (q^r)⁻¹ then (↑(q^(d+r)):ℂ) else 0 := by
    have hj : q^d < ‖z‖ * q^(d+r) → q^(d+1) ≤ ‖z‖*q^(d+r) := by
      obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
      simpa only [norm_mul,norm_pow,norm_inv,prime_norm _ _ hp,inv_inv] using
        radius_jump w (z*((p:K)⁻¹)^(d+r)) d
    rw [ball_fourier w (mixed_trace_exact w) z _ hj,large_radius]
    have he : ‖z‖ * q^(d+r) ≤ q^d ↔ ‖z‖ ≤ (q^r)⁻¹ := by
      rw [pow_add,mul_left_comm,mul_le_iff_le_one_right (pow_pos hq d),← one_div,
        le_div_iff₀ (pow_pos hq r)]
    simp only [he]
  rw [← integral_add_left_eq_self _ x]
  let B := Metric.closedBall (0:K) (q^r)⁻¹
  have he (v : K) : f (x+v) * (∫ y in Metric.closedBall (0:K) (q^(d+r)), χ ((x-(x+v))*y) ∂μv) =
      B.indicator (fun _ => f x * (↑(q^(d+r)):ℂ)) v := by
    simp only [hb,show x-(x+v) = -v by abel,norm_neg,B,Set.indicator,
      Metric.mem_closedBall,dist_zero_right]
    split
    · rename_i hv
      rw [hr _ _ hv]
    rw [mul_zero]
  simp_rw [he]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet,setIntegral_const,
    Complex.real_smul,tiny_radius,Complex.ofReal_inv,pow_add,Complex.ofReal_mul]
  have hz : (↑(q^r):ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq r).ne'
  rw [show f x * ((↑(q^d):ℂ) * (↑(q^r):ℂ)) = (↑(q^r):ℂ) * ((↑(q^d):ℂ) * f x) by ring,inv_mul_cancel_left₀ hz]

theorem mixed_trace_inversion (f : K → ℂ) (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) (x : K) :
    (∫ y, inverseMask w χ f y * χ (x*y) ∂μv) = (↑(q^d):ℂ) * f x := by
  obtain ⟨r,hr⟩ := uniform_mask w f hf hc
  let B := Metric.closedBall (0:K) (q^(d+r))
  haveI : IsFiniteMeasure ((μv).restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨hψ,hn⟩ := conductor_character w (mixed_trace_exact w)
  have hi : Integrable (Function.uncurry fun y u => f u * χ ((x-u)*y))
      (((μv).restrict B).prod μv) := by
    have hi := (integrable_const (μ:=(μv).restrict B) (1:ℂ)).mul_prod
      (hf.continuous.integrable_of_hasCompactSupport (μ:=μv) hc)
    have he : Continuous (Function.uncurry fun y u => f u * χ ((x-u)*y)) :=
      (hf.continuous.comp continuous_snd).mul (hψ.comp
        ((continuous_const.sub continuous_snd).mul continuous_fst))
    exact hi.mono he.aestronglyMeasurable (Eventually.of_forall fun z => by
      simp [Function.uncurry,norm_mul,hn])
  have he (y) : inverseMask w χ f y * χ (x*y) =
      B.indicator (fun t => ∫ u, f u * χ ((x-u)*t) ∂μv) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy,inverseMask,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with u
      rw [mul_assoc,← mixed_trace_char_add,← add_mul,neg_add_eq_sub]
    rw [Set.indicator_of_not_mem hy,mixed_trace_support w f r hr y
      (by simpa [B,Metric.mem_closedBall] using hy),zero_mul]
  simp_rw [he]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet,integral_integral_swap hi]
  simp_rw [integral_const_mul]
  exact mixed_trace_inner w f r hr x

theorem mixed_self_dual (f : K → ℂ) (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) (x : K) :
    let μ := differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w • μv
    (∫ y, (∫ u, f u * χ (-u*y) ∂μ) * χ (x*y) ∂μ) = f x := by
  dsimp only
  simp_rw [integral_smul_measure,Complex.real_smul]
  simp_rw [mul_assoc (↑(differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w).toReal : ℂ)]
  rw [integral_const_mul]
  have h := mixed_trace_inversion w f hf hc x
  unfold inverseMask at h
  rw [h,differentScale,ENNReal.toReal_ofReal (by positivity)]
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hs : ((Real.sqrt (q^d))⁻¹)^2 * q^d = 1 := by
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (pow_pos hq _).ne']
  rw [← mul_assoc,← mul_assoc,← sq,← Complex.ofReal_pow,← Complex.ofReal_mul,hs,
    Complex.ofReal_one,one_mul]

variable [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F

theorem mixed_global_trace (j : InfinitePlace F) :
    let ψ : A → ℂ := mixedDomainChar mixedTraceChar
    (∀ x y, ψ (x+y) = ψ x * ψ y) ∧
    (∀ x : F, ψ (algebraMap F A x) = 1) ∧
    (∃ y, ψ y ≠ 1) ∧ (∀ x, ‖ψ x‖ = 1) ∧
    (∀ x y : A, ψ (x-y) = ψ x * star (ψ y)) := by
  intro ψ
  obtain ⟨E,hE,_⟩ := ideal_places (trace_different_nonzero F)
  have ha := conductor_add E mixedTraceChar _ mixed_trace_exact hE ψ (fun _ => rfl)
  have h0 : ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
  obtain ⟨hne,hu⟩ := product_character j E ψ mixedTraceChar h0
    (fun v => (conductor_character v (mixed_trace_exact v)).2)
    (fun v _ y hy => mixed_trace_char_one v y ((completion_le _ _).mpr hy)) (fun _ => rfl)
  refine ⟨ha,mixed_trace_diagonal,hne,hu,fun x y => ?_⟩
  rw [sub_eq_add_neg,ha]
  have h := ha (-y) y
  rw [neg_add_cancel,h0] at h
  have hy : ψ y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  congr 1
  apply mul_right_cancel₀ hy
  rw [← h,Complex.star_def,Complex.conj_mul',hu]
  norm_num

end QuadraticTwists.Hilbert.Hecke
