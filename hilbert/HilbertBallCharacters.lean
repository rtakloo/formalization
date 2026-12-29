import HilbertResidueBalls

/-! §23. Exact Fourier transform of an additive ball at a finite place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

theorem unit_radius : (μv).real (Metric.closedBall (0:K) 1) = 1 := by
  rw [← integral_ball,measureReal_def,unit_mass,ENNReal.toReal_one]

theorem small_radius : (μv).real (Metric.closedBall (0:K) q⁻¹) = q⁻¹ := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hh := residue_volume w 1 one_ne_zero
  rw [norm_one,unit_radius,one_mul] at hh
  exact mul_left_cancel₀ hq.ne' (hh.symm.trans (mul_inv_cancel₀ hq.ne').symm)

theorem large_radius (d : ℕ) : (μv).real (Metric.closedBall (0:K) (q^d)) = q^d := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  induction d with
  | zero => rw [pow_zero,unit_radius]
  | succ d ih =>
    obtain ⟨p,hp⟩ := completion_generator w.maximalIdeal
    have he : ‖(p:K)⁻¹^(d+1)‖ = q^(d+1) := by
      rw [norm_pow,norm_inv,prime_norm _ _ hp,inv_inv]
    have hn : (p:K)⁻¹^(d+1) ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ (pow_pos hq _).ne')
    have hh := residue_volume w _ hn
    rwa [he,pow_succ,mul_assoc,mul_inv_cancel₀ hq.ne',mul_one,ih,mul_comm q] at hh

theorem radius_jump (x : K) (d : ℕ) (hx : q^d < ‖x‖) : q^(d+1) ≤ ‖x‖ := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp : 0 < ‖x‖ := (pow_pos hq d).trans hx
  obtain ⟨p,he⟩ := completion_generator w.maximalIdeal
  have h : ‖(p:K)⁻¹^d / x‖ < 1 := by
    rwa [norm_div,norm_pow,norm_inv,prime_norm _ _ he,inv_inv,div_lt_iff₀ hp,one_mul]
  rw [norm_residue,norm_div,norm_pow,norm_inv,prime_norm _ _ he,inv_inv,
    div_le_iff₀ hp,le_inv_mul_iff₀ hq] at h
  rw [pow_succ']; exact h

theorem ball_constant (f : K → ℂ) (r : ℝ) (hc : ∀ x, ‖x‖ ≤ r → f x = 1) :
    (∫ x in Metric.closedBall (0:K) r, f x ∂μv) =
      ((μv).real (Metric.closedBall (0:K) r):ℂ) := by
  rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    (g:=fun _ => 1) (fun x hx => hc x (by simpa [Metric.mem_closedBall] using hx)),
    setIntegral_const,Complex.real_smul,mul_one]

theorem ball_cancel (f : K → ℂ) (hf : ∀ x y, f (x+y) = f x * f y)
    (r : ℝ) (hc : ∃ y, ‖y‖ ≤ r ∧ f y ≠ 1) :
    ∫ x in Metric.closedBall (0:K) r, f x ∂μv = 0 := by
  obtain ⟨y,hy,hn⟩ := hc
  let B := Metric.closedBall (0:K) r
  let g := B.indicator f
  have he (x : K) : x+y ∈ B ↔ x ∈ B := by
    simp only [B,Metric.mem_closedBall,dist_zero_right]
    refine ⟨fun h => ?_,fun h => (IsUltrametricDist.norm_add_le_max x y).trans (max_le h hy)⟩
    have H := (IsUltrametricDist.norm_add_le_max (x+y) (-y)).trans
      (max_le h (by rwa [norm_neg]))
    simpa using H
  have hg (x) : g (x+y) = f y * g x := by
    by_cases hx : x ∈ B
    · simp only [g,Set.indicator_of_mem ((he _).mpr hx),Set.indicator_of_mem hx,hf,mul_comm]
    simp only [g,Set.indicator_of_not_mem (mt (he _).mp hx),Set.indicator_of_not_mem hx,mul_zero]
  have H := integral_add_right_eq_self (μ:=μv) g y
  simp only [hg,integral_const_mul] at H
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
  exact (mul_eq_zero.mp (show (f y-1) * (∫ x, g x ∂μv) = 0 by
    rw [sub_mul,H,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end QuadraticTwists.Hilbert.Hecke
