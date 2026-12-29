import HilbertTTComplexBeta
import HilbertProjectorPhase
import HilbertTTRegularChange

/-! §27, v1 lines 6004–6019 and 6037–6058. Use the stated diagonal
value and the conjugate of the normalized projector. The inner
integration variable x = |a| has density 1/x on the positive ray. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex Set
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

def ttRealMass (h : ℕ) : ℂ :=
  (↑(2*h-1:ℕ):ℂ)/(4*Real.pi) * 2^(2*h) * betaIntegral h h

def ttRealKernel (h : ℕ) (t a b : ℝ) :=
  conj (realProjector (2*h-1) !![a*b,a*t;b,1] / ttRealMass h)

theorem tt_real_kernel_units (h : ℕ) (t : ℝ) (p : ℝˣ × ℝˣ) :
    ttRealKernel h t p.1 p.2 =
      conj (realProjector (2*h-1) (ttRegularMatrix t p) / ttRealMass h) := rfl

theorem tt_real_beta_props {h : ℕ} (hh : 2 ≤ h) :
    betaIntegral h h ≠ 0 ∧ conj (betaIntegral h h) = betaIntegral h h := by
  have hp : 0 < (h:ℂ).re := by simp; omega
  have hn := Gamma_ne_zero_of_re_pos hp
  have he := Gamma_mul_Gamma_eq_betaIntegral hp hp
  have hd : Gamma (h+h:ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [add_re]; positivity)
  rw [show betaIntegral h h = Gamma h * Gamma h / Gamma (h+h:ℂ) by
    rw [he,mul_div_cancel_left₀ _ hd]]
  exact ⟨div_ne_zero (mul_ne_zero hn hn) hd,by simp [← Gamma_conj]⟩

theorem tt_real_det (a b t : ℝ) :
    (!![a*b,a*t;b,1] : Matrix (Fin 2) (Fin 2) ℝ).det = a*b*(1-t) := by
  simp [Matrix.det_fin_two]
  ring

theorem tt_real_kernel_zero (h : ℕ) {t a b : ℝ} (hd : a*b*(1-t) ≤ 0) :
    ttRealKernel h t a b = 0 := by
  rw [ttRealKernel,realProjector,tt_real_det,if_neg (not_lt.mpr hd),zero_div,map_zero]

theorem tt_real_kernel_pos {h : ℕ} (hh : 2 ≤ h) {t a b : ℝ} (hd : 0 < a*b*(1-t)) :
    ttRealKernel h t a b =
      (-(↑(a*b*(1-t)):ℂ))^h / betaIntegral h h /
      (I-b+(a:ℂ)*(t+I*b))^(2*h) := by
  have hπ : (↑Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn : (↑(2*h-1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : (↑(2*h-1:ℕ):ℂ)/(4*Real.pi) * 2^(2*h) ≠ 0 :=
    mul_ne_zero (div_ne_zero hn (mul_ne_zero (by norm_num) hπ)) (by norm_num)
  rw [ttRealKernel,realProjector,tt_real_det,if_pos hd,show 2*h-1+1 = 2*h by omega,
    ttRealMass]
  simp only [map_div₀,map_mul,map_pow,map_ofNat,map_natCast,conj_I,conj_ofReal,map_add,
    map_neg,(tt_real_beta_props hh).2,Matrix.cons_val_zero,Matrix.cons_val_one,ofReal_one]
  simp only [show (!![a*b,a*t;b,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = a*t from rfl,
    show (!![a*b,a*t;b,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = b from rfl,
    show (!![a*b,a*t;b,1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a*b from rfl,
    show (!![a*b,a*t;b,1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 from rfl,ofReal_one]
  rw [show -(↑(a*t):ℂ)+b + -I * (↑(a*b)+1) = -(I-b+(a:ℂ)*(t+I*b)) by push_cast; ring,
    Even.neg_pow (even_two_mul h),mul_pow (2:ℂ),Even.neg_pow (even_two_mul h),
    pow_mul I,I_sq,pow_mul (↑(Real.sqrt (a*b*(1-t))):ℂ),← ofReal_pow,Real.sq_sqrt hd.le]
  rw [← mul_assoc _ (2^(2*h):ℂ),mul_assoc _ ((-1:ℂ)^h),← mul_pow,neg_one_mul,
    div_right_comm,mul_div_mul_left _ _ hc]

theorem tt_sign_identity {t : ℝ} (ht : t ≠ 1) :
    (1-t)/|1-t| *(1-t) = |1-t| := by
  rw [div_mul_eq_mul_div,← sq,← sq_abs,sq,mul_div_cancel_right₀ _
    (abs_ne_zero.mpr (sub_ne_zero.mpr ht.symm))]

theorem tt_real_ray {h : ℕ} (hh : 2 ≤ h) {t b x : ℝ} (ht : t ≠ 1) (hb : 0 < b) (hx : 0 < x) :
    let σ := (1-t)/|1-t|
    ttRealKernel h t (-σ*x) b = 0 ∧
    ttRealKernel h t (σ*x) b / x =
      ((-(↑(|1-t| *b):ℂ))^h / betaIntegral h h) *
      ((x:ℂ)^(h-1) / (I-b+(σ:ℂ)*(t+I*b)*x)^(2*h)) := by
  intro σ
  have ha : 0 < |1-t| := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have hd : σ*x*b*(1-t) = |1-t| *b*x := by
    calc
      _ = σ*(1-t)*b*x := by ring
      _ = _ := by rw [show σ*(1-t) = _ from tt_sign_identity ht]
  have hp : 0 < σ*x*b*(1-t) := hd.symm ▸ (by positivity : 0 < |1-t| *b*x)
  refine ⟨tt_real_kernel_zero h (by rw [neg_mul,neg_mul,neg_mul]; linarith),?_⟩
  rw [tt_real_kernel_pos hh hp,hd,ofReal_mul (|1-t| *b),← neg_mul,mul_pow,
    ofReal_mul σ, mul_right_comm (σ:ℂ) (x:ℂ),div_right_comm,div_right_comm _ (betaIntegral h h),
    mul_div_assoc,show (x:ℂ)^h / x = (x:ℂ)^(h-1) by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ h),pow_succ]
      rw [mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hx.ne')]]
  ring

theorem tt_real_ratio {t b : ℝ} (ht : t ≠ 1) (hb : 0 < b) :
    let σ := (1-t)/|1-t|;
    -(↑(|1-t| *b):ℂ) / ((I-b)*((σ:ℂ)*(t+I*b))) =
      (↑(1-t):ℂ) / (↑(1+t) + I * (↑(b-t/b) : ℂ)) := by
  intro σ
  have hs : (σ:ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (div_ne_zero (sub_ne_zero.mpr ht.symm) (abs_ne_zero.mpr (sub_ne_zero.mpr ht.symm)))
  have hbc := ofReal_ne_zero.mpr hb.ne'
  have hn : -(↑(|1-t| *b):ℂ) = -(σ:ℂ)*b*↑(1-t) := by
    rw [← show σ*(1-t) = |1-t| from tt_sign_identity ht]
    push_cast
    ring
  have hd : (I-b)*((σ:ℂ)*(t+I*b)) =
      -(σ:ℂ)*b*(↑(1+t) + I * (↑(b-t/b) : ℂ)) := by
    push_cast
    field_simp
    linear_combination (σ:ℂ)*(b:ℂ)^2 * I_sq
  rw [hn,hd,mul_div_mul_left _ _ (mul_ne_zero (neg_ne_zero.mpr hs) hbc)]

theorem tt_real_inner {h : ℕ} (hh : 2 ≤ h) {t b : ℝ} (ht : t ≠ 1) (hb : 0 < b) :
    let σ := (1-t)/|1-t|
    IntegrableOn (fun x : ℝ => ttRealKernel h t (σ*x) b / x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), ttRealKernel h t (σ*x) b / x) =
      ((↑(1-t):ℂ) / (↑(1+t) + I * (↑(b-t/b) : ℂ)))^h := by
  intro σ
  let c := (-(↑(|1-t| *b):ℂ))^h / betaIntegral h h
  let f := fun x : ℝ => (x:ℂ)^(h-1) / (I-b+(σ:ℂ)*(t+I*b)*x)^(2*h)
  have he : EqOn (fun x : ℝ => ttRealKernel h t (σ*x) b / x)
      (fun x => c * f x) (Ioi 0) := fun _ hx => (tt_real_ray hh ht hb hx).2
  obtain ⟨_,hi,hv⟩ := tt_complex_beta_line hb ht hh
  refine ⟨IntegrableOn.congr_fun (hi.const_mul c) he.symm measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul]
  unfold c f σ
  rw [hv,← mul_div_assoc,div_mul_cancel₀ _ (tt_real_beta_props hh).1,
    ← div_pow,tt_real_ratio ht hb]

theorem tt_real_inner_both {h : ℕ} (hh : 2 ≤ h) {t b : ℝ} (ht : t ≠ 1) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => (ttRealKernel h t x b + ttRealKernel h t (-x) b) / x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), (ttRealKernel h t x b + ttRealKernel h t (-x) b) / x) =
      ((↑(1-t):ℂ) / (↑(1+t) + I * (↑(b-t/b) : ℂ)))^h := by
  let σ := (1-t)/|1-t|
  have he : EqOn (fun x : ℝ => (ttRealKernel h t x b + ttRealKernel h t (-x) b) / x)
      (fun x => ttRealKernel h t (σ*x) b / x) (Ioi 0) := by
    intro x hx
    have hz : ttRealKernel h t (-σ*x) b = 0 := (tt_real_ray hh ht hb hx).1
    have hs : σ = 1 ∨ σ = -1 := by
      unfold σ
      rcases lt_or_gt_of_ne ht with ha|ha
      · rw [abs_of_pos (sub_pos.mpr ha),div_self (sub_pos.mpr ha).ne']
        exact Or.inl rfl
      rw [abs_of_neg (sub_neg.mpr ha),div_neg,div_self (sub_neg.mpr ha).ne]
      exact Or.inr rfl
    rcases hs with hs|hs <;> simp [hs] at hz ⊢ <;> simp [hz]
  obtain ⟨hi,hv⟩ := tt_real_inner hh ht hb
  exact ⟨hi.congr_fun he.symm measurableSet_Ioi,(setIntegral_congr_fun measurableSet_Ioi he).trans hv⟩

end QuadraticTwists.Hilbert.Hecke
