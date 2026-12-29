import HilbertTTLineProduct

/-! §27, lines 6211–6216. Opposite signs put the actual paired
line integral on the exterior branch. Keep the exponential in the
exterior bound until after the inactive-place cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 1800000

theorem tt_inactive_theta (z y U V : ℝ) (hn : z*y < 0) (ha : 0 < z+y)
    (hu : U ≤ |z| ∧ |z| < 2*U) (hv : V ≤ |y| ∧ |y| < 2*V) :
    let r := √(min U V/max U V)
    let A := ttExteriorA (-z/y)
    0 < r ∧ r ≤ 2*A ∧ r ≤ 4*arsinh A := by
  intro r A
  have hU : 0 < U := by linarith [hu.2,abs_nonneg z]
  have hV : 0 < V := by linarith [hv.2,abs_nonneg y]
  have hm : 0 < max U V := by positivity
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hm).mpr ((min_le_left _ _).trans (le_max_left _ _)))
  have he : r*max U V ≤ √|z*y| := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,show r^2 = min U V/max U V from sq_sqrt (by positivity),sq,
      ← mul_assoc,div_mul_cancel₀ _ hm.ne',min_mul_max,abs_mul]
    exact mul_le_mul hu.1 hv.1 hV.le (abs_nonneg _)
  have hl : z+y ≤ 4*max U V := by
    linarith [hu.2,hv.2,le_abs_self z,le_abs_self y,le_max_left U V,le_max_right U V]
  have hA : r ≤ 2*A := by
    unfold A
    rw [(tt_ext_parameter hn ha).2.2,← mul_div_assoc,le_div_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left hl hr.le]
  refine ⟨hr,hA,?_⟩
  let θ := arsinh A
  have hp : 0 < θ := arsinh_pos_iff.mpr (by linarith)
  have hx : 1+r/2 ≤ exp θ := by
    have hc : cosh θ + sinh θ = exp θ := by rw [cosh_eq,sinh_eq]; ring
    have hs : sinh θ = A := sinh_arsinh _
    linarith [one_le_cosh θ]
  have hy := mul_le_mul_of_nonneg_right hx (exp_pos (-θ)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hy
  change r ≤ 4*θ
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-θ))
    (show 0 ≤ 1+r/2 by positivity)]

theorem tt_inactive_exp (z y U V X : ℝ) (h : ℕ) (hh : 2 ≤ h)
    (hn : z*y < 0) (ha : 0 < z+y)
    (hu : U ≤ |z| ∧ |z| < 2*U) (hv : V ≤ |y| ∧ |y| < 2*V)
    (hx : 1 ≤ X) (hcut : X < 2*(h:ℝ)*√(min U V/max U V)) :
    ‖ttLinePair h (-z/y)‖ ≤ 8*π * exp (-(X/16)) := by
  obtain ⟨ht,ht1,_⟩ := tt_ext_parameter hn ha
  let t := -z/y
  let θ := arsinh (ttExteriorA t)
  obtain ⟨hr,hA,hθ⟩ := tt_inactive_theta z y U V hn ha hu hv
  have hp : 0 < θ := by unfold θ t; linarith
  have h2 : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have h0 : 0 < (h:ℝ) := by linarith
  have h1 : 1/2 ≤ √((h:ℝ)*sinh θ) := by
    apply Real.le_sqrt_of_sq_le
    rw [show sinh θ = ttExteriorA t from sinh_arsinh _]
    unfold t
    linarith [mul_le_mul_of_nonneg_left hA h0.le]
  have hex : -((h:ℝ)-1/2)*θ ≤ -(X/16) := by
    change _ ≤ 4*θ at hθ
    nlinarith [mul_le_mul_of_nonneg_left hθ h0.le]
  have hR : ‖ttLinePair h t‖ ≤ 2 * |∫ s, ttExterior h θ s| := by
    have he : ‖(↑((1-t)/|1-t|):ℂ)‖ = 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_abs,div_self
        (abs_pos.mpr (sub_ne_zero.mpr ht1.symm)).ne']
    rw [ttLinePair,tt_exterior_original_line h ht ht1]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj,norm_mul,norm_pow,he,one_pow,one_mul,
      tt_exterior_line_eq h (by omega) ht ht1,Complex.norm_real,Real.norm_eq_abs,two_mul]
  refine (hR.trans (mul_le_mul_of_nonneg_left (tt_exterior_bound h (by omega) hp)
    (by norm_num))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul _ (exp_le_exp.mpr hex) (exp_pos _).le (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

theorem tt_inactive_decay (d : ℕ) (hd : 0 < d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K z y U V : ℝ) (h : ℕ), 1 ≤ K → 2 ≤ h →
      z*y < 0 → 0 < z+y →
      (U ≤ |z| ∧ |z| < 2*U) → (V ≤ |y| ∧ |y| < 2*V) →
      K^(1/(10*(d:ℝ)):ℝ) < 2*(h:ℝ)*√(min U V/max U V) →
      ‖ttLinePair h (-z/y)‖ ≤ C*K^(-B) := by
  let N := 10*d*⌈B⌉₊
  have hf : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  refine ⟨8*π*(16^N*N.factorial),by positivity,?_⟩
  intro K z y U V h hk hh hn ha hu hv hcut
  have hk0 := zero_lt_one.trans_le hk
  let X := K^(1/(10*(d:ℝ)):ℝ)
  have hx : 1 ≤ X := Real.one_le_rpow hk (by positivity)
  have hx0 := zero_lt_one.trans_le hx
  have hb : B ≤ (1/(10*(d:ℝ)))*(N:ℝ) := by
    unfold N
    push_cast
    rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
    exact Nat.le_ceil _
  have hpow : K^B ≤ X^N := by
    unfold X
    rw [← Real.rpow_mul_natCast hk0.le]
    exact Real.rpow_le_rpow_of_exponent_le hk hb
  have hfac := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp (X/16) (by positivity) N)
  rw [div_pow,div_le_iff₀ (by positivity)] at hfac
  refine (tt_inactive_exp z y U V X h hh hn ha hu hv hx hcut).trans ?_
  rw [exp_neg,Real.rpow_neg hk0.le,← div_eq_mul_inv,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hpow.trans hfac)
    (show 0 ≤ 8*π by positivity)).trans_eq (by ring)

end QuadraticTwists.Hilbert.Hecke
