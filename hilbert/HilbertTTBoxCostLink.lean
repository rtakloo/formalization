import HilbertTTGlobalSeparation
import HilbertTTBoxSaving

/-! §27, v1 lines 6258–6268, equation (qcost). The global amplitude
scale times UV/T is at most a constant times K^(−1/2) T ρ^(3/4), from
the fourth power of the scale and M ≤ TD. With the saving for the
normalized sum the cost of a box is K^(−1/3+ε+τ)√T. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real Finset
open scoped Classical
set_option maxHeartbeats 1000000

theorem tt_qcost_scale {ι : Type} [Fintype ι] (h : ι → ℕ) (U W : ι → ℝ) (P H T : ℝ)
    (hh : ∀ i, 2 ≤ h i) (hu : ∀ i, 0 < U i) (hw : ∀ i, 0 < W i) (hT : 0 < T) :
    let K := ∏ i, 2*(h i:ℝ)
    let D := ∏ i, max 1 (max (U i) (W i)/P)
    let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
    let A := (16*((2*H^2)^2*(2*H)^6*(32*π^2)^2))^Fintype.card ι
    (∏ i, max (U i) (W i)) ≤ T*D →
    ttGlobalScale h U W P H*((∏ i, U i)*(∏ i, W i))/T ≤
      A^((1:ℝ)/4)*(K^(-(1:ℝ)/2)*T*ρ^((3:ℝ)/4)) := by
  intro K D ρ A hM
  have h4 : (ttGlobalScale h U W P H)^4 * K^2 * ρ * D^8 = A :=
    tt_global_scale_fourth h U W P H hh hu hw
  have hs : 0 ≤ ttGlobalScale h U W P H :=
    prod_nonneg fun i _ => by
      unfold ttLocalScale ttInactiveScale
      exact mul_nonneg zero_le_two (sqrt_nonneg _)
  have hmax (i : ι) : 0 < max (U i) (W i) := (hu i).trans_le (le_max_left _ _)
  have hK : 0 < K := prod_pos fun i _ => by
    have hi : 2 ≤ (h i:ℝ) := by exact_mod_cast hh i
    linarith
  have hρ : 0 < ρ := prod_pos fun i _ => div_pos (lt_min (hu i) (hw i)) (hmax i)
  have hD : 0 < D := prod_pos fun i _ => zero_lt_one.trans_le (le_max_left _ _)
  have hMx : 0 < ∏ i, max (U i) (W i) := prod_pos fun i _ => hmax i
  have hA : 0 ≤ A := by
    rw [← h4]
    positivity
  have hX : (∏ i, U i)*(∏ i, W i) = ρ*(∏ i, max (U i) (W i))^2 := by
    rw [← prod_mul_distrib,← prod_pow,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hm := (hmax i).ne'
    have e : min (U i) (W i)*max (U i) (W i) = U i*W i := by
      rcases le_total (U i) (W i) with l|l
      · rw [min_eq_left l,max_eq_right l]
      · rw [min_eq_right l,max_eq_left l,mul_comm]
    rw [div_mul_eq_mul_div,eq_div_iff hm,← e]
    ring
  have step1 : ttGlobalScale h U W P H*((∏ i, U i)*(∏ i, W i))/T ≤
      ttGlobalScale h U W P H*ρ*T*D^2 := by
    rw [hX,div_le_iff₀ hT]
    have h2 : (∏ i, max (U i) (W i))^2 ≤ (T*D)^2 := pow_le_pow_left₀ hMx.le hM 2
    calc
      _ ≤ ttGlobalScale h U W P H*(ρ*(T*D)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hρ.le) hs
      _ = _ := by ring
  have e1 : (A^((1:ℝ)/4))^4 = A := by
    rw [← rpow_natCast,← rpow_mul hA]
    norm_num
  have e2 : (K^(-(1:ℝ)/2))^4 = (K^2)⁻¹ := by
    rw [← rpow_natCast,← rpow_mul hK.le,
      show (-(1:ℝ)/2*((4:ℕ):ℝ)) = -(2:ℝ) by norm_num,rpow_neg hK.le,rpow_two]
  have e3 : (ρ^((3:ℝ)/4))^4 = ρ^3 := by
    rw [← rpow_natCast,← rpow_mul hρ.le,
      show ((3:ℝ)/4*((4:ℕ):ℝ)) = ((3:ℕ):ℝ) by norm_num,rpow_natCast]
  have e4 : (ttGlobalScale h U W P H*ρ*T*D^2)^4 =
      (A^((1:ℝ)/4)*(K^(-(1:ℝ)/2)*T*ρ^((3:ℝ)/4)))^4 := by
    rw [mul_pow (A^((1:ℝ)/4)),mul_pow (K^(-(1:ℝ)/2)*T),mul_pow (K^(-(1:ℝ)/2)),e1,e2,e3,← h4]
    field_simp
    ring
  exact step1.trans (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (mul_nonneg (rpow_nonneg hA _) (mul_nonneg (mul_nonneg (rpow_nonneg hK.le _) hT.le)
      (rpow_nonneg hρ.le _))) e4.le)

theorem tt_qcost {ι : Type} [Fintype ι] (h : ι → ℕ) (U W : ι → ℝ) (P H T Lc ε τ Ds Q : ℝ)
    (hh : ∀ i, 2 ≤ h i) (hu : ∀ i, 0 < U i) (hw : ∀ i, 0 < W i) (hT : 0 < T)
    (hLc : 0 ≤ Lc) (hDs : 1 ≤ Ds) (hq0 : 0 ≤ Q) (hq1 : Q ≤ 1) :
    let K := ∏ i, 2*(h i:ℝ)
    let D := ∏ i, max 1 (max (U i) (W i)/P)
    let ρ := ∏ i, min (U i) (W i)/max (U i) (W i)
    let A := (16*((2*H^2)^2*(2*H)^6*(32*π^2)^2))^Fintype.card ι
    (∏ i, max (U i) (W i)) ≤ T*D →
    (K^τ < ttLengthGain K T ρ → Q ≤ Ds*K^τ/ttLengthGain K T ρ) →
    2^Fintype.card ι*(ttGlobalScale h U W P H*(Lc*K^ε) *
        (((∏ i, U i)*(∏ i, W i))*Q))/T ≤
      2^Fintype.card ι*Lc*A^((1:ℝ)/4)*Ds*(K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2)) := by
  intro K D ρ A hM hq
  have hsc := tt_qcost_scale h U W P H T hh hu hw hT hM
  have hK1 : 1 ≤ K := by
    simpa only [prod_const_one] using prod_le_prod (s:=univ) (f:=fun _ : ι => (1:ℝ))
      (g:=fun i => 2*(h i:ℝ)) (fun _ _ => zero_le_one) (fun i _ => by
        have hi : 2 ≤ (h i:ℝ) := by exact_mod_cast hh i
        change (1:ℝ) ≤ 2*(h i:ℝ)
        linarith)
  have hK := zero_lt_one.trans_le hK1
  have hρ : 0 < ρ := prod_pos fun i _ =>
    div_pos (lt_min (hu i) (hw i)) ((hu i).trans_le (le_max_left _ _))
  have hsave := tt_cost_saving (ε:=ε) hK1 hT hρ hDs hq0 hq1 hq
  have hA : 0 ≤ A^((1:ℝ)/4) := by
    apply rpow_nonneg
    positivity
  have eK : K^(-(1:ℝ)/2+ε) = K^(-(1:ℝ)/2)*K^ε := rpow_add hK _ _
  have hpre : 0 ≤ (2:ℝ)^Fintype.card ι*Lc*Q*K^ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hLc) hq0) (rpow_nonneg hK.le _)
  calc
    _ = 2^Fintype.card ι*Lc*Q*K^ε *
        (ttGlobalScale h U W P H*((∏ i, U i)*(∏ i, W i))/T) := by ring
    _ ≤ 2^Fintype.card ι*Lc*Q*K^ε*(A^((1:ℝ)/4)*(K^(-(1:ℝ)/2)*T*ρ^((3:ℝ)/4))) :=
      mul_le_mul_of_nonneg_left hsc hpre
    _ = 2^Fintype.card ι*Lc*A^((1:ℝ)/4)*(K^(-(1:ℝ)/2+ε)*T*ρ^((3:ℝ)/4)*Q) := by
      rw [eK]
      ring
    _ ≤ 2^Fintype.card ι*Lc*A^((1:ℝ)/4)*(Ds*(K^(-(1:ℝ)/3+ε+τ)*T^((1:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left hsave
        (mul_nonneg (mul_nonneg (by positivity) hLc) hA)
    _ = _ := by ring

end QuadraticTwists.Hilbert.Hecke
