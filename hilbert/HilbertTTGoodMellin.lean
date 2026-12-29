import HilbertMixedWeyl
import HilbertTTDivisorMellin
import HilbertMixedRadialShell
import HilbertMaskBalls

/-! §26, 5952–5960. The good upper and lower triangular cells, with multiplicative
measure on the punctured field extended across zero. The additive ball
transform is followed by a geometric series on the multiplicative shells. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal

def ttUpperAt (r : ℕ) (z y : K) : ℂ :=
  if y = 0 then 0 else sphericalMatrix w r !![y,z;0,1]

theorem tt_upper_shells (r : ℕ) (z y : K) :
    ttUpperAt w r z y =
      ∑ j ∈ range (r+1), {a : K | ‖a‖ = q^(2*(j:ℝ)-r)}.indicator
        (fun _ => (Metric.closedBall (0:K) (q^j)).indicator
          (fun _ => (shellWeight w r:ℂ)) z) y := by
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  by_cases hy : y = 0
  · subst y
    rw [ttUpperAt,if_pos rfl]
    symm
    refine sum_eq_zero fun j _ => Set.indicator_of_not_mem ?_ _
    exact fun h => (Real.rpow_pos_of_pos hp _).ne' ((show ‖(0:K)‖ = _ from h).symm.trans norm_zero)
  have e : mixedMatrix y⁻¹ none (z/y) = !![y,z;0,1] := by
    rw [mixedMatrix_none,inv_inv,div_inv_eq_mul,div_mul_cancel₀ _ hy]
  rw [ttUpperAt,if_neg hy,← e,mixed_fiber_sum]
  refine sum_congr rfl fun j hj => ?_
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : ‖y⁻¹‖ = q^((r:ℝ)-2*j) ↔ ‖y‖ = q^(2*(j:ℝ)-r) := by
    rw [norm_inv,← neg_sub (2*(j:ℝ)) r,Real.rpow_neg hp.le,inv_inj]
  by_cases h : ‖y‖ = q^(2*(j:ℝ)-r)
  · rw [if_pos (he.mpr h),one_mul,Set.indicator_of_mem (show y ∈ {a : K | ‖a‖ = q^(2*(j:ℝ)-r)} from h)]
    have hb : ‖z/y‖ ≤ q^(r-j) ↔ ‖z‖ ≤ q^j := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hy),h,← Real.rpow_natCast,
        Nat.cast_sub hle,← Real.rpow_add hp,show (r:ℝ)-j+(2*j-r) = j by ring,Real.rpow_natCast]
    simp only [Set.indicator,Metric.mem_closedBall,dist_zero_right,hb]
  simp only [Set.indicator,he,h,if_false,zero_mul,Set.mem_setOf_eq]

variable (ν : Measure (fieldAt w))
  (inv : ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
  (mass : ν (unitShell w) = 1)
include inv mass

theorem tt_upper_average (r : ℕ) (z : K) :
    Integrable (ttUpperAt w r z) ν ∧
    (∫ y, ttUpperAt w r z y ∂ν) =
      ∑ j ∈ range (r+1), (Metric.closedBall (0:K) (q^j)).indicator
        (fun _ => (shellWeight w r:ℂ)) z := by
  let S := fun j : ℕ => {a : K | ‖a‖ = q^(2*(j:ℝ)-r)}
  have hs (j) : MeasurableSet (S j) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hm (j : ℕ) : ν (S j) = 1 := by
    simpa [S] using mixed_torus_mass w ν inv mass (2*j-(r:ℤ))
  let c := fun j : ℕ => (Metric.closedBall (0:K) (q^j)).indicator
    (fun _ => (shellWeight w r:ℂ)) z
  let f := fun j : ℕ => (S j).indicator (fun _ => c j)
  have hi (j) : Integrable (f j) ν := by
    apply IntegrableOn.integrable_indicator _ (hs j)
    exact integrableOn_const.mpr (Or.inr (by rw [hm]; exact ENNReal.one_lt_top))
  rw [show ttUpperAt w r z = fun y => ∑ j ∈ range (r+1), f j y from funext (tt_upper_shells w r z)]
  refine ⟨integrable_finset_sum _ (fun j _ => hi j),?_⟩
  rw [integral_finset_sum _ (fun j _ => hi j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_indicator (hs j),setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul]

def ttUpperFourier (ψ : K → ℂ) (r : ℕ) (x : K) : ℂ :=
  ∫ z, ψ (x*z) * (∫ y, ttUpperAt w r z y ∂ν) ∂μ

theorem tt_upper_fourier {ψ : fieldAt w → ℂ} (h : BallConductor (F:=F) w ψ 0)
    (hc : Continuous ψ) (r : ℕ) (x : K) :
    ttUpperFourier w ν ψ r x =
    (∑ j ∈ range (r+1), if ‖x‖ ≤ (q^j)⁻¹ then (↑(q^j):ℂ) else 0) * (shellWeight w r:ℂ) := by
  let B := fun j : ℕ => Metric.closedBall (0:K) (q^j)
  let g := fun z : K => ψ (x*z) * (shellWeight w r:ℂ)
  have hi (j : ℕ) : Integrable ((B j).indicator g) μ := by
    apply IntegrableOn.integrable_indicator _ Metric.isClosed_closedBall.measurableSet
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact ((hc.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousOn
  have he (z : K) : ψ (x*z) * (∫ y, ttUpperAt w r z y ∂ν) =
      ∑ j ∈ range (r+1), (B j).indicator g z := by
    rw [(tt_upper_average w ν inv mass r z).2,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [B,g,Set.indicator,mul_ite]
  unfold ttUpperFourier
  simp_rw [he]
  rw [integral_finset_sum _ (fun j _ => hi j),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold B g
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet,integral_mul_const,inverse_ball w h]

omit inv mass in
theorem tt_ball_scale (s : ℂ) (j n : ℕ) :
    (↑(q^j):ℂ) * (↑(q^(-((j+n:ℕ):ℝ))):ℂ)^(1+s) =
      Complex.exp ((-(j:ℂ) * Real.log q) * s) * ((q:ℂ)^(-(1+s)))^n := by
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [← Complex.cpow_mul_ofReal_nonneg hp.le,Complex.ofReal_pow,
    ← Complex.cpow_natCast,← Complex.cpow_add _ _ hn,
    ← Complex.cpow_mul_nat,Complex.cpow_def_of_ne_zero hn,
    Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_log hp.le,← Complex.exp_add]
  push_cast
  congr 1
  ring

def ttBallMellin (s : ℂ) (j : ℕ) (x : K) : ℂ :=
  (if ‖x‖ ≤ (q^j)⁻¹ then (↑(q^j):ℂ) else 0) * (‖x‖:ℂ)^(1+s)

theorem tt_ball_mellin (s : ℂ) (hs : 0 < (1+s).re) (j : ℕ) :
    Integrable (ttBallMellin w s j) ν ∧
    (∫ x, ttBallMellin w s j x ∂ν) =
      Complex.exp ((-(j:ℂ) * Real.log q) * s) * (1-(q:ℂ)^(-(1+s)))⁻¹ := by
  have hp : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hq := zero_lt_one.trans hp
  let t := (q:ℂ)^(-(1+s))
  have ht : ‖t‖ < 1 := by
    rw [show t = _ from rfl,Complex.norm_cpow_eq_rpow_re_of_pos hq,Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)
  let c := Complex.exp ((-(j:ℂ) * Real.log q) * s)
  have hsum := (hasSum_geometric_of_norm_lt_one ht).mul_left c
  let f := ttBallMellin w s j
  let S := fun n : ℕ => {x : K | ‖x‖ = q^(-((j+n:ℕ):ℝ))}
  have m (n) : MeasurableSet (S n) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hm (n : ℕ) : ν (S n) = 1 := by
    simpa only [S,Int.cast_neg,Int.cast_natCast] using mixed_torus_mass w ν inv mass (-((j+n:ℕ):ℤ))
  have d : Pairwise fun i k => Disjoint (S i) (S k) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro x hi hk
    have he : q^(-((j+i:ℕ):ℝ)) = q^(-((j+k:ℕ):ℝ)) :=
      (show ‖x‖ = _ from hi).symm.trans hk
    have mono : StrictMono (fun a : ℝ => q^a) := fun _ _ e => Real.rpow_lt_rpow_of_exponent_lt hp e
    exact hik (Nat.add_left_cancel (Nat.cast_injective (neg_injective (mono.injective he))))
  have hb : (q^j)⁻¹ = q^(-(j:ℝ)) := by rw [Real.rpow_neg hq.le,Real.rpow_natCast]
  have he (n : ℕ) : Set.EqOn f (fun _ => c*t^n) (S n) := by
    intro x hx
    have hx' : ‖x‖ = q^(-((j+n:ℕ):ℝ)) := hx
    unfold f ttBallMellin
    rw [hx',hb,if_pos (Real.rpow_le_rpow_of_exponent_le hp.le (by push_cast; linarith))]
    exact tt_ball_scale w s j n
  have hi (n : ℕ) : IntegrableOn f (S n) ν := by
    rw [integrableOn_congr_fun (he n) (m n),integrableOn_const]
    simp [hm]
  have hI (n : ℕ) : (∫ x in S n, f x ∂ν) = c*t^n := by
    rw [setIntegral_congr_fun (m n) (he n),setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul]
  have hn (n : ℕ) : (∫ x in S n, ‖f x‖ ∂ν) = ‖c*t^n‖ := by
    rw [setIntegral_congr_fun (m n) (g := fun _ => ‖c*t^n‖)
      (fun x hx => congrArg norm (he n hx)),setIntegral_const,measureReal_def,hm,ENNReal.toReal_one,one_smul]
  have hU := integrableOn_iUnion_of_summable_integral_norm hi (by
    simp_rw [hn]
    exact hsum.summable.norm)
  have hF : (⋃ n, S n).indicator f = f := by
    funext x
    by_cases hx : x ∈ ⋃ n, S n
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_not_mem hx]
    unfold f ttBallMellin
    by_cases hx0 : x = 0
    · simp [hx0,Complex.zero_cpow (show 1+s ≠ 0 from fun e => by rw [e] at hs; exact lt_irrefl _ hs)]
    by_cases h : ‖x‖ ≤ (q^j)⁻¹
    · rw [hb] at h
      obtain ⟨i,hi'⟩ := integral_order w x (h.trans
        (Real.rpow_le_one_of_one_le_of_nonpos hp.le (by simp))) hx0
      have hji : j ≤ i := by
        by_contra! hh
        exact not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hp
          (neg_lt_neg (Nat.cast_lt.mpr hh : (i:ℝ)<j))) (hi' ▸ h)
      exact (hx (Set.mem_iUnion.mpr ⟨i-j,by unfold S; rw [Nat.add_sub_of_le hji]; exact hi'⟩)).elim
    rw [if_neg h,zero_mul]
  have hM := MeasurableSet.iUnion m
  have hT := (hasSum_integral_iUnion m d hU).tsum_eq
  simp_rw [hI] at hT
  rw [← integral_indicator hM,hF] at hT
  have hInt := hU.integrable_indicator hM
  rw [hF] at hInt
  exact ⟨hInt,hT.symm.trans hsum.tsum_eq⟩

theorem tt_good_mellin {ψ : fieldAt w → ℂ} (h : BallConductor (F:=F) w ψ 0)
    (hc : Continuous ψ) (r : ℕ) (s : ℂ) (hs : 0 < (1+s).re) :
    Integrable (fun x => ttUpperFourier w ν ψ r x * (‖x‖:ℂ)^(1+s)) ν ∧
    (∫ x, ttUpperFourier w ν ψ r x * (‖x‖:ℂ)^(1+s) ∂ν) =
      ttMellinFactor q r s * (1-(q:ℂ)^(-(1+s)))⁻¹ := by
  have he (x : K) : ttUpperFourier w ν ψ r x * (‖x‖:ℂ)^(1+s) =
      (∑ j ∈ range (r+1), ttBallMellin w s j x) * (shellWeight w r:ℂ) := by
    rw [tt_upper_fourier w ν inv mass h hc,mul_right_comm,sum_mul]
    rfl
  have hi := fun j (_ : j ∈ range (r+1)) => (tt_ball_mellin w ν inv mass s hs j).1
  simp_rw [he]
  refine ⟨(integrable_finset_sum _ hi).mul_const _,?_⟩
  rw [integral_mul_const,integral_finset_sum _ hi]
  simp_rw [fun j => (tt_ball_mellin w ν inv mass s hs j).2]
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hw : shellWeight w r = (Real.sqrt (q^r))⁻¹ := by
    rw [shellWeight,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hp.le,← Real.rpow_neg hp.le]
    congr 1
    ring
  rw [hw,Complex.ofReal_inv,← sum_mul,ttMellinFactor,ttMellinSum,div_eq_mul_inv,mul_right_comm]

omit inv mass in
theorem tt_right_compact (M : Matrix (Fin 2) (Fin 2) K) (r : ℕ) :
    integralMatrix w (M * mixed 0) r ↔ integralMatrix w M r := by
  have hd : (mixed (0:K)).det = 1 := by simp [mixed,Matrix.det_fin_two]
  unfold integralMatrix
  rw [Matrix.det_mul,hd,mul_one]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  constructor <;> intro h i j <;> fin_cases j
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h i 1
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h i 0
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h i 1
  · simpa [mixed,Matrix.mul_apply,Fin.sum_univ_two] using h i 0

def ttTriangularAt (lower weyl : Bool) (r : ℕ) (z y : K) : ℂ :=
  if y = 0 then 0 else sphericalMatrix w r
    ((if lower then !![y,0;z*y,1] else !![y,z;0,1]) *
      (if weyl then mixed 0 else 1))

omit inv mass in
theorem tt_triangular_at (lower weyl : Bool) (r : ℕ) (z y : K) :
    ttTriangularAt w lower weyl r z y =
      if lower then ttUpperAt w r (-z) y⁻¹ else ttUpperAt w r z y := by
  by_cases hy : y = 0
  · simp [hy,ttTriangularAt,ttUpperAt]
  have he : !![y,(0:K);z*y,1] = (-y) •
      (mixed 0 * !![y⁻¹,-z;0,1] * mixed 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mixed,Matrix.mul_apply,Fin.sum_univ_two,hy,mul_comm]
  cases lower <;> cases weyl <;>
    simp only [ttTriangularAt,ttUpperAt,if_neg hy,if_neg (inv_ne_zero hy),Bool.false_eq_true,
      if_false,if_true,mul_one,sphericalMatrix,tt_right_compact,he,
      integral_scale w _ _ (neg_ne_zero.mpr hy),mixed_compact]

theorem tt_triangular_average (lower weyl : Bool) (r : ℕ) (z : K) :
    Integrable (ttTriangularAt w lower weyl r z) ν ∧
    (∫ y, ttTriangularAt w lower weyl r z y ∂ν) = ∫ y, ttUpperAt w r z y ∂ν := by
  cases lower
  · simpa only [show ttTriangularAt w false weyl r z = ttUpperAt w r z from
      funext (tt_triangular_at w false weyl r z),and_true] using (tt_upper_average w ν inv mass r z).1
  rw [show ttTriangularAt w true weyl r z = fun y => ttUpperAt w r (-z) y⁻¹ from
    funext (tt_triangular_at w true weyl r z)]
  obtain ⟨hi,he⟩ := tt_upper_average w _ (mixed_inv_dilation w ν inv)
    (mixed_inv_units w ν mass) r (-z)
  have hp : MeasurePreserving (fun y : K => y⁻¹) ν (ν.map (fun y => y⁻¹)) :=
    ⟨measurable_inv,rfl⟩
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← integral_map measurable_inv.aemeasurable hi.aestronglyMeasurable,he,
    (tt_upper_average w ν inv mass r z).2]
  simp [Set.indicator,Metric.mem_closedBall]

theorem tt_triangular_mellin {ψ : fieldAt w → ℂ} (h : BallConductor (F:=F) w ψ 0)
    (hc : Continuous ψ) (lower weyl : Bool) (r : ℕ) (s : ℂ) (hs : 0 < (1+s).re) :
    let J := fun x : K => (∫ z, ψ (x*z) *
      (∫ y, ttTriangularAt w lower weyl r z y ∂ν) ∂μ) * (‖x‖:ℂ)^(1+s)
    Integrable J ν ∧ (∫ x, J x ∂ν) =
      ttMellinFactor q r s * (1-(q:ℂ)^(-(1+s)))⁻¹ := by
  intro J
  unfold J
  simp_rw [fun z => (tt_triangular_average w ν inv mass lower weyl r z).2]
  exact tt_good_mellin w ν inv mass h hc r s hs

end QuadraticTwists.Hilbert.Hecke
