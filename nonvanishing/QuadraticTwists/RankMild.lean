import QuadraticTwists.RankEnvelope

/-!
# The small power at the origin costs an absolute constant

The envelope of the differentiated weight carries the factor `x^(-1/T)`
of `RankUniform`.  Against the radial profile of §§6-7 that factor is
free in the lattice sums, where the variables are at least one, and in
the integrals over the quadrant it costs an absolute factor: near the
origin the profile is at most one and the power is integrable because
`1/T ≤ 1/2`, and beyond one the power is at most one.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankMild
open Real Finset MeasureTheory Set
open Arithmetic.DyadicTail Arithmetic.Joint.LogTilt.RankProfile
open intervalIntegral

variable {I : Instance} {S x : ℝ}

/-- The small power the residue polynomial leaves at the origin. -/
def mild (I : Instance) (x : ℝ) : ℝ := if 0 < x then x^(-(1/T I)) else 0

theorem mild_nonneg (I : Instance) (x : ℝ) : 0 ≤ mild I x := by
  unfold mild
  split
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

theorem mild_le_one (hT : 1 ≤ T I) (hx : 1 ≤ x) : mild I x ≤ 1 := by
  have hx0 : (0:ℝ) < x := by linarith
  rw [mild, if_pos hx0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hx (by
    rw [neg_nonpos]
    positivity)

theorem profile_le_one (hS : 0 < S) (hx : 0 ≤ x) : profile S x ≤ 1 := by
  rw [profile, div_le_one (by positivity)]
  nlinarith [div_nonneg hx hS.le]

/-- **The lattice does not feel the small power.** -/
theorem mild_sum (hS : 0 < S) (hT : 1 ≤ T I) (N : ℕ) :
    ∑ m ∈ range N, radial S m * mild I m ≤ S := by
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (profile_sum hS N)
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [hm, radial]
  · have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    exact mul_le_of_le_one_right (radial_nonneg _ _) (mild_le_one hT hm')

theorem mild_nat_le_one (hT : 1 ≤ T I) (m : ℕ) : mild I (m:ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [hm, mild]
  · exact mild_le_one hT (by exact_mod_cast hm)

theorem mild_eq (I : Instance) (S : ℝ) :
    (fun x => radial S x * mild I x)
      = (Ioi (0:ℝ)).indicator (fun x => profile S x * x^(-(1/T I))) := by
  funext x
  by_cases hx : (0:ℝ) < x
  · rw [radial, Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx), mild, if_pos hx,
      Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
  · rw [radial, Set.indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from hx), mild, if_neg hx,
      mul_zero, Set.indicator_of_not_mem (show x ∉ Ioi (0:ℝ) from hx)]

theorem near_integrable (hS : 0 < S) (hT : 2 ≤ T I) :
    IntegrableOn (fun x => profile S x * x^(-(1/T I))) (Ioc (0:ℝ) 1) := by
  have hα : -1 < -(1/T I) := by
    rw [neg_lt_neg_iff]
    rw [div_lt_one (by linarith)]
    linarith
  have hp : IntegrableOn (fun x : ℝ => x^(-(1/T I))) (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_rpow' hα (a := 0) (b := 1)).1
  have hmeas : Measurable (fun x : ℝ => profile S x * x^(-(1/T I))) := by
    unfold profile
    fun_prop
  refine hp.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0:ℝ) < x := hx.1
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_of_lt (by unfold profile; positivity : (0:ℝ) < profile S x)),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (profile_le_one hS hx0.le)

theorem measurable_mild (I : Instance) (S : ℝ) :
    Measurable (fun x : ℝ => profile S x * x^(-(1/T I))) := by
  unfold profile
  fun_prop

theorem far_integrable (hS : 0 < S) (hT : 1 ≤ T I) :
    IntegrableOn (fun x => profile S x * x^(-(1/T I))) (Ioi (1:ℝ)) := by
  refine ((radial_integrable hS).integrableOn (s := Ioi (1:ℝ))).mono'
    (measurable_mild I S).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx1 : (1:ℝ) ≤ x := le_of_lt hx
  have hx0 : (0:ℝ) < x := by linarith
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (le_of_lt (by unfold profile; positivity : (0:ℝ) < profile S x)),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), radial,
    Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx0)]
  refine mul_le_of_le_one_right (by unfold profile; positivity) ?_
  exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by rw [neg_nonpos]; positivity)

/-- **The quadrant integral converges.** -/
theorem quadrant_integrable (hS : 0 < S) (hT : 2 ≤ T I) :
    Integrable (fun x => radial S x * mild I x) := by
  rw [mild_eq, integrable_indicator_iff measurableSet_Ioi,
    ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  exact (near_integrable hS hT).union (far_integrable hS (by linarith))

theorem near_integral (hS : 0 < S) (hT : 2 ≤ T I) :
    (∫ x in Ioc (0:ℝ) 1, profile S x * x^(-(1/T I))) ≤ 2 := by
  have hT0 : (0:ℝ) < T I := by linarith
  have hα : -1 < -(1/T I) := by
    rw [neg_lt_neg_iff, div_lt_one hT0]
    linarith
  have hhalf : 1/T I ≤ 1/2 := by
    rw [div_le_div_iff₀ hT0 (by norm_num)]
    linarith
  have hp : IntegrableOn (fun x : ℝ => x^(-(1/T I))) (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_rpow' hα (a := 0) (b := 1)).1
  have hb : (∫ x in Ioc (0:ℝ) 1, profile S x * x^(-(1/T I)))
      ≤ ∫ x in Ioc (0:ℝ) 1, x^(-(1/T I)) := by
    refine setIntegral_mono_on (near_integrable hS hT) hp measurableSet_Ioc fun x hx => ?_
    have hx0 : (0:ℝ) < x := hx.1
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (profile_le_one hS hx0.le)
  have he : (∫ x in Ioc (0:ℝ) 1, x^(-(1/T I))) = 1/(1-1/T I) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hα),
      Real.one_rpow, Real.zero_rpow (by intro h; rw [neg_add_eq_zero] at h; linarith)]
    rw [show -(1/T I)+1 = 1-1/T I by ring]
    ring
  rw [he] at hb
  refine hb.trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem far_integral (hS : 0 < S) (hT : 1 ≤ T I) :
    (∫ x in Ioi (1:ℝ), profile S x * x^(-(1/T I))) ≤ S := by
  have h1 : (∫ x in Ioi (1:ℝ), profile S x * x^(-(1/T I)))
      ≤ ∫ x in Ioi (1:ℝ), radial S x := by
    refine setIntegral_mono_on (far_integrable hS hT)
      ((radial_integrable hS).integrableOn) measurableSet_Ioi fun x hx => ?_
    have hx1 : (1:ℝ) ≤ x := le_of_lt hx
    have hx0 : (0:ℝ) < x := by linarith
    rw [radial, Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx0)]
    refine mul_le_of_le_one_right (by unfold profile; positivity) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by rw [neg_nonpos]; positivity)
  refine h1.trans (le_of_le_of_eq ?_ (radial_integral hS))
  exact MeasureTheory.setIntegral_le_integral (f := radial S) (s := Ioi (1:ℝ))
    (radial_integrable hS) (Filter.Eventually.of_forall fun x => radial_nonneg S x)

/-- **The small power costs an absolute factor in the quadrant.** -/
theorem mild_integral (hS : 1 ≤ S) (hT : 2 ≤ T I) :
    (∫ x, radial S x * mild I x) ≤ 3*S := by
  have hS0 : (0:ℝ) < S := by linarith
  rw [mild_eq, MeasureTheory.integral_indicator measurableSet_Ioi,
    ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (near_integrable hS0 hT) (far_integrable hS0 (by linarith))]
  linarith [near_integral hS0 hT, far_integral hS0 (show (1:ℝ) ≤ T I by linarith)]

/-- The radial profile of the quadrant with the small power on each
coordinate. -/
def mildProduct (I : Instance) (S : ℝ) (p : ℝ × ℝ) : ℝ :=
  product S p * (mild I p.1 * mild I p.2)

theorem mildProduct_nonneg (I : Instance) (S : ℝ) (p : ℝ × ℝ) : 0 ≤ mildProduct I S p :=
  mul_nonneg (mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _))
    (mul_nonneg (mild_nonneg _ _) (mild_nonneg _ _))

theorem mildProduct_eq (I : Instance) (S : ℝ) (p : ℝ × ℝ) :
    mildProduct I S p = (radial S p.1 * mild I p.1) * (radial S p.2 * mild I p.2) := by
  unfold mildProduct product
  ring

/-- **The quadrant profile with the small power is integrable.** -/
theorem mildProduct_integrable (hS : 0 < S) (hT : 2 ≤ T I) :
    Integrable (mildProduct I S) := by
  have h := (quadrant_integrable hS hT (I := I) (S := S))
  rw [show mildProduct I S = fun p : ℝ × ℝ =>
      (radial S p.1 * mild I p.1) * (radial S p.2 * mild I p.2) from
    funext (mildProduct_eq I S), Measure.volume_eq_prod]
  exact h.mul_prod h

/-- **The small power costs an absolute factor over the quadrant.** -/
theorem mildProduct_integral (hS : 1 ≤ S) (hT : 2 ≤ T I) :
    (∫ p, mildProduct I S p) ≤ 9*S^2 := by
  have hS0 : (0:ℝ) < S := by linarith
  have h := mild_integral hS hT (I := I) (S := S)
  have h0 : (0:ℝ) ≤ ∫ x, radial S x * mild I x :=
    integral_nonneg fun x => mul_nonneg (radial_nonneg _ _) (mild_nonneg _ _)
  rw [show mildProduct I S = fun p : ℝ × ℝ =>
      (radial S p.1 * mild I p.1) * (radial S p.2 * mild I p.2) from
    funext (mildProduct_eq I S), Measure.volume_eq_prod,
    integral_prod_mul (f := fun x => radial S x * mild I x)
      (g := fun y => radial S y * mild I y)]
  calc (∫ x, radial S x * mild I x) * ∫ y, radial S y * mild I y
      ≤ (3*S) * (3*S) := mul_le_mul h h h0 (by linarith)
    _ = 9*S^2 := by ring

/-- **At the lattice points the small power only helps.** -/
theorem mildProduct_nat_le (hT : 1 ≤ T I) (m n : ℕ) :
    mildProduct I S ((m:ℝ),(n:ℝ)) ≤ product S ((m:ℝ),(n:ℝ)) := by
  have hp : 0 ≤ product S ((m:ℝ),(n:ℝ)) :=
    mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  refine mul_le_of_le_one_right hp ?_
  exact mul_le_one₀ (mild_nat_le_one hT m) (mild_nonneg _ _) (mild_nat_le_one hT n)

end QuadraticTwists.Arithmetic.RankMild
