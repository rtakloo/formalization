import QuadraticTwists.RankFirstAFE
import QuadraticTwists.Kernel
import QuadraticTwists.RankWeightSmooth
import QuadraticTwists.RankJetBound

/-! # The two differentiated weights in the double Poisson kernel -/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankKernel
open Real MeasureTheory Set Filter Topology Joint.LogTilt.RankProfile
open Petersson (bessel order argument)
open scoped ContDiff

def V (J : Instance) (j : ℕ) (x : ℝ) :=
  DiffTrace.weighted J (T J) j 2 x

def F (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((V J j (u*p.1)*V J l p.2 / √(p.1*p.2) * bessel (order J) (4*π*√(v*p.1*p.2)/c):ℝ):ℂ)
  else 0

def I₀ (J : Instance) (j l : ℕ) (u v : ℝ) :=
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
    V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)

theorem F_nat (J : Instance) (j l u v c m n : ℕ) :
    F J j l u v c (m,n) =
      ((V J j ↑(u*m) * V J l n / (√(m:ℝ) * √(n:ℝ)) * bessel (order J) (argument (v*m) n c) : ℝ):ℂ) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [F,hm]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [F,hn]
  unfold F
  dsimp only
  rw [if_pos (And.intro (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)),
    ← Nat.cast_mul u m,Real.sqrt_mul (Nat.cast_nonneg m),
    Petersson.argument,Nat.cast_mul v m]

theorem zero (J : Instance) (j l u v : ℕ) :
    (∫ x : ℝ, ∫ y : ℝ, F J j l u v J.D.q (x,y)) = (I₀ J j l u v:ℂ) := by
  let g := fun x y : ℝ => V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)
  have he (x : ℝ) : (∫ y : ℝ, F J j l u v J.D.q (x,y)) =
      (Ioi (0:ℝ)).indicator (fun x => ((∫ y in Ioi (0:ℝ), g x y:ℝ):ℂ)) x := by
    by_cases h : 0 < x
    · have hf : (fun y : ℝ => F J j l u v J.D.q (x,y)) =
          (Ioi (0:ℝ)).indicator (fun y => (g x y:ℂ)) := by
        funext y
        simp [F,h,g,Set.indicator]
      rw [hf,integral_indicator measurableSet_Ioi,integral_complex_ofReal,indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    · simp [F,h,Set.indicator]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_complex_ofReal]
  rfl
 
/-- **Near the origin the weight is bounded by a small negative power.**
Past the pole the weight is the residue polynomial plus a positive power,
and the polynomial is of exponential type in the logarithm. -/
theorem V_near (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      |V J j x| ≤ M * x^(-(1/T J)) := by
  obtain ⟨M₁,hM₁,hB⟩ := DiffTrace.JetBound.B_bound J hT hK j
  have hT0 : (0:ℝ) < T J := by linarith
  have hc : 0 ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 :=
    mul_nonneg (DiffTrace.cap_nonneg j)
      (by unfold SmoothMellin.lowerAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity))
  refine ⟨M₁ + DiffTrace.cap j * SmoothMellin.lowerAt 0 1, by linarith, fun x hx hx1 => ?_⟩
  have hq : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hkq : (1:ℝ) ≤ Sieve.K J * (J.D.q:ℝ) := by nlinarith
  have hone : (1:ℝ) ≤ x^(-(1/T J)) := by
    rw [Real.rpow_def_of_pos hx, Real.one_le_exp_iff]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    have : 0 ≤ (1/T J) := by positivity
    nlinarith
  have hBx : |DiffTrace.B J (T J) j x| ≤ M₁ * x^(-(1/T J)) := by
    refine le_trans (hB x hx) (le_of_eq ?_)
    congr 1
    rw [Real.rpow_def_of_pos hx, abs_of_nonpos (Real.log_nonpos hx.le hx1)]
    congr 1
    field_simp
  have hdiff : |V J j x - DiffTrace.B J (T J) j x|
      ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T J)) := by
    have h := DiffTrace.V_low J hs hT j 0 (m := 1) (by norm_num) (by simpa using hell) hx
    simp only [Function.iterate_zero_apply] at h
    refine le_trans h ?_
    have hxq : (x/(Sieve.K J * (J.D.q:ℝ)))^1 ≤ 1 := by
      rw [pow_one, div_le_one (by linarith)]
      linarith
    calc DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * (x/(Sieve.K J * (J.D.q:ℝ)))^1)
        ≤ DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxq ?_)
            (DiffTrace.cap_nonneg j)
          unfold SmoothMellin.lowerAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
      _ = DiffTrace.cap j * SmoothMellin.lowerAt 0 1 := by ring
      _ ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T J)) :=
          le_mul_of_one_le_right hc hone
  calc |V J j x| ≤ |DiffTrace.B J (T J) j x| + |V J j x - DiffTrace.B J (T J) j x| := by
        have := abs_add (DiffTrace.B J (T J) j x) (V J j x - DiffTrace.B J (T J) j x)
        simpa using this
    _ ≤ M₁ * x^(-(1/T J)) + DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T J)) :=
        add_le_add hBx hdiff
    _ = (M₁ + DiffTrace.cap j * SmoothMellin.lowerAt 0 1) * x^(-(1/T J)) := by ring

/-- **Away from the origin the weight decays like any fixed power.** -/
theorem V_far (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    {m : ℕ} (hm0 : 0 < (m:ℝ)) (hm : (m:ℝ) ≤ MellinBounds.ell J) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x → |V J j x| ≤ M * x^(-(m:ℝ)) := by
  have hk : (0:ℝ) < Sieve.K J := lt_trans zero_lt_one (Sieve.weight_gt J)
  have hq : (0:ℝ) < (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hu : 0 ≤ SmoothMellin.upperAt 0 m := by
    unfold SmoothMellin.upperAt
    exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
  refine ⟨DiffTrace.cap j * SmoothMellin.upperAt 0 m * (Sieve.K J * (J.D.q:ℝ))^m,
    mul_nonneg (mul_nonneg (DiffTrace.cap_nonneg j) hu) (by positivity), fun x hx => ?_⟩
  have h := DiffTrace.V_high J hs hT j 0 hm0 hm hx
  simp only [Function.iterate_zero_apply] at h
  refine le_trans h (le_of_eq ?_)
  rw [div_pow, Real.rpow_neg hx.le, Real.rpow_natCast]
  field_simp
  ring


/-- **A single power bound valid on the whole axis.**  Near the origin
the small power of `V_near` dominates, and away from it the decay of
`V_far` is stronger. -/
theorem V_power (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 1 ≤ T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → |V J j y| ≤ M * y^(-(1/T J)) := by
  have hTpos : (0:ℝ) < T J := by linarith
  obtain ⟨M₁,hM₁,hnear⟩ := V_near hs J hT hK hell j
  obtain ⟨M₂,hM₂,hfar⟩ := V_far hs J hT (m := 1) (by norm_num) (by push_cast; linarith) j
  refine ⟨M₁ + M₂, by linarith, fun y hy => ?_⟩
  by_cases h : y ≤ 1
  · refine le_trans (hnear y hy h) (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hy.le _))
  · push_neg at h
    have h1 := hfar y hy
    have hmono : y^(-((1:ℕ):ℝ)) ≤ y^(-(1/T J)) := by
      refine Real.rpow_le_rpow_of_exponent_le h.le ?_
      have : 1/T J ≤ 1 := by
        rw [div_le_one hTpos]; linarith
      push_cast
      linarith
    calc |V J j y| ≤ M₂ * y^(-((1:ℕ):ℝ)) := h1
      _ ≤ M₂ * y^(-(1/T J)) := mul_le_mul_of_nonneg_left hmono hM₂
      _ ≤ (M₁ + M₂) * y^(-(1/T J)) := mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hy.le _)

/-- The radial majorant of the differentiated kernel. -/
def major (J : Instance) (j u k : ℕ) (x : ℝ) :=
  |V J j ((u:ℝ)*x)| / √x * x ^ k

theorem major_pos (J : Instance) (j u k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ major J j u k x := by unfold major; positivity

theorem major_cont (J : Instance) (hT : 1 ≤ T J) {u : ℕ} (hu : 0 < u) (j k : ℕ) :
    ContinuousOn (major J j u k) (Set.Ioi 0) := by
  intro x hx
  have h : 0 < x := hx
  have hv := (DiffTrace.WeightSmooth.weight_two J hT j
      (mul_pos (Nat.cast_pos.mpr hu) h)).continuousAt.comp
    (continuousAt_const.mul (continuousAt_id' x))
  exact ((hv.abs.div (continuousAt_id' x).sqrt (Real.sqrt_pos.mpr h).ne').mul
    ((continuousAt_id' x).pow k)).continuousWithinAt

/-- A power bound on the weight becomes a power bound on the majorant. -/
theorem major_of_weight (J : Instance) {u : ℕ} (hu : 0 < u) (j k : ℕ) (a M : ℝ)
    {x : ℝ} (hx : 0 < x) (hb : |V J j ((u:ℝ)*x)| ≤ M * ((u:ℝ)*x)^(-a)) :
    ‖major J j u k x‖ ≤ (M * (u:ℝ)^(-a)) * x ^ (-a-1/2+k) := by
  have hu' : (0:ℝ) < (u:ℝ) := Nat.cast_pos.mpr hu
  rw [Real.norm_of_nonneg (major_pos J j u k hx), major]
  have h1 : ((u:ℝ)*x)^(-a) = (u:ℝ)^(-a) * x^(-a) := Real.mul_rpow hu'.le hx.le
  calc |V J j ((u:ℝ)*x)| / √x * x^k
      ≤ (M * ((u:ℝ)*x)^(-a)) / √x * x^k := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg x)) (by positivity)
    _ = (M * (u:ℝ)^(-a)) * x ^ (-a-1/2+k) := by
        rw [h1, Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_natCast, Real.sqrt_eq_rpow]
        ring

/-- **The radial majorant is integrable.**  Near the origin the weight
costs the small power `1/T` and the measure the half, which the weight of
the box compensates; away from the origin the weight decays by one power
more than the box carries. -/
theorem major_integrable (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) {u : ℕ} (hu : 0 < u) (j k : ℕ)
    (hell : 2*((k:ℝ)+1) ≤ MellinBounds.ell J) :
    MeasureTheory.IntegrableOn (major J j u k) (Set.Ioi 0) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hTpos : (0:ℝ) < T J := by linarith
  have hu' : (0:ℝ) < (u:ℝ) := Nat.cast_pos.mpr hu
  have hkn : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hinv : 1/T J < 1/2 := by
    rw [div_lt_div_iff₀ hTpos (by norm_num : (0:ℝ) < 2)]
    linarith
  obtain ⟨M₁,hM₁,hnear⟩ := V_power hs J hT1 hK (by linarith) j
  obtain ⟨M₂,hM₂,hfar⟩ := V_far hs J hT1 (m := k+1)
    (by positivity) (by push_cast; linarith) j
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    MeasureTheory.integrableOn_union]
  constructor
  · have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show (0:ℝ) ≤ 1 by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (show (-1:ℝ) < -(1/T J)-1/2+k by linarith))
    have hm := ((major_cont J hT1 hu j k).mono
      (Set.Ioc_subset_Ioi_self (a := (0:ℝ)) (b := 1)))
    apply (hi.integrable.const_mul (M₁ * (u:ℝ)^(-(1/T J)))).mono'
      (hm.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    exact major_of_weight J hu j k (1/T J) M₁ hx.1 (hnear ((u:ℝ)*x) (mul_pos hu' hx.1))
  · have hi := integrableOn_Ioi_rpow_of_lt
      (show -((k:ℝ)+1)-1/2+k < -1 by linarith) (show (0:ℝ) < 1 by norm_num)
    have hm := ((major_cont J hT1 hu j k).mono
      (Set.Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num)))
    apply (hi.integrable.const_mul (M₂ * (u:ℝ)^(-((k:ℝ)+1)))).mono'
      (hm.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := lt_trans zero_lt_one hx
    refine major_of_weight J hu j k ((k:ℝ)+1) M₂ hx0 ?_
    refine le_trans (hfar ((u:ℝ)*x) (mul_pos hu' hx0)) (le_of_eq ?_)
    congr 1
    push_cast
    ring

/-- The majorant extended by zero off the positive axis. -/
def radial (J : Instance) (j u k : ℕ) := (Set.Ioi (0:ℝ)).indicator (major J j u k)

/-- The product majorant of the two differentiated weights. -/
def tensor (J : Instance) (j l u k : ℕ) (p : ℝ × ℝ) :=
  radial J j u k p.1 * radial J l 1 k p.2

theorem tensor_nonneg (J : Instance) (j l u k : ℕ) (p : ℝ × ℝ) :
    0 ≤ tensor J j l u k p := by
  unfold tensor radial
  exact mul_nonneg
    (Set.indicator_nonneg (fun _ h => major_pos J j u k h) _)
    (Set.indicator_nonneg (fun _ h => major_pos J l 1 k h) _)

theorem tensor_integrable (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) {u : ℕ} (hu : 0 < u) (j l k : ℕ)
    (hell : 2*((k:ℝ)+1) ≤ MellinBounds.ell J) :
    MeasureTheory.Integrable (tensor J j l u k) := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact ((major_integrable hs J hT hK hu j k hell).integrable_indicator
      measurableSet_Ioi).mul_prod
    ((major_integrable hs J hT hK one_pos l k hell).integrable_indicator measurableSet_Ioi)

/-- **The kernel is the product majorant against the Bessel factor.** -/
theorem norm_eq (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ) :
    ‖F J j l u v c p‖ =
      tensor J j l u 0 p * |bessel (order J) (4*π*√(v*p.1*p.2)/c)| := by
  by_cases hx : 0 < p.1
  · by_cases hy : 0 < p.2
    · rw [F, if_pos ⟨hx,hy⟩, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hx.le]
      simp only [tensor, radial, Set.indicator_of_mem (show p.1 ∈ Set.Ioi (0:ℝ) from hx),
        Set.indicator_of_mem (show p.2 ∈ Set.Ioi (0:ℝ) from hy), major, pow_zero,
        mul_one, Nat.cast_one, one_mul, div_mul_div_comm]
    · simp [F, hy, tensor, radial, Set.indicator]
  · simp [F, hx, tensor, radial, Set.indicator]

/-- **The differentiated kernel is smooth in the open quadrant.**  The
same statement as for the undifferentiated kernel of §5, with the two
differentiated weights in place of the smooth cutoffs; their smoothness
is the vertical Mellin integral differentiated under the integral sign. -/
theorem smooth (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) (c : ℕ) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    ContDiffAt ℝ ∞ (F J j l u v c) p := by
  have h1 : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ Prod.snd p := contDiffAt_snd
  have h3 := (contDiffAt_const (c := (u:ℝ))).mul h1
  have h4 := (contDiffAt_const (c := (v:ℝ))).mul h1
  have he := ((DiffTrace.WeightSmooth.weight_two J hT j
      (mul_pos (Nat.cast_pos.mpr hu) hx)).comp p h3).mul
    ((DiffTrace.WeightSmooth.weight_two J hT l hy).comp p h2)
  have hq := (h1.mul h2).sqrt (mul_pos hx hy).ne'
  have ht := (h4.mul h2).sqrt (mul_pos (mul_pos (Nat.cast_pos.mpr hv) hx) hy).ne'
  have hb := (Kernel.bessel_smooth (order J)).contDiffAt.comp p
    (((contDiffAt_const (c := 4*π)).mul ht).div_const c)
  have hd := (he.div hq (Real.sqrt_pos.mpr (mul_pos hx hy)).ne').mul hb
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp p hd).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hx),
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hy)] with q hq1 hq2
  rw [F,if_pos ⟨hq1,hq2⟩]
  rfl

/-- **The cut kernel is smooth with compact support in the quadrant.**
This is the form the double Poisson summation consumes. -/
theorem smooth_cut (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) (c : ℕ) (W : ℝ × ℝ → ℂ) (hw : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ {p | 0 < p.1 ∧ 0 < p.2}) :
    ContDiff ℝ ∞ (fun p => W p * F J j l u v c p) ∧
      HasCompactSupport (fun p => W p * F J j l u v c p) ∧
      ∀ p, W p * F J j l u v c p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.mul_right (f' := F J j l u v c), ?_⟩
  · intro p
    by_cases h : p ∈ tsupport W
    · exact hw.contDiffAt.mul (smooth J hT j l hu hv c (hs h).1 (hs h).2)
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport W).isOpen_compl.eventually_mem h] with q hq
      have hz : W q = 0 := by_contra fun hn => hq (subset_tsupport W hn)
      simp [hz]
  · intro p h
    exact hs (subset_tsupport W (left_ne_zero_of_mul h))

/-- **The differentiated kernel is measurable.** -/
theorem measurable (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) (c : ℕ) : Measurable (F J j l u v c) := by
  let Q : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
  have hq : MeasurableSet Q := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)
  have hc : ContinuousOn (F J j l u v c) Q :=
    fun _ h => (smooth J hT j l hu hv c h.1 h.2).continuousAt.continuousWithinAt
  classical
  have he : F J j l u v c = Q.piecewise (F J j l u v c) (fun _ => 0) := by
    funext p
    by_cases h : p ∈ Q
    · rw [Set.piecewise_eq_of_mem Q _ _ h]
    · rw [Set.piecewise, if_neg h, F, if_neg (show ¬ (0 < p.1 ∧ 0 < p.2) from h)]
  rw [he]
  exact hc.measurable_piecewise continuousOn_const hq

/-- **The differentiated kernel is integrable.** -/
theorem integrable (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 2 < T J)
    (hK : 2 < Sieve.K J) (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (c : ℕ) :
    MeasureTheory.Integrable (F J j l u v c) := by
  have hT1 : (1:ℝ) ≤ T J := by linarith
  apply (tensor_integrable hs J hT hK hu j l 0 (by push_cast; linarith)).mono'
    (measurable J hT1 j l hu hv c).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => (norm_eq J j l u v c p).trans_le
    (mul_le_of_le_one_right (tensor_nonneg J j l u 0 p) (Petersson.bessel_unit _ _))

/-- **The quadratic modulus bound for the differentiated kernel.**  The
Bessel factor is quadratic at the origin, which is where the saving in the
Poisson term comes from. -/
theorem modulus_bound (J : Instance) (hK : 4 ≤ Sieve.K J) (j l u : ℕ) {v c : ℕ}
    (hv : 0 < v) (hc : 0 < c) (p : ℝ × ℝ) :
    ‖F J j l u v c p‖ ≤ ((4*π)^2*v*(1/(c:ℝ)^2)) * tensor J j l u 1 p := by
  by_cases h : 0 < p.1 ∧ 0 < p.2
  · obtain ⟨hx,hy⟩ := h
    rw [norm_eq]
    refine (mul_le_mul_of_nonneg_left (Kernel.quadratic J hK (by positivity))
      (tensor_nonneg J j l u 0 p)).trans_eq ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [tensor, radial, Set.indicator_of_mem (show p.1 ∈ Set.Ioi (0:ℝ) from hx),
      Set.indicator_of_mem (show p.2 ∈ Set.Ioi (0:ℝ) from hy), major, pow_zero, pow_one]
    ring
  · rw [F, if_neg h, norm_zero]
    exact mul_nonneg (by positivity) (tensor_nonneg J j l u 1 p)


/-- **The integral of the modulus is small in the modulus of the cusp.** -/
theorem integral_bound (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 2 < T J)
    (hKs : 2 < Sieve.K J) (hK : 4 ≤ Sieve.K J) (hell : 4 ≤ MellinBounds.ell J)
    (j l : ℕ) {u v c : ℕ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) :
    (∫ p, ‖F J j l u v c p‖) ≤ ((4*π)^2*v*(∫ p, tensor J j l u 1 p)) * (1/(c:ℝ)^2) := by
  have ht := (tensor_integrable hs J hT hKs hu j l 1 (by push_cast; linarith)).const_mul
    ((4*π)^2*v*(1/(c:ℝ)^2))
  apply (MeasureTheory.integral_mono
    (integrable hs J hT hKs (by linarith) j l hu hv c).norm ht
    (modulus_bound J hK j l u hv hc)).trans_eq
  rw [MeasureTheory.integral_const_mul]
  ring

/-- **The moduli of the cusps are summable against the kernel.** -/
theorem summable_integrals (hs : DiffTrace.GaussianShift) (J : Instance) (hT : 2 < T J)
    (hKs : 2 < Sieve.K J) (hK : 4 ≤ Sieve.K J) (hell : 4 ≤ MellinBounds.ell J)
    (j l : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (fun c : ℕ => ∫ p, ‖F J j l u v (c+1) p‖) := by
  have hm := (summable_nat_add_iff (f := fun m : ℕ => 1/(m:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  exact Summable.of_nonneg_of_le
    (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
    (fun c => integral_bound hs J hT hKs hK hell j l hu hv (Nat.succ_pos c))
    (hm.mul_left ((4*π)^2*v*(∫ p, tensor J j l u 1 p)))


def G (J : Instance) (j l : ℕ) (u v x : ℝ) :=
  V J j (u*x)*(DiffTrace.B J (T J) l (v*x) - V J l (v*x))/x

end QuadraticTwists.Arithmetic.RankKernel
