import QuadraticTwists.RankKernel

/-!
# A uniform archimedean envelope for the differentiated weight

`RankJetBound.B_bound` bounds the residue polynomial of §21.1 for one
instance, with a constant from compactness.  The tail estimates of §§6-7
need the same bound with a constant that precedes the instance.  The
uniform Stirling formula already assumed in `StirlingRatio` gives it: on
the half disc the archimedean factor is `exp z` times the Stirling ratio
at `K/2` and a bounded exponential, so its modulus is at most an absolute
constant as soon as `K` is large.  Cauchy's estimate then bounds its jets
geometrically, with the same constant for every instance, and the
residue polynomial and the weight near the origin follow.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankUniform
open Real Filter Metric
open DiffTrace (arch StirlingRatio ratio arch_eq arch_diff jet residue)
open DiffTrace.JetBound (jet_le residue_le)
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The archimedean factor is bounded on the half disc, uniformly in
the instance.** -/
theorem arch_norm (st : StirlingRatio) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ K q T : ℝ, K₀ ≤ K → 0 < q → 1 ≤ T → T = Real.log (K*q) →
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖arch K q T z‖ ≤ C := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (st 1 one_pos)
  refine ⟨2 * Real.exp 1 * Real.exp (Real.log (4*Real.pi)), max (2*x₀) 1, by positivity, ?_⟩
  intro K q T hK hq hT hTe z hz
  obtain ⟨hK₀,hK₁⟩ := max_le_iff.mp hK
  have hKpos : (0:ℝ) < K := by linarith
  have hT0 : T ≠ 0 := by linarith
  have hzT : ‖z/T‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < T)]
    rw [div_le_one (by linarith)]
    linarith
  have hr : ‖ratio (K/2) (z/T) - 1‖ < 1 := hx₀ (K/2) (by linarith) _ hzT
  have hratio : ‖ratio (K/2) (z/T)‖ ≤ 2 := by
    have h := norm_sub_norm_le (ratio (K/2) (z/T)) 1
    rw [norm_one] at h
    linarith [h.trans_lt hr]
  have hre : (z/T).re ≤ 1 ∧ -1 ≤ (z/T).re := by
    have h1 := Complex.abs_re_le_norm (z/T)
    constructor
    · linarith [(le_abs_self (z/T).re).trans (h1.trans hzT)]
    · linarith [(neg_abs_le (z/T).re), h1.trans hzT]
  have h1 : ‖Complex.exp z‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    linarith [(le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hz)]
  have h2 : ‖Complex.exp (-((Real.log (4*Real.pi) : ℝ):ℂ)*(z/T))‖ ≤ Real.exp (Real.log (4*Real.pi)) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have he : (-((Real.log (4*Real.pi) : ℝ):ℂ)*(z/T)).re
        = -(Real.log (4*Real.pi)) * (z/T).re := by
      simp [Complex.mul_re]
    rw [he]
    have hl : 0 ≤ Real.log (4*Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    nlinarith [hre.2]
  rw [arch_eq hKpos hq hTe hT0 z, norm_mul, norm_mul]
  calc ‖Complex.exp z‖ * (‖ratio (K/2) (z/T)‖ *
        ‖Complex.exp (-((Real.log (4*Real.pi) : ℝ):ℂ)*(z/T))‖)
      ≤ Real.exp 1 * (2 * Real.exp (Real.log (4*Real.pi))) := by
        refine mul_le_mul h1 (mul_le_mul hratio h2 (norm_nonneg _) (by norm_num))
          (by positivity) (by positivity)
    _ = _ := by ring

/-- **The jets of the archimedean factor grow geometrically, with an
absolute constant.** -/
theorem jet_arch (st : StirlingRatio) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ K q T : ℝ, K₀ ≤ K → 0 < q → 1 ≤ T → T = Real.log (K*q) →
      ∀ i : ℕ, |jet (arch K q T) i| ≤ C * 2^i := by
  obtain ⟨C,K₀,hC,h⟩ := arch_norm st
  refine ⟨C, max K₀ 3, hC, ?_⟩
  intro K q T hK hq hT hTe i
  obtain ⟨hK₀,hK₁⟩ := max_le_iff.mp hK
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball (0:ℂ) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    exact mem_ball_zero_iff.mpr (by linarith)
  have hd := (arch_diff (K := K) (q := q) (T := T) (by linarith) hT).mono hsub
  have hb : ∀ θ : ℝ, ‖arch K q T (circleMap 0 (1/2) θ)‖ ≤ C := by
    intro θ
    refine h K q T hK₀ hq hT hTe _ ?_
    rw [norm_circleMap_zero, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hj := jet_le (M := C) (r := 1/2) (by norm_num) hd hb i
  simpa using hj

/-- **The residue polynomial of §21.1, uniformly in the instance.** -/
theorem B_uniform (st : StirlingRatio) (j : ℕ) :
    ∃ M K₀ : ℝ, 0 ≤ M ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 1 ≤ T I →
      ∀ x : ℝ, 0 < x → |DiffTrace.B I (T I) j x| ≤ M * Real.exp (|Real.log x| / T I) := by
  obtain ⟨C,K₀,hC,h⟩ := jet_arch st
  refine ⟨(j.factorial : ℝ) * (C * 2^j), max K₀ 3, by positivity, ?_⟩
  intro I hK hT x hx
  obtain ⟨hK₀,hK₁⟩ := max_le_iff.mp hK
  have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have hTe : T I = Real.log (Sieve.K I * (I.D.q:ℝ)) := rfl
  have ht' : T I ≠ 0 := by linarith
  have hxe : Real.exp (T I * (Real.log x / T I)) = x := by
    rw [mul_div_cancel₀ _ ht', Real.exp_log hx]
  have he : DiffTrace.B I (T I) j x
      = residue j (jet (arch (Sieve.K I) (I.D.q:ℝ) (T I))) (Real.log x / T I) := by
    have hB := DiffTrace.B_eq I hT (by linarith) j (Real.log x / T I)
    rwa [hxe] at hB
  rw [he]
  refine le_trans (residue_le (h (Sieve.K I) (I.D.q:ℝ) (T I) hK₀ hq hT hTe) j (Real.log x / T I))
    (le_of_eq ?_)
  congr 1
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < T I)]

/-- **Near the origin the differentiated weight has a uniform envelope.**
The small power is the one the residue polynomial leaves. -/
theorem V_near_uniform (st : StirlingRatio) (hs : DiffTrace.GaussianShift) (j : ℕ) :
    ∃ M K₀ : ℝ, 0 ≤ M ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 1 ≤ T I →
      2 ≤ MellinBounds.ell I → ∀ x : ℝ, 0 < x → x ≤ 1 →
        |RankKernel.V I j x| ≤ M * x^(-(1/T I)) := by
  obtain ⟨M₁,K₀,hM₁,hB⟩ := B_uniform st j
  have hc : 0 ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 :=
    mul_nonneg (DiffTrace.cap_nonneg j)
      (by unfold SmoothMellin.lowerAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity))
  refine ⟨M₁ + DiffTrace.cap j * SmoothMellin.lowerAt 0 1, max K₀ 3, by linarith, ?_⟩
  intro I hK hT hell x hx hx1
  obtain ⟨hK₀,hK₁⟩ := max_le_iff.mp hK
  have hT0 : (0:ℝ) < T I := by linarith
  have hq : (1:ℝ) ≤ (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have hkq : (1:ℝ) ≤ Sieve.K I * (I.D.q:ℝ) := by nlinarith
  have hone : (1:ℝ) ≤ x^(-(1/T I)) := by
    rw [Real.rpow_def_of_pos hx, Real.one_le_exp_iff]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    have hpos : 0 ≤ (1/T I) := by positivity
    nlinarith
  have hBx : |DiffTrace.B I (T I) j x| ≤ M₁ * x^(-(1/T I)) := by
    refine le_trans (hB I hK₀ hT x hx) (le_of_eq ?_)
    congr 1
    rw [Real.rpow_def_of_pos hx, abs_of_nonpos (Real.log_nonpos hx.le hx1)]
    congr 1
    field_simp
  have hdiff : |RankKernel.V I j x - DiffTrace.B I (T I) j x|
      ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T I)) := by
    have h := DiffTrace.V_low I hs hT j 0 (m := 1) (by norm_num) (by simpa using hell) hx
    simp only [Function.iterate_zero_apply] at h
    refine le_trans h ?_
    have hxq : (x/(Sieve.K I * (I.D.q:ℝ)))^1 ≤ 1 := by
      rw [pow_one, div_le_one (by linarith)]
      linarith
    calc DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * (x/(Sieve.K I * (I.D.q:ℝ)))^1)
        ≤ DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxq ?_)
            (DiffTrace.cap_nonneg j)
          unfold SmoothMellin.lowerAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
      _ = DiffTrace.cap j * SmoothMellin.lowerAt 0 1 := by ring
      _ ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T I)) :=
          le_mul_of_one_le_right hc hone
  calc |RankKernel.V I j x|
      ≤ |DiffTrace.B I (T I) j x| + |RankKernel.V I j x - DiffTrace.B I (T I) j x| := by
        have h := abs_add (DiffTrace.B I (T I) j x) (RankKernel.V I j x - DiffTrace.B I (T I) j x)
        simpa using h
    _ ≤ M₁ * x^(-(1/T I)) + DiffTrace.cap j * SmoothMellin.lowerAt 0 1 * x^(-(1/T I)) :=
        add_le_add hBx hdiff
    _ = (M₁ + DiffTrace.cap j * SmoothMellin.lowerAt 0 1) * x^(-(1/T I)) := by ring

/-- **The middle range.**  Between one and the scale of the weight the
residue polynomial is of bounded size, so the weight is bounded. -/
theorem V_mid_uniform (st : StirlingRatio) (hs : DiffTrace.GaussianShift) (j : ℕ) :
    ∃ M K₀ : ℝ, 0 ≤ M ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 1 ≤ T I →
      2 ≤ MellinBounds.ell I → ∀ x : ℝ, 1 ≤ x → x ≤ Sieve.K I * (I.D.q:ℝ) →
        |RankKernel.V I j x| ≤ M := by
  obtain ⟨MB,K₀,hMB,hB⟩ := B_uniform st j
  have hc : 0 ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 :=
    mul_nonneg (DiffTrace.cap_nonneg j)
      (by unfold SmoothMellin.lowerAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity))
  refine ⟨MB * Real.exp 1 + DiffTrace.cap j * SmoothMellin.lowerAt 0 1,
    max K₀ 3, by positivity, ?_⟩
  intro I hK hT hell x hx1 hx2
  obtain ⟨hK₀,hK₁⟩ := max_le_iff.mp hK
  have hT0 : (0:ℝ) < T I := by linarith
  have hx : (0:ℝ) < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogle : Real.log x ≤ T I := by
    have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
    have : T I = Real.log (Sieve.K I * (I.D.q:ℝ)) := rfl
    rw [this]
    exact Real.log_le_log hx hx2
  have hBx : |DiffTrace.B I (T I) j x| ≤ MB * Real.exp 1 := by
    refine le_trans (hB I hK₀ hT x hx) (mul_le_mul_of_nonneg_left ?_ hMB)
    rw [Real.exp_le_exp, abs_of_nonneg hlog, div_le_one hT0]
    exact hlogle
  have hdiff : |RankKernel.V I j x - DiffTrace.B I (T I) j x|
      ≤ DiffTrace.cap j * SmoothMellin.lowerAt 0 1 := by
    have h := DiffTrace.V_low I hs hT j 0 (m := 1) (by norm_num) (by simpa using hell) hx
    simp only [Function.iterate_zero_apply] at h
    refine le_trans h ?_
    have hq1 : (1:ℝ) ≤ (I.D.q:ℝ) := by exact_mod_cast I.D.positive
    have hkq : (0:ℝ) < Sieve.K I * (I.D.q:ℝ) := by nlinarith
    have hxq : (x/(Sieve.K I * (I.D.q:ℝ)))^1 ≤ 1 := by
      rw [pow_one, div_le_one hkq]
      exact hx2
    have hl : 0 ≤ SmoothMellin.lowerAt 0 1 := by
      unfold SmoothMellin.lowerAt
      exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity)
    calc DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * (x/(Sieve.K I * (I.D.q:ℝ)))^1)
        ≤ DiffTrace.cap j * (SmoothMellin.lowerAt 0 1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxq hl)
            (DiffTrace.cap_nonneg j)
      _ = _ := by ring
  calc |RankKernel.V I j x|
      ≤ |DiffTrace.B I (T I) j x| + |RankKernel.V I j x - DiffTrace.B I (T I) j x| := by
        have h := abs_add (DiffTrace.B I (T I) j x) (RankKernel.V I j x - DiffTrace.B I (T I) j x)
        simpa using h
    _ ≤ _ := add_le_add hBx hdiff

/-- The envelope of the differentiated weight.  The small power
`x^(-1/T)` is what the residue polynomial leaves near the origin; the
smooth weight of §5 satisfies the same bound without it. -/
def Decay (I : Instance) (j : ℕ) (C M : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → |RankKernel.V I j x| ≤
    C * x^(-(1/T I)) * (1+x/(Sieve.K I * (I.D.q:ℝ)))^(-(M+2))

set_option maxHeartbeats 1000000 in
/-- **The envelope holds with a constant that precedes the instance.**
Near the origin it is the residue polynomial, in the middle range the
boundedness of the weight, and beyond the scale the shifted contour of
`V_high` with two spare powers. -/
theorem decay_uniform (st : StirlingRatio) (hs : DiffTrace.GaussianShift) (j : ℕ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ I : Instance, K₀ ≤ Sieve.K I → 1 ≤ T I →
      2 ≤ MellinBounds.ell I → ((⌈M+2⌉₊:ℝ)+1) ≤ MellinBounds.ell I → Decay I j C M := by
  obtain ⟨M₁,K₁,hM₁,hnear⟩ := V_near_uniform st hs j
  obtain ⟨M₂,K₂,hM₂,hmid⟩ := V_mid_uniform st hs j
  set m : ℕ := ⌈M+2⌉₊+1 with hmdef
  have hU : 0 ≤ DiffTrace.cap j * SmoothMellin.upperAt 0 m :=
    mul_nonneg (DiffTrace.cap_nonneg j)
      (by unfold SmoothMellin.upperAt
          exact mul_nonneg (SmoothMellin.massAt_nonneg _ _) (by positivity))
  set U := DiffTrace.cap j * SmoothMellin.upperAt 0 m with hUdef
  have he1 : (1:ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine ⟨(M₁ + M₂ + U) * Real.exp 1 * (2:ℝ)^(M+2), max (max K₁ K₂) 3, by positivity, ?_⟩
  intro I hK hT hell hell' x hx
  obtain ⟨hK',hK₃⟩ := max_le_iff.mp hK
  obtain ⟨hK₁,hK₂⟩ := max_le_iff.mp hK'
  set P := (2:ℝ)^(M+2) with hPdef
  set N := (2:ℝ)^(-(M+2)) with hNdef
  set A := (M₁ + M₂ + U) * Real.exp 1 with hAdef
  set C := A * P with hCdef
  set a := -(1/T I) with hadef
  set Q := Sieve.K I * (I.D.q:ℝ) with hQdef
  have hT0 : (0:ℝ) < T I := by linarith
  have hq1 : (1:ℝ) ≤ (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have hQ1 : (1:ℝ) < Q := by rw [hQdef]; nlinarith
  have hQ0 : (0:ℝ) < Q := by linarith
  have hTe : T I = Real.log Q := rfl
  have h2p : (0:ℝ) < (2:ℝ)^(M+2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2id : (2:ℝ)^(M+2) * (2:ℝ)^(-(M+2)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show M+2+(-(M+2)) = 0 by ring, Real.rpow_zero]
  have hMnn : -(M+2) ≤ 0 := by linarith
  have hPN : P * N = 1 := h2id
  have hAe : A * Real.exp (-1) = M₁ + M₂ + U := by
    rw [hAdef, mul_assoc, ← Real.exp_add]
    norm_num
  have hnorm : ∀ y : ℝ, C * y * N = A * y := by
    intro y
    rw [hCdef, mul_right_comm A P y, mul_assoc, hPN, mul_one]
  have hxa : (0:ℝ) < x^a := Real.rpow_pos_of_pos hx _
  have hpow : x^a = Real.exp (-(Real.log x / T I)) := by
    rw [hadef, Real.rpow_def_of_pos hx]
    congr 1
    field_simp
  have hsmall : x ≤ Q → (2:ℝ)^(-(M+2)) ≤ (1+x/Q)^(-(M+2)) := by
    intro hxQ
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hMnn
    have : x/Q ≤ 1 := (div_le_one hQ0).mpr hxQ
    linarith
  rcases le_or_lt x 1 with hx1|hx1
  · -- near the origin: the residue polynomial
    refine le_trans (hnear I hK₁ hT hell x hx hx1) (le_trans ?_
      (mul_le_mul_of_nonneg_left (hsmall (by linarith)) (by positivity : (0:ℝ) ≤ C * x^a)))
    have hstep : M₁ ≤ (M₁ + M₂ + U) * Real.exp 1 := by nlinarith
    calc M₁ * x^a ≤ A * x^a := mul_le_mul_of_nonneg_right hstep hxa.le
      _ = C * x^a * N := (hnorm _).symm
  rcases le_or_lt x Q with hx2|hx2
  · -- the middle range: the weight is bounded
    have hlog : Real.log x ≤ T I := by
      rw [hTe]; exact Real.log_le_log hx hx2
    have hxe : Real.exp (-1) ≤ x^a := by
      rw [hpow, Real.exp_le_exp, neg_le_neg_iff, div_le_one hT0]
      exact hlog
    refine le_trans (hmid I hK₂ hT hell x hx1.le hx2) (le_trans ?_
      (mul_le_mul_of_nonneg_left (hsmall hx2) (by positivity : (0:ℝ) ≤ C * x^a)))
    have hstep : M₂ ≤ A * Real.exp (-1) := by
      rw [hAe]
      linarith
    calc M₂ ≤ A * Real.exp (-1) := hstep
      _ ≤ A * x^a := mul_le_mul_of_nonneg_left hxe (by positivity)
      _ = C * x^a * N := (hnorm _).symm
  · -- beyond the scale: the shifted contour
    set t := x/Q with htdef
    have ht1 : (1:ℝ) < t := by rw [htdef, lt_div_iff₀ hQ0]; linarith
    have ht0 : (0:ℝ) < t := by linarith
    have hvh : |RankKernel.V I j x| ≤ U * t^(-(m:ℝ)) := by
      have h := DiffTrace.V_high I hs hT j 0 (m := m)
        (by positivity) (by rw [hmdef]; push_cast; linarith) hx
      simp only [Function.iterate_zero_apply] at h
      have hconv : (Q/x)^m = t^(-(m:ℝ)) := by
        rw [htdef, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
      refine le_trans h (le_of_eq ?_)
      rw [hUdef, mul_assoc, hconv]
    refine le_trans hvh ?_
    -- the envelope beyond the scale
    have henv : (2:ℝ)^(-(M+2)) * t^(-(M+2)) ≤ (1+x/Q)^(-(M+2)) := by
      have hle : 1 + x/Q ≤ 2*t := by rw [htdef]; linarith [(one_lt_div hQ0).mpr hx2]
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos (by positivity) hle hMnn)
      rw [Real.mul_rpow (by norm_num) ht0.le]
    have hxexp : Real.exp (-1) * t^(-(1:ℝ)) ≤ x^a := by
      have hlogx : Real.log x = T I + Real.log t := by
        rw [htdef, Real.log_div hx.ne' hQ0.ne', hTe]
        ring
      have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      rw [hpow, hlogx, Real.rpow_neg_one, ← Real.exp_log ht0, ← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [add_div, div_self hT0.ne']
      have hdiv : Real.log t / T I ≤ Real.log t := by
        rw [div_le_iff₀ hT0]
        nlinarith
      rw [Real.exp_log ht0] at *
      linarith
    calc U * t^(-(m:ℝ))
        ≤ (M₁ + M₂ + U) * (t^(-(1:ℝ)) * t^(-(M+2))) := by
          have hmle : -(m:ℝ) ≤ -(1:ℝ) + -(M+2) := by
            rw [hmdef]
            have := Nat.le_ceil (M+2)
            push_cast
            linarith
          have hstep : t^(-(m:ℝ)) ≤ t^(-(1:ℝ) + -(M+2)) :=
            Real.rpow_le_rpow_of_exponent_le ht1.le hmle
          rw [Real.rpow_add ht0] at hstep
          refine mul_le_mul (by linarith) hstep (Real.rpow_nonneg ht0.le _) (by linarith)
      _ = A * (Real.exp (-1) * t^(-(1:ℝ))) * t^(-(M+2)) := by
          rw [← hAe]
          ring
      _ ≤ A * x^a * t^(-(M+2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxexp (by positivity))
            (Real.rpow_nonneg ht0.le _)
      _ = C * x^a * (N * t^(-(M+2))) := by
          rw [← hnorm (x^a)]
          ring
      _ ≤ C * x^a * (1+x/Q)^(-(M+2)) :=
          mul_le_mul_of_nonneg_left henv (by positivity)

end QuadraticTwists.Arithmetic.RankUniform