import QuadraticTwists.MellinBounds
import QuadraticTwists.Petersson
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # The uniform first moment (2.2) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.FirstMoment
open MeasureTheory Sieve TraceError Functional

/-- All standard inputs for (2.2). The primitive twists are real by
the order condition. The instance includes the basis and continuation. -/
structure External : Prop where
  real_form : ∀ J : Instance, ∀ i n, (Arithmetic.coeff (J.F.forms i) n).im = 0
  lau : ∀ J : Instance, sign J.F J.D = 1 → ∀ i, Nonempty (Completion J i)
  petersson : Petersson.Inputs
  contour : MellinBounds.Inputs

theorem chi_real (D : Twist) (n : ℕ) : D.value n = ((D.value n).re : ℂ) := by
  by_cases hu : IsUnit (n : ZMod D.q)
  · have h : D.value n ^ 2 = 1 := by
      rw [Twist.value,← MulChar.pow_apply' D.χ (by norm_num : 2 ≠ (0 : ℕ)),
        D.quadratic,MulChar.one_apply hu]
    rcases sq_eq_one_iff.mp h with e|e <;> simp [e]
  · simp [Twist.value,D.χ.map_nonunit hu]

theorem real_coeff (H : External) (J : Instance) : RealCoefficients J := by
  intro i n
  unfold coefficients
  exact congrArg₂ (· * ·) (chi_real J.D n) (Complex.ext rfl (by simp [H.real_form]))

theorem character (D : Twist) (n : ℕ) : |alpha D n| ≤ 1 := by
  by_cases h : n = 0
  · simp [alpha,h]
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hn : |(D.value n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (D.χ.norm_le_one _)
  rw [alpha,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_one (by positivity)).mpr (hn.trans (Real.one_le_sqrt.mpr ht))

theorem shift (H : MellinBounds.Inputs) : ResidueShift := by
  intro F ha hb
  obtain ⟨M,hM⟩ := hb
  have ht := H.shift (-2) F (by norm_num) (fun z _ => (ha z (Set.mem_univ z)).differentiableAt)
    (by
      refine ⟨M,fun z hz => hM z ?_⟩
      rw [Set.uIcc_comm,Set.uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hz
      exact abs_le.mpr hz)
  rw [if_pos (by norm_num : (-2:ℝ)<0)] at ht
  have hc : (∫ t : ℝ, g (-s t) * F (-s t)) = MellinBounds.verticalAt (-2) F := by
    let f := fun t : ℝ => g (MellinBounds.line (-2) t) * F (MellinBounds.line (-2) t)
    change _ = ∫ t, f t
    rw [← integral_neg_eq_self f volume]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      have e : -s t = MellinBounds.line (-2) (-t) := by simp [s,MellinBounds.line]; ring
      dsimp only [f]
      rw [e])
  rw [hc]
  simpa [vertical,MellinBounds.verticalAt,s,MellinBounds.line] using ht

theorem construction {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (H : External) :
    FirstConstruction η A := by
  intro M hm
  obtain ⟨B,K₁,hB,h⟩ := MellinBounds.estimates M hm H.contour
  obtain ⟨D,K₂,_,tr⟩ := Petersson.estimates η A hη hA H.petersson
  have hb := le_max_left B D
  have hd := le_max_right B D
  refine ⟨max B D,max K₁ K₂,hB.trans hb,?_⟩
  intro J hadm hK
  obtain ⟨hk,hw,hup,hlo⟩ := h J (max_le_iff.mp hK).1
  obtain ⟨hfull,hsmall⟩ := tr J (max_le_iff.mp hK).2
  have hj : 0 < K J := zero_lt_one.trans (weight_gt J)
  refine ⟨V J,fun i => symmetric J i (H.lau J hadm i).some (shift H.contour) hk
    (real_coeff H J),character J.D,fun n hn => (hw n hn).trans hb,?_,?_,?_,?_⟩
  · intro n hn
    exact (hup n hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity))
  · intro n hn
    exact (hlo n hn).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  · intro r n hr hR hn
    exact (hfull r n hr hR hn).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  · intro r n hr hn hn'
    exact (hsmall r n hr hn hn').trans (mul_le_mul_of_nonneg_right hd (by positivity))

/-- Equation (2.2). The constants are chosen before J and r. -/
theorem uniform {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (H : External) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ,
      FirstRange J η r →
      |mean J.F (fun i => eigen J.F i r * central J i) -
        2*(J.D.value r).re / Real.sqrt (r:ℝ)| ≤ C * K J ^ (-A) :=
  first_deduction hη hA (construction hη hA H)



theorem center_real (H : External) (J : Instance) (h : sign J.F J.D = 1)
    (i : Fin J.F.d) : (central J i : ℂ) = J.X.central i := by
  obtain ⟨L⟩ := H.lau J h i
  have hi := MellinBounds.integrable_kernel J
  have X := (integrate J i L hi).mul_left 2
  rw [double J i L (shift H.contour)] at X
  have Y := Complex.ofRealCLM.hasSum (symmetric J i L (shift H.contour) hi (real_coeff H J))
  apply HasSum.unique Y
  apply X.congr_fun
  intro n
  rw [integrated,normalize J i (real_coeff H J),← MellinBounds.real_weight]
  simp [coeffV]
  ring

/-- The literal complex error at weight K, uniformly in admissible
primitive quadratic characters, including the trivial character. -/
theorem equation_2_2 {η A : ℝ} (hη : 0 < η) (hA : 0 < A) (H : External) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J →
      sign J.F J.D = 1 → ∀ r : ℕ, 1 ≤ r → (J.D.q:ℝ)*r ≤ K J ^ (1-η) →
      ‖(∑ i, (weight J.F i : ℂ) * eigen J.F i r * J.X.central i) -
        2*J.D.value r / (Real.sqrt (r:ℝ) : ℂ)‖ ≤ C * K J ^ (-A) := by
  obtain ⟨C,K₀,hc,hu⟩ := uniform hη hA H
  refine ⟨C,K₀,hc,?_⟩
  intro J hk he r hr hq
  have hh := hu J hk r ⟨he,hr,hq⟩
  rw [← Real.norm_eq_abs,← Complex.norm_real] at hh
  unfold mean at hh
  push_cast at hh
  simp_rw [center_real H J he, ← chi_real J.D] at hh
  simpa only [mul_assoc] using hh

end QuadraticTwists.Arithmetic.FirstMoment
