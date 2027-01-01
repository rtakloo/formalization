import Manin.HomLocalCharacter
import Manin.HomLocalNormal
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral

/-! Proposition 13.1, local measures. Fourier inversion at a finite place for the character
of the global trace, and its comparison with vol(O_v) = N(d_v)^(-1/2). -/
namespace Manin
open IsDedekindDomain MeasureTheory
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open scoped Classical in
/-- The indicator function of the coset c + π^(-m) O_v. -/
noncomputable def homLocalCoset (c : v.adicCompletion K) (m : ℤ) (x : v.adicCompletion K) : ℂ :=
  if x - c ∈ homLocalBall v m then 1 else 0

/-- Coset indicators agree where the membership conditions agree. -/
theorem hom_local_coset_congr {c d x y : v.adicCompletion K} {m n : ℤ}
    (h : x - c ∈ homLocalBall v m ↔ y - d ∈ homLocalBall v n) :
    homLocalCoset v c m x = homLocalCoset v d n y := by
  by_cases hy : y - d ∈ homLocalBall v n
  · rw [homLocalCoset, homLocalCoset, if_pos (h.mpr hy), if_pos hy]
  · rw [homLocalCoset, homLocalCoset, if_neg (fun hx => hy (h.mp hx)), if_neg hy]

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

/-- A coset of a fractional module is measurable. -/
theorem hom_local_coset_measurable (c : v.adicCompletion K) (m : ℤ) :
    MeasurableSet {x | x - c ∈ homLocalBall v m} :=
  ((hom_local_ball_open v m).preimage (continuous_id.sub continuous_const)).measurableSet

/-- A bounded continuous function times a coset indicator is integrable. -/
theorem hom_local_coset_integrable (c w : v.adicCompletion K) (m : ℤ) (a : ℂ) :
    Integrable (fun y => (homLocalCharacter v (-(y * w)) : ℂ) * (a * homLocalCoset v c m y))
      μ := by
  classical
  have hS := hom_local_coset_measurable v c m
  have hfin : μ {x | x - c ∈ homLocalBall v m} < ⊤ := by
    have h : {x | x - c ∈ homLocalBall v m} =
        (fun x => x + -c) ⁻¹' (homLocalBall v m : Set (v.adicCompletion K)) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_preimage, sub_eq_add_neg, SetLike.mem_coe]
    rw [h, measure_preimage_add_right]
    exact (hom_local_ball_compact v m).measure_lt_top
  have h1 : Integrable (homLocalCoset v c m) μ := by
    have h := (integrable_indicator_iff hS).mpr
      (integrableOn_const.mpr (Or.inr hfin) : IntegrableOn (fun _ => (1 : ℂ)) _ μ)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    rfl
  have hcont : Continuous fun y : v.adicCompletion K =>
      (homLocalCharacter v (-(y * w)) : ℂ) :=
    continuous_subtype_val.comp ((hom_local_character_continuous v).comp
      (continuous_id.mul continuous_const).neg)
  refine (h1.const_mul a).bdd_mul hcont.aestronglyMeasurable ⟨1, fun y => ?_⟩
  exact (Circle.norm_coe _).le

/-- The integral of ψ(-yx) over π^(-m) O_v is its volume for x in the annihilator, and zero
for other x. -/
theorem hom_local_ball_integral (m : ℤ) (x : v.adicCompletion K) :
    ∫ y, (homLocalCharacter v (-(y * x)) : ℂ) * homLocalCoset v 0 m y ∂μ =
      μ.real (homLocalBall v m) * homLocalCoset v 0 (homLocalExponent v - m) x := by
  classical
  by_cases hx : x ∈ homLocalBall v (homLocalExponent v - m)
  · have h1 (y : v.adicCompletion K) :
        (homLocalCharacter v (-(y * x)) : ℂ) * homLocalCoset v 0 m y =
          (homLocalBall v m : Set (v.adicCompletion K)).indicator (fun _ => (1 : ℂ)) y := by
      rw [homLocalCoset, sub_zero]
      by_cases hy : y ∈ homLocalBall v m
      · have h2 := (hom_local_annihilator v m x).mpr hx (-y) ((homLocalBall v m).neg_mem hy)
        rw [mul_neg, mul_comm] at h2
        rw [h2, if_pos hy, Set.indicator_of_mem hy, Circle.coe_one, one_mul]
      · rw [if_neg hy, Set.indicator_of_not_mem hy, mul_zero]
    simp_rw [h1]
    rw [integral_indicator_const _ (hom_local_ball_open v m).measurableSet, homLocalCoset,
      sub_zero, if_pos hx, Complex.real_smul]
  · rw [homLocalCoset, sub_zero, if_neg hx, mul_zero]
    have h1 := (hom_local_annihilator v m x).not.mpr hx
    push_neg at h1
    obtain ⟨z, hz, hz1⟩ := h1
    set I := ∫ y, (homLocalCharacter v (-(y * x)) : ℂ) * homLocalCoset v 0 m y ∂μ with hI
    have h2 : I = (homLocalCharacter v (x * z) : ℂ) * I := by
      conv_lhs => rw [hI, ← integral_add_right_eq_self _ (-z)]
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have h3 : -((y + -z) * x) = x * z + -(y * x) := by ring
      have h4 : homLocalCoset v 0 m (y + -z) = homLocalCoset v 0 m y := by
        refine hom_local_coset_congr v ?_
        rw [sub_zero, sub_zero]
        exact (homLocalBall v m).add_mem_cancel_right ((homLocalBall v m).neg_mem hz)
      simp only [h3, h4, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    have h3 : ((homLocalCharacter v (x * z) : ℂ) - 1) * I = 0 := by
      rw [sub_mul, one_mul, ← h2, sub_self]
    refine (mul_eq_zero.mp h3).resolve_left fun h4 => hz1 ?_
    exact Circle.ext (by rw [Circle.coe_one]; exact sub_eq_zero.mp h4)

/-- The Fourier transform of the indicator of c + π^(-m) O_v. -/
theorem hom_local_coset_fourier (c : v.adicCompletion K) (m : ℤ) (w : v.adicCompletion K) :
    Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v c m) w =
      (homLocalCharacter v (-(w * c)) : ℂ) *
        (μ.real (homLocalBall v m) * homLocalCoset v 0 (homLocalExponent v - m) w) := by
  rw [← hom_local_ball_integral v μ m w, Fourier.fourierIntegral_def, ← integral_const_mul,
    ← integral_add_right_eq_self _ c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h : -((y + c) * w) = -(w * c) + -(y * w) := by ring
  have h1 : homLocalCoset v c m (y + c) = homLocalCoset v 0 m y :=
    hom_local_coset_congr v (by rw [add_sub_cancel_right, sub_zero])
  simp only [h, h1, AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul,
    mul_assoc]

/-- The product of the volumes of a fractional module and its annihilator. -/
theorem hom_local_dual_volumes (m : ℤ) :
    μ.real (homLocalBall v m) * μ.real (homLocalBall v (homLocalExponent v - m)) =
      μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
        μ.real (homLocalInverseDifferent v) := by
  have hN := (hom_local_place_pos v).ne'
  rw [homLocalInverseDifferent, hom_local_ball_measure, hom_local_ball_measure,
    hom_local_ball_measure v μ (homLocalExponent v), zpow_sub₀ hN]
  field_simp
  ring

/-- The double Fourier transform of a coset indicator, at every point. -/
theorem hom_local_coset_double (c : v.adicCompletion K) (m : ℤ) (x : v.adicCompletion K) :
    Fourier.fourierIntegral (homLocalCharacter v) μ
      (Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v c m)) x =
        ((μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
          μ.real (homLocalInverseDifferent v) : ℝ) : ℂ) * homLocalCoset v c m (-x) := by
  have h1 := hom_local_ball_integral v μ (homLocalExponent v - m) (x + c)
  rw [Fourier.fourierIntegral_def]
  have h2 (y : v.adicCompletion K) : homLocalCharacter v (-(y * x)) •
      Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v c m) y =
        (μ.real (homLocalBall v m) : ℂ) * ((homLocalCharacter v (-(y * (x + c))) : ℂ) *
          homLocalCoset v 0 (homLocalExponent v - m) y) := by
    have h3 : -(y * (x + c)) = -(y * x) + -(y * c) := by ring
    rw [hom_local_coset_fourier, h3, AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul,
      Circle.coe_mul]
    ring
  simp_rw [h2]
  rw [integral_const_mul, h1, ← hom_local_dual_volumes v μ m, sub_sub_cancel,
    Complex.ofReal_mul, mul_assoc]
  congr 2
  refine hom_local_coset_congr v ?_
  rw [sub_zero]
  have h4 : x + c ∈ homLocalBall v m ↔ -x - c ∈ homLocalBall v m := by
    rw [← neg_mem_iff (x := x + c)]
    have h5 : -(x + c) = -x - c := by ring
    rw [h5]
  exact h4

end Manin
