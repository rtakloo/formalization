import QuadraticTwists.ActiveBasic
import QuadraticTwists.ShortArc
import QuadraticTwists.PositiveAngle

/-! # The active angular integral and the positive-cosine cutoff
The integral in the radial variable is evaluated after the hyperbolic
substitution. The angular factor and the quadratic oscillation have
modulus one, allowing a common compactly supported majorant. -/
noncomputable section
namespace QuadraticTwists.Active
open MeasureTheory Real Set Saddle

variable {f : ℝ → ℝ → ℂ} {R : ℝ}

def rectangle (R : ℝ) : Set (ℝ × ℝ) := Icc (1/2:ℝ) 2 ×ˢ Icc (-R) R

theorem rectangle_compact (R : ℝ) : IsCompact (rectangle R) :=
  isCompact_Icc.prod isCompact_Icc

def profile (f : ℝ → ℝ → ℂ) (σ U : ℝ) (p : ℝ × ℝ) :=
  f p.1 p.2 * wave (-σ*U*p.1*p.2^2)

theorem profile_continuous (hf : Continuous (Function.uncurry f)) (σ U : ℝ) :
    Continuous (profile f σ U) := hf.mul (by unfold wave; fun_prop)

theorem profile_support (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R)
    (σ U : ℝ) : Function.support (profile f σ U) ⊆ rectangle R := by
  intro p hp
  obtain ⟨hw,hw',hh⟩ := hs p.1 p.2 (left_ne_zero_of_mul hp)
  exact ⟨⟨hw,hw'⟩,abs_le.mp hh⟩

theorem profile_integrable (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U : ℝ) :
    Integrable (profile f σ U) :=
  (profile_continuous hf σ U).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (rectangle_compact R) (profile_support hs σ U))

def block (C T ν w r : ℝ) := wave (w*(C*sin r-T) - ν*r)

def weighted (g : ℝ × ℝ → ℂ) (a : ℝ → ℝ) (C T ν : ℝ) (p : ℝ × ℝ) (r : ℝ) :=
  g p * ((a r:ℂ) * block C T ν p.1 r)

variable {g : ℝ × ℝ → ℂ} {a : ℝ → ℝ}

theorem weighted_integrable (hg : Integrable g) (ha : Continuous a)
    (hb : ∀ r, |a r| ≤ 1) (C T ν : ℝ) :
    Integrable (Function.uncurry (weighted g a C T ν))
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioc (-π) π))) := by
  have ht : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (-π) π) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw : Continuous (fun x : (ℝ × ℝ) × ℝ => (a x.2:ℂ) * block C T ν x.1.1 x.2) := by
    unfold block wave
    fun_prop
  apply (hg.norm.mul_prod ht.integrable).mono' (hg.aestronglyMeasurable.fst.mul hw.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,Function.uncurry,weighted,block,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    wave_norm,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg (g x.1)) (hb x.2)

theorem source (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U C ν : ℝ) :
    (∫ h : ℝ, ∫ w in Ioi (0:ℝ), f w h * ∫ r in -π..π,
      wave (w*(C*sin r-2*σ*U) - ν*r - σ*U*w*h^2)) =
    ∫ p : ℝ × ℝ, ∫ r in Ioc (-π) π,
      weighted (profile f σ U) (fun _ => 1) C (2*σ*U) ν p r := by
  have hi := (weighted_integrable (profile_integrable hf hs σ U)
    (continuous_const (y:=(1:ℝ))) (fun _ => by simp) C (2*σ*U) ν).integral_prod_left
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  simp only [Function.uncurry] at hi
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [weighted,profile,block,Complex.ofReal_one,one_mul]
    rw [show w*(C*sin r-2*σ*U) - ν*r - σ*U*w*h^2 =
      -σ*U*w*h^2 + (w*(C*sin r-2*σ*U)-ν*r) by ring,wave_add,mul_assoc (f w h)]
  · intro w hw
    have hz : f w h = 0 := by_contra fun hn =>
      hw (show 0 < w by linarith [(hs w h hn).1])
    rw [hz,zero_mul]

theorem reorder (hg : Integrable g) (ha : Continuous a)
    (hb : ∀ r, |a r| ≤ 1) (C T ν : ℝ) :
    (∫ p : ℝ × ℝ, ∫ r in Ioc (-π) π, weighted g a C T ν p r) =
      ∫ r in -π..π, (a r:ℂ)*wave (-ν*r)*
        fourier (fun w => ∫ h, g (w,h)) (C*sin r-T) := by
  have hi := weighted_integrable hg ha hb C T ν
  rw [integral_integral_swap hi,intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have hj : Integrable (fun p : ℝ × ℝ => weighted g a C T ν p r) := by
    have hc : Continuous (fun p : ℝ × ℝ => (a r:ℂ) * block C T ν p.1 r) := by
      unfold block wave; fun_prop
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with p
    simp only [weighted,block,norm_mul,Complex.norm_real,Real.norm_eq_abs,wave_norm,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb r)
  rw [Measure.volume_eq_prod ℝ ℝ] at hj ⊢
  dsimp only
  rw [integral_prod _ hj,fourier,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [weighted,block,integral_mul_const]
  rw [show w*(C*sin r-T) - ν*r = -ν*r + w*(C*sin r-T) by ring,wave_add]
  ring


theorem difference (hg : Integrable g) (ha : Continuous a)
    (hb : ∀ r, |a r| ≤ 1) (C T ν : ℝ) :
    (∫ p : ℝ × ℝ, ∫ r in Ioc (-π) π, weighted g (fun _ => 1) C T ν p r) -
    (∫ p : ℝ × ℝ, ∫ r in Ioc (-π) π, weighted g a C T ν p r) =
    ∫ p, g p * ∫ r in -π..π, ((1-a r:ℝ):ℂ) * block C T ν p.1 r := by
  have hi := (weighted_integrable hg (continuous_const (y:=(1:ℝ)))
    (fun _ => by simp) C T ν)
  have hj := weighted_integrable hg ha hb C T ν
  have hi' := hi.integral_prod_left
  have hj' := hj.integral_prod_left
  simp only [Function.uncurry] at hi' hj'
  rw [← integral_sub hi' hj']
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with p hp hq
  simp only [Function.uncurry] at hp hq
  rw [← integral_sub hp hq,intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -π ≤ π),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [weighted,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem split (hf : Continuous (Function.uncurry f))
    (hs : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U C ν : ℝ)
    {κ : ℝ → ℝ} (hk : Continuous κ) (hb : ∀ x, |κ x| ≤ 1) :
    (∫ h : ℝ, ∫ w in Ioi (0:ℝ), f w h * ∫ r in -π..π,
      wave (w*(C*sin r-2*σ*U) - ν*r - σ*U*w*h^2)) -
      ShortArc.angular κ ν C (2*σ*U) (fourier (radial f σ U)) =
    ∫ p, profile f σ U p * ∫ r in -π..π, ((1-κ (C*cos r/ν):ℝ):ℂ) *
      block C (2*σ*U) ν p.1 r := by
  let a := fun r => κ (C*cos r/ν)
  have ha : Continuous a := by unfold a; fun_prop
  have hb' (r : ℝ) : |a r| ≤ 1 := hb _
  have hg := profile_integrable hf hs σ U
  have hh := difference hg ha hb' C (2*σ*U) ν
  rw [reorder hg ha hb'] at hh
  rw [source hf hs]
  exact hh


/-- Uniform angular truncation, including all real σ and U. -/
theorem omission (R D : ℝ) (hD : 0 ≤ D) {s : ℝ} (hs : 0 < s) :
    ∃ E : ℝ, 0 < E ∧ ∀ (f : ℝ → ℝ → ℂ), Continuous (Function.uncurry f) →
    (∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) → (∀ w h, ‖f w h‖ ≤ D) →
    ∀ (K C σ U : ℝ) (n : ℕ), 4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K →
    0 < C → C ≤ 4*π*K^(3/2:ℝ) →
    ‖(∫ h : ℝ, ∫ w in Ioi (0:ℝ), f w h * ∫ r in -π..π,
      wave (w*(C*sin r-2*σ*U) - (n:ℝ)*r - σ*U*w*h^2)) -
      ShortArc.angular Frequency.positiveCut n C (2*σ*U) (fourier (radial f σ U))‖ ≤
    E*K^(-s) := by
  obtain ⟨L,hL,hl⟩ := Frequency.positive_decay hs
  have hm : 0 ≤ volume.real (rectangle R) := measureReal_nonneg
  refine ⟨1+D*L*volume.real (rectangle R),by positivity,?_⟩
  intro f hf hsup hd K C σ U n hk hn hn' hc hc'
  have ha (x : ℝ) : |Frequency.positiveCut x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := Frequency.positiveCut_bounds x
    rwa [abs_of_nonneg h₁]
  rw [split hf hsup σ U C n Frequency.positiveCut_continuous ha]
  have pk : 0 < K := by linarith
  let G := fun p : ℝ × ℝ => ∫ r in -π..π,
    ((1-Frequency.positiveCut (C*cos r/n):ℝ):ℂ) * block C (2*σ*U) n p.1 r
  have he (p : ℝ × ℝ) (hp : p ∉ rectangle R) : profile f σ U p * G p = 0 := by
    have hz : profile f σ U p = 0 :=
      by_contra fun hz => hp (profile_support hsup σ U hz)
    rw [hz,zero_mul]
  have hb (p : ℝ × ℝ) (hp : p ∈ rectangle R) :
      ‖profile f σ U p * G p‖ ≤ D*(L*K^(-s)) := by
    rw [profile,norm_mul,norm_mul,wave_norm,mul_one]
    exact mul_le_mul (hd _ _)
      (hl K C n p.1 (2*σ*U) hk hn hn' hc hc' hp.1.1 hp.1.2)
      (norm_nonneg _) hD
  change ‖∫ p : ℝ × ℝ, profile f σ U p * G p‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_setIntegral_le_of_norm_le_const (rectangle_compact R).measure_lt_top hb).trans ?_
  linarith [Real.rpow_pos_of_pos pk (-s)]

end QuadraticTwists.Active

namespace QuadraticTwists
open MeasureTheory Real Set Saddle Active

theorem Active.omit (R D : ℝ) (_hR : 1 ≤ R) (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 < E ∧ ∀ (f : ℝ → ℝ → ℂ), Continuous (Function.uncurry f) →
    (∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) → (∀ w h, ‖f w h‖ ≤ D) →
    ∀ (K C σ U : ℝ) (n : ℕ), 4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K →
    0 < C → C ≤ 4*π*K^(3/2:ℝ) →
    ‖(∫ h : ℝ, ∫ w in Ioi (0:ℝ), f w h * ∫ r in -π..π,
      wave (w*(C*sin r-2*σ*U) - (n:ℝ)*r - σ*U*w*h^2)) -
      ShortArc.angular Frequency.positiveCut n C (2*σ*U) (fourier (Active.radial f σ U))‖ ≤
    E*K^(-(4:ℝ)) :=
  omission R D hD (by norm_num : (0:ℝ) < 4)

end QuadraticTwists
