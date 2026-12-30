import Manin.MeanError
import Manin.Specialization
import Mathlib.Tactic.Ring

/-! §4, p. 30. Iterated integrals of finite sums of product tests,
and a bound for a uniform approximation on one compact set. -/

namespace Manin

open MeasureTheory Set

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

noncomputable def jointMean (D : CountingData P A V) (dt : Measure V) (F : A × V → ℂ) : ℂ :=
  (D.beta : ℂ) * ∫ a, (∫ v, F (a,v) ∂dt) ∂D.omega

variable [NormedAddCommGroup V] [BorelSpace V] [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [OpensMeasurableSpace A] (D : CountingData P A V)
    (dt : Measure V) [IsFiniteMeasureOnCompacts dt]

theorem jointMean_products {n : ℕ} {φ : Fin n → A → ℂ} {ψ : Fin n → V → ℂ}
    {K : Set V} (hK : IsCompact K) (hφ : ∀ i, Continuous (φ i))
    (hψ : ∀ i, Continuous (ψ i)) (hs : ∀ i v, v ∉ K → ψ i v = 0) :
    jointMean D dt (fun z => ∑ i, φ i z.1 * ψ i z.2) =
      ∑ i, (D.beta : ℂ) * (∫ a, φ i a ∂D.omega) * (∫ v, ψ i v ∂dt) := by
  letI := D.omega_finite
  have hi (i : Fin n) : Integrable (ψ i) dt :=
    (hψ i).integrable_of_hasCompactSupport (HasCompactSupport.intro' hK hK.isClosed (hs i))
  have ha (i : Fin n) : Integrable (φ i) D.omega := by
    rw [← integrableOn_univ]
    exact (hφ i).continuousOn.integrableOn_compact isCompact_univ
  have he (a : A) : (∫ v, ∑ i, φ i a * ψ i v ∂dt) =
      ∑ i, φ i a * ∫ v, ψ i v ∂dt := by
    rw [integral_finset_sum _ (fun i _ => (hi i).const_mul (φ i a))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  unfold jointMean
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => (ha i).mul_const (∫ v, ψ i v ∂dt)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, mul_assoc]

theorem jointMean_error {F G : A × V → ℂ} {K : Set V} {δ : ℝ}
    (hK : IsCompact K) (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ a v, v ∉ K → F (a,v) = 0) (hg : ∀ a v, v ∉ K → G (a,v) = 0)
    (he : ∀ a v, ‖F (a,v) - G (a,v)‖ ≤ δ) :
    ‖jointMean D dt F - jointMean D dt G‖ ≤ δ * (|D.beta| * D.omega.real univ * dt.real K) := by
  letI := D.omega_finite
  have hi (H : A × V → ℂ) (hc : Continuous H) (hs : ∀ a v, v ∉ K → H (a,v) = 0) (a : A) :
      Integrable (fun v => H (a,v)) dt :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hK hK.isClosed (hs a))
  have hd (a : A) : (∫ v, F (a,v) ∂dt) - (∫ v, G (a,v) ∂dt) =
      ∫ v, F (a,v) - G (a,v) ∂dt := (integral_sub (hi F hF hf a) (hi G hG hg a)).symm
  unfold jointMean
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← integral_sub (integrable_height_integral dt D.omega hF hK hf)
      (integrable_height_integral dt D.omega hG hK hg)]
  simp_rw [hd]
  have hb := norm_iterated_integral_le dt D.omega (F := fun z => F z - G z) hK
    (fun a v hv => by simp [hf a v hv, hg a v hv]) he
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg D.beta)).trans_eq (by ring)

end Manin
