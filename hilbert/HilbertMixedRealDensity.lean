import HilbertMixedArchIntegral

/-! §25. Place the multiplicative real density in the measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal

def mixedRealRaw (n : ℕ) (δ : Option ℝ) (p : ℝ × ℝ) :=
  charOne p.2 * realProjector n (mixedMatrix p.1 δ p.2)

theorem mixed_real_density (n : ℕ) (hn : 3 ≤ n) (he : Even (n+1)) (δ : Option ℝ) :
    Integrable (mixedRealRaw n δ)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume) ∧
    (∫ p, mixedRealRaw n δ p
      ∂(volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume) =
      mixedArch n δ := by
  let f := fun z : ℝ => ENNReal.ofReal (|z|⁻¹)
  have hm : Measurable f := by unfold f; fun_prop
  have hp : Measurable (fun p : ℝ × ℝ => f p.1) := hm.comp measurable_fst
  have ht : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, f p.1 < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hz : (fun p : ℝ × ℝ => (f p.1).toReal • mixedRealRaw n δ p) = mixedRealJoint n δ := by
    funext p
    rw [show (f p.1).toReal = |p.1|⁻¹ from ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul,Complex.ofReal_inv,mixedRealJoint,mixedRealRaw,div_eq_mul_inv,mul_comm]
  rw [prod_withDensity_left hm,integrable_withDensity_iff_integrable_smul' hp ht,
    integral_withDensity_eq_integral_toReal_smul hp ht,hz]
  exact mixed_joint_all n hn he δ

end QuadraticTwists.Hilbert.Hecke
