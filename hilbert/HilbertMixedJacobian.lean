import HilbertHaarProjection
import HilbertBallCharacters
import HilbertDifferentHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! §25, v1 lines 5680–5682. The substitution b = Δu on the
exceptional additive factor. Haar uniqueness first gives q^d,
then the indicated different scale leaves its square root. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 900000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "μ" => localHaar w.maximalIdeal

theorem mixedJacobian_preserving (d : ℕ) (Δ : K) (hd : ‖Δ‖ = q ^ d) :
    MeasurePreserving (fun b => Δ⁻¹ * b) μ (ENNReal.ofReal (q ^ d) • μ) := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hΔ : Δ ≠ 0 := norm_pos_iff.mp (hd.symm ▸ pow_pos hq d)
  let p : K →+ K := AddMonoidHom.mulLeft Δ⁻¹
  have hp : Measurable p := (continuous_const.mul continuous_id).measurable
  have hl (y : K) : ∃ x ∈ (⊤ : AddSubgroup K), p x = y :=
    ⟨Δ*y,AddSubgroup.mem_top _,inv_mul_cancel_left₀ hΔ y⟩
  let W := Metric.closedBall (0:K) 1
  have ho : IsOpen W := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hw : (ENNReal.ofReal (q ^ d) • μ) W = ENNReal.ofReal (q ^ d) := by
    rw [Measure.smul_apply,smul_eq_mul,show (μ) W = 1 by
      unfold W
      rw [← integral_ball,unit_mass],mul_one]
  have hpre : p ⁻¹' W ∩ (↑(⊤ : AddSubgroup K) : Set K) = Metric.closedBall (0:K) (q ^ d) := by
    rw [AddSubgroup.coe_top,Set.inter_univ]
    ext x
    change Δ⁻¹ * x ∈ Metric.closedBall (0:K) 1 ↔ _
    rw [Metric.mem_closedBall,Metric.mem_closedBall,dist_zero_right,dist_zero_right,norm_mul,
      norm_inv,hd,inv_mul_le_iff₀ (pow_pos hq d),mul_one]
  have hm : (μ) (p ⁻¹' W ∩ (↑(⊤ : AddSubgroup K) : Set K)) =
      (ENNReal.ofReal (q ^ d) • μ) W := by
    rw [hw,hpre,← ofReal_measureReal (isCompact_closedBall _ _).measure_ne_top,large_radius]
  letI : SigmaFinite (ENNReal.ofReal (q ^ d) • μ) := by
    rw [← ENNReal.coe_toNNReal (ENNReal.ofReal_ne_top (r:=q ^ d))]
    change SigmaFinite ((ENNReal.ofReal (q ^ d)).toNNReal • μ)
    infer_instance
  have h := haar_projection μ (ENNReal.ofReal (q ^ d) • μ) ⊤ p hp hl W ho
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    (by rw [hw]; exact (ENNReal.ofReal_pos.mpr (pow_pos hq d)).ne')
    (by rw [hw]; exact ENNReal.ofReal_ne_top) hm
  rw [AddSubgroup.coe_top,Measure.restrict_univ] at h
  exact h

theorem mixedJacobian (d : FinitePlace F → ℕ) (Δ : K) (hd : ‖Δ‖ = q ^ (d w))
    (f : K → ℂ) :
    (∫ b, f b ∂(differentScale d w • μ)) =
      (↑(Real.sqrt (q ^ (d w))) : ℂ) * ∫ u, f (Δ*u) ∂μ := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans
      (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hΔ : Δ ≠ 0 := norm_pos_iff.mp (hd.symm ▸ pow_pos hq (d w))
  have h := (mixedJacobian_preserving w (d w) Δ hd).integral_comp
    (Homeomorph.mulLeft₀ Δ⁻¹ (inv_ne_zero hΔ)).measurableEmbedding (fun u => f (Δ*u))
  simp only [mul_inv_cancel_left₀ hΔ] at h
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),Complex.real_smul] at h
  have hs : (Real.sqrt (q ^ (d w)))⁻¹ * q ^ (d w) = Real.sqrt (q ^ (d w)) := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (pow_pos hq (d w))).ne'
    rw [← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos hq (d w))).ne',one_mul,
      ← pow_two,Real.sq_sqrt (by positivity)]
  rw [integral_smul_measure,differentScale,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul,h,← mul_assoc,← Complex.ofReal_mul,hs]

end QuadraticTwists.Hilbert.Hecke
