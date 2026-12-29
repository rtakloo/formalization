import HilbertExceptionalLine

/-! §23. Transport of the generic unitary Kirillov inner product of
Michel–Venkatesh, arXiv:0903.3591v2, §§3.1.2, 3.1.5 and §3.2 (3.8).
The trace character has integer mass q^(-d/2). Writing c = √(q^d),
we pass to ψ⁰(x) = ψ(Δx), with Δ generating the inverse different,
using W⁰(y) = √(1/c) W(Δy) and d×y_paper = c d×y_MV.
Multiplicative measures are extended by zero to the additive line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ComplexConjugate
variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K]

def normalizedKirillov (c : ℝ) (Δ : K) (W : K → ℂ) (y : K) : ℂ :=
  (↑(Real.sqrt c⁻¹):ℂ) * W (Δ*y)

theorem kirillov_transport {c : ℝ} (hc : 0 < c) {Δ : K} (hΔ : Δ ≠ 0)
    (ν : Measure K) (hν : MeasurePreserving (fun y => Δ*y) ν ν) (U W : K → ℂ) :
    (∫ y, conj (normalizedKirillov c Δ U y) * normalizedKirillov c Δ W y
        ∂(ENNReal.ofReal c • ν)) = ∫ y, conj (U y) * W y ∂ν := by
  have he (y) : conj (normalizedKirillov c Δ U y) * normalizedKirillov c Δ W y =
      (↑(c⁻¹):ℂ) * (conj (U (Δ*y)) * W (Δ*y)) := by
    unfold normalizedKirillov
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_pos.mpr hc).le]
  have h := hν.integral_comp (Homeomorph.mulLeft₀ Δ hΔ).measurableEmbedding
    (fun y => conj (U y) * W y)
  simp_rw [he]
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,Complex.real_smul,
    integral_const_mul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hc.ne',
    Complex.ofReal_one,one_mul]
  exact h

omit [NormedField K] [BorelSpace K] in
/-- Unit shell density in the two measure conventions. -/
theorem kirillov_density {c : ℝ} (hc : 0 < c) (ζ : ℝ) (ν μ : Measure K) (S : Set K)
    (h : ν.restrict S = ENNReal.ofReal (c⁻¹*ζ) • μ.restrict S) :
    (ENNReal.ofReal c • ν).restrict S = ENNReal.ofReal ζ • μ.restrict S := by
  rw [Measure.restrict_smul,h,smul_smul,← ENNReal.ofReal_mul hc.le,mul_inv_cancel_left₀ hc.ne']

omit [MeasurableSpace K] [BorelSpace K] in
/-- The inverse translate of n(−x) after conjugation has entry x/Δ.
The normalized model therefore sees ψ(xy) on the unipotent line. -/
theorem kirillov_action (c : ℝ) {Δ : K} (hΔ : Δ ≠ 0) (ψ : K → ℂ) (x : K)
    (U W : K → ℂ) (h : ∀ y, U y = ψ (x/Δ*y) * W y) (y : K) :
    normalizedKirillov c Δ U y = ψ (x*y) * normalizedKirillov c Δ W y := by
  rw [normalizedKirillov,normalizedKirillov,h,← mul_assoc (x/Δ),div_mul_cancel₀ _ hΔ,mul_left_comm]

end QuadraticTwists.Hilbert.Hecke
