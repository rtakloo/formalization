import HilbertMixedShell
import HilbertUnitTransform

/-! §25, v1 lines 5684–5687. The distinct torus shells give a single
additive ball at each fixed ratio. Only its unit radius survives. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal

theorem mixed_shell_unique (z : K) (r i j : ℕ)
    (hi : ‖z‖ = q^((r:ℝ)-2*i)) (hj : ‖z‖ = q^((r:ℝ)-2*j)) : i = j := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hm : StrictMono (fun x : ℝ => q^x) := fun _ _ hl => Real.rpow_lt_rpow_of_exponent_lt hq hl
  have he := hm.injective (hi.symm.trans hj)
  exact_mod_cast (show (i:ℝ) = j by linarith)

theorem mixed_additive (τ : K → ℂ) (hc : BallConductor (F:=F) w τ 0) (z : K) (r : ℕ) :
    (∫ b, τ b * sphericalMatrix w r (mixedMatrix z none b) ∂μv) =
      if ‖z‖ = q^(-(r:ℝ)) then (shellWeight w r:ℂ) else 0 := by
  have hr : q^((r:ℝ)-2*r) = q^(-(r:ℝ)) := by ring_nf
  by_cases hs : ∃ j : ℕ, j ≤ r ∧ ‖z‖ = q^((r:ℝ)-2*j)
  · obtain ⟨j,hj,hz⟩ := hs
    have he (b : K) : integralMatrix w (mixedMatrix z none b) r ↔ ‖b‖ ≤ q^(r-j) := by
      rw [mixed_shell]
      constructor
      · rintro ⟨i,_,hi,hb⟩
        rwa [← mixed_shell_unique w z r i j hi hz]
      exact fun hb => ⟨j,hj,hz,hb⟩
    have hf (b : K) : τ b * sphericalMatrix w r (mixedMatrix z none b) =
        (Metric.closedBall (0:K) (q^(r-j))).indicator τ b * (shellWeight w r:ℂ) := by
      by_cases hb : ‖b‖ ≤ q^(r-j) <;>
        simp [sphericalMatrix,he,Set.indicator,Metric.mem_closedBall,hb]
    simp_rw [hf]
    rw [integral_mul_const,integral_indicator Metric.isClosed_closedBall.measurableSet]
    by_cases h : j = r
    · subst j
      rw [hr] at hz
      rw [if_pos hz,Nat.sub_self,pow_zero,ball_constant w τ 1 (by simpa using hc.trivial),
        unit_radius,Complex.ofReal_one,one_mul]
    have hn : ‖z‖ ≠ q^(-(r:ℝ)) := fun e =>
      h (mixed_shell_unique w z r j r hz (e.trans hr.symm))
    obtain ⟨y,hy,ht⟩ := hc.witness
    have hq : 1 < q := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have hy' : ‖y‖ ≤ q^(r-j) := hy.trans (pow_le_pow_right₀ hq.le (by omega))
    rw [if_neg hn,ball_cancel w τ hc.add _ ⟨y,hy',ht⟩,zero_mul]
  have hn : ‖z‖ ≠ q^(-(r:ℝ)) := fun e => hs ⟨r,le_rfl,e.trans hr.symm⟩
  have he (b : K) : ¬ integralMatrix w (mixedMatrix z none b) r := by
    rw [mixed_shell]
    rintro ⟨j,hj,hz,_⟩
    exact hs ⟨j,hj,hz⟩
  simp [sphericalMatrix,he,hn]

end QuadraticTwists.Hilbert.Hecke
