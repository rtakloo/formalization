import HilbertMixedAdditive
import HilbertConductorCharacter

/-! §25. Absolute additive integral at a fixed good torus coordinate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

theorem mixed_fiber_sum (z b : K) (r : ℕ) :
    sphericalMatrix w r (mixedMatrix z none b) =
      ∑ j ∈ range (r+1), (if ‖z‖ = q^((r:ℝ)-2*j) then (1:ℂ) else 0) *
        (Metric.closedBall (0:K) (q^(r-j))).indicator (fun _ => (shellWeight w r:ℂ)) b := by
  rw [sphericalMatrix]
  split
  · rename_i h
    obtain ⟨j,hj,hz,hb⟩ := (mixed_shell w z b r).mp h
    rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simp [hz,Metric.mem_closedBall,dist_zero_right,hb]
    intro i _ hij
    have ne : ‖z‖ ≠ q^((r:ℝ)-2*i) := by
      intro e
      exact hij (mixed_shell_unique w z r i j e hz)
    simp [ne]
  · rename_i h
    symm
    apply sum_eq_zero
    intro j hj
    by_cases hz : ‖z‖ = q^((r:ℝ)-2*j)
    · have hb : ¬ ‖b‖ ≤ q^(r-j) := fun hb => h ((mixed_shell w z b r).mpr
        ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),hz,hb⟩)
      simp [Metric.mem_closedBall,dist_zero_right,hb]
    simp [hz]

theorem mixed_fiber_absolute {τ : K → ℂ} (hc : BallConductor (F:=F) w τ 0)
    (z : K) (r : ℕ) :
    Integrable (fun b => τ b * sphericalMatrix w r (mixedMatrix z none b)) μ ∧
    (∫ b, ‖τ b * sphericalMatrix w r (mixedMatrix z none b)‖ ∂μ) =
      ∑ j ∈ range (r+1), (if ‖z‖ = q^((r:ℝ)-2*j) then (1:ℝ) else 0) *
        (q^(r-j) * shellWeight w r) := by
  obtain ⟨ht,hu⟩ := conductor_character w hc
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have he (b : K) : ‖τ b * sphericalMatrix w r (mixedMatrix z none b)‖ =
      (sphericalMatrix w r (mixedMatrix z none b)).re := by
    rw [norm_mul,hu,one_mul,sphericalMatrix]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re,
         shellWeight, abs_of_pos (Real.rpow_pos_of_pos hp _)]
    simp
  constructor
  · simp_rw [mixed_fiber_sum,mul_sum]
    apply integrable_finset_sum
    intro j _
    have h : IntegrableOn (fun b => τ b * ((if ‖z‖ = q^((r:ℝ)-2*j) then (1:ℂ) else 0) *
        (shellWeight w r:ℂ))) (Metric.closedBall (0:K) (q^(r-j))) μ :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (ht.mul continuous_const).continuousOn
    convert h.integrable_indicator Metric.isClosed_closedBall.measurableSet using 1
    funext b
    simp only [Set.indicator]; split <;> simp
  simp_rw [he,mixed_fiber_sum,Complex.re_sum]
  let B := fun j : ℕ => Metric.closedBall (0:K) (q^(r-j))
  let a := fun j : ℕ => if ‖z‖ = q^((r:ℝ)-2*j) then (1:ℝ) else 0
  have he' (j : ℕ) (b : K) :
      ((if ‖z‖ = q^((r:ℝ)-2*j) then (1:ℂ) else 0) *
        (B j).indicator (fun _ => (shellWeight w r:ℂ)) b).re =
      a j * (B j).indicator (fun _ => shellWeight w r) b := by
    simp only [a,Set.indicator]; split_ifs <;> simp
  simp_rw [show ∀ j, Metric.closedBall (0:K) (q^(r-j)) = B j from fun _ => rfl,he']
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro j _
    rw [integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet,
      setIntegral_const,smul_eq_mul,large_radius]
  intro j _
  exact ((integrableOn_const.mpr (Or.inr (isCompact_closedBall _ _).measure_lt_top)).integrable_indicator
    Metric.isClosed_closedBall.measurableSet).const_mul _

end QuadraticTwists.Hilbert.Hecke
