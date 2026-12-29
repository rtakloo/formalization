import HilbertMixedCount
import HilbertMixedVolume

/-! §25. Product measure of the regular support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
variable (ν : Measure (fieldAt w))
  (inv : ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
  (mass : ν (unitShell w) = 1)
include inv mass
theorem mixed_regular_volume (t : K) (r : ℕ) :
    (ν.prod μv) {p : K × K | integralMatrix w (mixedMatrix p.1 (some t) p.2) r} ≤
      ((2*(r+1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (q^r) := by
  obtain ⟨T,hT,h⟩ := mixed_candidates w t r
  let Z := fun j : ℕ => {z : K | ‖z‖ = q^((r:ℝ)-2*j)}
  let A := fun j => Z j ×ˢ mixedBall w t r j
  have hm (j : ℕ) : ν (Z j) = 1 := by
    simpa [Z] using mixed_torus_mass w ν inv mass ((r:ℤ)-2*j)
  have hv (j : ℕ) : (ν.prod μv) (A j) ≤ ENNReal.ofReal (q^r) := by
    unfold A
    rw [Measure.prod_prod,hm,one_mul]
    exact mixed_ball_volume w t r j
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le (μ := ν.prod μv) T A).trans ?_)
  · rintro ⟨z,b⟩ hp
    obtain ⟨j,hz,ht,hb,hu⟩ := (mixed_regular_shell w z t b r).mp hp
    exact Set.mem_iUnion₂.mpr ⟨j,h b j ht hb hu,hz,ht,hb,hu⟩
  · refine (sum_le_sum (fun j (_ : j ∈ T) => hv j)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (zero_le _)

end QuadraticTwists.Hilbert.Hecke
