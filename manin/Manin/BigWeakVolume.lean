import Manin.BigWeak
import Manin.BigCoefficient

/-! Proposition 11.1. The limiting measures on a finite block are the
actual tilted local measures divided by their masses. Product tests are
only required to be nonnegative and may vanish. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

variable {Ω G J : Type*} [MeasurableSpace G] [Fintype J] [Nonempty J]
    {ℓ κ : J → ℝ} {ρ : ↥(bigCritical ℓ κ) → ℝ} {ζ : ↥(bigCritical ℓ κ) → Ω → ℝ}
    {I : Ω → ℝ} {μ : Measure G} {H : G → ℝ}
    {X : Ω → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, TopologicalSpace (X v)]
    [∀ v, OpensMeasurableSpace (X v)] [∀ v, T2Space (X v)] [∀ v, LocallyCompactSpace (X v)]

theorem big_weak_volume (hℓ : ∀ j, 0 < ℓ j) (hκ : ∀ j, 0 < κ j)
    (hρ : ∀ j, 0 < ρ j) (hζ : ∀ j v, 0 < ζ j v)
    (h : BigAngularInput ℓ κ ρ ζ I μ H) (π : ∀ v, G → X v) (hπ : ∀ v, Measurable (π v))
    (m : ∀ v, Measure (X v)) [∀ v, IsFiniteMeasure (m v)]
    (hm : ∀ v, I v = (m v).real univ)
    (ht : ∀ (t : Finset Ω) (f : ∀ v, X v →ᵇ ℝ), (∀ v ∈ t, ∀ x, 0 ≤ f v x) →
      ∃ T : Ω → ℝ, (∀ v ∉ t, T v = I v) ∧ (∀ v ∈ t, T v = ∫ x, f v x ∂m v) ∧
        BigTestAngular μ H (fun g => ∏ v ∈ t, f v (π v g)) (bigA ℓ κ) (bigB ℓ κ)
          (bigLeading ρ T ζ * bigSliceMass ℓ κ))
    (s : Finset Ω) [OpensMeasurableSpace (∀ i : s, X i)]
    [Measure.InnerRegularCompactLTTop (Measure.pi (fun i : s => ProbabilityTheory.cond (m i) univ))] :
    let p := fun g (i : s) => π i g
    (∀ᶠ B : ℝ in atTop, IsProbabilityMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map p)) ∧
    Tendsto (fun B : ℝ => bigWeakMeasure ((ProbabilityTheory.cond μ {g | H g ≤ B}).map p)) atTop
      (𝓝 (bigWeakMeasure (Measure.pi (fun i : s => ProbabilityTheory.cond (m i) univ)))) := by
  have hp (v) : 0 < (m v).real univ := (hm v) ▸ h.integral v
  let P := fun v => ProbabilityTheory.cond (m v) univ
  letI : ∀ v, IsProbabilityMeasure (P v) := fun v =>
    ProbabilityTheory.cond_isProbabilityMeasure (by
      intro hz
      have hv := hp v
      simp [measureReal_def,hz] at hv)
  refine big_weak_places P μ H π hπ ?_ s
  intro t f hn
  obtain ⟨T,hT,hTf,hw⟩ := ht t f hn
  obtain ⟨M,hM,hs⟩ := h.slab
  have hv := h.angular
  rw [← big_critical_card] at hs hv hw
  have hsimp : bigSliceMass ℓ κ =
      1 / ((Nat.factorial (Fintype.card ↥(bigCritical ℓ κ) - 1) : ℝ) * ∏ j, bigWeights ℓ κ j) := by
    rw [big_critical_card]; rfl
  refine big_product_test_limit h.pos h.meas (bigA_pos hℓ hκ)
    (fun j => show 0 < bigWeights ℓ κ j from hℓ j) hρ h.integral hζ h.summable hsimp
    hM hs hv t π (fun v _ => hπ v) f hn P hT (fun v hvt => ?_) hw
  unfold P
  rw [hTf v hvt,hm,ProbabilityTheory.cond,Measure.restrict_univ,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,← measureReal_def,← mul_assoc,mul_inv_cancel₀ (hp v).ne',one_mul]

end Manin
