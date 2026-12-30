import Manin.BoxTail
import Mathlib.Topology.UrysohnsLemma

/-! §4, Lemma 4.2. The probability measure μ represents f(k) dk for a
fixed normalized bump. Only the first implication is proved here. -/

namespace Manin

open MeasureTheory

variable {P A V K : Type*} [MeasurableSpace A] [MeasurableSpace V]
  [MeasurableSpace K] [NormedAddCommGroup V]

/-- A uniform bound for the smoothed sums with φ = 1.
The existence of each sum and its integrability are explicit. -/
def SmoothedBound (μ : Measure K) (h : K → P → V) (κ : V → ℝ) : Prop :=
  ∀ ψ : V → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ v, 0 ≤ ψ v) →
    ∃ M : ℝ, ∀ t : V, ∃ S : K → ℝ, Integrable S μ ∧ (∫ k, S k ∂μ) ≤ M ∧
      ∀ᵐ k ∂μ, HasSum (fun x => Real.exp (-κ (h k x)) * ψ (h k x - t)) (S k)

/-- From the compact-support variation bound of Lemma 4.1 and a smoothed
bound, deduce (4.6) for finite subsums in any uniformly bounded shape. -/
theorem boxMass_of_smoothedBound [ProperSpace V]
    {D : CountingData P A V} {box : V → Set V} {μ : Measure K} [IsProbabilityMeasure μ]
    {h : K → P → V} {κ : V → ℝ} {r R L : ℝ}
    (hb : ∀ t : V, ∀ v ∈ box t, ‖v - t‖ ≤ r)
    (hv : ∀ᵐ k ∂μ, ∀ x, ‖h k x - D.multiheight x‖ ≤ R ∧
      κ (h k x) ≤ Real.log (D.height x) + L)
    (hs : SmoothedBound μ h κ) : BoxMass D box := by
  obtain ⟨ψ, hψ, _, hc, hψ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : V) (R + r)) isClosed_empty (Set.disjoint_empty _)
  obtain ⟨M, hM⟩ := hs ψ ψ.continuous hc (fun v => (hψ01 v).1)
  refine ⟨max M 0 / Real.exp (-L), div_nonneg (le_max_right _ _) (Real.exp_pos _).le, ?_⟩
  intro t s hbox
  obtain ⟨S, hS, hint, hsum⟩ := hM t
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans ?_ (hint.trans (le_max_left _ _))
  let c := Real.exp (-L) * ∑ x ∈ s, (D.height x)⁻¹
  have hle : (fun _ : K => c) ≤ᵐ[μ] S := by
    filter_upwards [hv, hsum] with k hk hsk
    unfold c
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_hasSum s
      (fun x _ => mul_nonneg (Real.exp_pos _).le (hψ01 _).1) hsk)
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hd, hl⟩ := hk x
    have hone : ψ (h k x - t) = 1 := by
      apply hψ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (D.multiheight x) _).trans
        (add_le_add hd (hb _ _ (hbox x hx)))
    rw [hone, mul_one]
    have hex := Real.exp_le_exp.mpr (neg_le_neg hl)
    simpa only [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (D.height_pos x), mul_comm]
      using hex
  simpa [c] using integral_mono_ae (integrable_const c) hS hle

end Manin
