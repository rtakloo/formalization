import Manin.NilWeighted
import Manin.NilReindex

/-! §6. Reindexing the smoothed height sum and composing right shifts
of the counting data. These are exact finite sum identities. -/

namespace Manin

variable {G A V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {Γ : Subgroup G} {D : CountingData Γ A V} {κ : V →L[ℝ] ℝ}
    {u : G → V} {ξ : G → A} (H : GroupHeight D κ u ξ)

/-- Left multiplication by a rational point reindexes the lattice sum. -/
theorem nil_smooth_invariant (φ : A → ℂ) (ψ : V → ℂ) (W : ℝ → ℂ)
    (R B : ℝ) (γ : Γ) (k : G) :
    nilSmooth (nilShift D κ u ξ H (γ • k)) φ ψ W R B =
      nilSmooth (nilShift D κ u ξ H k) φ ψ W R B := by
  unfold nilSmooth
  exact congrArg (fun z : ℂ => z / (scale D.b B : ℂ))
    (nil_shift_sum H (B * Real.exp R) γ k
      (fun g => φ (ξ g) * ψ ((Real.log B)⁻¹ • u g) * W (Real.exp (κ (u g)) / B)))

/-- The second shift acts on the argument of the already shifted functions. -/
theorem nil_smooth_mul [ContinuousMul G] (k h : G) (B : ℝ)
    (φ : A → ℂ) (ψ : V → ℂ) (W : ℝ → ℂ) (R : ℝ) :
    nilSmooth (nilShift (nilShift D κ u ξ H k) κ (fun g => u (g*k)) (fun g => ξ (g*k))
      (groupHeight_nilShift H k) h) φ ψ W R B =
      nilSmooth (nilShift D κ u ξ H (h*k)) φ ψ W R B := by
  have hw : (nilShift (nilShift D κ u ξ H k) κ (fun g => u (g*k)) (fun g => ξ (g*k))
      (groupHeight_nilShift H k) h).window (B * Real.exp R) =
      (nilShift D κ u ξ H (h*k)).window (B * Real.exp R) := by
    ext γ
    simp only [CountingData.mem_window, nilShift_height, mul_assoc]
  simp only [nilSmooth, hw, nilShift_adelic, nilShift_multiheight, nilShift_height,
    nilShift_b, mul_assoc]

end Manin
