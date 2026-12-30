import Manin.Counting
import Manin.Tail

/-! §4, pp. 31–32. Work with a specified finite adelic measure. In the proof
one first uses the restriction to the Brauer set, then identifies that set
with the closure. Nothing below asserts this identification. -/

namespace Manin

open Filter Topology MeasureTheory Asymptotics

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]

/-- Normalized test sum over the upper height window, with an optional lower cutoff. -/
noncomputable def testSum (D : CountingData P A V) (φ : A → ℂ) (ψ : V → ℂ)
    (s : Finset P) (B : ℝ) : ℂ :=
  (∑ x ∈ s, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x)) / (scale D.b B : ℂ)

/-- For positive B, this keeps exactly the terms with −n ≤ log H(x) − log B ≤ 0. -/
noncomputable def slab (D : CountingData P A V) (n : ℕ) (B : ℝ) : Finset P :=
  (D.window B).filter fun x => -(n : ℝ) ≤ Real.log (D.height x) - Real.log B

omit [SMul ℝ V] in
theorem mem_slab {D : CountingData P A V} {n : ℕ} {B : ℝ} (hB : 0 < B) {x : P} :
    x ∈ slab D n B ↔ Real.log (D.height x) - Real.log B ∈ Set.Icc (-(n : ℝ)) 0 := by
  rw [slab, Finset.mem_filter, D.mem_window, Set.mem_Icc, sub_nonpos,
    Real.log_le_log_iff (D.height_pos x) hB, and_comm]

variable [TopologicalSpace A] [TopologicalSpace V]

/-- Open input from the bounded interval step following (4.8). -/
def SlabLimits (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
    ∀ n : ℕ, 0 < n →
      Tendsto (fun B => testSum D φ ψ (slab D n B) B) atTop
        (𝓝 ((1 - (Real.exp (-(n : ℝ)) : ℂ)) *
          ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ v, ψ v ∂D.sigma))))

/-- Open input from the unit box estimate (4.6). C can depend on the tests
but must work for all positive n. The threshold for B may depend on n. -/
def TailBound (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ →
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ᶠ B in atTop,
      ‖testSum D φ ψ (D.window B) B - testSum D φ ψ (slab D n B) B‖ ≤ C * Real.exp (-(n : ℝ))

theorem formula5_of_truncation {D : CountingData P A V}
    (hs : SlabLimits D) (ht : TailBound D) : Formula5 D := by
  intro φ ψ hφ hψ
  obtain ⟨C, hC⟩ := ht φ ψ hφ hψ
  exact tendsto_of_exp_tail (F := fun B => testSum D φ ψ (D.window B) B)
    (G := fun n B => testSum D φ ψ (slab D n B) B) (hs φ ψ hφ hψ) hC

/-- The dependency on (5) has been discharged for these data.
The two estimates and positivity remain explicit. -/
theorem count_asymptotic_of_truncation {D : CountingData P A V}
    (hs : SlabLimits D) (ht : TailBound D) (hTheta : 0 < D.alpha * D.beta * D.tau) :
    (fun B : ℝ => ((D.window B).card : ℝ)) ~[atTop]
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) :=
  count_asymptotic_of_formula5 (formula5_of_truncation hs ht) hTheta

end Manin
