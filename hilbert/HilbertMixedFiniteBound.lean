import HilbertMixedBadMass
import HilbertMixedUniform

/-! §25. Support and bound for the product of absolute finite integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

variable {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedFiniteMass (r : Places S K → ℕ) (t : Fˣ) :=
  mixedBadMass E τ L t * mixedGoodMass E ν τ r t

include mass hc in
theorem mixed_finite_bound (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) :
    ∃ M : Ideal (𝓞 F), M ≠ ⊥ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : ℝ) (I : Ideal (𝓞 F)), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) → ∀ t : Fˣ,
      let A := mixedFiniteMass E ν τ L (heckeExponents (S:=S) (K:=K) I) t
      (A ≠ 0 → (t:F) ∈ (1:J)/((M * I : Ideal (𝓞 F)):J)) ∧
      0 ≤ A ∧ A ≤ C * (Ideal.absNorm I:ℝ)^(1/2+ε) * (1+|(Algebra.norm ℚ (t:F):ℝ)|)^ε := by
  obtain ⟨B,n,hB,h⟩ := mixed_bad_mass E τ L hexc
  refine ⟨mixedModulus E n,mixed_modulus_ne E n,fun ε he =>
    ⟨B * mixedConstant F E n ε,by unfold mixedConstant; positivity,?_⟩⟩
  intro R I hl hu cop t
  let r := heckeExponents (S:=S) (K:=R) I
  have hi : idealIndex r = I := full_index hl hu cop
  obtain ⟨hp,hb,hs⟩ := h t
  have hg := (mixed_active_bound E ν τ mass hc inv r t).1
  refine ⟨fun hn => mixed_mass_support E ν τ mass hc bad _ (mixed_modulus_ne E n)
    I hl hu cop t (right_ne_zero_of_mul hn) (fun w hw => ⟨n w,?_,hs (left_ne_zero_of_mul hn) w hw⟩),
    mul_nonneg hp hg,?_⟩
  · exact Ideal.dvd_iff_le.mp (dvd_prod_of_mem (fun v : P => v.maximalIdeal.asIdeal ^ n v) hw)
  change mixedBadMass E τ L t * mixedGoodMass E ν τ r t ≤ _
  by_cases hz : mixedBadMass E τ L t = 0
  · rw [hz,zero_mul,mixedConstant]
    positivity
  have ha := mixed_uniform E ν τ mass hc bad inv r t n (hs hz) he
  rw [hi] at ha
  exact (mul_le_mul hb ha hg hB).trans_eq (by ring)

end QuadraticTwists.Hilbert.Hecke
