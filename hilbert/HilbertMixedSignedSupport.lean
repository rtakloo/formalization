import HilbertMixedSignedFinite

/-! §25. Transfer inverse-ideal support and the uniform finite bound
to the signed product by absolute domination. -/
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

include mass hc in
theorem mixed_signed_support (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (hexc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) :
    ∃ M : Ideal (𝓞 F), M ≠ ⊥ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : ℝ) (I : Ideal (𝓞 F)), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) → ∀ t : Fˣ,
      let A := mixedSignedFinite E ν τ L (heckeExponents (S:=S) (K:=K) I) t
      (A ≠ 0 → (t:F) ∈ (1:J)/((M * I : Ideal (𝓞 F)):J)) ∧
      ‖A‖ ≤ C * (Ideal.absNorm I:ℝ)^(1/2+ε) * (1+|(Algebra.norm ℚ (t:F):ℝ)|)^ε := by
  obtain ⟨M,hM,h⟩ := mixed_finite_bound E ν τ mass hc L bad inv hexc
  refine ⟨M,hM,?_⟩
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro R I hl hu cop t
  have ha := mixed_signed_finite E ν τ mass hc L (heckeExponents (S:=S) (K:=R) I) t
  obtain ⟨hs,_,hbound⟩ := hb R I hl hu cop t
  exact ⟨fun hn => hs ((norm_pos_iff.mpr hn).trans_le ha).ne',ha.trans hbound⟩

end QuadraticTwists.Hilbert.Hecke
