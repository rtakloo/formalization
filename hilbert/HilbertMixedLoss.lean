import HilbertMixedActive

/-! §25. Separate the loss of two per active place from the Hecke factors. -/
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

def mixedCost (r : Places S K → ℕ) (w : P) : ℝ :=
  ((mixedPower r w : ℝ) + 1) *
    (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^((mixedPower r w : ℝ)/2)

include mass hc in
theorem mixed_active_bound
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (r : Places S K → ℕ) (t : Fˣ) :
    0 ≤ mixedGoodMass E ν τ r t ∧
    mixedGoodMass E ν τ r t ≤ 2^(mixedActive E r t).card *
      ∏ w ∈ mixedActive E r t, mixedCost r w := by
  rw [mixed_mass_active E ν τ mass hc r t]
  have hn (w : P) : 0 ≤ mixedGoodAbs ν τ r t w :=
    integral_nonneg fun _ => norm_nonneg _
  refine ⟨prod_nonneg fun w _ => hn w,?_⟩
  rw [← prod_const,← prod_mul_distrib]
  apply prod_le_prod (fun w _ => hn w)
  intro w hw
  have h : w ∉ E := (mem_sdiff.mp hw).2
  simpa only [mixedGoodAbs,mixedCost,mul_assoc] using
    (mixed_regular_bound w (ν w) (inv w h) (mass w h) (τ w) (hc w h)
      (FinitePlace.embedding w.maximalIdeal (t:F)) (mixedPower r w)).2

include mass hc in
theorem mixed_mass_support (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (L : Ideal (𝓞 F)) (hL : L ≠ ⊥) (I : Ideal (𝓞 F))
    (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (t : Fˣ)
    (good : mixedGoodMass E ν τ (heckeExponents (S:=S) (K:=K) I) t ≠ 0)
    (fixed : ∀ w ∈ E, ∃ n : ℕ, L ≤ w.maximalIdeal.asIdeal ^ n ∧
      w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^n) :
    (t:F) ∈ (1:J)/((L * I : Ideal (𝓞 F)):J) := by
  exact mixed_ideal_support ν τ E bad L hL I hl hu cop t
    (mixed_mass_nonzero E ν τ mass hc _ t good) fixed

end QuadraticTwists.Hilbert.Hecke
