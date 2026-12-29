import HilbertMixedLocalBound

/-! §25. Choose all excluded-place bounds before the orbit parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F)) (τ : ∀ w : (FinitePlace F), fieldAt w → ℂ)
    {d : (FinitePlace F) → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))

def mixedBadMass (t : Fˣ) : ℝ :=
  ∏ w : E, mixedExcludedAbs w.val (L w.val w.property)
    (FinitePlace.embedding w.val.maximalIdeal (t:F))

theorem mixed_bad_mass (hc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w)) :
    ∃ (C : ℝ) (n : P → ℕ), 0 ≤ C ∧ ∀ t : Fˣ,
      0 ≤ mixedBadMass E τ L t ∧ mixedBadMass E τ L t ≤ C ∧
      (mixedBadMass E τ L t ≠ 0 → ∀ w ∈ E,
        w (t:F) ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^n w) := by
  choose B m h using fun w : E => mixed_local_bound w.val (L w.val w.property)
    (hc w.val w.property)
  refine ⟨∏ w : E, B w,fun w => if hw : w ∈ E then m ⟨w,hw⟩ else 0,
    prod_nonneg (fun w _ => (h w).1),fun t => ?_⟩
  let f := fun w : E => mixedExcludedAbs w.val (L w.val w.property)
    (FinitePlace.embedding w.val.maximalIdeal (t:F))
  have hp (w : E) (_ : w ∈ (univ : Finset E)) : 0 ≤ f w :=
    integral_nonneg fun _ => norm_nonneg _
  refine ⟨prod_nonneg hp,prod_le_prod hp (fun w _ => ((h w).2 _).2.1),?_⟩
  intro hn w hw
  have ha : f ⟨w,hw⟩ ≠ 0 := (prod_ne_zero_iff.mp (show ∏ v, f v ≠ 0 from hn)) _ (mem_univ _)
  simp only [dif_pos hw,← FinitePlace.norm_embedding_eq]
  exact ((h ⟨w,hw⟩).2 _).2.2 ha

end QuadraticTwists.Hilbert.Hecke
