import HilbertMixedActive

/-! §25. Only positive Hecke exponents and nonunit parameters can
change the signed good-place factors from one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)

def mixedSignedFactor (r : Places S K → ℕ) (t : Fˣ) (w : P) : ℂ :=
  ∫ p, mixedRegularGood w (τ w) (FinitePlace.embedding w.maximalIdeal (t:F))
    (mixedPower r w) p ∂(ν w).prod (localHaar w.maximalIdeal)

def mixedSignedGood (r : Places S K → ℕ) (t : Fˣ) : ℂ :=
  ∏ᶠ w, if w ∈ E then 1 else mixedSignedFactor ν τ r t w

include mass hc

theorem mixed_signed_inactive (r : Places S K → ℕ) (t : Fˣ)
    (w : P) (hw : w ∉ E) (ha : w ∉ mixedActive E r t) :
    mixedSignedFactor ν τ r t w = 1 := by
  have ht : w (t:F) = 1 := by
    by_contra hn
    exact ha (mem_sdiff.mpr ⟨mem_union_right _
      ((FinitePlace.mulSupport_finite t.ne_zero).mem_toFinset.mpr hn),hw⟩)
  have hr : mixedPower r w = 0 := by
    unfold mixedPower
    split
    · rename_i h
      by_contra hn
      exact ha (mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr
        ⟨h.choose,mem_filter.mpr ⟨mem_univ _,hn⟩,h.choose_spec⟩),hw⟩)
    rfl
  rw [mixedSignedFactor,hr]
  exact (mixed_regular_unit_value w (ν w) (mass w hw) (τ w) (hc w hw) _
    (by rwa [FinitePlace.norm_embedding_eq])).1

theorem mixed_signed_active (r : Places S K → ℕ) (t : Fˣ) :
    mixedSignedGood E ν τ r t = ∏ w ∈ mixedActive E r t, mixedSignedFactor ν τ r t w := by
  rw [mixedSignedGood,finprod_eq_prod_of_mulSupport_subset _ (s := mixedActive E r t)]
  · exact prod_congr rfl fun w hw => if_neg (mem_sdiff.mp hw).2
  intro w hw
  by_contra ha
  apply hw
  by_cases he : w ∈ E
  · exact if_pos he
  exact (if_neg he).trans (mixed_signed_inactive E ν τ mass hc r t w he ha)

theorem mixed_signed_good (r : Places S K → ℕ) (t : Fˣ) :
    ‖mixedSignedGood E ν τ r t‖ ≤ mixedGoodMass E ν τ r t := by
  rw [mixed_signed_active E ν τ mass hc,mixed_mass_active E ν τ mass hc,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro w _
  unfold mixedSignedFactor mixedGoodAbs
  exact norm_integral_le_integral_norm _

end QuadraticTwists.Hilbert.Hecke
