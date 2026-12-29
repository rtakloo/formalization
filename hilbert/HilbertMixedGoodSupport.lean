import HilbertMixedCellRegular

/-! §25. Finite multiplicative support for every good-place product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w))
  {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

def mixedGoodTerm (δ : Option F) (w : FinitePlace F) : ℂ :=
  if w ∈ E then 1 else
    ∫ p, mixedTestAt E τ L r w (δ.map (FinitePlace.embedding w.maximalIdeal)) p
      ∂(ν w).prod (localHaar w.maximalIdeal)

set_option maxHeartbeats 500000 in
theorem mixed_good_term_support [∀ w, SFinite (ν w)]
    (inv : ∀ w ∉ E, ∀ a : fieldAt w, a ≠ 0 → MeasurePreserving (fun z => a*z) (ν w) (ν w))
    (mass : ∀ w ∉ E, ν w (unitShell w) = 1)
    (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0) (δ : Option F) :
    (Function.mulSupport (mixedGoodTerm E τ L ν r δ)).Finite := by
  have hs (weyl : Bool) : (Function.mulSupport (mixedGoodTerm E τ L ν r
      (if weyl then some 0 else none))).Finite := by
    let T := (univ : Finset (Places S K)).image goodPlace
    refine T.finite_toSet.subset ?_
    intro w hw
    by_contra hn
    apply hw
    rw [mixedGoodTerm]
    by_cases h : w ∈ E
    · exact if_pos h
    have ht : ¬ ∃ j : Places S K, goodPlace j = w :=
      fun ⟨j,hj⟩ => hn (mem_image.mpr ⟨j,mem_univ _,hj⟩)
    refine Eq.trans (b := mixedGoodFactor E (originalTests E τ L) ν τ r weyl w) ?_ ?_
    · rw [mixedGoodFactor,if_neg h,if_neg h]
      have hd : (if weyl then some (0:F) else none).map (FinitePlace.embedding w.maximalIdeal) =
          (if weyl then some (0:fieldAt w) else none) := by
        cases weyl
        · rfl
        · exact congrArg some (map_zero (FinitePlace.embedding w.maximalIdeal))
      rw [hd]
      exact integral_congr_ae (Filter.Eventually.of_forall (mixed_test_at_good E τ L r w h _))
    rw [mixed_good_factor E _ ν τ inv mass hc r weyl w h,dif_neg ht]
    simp [shellWeight]
  cases δ with
  | none => exact hs false
  | some x =>
    by_cases hx : x = 0
    · subst x; exact hs true
    let t := Units.mk0 x hx
    refine (mixedActive E r t).finite_toSet.subset ?_
    intro w hw
    by_contra hn
    apply hw
    rw [mixedGoodTerm]
    by_cases h : w ∈ E
    · exact if_pos h
    rw [if_neg h]
    refine Eq.trans ?_ (mixed_signed_inactive E ν τ mass hc r t w h hn)
    exact integral_congr_ae (Filter.Eventually.of_forall (mixed_test_regular E τ L r w h t))

end QuadraticTwists.Hilbert.Hecke
