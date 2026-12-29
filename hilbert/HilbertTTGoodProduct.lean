import HilbertTTSphericalMass
import HilbertMixedIdeal

/-! §27, v1 lines 6098–6111 and 6131–6142. The indexed good-place
product uses the actual regular integral. No assertion about omitted
places or the existence of a balanced generator is made. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {X : ℝ}
local notation "P" => Places S X
abbrev ttEmbed (j : P) := FinitePlace.embedding (goodPlace j).maximalIdeal
set_option maxHeartbeats 1200000

def ttGoodIntegral (w : FinitePlace F) (ν : Measure (fieldAt w)ˣ) (t : F) (r : ℕ) : ℂ :=
  ∫ p, sphericalMatrix w r (ttRegularMatrix (FinitePlace.embedding w.maximalIdeal t) p)
    ∂ν.prod ν

def ttShiftFactor (r : P → ℕ) (A : P → ℤ) : ℂ :=
  ∏ j, ((((r j : ℤ)+A j+1).toNat) : ℂ)

variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
include mass

theorem tt_good_product (t : F) (ht : t ≠ 1) (r : P → ℕ) (A B : P → ℤ)
    (hu : ∀ j : P, Valued.v (ttEmbed j (t/(1-t) : F)) = ttVal (A j))
    (hw : ∀ j : P, Valued.v (ttEmbed j (1+t/(1-t) : F)) = ttVal (B j)) :
    (∏ j, ttGoodIntegral (goodPlace j) (ν (goodPlace j)) t (r j)) =
      ttShiftFactor r A * ttShiftFactor r B *
        Complex.ofReal ((Ideal.absNorm (idealIndex r):ℝ)^(-(1:ℝ)/2)) := by
  rw [← mixed_shell_product,Complex.ofReal_prod,ttShiftFactor,ttShiftFactor,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have h : ttEmbed j t ≠ 1 := fun h => ht ((ttEmbed j).injective (h.trans (map_one (ttEmbed j)).symm))
  exact tt_spherical_mass (goodPlace j) _ (mass _) _ h (A j) (B j)
    (by simpa only [map_div₀,map_sub,map_one] using hu j)
    (by simpa only [map_add,map_div₀,map_sub,map_one] using hw j) (r j)

theorem tt_good_ideal_product (t : F) (ht : t ≠ 1) (I : Ideal (𝓞 F))
    (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hi : (Ideal.absNorm I:ℝ) ≤ X)
    (hc : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (A B : P → ℤ)
    (hu : ∀ j : P, Valued.v (ttEmbed j (t/(1-t) : F)) = ttVal (A j))
    (hw : ∀ j : P, Valued.v (ttEmbed j (1+t/(1-t) : F)) = ttVal (B j)) :
    (∏ j : P, ttGoodIntegral (goodPlace j) (ν (goodPlace j)) t (heckeExponents I j)) =
      ttShiftFactor (heckeExponents I) A * ttShiftFactor (heckeExponents I) B *
        Complex.ofReal ((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) := by
  rw [tt_good_product ν mass t ht _ A B hu hw,full_index hl hi hc]

end QuadraticTwists.Hilbert.Hecke
