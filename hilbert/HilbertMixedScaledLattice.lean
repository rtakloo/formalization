import HilbertWWSeparation

/-! §25. Product separation with arbitrary positive archimedean scales. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

def mixedCoords (s : V → ℝ) (x : Fˣ) (j : V) :=
  s j * arch IsTotallyReal.isReal (x:F) j

theorem mixed_scaled_min (s : V → ℝ) (hs : ∀ j, 0 < s j)
    (I : Ideal (𝓞 F)) (hi : 0 < (Ideal.absNorm I:ℝ)) (x : F)
    (hx : x ≠ 0) (hm : x ∈ (1:J)/(I:J)) :
    1 / ((Ideal.absNorm I:ℝ) / ∏ j, s j) ≤
      ∏ j, |s j * arch IsTotallyReal.isReal x j| := by
  simp_rw [abs_mul,fun j => abs_of_pos (hs j)]
  rw [prod_mul_distrib,div_div_eq_mul_div,mul_comm (1:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (inverse_min IsTotallyReal.isReal I hi hx hm)
    (prod_nonneg fun j _ => (hs j).le)

theorem mixed_scaled_sep (s : V → ℝ) (hs : ∀ j, 0 < s j)
    (I : Ideal (𝓞 F)) (hi : 0 < (Ideal.absNorm I:ℝ)) (x y : Fˣ)
    (hx : (x:F) ∈ (1:J)/(I:J)) (hy : (y:F) ∈ (1:J)/(I:J)) (hne : x ≠ y) :
    1 / ((Ideal.absNorm I:ℝ) / ∏ j, s j) ≤
      ∏ j, |mixedCoords s x j - mixedCoords s y j| := by
  have hn : (x:F) - (y:F) ≠ 0 := sub_ne_zero.mpr (fun h => hne (Units.ext h))
  simpa only [mixedCoords,arch,map_sub,mul_sub] using
    mixed_scaled_min s hs I hi _ hn ((groupOf ((1:J)/(I:J))).sub_mem hx hy)

end QuadraticTwists.Hilbert.Hecke
