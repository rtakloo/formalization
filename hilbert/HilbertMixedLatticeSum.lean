import HilbertMixedCellsSum
import HilbertMixedScaledLattice

/-! §25. Sum the regular orbit majorant on the scaled inverse ideal. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem mixed_lattice_sum (v : V) (s : V → ℝ) (hs : ∀ j, 0 < s j)
    (I : Ideal (𝓞 F)) (hi : 0 < (Ideal.absNorm I:ℝ)) (f : Fˣ → ℝ)
    {C e p : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e) (hp : 1 ≤ p) (hu : p+e < 2)
    (hn : ∀ x, 0 ≤ f x) (support : ∀ x, f x ≠ 0 → (x:F) ∈ (1:J)/(I:J))
    (bound : ∀ x, f x ≠ 0 → f x ≤ C * ∏ j, (max 1 |mixedCoords s x j|)^(e-2)) :
    Summable f ∧ ∑' x, f x ≤ mixedCellsCost (Fintype.card V) C
      ((Ideal.absNorm I:ℝ) / ∏ j, s j) e p := by
  classical
  exact mixed_cells_sum v (mixedCoords s) f (div_pos hi (prod_pos fun j _ => hs j)) hc he hp hu hn
    (fun x hx y hy => mixed_scaled_sep s hs I hi x y (support x hx) (support y hy))
    (fun x hx => mixed_scaled_min s hs I hi (x:F) x.ne_zero (support x hx)) bound

end QuadraticTwists.Hilbert.Hecke
