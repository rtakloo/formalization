import HilbertWWCylinder
import HilbertOrbitMass

/-! §25, upper ratios. Invert the ratio and use product separation on a
fixed fractional ideal. This avoids a separate summation over units. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Finset NumberField Oscillation Boxes
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

def upperDecay (k z : ℝ) := z^(k/2) / (1+z)^(k-1)

theorem upper_decay {k t : ℝ} (hk : 4 ≤ k) (ht : 0 < t) :
    upperDecay k t⁻¹ ≤ min 1 (t^(-3/2:ℝ)) := by
  let z := t⁻¹
  have hz : 0 < z := inv_pos.mpr ht
  have hp : 1 ≤ 1+z := by linarith
  have h (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ k-1) : z^a ≤ (1+z)^(k-1) :=
    (rpow_le_rpow hz.le (by linarith : z ≤ 1+z) ha).trans (rpow_le_rpow_of_exponent_le hp hb)
  change z^(k/2) / (1+z)^(k-1) ≤ _
  apply le_min
  · exact (div_le_one (by positivity)).mpr (h _ (by linarith) (by linarith))
  rw [show t^(-3/2:ℝ) = z^(3/2:ℝ) by
    unfold z
    rw [inv_rpow ht.le,← rpow_neg ht.le]
    norm_num]
  apply (div_le_iff₀ (by positivity)).mpr
  exact le_trans (le_of_eq (show z^(k/2) = z^(3/2:ℝ) * z^(k/2-3/2) by
    rw [← rpow_add hz]; ring_nf))
    (mul_le_mul_of_nonneg_left (h _ (by linarith) (by linarith)) (by positivity))

theorem upper_mass (v : V) (I : Ideal (𝓞 F)) (hI : 0 < (Ideal.absNorm I:ℝ))
    (k : V → ℝ) (hk : ∀ j, 4 ≤ k j) (f : Fˣ → ℝ) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ x, f x ≠ 0 → ∀ j, 0 < coords x j)
    (hi : ∀ x, f x ≠ 0 → (x:F)⁻¹ ∈ (1:J)/(I:J))
    (hb : ∀ x, f x ≠ 0 → f x ≤ C * ∏ j, upperDecay (k j) (coords x j)⁻¹) :
    Summable f := by
  have major (x) (hx : f x ≠ 0) : f x ≤ C * ∏ j, min 1 (coords x j^(-3/2:ℝ)) := by
    refine (hb x hx).trans (mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) hc)
    · intro j _
      have := hs x hx j
      unfold upperDecay
      positivity
    · exact fun j _ => upper_decay (hk j) (hs x hx j)
  have sep : ∀ x, f x ≠ 0 → ∀ y, f y ≠ 0 → x ≠ y →
      1/(Ideal.absNorm I:ℝ) ≤ ∏ j, |coords x j - coords y j| := by
    intro x hx y hy hxy
    have ht := inverse_min IsTotallyReal.isReal I hI
      (sub_ne_zero.mpr (show (x:F)⁻¹ ≠ (y:F)⁻¹ from fun e => hxy (Units.ext (inv_injective e))))
      ((groupOf ((1:J)/(I:J))).sub_mem (hi x hx) (hi y hy))
    simpa only [coords,arch,map_sub] using ht
  have low := fun x hx => inverse_min IsTotallyReal.isReal I hI (inv_ne_zero x.ne_zero) (hi x hx)
  let D := (2:ℝ)^(3/2:ℝ)
  have hd : 1 ≤ D := one_le_rpow (by norm_num) (by norm_num)
  have H := absolute_cells v coords f hI
    (show 0 ≤ C*D^Fintype.card V by unfold D; positivity)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    hn hs sep low
  refine (H ?_).1
  intro x hx a box
  refine (major x hx).trans ?_
  rw [mul_assoc,← card_univ,← prod_const,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ =>
    le_min zero_le_one (rpow_nonneg (hs x hx j).le _)) ?_) hc
  intro j _
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans hd),mul_one]
  refine le_min ((min_le_left _ _).trans hd) ((min_le_right _ _).trans ?_)
  have ht := rpow_le_rpow_of_nonpos (side_pos _) (box j).2 (by norm_num : (-3/2:ℝ) ≤ 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hd))
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hs x hx j).le,← mul_assoc]
  unfold D
  rw [← rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num

end QuadraticTwists.Hilbert.Hecke
