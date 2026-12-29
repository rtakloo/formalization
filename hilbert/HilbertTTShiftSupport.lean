import HilbertMixedDenominator
import HilbertTraceDual

/-! §27, v1 lines 6098–6146. The Hecke ideal cancels from the
denominator of each scaled coordinate. The resulting additive
group is independent of the index within the chosen narrow class. -/
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset Oscillation
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_scaled_mem (C L : Ideal (𝓞 F)) (hl : L ≠ ⊥)
    (r : Places S K → ℕ) (α : F) (ha : α ∈ ((C * idealIndex r : Ideal (𝓞 F)):J))
    (x : Fˣ) (hg : ∀ q, goodPlace q (x:F) ≤ normP q ^ r q)
    (hs : ∀ v : HeightOneSpectrum (𝓞 F), (∀ q : Places S K, goodPrime q ≠ v) →
      ∃ n : ℕ, L ≤ v.asIdeal ^ n ∧ FinitePlace.mk v (x:F) ≤ (Ideal.absNorm v.asIdeal:ℝ)^n) :
    α * (x:F) ∈ groupOf ((C:J)/(L:J)) := by
  classical
  have hi : idealIndex r ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  have hx := mixed_denominator L hl r x hg hs
  let D : J := ((L * idealIndex r : Ideal (𝓞 F)):J)
  have hd : D ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (mul_ne_zero hl hi)
  have hu : (1/D) * D ≤ 1 :=
    (FractionalIdeal.le_div_iff_mul_le hd).mp le_rfl
  have h : ((C * idealIndex r : Ideal (𝓞 F)):J) * (1/D) ≤ (C:J)/(L:J) := by
    apply (FractionalIdeal.le_div_iff_mul_le (FractionalIdeal.coeIdeal_ne_zero.mpr hl)).mpr
    calc
      _ = (C:J) * ((1/D) * D) := by
        unfold D
        simp only [FractionalIdeal.coeIdeal_mul]
        rw [mul_assoc, mul_assoc, mul_left_comm (idealIndex r : J), mul_comm (idealIndex r : J) (L : J)]
      _ ≤ (C:J) * 1 := FractionalIdeal.mul_le_mul_left hu _
      _ = _ := mul_one _
  exact h (FractionalIdeal.mul_mem_mul ha hx)

theorem tt_shift_support (C L : Ideal (𝓞 F)) (hl : L ≠ ⊥)
    (r : Places S K → ℕ) (α t : F) (ha : α ∈ ((C * idealIndex r : Ideal (𝓞 F)):J))
    (ha0 : α ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    let u := t/(1-t)
    let z := -α*u
    let w := α*(1+u)
    (∀ x ∈ ({u,1+u} : Set F), ∀ q, goodPlace q x ≤ normP q ^ r q) →
    (∀ x ∈ ({u,1+u} : Set F), ∀ v : HeightOneSpectrum (𝓞 F),
      (∀ q : Places S K, goodPrime q ≠ v) →
      ∃ n : ℕ, L ≤ v.asIdeal ^ n ∧ FinitePlace.mk v x ≤ (Ideal.absNorm v.asIdeal:ℝ)^n) →
    z ∈ groupOf ((C:J)/(L:J)) ∧ w ∈ groupOf ((C:J)/(L:J)) ∧
      z ≠ 0 ∧ w ≠ 0 ∧ z+w = α ∧ t = -z/w := by
  intro u z w hg hs
  have hd : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  have hu : u ≠ 0 := div_ne_zero ht hd
  have he : 1+u = 1/(1-t) := by
    unfold u
    field_simp
  have hv : 1+u ≠ 0 := by rw [he]; exact div_ne_zero one_ne_zero hd
  have hw : w ≠ 0 := mul_ne_zero ha0 hv
  have hm (x : F) (hx : x ≠ 0) (h : x ∈ ({u,1+u} : Set F)) :
      α*x ∈ groupOf ((C:J)/(L:J)) :=
    tt_scaled_mem C L hl r α ha (Units.mk0 x hx) (hg x h) (hs x h)
  refine ⟨?_, hm _ hv (by simp), mul_ne_zero (neg_ne_zero.mpr ha0) hu, hw, ?_, ?_⟩
  · rw [show z = -(α*u) from neg_mul α u]
    exact (groupOf ((C:J)/(L:J))).neg_mem (hm _ hu (by simp))
  · unfold z w
    ring
  · apply (eq_div_iff hw).mpr
    unfold w z
    rw [he]
    unfold u
    ring

end QuadraticTwists.Hilbert.Hecke
