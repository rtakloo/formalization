import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic

/-! Lemma 9.1, Step 3. Detection of the largest pole by a nonzero
residue. An injective map out of a local ring accommodates stalks as
well as literal subrings of the function field. -/

namespace Manin

variable {I R K L : Type*} [CommRing R] [CommRing K] [CommRing L]
    {ι : R →+* K} {ρ : R →+* L} {x : R} {d : ℕ}

/-- Clearing a smaller pole to a strictly higher order kills its residue. -/
theorem relative_order_lower {m : ℕ} (hm : m < d) (hx : ρ x = 0)
    {g : K} {B : R} (hb : ι B = (ι x) ^ m * g) :
    ι (x ^ (d - m) * B) = (ι x) ^ d * g ∧ ρ (x ^ (d - m) * B) = 0 := by
  constructor
  · rw [map_mul, map_pow, hb, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm.le]
  · rw [map_mul, map_pow, hx, zero_pow (Nat.sub_pos_of_lt hm).ne', zero_mul]

/-- A nonzero residue after clearing order d rules out clearing order d−1. -/
theorem relative_order_obstruction (hi : Function.Injective ι) (hx : ρ x = 0) (hd : 0 < d)
    {g : K} {A : R} (ha : ι A = (ι x) ^ d * g) (hn : ρ A ≠ 0) :
    (ι x) ^ (d - 1) * g ∉ Set.range ι := by
  rintro ⟨b, hb⟩
  have he : A = x * b := by
    apply hi
    rw [ha, map_mul, hb, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
  exact hn (by rw [he, map_mul, hx, zero_mul])

variable {s top : Finset I} {A : I → R} {g : I → K}

/-- The sum of the cleared representatives is a representative for the
sum. Only the specified top terms survive in its residue. -/
theorem relative_order_sum (hi : Function.Injective ι) (hx : ρ x = 0) (hd : 0 < d)
    (ht : top ⊆ s) (ha : ∀ i ∈ s, ι (A i) = (ι x) ^ d * g i)
    (hlo : ∀ i ∈ s, i ∉ top → ρ (A i) = 0) {a : I → L}
    (htop : ∀ i ∈ top, ρ (A i) = a i) (hne : (∑ i ∈ top, a i) ≠ 0) :
    ι (∑ i ∈ s, A i) = (ι x) ^ d * (∑ i ∈ s, g i) ∧
    ρ (∑ i ∈ s, A i) = (∑ i ∈ top, a i) ∧
    ρ (∑ i ∈ s, A i) ≠ 0 ∧
    (ι x) ^ (d - 1) * (∑ i ∈ s, g i) ∉ Set.range ι := by
  have hrep : ι (∑ i ∈ s, A i) = (ι x) ^ d * (∑ i ∈ s, g i) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl ha
  have hres : ρ (∑ i ∈ s, A i) = (∑ i ∈ top, a i) := by
    rw [map_sum, ← Finset.sum_subset ht hlo]
    exact Finset.sum_congr rfl htop
  have hn := hres.trans_ne hne
  exact ⟨hrep, hres, hn, relative_order_obstruction hi hx hd hrep hn⟩

/-- The leading forms may be compared in a ring of functions after a
common change of trivialization. No injectivity of the comparison map or
absence of zero divisors in the function ring is required. -/
theorem relative_order_sum_unit {S : Type*} [CommRing S] (e : L →+* S) (u : Sˣ)
    (hi : Function.Injective ι) (hx : ρ x = 0) (hd : 0 < d)
    (ht : top ⊆ s) (ha : ∀ i ∈ s, ι (A i) = (ι x) ^ d * g i)
    (hlo : ∀ i ∈ s, i ∉ top → ρ (A i) = 0) {a : I → S}
    (htop : ∀ i ∈ top, e (ρ (A i)) = (u : S) * a i) (hne : (∑ i ∈ top, a i) ≠ 0) :
    ι (∑ i ∈ s, A i) = (ι x) ^ d * (∑ i ∈ s, g i) ∧
    e (ρ (∑ i ∈ s, A i)) = (u : S) * (∑ i ∈ top, a i) ∧
    ρ (∑ i ∈ s, A i) ≠ 0 ∧
    (ι x) ^ (d - 1) * (∑ i ∈ s, g i) ∉ Set.range ι := by
  have he : e (∑ i ∈ top, ρ (A i)) = (u : S) * (∑ i ∈ top, a i) := by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl htop
  have hn : (∑ i ∈ top, ρ (A i)) ≠ 0 := by
    intro hz
    apply hne
    rw [hz, map_zero] at he
    have h := congrArg (fun v : S => (↑u⁻¹ : S) * v) he.symm
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using h
  obtain ⟨hr, hs, hres, hno⟩ := relative_order_sum hi hx hd ht ha hlo
    (a := fun i => ρ (A i)) (fun _ _ => rfl) hn
  exact ⟨hr, (congrArg e hs).trans he, hres, hno⟩

/-- Direct subring formulation, with membership and nonmembership in R. -/
theorem relative_order_subring (R : Subring K) (ρ : R →+* L)
    {x : R} (hx : ρ x = 0) (hd : 0 < d) (ht : top ⊆ s)
    {A : I → R} (ha : ∀ i ∈ s, (A i : K) = (x : K) ^ d * g i)
    (hlo : ∀ i ∈ s, i ∉ top → ρ (A i) = 0) {a : I → L}
    (htop : ∀ i ∈ top, ρ (A i) = a i) (hne : (∑ i ∈ top, a i) ≠ 0) :
    (∃ b : R, (b : K) = (x : K) ^ d * (∑ i ∈ s, g i) ∧
      ρ b = (∑ i ∈ top, a i) ∧ ρ b ≠ 0) ∧
    (x : K) ^ (d - 1) * (∑ i ∈ s, g i) ∉ R := by
  have hi : Function.Injective R.subtype := fun _ _ h => Subtype.ext h
  obtain ⟨hr, hs, hres, hno⟩ := relative_order_sum (A := A) (g := g) hi hx hd ht ha hlo htop hne
  refine ⟨⟨∑ i ∈ s, A i, hr, hs, hres⟩, fun h => hno ?_⟩
  exact ⟨⟨(x : K) ^ (d - 1) * (∑ i ∈ s, g i), h⟩, rfl⟩

end Manin
