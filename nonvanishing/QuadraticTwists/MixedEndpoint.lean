import QuadraticTwists.MixedExpand
import QuadraticTwists.MixedCharacter

/-! # Endpoint of the local replacements for the mixed moment -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Arithmetic Finset

def squareSum (ψ : ℕ → ℝ) (S : Finset ℕ) (X : ℝ) :=
  ∑ m : ↥S → Bool, ∑ n : ↥S → Bool,
    (if vol S m ≤ X then (1:ℝ) else 0) * (if vol S n ≤ X then (1:ℝ) else 0) *
    ∏ j : ↥S, entry j.val (ψ j.val) (m j) (n j)

/-- If every prime up to X has been removed, the only possible free
integer in the cut is one. -/
theorem free_at_end {X x : ℝ} {A : Finset ℕ} (hA : Sieve.primes X ⊆ A)
    (hx : x ≤ X) {i : ℕ} (hi : i ∈ cut x) (hf : free A i) : i = 1 := by
  by_contra he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  have hle : (p:ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hi).1 hd)).trans ((bounds hi).2.trans hx)
  exact hf p (hA (mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor hle)),hp⟩)) hd

theorem vol_ge_one {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (m : ↥S → Bool) :
    1 ≤ vol S m := by
  rw [← Finset.prod_const_one (s := (univ : Finset ↥S))]
  refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun j _ => ?_
  split
  · exact_mod_cast (hp j.val j.property).pos
  · exact le_rfl

theorem cut_empty_of_lt {x : ℝ} (hx : x < 1) : cut x = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i,hi⟩
  have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
  exact (not_le.mpr hx) (h1.trans (bounds hi).2)

theorem rect_at_end {X x y : ℝ} {A : Finset ℕ} (hA : Sieve.primes X ⊆ A) (ho : 1 ∉ A)
    {m ψ : ℕ → ℝ} (hm : m 1 = 1) (hψ : ψ 1 = 1) (hx : x ≤ X) (hy : y ≤ X) :
    rect m ψ A x y =
      (if 1 ≤ x then (1:ℝ) else 0) * (if 1 ≤ y then (1:ℝ) else 0) := by
  by_cases h₁ : 1 ≤ x
  · by_cases h₂ : 1 ≤ y
    · have hfree : free A 1 := fun p hp hd => ho (Nat.eq_one_of_dvd_one hd ▸ hp)
      have hu : h m 1 = 1 := by simp [h,coeff,cut,hm]
      have hs : summatory (fun c => if free A c then ψ c else 0) (min x y) = 1 := by
        rw [summatory,sum_eq_single_of_mem 1 (member le_rfl (by simpa using le_min h₁ h₂))]
        · simp [hfree,hψ]
        intro c hc hne
        have hf := mt (free_at_end hA ((min_le_left x y).trans hx) hc) hne
        simp [hf]
      rw [rect,sum_eq_single_of_mem 1 (member le_rfl (by simpa using h₁))]
      · rw [sum_eq_single_of_mem 1 (member le_rfl (by simpa using h₂))]
        · simp [h₁,h₂,hfree,hu,hs]
        intro j hj hne
        simp [mt (free_at_end hA hy hj) hne]
      intro i hi hne
      simp [mt (free_at_end hA hx hi) hne]
    simp [rect,cut_empty_of_lt (lt_of_not_ge h₂),h₂]
  simp [rect,cut_empty_of_lt (lt_of_not_ge h₁),h₁]

/-- At the endpoint the restriction on the excluded set P only has to
ensure that one survives. The two real cutoffs include equality. -/
theorem evolve_end_of_one_notMem (R : Pair) (P : Finset ℕ) (X : ℝ)
    (hX : 1 ≤ X) (hP : 1 ∉ P) :
    let S := Sieve.primes X \ P
    evolve (MixedDiagonal.ψ R) S (rect (MixedCharacter.signed R) (MixedDiagonal.ψ R) (P ∪ S)) X X =
      squareSum (MixedDiagonal.ψ R) S X := by
  intro S
  have hA : Sieve.primes X ⊆ P ∪ S := by
    intro p hp
    by_cases h : p ∈ P
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hp : ∀ p ∈ S, Nat.Prime p :=
    fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
  have ho : 1 ∉ P ∪ S := fun h => (mem_union.mp h).elim hP (fun hs => (hp _ hs).ne_one rfl)
  have hψ : MixedDiagonal.ψ R 1 = 1 := by simp [MixedDiagonal.ψ,Twist.value]
  have hm : MixedCharacter.signed R 1 = 1 := by simp [MixedCharacter.signed_value,hψ]
  have hv (m : ↥S → Bool) : X / vol S m ≤ X :=
    div_le_self (zero_le_one.trans hX) (vol_ge_one hp m)
  have hcut (m : ↥S → Bool) : 1 ≤ X / vol S m ↔ vol S m ≤ X := by
    rw [le_div_iff₀ (zero_lt_one.trans_le (vol_ge_one hp m)),one_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [rect_at_end hA ho hm hψ (hv m) (hv n),mul_comm]
  simp only [hcut]

theorem evolve_end (R : Pair) (P : Finset ℕ) (X : ℝ)
    (hX : 1 ≤ X) (hp : ∀ p ∈ P, Nat.Prime p) :
    let S := Sieve.primes X \ P
    evolve (MixedDiagonal.ψ R) S (rect (MixedCharacter.signed R) (MixedDiagonal.ψ R) (P ∪ S)) X X =
      squareSum (MixedDiagonal.ψ R) S X :=
  evolve_end_of_one_notMem R P X hX (fun h => (hp _ h).ne_one rfl)

end QuadraticTwists.MixedSeries
