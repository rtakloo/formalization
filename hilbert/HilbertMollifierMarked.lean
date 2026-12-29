import HilbertMollifierContraction
import QuadraticTwists.PrimeSum

/-! §28, lines 6560–6569. Apply the finite removal and local bound of the
pinned PrimeSum file to prime ideals. The ambient cube stays at X while
the actual totient sum runs up to X/Nj. No injectivity of norms is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree QuadraticTwists.Arithmetic.PrimeSum
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def idealHarmonic (S : Set (Ideal (𝓞 F))) (Y : ℝ) :=
  ∑ I ∈ eligible S Y, 1 / (Nat.card (𝓞 F ⧸ I)ˣ : ℝ)

theorem harmonic_in_cube (S : Set (Ideal (𝓞 F))) {Y : ℝ} (hy : Y ≤ X) :
    idealHarmonic S Y =
      H (normP (S:=S) (X:=X)) (cut normP Y) := by
  have he : eligible S Y =
      (univ.filter (fun d : Divisor (Places S X) => index normP d ≤ Y)).image sf := by
    ext I
    rw [eligible_iff,mem_image]
    constructor
    · rintro ⟨hi,ht⟩
      obtain ⟨d,_,rfl⟩ := (product_iff (S:=S) (X:=X) I).mp ⟨hi.trans hy,ht⟩
      exact ⟨d,mem_filter.mpr ⟨mem_univ _,by rwa [← sf_norm]⟩,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      have h := (mem_filter.mp hd).2
      exact ⟨by rwa [sf_norm], ((product_iff _).mpr ⟨d,h.trans hy,rfl⟩).2⟩
  unfold idealHarmonic H
  rw [he,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [sf_totient]
  by_cases h : index normP d ≤ Y
  · rw [cut,if_pos h,if_pos h,mul_one,one_div]
    unfold weight phi
    rw [← prod_inv_distrib]
    exact prod_congr rfl fun q _ => by cases he : d q <;> simp [mass,he,one_div]
  rw [cut,if_neg h,if_neg h,mul_zero]

theorem marked_local_error (j : Places S X) :
    |(2/(normP j-1)+1/(normP j-1)^2) * Squarefree.slice normP j X -
      2/normP j * idealHarmonic S (X/normP j)| ≤
      8/(normP j)^2 * idealHarmonic S (X/normP j) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hj : normP j ≤ X := j.property.2.2.2
  have hy := div_le_self (show 0 ≤ X by linarith [hp j]) (hp j).le
  rw [harmonic_in_cube S hy]
  exact local_bound (normP_lower j) (slice_nonneg normP hp j _)
    (slice_mono normP hp j hy) (QuadraticTwists.Arithmetic.PrimeSum.remove normP hp j X)

theorem marked_prime_reduction (S : Set (Ideal (𝓞 F))) (X : ℝ) {κ E : ℝ} (hk : 0 ≤ κ)
    (hh : ∀ Y, 1 ≤ Y → Y ≤ X → |idealHarmonic S Y - κ * Real.log Y| ≤ E) :
    |logTerm (normP (S:=S) (X:=X)) X -
      2 * κ * ∑ j : Places S X, Real.log (normP j) / normP j * Real.log (X/normP j)| ≤
      8 * (κ * Real.log X + E) * (∑ j : Places S X, Real.log (normP j) / (normP j)^2) +
      2 * E * ∑ j : Places S X, Real.log (normP j) / normP j := by
  unfold logTerm
  rw [mul_sum,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hp := normP_lower j
  have hj : normP j ≤ X := j.property.2.2.2
  have hpos : 0 < normP j := by linarith
  have hl := Real.log_nonneg (show 1 ≤ normP j by linarith)
  have hy : 1 ≤ X / normP j := (le_div_iff₀ hpos).mpr (by simpa)
  have hu := div_le_self (show 0 ≤ X by linarith) (show 1 ≤ normP j by linarith)
  have he := hh _ hy hu
  have hb : idealHarmonic S (X/normP j) ≤ κ * Real.log X + E := by
    have ht := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hu) hk
    linarith only [ht,(abs_le.mp he).2]
  let p := normP j
  let y := idealHarmonic S (X/p)
  let u := (2/(p-1)+1/(p-1)^2) * Squarefree.slice normP j X
  have h1 : |u - 2/p*y| ≤ 8/p^2 * (κ * Real.log X + E) :=
    (marked_local_error j).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have h2 := add_le_add (mul_le_mul_of_nonneg_left h1 hl)
    (mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * Real.log p / p by unfold p; positivity))
  refine le_trans ?_ (h2.trans_eq (by unfold p; ring))
  have ht (a b : ℝ) (ha : 0 ≤ a) : a * |b| = |a*b| := by rw [abs_mul,abs_of_nonneg ha]
  rw [ht _ _ hl,ht _ _ (show 0 ≤ 2 * Real.log p / p by unfold p; positivity)]
  refine le_trans ?_ (abs_add_le _ _)
  apply le_of_eq
  congr 1
  unfold u y p
  ring

end QuadraticTwists.Hilbert.Hecke
