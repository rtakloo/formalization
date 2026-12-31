import Manin.RelativeSurvive
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Localization.AtPrime

/-! Lemma 9.1, Step 1. A regular corrected fraction can be represented
with a denominator away from the branch. Clearing this denominator
recovers the full required power of the branch parameter. -/

namespace Manin

variable {R F : Type*} [CommRing R] [Field F]

def relativeRegularAt (e : R →+* F) (x : R) (u : F) : Prop :=
  ∃ d b : R, ¬ x ∣ d ∧ e d * u = e b

/-- A representation away from x is equivalent to membership in the
image of the local ring at the principal prime (x). -/
theorem relative_regular_iff_range {e : R →+* F} (he : Function.Injective e)
    (x : R) [(Ideal.span ({x} : Set R)).IsPrime] {O : Type*} [CommRing O]
    [Algebra R O] [IsLocalization.AtPrime O (Ideal.span ({x} : Set R))]
    (ι : O →+* F) (hι : ∀ a, ι (algebraMap R O a) = e a) (u : F) :
    relativeRegularAt e x u ↔ u ∈ Set.range ι := by
  constructor
  · rintro ⟨d,b,hd,hb⟩
    have hmem : d ∈ (Ideal.span ({x} : Set R)).primeCompl :=
      fun h => hd (Ideal.mem_span_singleton.mp h)
    have hne : e d ≠ 0 := by
      intro h
      apply hd
      rw [he (h.trans (map_zero e).symm)]
      exact dvd_zero x
    refine ⟨IsLocalization.mk' O b (⟨d,hmem⟩ : (Ideal.span ({x} : Set R)).primeCompl), ?_⟩
    apply mul_left_cancel₀ hne
    have h := congrArg ι (IsLocalization.mk'_spec'_mk O b d hmem)
    rw [map_mul, hι, hι] at h
    exact h.trans hb.symm
  · rintro ⟨v,rfl⟩
    obtain ⟨⟨b,d⟩,hd⟩ :=
      IsLocalization.surj (Ideal.span ({x} : Set R)).primeCompl v
    refine ⟨d.val,b,fun h => d.property (Ideal.mem_span_singleton.mpr h),?_⟩
    change v * algebraMap R O d.val = algebraMap R O b at hd
    rw [mul_comm, ← hι, ← map_mul, hd, hι]

variable [IsDomain R]

theorem relative_regular_pow {e : R →+* F} (he : Function.Injective e)
    {x B C : R} {u : F} {n : ℕ} (hx : Prime x) (hC : x ^ n ∣ C)
    (hu : e C * u = e B) (hreg : relativeRegularAt e x u) : x ^ n ∣ B := by
  obtain ⟨d,b,hd,hb⟩ := hreg
  have h : d * B = C * b := by
    apply he
    rw [map_mul, map_mul, ← hu, ← hb, mul_left_comm]
  apply hx.pow_dvd_of_dvd_mul_left n hd
  rw [h]
  exact dvd_mul_of_dvd_left hC b

/-- The common denominator E Q is shared by f and the correction a w.
The parameter may occur in both E and Q. -/
theorem relative_regular_correction {e : R →+* F} (he : Function.Injective e)
    {x A P E Q a : R} {f w : F} {n : ℕ} (hx : Prime x) (hd : x ^ n ∣ E * Q)
    (hf : e (E * Q) * f = e A) (hw : e Q * w = e P)
    (hreg : relativeRegularAt e x (f - e a * w)) :
    x ^ n ∣ A - E * (a * P) := by
  refine relative_regular_pow he hx hd ?_ hreg
  rw [mul_sub, hf]
  simp only [map_sub, map_mul]
  rw [← hw]
  ring

variable {I J S K : Type*} [Fintype I] [Fintype J] [DecompositionMonoid R]
  [CommRing S] [IsDomain S] [Field K] [Algebra K R]

/-- Branch regularity suffices for the pole-survival argument, including
the simultaneous extra and character denominator orders. -/
theorem relative_survive_local (m : I → K → ℕ) (j : J → I) (hj : Function.Injective j)
    (x : I → R) (hx : ∀ i, Prime (x i)) (hp : Pairwise fun i k => IsRelPrime (x i) (x k))
    (n : I → ℕ) (t : J → ℕ) {A P : R}
    (hP : ∀ i k, i ≠ k → ∀ a b : R, P ≠ x (j i) ^ t i * a + x (j k) ^ t k * b)
    (pull : R →+* S) (s lead : S) (hs : ¬ s ∣ lead)
    (hR : pull (∏ k, x k ^ n k) ≠ 0) (hQ : pull (∏ i, x (j i) ^ t i) ≠ 0)
    (hh : pull P = pull (∏ i, x (j i) ^ t i))
    (hf : s * pull A = lead * pull (∏ k, x k ^ n k) * pull (∏ i, x (j i) ^ t i))
    {e : R →+* F} (he : Function.Injective e) {f w : F}
    (hA : e ((∏ k, x k ^ n k) * (∏ i, x (j i) ^ t i)) * f = e A)
    (hw : e (∏ i, x (j i) ^ t i) * w = e P)
    (hreg : ∀ i a, m i a = 0 → relativeRegularAt e (x i) (f - e (algebraMap K R a) * w)) :
    ∃ i, ∀ a, 0 < m i a := by
  let r := fun k => x k ^ n k
  let q := fun i => x (j i) ^ t i
  have hr (k : I) : r k ∣ ∏ l, r l := Finset.dvd_prod_of_mem r (Finset.mem_univ k)
  have hq (i : J) : q i ∣ ∏ l, q l := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  refine relative_survive m j (A := A) (P := P) (q := q) (r := r)
    (fun {_ _} h => (hp (hj.ne h)).pow) (fun {_ _} h => (hp h).pow)
    (fun _ _ h => (hp h).pow) hP pull s lead hs hR hQ hh hf ?_ ?_
  · intro i a ha
    exact relative_regular_correction (n := n i) he (hx i) (dvd_mul_of_dvd_left (hr i) _)
      hA hw (hreg i a ha)
  · intro i a ha
    change x (j i) ^ n (j i) * x (j i) ^ t i ∣ _
    rw [← pow_add]
    have hd : x (j i) ^ (n (j i) + t i) ∣ (∏ l, r l) * (∏ l, q l) := by
      rw [pow_add]
      exact mul_dvd_mul (hr (j i)) (hq i)
    exact relative_regular_correction he (hx (j i)) hd hA hw (hreg (j i) a ha)

end Manin
