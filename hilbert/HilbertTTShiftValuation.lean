import HilbertTTGoodProduct
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! §27, v1 lines 6098–6111 and 6131–6142. Good places beyond the
Hecke index have degree zero but can contribute nontrivial factors
at primes of either shifted argument. Keep those factors separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def ttOmitted (S : Set (Ideal (𝓞 F))) (X : ℝ) (w : P) : Prop :=
  w.maximalIdeal.asIdeal ∉ S ∧ w ∉ (univ : Finset (Places S X)).image goodPlace

def ttOmittedShift (S : Set (Ideal (𝓞 F))) (X : ℝ) (A : P → ℤ) (w : P) : ℂ :=
  if ttOmitted S X w then ((A w+1).toNat : ℂ) else 1

variable (S : Set (Ideal (𝓞 F))) (X : ℝ)

theorem tt_omitted_degree (I : Ideal (𝓞 F)) (hi : I ≠ 0)
    (hx : (Ideal.absNorm I : ℝ) ≤ X) (w : P) (hw : ttOmitted S X w) :
    localExponent I w = 0 := by
  by_contra h
  have hd := (Associates.count_ne_zero_iff_dvd hi w.maximalIdeal.irreducible).mp h
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hle := Nat.le_of_dvd hn (map_dvd Ideal.absNorm hd)
  let j : Places S X := ⟨w.maximalIdeal.asIdeal,w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime,
    hw.1,(show (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ≤ (Ideal.absNorm I:ℝ)
      by exact_mod_cast hle).trans hx⟩
  exact hw.2 (mem_image.mpr ⟨j,mem_univ _,FinitePlace.mk_maximalIdeal w⟩)

theorem tt_omitted_finite (x : F) (hx : x ≠ 0) (A : P → ℤ)
    (ha : ∀ w : P, ttOmitted S X w →
      Valued.v (FinitePlace.embedding w.maximalIdeal x) = ttVal (A w)) :
    (Function.mulSupport (ttOmittedShift S X A)).Finite := by
  apply (FinitePlace.mulSupport_finite hx).subset
  intro w hw
  by_contra hn
  apply hw
  by_cases h : ttOmitted S X w
  · have he : w x = 1 := not_not.mp hn
    have hz : Valued.v (FinitePlace.embedding w.maximalIdeal x) = ttVal 0 := by
      apply (tt_norm_val w _ 0).mp
      simp [FinitePlace.norm_embedding_eq,he]
    simp [ttOmittedShift,h,(ttVal_eq _ _).mp ((ha w h).symm.trans hz)]
  · simp [ttOmittedShift,h]

set_option maxHeartbeats 1000000 in
theorem tt_omitted_product (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (I : Ideal (𝓞 F)) (hi : I ≠ 0) (hx : (Ideal.absNorm I : ℝ) ≤ X)
    (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1) (A B : P → ℤ)
    (hu : ∀ w : P, ttOmitted S X w →
      Valued.v (FinitePlace.embedding w.maximalIdeal (t/(1-t) : F)) = ttVal (A w))
    (hw : ∀ w : P, ttOmitted S X w →
      Valued.v (FinitePlace.embedding w.maximalIdeal (1+t/(1-t) : F)) = ttVal (B w)) :
    (∏ᶠ w : P, if ttOmitted S X w then ttGoodIntegral w (ν w) t (localExponent I w) else 1) =
      (∏ᶠ w, ttOmittedShift S X A w) * (∏ᶠ w, ttOmittedShift S X B w) := by
  have hd := sub_ne_zero.mpr ht1.symm
  have hn : 1+t/(1-t) ≠ 0 := by
    rw [show 1+t/(1-t) = (1-t)⁻¹ by field_simp]
    exact inv_ne_zero hd
  rw [← finprod_mul_distrib (tt_omitted_finite S X _ (div_ne_zero ht hd) A hu)
    (tt_omitted_finite S X _ hn B hw)]
  apply finprod_congr
  intro w
  by_cases h : ttOmitted S X w
  · let e := FinitePlace.embedding w.maximalIdeal
    have he : e t ≠ 1 := fun h' => ht1 (e.injective (h'.trans (map_one e).symm))
    have hv := tt_spherical_mass w _ (mass w) _ he (A w) (B w)
      (by simpa only [e,map_div₀,map_sub,map_one] using hu w h)
      (by simpa only [e,map_add,map_div₀,map_sub,map_one] using hw w h) 0
    rw [if_pos h,tt_omitted_degree S X I hi hx w h,ttGoodIntegral,hv]
    simp [ttOmittedShift,h,shellWeight]
  · simp [h,ttOmittedShift]

end QuadraticTwists.Hilbert.Hecke
