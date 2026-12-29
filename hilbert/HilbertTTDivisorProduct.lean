import HilbertTTPrincipalShift

/-! §27, v1 lines 6131–6142. Split the regular spherical product into
the two divisor factors away from S. A negative exponent away from S
annuls the corresponding product. The singular terms are separate. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset FractionalIdeal
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable (S : Set (Ideal (𝓞 F))) (X : ℝ)
set_option maxHeartbeats 1400000

def ttDivisorAway (D : J) : ℂ :=
  ∏ᶠ w : P, if w.maximalIdeal.asIdeal ∈ S then 1 else
    ((FractionalIdeal.count F w.maximalIdeal D + 1).toNat : ℂ)

theorem tt_divisor_split (I : Ideal (𝓞 F)) (hi : I ≠ 0)
    (hx : (Ideal.absNorm I : ℝ) ≤ X) (D : J) (A : P → ℤ)
    (ha : ∀ w : P, FractionalIdeal.count F w.maximalIdeal D = (localExponent I w : ℤ)+A w)
    (hf : (Function.mulSupport (ttOmittedShift S X A)).Finite) :
    ttDivisorAway S D =
      ttShiftFactor (heckeExponents (S:=S) (K:=X) I) (fun j => A (goodPlace j)) *
      ∏ᶠ w, ttOmittedShift S X A w := by
  let T := (univ : Finset (Places S X)).image goodPlace
  let f := fun w : P => if w ∈ T then
    (((localExponent I w : ℤ)+A w+1).toNat : ℂ) else 1
  have hs : Function.mulSupport f ⊆ (T : Set P) := by
    intro w h
    by_contra hn
    exact h (if_neg hn)
  have he : (∏ᶠ w, f w) =
      ttShiftFactor (heckeExponents (S:=S) (K:=X) I) (fun j => A (goodPlace j)) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hs,ttShiftFactor]
    unfold T
    rw [prod_image good_inj.injOn]
    exact prod_congr rfl fun j hj => if_pos (mem_image.mpr ⟨j,hj,rfl⟩)
  rw [← he,← finprod_mul_distrib (T.finite_toSet.subset hs) hf,ttDivisorAway]
  apply finprod_congr
  intro w
  by_cases h : w ∈ T
  · have hn : w.maximalIdeal.asIdeal ∉ S := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      rw [goodPlace,FinitePlace.maximalIdeal_mk]
      exact j.property.2.2.1
    have ho : ¬ ttOmitted S X w := fun hh => hh.2 h
    simp [f,h,ttOmittedShift,ho,hn,ha]
  · by_cases hn : w.maximalIdeal.asIdeal ∈ S
    · simp [f,h,hn,ttOmittedShift,ttOmitted]
    have ho : ttOmitted S X w := ⟨hn,h⟩
    simp [f,h,hn,ttOmittedShift,ho,ha,tt_omitted_degree S X I hi hx w ho]

theorem tt_divisor_product (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (I C : Ideal (𝓞 F)) (hc : C ≠ 0) (hl : 1 ≤ (Ideal.absNorm I : ℝ))
    (hx : (Ideal.absNorm I : ℝ) ≤ X)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (α : F) (hg : spanSingleton (𝓞 F)⁰ α = (↑(C*I) : J))
    (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    let u := t/(1-t)
    (∏ j : Places S X, ttGoodIntegral (goodPlace j) (ν (goodPlace j)) t (heckeExponents I j)) *
      (∏ᶠ w : P, if ttOmitted S X w then ttGoodIntegral w (ν w) t (localExponent I w) else 1) =
      ttDivisorAway S (spanSingleton (𝓞 F)⁰ (-α*u)/(C:J)) *
      ttDivisorAway S (spanSingleton (𝓞 F)⁰ (α*(1+u))/(C:J)) *
      Complex.ofReal ((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) := by
  intro u
  have hi : I ≠ 0 := by
    intro h
    norm_num [h] at hl
  have hd := sub_ne_zero.mpr ht1.symm
  have hu : u ≠ 0 := div_ne_zero ht hd
  have hw : 1+u ≠ 0 := by
    rw [show 1+u = (1-t)⁻¹ by unfold u; field_simp]
    exact inv_ne_zero hd
  let A := fun w : P => FractionalIdeal.count F w.maximalIdeal (spanSingleton (𝓞 F)⁰ u)
  let B := fun w : P => FractionalIdeal.count F w.maximalIdeal (spanSingleton (𝓞 F)⁰ (1+u))
  have hp (w : P) := tt_principal_shift w hc hi hg t ht ht1 (A w) (B w)
    (tt_principal_val w u hu) (tt_principal_val w (1+u) hw)
  rw [tt_divisor_split S X I hi hx _ A (fun w => (hp w).1)
        (tt_omitted_finite S X _ hu A (fun w _ => tt_principal_val w u hu)),
      tt_divisor_split S X I hi hx _ B (fun w => (hp w).2)
        (tt_omitted_finite S X _ hw B (fun w _ => tt_principal_val w (1+u) hw)),
      tt_good_ideal_product ν mass t ht1 I hl hx cop (fun j => A (goodPlace j))
        (fun j => B (goodPlace j)) (fun j => tt_principal_val _ u hu)
        (fun j => tt_principal_val _ (1+u) hw),
      tt_omitted_product S X ν mass I hi hx t ht ht1 A B
        (fun w _ => tt_principal_val w u hu) (fun w _ => tt_principal_val w (1+u) hw)]
  ring

end QuadraticTwists.Hilbert.Hecke
