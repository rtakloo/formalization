import HilbertTTNarrowClasses
import HilbertTTExceptionalFamily

/-! §27, v1 lines 6124–6146. Fix all generators before taking dyadic
blocks. The fractional lattice depends on the selected representative
and the fixed exceptional data. Keep the original Hecke cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset MeasureTheory IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "R" => 𝓞 F
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "D" => (Ideal (𝓞 F))⁰
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1800000

theorem tt_dyadic_selection :
    ∃ (H : Finset (Ideal R)) (B : ℝ) (C : D → Ideal R) (α : D → F),
      1 ≤ B ∧ (∀ c ∈ H, c ≠ 0) ∧ ∀ I : D, C I ∈ H ∧
      spanSingleton R⁰ (α I) = (↑(C I * I.val) : J) ∧
      ∀ T : ℝ, 1 ≤ T → T ≤ (Ideal.absNorm I.val:ℝ) → (Ideal.absNorm I.val:ℝ) < 2*T →
      ∀ w : V, let Y := T ^ (1 / (Fintype.card V : ℝ))
               Y/B ≤ a₀ (α I) w ∧ a₀ (α I) w ≤ B*Y := by
  obtain ⟨H,B,C,α,hB,hH,h⟩ := tt_narrow_selection F
  let e := 1 / (Fintype.card V : ℝ)
  let M := 1 + ∑ c ∈ H, (Ideal.absNorm c:ℝ)
  have he : 0 ≤ e := by unfold e; positivity
  have hm : 1 ≤ M := by unfold M; exact le_add_of_nonneg_right (by positivity)
  have hk : 1 ≤ (2*M)^e := Real.one_le_rpow (by linarith) he
  have hb : B ≤ B*(2*M)^e := le_mul_of_one_le_right (by linarith) hk
  refine ⟨H,B*(2*M)^e,C,α,hB.trans hb,hH,?_⟩
  intro I
  obtain ⟨hi,hg,ha⟩ := h I
  refine ⟨hi,hg,?_⟩
  intro T ht hl hu w Y
  have hc : 1 ≤ (Ideal.absNorm (C I):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hH _ hi))
  have hcm : (Ideal.absNorm (C I):ℝ) ≤ M :=
    (single_le_sum (f := fun c => (Ideal.absNorm c:ℝ)) (fun c _ => by positivity) hi).trans
      (le_add_of_nonneg_left zero_le_one)
  have ht0 : 0 < T := by linarith
  have hlow : T ≤ (Ideal.absNorm (C I * I.val):ℝ) := by
    rw [map_mul,Nat.cast_mul]
    exact hl.trans (le_mul_of_one_le_left (by positivity) hc)
  have hhigh : (Ideal.absNorm (C I * I.val):ℝ) ≤ (2*M)*T := by
    rw [map_mul,Nat.cast_mul,mul_assoc,mul_left_comm]
    exact mul_le_mul hcm hu.le (by positivity) (by linarith)
  constructor
  · apply le_trans _ (ha w).2.1
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow ht0.le hlow he) (by linarith) hb
  · refine (ha w).2.2.trans ?_
    rw [mul_assoc,show Y = T^e from rfl,← Real.mul_rpow (by linarith : 0 ≤ 2*M) ht0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhigh he) (by linarith)

theorem tt_narrow_shift (f : LocalTests F) (E : Finset (HeightOneSpectrum R)) :
    ∃ (H : Finset (Ideal R)) (B : ℝ) (C : D → Ideal R) (α : D → F) (L : Ideal R),
      1 ≤ B ∧ L ≠ 0 ∧ (∀ c ∈ H, c ≠ 0) ∧ ∀ I : D, C I ∈ H ∧
      spanSingleton R⁰ (α I) = (↑(C I * I.val) : J) ∧
      ∀ (T X : ℝ), 1 ≤ T → T ≤ (Ideal.absNorm I.val:ℝ) → (Ideal.absNorm I.val:ℝ) < 2*T →
      (Ideal.absNorm I.val:ℝ) ≤ X →
      (∀ w : V, let Y := T ^ (1 / (Fintype.card V : ℝ))
                Y/B ≤ a₀ (α I) w ∧ a₀ (α I) w ≤ B*Y) ∧
      ∀ (S : Set (Ideal R)) (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      (∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I.val) →
      ∀ t : F, t ≠ 0 → t ≠ 1 →
      let u := t/(1-t)
      let z := -α I*u
      let y := α I*(1+u)
      (∀ x ∈ ({u,1+u} : Set F), ∀ q : Places S X, goodPlace q x ≤ normP q ^ heckeExponents I.val q) →
      (∀ v ∈ E, ttHits (FinitePlace.mk v) f t) →
      (∀ v : HeightOneSpectrum R, v ∉ E → (∀ q : Places S X, goodPrime q ≠ v) →
        ∀ x ∈ ({u,1+u} : Set F), FinitePlace.mk v x ≤ 1) →
      z ∈ groupOf ((C I:J)/(L:J)) ∧ y ∈ groupOf ((C I:J)/(L:J)) ∧
      z ∈ groupOf ((1:J)/(L:J)) ∧ y ∈ groupOf ((1:J)/(L:J)) ∧
      z ≠ 0 ∧ y ≠ 0 ∧ z+y = α I ∧ t = -z/y ∧
      (∏ j : Places S X, ttGoodIntegral (goodPlace j) (ν (goodPlace j)) t (heckeExponents I.val j)) *
        (∏ᶠ w : P, if ttOmitted S X w then ttGoodIntegral w (ν w) t (localExponent I.val w) else 1) =
        ttDivisorAway S (spanSingleton R⁰ z/(C I:J)) *
        ttDivisorAway S (spanSingleton R⁰ y/(C I:J)) *
        Complex.ofReal ((Ideal.absNorm I.val:ℝ)^(-(1:ℝ)/2)) := by
  obtain ⟨H,B,C,α,hB,hH,h⟩ := tt_dyadic_selection F
  obtain ⟨L,hL,hf⟩ := tt_exceptional_family f E
  refine ⟨H,B,C,α,L,hB,hL,hH,?_⟩
  intro I
  obtain ⟨hi,hg,ha⟩ := h I
  refine ⟨hi,hg,?_⟩
  intro T X ht hl hu hx
  refine ⟨ha T ht hl hu,?_⟩
  intro S ν _ mass cop t h0 h1 u z y hgood he ho
  have hc := hH (C I) hi
  have hn : α I ≠ 0 := by
    apply (spanSingleton_ne_zero_iff (S := R⁰)).mp
    rw [hg]
    exact coeIdeal_ne_zero.mpr (mul_ne_zero hc (nonZeroDivisors.coe_ne_zero I))
  have hm : α I ∈ ((C I * idealIndex (heckeExponents (S:=S) (K:=X) I.val) : Ideal R):J) := by
    rw [full_index (ht.trans hl) hx cop,← hg]
    exact mem_spanSingleton_self _ _
  obtain ⟨hz,hy,hz0,hy0,hs,hr⟩ := hf (C I) _ _ t hm hn h0 h1 hgood he ho
  have hsub : (C I:J)/(L:J) ≤ (1:J)/(L:J) := by
    have hne : (L:J) ≠ 0 := coeIdeal_ne_zero.mpr hL
    intro x hmem
    apply (FractionalIdeal.mem_div_iff_of_nonzero hne).mpr
    intro a ha
    exact coeIdeal_le_one ((FractionalIdeal.mem_div_iff_of_nonzero hne).mp hmem a ha)
  exact ⟨hz,hy,hsub hz,hsub hy,hz0,hy0,hs,hr,
    tt_divisor_product S X ν mass I.val (C I) hc (ht.trans hl) hx cop (α I) hg t h0 h1⟩

end QuadraticTwists.Hilbert.Hecke
