import Manin.ProperAtlas
import Manin.MassControl

/-! Lemma 6.2. A split point in a good model of a curve contributes
exactly one residue point, without a Lang–Weil estimate. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MeasureTheory Set
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped NumberField ENNReal

universe u₉
theorem scalar_iso_card {O k : Type u₉} [CommRing O] [CommRing k]
    {U : Scheme.{u₉}} (p : U ⟶ Spec (.of O)) [IsIso p] (f : O →+* k) :
    Nat.card (ScalarPoint p f) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Spec.map (CommRingCat.ofHom f) ≫ inv p,by simp⟩,?_⟩
  intro y
  apply Subtype.ext
  apply (cancel_mono p).mp
  exact y.property.trans (by simp)

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X U D : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1100000 in
theorem split_point_estimate {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))}
    (u : U ⟶ X) [IsIso (u ≫ p)] (i : D ⟶ X)
    (h : ∀ a, ModelFiberChart v p u i μ 1 a)
    {R : ℝ} (hR : 0 ≤ R) (ht : 2 * R ≤ (Ideal.absNorm v.asIdeal : ℝ)) (hω : |μ.real univ - 1| ≤ R * (Ideal.absNorm v.asIdeal : ℝ)⁻¹) :
    |((μ univ)⁻¹ • μ).real (schemeContact (v.adicCompletion F) p u i) - (Ideal.absNorm v.asIdeal : ℝ)⁻¹| ≤
      (2 * R + 1) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
  have hq : 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from one_lt_absNorm v)
  obtain ⟨hf,hne⟩ := finite_mass_of_error hq hR ht hω
  haveI := mono_of_mono u p
  obtain ⟨_,_,_,he⟩ := proper_atlas_mass v p u i (le_refl 1) hne h
  have hN : Nat.card (StratumPoint p u) = 1 := scalar_iso_card _ _
  rw [he,hN,Nat.cast_one]
  have herror := split_contact_error (d := 1) (N := 1) (D := 0) hq le_rfl hR
    le_rfl ht hω (by simp)
  simpa only [zero_add,mul_one] using herror

end Manin
