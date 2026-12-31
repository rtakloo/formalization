import Manin.ProperAtlas
import Manin.ScalarEstimate
import Manin.MassControl

/-! Lemma 6.2. Apply the first-contact law to the open part of
one component. The estimates on the closure and the deleted locus
are the two point-count inputs. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MeasureTheory Set
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped NumberField ENNReal

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X Y D U Z : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1800000 in
theorem split_model_estimate {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))}
    (c : Y ⟶ X) [IsClosedImmersion c] (j : U ⟶ Y) [IsOpenImmersion j]
    (z : Z ⟶ Y) [IsClosedImmersion z] (hz : Set.range j.base = (Set.range z.base)ᶜ)
    [QuasiCompact ((j ≫ c) ≫ p)] (i : D ⟶ X)
    (h : ∀ a, ModelFiberChart v p (j ≫ c) i μ d a)
    {A B C R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ht : 2 * R ≤ (Ideal.absNorm v.asIdeal : ℝ)) (hω : |μ.real univ - 1| ≤ R * (Ideal.absNorm v.asIdeal : ℝ)⁻¹)
    (hY : |(Nat.card (ScalarPoint (c ≫ p) (residue (v.adicCompletionIntegers F))) : ℝ) - projectivePoints (Ideal.absNorm v.asIdeal : ℝ) (d - 1)| ≤
      B * (Ideal.absNorm v.asIdeal : ℝ) ^ (d - 1) * Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)⁻¹ + C * ((Ideal.absNorm v.asIdeal : ℝ) ^ (d - 1) / (Ideal.absNorm v.asIdeal : ℝ)))
    (hZ : (Nat.card (ScalarPoint (z ≫ c ≫ p) (residue (v.adicCompletionIntegers F))) : ℝ) ≤
      A * (projectivePoints (Ideal.absNorm v.asIdeal : ℝ) (d - 1) - (Ideal.absNorm v.asIdeal : ℝ) ^ (d - 1))) :
    |((μ univ)⁻¹ • μ).real (schemeContact (v.adicCompletion F) p (j ≫ c) i) - (Ideal.absNorm v.asIdeal : ℝ)⁻¹| ≤
      (2 * R + 1) * (B + 2 * C + 2 * A + 2 + 1) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
  letI := placeResidueFintype v
  haveI : Finite (ScalarPoint (c ≫ p) (residue (v.adicCompletionIntegers F))) :=
    finite_scalarPoint (c ≫ p) (residue (v.adicCompletionIntegers F))
  have hq : 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from one_lt_absNorm v)
  obtain ⟨hf,hne⟩ := finite_mass_of_error hq hR ht hω
  have hN := scalar_open_estimate (c ≫ p) (residue (v.adicCompletionIntegers F)) j z hz hq hA hC hY hZ
  obtain ⟨_,_,_,he⟩ := proper_atlas_mass v p (j ≫ c) i hd hne h
  rw [he]
  refine split_contact_error hq hd hR (by positivity) ht hω ?_
  unfold StratumPoint
  rw [Category.assoc]
  exact hN

end Manin
