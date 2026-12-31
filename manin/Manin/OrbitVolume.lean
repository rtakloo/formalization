import Manin.OrbitEstimate
import Manin.ModelVolume

/-! Lemma 6.2. On a model with an affine open orbit, a projective
upper bound on its boundary controls the normalization. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MeasureTheory Set
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped NumberField ENNReal

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X G W : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1200000 in
theorem proper_orbit_volume {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))}
    (h : ∀ a, SmoothFiberChart v p μ d a)
    (g : G ⟶ X) [IsOpenImmersion g] (w : W ⟶ X) [IsClosedImmersion w]
    (hw : Set.range g.base = (Set.range w.base)ᶜ)
    (e : G ≅ Spec (.of (MvPolynomial (Fin d) (v.adicCompletionIntegers F))))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers F) (MvPolynomial (Fin d) (v.adicCompletionIntegers F)))) = g ≫ p)
    {A : ℝ} (hA : 0 ≤ A)
    (hW : (Nat.card (ScalarPoint (w ≫ p) (residue (v.adicCompletionIntegers F))) : ℝ) ≤
      A * (projectivePoints (Ideal.absNorm v.asIdeal : ℝ) d - (Ideal.absNorm v.asIdeal : ℝ) ^ d)) :
    IsFiniteMeasure μ ∧ μ univ ≠ 0 ∧ 1 ≤ μ.real univ ∧ |μ.real univ - 1| ≤ 2 * A * (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  letI := placeResidueFintype v
  haveI : Finite (ScalarPoint p (residue (v.adicCompletionIntegers F))) := finite_scalarPoint p (residue (v.adicCompletionIntegers F))
  have hk : (Nat.card (ResidueField (v.adicCompletionIntegers F)) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by rw [place_residue_card]
  have hq : 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from one_lt_absNorm v)
  have H := scalar_orbit_estimate p (residue (v.adicCompletionIntegers F)) g w hw e he hk hq hA hW
  obtain ⟨hf,hm⟩ := proper_model_volume v p hd h
  rw [← hm] at H
  refine ⟨hf,?_,H⟩
  intro hz
  have h₁ := H.1
  rw [measureReal_def,hz,ENNReal.toReal_zero] at h₁
  exact not_le.mpr zero_lt_one h₁

end Manin
