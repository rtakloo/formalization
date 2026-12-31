import Manin.SmoothFiber
import Manin.AtlasFinite
import Manin.SchemeFiber
import Manin.FiniteStratum

/-! Lemma 6.2. The total raw mass comes from all residue points,
including those outside the adapted boundary charts. -/
namespace Manin
open AlgebraicGeometry CategoryTheory IsLocalRing IsDedekindDomain MeasureTheory Set
open scoped NumberField ENNReal
attribute [local instance] place_integer_compact

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {X : Scheme.{0}} (p : X ⟶ Spec (.of (v.adicCompletionIntegers F))) [IsProper p]
    [MeasurableSpace (v.adicCompletionIntegers F)] [BorelSpace (v.adicCompletionIntegers F)]
    [TopologicalSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [MeasurableSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [T2Space (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]
    [BorelSpace (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))]

set_option maxHeartbeats 1200000 in
theorem proper_model_volume {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (ScalarPoint p (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)))}
    (h : ∀ a, SmoothFiberChart v p μ d a) :
    IsFiniteMeasure μ ∧
    μ.real univ = (Nat.card (ScalarPoint p (residue (v.adicCompletionIntegers F))) : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ d := by
  letI := placeResidueFintype v
  haveI : Finite (ScalarPoint p (residue (v.adicCompletionIntegers F))) := finite_scalarPoint p (residue (v.adicCompletionIntegers F))
  letI := Fintype.ofFinite (ScalarPoint p (residue (v.adicCompletionIntegers F)))
  let V (a : ScalarPoint p (residue (v.adicCompletionIntegers F))) := genericFiber (v.adicCompletion F) p a.val
  have hdis : Pairwise fun a b => Disjoint (V a) (V b) :=
    fun _ _ hn => generic_fiber_disjoint (fun e => hn (Subtype.ext e))
  have hcov : (⋃ a, V a) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨properReduction (v.adicCompletion F) p (residue (v.adicCompletionIntegers F)) x,rfl⟩
  obtain ⟨π,_,hk⟩ := place_uniformizer v
  have he (x : (v.adicCompletionIntegers F)) : residue (v.adicCompletionIntegers F) x = 0 ↔ π ∣ x := by
    rw [← RingHom.mem_ker,hk,Ideal.mem_span_singleton]
  have hc := fun a => smooth_fiber_density v p (h a)
  have H := local_atlas_measure (μ := μ) residue_surjective he hd
    (fun a => (hc a).1) hdis hcov (fun a => by
      obtain ⟨E,ρ,_,H⟩ := (hc a).2
      exact ⟨E,ρ,H⟩)
  simp only [← Nat.card_eq_fintype_card,place_residue_card] at H
  constructor
  · constructor
    rw [H]
    exact ENNReal.ofReal_lt_top
  · rw [measureReal_def,H,ENNReal.toReal_ofReal (by positivity)]

end Manin
