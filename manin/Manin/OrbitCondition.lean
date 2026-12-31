import Manin.OrbitContact
import Manin.TubeDensity

/-! Lemmas 6.2–6.3. Pushforward of the conditional group law to
the first-contact set of the proper model. There is no assumption
on the measure of the rest of the boundary. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set AlgebraicGeometry CategoryTheory

theorem map_cond_on_image {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    {ν : Measure G} {μ : Measure X} {j : G → X} {T : Set X}
    (hj : Measurable j) (ht : MeasurableSet T) (hs : T ⊆ Set.range j)
    (h : ν.map j = μ.restrict (Set.range j)) :
    (ProbabilityTheory.cond ν (j ⁻¹' T)).map j = ProbabilityTheory.cond μ T := by
  have he : (ν.restrict (j ⁻¹' T)).map j = μ.restrict T := by
    rw [← Measure.restrict_map hj ht,h,Measure.restrict_restrict_of_subset hs]
  have hm : ν (j ⁻¹' T) = μ T := by
    rw [← Measure.map_apply hj ht,h,Measure.restrict_apply ht,inter_eq_left.mpr hs]
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul,hm,he]

universe u₁₀
variable {O : Type u₁₀} [CommRing O] [IsDomain O] [ValuationRing O] [IsLocalRing O]
    (K : Type u₁₀) [Field K] [Algebra O K] [IsFractionRing O K]
    {X U D G W : Scheme.{u₁₀}} (p : X ⟶ Spec (.of O)) [IsProper p]
    (u : U ⟶ X) (i : D ⟶ X) [SurjectiveOnStalks i] [IsProper (i ≫ p)]
    (j : G ⟶ X) [IsOpenImmersion j] (w : W ⟶ X) [SurjectiveOnStalks w] [IsProper (w ≫ p)]
    [MeasurableSpace (ScalarPoint p (algebraMap O K))]
    [MeasurableSpace (ScalarPoint (j ≫ p) (algebraMap O K))]

theorem scheme_contact_cond
    (hcover : ∀ z : X, z ∈ Set.range j.base ∨ z ∈ Set.range i.base ∨ z ∈ Set.range w.base)
    (hdisj : Disjoint (Set.range u.base) (Set.range w.base))
    (hj : Measurable (scalarPointMap p j (algebraMap O K)))
    (ht : MeasurableSet (schemeContact K p u i))
    {μ : Measure (ScalarPoint p (algebraMap O K))}
    {ν : Measure (ScalarPoint (j ≫ p) (algebraMap O K))}
    (H : ScalarPoint (j ≫ p) (algebraMap O K) → ℝ)
    (hω : (ν.withDensity (fun g => ENNReal.ofReal (Real.exp (-H g)))).map
      (scalarPointMap p j (algebraMap O K)) =
        μ.restrict (Set.range (scalarPointMap p j (algebraMap O K))))
    {c : ℝ} (hc : ∀ g, scalarPointMap p j (algebraMap O K) g ∈ schemeContact K p u i → H g = c) :
    (ProbabilityTheory.cond ν (scalarPointMap p j (algebraMap O K) ⁻¹' schemeContact K p u i)).map
      (scalarPointMap p j (algebraMap O K)) = ProbabilityTheory.cond μ (schemeContact K p u i) := by
  have he := map_cond_on_image hj ht (scheme_contact_subset_range K p u i j w hcover hdisj) hω
  have hcond := cond_tube_inverse_height (μ := ν) (κ := id) (w := H) rfl (hj ht)
    (fun g hg x hx => (hc g hg).trans (hc x hx).symm)
  exact (congrArg (fun m => Measure.map (scalarPointMap p j (algebraMap O K)) m) hcond.symm).trans he

end Manin
