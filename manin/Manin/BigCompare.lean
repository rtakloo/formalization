import Manin.BigDisintegrate
import Manin.RowContacts

/-! §10, local integrals. The loss in total variation upon passing to
an integral fiber is at most the weighted mass over the bad base.
The estimate uses the same complex measures as Lemma 3.3. -/
namespace Manin
open MeasureTheory Filter Asymptotics Set

section
variable {X G W : Type*} [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace W]
    {μ : Measure X} {ω : Measure G} [IsFiniteMeasure ω]
    {u : X → W} {v : G → W} {S : Set G}

theorem big_compare_finite (hu : Measurable u) (hv : Measurable v)
    (h : μ.map u = (ω.restrict S).map v) : IsFiniteMeasure μ := by
  have he := congrArg (fun m : Measure W => m univ) h
  change μ.map u univ = (ω.restrict S).map v univ at he
  rw [Measure.map_apply hu MeasurableSet.univ,Measure.map_apply hv MeasurableSet.univ,
    preimage_univ,preimage_univ,Measure.restrict_apply_univ] at he
  exact ⟨he.trans_lt (measure_lt_top _ _)⟩

theorem big_box_one [IsFiniteMeasure μ] (hu : Measurable u) {s : Set W} (hs : MeasurableSet s) :
    boxMeasure μ u (fun _ => 1) s = ((μ.map u).real s : ℂ) := by
  rw [boxMeasure,VectorMeasure.map_apply _ hu hs,withDensityᵥ_apply (integrable_const _) (hu hs),
    setIntegral_const,Complex.real_smul,mul_one,map_measureReal_apply hu hs]

theorem big_compare_set (hu : Measurable u) (hv : Measurable v) (hS : MeasurableSet S)
    (h : μ.map u = (ω.restrict S).map v) {s : Set W} (hs : MeasurableSet s) :
    ‖(boxMeasure μ u (fun _ => 1) - boxMeasure ω v (fun _ => 1)) s‖ =
      ω.real ((v ⁻¹' s) \ S) := by
  letI := big_compare_finite hu hv h
  have ht : ω.real ((v ⁻¹' s) ∩ S) + ω.real ((v ⁻¹' s) \ S) = ω.real (v ⁻¹' s) :=
    measureReal_inter_add_diff hS
  rw [VectorMeasure.sub_apply,big_box_one hu hs,big_box_one hv hs,h,
    map_measureReal_apply hv hs,map_measureReal_apply hv hs,measureReal_restrict_apply (hv hs),
    ← Complex.ofReal_sub,Complex.norm_real,← ht,sub_add_cancel_left,norm_neg,
    Real.norm_of_nonneg measureReal_nonneg]

theorem big_partition_compare (hu : Measurable u) (hv : Measurable v) (hS : MeasurableSet S)
    (h : μ.map u = (ω.restrict S).map v) :
    PartitionVariationLE (boxMeasure μ u (fun _ => 1) - boxMeasure ω v (fun _ => 1))
      (ω.real Sᶜ) := by
  intro n s hm hd
  let t := fun i => (v ⁻¹' s i) \ S
  have htm (i) : MeasurableSet (t i) := (hv (hm i)).diff hS
  have htd : Pairwise (fun i j => Disjoint (t i) (t j)) := by
    intro i j hij
    exact ((hd hij).preimage v).mono diff_subset diff_subset
  calc
    _ = ∑ i, ω.real (t i) :=
      Finset.sum_congr rfl fun i _ => big_compare_set hu hv hS h (hm i)
    _ = ω.real (⋃ i, t i) := (measureReal_iUnion_fintype (f := t) htd htm).symm
    _ ≤ ω.real Sᶜ := measureReal_mono (iUnion_subset fun i _ hx => hx.2)

end

theorem big_local_estimate {J : Type*} [Fintype J] [DecidableEq J]
    {X G : ℕ → Type} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (G i)]
    {μ : ∀ i, Measure (X i)} {ω : ∀ i, Measure (G i)} [∀ i, IsFiniteMeasure (ω i)]
    {u : ∀ i, X i → J → ℝ} {v : ∀ i, G i → J → ℝ} {S : ∀ i, Set (G i)}
    {q : ℕ → ℝ} {ε : ℝ} {r : J → PrimeRow}
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) (hS : ∀ i, MeasurableSet (S i))
    (h : ∀ i, (μ i).map (u i) = ((ω i).restrict (S i)).map (v i))
    (hb : (fun i => (ω i).real (S i)ᶜ) =O[atTop] (fun i => q i ^ (-(1 + ε))))
    (he : LocalEstimate q ε r ω v (fun _ _ => 1)) :
    LocalEstimate q ε r μ u (fun _ _ => 1) := by
  obtain ⟨δ,hδ,ho⟩ := he
  refine ⟨fun i => (ω i).real (S i)ᶜ + δ i,?_,hb.add ho⟩
  intro i n s hm hd
  have hc := big_partition_compare (hu i) (hv i) (hS i) (h i) n s hm hd
  have ht := hδ i n s hm hd
  simp only [VectorMeasure.sub_apply] at hc ht ⊢
  refine le_trans ?_ (add_le_add hc ht)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_sub_le_norm_sub_add_norm_sub _ _ _

end Manin
