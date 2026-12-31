import Manin.LocalAtlasMass

/-! Lemma 6.2. A full residue fiber contributes one inverse power
of the residue cardinality per coordinate to the raw local volume. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {O k X J : Type*} [CommRing O] [MeasurableSpace O] [Field k] [Fintype k]
    {r : O →+* k} {π : O} {d : ℕ}

theorem local_disk_volume [MeasurableAdd O] (σ : Measure O) [σ.IsAddLeftInvariant]
    [IsProbabilityMeasure σ] (hr : Function.Surjective r)
    (hm : ∀ a, MeasurableSet {x | r x = a}) (hd : 1 ≤ d) :
    (localDiskProduct σ d).real (localDiskDomain r d) = 1 / (Fintype.card k : ℝ) ^ d := by
  rw [measureReal_def, localDiskProduct, localDiskDomain, Measure.prod_prod,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow]
  change (σ.real {x | r x = 0}) ^ (d - 1) * σ.real {x | r x = 0} = _
  rw [← pow_succ, Nat.sub_add_cancel hd, local_fiber_measureReal σ hr hm, div_pow, one_pow]

variable [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [BorelSpace O]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem local_atlas_fiber_volume (hr : Function.Surjective r)
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d) {V : Set X}
    (E : ↥(localDiskDomain r d) ≃ₜ ↥V)
    {ρ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict V) :
    μ.real V = 1 / (Fintype.card k : ℝ) ^ d := by
  haveI := local_integer_haar (O := O)
  haveI := local_integer_probability (O := O)
  have hm (a : k) : MeasurableSet {x | r x = a} := (local_fiber_isClopen hr hk a).2.measurableSet
  have hU : MeasurableSet (localDiskDomain r d) :=
    (MeasurableSet.univ_pi fun _ => hm 0).prod (hm 0)
  have hc : Measurable (fun q => (E q : X)) :=
    (continuous_subtype_val.comp E.continuous).measurable
  have he : ρ = 1 := funext hρ
  rw [he, withDensity_one] at hlaw
  rw [← measureReal_restrict_apply_univ, ← hlaw, measureReal_def, Measure.map_apply hc .univ,
    preimage_univ, comap_subtype_coe_apply hU, image_univ, Subtype.range_coe]
  exact local_disk_volume (localIntegerHaar O) hr hm hd

theorem local_atlas_volume [Fintype J] [IsFiniteMeasure μ] {V : J → Set X}
    (hr : Function.Surjective r) (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d)
    (hv : ∀ i, IsClopen (V i)) (hdis : Pairwise fun i j => Disjoint (V i) (V j))
    (hcov : (⋃ i, V i) = univ)
    (h : ∀ i, ∃ (E : ↥(localDiskDomain r d) ≃ₜ ↥(V i)) (ρ : ↥(localDiskDomain r d) → ℝ≥0∞),
      (∀ q, ρ q = 1) ∧
      (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict (V i)) :
    μ.real univ = (Fintype.card J : ℝ) / (Fintype.card k : ℝ) ^ d := by
  have hf (i : J) : μ.real (V i) = 1 / (Fintype.card k : ℝ) ^ d := by
    obtain ⟨E,ρ,hρ,hlaw⟩ := h i
    exact local_atlas_fiber_volume hr hk hd E hρ hlaw
  rw [← hcov, measureReal_iUnion_fintype (f := V) hdis (fun i => (hv i).2.measurableSet),
    Finset.sum_congr rfl (fun i _ => hf i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_div_assoc, mul_one]

end Manin
