import Manin.AtlasVolume

/-! Lemma 6.2. The positive real mass of each full chart excludes
infinite mass. Summing the extended measures covers the empty atlas too. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {O k X J : Type*} [CommRing O] [MeasurableSpace O] [Field k] [Fintype k]
    {r : O →+* k} {π : O} {d : ℕ}

variable [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [SecondCountableTopology O] [BorelSpace O]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem local_atlas_fiber_measure (hr : Function.Surjective r)
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d) {V : Set X}
    (E : ↥(localDiskDomain r d) ≃ₜ ↥V)
    {ρ : ↥(localDiskDomain r d) → ℝ≥0∞} (hρ : ∀ q, ρ q = 1)
    (hlaw : (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict V) :
    μ V = ENNReal.ofReal (1 / (Fintype.card k : ℝ) ^ d) := by
  have h := local_atlas_fiber_volume hr hk hd E hρ hlaw
  have hp : 0 < (μ V).toReal := by
    rw [← measureReal_def, h]
    exact one_div_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hf : μ V ≠ ∞ := (ENNReal.toReal_pos_iff.mp hp).2.ne
  rw [← h, measureReal_def, ENNReal.ofReal_toReal hf]

theorem local_atlas_measure [Fintype J] {V : J → Set X}
    (hr : Function.Surjective r) (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d)
    (hv : ∀ i, IsClopen (V i)) (hdis : Pairwise fun i j => Disjoint (V i) (V j))
    (hcov : (⋃ i, V i) = univ)
    (h : ∀ i, ∃ (E : ↥(localDiskDomain r d) ≃ₜ ↥(V i)) (ρ : ↥(localDiskDomain r d) → ℝ≥0∞),
      (∀ q, ρ q = 1) ∧
      (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict (V i)) :
    μ univ = ENNReal.ofReal ((Fintype.card J : ℝ) / (Fintype.card k : ℝ) ^ d) := by
  have hf (i : J) : μ (V i) = ENNReal.ofReal (1 / (Fintype.card k : ℝ) ^ d) := by
    obtain ⟨E,ρ,hρ,hlaw⟩ := h i
    exact local_atlas_fiber_measure hr hk hd E hρ hlaw
  rw [← hcov, measure_iUnion hdis (fun i => (hv i).2.measurableSet), tsum_fintype,
    Finset.sum_congr rfl (fun i _ => hf i), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← mul_div_assoc, mul_one]

theorem local_atlas_finite [Fintype J] {V : J → Set X}
    (hr : Function.Surjective r) (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d)
    (hv : ∀ i, IsClopen (V i)) (hdis : Pairwise fun i j => Disjoint (V i) (V j))
    (hcov : (⋃ i, V i) = univ)
    (h : ∀ i, ∃ (E : ↥(localDiskDomain r d) ≃ₜ ↥(V i)) (ρ : ↥(localDiskDomain r d) → ℝ≥0∞),
      (∀ q, ρ q = 1) ∧
      (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict (V i)) :
    IsFiniteMeasure μ := by
  constructor
  rw [local_atlas_measure hr hk hd hv hdis hcov h]
  exact ENNReal.ofReal_lt_top

end Manin
