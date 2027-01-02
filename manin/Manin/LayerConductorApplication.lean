import Manin.LayerDifferentCompletion
import Manin.LayerPlaces

/-! §5, Lemma 5.1. The conductor of the trace character and the
arithmetic specialization of the local group criterion. -/

namespace Manin
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors
universe u
variable {K : Type u} [Field K] [NumberField K]

/-- The exact conductor statement for the positive finite character. -/
theorem layer_trace_conductor :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ x ∉ v.adicCompletionIntegers K,
      ∃ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) ≠ 1 :=
  cofinite_layer_conductor (fun v => layerTraceCharacter v) layerDifferent layer_htate layer_hdiff

/-- Integral arguments are annihilated at every place, including the exceptional ones. -/
theorem layer_integral_annihilated (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) (hx : x ∈ v.adicCompletionIntegers K) :
    ∀ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) = 1 := by
  apply (layer_annihilator v x).mpr
  intro d hd
  obtain ⟨hd',_⟩ := (layer_different_set v d).mp hd
  exact mul_mem hx hd'

/-- Separation at a given place means the local different contains one. -/
theorem layer_separation_iff_one (v : HeightOneSpectrum (𝓞 K)) :
    (∀ x ∉ v.adicCompletionIntegers K,
      ∃ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) ≠ 1) ↔
        (1 : v.adicCompletion K) ∈ layerDifferent v := by
  constructor
  · intro h x hx
    rw [one_mul]
    by_contra hn
    obtain ⟨t,ht,hne⟩ := h x hn
    apply hne
    rw [layer_character_kernel]
    exact hx t ht
  · intro h x hx
    by_contra! hn
    exact hx (by simpa only [one_mul] using layer_htate v x hn 1 h)

/-- A prime containing the global different cannot give a unit after extension. -/
theorem layer_no_unit (v : HeightOneSpectrum (𝓞 K))
    (h : differentIdeal ℤ (𝓞 K) ≤ v.asIdeal) :
    (1 : v.adicCompletion K) ∉ layerDifferent v := by
  let g := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  have hi : Ideal.map g (differentIdeal ℤ (𝓞 K)) ≤ IsLocalRing.maximalIdeal _ := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have hn : ‖(g a : v.adicCompletion K)‖ < 1 := (FinitePlace.norm_lt_one_iff_mem v a).mpr (h ha)
    intro hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    have hh : (g a : v.adicCompletion K) * b.val = 1 := congrArg Subtype.val hb
    have hle := (layer_v_norm v b.val).mp b.property
    have hl := (mul_le_of_le_one_right (norm_nonneg (g a : v.adicCompletion K)) hle).trans_lt hn
    rw [← norm_mul, hh, norm_one] at hl
    exact lt_irrefl _ hl
  intro h1
  obtain ⟨_,hm⟩ := (layer_different_set v 1).mp h1
  have hu : (1 : v.adicCompletionIntegers K) ∈ IsLocalRing.maximalIdeal _ := hi hm
  exact (IsLocalRing.maximalIdeal.isMaximal (v.adicCompletionIntegers K)).ne_top
    (Ideal.eq_top_iff_one _ |>.mpr hu)

/-- The exceptional primes are precisely the support of the global different. -/
theorem layer_separation_iff (v : HeightOneSpectrum (𝓞 K)) :
    (∀ x ∉ v.adicCompletionIntegers K,
      ∃ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) ≠ 1) ↔
        ¬ differentIdeal ℤ (𝓞 K) ≤ v.asIdeal := by
  rw [layer_separation_iff_one]
  refine ⟨fun h hd => layer_no_unit v hd h, fun h => ?_⟩
  obtain ⟨a,ha,hs⟩ := Set.not_subset.mp
    (show ¬ (differentIdeal ℤ (𝓞 K) : Set (𝓞 K)) ⊆ v.asIdeal from h)
  have hu := layer_invert v ⟨a,hs⟩
  have htop : layerDifferentIdeal v = ⊤ := by
    rw [← layer_different_completion]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu
  change (1 : v.adicCompletionIntegers K) ∈ layerDifferentIdeal v
  rw [htop]
  trivial

theorem layer_different_exceptional_finite :
    {v : HeightOneSpectrum (𝓞 K) | differentIdeal ℤ (𝓞 K) ≤ v.asIdeal}.Finite := by
  have h := layer_trace_conductor (K := K)
  simp only [layer_separation_iff, eventually_cofinite, not_not] at h
  exact h

/-- A single finite exceptional set works simultaneously for every argument. -/
theorem layer_annihilator_cofinite :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, ∀ x : v.adicCompletion K,
      (∀ t ∈ v.adicCompletionIntegers K, layerTraceCharacter v (t * x) = 1) ↔
        x ∈ v.adicCompletionIntegers K := by
  filter_upwards [layer_trace_conductor (K := K)] with v h x
  refine ⟨fun hx => ?_, layer_integral_annihilated v x⟩
  by_contra hn
  obtain ⟨t,ht,hne⟩ := h x hn
  exact hne (hx t ht)

end

section
open Filter IsDedekindDomain LieModule TensorProduct Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [LieRing L] [LieAlgebra K L]
    {N : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, Group (N v)]
    {lv : ∀ v, N v → v.adicCompletion K ⊗[K] L}
    {U : ∀ v, Set (N v)} {n : ℕ} {ξ : L} {ι : Type*} [Finite ι]

/-- Remaining inputs describe the group, its coordinates and the integral line. -/
theorem layer_trace_localLayer (hξ : ξ ∈ lowerCentralSeries K L L n)
    (hb : ∀ v : HeightOneSpectrum (𝓞 K), ∃ a : v.adicCompletion K, a + a = 1 ∧ LayerBCH (lv v) a n)
    (hi : ∀ v g, lv v g⁻¹ = -lv v g)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → N v)
    (hh : ∀ v t, lv v (h v t) = t • ((1 : v.adicCompletion K) ⊗ₜ[K] ξ))
    (P : ι → Polynomial K) (coord : ∀ v, N v → ι → v.adicCompletion K)
    (hpoly : ∀ᶠ v in cofinite, ∀ t i, coord v (h v t) i = aeval t (P i))
    (hU : ∀ᶠ v in cofinite, ∀ x, (∀ i, coord v x i ∈ v.adicCompletionIntegers K) → x ∈ U v) :
    ∀ᶠ v in cofinite, LocalLayer (fun v => layerTraceCharacter v) n lv
      (fun w => (w.adicCompletionIntegers K).toSubring.toAddSubgroup) U
      (fun w => {z | lv w z ∈ lowerCentralSeries (w.adicCompletion K)
        (w.adicCompletion K ⊗[K] L) (w.adicCompletion K ⊗[K] L) (n + 1)}) ξ v :=
  cofinite_localLayer hξ (fun v => layerTraceCharacter v) layerDifferent
    layer_htate layer_hdiff hb hi h hh P coord hpoly hU

end
end Manin
