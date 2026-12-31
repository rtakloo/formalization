import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real

/-! Lemma 6.2. Counting the normal fibers by additive translation.
The mass at level two is derived from the residue cardinality at level one. -/

namespace Manin

open MeasureTheory Set

variable {O k : Type*} [CommRing O] [MeasurableSpace O] [MeasurableAdd O]
    [CommRing k] [Fintype k] (σ : Measure O) [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]
    {r : O →+* k}

/-- All fibers have equal probability under the surjective reduction map. -/
theorem local_fiber_measureReal (hr : Function.Surjective r)
    (hm : ∀ a, MeasurableSet {x | r x = a}) (t : k) :
    σ.real {x | r x = t} = 1 / (Fintype.card k : ℝ) := by
  let D := fun a => {x | r x = a}
  have he (a : k) : σ.real (D a) = σ.real (D t) := by
    obtain ⟨u, hu⟩ := hr (t - a)
    have hd : (fun x => u + x) ⁻¹' D t = D a := by
      ext x
      simp only [D, mem_preimage, mem_setOf_eq, map_add, hu]
      exact ⟨fun h => add_left_cancel (h.trans (sub_add_cancel t a).symm),
        fun h => h ▸ sub_add_cancel t a⟩
    rw [← hd, measureReal_def, measureReal_def, measure_preimage_add]
  have hd : Pairwise fun a b => Disjoint (D a) (D b) :=
    fun _ _ hab => disjoint_left.mpr fun _ ha hb => hab (ha.symm.trans hb)
  have hu : (⋃ a, D a) = univ := by ext x; simp [D]
  have h := measureReal_iUnion_fintype (μ := σ) (f := D) hd hm
  rw [hu, measureReal_univ_eq_one, Finset.sum_congr rfl (fun a _ => he a), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mpr
    ((mul_comm _ _).trans h.symm)

theorem local_nonzero_measureReal (hr : Function.Surjective r)
    (hm : ∀ a, MeasurableSet {x | r x = a}) :
    σ.real {x | r x ≠ 0} = ((Fintype.card k : ℝ) - 1) / Fintype.card k := by
  change σ.real {x | r x = 0}ᶜ = _
  rw [measureReal_compl (hm 0), measureReal_univ_eq_one, local_fiber_measureReal σ hr hm,
    sub_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

variable [IsDomain O] {π : O}

/-- Multiplying any nonzero scale by the uniformizer cuts its ideal
into exactly one of q translates, where q is the residue cardinality. -/
theorem local_step_measureReal (hr : Function.Surjective r)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) {a : O} (ha : a ≠ 0)
    (hm : MeasurableSet {x | a * π ∣ x}) :
    σ.real {x | a * π ∣ x} = σ.real {x | a ∣ x} / Fintype.card k := by
  choose t ht using hr
  let B := {x | a * π ∣ x}
  let D := fun i => (fun x => -(a * t i) + x) ⁻¹' B
  have he (i : k) (z : O) : a * z ∈ D i ↔ r z = i := by
    change a * π ∣ -(a * t i) + a * z ↔ _
    rw [neg_add_eq_sub, ← mul_sub, mul_dvd_mul_iff_left ha, ← hker, map_sub, ht, sub_eq_zero]
  have hs (i : k) : D i ⊆ {x | a ∣ x} := by
    intro x hx
    have hd : a ∣ -(a * t i) + x := (dvd_mul_right a π).trans hx
    simpa only [add_neg_cancel_left] using dvd_add (dvd_mul_right a (t i)) hd
  have hd : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨z,rfl⟩ := hs i hi
    exact hij (((he i z).mp hi).symm.trans ((he j z).mp hj))
  have hu : (⋃ i, D i) = {x | a ∣ x} := by
    refine Subset.antisymm (iUnion_subset hs) ?_
    rintro x ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨r z, (he _ z).mpr rfl⟩
  have hmD (i : k) : MeasurableSet (D i) := hm.preimage (measurable_const_add _)
  have hmB (i : k) : σ.real (D i) = σ.real B := by
    unfold D
    rw [measureReal_def, measureReal_def,
      measure_preimage_add σ (-(a * t i)) B]
  have h := measureReal_iUnion_fintype (μ := σ) (f := D) hd hmD
  rw [hu, Finset.sum_congr rfl (fun i _ => hmB i), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mpr
    ((mul_comm _ _).trans h.symm)

theorem local_shell_measureReal (hr : Function.Surjective r)
    (hm : ∀ a, MeasurableSet {x | r x = a}) (hπ : π ≠ 0)
    (hker : ∀ x, r x = 0 ↔ π ∣ x) (hm2 : MeasurableSet {x | π ^ 2 ∣ x}) :
    σ.real {x | π ∣ x ∧ ¬ π ^ 2 ∣ x} =
      ((Fintype.card k : ℝ) - 1) / (Fintype.card k : ℝ) ^ 2 := by
  have hs : {x | π ^ 2 ∣ x} ⊆ {x | π ∣ x} := fun _ hx => (dvd_pow_self π two_ne_zero).trans hx
  have h1 : {x | π ∣ x} = {x | r x = 0} := Set.ext fun x => (hker x).symm
  have h2 := local_step_measureReal σ hr hker hπ (by rwa [← pow_two])
  rw [← pow_two, h1, local_fiber_measureReal σ hr hm] at h2
  change σ.real ({x | π ∣ x} \ {x | π ^ 2 ∣ x}) = _
  rw [measureReal_diff hs hm2, h2, h1, local_fiber_measureReal σ hr hm, pow_two, sub_div,
    ← div_div, ← div_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end Manin
