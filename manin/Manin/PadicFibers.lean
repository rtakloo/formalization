import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Real

/-! Lemma 6.3. Uniform distribution of the normal residue with respect
to additive Haar measure restricted to the p-adic units. -/

namespace Manin
open MeasureTheory Set

variable {p : ℕ} [Fact p.Prime]

theorem padic_fiber_open (b : ZMod p) :
    IsOpen {x : ℤ_[p] | PadicInt.toZMod x = b} := by
  refine Metric.isOpen_iff.mpr fun x hx => ⟨1, zero_lt_one, fun y hy => ?_⟩
  have h : PadicInt.toZMod (y - x) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
      PadicInt.mem_nonunits, ← dist_eq_norm]
    exact Metric.mem_ball.mp hy
  rw [map_sub, sub_eq_zero] at h
  exact h.trans hx

variable [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]]

theorem padic_fiber_measurable (b : ZMod p) :
    MeasurableSet {x : ℤ_[p] | PadicInt.toZMod x = b} :=
  (padic_fiber_open b).measurableSet

theorem padic_units_measurable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [OpensMeasurableSpace ℤ_[p]] :
    MeasurableSet {x : ℤ_[p] | PadicInt.toZMod x ≠ 0} :=
  (padic_fiber_measurable (0 : ZMod p)).compl

variable [MeasurableAdd ℤ_[p]] (μ : Measure ℤ_[p]) [μ.IsAddLeftInvariant]

omit [OpensMeasurableSpace ℤ_[p]] in
theorem padic_fiber_measure_eq (a b : ZMod p) :
    μ {x | PadicInt.toZMod x = a} = μ {x | PadicInt.toZMod x = b} := by
  let t := ((b - a).val : ℤ_[p])
  have ht : PadicInt.toZMod t = b - a := by unfold t; rw [map_natCast,
    ZMod.natCast_zmod_val]
  have he : (fun x => t + x) ⁻¹' {x | PadicInt.toZMod x = b} =
      {x | PadicInt.toZMod x = a} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, map_add, ht]
    exact ⟨fun h => add_left_cancel (h.trans (sub_add_cancel b a).symm),
      fun h => h ▸ sub_add_cancel b a⟩
  exact he ▸ measure_preimage_add μ t {x | PadicInt.toZMod x = b}

theorem padic_fiber_measureReal {ι : Type*} [Fintype ι] (r : ι → ZMod p)
    (hr : Function.Injective r) (b : ι) :
    μ.real {x | PadicInt.toZMod x = r b} =
      μ.real (⋃ i, {x | PadicInt.toZMod x = r i}) / Fintype.card ι := by
  let D := fun i => {x : ℤ_[p] | PadicInt.toZMod x = r i}
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hr (hi.symm.trans hj))
  have he : μ (⋃ i, D i) = Fintype.card ι * μ (D b) := by
    rw [measure_iUnion hd (fun i => padic_fiber_measurable (r i)), tsum_fintype,
      Finset.sum_congr rfl (fun i _ => padic_fiber_measure_eq μ (r i) (r b)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  haveI : Nonempty ι := ⟨b⟩
  change μ.real (D b) = μ.real (⋃ i, D i) / _
  rw [measureReal_def, measureReal_def, he, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem padic_unit_fiber_measureReal (b : (ZMod p)ˣ) :
    μ.real {x | PadicInt.toZMod x = (b : ZMod p)} =
      μ.real {x | PadicInt.toZMod x ≠ 0} / Fintype.card (ZMod p)ˣ := by
  have hu : {x : ℤ_[p] | PadicInt.toZMod x ≠ 0} =
      ⋃ b : (ZMod p)ˣ, {x | PadicInt.toZMod x = (b : ZMod p)} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun h => ⟨Units.mk0 _ h, rfl⟩, fun ⟨u, hu⟩ => hu.symm ▸ u.ne_zero⟩
  rw [hu]
  exact padic_fiber_measureReal μ Units.val (fun _ _ h => Units.ext h) b

theorem padic_full_fiber_measureReal (b : ZMod p) :
    μ.real {x | PadicInt.toZMod x = b} = μ.real univ / p := by
  have hu : (⋃ b : ZMod p, {x : ℤ_[p] | PadicInt.toZMod x = b}) = univ := by
    ext x
    simp
  simpa only [id_eq, hu, ZMod.card] using padic_fiber_measureReal μ id Function.injective_id b

end Manin
