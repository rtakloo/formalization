import Manin.BoxTail

/-! Lemma 4.2, p. 29. Use the tail at depth one in an enlarged window.
The strict gap ensures that even points of height exactly B are included. -/

namespace Manin

open Filter

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [TopologicalSpace A] [TopologicalSpace V] [SMul ℝ V]
    {D : CountingData P A V}

/-- The bound holds for every B ≥ 2, even if the tail estimate starts later. -/
theorem count_upper_of_tailBound (ht : TailBound D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B : ℝ, 2 ≤ B → ((D.window B).card : ℝ) ≤ M * scale D.b B := by
  classical
  obtain ⟨C, hC⟩ := ht (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC 1 Nat.one_pos)
  let L := max (Real.exp 2) N
  have hL : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)).trans (le_max_left _ _)
  have hL0 := zero_lt_one.trans_le hL
  have hlogL : 2 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 2) (show Real.exp 2 ≤ L from le_max_left _ _)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let U := Real.log L / Real.log 2 + 1
  have hu : 0 ≤ U := add_nonneg (div_nonneg (by linarith) h₂.le) zero_le_one
  refine ⟨|C| * Real.exp (-1) * L * U ^ (D.b - 1), by positivity, ?_⟩
  intro B hB
  have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) hB
  have hB0 := zero_lt_one.trans hB1
  have hBL : B ≤ L * B := le_mul_of_one_le_left hB0.le hL
  have hscale := scale_pos D.b (hB1.trans_le hBL)
  have htail := hN (L * B) ((le_max_right _ _).trans (le_mul_of_one_le_right hL0.le hB1.le))
  have hs : slab D 1 (L * B) ⊆ D.window (L * B) := Finset.filter_subset _ _
  have hi : D.window B ⊆ D.window (L * B) \ slab D 1 (L * B) := by
    intro x hx
    have hxb := (D.mem_window B x).mp hx
    refine Finset.mem_sdiff.mpr ⟨(D.mem_window _ _).mpr (hxb.trans hBL), ?_⟩
    intro hm
    have hz := (Finset.mem_filter.mp hm).2
    rw [Real.log_mul hL0.ne' hB0.ne', Nat.cast_one] at hz
    linarith [Real.log_le_log (D.height_pos x) hxb]
  unfold testSum at htail
  rw [← sub_div, ← Finset.sum_sdiff_eq_sub hs] at htail
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, norm_div, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale, Nat.cast_one] at htail
  have hlog : Real.log (L * B) ≤ U * Real.log B := by
    unfold U
    rw [Real.log_mul hL0.ne' hB0.ne', add_mul, one_mul]
    refine add_le_add ?_ le_rfl
    exact (div_mul_cancel₀ (Real.log L) h₂.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hB)
        (div_nonneg (by linarith) h₂.le))
  calc
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hi)
    _ ≤ C * Real.exp (-1) * scale D.b (L * B) := (div_le_iff₀ hscale).mp htail
    _ ≤ |C| * Real.exp (-1) * scale D.b (L * B) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) hscale.le
    _ ≤ |C| * Real.exp (-1) * (L * B * (U * Real.log B) ^ (D.b - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_pos (hB1.trans_le hBL)).le hlog _) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow]; unfold scale; ring

theorem count_upper_of_boxes [CompactSpace A] {box : V → Set V}
    (hm : BoxMass D box) (hc : SlabCover D box) (hw : WindowSupport D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ B : ℝ, 2 ≤ B → ((D.window B).card : ℝ) ≤ M * scale D.b B :=
  count_upper_of_tailBound (tailBound_of_boxes hm hc hw)

end Manin
