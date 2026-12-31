import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Corollary 6.4, the compact quotient argument for a uniform volume bound. -/

namespace Manin

open MeasureTheory Set Filter

variable {G X ι : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (R : X → G → X) {V W : Set G}
    (h1 : ∀ x, R x 1 = x) (hmul : ∀ x g h, R (R x g) h = R x (g*h))
    (hopen : ∀ x, IsOpenMap (R x)) (hW : IsOpen W) (hw : (1:G) ∈ W)
    (hV : ∀ g ∈ W, ∀ h ∈ W, g⁻¹ * h ∈ V)

include h1 hmul hopen hW hw hV

/-- A fixed positive lower bound for open sets inside the right translates of V. -/
theorem nil_translate_open_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ∃ U : Set X, IsOpen U ∧ U ⊆ R x '' V ∧ δ ≤ μ.real U := by
  classical
  let U := fun x => R x '' W
  have hu : ∀ x, IsOpen (U x) := fun x => hopen x W hW
  have hx : ∀ x, x ∈ U x := fun x => ⟨1, hw, h1 x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hu
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have hp (x : X) : 0 < μ.real (U x) :=
    ENNReal.toReal_pos ((hu x).measure_pos μ ⟨x, hx x⟩).ne' (measure_ne_top _ _)
  have hδ : ∀ t : Finset X, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, δ ≤ μ.real (U x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a t _ ih =>
      obtain ⟨d, hd, ht⟩ := ih
      refine ⟨min (μ.real (U a)) d, lt_min (hp a) hd, fun x hx' => ?_⟩
      rcases Finset.mem_insert.mp hx' with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ht x hmem)
  obtain ⟨d, hd, ht⟩ := hδ s
  refine ⟨d, hd, fun x => ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨g, hg, rfl⟩ := hxa
  refine ⟨U a, hu a, ?_, ht a ha⟩
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨g⁻¹ * h, hV g hg h hh, by rw [hmul, mul_inv_cancel_left]⟩

/-- Uniform lower bound for the volume of every translated box. -/
theorem nil_translate_volume_lower :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ μ.real (R x '' V) := by
  obtain ⟨δ, hδ, h⟩ := nil_translate_open_lower μ R h1 hmul hopen hW hw hV
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨U, _, hU, hd⟩ := h x
  exact hd.trans (measureReal_mono hU)

/-- Uniform bound for sums compared on each translated box with integrable majorants. -/
theorem nil_box_uniform_bound [OpensMeasurableSpace X] {A B : ι → X → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i x, 0 ≤ A i x) (hB : ∀ i x, 0 ≤ B i x)
    (hi : ∀ i, Integrable (B i) μ) (hM : ∀ i, (∫ x, B i x ∂μ) ≤ M)
    (hdom : ∀ i x, ∀ y ∈ R x '' V, A i x ≤ C * B i y) :
    ∃ D : ℝ, ∀ i x, A i x ≤ D := by
  obtain ⟨δ, hδ, h⟩ := nil_translate_open_lower μ R h1 hmul hopen hW hw hV
  refine ⟨C * M / δ, fun i x => (le_div_iff₀ hδ).mpr ?_⟩
  obtain ⟨U, ho, hU, hd⟩ := h x
  calc
    _ ≤ A i x * μ.real U := mul_le_mul_of_nonneg_left hd (hA i x)
    _ = ∫ _ in U, A i x ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in U, C * B i y ∂μ := by
      refine integral_mono_ae (integrable_const _) ((hi i).const_mul C).integrableOn ?_
      exact (ae_restrict_mem ho.measurableSet).mono fun y hy => hdom i x y (hU hy)
    _ = C * ∫ y in U, B i y ∂μ := integral_const_mul _ _
    _ ≤ C * M := mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (hi i) (Eventually.of_forall (hB i))).trans (hM i)) hC

end Manin
