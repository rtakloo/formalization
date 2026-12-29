import HilbertLevelAverage

/-! §23. Positive volume for every compact open level and a contraction
bound independent of the level, representation and Haar scaling. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (D : TestDual) (L : Subgroup D.G) (hc : IsCompact (L : Set D.G))
  (ho : IsOpen (L : Set D.G))

include hc ho in
theorem level_volume [D.μ.IsOpenPosMeasure] : 0 < D.μ.real L := by
  exact ENNReal.toReal_pos (ho.measure_pos D.μ ⟨1,L.one_mem⟩).ne' hc.measure_lt_top.ne

include ho in
theorem level_contraction [D.μ.IsOpenPosMeasure] (σ : D.Ω) (v : D.X σ) :
    ‖levelAverage D L hc σ v‖ ≤ ‖v‖ := by
  let a := levelAverage D L hc σ v
  have e := level_pair D L hc (level_volume D L hc ho) σ a v (level_mem D L hc σ v)
  have b := norm_inner_le_norm (𝕜:=ℂ) a v
  change inner (𝕜:=ℂ) a a = _ at e
  rw [← e,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at b
  by_cases h : a = 0
  · change ‖a‖ ≤ _
    simp [h]
  exact le_of_mul_le_mul_left b (norm_pos_iff.mpr h)

theorem common_test_bound {T : FamilyOp D} (ht : T ∈ testSpace D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ v, ‖T σ v‖ ≤ C * ‖v‖ := by
  obtain ⟨f,hf,he⟩ := ht
  have hi : Integrable f D.μ := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  refine ⟨∫ g, ‖f g‖ ∂D.μ,integral_nonneg (fun _ => norm_nonneg _),fun σ v => ?_⟩
  rw [he,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.norm.mul_const _) (Filter.Eventually.of_forall fun g => by
    simp [norm_smul,D.norm])

end QuadraticTwists.Hilbert.Hecke
