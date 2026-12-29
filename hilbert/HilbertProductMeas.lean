import HilbertUpperProfile

/-! §25. Measurability of countable finite products and additive periods. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Filter
open scoped Classical ENNReal

theorem finite_places_countable (F : Type) [Field F] [NumberField F] [Countable F] :
    Countable (FinitePlace F) := by
  letI : Countable Fˣ := Function.Injective.countable (f:=fun x : Fˣ => (x:F)) Units.ext
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun x : Fˣ =>
    (FinitePlace.mulSupport_finite x.ne_zero).countable)).mono ?_
  intro w _
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  have hx' : (x:F) ≠ 0 := by simpa using hn
  refine Set.mem_iUnion.mpr ⟨Units.mk0 (x:F) hx',?_⟩
  change w (x:F) ≠ 1
  rw [← FinitePlace.norm_embedding_eq]
  exact fun h => (FinitePlace.norm_eq_one_iff_not_mem _ x).mp h hx

variable {α ι : Type} [MeasurableSpace α] [Countable ι]

theorem finprod_meas (f : ι → α → ℂ) (hm : ∀ i, Measurable (f i))
    (hs : ∀ x, (Function.mulSupport fun i => f i x).Finite) :
    Measurable fun x => ∏ᶠ i, f i x := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (fun s => s.measurable_prod (fun i _ => hm i))
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (hs x).toFinset] with s hs'
  exact finprod_eq_prod_of_mulSupport_subset _ (by
    intro i hi; exact hs' ((hs x).mem_toFinset.mpr hi))

theorem tsum_meas (f : ι → α → ℂ) (hm : ∀ i, Measurable (f i)) :
    Measurable fun x => ∑' i, f i x := by
  let S := {x | Summable fun i => f i x}
  let g := fun (s : Finset ι) x => ∑ i ∈ s, f i x
  have hg (s) : Measurable (g s) := Finset.measurable_sum s (fun i _ => hm i)
  have hs : MeasurableSet S := by
    have he : S = {x | (∑' i, ‖f i x‖ₑ) ≠ ∞} := by
      ext x
      change Summable (fun i => f i x) ↔ _
      rw [← summable_norm_iff]
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.symm
    rw [he]
    exact ((Measurable.ennreal_tsum (fun i => (hm i).enorm))
      (measurableSet_singleton ∞)).compl
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (fun s => (hg s).indicator hs)
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases hx : Summable fun i => f i x
  · simp only [Set.indicator_of_mem (show x ∈ S from hx)]
    exact hx.hasSum
  simp only [Set.indicator_of_not_mem (show x ∉ S from hx),tsum_eq_zero_of_not_summable hx]
  exact tendsto_const_nhds

end QuadraticTwists.Hilbert.Hecke
