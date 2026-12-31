import Manin.PadicContact
import Manin.PadicDiskRaw
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Lemma 6.2. Compactness on the open orbit follows from full support
and the chart law, even if the original disk is punctured. -/
namespace Manin
open MeasureTheory Set

theorem padic_zero_fiber_compact (p : ℕ) [Fact p.Prime] : CompactSpace (PadicZeroFiber p) := by
  have he : {x : ℤ_[p] | PadicInt.toZMod x = 0} =
      Set.range (fun w : ℤ_[p] => p * w) := (padic_scale_range p).symm
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : ℤ_[p] | PadicInt.toZMod x = 0}
  rw [he]
  exact isCompact_range (continuous_const.mul continuous_id)

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {D Y : Type*} [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y]
    {μ : Measure D} [μ.IsOpenPosMeasure] {ν : Measure Y} {σ : Measure ℤ_[p]} [SFinite σ]
    {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]} {A : Set D} {S : Set ℤ_[p]}

theorem padic_contact_compact (h : PadicDisk μ A ν σ c L S)
    (ho : IsOpen (padicContact A L))
    (hc : ContinuousOn c (univ ×ˢ padicOrderOne p)) : IsCompact (padicContact A L) := by
  let K := c '' (univ ×ˢ padicOrderOne p)
  have hk : IsCompact K :=
    (isCompact_univ.prod (padic_order_one_clopen p).1.isCompact).image_of_continuousOn hc
  have he : K = padicContact A L := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      have hs := h.contains hq.2
      exact ⟨h.image q hs,by rw [h.left q hs]; exact hq.2⟩
    · intro x hx
      by_contra hne
      have hpos := (ho.inter hk.isClosed.isOpen_compl).measure_pos μ ⟨x,hx,hne⟩
      have hnull : μ.restrict (padicContact A L) Kᶜ = 0 := by
        have hm : (ν.prod (σ.restrict (padicOrderOne p))).map c =
            μ.restrict (padicContact A L) :=
          padic_disk_law_of_subset h.contains h.param h.coord h.cell h.image h.left h.law
        rw [← hm, Measure.map_apply h.param hk.isClosed.measurableSet.compl,Measure.prod_apply
          (h.param hk.isClosed.measurableSet.compl)]
        refine Eq.trans (lintegral_congr ?_) (lintegral_zero (μ := ν))
        intro y
        rw [Measure.restrict_apply (measurable_prodMk_left (h.param hk.isClosed.measurableSet.compl))]
        exact measure_mono_null
          (fun z hz => (hz.1 ⟨(y,z),⟨mem_univ _,hz.2⟩,rfl⟩).elim) (measure_empty (μ := σ))
      rw [Measure.restrict_apply hk.isClosed.measurableSet.compl,inter_comm] at hnull
      exact hpos.ne' hnull
  exact he ▸ hk

end Manin
