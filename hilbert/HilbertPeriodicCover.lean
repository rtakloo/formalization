import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Algebra.Group.Basic

/-! §24. A volume-one fundamental domain for translations gives a
compact set meeting every orbit. The domain itself may be unbounded.
The measure calculation uses the fundamental-domain partition as
in Blichfeldt's argument, with almost-everywhere disjointness. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set
open scoped ENNReal Pointwise

variable {Γ G : Type} [AddGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [MeasurableSpace G] [AddAction Γ G] [MeasurableVAdd Γ G]
    {μ : Measure G} [VAddInvariantMeasure Γ G μ] {s : Set G}
    (hs : IsAddFundamentalDomain Γ s μ)

include hs in
theorem saturation_measure {t J : Set G} (ht : IsAddFundamentalDomain Γ t μ)
    (hJ : J ⊆ t) (hm : NullMeasurableSet J μ) :
    μ (⋃ γ : Γ, (γ +ᵥ J) ∩ s) = μ J := by
  have hsub (γ : Γ) : (γ +ᵥ J) ∩ s ⊆ γ +ᵥ t :=
    inter_subset_left.trans (vadd_set_mono hJ)
  rw [hs.measure_eq_tsum J]
  exact measure_iUnion₀ (fun i j hij => (ht.aedisjoint hij).mono (hsub i) (hsub j))
    (fun i => (hm.vadd i).inter hs.nullMeasurableSet)

theorem volume_one_iff :
    (μ.restrict s).real univ = 1 ↔ μ s = 1 := by
  rw [measureReal_def,ENNReal.toReal_eq_one_iff,Measure.restrict_apply MeasurableSet.univ,univ_inter]

variable [AddCommGroup G] [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    [BorelSpace G] [MeasurableAdd G] [μ.IsAddLeftInvariant] [μ.Regular]

include hs in
theorem periodic_cover (vol : (μ.restrict s).real univ = 1)
    (shift : ∀ (γ : Γ) (x y : G), γ +ᵥ (x+y) = (γ +ᵥ x)+y) :
    ∃ C : Set G, IsCompact C ∧ ∀ b : G, ∃ γ : Γ, γ +ᵥ b ∈ C := by
  letI : VAddCommClass G Γ G := ⟨fun b γ y => by
    change b + (γ +ᵥ y) = γ +ᵥ (b+y)
    rw [add_comm b y,shift,add_comm]⟩
  have hv := volume_one_iff.mp vol
  obtain ⟨t,ht,hm,he⟩ := hs.nullMeasurableSet.exists_measurable_subset_ae_eq
  have hvt := (measure_congr he).trans hv
  obtain ⟨J,hJ,hc,hbig⟩ := hm.exists_lt_isCompact_of_ne_top
    (hvt.trans_ne ENNReal.one_ne_top) (ENNReal.half_lt_self
      (hvt.trans_ne one_ne_zero) (hvt.trans_ne ENNReal.one_ne_top))
  rw [hvt] at hbig
  refine ⟨(fun z : G × G => z.1-z.2) '' (J ×ˢ J),
    (hc.prod hc).image (continuous_fst.sub continuous_snd),?_⟩
  intro b
  let B := ⋃ γ : Γ, (γ +ᵥ (b +ᵥ J)) ∩ s
  have hmB : μ B = μ J :=
    (saturation_measure hs (hs.vadd_of_comm b) (vadd_set_mono (hJ.trans ht))
      (hc.measurableSet.nullMeasurableSet.vadd b)).trans (measure_vadd μ b J)
  have hi : ¬ Disjoint B J := by
    intro h
    have hle := measure_mono (μ:=μ) (union_subset
      (show B ⊆ s from iUnion_subset fun _ => inter_subset_right) (hJ.trans ht))
    rw [measure_union h hc.measurableSet,hmB,hv] at hle
    exact (not_lt_of_ge hle) (by simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hbig hbig)
  obtain ⟨x,hx,hxJ⟩ := Set.not_disjoint_iff.mp hi
  obtain ⟨γ,⟨⟨_,⟨y,hy,rfl⟩,heq⟩,_⟩⟩ := mem_iUnion.mp hx
  refine ⟨γ,(x,y),⟨hxJ,hy⟩,?_⟩
  change γ +ᵥ (b+y) = x at heq
  rw [shift] at heq
  exact sub_eq_iff_eq_add.mpr heq.symm

end QuadraticTwists.Hilbert.Hecke
