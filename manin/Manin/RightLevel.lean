import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma

/-! §4. Compact subgroup averaging produces normalized smoothing functions
of arbitrarily small support. Which subgroups give finite right level and
the existence of sufficiently small such subgroups are explicit inputs. -/

namespace Manin

open MeasureTheory Set Topology TopologicalSpace

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]

/-- Average on the right by a compact subgroup. A left Haar measure on
the subgroup gives right invariance of the resulting function on K. -/
noncomputable def rightAverage (H : Subgroup K) (μ : Measure H) (f : K → ℝ) (x : K) : ℝ :=
  ∫ h : H, f (x * (h : K)) ∂μ

theorem rightAverage_properties (H : Subgroup K) [CompactSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] {f : K → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hp : 0 < f 1) :
    Continuous (rightAverage H μ f) ∧ (∀ x, 0 ≤ rightAverage H μ f x) ∧
    0 < rightAverage H μ f 1 ∧
    ∀ x, ∀ u ∈ H, rightAverage H μ f (x * u) = rightAverage H μ f x := by
  letI : BorelSpace H := Subtype.borelSpace (H : Set K)
  refine ⟨?_, fun x => integral_nonneg fun _ => hn _, ?_, ?_⟩
  · rw [continuous_iff_continuousOn_univ]
    unfold rightAverage
    apply continuousOn_integral_of_compact_support (isCompact_univ (X := H))
    · exact (hf.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))).continuousOn
    · exact fun _ h _ ho => (ho (mem_univ h)).elim
  · have hc : Continuous (fun h : H => f ((1 : K) * (h : K))) :=
      hf.comp (continuous_const.mul continuous_subtype_val)
    exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun h => hn _) (x := (1 : H)) (by simpa using hp.ne')
  · intro x u hu
    simpa only [rightAverage, Subgroup.coe_mul, mul_assoc] using
      integral_mul_left_eq_self (μ := μ) (fun h : H => f (x * (h : K))) (⟨u, hu⟩ : H)

variable [T2Space K] [LocallyCompactSpace K]

/-- Normalize after averaging. Positivity on open sets is enough for the
ambient measure, which need not be right invariant. -/
theorem exists_rightLevel_bump (dg : Measure K) [dg.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts dg] {Level : Subgroup K → Prop}
    (hLevel : ∀ W ∈ 𝓝 (1 : K), ∃ H : Subgroup K, Level H ∧ IsCompact (H : Set K) ∧
      (H : Set K) ⊆ W) {U : Set K} (hU : U ∈ 𝓝 (1 : K)) :
    ∃ f : K → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      (∫ x, f x ∂dg) = 1 ∧ tsupport f ⊆ U ∧ 0 < f 1 ∧
      ∃ H : Subgroup K, Level H ∧ IsCompact (H : Set K) ∧
        ∀ x, ∀ u ∈ H, f (x * u) = f x := by
  obtain ⟨C, hCn, hCU, hC⟩ := LocallyCompactSpace.local_compact_nhds (1 : K) U hU
  have hp : {p : K × K | p.1 / p.2 ∈ C} ∈ 𝓝 ((1 : K), (1 : K)) :=
    continuous_div'.continuousAt.preimage_mem_nhds (by simpa using hCn)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨H, hL, hH, hs⟩ := hLevel W hW
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  letI : BorelSpace H := Subtype.borelSpace (H : Set K)
  let μ : Measure H := Measure.haarMeasure (⊤ : PositiveCompacts H)
  obtain ⟨f, hf1, hf0, _, hfn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : K))) (isOpen_interior (s := V)).isClosed_compl
    (disjoint_compl_right_iff_subset.mpr
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hV)))
  have h1 : f 1 = 1 := hf1 (mem_singleton _)
  obtain ⟨hc, hn, hpos, hi⟩ := rightAverage_properties H μ f.continuous
    (fun x => (hfn x).1) (by rw [h1]; exact one_pos)
  let F := rightAverage H μ f
  have hz (x : K) (hx : x ∉ C) : F x = 0 := by
    have hzero (h : H) : f (x * (h : K)) = 0 := by
      apply hf0
      intro hm
      apply hx
      have hd : x * (h : K) / (h : K) ∈ C :=
        hVW (a := (x * (h : K), (h : K))) ⟨interior_subset hm, hs h.property⟩
      rwa [mul_div_cancel_right] at hd
    simp [F, rightAverage, hzero]
  have hk : HasCompactSupport F := HasCompactSupport.intro' hC hC.isClosed hz
  have ht : 0 < ∫ x, F x ∂dg :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hk hn hpos.ne'
  refine ⟨fun x => F x / (∫ y, F y ∂dg), hc.div_const _, ?_,
    fun x => div_nonneg (hn x) ht.le, ?_, ?_, div_pos hpos ht, H, hL, hH, ?_⟩
  · exact hk.comp_left (g := fun r => r / (∫ y, F y ∂dg)) (zero_div _)
  · rw [integral_div, div_self ht.ne']
  · apply Subset.trans _ hCU
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra h
    exact hx (by simp [hz x h])
  · intro x u hu
    exact congrArg (fun z => z / (∫ y, F y ∂dg)) (hi x u hu)

end Manin
