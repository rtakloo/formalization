import Manin.BigProductDensity
import Manin.HomLocalMetricJacobian
import Manin.HomQuadricOrbitHeightInstance
import Manin.PlaceHaar
import Manin.PlaceNorm
import Manin.PrimeListing
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ProductMeasure

/-! The law of the metric measure on a restricted product, and for T\SL₂ over a number field.

`HomRhdMetric` is the transformation law of ν under right translation, used in the derivation of
(13.5). `HomLocalMetricJacobian` proves it at one place. Here:

* `hom_rmj_pi`: the law for a finite product of places, with the sum of the exponents;
* `hom_rmj_exists`, `hom_rmj_unique`: the restricted product of finite measures ν_v with
  ν_v(S_v) = 1 at almost all places;
* `hom_rmj_restricted`: the law on the restricted product, from the local laws and conditions on
  integral points at almost all places;
* `hom_rmj_quadric_metric`: the local law for the quadric T\SL₂ of `HomOrbitHeightCompatibility`,
  with the metric of 𝒪(2, 2) on ℙ¹ × ℙ¹;
* `hom_rmj_number_field`: the law on U(𝔸) over a number field, for the orbit map and the heights of
  `HomQuadricOrbitHeightInstance`. Neither the local laws nor the global law are hypotheses;
* `hom_rmj_weights`, `hom_rmj_two_places`: the law fails if a local density is counted twice, is
  omitted, or has the wrong sign.

The measures are normalized by ν_v(U(𝒪_v)) = 1 at almost all places. The convergence factors, the
constant in (13.5) (`HomRhdNormalized`) and Proposition 13.1 are not treated. -/

namespace Manin

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Finite products -/

section Finite

variable {I : Type*} [Fintype I] {G Y : I → Type*} [∀ v, Group (G v)]
  [∀ v, MeasurableSpace (Y v)]

/-- The image of a finite product of finite measures under a product map. If the image of μ_v under
t_v has the density exp(j_v), then the image of ∏ μ_v under ∏ t_v has the density exp(∑ j_v). -/
theorem hom_rmj_pi_map {μ : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (μ v)]
    {t : ∀ v, Y v → Y v} {j : ∀ v, Y v → ℝ} (ht : ∀ v, Measurable (t v))
    (hj : ∀ v, Measurable (j v))
    (h : ∀ v, (μ v).map (t v) = (μ v).withDensity fun y => ENNReal.ofReal (Real.exp (j v y))) :
    (Measure.pi μ).map (fun y v => t v (y v)) =
      (Measure.pi μ).withDensity fun y => ENNReal.ofReal (Real.exp (∑ v, j v (y v))) := by
  have hi (v : I) : Integrable (fun y => Real.exp (j v y)) (μ v) := by
    refine ⟨(hj v).exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h v]
    exact measure_lt_top _ _
  have h1 (v : I) : IsFiniteMeasure ((μ v).withDensity fun y =>
      ENNReal.ofReal (Real.exp (j v y))) := by rw [← h v]; infer_instance
  have h2 := big_pi_density μ (fun v y => Real.exp (j v y)) hi fun v y => (Real.exp_pos _).le
  unfold bumpMeasure at h2
  simp only [Real.exp_sum]
  rw [h2]
  exact (measurePreserving_pi μ _ fun v => ⟨ht v, h v⟩).map_eq

/-- **The law for a finite product of places.** If the metric measure of each place satisfies the
law with exponent c_v, then the product measure satisfies it with the exponent ∑ c_v, for the
componentwise action of ∏ G_v. Every density occurs once. -/
theorem hom_rmj_pi {act : ∀ v, G v → Y v} {c : ∀ v, G v → ℝ} {ν : ∀ v, Measure (Y v)}
    [∀ v, IsFiniteMeasure (ν v)] (h : ∀ v, HomRhdMetric (act v) (c v) (ν v)) :
    HomRhdMetric (fun (g : ∀ v, G v) v => act v (g v)) (fun g => ∑ v, c v (g v))
      (Measure.pi ν) := by
  intro x
  choose t j ht hj hat hjc hm using fun v => h v (x v)
  refine ⟨fun y v => t v (y v), fun y => ∑ v, j v (y v),
    measurable_pi_lambda _ fun v => (ht v).comp (measurable_pi_apply v),
    Finset.measurable_sum _ fun v _ => (hj v).comp (measurable_pi_apply v),
    fun g => funext fun v => hat v (g v), fun g => ?_, ?_⟩
  · simp only [hjc, Finset.sum_sub_distrib, Pi.mul_apply, Pi.inv_apply]
  · have h1 : range (fun (g : ∀ v, G v) v => act v (g v)) = univ.pi fun v => range (act v) := by
      ext y
      simp only [mem_range, Set.mem_pi, mem_univ, true_implies]
      exact ⟨fun ⟨g, hg⟩ v => ⟨g v, congrFun hg v⟩, fun hy => by
        choose g hg using hy
        exact ⟨g, funext hg⟩⟩
    rw [h1, Measure.restrict_pi_pi]
    exact hom_rmj_pi_map ht hj hm

end Finite

/-! ### The restricted product -/

section Restricted

variable {I : Type*} {Y : I → Type*}

/-- The restricted product of the spaces Y_v with respect to the sets S_v of integral points:
families with y_v ∈ S_v at almost all places. -/
abbrev HomRmjSpace (S : ∀ v, Set (Y v)) := {y : ∀ v, Y v // ∀ᶠ v in cofinite, y v ∈ S v}

/-- The families that are integral outside the finite set T. -/
def homRmjStage (S : ∀ v, Set (Y v)) (T : Finset I) : Set (HomRmjSpace S) :=
  {y | ∀ v ∉ T, y.1 v ∈ S v}

/-- The components at the places of T. -/
def homRmjProj (S : ∀ v, Set (Y v)) (T : Finset I) (y : HomRmjSpace S) : ∀ v : T, Y v :=
  fun v => y.1 v

/-- M is the restricted product measure of the ν_v: for every finite T such that ν_v(S_v) = 1
outside T, the families that are integral outside T have the product measure ∏_{v ∈ T} ν_v in the
components at T. This is the usual definition. By `hom_rmj_exists` and `hom_rmj_unique` there is
exactly one such M, if ν_v(S_v) = 1 at almost all places. Without that hypothesis no T is admissible
and the condition is empty. -/
def HomRmjProduct [∀ v, MeasurableSpace (Y v)] (S : ∀ v, Set (Y v)) (ν : ∀ v, Measure (Y v))
    (M : Measure (HomRmjSpace S)) : Prop :=
  ∀ T : Finset I, (∀ v ∉ T, ν v (S v) = 1) →
    (M.restrict (homRmjStage S T)).map (homRmjProj S T) = Measure.pi fun v : T => ν v

/-- Every family is integral outside a finite set that contains a given one. -/
theorem hom_rmj_stage_cover {S : ∀ v, Set (Y v)} (y : HomRmjSpace S) (T₁ : Finset I) :
    ∃ T, T₁ ⊆ T ∧ y ∈ homRmjStage S T := by
  classical
  have h : {v | y.1 v ∉ S v}.Finite := y.2
  refine ⟨T₁ ∪ h.toFinset, Finset.subset_union_left, fun v hv => ?_⟩
  by_contra h1
  exact hv (Finset.mem_union_right _ (h.mem_toFinset.mpr h1))

variable [∀ v, MeasurableSpace (Y v)] {S : ∀ v, Set (Y v)}

theorem hom_rmj_proj_measurable (T : Finset I) : Measurable (homRmjProj S T) :=
  measurable_pi_lambda _ fun v => (measurable_pi_apply v.1).comp measurable_subtype_coe

variable [Countable I]

theorem hom_rmj_stage_measurable (hS : ∀ v, MeasurableSet (S v)) (T : Finset I) :
    MeasurableSet (homRmjStage S T) := by
  have h : homRmjStage S T = ⋂ v, ⋂ _ : v ∉ T, {y | y.1 v ∈ S v} := by
    ext y; simp [homRmjStage]
  rw [h]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (hS v).preimage ((measurable_pi_apply v).comp measurable_subtype_coe)

open Classical in
/-- A measure on the restricted product is determined by the components at T of its restrictions to
the families that are integral outside T, for all large T. -/
theorem hom_rmj_ext (hS : ∀ v, MeasurableSet (S v)) (T₁ : Finset I)
    {M M' : Measure (HomRmjSpace S)} (hf : ∀ T, T₁ ⊆ T → M (homRmjStage S T) ≠ ∞)
    (h : ∀ T, T₁ ⊆ T → (M.restrict (homRmjStage S T)).map (homRmjProj S T) =
      (M'.restrict (homRmjStage S T)).map (homRmjProj S T)) : M = M' := by
  have hcov : ⋃ T : {T : Finset I // T₁ ⊆ T}, homRmjStage S T.1 = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨T, h1, h2⟩ := hom_rmj_stage_cover y T₁
      exact mem_iUnion.mpr ⟨⟨T, h1⟩, h2⟩
  refine Measure.ext_of_iUnion_eq_univ hcov fun ⟨T, hT⟩ => ?_
  -- a box over s, at the stage T, comes from a box at the stage T ∪ s
  have hbox (s : Finset I) (t : ∀ v, Set (Y v)) (ht : ∀ v, MeasurableSet (t v)) :
      M.restrict (homRmjStage S T) (Subtype.val ⁻¹' (s : Set I).pi t) =
        M'.restrict (homRmjStage S T) (Subtype.val ⁻¹' (s : Set I).pi t) := by
    let D : Set (∀ v : (T ∪ s : Finset I), Y v) := univ.pi fun v =>
      (if v.1 ∈ s then t v else univ) ∩ (if v.1 ∈ T then univ else S v)
    have hD : MeasurableSet D := MeasurableSet.univ_pi fun v => by
      refine MeasurableSet.inter ?_ ?_ <;> split_ifs
      exacts [ht _, MeasurableSet.univ, MeasurableSet.univ, hS _]
    have h1 : Subtype.val ⁻¹' (s : Set I).pi t ∩ homRmjStage S T =
        homRmjProj S (T ∪ s) ⁻¹' D ∩ homRmjStage S (T ∪ s) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, homRmjStage, mem_setOf_eq,
        D, mem_univ, true_implies, homRmjProj, Subtype.forall, Finset.mem_union, not_or]
      constructor
      · rintro ⟨h2, h3⟩
        refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => h3 v hv.1⟩
        · split_ifs with h4
          exacts [h2 v h4, trivial]
        · split_ifs with h4
          exacts [trivial, h3 v h4]
      · rintro ⟨h2, h3⟩
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩
        · simpa [hv] using (h2 v (Or.inr hv)).1
        · by_cases h4 : v ∈ s
          · simpa [hv] using (h2 v (Or.inr h4)).2
          · exact h3 v ⟨hv, h4⟩
    have h2 := congrArg (fun m => m D) (h (T ∪ s) (hT.trans Finset.subset_union_left))
    have hp := hom_rmj_proj_measurable (S := S) (T ∪ s)
    simp only [Measure.map_apply hp hD, Measure.restrict_apply (hp hD)] at h2
    have hm : MeasurableSet (Subtype.val ⁻¹' (s : Set I).pi t : Set (HomRmjSpace S)) :=
      (MeasurableSet.pi s.countable_toSet fun v _ => ht v).preimage measurable_subtype_coe
    rw [Measure.restrict_apply hm, Measure.restrict_apply hm, h1, h2]
  haveI : IsFiniteMeasure (M.restrict (homRmjStage S T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hf T hT).lt_top⟩
  have hpi := (isPiSystem_squareCylinders (α := Y) (C := fun v => {s | MeasurableSet s})
    (fun v => MeasurableSpace.isPiSystem_measurableSet) fun v => MeasurableSet.univ).comap
      (Subtype.val : HomRmjSpace S → ∀ v, Y v)
  refine ext_of_generate_finite _ ?_ hpi ?_ ?_
  · show MeasurableSpace.comap _ MeasurableSpace.pi = _
    rw [← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]
    rfl
  · rintro _ ⟨_, ⟨s, t, ht, rfl⟩, rfl⟩
    exact hbox s t fun v => ht v (mem_univ v)
  · simpa using hbox ∅ (fun _ => univ) fun _ => MeasurableSet.univ

/-- There is at most one restricted product measure. -/
theorem hom_rmj_unique (hS : ∀ v, MeasurableSet (S v)) {ν : ∀ v, Measure (Y v)}
    [∀ v, IsFiniteMeasure (ν v)] (h1 : ∀ᶠ v in cofinite, ν v (S v) = 1)
    {M M' : Measure (HomRmjSpace S)} (hM : HomRmjProduct S ν M) (hM' : HomRmjProduct S ν M') :
    M = M' := by
  have h2 (T : Finset I) (hT : (show {v | ¬ ν v (S v) = 1}.Finite from h1).toFinset ⊆ T) :
      ∀ v ∉ T, ν v (S v) = 1 := fun v hv => by
    by_contra h3
    exact hv (hT ((Finite.mem_toFinset _).mpr h3))
  refine hom_rmj_ext hS _ (fun T hT => ?_) fun T hT => (hM T (h2 T hT)).trans (hM' T (h2 T hT)).symm
  have h3 := congrArg (fun m => m univ) (hM T (h2 T hT))
  simp only [Measure.map_apply (hom_rmj_proj_measurable T) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] at h3
  rw [h3]
  exact measure_ne_top _ _

end Restricted

/-! ### Existence of the restricted product measure -/

section Exists

variable {I : Type*} {Y : I → Type*} [∀ v, MeasurableSpace (Y v)]

open Classical in
/-- At the places of T the complement of S_v, or the whole space if v ∈ T₀. At the other places S_v,
or the empty set if v ∈ T₀. -/
def homRmjPart (S : ∀ v, Set (Y v)) (T₀ T : Finset I) (v : I) : Set (Y v) :=
  if v ∈ T then (if v ∈ T₀ then univ else (S v)ᶜ) else (if v ∈ T₀ then ∅ else S v)

open Classical in
/-- The part of the restricted product measure on the families for which T is the set of places that
are in T₀ or not integral. It is a product of measures of finite mass, almost all probabilities. -/
noncomputable def homRmjPiece (S : ∀ v, Set (Y v)) (ν : ∀ v, Measure (Y v)) (T₀ T : Finset I) :
    Measure (∀ v, Y v) :=
  if h : ∀ v, IsProbabilityMeasure ((ν v (homRmjPart S T₀ T v))⁻¹ •
      (ν v).restrict (homRmjPart S T₀ T v)) then
    (∏ v ∈ T, ν v (homRmjPart S T₀ T v)) • (haveI := h; Measure.infinitePi fun v =>
      (ν v (homRmjPart S T₀ T v))⁻¹ • (ν v).restrict (homRmjPart S T₀ T v))
  else 0

theorem hom_rmj_part_measurable {S : ∀ v, Set (Y v)} (hS : ∀ v, MeasurableSet (S v))
    (T₀ T : Finset I) (v : I) : MeasurableSet (homRmjPart S T₀ T v) := by
  unfold homRmjPart
  split_ifs
  exacts [MeasurableSet.univ, (hS v).compl, MeasurableSet.empty, hS v]

variable [Countable I] {S : ∀ v, Set (Y v)} {ν : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (ν v)]

open Classical in
/-- The value of one part on a box at the places of T'. -/
theorem hom_rmj_piece_box (hS : ∀ v, MeasurableSet (S v)) {T₀ T' : Finset I}
    (h1 : ∀ v ∉ T₀, ν v (S v) = 1) (h0 : T₀ ⊆ T') {E : ∀ v, Set (Y v)}
    (hE : ∀ v, MeasurableSet (E v)) (T : Finset I) :
    homRmjPiece S ν T₀ T {y | (∀ v ∈ T', y v ∈ E v) ∧ ∀ v ∉ T', y v ∈ S v} =
      if T ⊆ T' then (∏ v ∈ T, ν v (E v ∩ if v ∈ T₀ then univ else (S v)ᶜ)) *
        ∏ v ∈ T' \ T, ν v (E v ∩ if v ∈ T₀ then ∅ else S v) else 0 := by
  have hC := hom_rmj_part_measurable hS T₀ T
  set C := homRmjPart S T₀ T with hCdef
  have hCT (v : I) (hv : v ∈ T) : C v = if v ∈ T₀ then univ else (S v)ᶜ := by
    simp [hCdef, homRmjPart, hv]
  have hCT' (v : I) (hv : v ∉ T) : C v = if v ∈ T₀ then ∅ else S v := by
    simp [hCdef, homRmjPart, hv]
  by_cases h : ∀ v, IsProbabilityMeasure ((ν v (C v))⁻¹ • (ν v).restrict (C v))
  · have hp (v : I) : ν v (C v) ≠ 0 := fun h2 => by
      have h3 := (h v).measure_univ
      rw [Measure.restrict_eq_zero.mpr h2, smul_zero] at h3
      simp at h3
    have hq (v : I) (D : Set (Y v)) (hD : MeasurableSet D) :
        ((ν v (C v))⁻¹ • (ν v).restrict (C v)) D = (ν v (C v))⁻¹ * ν v (D ∩ C v) := by
      rw [Measure.smul_apply, Measure.restrict_apply hD, smul_eq_mul]
    let P := haveI := h; Measure.infinitePi fun v => (ν v (C v))⁻¹ • (ν v).restrict (C v)
    have hP1 (v : I) (D : Set (Y v)) (hD : MeasurableSet D) :
        P {y | y v ∈ D} = (ν v (C v))⁻¹ * ν v (D ∩ C v) := by
      haveI := h
      have h2 := Measure.infinitePi_pi (fun v => (ν v (C v))⁻¹ • (ν v).restrict (C v)) (s := {v})
        (t := Function.update (fun _ => univ) v D) (fun i hi => by
          obtain rfl := Finset.mem_singleton.mp hi
          simpa using hD)
      rw [Finset.prod_singleton, Function.update_self, hq v D hD] at h2
      rw [← h2]
      congr 1
      ext y
      simp
    have h3 : homRmjPiece S ν T₀ T = (∏ v ∈ T, ν v (C v)) • P := by
      unfold homRmjPiece
      exact dif_pos h
    rw [h3, Measure.smul_apply, smul_eq_mul]
    have h4 (v : I) (hv : v ∉ T) : v ∉ T₀ := fun h5 => hp v (by simp [hCT' v hv, h5])
    split_ifs with hT
    · have h5 : P {y | (∀ v ∈ T', y v ∈ E v) ∧ ∀ v ∉ T', y v ∈ S v} = P ((T' : Set I).pi E) := by
        refine measure_congr (eventuallyEq_set.mpr ?_)
        have h6 : ∀ᵐ y ∂P, ∀ v, v ∉ T' → y v ∈ S v := by
          refine ae_all_iff.mpr fun v => ?_
          by_cases hv : v ∈ T'
          · exact Eventually.of_forall fun y h7 => absurd hv h7
          · have h7 : v ∉ T := fun h8 => hv (hT h8)
            have h8 : P {y | y v ∈ (S v)ᶜ} = 0 := by
              rw [hP1 v _ (hS v).compl, hCT' v h7, if_neg (h4 v h7)]
              simp
            exact (show ∀ᵐ y ∂P, y v ∈ S v from ae_iff.mpr h8).mono fun _ h9 _ => h9
        filter_upwards [h6] with y hy
        simp only [mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
        exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
      have h6 : P ((T' : Set I).pi E) = ∏ v ∈ T', (ν v (C v))⁻¹ * ν v (E v ∩ C v) := by
        haveI := h
        rw [Measure.infinitePi_pi _ fun v _ => hE v]
        exact Finset.prod_congr rfl fun v _ => hq v _ (hE v)
      rw [h5, h6, ← Finset.prod_sdiff hT, mul_comm (∏ v ∈ T' \ T, _), ← mul_assoc,
        ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun v hv => ?_
        rw [← mul_assoc, ENNReal.mul_inv_cancel (hp v) (measure_ne_top _ _), one_mul, hCT v hv]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have h7 := (Finset.mem_sdiff.mp hv).2
        rw [hCT' v h7, if_neg (h4 v h7), h1 v (h4 v h7), inv_one, one_mul]
    · obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hT
      have h5 : v ∉ T₀ := fun h6 => hv' (h0 h6)
      have h6 : P {y | (∀ v ∈ T', y v ∈ E v) ∧ ∀ v ∉ T', y v ∈ S v} = 0 := by
        refine measure_mono_null (fun y hy => hy.2 v hv' : _ ⊆ {y | y v ∈ S v}) ?_
        rw [hP1 v _ (hS v), hCT v hv, if_neg h5]
        simp
      rw [h6, mul_zero]
  · have h2 : homRmjPiece S ν T₀ T = 0 := by
      unfold homRmjPiece
      exact dif_neg h
    rw [h2]
    have h3 : ∃ v, ν v (C v) = 0 := by
      by_contra! h3
      refine h fun v => ⟨?_⟩
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel (h3 v) (measure_ne_top _ _)]
    obtain ⟨v, hv⟩ := h3
    split_ifs with hT
    · by_cases h4 : v ∈ T
      · rw [hCT v h4] at hv
        rw [Finset.prod_eq_zero h4 (measure_mono_null inter_subset_right hv), zero_mul]
        rfl
      · by_cases h5 : v ∈ T₀
        · rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨h0 h5, h4⟩) (by simp [h5]), mul_zero]
          rfl
        · rw [hCT' v h4, if_neg h5, h1 v h5] at hv
          exact absurd hv one_ne_zero
    · rfl

open Classical in
/-- **Existence.** For finite measures ν_v with ν_v(S_v) = 1 at almost all places the restricted
product measure exists. Here it is the sum over the finite sets T of the products of ν_v on the
complement of S_v for v ∈ T, and of ν_v on S_v for v ∉ T. -/
theorem hom_rmj_exists (hS : ∀ v, MeasurableSet (S v))
    (h1 : ∀ᶠ v in cofinite, ν v (S v) = 1) :
    ∃ M : Measure (HomRmjSpace S), HomRmjProduct S ν M := by
  have hfin : {v | ¬ ν v (S v) = 1}.Finite := h1
  let T₀ := hfin.toFinset
  have h2 (v : I) (hv : v ∉ T₀) : ν v (S v) = 1 := by
    by_contra h3
    exact hv (hfin.mem_toFinset.mpr h3)
  let N : Measure (∀ v, Y v) := Measure.sum (homRmjPiece S ν T₀)
  have hR : MeasurableSet {y : ∀ v, Y v | ∀ᶠ v in cofinite, y v ∈ S v} := by
    have h3 : {y : ∀ v, Y v | ∀ᶠ v in cofinite, y v ∈ S v} =
        ⋃ T : Finset I, ⋂ v, ⋂ _ : v ∉ T, {y | y v ∈ S v} := by
      ext y
      simp only [mem_iUnion, mem_iInter, mem_setOf_eq]
      constructor
      · intro h
        obtain ⟨T, -, hT⟩ := hom_rmj_stage_cover (S := S) ⟨y, h⟩ ∅
        exact ⟨T, hT⟩
      · rintro ⟨T, hT⟩
        refine T.finite_toSet.subset fun v hv => ?_
        by_contra h4
        exact hv (hT v h4)
    rw [h3]
    exact MeasurableSet.iUnion fun T => MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      (hS v).preimage (measurable_pi_apply v)
  have e : MeasurableEmbedding (Subtype.val : HomRmjSpace S → ∀ v, Y v) :=
    MeasurableEmbedding.subtype_coe hR
  refine ⟨N.comap Subtype.val, fun T' hT' => ?_⟩
  have h0 : T₀ ⊆ T' := fun v hv => by
    by_contra h3
    exact (hfin.mem_toFinset.mp hv) (hT' v h3)
  refine (Measure.pi_eq fun E hE => ?_).symm
  let E' : ∀ v, Set (Y v) := fun v => if h : v ∈ T' then E ⟨v, h⟩ else univ
  have hE' (v : I) : MeasurableSet (E' v) := by
    by_cases h : v ∈ T'
    · simpa [E', h] using hE ⟨v, h⟩
    · simp [E', h]
  have hE1 (v : T') : E' v = E v := by simp [E']
  have hp := hom_rmj_proj_measurable (S := S) T'
  have hb : MeasurableSet (univ.pi E) := MeasurableSet.univ_pi hE
  have h3 : Subtype.val '' (homRmjProj S T' ⁻¹' univ.pi E ∩ homRmjStage S T') =
      {y | (∀ v ∈ T', y v ∈ E' v) ∧ ∀ v ∉ T', y v ∈ S v} := by
    ext y
    constructor
    · rintro ⟨y, ⟨h4, h5⟩, rfl⟩
      exact ⟨fun v hv => (hE1 ⟨v, hv⟩).symm ▸ h4 ⟨v, hv⟩ (mem_univ _), h5⟩
    · rintro ⟨h4, h5⟩
      refine ⟨⟨y, T'.finite_toSet.subset fun v hv => ?_⟩, ⟨fun v _ => hE1 v ▸ h4 v v.2, h5⟩, rfl⟩
      by_contra h6
      exact hv (h5 v h6)
  have hF : MeasurableSet {y : ∀ v, Y v | (∀ v ∈ T', y v ∈ E' v) ∧ ∀ v ∉ T', y v ∈ S v} := by
    rw [← h3]
    exact e.measurableSet_image.mpr
      ((hp hb).inter (hom_rmj_stage_measurable hS T'))
  rw [Measure.map_apply hp hb, Measure.restrict_apply (hp hb),
    e.comap_apply, h3, Measure.sum_apply _ hF]
  simp only [hom_rmj_piece_box hS h2 h0 hE']
  rw [tsum_eq_sum (s := T'.powerset) fun T hT => if_neg fun h => hT (Finset.mem_powerset.mpr h),
    Finset.sum_congr rfl fun T hT => if_pos (Finset.mem_powerset.mp hT), ← Finset.prod_add,
    ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hE1]
  by_cases h4 : v.1 ∈ T₀
  · simp [h4]
  · simp only [h4, if_false, ← diff_eq]
    rw [add_comm]
    exact measure_inter_add_diff _ (hS v)

end Exists

/-! ### The law on the restricted product -/

section Law

variable {I : Type*} {G Y : I → Type*} [∀ v, Group (G v)] [∀ v, MeasurableSpace (Y v)]

/-- The conditions at almost all places. U_v is the set of integral points of G_v, in the
application G(𝒪_v), and S_v the set of integral points of the orbit. The base point is integral and
S_v is its orbit under U_v, right translation by U_v preserves S_v, and the exponent c_v vanishes at
the elements with integral image, that is, the metric is the integral one. These conditions concern
single places. They do not mention a measure. -/
structure HomRmjUnits (act : ∀ v, G v → Y v) (c : ∀ v, G v → ℝ) (S : ∀ v, Set (Y v))
    (U : ∀ v, Set (G v)) : Prop where
  orbit : ∀ᶠ v in cofinite, ∀ x ∈ U v, act v x ∈ S v
  lift : ∀ᶠ v in cofinite, ∀ y ∈ S v, ∃ x ∈ U v, act v x = y
  stable : ∀ᶠ v in cofinite, ∀ g, ∀ x ∈ U v, act v g ∈ S v → act v (g * x) ∈ S v
  height : ∀ᶠ v in cofinite, ∀ g, act v g ∈ S v → c v g = 0

variable {act : ∀ v, G v → Y v} {c : ∀ v, G v → ℝ} {S : ∀ v, Set (Y v)} {U : ∀ v, Set (G v)}
  (A : HomRmjUnits act c S U) {GA : Subgroup (∀ v, G v)}
  (hGA : ∀ g, g ∈ GA ↔ ∀ᶠ v in cofinite, g v ∈ U v)

/-- The orbit map of the restricted product GA of the groups G_v. -/
def homRmjAct (g : GA) : HomRmjSpace S :=
  ⟨fun v => act v (g.1 v), (A.orbit.and ((hGA g.1).mp g.2)).mono fun _ h => h.1 _ h.2⟩

omit [∀ v, MeasurableSpace (Y v)] in
include A hGA in
/-- The exponent is a finite sum at every adelic point. -/
theorem hom_rmj_height_finite (g : GA) : (Function.support fun v => c v (g.1 v)).Finite :=
  ((A.orbit.and ((hGA g.1).mp g.2)).and A.height).mono fun _ h => h.2 _ (h.1.1 _ h.1.2)

omit [∀ v, MeasurableSpace (Y v)] in
include A hGA in
/-- The density exp(c(g) − c(g x⁻¹)) is the product of the local densities, and almost all factors
are one. -/
theorem hom_rmj_density_product (g x : GA) :
    (Function.mulSupport fun v => Real.exp (c v (g.1 v) - c v (g.1 v * (x.1 v)⁻¹))).Finite ∧
      Real.exp (∑ᶠ v, c v (g.1 v) - ∑ᶠ v, c v ((g * x⁻¹).1 v)) =
        ∏ᶠ v, Real.exp (c v (g.1 v) - c v (g.1 v * (x.1 v)⁻¹)) := by
  have h1 := hom_rmj_height_finite A hGA g
  have h2 := hom_rmj_height_finite A hGA (g * x⁻¹)
  have h3 : (Function.support fun v => c v (g.1 v) - c v ((g * x⁻¹).1 v)).Finite :=
    (h1.union h2).subset (Function.support_sub _ _)
  have h4 : (Function.mulSupport fun v => Real.exp (c v (g.1 v) - c v (g.1 v * (x.1 v)⁻¹))) ⊆
      h3.toFinset := fun v hv => h3.mem_toFinset.mpr fun h => hv (by
    show Real.exp (c v (g.1 v) - c v ((g * x⁻¹).1 v)) = 1
    exact (congrArg Real.exp h).trans Real.exp_zero)
  refine ⟨h3.toFinset.finite_toSet.subset h4, ?_⟩
  rw [← finsum_sub_distrib h1 h2, finprod_eq_prod_of_mulSupport_subset _ h4,
    finsum_eq_sum_of_support_subset _ (s := h3.toFinset) (by simp), Real.exp_sum]
  rfl

omit [∀ v, MeasurableSpace (Y v)] in
/-- The orbit map is onto, since integral points lift to integral points at almost all places. -/
theorem hom_rmj_act_surjective (hs : ∀ v, Function.Surjective (act v)) :
    Function.Surjective (homRmjAct A hGA) := by
  classical
  intro y
  have h1 (v : I) : ∃ x, act v x = y.1 v ∧
      ((y.1 v ∈ S v ∧ ∃ x ∈ U v, act v x = y.1 v) → x ∈ U v) := by
    by_cases h : ∃ x ∈ U v, act v x = y.1 v
    · obtain ⟨x, hx, h2⟩ := h
      exact ⟨x, h2, fun _ => hx⟩
    · obtain ⟨x, hx⟩ := hs v (y.1 v)
      exact ⟨x, hx, fun h2 => absurd h2.2 h⟩
  choose x hx hxU using h1
  exact ⟨⟨x, (hGA x).mpr ((A.lift.and y.2).mono fun v h => hxU v ⟨h.2, h.1 _ h.2⟩)⟩,
    Subtype.ext (funext hx)⟩

variable [Countable I] {ν : ∀ v, Measure (Y v)} [∀ v, IsFiniteMeasure (ν v)]

/-- **The law on the restricted product.** Suppose that the metric measure ν_v of every place
satisfies the law with exponent c_v, that ν_v(S_v) = 1 at almost all places, and the conditions
`HomRmjUnits` at almost all places. Then the restricted product measure satisfies the law for the
adelic group, with the exponent ∑_v c_v(g_v), a finite sum. The density of the image under right
translation by x is a finite product at every point. The global law is not a hypothesis. -/
theorem hom_rmj_restricted (hS : ∀ v, MeasurableSet (S v)) (hs : ∀ v, Function.Surjective (act v))
    (h1 : ∀ᶠ v in cofinite, ν v (S v) = 1) (h : ∀ v, HomRhdMetric (act v) (c v) (ν v))
    {M : Measure (HomRmjSpace S)} (hM : HomRmjProduct S ν M) :
    HomRhdMetric (homRmjAct A hGA) (fun g => ∑ᶠ v, c v (g.1 v)) M := by
  classical
  intro x
  choose t j ht hj hat hjc hm using fun v => h v (x.1 v)
  have hr (v : I) : range (act v) = univ := (hs v).range_eq
  simp only [hr, Measure.restrict_univ] at hm
  -- the exceptional places
  have hbad : ∀ᶠ v in cofinite, ν v (S v) = 1 ∧ ∀ y, (y ∈ S v ↔ t v y ∈ S v) ∧
      (y ∈ S v → j v y = 0) := by
    filter_upwards [h1, A.stable, A.height, (hGA x.1).mp x.2, (hGA x⁻¹.1).mp x⁻¹.2]
      with v h2 h3 h4 h5 h6
    refine ⟨h2, fun y => ?_⟩
    obtain ⟨g, rfl⟩ := hs v y
    have h7 : act v (g * (x.1 v)⁻¹) ∈ S v ↔ act v g ∈ S v :=
      ⟨fun h => by simpa using h3 _ _ h5 h, h3 _ _ h6⟩
    refine ⟨⟨fun h => hat v g ▸ h3 _ _ h5 h, fun h => ?_⟩, fun h => ?_⟩
    · rw [← hat] at h
      have h8 := h3 _ _ h6 h
      rwa [Subgroup.coe_inv, Pi.inv_apply, mul_inv_cancel_right] at h8
    · rw [hjc, h4 _ h, h4 _ (h7.mpr h), sub_zero]
  let T₁ : Finset I := (show {v | ¬ _}.Finite from hbad).toFinset
  have hT₁ (T : Finset I) (hT : T₁ ⊆ T) (v : I) (hv : v ∉ T) : ν v (S v) = 1 ∧
      ∀ y, (y ∈ S v ↔ t v y ∈ S v) ∧ (y ∈ S v → j v y = 0) := by
    by_contra h2
    exact hv (hT ((Finite.mem_toFinset _).mpr h2))
  let τ : HomRmjSpace S → HomRmjSpace S := fun y => ⟨fun v => t v (y.1 v),
    (hbad.and y.2).mono fun v h => ((h.1.2 _).1).mp h.2⟩
  let J : HomRmjSpace S → ℝ := fun y => ∑ᶠ v, j v (y.1 v)
  have hτ : Measurable τ := (measurable_pi_lambda _ fun v =>
    (ht v).comp ((measurable_pi_apply v).comp measurable_subtype_coe)).subtype_mk
  have hJT (T : Finset I) (hT : T₁ ⊆ T) (y : HomRmjSpace S) (hy : y ∈ homRmjStage S T) :
      J y = ∑ v : T, j v (homRmjProj S T y v) := by
    have h2 : (Function.support fun v => j v (y.1 v)) ⊆ T := fun v hv => by
      by_contra h3
      exact hv (((hT₁ T hT v h3).2 _).2 (hy v h3))
    exact (finsum_eq_sum_of_support_subset _ h2).trans (Finset.sum_coe_sort T _).symm
  have hjT (T : Finset I) : Measurable fun y : ∀ v : T, Y v => ∑ v : T, j v (y v) :=
    Finset.measurable_sum _ fun v _ => (hj v).comp (measurable_pi_apply v)
  have hJ : Measurable J := by
    intro B hB
    have h2 : J ⁻¹' B = ⋃ T : {T : Finset I // T₁ ⊆ T}, homRmjStage S T.1 ∩
        (fun y => ∑ v : T.1, j v (homRmjProj S T.1 y v)) ⁻¹' B := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro h3
        obtain ⟨T, h4, h5⟩ := hom_rmj_stage_cover y T₁
        exact ⟨⟨T, h4⟩, h5, hJT T h4 y h5 ▸ h3⟩
      · rintro ⟨T, h4, h5⟩
        rwa [hJT T.1 T.2 y h4]
    rw [h2]
    exact MeasurableSet.iUnion fun T => (hom_rmj_stage_measurable hS T.1).inter
      (((hjT T.1).comp (hom_rmj_proj_measurable T.1)) hB)
  refine ⟨τ, J, hτ, hJ, fun g => Subtype.ext (funext fun v => hat v (g.1 v)), fun g => ?_, ?_⟩
  · rw [← finsum_sub_distrib (hom_rmj_height_finite A hGA g)
      (hom_rmj_height_finite A hGA (g * x⁻¹))]
    exact finsum_congr fun v => hjc v (g.1 v)
  rw [(hom_rmj_act_surjective A hGA hs).range_eq, Measure.restrict_univ]
  have hpre (T : Finset I) (hT : T₁ ⊆ T) : τ ⁻¹' homRmjStage S T = homRmjStage S T := by
    ext y
    exact forall₂_congr fun v hv => (((hT₁ T hT v hv).2 _).1).symm
  refine hom_rmj_ext hS T₁ (fun T hT => ?_) fun T hT => ?_
  · rw [Measure.map_apply hτ (hom_rmj_stage_measurable hS T), hpre T hT]
    have h3 := congrArg (fun m => m univ) (hM T fun v hv => (hT₁ T hT v hv).1)
    simp only [Measure.map_apply (hom_rmj_proj_measurable T) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h3
    rw [h3]
    exact measure_ne_top _ _
  · have hpr := hom_rmj_proj_measurable (S := S) T
    have hst := hom_rmj_stage_measurable hS T
    have hM' := hM T fun v hv => (hT₁ T hT v hv).1
    have h3 : Measurable fun (y : ∀ v : T, Y v) v => t v.1 (y v) :=
      measurable_pi_lambda _ fun v => (ht v).comp (measurable_pi_apply v)
    have h4 : homRmjProj S T ∘ τ = (fun (y : ∀ v : T, Y v) v => t v.1 (y v)) ∘ homRmjProj S T := rfl
    rw [Measure.restrict_map hτ hst, hpre T hT, Measure.map_map hpr hτ, h4,
      ← Measure.map_map h3 hpr, hM',
      hom_rmj_pi_map (fun v : T => ht v) (fun v : T => hj v) fun v : T => hm v, ← hM',
      ← hom_rhd_map_density _ hpr (hjT T).exp.ennreal_ofReal, restrict_withDensity hst]
    congr 1
    refine withDensity_congr_ae ((ae_restrict_mem hst).mono fun y hy => ?_)
    beta_reduce
    rw [hJT T hT y hy]

end Law

/-! ### The metric measure on the quadric T\SL₂ at one place -/

section Quadric

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*}

section Algebra

variable [Field K]

open Classical in
/-- The coordinates (u, w) on the quadric: the projection on the line of (u, 1) along the line of
(w, 1), that is (u − w)⁻¹ (u, 1; −w u, −w). On the diagonal u = w the value is the base point, by
convention. -/
noncomputable def homRmjChart (p : K × K) : HomOhcQuadric K :=
  if h : p.1 = p.2 then (homOhcBase K).pt else
    ⟨!![(p.1 - p.2)⁻¹ * p.1, (p.1 - p.2)⁻¹;
      -((p.1 - p.2)⁻¹ * p.2 * p.1), -((p.1 - p.2)⁻¹ * p.2)], by
      have h1 : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr h
      rw [trace_fin_two_of]
      linear_combination inv_mul_cancel₀ h1, by rw [det_fin_two_of]; ring⟩

theorem hom_rmj_chart_val {p : K × K} (h : p.1 ≠ p.2) : (homRmjChart p).1 =
    !![(p.1 - p.2)⁻¹ * p.1, (p.1 - p.2)⁻¹;
      -((p.1 - p.2)⁻¹ * p.2 * p.1), -((p.1 - p.2)⁻¹ * p.2)] := by
  simp [homRmjChart, h]

/-- Right translation in the coordinates: the same Möbius map on u and on w. -/
def homRmjMove (g : SpecialLinearGroup (Fin 2) K) (p : K × K) : K × K :=
  ((p.1 * g.1 0 0 + g.1 1 0) / (p.1 * g.1 0 1 + g.1 1 1),
    (p.2 * g.1 0 0 + g.1 1 0) / (p.2 * g.1 0 1 + g.1 1 1))

/-- The points (u, w), off the diagonal, whose translate by g is in the chart. -/
def homRmjGood (g : SpecialLinearGroup (Fin 2) K) : Set (K × K) :=
  {p | p.1 ≠ p.2 ∧ p.1 * g.1 0 1 + g.1 1 1 ≠ 0 ∧ p.2 * g.1 0 1 + g.1 1 1 ≠ 0}

/-- The invariance of (u − w)⁻² du ∧ dw: (τu − τw)⁻¹ = (b u + d)(b w + d)(u − w)⁻¹. -/
theorem hom_rmj_move_sub {g : SpecialLinearGroup (Fin 2) K} {p : K × K} (h : p ∈ homRmjGood g) :
    ((homRmjMove g p).1 - (homRmjMove g p).2)⁻¹ =
      (p.1 * g.1 0 1 + g.1 1 1) * (p.2 * g.1 0 1 + g.1 1 1) * (p.1 - p.2)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := h
  have h3 : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr h0
  have hd := hom_lmj_det g
  have h4 : (homRmjMove g p).1 - (homRmjMove g p).2 =
      (p.1 - p.2) / ((p.1 * g.1 0 1 + g.1 1 1) * (p.2 * g.1 0 1 + g.1 1 1)) := by
    simp only [homRmjMove]
    rw [div_sub_div _ _ h1 h2]
    congr 1
    linear_combination (p.1 - p.2) * hd
  rw [h4, inv_div, div_eq_mul_inv]

theorem hom_rmj_move_ne {g : SpecialLinearGroup (Fin 2) K} {p : K × K} (h : p ∈ homRmjGood g) :
    (homRmjMove g p).1 ≠ (homRmjMove g p).2 := fun h1 => by
  have h2 := hom_rmj_move_sub h
  rw [h1, sub_self, _root_.inv_zero] at h2
  exact mul_ne_zero (mul_ne_zero h.2.1 h.2.2) (inv_ne_zero (sub_ne_zero.mpr h.1)) h2.symm

/-- The entries of M·g. -/
theorem hom_rmj_act_entry (M : HomOhcQuadric K) (g : SpecialLinearGroup (Fin 2) K) :
    (M <• g).1 = !![(g.1 1 1 * M.1 0 0 - g.1 0 1 * M.1 1 0) * g.1 0 0 +
        (g.1 1 1 * M.1 0 1 - g.1 0 1 * M.1 1 1) * g.1 1 0,
      (g.1 1 1 * M.1 0 0 - g.1 0 1 * M.1 1 0) * g.1 0 1 +
        (g.1 1 1 * M.1 0 1 - g.1 0 1 * M.1 1 1) * g.1 1 1;
      (g.1 0 0 * M.1 1 0 - g.1 1 0 * M.1 0 0) * g.1 0 0 +
        (g.1 0 0 * M.1 1 1 - g.1 1 0 * M.1 0 1) * g.1 1 0,
      (g.1 0 0 * M.1 1 0 - g.1 1 0 * M.1 0 0) * g.1 0 1 +
        (g.1 0 0 * M.1 1 1 - g.1 1 0 * M.1 0 1) * g.1 1 1] := by
  rw [hom_ohc_quadric_act, SpecialLinearGroup.SL2_inv_expl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring

/-- The chart is equivariant. -/
theorem hom_rmj_chart_move {g : SpecialLinearGroup (Fin 2) K} {p : K × K} (h : p ∈ homRmjGood g) :
    homRmjChart (homRmjMove g p) = homRmjChart p <• g := by
  refine Subtype.ext ?_
  rw [hom_rmj_chart_val (hom_rmj_move_ne h), hom_rmj_move_sub h, hom_rmj_act_entry,
    hom_rmj_chart_val h.1]
  obtain ⟨-, h1, h2⟩ := h
  have h3 : (homRmjMove g p).1 * (p.1 * g.1 0 1 + g.1 1 1) = p.1 * g.1 0 0 + g.1 1 0 :=
    div_mul_cancel₀ _ h1
  have h4 : (homRmjMove g p).2 * (p.2 * g.1 0 1 + g.1 1 1) = p.2 * g.1 0 0 + g.1 1 0 :=
    div_mul_cancel₀ _ h2
  generalize (homRmjMove g p).1 = U at h3 ⊢
  generalize (homRmjMove g p).2 = W at h4 ⊢
  generalize (p.1 - p.2)⁻¹ = α
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (α * (p.2 * g.1 0 1 + g.1 1 1)) * h3
  · ring
  · linear_combination (-α * (W * (p.2 * g.1 0 1 + g.1 1 1))) * h3 -
      α * (p.1 * g.1 0 0 + g.1 1 0) * h4
  · linear_combination (-α * (p.1 * g.1 0 1 + g.1 1 1)) * h4

open Classical in
/-- The coefficient (u − w)⁻² of the frame ∂_u ∧ ∂_w, and 1 on the diagonal by convention. -/
noncomputable def homRmjScale (p : K × K) : Kˣ :=
  if h : p.1 = p.2 then 1 else
    Units.mk0 ((p.1 - p.2)⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero (sub_ne_zero.mpr h)))

theorem hom_rmj_scale {p : K × K} (h : p.1 ≠ p.2) :
    (homRmjScale p : K) = (p.1 - p.2)⁻¹ ^ 2 := by
  simp [homRmjScale, h]

end Algebra

section Measurable

variable [Field K] [MeasurableSpace K]

/-- The σ-algebra on the quadric generated by the four entries. -/
instance homRmjQuadricMeasurable : MeasurableSpace (HomOhcQuadric K) :=
  MeasurableSpace.comap (fun M => (fun i j => M.1 i j : Fin 2 → Fin 2 → K)) inferInstance

theorem hom_rmj_entry (i j : Fin 2) : Measurable fun M : HomOhcQuadric K => M.1 i j := by
  have h1 : Measurable fun M : HomOhcQuadric K => (fun i j => M.1 i j : Fin 2 → Fin 2 → K) :=
    comap_measurable _
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h1)

theorem hom_rmj_measurable_quadric {X : Type*} [MeasurableSpace X] {f : X → HomOhcQuadric K}
    (h : ∀ i j, Measurable fun x => (f x).1 i j) : Measurable f := by
  rintro _ ⟨T, hT, rfl⟩
  exact (measurable_pi_lambda (fun x => (fun i j => (f x).1 i j : Fin 2 → Fin 2 → K))
    fun i => measurable_pi_lambda _ fun j => h i j) hT

theorem hom_rmj_act_measurable [MeasurableMul₂ K] [MeasurableAdd₂ K] [MeasurableSub₂ K]
    (g : SpecialLinearGroup (Fin 2) K) : Measurable fun M : HomOhcQuadric K => M <• g := by
  refine hom_rmj_measurable_quadric fun i j => ?_
  simp only [hom_rmj_act_entry]
  have h00 := hom_rmj_entry (K := K) 0 0
  have h01 := hom_rmj_entry (K := K) 0 1
  have h10 := hom_rmj_entry (K := K) 1 0
  have h11 := hom_rmj_entry (K := K) 1 1
  fin_cases i <;> fin_cases j
  · exact (((h00.const_mul _).sub (h10.const_mul _)).mul_const _).add
      (((h01.const_mul _).sub (h11.const_mul _)).mul_const _)
  · exact (((h00.const_mul _).sub (h10.const_mul _)).mul_const _).add
      (((h01.const_mul _).sub (h11.const_mul _)).mul_const _)
  · exact (((h10.const_mul _).sub (h00.const_mul _)).mul_const _).add
      (((h11.const_mul _).sub (h01.const_mul _)).mul_const _)
  · exact (((h10.const_mul _).sub (h00.const_mul _)).mul_const _).add
      (((h11.const_mul _).sub (h01.const_mul _)).mul_const _)

end Measurable

variable [NontriviallyNormedField K] [ProperSpace K]

/-- The maximum norm of the entries, for the normalized absolute value. -/
noncomputable abbrev homRmjMax (M : HomOhcQuadric K) : ℝ := homOhcMatMax homLmjAbs M.1

theorem hom_rmj_max_pos (M : HomOhcQuadric K) : 0 < homRmjMax M :=
  hom_ohc_matMax_pos hom_lmj_abs_nonneg M

/-- In the coordinates the norm is max(|u|, 1) max(|w|, 1) / |u − w|. -/
theorem hom_rmj_max_chart {p : K × K} (h : p.1 ≠ p.2) : homRmjMax (homRmjChart p) =
    homLmjMax (p.1, 1) * homLmjMax (p.2, 1) * homLmjAbs (p.1 - p.2)⁻¹ := by
  have h1 := hom_lmj_abs_nonneg (p.1 - p.2)⁻¹
  have h2 := hom_lmj_abs_nonneg p.2
  have h3 : 0 ≤ max (homLmjAbs p.1) 1 := zero_le_one.trans (le_max_right _ _)
  rw [homRmjMax, hom_rmj_chart_val h]
  simp only [homOhcMatMax, homOhcMax, homLmjMax, of_apply, cons_val_zero, cons_val_one,
    cons_val', cons_val_fin_one, empty_val', head_cons, head_fin_const,
    hom_ohc_abs_neg hom_lmj_abs_nonneg, map_mul, map_one]
  generalize homLmjAbs (p.1 - p.2)⁻¹ = A at h1 ⊢
  generalize homLmjAbs p.1 = U at h3 ⊢
  generalize homLmjAbs p.2 = W at h2 ⊢
  have e1 : max (A * U) A = A * max U 1 := by rw [mul_max_of_nonneg _ _ h1, mul_one]
  have e2 : max (A * W * U) (A * W) = A * W * max U 1 := by
    rw [mul_max_of_nonneg _ _ (mul_nonneg h1 h2), mul_one]
  have e3 : max (A * max U 1) (A * W * max U 1) = max 1 W * (A * max U 1) := by
    rw [max_mul_of_nonneg _ _ (mul_nonneg h1 h3)]
    congr 1 <;> ring
  rw [e1, e2, e3, max_comm 1 W]
  ring

variable [MeasurableSpace K] [BorelSpace K]

theorem hom_rmj_max_measurable : Measurable (homRmjMax (K := K)) := by
  have h (i j : Fin 2) : Measurable fun M : HomOhcQuadric K => homLmjAbs (M.1 i j) :=
    hom_lmj_abs_measurable.comp (hom_rmj_entry i j)
  exact ((h 0 0).max (h 0 1)).max ((h 1 0).max (h 1 1))

theorem hom_rmj_chart_measurable : Measurable (homRmjChart (K := K)) := by
  classical
  refine hom_rmj_measurable_quadric fun i j => ?_
  have h1 : (fun p : K × K => (homRmjChart p).1 i j) = fun p => if p.1 = p.2 then
      (homOhcBase K).pt.1 i j else (!![(p.1 - p.2)⁻¹ * p.1, (p.1 - p.2)⁻¹;
        -((p.1 - p.2)⁻¹ * p.2 * p.1), -((p.1 - p.2)⁻¹ * p.2)] : Matrix _ _ K) i j := by
    funext p
    by_cases h : p.1 = p.2
    · simp [homRmjChart, h]
    · rw [hom_rmj_chart_val h, if_neg h]
  rw [h1]
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

variable (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The diagonal has measure zero. -/
theorem hom_rmj_diagonal_null : (μ.prod μ) {p | p.1 = p.2} = 0 := by
  rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
  refine Eventually.of_forall fun u => ?_
  have h : Prod.mk u ⁻¹' {p : K × K | p.1 = p.2} = {u} := by ext w; simp [eq_comm]
  show μ (Prod.mk u ⁻¹' {p : K × K | p.1 = p.2}) = 0
  rw [h]
  exact measure_singleton u

/-- The top tangent vectors on the quadric, with the metric of 𝒪(2, 2).

A pair (M, s) stands for s ω^∨ at M, where ω^∨ is dual to the invariant form
(u − w)⁻² du ∧ dw. So SL₂ acts on M only, and the frame ∂_u ∧ ∂_w is (u − w)⁻² ω^∨. The norm is
‖s ω^∨‖ = |s| (max |M_ij|)⁻², which is the norm with
‖∂_u ∧ ∂_w‖ = max(|u|, 1)⁻² max(|w|, 1)⁻² (`hom_rmj_frame_norm`). The change of variables is that of
the two Möbius maps. -/
noncomputable def homRmjFrames : HomLmjFrames
    (fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g) (μ.prod μ)
    (HomOhcQuadric K × Kˣ) :=
  { p := fun m => m.1
    r := fun m g => (m.1 <• g, m.2)
    N := fun m => homLmjAbs (m.2 : K) * (homRmjMax m.1 ^ 2)⁻¹
    base := ((homOhcBase K).pt, 1)
    t := fun g M => M <• g
    ratio := fun g M => (homRmjMax M / homRmjMax (M <• g)) ^ 2
    e := homRmjChart
    s := fun p => (homRmjChart p, homRmjScale p)
    good := homRmjGood
    τ := homRmjMove
    J := fun g p => homLmjAbs (((p.1 * g.1 0 1 + g.1 1 1) ^ 2)⁻¹) *
      homLmjAbs (((p.2 * g.1 0 1 + g.1 1 1) ^ 2)⁻¹)
    one := fun m => Prod.ext (one_smul _ _) rfl
    mul := fun m g g' => Prod.ext (by
      show m.1 <• (g * g') = (m.1 <• g) <• g'
      rw [op_mul, MulAction.mul_smul]) rfl
    pos := fun m => mul_pos (hom_lmj_abs_pos m.2.ne_zero)
      (inv_pos.mpr (pow_pos (hom_rmj_max_pos _) 2))
    surjective := fun M => ⟨(M, 1), rfl⟩
    base_act := fun _ => rfl
    p_act := fun _ _ => rfl
    ratio_norm := fun m g => by
      have h1 := (hom_rmj_max_pos m.1).ne'
      have h2 := (hom_rmj_max_pos (m.1 <• g)).ne'
      field_simp
      ring
    frame := fun _ => rfl
    measurable_t := hom_rmj_act_measurable
    measurable_ratio := fun g => (hom_rmj_max_measurable.div
      (hom_rmj_max_measurable.comp (hom_rmj_act_measurable g))).pow_const 2
    measurable_e := hom_rmj_chart_measurable
    measurable_norm := by
      classical
      have h1 : (fun p : K × K => homLmjAbs (homRmjScale p : K)) =
          fun p => if p.1 = p.2 then 1 else homLmjAbs ((p.1 - p.2)⁻¹ ^ 2) := by
        funext p
        by_cases h : p.1 = p.2
        · simp [homRmjScale, h]
        · rw [hom_rmj_scale h, if_neg h]
      have h2 : Measurable fun p : K × K => homLmjAbs (homRmjScale p : K) := by
        rw [h1]
        exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
          measurable_const (hom_lmj_abs_measurable.comp (by fun_prop))
      exact h2.mul ((hom_rmj_max_measurable.comp hom_rmj_chart_measurable).pow_const 2).inv
    measurable_good := fun g => by
      refine (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
        (MeasurableSet.inter ?_ ?_)
      · exact (measurableSet_singleton (0 : K)).compl.preimage
          (by fun_prop : Measurable fun p : K × K => p.1 * g.1 0 1 + g.1 1 1)
      · exact (measurableSet_singleton (0 : K)).compl.preimage
          (by fun_prop : Measurable fun p : K × K => p.2 * g.1 0 1 + g.1 1 1)
    null := fun g => by
      have h1 : μ {u | u * g.1 0 1 + g.1 1 1 ≠ 0}ᶜ = 0 :=
        (homLmjFrames (hom_lmj_max_norm (K := K)) μ).null g
      refine measure_mono_null (t := {p | p.1 = p.2} ∪
        ({u | u * g.1 0 1 + g.1 1 1 ≠ 0}ᶜ ×ˢ univ ∪ univ ×ˢ {u | u * g.1 0 1 + g.1 1 1 ≠ 0}ᶜ))
        (fun p hp => ?_) (measure_union_null (hom_rmj_diagonal_null μ) (measure_union_null ?_ ?_))
      · by_contra h2
        simp only [mem_union, mem_setOf_eq, mem_prod, mem_compl_iff, mem_univ, and_true, true_and,
          not_or, not_not] at h2
        exact hp ⟨h2.1, h2.2.1, h2.2.2⟩
      · rw [Measure.prod_prod, h1, zero_mul]
      · rw [Measure.prod_prod, h1, mul_zero]
    chart := fun g p hp => hom_rmj_chart_move hp
    tangent := fun g p hp g' => by
      have h1 : homRmjChart p <• (g * g') = homRmjChart (homRmjMove g p) <• g' := by
        rw [hom_rmj_chart_move hp, op_mul, MulAction.mul_smul]
      rw [h1, hom_rmj_scale hp.1, hom_rmj_scale (hom_rmj_move_ne hp), hom_rmj_move_sub hp,
        ← mul_assoc]
      congr 1
      rw [← map_mul, ← map_mul]
      congr 1
      have h2 := hp.2.1
      have h3 := hp.2.2
      have h4 := inv_ne_zero (sub_ne_zero.mpr hp.1)
      generalize (p.1 - p.2)⁻¹ = α at h4 ⊢
      field_simp
      ring
    change := fun g f hf => by
      let B : Set K := {u | u * g.1 0 1 + g.1 1 1 ≠ 0}
      let j : K → ℝ≥0∞ := fun u => ENNReal.ofReal (homLmjAbs (((u * g.1 0 1 + g.1 1 1) ^ 2)⁻¹))
      let τ : K → K := fun u => (u * g.1 0 0 + g.1 1 0) / (u * g.1 0 1 + g.1 1 1)
      have hj : Measurable j := (hom_lmj_abs_measurable.comp (by fun_prop)).ennreal_ofReal
      have hτ : Measurable τ := by fun_prop
      have hF : Measurable fun u => ∫⁻ w, f (u, w) ∂μ := hf.lintegral_prod_right'
      have h1 : homRmjGood g =ᵐ[μ.prod μ] B ×ˢ B := by
        refine eventuallyEq_set.mpr ?_
        filter_upwards [show ∀ᵐ p ∂μ.prod μ, ¬ p.1 = p.2 from
          measure_mono_null (fun p hp => not_not.mp hp) (hom_rmj_diagonal_null μ)] with p hp
        exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      rw [setLIntegral_congr h1, ← Measure.prod_restrict]
      have h2 : ∀ p : K × K, ENNReal.ofReal (homLmjAbs (((p.1 * g.1 0 1 + g.1 1 1) ^ 2)⁻¹) *
          homLmjAbs (((p.2 * g.1 0 1 + g.1 1 1) ^ 2)⁻¹)) * f (homRmjMove g p) =
            j p.1 * (j p.2 * f (τ p.1, τ p.2)) := fun p => by
        rw [ENNReal.ofReal_mul (hom_lmj_abs_nonneg _), mul_assoc]
        rfl
      simp only [h2]
      have h3 : Measurable fun p : K × K => j p.2 * f (τ p.1, τ p.2) :=
        (hj.comp measurable_snd).mul (hf.comp ((hτ.comp measurable_fst).prodMk
          (hτ.comp measurable_snd)))
      have h5 : Measurable fun p : K × K => j p.1 * (j p.2 * f (τ p.1, τ p.2)) :=
        (hj.comp measurable_fst).mul h3
      rw [lintegral_prod _ h5.aemeasurable, lintegral_prod _ hf.aemeasurable]
      have h4 (u : K) : ∫⁻ w in B, j u * (j w * f (τ u, τ w)) ∂μ =
          j u * ∫⁻ w, f (τ u, w) ∂μ := by
        have h6 : Measurable fun w => j w * f (τ u, τ w) :=
          hj.mul (hf.comp (measurable_const.prodMk hτ))
        rw [lintegral_const_mul _ h6]
        congr 1
        exact hom_lmj_moebius μ (hom_lmj_det g) (fun w => f (τ u, w))
          (hf.comp measurable_prodMk_left)
      simp only [h4]
      exact hom_lmj_moebius μ (hom_lmj_det g) _ hF }

/-- ‖∂_u ∧ ∂_w‖ = max(|u|, 1)⁻² max(|w|, 1)⁻², the product of the metrics of the two lines. -/
theorem hom_rmj_frame_norm {p : K × K} (h : p.1 ≠ p.2) :
    (homRmjFrames μ).N ((homRmjFrames μ).s p) =
      (homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹ := by
  show homLmjAbs (homRmjScale p : K) * (homRmjMax (homRmjChart p) ^ 2)⁻¹ = _
  have h1 := (hom_lmj_abs_pos (inv_ne_zero (sub_ne_zero.mpr h))).ne'
  have h2 := ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne p.1)).ne'
  have h3 := ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne p.2)).ne'
  rw [hom_rmj_scale h, hom_rmj_max_chart h, map_pow]
  generalize homLmjAbs (p.1 - p.2)⁻¹ = A at h1 ⊢
  field_simp
  ring

/-- The metric measure on the quadric at one place, TeX 1191–1197 for the metric of 𝒪(2, 2):
max(|u|, 1)⁻² max(|w|, 1)⁻² du dw in the coordinates (u, w). -/
noncomputable def homRmjQuadric : Measure (HomOhcQuadric K) :=
  ((μ.prod μ).withDensity fun p => ENNReal.ofReal
    ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹)).map homRmjChart

/-- The metric measure is the one defined by the frames. -/
theorem hom_rmj_quadric_frames : (homRmjFrames μ).measure = homRmjQuadric μ := by
  have h1 : (fun p => ENNReal.ofReal ((homRmjFrames μ).N ((homRmjFrames μ).s p))) =ᵐ[μ.prod μ]
      fun p => ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹) := by
    filter_upwards [show ∀ᵐ p ∂μ.prod μ, ¬ p.1 = p.2 from
      measure_mono_null (fun p hp => not_not.mp hp) (hom_rmj_diagonal_null μ)] with p hp
    rw [hom_rmj_frame_norm μ hp]
  exact congrArg (Measure.map _) (withDensity_congr_ae h1)

theorem hom_rmj_base_surjective {k : Type*} [Field k] :
    Function.Surjective fun g : SpecialLinearGroup (Fin 2) k => (homOhcBase k).pt <• g :=
  hom_qoh_transitive

/-- **The law at one place for the quadric T\SL₂**, over every locally compact nontrivially normed
field. The exponent is 2 log max |(z₀·g)_ij|, twice the local term of the boundary coordinate u. No
hypothesis on measures is left. -/
theorem hom_rmj_quadric_metric :
    HomRhdMetric (fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g)
      (fun g => 2 * Real.log (homRmjMax ((homOhcBase K).pt <• g))) (homRmjQuadric μ) := by
  have h1 := hom_lmj_metric (homRmjFrames μ) (by
    rw [hom_rmj_base_surjective.range_eq]; exact MeasurableSet.univ)
  have h2 : (homRmjFrames μ).height =
      fun g => 2 * Real.log (homRmjMax ((homOhcBase K).pt <• g)) := by
    funext g
    show -Real.log (homLmjAbs (((1 : Kˣ)) : K) * (homRmjMax ((homOhcBase K).pt <• g) ^ 2)⁻¹) = _
    rw [Units.val_one, map_one, one_mul, Real.log_inv, Real.log_pow, neg_neg]
    norm_num
  rwa [hom_rmj_quadric_frames, h2] at h1

end Quadric

/-! ### The mass of the metric measure -/

section Mass

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- An element of norm less than one has |a| < 1. -/
theorem hom_rmj_abs_lt_one {a : K} (h : ‖a‖ < 1) : homLmjAbs a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have h1 : 1 < homLmjAbs a⁻¹ := hom_lmj_abs_one_lt (by
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr ha)).mpr h)
  rw [map_inv₀] at h1
  exact (one_lt_inv₀ (hom_lmj_abs_pos ha)).mp h1

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

theorem hom_rmj_line_measurable :
    Measurable fun u : K => ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) :=
  (((hom_lmj_max_norm (K := K)).measurable.comp
    (measurable_id.prodMk measurable_const)).pow_const 2).inv.ennreal_ofReal

/-- The metric measure max(|u|, 1)⁻² du of the projective line is finite. The part |u| > 1 is
compared with |u| < 1 by u ↦ −1/u. -/
theorem hom_rmj_line_finite : ∫⁻ u, ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ∂μ ≠ ∞ := by
  let f : K → ℝ≥0∞ := (Metric.closedBall (0 : K) 1).indicator 1
  have hfm : Measurable f := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have h1 := hom_lmj_moebius μ (a := (0 : K)) (b := 1) (c := -1) (d := 0) (by ring) f hfm
  have h2 : ∫⁻ u, f u ∂μ = μ (Metric.closedBall 0 1) :=
    lintegral_indicator_one Metric.isClosed_closedBall.measurableSet
  have hB : MeasurableSet {u : K | u * 1 + 0 ≠ 0} :=
    (measurableSet_singleton (0 : K)).compl.preimage
      (by fun_prop : Measurable fun u : K => u * 1 + 0)
  rw [← lintegral_indicator hB] at h1
  have h3 (u : K) : ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ≤ f u +
      {u : K | u * 1 + 0 ≠ 0}.indicator (fun u => ENNReal.ofReal (homLmjAbs (((u * 1 + 0) ^ 2)⁻¹)) *
        f ((u * 0 + -1) / (u * 1 + 0))) u := by
    by_cases hu : ‖u‖ ≤ 1
    · have h4 : f u = 1 := by simp [f, hu]
      refine le_add_right (h4 ▸ ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ ?_)))
      simp [homLmjMax]
    · have h5 : 1 < ‖u‖ := not_le.mp hu
      have h6 : u ≠ 0 := norm_pos_iff.mp (one_pos.trans h5)
      have h7 : f ((u * 0 + -1) / (u * 1 + 0)) = 1 := by
        have h8 : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h5.le
        have h9 : (u * 0 + -1) / (u * 1 + 0) ∈ Metric.closedBall (0 : K) 1 := by
          simpa [neg_div] using h8
        exact indicator_of_mem h9 _
      rw [indicator_of_mem (by simpa using h6), h7, mul_one]
      refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
      rw [map_inv₀, map_pow, mul_one, add_zero]
      exact inv_anti₀ (pow_pos (hom_lmj_abs_pos h6) 2)
        (pow_le_pow_left₀ (hom_lmj_abs_nonneg u) (le_max_left _ _) 2)
  refine ((lintegral_mono h3).trans_lt ?_).ne
  rw [lintegral_add_left hfm, h1, h2]
  exact ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, measure_closedBall_lt_top⟩

/-- The metric measure on the quadric is finite, as the restriction of a measure on ℙ¹ × ℙ¹. -/
instance homRmjQuadricFinite : IsFiniteMeasure (homRmjQuadric μ) := by
  have h1 : ∫⁻ p : K × K, ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹ *
      (homLmjMax (p.2, 1) ^ 2)⁻¹) ∂μ.prod μ ≠ ∞ := by
    have h2 (p : K × K) : ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹ *
        (homLmjMax (p.2, 1) ^ 2)⁻¹) = ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹) *
          ENNReal.ofReal ((homLmjMax (p.2, 1) ^ 2)⁻¹) :=
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
    simp only [h2]
    have h3 := lintegral_prod_mul (μ := μ) (ν := μ)
      (hom_rmj_line_measurable (K := K)).aemeasurable
      (hom_rmj_line_measurable (K := K)).aemeasurable
    rw [h3]
    exact ENNReal.mul_ne_top (hom_rmj_line_finite μ) (hom_rmj_line_finite μ)
  haveI := isFiniteMeasure_withDensity h1
  unfold homRmjQuadric
  infer_instance

/-- A set that contains the points with coordinates in a set of positive measure has positive
metric measure. -/
theorem hom_rmj_quadric_ne_zero {A : Set (K × K)} {B : Set (HomOhcQuadric K)}
    (hB : MeasurableSet B) (hA : (μ.prod μ) A ≠ 0) (h : ∀ p ∈ A, p.1 ≠ p.2 → homRmjChart p ∈ B) :
    homRmjQuadric μ B ≠ 0 := by
  intro h0
  rw [homRmjQuadric, Measure.map_apply hom_rmj_chart_measurable hB] at h0
  have hm : Measurable fun p : K × K => ENNReal.ofReal
      ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹) := by
    have h1 : Measurable fun u : K => homLmjMax (u, 1) :=
      (hom_lmj_max_norm (K := K)).measurable.comp (measurable_id.prodMk measurable_const)
    exact (((h1.comp measurable_fst).pow_const 2).inv.mul
      ((h1.comp measurable_snd).pow_const 2).inv).ennreal_ofReal
  have h1 := withDensity_absolutelyContinuous' (μ := μ.prod μ) hm.aemeasurable
    (Eventually.of_forall fun p => (ENNReal.ofReal_pos.mpr (mul_pos
      (inv_pos.mpr (pow_pos ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne _)) 2))
      (inv_pos.mpr (pow_pos ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne _)) 2)))).ne') h0
  refine hA (measure_mono_null (fun p hp => ?_) (measure_union_null h1 (hom_rmj_diagonal_null μ)))
  by_cases h2 : p.1 = p.2
  · exact Or.inr h2
  · exact Or.inl (h p hp h2)

/-- The integral points form a measurable set. -/
theorem hom_rmj_integral_measurable :
    MeasurableSet {M : HomOhcQuadric K | HomOhcIntegral homLmjAbs M.1} := by
  simp only [HomOhcIntegral, setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (hom_lmj_abs_measurable.comp (hom_rmj_entry i j)) measurable_const

/-- At a nonarchimedean place the integral points have positive measure: they contain the points
with |u| < 1 and |w − 1| < 1. -/
theorem hom_rmj_integral_ne_zero
    (hu : ∀ x y : K, homLmjAbs (x + y) ≤ max (homLmjAbs x) (homLmjAbs y)) :
    homRmjQuadric μ {M | HomOhcIntegral homLmjAbs M.1} ≠ 0 := by
  refine hom_rmj_quadric_ne_zero μ hom_rmj_integral_measurable
    (A := Metric.ball 0 1 ×ˢ Metric.ball 1 1) ?_ fun p hp h => ?_
  · rw [Measure.prod_prod]
    exact mul_ne_zero (Metric.measure_ball_pos μ _ one_pos).ne'
      (Metric.measure_ball_pos μ _ one_pos).ne'
  · have hn := hom_ohc_abs_neg (hom_lmj_abs_nonneg (K := K))
    have h1 : homLmjAbs p.1 < 1 := hom_rmj_abs_lt_one (by simpa using hp.1)
    have h2 : homLmjAbs (p.2 - 1) < 1 := hom_rmj_abs_lt_one (by
      simpa [dist_eq_norm] using hp.2)
    have h3 : homLmjAbs p.2 ≤ 1 := by
      have := hu (p.2 - 1) 1
      rw [sub_add_cancel, map_one] at this
      exact this.trans (max_le h2.le le_rfl)
    have h4 : 1 ≤ homLmjAbs (p.1 - p.2) := by
      have h5 : homLmjAbs (p.1 - (p.2 - 1)) < 1 := by
        rw [sub_eq_add_neg]
        exact (hu _ _).trans_lt (max_lt h1 (by rwa [hn]))
      by_contra! h6
      have h7 := hu (p.1 - (p.2 - 1)) (-(p.1 - p.2))
      rw [hn, show p.1 - (p.2 - 1) + -(p.1 - p.2) = 1 by ring, map_one] at h7
      exact h7.not_lt (max_lt h5 h6)
    have h5 : homLmjAbs (p.1 - p.2)⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h4
    have h0 := hom_lmj_abs_nonneg (K := K)
    show HomOhcIntegral homLmjAbs (homRmjChart p).1
    rw [hom_rmj_chart_val h]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [of_apply, cons_val_zero, cons_val_one, cons_val',
      cons_val_fin_one, empty_val', head_cons, head_fin_const, hn, map_mul, Fin.zero_eta,
      Fin.mk_one]
    · exact mul_le_one₀ h5 (h0 _) h1.le
    · exact h5
    · exact mul_le_one₀ (mul_le_one₀ h5 (h0 _) h3) (h0 _) h1.le
    · exact mul_le_one₀ h5 (h0 _) h3

/-- There are x ∈ SL₂(K) and a set of positive measure on which max |M_ij| changes under
M ↦ M·x⁻¹. So the density of the image of the metric measure under x is not one there. -/
theorem hom_rmj_test_set : ∃ (x : SpecialLinearGroup (Fin 2) K) (A : Set (HomOhcQuadric K)),
    MeasurableSet A ∧ homRmjQuadric μ A ≠ 0 ∧ ∀ M ∈ A, homRmjMax (M <• x⁻¹) ≠ homRmjMax M := by
  obtain ⟨s, hs⟩ := NormedField.exists_one_lt_norm K
  have hs0 : s ≠ 0 := norm_pos_iff.mp (one_pos.trans hs)
  let g := homLmjDiag (inv_ne_zero hs0)
  refine ⟨g⁻¹, {M | homRmjMax (M <• g⁻¹⁻¹) ≠ homRmjMax M},
    (measurableSet_eq_fun (hom_rmj_max_measurable.comp (hom_rmj_act_measurable _))
      hom_rmj_max_measurable).compl, ?_, fun M hM => hM⟩
  refine hom_rmj_quadric_ne_zero μ (measurableSet_eq_fun (hom_rmj_max_measurable.comp
    (hom_rmj_act_measurable _)) hom_rmj_max_measurable).compl
    (A := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) ?_ fun p hp h => ?_
  · rw [Measure.prod_prod]
    exact mul_ne_zero (Metric.measure_closedBall_pos μ _ one_pos).ne'
      (Metric.measure_closedBall_pos μ _ one_pos).ne'
  · have h1 : homLmjMax (p.1, 1) = 1 := by
      have := hom_lmj_abs_le_one.mpr (by simpa using hp.1 : ‖p.1‖ ≤ 1)
      simpa [homLmjMax] using this
    have h2 : homLmjMax (p.2, 1) = 1 := by
      have := hom_lmj_abs_le_one.mpr (by simpa using hp.2 : ‖p.2‖ ≤ 1)
      simpa [homLmjMax] using this
    have h3 := hom_lmj_abs_pos (inv_ne_zero (sub_ne_zero.mpr h))
    have h4 := hom_lmj_abs_one_lt hs
    have h5 : (homRmjChart p <• g).1 0 1 = s * (p.1 - p.2)⁻¹ * s := by
      rw [hom_rmj_act_entry, hom_rmj_chart_val h]
      simp [g, homLmjDiag]
    have h6 := hom_ohc_entry_le (a := homLmjAbs) (homRmjChart p <• g).1 0 1
    rw [h5, map_mul, map_mul] at h6
    show homRmjMax (homRmjChart p <• g⁻¹⁻¹) ≠ homRmjMax (homRmjChart p)
    rw [inv_inv, hom_rmj_max_chart h, h1, h2, one_mul, one_mul]
    refine ((lt_mul_of_one_lt_right h3 h4).trans_le ?_).ne'
    refine le_trans ?_ h6
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h3.le h4.le) (by linarith)

end Mass

/-! ### Two places: each density occurs once, with the exponent +c_v -/

section Weights

open Matrix MulOpposite
open scoped RightActions

variable {I : Type*} [Fintype I] {K : I → Type*} [∀ v, NontriviallyNormedField (K v)]
  [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
  (μ : ∀ v, Measure (K v)) [∀ v, (μ v).IsAddHaarMeasure]

/-- **Test of the sign and of the normalization.** For the quadric over a finite set of places, let
c_v be the exponent of the place v. The product of the metric measures satisfies the law with the
exponent ∑ n_v c_v only if every n_v is one. So no local density can be omitted, counted twice or
inverted. -/
theorem hom_rmj_weights (n : I → ℝ) :
    HomRhdMetric (fun (g : ∀ v, SpecialLinearGroup (Fin 2) (K v)) v => (homOhcBase (K v)).pt <• g v)
      (fun g => ∑ v, n v * (2 * Real.log (homRmjMax ((homOhcBase (K v)).pt <• g v))))
      (Measure.pi fun v => homRmjQuadric (μ v)) ↔ ∀ v, n v = 1 := by
  classical
  have h0 := hom_rmj_pi fun v => hom_rmj_quadric_metric (μ v)
  constructor
  · intro h v₀
    obtain ⟨x, A, hA, hA0, hx⟩ := hom_rmj_test_set (μ v₀)
    obtain ⟨t, j, ht, hj, hat, hjc, hm⟩ := h (Pi.mulSingle v₀ x)
    obtain ⟨t', j', ht', hj', hat', hjc', hm'⟩ := h0 (Pi.mulSingle v₀ x)
    have hs : Function.Surjective fun (g : ∀ v, SpecialLinearGroup (Fin 2) (K v)) v =>
        (homOhcBase (K v)).pt <• g v := fun y => by
      choose g hg using fun v => hom_rmj_base_surjective (y v)
      exact ⟨g, funext hg⟩
    have h1 : t = t' := funext fun y => by
      obtain ⟨g, rfl⟩ := hs y
      rw [← hat, ← hat']
    rw [hs.range_eq, Measure.restrict_univ] at hm hm'
    have hfin : ∫⁻ y, ENNReal.ofReal (Real.exp (j y)) ∂Measure.pi (fun v => homRmjQuadric (μ v)) ≠
        ∞ := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hm]
      exact measure_ne_top _ _
    have h2 := (withDensity_eq_iff hj.exp.ennreal_ofReal.aemeasurable
      hj'.exp.ennreal_ofReal.aemeasurable hfin).mp (by rw [← hm, ← hm', h1])
    have h3 : Measure.pi (fun v => homRmjQuadric (μ v)) {y | y v₀ ∈ A} ≠ 0 := by
      have h4 : {y : ∀ v, HomOhcQuadric (K v) | y v₀ ∈ A} =
          univ.pi (Function.update (fun _ => univ) v₀ A) := by
        ext y
        simp only [mem_setOf_eq, Set.mem_pi, mem_univ, true_implies]
        constructor
        · intro hy v
          by_cases hv : v = v₀
          · subst hv; simpa using hy
          · simp [hv]
        · intro hy; simpa using hy v₀
      rw [h4, Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
      by_cases hv : v = v₀
      · subst hv; simpa using hA0
      · obtain ⟨_, B, -, hB, -⟩ := hom_rmj_test_set (μ v)
        simp only [Function.update_of_ne hv]
        exact fun h5 => hB (measure_mono_null (subset_univ _) h5)
    obtain ⟨y, hy, hyA⟩ : ∃ y : ∀ v, HomOhcQuadric (K v),
        ENNReal.ofReal (Real.exp (j y)) = ENNReal.ofReal (Real.exp (j' y)) ∧ y v₀ ∈ A := by
      by_contra! h4
      exact h3 (measure_mono_null (fun y hyA hy => h4 y hy hyA) h2)
    have h5 : j y = j' y := Real.exp_injective
      ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp hy)
    obtain ⟨g, rfl⟩ := hs y
    have hz (v : I) (hv : v ≠ v₀) :
        (g * (Pi.mulSingle v₀ x : ∀ v, SpecialLinearGroup (Fin 2) (K v))⁻¹) v = g v := by
      rw [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hv, inv_one, mul_one]
    have hz0 : (g * (Pi.mulSingle v₀ x : ∀ v, SpecialLinearGroup (Fin 2) (K v))⁻¹) v₀ =
        g v₀ * x⁻¹ := by
      rw [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]
    beta_reduce at hyA
    rw [hjc, hjc'] at h5
    beta_reduce at h5
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single v₀ (fun v _ hv => by rw [hz v hv, sub_self]) (by simp),
      Finset.sum_eq_single v₀ (fun v _ hv => by rw [hz v hv, sub_self]) (by simp), hz0,
      op_mul, MulAction.mul_smul, ← mul_sub] at h5
    have h6 := hx _ hyA
    have h7 : 2 * Real.log (homRmjMax ((homOhcBase (K v₀)).pt <• g v₀)) -
        2 * Real.log (homRmjMax (((homOhcBase (K v₀)).pt <• g v₀) <• x⁻¹)) ≠ 0 := fun h8 =>
      h6 (Real.log_injOn_pos (hom_rmj_max_pos _) (hom_rmj_max_pos _) (by linarith)).symm
    exact mul_right_cancel₀ h7 (h5.trans (one_mul _).symm)
  · intro h
    simpa only [h, one_mul] using h0

end Weights

/-- The test for two places, which may have different completions. The law holds for c₀ + c₁. It
fails if the second density is counted twice, if it is omitted, and if the sign is reversed. -/
theorem hom_rmj_two_places {K : Fin 2 → Type*} [∀ v, NontriviallyNormedField (K v)]
    [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
    (μ : ∀ v, Measure (K v)) [∀ v, (μ v).IsAddHaarMeasure] :
    let law := fun n : Fin 2 → ℝ => HomRhdMetric
      (fun (g : ∀ v, Matrix.SpecialLinearGroup (Fin 2) (K v)) v =>
        MulOpposite.op (g v) • (homOhcBase (K v)).pt)
      (fun g => ∑ v, n v *
        (2 * Real.log (homRmjMax (MulOpposite.op (g v) • (homOhcBase (K v)).pt))))
      (Measure.pi fun v => homRmjQuadric (μ v))
    law ![1, 1] ∧ ¬ law ![1, 2] ∧ ¬ law ![1, 0] ∧ ¬ law ![-1, -1] := by
  intro law
  have h (n : Fin 2 → ℝ) : law n ↔ ∀ v, n v = 1 := hom_rmj_weights μ n
  simp only [h, Fin.forall_fin_two]
  norm_num

/-! ### The normalized absolute values of a number field -/

section Absolute

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- If the unit ball is the disjoint union of q translates of the ball of radius ‖π‖ = q⁻¹, and π
generates the group of values, then the factor by which multiplication changes additive Haar
measure is the norm. -/
theorem hom_rmj_abs_digits {k : Type*} [Fintype k] {π : K} (t : k → K)
    (h1 : ∀ x, ‖x‖ ≤ 1 ↔ ∃ i, ‖x - t i‖ ≤ ‖π‖)
    (h2 : ∀ x i j, ‖x - t i‖ ≤ ‖π‖ → ‖x - t j‖ ≤ ‖π‖ → i = j)
    (hq : ‖π‖ = (Fintype.card k : ℝ)⁻¹) (h3 : ∀ a : K, a ≠ 0 → ∃ m : ℤ, ‖a‖ = ‖π‖ ^ m) (a : K) :
    homLmjAbs a = ‖a‖ := by
  borelize K
  let m : Measure K := Measure.addHaar
  have h4 : Metric.closedBall (0 : K) 1 = ⋃ i, Metric.closedBall (t i) ‖π‖ := by
    ext x
    simp only [mem_iUnion, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact h1 x
  have h5 (i : k) : m (Metric.closedBall (t i) ‖π‖) = m (Metric.closedBall 0 ‖π‖) := by
    rw [← measure_preimage_add m (-t i) (Metric.closedBall 0 ‖π‖)]
    congr 1
    ext x
    simp [dist_eq_norm, neg_add_eq_sub]
  have hc0 : m (Metric.closedBall (0 : K) 1) ≠ 0 := (Metric.measure_closedBall_pos m _ one_pos).ne'
  have hc1 : m (Metric.closedBall (0 : K) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  have h6 : (1 : ℝ≥0∞) = Fintype.card k * ENNReal.ofReal (homLmjAbs π) := by
    have h7 : m (Metric.closedBall (0 : K) 1) =
        Fintype.card k * (ENNReal.ofReal (homLmjAbs π) * m (Metric.closedBall 0 1)) := by
      conv_lhs => rw [h4, measure_iUnion (fun i j hij => disjoint_left.mpr fun x hi hj => hij
        (h2 x i j (by simpa [dist_eq_norm] using hi) (by simpa [dist_eq_norm] using hj)))
        fun i => Metric.isClosed_closedBall.measurableSet]
      rw [tsum_fintype, Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hom_lmj_abs_ball]
    rw [← mul_assoc] at h7
    have h8 := (ENNReal.mul_left_inj hc0 hc1).mp ((one_mul _).trans h7)
    exact h8
  have h7 : homLmjAbs π = ‖π‖ := by
    rw [hq]
    have h8 : (Fintype.card k : ℝ) * homLmjAbs π = 1 := by
      have := congrArg ENNReal.toReal h6
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hom_lmj_abs_nonneg π), ENNReal.toReal_natCast,
        ENNReal.toReal_one] at this
      exact this.symm
    exact eq_inv_of_mul_eq_one_right h8
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨n, hn⟩ := h3 a ha
  have h8 : ‖a‖ = ‖π ^ n‖ := by rw [norm_zpow, hn]
  rw [le_antisymm (hom_lmj_abs_mono h8.le) (hom_lmj_abs_mono h8.ge), map_zpow₀, h7, hn]

/-- If K is isometric to a real normed space of dimension n, as an additive group, then the
factor is the n-th power of the norm. -/
theorem hom_rmj_abs_isometry {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (e : K ≃+ L) (he : Isometry e) (a : K) :
    homLmjAbs a = ‖a‖ ^ Module.finrank ℝ L := by
  borelize K
  borelize L
  let m : Measure K := Measure.addHaar
  have hs : Continuous e.symm := (he.right_inv e.apply_symm_apply).continuous
  haveI : (m.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map m he.continuous hs
  have h1 (r : ℝ) : m.map e (Metric.closedBall 0 r) = m (Metric.closedBall 0 r) := by
    rw [Measure.map_apply he.continuous.measurable Metric.isClosed_closedBall.measurableSet]
    congr 1
    ext x
    have h2 : ‖e x‖ = ‖x‖ := by simpa using he.dist_eq x 0
    simp [h2]
  have h2 := Measure.addHaar_closedBall' (m.map e) 0 (norm_nonneg a)
  rw [h1, h1, hom_lmj_abs_ball, ENNReal.mul_left_inj
    (Metric.measure_closedBall_pos m _ one_pos).ne' measure_closedBall_lt_top.ne] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (hom_lmj_abs_nonneg a) (pow_nonneg (norm_nonneg a) _)).mp h2

end Absolute

section NumberField

open NumberField IsDedekindDomain IsLocalRing

/-- The completions of a number field at the finite places are locally compact. -/
instance homRmjFiniteProper {F : Type*} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    @ProperSpace (w.adicCompletion F) (Valued.toNontriviallyNormedField
      (L := w.adicCompletion F)
      (Γ₀ := WithZero (Multiplicative ℤ))).toNormedField.toMetricSpace.toPseudoMetricSpace := by
  letI := Valued.toNontriviallyNormedField (L := w.adicCompletion F)
    (Γ₀ := WithZero (Multiplicative ℤ))
  haveI := place_integer_compact w
  have h1 : IsCompact (Metric.closedBall (0 : w.adicCompletion F) 1) := by
    rw [← place_integer_ball w]
    exact isCompact_range continuous_subtype_val
  haveI : LocallyCompactSpace (w.adicCompletion F) :=
    h1.locallyCompactSpace_of_mem_nhds_of_addGroup (Metric.closedBall_mem_nhds 0 one_pos)
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (w.adicCompletion F)

/-- At a finite place the norm of Mathlib, with ‖π‖ = N(v)⁻¹, is the normalized absolute value. -/
theorem hom_rmj_abs_finite {F : Type*} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (a : w.adicCompletion F) :
    @homLmjAbs (w.adicCompletion F) (Valued.toNontriviallyNormedField
      (L := w.adicCompletion F) (Γ₀ := WithZero (Multiplicative ℤ))) (homRmjFiniteProper w) a =
      ‖a‖ := by
  letI := Valued.toNontriviallyNormedField (L := w.adicCompletion F)
    (Γ₀ := WithZero (Multiplicative ℤ))
  letI := placeResidueFintype w
  obtain ⟨π, hπ0, hk, hv⟩ := place_uniformizer_valuation w
  have hπ := place_uniformizer_norm w hv
  have hπ0' : (π : w.adicCompletion F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hr := residue_surjective (R := w.adicCompletionIntegers F)
  choose t ht using hr
  have hint (x : w.adicCompletion F) : ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers F :=
    Valued.toNormedField.norm_le_one_iff.trans
      (HeightOneSpectrum.mem_adicCompletionIntegers _ F w).symm
  have hπ1 : ‖(π : w.adicCompletion F)‖ ≤ 1 := (hint _).mpr π.2
  have hdiv (x : w.adicCompletionIntegers F) :
      ‖(x : w.adicCompletion F)‖ ≤ ‖(π : w.adicCompletion F)‖ ↔ residue _ x = 0 := by
    rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
    constructor
    · intro h
      have h1 : (x : w.adicCompletion F) / π ∈ w.adicCompletionIntegers F := (hint _).mp (by
        rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
      exact ⟨⟨_, h1⟩, Subtype.ext (mul_div_cancel₀ _ hπ0').symm⟩
    · rintro ⟨y, rfl⟩
      show ‖(π : w.adicCompletion F) * y‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hint _).mpr y.2)
  have hcoset (x : w.adicCompletion F) (hx : x ∈ w.adicCompletionIntegers F) (i) :
      ‖x - (t i : w.adicCompletion F)‖ ≤ ‖(π : w.adicCompletion F)‖ ↔ residue _ ⟨x, hx⟩ = i := by
    have h1 := hdiv (⟨x, hx⟩ - t i)
    rw [map_sub, ht, sub_eq_zero] at h1
    rw [← h1]
    exact Iff.rfl
  have hin (x : w.adicCompletion F) (i)
      (hi : ‖x - (t i : w.adicCompletion F)‖ ≤ ‖(π : w.adicCompletion F)‖) :
      x ∈ w.adicCompletionIntegers F := by
    have h1 := add_mem ((hint _).mp (hi.trans hπ1)) (t i).2
    rwa [sub_add_cancel] at h1
  refine hom_rmj_abs_digits (π := (π : w.adicCompletion F)) (fun i => (t i : w.adicCompletion F))
    (fun x => ⟨fun hx => ⟨_, (hcoset x ((hint x).mp hx) _).mpr rfl⟩,
      fun ⟨i, hi⟩ => (hint x).mpr (hin x i hi)⟩)
    (fun x i j hi hj => ((hcoset x (hin x i hi) i).mp hi).symm.trans
      ((hcoset x (hin x i hi) j).mp hj)) ?_ (fun a ha => ?_) a
  · rw [hπ, ← Nat.card_eq_fintype_card, place_residue_card]
  · have h1 : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp h1
    refine ⟨-n.toAdd, ?_⟩
    have h2 : Valued.v ((π : w.adicCompletion F) ^ (-n.toAdd)) = Valued.v a := by
      rw [map_zpow₀, hv, ← hn, ← WithZero.coe_zpow, ← ofAdd_zsmul]
      congr 1
      simp
    rw [← norm_zpow]
    show ((Valuation.RankOne.hom _ (Valued.v a) : ℝ≥0) : ℝ) =
      ((Valuation.RankOne.hom _ (Valued.v _) : ℝ≥0) : ℝ)
    rw [h2]

variable (F : Type*) [Field F] [NumberField F]

/-- The completions are nontrivially normed fields, with the norms of `homOhcCompletionField`. -/
noncomputable instance homRmjCompletionField (v : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :
    NontriviallyNormedField (HomOhcCompletion F v) :=
  { homOhcCompletionField F v with
    non_trivial := by
      rcases v with w | w
      · refine ⟨homOhcEmb F (.inl w) 2, ?_⟩
        have h1 : w (2 : F) = 2 := by rw [← w.norm_embedding_eq, map_ofNat]; norm_num
        have h2 : ‖homOhcEmb F (.inl w) 2‖ = w 2 :=
          InfinitePlace.Completion.norm_coe w ((WithAbs.equiv w.1).symm 2)
        exact (h2.trans h1).symm ▸ one_lt_two
      · exact (Valued.toNontriviallyNormedField (L := w.adicCompletion F)
          (Γ₀ := WithZero (Multiplicative ℤ))).non_trivial }

instance homRmjCompletionProper : ∀ v, ProperSpace (HomOhcCompletion F v)
  | .inl w => by
    haveI : LocallyCompactSpace (HomOhcCompletion F (.inl w)) :=
      inferInstanceAs (LocallyCompactSpace w.Completion)
    exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace
      (HomOhcCompletion F (.inl w))
  | .inr w => homRmjFiniteProper w

/-- **The normalized absolute values of the product formula are the Haar moduli**: |x| at a real
place, |x|² at a complex place, and N(v)^{−v(x)} at a finite place. -/
theorem hom_rmj_abs_number_field (v) (x : HomOhcCompletion F v) :
    homOhcAbs F v x = homLmjAbs x := by
  rcases v with w | w
  · show ‖x‖ ^ w.mult = _
    by_cases hw : w.IsReal
    · have h1 := hom_rmj_abs_isometry (K := HomOhcCompletion F (.inl w)) (L := ℝ)
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toAddEquiv
        (InfinitePlace.Completion.isometry_extensionEmbedding_of_isReal hw) x
      rw [h1, Module.finrank_self, InfinitePlace.mult, if_pos hw]
    · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
      have h1 := hom_rmj_abs_isometry (K := HomOhcCompletion F (.inl w)) (L := ℂ)
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw').toAddEquiv
        (InfinitePlace.Completion.isometry_extensionEmbedding w) x
      rw [h1, Complex.finrank_real_complex, InfinitePlace.mult, if_neg hw]
  · exact (hom_rmj_abs_finite w x).symm

instance homRmjPlacesCountable : Countable (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) := by
  haveI := countable_heightOneSpectrum F
  infer_instance

end NumberField

/-! ### The adelic quadric -/

section Adelic

open Matrix MulOpposite
open scoped RightActions

/-- The law does not change if the measure is multiplied by a constant. -/
theorem hom_rmj_smul {G Y : Type*} [Group G] [MeasurableSpace Y] {act : G → Y} {c : G → ℝ}
    {ν : Measure Y} (h : HomRhdMetric act c ν) (a : ℝ≥0∞) : HomRhdMetric act c (a • ν) := by
  intro x
  obtain ⟨t, j, ht, hj, hat, hjc, hm⟩ := h x
  refine ⟨t, j, ht, hj, hat, hjc, ?_⟩
  rw [Measure.restrict_smul, Measure.map_smul, hm, withDensity_smul_measure]

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, NontriviallyNormedField (K v)]
  [∀ v, ProperSpace (K v)] (Pl : HomOhcPlaces F K)

/-- The integral points of the quadric at v. -/
def homRmjIntegral (v : I) : Set (HomOhcQuadric (K v)) := {M | HomOhcIntegral (Pl.abs v) M.1}

/-- The integral points of SL₂ at v. -/
def homRmjUnit (v : I) : Set (SpecialLinearGroup (Fin 2) (K v)) :=
  {g | HomOhcIntegral (Pl.abs v) g.1}

omit [∀ v, ProperSpace (K v)] in
/-- The conditions at almost all places hold for the quadric. In particular an integral point is
z₀·g with g ∈ SL₂(𝒪_v): since the trace is one, a diagonal entry has absolute value one. -/
theorem hom_rmj_quadric_units : HomRmjUnits
    (fun v (g : SpecialLinearGroup (Fin 2) (K v)) => (homOhcBase (K v)).pt <• g)
    (fun v g => 2 * Real.log (homOhcMatMax (Pl.abs v) ((homOhcBase (K v)).pt <• g).1))
    (homRmjIntegral Pl) (homRmjUnit Pl) := by
  have hst : ∀ᶠ v in cofinite, ∀ M : HomOhcQuadric (K v), ∀ x ∈ homRmjUnit Pl v,
      M ∈ homRmjIntegral Pl v → M <• x ∈ homRmjIntegral Pl v := by
    filter_upwards [Pl.ultra] with v hu M x hx hM
    exact hom_ohc_integral_mul hu (Pl.nonneg v)
      (hom_ohc_integral_mul hu (Pl.nonneg v) (hom_ohc_integral_inv (Pl.nonneg v) hx) hM) hx
  have hb (v : I) : (homOhcBase (K v)).pt ∈ homRmjIntegral Pl v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [homOhcBase]
  refine ⟨hst.mono fun v h x hx => h _ x hx (hb v), ?_, hst.mono fun v h g x hx hg => ?_, ?_⟩
  · filter_upwards [Pl.ultra] with v hu M hM
    have h1 := M.2.1
    have h2 := M.2.2
    rw [trace_fin_two] at h1
    rw [det_fin_two] at h2
    have h0 := Pl.nonneg v
    have hn := hom_ohc_abs_neg h0
    by_cases h : Pl.abs v (M.1 0 0) = 1
    · have h3 : M.1 0 0 ≠ 0 := fun h4 => by simp [h4] at h
      refine ⟨⟨!![M.1 0 0, M.1 0 1; -(M.1 1 0 / M.1 0 0), 1], ?_⟩, ?_, Subtype.ext ?_⟩
      · rw [det_fin_two_of]
        field_simp
        linear_combination M.1 0 0 * h1 - h2
      · intro i j
        fin_cases i <;> fin_cases j
        · exact hM 0 0
        · exact hM 0 1
        · simpa [hn, h] using hM 1 0
        · simp
      · refine (hom_ohc_base_act _).trans ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h3]
        field_simp
        linear_combination -h2
    · have h4 : Pl.abs v (M.1 1 1) = 1 := by
        refine le_antisymm (hM 1 1) ?_
        by_contra! h5
        have h6 := hu (M.1 0 0) (M.1 1 1)
        rw [h1, map_one] at h6
        exact h6.not_lt (max_lt (lt_of_le_of_ne (hM 0 0) h) h5)
      have h3 : M.1 1 1 ≠ 0 := fun h5 => by simp [h5] at h4
      refine ⟨⟨!![M.1 1 0, M.1 1 1; -1, M.1 0 1 / M.1 1 1], ?_⟩, ?_, Subtype.ext ?_⟩
      · rw [det_fin_two_of]
        field_simp
        linear_combination M.1 1 1 * h1 - h2
      · intro i j
        fin_cases i <;> fin_cases j
        · exact hM 1 0
        · exact hM 1 1
        · simp [hn]
        · simpa [h4] using hM 0 1
      · refine (hom_ohc_base_act _).trans ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h3]
        field_simp
        linear_combination -h2
  · show (homOhcBase (K v)).pt <• (g * x) ∈ _
    rw [op_mul, MulAction.mul_smul]
    exact h _ x hx hg
  · filter_upwards [Pl.ultra] with v hu g hg
    rw [hom_ohc_matMax_one hu _ hg, Real.log_one, mul_zero]

variable [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]

/-- The σ-algebra on U(𝔸) generated by the components. -/
instance homRmjAdelicMeasurable : MeasurableSpace (HomOhcAdelicQuadric Pl) :=
  inferInstanceAs (MeasurableSpace (HomRmjSpace (homRmjIntegral Pl)))

/-- The absolute values of the product formula are the Haar moduli. For a number field this is
`hom_rmj_abs_number_field`. -/
def HomRmjModuli : Prop := ∀ v (x : K v), Pl.abs v x = homLmjAbs x

/-- M is the restricted product of the measures κ_v ν_v on U(𝔸), with ν_v the metric measure and
κ_v ∈ (0, ∞) such that κ_v ν_v(U(𝒪_v)) = 1 at almost all places. The κ_v are not the convergence
factors λ_v(P_U)⁻¹ of TeX 1205–1211, and no global constant is claimed. -/
structure HomRmjAdelic (μ : ∀ v, Measure (K v)) (κ : I → ℝ≥0∞)
    (M : Measure (HomOhcAdelicQuadric Pl)) : Prop where
  pos : ∀ v, κ v ≠ 0
  finite : ∀ v, κ v ≠ ∞
  unit : ∀ᶠ v in cofinite, (κ v • homRmjQuadric (μ v)) (homRmjIntegral Pl v) = 1
  product : HomRmjProduct (homRmjIntegral Pl) (fun v => κ v • homRmjQuadric (μ v)) M

variable (hPl : HomRmjModuli Pl) (μ : ∀ v, Measure (K v)) [∀ v, (μ v).IsAddHaarMeasure]

omit [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)] in
include hPl in
theorem hom_rmj_integral_set (v : I) :
    homRmjIntegral Pl v = {M | HomOhcIntegral homLmjAbs M.1} := by
  ext M
  simp only [homRmjIntegral, HomOhcIntegral, mem_setOf_eq, hPl v]

variable [Countable I]

include hPl in
/-- The restricted product measure exists, for suitable constants κ_v. -/
theorem hom_rmj_adelic_exists : ∃ κ M, HomRmjAdelic Pl μ κ M := by
  classical
  let m : I → ℝ≥0∞ := fun v => homRmjQuadric (μ v) (homRmjIntegral Pl v)
  let κ : I → ℝ≥0∞ := fun v => if m v = 0 then 1 else (m v)⁻¹
  have hm (v : I) : m v ≠ ∞ := measure_ne_top _ _
  have h1 (v : I) : κ v ≠ ∞ := by
    simp only [κ]
    split_ifs with h
    exacts [ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr h]
  have h2 : ∀ᶠ v in cofinite, (κ v • homRmjQuadric (μ v)) (homRmjIntegral Pl v) = 1 := by
    filter_upwards [Pl.ultra] with v hu
    have h3 : m v ≠ 0 := by
      simp only [m]
      rw [hom_rmj_integral_set Pl hPl v]
      exact hom_rmj_integral_ne_zero (μ v) fun x y => by simpa only [hPl v] using hu x y
    show κ v * m v = 1
    simp only [κ, if_neg h3]
    exact ENNReal.inv_mul_cancel h3 (hm v)
  haveI (v : I) : IsFiniteMeasure (κ v • homRmjQuadric (μ v)) :=
    (homRmjQuadric (μ v)).smul_finite (h1 v)
  have hS (v : I) : MeasurableSet (homRmjIntegral Pl v) := by
    rw [hom_rmj_integral_set Pl hPl v]; exact hom_rmj_integral_measurable
  obtain ⟨M, hM⟩ := hom_rmj_exists hS h2
  refine ⟨κ, M, fun v => ?_, h1, h2, hM⟩
  simp only [κ]
  split_ifs
  exacts [one_ne_zero, ENNReal.inv_ne_zero.mpr (hm v)]

variable {μ} {κ : I → ℝ≥0∞} {M : Measure (HomOhcAdelicQuadric Pl)}

include hPl in
/-- **The law on U(𝔸) = (T\SL₂)(𝔸).** The restricted product of the metric measures satisfies the
law for the orbit map g ↦ z₀·g of SL₂(𝔸), with the exponent 2u(z₀·g), where u is the boundary
coordinate of `HomOrbitHeightCompatibility`. The global law is derived. -/
theorem hom_rmj_adelic_metric (hM : HomRmjAdelic Pl μ κ M) :
    HomRhdMetric (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (homOhcBase F).pt <• g)
      (fun g => 2 * homOhcQuadricBoundary Pl (homQohDiag Pl (homOhcBase F).pt <• g) ()) M := by
  haveI (v : I) : IsFiniteMeasure (κ v • homRmjQuadric (μ v)) :=
    (homRmjQuadric (μ v)).smul_finite (hM.finite v)
  have hS (v : I) : MeasurableSet (homRmjIntegral Pl v) := by
    rw [hom_rmj_integral_set Pl hPl v]; exact hom_rmj_integral_measurable
  have hPl' (v : I) : Pl.abs v = homLmjAbs := MonoidWithZeroHom.ext (hPl v)
  have h1 := hom_rmj_restricted (hom_rmj_quadric_units Pl) (GA := homOhcAdelicGroup Pl)
    (fun _ => Iff.rfl) hS (fun v => hom_rmj_base_surjective) hM.unit
    (fun v => by
      rw [hPl' v]
      exact hom_rmj_smul (hom_rmj_quadric_metric (μ v)) (κ v)) hM.product
  have h2 (g : homOhcAdelicGroup Pl) (v : I) : (homQohDiag Pl (homOhcBase F).pt <• g).1 v =
      (homOhcBase (K v)).pt <• g.1 v := by
    show homOhcQuadricMap (Pl.emb v) (homOhcBase F).pt <• g.1 v = _
    rw [hom_ohc_base_map]
  have h3 : homRmjAct (hom_rmj_quadric_units Pl) (GA := homOhcAdelicGroup Pl) (fun _ => Iff.rfl) =
      fun g => homQohDiag Pl (homOhcBase F).pt <• g :=
    funext fun g => Subtype.ext (funext fun v => (h2 g v).symm)
  have h4 (g : homOhcAdelicGroup Pl) :
      ∑ᶠ v, 2 * Real.log (homOhcMatMax (Pl.abs v) ((homOhcBase (K v)).pt <• g.1 v).1) =
        2 * homOhcQuadricBoundary Pl (homQohDiag Pl (homOhcBase F).pt <• g) () := by
    have h5 := mul_finsum (fun v => Real.log (homOhcMatMax (Pl.abs v)
      ((homQohDiag Pl (homOhcBase F).pt <• g).1 v).1)) 2
      (hom_ohc_quadric_boundary_finite Pl (homQohDiag Pl (homOhcBase F).pt <• g))
    simp only [h2] at h5
    refine h5.symm.trans ?_
    simp only [homOhcQuadricBoundary, h2]
  rw [h3] at h1
  simpa only [h4] using h1

omit [Countable I] in
/-- The measure M is not zero: its mass on the families integral outside a finite set is a product
of positive numbers. -/
theorem hom_rmj_adelic_ne_zero (hM : HomRmjAdelic Pl μ κ M) : M ≠ 0 := by
  intro h0
  have hf : {v | ¬ (κ v • homRmjQuadric (μ v)) (homRmjIntegral Pl v) = 1}.Finite := hM.unit
  have h1 := hM.product hf.toFinset fun v hv => by
    by_contra h2
    exact hv (hf.mem_toFinset.mpr h2)
  haveI (v : I) : IsFiniteMeasure (κ v • homRmjQuadric (μ v)) :=
    (homRmjQuadric (μ v)).smul_finite (hM.finite v)
  rw [h0, Measure.restrict_zero, Measure.map_zero] at h1
  have h2 := congrArg (fun m => m univ) h1
  simp only [Measure.coe_zero, Pi.zero_apply, Measure.pi_univ] at h2
  obtain ⟨v, -, h3⟩ := Finset.prod_eq_zero_iff.mp h2.symm
  rw [Measure.smul_apply, smul_eq_mul] at h3
  obtain ⟨_, B, -, hB, -⟩ := hom_rmj_test_set (μ v)
  exact (mul_eq_zero.mp h3).elim (hM.pos v) fun h4 => hB (measure_mono_null (subset_univ _) h4)

/-! ### The exponent κ(λ(g)) -/

/-- The functional t ↦ ⟨−K_X, t⟩ for X = ℙ¹ × ℙ¹: twice the coordinate of 𝒪(D), since
−K_X = 𝒪(2, 2) = 2D. This is a definition; the Picard group of X is not constructed here. -/
noncomputable def homRmjCanonical {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) : V →L[ℝ] ℝ :=
  (2 : ℝ) • (ContinuousLinearMap.proj (Sum.inl ())).comp (b : V →L[ℝ] (Unit ⊕ Unit → ℝ))

omit [∀ v, ProperSpace (K v)] [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
  [Countable I] in
/-- κ(λ(g)) = 2u(z₀·g) for the coordinates λ(g) = (u, a) of the heights. -/
theorem hom_rmj_exponent [Nonempty I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) (g : homOhcAdelicGroup Pl) :
    homRmjCanonical b (homQohCoord Pl b g) =
      2 * homOhcQuadricBoundary Pl (homQohDiag Pl (homOhcBase F).pt <• g) () := by
  rw [homQohCoord, hom_ohc_split_symm]
  simp [homRmjCanonical]

end Adelic

/-! ### Number fields -/

section Final

open Matrix MulOpposite NumberField IsDedekindDomain
open scoped RightActions

variable (F : Type*) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]
  (μ : ∀ v, Measure (HomOhcCompletion F v)) [∀ v, (μ v).IsAddHaarMeasure]

/-- **The metric law for T\SL₂ over a number field.** Let U be the quadric of
`HomQuadricOrbitHeightInstance`, with the same adelic points, orbit map and heights.

1. The restricted product of the metric measures, normalized to mass one on U(𝒪_v) at almost all
   places, exists and is not zero.
2. Every such measure satisfies `HomRhdMetric` for the orbit map g ↦ z₀·g of SL₂(𝔸), with the
   exponent h_z(g) = κ(λ(g)), where κ = ⟨−K_X, ·⟩ and λ(g) are the coordinates of the heights.

No law of measures is assumed. The constant in (13.5) is not treated. -/
theorem hom_rmj_number_field {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) :
    let Pl := homOhcNumberField F
    (∃ κ M, HomRmjAdelic Pl μ κ M ∧ M ≠ 0) ∧
    ∀ κ M, HomRmjAdelic Pl μ κ M →
      HomRhdMetric (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (homOhcBase F).pt <• g)
        (fun g => homRmjCanonical b (homQohCoord Pl b g)) M := by
  intro Pl
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  haveI : Nonempty (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :=
    (inferInstance : Nonempty (InfinitePlace F)).map Sum.inl
  refine ⟨?_, fun κ M hM => ?_⟩
  · obtain ⟨κ, M, hM⟩ := hom_rmj_adelic_exists Pl hPl μ
    exact ⟨κ, M, hM, hom_rmj_adelic_ne_zero Pl hM⟩
  · have h1 := hom_rmj_adelic_metric Pl hPl hM
    simpa only [hom_rmj_exponent Pl b] using h1

end Final

end Manin
