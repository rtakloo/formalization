import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! §25. Select representatives on a conull union of translates.
The ambient fundamental domain need only be null measurable. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter
open scoped Classical Pointwise
variable {G X : Type} [AddGroup G] [Countable G] [AddAction G X] [Zero X]
  [MeasurableSpace G] [MeasurableSpace X] [MeasurableVAdd G X]

def orbitRep (G : Type) [AddGroup G] [AddAction G X] (t : Set X) (x : X) : X :=
  if h : ∃ g : G, g +ᵥ x ∈ t then h.choose +ᵥ x else 0

variable {s t : Set X}

omit [Countable G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableVAdd G X] in
theorem rep_eq (ht : t ⊆ addFundamentalInterior G s) (x : X) (g : G)
    (hg : g +ᵥ x ∈ t) : orbitRep G t x = g +ᵥ x := by
  have h : ∃ a : G, a +ᵥ x ∈ t := ⟨g,hg⟩
  rw [orbitRep,dif_pos h]
  have he : h.choose = g := by
    by_contra hn
    refine (mem_addFundamentalInterior.mp (ht h.choose_spec)).2 (h.choose - g)
      (sub_ne_zero.mpr hn) ?_
    exact ⟨g +ᵥ x,(mem_addFundamentalInterior.mp (ht hg)).1,by dsimp only; rw [← add_vadd,sub_add_cancel]⟩
  rw [he]

omit [Countable G] [MeasurableSpace G] [MeasurableSpace X] [MeasurableVAdd G X] in
theorem rep_invariant (ht : t ⊆ addFundamentalInterior G s) (x : X) (a : G) :
    orbitRep G t (a +ᵥ x) = orbitRep G t x := by
  by_cases h : ∃ g : G, g +ᵥ x ∈ t
  · obtain ⟨g,hg⟩ := h
    rw [rep_eq ht x g hg,rep_eq ht (a +ᵥ x) (g-a) (by rwa [← add_vadd,sub_add_cancel]),
      ← add_vadd,sub_add_cancel]
  have ha : ¬ ∃ g : G, g +ᵥ (a +ᵥ x) ∈ t := by
    rintro ⟨g,hg⟩
    exact h ⟨g+a,by rwa [add_vadd]⟩
  simp only [orbitRep,dif_neg h,dif_neg ha]

theorem rep_meas (ht : t ⊆ addFundamentalInterior G s) (hm : MeasurableSet t) :
    Measurable (orbitRep G t) := by
  intro B hB
  let A := ⋃ g : G, (fun x : X => g +ᵥ x) ⁻¹' t
  have ha : MeasurableSet A := MeasurableSet.iUnion fun g => (measurable_const_vadd g) hm
  have he : (orbitRep G t) ⁻¹' B =
      (⋃ g : G, (fun x : X => g +ᵥ x) ⁻¹' (t ∩ B)) ∪
        (Aᶜ ∩ (fun _ : X => (0:X)) ⁻¹' B) := by
    ext x
    have hc : x ∈ A ↔ ∃ g : G, g +ᵥ x ∈ t := mem_iUnion
    constructor
    · intro hx
      change orbitRep G t x ∈ B at hx
      by_cases h : ∃ g : G, g +ᵥ x ∈ t
      · obtain ⟨g,hg⟩ := h
        rw [rep_eq ht x g hg] at hx
        exact Or.inl (mem_iUnion.mpr ⟨g,hg,hx⟩)
      rw [orbitRep,dif_neg h] at hx
      exact Or.inr ⟨mt hc.mp h,hx⟩
    rintro (h|⟨ha,hb⟩)
    · obtain ⟨g,hg,hb⟩ := mem_iUnion.mp h
      change orbitRep G t x ∈ B
      rwa [rep_eq ht x g hg]
    change orbitRep G t x ∈ B
    rw [orbitRep,dif_neg (mt hc.mpr ha)]
    exact hb
  rw [he]
  exact (MeasurableSet.iUnion fun g => (measurable_const_vadd g) (hm.inter hB)).union
    (ha.compl.inter (measurable_const hB))

variable {μ : Measure X} [VAddInvariantMeasure G X μ]

theorem rep_action (hs : IsAddFundamentalDomain G s μ)
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (hc : ∀ (g : G) (x : X), T (g +ᵥ x) = g +ᵥ (T x)) :
    ∃ R : X → X, MeasurePreserving R (μ.restrict s) (μ.restrict s) ∧
      ∀ᵐ x ∂μ, ∃ g : G, R x = g +ᵥ (T x) := by
  obtain ⟨u,hu,hm,he⟩ := (hs.nullMeasurableSet.addFundamentalInterior G s).exists_measurable_subset_ae_eq
  have hu' : u =ᵐ[μ] s := by
    apply he.trans
    refine ae_eq_set.mpr ⟨?_,?_⟩
    · rw [Set.diff_eq_empty.mpr addFundamentalInterior_subset,measure_empty]
    rw [sdiff_addFundamentalInterior,hs.measure_addFundamentalFrontier]
  have hmeas := (rep_meas hu hm).comp hT.measurable
  refine ⟨orbitRep G u ∘ T,⟨hmeas,?_⟩,?_⟩
  · have ht : IsAddFundamentalDomain G (T ⁻¹' s) μ :=
      hs.preimage_of_equiv hT.quasiMeasurePreserving Function.bijective_id hc
    ext B hB
    let A := orbitRep G u ⁻¹' B
    have ha : MeasurableSet A := rep_meas hu hm hB
    have hi (g : G) : (fun x => g +ᵥ x) ⁻¹' (T ⁻¹' A) = T ⁻¹' A := by
      ext x
      change orbitRep G u (T (g +ᵥ x)) ∈ B ↔ orbitRep G u (T x) ∈ B
      rw [hc,rep_invariant hu]
    rw [Measure.map_apply hmeas hB,Measure.restrict_apply (hmeas hB),
      Measure.restrict_apply hB]
    change μ ((T ⁻¹' A) ∩ s) = _
    rw [hs.measure_set_eq ht (hT.measurable ha) hi,← preimage_inter,
      hT.measure_preimage (ha.nullMeasurableSet.inter hs.nullMeasurableSet)]
    apply measure_congr
    filter_upwards [hu'] with x hx
    change (orbitRep G u x ∈ B ∧ x ∈ s) = (x ∈ B ∧ x ∈ s)
    by_cases h : x ∈ s
    · have hz : (0:G) +ᵥ x ∈ u := by rw [zero_vadd]; exact Eq.mpr hx h
      rw [rep_eq hu x 0 hz,zero_vadd]
    simp [h]
  apply hT.quasiMeasurePreserving.ae (p:=fun y => ∃ g : G, orbitRep G u y = g +ᵥ y)
  have hu'' : ∀ᵐ x ∂μ, ∀ g : G, g +ᵥ x ∈ u ↔ g +ᵥ x ∈ s :=
    ae_all_iff.mpr fun g => (measurePreserving_vadd g μ).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂μ, y ∈ u ↔ y ∈ s from hu'.mono fun _ h => iff_of_eq h)
  filter_upwards [hs.ae_covers,hu''] with x hx hx'
  obtain ⟨g,hg⟩ := hx
  exact ⟨g,rep_eq hu x g ((hx' g).mpr hg)⟩

end QuadraticTwists.Hilbert.Hecke
