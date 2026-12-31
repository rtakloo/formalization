import Manin.BigBase
import Manin.TubeDensity

/-! Proposition 11.2. Compare the ambient first-contact tube and its
integral slice. Equality of the density factors is only needed on the
tube, where their common logarithmic exponent is constant. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] {K : Type*} [Field K] [MeasurableSpace K]

theorem big_sharp_law
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))
    (dm : Measure M) (dy : Measure (BigQuotient M)) [SFinite dy] (dg : Measure N)
    (he : Measurable (bigProduct σ hs))
    (hg : (dm.prod dy).map (bigProduct σ hs) = dg)
    {U : Set (BigQuotient M)} (hu : dy U = 1) {y : BigQuotient M} (hy : y ∈ U)
    {D : Set N} (hd : MeasurableSet D)
    (hb : ∀ m : M, ∀ z, (m : N) * σ z ∈ D → z ∈ U)
    (hi : ∀ m : M, ∀ z t, z ∈ U → t ∈ U →
      ((m : N) * σ z ∈ D ↔ (m : N) * σ t ∈ D))
    (f : M → K) (hf : Measurable f) (hF : Measurable (bigSharp σ hs f))
    {ω : Measure N} {ν : Measure M} {w : N → ℝ} {v : M → ℝ} {c : ℝ}
    (hω : ω.restrict D = (dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-w g)))).restrict D)
    (hν : ν.restrict {m : M | (m : N) * σ y ∈ D} =
      (dm.withDensity (fun m => ENNReal.ofReal (Real.exp (-v m)))).restrict
        {m : M | (m : N) * σ y ∈ D})
    (hc : ∀ g ∈ D, w g = c) (hv : ∀ m : M, (m : N) * σ y ∈ D → v m = w ((m : N) * σ y)) :
    let S := {m : M | (m : N) * σ y ∈ D}
    ν S = ω D ∧ cond ω D = cond dg D ∧ cond ν S = cond dm S ∧
      (cond ω D).map (bigSharp σ hs f) = (cond dm S).map f := by
  intro S
  have hS : MeasurableSet S :=
    (he.comp (measurable_id.prodMk (measurable_const (a := y)))) hd
  obtain ⟨hm,hpush⟩ := big_tube_sharp σ hs dm dy dg he hg hu hy hd hb hi f hf hF
  let a := ENNReal.ofReal (Real.exp (-c))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ht : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hω' : ω.restrict D = a • dg.restrict D :=
    hω.trans (restrict_tube_inverse_height (μ := dg) (κ := id) (w := w) rfl hd hc)
  have hν' : ν.restrict S = a • dm.restrict S :=
    hν.trans (restrict_tube_inverse_height (μ := dm) (κ := id) (w := v) rfl hS
      (fun m h => (hv m h).trans (hc _ h)))
  have hcond := cond_tube_eq_of_restrict_smul ha ht hω'
  refine ⟨?_,hcond,cond_tube_eq_of_restrict_smul ha ht hν',?_⟩
  · have h1 : ω D = a • dg D := by
      simpa only [Measure.restrict_apply_univ,Measure.smul_apply] using
        congrArg (fun m : Measure N => m univ) hω'
    have h2 : ν S = a • dm S := by
      simpa only [Measure.restrict_apply_univ,Measure.smul_apply] using
        congrArg (fun m : Measure M => m univ) hν'
    rw [h2,h1,hm]
  · rw [hcond]
    exact hpush

/-- On a critical axis, the anticanonical measure on the group and
the negative height power on the fiber have the same exponent. -/
theorem big_sharp_critical {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ) (d : BigIntegralBase κ M)
    {D : Set N} (hd : MeasurableSet D)
    (hb : D ⊆ bigProjection M ⁻¹' d.U)
    (hi : ∀ m : M, ∀ z t, z ∈ d.U → t ∈ d.U →
      ((m : N) * d.σ z ∈ D ↔ (m : N) * d.σ t ∈ D))
    (j : ↥(bigCritical ℓ κ)) (t : ℝ) (hc : ∀ g ∈ D, d.u g = Pi.single j.val t)
    (f : M → K) (hf : Measurable f) (hF : Measurable (bigSharp d.σ d.sectionLaw f)) :
    let S := {m : M | (m : N) * d.σ d.y ∈ D}
    let ν := bigBaseWeight ℓ κ d.dm (bigFiberVector κ d)
    ν S = d.η D ∧ cond d.η D = cond d.dg D ∧ cond ν S = cond d.dm S ∧
      (cond d.η D).map (bigSharp d.σ d.sectionLaw f) = (cond d.dm S).map f := by
  letI := d.sf
  have hx (g : N) (hg : g ∈ D) (b : J → ℝ) :
      (∑ i, b i * d.u g i) = b j.val * t := by
    rw [hc g hg,Fintype.sum_eq_single j.val,Pi.single_eq_same]
    intro k hk
    rw [Pi.single_eq_of_ne hk,mul_zero]
  refine big_sharp_law d.σ d.sectionLaw d.dm d.dy d.dg d.sectionMeas d.law d.baseMass
    d.integral hd ?_ hi f hf hF (ω := d.η) (ν := bigBaseWeight ℓ κ d.dm (bigFiberVector κ d))
    (w := fun g => ∑ i, κ i * d.u g i)
    (v := fun m => bigA ℓ κ * ∑ i, ℓ i * bigFiberVector κ d m i) (c := κ j.val * t)
    ?_ ?_ (fun g hg => hx g hg κ) ?_
  · intro m z hm
    have hz : bigProjection M ((m : N) * d.σ z) ∈ d.U := hb hm
    rwa [big_projection_mul,d.sectionLaw z] at hz
  · rw [d.form]; rfl
  · rw [big_base_density]
    simp only [bigHeightDensity,neg_mul]
  · intro m hm
    dsimp only [bigFiberVector]
    rw [hx _ hm ℓ,hx _ hm κ,(mem_bigCritical ℓ κ j.val).mp j.property,mul_assoc]

end Manin
