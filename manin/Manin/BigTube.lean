import Manin.BigQuotient
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability

/-! Proposition 11.2. The base has mass one on its integral part.
A tube stable across all integral fibers thus induces the same law
of the additive function on each of those fibers and on the group. -/

namespace Manin

open Set MeasureTheory

variable {X Y G R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace G] [MeasurableSpace R]
  {μ : Measure X} {ν : Measure Y} [SFinite ν] {ω : Measure G}
  {e : X × Y → G} {U : Set Y} {D : Set G} {y : Y}

def bigSlice (e : X × Y → G) (D : Set G) (y : Y) : Set X := {x | e (x,y) ∈ D}

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G] in
theorem big_tube_rect (hy : y ∈ U)
    (hb : ∀ x z, e (x,z) ∈ D → z ∈ U)
    (hi : ∀ x z t, z ∈ U → t ∈ U → (e (x,z) ∈ D ↔ e (x,t) ∈ D)) :
    e ⁻¹' D = bigSlice e D y ×ˢ U := by
  ext ⟨x,z⟩
  exact ⟨fun h => ⟨(hi x z y (hb x z h) hy).mp h,hb x z h⟩,
    fun h => (hi x z y h.2 hy).mpr h.1⟩

theorem big_tube_mass (he : Measurable e) (hω : (μ.prod ν).map e = ω)
    (hu : ν U = 1) (hd : MeasurableSet D)
    (hr : e ⁻¹' D = bigSlice e D y ×ˢ U) :
    ω D = μ (bigSlice e D y) := by
  rw [← hω,Measure.map_apply he hd,hr,Measure.prod_prod,hu,mul_one]

theorem big_tube_push (he : Measurable e) (hω : (μ.prod ν).map e = ω)
    (hu : ν U = 1) (hd : MeasurableSet D)
    (hr : e ⁻¹' D = bigSlice e D y ×ˢ U)
    {f : X → R} {F : G → R} (hf : Measurable f) (hF : Measurable F)
    (h : ∀ x z, F (e (x,z)) = f x) :
    (ProbabilityTheory.cond ω D).map F = (ProbabilityTheory.cond μ (bigSlice e D y)).map f := by
  ext s hs
  rw [Measure.map_apply hF hs,Measure.map_apply hf hs,
    ProbabilityTheory.cond_apply' (hF hs),ProbabilityTheory.cond_apply' (hf hs),
    big_tube_mass he hω hu hd hr]
  have hh : e ⁻¹' (D ∩ F ⁻¹' s) = (bigSlice e D y ∩ f ⁻¹' s) ×ˢ U := by
    rw [preimage_inter,hr]
    ext ⟨x,z⟩
    simp only [mem_inter_iff,mem_prod,mem_preimage,h,and_right_comm]
  rw [← hω,Measure.map_apply he (hd.inter (hF hs)),hh,Measure.prod_prod,hu,mul_one]

theorem big_tube_sharp {N : Type*} [Group N] [MeasurableSpace N] {M : Subgroup N}
    [MeasurableSpace (BigQuotient M)] {K : Type*} [Field K] [MeasurableSpace K]
    (σ : BigQuotient M → N) (hs : Function.RightInverse σ (bigProjection M))
    (μ : Measure M) (ν : Measure (BigQuotient M)) [SFinite ν] (ω : Measure N)
    (he : Measurable (bigProduct σ hs))
    (hω : (μ.prod ν).map (bigProduct σ hs) = ω)
    {U : Set (BigQuotient M)} (hu : ν U = 1) {y : BigQuotient M} (hy : y ∈ U)
    {D : Set N} (hd : MeasurableSet D)
    (hb : ∀ m : M, ∀ z, (m : N) * σ z ∈ D → z ∈ U)
    (hi : ∀ m : M, ∀ z t, z ∈ U → t ∈ U →
      ((m : N) * σ z ∈ D ↔ (m : N) * σ t ∈ D))
    (f : M → K) (hf : Measurable f) (hF : Measurable (bigSharp σ hs f)) :
    ω D = μ {m : M | (m : N) * σ y ∈ D} ∧
    (ProbabilityTheory.cond ω D).map (bigSharp σ hs f) =
      (ProbabilityTheory.cond μ {m : M | (m : N) * σ y ∈ D}).map f := by
  have hr := big_tube_rect (e := bigProduct σ hs) (D := D) hy hb hi
  exact ⟨big_tube_mass he hω hu hd hr,
    big_tube_push he hω hu hd hr hf hF (big_sharp_mul σ hs f)⟩

end Manin
