import Manin.BigLocal

/-! §§10–11. Reference sets and projected logarithmic coordinates for
the full measure and the measure on an integral fiber. These conditions
for Lemma 3.3 do not depend on the estimates on first-contact cells. -/

namespace Manin
open MeasureTheory Filter Asymptotics Set
open scoped ENNReal

section

variable {I : Type*} {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]

structure BigIntegralInput (μ : ∀ i, Measure (X i)) (R : ∀ i, Set (X i))
    (u : ∀ i, X i → I → ℝ) : Prop where
  finite : ∀ i, IsFiniteMeasure (μ i)
  mass : ∀ i, μ i (R i) = 1
  hR : ∀ i, MeasurableSet (R i)
  hu : ∀ i, Measurable (u i)
  hn : ∀ i x, 0 ≤ u i x
  h0 : ∀ i, ∀ x ∈ R i, u i x = 0

variable {μ : ∀ i, Measure (X i)} {R : ∀ i, Set (X i)} {u : ∀ i, X i → I → ℝ}

theorem big_integral_hp (h : BigIntegralInput μ R u) : ∀ i, μ i (R i) ≠ 0 := by
  intro i
  rw [h.mass i]
  exact one_ne_zero

theorem big_integral_ha (h : BigIntegralInput μ R u) (q : ℕ → ℝ) (ε : ℝ) :
    (fun i => (μ i).real (R i) - 1) =O[atTop] (fun i => q i ^ (-(1 + ε))) := by
  simp only [measureReal_def,h.mass,ENNReal.toReal_one,sub_self]
  exact isBigO_zero _ _

theorem big_integral_reindex (h : BigIntegralInput μ R u) {I' : Type*} (e : I' → I) :
    BigIntegralInput μ R (fun i x j => u i x (e j)) := by
  refine ⟨h.finite,h.mass,h.hR,fun i => ?_,fun i x j => h.hn i x (e j),?_⟩
  · exact measurable_pi_iff.mpr fun j => (measurable_pi_apply (e j)).comp (h.hu i)
  · intro i x hx
    funext j
    exact congrFun (h.h0 i x hx) (e j)

end

variable {J : Type*} [Fintype J] [Nonempty J] (ℓ κ : J → ℝ)
    {N : ℕ → Type*} [∀ i, Group (N i)] [∀ i, MeasurableSpace (N i)]
    {M : ∀ i, Subgroup (N i)} [∀ i, MeasurableSpace (BigQuotient (M i))]
    (d : ∀ i, BigIntegralBase κ (M i))

theorem big_integral_full (hℓ : ∀ j, 0 < ℓ j) :
    BigIntegralInput (fun i => bigWeighted ℓ κ (d i).η (d i).u)
      (fun i => ((d i).K : Set (N i)))
      (fun i g => bigHeightProjection ℓ κ ((d i).u g)) := by
  haveI hη : ∀ i, IsFiniteMeasure (d i).η := fun i => (d i).finite
  refine ⟨fun i => big_weighted_finite ℓ κ (d i).η (d i).u hℓ (d i).nonneg,
    ?_,fun i => (d i).cellMeas,
    fun i => (bigHeightProjection ℓ κ).continuous.measurable.comp (d i).meas,
    fun i g => big_projection_nonneg κ hℓ ((d i).nonneg g),?_⟩
  · intro i
    rw [big_base_weighted ℓ κ (d i).meas (d i).form,withDensity_apply _ (d i).cellMeas]
    have he : ∀ᵐ g ∂(d i).dg.restrict ((d i).K : Set (N i)),
        bigHeightDensity ℓ κ ((d i).u g) = 1 := by
      filter_upwards [ae_restrict_mem (d i).cellMeas] with g hg
      simp [bigHeightDensity,(d i).zero g hg]
    rw [lintegral_congr_ae he,setLIntegral_const,(d i).cellMass,one_mul]
  · intro i g hg
    rw [(d i).zero g hg,map_zero]

theorem big_integral_group (hℓ : ∀ j, 0 < ℓ j) :
    BigIntegralInput (fun i => bigBaseWeight ℓ κ (d i).dg (d i).u)
      (fun i => ((d i).K : Set (N i)))
      (fun i g => bigHeightProjection ℓ κ ((d i).u g)) := by
  have hm : (fun i => bigBaseWeight ℓ κ (d i).dg (d i).u) =
      (fun i => bigWeighted ℓ κ (d i).η (d i).u) := by
    funext i
    rw [big_base_density,big_base_weighted ℓ κ (d i).meas (d i).form]
  rw [hm]
  exact big_integral_full ℓ κ d hℓ

theorem big_integral_fiber (hℓ : ∀ j, 0 < ℓ j) :
    BigIntegralInput (fun i => bigBaseWeight ℓ κ (d i).dm (bigFiberVector κ (d i)))
      (fun i => {x : M i | (x : N i) ∈ (d i).K})
      (fun i x => bigHeightProjection ℓ κ (bigFiberVector κ (d i) x)) := by
  have hf := big_integral_full ℓ κ d hℓ
  haveI hw : ∀ i, IsFiniteMeasure (bigWeighted ℓ κ (d i).η (d i).u) := hf.finite
  have hu (i : ℕ) : Measurable (fun x => bigHeightProjection ℓ κ (bigFiberVector κ (d i) x)) :=
    (bigHeightProjection ℓ κ).continuous.measurable.comp (measurable_bigFiberVector κ (d i))
  refine ⟨fun i => big_compare_finite (hu i) (hf.hu i) (big_base_map ℓ κ (d i)),
    fun i => big_fiber_reference ℓ κ (d i),fun i => measurable_subtype_coe (d i).cellMeas,
    hu,fun i x => hf.hn i ((x : N i) * (d i).σ (d i).y),?_⟩
  intro i x hx
  exact hf.h0 i ((x : N i) * (d i).σ (d i).y)
    ((d i).K.mul_mem hx ((d i).sectionCell _ (d i).integral))

end Manin
