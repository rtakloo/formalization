import HilbertLeftDomain
import HilbertContinuousReps

/-! §24. A continuous representative of a lifted class on the group
is invariant everywhere. It descends along the open projection and
agrees with point evaluation on every continuous subspace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

section Descent
variable (u : Lp ℂ 2 (leftVolume Γ μ)) (f : G → ℂ) (hf : Continuous f)
    (he : (fun x => u (leftProjection Γ x)) =ᵐ[μ] f)
include hf he

theorem leftLift_invariant (γ : Γ) (x : G) : f (γ • x) = f x := by
  have h : (fun y => f (γ.val * y)) =ᵐ[μ] f := by
    have ht := (measurePreserving_mul_left μ γ.val).quasiMeasurePreserving.ae_eq_comp he
    filter_upwards [ht,he] with y hy hy'
    change u (leftProjection Γ (γ • y)) = f (γ.val * y) at hy
    rw [leftProjection_smul] at hy
    exact hy.symm.trans hy'
  exact congrFun (Measure.eq_of_ae_eq h (hf.comp (continuous_const.mul continuous_id)) hf) x

theorem leftLift_descent :
    ∃ g : G ⧸ Γ → ℂ, Continuous g ∧ ⇑u =ᵐ[leftVolume Γ μ] g ∧
      ∀ x, g (leftProjection Γ x) = f x := by
  let g : G ⧸ Γ → ℂ := fun y => f ((leftProjection_surj Γ y).choose)
  have hg (x : G) : g (leftProjection Γ x) = f x := by
    obtain ⟨γ,hγ⟩ := (leftProjection_fiber Γ _ _).mp
      (leftProjection_surj Γ (leftProjection Γ x)).choose_spec
    exact (congrArg f hγ).trans (leftLift_invariant Γ μ u f hf he γ x)
  have hc : Continuous g := by
    have hq := (leftProjection_open Γ).isQuotientMap (leftProjection_cont Γ) (leftProjection_surj Γ)
    exact hq.continuous_iff.mpr (hf.congr fun x => (hg x).symm)
  refine ⟨g,hc,?_,hg⟩
  letI := leftProjection_opens Γ
  have hm := measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable hc.measurable
  have hq := leftVolume_preserving Γ μ
  have ha : ∀ᵐ y ∂Measure.map (leftProjection Γ) (μ.restrict (leftDomain Γ)), u y = g y := by
    refine (ae_map_iff hq.measurable.aemeasurable hm).mpr ?_
    filter_upwards [ae_restrict_of_ae he] with x hx
    exact hx.trans (hg x).symm
  rw [hq.map_eq] at ha
  exact ha
end Descent

attribute [local instance] leftVolume_openPos

theorem leftLift_evaluation [Countable Γ]
    (V : Submodule ℂ (Lp ℂ 2 (leftVolume Γ μ))) (h : ContinuousReps V) (v : V)
    (f : G → ℂ) (hf : Continuous f)
    (he : (fun x => v.val (leftProjection Γ x)) =ᵐ[μ] f) (x : G) :
    evaluation V h (leftProjection Γ x) v = f x := by
  obtain ⟨g,hg,ha,hx⟩ := leftLift_descent Γ μ v.val f hf he
  exact (congrFun (evaluation_unique V h v hg ha) (leftProjection Γ x)).trans (hx x)

end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Set Filter
open scoped Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant]

/-- Pull back a full-measure assertion from the arithmetic quotient
to the entire group, even when the subgroup is infinite. -/
theorem leftProjection_ae {p : G ⧸ Γ → Prop} (hp : ∀ᵐ y ∂leftVolume Γ μ, p y) :
    ∀ᵐ x ∂μ, p (leftProjection Γ x) := by
  have hr := (leftVolume_preserving Γ μ).quasiMeasurePreserving.ae hp
  rw [ae_iff] at hr ⊢
  refine (leftDomain_fundamental Γ μ).measure_zero_of_invariant _ ?_ ?_
  · intro γ
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem,mem_setOf_eq,leftProjection_smul]
  · rw [← Measure.restrict_apply' (leftDomain_measurable Γ)]
    exact hr

variable [μ.IsOpenPosMeasure]

theorem leftLift_iff (u : Lp ℂ 2 (leftVolume Γ μ)) :
    (∃ g : G ⧸ Γ → ℂ, Continuous g ∧ ⇑u =ᵐ[leftVolume Γ μ] g) ↔
    ∃ f : G → ℂ, Continuous f ∧ (fun x => u (leftProjection Γ x)) =ᵐ[μ] f := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g ∘ leftProjection Γ,hg.comp (leftProjection_cont Γ),
      leftProjection_ae Γ μ (p:=fun y => u y = g y) he⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨g,hg,hug,_⟩ := leftLift_descent Γ μ u f hf he
  exact ⟨g,hg,hug⟩

theorem continuousReps_leftLift_iff (V : Submodule ℂ (Lp ℂ 2 (leftVolume Γ μ))) :
    ContinuousReps V ↔ ∀ u : V, ∃ f : G → ℂ, Continuous f ∧
      (fun x => u.val (leftProjection Γ x)) =ᵐ[μ] f :=
  forall_congr' fun u => leftLift_iff Γ μ u.val

end QuadraticTwists.Hilbert.Hecke
