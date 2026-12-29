import HilbertMixedIdeleBorel
import HilbertGlobalHaar

/-! §25. The idèles form the closed graph of inversion in two copies
of the adèle ring, with the topology of units. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Topology
attribute [local instance] mixedIdeleMeas mixedIdeleBorel

theorem mixed_units_closed {M : Type} [CommMonoid M] [TopologicalSpace M]
    [T2Space M] [ContinuousMul M] :
    IsClosedEmbedding (fun x : Mˣ => (x.val,(x⁻¹).val)) := by
  refine ⟨⟨⟨?_⟩,fun x y h => Units.ext (congrArg Prod.fst h)⟩,?_⟩
  · rw [Units.topology_eq_inf,instTopologicalSpaceProd,induced_inf,
      induced_compose,induced_compose]
    rfl
  have h : Set.range (fun x : Mˣ => (x.val,(x⁻¹).val)) = {p : M × M | p.1 * p.2 = 1} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact x.val_inv
    intro hp
    exact ⟨⟨p.1,p.2,hp,(mul_comm _ _).trans hp⟩,rfl⟩
  rw [h]
  exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F

theorem mixed_idele_sigma : SigmaCompactSpace Aˣ := by
  letI := adelic_sigma F
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  exact (mixed_units_closed (M := A)).sigmaCompactSpace

variable {F} in
theorem mixed_idele_sigma_finite (μ : Measure Aˣ) [μ.IsHaarMeasure] : SigmaFinite μ := by
  letI := mixed_idele_sigma F
  infer_instance

end QuadraticTwists.Hilbert.Hecke
