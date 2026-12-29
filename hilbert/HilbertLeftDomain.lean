import HilbertLeftChart

/-! §24. Fix one Borel domain for all Haar measures. The resulting
volume and the quotient integral are independent of that choice. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ]

def leftDomain : Set G := (exists_left_domain Γ).choose

theorem leftDomain_measurable : MeasurableSet (leftDomain Γ) :=
  (exists_left_domain Γ).choose_spec.1

theorem leftDomain_unique (x : G) : ∃! γ : Γ, γ • x ∈ leftDomain Γ :=
  (exists_left_domain Γ).choose_spec.2.1 x

variable (μ : Measure G)

theorem leftDomain_fundamental : IsFundamentalDomain Γ (leftDomain Γ) μ :=
  (exists_left_domain Γ).choose_spec.2.2 μ

def leftVolume : Measure (G ⧸ Γ) := leftPush Γ μ (leftDomain Γ)

theorem leftVolume_preserving :
    MeasurePreserving (leftProjection Γ) (μ.restrict (leftDomain Γ)) (leftVolume Γ μ) :=
  leftPush_preserving Γ μ _

variable [Countable Γ] [μ.IsMulLeftInvariant]

theorem leftVolume_eq {D : Set G} (hd : IsFundamentalDomain Γ D μ) :
    leftVolume Γ μ = Measure.map (leftProjection Γ) (μ.restrict D) :=
  leftPush_independent (leftDomain_fundamental Γ μ) hd

theorem leftVolume_chart {U : Set G} (hU : MeasurableSet U)
    (hi : Set.InjOn (leftProjection Γ) U) :
    leftVolume Γ μ (leftProjection Γ '' U) = μ U :=
  leftPush_chart (leftDomain_fundamental Γ μ) hU hi

theorem leftVolume_openPos [μ.IsOpenPosMeasure] : (leftVolume Γ μ).IsOpenPosMeasure :=
  leftPush_openPos (leftDomain_fundamental Γ μ)

theorem leftVolume_finite [IsLocallyFiniteMeasure μ] :
    IsFiniteMeasureOnCompacts (leftVolume Γ μ) :=
  leftPush_finite (leftDomain_fundamental Γ μ)

end QuadraticTwists.Hilbert.Hecke
