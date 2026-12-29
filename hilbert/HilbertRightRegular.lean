import HilbertRightQuotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.Metrizable.Urysohn

/-! §24. Right translation as a strongly continuous unitary action.
The identity for an arbitrary representative is almost everywhere
for each fixed translating element. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

local notation "Ω" => leftVolume Γ μ
local notation "H" => Lp ℂ 2 Ω

def rightPull (g : G) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (quotientRight_preserving Γ μ g)

theorem rightPull_ae (g : G) (v : H) :
    (rightPull Γ μ g v : H) =ᵐ[Ω] v ∘ quotientRight Γ g :=
  Lp.coeFn_compMeasurePreserving v (quotientRight_preserving Γ μ g)

theorem rightPull_one (v : H) : rightPull Γ μ 1 v = v := by
  apply Lp.ext
  filter_upwards [rightPull_ae Γ μ 1 v] with y hy
  simpa only [Function.comp_apply,quotientRight_one] using hy

theorem rightPull_mul (g h : G) (v : H) :
    rightPull Γ μ (g*h) v = rightPull Γ μ g (rightPull Γ μ h v) := by
  apply Lp.ext
  filter_upwards [rightPull_ae Γ μ (g*h) v,rightPull_ae Γ μ g (rightPull Γ μ h v),
    (quotientRight_preserving Γ μ g).quasiMeasurePreserving.ae (rightPull_ae Γ μ h v)]
      with y hy hz hw
  rw [hy,hz,Function.comp_apply,Function.comp_apply,hw]
  simp only [Function.comp_apply,quotientRight_apply]

def rightRegular (g : G) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (rightPull Γ μ g) fun v =>
    ⟨rightPull Γ μ g⁻¹ v,by rw [← rightPull_mul,mul_inv_cancel,rightPull_one]⟩

theorem rightRegular_one (v : H) : rightRegular Γ μ 1 v = v := rightPull_one Γ μ v

theorem rightRegular_mul (g h : G) (v : H) :
    rightRegular Γ μ (g*h) v = rightRegular Γ μ g (rightRegular Γ μ h v) :=
  rightPull_mul Γ μ g h v

theorem rightRegular_ae (g : G) (v : H) :
    ∀ᵐ y ∂Ω, rightRegular Γ μ g v y = v (quotientRight Γ g y) :=
  rightPull_ae Γ μ g v

theorem rightRegular_lift (g : G) (v : H) :
    ∀ᵐ x ∂μ.restrict (leftDomain Γ),
      rightRegular Γ μ g v (leftProjection Γ x) = v (leftProjection Γ (x*g)) := by
  filter_upwards [(leftVolume_preserving Γ μ).quasiMeasurePreserving.ae
    (rightRegular_ae Γ μ g v)] with x hx
  rwa [← quotientRight_project]

theorem rightRegular_continuous [T2Space G] [LocallyCompactSpace G]
    [IsLocallyFiniteMeasure μ] (v : H) :
    Continuous (fun g => rightRegular Γ μ g v) := by
  letI := leftProjection_borel Γ
  letI := leftProjection_hausdorff Γ
  letI := leftVolume_finite Γ μ
  let c : C(G × (G ⧸ Γ),G ⧸ Γ) := ⟨_,quotientRight_joint Γ⟩
  exact (continuous_const (y := v)).compMeasurePreservingLp c.curry.continuous
    (quotientRight_preserving Γ μ) (by norm_num)

end QuadraticTwists.Hilbert.Hecke
