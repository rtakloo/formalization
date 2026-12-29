import HilbertRankTrace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! §23. For the convention σ(f) = ∫ f(x)σ(x) dx the translate
L_g f(x) = f(gx) acts as σ(g⁻¹)σ(f). No invariance of f is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (μ : Measure G) [μ.IsMulLeftInvariant] (ρ : G → X ≃L[ℂ] X)
  (f : G → ℂ)

def testIntegrable : Prop := ∀ v, Integrable (fun y => f y • ρ y v) μ

def testAction (h : testIntegrable μ ρ f) : X →ₗ[ℂ] X where
  toFun v := ∫ y, f y • ρ y v ∂μ
  map_add' v w := by
    simp only [map_add,smul_add]
    exact integral_add (h v) (h w)
  map_smul' c v := by
    simp only [map_smul,RingHom.id_apply,smul_comm (f _) c]
    exact integral_smul c _

def leftTest (g : G) : G → ℂ := fun x => f (g*x)

omit [MeasurableSpace G] [MeasurableMul G] in
theorem translated_apply (hm : ∀ g x v, ρ (g*x) v = ρ g (ρ x v))
    (g x : G) (v : X) :
    leftTest f g x • ρ x v = ρ g⁻¹ (f (g*x) • ρ (g*x) v) := by
  rw [map_smul,← hm,inv_mul_cancel_left]
  rfl

theorem translated_integrable (hm : ∀ g x v, ρ (g*x) v = ρ g (ρ x v))
    (hf : testIntegrable μ ρ f) (g : G) : testIntegrable μ ρ (leftTest f g) := by
  intro v
  simp_rw [translated_apply ρ f hm g]
  have hh := ((measurePreserving_mul_left μ g).integrable_comp
    (hf v).aestronglyMeasurable).mpr (hf v)
  exact (ρ g⁻¹).toContinuousLinearMap.integrable_comp hh

theorem translated_action (hm : ∀ g x v, ρ (g*x) v = ρ g (ρ x v))
    (hf : testIntegrable μ ρ f) (g : G) :
    testAction μ ρ (leftTest f g) (translated_integrable μ ρ f hm hf g) =
      (ρ g⁻¹).toLinearEquiv.toLinearMap.comp (testAction μ ρ f hf) := by
  apply LinearMap.ext
  intro v
  change (∫ x, leftTest f g x • ρ x v ∂μ) = ρ g⁻¹ (∫ x, f x • ρ x v ∂μ)
  simp_rw [translated_apply ρ f hm g]
  rw [(ρ g⁻¹).integral_comp_comm, integral_mul_left_eq_self (fun x => f x • ρ x v) g]

theorem translated_test_trace (hm : ∀ g x v, ρ (g*x) v = ρ g (ρ x v))
    (hf : testIntegrable μ ρ f) (g : G) (h : X) (hh : ‖h‖ = 1) (a : ℂ)
    (ht : ∀ x, testAction μ ρ f hf x = a • (inner (𝕜:=ℂ) h x • h)) :
    let L := testAction μ ρ (leftTest f g) (translated_integrable μ ρ f hm hf g)
    Module.Finite ℂ (LinearMap.range L) ∧ imageTrace L = a * inner (𝕜:=ℂ) h (ρ g⁻¹ h) :=
  translated_rank_trace _ _ _ h hh a ht (translated_action μ ρ f hm hf g)

end QuadraticTwists.Hilbert.Hecke
