import HilbertWWRealSharp
import HilbertOrbitProjection

/-! §§24–25. The real product has simultaneous exact and absolute
formulas, both in the diagonal normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real Finset
variable {V : Type} [Fintype V]

def archPacket (n : V → ℕ) (t : V → ℝ) (z : V → ℝ × ℝ) :=
  ∏ j, archTest (n j) (t j) (z j)

theorem arch_packet (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (t : V → ℝ) (ht : ∀ j, 0 < t j) :
    Integrable (archPacket n t) ∧
    (∫ z, archPacket n t z) = (∏ j, realFactor (n j) (1/√(t j))) ∧
    (∏ j, √(t j)) * massIntegral volume (archPacket n t) ≤
      (∏ j, archLoss (n j)) * ∏ j, min 1 (t j ^(-3/2:ℝ)) := by
  have h := fun j => arch_test (ht j) (hn j)
  obtain ⟨hi,he,hm⟩ := tensor_integral (Y := fun _ : V => ℝ × ℝ)
    (fun j => archTest (n j) (t j)) (fun j => (h j).1)
  refine ⟨hi,he.trans (prod_congr rfl fun j _ => (h j).2.1),?_⟩
  unfold archPacket
  rw [hm,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun j _ => mul_nonneg (sqrt_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)) (fun j _ => (h j).2.2)

theorem product_cylinder {U Y Z : Type} [MeasurableSpace U] {μ : Measure U}
    [MeasureSpace Y] [MeasureSpace Z] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] {s : Set U} (hs : MeasurableSet s)
    (p : U → Y × Z) (hp : MeasurePreserving p (μ.restrict s) volume)
    (f : Y → ℂ) (g : Z → ℂ) (hi : Integrable f) (hj : Integrable g) (u : U → ℂ)
    (hu : u =ᵐ[μ] s.indicator (fun z => f (p z).1 * g (p z).2)) :
    Integrable u μ ∧ (∫ z, u z ∂μ) = (∫ y, f y) * (∫ z, g z) ∧
    massIntegral μ u = massIntegral volume f * massIntegral volume g := by
  obtain ⟨i,e,m⟩ := cylinder_integral hs p hp _ (hi.mul_prod hj) u hu
  refine ⟨i,e.trans (integral_prod_mul f g),m.trans ?_⟩
  simp only [massIntegral,norm_mul]
  exact integral_prod_mul (fun y => ‖f y‖) (fun z => ‖g z‖)

end QuadraticTwists.Hilbert.Hecke
