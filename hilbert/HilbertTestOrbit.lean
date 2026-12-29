import HilbertTestSpace

/-! §23. Point masses preserve the simultaneous test space on both
sides. The right translation uses right invariance of Haar measure. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (D : TestDual)

def pointMass (g : D.G) : FamilyOp D := fun σ =>
  (D.ρ σ g).toLinearEquiv.toLinearMap

def twoSidedAverage (U : FamilyOp D) : Prop :=
  ∀ T ∈ testSpace D, U * T ∈ testSpace D ∧ T * U ∈ testSpace D

theorem point_left_action {T : FamilyOp D} {f : D.G → ℂ}
    (he : ∀ σ v, T σ v = ∫ y, f y • D.ρ σ y v ∂D.μ) (g : D.G) (σ : D.Ω) (v : D.X σ) :
    (pointMass D g * T) σ v = ∫ y, f (g⁻¹*y) • D.ρ σ y v ∂D.μ := by
    change D.ρ σ g (T σ v) = ∫ y, f (g⁻¹*y) • D.ρ σ y v ∂D.μ
    rw [he,← (D.ρ σ g).integral_comp_comm,
      ← integral_mul_left_eq_self (μ:=D.μ) (fun y => f (g⁻¹*y) • D.ρ σ y v) g]
    simp only [map_smul,inv_mul_cancel_left,D.rep]

theorem point_right_action {T : FamilyOp D} {f : D.G → ℂ}
    (he : ∀ σ v, T σ v = ∫ y, f y • D.ρ σ y v ∂D.μ) (g : D.G) (σ : D.Ω) (v : D.X σ) :
    (T * pointMass D g) σ v = ∫ y, f (y*g⁻¹) • D.ρ σ y v ∂D.μ := by
  change T σ (D.ρ σ g v) = ∫ y, f (y*g⁻¹) • D.ρ σ y v ∂D.μ
  rw [he,← integral_mul_right_eq_self (μ:=D.μ) (fun y => f (y*g⁻¹) • D.ρ σ y v) g]
  simp only [mul_inv_cancel_right,D.rep]

theorem test_left {T : FamilyOp D} (ht : T ∈ testSpace D) :
    (∀ g, pointMass D g * T ∈ testSpace D) ∧
    (∀ g, T * pointMass D g ∈ testSpace D) := by
  obtain ⟨f,hf,he⟩ := ht
  constructor
  · intro g
    let e := Homeomorph.mulLeft g⁻¹
    refine ⟨f ∘ e,⟨hf.1.comp_continuous e.continuous,hf.2.comp_homeomorph e⟩,?_⟩
    exact point_left_action D he g
  intro g
  let e := Homeomorph.mulRight g⁻¹
  refine ⟨f ∘ e,⟨hf.1.comp_continuous e.continuous,hf.2.comp_homeomorph e⟩,?_⟩
  exact point_right_action D he g

theorem point_average (g : D.G) : twoSidedAverage D (pointMass D g) :=
  fun _ ht => ⟨(test_left D ht).1 g,(test_left D ht).2 g⟩

end QuadraticTwists.Hilbert.Hecke
