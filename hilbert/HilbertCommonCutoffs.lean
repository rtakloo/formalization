import HilbertCompactLevel
import HilbertTestOrbit
import HilbertLevelOneActions

/-! §23. Choose a single test before specializing the representation.
Only the level-one correction needs the Fricke action. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (D : TestDual) (L : Subgroup D.G)
  (ho : IsOpen (L : Set D.G)) (hc : IsCompact (L : Set D.G))
  (U : FamilyOp D) (hu : twoSidedAverage D U)
  (h : ∀ σ, D.X σ) (c : D.Ω → ℕ)
  (T : ∀ σ, NewvectorTable (D.X σ) (h σ) (c σ))
local notation "E" => levelAverage D L hc
local notation "ip" => inner (𝕜:=ℂ)
include ho hu

theorem common_high_test (r : ℕ) (hr : 2 ≤ r)
    (H : ∀ σ, UnitLevel (T σ) (U σ) (E σ) r) :
    ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
      if c σ ≤ r then ip (h σ) v • h σ else 0 := by
  have he := compact_level_test D L ho hc E (fun _ _ => rfl)
  obtain ⟨f,hf,ha⟩ := (hu _ (hu _ he).1).2
  refine ⟨f,hf,fun σ v => ?_⟩
  rw [← ha]
  exact level_projector _ _ _ (H σ) hr v

theorem common_level_one_tests (q : ℝ) (hq : 1 < q) (w : D.G)
    (x ε : D.Ω → ℂ) (J : FamilyOp D)
    (residue : ∀ σ, (T σ).q = q)
    (H : ∀ σ, UnitLevel (T σ) (U σ) (E σ) 1)
    (F : ∀ σ, LevelFricke (T σ) (J σ) (pointMass D w σ) (x σ) (ε σ)) :
    ∃ f b : D.G → ℂ, SmoothTest D f ∧ SmoothTest D b ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) = (if c σ ≤ 1 then ip (h σ) v • h σ else 0) ∧
      (∫ g, b g • D.ρ σ g v ∂D.μ) = frickeScalar (c σ) (x σ) (ε σ) •
        (ip (h σ) v • h σ) := by
  have he := compact_level_test D L ho hc E (fun _ _ => rfl)
  have hw := (test_left D he).1 w
  obtain ⟨f,hf,ha⟩ := (testSpace D).smul_mem (levelDensity q)⁻¹ (hu _ (hu _ he).1).2
  obtain ⟨b,hb,hb'⟩ := (testSpace D).smul_mem (levelDensity q)⁻¹ (hu _ (hu _ hw).1).2
  refine ⟨f,b,hf,hb,fun σ v => ?_⟩
  rw [← ha,← hb']
  have a := level_one_actions _ _ _ (H σ) (F σ) (by rw [residue σ]; exact hq) v
  rw [residue σ] at a
  exact a

end QuadraticTwists.Hilbert.Hecke
