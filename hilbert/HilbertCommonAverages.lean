import HilbertLocalTestTheorem
import HilbertCompactLevel

/-! §23. Simultaneous realization of the basic operators. The
compact-open sets Kᵣ and Fricke elements wᵣ are chosen before σ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable (D : TestDual) (label : D.Ω → LocalLabel) (x : D.Ω → ℝ) (h : ∀ σ, D.X σ)
  (S : ∀ σ, ShellOperators (h σ) (label σ).1 (x σ:ℂ) (labelSign (label σ).2:ℂ))

structure CommonAverages (q : ℝ) (U : FamilyOp D) where
  E : ℕ → FamilyOp D
  K : ℕ → Set D.G
  compact : ∀ r, IsCompact (K r)
  opn : ∀ r, IsOpen (K r)
  level : ∀ r σ v, E r σ v = (D.μ.real (K r))⁻¹ • ∫ g in K r, D.ρ σ g v ∂D.μ
  W : ℕ → D.G
  fricke : ∀ r σ, (S σ).J r = pointMass D (W r) σ
  cutoff : ∀ r σ, (S σ).E r =
    (if r = 1 then (levelDensity q)⁻¹ else 1) • (U σ * E r σ * U σ)
  companion : ∀ σ, (S σ).V =
    (levelDensity q)⁻¹ • (U σ * pointMass D (W 1) σ * E 1 σ * U σ)

theorem common_averages {q : ℝ} {U : FamilyOp D} (B : CommonAverages D label x h S q U)
    (hu : twoSidedAverage D U) : CommonTests D label x h S := by
  have he (r) := compact_level_test D (B.K r) (B.opn r) (B.compact r) (B.E r) (B.level r)
  constructor
  · intro r _
    have eq : (fun σ => (S σ).E r) =
        (if r = 1 then (levelDensity q)⁻¹ else 1) • (U * B.E r * U) := funext (B.cutoff r)
    rw [eq]
    exact (testSpace D).smul_mem _ (hu _ (hu _ (he r)).1).2
  · have eq : (fun σ => (S σ).V) =
        (levelDensity q)⁻¹ • (U * pointMass D (B.W 1) * B.E 1 * U) := funext B.companion
    rw [eq,mul_assoc U]
    have ht := (test_left D (he 1)).1 (B.W 1)
    exact (testSpace D).smul_mem _ (hu _ (hu _ ht).1).2
  intro r
  rw [show (fun σ => (S σ).J r) = pointMass D (B.W r) from funext (B.fricke r)]
  exact point_average D (B.W r)

include S in
theorem common_exact_cutoff (H : CommonTests D label x h S) (r : ℕ) (hr : 1 ≤ r) :
    ∃ f : D.G → ℂ, SmoothTest D f ∧ ∀ σ v,
      (∫ g, f g • D.ρ σ g v ∂D.μ) =
        if (label σ).1 ≤ r then inner (𝕜:=ℂ) (h σ) v • h σ else 0 := by
  obtain ⟨f,hf,he⟩ := H.cutoff r hr
  refine ⟨f,hf,fun σ v => ?_⟩
  have hh : (S σ).E r v = ∫ g, f g • D.ρ σ g v ∂D.μ := he σ v
  rw [← hh,(S σ).cutoff r hr]
  split <;> simp

end QuadraticTwists.Hilbert.Hecke
