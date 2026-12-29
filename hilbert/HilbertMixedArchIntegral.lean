import HilbertMixedPiIntegral
import HilbertMixedRegularJoint

/-! §25. Absolute convergence and integration of the real factors on every orbit. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory NumberField Oscillation

theorem mixed_joint_all (n : ℕ) (hn : 3 ≤ n) (he : Even (n+1)) (δ : Option ℝ) :
    Integrable (mixedRealJoint n δ) (volume.prod volume) ∧
    (∫ p, mixedRealJoint n δ p ∂volume.prod volume) = mixedArch n δ := by
  have hi : Integrable (mixedRealJoint n δ) (volume.prod volume) := by
    cases δ with
    | none => exact mixed_joint_integrable n hn he none (Or.inl rfl)
    | some t =>
      by_cases ht : t = 0
      · exact mixed_joint_integrable n hn he (some t) (Or.inr (congrArg some ht))
      exact (mixed_joint_bound n hn ht).1
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [mixedRealJoint,integral_div,mixedArch]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def mixedArchJoint (n : InfinitePlace F → ℕ) (δ : Option F) (p : InfinitePlace F → ℝ × ℝ) :=
  ∏ j, mixedRealJoint (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j)) (p j)

theorem mixed_arch_integral (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j)
    (he : ∀ j, Even (n j+1)) (δ : Option F) :
    Integrable (mixedArchJoint n δ) (Measure.pi (fun _ => volume.prod volume)) ∧
      (∫ p, mixedArchJoint n δ p ∂Measure.pi (fun _ => volume.prod volume)) =
        ∏ j, mixedArch (n j) (δ.map (fun x => arch IsTotallyReal.isReal x j)) := by
  let d := fun j => δ.map (fun x => arch IsTotallyReal.isReal x j)
  have h := mixed_pi_integral (X := fun _ : InfinitePlace F => ℝ × ℝ)
    (fun _ => volume.prod volume) (fun j => mixedRealJoint (n j) (d j))
    (fun j => (mixed_joint_all (n j) (hn j) (he j) (d j)).1)
  exact ⟨h.1,h.2.trans (Finset.prod_congr rfl fun j _ =>
    (mixed_joint_all (n j) (hn j) (he j) (d j)).2)⟩

end QuadraticTwists.Hilbert.Hecke
