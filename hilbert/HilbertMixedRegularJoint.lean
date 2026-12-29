import HilbertMixedRegularFiber

/-! §25. Joint absolute real regular integral with dz db / |z|. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

def mixedJointMass (n : ℕ) (t : ℝ) :=
  ∫ p, ‖mixedRealJoint n (some t) p‖ ∂volume.prod volume

theorem mixed_cost_nonneg (n : ℕ) : 0 ≤ mixedRealCost n := by
  apply mul_nonneg (norm_nonneg _)
  exact integral_nonneg fun x => by unfold mixedShape; positivity

theorem mixed_joint_bound (n : ℕ) (hn : 3 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    Integrable (mixedRealJoint n (some t)) (volume.prod volume) ∧
    mixedJointMass n t ≤ mixedRealCost n * (2 * π) * min 1 (|t|^(-((↑(n+1:ℕ):ℝ)/2))) := by
  have hk : 4 ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ n+1 by omega)
  obtain ⟨hi,hb⟩ := mixed_radial_integral hk ht
  have hf := fun z => (mixed_regular_fiber n hn t z).2
  have hj : Integrable (mixedRealJoint n (some t)) (volume.prod volume) := by
    apply (integrable_prod_iff (mixed_regular_meas n t).aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun z => (mixed_regular_fiber n hn t z).1),?_⟩
    simp_rw [hf]
    exact hi.const_mul _
  refine ⟨hj,?_⟩
  rw [mixedJointMass,integral_prod _ hj.norm]
  simp_rw [hf]
  rw [integral_const_mul,mul_assoc (mixedRealCost n)]
  exact mul_le_mul_of_nonneg_left hb (mixed_cost_nonneg n)

end QuadraticTwists.Hilbert.Hecke
