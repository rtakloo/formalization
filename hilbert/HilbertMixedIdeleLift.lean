import HilbertMixedFiniteLift
import HilbertMixedIdeleProj

/-! §25. Lift a tuple of local torus points into the idèle cylinder. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_idele_lift (T : Finset (FinitePlace F))
    (y : (∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) :
    ∃ x ∈ mixedCylinder T, mixedIdeleProj T x = y := by
  obtain ⟨a,ha,ea⟩ := mixed_finite_lift T y.1
  let z : A := (fun j => (archCoord j).symm (y.2 j).val,a.val)
  let u : A := (fun j => (archCoord j).symm ((y.2 j)⁻¹).val,(a⁻¹).val)
  have hz : z * u = 1 := by
    refine Prod.ext (funext fun j => ?_) a.val_inv
    change (archCoord j).symm (y.2 j).val * (archCoord j).symm ((y.2 j)⁻¹).val = 1
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  refine ⟨⟨z,u,hz,by rw [mul_comm,hz]⟩,?_,?_⟩
  · intro w hw
    change ‖a.val w.maximalIdeal‖ = 1
    rw [ha w.maximalIdeal (by simpa),norm_one]
  exact Prod.ext (funext fun w => Units.ext (ea w))
    (funext fun j => Units.ext ((archCoord j).apply_symm_apply _))

end QuadraticTwists.Hilbert.Hecke
