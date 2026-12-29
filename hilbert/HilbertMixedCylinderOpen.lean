import HilbertMixedAdelePair

/-! §25. The idèle cylinder is open since both the idèle and its
inverse must lie in the open additive cylinder. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 700000

theorem mixed_cylinder_open (T : Finset (FinitePlace F)) : IsOpen (mixedCylinder T : Set Aˣ) := by
  have he : (mixedCylinder T : Set Aˣ) =
      (fun z : Aˣ => z.val) ⁻¹' (cylinder T : Set A) ∩
      (fun z : Aˣ => (z⁻¹).val) ⁻¹' (cylinder T : Set A) := by
    ext z
    change z ∈ mixedCylinder T ↔ (z.val,(z⁻¹).val) ∈ (cylinder T).prod (cylinder T)
    rw [integral_outside]
    constructor
    · intro h w hw
      have h1 := h w hw
      have h2 : ‖((mellinFiniteUnit w z)⁻¹).val‖ = 1 := by
        rw [Units.val_inv_eq_inv_val,norm_inv,h1,inv_one]
      exact ⟨(completion_le w.maximalIdeal _).mp h1.le,
        (completion_le w.maximalIdeal _).mp h2.le⟩
    intro h w hw
    have hu : ‖(mellinFiniteUnit w z).val‖ ≤ 1 := (completion_le _ _).mpr (h w hw).1
    have hv : ‖((mellinFiniteUnit w z)⁻¹).val‖ ≤ 1 := (completion_le _ _).mpr (h w hw).2
    apply le_antisymm hu
    apply (inv_le_one₀ (norm_pos_iff.mpr (mellinFiniteUnit w z).ne_zero)).mp
    rwa [← norm_inv,← Units.val_inv_eq_inv_val]
  rw [he]
  exact ((cylinder_open T).preimage Units.continuous_val).inter
    ((cylinder_open T).preimage (Units.continuous_val.comp continuous_inv))

end QuadraticTwists.Hilbert.Hecke
