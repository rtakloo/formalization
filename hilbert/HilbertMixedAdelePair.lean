import HilbertMixedTailFinite
import HilbertMellinClass
import HilbertRestrictedWindow

/-! §25. Finite coordinates of an idèle and an adèle, with the
multiplicative and additive restrictions separated. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 700000

def mixedPair (z : Aˣ) (b : A) : RestrictedProduct (fun w : FinitePlace F => pairAt w)
    mixedBox cofinite :=
  ⟨fun w => ((mellinFiniteUnit w z).val, finiteAxisCoord w b),by
    filter_upwards [mellinFinite_norm z,eventually_cofinite.mpr (integral_cofinite (b,b))] with w hz hb
    refine ⟨hz,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (completion_le w.maximalIdeal _).mpr hb.1⟩

def mixedCylinder (T : Finset (FinitePlace F)) : Subgroup Aˣ where
  carrier := {z | ∀ w ∉ T, ‖(mellinFiniteUnit w z).val‖ = 1}
  one_mem' := by intro w _; simp [mellinFiniteUnit]
  mul_mem' := by
    intro x y hx hy w hw
    have h : mellinFiniteUnit w (x*y) = mellinFiniteUnit w x * mellinFiniteUnit w y :=
      map_mul _ _ _
    rw [h,Units.val_mul,norm_mul,hx w hw,hy w hw,one_mul]
  inv_mem' := by
    intro x hx w hw
    have h : mellinFiniteUnit w x⁻¹ = (mellinFiniteUnit w x)⁻¹ := map_inv _ _
    rw [h,Units.val_inv_eq_inv_val,norm_inv,hx w hw,inv_one]

theorem mixed_pair_window (T : Finset (FinitePlace F)) (z : Aˣ) (b : A) :
    mixedPair z b ∈ restrictedWindow mixedBox T ↔ z ∈ mixedCylinder T ∧ b ∈ cylinder T := by
  constructor
  · intro h
    refine ⟨fun w hw => (h w hw).1,?_⟩
    have hb : (b,b) ∈ (cylinder T).prod (cylinder T) := by
      apply (integral_outside (b,b) T).mpr
      intro w hw
      have he := Metric.mem_closedBall.mp (h w hw).2
      rw [dist_zero_right] at he
      have hi := (completion_le w.maximalIdeal _).mp he
      exact ⟨hi,hi⟩
    exact hb.1
  rintro ⟨hz,hb⟩ w hw
  refine ⟨hz w hw,Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  exact (completion_le w.maximalIdeal _).mpr
    (((integral_outside (b,b) T).mp ⟨hb,hb⟩ w hw).1)

end QuadraticTwists.Hilbert.Hecke
