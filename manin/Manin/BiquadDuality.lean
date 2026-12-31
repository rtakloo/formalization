import Manin.BiquadDetection
import Manin.BiquadTable
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Example 9.3. Use the character bijection supplied by duality and reciprocity on rational points. The pairing, reciprocity
and geometric identifications remain inputs to the application. -/
namespace Manin
open Set
open scoped Classical

theorem biquad_pairing_order {T K : Type*} [AddCommGroup T] [Fintype T]
    (pair : K ≃ AddChar T ℂ) : Nat.card T = Nat.card K := by
  rw [Nat.card_congr pair,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,AddChar.card_eq]

theorem biquad_group_two {T : Type*} [AddCommGroup T] (h : Nat.card T = 2) :
    Nonempty (T ≃+ ZMod 2) :=
  ⟨addEquivOfPrimeCardEq h (Nat.card_zmod 2)⟩

theorem biquad_not_dense {X Y B : Type*} [TopologicalSpace X]
    {ev : B → X → ℂ} (hc : ∀ b, IsLocallyConstant (ev b))
    (h : brauerSet ev ≠ univ) (d : Y → X) (hd : ∀ y, d y ∈ brauerSet ev) :
    ¬ DenseRange d := by
  intro hD
  apply h
  refine eq_univ_of_forall fun x b => ?_
  have he : ev b = fun _ => 1 :=
    hD.equalizer (hc b).continuous continuous_const (funext fun y => hd y b)
  exact congrFun he x

end Manin
