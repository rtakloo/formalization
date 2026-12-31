import Manin.BiquadIndexOrbit
import Manin.BiquadInvariants
import Manin.TorusJacobian

/-! Example 9.3. The orbit classes are independent. The inclusion
from the free orbit lattice to the fixed Picard group has index four,
so restriction to the orbit coordinates scales volume by one fourth. -/
namespace Manin
open Multiplicative MeasureTheory

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

noncomputable def biquadOnOrbit (v : BiquadOrbit S → ℤ) (s : S) : ℤ :=
  v (Quotient.mk (MulAction.orbitRel (Multiplicative BiquadFour) S) s)

theorem biquad_on_orbit_fixed (v : BiquadOrbit S → ℤ) (g : BiquadFour) (s : S) :
    biquadOnOrbit v ((ofAdd g)⁻¹ • s) = biquadOnOrbit v s :=
  congrArg v (Quotient.sound (show MulAction.orbitRel (Multiplicative BiquadFour) S
    ((ofAdd g)⁻¹ • s) s from ⟨(ofAdd g)⁻¹,rfl⟩))

noncomputable def biquadOrbitMap :
    (BiquadOrbit S → ℤ) →ₗ[ℤ] biquadFixedPicard D where
  toFun v := ⟨D.π (biquadOnOrbit v),fun g => by
    rw [← D.map]
    exact congrArg D.π (funext (biquad_on_orbit_fixed v g))⟩
  map_add' v w := Subtype.ext (map_add D.π (biquadOnOrbit v) (biquadOnOrbit w))
  map_smul' k v := Subtype.ext (map_zsmul D.π k (biquadOnOrbit v))

theorem biquad_orbit_map_zero (v : BiquadOrbit S → ℤ)
    (h : biquadOrbitMap D v = 0) : v = 0 := by
  have he : D.π (biquadOnOrbit v) = 0 := congrArg Subtype.val h
  obtain ⟨b,h0,hb⟩ := (D.zero _).mp he
  have hfix : BiquadInvariant b := by
    refine ⟨h0,fun g => ?_⟩
    have heq : (fun x => b (x+g) - b g) = b := by
      apply D.inj _ _ (by simp) h0
      intro s
      rw [D.equiv s g b h0,hb,hb,biquad_on_orbit_fixed]
    exact congrFun heq
  rw [biquad_invariant_zero hfix] at hb
  funext i
  refine Quotient.inductionOn i fun s => ?_
  exact (hb s).symm.trans (map_zero _)

theorem biquad_orbit_map_injective : Function.Injective (biquadOrbitMap D) := by
  intro v w he
  exact sub_eq_zero.mp (biquad_orbit_map_zero D (v-w) (by rw [map_sub,he,sub_self]))

theorem biquad_orbit_map_range :
    (LinearMap.range (biquadOrbitMap D)).toAddSubgroup = biquadBoundaryImage D := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨biquadOnOrbit v,rfl,biquad_on_orbit_fixed v⟩
  · rintro ⟨z,hz,hi⟩
    have hu : ∀ s t, MulAction.orbitRel (Multiplicative BiquadFour) S s t → z s = z t := by
      rintro s t ⟨g,rfl⟩
      simpa only [ofAdd_toAdd,inv_inv] using hi (g⁻¹).toAdd t
    exact ⟨Quotient.lift z hu,Subtype.ext hz⟩

theorem biquad_orbit_map_index :
    Nat.card (biquadFixedPicard D ⧸ LinearMap.range (biquadOrbitMap D)) = 4 := by
  have h := biquad_index D
  rw [← biquad_orbit_map_range D] at h
  exact h

variable [Fintype (BiquadOrbit S)] [DecidableEq (BiquadOrbit S)]

theorem biquad_orbit_map_basis (i : BiquadOrbit S) :
    biquadOrbitMap D (Pi.basisFun ℤ (BiquadOrbit S) i) = biquadOrbitClass D i := by
  apply Subtype.ext
  apply congrArg D.π
  funext s
  simp [biquadOnOrbit,biquadOrbitDivisor,Pi.basisFun_apply,Pi.single_apply]

end Manin
