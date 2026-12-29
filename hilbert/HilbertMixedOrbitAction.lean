import HilbertMixedIndex

/-! §25, v1 lines 5669–5678. The rational coordinates from mixedIndexEquiv
translate the idele and adele arguments simultaneously. Work over a commutative
ring so that the target may be the adelic ring itself. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F A : Type} [Field F] [CommRing A] (φ : F →+* A)

def mixedOrbitMatrix (z : Aˣ) (M : Matrix (Fin 2) (Fin 2) F) (b : A) (D : Aˣ) :
    Matrix (Fin 2) (Fin 2) A :=
  !![(↑(z⁻¹) : A),0;0,1] * φ.mapMatrix M * !![1,b;0,1] * !![(↑D : A),0;0,1]

theorem mixed_orbit_action (δ : Option F) (u : Fˣ) (y : F) (z : Aˣ) (b : A) (D : Aˣ) :
    mixedOrbitMatrix φ z (bruhatRep (mixedBruhatEquiv (δ,u,y))).val b D =
      mixedOrbitMatrix φ (Units.map φ.toMonoidHom u * z) (mixedCell δ) (φ y + b) D := by
  have hl : !![(↑(z⁻¹) : A),0;0,1] * φ.mapMatrix (rowScale (u:F)⁻¹ 1) =
      !![(↑((Units.map φ.toMonoidHom u * z)⁻¹) : A),0;0,1] := by
    rw [_root_.mul_inv_rev, ← map_inv (Units.map φ.toMonoidHom) u]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowScale,RingHom.mapMatrix_apply,Matrix.mul_apply,Fin.sum_univ_two]
  have hr : φ.mapMatrix (unip y) * !![1,b;0,1] = !![1,φ y + b;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unip,RingHom.mapMatrix_apply,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  unfold mixedOrbitMatrix
  rw [mixedIndex_matrix,map_mul,map_mul,← mul_assoc _ _ (φ.mapMatrix (unip y)),
    ← mul_assoc _ _ (φ.mapMatrix (mixedCell δ)),hl,
    mul_assoc _ (φ.mapMatrix (unip y)) _,hr]

theorem mixed_orbit_character (ψ : A → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ y, ψ (φ y) = 1) (f : Matrix (Fin 2) (Fin 2) A → ℂ)
    (δ : Option F) (u : Fˣ) (y : F) (z : Aˣ) (b : A) (D : Aˣ) :
    ψ b * f (mixedOrbitMatrix φ z (bruhatRep (mixedBruhatEquiv (δ,u,y))).val b D) =
      ψ (φ y + b) * f (mixedOrbitMatrix φ (Units.map φ.toMonoidHom u * z)
        (mixedCell δ) (φ y + b) D) := by
  rw [mixed_orbit_action,ha,hp,one_mul]

end QuadraticTwists.Hilbert.Hecke
