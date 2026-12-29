import HilbertRationalBruhat
import HilbertMixedCells

/-! §25, v1 lines 5669–5672. Parametrize rational classes along
the two Bruhat branches. The upper branch represents the identity
double coset. The open branch indexes the Weyl double coset at
zero and the remaining T–N double cosets at nonzero parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix
variable {F : Type} [Field F]

def mixedBruhatEquiv : (Option F × (Fˣ × F)) ≃ BruhatIndex F where
  toFun
    | (none,z,b) => .inl (z⁻¹,-b/(z:F))
    | (some t,z,b) => .inr (z⁻¹,t/(z:F),b)
  invFun
    | .inl (r,b) => (none,r⁻¹,-b/(r:F))
    | .inr (r,x,b) => (some (x/(r:F)),r⁻¹,b)
  left_inv := by
    rintro ⟨(_|t),z,b⟩ <;> simp [div_eq_mul_inv,z.ne_zero,mul_assoc]
  right_inv := by
    rintro (⟨r,b⟩|⟨r,x,b⟩) <;> simp [div_eq_mul_inv,r.ne_zero,mul_assoc]

def mixedIndexEquiv : (Option F × (Fˣ × F)) ≃ RationalPGL F :=
  mixedBruhatEquiv.trans bruhatEquiv

theorem mixedIndex_class (p : Option F × (Fˣ × F)) :
    mixedIndexEquiv p = bruhatClass (mixedBruhatEquiv p) := rfl

theorem mixedIndex_none (z : Fˣ) (b : F) :
    mixedIndexEquiv (none,z,b) = bruhatClass (.inl (z⁻¹,-b/(z:F))) := rfl

theorem mixedIndex_some (t : F) (z : Fˣ) (b : F) :
    mixedIndexEquiv (some t,z,b) = bruhatClass (.inr (z⁻¹,t/(z:F),b)) := rfl

def mixedCell : Option F → Matrix (Fin 2) (Fin 2) F
  | none => 1
  | some t => mixed t

theorem mixedIndex_matrix (a : Option F) (z : Fˣ) (b : F) :
    (bruhatRep (mixedBruhatEquiv (a,z,b))).val =
      rowScale (z:F)⁻¹ 1 * mixedCell a * unip b := by
  cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [mixedBruhatEquiv,bruhatRep,upperRep,cell,rowScale,mixedCell,mixed,unip,
      Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

theorem mixedIndex_weyl (z : Fˣ) (b : F) :
    (bruhatRep (mixedBruhatEquiv (some (0:F),z,b))).val =
      rowScale (z:F)⁻¹ 1 * !![0,-1;1,0] * unip b := by
  rw [mixedIndex_matrix]
  simp only [mixedCell,mixed,neg_zero]

end QuadraticTwists.Hilbert.Hecke
