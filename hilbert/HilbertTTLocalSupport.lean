import HilbertTTRegularClass
import HilbertTTRegularChange
import HilbertTTShellCount
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! §§26–27, v1 lines 5782–5808 and 6098–6111. Entry and determinant
tests on scalar multiples of actual regular matrices, and the number
of realized valuation shells. Haar integration is a separate step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix Multiplicative
variable {K : Type*} [Field K] (v : Valuation K ℤₘ₀)

def ttVal (n : ℤ) : ℤₘ₀ := ↑(ofAdd (-n))

theorem ttVal_mul (i j : ℤ) : ttVal i * ttVal j = ttVal (i+j) := by
  unfold ttVal
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

theorem ttVal_le (i : ℤ) : ttVal i ≤ 1 ↔ 0 ≤ i := by
  change (↑(ofAdd (-i)) : ℤₘ₀) ≤ ↑(ofAdd (0:ℤ)) ↔ _
  rw [WithZero.coe_le_coe]
  change -i ≤ 0 ↔ _
  omega

theorem ttVal_eq (i j : ℤ) : ttVal i = ttVal j ↔ i = j := by
  simp [ttVal]

def ttLocalTest (r : ℤ) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  v M.det = ttVal r ∧ ∀ i j, v (M i j) ≤ 1

variable {t : K} {A B : ℤ}

theorem tt_local_support (ht : t ≠ 1)
    (hu : v (t/(1-t)) = ttVal A) (hw : v (1+t/(1-t)) = ttVal B)
    (r ℓ β γ : ℤ) (z a b : Kˣ)
    (hz : v (z : K) = ttVal ℓ) (ha : v (a : K) = ttVal β) (hb : v (b : K) = ttVal γ) :
    ttLocalTest v r ((z:K) • ttRegularMatrix t (a,b)) ↔
      β+γ = r+B-2*ℓ ∧ 0 ≤ ℓ ∧ ℓ ≤ r+B ∧ -ℓ ≤ γ ∧ γ ≤ r+A-ℓ := by
  have hd : 1-t ≠ 0 := sub_ne_zero.mpr ht.symm
  have h1 : 1+t/(1-t) = (1-t)⁻¹ := by field_simp
  rw [h1, map_inv₀] at hw
  have hv : v (1-t) = ttVal (-B) := by
    rw [← inv_inv (v (1-t)), hw]
    simp [ttVal]
  have ht' : v t = ttVal (A + -B) := by
    rw [← ttVal_mul, ← hu, ← hv, ← map_mul, div_mul_cancel₀ _ hd]
  have hm : (z:K) • ttRegularMatrix t (a,b) = ttFactor (t,(z:K),(a:K),(b:K)) := by
    rw [ttFactor_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ttRegularMatrix,mul_assoc]
  have hdet : ((z:K) • ttRegularMatrix t (a,b)).det = (z:K)*(z:K)*((a:K)*(b:K)*(1-t)) := by
    rw [Matrix.det_smul,ttRegularMatrix_det]
    simp [pow_two]
  unfold ttLocalTest
  rw [hdet, hm, ttFactor_entries]
  simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul,hz,ha,hb,ht',hv,ttVal_mul,ttVal_le,ttVal_eq]
  omega

def ttRealized (t : K) (r : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  ∃ z a b : Kˣ, v (z:K) = ttVal p.1 ∧ v (a:K) = ttVal p.2.1 ∧
    v (b:K) = ttVal p.2.2 ∧ ttLocalTest v r ((z:K) • ttRegularMatrix t (a,b))

variable [v.IsDiscrete]

theorem tt_realized_iff (ht : t ≠ 1)
    (hu : v (t/(1-t)) = ttVal A) (hw : v (1+t/(1-t)) = ttVal B)
    (r ℓ β γ : ℤ) :
    ttRealized v t r (ℓ,β,γ) ↔
      β+γ = r+B-2*ℓ ∧ 0 ≤ ℓ ∧ ℓ ≤ r+B ∧ -ℓ ≤ γ ∧ γ ≤ r+A-ℓ := by
  have hs (n : ℤ) : ∃ x : Kˣ, v (x:K) = ttVal n := by
    obtain ⟨x,hx⟩ := Valuation.IsDiscrete.surj v (ttVal n)
    have hn : x ≠ 0 := by
      intro h
      rw [h,map_zero] at hx
      exact WithZero.coe_ne_zero hx.symm
    exact ⟨Units.mk0 x hn,hx⟩
  constructor
  · rintro ⟨z,a,b,hz,ha,hb,h⟩
    exact (tt_local_support v ht hu hw r ℓ β γ z a b hz ha hb).mp h
  · intro h
    obtain ⟨z,hz⟩ := hs ℓ
    obtain ⟨a,ha⟩ := hs β
    obtain ⟨b,hb⟩ := hs γ
    exact ⟨z,a,b,hz,ha,hb,(tt_local_support v ht hu hw r ℓ β γ z a b hz ha hb).mpr h⟩

theorem tt_realized_count (ht : t ≠ 1)
    (hu : v (t/(1-t)) = ttVal A) (hw : v (1+t/(1-t)) = ttVal B)
    (r : ℤ) :
    (Nat.card {p // ttRealized v t r p} : ℤ) =
      if 0 ≤ r+A ∧ 0 ≤ r+B then (r+A+1)*(r+B+1) else 0 := by
  let e : {p // ttRealized v t r p} ≃ ttShell r A B :=
    { toFun := by
        rintro ⟨⟨ℓ,β,γ⟩,h⟩
        rw [tt_realized_iff v ht hu hw] at h
        refine ⟨(ℓ,β+γ,-β),?_⟩
        dsimp only
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      invFun := by
        rintro ⟨⟨ℓ,j,i⟩,h⟩
        dsimp only at h
        refine ⟨(ℓ,-i,i+j),?_⟩
        rw [tt_realized_iff v ht hu hw]
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      left_inv := by
        rintro ⟨⟨ℓ,β,γ⟩,h⟩
        apply Subtype.ext
        simp
      right_inv := by
        rintro ⟨⟨ℓ,j,i⟩,h⟩
        apply Subtype.ext
        simp }
  rw [Nat.card_congr e, tt_shell_count]

end QuadraticTwists.Hilbert.Hecke
