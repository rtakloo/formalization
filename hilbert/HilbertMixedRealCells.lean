import HilbertMixedRealProduct

/-! §25. Real products and the sign in the Weyl contribution. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F]
variable (n : InfinitePlace F → ℕ)

def mixedInfinitySign : ℂ := ∏ j, Complex.I ^ (n j+1)

def mixedRealCells (weyl : Bool) : ℂ :=
  ∏ j, ∫ p, mixedRealJoint (n j) (if weyl then some 0 else none) p ∂volume.prod volume

theorem mixed_infinity_sq (even : ∀ j, Even (n j+1)) : mixedInfinitySign n ^ 2 = 1 := by
  rw [mixedInfinitySign,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro j _
  rw [← mixed_real_sign (n j) (even j),← pow_mul,mul_comm,pow_mul]
  simp

theorem mixed_real_cells [IsTotallyReal F] (hn : ∀ j, 3 ≤ n j)
    (hf : ∀ j, MixedFourierLaw (n j)) (he : ∀ j, Even (n j+1)) (weyl : Bool) :
    mixedRealCells n weyl = (if weyl then mixedInfinitySign n else 1) *
      (↑((∏ j, projMass (n j)) * spectralGamma (fun j => (n j+1)/2) * spectralExp F):ℂ) := by
  have h := mixed_arch_product n hn hf he
  unfold mixedRealCells
  cases weyl
  · simp only [Bool.false_eq_true,if_false,one_mul]
    simp_rw [fun j => mixed_joint_integral (n j) (hn j) (he j) none (Or.inl rfl)]
    exact h.1
  · simp only [if_true]
    simp_rw [fun j => mixed_joint_integral (n j) (hn j) (he j) (some 0) (Or.inr rfl)]
    exact h.2

end QuadraticTwists.Hilbert.Hecke
