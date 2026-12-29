import HilbertMixedRealFourier
import HilbertMixedReciprocal
import HilbertMellinReal
import HilbertSpectralDivision

/-! §25. Real exceptional cells with dz/|z|, followed by their finite product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex Finset

def mixedArch (n : ℕ) (δ : Option ℝ) : ℂ :=
  ∫ z : ℝ, (∫ b : ℝ, charOne b * realProjector n (mixedMatrix z δ b)) / (↑|z| : ℂ)

theorem mixed_gamma (n : ℕ) (hn : 3 ≤ n) :
    (∫ z : ℝ, mixedRealValue n z / (↑|z| : ℂ)) =
      ↑(projMass n * (Real.Gamma ((n+1)/2 : ℕ) / (2 * Real.pi)^((n+1)/2)) *
        Real.exp (-2*Real.pi)) := by
  let l := (n+1)/2
  have h (z : ℝ) : mixedRealValue n z / (↑|z| : ℂ) =
      (↑(projMass n * Real.exp (-2*Real.pi)) : ℂ) * (lowestWhittaker l z / (↑|z| : ℂ)) := by
    simp only [mixedRealValue,lowestWhittaker,l,neg_mul]
    split <;> simp [ofReal_mul,mul_div_assoc]
  simp_rw [h]
  rw [integral_const_mul,mellinReal_zero l (by unfold l; omega),← ofReal_mul]
  unfold l
  rw [mul_right_comm]

theorem mixed_arch_identity (n : ℕ) (hn : 3 ≤ n) (hf : MixedFourierLaw n)
    (he : Even (n+1)) :
    mixedArch n none =
      ↑(projMass n * (Real.Gamma ((n+1)/2 : ℕ) / (2 * Real.pi)^((n+1)/2)) *
        Real.exp (-2*Real.pi)) := by
  unfold mixedArch
  simp_rw [mixed_real_fourier n hf he]
  exact mixed_gamma n hn

theorem mixed_arch_weyl (n : ℕ) (hf : MixedFourierLaw n) (he : Even (n+1)) :
    mixedArch n (some 0) = I^(n+1) * mixedArch n none := by
  unfold mixedArch
  simp_rw [mixed_real_fourier_weyl n hf he,mixed_real_fourier n hf he,mul_div_assoc]
  rw [integral_const_mul,mixed_reciprocal (mixedRealValue n)]

theorem mixed_arch_product {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (n : InfinitePlace F → ℕ) (hn : ∀ v, 3 ≤ n v) (hf : ∀ v, MixedFourierLaw (n v))
    (he : ∀ v, Even (n v+1)) :
    let M := ((∏ v, projMass (n v)) * spectralGamma (fun v => (n v+1)/2) * spectralExp F : ℝ)
    (∏ v, mixedArch (n v) none) = (M : ℂ) ∧
    (∏ v, mixedArch (n v) (some 0)) = (∏ v, I^(n v+1)) * (M : ℂ) := by
  intro M
  have h : (∏ v, mixedArch (n v) none) = (M : ℂ) := by
    simp_rw [fun v => mixed_arch_identity (n v) (hn v) (hf v) (he v)]
    rw [← ofReal_prod,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
      InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyReal.nrComplexPlaces_eq_zero,
      add_zero]
    unfold M spectralGamma spectralExp
    rw [IsTotallyReal.finrank,mul_comm (-2*Real.pi),Real.exp_nat_mul]
  refine ⟨h,?_⟩
  simp_rw [fun v => mixed_arch_weyl (n v) (hf v) (he v)]
  rw [prod_mul_distrib,h]

end QuadraticTwists.Hilbert.Hecke
