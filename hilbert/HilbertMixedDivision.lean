import HilbertMixedSignedProduct

/-! §25. Normalize the regular real product by the same denominator
as the mixed spectral period. The remaining factor is finite. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset
variable {F : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ)

def mixedDen : ℝ :=
  spectralDen E n * spectralGamma (fun j => (n j+1)/2) * spectralExp F

theorem mixed_den_pos (hn : ∀ j, 3 ≤ n j) : 0 < mixedDen E n := by
  have hl (j) : 0 < (n j+1)/2 := by have := hn j; omega
  exact mul_pos (mul_pos (spectralDen_pos E n hn) (spectralGamma_pos _ hl)) (spectralExp_pos F)

variable [IsTotallyReal F]

theorem mixed_division (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1))
    (hf : ∀ j, MixedFourierLaw (n j)) (t : Fˣ) :
    (∏ j, mixedArch (n j) (some (arch IsTotallyReal.isReal (t:F) j))) / (mixedDen E n:ℂ) =
      mixedSignedArch n t / ((Real.sqrt (absDiscWW F) * zetaWW E:ℝ):ℂ) := by
  rw [mixedSignedArch,prod_div_distrib,(mixed_arch_product n hn hf he).1,mixedDen,spectralDen]
  simp only [Complex.ofReal_mul,div_eq_mul_inv,mul_inv_rev]
  ring

end QuadraticTwists.Hilbert.Hecke
