import HilbertSpectralMass

/-! §24. Divide the three individual period products by their
geometric and archimedean normalizations. Only the torus square
uses reality of the central value. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped ComplexConjugate

def spectralExp (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.exp (-2 * Real.pi * Module.finrank ℚ F)

theorem spectralExp_pos (F : Type) [Field F] [NumberField F] : 0 < spectralExp F :=
  Real.exp_pos _

variable {F : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ) (hn : ∀ v, 3 ≤ n v)
    (l : InfinitePlace F → ℕ) (hl : ∀ v, 0 < l v)

def spectralGamma : ℝ :=
  ∏ v, Real.Gamma (l v) / (2 * Real.pi) ^ l v

include hl in
theorem spectralGamma_pos : 0 < spectralGamma l := by
  refine Finset.prod_pos fun v _ => div_pos (Real.Gamma_pos_of_pos ?_) (by positivity)
  exact_mod_cast hl v

include hn

theorem spectralMass_mul_den (ρ : ℂ) :
    (spectralMass E n ρ : ℂ) * (spectralDen E n : ℂ) = ρ * conj ρ := by
  rw [spectralMass,← Complex.ofReal_mul,div_mul_cancel₀ _ (spectralDen_pos E n hn).ne',
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem spectralDivision_WW (ρ W : ℂ) (hW : W = ρ * (spectralExp F : ℂ)) :
    W * conj W / (↑(spectralDen E n * spectralExp F ^ 2) : ℂ) =
      (spectralMass E n ρ : ℂ) := by
  have hd := spectralDen_pos E n hn
  have he := spectralExp_pos F
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))).mpr
  rw [Complex.ofReal_mul,← mul_assoc,spectralMass_mul_den E n hn,hW,map_mul,
    Complex.conj_ofReal,Complex.ofReal_pow]
  ring

include hl

theorem spectralDivision_TW (ρ W T L : ℂ)
    (hW : W = ρ * (spectralExp F : ℂ)) (hT : T = ρ * (spectralGamma l : ℂ) * L) :
    T * conj W / (↑(spectralDen E n * spectralGamma l * spectralExp F) : ℂ) =
      (spectralMass E n ρ : ℂ) * L := by
  have hd := spectralDen_pos E n hn
  have he := spectralExp_pos F
  have hg := spectralGamma_pos l hl
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))).mpr
  rw [hW,hT,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
  calc
    _ = ρ * conj ρ * (spectralGamma l : ℂ) * (spectralExp F : ℂ) * L := by ring
    _ = _ := by rw [← spectralMass_mul_den E n hn ρ]; ring

theorem spectralDivision_TT (ρ T L : ℂ)
    (hT : T = ρ * (spectralGamma l : ℂ) * L) (hL : conj L = L) :
    T * conj T / (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ) =
      (spectralMass E n ρ : ℂ) * L ^ 2 := by
  have hd := spectralDen_pos E n hn
  have hg := spectralGamma_pos l hl
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))).mpr
  rw [hT,map_mul,map_mul,Complex.conj_ofReal,hL,Complex.ofReal_mul,Complex.ofReal_pow]
  calc
    _ = ρ * conj ρ * (spectralGamma l : ℂ) ^ 2 * L ^ 2 := by ring
    _ = _ := by rw [← spectralMass_mul_den E n hn ρ]; ring

end QuadraticTwists.Hilbert.Hecke
