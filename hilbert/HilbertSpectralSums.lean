import HilbertSpectralDivision

/-! §24. Divide each finite spectral pairing by its common
normalization. Period identities are used only on the listed
indices. Enlarging the family by zero test weights has no effect. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped ComplexConjugate

def spectralPair {ι : Type} (I : Finset ι) (A lam P Q : ι → ℂ) : ℂ :=
  ∑ i ∈ I, (A i * lam i) * (P i * conj (Q i))

variable {F ι : Type} [Field F] [NumberField F]
    (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ) (hn : ∀ v, 3 ≤ n v)
    (l : InfinitePlace F → ℕ) (hl : ∀ v, 0 < l v)
    (I : Finset ι) (ρ A lam W T L : ι → ℂ)

theorem spectralSum_enlarge (J : Finset ι) (hIJ : I ⊆ J)
    (hA : ∀ i ∈ J, i ∉ I → A i = 0) :
    spectralSum E n I ρ A lam = spectralSum E n J ρ A lam := by
  unfold spectralSum
  exact sum_subset hIJ fun i hi h => by rw [hA i hi h,mul_zero,zero_mul]

variable (hW : ∀ i ∈ I, W i = ρ i * (spectralExp F : ℂ))
    (hT : ∀ i ∈ I, T i = ρ i * (spectralGamma l : ℂ) * L i)
    (hL : ∀ i ∈ I, conj (L i) = L i)

include hn hW in
theorem spectralPair_WW :
    spectralPair I A lam W W / (↑(spectralDen E n * spectralExp F ^ 2) : ℂ) =
      spectralSum E n I ρ A lam := by
  rw [spectralPair,spectralSum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [mul_div_assoc,spectralDivision_WW E n hn _ _ (hW i hi)]
  ring

include hn hl hW hT in
theorem spectralPair_TW :
    spectralPair I A lam T W / (↑(spectralDen E n * spectralGamma l * spectralExp F) : ℂ) =
      spectralSum E n I ρ A (fun i => lam i * L i) := by
  rw [spectralPair,spectralSum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [mul_div_assoc,spectralDivision_TW E n hn l hl _ _ _ _ (hW i hi) (hT i hi)]
  ring

include hn hl hT hL in
theorem spectralPair_TT :
    spectralPair I A lam T T / (↑(spectralDen E n * spectralGamma l ^ 2) : ℂ) =
      spectralSum E n I ρ A (fun i => lam i * L i ^ 2) := by
  rw [spectralPair,spectralSum,Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [mul_div_assoc,spectralDivision_TT E n hn l hl _ _ _ (hT i hi) (hL i hi)]
  ring

end QuadraticTwists.Hilbert.Hecke
