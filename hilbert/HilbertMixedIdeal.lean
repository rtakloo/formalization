import HilbertIndexRange
import HilbertSphericalCover

/-! §25. The good mixed-cell weights form the inverse square root
of the absolute ideal norm, including the empty product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Real Finset
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem mixed_shell_product (r : Places S K → ℕ) :
    (∏ j, shellWeight (goodPlace j) (r j)) = (Ideal.absNorm (idealIndex r):ℝ)^(-(1:ℝ)/2) := by
  rw [norm_index,size,← finset_prod_rpow univ (fun j => normP j ^ r j) (fun j _ => by unfold normP; positivity)]
  apply prod_congr rfl
  intro j _
  have hp : 0 ≤ normP j := le_trans (by norm_num) (normP_lower j)
  rw [shellWeight,show (goodPlace j).maximalIdeal.asIdeal = j.val from
    congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime j)),
    ← Real.rpow_natCast,← Real.rpow_mul hp]
  unfold normP
  ring_nf

theorem mixed_shell_ideal (I : Ideal (𝓞 F))
    (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (hc : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    (∏ j : Places S K, shellWeight (goodPlace j) (heckeExponents I j)) =
      (Ideal.absNorm I:ℝ)^(-(1:ℝ)/2) := by
  rw [mixed_shell_product,full_index hl hu hc]

end QuadraticTwists.Hilbert.Hecke
