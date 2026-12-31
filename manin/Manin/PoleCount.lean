import Manin.FullRow

/-! Lemma 8.1, trivial character. Apply the same Tauberian theorem
as in the nontrivial case directly to the coefficients counting ideals.
This argument covers every absolute degree. -/

namespace Manin
open Filter Topology IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q : (Ideal (𝓞 K))⁰} {A : ℝ}

theorem pole_count_deleted (hz : UnitaryDeletedZeta q) (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop
      (𝓝 (rayResidue q (fullZetaResidue K))) := by
  obtain ⟨ha,U,Z,ho,hu,hZ,hs⟩ := hz
  let χ := fun _ : PrimeToIdeal q => (1 : ℂ)
  have hn : ∀ i, ‖χ i‖ = 1 := fun _ => norm_one
  have ht := hk (heckeCoeff χ 0) _ U Z (heckeCoeff_zero χ 0)
    (heckeCoeff_nonneg hn (by simp)) ha ho hu hZ (fun s h => by
      have h0 := hs s h
      refine ⟨summable_norm_heckeCoeff 0 hn h0.summable,?_⟩
      have h1 : HasSum (fun i => χ i * (idealNorm i : ℂ) ^ (-s))
          (Z s + (rayResidue q (fullZetaResidue K) : ℂ) / (s - 1)) := by
        simpa only [χ,one_mul] using h0
      have h2 : HasSum (fun i => star (χ i) * (idealNorm i : ℂ) ^ (-s))
          (Z s + (rayResidue q (fullZetaResidue K) : ℂ) / (s - 1)) := by
        simpa only [χ,star_one,one_mul] using h0
      simpa only [star_zero,zero_mul,add_zero,zero_div] using hasSum_heckeCoeff 0 h0 h1 h2)
  simpa [← sum_heckeTerm_normWindow,heckeTerm] using ht

theorem pole_count (q : (Ideal (𝓞 K))⁰) (hz : OrdinaryZetaPole K A)
    (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 (rayResidue q A)) := by
  rw [← ordinary_zeta_residue hz]
  exact pole_count_deleted (unitary_deleted_zeta q (unitaryFullZeta_of_ordinary hz)) hk

theorem pole_ordinary_row (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (hz : OrdinaryZetaPole K A) (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (fieldRow K hcov)
      ((A : ℂ) * ∏ v : S, (extensionZeta K v.val : ℂ)⁻¹) :=
  validRow_field_of_count K hV hcov (pole_count _ hz hk)

end Manin
