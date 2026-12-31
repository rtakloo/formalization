import Manin.UnitaryRestore

/-! A12. The trivial character on the actual norm windows, obtained from
the ordinary deleted zeta series by the simple-pole Tauberian theorem. -/

namespace Manin

open NumberField Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem unitary_trivial_windows (q : (Ideal (𝓞 K))⁰) (hz : UnitaryFullZeta K)
    (hk : SimplePoleTauberian) :
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight (1 : NarrowIdele K →* ℂ) I) /
      (X : ℂ)) atTop (𝓝 (rayResidue q (fullZetaResidue K) : ℂ)) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight (1 : NarrowIdele K →* ℂ) I)) /
      (X : ℂ)) atTop (𝓝 (rayResidue q (fullZetaResidue K) : ℂ)) := by
  obtain ⟨ha, U, Z, ho, hu, hZ, hs⟩ := unitary_deleted_zeta q hz
  let c : PrimeToIdeal q → ℂ := fun _ => 1
  have hn (I : PrimeToIdeal q) : ‖c I‖ = 1 := norm_one
  have h := hk (heckeCoeff c 0) _ U Z (heckeCoeff_zero c 0)
    (heckeCoeff_nonneg hn (by simp)) ha ho hu hZ (fun s hS => by
      have h₀ := hs s hS
      refine ⟨summable_norm_heckeCoeff 0 hn h₀.summable, ?_⟩
      have h₁ : HasSum (fun I => c I * (idealNorm I : ℂ) ^ (-s))
          (Z s + (rayResidue q (fullZetaResidue K) : ℂ) / (s - 1)) := by
        simpa only [c, one_mul] using h₀
      have h₂ : HasSum (fun I => star (c I) * (idealNorm I : ℂ) ^ (-s))
          (Z s + (rayResidue q (fullZetaResidue K) : ℂ) / (s - 1)) := by
        simpa only [c, star_one, one_mul] using h₀
      simpa only [star_zero, zero_mul, add_zero, zero_div] using hasSum_heckeCoeff 0 h₀ h₁ h₂)
  have ht : Tendsto (fun X : ℝ => (∑ _I ∈ normWindow q X, (1 : ℂ)) / (X : ℂ))
      atTop (𝓝 (rayResidue q (fullZetaResidue K) : ℂ)) := by
    simpa only [← sum_heckeTerm_normWindow, heckeTerm, zero_mul, Complex.zero_re, add_zero,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_one] using
      (Filter.tendsto_ofReal_iff.mpr h)
  simpa only [unitary_weight, MonoidHom.one_apply, star_one] using And.intro ht ht

end Manin
