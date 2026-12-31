import Manin.UnitaryLimits

/-! §§3 and 8. Supply the twisted arithmetic row directly from the
analytic comparison for a nontrivial unitary idèle class character. -/

namespace Manin
open IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

theorem unitary_twist_bounds (hn : ∀ x, ‖χ x‖ = 1) :
    TwistBounds (.twisted (narrowIdealWeight (q := q) χ)) :=
  ⟨unitary_weight_multiplicative χ, fun I => (unitary_weight_norm hn I).le⟩

theorem unitary_twist_input (h : UnitaryCharacter q χ) (hz : UnitaryDeletedZeta q)
    (ht : UnitaryTate q χ) (ht' : UnitaryTate q (unitaryConj χ)) :
    TwistInput (.twisted (narrowIdealWeight (q := q) χ)) := by
  have hχ := unitary_tate_comparison h hz ht
  have hχ' : TateComparison unitaryNorm (fun x => star (χ x))
      (fun I : PrimeToIdeal q => star (narrowIdealWeight χ I)) := by
    have he : narrowIdealWeight (q := q) (unitaryConj χ) =
        fun I => star (narrowIdealWeight χ I) := funext (unitary_weight_conj χ)
    rw [← he]
    exact unitary_tate_comparison (unitary_conj_character h) hz ht'
  obtain ⟨_, hn, _, ha, _, hne⟩ := h
  have hw : ∃ x, χ x ≠ 1 := by
    by_contra! he
    exact hne (MonoidHom.ext he)
  obtain ⟨hp, U, Z, ho, hu, hZ, hsum⟩ := hz
  exact twistInput_of_tate Module.finrank_pos ha (unitaryNorm_arch K) hw
    (fun x => (unitaryNorm_pos x).ne') ho hu hp hZ hsum (unitary_weight_norm hn) hχ hχ' (unitary_weight_multiplicative χ)

theorem unitary_valid_row {F : Type} [Field F] [NumberField F] [Algebra F K]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (h : UnitaryCharacter (primeModulus K S) χ) (hz : UnitaryDeletedZeta (primeModulus K S))
    (ht : UnitaryTate (primeModulus K S) χ) (ht' : UnitaryTate (primeModulus K S) (unitaryConj χ))
    (hk : SimplePoleTauberian) :
    ValidRow (placeNorm V) (twistRow hcov (.twisted (narrowIdealWeight (q := primeModulus K S) χ))) 0 := by
  obtain ⟨hm,hn,A,ha,hχ⟩ := unitary_twist_input h hz ht ht'
  exact validRow_arithmetic hV hcov (ψ := narrowIdealWeight χ) (fun i => (hn i).le)
    (hecke_coordinate_of_continuations hk hm hn ha hχ)

end Manin
