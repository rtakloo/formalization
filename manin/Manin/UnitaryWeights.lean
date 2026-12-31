import Manin.NarrowConductor

/-! Lemma 8.1. Represent each integral ideal away from q by the idèle
obtained by multiplying single-place uniformizers to its prime exponents. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryIdealIdele (I : PrimeToIdeal q) : NarrowIdele K :=
  (idealExponentEquiv q I).prod fun P n => (narrow_uniformizer_exists P).choose ^ n

theorem unitaryIdealIdele_multiplicative :
    IdealMultiplicative (unitaryIdealIdele (q := q)) := by
  have he (I : PrimeToIdeal q) (f : PrimeAway q →₀ ℕ)
      (h : I.val = (idealOfExponents f).val) : idealExponentEquiv q I = f :=
    (idealExponentEquiv q).eq_symm_apply.mp (Subtype.ext h)
  constructor
  · intro I hi
    have hz : idealExponentEquiv q I = 0 := he I 0 (by simp [idealOfExponents, hi])
    rw [unitaryIdealIdele, hz, Finsupp.prod_zero_index]
  · intro I J L hl
    have ha : idealExponentEquiv q L = idealExponentEquiv q I + idealExponentEquiv q J := by
      apply he
      change L.val = (idealExponentEquiv q I + idealExponentEquiv q J).prod (fun P n => P.val ^ n)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
        prod_idealExponentEquiv, prod_idealExponentEquiv, hl]
    unfold unitaryIdealIdele
    rw [ha, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]

theorem unitaryIdealIdele_prime (P : PrimeAway q) :
    unitaryIdealIdele (primeToIdealOfPrime P) = (narrow_uniformizer_exists P).choose := by
  have he : idealExponentEquiv q (primeToIdealOfPrime P) = Finsupp.single P 1 := by
    apply (idealExponentEquiv q).eq_symm_apply.mp
    apply Subtype.ext
    change P.val = (Finsupp.single P 1).prod (fun Q n => Q.val ^ n)
    rw [Finsupp.prod_single_index (h := fun (Q : PrimeAway q) (n : ℕ) => Q.val ^ n) (pow_zero _), pow_one]
  rw [unitaryIdealIdele, he, Finsupp.prod_single_index
    (h := fun Q n => (narrow_uniformizer_exists Q).choose ^ n) (pow_zero _), pow_one]

theorem unitary_weight (χ : NarrowIdele K →* ℂ) (I : PrimeToIdeal q) :
    narrowIdealWeight χ I = χ (unitaryIdealIdele I) := by
  simp only [narrowIdealWeight, unitaryIdealIdele, Finsupp.prod, map_prod, map_pow]

theorem unitary_weight_multiplicative (χ : NarrowIdele K →* ℂ) :
    IdealMultiplicative (narrowIdealWeight (q := q) χ) := by
  simp only [show narrowIdealWeight (q := q) χ = fun I => χ (unitaryIdealIdele I)
    from funext (unitary_weight χ)]
  exact idealMultiplicative_comp unitaryIdealIdele_multiplicative χ

theorem unitary_weight_norm {χ : NarrowIdele K →* ℂ} (hn : ∀ x, ‖χ x‖ = 1)
    (I : PrimeToIdeal q) : ‖narrowIdealWeight χ I‖ = 1 := by
  rw [unitary_weight, hn]

/-- Unramifiedness makes the value independent of the chosen uniformizer. -/
theorem unitary_weight_prime {χ : NarrowIdele K →* ℂ} (hu : NarrowUnramified q χ)
    {P : PrimeAway q} {x : NarrowIdele K} (hx : NarrowUniformizer P x) :
    narrowIdealWeight χ (primeToIdealOfPrime P) = χ x := by
  rw [unitary_weight, unitaryIdealIdele_prime]
  let y := (narrow_uniformizer_exists P).choose
  have hy : NarrowUniformizer P y := (narrow_uniformizer_exists P).choose_spec
  have h (w : HeightOneSpectrum (𝓞 K)) : x.val.2 w * x.inv.2 w = 1 :=
    congrArg (fun a : AdeleRing (𝓞 K) K => a.2 w) x.val_inv
  have he : χ (y * x⁻¹) = 1 := by
    apply hu (narrowPlace P) P.property.2
    · change y.val.1 * x.inv.1 = 1
      rw [hy.1.trans hx.1.symm]
      exact congrArg (fun a : AdeleRing (𝓞 K) K => a.1) x.val_inv
    · change Valued.v (y.val.2 (narrowPlace P) * x.inv.2 (narrowPlace P)) = 1
      rw [map_mul, hy.2.1, ← hx.2.1, ← map_mul, h, map_one]
    · intro w hw
      change y.val.2 w * x.inv.2 w = 1
      rw [(hy.2.2 w hw).trans (hx.2.2 w hw).symm, h]
  change χ y = χ x
  rw [← inv_mul_cancel_right y x, map_mul, he, one_mul]

noncomputable def unitaryConj (χ : NarrowIdele K →* ℂ) : NarrowIdele K →* ℂ :=
  (starRingEnd ℂ).toMonoidHom.comp χ

theorem unitary_weight_conj (χ : NarrowIdele K →* ℂ) (I : PrimeToIdeal q) :
    narrowIdealWeight (unitaryConj χ) I = star (narrowIdealWeight χ I) := by
  rw [unitary_weight, unitary_weight]
  rfl

end Manin
