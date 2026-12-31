import Manin.UnitarySupport
import Manin.UnitaryDelete
import Manin.UnitaryPole
import Manin.UnitaryLimits

/-! A05. Pass from the ordinary Dedekind zeta function to the deleted
series on actual ideals, retaining the regular part at the pole. -/

namespace Manin

open NumberField UniqueFactorizationMonoid
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

/-- Voight, Quaternion Algebras, §26.2, specialized to the ordinary
ideal series and a neighborhood of the closed right half-plane. -/
def UnitaryFullZeta (K : Type) [Field K] [NumberField K] : Prop :=
  0 < fullZetaResidue K ∧ ∃ (U : Set ℂ) (Z : ℂ → ℂ), IsOpen U ∧
    {s : ℂ | 1 ≤ s.re} ⊆ U ∧ DifferentiableOn ℂ Z U ∧ ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.val : ℂ) ^ (-s))
        (Z s + (fullZetaResidue K : ℂ) / (s - 1))

private noncomputable def fullEquiv :
    PrimeToIdeal (1 : (Ideal (𝓞 K))⁰) ≃ (Ideal (𝓞 K))⁰ where
  toFun I := ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr I.property.1⟩
  invFun I := ⟨I.val, nonZeroDivisors.ne_zero I.property, isCoprime_one_right⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def unitaryZetaFactor (Q : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  ∏ P ∈ unitaryExtra 1 Q, (1 - (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s))

theorem unitaryZetaFactor_diff (Q : (Ideal (𝓞 K))⁰) :
    Differentiable ℂ (unitaryZetaFactor Q) := by
  unfold unitaryZetaFactor
  apply Differentiable.finset_prod
  intro P _
  exact (differentiable_const _).sub (differentiable_id.neg.const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_idealNorm _)).ne')))

theorem unitaryZetaFactor_residue (Q : (Ideal (𝓞 K))⁰) (A : ℝ) :
    unitaryZetaFactor Q 1 * (A : ℂ) = (rayResidue Q A : ℂ) := by
  rw [rayResidue_eq_product A (mem_ideal_prime_factors Q), Complex.ofReal_mul,
    Complex.ofReal_prod, mul_comm]
  congr 1
  refine Finset.prod_bij (fun P _ => P.val) (fun P h =>
    (mem_ideal_prime_factors Q _).mpr ⟨P.property.1, (unitaryExtra_mem P).mp h⟩)
    (fun _ _ _ _ e => Subtype.ext e) ?_ ?_
  · intro p hp
    obtain ⟨h, hd⟩ := (mem_ideal_prime_factors Q p).mp hp
    refine ⟨⟨p, h, fun he => h.not_unit (isUnit_of_dvd_one he)⟩,
      (unitaryExtra_mem _).mpr hd, rfl⟩
  · intro P _
    rw [Complex.cpow_neg_one, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
    rfl

theorem unitary_zeta_delete (Q : (Ideal (𝓞 K))⁰) (s L : ℂ)
    (hs : HasSum (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.val : ℂ) ^ (-s)) L) :
    HasSum (fun I : PrimeToIdeal Q => (idealNorm I : ℂ) ^ (-s))
      (unitaryZetaFactor Q s * L) := by
  have h : HasSum (fun I : PrimeToIdeal (1 : (Ideal (𝓞 K))⁰) =>
      (idealNorm I : ℂ) ^ (-s)) L := by
    simpa only [Function.comp_def, fullEquiv, idealNorm, Complex.ofReal_natCast] using
      (fullEquiv (K := K)).hasSum_iff.mpr hs
  have H := unitaryRestrict_sum (unitary_one_nested Q) _
    (unitary_delete _ (unitary_norm_term_mul s) h (unitaryExtra 1 Q))
  refine H.congr_fun fun I => ?_
  simp only [idealNorm, unitaryRestrict_val]

theorem unitary_deleted_zeta (Q : (Ideal (𝓞 K))⁰) (h : UnitaryFullZeta K) :
    UnitaryDeletedZeta Q := by
  obtain ⟨hp, U, Z, ho, hu, hz, hs⟩ := h
  obtain ⟨G, hg, he⟩ := unitary_pole_mul ho (hu (by simp))
    (unitaryZetaFactor_diff Q).differentiableOn hz (fullZetaResidue K : ℂ)
  refine ⟨?_, U, G, ho, hu, hg, fun s hS => ?_⟩
  · letI := Q.val.finiteQuotientOfFreeOfNeBot (nonZeroDivisors.ne_zero Q.property)
    exact div_pos (mul_pos hp (Nat.cast_pos.mpr Nat.card_pos))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors Q)))
  · have hn : s ≠ 1 := fun e => by simp [e] at hS
    have H := unitary_zeta_delete Q s _ (hs s hS)
    rw [he s hn, unitaryZetaFactor_residue] at H
    exact H

theorem unitaryZetaFactor_one (s : ℂ) :
    unitaryZetaFactor (1 : (Ideal (𝓞 K))⁰) s = 1 := by
  have he : unitaryExtra (1 : (Ideal (𝓞 K))⁰) 1 = ∅ := by
    ext P
    simp only [unitaryExtra_mem, Finset.not_mem_empty, iff_false]
    exact P.property.2
  rw [unitaryZetaFactor, he, Finset.prod_empty]

theorem unitaryZetaFactor_pow (Q : (Ideal (𝓞 K))⁰) {n : ℕ} (hn : 0 < n) :
    unitaryZetaFactor (Q ^ n) = unitaryZetaFactor Q := by
  have he : unitaryExtra 1 (Q ^ n) = unitaryExtra 1 Q := by
    ext P
    rw [unitaryExtra_mem, unitaryExtra_mem]
    exact ⟨P.property.1.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ hn.ne')⟩
  unfold unitaryZetaFactor
  rw [he]

open IsDedekindDomain Filter Topology in
theorem unitary_omitted_full {F : Type} [Field F] [NumberField F] [Algebra F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (χ : NarrowIdele K →* ℂ)
    (hc : Continuous χ) (hn : ∀ x, ‖χ x‖ = 1)
    (hd : ∀ a : Kˣ, χ (narrowDiagonal K a) = 1) (ha : ∀ t, χ (unitaryArch K t) = 1)
    (hu : NarrowUnramified (primeModulus K S) χ) (hne : χ ≠ 1)
    (hz : UnitaryFullZeta K)
    (ht : ∀ η, (η = χ ∨ η = unitaryConj χ) → UnitaryCharacter (primeModulus K S) η →
      UnitaryTate (primeModulus K S) η) (hk : SimplePoleTauberian) :
    let Q := primeModulus K S
    (∀ P : Ideal (𝓞 K), Prime P → (P ∣ Q.val ↔ ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal)) ∧
    rayResidue Q (fullZetaResidue K) = fullZetaResidue K * ∏ v ∈ S, (extensionZeta K v)⁻¹ ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, narrowIdealWeight χ I) / (X : ℂ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => (∑ I ∈ normWindow Q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      atTop (𝓝 0) :=
  unitary_omitted_limits S χ hc hn hd ha hu hne (unitary_deleted_zeta _ hz) ht hk

end Manin
