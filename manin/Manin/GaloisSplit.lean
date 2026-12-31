import Manin.PrimeFibers
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Data.ZMod.Basic

/-! §6. Outside finitely many primes, a place of prime norm in a
Galois number field forces complete splitting. Separate each pair of
automorphisms by one integral element and exclude the finitely many
prime divisors of the norms of the resulting nonzero differences. -/

namespace Manin

open IsDedekindDomain Filter
open scoped NumberField

variable {E : Type*} [Field E] [NumberField E] {p : ℕ}

theorem exists_int_sub_mem_of_prime_absNorm {P : Ideal (𝓞 E)}
    (hp : p.Prime) (hn : Ideal.absNorm P = p) (x : 𝓞 E) :
    ∃ a : ℤ, x - a ∈ P := by
  classical
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hn
  haveI : Finite (𝓞 E ⧸ P) := Nat.finite_of_card_ne_zero (hn.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 E ⧸ P)
  rw [Nat.card_eq_fintype_card] at hn
  let e := ZMod.ringEquivOfPrime (𝓞 E ⧸ P) hp hn
  obtain ⟨b, hb⟩ := e.surjective (Ideal.Quotient.mk P x)
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
  refine ⟨a, ?_⟩
  apply Ideal.Quotient.eq.mp
  exact hb.symm.trans ((map_intCast e a).trans (map_intCast (Ideal.Quotient.mk P) a).symm)

theorem eventually_separate_integral_aut (E : Type*) [Field E] [NumberField E] :
    ∀ᶠ p : ℕ in atTop, ∀ σ τ : 𝓞 E ≃ₐ[ℤ] 𝓞 E, σ ≠ τ →
      ∃ x, σ x ≠ τ x ∧ Ideal.absNorm (Ideal.span {σ x - τ x}) < p := by
  haveI : Finite (𝓞 E ≃ₐ[ℤ] 𝓞 E) :=
    Finite.of_injective _ (galRestrict ℤ ℚ E (𝓞 E)).symm.injective
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => ?_
  by_cases h : σ = τ
  · exact Eventually.of_forall fun _ hne => (hne h).elim
  obtain ⟨x,hx⟩ := not_forall.mp (mt AlgEquiv.ext h)
  exact (eventually_gt_atTop (Ideal.absNorm (Ideal.span {σ x - τ x}))).mono
    fun _ hlt _ => ⟨x, hx, hlt⟩

theorem injective_comap_of_prime_absNorm {P : Ideal (𝓞 E)}
    (hp : p.Prime) (hn : Ideal.absNorm P = p)
    (hsep : ∀ σ τ : 𝓞 E ≃ₐ[ℤ] 𝓞 E, σ ≠ τ →
      ∃ x, σ x ≠ τ x ∧ Ideal.absNorm (Ideal.span {σ x - τ x}) < p) :
    Function.Injective (fun σ : 𝓞 E ≃ₐ[ℤ] 𝓞 E => P.comap σ) := by
  intro σ τ he
  by_contra hne
  obtain ⟨x,hx,hlt⟩ := hsep σ τ hne
  obtain ⟨a,ha⟩ := exists_int_sub_mem_of_prime_absNorm hp hn (σ x)
  have hb : x - a ∈ P.comap σ := by
    rw [Ideal.mem_comap, map_sub, map_intCast]
    exact ha
  change P.comap σ = P.comap τ at he
  rw [he, Ideal.mem_comap, map_sub, map_intCast] at hb
  have hmem : σ x - τ x ∈ P := by
    simpa only [sub_sub_sub_cancel_right] using P.sub_mem ha hb
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [hn] at hdiv
  exact (not_le.mpr hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr hx)))) hdiv)

theorem eventually_split_of_place_absNorm (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (∃ v : HeightOneSpectrum (𝓞 E), Ideal.absNorm v.asIdeal = p) →
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  filter_upwards [eventually_separate_integral_aut E] with p hsep hp hv
  obtain ⟨v,hv⟩ := hv
  let I := Ideal.span {(p : ℤ)}
  have hn : I ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hbelow : rationalPrimeBelow v = p :=
    (hp.eq_one_or_self_of_dvd _ (hv ▸ rationalPrimeBelow_dvd_absNorm v)).resolve_left
      (rationalPrimeBelow_prime v).ne_one
  have hunder : I = v.asIdeal.under ℤ := by
    simpa only [hbelow] using span_rationalPrimeBelow v
  haveI : I.IsMaximal := by rw [hunder]; infer_instance
  have hmem (σ : 𝓞 E ≃ₐ[ℤ] 𝓞 E) : v.asIdeal.comap σ ∈ I.primesOver (𝓞 E) := by
    refine ⟨inferInstance, ⟨hunder.trans ?_⟩⟩
    ext a
    change algebraMap ℤ (𝓞 E) a ∈ v.asIdeal ↔ σ (algebraMap ℤ (𝓞 E) a) ∈ v.asIdeal
    rw [σ.commutes]
  let F : (𝓞 E ≃ₐ[ℤ] 𝓞 E) → I.primesOver (𝓞 E) := fun σ => ⟨_, hmem σ⟩
  have hi : Function.Injective F := fun _ _ he =>
    injective_comap_of_prime_absNorm hp hv hsep (congrArg Subtype.val he)
  have hu := Set.encard_le_coe_iff_finite_ncard_le.mp (primesOver_encard_le_finrank E hn)
  haveI := hu.1.to_subtype
  refine le_antisymm hu.2 ?_
  calc
    Module.finrank ℚ E = Nat.card (E ≃ₐ[ℚ] E) := by
      rw [Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    _ = Nat.card (𝓞 E ≃ₐ[ℤ] 𝓞 E) := Nat.card_congr (galRestrict ℤ ℚ E (𝓞 E)).toEquiv
    _ ≤ Nat.card (I.primesOver (𝓞 E)) := Nat.card_le_card_of_injective F hi
    _ = _ := Set.Nat.card_coe_set_eq _

end Manin
