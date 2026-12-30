import Manin.PrimeFibers
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.Ideal.GoingUp

/-! §3. Enumerate the finite primes of a number field that remain
after removing an arbitrary finite set of exceptional primes. -/

namespace Manin

open IsDedekindDomain
open scoped NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- Every rational prime has a prime above it in the ring of integers. -/
theorem range_rationalPrimeBelow :
    Set.range (rationalPrimeBelow (K := K)) = {p | Nat.Prime p} := by
  ext n
  constructor
  · rintro ⟨v, rfl⟩
    exact rationalPrimeBelow_prime v
  · intro hn
    change n.Prime at hn
    let p : Ideal ℤ := Ideal.span {(n : ℤ)}
    have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hn.ne_zero)
    haveI : p.IsMaximal := ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hn.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hn)).isMaximal hp
    obtain ⟨P, hP, hL⟩ := Ideal.exists_ideal_liesOver_maximal_of_isIntegral p (𝓞 K)
    let v : HeightOneSpectrum (𝓞 K) :=
      ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot hp P⟩
    refine ⟨v, (Nat.prime_dvd_prime_iff_eq (rationalPrimeBelow_prime v) hn).mp ?_⟩
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, span_rationalPrimeBelow]
    change (n : ℤ) ∈ P.under ℤ
    rw [← hL.over]
    exact Ideal.subset_span (Set.mem_singleton _)

/-- Countably many finite fibers exhaust the finite places. -/
theorem countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  have hf (n : ℕ) : {v : HeightOneSpectrum (𝓞 K) | rationalPrimeBelow v = n}.Finite :=
    Set.finite_of_encard_le_coe (primeFiber_encard_le_finrank (V := id) Function.injective_id n)
  apply Set.countable_univ_iff.mp
  exact (Set.countable_iUnion fun n => (hf n).countable).mono fun v _ =>
    Set.mem_iUnion.mpr ⟨rationalPrimeBelow v, rfl⟩

theorem infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) := by
  have h : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).Infinite := by
    apply Set.Infinite.of_image rationalPrimeBelow
    rw [Set.image_univ, range_rationalPrimeBelow]
    exact Nat.infinite_setOf_prime
  exact Set.infinite_univ_iff.mp h

variable {K}

/-- List the complement exactly once, with no ordering constraint. -/
theorem exists_primeListing (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ V : ℕ → HeightOneSpectrum (𝓞 K), Function.Injective V ∧
      ∀ v, v ∉ S ↔ ∃ n, V n = v := by
  haveI := countable_heightOneSpectrum K
  haveI := infinite_heightOneSpectrum K
  have hs : {v | v ∉ S}.Infinite := by
    simpa only [Set.diff_eq, Set.univ_inter, Set.compl_setOf] using
      Set.infinite_univ.diff S.finite_toSet
  haveI := hs.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥{v | v ∉ S}) := nonempty_equiv_of_countable
  refine ⟨fun n => (e n).val, Subtype.val_injective.comp e.injective, fun v => ?_⟩
  constructor
  · intro hv
    exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩
  · rintro ⟨n, rfl⟩
    exact (e n).property

end Manin
