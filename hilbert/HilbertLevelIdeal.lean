import HilbertCanonicalHaar

/-! §24. Compute the local exponents of the common level ideal,
including the unit ideal when the exceptional set is empty. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem exponent_prod {ι : Type} (s : Finset ι) (a : ι → Ideal (𝓞 F))
    (hn : ∀ i, a i ≠ 0) (w : P) :
    localExponent (∏ i ∈ s, a i) w = ∑ i ∈ s, localExponent (a i) w := by
  have hp := Associates.irreducible_mk.mpr w.maximalIdeal.irreducible
  unfold localExponent
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,Associates.mk_one,Associates.factors_one,
      Associates.count_zero hp]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,← Associates.mk_mul_mk,
      Associates.count_mul (Associates.mk_ne_zero.mpr (hn i))
        (Associates.mk_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ => hn j)) hp,ih]

theorem exponent_prime_pow (v w : P) (n : ℕ) :
    localExponent (v.maximalIdeal.asIdeal ^ n) w = if v = w then n else 0 := by
  have hp := Associates.irreducible_mk.mpr w.maximalIdeal.irreducible
  have hq := Associates.irreducible_mk.mpr v.maximalIdeal.irreducible
  rw [localExponent,Associates.mk_pow,Associates.count_pow hq.ne_zero hp]
  split
  · subst v
    rw [Associates.count_self hp,mul_one]
  rename_i h
  have he : Associates.mk w.maximalIdeal.asIdeal ≠ Associates.mk v.maximalIdeal.asIdeal :=
    fun e => h (FinitePlace.maximalIdeal_injective
      (HeightOneSpectrum.ext (Associates.mk_injective e.symm)))
  rw [Associates.count_eq_zero_of_ne hp hq he,mul_zero]

variable (E : Finset (FinitePlace F)) (R : ↥E → ℕ)

def wwLevelIdeal : Ideal (𝓞 F) := ∏ v : ↥E, v.val.maximalIdeal.asIdeal ^ R v

theorem wwLevelIdeal_ne : wwLevelIdeal E R ≠ 0 :=
  prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.val.maximalIdeal.irreducible.ne_zero

theorem wwLevelIdeal_exponent (w : P) :
    localExponent (wwLevelIdeal E R) w = if h : w ∈ E then R ⟨w,h⟩ else 0 := by
  rw [wwLevelIdeal,exponent_prod univ (fun v : ↥E => v.val.maximalIdeal.asIdeal ^ R v) (fun v => pow_ne_zero _ v.val.maximalIdeal.irreducible.ne_zero)]
  by_cases hw : w ∈ E
  · rw [dif_pos hw,sum_eq_single_of_mem (⟨w,hw⟩ : ↥E) (mem_univ _),exponent_prime_pow,if_pos rfl]
    intro v _ hv
    rw [exponent_prime_pow,if_neg (fun h => hv (Subtype.ext h))]
  rw [dif_neg hw]
  exact sum_eq_zero fun v _ => (exponent_prime_pow v.val w (R v)).trans
    (if_neg fun (h : v.val = w) => hw (h ▸ v.property))

end QuadraticTwists.Hilbert.Hecke
