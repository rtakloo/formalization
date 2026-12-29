import HilbertWWGoodFactor
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! §25. The residue rings are quotients by powers of the uniformizer.
The zero class has order j, including the trivial quotient for j=0. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem residue_orders {R : Type} [CommRing R] (p : O) (hp : Irreducible p)
    (j r : ℕ) (c : O) (hc : Associated c (p^r)) (π : O →+* R)
    (hs : Function.Surjective π) (ker : ∀ a, π a = 0 ↔ p^j ∣ a) :
    ∃ ord : R → ℕ, (∀ x, x ∣ π c → ord x ≤ min r j) ∧
      (∀ x, Associated x (π p ^ ord x)) := by
  have zero : π p ^ j = 0 := by rw [← map_pow]; exact (ker _).mpr dvd_rfl
  have aux (x : R) : ∃ n : ℕ, n ≤ j ∧ Associated x (π p ^ n) := by
    by_cases h : x = 0
    · exact ⟨j,le_rfl,by rw [h,zero]⟩
    obtain ⟨y,rfl⟩ := hs x
    have hy : y ≠ 0 := fun e => h (by rw [e,map_zero])
    obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy hp
    refine ⟨n,?_,by simpa using hn.map π⟩
    by_contra! he
    exact h ((ker _).mpr (dvd_trans (pow_dvd_pow p he.le) hn.symm.dvd))
  choose ord ho using aux
  refine ⟨ord,?_,fun x => (ho x).2⟩
  intro x hx
  obtain ⟨y,hy⟩ := (ho x).2.dvd_iff_dvd_left.mp hx
  obtain ⟨a,rfl⟩ := hs y
  have h : p^j ∣ c - p^(ord x)*a :=
    (ker _).mp (by rw [map_sub,map_mul,map_pow,hy,sub_self])
  have hd : p^(ord x) ∣ c := by
    have := dvd_add (dvd_trans (pow_dvd_pow p (ho x).1) h) (dvd_mul_right (p^(ord x)) a)
    simpa using this
  exact le_min ((pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).mp (hc.dvd_iff_dvd_right.mp hd)) (ho x).1

open scoped QuotientGroup
open Submodule

theorem dvr_good {K : Type} [Field K] [MeasurableSpace K] [MeasurableAdd (K × K)]
    {μ : Measure (K × K)} [μ.IsAddLeftInvariant]
    (ι : O →+* K) (hi : Function.Injective ι)
    (p : O) (hp : Irreducible p) (r j q : ℕ) (hq : 1 < q)
    (res : Nat.card (O ⧸ Ideal.span {p}) = q)
    (c : O) (hc : Associated c (p^r)) (b : K) (he : ι c = ι (p^j) ^ 2 * b)
    (hm : MeasurableSet (plane ι)) (hv : μ (plane ι) ≤ 1)
    (f : K × K → ℂ) (hf : AEStronglyMeasurable f μ) (hb : ∀ z, ‖f z‖ ≤ 1)
    (hs : ∀ z, f z ≠ 0 → ∀ i l, ∃ a, ι a = ι (p^j) * cell z.1 z.2 b i l)
    (absK : K → ℝ) (hdv : absK (ι (p^j)) = (q:ℝ)^(-(j:ℝ)))
    (hdet : absK (ι (p^j))^2 * absK b = (q:ℝ)^(-(r:ℝ)))
    (α : ℂ) (hα : ‖α‖ = (q:ℝ)^(-(r:ℝ)/2))
    (a : K × K → ℂ) (ha : a =ᵐ[μ] fun z => α * f z) :
    Integrable a μ ∧ massIntegral μ a ≤ ((r:ℝ)+1)*Real.sqrt (absK b) := by
  classical
  let P : Ideal O := Ideal.span {p}
  have hP : P ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp.ne_zero
  letI : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have card : Nat.card (O ⧸ P^j) = q^j := by
    rw [← cardQuot_apply,cardQuot_pow_of_prime hP,cardQuot_apply]
    exact congrArg (fun n : ℕ => n^j) res
  letI : Finite (O ⧸ P^j) := Nat.finite_of_card_ne_zero (by rw [card]; exact pow_ne_zero _ (by omega))
  letI := Fintype.ofFinite (O ⧸ P^j)
  let π := Ideal.Quotient.mk (P^j)
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  choose lift hl using (show Function.Surjective π from surj)
  have ker (y : O) : π y = 0 ↔ p^j ∣ y := by
    unfold π P
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  obtain ⟨ord,val,gen⟩ := residue_orders p hp j r c hc π surj ker
  have hd : ι (p^j) ≠ 0 := fun h => pow_ne_zero j hp.ne_zero (hi (h.trans (map_zero ι).symm))
  exact good_ww_factor ι hi π lift hl _ c hd ker b he (π p) r j q hq
    (Nat.card_eq_fintype_card.symm.trans card) ord val gen hm hv f hf hb hs absK hdv hdet α hα a ha

end QuadraticTwists.Hilbert.Hecke
