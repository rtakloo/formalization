import Manin.ArithmeticRows
import Manin.RowContacts

/-! §3, (3.5). Fix the summation index of each coordinate explicitly so
that the convolution formula retains the original integral ideals. -/

namespace Manin
open Filter Topology IsDedekindDomain
open scoped NumberField nonZeroDivisors

/-- Only local bounds are needed to regularize the twisted series. -/
def RowBounds (r : PrimeRow) : Prop :=
  (∃ N : ℕ, ∀ v, Fintype.card (r.primes v) ≤ N) ∧
  (∀ v x, 0 < r.degree v x) ∧ (∀ v x, ‖r.phase v x‖ ≤ 1)

theorem rowBounds_missing : RowBounds missingRow := by
  obtain ⟨hc,hd,hp,_⟩ := validRow_missing (fun _ => 1)
  exact ⟨hc,hd,hp⟩

theorem rowBounds_arithmetic {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {Q : (Ideal (𝓞 E))⁰} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hQ : ∀ P : Ideal (𝓞 E), Prime P →
      (¬ P ∣ Q.val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal))
    {χ : PrimeToIdeal Q → ℂ} (hn : ∀ i, ‖χ i‖ ≤ 1) :
    RowBounds (arithmeticRow hQ χ) := by
  refine ⟨⟨Module.finrank K E,fun v => ?_⟩,fun v P => relativePrime_inertiaDeg_pos P.property,
    fun _ _ => hn _⟩
  rw [← Nat.cast_le (α := ENat),← ENat.card_eq_coe_fintype_card]
  exact relativePrimes_encard_le_finrank E (V v)

def RowExpansion {α : Type} (q : ℕ → ℝ) (r : PrimeRow)
    (L : α → ℝ) (weight : α → ℂ) : Prop :=
  (∀ b, {i | L i ≤ b}.Finite) ∧ IntervalBound L weight ∧
    ∃ f : α ≃ ((Σ v, r.primes v) →₀ ℕ),
      (∀ i, L i = (f i).sum (fun p k => k • rowLog q r p.1 p.2)) ∧
      (∀ i, weight i = (f i).prod (fun p k => rowWeight q r p.1 p.2 ^ k))

theorem rowExpansion_missing (q : ℕ → ℝ) :
    RowExpansion q missingRow (fun _ : Unit => 0) (fun _ => 1) := by
  letI : ∀ v, IsEmpty (missingRow.primes v) := fun _ => inferInstanceAs (IsEmpty Empty)
  letI : IsEmpty (Σ v, missingRow.primes v) := ⟨fun p => isEmptyElim p.2⟩
  refine ⟨fun _ => Set.toFinite _,intervalBound_missing,Equiv.ofUnique _ _,?_,?_⟩
  · exact fun _ => (Finset.sum_eq_zero fun p _ => isEmptyElim p).symm
  · exact fun _ => (Finset.prod_eq_one fun p _ => isEmptyElim p).symm

theorem rowExpansion_ideal {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {Q : (Ideal (𝓞 E))⁰} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V)
    (hQ : ∀ P : Ideal (𝓞 E), Prime P →
      (¬ P ∣ Q.val ↔ ∃ n, P.under (𝓞 K) = (V n).asIdeal))
    {χ : PrimeToIdeal Q → ℂ} (hm : IdealMultiplicative χ) (hn : ∀ I, ‖χ I‖ ≤ 1)
    {c : ℝ} (hc : Tendsto (fun X : ℝ => ((normWindow Q X).card : ℝ) / X) atTop (𝓝 c)) :
    RowExpansion (placeNorm V) (arithmeticRow hQ χ)
      (fun i => Real.log (idealNorm i)) (fun i => χ i / (idealNorm i : ℂ)) := by
  classical
  let e := primeIndexEquiv hV hQ
  have heq (P : PrimeAway Q) :
      placeNorm V (e P).1 ^ (arithmeticRow hQ χ).degree (e P).1 (e P).2 =
        idealNorm (primeToIdealOfPrime P) := by
    change (Ideal.absNorm (V (e P).1).asIdeal : ℝ) ^
      (V (e P).1).asIdeal.inertiaDeg (e P).2.val = (Ideal.absNorm P.val : ℝ)
    rw [← Nat.cast_pow, ← relativePrime_absNorm (e P).2.property]
    exact congrArg (fun J : Ideal (𝓞 E) => (Ideal.absNorm J : ℝ)) (primeIndexEquiv_val hV hQ P)
  have hw (P : PrimeAway Q) :
      rowWeight (placeNorm V) (arithmeticRow hQ χ) (e P).1 (e P).2 =
        χ (primeToIdealOfPrime P) / (idealNorm (primeToIdealOfPrime P) : ℂ) := by
    change χ (primeToIdealOfPrime (e.symm (e P))) /
      ((placeNorm V (e P).1 ^ (arithmeticRow hQ χ).degree (e P).1 (e P).2 : ℝ) : ℂ) = _
    rw [heq,e.symm_apply_apply]
  refine ⟨?_,intervalBound_ideal one_le_idealNorm (mem_normWindow Q) hc hn,
    (idealExponentEquiv Q).trans (Finsupp.domCongr e).toEquiv,?_,?_⟩
  · intro b
    exact (finite_idealNorm_le Q (Real.exp b)).subset fun i hi =>
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_idealNorm i))).mp hi
  · intro i
    change _ = ((Finsupp.domCongr e) (idealExponentEquiv Q i)).sum _
    rw [exponent_relabel,Finsupp.sum_embDomain]
    simp only [Equiv.coe_toEmbedding,rowLog,heq]
    exact log_idealNorm_eq_sum i
  · intro i
    change _ = ((Finsupp.domCongr e) (idealExponentEquiv Q i)).prod _
    rw [exponent_relabel,Finsupp.prod_embDomain]
    simp only [Equiv.coe_toEmbedding,hw]
    exact idealWeight_eq_prod hm i

theorem eulerIndexing_of_rows {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type} {L : ∀ j, α j → ℝ} {weight : ∀ j, α j → ℂ}
    {q : ℕ → ℝ} {r : I → PrimeRow} (h : ∀ j, RowExpansion q (r j) (L j) (weight j)) :
    EulerIndexing (fun (x : ∀ j, α j) j => L j (x j))
      (fun x => ∏ j, weight j (x j)) (placeCount (fun j => (r j).primes))
      (atPlace (rowShift q r)) (atPlace (fun j => rowWeight q (r j))) := by
  choose f hL hc using fun j => (h j).2.2
  exact eulerIndexing_of_coordinates f (placeIndex (fun j => (r j).primes))
    (fun j p => rowLog q (r j) p.1 p.2) (fun j p => rowWeight q (r j) p.1 p.2)
    hL hc (atPlace_index (rowShift q r)) (atPlace_index (fun j => rowWeight q (r j)))

end Manin
