import HilbertTTShiftSupport

/-! §27, v1 lines 6098–6146. Take the maximum over all admissible
primitive determinant valuations at each exceptional prime. Empty
sets contribute exponent zero and exclude contributing parameters. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain Finset Oscillation
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
variable (E : Finset (HeightOneSpectrum (𝓞 F))) (D : (HeightOneSpectrum (𝓞 F)) → Finset ℕ)

def ttFixedModulus : Ideal (𝓞 F) :=
  ∏ v ∈ E, v.asIdeal ^ (D v).sup id

omit [NumberField F] in
theorem tt_fixed_ne : ttFixedModulus (F:=F) E D ≠ ⊥ :=
  prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ v.ne_bot

theorem tt_fixed_rest (v : (HeightOneSpectrum (𝓞 F))) (x : F)
    (he : v ∈ E → ∃ n ∈ D v, FinitePlace.mk v x ≤ (Ideal.absNorm v.asIdeal:ℝ)^n)
    (ho : v ∉ E → FinitePlace.mk v x ≤ 1) :
    ∃ n : ℕ, ttFixedModulus (F:=F) E D ≤ v.asIdeal ^ n ∧
      FinitePlace.mk v x ≤ (Ideal.absNorm v.asIdeal:ℝ)^n := by
  classical
  by_cases hv : v ∈ E
  · obtain ⟨n,hn,hx⟩ := he hv
    have h : n ≤ (D v).sup id := Finset.le_sup (f := id) hn
    refine ⟨n,Ideal.dvd_iff_le.mp (dvd_trans (pow_dvd_pow _ h) ?_), hx⟩
    exact dvd_prod_of_mem (fun w : (HeightOneSpectrum (𝓞 F)) => w.asIdeal ^ (D w).sup id) hv
  · refine ⟨0, ?_, by simpa using ho hv⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top

theorem tt_fixed_shift (C : Ideal (𝓞 F))
    (r : Places S K → ℕ) (α t : F) (ha : α ∈ ((C * idealIndex r : Ideal (𝓞 F)):J))
    (ha0 : α ≠ 0) (ht : t ≠ 0) (ht1 : t ≠ 1) :
    let u := t/(1-t)
    let z := -α*u
    let w := α*(1+u)
    (∀ x ∈ ({u,1+u} : Set F), ∀ q, goodPlace q x ≤ normP q ^ r q) →
    (∀ v ∈ E, ∃ n ∈ D v, ∀ x ∈ ({u,1+u} : Set F),
      FinitePlace.mk v x ≤ (Ideal.absNorm v.asIdeal:ℝ)^n) →
    (∀ v : (HeightOneSpectrum (𝓞 F)), v ∉ E → (∀ q : Places S K, goodPrime q ≠ v) →
      ∀ x ∈ ({u,1+u} : Set F), FinitePlace.mk v x ≤ 1) →
    z ∈ groupOf ((C:J)/(ttFixedModulus (F:=F) E D:J)) ∧
      w ∈ groupOf ((C:J)/(ttFixedModulus (F:=F) E D:J)) ∧
      z ≠ 0 ∧ w ≠ 0 ∧ z+w = α ∧ t = -z/w := by
  intro u z w hg he ho
  refine tt_shift_support C _ (tt_fixed_ne (F:=F) E D) r α t ha ha0 ht ht1 hg ?_
  intro x hx v hv
  refine tt_fixed_rest (F:=F) E D v x ?_ (fun h => ho v h hv x hx)
  intro h
  obtain ⟨n,hn,hb⟩ := he v h
  exact ⟨n,hn,hb x hx⟩

end QuadraticTwists.Hilbert.Hecke
