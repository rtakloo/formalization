import QuadraticTwists.CrossIndices

/-! Exact identification with the complex Euler coefficient, including ramified primes. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Squarefree HarmonicBox Finset QuadraticTwists.Exceptions
open PairEuler (entries locw)

variable (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)

def localWeight (d e p : ℕ) :=
  let a := entries R.D₁.q R.D₂.q P ((analyticPair R P hp).ψ p) p
  if p ∣ d then (if p ∣ e then a.2.2 else a.1) else a.2.1

theorem coeff_formula {d e : ℕ} (hd : _root_.Squarefree d) (he : _root_.Squarefree e) :
    PairEuler.crossCoeff P (analyticPair R P hp).ψ d e =
      ∏ p ∈ (d*e).primeFactors, localWeight R P hp d e p := by
  unfold PairEuler.crossCoeff PairEuler.pairF
  rw [if_pos ⟨hd,he⟩]
  rfl

theorem alpha_zero (D : Twist) {p : ℕ} (h : p.Prime) (hd : p ∣ D.q) :
    alpha D p = 0 := by
  have hn : ¬IsUnit (p : ZMod D.q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hc => h.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)
  simp [alpha,Twist.value,D.χ.map_nonunit hn]

theorem char_value {p : ℕ} (h : p.Prime) :
    (analyticPair R P hp).ψ p = (productValue R p : ℂ) := by
  rw [analytic_value,productValue,mixed_alpha_psi,mul_div_cancel₀ _ (by exact_mod_cast h.ne_zero)]

theorem local_match {d e p : ℕ} (h : p.Prime) (hde : p ∣ d*e)
    (hi : p ∣ d → p ∉ forbidden (Joint.first R) P)
    (hj : p ∣ e → p ∉ forbidden (Joint.second R) P) :
    localWeight R P hp d e p =
      ((MixedSeries.entry p (productValue R p) (decide (p ∣ d)) (decide (p ∣ e))) : ℂ) := by
  have hu : p ∉ P := (h.dvd_mul.mp hde).elim
    (fun hd hP => hi hd (mem_union_left _ hP)) (fun he hP => hj he (mem_union_left _ hP))
  have h₁ : p ∣ d → ¬ p ∣ R.D₁.q := by
    intro hd hq
    apply hi hd
    rw [forbidden_eq]
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨h,hq,R.D₁.positive.ne'⟩)
  have h₂ : p ∣ e → ¬ p ∣ R.D₂.q := by
    intro he hq
    apply hj he
    rw [forbidden_eq]
    exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨h,hq,R.D₂.positive.ne'⟩)
  unfold localWeight
  rw [char_value R P hp h]
  by_cases hx : p ∣ R.D₁.q
  · have hn := mt h₁ (not_not.mpr hx)
    have he := (h.dvd_mul.mp hde).resolve_left hn
    simp [entries,hu,hx,h₂ he,hn,he,MixedSeries.entry,productValue,alpha_zero _ h hx]
  by_cases hy : p ∣ R.D₂.q
  · have hn := mt h₂ (not_not.mpr hy)
    have hd := (h.dvd_mul.mp hde).resolve_right hn
    simp [entries,hu,hx,hy,hn,hd,MixedSeries.entry,productValue,alpha_zero _ h hy]
  rcases h.dvd_mul.mp hde with hd | he
  · by_cases he : p ∣ e <;>
      simp [entries,hu,hx,hy,hd,he,MixedSeries.entry,Ratio.F1,Ratio.F2]
  · by_cases hd : p ∣ d <;>
      simp [entries,hu,hx,hy,hd,he,MixedSeries.entry,Ratio.F1,Ratio.F2]

theorem coeff_support {d e : ℕ} (hn : PairEuler.crossCoeff P (analyticPair R P hp).ψ d e ≠ 0) :
    _root_.Squarefree d ∧ _root_.Squarefree e ∧
    (∀ p : ℕ, p.Prime → p ∣ d → p ∉ forbidden (Joint.first R) P) ∧
    (∀ p : ℕ, p.Prime → p ∣ e → p ∉ forbidden (Joint.second R) P) := by
  have hs : _root_.Squarefree d ∧ _root_.Squarefree e := by
    by_contra h
    exact hn (by simp [PairEuler.crossCoeff,PairEuler.pairF,h])
  rw [coeff_formula R P hp hs.1 hs.2] at hn
  have hne (p : ℕ) (h : p.Prime) (hd : p ∣ d*e) :=
    Finset.prod_ne_zero_iff.mp hn p (Nat.mem_primeFactors.mpr
      ⟨h,hd,mul_ne_zero hs.1.ne_zero hs.2.ne_zero⟩)
  refine ⟨hs.1,hs.2,?_,?_⟩
  · intro p h hd hf
    apply hne p h (dvd_mul_of_dvd_left hd _)
    rw [forbidden_eq] at hf
    rcases mem_union.mp hf with ht | ht
    · simp [localWeight,entries,ht]
    have hi : p ∣ R.D₁.q := Nat.dvd_of_mem_primeFactors ht
    simp [localWeight,entries,hi,hd]
    split_ifs <;> rfl
  · intro p h he hf
    apply hne p h (dvd_mul_of_dvd_right he _)
    rw [forbidden_eq] at hf
    rcases mem_union.mp hf with ht | ht
    · simp [localWeight,entries,ht]
    have hj : p ∣ R.D₂.q := Nat.dvd_of_mem_primeFactors ht
    simp [localWeight,entries,hj,he]
    split_ifs <;> simp_all

theorem tensor_eq (a : ℝ) {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (ha : (box (Joint.first R) P a).support ⊆ S)
    (hb : (box (Joint.second R) P a).support ⊆ S)
    (m : Divisor (box (Joint.first R) P a).Place)
    (n : Divisor (box (Joint.second R) P a).Place) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    PairEuler.crossCoeff P (analyticPair R P hp).ψ (ix A m) (ix B n) =
      ((∏ j : ↥S, MixedSeries.entry j.val (productValue R j.val)
        (pad A ha m j) (pad B hb n j) : ℝ) : ℂ) := by
  intro A B
  let d := ix A m
  let e := ix B n
  let f := fun p : ℕ => ((MixedSeries.entry p (productValue R p)
    (decide (p ∣ d)) (decide (p ∣ e))) : ℂ)
  have sub : (d*e).primeFactors ⊆ S := by
    intro p h
    have ht := Nat.prime_of_mem_primeFactors h
    exact (ht.dvd_mul.mp (Nat.dvd_of_mem_primeFactors h)).elim
      (fun hd => ha (selected A ht m hd)) (fun he => hb (selected B ht n he))
  rw [coeff_formula R P hp (sq_ix A m) (sq_ix B n),Complex.ofReal_prod]
  calc
    _ = ∏ p ∈ (d*e).primeFactors, f p := by
      refine prod_congr rfl fun p h => ?_
      have ht := Nat.prime_of_mem_primeFactors h
      exact local_match R P hp ht (Nat.dvd_of_mem_primeFactors h)
        (fun hd => (mem_sdiff.mp (selected A ht m hd)).2)
        (fun he => (mem_sdiff.mp (selected B ht n he)).2)
    _ = ∏ p ∈ S, f p := by
      apply prod_subset sub
      intro p h hn
      have hnd : ¬ p ∣ d*e := fun hdiv => hn (Nat.mem_primeFactors.mpr
        ⟨hS p h,hdiv,mul_ne_zero (ix_pos A m).ne' (ix_pos B n).ne'⟩)
      simp [f,MixedSeries.entry,show ¬ p ∣ d from fun hd => hnd (dvd_mul_of_dvd_left hd _),
        show ¬ p ∣ e from fun he => hnd (dvd_mul_of_dvd_right he _)]
    _ = _ := by
      rw [← Finset.prod_attach]
      refine prod_congr rfl fun j _ => ?_
      have h₁ : decide (j.val ∣ d) = pad A ha m j := by
        exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,pad_iff _ _ _ _ (hS _ j.property)])
      have h₂ : decide (j.val ∣ e) = pad B hb n j := by
        exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,pad_iff _ _ _ _ (hS _ j.property)])
      simp only [f,h₁,h₂]

end QuadraticTwists.Arithmetic.Sieve.CrossPad
