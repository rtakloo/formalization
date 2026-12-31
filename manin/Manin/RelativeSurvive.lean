import Manin.RelativeCenter

/-! Lemma 9.1, Step 1. Permit extra denominator orders at every
component, including those supporting the poles of the character.
A simultaneous regularization would cancel every such extra order.
Only the local ring at the center is pulled back to the curve. -/

namespace Manin

variable {I J R S K : Type*} [Fintype I] [Fintype J] [CommRing R] [IsDomain R]
    [DecompositionMonoid R] [CommRing S] [IsDomain S] [Field K] [Algebra K R]

theorem relative_clear_extra {r : I → R} (i : I) {q x : R}
    (hr : r i ≠ 0) (hp : ∀ k, i ≠ k → IsRelPrime q (r k))
    (h : r i * q ∣ (∏ k, r k) * x) : q ∣ x := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i), mul_assoc] at h
  obtain ⟨d, hd⟩ := h
  have h' : q ∣ (∏ k ∈ Finset.univ.erase i, r k) * x := by
    refine ⟨d, ?_⟩
    apply mul_left_cancel₀ hr
    calc
      r i * ((∏ k ∈ Finset.univ.erase i, r k) * x) =
          (r i * q) * d := hd
      _ = r i * (q * d) := by ring
  exact (IsRelPrime.prod_right (fun k hk => hp k (Finset.mem_erase.mp hk).1.symm)).dvd_of_dvd_mul_left h'

/-- A/(R Q) is the chosen summand and P/Q the corresponding character,
where R is the product of the extra factors r. The two divisibility
implications are required only when the difference is regular. -/
theorem relative_survive (m : I → K → ℕ) (j : J → I)
    {A P : R} {q : J → R} {r : I → R}
    (hp : Pairwise fun i k => IsRelPrime (q i) (q k))
    (hr : Pairwise fun i k => IsRelPrime (r i) (r k))
    (hx : ∀ i k, j i ≠ k → IsRelPrime (q i) (r k))
    (hP : ∀ i k, i ≠ k → ∀ x y : R, P ≠ q i*x + q k*y)
    (pull : R →+* S) (s lead : S) (hs : ¬ s ∣ lead)
    (hR : pull (∏ k, r k) ≠ 0) (hQ : pull (∏ i, q i) ≠ 0)
    (hh : pull P = pull (∏ i, q i))
    (hf : s * pull A = lead * pull (∏ k, r k) * pull (∏ i, q i))
    (hreg : ∀ i a, m i a = 0 →
      r i ∣ A - (∏ k, r k) * (algebraMap K R a * P))
    (hreg' : ∀ i a, m (j i) a = 0 →
      r (j i) * q i ∣ A - (∏ k, r k) * (algebraMap K R a * P)) :
    ∃ i, ∀ a, 0 < m i a := by
  classical
  by_contra h
  have hz : ∀ i, ∃ a, m i a = 0 := by
    intro i
    by_contra hbad
    exact h ⟨i,fun a => Nat.pos_of_ne_zero fun e => hbad ⟨a,e⟩⟩
  choose a ha using hz
  have hdiv (i : I) : r i ∣ A := by
    have hd : r i ∣ ∏ k, r k := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
    exact (dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp (hreg i _ (ha i))
  obtain ⟨B,hB⟩ := Fintype.prod_dvd_of_isRelPrime hr hdiv
  have hf' : s * pull B = lead * pull (∏ i, q i) := by
    apply mul_left_cancel₀ hR
    rw [hB,map_mul] at hf
    exact (mul_left_comm _ _ _).trans (hf.trans (by ring))
  obtain ⟨i,hi⟩ := relative_center_pole K hp hP pull s lead hs hQ hh hf'
  have hne : r (j i) ≠ 0 := by
    intro e
    apply hR
    rw [Finset.prod_eq_zero (Finset.mem_univ (j i)) e,map_zero]
  have hd := hreg' i _ (ha (j i))
  rw [hB] at hd
  have hd' : r (j i) * q i ∣ (∏ k, r k) *
      (B - algebraMap K R (a (j i)) * P) := by
    convert hd using 1; ring
  exact hi _ (relative_clear_extra (j i) hne (hx i) hd')

end Manin
