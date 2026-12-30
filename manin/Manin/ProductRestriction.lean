import Mathlib.Probability.ProductMeasure

/-! §3. Conditioning a product probability measure at one coordinate.
The scalar c is the probability of the conditioning event. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {p q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (p i)]
    [∀ i, IsProbabilityMeasure (q i)] {c : ℝ≥0∞} {S : ∀ i, Set (X i)}

theorem infinitePi_restrict_coordinate {n : ℕ} (hs : MeasurableSet (S n))
    (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (he : ∀ i, i ≠ n → p i = q i) (hn : (p n).restrict (S n) = c • q n) :
    (Measure.infinitePi p).restrict {x | x n ∈ S n} = c • Measure.infinitePi q := by
  classical
  have hbox (s : Finset ℕ) (hn' : n ∈ s) (t : ∀ i, Set (X i))
      (ht : ∀ i ∈ s, MeasurableSet (t i)) :
      (Measure.infinitePi p).restrict {x | x n ∈ S n} (Set.pi (↑s) t) =
        c * ∏ i ∈ s, q i (t i) := by
    let r (i : ℕ) := if i = n then t i ∩ S i else t i
    have hr (i) (hi : i ∈ s) : MeasurableSet (r i) := by
      by_cases h : i = n
      · subst i
        simpa only [r,if_pos rfl] using (ht n hi).inter hs
      · simpa only [r,if_neg h] using ht i hi
    have heq : Set.pi (↑s) t ∩ {x | x n ∈ S n} = Set.pi (↑s) r := by
      ext x
      constructor
      · rintro ⟨hx,hx'⟩ i hi
        by_cases h : i = n
        · subst i
          simpa only [r,if_pos rfl] using (show x n ∈ t n ∩ S n from ⟨hx n hn',hx'⟩)
        · simpa only [r,if_neg h] using hx i hi
      · intro hx
        have hh : x n ∈ t n ∩ S n := by simpa [r] using hx n hn'
        refine ⟨fun i hi => ?_,hh.2⟩
        by_cases h : i = n
        · subst i
          exact hh.1
        · simpa only [r,if_neg h] using hx i hi
    rw [Measure.restrict_apply (MeasurableSet.pi (Finset.countable_toSet s) ht),heq,
      Measure.infinitePi_pi _ hr,← Finset.mul_prod_erase _ _ hn',
      ← Finset.mul_prod_erase s (fun i => q i (t i)) hn',← mul_assoc]
    have he' : p n (r n) = c * q n (t n) := by
      simp only [r,if_pos rfl,← Measure.restrict_apply (ht n hn'),hn,Measure.smul_apply,
        smul_eq_mul]
    rw [he']
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      have hi' := (Finset.mem_erase.mp hi).1
      simp only [r,if_neg hi',he i hi']
  have hnorm : c⁻¹ • (Measure.infinitePi p).restrict {x | x n ∈ S n} =
      Measure.infinitePi q := by
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.smul_apply,smul_eq_mul]
    by_cases h : n ∈ s
    · rw [hbox s h t ht,← mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul]
    let t' (i : ℕ) := if i = n then (univ : Set (X i)) else t i
    have ht' (i) (hi : i ∈ insert n s) : MeasurableSet (t' i) := by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simp [t']
      · simpa [t',show i ≠ n from fun e => h (e ▸ hi)] using ht i hi
    have hpi : Set.pi (↑s) t = Set.pi (↑(insert n s)) t' := by
      ext x
      constructor
      · intro hx i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · simp [t']
        · simpa [t',show i ≠ n from fun e => h (e ▸ hi)] using hx i hi
      · intro hx i hi
        simpa [t',show i ≠ n from fun e => h (e ▸ hi)] using hx i (Finset.mem_insert_of_mem hi)
    rw [hpi,hbox _ (Finset.mem_insert_self n s) t' ht',← mul_assoc,
      ENNReal.inv_mul_cancel hc hc',one_mul,Finset.prod_insert h]
    simp only [t',if_pos rfl,measure_univ,one_mul]
    exact Finset.prod_congr rfl fun i hi => by simp [show i ≠ n from fun e => h (e ▸ hi)]
  rw [← hnorm,smul_smul,ENNReal.mul_inv_cancel hc hc',one_smul]

end Manin
