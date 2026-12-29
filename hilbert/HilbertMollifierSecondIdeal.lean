import HilbertMollifierFirstIdeal
import HilbertHeckeRange

/-! §28, lines 6535–6548. The ordinary second kernel. The two squarefree
quotients contribute their prime exponents additively, even at shared primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def pairDegree {P : Type} (a b : Divisor P) (q : P) : ℕ :=
  (if a q then 1 else 0) + (if b q then 1 else 0)

theorem pair_index (a b : Divisor (Places S X)) :
    idealIndex (pairDegree a b) = sf a * sf b := by
  simp only [idealIndex, pairDegree, sf, pow_add, prod_mul_distrib]

theorem sf_factorOut {d a : Divisor (Places S X)} (h : submask d a) :
    factorOut (sf d) (sf a) = sf (rest d a) := by
  have hn : sf d ≠ 0 := by
    unfold sf idealIndex
    exact prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
  exact mul_left_cancel₀ hn ((factor_spec ((sf_dvd_mask d a).mpr h)).trans (sf_rest h).symm)

def ordinaryIdealKernel (S : Set (Ideal (𝓞 F))) (X : ℝ) (a b : Ideal (𝓞 F)) :=
  (∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
    (Ideal.absNorm d : ℝ) *
      tau (pairDegree (bits (S:=S) (X:=X) (factorOut d a)) (bits (factorOut d b)))) /
    ((Ideal.absNorm a : ℝ) * Ideal.absNorm b)

def commonRow (p : ℝ) (a b d : Bool) : ℝ :=
  if d = true → a = true ∧ b = true then
    (if d then p else 1) *
    (((if a && !d then 1 else 0 : ℕ) + (if b && !d then 1 else 0 : ℕ) : ℕ) + 1 : ℝ)
  else 0

theorem commonRow_sum (p : ℝ) (a b : Bool) :
    (∑ d : Bool, commonRow p a b d) / ((if a then p else 1)*(if b then p else 1)) =
      A p a b := by
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> norm_num [commonRow,A,sq]

theorem ordinaryIdealKernel_sf (a b : Divisor (Places S X)) (ha : index normP a ≤ X) :
    ordinaryIdealKernel S X (sf a) (sf b) = tensor (fun q => A (normP q)) a b := by
  unfold ordinaryIdealKernel eligible tensor
  rw [sum_filter, sum_image (fun _ _ _ _ h => sf_injective h), sum_filter, sf_norm, sf_norm]
  simp_rw [← commonRow_sum]
  rw [prod_div_distrib, prod_mul_distrib, Fintype.prod_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sf_dvd_mask, sf_dvd_mask]
  by_cases h : submask d a ∧ submask d b
  · have hd : index normP d ≤ X := by
      refine le_trans ?_ ha
      unfold index
      refine prod_le_prod (fun q _ => by split <;> linarith [normP_lower q]) ?_
      intro q _
      by_cases hq : d q = true
      · simp [hq,h.1 q hq]
      simp only [if_neg hq]
      split <;> linarith [normP_lower q]
    rw [if_pos hd, if_pos h, sf_norm, sf_factorOut h.1, sf_factorOut h.2, bits_sf, bits_sf]
    unfold index tau
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    have he : d q = true → a q = true ∧ b q = true := fun t => ⟨h.1 q t,h.2 q t⟩
    simp only [commonRow,if_pos he,pairDegree,rest]
  · have he : ¬ ∀ q, d q = true → a q = true ∧ b q = true :=
      fun e => h ⟨fun q t => (e q t).1,fun q t => (e q t).2⟩
    obtain ⟨q,hq⟩ := not_forall.mp he
    rw [prod_eq_zero (mem_univ q) (by unfold commonRow; exact if_neg hq)]
    simp [h]

theorem ordinaryIdealKernel_eq {a b : Ideal (𝓞 F)} (ha : a ∈ eligible S X)
    (hb : b ∈ eligible S X) :
    ordinaryIdealKernel S X a b =
      tensor (fun q : Places S X => A (normP q)) (bits a) (bits b) := by
  obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
  obtain ⟨v,_,rfl⟩ := (product_iff b).mp ((eligible_iff b).mp hb)
  rw [bits_sf,bits_sf,ordinaryIdealKernel_sf u v hu]

theorem eligible_of_dvd {a d : Ideal (𝓞 F)} (ha : a ∈ eligible S X) (hd : d ∣ a) :
    d ∈ eligible S X := by
  obtain ⟨ha',T,hT,rfl⟩ := (eligible_iff a).mp ha
  apply (eligible_iff d).mpr
  have hp (p) (h : p ∈ T) := Ideal.prime_of_isPrime (hT p h).1 (hT p h).2.1
  have hn : Ideal.absNorm (∏ p ∈ T, p) ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero)
  refine ⟨le_trans ?_ ha',?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (map_dvd Ideal.absNorm hd)
  clear hn ha' ha
  induction T using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty, Ideal.one_eq_top, Ideal.dvd_iff_le] at hd
    exact ⟨∅, by simp, by rw [prod_empty, Ideal.one_eq_top, top_unique hd]⟩
  | @insert p T hpt ih =>
    rw [prod_insert hpt] at hd
    have h := hp p (mem_insert_self p T)
    have ih' := fun {b : Ideal (𝓞 F)} (hb : b ∣ ∏ q ∈ T, q) =>
      ih (fun q hq => hT q (mem_insert_of_mem hq)) hb (fun q hq => hp q (mem_insert_of_mem hq))
    obtain ⟨e,he⟩ := hd
    rcases h.dvd_or_dvd (show p ∣ d * e by rw [← he]; exact dvd_mul_right _ _) with hd' | he'
    · obtain ⟨d',rfl⟩ := hd'
      rw [mul_assoc p d'] at he
      obtain ⟨U,hU,hud⟩ := ih' (b:=d') ⟨e,mul_left_cancel₀ h.ne_zero he⟩
      by_cases hpu : p ∈ U
      · -- The induction witness need not explicitly carry U ⊆ T.
        have hh : p ∣ ∏ q ∈ T, q :=
          dvd_trans (by rw [hud]; exact dvd_prod_of_mem _ hpu : p ∣ d')
            ⟨e,mul_left_cancel₀ h.ne_zero he⟩
        obtain ⟨q,hq,hpq⟩ := (h.dvd_finset_prod_iff (fun q => q)).mp hh
        have eq := ((hT q (mem_insert_of_mem hq)).2.1.isMaximal
          (hT q (mem_insert_of_mem hq)).1).eq_of_le (hT p (mem_insert_self p T)).2.1.ne_top
          (Ideal.dvd_iff_le.mp hpq)
        exact False.elim (hpt (eq ▸ hq))
      refine ⟨insert p U,?_,by rw [prod_insert hpu,hud]⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hT _ (mem_insert_self _ _)
      exact hU _ hq
    · obtain ⟨e',rfl⟩ := he'
      rw [mul_left_comm d p] at he
      exact ih' ⟨e',mul_left_cancel₀ h.ne_zero he⟩

theorem reduced_pair_degree {a b d : Ideal (𝓞 F)} (ha : a ∈ eligible S X)
    (hb : b ∈ eligible S X) (hda : d ∣ a) (hdb : d ∣ b) :
    d^2 * idealIndex (pairDegree (bits (S:=S) (X:=X) (factorOut d a))
      (bits (factorOut d b))) = a*b := by
  have aux (c : Ideal (𝓞 F)) (hc : c ∈ eligible S X) (hd : d ∣ c) :
      sf (bits (S:=S) (X:=X) (factorOut d c)) = factorOut d c := by
    have hu := eligible_of_dvd hc (show factorOut d c ∣ c from
      ⟨d, by rw [mul_comm, factor_spec hd]⟩)
    obtain ⟨u,_,e⟩ := (product_iff _).mp ((eligible_iff _).mp hu)
    rw [← e,bits_sf]
  rw [pair_index,aux a ha hda,aux b hb hdb,sq,mul_mul_mul_comm d d,
    factor_spec hda,factor_spec hdb]

end QuadraticTwists.Hilbert.Hecke
