import HilbertMollifierSecondIdeal
import QuadraticTwists.TraceForms

/-! §28, v1 lines 6535–6558. Mark one prime in the common divisor
calculation. Its weight is half the exponent in the reduced ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def markedRow (j q : Places S X) (a b d : Bool) :=
  commonRow (normP q) a b d *
    (if q = j then
      (((if a && !d then 1 else 0 : ℕ) + (if b && !d then 1 else 0 : ℕ) : ℕ) : ℝ) / 2
    else 1)

theorem markedRow_sum (j q : Places S X) (a b : Bool) :
    (∑ d : Bool, markedRow j q a b d) /
      ((if a then normP q else 1)*(if b then normP q else 1)) =
      (if q = j then D (normP q) else A (normP q)) a b := by
  by_cases h : q = j
  · rw [Fintype.sum_bool]
    cases a <;> cases b <;> norm_num [markedRow,h,commonRow,D,sq]
  simp only [markedRow,if_neg h,mul_one,commonRow_sum]

def reducedDegree (S : Set (Ideal (𝓞 F))) (X : ℝ) (a b d : Ideal (𝓞 F)) :=
  pairDegree (bits (S:=S) (X:=X) (factorOut d a)) (bits (factorOut d b))

def markedIdealKernel (j : Places S X) (a b : Ideal (𝓞 F)) :=
  (∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
    (Ideal.absNorm d : ℝ) * tau (reducedDegree S X a b d) *
      ((reducedDegree S X a b d j : ℝ) / 2)) /
    ((Ideal.absNorm a : ℝ) * Ideal.absNorm b)

theorem markedIdealKernel_sf (j : Places S X) (a b : Divisor (Places S X))
    (ha : index normP a ≤ X) :
    markedIdealKernel j (sf a) (sf b) =
      tensor (fun q => if q = j then D (normP q) else A (normP q)) a b := by
  unfold markedIdealKernel eligible tensor
  rw [sum_filter, sum_image (fun _ _ _ _ h => sf_injective h), sum_filter, sf_norm, sf_norm]
  simp_rw [← markedRow_sum]
  rw [prod_div_distrib, prod_mul_distrib, Fintype.prod_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sf_dvd_mask,sf_dvd_mask]
  unfold markedRow
  rw [prod_mul_distrib]
  by_cases h : submask d a ∧ submask d b
  · have hd : index normP d ≤ X := by
      have he := eligible_of_dvd (a:=sf a) (S:=S) (X:=X)
        ((eligible_iff _).mpr ((product_iff _).mpr ⟨a,ha,rfl⟩)) ((sf_dvd_mask d a).mpr h.1)
      rw [← sf_norm]
      exact ((eligible_iff _).mp he).1
    unfold reducedDegree
    rw [if_pos hd,if_pos h,sf_norm,sf_factorOut h.1,sf_factorOut h.2,bits_sf,bits_sf]
    congr 1
    · unfold index tau
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun q _ => ?_
      have he : d q = true → a q = true ∧ b q = true := fun t => ⟨h.1 q t,h.2 q t⟩
      simp only [commonRow,if_pos he,pairDegree,rest]
    · rw [Fintype.prod_eq_single j (fun q hq => if_neg hq),if_pos rfl]
      rfl
  · have he : ¬ ∀ q, d q = true → a q = true ∧ b q = true :=
      fun e => h ⟨fun q t => (e q t).1,fun q t => (e q t).2⟩
    obtain ⟨q,hq⟩ := not_forall.mp he
    rw [prod_eq_zero (mem_univ q) (by unfold commonRow; exact if_neg hq)]
    simp [h]

theorem reduced_log_norm (a b d : Ideal (𝓞 F)) (S : Set (Ideal (𝓞 F))) (X : ℝ) :
    Real.log (Ideal.absNorm (idealIndex (reducedDegree S X a b d)) : ℝ) / 2 =
      ∑ j, Real.log (normP j) * ((reducedDegree S X a b d j : ℝ) / 2) := by
  rw [norm_index,size,Real.log_prod _ _ (fun q _ =>
    pow_ne_zero _ (show normP q ≠ 0 by linarith [normP_lower q])),sum_div]
  exact sum_congr rfl fun j _ => by rw [Real.log_pow]; ring

theorem logIdealKernel_eq {a b : Ideal (𝓞 F)} (ha : a ∈ eligible S X)
    (hb : b ∈ eligible S X) (C : ℝ) :
    C * ordinaryIdealKernel S X a b -
      (∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
        (Ideal.absNorm d : ℝ) * tau (reducedDegree S X a b d) *
          (Real.log (Ideal.absNorm (idealIndex (reducedDegree S X a b d)) : ℝ) / 2)) /
        ((Ideal.absNorm a : ℝ) * Ideal.absNorm b) =
      Squarefree.kernel (normP (S:=S) (X:=X)) C (bits a) (bits b) := by
  have hm (j : Places S X) : markedIdealKernel j a b =
      tensor (fun q => if q = j then D (normP q) else A (normP q)) (bits a) (bits b) := by
    obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
    obtain ⟨v,_,rfl⟩ := (product_iff b).mp ((eligible_iff b).mp hb)
    rw [bits_sf,bits_sf,markedIdealKernel_sf j u v hu]
  rw [ordinaryIdealKernel_eq ha hb,Squarefree.kernel]
  congr 1
  simp_rw [← hm,markedIdealKernel,reduced_log_norm,mul_sum,← mul_div_assoc,← sum_div]
  rw [sum_comm]
  congr 1
  simp_rw [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
  ring

end QuadraticTwists.Hilbert.Hecke
