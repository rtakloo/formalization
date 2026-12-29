import HilbertMollifierLogIdeal

/-! §28, lines 6548–6562. Apply the sharp finite contraction to the
actual common-divisor kernel. Index the inner marked sum by I = j*d. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem ideal_marked_slice (j : Places S X) :
    slice normP j X =
      ∑ I ∈ (eligible S X).filter (fun I => j.val ∣ I),
        1 / (Nat.card (𝓞 F ⧸ factorOut j.val I)ˣ : ℝ) := by
  let u : Divisor (Places S X) := fun q => decide (q = j)
  have hu : sf u = j.val := by
    unfold sf idealIndex
    rw [Fintype.prod_eq_single j (fun q hq => by simp [u,hq])]
    simp [u]
  unfold Squarefree.slice eligible
  rw [sum_filter,sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sf_dvd]
  by_cases hm : m j = true
  · by_cases hx : index normP m ≤ X
    · have h : submask u m := by
        intro q hq
        have he : q = j := of_decide_eq_true hq
        exact he.symm ▸ hm
      have hf : factorOut j.val (sf m) = sf (Hecke.rest u m) := by
        rw [← hu, sf_factorOut h]
      rw [if_pos hm,if_pos hx,if_pos hm,cut,if_pos hx,one_mul,hf,sf_totient]
      unfold phi Squarefree.rest
      rw [one_div,← prod_inv_distrib,← prod_erase_mul _ _ (mem_univ j)]
      simp only [Hecke.rest,u,decide_true,Bool.not_true,Bool.and_false,
        Bool.false_eq_true,if_false,inv_one,mul_one]
      refine prod_congr rfl fun q hq => ?_
      have hn := (mem_erase.mp hq).1
      by_cases he : m q = true <;> simp [he,hn,mass,one_div]
    simp [cut,hm,hx]
  simp [hm]

def sharpIdealX (S : Set (Ideal (𝓞 F))) (X : ℝ) (a : Ideal (𝓞 F)) :=
  xValue normP (cut (normP (S:=S) (X:=X)) X) (bits a)

theorem sharpIdeal_sum (S : Set (Ideal (𝓞 F))) (X : ℝ) (f : Ideal (𝓞 F) → ℝ) :
    (∑ a ∈ eligible S X, sharpIdealX S X a * f a) =
      ∑ m : Divisor (Places S X), sharp normP X m * f (sf m) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold eligible sharpIdealX sharp
  rw [sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : index normP m ≤ X
  · rw [if_pos h,bits_sf,coeff_mobius hp]
  rw [if_neg h,coeff_zero hp (w:=cut normP X) (X:=X)
    (fun d hd => by simp [cut,not_le.mpr hd]) m (lt_of_not_ge h),zero_mul]

def signedIdealEntry (S : Set (Ideal (𝓞 F))) (X C : ℝ) (a b : Ideal (𝓞 F)) :=
  C * ordinaryIdealKernel S X a b -
    (∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
      (Ideal.absNorm d : ℝ) * tau (reducedDegree S X a b d) *
        (Real.log (Ideal.absNorm (idealIndex (reducedDegree S X a b d)) : ℝ) / 2)) /
      ((Ideal.absNorm a : ℝ) * Ideal.absNorm b)

theorem sharpIdeal_contraction (S : Set (Ideal (𝓞 F))) (X C : ℝ) :
    (∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      sharpIdealX S X a * sharpIdealX S X b * signedIdealEntry S X C a b) =
    C * (∑ I ∈ eligible S X, 1 / (Nat.card (𝓞 F ⧸ I)ˣ : ℝ)) +
      ∑ j : Places S X, Real.log (normP j) *
        ((2/(normP j-1)+1/(normP j-1)^2) *
          ∑ I ∈ (eligible S X).filter (fun I => j.val ∣ I),
            1 / (Nat.card (𝓞 F ⧸ factorOut j.val I)ˣ : ℝ)) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  have hh := ideal_first_sharp S X
  rw [ideal_first_sum (cut (normP (S:=S) (X:=X)) X)
    (fun d h => by simp [cut,not_le.mpr h])] at hh
  simp_rw [← hh,← ideal_marked_slice]
  refine Eq.trans ?_ (quadratic normP hp X C)
  let K := Squarefree.kernel (normP (S:=S) (X:=X)) C
  calc
    _ = ∑ a ∈ eligible S X, sharpIdealX S X a *
        ∑ b ∈ eligible S X, sharpIdealX S X b * K (bits a) (bits b) := by
      refine sum_congr rfl fun a ha => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [mul_assoc,signedIdealEntry,logIdealKernel_eq ha hb C]
    _ = _ := by
      rw [sharpIdeal_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [sharpIdeal_sum,bits_sf,mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [bits_sf,mul_assoc]

end QuadraticTwists.Hilbert.Hecke
