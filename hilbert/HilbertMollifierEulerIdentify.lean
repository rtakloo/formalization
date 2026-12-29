import HilbertMollifierEulerTail
import HilbertIndexRange

/-! §28, lines 6475–6483. Identify every coefficient of the finite
convolution, including nonsquarefree ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

theorem idealIndex_dvd (u v : Places S X → ℕ) :
    idealIndex u ∣ idealIndex v ↔ ∀ j, u j ≤ v j := by
  unfold idealIndex
  constructor
  · intro h j
    have hp := Ideal.prime_of_isPrime j.property.1 j.property.2.1
    have hd := dvd_trans (dvd_prod_of_mem (fun q : Places S X => q.val ^ u q) (mem_univ j)) h
    rw [← mul_prod_erase _ _ (mem_univ j)] at hd
    apply (pow_dvd_pow_iff hp.ne_zero hp.not_unit).mp
    refine hp.pow_dvd_of_dvd_mul_right _ ?_ hd
    intro he
    obtain ⟨q,hq,hjq⟩ := (hp.dvd_finset_prod_iff (fun q : Places S X => q.val ^ v q)).mp he
    have eq := (q.property.2.1.isMaximal q.property.1).eq_of_le j.property.2.1.ne_top
      (Ideal.dvd_iff_le.mp (hp.dvd_of_dvd_pow hjq))
    exact (mem_erase.mp hq).1 (Subtype.ext eq)
  · intro h
    exact prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ (h j)

theorem correction_index (v : Places S X → ℕ) :
    correctionEntry S X (idealIndex v) =
      ∏ j, if v j = 0 then (1:ℝ) else if v j = 1 then 1/(normP j - 1) else 0 := by
  simp_rw [← correction_convolution (normP_lower _)]
  rw [Fintype.prod_sum]
  unfold correctionEntry
  refine sum_congr rfl fun m _ => ?_
  unfold correctionIdeal
  rw [idealIndex_dvd]
  by_cases h : ∀ j, (m j).val ≤ v j
  · rw [if_pos h,norm_index,norm_index]
    unfold correctionCoeff size
    rw [← prod_div_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [if_pos (h j),pow_sub₀ _ (by linarith [normP_lower j] : normP j ≠ 0) (h j)]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

theorem correction_sf (d : QuadraticTwists.Squarefree.Divisor (Places S X)) :
    correctionEntry S X (sf d) = 1 / (Nat.card (𝓞 F ⧸ sf d)ˣ : ℝ) := by
  rw [sf_totient,sf,correction_index,one_div,phi,← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by cases h : d j <;> simp [h,one_div]

theorem harmonic_correction (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (X : ℝ) :
    idealHarmonic S X = ∑ I ∈ awayIdeals S X, correctionEntry S X I := by
  have hu : eligible S X ⊆ awayIdeals S X := by
    intro I hi
    obtain ⟨d,hd,rfl⟩ := (product_iff I).mp ((eligible_iff I).mp hi)
    refine (awayIdeals_mem _).mpr ⟨?_,by rwa [sf_norm],?_⟩
    · unfold sf idealIndex
      exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ j.property.1
    exact fun p hp => index_good _ p hp (hs p hp).1 (hs p hp).2
  refine Eq.trans ?_ (sum_subset hu ?_)
  · refine sum_congr rfl fun I hi => ?_
    obtain ⟨d,_,rfl⟩ := (product_iff I).mp ((eligible_iff I).mp hi)
    exact (correction_sf d).symm
  · intro I hi hn
    obtain ⟨h0,hx,hc⟩ := (awayIdeals_mem _).mp hi
    have hl : 1 ≤ (Ideal.absNorm I : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
    let v := heckeExponents (S:=S) (K:=X) I
    have he : idealIndex v = I := full_index hl hx (fun w hw => hc _ hw)
    rw [← he,correction_index]
    by_cases h : ∀ j, v j = 0 ∨ v j = 1
    · exfalso
      let d := fun j => decide (v j = 1)
      have hd : sf d = I := by
        refine Eq.trans ?_ he
        unfold sf
        apply congrArg idealIndex
        funext j
        rcases h j with hj | hj <;> simp [d,hj]
      exact hn ((eligible_iff I).mpr ((product_iff I).mpr ⟨d,by rwa [← sf_norm,hd],hd⟩))
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (by rw [if_neg (not_or.mp hj).1,if_neg (not_or.mp hj).2])

theorem harmonic_estimate (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (X : ℝ) (hx : 1 ≤ X) :
    let A := (2:ℝ)^T.card * (C + |κ|)
    |idealHarmonic (F:=F) (T : Set _) X - excludedResidue T κ * log X| ≤
      exp (14 * (max M (log 2) + T.card + 1)) * (|excludedResidue T κ| + A + A / δ) := by
  rw [harmonic_correction (S:=(T : Set (Ideal (𝓞 F)))) hT X]
  exact correction_estimate T hT hd hd' hc hcount hm X hx

theorem sharpIdeal_count_estimate (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M : ℝ} (hk : 0 ≤ κ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (X L : ℝ) (hx : 1 ≤ X) :
    let S : Set (Ideal (𝓞 F)) := T
    let k := excludedResidue T κ
    let A := (2:ℝ)^T.card * (C + |κ|)
    let B := max M (log 2) + T.card
    let E := exp (14 * (B + 1)) * (|k| + A + A / δ)
    |(∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      sharpIdealX S X a * sharpIdealX S X b * signedIdealEntry S X L a b) -
      (L * idealHarmonic S X + k * (log X)^2)| ≤
      8 * (k * log X + E) * (B + 1) + 2 * E * (log X + B) + k * (2 * B * log X) := by
  have hpos : 0 ≤ excludedResidue T κ := by
    apply mul_nonneg hk
    refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
    have hn : 1 ≤ (Ideal.absNorm p : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hT p hp).1)
    exact div_le_self zero_le_one hn
  simpa using sharpIdeal_estimate T.finite_toSet L hx hpos
    (fun Y hy _ => harmonic_estimate T hT hd hd' hc hcount hm Y hy) hm

end QuadraticTwists.Hilbert.Hecke
