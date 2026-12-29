import HilbertMollifierReciprocal

/-! §28, lines 6476–6483. Finite exclusion for the ideal count. Extend
the initial estimate below one before removing any primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))}

theorem away_count_split {p : Ideal (𝓞 F)} (hp : p ≠ ⊥) (hpp : p.IsPrime)
    (hs : p ∉ S) (hS : ∀ q ∈ S, q ≠ ⊥ ∧ q.IsPrime) (Y : ℝ) :
    (awayIdeals S (Y / Ideal.absNorm p)).card + (awayIdeals (insert p S) Y).card =
      (awayIdeals S Y).card := by
  have hn : 0 < (Ideal.absNorm p : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp)
  have he : (awayIdeals S (Y / Ideal.absNorm p)).card =
      ((awayIdeals S Y).filter (fun a => p ∣ a)).card := by
    refine card_bij (fun a _ => p*a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha,hy,ht⟩ := (awayIdeals_mem a).mp ha
      refine mem_filter.mpr ⟨(awayIdeals_mem _).mpr ⟨mul_ne_zero hp ha,?_,?_⟩,dvd_mul_right _ _⟩
      · rw [map_mul,Nat.cast_mul,mul_comm]
        exact (le_div_iff₀ hn).mp hy
      intro q hq hd
      obtain ⟨h0,h1⟩ := hS q hq
      rcases (Ideal.prime_of_isPrime h0 h1).dvd_or_dvd hd with hd | hd
      · have eq := (hpp.isMaximal hp).eq_of_le h1.ne_top (Ideal.dvd_iff_le.mp hd)
        exact hs (eq.symm ▸ hq)
      exact ht q hq hd
    · intro a _ b _ h
      exact mul_left_cancel₀ (show p ≠ 0 from hp) h
    · intro a ha
      obtain ⟨ha,b,rfl⟩ := mem_filter.mp ha
      obtain ⟨ha,hy,ht⟩ := (awayIdeals_mem _).mp ha
      refine ⟨b,(awayIdeals_mem _).mpr ⟨?_,?_,?_⟩,rfl⟩
      · intro hb
        exact ha (by rw [hb,Ideal.mul_bot])
      · rw [map_mul,Nat.cast_mul,mul_comm] at hy
        exact (le_div_iff₀ hn).mpr hy
      exact fun q hq hd => ht q hq (dvd_mul_of_dvd_right hd _)
  have ht : awayIdeals (insert p S) Y = (awayIdeals S Y).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [awayIdeals_mem,mem_filter,Set.forall_mem_insert]
    tauto
  rw [he,ht]
  simpa using sum_filter_add_sum_filter_not (awayIdeals S Y) (fun a => p ∣ a) (fun _ => (1:ℕ))

def excludedResidue (T : Finset (Ideal (𝓞 F))) (κ : ℝ) :=
  κ * ∏ p ∈ T, (1 - 1 / (Ideal.absNorm p : ℝ))

theorem away_count_error (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (Y : ℝ) (hy : 0 < Y) :
    |((awayIdeals (F:=F) (T : Set _) Y).card : ℝ) - excludedResidue T κ * Y| ≤
      (2:ℝ)^T.card * (C + |κ|) * Y^(1-δ) := by
  induction T using Finset.induction_on generalizing Y with
  | empty =>
    simp only [coe_empty,excludedResidue,prod_empty,mul_one,card_empty,pow_zero,one_mul]
    by_cases h : 1 ≤ Y
    · exact (hcount Y h).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (abs_nonneg _)) (rpow_nonneg hy.le _))
    have hz : (awayIdeals (F:=F) ∅ Y) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha,he,_⟩ := (awayIdeals_mem _).mp ha
      apply h
      refine le_trans ?_ he
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
    rw [hz,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hy]
    refine mul_le_mul (le_add_of_nonneg_left hc) ?_ hy.le (by positivity)
    simpa using rpow_le_rpow_of_exponent_ge hy (le_of_not_ge h) (show 1-δ ≤ 1 by linarith)
  | @insert p T hp ih =>
    have ht := fun q hq => hT q (mem_insert_of_mem hq)
    obtain ⟨h0,h1⟩ := hT p (mem_insert_self p T)
    have hn : 1 ≤ (Ideal.absNorm p : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
    have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (away_count_split h0 h1 (S:=(T:Set _)) hp ht Y)
    rw [Nat.cast_add] at he
    have hb := ih ht Y hy
    have ha := (ih ht (Y / Ideal.absNorm p) (div_pos hy (by linarith))).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (div_le_self hy.le hn)
        (sub_nonneg.mpr hd')) (by positivity))
    have hr : excludedResidue (insert p T) κ =
        excludedResidue T κ * (1 - 1 / (Ideal.absNorm p : ℝ)) := by
      rw [excludedResidue,excludedResidue,prod_insert hp]
      ring
    rw [coe_insert,hr,card_insert_of_not_mem hp,pow_succ]
    rw [abs_le] at ha hb ⊢
    simp only [div_eq_mul_inv] at ha he ⊢
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,he]

theorem excluded_reciprocal_bound (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (X : ℝ) (hx : 1 ≤ X) :
    let B := (2:ℝ)^T.card * (C + |κ|)
    |(∑ a ∈ awayIdeals (F:=F) (T : Set _) X, 1 / (Ideal.absNorm a : ℝ)) -
      excludedResidue T κ * log X| ≤ |excludedResidue T κ| + B + B / δ := by
  intro B
  exact reciprocal_ideal_bound _ hx hd (show 0 ≤ B by unfold B; positivity)
    (fun Y hy _ => away_count_error T hT hd hd' hc hcount Y (zero_lt_one.trans_le hy))

end QuadraticTwists.Hilbert.Hecke
