import HilbertMollifierEulerMoment
import HilbertMollifierCountRemove
import HilbertMollifierPrimePrefix

/-! §28, lines 6475–6483. Push the reciprocal sum forward under
multiplication by the correction ideal. All correction masks are retained,
including the tail above X, where the inner sum is empty. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X : ℝ}

def correctionIdeal (m : Places S X → Fin 3) := idealIndex (fun j => (m j).val)

theorem correctionIdeal_ne (m : Places S X → Fin 3) : correctionIdeal m ≠ 0 := by
  unfold correctionIdeal idealIndex
  exact prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1

def reciprocalAway (S : Set (Ideal (𝓞 F))) (Y : ℝ) :=
  ∑ a ∈ awayIdeals S Y, 1 / (Ideal.absNorm a : ℝ)

theorem correction_quotient (m : Places S X → Fin 3) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) :
    reciprocalAway S (X / Ideal.absNorm (correctionIdeal m)) =
      ∑ I ∈ (awayIdeals S X).filter (fun I => correctionIdeal m ∣ I),
        (Ideal.absNorm (correctionIdeal m) : ℝ) / Ideal.absNorm I := by
  have hn : 0 < (Ideal.absNorm (correctionIdeal m) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (correctionIdeal_ne m))
  unfold reciprocalAway
  refine sum_bij (fun a _ => correctionIdeal m * a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hy,ht⟩ := (awayIdeals_mem a).mp ha
    refine mem_filter.mpr ⟨(awayIdeals_mem _).mpr
      ⟨mul_ne_zero (correctionIdeal_ne m) ha,?_,?_⟩,dvd_mul_right _ _⟩
    · rw [map_mul,Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ hn).mp hy
    intro q hq hd
    obtain ⟨h0,h1⟩ := hs q hq
    exact ht q hq (((Ideal.prime_of_isPrime h0 h1).dvd_or_dvd hd).resolve_left
      (index_good _ q hq h0 h1))
  · intro a _ b _ h
    exact mul_left_cancel₀ (correctionIdeal_ne m) h
  · intro a ha
    obtain ⟨ha,b,rfl⟩ := mem_filter.mp ha
    obtain ⟨ha,hy,ht⟩ := (awayIdeals_mem _).mp ha
    refine ⟨b,(awayIdeals_mem _).mpr ⟨?_,?_,?_⟩,rfl⟩
    · intro hb
      exact ha (by rw [hb,Ideal.mul_bot])
    · rw [map_mul,Nat.cast_mul,mul_comm] at hy
      exact (le_div_iff₀ hn).mpr hy
    exact fun q hq hd => ht q hq (dvd_mul_of_dvd_right hd _)
  · intro a ha
    rw [map_mul,Nat.cast_mul,← mul_div_mul_left _ _ hn.ne',mul_one]

def correctionEntry (S : Set (Ideal (𝓞 F))) (X : ℝ) (I : Ideal (𝓞 F)) :=
  ∑ m : Places S X → Fin 3, if correctionIdeal m ∣ I then
    correctionCoeff m * ((Ideal.absNorm (correctionIdeal m) : ℝ) / Ideal.absNorm I) else 0

theorem correction_reindex (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) (X : ℝ) :
    (∑ I ∈ awayIdeals S X, correctionEntry S X I) =
      ∑ m : Places S X → Fin 3, correctionCoeff m *
        reciprocalAway S (X / Ideal.absNorm (correctionIdeal m)) := by
  unfold correctionEntry
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [correction_quotient m hs,mul_sum,sum_filter]

theorem reciprocal_shift (S : Set (Ideal (𝓞 F))) {κ B D : ℝ}
    (hx : 1 ≤ X) (hd : 1 ≤ D) (hb : |κ| ≤ B)
    (hr : ∀ Y, 1 ≤ Y → |reciprocalAway S Y - κ * log Y| ≤ B) :
    |reciprocalAway S (X/D) - κ * log X| ≤ B * (1 + log D) := by
  have hD : 0 < D := by linarith
  have hl := log_nonneg hd
  have hh := mul_le_mul_of_nonneg_right hb hl
  by_cases h : D ≤ X
  · have he := hr (X/D) ((le_div_iff₀ hD).mpr (by simpa))
    rw [log_div (by linarith : X ≠ 0) hD.ne'] at he
    rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl] at hh
    exact abs_le.mpr ⟨by linarith [(abs_le.mp he).1,(abs_le.mp hh).2],
      by linarith [(abs_le.mp he).2,(abs_le.mp hh).1]⟩
  have hz : awayIdeals S (X/D) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,he,_⟩ := (awayIdeals_mem _).mp ha
    have hp : 1 ≤ (Ideal.absNorm a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp ha)
    exact h (by simpa using (le_div_iff₀ hD).mp (hp.trans he))
  rw [reciprocalAway,hz,sum_empty,zero_sub,abs_neg,abs_mul,abs_of_nonneg (log_nonneg hx)]
  exact mul_le_mul hb (by linarith [log_le_log (by linarith : 0 < X) (le_of_not_ge h)])
    (log_nonneg hx) ((abs_nonneg _).trans hb)

theorem correction_tail (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) {κ B M : ℝ}
    (hx : 1 ≤ X) (hb : |κ| ≤ B)
    (hr : ∀ Y, 1 ≤ Y → |reciprocalAway S Y - κ * log Y| ≤ B)
    (hm : ∀ Y, 1 ≤ Y → Y ≤ X → |idealPrimePrefix S Y - log Y| ≤ M) :
    |(∑ I ∈ awayIdeals S X, correctionEntry S X I) - κ * log X| ≤
      exp (14 * (M+1)) * B := by
  rw [correction_reindex hs]
  conv_lhs => arg 1; rhs; rw [← one_mul (κ * log X),← correction_mass S X,sum_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (correction_moment S hx hm)
    ((abs_nonneg _).trans hb))
  rw [sum_mul]
  refine sum_le_sum fun m _ => ?_
  have hd : 1 ≤ (Ideal.absNorm (correctionIdeal m) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (correctionIdeal_ne m))
  rw [← mul_sub,abs_mul,mul_assoc,mul_comm _ B]
  exact mul_le_mul_of_nonneg_left (reciprocal_shift S hx hd hb hr) (abs_nonneg _)

theorem correction_estimate (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (X : ℝ) (hx : 1 ≤ X) :
    let A := (2:ℝ)^T.card * (C + |κ|)
    |(∑ I ∈ awayIdeals (F:=F) (T : Set _) X, correctionEntry (T : Set _) X I) -
      excludedResidue T κ * log X| ≤
      exp (14 * (max M (log 2) + T.card + 1)) * (|excludedResidue T κ| + A + A / δ) := by
  intro A
  have ha : 0 ≤ A := by unfold A; positivity
  refine correction_tail (S:=(T : Set (Ideal (𝓞 F)))) hT hx
    (by linarith [div_nonneg ha hd.le]) (excluded_reciprocal_bound T hT hd hd' hc hcount) ?_
  intro Y hy _
  simpa using prime_prefix_uniform T.finite_toSet hm Y hy

end QuadraticTwists.Hilbert.Hecke
