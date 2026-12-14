import QuadraticTwists.FiniteTrace
import QuadraticTwists.SaddleCut

/-! # Recovery of the stationary weights outside the scale cutoff
In §6 the two conductors may both be proper divisors of the period.
One rapidly decaying factor suffices. The partition error is measured
against exactly the per-candidate allowance of SaddleSum.Boxes. -/
noncomputable section
namespace QuadraticTwists.StationWeight
open Real Arithmetic Arithmetic.Sieve SaddleSum

def Large (K : ℝ) (Q Z : ℕ) (ξ : ℝ) (t : Triple) :=
  K*Q*K^ξ/2 ≤ mStar (K-1) Q Z t ∨ K*Q*K^ξ/2 ≤ nStar (K-1) Q Z t

theorem scale {K ξ A : ℝ} (hk : 0 < K) (hξ : 0 < ξ) :
    (K^ξ/2)^(-(A/ξ)) = (2:ℝ)^(A/ξ) * K^(-A) := by
  rw [Real.div_rpow (by positivity : 0 ≤ K^ξ) (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul hk.le, show ξ * -(A/ξ) = -A by field_simp; ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]

theorem one_weight (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ Q : ℕ,
      J.D.q ≤ Q → ∀ x : ℝ, K J*Q*K J^ξ/2 ≤ x →
      |SmoothMellin.weight J x| ≤ C*K J^(-A) := by
  obtain ⟨C,K₀,hC,h⟩ := SmoothMellin.estimates 0 (A/ξ) (by positivity) H
  have hc := zero_lt_one.trans_le hC
  refine ⟨C*(2:ℝ)^(A/ξ),K₀,by positivity,?_⟩
  intro J hj Q hq x hx
  have hk := zero_lt_one.trans (weight_gt J)
  have hp := J.D.positive
  have hp' := hp.trans_le hq
  have hxp := lt_of_lt_of_le (by positivity) hx
  have he : K J^ξ/2 ≤ 1 + x/(K J*J.D.q) := by
    apply le_add_of_nonneg_of_le zero_le_one
    rw [le_div_iff₀ (by positivity : 0 < K J * J.D.q)]
    apply le_trans _ hx
    rw [show K J^ξ/2 * (K J*J.D.q) = K J*J.D.q*K J^ξ/2 by ring]
    gcongr
  have hv := (h J hj x hxp).1
  refine hv.trans ?_
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < K J^ξ/2) he
      (neg_nonpos.mpr (by positivity : 0 ≤ A/ξ))) hc.le).trans_eq
  rw [scale hk hξ,mul_assoc]

theorem uniform (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ u Q Z : ℕ, 0 < u → J.D.q ≤ Q → L.D.q ≤ Q → ∀ t : Triple,
      Large (K J) Q Z ξ t → ‖weights J L (K J-1) u Q Z t‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₁,hC,h₁⟩ := one_weight H hξ ha
  obtain ⟨D,K₂,hD,h₂⟩ := weight_all H
  have hd := zero_lt_one.trans_le hD
  refine ⟨C*D,max K₁ K₂,by positivity,?_⟩
  intro J L hj he u Q Z hu hq hq' t ht
  obtain ⟨hj₁,hj₂⟩ := max_le_iff.mp hj
  have hk := zero_lt_one.trans (weight_gt J)
  rw [weights,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  rcases ht with hm|hn
  · have hm' := hm.trans (le_mul_of_one_le_left
      (le_trans (by positivity) hm) (by exact_mod_cast hu : (1:ℝ) ≤ u))
    exact (mul_le_mul (h₁ J hj₁ Q hq _ hm') (h₂ L (hj₂.trans_eq he) _)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · have hn' := h₁ L (hj₁.trans_eq he) Q hq' (nStar (K J-1) Q Z t)
      (by rw [← he]; exact hn)
    rw [← he] at hn'
    exact (mul_le_mul (h₂ J hj₂ _) hn' (abs_nonneg _) hd.le).trans_eq (by ring)


theorem per_entry {k B : ℝ} {Q Z : ℕ} {t : Triple} (hk : 2 ≤ k)
    (ht : Candidate Z t) {z : ℂ} (hz : ‖z‖ ≤ B * √(Z:ℝ)/k) :
    ‖principalTerm (k-1) Q Z t z‖ ≤ allowance k B Q Z t := by
  have hx := factor_pos ht
  have pk : 0 < k := by linarith
  have hn : 0 < k-1 := by linarith
  have hd : k ≤ 2*π*(k-1) := by nlinarith [Real.two_le_pi]
  have hu : 0 ≤ (t.1:ℝ)*Q / (√(2*π*(k-1))*factor Z t) := by positivity
  simp only [principalTerm,leading,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Saddle.wave_norm,mul_one]
  rw [← SaddleSum.factor,abs_of_nonneg hu]
  have hl := div_le_div_of_nonneg_left (show 0 ≤ (t.1:ℝ)*Q by positivity)
    (show 0 < √k * factor Z t by positivity)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hd) hx.le)
  exact (mul_le_mul hl hz (norm_nonneg _) (by positivity)).trans_eq
    (by unfold allowance; ring)

/-- The retained mass may even be a complex factor of norm at most one.
Equality of the partition is needed only below both scale cutoffs. -/
theorem partition (H : MellinBounds.Inputs) {ξ B : ℝ} (hξ : 0 < ξ) (hB : 0 < B) :
    ∃ K₀ : ℝ, ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ u Q Z : ℕ, 0 < u → J.D.q ≤ Q → L.D.q ≤ Q → ∀ t, Candidate Z t →
      ∀ w : ℂ, ‖w‖ ≤ 1 → (¬Large (K J) Q Z ξ t → w = 1) →
      ‖principalTerm (K J-1) Q Z t
        (weights J L (K J-1) u Q Z t - w * weights J L (K J-1) u Q Z t)‖ ≤
        allowance (K J) B Q Z t := by
  obtain ⟨C,K₁,hC,h₁⟩ := uniform H hξ (by norm_num : (0:ℝ) < 2)
  refine ⟨max K₁ (max 2 (2*C/B)),?_⟩
  intro J L hj he u Q Z hu hq hq' t ht w hw heq
  obtain ⟨hk₁,hk⟩ := max_le_iff.mp hj
  obtain ⟨hk₂,hk₃⟩ := max_le_iff.mp hk
  have pk := zero_lt_one.trans (weight_gt J)
  apply per_entry hk₂ ht
  by_cases h : Large (K J) Q Z ξ t
  · have hZ := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ Z by
      exact_mod_cast Nat.zero_lt_of_lt ht.2.2.1)
    have hV := h₁ J L hk₁ he u Q Z hu hq hq' t h
    rw [← one_sub_mul,norm_mul]
    have hW : ‖1-w‖ ≤ 2 := by
      exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
    apply (mul_le_mul hW hV (norm_nonneg _) (by norm_num)).trans
    apply le_trans _ (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hB.le hZ) pk.le)
    rw [Real.rpow_neg pk.le,Real.rpow_two]
    rw [div_le_iff₀ hB] at hk₃
    rw [← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos pk) pk]
    nlinarith [mul_le_mul_of_nonneg_right hk₃ pk.le]
  · rw [heq h,one_mul,sub_self,norm_zero]
    positivity

open Finset Poisson
open scoped Classical

theorem count {Z : ℕ} {k : ℝ} (hk : 1 ≤ k) (hZ : (Z:ℝ) ≤ k) :
    ((candidates Z).card:ℝ) ≤ 9*k^3 := by
  unfold candidates
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [card_product, card_product, Nat.card_Icc,Nat.add_sub_cancel,Int.card_Icc,
    show ((Z:ℤ)+1- -(Z:ℤ)).toNat = 2*Z+1 by omega]
  push_cast
  have h : 2*(Z:ℝ)+1 ≤ 3*k := by linarith
  exact (mul_le_mul hZ (mul_self_le_mul_self (by positivity) h)
    (by positivity) (by linarith)).trans_eq (by ring)

theorem kernel_bound {Q v : ℕ} {t : Triple} {k : ℝ} (hk : 2 ≤ k)
    (ht : Candidate (Q^2*v) t) (hZ : ((Q^2*v:ℕ):ℝ) ≤ k) (z : ℂ) :
    ‖principalTerm (k-1) Q (Q^2*v) t z‖ ≤ k^2 * ‖z‖ := by
  have hc := (Nat.le_of_dvd (y_pos ht) ht.2.2.2).trans (Nat.sub_le _ _)
  have hp : 0 < Q^2*v := Nat.zero_lt_of_lt ht.2.2.1
  have hq : Q ≤ Q^2*v := by
    have hv : 0 < v := Nat.pos_of_mul_pos_left hp
    have h : 0 < Q := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at hp
    rw [sq]
    exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ hv)
  have hw : 1 ≤ SaddleSum.factor (Q^2*v) t :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast x_pos ht) (by exact_mod_cast y_pos ht)) (by norm_num)
  have h₁ : 1 ≤ √(2*π*(k-1)) := Real.one_le_sqrt.mpr (by nlinarith [Real.two_le_pi])
  have h₂ := one_le_mul_of_one_le_of_one_le h₁ hw
  simp only [principalTerm,leading,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Saddle.wave_norm,mul_one]
  rw [← SaddleSum.factor,abs_of_nonneg (div_nonneg (by positivity) (zero_le_one.trans h₂))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (div_le_self (by positivity) h₂).trans ?_
  rw [sq k]
  exact mul_le_mul ((Nat.cast_le.mpr hc).trans hZ) ((Nat.cast_le.mpr hq).trans hZ)
    (by positivity) (by linarith)

theorem sum_bound {Q v : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
    {k X : ℝ} (hk : 2 ≤ k) (hZ : ((Q^2*v:ℕ):ℝ) ≤ k)
    (hX : 0 ≤ X) (f : Triple → ℂ)
    (hf : ∀ t, Candidate (Q^2*v) t → ‖f t‖ ≤ X) :
    ‖SaddleSum.sum i e v (candidates (Q^2*v))
      (fun t => principalTerm (k-1) Q (Q^2*v) t (f t))‖ ≤ 9*k^5*X := by
  have hp : 0 < k := by linarith
  unfold SaddleSum.sum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ candidates (Q^2*v), k^2 * X := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_candidates.mp ht
      letI : NeZero t.1 := ⟨ht'.1.ne'⟩
      rw [norm_mul,coefficient_eq]
      apply (mul_le_of_le_one_left (norm_nonneg _) (DoublePoisson.p_bound i e _ _ _)).trans
      exact (kernel_bound hk ht' hZ _).trans
        (mul_le_mul_of_nonneg_left (hf t ht') (sq_nonneg _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (count (by linarith) hZ)
        (by positivity : 0 ≤ k^2 * X)).trans_eq (by ring)


/-- Truncating either stationary amplitude at a large scale costs
an arbitrary power, even after summing all the candidate triples.
The elementary polynomial count is enough for this estimate. -/
theorem summed (H : MellinBounds.Inputs) {ξ A : ℝ} (hξ : 0 < ξ) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
      (u v : ℕ), 0 < u → J.D.q ≤ Q → L.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ∀ w : Triple → ℂ, (∀ t, Candidate (Q^2*v) t → ‖w t‖ ≤ 1) →
      (∀ t, Candidate (Q^2*v) t → ¬Large (K J) Q (Q^2*v) ξ t → w t = 1) →
      ‖main J L (K J) i e u v - SaddleSum.sum i e v (candidates (Q^2*v))
        (fun t => principalTerm (K J-1) Q (Q^2*v) t
          (w t * weights J L (K J-1) u Q (Q^2*v) t))‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₁,hC,h₁⟩ := uniform H hξ (show 0 < A+5 by positivity)
  refine ⟨18*C,max 2 K₁, by positivity,?_⟩
  intro J L hk he Q D E i e u v hu hq hq' hz w hw hw'
  have hZ : ((Q^2*v:ℕ):ℝ) ≤ K J := by push_cast; exact hz
  let W := weights J L (K J-1) u Q (Q^2*v)
  have hp := zero_lt_one.trans (weight_gt J)
  let X := 2*(C*K J ^ (-(A+5)))
  have hx : 0 ≤ X := by unfold X; positivity
  have ht : ∀ t, Candidate (Q^2*v) t → ‖W t - w t * W t‖ ≤ X := by
    intro t ht
    by_cases hL : Large (K J) Q (Q^2*v) ξ t
    · rw [← one_sub_mul, norm_mul]
      have hg : ‖1 - w t‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hw _ ht])
      exact mul_le_mul hg (h₁ J L (le_of_max_le_right hk) he u Q _ hu hq hq' t hL)
        (norm_nonneg _) (by norm_num)
    · rw [hw' _ ht hL,one_mul,sub_self,norm_zero]
      exact hx
  have hb := sum_bound i e (le_of_max_le_left hk) hZ hx _ ht
  simp only [main,SaddleSum.sum, ← sum_sub_distrib, ← mul_sub,principalTerm,leading]
  apply hb.trans_eq
  unfold X
  rw [show -(A+5) = -A + -(5:ℝ) by ring, Real.rpow_add hp,Real.rpow_neg hp.le 5,
    show K J^(5:ℝ) = K J^5 by exact_mod_cast Real.rpow_natCast (K J) 5]
  field_simp
  ring


open DoublePoisson
variable {J : Instance} {Q v : ℕ} {ξ : ℝ} {t : Triple}

def mass (J : Instance) (Q v : ℕ) (ξ : ℝ) (t : Triple) : ℂ :=
  ↑(∑ b ∈ CandidateSum.boxes J Q v ξ t, Dyadic.box b (SaddleCut.point J Q v t))

theorem mass_bound (ht : Candidate (Q^2*v) t) (J : Instance) (ξ : ℝ) :
    ‖mass J Q v ξ t‖ ≤ 1 := by
  have h := SaddleCut.mass ht J ξ
  rw [mass,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem mass_eq (hk : 6 ≤ K J) (hz : (Q:ℝ)^2*v ≤ K J) (hx : ξ ≤ 1/20)
    (ht : Candidate (Q^2*v) t) (hn : ¬Large (K J) Q (Q^2*v) ξ t) :
    mass J Q v ξ t = 1 := by
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  exact (congrArg Complex.ofReal (SaddleCut.recover hk hz hx ht
    (le_of_not_ge h₁) (le_of_not_ge h₂))).trans Complex.ofReal_one

theorem split (J : Instance) (Q v : ℕ) (ξ : ℝ) (t : Triple) (z : ℂ) :
    mass J Q v ξ t * z =
      ∑ b ∈ CandidateSum.boxes J Q v ξ t, (Dyadic.box b (SaddleCut.point J Q v t):ℂ)*z := by
  rw [mass,Complex.ofReal_sum,Finset.sum_mul]

/-- The concrete estimate for the partition field of SaddleSum.Boxes. -/
theorem pieces_bound (H : MellinBounds.Inputs) {B : ℝ} (hξ : 0 < ξ)
    (hx : ξ ≤ 1/20) (hB : 0 < B) :
    ∃ K₀ : ℝ, ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ u Q v : ℕ, 0 < u → J.D.q ≤ Q → L.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ∀ t, Candidate (Q^2*v) t →
      ‖principalTerm (K J-1) Q (Q^2*v) t
        (weights J L (K J-1) u Q (Q^2*v) t -
          ∑ b ∈ CandidateSum.boxes J Q v ξ t, (Dyadic.box b (SaddleCut.point J Q v t):ℂ) *
            weights J L (K J-1) u Q (Q^2*v) t)‖ ≤ allowance (K J) B Q (Q^2*v) t := by
  obtain ⟨K₁,h⟩ := partition H hξ hB
  refine ⟨max 6 K₁,?_⟩
  intro J L hk he u Q v hu hq hq' hz t ht
  rw [← split]
  exact h J L (le_of_max_le_right hk) he u Q _ hu hq hq' t ht _ (mass_bound ht J ξ)
    (mass_eq (le_of_max_le_left hk) hz hx ht)

/-- Exact finite leading sum with each candidate evaluated only
on the boxes selected by the frequency truncation. -/
def cutMain (J L : Instance) {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
    (u v : ℕ) (ξ : ℝ) :=
  SaddleSum.sum i e v (candidates (Q^2*v))
    (fun t => ∑ b ∈ CandidateSum.boxes J Q v ξ t,
      principalTerm (K J-1) Q (Q^2*v) t
        ((Dyadic.box b (SaddleCut.point J Q v t):ℂ)* weights J L (K J-1) u Q (Q^2*v) t))

theorem main_truncation (H : MellinBounds.Inputs) {A : ℝ}
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (ha : 0 < A) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} {D E : Primitive} (i : Period Q D) (e : Period Q E)
      (u v : ℕ), 0 < u → J.D.q ≤ Q → L.D.q ≤ Q → (Q:ℝ)^2*v ≤ K J →
      ‖main J L (K J) i e u v - cutMain J L i e u v ξ‖ ≤ C*K J^(-A) := by
  obtain ⟨C,K₁,hC,h⟩ := summed H hξ ha
  refine ⟨C,max 6 K₁,hC,?_⟩
  intro J L hk he Q D E i e u v hu hq hq' hz
  have h' := h J L (le_of_max_le_right hk) he i e u v hu hq hq' hz (mass J Q v ξ)
    (fun _ ht => mass_bound ht J ξ) (fun _ ht => mass_eq (le_of_max_le_left hk) hz hx ht)
  simpa only [cutMain,principalTerm,leading,← Finset.mul_sum,← split] using h'

end QuadraticTwists.StationWeight
