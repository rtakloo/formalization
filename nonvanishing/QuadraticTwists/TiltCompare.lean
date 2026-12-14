import QuadraticTwists.TypicalBase

/-! # Comparison with the independent model in Lemma 10.1

The trace error is propagated through the Hecke relation with explicit
cutoff and coefficient costs. Both the degree and the set of primes
may vary with the weight.
-/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError Real Filter Topology Finset

/-- A uniform Petersson allowance at all indices through the weight. -/
theorem trace_allowance (H : Petersson.Inputs) :
    ∃ K₀ : ℝ, ∀ L : Instance, K₀ ≤ K L →
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ K L →
      |mean L.F (fun i => eigen L.F i n) - (if n = 1 then 1 else 0)| ≤
        1 / (K L)^11 := by
  obtain ⟨C,K₁,_,ht⟩ := Petersson.estimates 2 8 (by norm_num) (by norm_num) H
  refine ⟨max K₁ C,?_⟩
  intro L hk n hn hl
  have hk0 := zero_lt_one.trans (weight_gt L)
  have hu := (ht L (max_le_iff.mp hk).1).2 1 n (by simp) hn
  norm_num [off,trace,eigen_one] at hu
  apply (hu hl).trans
  rw [Real.rpow_neg hk0.le,show (12:ℝ) = ↑(12:ℕ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (max_le_iff.mp hk).2 (by positivity :
    0 ≤ (K L)^11)).trans_eq (by ring)

theorem compare_cost {X Y k : ℝ} {d : ℕ} (hx : 1 ≤ X)
    (hy : 2 ≤ Y) (hk : X^2*Y^d ≤ k) :
    X^7 * (Y^3)^d * (1/k^11) ≤ 1/k := by
  have hy1 : 1 ≤ Y := by linarith
  have hY := one_le_pow₀ hy1 (n := d)
  have hX := one_le_pow₀ hx (n := 2)
  have h1 : X ≤ k := (show X ≤ X^2 by nlinarith).trans
    ((le_mul_of_one_le_right (sq_nonneg _) hY).trans hk)
  have h2 : Y^d ≤ k := (le_mul_of_one_le_left (zero_le_one.trans hY) hX).trans hk
  have hpos : 0 < k := zero_lt_one.trans_le (hx.trans h1)
  rw [mul_one_div,div_le_div_iff₀ (by positivity) hpos,pow_right_comm Y 3 d]
  apply le_trans _ (show k^10 * k ≤ 1 * k^11 by ring_nf; exact le_rfl)
  apply mul_le_mul_of_nonneg_right _ hpos.le
  exact (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hx) h1 7)
    (pow_le_pow_left₀ (zero_le_one.trans hY) h2 3) (by positivity) (by positivity)).trans_eq
    (by ring)


namespace Compare
abbrev Fn := (ℕ → ℝ) → ℝ
variable {L : Instance} {B : Box} {Y X : ℝ} {J : ℕ}

def diff (L : Instance) (M : Model (K L)) (f : Fn) :=
  mean L.F (fun i => f (eigen L.F i)) - M.μ.avg (fun i => f (M.l i))

theorem agree (hh : SecondStart.Hecke) (M : Model (K L)) {f g : Fn}
    (h : ∀ l, Hecke l → f l = g l) : diff L M f = diff L M g := by
  unfold diff
  exact congrArg₂ (· - ·)
    (congrArg (mean L.F) (funext fun i => h _ (hh L.F i)))
    (congrArg M.μ.avg (funext fun i => h _ (M.hecke i)))

theorem add (M : Model (K L)) (f g : Fn) :
    diff L M (fun l => f l + g l) = diff L M f + diff L M g := by
  simp only [diff,mean,Law.avg,mul_add,sum_add_distrib]
  ring

theorem scale (M : Model (K L)) (c : ℝ) (f : Fn) :
    diff L M (fun l => c * f l) = c * diff L M f := by
  simp only [diff,mean,Law.avg,mul_sub,mul_sum,mul_left_comm c]

theorem sum {ι : Type} (M : Model (K L)) (S : Finset ι) (f : ι → Fn) :
    diff L M (fun l => ∑ i ∈ S, f i l) = ∑ i ∈ S, diff L M (f i) := by
  simp only [diff,mean,Law.avg,mul_sum,sum_sub_distrib]
  rw [sum_comm,sum_comm (t := S)]

/-- One application of the Hecke relation costs at most the number of
divisors of the first argument. The cutoff does not increase. -/
theorem pair (hh : SecondStart.Hecke) (M : Model (K L)) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (W : Fn) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ r : ℕ, 0 < r → r ≤ m*n → |diff L M (fun l => l r * W l)| ≤ A) :
    |diff L M (fun l => l m * l n * W l)| ≤ m.divisors.card * A := by
  let S := m.divisors.filter fun d => d ∣ n
  let f : ℕ → Fn := fun d l => l (m/d * (n/d)) * W l
  rw [agree hh M (g := fun l => ∑ d ∈ S, f d l) (fun l hl => by
    rw [hl m n hm hn,← sum_filter,Finset.sum_mul]),sum M S f]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _d ∈ S, A)
  · apply sum_le_sum
    intro d hd
    obtain ⟨hdm,hdn⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_mem_divisors hdm
    exact h _ (Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hdm)) hp)
      (Nat.div_pos (Nat.le_of_dvd hn hdn) hp))
      (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hA

theorem small_mem {p : ℕ} (hp : p ∈ small B Y) : Nat.Prime p ∧ (p:ℝ) ≤ Y :=
  ⟨HarmonicBox.in_support B p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem count (B : Box) (hy : 1 ≤ Y) : ((small B Y).card:ℝ) ≤ Y := by
  apply le_trans _ (MixedSeries.count Y hy)
  apply Nat.cast_le.mpr
  exact card_le_card (fun p hp => MixedSeries.member (small_mem hp).1.pos (small_mem hp).2)

def linear (B : Box) (Y : ℝ) (J : ℕ) : Fn := fun l => 1 + primeSum B Y l / J

/-- Induction on the power of the linear tilt. The two Hecke branches
at a prime give an upper bound 1+2Y for the coefficient growth at each step. -/
theorem power (hh : SecondStart.Hecke) (M : Model (K B.J)) (hy : 2 ≤ Y) (hj : 0 < J)
    {E : ℝ} (he : 0 ≤ E) (h : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K B.J →
      |diff B.J M (fun l => l r)| ≤ E) (d r : ℕ)
    (hr : 0 < r) (hrd : (r:ℝ)*Y^d ≤ K B.J) :
    |diff B.J M (fun l => l r * linear B Y J l ^ d)| ≤ (Y^3)^d * E := by
  have hy1 : 1 ≤ Y := by linarith
  have hy0 : 0 < Y := by linarith
  have hj1 : (1:ℝ) ≤ J := by exact_mod_cast hj
  induction d generalizing r with
  | zero => simpa using h r hr (by simpa using hrd)
  | succ d ih =>
    let W : Fn := fun l => linear B Y J l ^ d
    let f : ℕ → Fn := fun p l => l p * l r * W l
    let c := fun p => alpha B.J.D p / J
    let A := (Y^3)^d * E
    have ha : 0 ≤ A := by unfold A; positivity
    have hsplit (l : ℕ → ℝ) :
        l r * linear B Y J l ^ (d+1) =
        l r * W l + ∑ p ∈ small B Y, c p * f p l := by
      rw [pow_succ]
      change l r * (W l * (1+primeSum B Y l/J)) = _
      rw [mul_add,mul_one,mul_add,primeSum,Finset.sum_div,Finset.mul_sum,Finset.mul_sum]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by unfold c f; ring)
    have hr' : (r:ℝ) * Y^d ≤ K B.J := by
      rw [pow_succ,← mul_assoc] at hrd
      exact (le_mul_of_one_le_right (by positivity) hy1).trans hrd
    have hp (p : ℕ) (hp : p ∈ small B Y) :
        |diff B.J M (fun l => c p * f p l)| ≤ 2*A := by
      obtain ⟨hp',hpY⟩ := small_mem hp
      have hc : |c p| ≤ 1 := by
        rw [show c p = alpha B.J.D p / J from rfl,abs_div,abs_of_nonneg (Nat.cast_nonneg J : 0 ≤ (J:ℝ))]
        exact (div_le_self (abs_nonneg _) hj1).trans (FirstMoment.character _ _)
      rw [scale M (c p) (f p)]
      apply (Aggregate.bounded_factor hc).trans
      have hcard : (p.divisors.card:ℝ) = 2 := by simp [hp'.divisors,hp'.ne_one.symm]
      rw [← hcard]
      apply pair hh M hp'.pos hr W ha
      intro n hn hnr
      apply ih n hn
      apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnr)
        (by positivity : 0 ≤ Y^d))
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpY (Nat.cast_nonneg _))
        (by positivity : 0 ≤ Y^d)).trans (by rw [pow_succ] at hrd; convert hrd using 1; ring)
    rw [show (fun l => l r * linear B Y J l ^ (d+1)) =
      (fun l => l r * W l + ∑ p ∈ small B Y, c p * f p l) from funext hsplit,
      add M (fun l => l r * W l) (fun l => ∑ p ∈ small B Y, c p * f p l),
      sum M (small B Y) (fun p l => c p * f p l)]
    apply (abs_add_le _ _).trans
    apply (add_le_add (ih r hr hr') ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hp))).trans
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ A + Y * (2*A) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (count B hy1) (by positivity))
      _ = (1+2*Y)*A := by ring
      _ ≤ Y^3*A := by
        apply mul_le_mul_of_nonneg_right _ ha
        nlinarith [sq_nonneg (Y-2), mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg Y)]
      _ = (Y^3)^(d+1)*E := by unfold A; rw [pow_succ]; ring


theorem polynomial (hh : SecondStart.Hecke) (M : Model (K B.J)) (hy : 2 ≤ Y) (hj : 0 < J)
    (h : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ K B.J →
      |mean B.J.F (fun i => eigen B.J.F i r) - (if r = 1 then 1 else 0)| ≤ 1/(K B.J)^11)
    (d : ℕ) (hx : 1 ≤ X) (hd : X^2 * Y^d ≤ K B.J)
    {ι : Type} (s : Finset ι) (c : ι → ℝ) (m : ι → ℕ)
    (hm : ∀ i ∈ s, c i ≠ 0 → 0 < m i ∧ (m i:ℝ) ≤ X)
    (hc : ∑ i ∈ s, |c i| ≤ X^3) :
    |diff B.J M (fun l => (∑ i ∈ s, c i * l (m i))^2 * linear B Y J l ^ d)| ≤ 1 / K B.J := by
  let W : Fn := fun l => linear B Y J l ^ d
  let v : ι → ι → Fn := fun i j l => l (m i) * l (m j) * W l
  let F : ι → ι → Fn := fun i j l => (c i * c j) * v i j l
  let A := (Y^3)^d * (1/(K B.J)^11)
  have hy0 : 0 < Y := by linarith
  have hk0 := zero_lt_one.trans (weight_gt B.J)
  have ha : 0 ≤ A := by unfold A; positivity
  have hbase (r : ℕ) (hr : 0 < r) (hrk : (r:ℝ) ≤ K B.J) :
      |diff B.J M (fun l => l r)| ≤ 1/(K B.J)^11 := by
    unfold diff
    rw [M.mean _ hr hrk]
    exact h r hr hrk
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj' : j ∈ s) :
      |diff B.J M (F i j)| ≤ |c i| * |c j| * (X*A) := by
    unfold F
    rw [scale M (c i * c j) (v i j),abs_mul,abs_mul]
    by_cases he : c i = 0
    · simp [he]
    by_cases he' : c j = 0
    · simp [he']
    obtain ⟨hi₀,hi₁⟩ := hm i hi he
    obtain ⟨hj₀,hj₁⟩ := hm j hj' he'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Nat.card_divisors_le_self (m i))).trans hi₁) ha)
    apply pair hh M hi₀ hj₀ W ha
    intro r hr hr'
    apply power hh M hy hj (by positivity) hbase d r hr
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]
    apply le_trans (Nat.cast_le.mpr hr')
    rw [Nat.cast_mul]
    exact mul_le_mul hi₁ hj₁ (Nat.cast_nonneg _) (zero_le_one.trans hx)
  have hs (l : ℕ → ℝ) :
      (∑ i ∈ s, c i * l (m i))^2 * linear B Y J l ^ d = ∑ i ∈ s, ∑ j ∈ s, F i j l := by
    rw [sq,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by unfold F v W; ring
  rw [show (fun l => (∑ i ∈ s, c i * l (m i))^2 * linear B Y J l ^ d) =
    (fun l => ∑ i ∈ s, ∑ j ∈ s, F i j l) from funext hs, sum M s (fun i l => ∑ j ∈ s, F i j l)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ i ∈ s, ∑ j ∈ s, |c i| * |c j| * (X*A))
  · apply sum_le_sum
    intro i hi
    rw [sum M s (F i)]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hpair i hi))
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
  apply le_trans _ (compare_cost hx hy hd)
  rw [← sq]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    hc 2) (mul_nonneg (zero_le_one.trans hx) ha)).trans_eq
  unfold A
  ring

open Squarefree (Divisor)

theorem sequence_coprime {l : ℕ → ℝ} (hl : Hecke l) {r t : ℕ}
    (hr : 0 < r) (ht : 0 < t) (hc : r.Coprime t) : l (r*t) = l r * l t := by
  rw [hl r t hr ht]
  symm
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hr.ne'⟩)]
  · simp
  intro b hb hne
  rw [if_neg]
  intro hdiv
  have he := Nat.dvd_gcd (Nat.mem_divisors.mp hb).1 hdiv
  rw [hc.gcd_eq_one] at he
  exact hne (Nat.eq_one_of_dvd_one he)

theorem sequence_product (B : Box) {l : ℕ → ℝ} (hl : Hecke l) (ho : l 1 = 1)
    (s : Finset B.Place) :
    ∏ j ∈ s, (alpha B.J.D j.val * l j.val) =
      alpha B.J.D (∏ j ∈ s, j.val) * l (∏ j ∈ s, j.val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alpha_one,ho]
  | @insert j s hj ih =>
    have h0 : 0 < ∏ k ∈ s, k.val :=
      prod_pos (fun k _ => (HarmonicBox.in_support B _ k.property).pos)
    have h := HarmonicBox.in_support B _ j.property
    have hc : j.val.Coprime (∏ k ∈ s, k.val) := by
      apply Nat.Coprime.prod_right
      intro k hk
      apply (Nat.coprime_primes h (HarmonicBox.in_support B _ k.property)).mpr
      intro e
      exact hj ((Subtype.ext e : j = k).symm ▸ hk)
    rw [prod_insert hj,prod_insert hj,ih,SecondStart.alpha_mul,sequence_coprime hl h.pos h0 hc]
    ring

def coefficientOf (B : Box) (w : ℝ → ℝ) (m : Divisor B.Place) :=
  Squarefree.coeff B.p (profileOf B w) m * alpha B.J.D (HarmonicBox.ix B m)

theorem taperedOf_eq (B : Box) (w : ℝ → ℝ) {l : ℕ → ℝ} (hl : Hecke l) (ho : l 1 = 1) :
    taperedOf B w l = ∑ m, coefficientOf B w m * l (HarmonicBox.ix B m) := by
  apply sum_congr rfl
  intro m _
  rw [coefficientOf,mul_assoc,chosen_ix,← sequence_product B hl ho,chosen,prod_filter]

def coefficient (B : Box) (j : ℕ) := coefficientOf B (taper j)

theorem tapered_eq (B : Box) (j : ℕ) {l : ℕ → ℝ} (hl : Hecke l) (ho : l 1 = 1) :
    tapered B j l = ∑ m, coefficient B j m * l (HarmonicBox.ix B m) :=
  taperedOf_eq B (taper j) hl ho

theorem profileOf_onBox (B : Box) (w : ℝ → ℝ) (hw : ∀ t, |w t| ≤ 1) :
    onBox B (profileOf B w) := by
  intro m
  rw [profileOf,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans (onBox_sharp B _)

theorem taper_bound (j : ℕ) (t : ℝ) : |taper j t| ≤ 1 := by
  unfold taper
  rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)

theorem profile_onBox (B : Box) (j : ℕ) : onBox B (profile B j) :=
  profileOf_onBox B (taper j) (taper_bound j)

end Compare

/-- The weight threshold is independent of the bounded profile, prime
cutoff, conductor and degree on the indicated support range. -/
theorem profile_saving (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ K₀ : ℝ, ∀ B : Box, K₀ ≤ K B.J →
    ∀ (w : ℝ → ℝ), (∀ t, |w t| ≤ 1) → ∀ J : ℕ, 0 < J → ∀ Y : ℝ, 2 ≤ Y → 1 ≤ B.X →
    B.X^2 * Y^(2*J) ≤ K B.J → ∀ M : Model (K B.J),
    |mean B.J.F (fun i => (taperedOf B w (eigen B.J.F i))^2 *
      (amp J (primeSum B Y (eigen B.J.F i)))^2) -
      M.μ.avg (fun i => (taperedOf B w (M.l i))^2 * (amp J (primeSum B Y (M.l i)))^2)| ≤
        1 / K B.J := by
  obtain ⟨K₀,h⟩ := trace_allowance H
  refine ⟨K₀,?_⟩
  intro B hk w hw J hj Y hy hx hd M
  have hprof := Compare.profileOf_onBox B w hw
  have hsum : (∑ m, |Compare.coefficientOf B w m|) ≤ B.X^3 := by
    apply le_trans _ (profile_cost B hx hprof)
    apply sum_le_sum
    intro m _
    rw [Compare.coefficientOf,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (FirstMoment.character _ _)
  have hm (m : Squarefree.Divisor B.Place) (_ : m ∈ (univ : Finset (Squarefree.Divisor B.Place)))
      (hne : Compare.coefficientOf B w m ≠ 0) :
      0 < HarmonicBox.ix B m ∧ (HarmonicBox.ix B m:ℝ) ≤ B.X :=
    ⟨HarmonicBox.ix_pos B m,onBox_support B hprof m (left_ne_zero_of_mul hne)⟩
  have h₁ (i : Fin B.J.F.d) :=
    Compare.taperedOf_eq B w (l := eigen B.J.F i) (hh _ _) (eigen_one _ _)
  have h₂ (i : Fin M.n) := Compare.taperedOf_eq B w (M.hecke i) (M.one i)
  simp only [h₁,h₂,amp,← pow_mul,mul_comm J 2]
  exact Compare.polynomial hh M hy hj (h _ hk) (2*J) hx hd univ
    (Compare.coefficientOf B w) (HarmonicBox.ix B) hm hsum

theorem compare_profile (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ K₀ : ℝ, ∀ B : Box, K₀ ≤ K B.J →
    ∀ (w : ℝ → ℝ), (∀ t, |w t| ≤ 1) → ∀ J : ℕ, 0 < J → ∀ Y : ℝ, 2 ≤ Y → 1 ≤ B.X →
    B.X^2 * Y^(2*J) ≤ K B.J → ∀ M : Model (K B.J),
    |mean B.J.F (fun i => (taperedOf B w (eigen B.J.F i))^2 *
      (amp J (primeSum B Y (eigen B.J.F i)))^2) -
      M.μ.avg (fun i => (taperedOf B w (M.l i))^2 * (amp J (primeSum B Y (M.l i)))^2)| ≤ 1 := by
  obtain ⟨K₀,h⟩ := profile_saving H hh
  exact ⟨K₀,fun B hk w hw J hj Y hy hx hd M =>
    (h B hk w hw J hj Y hy hx hd M).trans (div_le_self zero_le_one (weight_gt _).le)⟩

theorem tapered_saving (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ K₀ : ℝ, ∀ B : Box, K₀ ≤ K B.J → ∀ j J : ℕ, 0 < J → ∀ Y : ℝ, 2 ≤ Y → 1 ≤ B.X →
    B.X^2 * Y^(2*J) ≤ K B.J → ∀ M : Model (K B.J),
    |mean B.J.F (fun i => (tapered B j (eigen B.J.F i))^2 *
      (amp J (primeSum B Y (eigen B.J.F i)))^2) -
      M.μ.avg (fun i => (tapered B j (M.l i))^2 * (amp J (primeSum B Y (M.l i)))^2)| ≤
        1 / K B.J := by
  obtain ⟨K₀,h⟩ := profile_saving H hh
  exact ⟨K₀,fun B hk j => h B hk (taper j) (Compare.taper_bound j)⟩

theorem compare_tapered (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ K₀ : ℝ, ∀ B : Box, K₀ ≤ K B.J → ∀ j J : ℕ, 0 < J → ∀ Y : ℝ, 2 ≤ Y → 1 ≤ B.X →
    B.X^2 * Y^(2*J) ≤ K B.J → ∀ M : Model (K B.J),
    |mean B.J.F (fun i => (tapered B j (eigen B.J.F i))^2 *
      (amp J (primeSum B Y (eigen B.J.F i)))^2) -
      M.μ.avg (fun i => (tapered B j (M.l i))^2 * (amp J (primeSum B Y (M.l i)))^2)| ≤ 1 := by
  obtain ⟨K₀,h⟩ := compare_profile H hh
  exact ⟨K₀,fun B hk j => h B hk (taper j) (Compare.taper_bound j)⟩

theorem compare_prime (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    ∃ K₀ : ℝ, ∀ B : Box, K₀ ≤ K B.J → ∀ Y : ℝ, 2 ≤ Y → Y^2 ≤ K B.J → ∀ M : Model (K B.J),
    |mean B.J.F (fun i => (primeSum B Y (eigen B.J.F i))^2) -
      M.μ.avg (fun i => (primeSum B Y (M.l i))^2)| ≤ 1 := by
  obtain ⟨K₀,h⟩ := trace_allowance H
  refine ⟨K₀,?_⟩
  intro B hk Y hy hd M
  have hy1 : 1 ≤ Y := by linarith
  have hsum : ∑ p ∈ small B Y, |alpha B.J.D p| ≤ Y^3 := by
    apply le_trans (b := ∑ _p ∈ small B Y, (1:ℝ))
    · exact sum_le_sum fun _ _ => FirstMoment.character _ _
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply (Compare.count B hy1).trans
    nlinarith [sq_nonneg (Y-1), mul_nonneg (sub_nonneg.mpr hy1) (sq_nonneg Y)]
  have hm (p : ℕ) (hp : p ∈ small B Y) (_ : alpha B.J.D p ≠ 0) : 0 < p ∧ (p:ℝ) ≤ Y :=
    ⟨(Compare.small_mem hp).1.pos,(Compare.small_mem hp).2⟩
  have hc := Compare.polynomial (B := B) hh M hy Nat.one_pos (h _ hk) 0 hy1
    (by simpa using hd) (small B Y) (alpha B.J.D) (fun p => p) hm hsum
  simpa only [pow_zero,mul_one,Compare.diff,primeSum] using
    hc.trans (div_le_self zero_le_one (weight_gt _).le)

end QuadraticTwists.Typical
