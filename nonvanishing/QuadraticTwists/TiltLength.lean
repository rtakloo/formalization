import QuadraticTwists.TypicalBase
import QuadraticTwists.Residuals

/-! # Length of the short-prime tilt and the reciprocal prime sums -/
noncomputable section
namespace QuadraticTwists.Typical
open Arithmetic Arithmetic.Sieve Finset Real Filter Topology

def depth (k : ℝ) := ⌈4 * log (log k)⌉₊
def cutoff (k t : ℝ) := exp ((log k)^(1-t))

def Reciprocals : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 2 ≤ X →
  |(∑ p ∈ Sieve.primes X, 1/(p:ℝ)) - log (log X)| ≤ C

theorem primes_subset {x y : ℝ} (h : x ≤ y) : Sieve.primes x ⊆ Sieve.primes y := by
  intro p hp
  obtain ⟨hh,hn⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hh).trans_le
    (Nat.succ_le_succ (Nat.floor_mono h))),hn⟩

theorem support_bounds {B : Box} {k t C : ℝ} (hk : 2 ≤ k) (hy : 2 ≤ cutoff k t)
    (hx : B.X ≤ k) (hc : cutoff k t ≤ k)
    (h : ∀ X : ℝ, 2 ≤ X → |(∑ p ∈ Sieve.primes X, 1/(p:ℝ)) - log (log X)| ≤ C) :
    (∑ p ∈ B.support, 1/(p:ℝ)) ≤ log (log k)+C ∧
    (∑ p ∈ B.support \ small B (cutoff k t), 1/(p:ℝ)) ≤ t*log (log k)+2*C := by
  have hp : B.support ⊆ Sieve.primes k := (sdiff_subset).trans (primes_subset hx)
  have hs : B.support \ small B (cutoff k t) ⊆ Sieve.primes k \ Sieve.primes (cutoff k t) := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hp hm, fun hu => hn (mem_filter.mpr ⟨hm,(PrimeSum.prime_bounds hu).2⟩)⟩
  have ht := (abs_le.mp (h k hk)).2
  constructor
  · exact (sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)).trans (by linarith)
  · apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    rw [sum_sdiff_eq_sub (primes_subset hc)]
    have hu := (abs_le.mp (h _ hy)).1
    rw [cutoff,log_exp,log_rpow (log_pos (by linarith : 1 < k))] at hu
    unfold cutoff
    linarith

/-- Rounding adds less than one to the degree before squaring the polynomial. -/
theorem tilt_margin {a t : ℝ} (ha : a < 1/3) (ht : 0 < t) :
    ∀ᶠ k in atTop, 2 ≤ k ∧ 1 ≤ log (log k) ∧
      (2*(depth k:ℝ))*(log k)^(1-t) ≤ (1-2*a)*log k := by
  have hl := (isLittleO_log_rpow_atTop ht).bound
    (show 0 < (1-2*a)/10 by linarith)
  filter_upwards [eventually_ge_atTop 2,tendsto_log_atTop.eventually hl,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with k hk hb hr
  change 1 ≤ log (log k) at hr
  have h : 0 < log k := log_pos (by linarith)
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log k)),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos h t).le] at hb
  have hd : (depth k:ℝ) < 4*log (log k)+1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨hk,hr,?_⟩
  calc
    _ ≤ ((1-2*a)*(log k)^t)*(log k)^(1-t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add h,add_sub_cancel,Real.rpow_one]

theorem lengths (H : Reciprocals) {a t : ℝ} (ha : 0 < a) (ha' : a < 1/3)
    (ht : 0 < t) (ht' : t < 1) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ (J : Instance), K₀ ≤ K J → ∀ P : Finset ℕ,
      let k := K J
      let B := box J P a
      let Y := cutoff k t
      let d := depth k
      let R := log (log k)
      1 ≤ R ∧ 0 < d ∧ 4*R ≤ (d:ℝ) ∧ 2 ≤ Y ∧ Y^2 ≤ k ∧ B.X ≤ k ∧
        B.X^2*Y^(2*d) ≤ k ∧ (∑ p ∈ B.support, 1/(p:ℝ)) ≤ R+C ∧
        (∑ p ∈ B.support \ small B Y, 1/(p:ℝ)) ≤ t*R+2*C := by
  obtain ⟨C,hC,h⟩ := H
  obtain ⟨K₀,h₀⟩ := eventually_atTop.mp (tilt_margin ha' ht)
  refine ⟨C,K₀,hC,?_⟩
  intro J hJ P k B Y d R
  obtain ⟨hk,hr,hl⟩ := h₀ k hJ
  have hp : 0 < k := by linarith
  have hj : 1 ≤ log k := hr.trans (Real.log_le_self (Real.log_nonneg (by linarith)))
  have hy : 2 ≤ Y :=
    le_trans (by linarith [Real.one_le_rpow hj (sub_nonneg.mpr ht'.le)])
      (Real.add_one_le_exp ((log k)^(1-t)))
  have hd : 4*R ≤ (d:ℝ) := Nat.le_ceil _
  have hd' : 0 < d := by
    have hR : 1 ≤ R := hr
    exact_mod_cast (show (0:ℝ) < d by linarith)
  have hx : 1 ≤ B.X := valid J P ha
  have hx' : B.X ≤ k := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ k)
    (by linarith : a ≤ 1)).trans_eq (Real.rpow_one _)
  have hy' : 1 ≤ Y := by linarith
  have hlen : B.X^2*Y^(2*d) ≤ k := by
    rw [← Real.log_le_log_iff (by positivity) hp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have hylog : log Y = (log k)^(1-t) := Real.log_exp _
    have hxlog : log B.X = a * log k := Real.log_rpow hp a
    rw [hxlog,hylog,Nat.cast_mul,Nat.cast_ofNat]
    change (2*(d:ℝ))*(log k)^(1-t) ≤ (1-2*a)*log k at hl
    linarith
  have hy2 : Y^2 ≤ k :=
    (pow_le_pow_right₀ hy' (by omega : 2 ≤ 2*d)).trans
      ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx)).trans hlen)
  have hyk : Y ≤ k := (le_self_pow₀ hy' (by decide : (2:ℕ) ≠ 0)).trans hy2
  exact ⟨hr,hd',hd,hy,hy2,hx',hlen,support_bounds hk hy hx' hyk h⟩

/-- Adding a prime p increases the logarithm of A+M+1 by at most 1/p,
because the value before the increment is at least log p. -/
theorem log_increment {A M : ℝ} {p : ℕ} (hA : 0 ≤ A) (hm : 0 ≤ M)
    (hp : 2 ≤ (p:ℝ)) (hs : log (p:ℝ) ≤ PrimeSum.a p + A + M) (ha : PrimeSum.a p ≤ 1) :
    log (PrimeSum.a p + A + M + 1) ≤ 1/(p:ℝ) + log (A+M+1) := by
  have hd : 0 < A+M+1 := by positivity
  have hn : 0 < PrimeSum.a p + A + M + 1 :=
    by linarith [Real.log_nonneg (by linarith : 1 ≤ (p:ℝ))]
  rw [← sub_le_iff_le_add,← log_div hn.ne' hd.ne']
  apply (log_le_sub_one_of_pos (div_pos hn hd)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  have hpp : 0 < (p:ℝ) := by linarith
  have hval : PrimeSum.a p ≤ 1/(p:ℝ) * (A+M+1) := by
    rw [PrimeSum.a,one_div,inv_mul_eq_div,div_le_div_iff_of_pos_right hpp]
    linarith
  linarith

theorem lower_primes {M : ℝ} (h : PrimeSum.Mertens M) (n : ℕ) :
    log (PrimeSum.A n+M+1) ≤ (∑ p ∈ Sieve.primes n, 1/(p:ℝ)) + log (M+1) := by
  induction n with
  | zero =>
    have he : Sieve.primes 0 = ∅ := by
      ext p
      simp [Sieve.primes,Nat.lt_one_iff]
      rintro rfl
      exact Nat.not_prime_zero
    simp [PrimeSum.A,he]
  | succ n ih =>
    let p := n+1
    have he : Sieve.primes (p:ℝ) =
        if p.Prime then insert p (Sieve.primes n) else Sieve.primes n := by
      simp only [Sieve.primes,Nat.floor_natCast,p,range_add_one,filter_insert]
    have hn : p ∉ Sieve.primes (n:ℝ) := by
      simp [Sieve.primes,p]
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast Nat.succ_pos n
    change log (PrimeSum.A p+M+1) ≤ (∑ q ∈ Sieve.primes p, 1/(q:ℝ)) + log (M+1)
    by_cases ht : p.Prime
    · rw [if_pos ht] at he
      have hA : PrimeSum.A p = PrimeSum.a p + PrimeSum.A n := by
        rw [PrimeSum.A,he,sum_insert hn]; rfl
      have hs := (abs_le.mp (h.2 p hp)).1
      rw [hA] at hs
      have hmem : p ∈ Sieve.primes (p:ℝ) := by rw [he]; exact mem_insert_self _ _
      have hnn : 0 ≤ PrimeSum.A n := sum_nonneg fun _ hq => (PrimeSum.a_bounds hq).1
      rw [hA,he,sum_insert hn,add_assoc (1/(p:ℝ))]
      exact (log_increment hnn h.1 (PrimeSum.prime_bounds hmem).1 (by linarith)
        (PrimeSum.a_bounds hmem).2).trans (add_le_add le_rfl ih)
    · rw [if_neg ht] at he
      rw [PrimeSum.A,he]
      exact ih

/-- Ordinary weighted and product Mertens bounds give the reciprocal
prime sum estimate. The threshold 2 avoids log 1 in the comparison. -/
theorem reciprocals (H : Sieve.PrimeEstimates) : Reciprocals := by
  obtain ⟨M,h,hp⟩ := H
  have hm := h.1
  have ht : 0 < log 2 := log_pos (by norm_num)
  have h₁ := Real.log_nonneg (show 1 ≤ M+1 by linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ 1+1/log 2 from le_add_of_nonneg_right (by positivity))
  refine ⟨log (M+1) + log (1+1/log 2), by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ X := by linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hX
  have hl' := ht.trans_le hl
  apply abs_le.mpr
  constructor
  · have hb := lower_primes h ⌊X⌋₊
    have he : Sieve.primes ((⌊X⌋₊:ℕ):ℝ) = Sieve.primes X := by simp [Sieve.primes]
    have he' : PrimeSum.A ⌊X⌋₊ = PrimeSum.A X := by rw [PrimeSum.A,he]; rfl
    rw [he',he] at hb
    have ha : log X ≤ PrimeSum.A X+M+1 := by linarith [(abs_le.mp (h.2 X hx)).1]
    linarith [Real.log_le_log hl' ha]
  · have hu : (∑ p ∈ Sieve.primes X, 1/(p:ℝ)) ≤ log ((1+M)*Harmonic.ℒ X) := by
      apply le_trans _ (hp X hx)
      apply sum_le_sum
      intro p hq
      have hp' := (PrimeSum.prime_bounds hq).1
      have hv : 1/(p:ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hv)]
    have hlog : log (1+log X) ≤ log (1+1/log 2) + log (log X) := by
      rw [← Real.log_mul (by positivity) hl'.ne']
      apply Real.log_le_log (by positivity)
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      linarith [(one_le_div ht).mpr hl]
    rw [add_comm 1 M, Harmonic.ℒ, Real.log_mul (by positivity) (by positivity)] at hu
    linarith

end QuadraticTwists.Typical
