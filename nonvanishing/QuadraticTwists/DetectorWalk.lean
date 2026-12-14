import QuadraticTwists.DetectorLength
import QuadraticTwists.ConditionalWindow

/-! # Propagation of uniform detector traces through both short sums (§16) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.ShortGaussian
open Sieve TraceError Transfer PrimeMoment Finset Filter Topology Real Gaussian Projection

theorem short_cost (D : Twist) (P : Finset ℕ) {k : ℝ} (hb : 1 ≤ B k) (hy : 4 ≤ Y k) :
    2 * (∑ p ∈ supportSet P k, |coeff D k p|) ≤ Y k ^ 2 := by
  have hcard : ((supportSet P k).card:ℝ) ≤ Y k + 1 := by
    have hsub : supportSet P k ⊆ range (⌊Y k⌋₊+1) := sdiff_subset.trans (filter_subset _ _)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by linarith)) le_rfl
  have hs : (∑ p ∈ supportSet P k, |coeff D k p|) ≤ ((supportSet P k).card:ℝ) := by
    have ht (p : ℕ) (_ : p ∈ supportSet P k) : |coeff D k p| ≤ 1 := by
      rw [coeff,abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr hb)).trans (FirstMoment.character _ _)
    simpa using sum_le_card_nsmul _ _ _ ht
  nlinarith

theorem small_power (d : ℕ) : ∀ᶠ k in atTop, Y k ^ d ≤ k ^ (1/1000:ℝ) := by
  have h := rate_zero.mul_const (d:ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1/1000),
    eventually_ge_atTop (1:ℝ)] with k hk hl
  rw [Y,← Real.rpow_mul_natCast (zero_le_one.trans hl)]
  exact rpow_le_rpow_of_exponent_le hl hk.le

variable (J : ℕ → Instance) (R : Pair) (P : Finset ℕ)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def SmallTrace (g : ∀ k, Fin (J k).F.d → ℝ) (z : ℕ → ℝ) :=
  ∀ᶠ k in atTop, ∀ s : ℕ, 0 < s → (s:ℝ) < (K (J k) ^ dl.a) ^ (1/100:ℝ) →
    |mean (J k).F (fun i => eigen (J k).F i s * g k i) -
      (if s = 1 then z k else 0)| ≤ K (J k) ^ (-(2:ℝ))

def powers (a b : ℕ) := monomial J (sets J P) (row J R.D₁) (row J R.D₂) a b

def TinyTrace (g : ∀ k, Fin (J k).F.d → ℝ) (z : ℕ → ℝ) :=
  ∀ᶠ k in atTop, ∀ s : ℕ, 0 < s → (s:ℝ) < K (J k) ^ (dl.pad:ℝ) →
    |mean (J k).F (fun i => eigen (J k).F i s * g k i) -
      (if s = 1 then z k else 0)| ≤ K (J k) ^ (-(2:ℝ))

theorem propagate_tiny (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (sets J P) (row J R.D₁) (row J R.D₂))
    {g : ∀ k, Fin (J k).F.d → ℝ} {z : ℕ → ℝ} {v : ℝ}
    (hg : TinyTrace J g z) (hz : Tendsto z atTop (𝓝 v))
    (a b s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (g k i * powers J R P a b k i))) atTop
        (𝓝 (if s = 1 then v * (wick a * wick b) else 0)) := by
  have ht : Tendsto (fun k => if s = 1 then z k else 0) atTop
      (𝓝 (if s = 1 then v else 0)) := by
    by_cases e : s = 1 <;> simp [e,hz]
  have hm := ht.mul (wick_limit h.toDiffuse h.self₁ h.self₂ h.cross a b)
  rw [ite_mul,zero_mul] at hm
  suffices he : Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (g k i * powers J R P a b k i)) -
      (if s = 1 then z k else 0) * mixed (sets J P k) (row J R.D₁ k) (row J R.D₂ k) a b 1)
      atTop (𝓝 0) by simpa only [sub_add_cancel,zero_add] using he.add hm
  apply squeeze_zero_norm' _ ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hw)
  have tiny : ∀ᶠ k in atTop, Y k ^ (a+b) ≤ k ^ (dl.pad/4:ℝ) := by
    have hrate := rate_zero.mul_const ((a+b:ℕ):ℝ)
    rw [zero_mul] at hrate
    filter_upwards [hrate.eventually_lt_const (by linarith [dl.pad_pos] : (0:ℝ) < dl.pad/4),
      eventually_ge_atTop (1:ℝ)] with k hk hl
    rw [Y,← Real.rpow_mul_natCast (zero_le_one.trans hl)]
    exact rpow_le_rpow_of_exponent_le hl hk.le
  filter_upwards [hw.eventually tiny,hg,h.outside s hs,hw.eventually (small_power (a+b)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 4)),
    hw.eventually (B_top.eventually (eventually_ge_atTop 1)),
    ((tendsto_rpow_atTop (show (0:ℝ)<dl.pad/4 by linarith [dl.pad_pos])).comp hw).eventually
      (eventually_ge_atTop (s:ℝ))] with k htiny hk hc hd hy hb hsmall
  let I := J k
  have hl := weight_gt I
  have hp := zero_lt_one.trans hl
  have hy' : 4 ≤ Y (K I) := hy
  have hu (p : ℕ) (h' : p ∈ sets J P k) : (p:ℝ) ≤ Y (K I) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp h').1).2
  have he := propagate_pair _ _ _ (h.prime k) hh I.F (fun i => eigen I.F i s * g k i)
    hc (show 1 ≤ Y (K I) by linarith) hu (short_cost R.D₁ P hb hy')
    (short_cost R.D₂ P hb hy') (show 0 ≤ K I ^ (-(2:ℝ)) by positivity)
    (if s = 1 then z k else 0) a b 1 one_pos (Nat.coprime_one_right _)
  have hbase (m : ℕ) (hn : 0 < m) (hcop : s.Coprime m) (hsize : (m:ℝ) ≤ (1:ℝ)*Y (K I)^(a+b)) :
      |mean I.F (fun i => eigen I.F i s * g k i * eigen I.F i m) -
        (if m = 1 then (if s = 1 then z k else 0) else 0)| ≤ K I ^ (-(2:ℝ)) := by
    rw [one_mul] at hsize
    have hsm : ((s*m:ℕ):ℝ) < K I ^ (dl.pad:ℝ) := by
      rw [Nat.cast_mul]
      refine (mul_le_mul hsmall (hsize.trans htiny) (Nat.cast_nonneg _) (by positivity :
        0 ≤ K I ^ (dl.pad/4:ℝ))).trans_lt ?_
      change K I ^ (dl.pad/4:ℝ) * K I ^ (dl.pad/4:ℝ) < _
      rw [← Real.rpow_add hp]
      exact rpow_lt_rpow_of_exponent_lt hl (by linarith [dl.pad_pos])
    have hh' := hk (s*m) (Nat.mul_pos hs.1 hn) hsm
    have e : (if s*m = 1 then z k else 0) = (if m = 1 then (if s = 1 then z k else 0) else 0) := by
      by_cases h1 : m = 1
      · simp [h1]
      have h2 : s*m ≠ 1 := fun eq => h1 (Nat.eq_one_of_dvd_one (eq ▸ Nat.dvd_mul_left m s))
      simp [h1,h2]
    rw [e] at hh'
    simpa only [I,eigen_coprime hh _ _ hs.1 hn hcop,mul_assoc,mul_comm,mul_left_comm] using hh'
  have he' := he (by simpa only [Nat.cast_one] using hbase)
  rw [Real.norm_eq_abs]
  have hbound : (Y (K I)^2)^(a+b) * K I ^ (-(2:ℝ)) ≤ K I ^ (-(1:ℝ)) := by
    rw [pow_right_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ Y (K I)^(a+b)) hd 2)
      (by positivity : 0 ≤ K I ^ (-(2:ℝ)))).trans ?_
    change (K I ^ (1/1000:ℝ))^2 * K I ^ (-(2:ℝ)) ≤ _
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hl.le (by norm_num)
  simpa only [I,moment,powers,monomial,eigen_one,one_mul,row,mul_assoc,mul_comm,mul_left_comm]
    using he'.trans hbound

theorem propagate_detector (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (sets J P) (row J R.D₁) (row J R.D₂))
    {g : ∀ k, Fin (J k).F.d → ℝ} {z : ℕ → ℝ} {v : ℝ}
    (hg : SmallTrace J g z) (hz : Tendsto z atTop (𝓝 v))
    (a b s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (g k i * powers J R P a b k i))) atTop
        (𝓝 (if s = 1 then v * (wick a * wick b) else 0)) := by
  apply propagate_tiny J R P hh hw h (z := z) _ hz a b s hs
  filter_upwards [hg] with k hk
  intro n hn hsmall
  apply hk n hn
  have hK := weight_gt (J k)
  rw [← Real.rpow_mul (zero_lt_one.trans hK).le]
  exact hsmall.trans (rpow_lt_rpow_of_exponent_lt hK (by norm_num; linarith only [dl.pos,dl.low]))

end QuadraticTwists.Arithmetic.Joint.ShortGaussian
