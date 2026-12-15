import QuadraticTwists.DetectorGaussian
import QuadraticTwists.VaryRows

/-! Small-index trace propagation on the trimmed set, adapting DetectorWalk. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
variable (J : ℕ → Instance) (R : ℕ → Pair) (P : Finset ℕ)

def z (L : ℕ → Twist) (k : ℕ) (i : Fin (J k).F.d) :=
  poly (trim (R k) P) (ShortGaussian.coeff (L k) (K (J k))) (J k).F i

variable (heq : ∀ k, K (first (R k)) = K (J k))
include heq

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def powers (a b : ℕ) := monomial J (fun k => trim (R k) P) (fun k => ShortGaussian.coeff (R k).D₁ (K (J k))) (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))) a b

theorem propagate_tiny (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (fun k => trim (R k) P) (fun k => ShortGaussian.coeff (R k).D₁ (K (J k))) (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))))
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
      (if s = 1 then z k else 0) * mixed (trim (R k) P) (ShortGaussian.coeff (R k).D₁ (K (J k))) (ShortGaussian.coeff (R k).D₂ (K (J k))) a b 1)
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
  have hu (p : ℕ) (h' : p ∈ trim (R k) P) : (p:ℝ) ≤ Y (K I) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp (mem_sdiff.mp h').1).1).2.trans_eq (congrArg Y (heq k))
  have cost (D : Twist) :
      2 * (∑ p ∈ trim (R k) P, |ShortGaussian.coeff D (K I) p|) ≤ Y (K I)^2 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (show trim (R k) P ⊆ supportSet P (K I) from by
        exact sdiff_subset.trans (by rw [heq k]))
      (fun _ _ _ => abs_nonneg _)) (by norm_num)).trans (short_cost D P hb hy')
  have he := propagate_pair _ _ _ (h.prime k) hh I.F (fun i => eigen I.F i s * g k i)
    hc (show 1 ≤ Y (K I) by linarith) hu (cost (R k).D₁)
    (cost (R k).D₂) (show 0 ≤ K I ^ (-(2:ℝ)) by positivity)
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
  simpa only [I,moment,powers,monomial,eigen_one,one_mul,mul_assoc,mul_comm,mul_left_comm]
    using he'.trans hbound

theorem propagate_detector (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : PrimeMoment.WickRows J P (fun k => trim (R k) P) (fun k => ShortGaussian.coeff (R k).D₁ (K (J k))) (fun k => ShortGaussian.coeff (R k).D₂ (K (J k))))
    {g : ∀ k, Fin (J k).F.d → ℝ} {z : ℕ → ℝ} {v : ℝ}
    (hg : SmallTrace J g z) (hz : Tendsto z atTop (𝓝 v))
    (a b s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (g k i * powers J R P a b k i))) atTop
        (𝓝 (if s = 1 then v * (wick a * wick b) else 0)) := by
  apply propagate_tiny J R P heq hh hw h (z := z) _ hz a b s hs
  filter_upwards [hg] with k hk
  intro n hn hsmall
  apply hk n hn
  have hK := weight_gt (J k)
  rw [← Real.rpow_mul (zero_lt_one.trans hK).le]
  exact hsmall.trans (rpow_lt_rpow_of_exponent_lt hK (by norm_num; linarith only [dl.pos,dl.low]))


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
