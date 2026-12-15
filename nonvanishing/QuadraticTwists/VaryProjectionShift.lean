import QuadraticTwists.DetectorShift
import QuadraticTwists.MovingBand
import QuadraticTwists.VaryRows

/-! Shifted local trace after excluding the moving conductor primes. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
open LinearGaussian DetectorIndex
variable (J : ℕ → Instance) (P : Finset ℕ) (T : ℕ → Finset ℕ)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem mixed_base (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hT : ∀ k, T k ⊆ sets J P k) (hP : ∀ k, Disjoint (T k) (J k).D.q.primeFactors)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (H : FirstMoment.External) (hh : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex P s) (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ k in atTop, ∀ D : Twist, ∀ n,
      Reach (T k) (Y (K (J k))) d 0 n → n ≠ 1 →
      |mean (J k).F (fun t => (eigen (J k).F t s * (V (J k) P t * UAt (J k) D t)) *
        eigen (J k).F t n)| ≤ L * rate (K (J k)) / √(n:ℝ) := by
  let b : ℝ := dl.a+dl.pad
  have ha : 0 < dl.a := by linarith only [dl.pos,dl.lt,dl.low]
  obtain ⟨δ,hδ,hhδ,hq⟩ := subpower_range J
    (show b < 1/3 by unfold b; linarith [dl.high,dl.lt]) hd
  obtain ⟨C,hC,hb⟩ := LogTilt.moving_control J P E hp hδ one_pos hw hq ha (d+2)
  obtain ⟨M,K₀,hM,ht⟩ := moving_large H hh P hp hs one_pos (show 0 < b from add_pos ha dl.pad_pos)
    ha (by unfold b; linarith [dl.pad_pos]) (show δ+3*b < 1 by linear_combination 3 * hhδ + hδ) (by norm_num : (0:ℝ)<2)
  have hX := (tendsto_rpow_atTop ha).comp hw
  have hmin := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp hX
  have hf : ∀ᶠ k in atTop, ∀ p ∈ P, (p:ℝ) < (K (J k)^dl.a)^(1/100:ℝ) :=
    (eventually_all_finset P).mpr fun p _ => hmin.eventually (eventually_gt_atTop (p:ℝ))
  refine ⟨90300*(M+C),by positivity,?_⟩
  filter_upwards [hq,hb,short_lengths J hw (by exact dl.pad_pos : (0:ℝ)<dl.pad) d,
    hw.eventually (eventually_ge_atTop K₀),hf,hX.eventually (active_mass E),
    hmin.eventually (eventually_gt_atTop (s:ℝ))] with k hq' hk hl hK hsmall hm hss
  obtain ⟨e,he,hh',hc,hu⟩ := hk
  let I := J k
  let A := box I P dl.a
  have hki := weight_gt I
  have hkp := zero_lt_one.trans hki
  have hy : Y (K I) ≤ K I ^ dl.a :=
    hl.2.1.trans (rpow_le_rpow_of_exponent_le hki.le (by linarith only [dl.pos,dl.lt,dl.low]))
  have hsub : T k ⊆ A.support := by
    intro p h
    obtain ⟨hpr,hnot⟩ := mem_sdiff.mp (hT k h)
    refine mem_sdiff.mpr ⟨Typical.primes_subset hy hpr,?_⟩
    rw [forbidden_eq]
    exact fun hv => (mem_union.mp hv).elim hnot (disjoint_left.mp (hP k) h)
  have hpp (p : ℕ) (h : p ∈ T k) : (p:ℝ) ≤ Y (K I) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp (hT k h)).1).2
  have hr : 0 < rate (K I) := exp_pos _
  have hrate : 1 ≤ K I * rate (K I) := by
    have hlog : 1 ≤ log (Y (K I)) := hl.2.2.2
    rw [Y,log_rpow hkp] at hlog
    exact hlog.trans ((mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hkp).trans (sub_le_self _ zero_le_one)) hr.le).trans_eq (mul_comm _ _))
  intro D n hn hne
  have hn' : (n:ℝ) ≤ K I ^ (dl.pad:ℝ) := by
    have hv := hn.size
    rw [pow_zero,mul_one] at hv
    exact hv.trans hl.2.2.1
  have hnX : (n:ℝ) < (K I^dl.a)^(1/100:ℝ) := by
    rw [← rpow_mul hkp.le]
    exact hn'.trans_lt (rpow_lt_rpow_of_exponent_lt hki (by norm_num; linarith only [dl.pos,dl.lt,dl.low]))
  have hcop : s.Coprime n := by
    apply Classical.byContradiction; intro hne'
    obtain ⟨p,hpr,hdiv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd s n ≠ 1 from hne')
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hdiv
    exact (mem_sdiff.mp (hT k (hn.smooth p hpr h₂))).2 (hs.2 p hpr h₁)
  rw [mul_assoc (90300:ℝ)]
  apply sum_shift I P D hh s n hn.pos hnX hm (mul_nonneg (add_nonneg hM.le hC.le) hr.le)
  intro a ha'
  have hx := one_lt_rpow hki ha
  obtain ⟨hidx,hsize⟩ := range_bound hx ha'
  have hlen : ((n*idx a:ℕ):ℝ) ≤ (K I ^ b)^2 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul hn' hsize (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast hkp.le,← rpow_mul_natCast hkp.le,← rpow_add hkp]
    exact rpow_le_rpow_of_exponent_le hki.le (by unfold b; norm_num; linarith only [dl.pos,dl.lt,dl.pad_pos,dl.high])
  have h₀ := Nat.mul_pos hn.pos hidx
  have h₁ := ht I hK (hsig k) hq' _ h₀ hlen
    (hcop.mul_right (DetectorIndex.coprime hx hs.1 hss ha'))
  have h₂ := shifted_coefficient I P hp hs hh' hc he hl.1 hy hsub hpp hn hne ha' hsmall
  rw [add_mul,add_div]
  have htri (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  refine (htri _ (coefficient I P s (n*idx a))).trans ?_
  exact add_le_add (h₁.trans (trace_cost hki (by unfold b; linarith only [dl.pos,dl.lt,dl.pad_pos,dl.high]) hM hrate h₀ hlen))
    (h₂.trans (div_le_div_of_nonneg_right hu (sqrt_nonneg _)))


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
