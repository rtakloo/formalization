import QuadraticTwists.MovingBand

/-! # Linear mollified moments along varying twists in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open LinearGaussian MeasureTheory

variable (J : ℕ → Instance) (P : Finset ℕ) {δ M a : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (ha : 0 < a)
    (ha' : a < (1-2*δ)/3) (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
include E hp hd hm hw hq ha ha' hsig

theorem moving_base (H : FirstMoment.External) (hh : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex P s) (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ k in atTop, ∀ n, Reach (shortSet J P a k) (Y (K (J k))) d 0 n →
      |mean (J k).F (fun t => (eigen (J k).F t s * (box (J k) P a).value t) *
        eigen (J k).F t n) - (if n = 1 then (if s = 1 then 1 else 0) else 0)| ≤
        L * rate (K (J k)) / √(n:ℝ) := by
  obtain ⟨C,hC,hb⟩ := moving_control J P E hp hd hm hw hq ha d
  obtain ⟨C₁,K₀,hM,ht⟩ := moving_uniform H hh P hp hs hm ha
    (by linarith : δ+3*a < 1) (by norm_num : (0:ℝ)<2)
  refine ⟨C₁+C,by positivity,?_⟩
  filter_upwards [hb,short_lengths J hw ha d,hw.eventually (eventually_ge_atTop K₀),hsig,hq]
    with k hk hl hK hsign hcond
  obtain ⟨e,he,hh',hc,hu⟩ := hk
  let I := J k
  let T := shortSet J P a k
  let A := box I P a
  have hsub : T ⊆ A.support := filter_subset _ _
  have hpp (p : ℕ) (h : p ∈ T) : (p:ℝ) ≤ Y (K I) := (mem_filter.mp h).2
  have hki := weight_gt I
  have hkp := zero_lt_one.trans hki
  have hr : 0 < rate (K I) := exp_pos _
  have hrate : 1 ≤ K I * rate (K I) := by
    have hlog : 1 ≤ log (Y (K I)) := hl.2.2.2
    rw [Y,log_rpow hkp] at hlog
    exact hlog.trans ((mul_le_mul_of_nonneg_left
      ((log_le_sub_one_of_pos hkp).trans (sub_le_self _ zero_le_one)) hr.le).trans_eq (mul_comm _ _))
  intro n hn
  have hcop : s.Coprime n := by
    by_contra hne
    obtain ⟨p,hpr,hdiv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd s n ≠ 1 from hne)
    obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hdiv
    exact (mem_sdiff.mp (hsub (hn.smooth p hpr h₂))).2 (mem_union_left _ (hs.2 p hpr h₁))
  have hn' : (n:ℝ) ≤ K I ^ a := by
    have hv := hn.size
    rw [pow_zero,mul_one] at hv
    exact hv.trans hl.2.2.1
  have hnn := hn.pos
  have hlen : (n:ℝ) ≤ (K I ^ a)^2 :=
    hn'.trans (le_self_pow₀ (one_le_rpow hki.le ha.le) (by decide))
  have hmain := principal_bound A hp hs hh' hc he hl.1 hsub hpp hl.2.2.1 hn
  simp only [mul_assoc (eigen (J k).F _ s)]
  refine (abs_sub_le _ (principal A s n) _).trans ?_
  rw [add_mul,add_div]
  refine add_le_add ((ht I hK hsign hcond n hnn hlen hcop).trans ?_)
    (hmain.trans (div_le_div_of_nonneg_right hu (sqrt_nonneg _)))
  have hnK := (sqrt_le_iff.mpr ⟨by positivity,hlen⟩).trans
    (rpow_le_self_of_one_le hki.le (show a ≤ 1 by linarith))
  change C₁*K I^(-(2:ℝ)) ≤ C₁*rate (K I)/√(n:ℝ)
  rw [rpow_neg hkp.le,rpow_two,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hi : √(n:ℝ) ≤ K I * (K I * rate (K I)) :=
    hnK.trans (le_mul_of_one_le_right hkp.le hrate)
  exact (mul_le_mul_of_nonneg_left hi hM.le).trans_eq (by ring)


theorem linear_basis (H : FirstMoment.External) (hh : SecondStart.Hecke)
    {y : ℕ → ℕ → ℝ} (hy' : ∀ k p, |y k p| = |movingRow J k p|)
    (hr : WickRows J P (shortSet J P a) (movingRow J) y)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t * monomial J (shortSet J P a) (movingRow J) y i j k t))) atTop
        (𝓝 (if s = 1 then wick i * wick j else 0)) := by
  have hlim := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  obtain ⟨L,hL,hbase⟩ := moving_base J P E hp hd hm hw hq ha ha' hsig H hh hs (i+j)
  let z : ℝ := if s = 1 then 1 else 0
  have hmain := hlim.const_mul z
  have hval : z * (wick i * wick j) = if s = 1 then wick i * wick j else 0 := by
    unfold z; split <;> simp
  rw [← hval]
  refine hmain.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_decay J P hw E hp (i+j) L)
  filter_upwards [hbase,hw.eventually (B_top.eventually (eventually_ge_atTop 1)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k hk hb hy
  let S := shortSet J P a k
  have hsub : S ⊆ sets J P k := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hp',ho⟩ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨Typical.ProductRule.prime_mem (mem_filter.mp hp').2 h₂,
      fun hh => ho (mem_union_left _ hh)⟩
  have hs' (p : ℕ) (h : p ∈ S) : (p:ℝ) ≤ Y (K (J k)) := (mem_filter.mp h).2
  have hrow (p : ℕ) (_ : p ∈ S) : |movingRow J k p| ≤ 1/√(p:ℝ) :=
    (scale_bound _ _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have he := expansion (hr.prime k) hy hs' hh hrow (b := y k) (by simpa only [hy'] using hrow)
    (mul_nonneg hL.le (exp_pos _).le) (J k).F
    (fun t => eigen (J k).F t s * (box (J k) P a).value t) z i j hk
  rw [Real.dist_eq,abs_sub_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by positivity : 0 ≤ (∑ p ∈ S, 1/(p:ℝ)) + ((i+j:ℕ):ℝ))
    (add_le_add (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) le_rfl)
    (i+j)) (mul_nonneg hL.le (exp_pos _).le))
  simpa only [monomial,mul_assoc] using he

end QuadraticTwists.Arithmetic.Joint.LogTilt
