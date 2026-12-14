import QuadraticTwists.LinearGaussian

/-! # Short Gaussian moments with a single sharp mollifier, §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian Transfer Gaussian
open scoped Classical

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem short_lengths (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (ha : 0 < a) (d : ℕ) :
    ∀ᶠ k in atTop, 1 ≤ Y (K (J k)) ∧ Y (K (J k)) ≤ K (J k)^a ∧
      (Y (K (J k)))^d ≤ K (J k)^a ∧ 1 ≤ log (Y (K (J k))) := by
  have ht := (rate_zero.comp hw).mul_const (d:ℝ)
  rw [zero_mul] at ht
  filter_upwards [hw.eventually (Y_top.eventually (eventually_ge_atTop 1)),
    hw.eventually (rate_zero.eventually_lt_const ha),ht.eventually_lt_const ha,
    hw.eventually ((tendsto_log_atTop.comp Y_top).eventually (eventually_ge_atTop 1))]
    with k h₁ h₂ h₃ h₄
  refine ⟨h₁,rpow_le_rpow_of_exponent_le (weight_gt _).le h₂.le,?_,h₄⟩
  rw [Y,← rpow_mul_natCast (zero_lt_one.trans (weight_gt _)).le]
  exact rpow_le_rpow_of_exponent_le (weight_gt _).le h₃.le

theorem error_decay (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p) (d : ℕ) (C : ℝ) :
    Tendsto (fun k => ((∑ p ∈ sets J P k, 1/(p:ℝ)) + (d:ℝ))^d *
      (C * rate (K (J k)))) atTop (𝓝 0) := by
  let t := fun k => B (K (J k)) ^ (1/4:ℝ)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (B_top.comp hw)
  have hh := (boundary_decay ht d (b := 1) zero_lt_one).const_mul ((2+(d:ℝ))^d * |C|)
  rw [mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [hw.eventually ((reciprocal_limit E P hp).eventually_lt_const
    (by norm_num : (1:ℝ)<2)),hw.eventually (B_top.eventually (eventually_gt_atTop 0))]
    with k hk hb
  have he : (t k)^4 = B (K (J k)) := by
    unfold t
    rw [← rpow_mul_natCast hb.le]
    norm_num
  have hu : (∑ p ∈ sets J P k, 1/(p:ℝ)) + (d:ℝ) ≤ (2+d:ℝ)*(1+(t k)^4) := by
    unfold ShortGaussian.sets
    rw [he]
    nlinarith [(div_lt_iff₀ hb).mp hk, Nat.cast_nonneg (α := ℝ) d]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤
    ((∑ p ∈ sets J P k, 1/(p:ℝ)) + (d:ℝ))^d),abs_mul,abs_of_pos (show 0 < rate (K (J k)) from exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu d)
    (mul_nonneg (abs_nonneg C) (exp_pos _).le)).trans_eq
  rw [mul_pow,neg_one_mul]
  unfold t
  ring

theorem normalizer_control (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      let A := box (J k) P a
      ∃ e : ℝ, 0 ≤ e ∧ PrimeSum.Harmonic A e ∧ 0 ≤ A.c ∧
        2^d * (A.c*log (Y (K (J k)))+2*e) / A.normalizer ≤ C * rate (K (J k)) := by
  obtain ⟨M,hm,hprod⟩ := E
  let e := Harmonic.K (HarmonicBox.budget M) *
    (1+log (log (3*(∏ q ∈ P, (q:ℝ)))))^2
  let c := ∏ p ∈ P, (1-1/(p:ℝ))
  have hc : 0 < c := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hl : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hl
  have he (k : ℕ) : PrimeSum.Harmonic (box (J k) P a) e := by
    have hv := (HarmonicBox.estimate_exact (box (J k) P a) hp hm hprod).1
    have hv' : HarmonicBox.Q (box (J k) P a) = ∏ q ∈ P, (q:ℝ) := by
      unfold HarmonicBox.Q
      change (∏ q ∈ forbidden (J k) P, (q:ℝ)) = _
      rw [hP]
    rw [hv'] at hv
    exact hv
  have he' : 0 ≤ e := (abs_nonneg _).trans (he 0 _ (valid _ _ ha) le_rfl)
  refine ⟨2^d * (c+2*e) / (c*a/2),by positivity,?_⟩
  filter_upwards [short_lengths J hw ha d, (tendsto_log_atTop.comp hw).eventually
    (eventually_ge_atTop (2*e/(c*a)))] with k hl hk
  let A := box (J k) P a
  have hv : A.c = c := by simp only [A,Box.c,box,factor,hP,c]
  have hz := A.normalizer_pos (valid _ _ ha)
  have hh : |A.normalizer-A.c*log A.X| ≤ e := he k _ (valid _ _ ha) le_rfl
  have hlog : log A.X = a * log (K (J k)) := log_rpow (zero_lt_one.trans (weight_gt _)) _
  rw [hv,hlog] at hh
  have hm' : c*a/2 * log (K (J k)) ≤ A.normalizer := by
    have hk' : 2*e/(c*a) ≤ log (K (J k)) := hk
    linarith [(abs_le.mp hh).1,(div_le_iff₀ (by positivity : 0 < c*a)).mp hk']
  refine ⟨e,he',he k,hv.ge.trans' hc.le,?_⟩
  change 2^d*(A.c * log (Y (K (J k))) + 2*e)/A.normalizer ≤ _
  rw [hv,div_le_iff₀ hz]
  have hr : 0 < rate (K (J k)) := exp_pos _
  apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity))
  have hy := hl.2.2.2
  apply (mul_le_mul_of_nonneg_left (show c*log (Y (K (J k)))+2*e ≤
    (c+2*e)*log (Y (K (J k))) by nlinarith) (by positivity : (0:ℝ) ≤ 2^d)).trans_eq
  rw [Y,log_rpow (zero_lt_one.trans (weight_gt _))]
  field_simp; ring


theorem base_approx (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (ha' : a < 1/3)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (H : FirstMoment.External) (hh : SecondStart.Hecke)
    {s : ℕ} (hs : LocalIndex P s) (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ k in atTop, ∀ n, Reach (sets J P k) (Y (K (J k))) d 0 n →
      |mean (J k).F (fun t => (eigen (J k).F t s * (box (J k) P a).value t) *
        eigen (J k).F t n) - (if n = 1 then (if s = 1 then 1 else 0) else 0)| ≤
        L * rate (K (J k)) / √(n:ℝ) := by
  obtain ⟨C,hC,hb⟩ := normalizer_control J P E hp hP hw ha d
  have hq : (0:ℝ) < (J 0).D.q := by exact_mod_cast (J 0).D.positive
  obtain ⟨M,K₀,hM,ht⟩ := moving_uniform H hh P hp hs hq ha
    (by linarith : (0:ℝ)+3*a < 1) (by norm_num : (0:ℝ)<2)
  refine ⟨M+C,by positivity,?_⟩
  filter_upwards [hb,short_lengths J hw ha d,hw.eventually (eventually_ge_atTop K₀)]
    with k hk hl hK
  obtain ⟨e,he,hh',hc,hu⟩ := hk
  let I := J k
  let T := ShortGaussian.sets J P k
  let A := box I P a
  have hsub : T ⊆ A.support := by
    change primes (Y (K (J k))) \ P ⊆ primes (K (J k)^a) \ forbidden (J k) P
    rw [hP]
    exact sdiff_subset_sdiff (Typical.primes_subset hl.2.1) (Subset.refl _)
  have hpp (p : ℕ) (h : p ∈ T) : (p:ℝ) ≤ Y (K I) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2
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
    exact (mem_sdiff.mp (hn.smooth p hpr h₂)).2 (hs.2 p hpr h₁)
  have hn' : (n:ℝ) ≤ K I ^ a := by
    have hv := hn.size
    rw [pow_zero,mul_one] at hv
    exact hv.trans hl.2.2.1
  have hnn := hn.pos
  have hlen : (n:ℝ) ≤ (K I ^ a)^2 :=
    hn'.trans (le_self_pow₀ (one_le_rpow hki.le ha.le) (by decide))
  have hq' : (I.D.q:ℝ) ≤ (J 0).D.q * K I^(0:ℝ) := by
    unfold I; rw [hd k,rpow_zero,mul_one]
  have hmain := principal_bound A hp hs hh' hc he hl.1 hsub hpp hl.2.2.1 hn
  simp only [mul_assoc (eigen (J k).F _ s)]
  refine (abs_sub_le _ (principal A s n) _).trans ?_
  rw [add_mul,add_div]
  refine add_le_add ((ht I hK (hsig k) hq' n hnn hlen hcop).trans ?_)
    (hmain.trans (div_le_div_of_nonneg_right hu (sqrt_nonneg _)))
  have hnK := (sqrt_le_iff.mpr ⟨by positivity,hlen⟩).trans
    (rpow_le_self_of_one_le hki.le (show a ≤ 1 by linarith))
  change M*K I^(-(2:ℝ)) ≤ M*rate (K I)/√(n:ℝ)
  rw [rpow_neg hkp.le,rpow_two,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hi : √(n:ℝ) ≤ K I * (K I * rate (K I)) :=
    hnK.trans (le_mul_of_one_le_right hkp.le hrate)
  exact (mul_le_mul_of_nonneg_left hi hM.le).trans_eq (by ring)


variable (R : Pair)
    (E : PrimeEstimates) (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (ha : 0 < a) (ha' : a < 1/3)
    (hd : ∀ k, (J k).D = (J 0).D) (hsig : ∀ k, sign (J k).F (J k).D = 1)
    (h₁ : R.D₁.q.primeFactors ⊆ P) (h₂ : R.D₂.q.primeFactors ⊆ P)

include E d hp hP hw ha ha' hd hsig h₁ h₂

/-- The local Hecke basis version needs only the first-moment trace. -/
theorem linear_test (H : FirstMoment.External) (hh : SecondStart.Hecke)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)))) atTop
        (𝓝 (if s = 1 then wick i * wick j else 0)) := by
  have hr := rows J R P E d hw hp h₁ h₂
  have hlim := wick_limit hr.toDiffuse hr.self₁ hr.self₂ hr.cross i j
  obtain ⟨L,hL,hbase⟩ := base_approx J P E hp hP hw ha ha' hd hsig H hh hs (i+j)
  let z : ℝ := if s = 1 then 1 else 0
  have hmain := hlim.const_mul z
  have hval : z * (wick i * wick j) = if s = 1 then wick i * wick j else 0 := by
    unfold z; split <;> simp
  rw [← hval]
  refine hmain.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (error_decay J P hw E hp (i+j) L)
  filter_upwards [hbase,hw.eventually (B_top.eventually (eventually_ge_atTop 1)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))] with k hk hb hy
  have hs' (p : ℕ) (h : p ∈ sets J P k) : (p:ℝ) ≤ Y (K (J k)) :=
    (PrimeSum.prime_bounds (mem_sdiff.mp h).1).2
  have hrow (D : Twist) (p : ℕ) (_ : p ∈ sets J P k) :
      |ShortGaussian.row J D k p| ≤ 1/√(p:ℝ) :=
    (scale_bound D _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have he := expansion (hr.prime k) hy hs' hh (hrow R.D₁) (hrow R.D₂)
    (mul_nonneg hL.le (exp_pos _).le) (J k).F
    (fun t => eigen (J k).F t s * (box (J k) P a).value t) z i j hk
  rw [Real.dist_eq,abs_sub_comm]
  simpa only [ShortGaussian.Z,mul_assoc] using he

variable (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hg : Continuous G)

open MeasureTheory
include H F hω D hg

theorem linear_moments (i j : ℕ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t * (Z J P R.D₁ k t ^ i * Z J P R.D₂ k t ^ j)))) atTop
        (𝓝 ((wick i * wick j) * (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have hv := (continuous_moments J P hp D hω E H F ha ha' hw
    (Eventually.of_forall hsig) (fixed_subpower J hw hd) (fun _ => 1) continuous_const).2
  simp only [one_mul] at hv
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hm := local_wick H.first.petersson H.hecke hw (rows J R P E d hw hp h₁ h₂)
    (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,monomial,pow_mul,← mul_pow] at hm
  have hb := product_bounded J (fun k => (box (J k) P a).value)
    (monomial J (sets J P) (ShortGaussian.row J R.D₁) (ShortGaussian.row J R.D₂) i j)
    hω (square_bounded J _ hv) (square_bounded J _ hm)
  exact test_continuous J H.first.petersson hw hω H.hecke D P hp _ _ hb
    (linear_test J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H.first H.hecke i j) G hg

theorem linear_polynomial (U : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      ((box (J k) P a).value t * ∑ r ∈ U, c r * (Z J P R.D₁ k t ^ r.1 * Z J P R.D₂ k t ^ r.2)))) atTop
        (𝓝 ((∑ r ∈ U, c r * (wick r.1 * wick r.2)) *
          (∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)))) := by
  have ht := tendsto_finset_sum U (fun r _ =>
    (linear_moments J P R E d hp hP hw ha ha' hd hsig h₁ h₂ H F hω D G hg r.1 r.2).const_mul (c r))
  rw [sum_mul]
  simp only [mul_assoc] at ht ⊢
  apply ht.congr
  intro k
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end QuadraticTwists.Arithmetic.Joint.LinearGaussian

