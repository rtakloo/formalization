import QuadraticTwists.Projected
import QuadraticTwists.BothMeasures

/-! # The first projected mean in (14.1)

The lower cutoff on logarithmic time removes the Petersson diagonal
against any fixed test index. The upper cutoff on the sum of times
keeps the product of two primes within the short trace range.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Filter Topology Real Finset Sieve Projection TraceError
open scoped Classical

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- Apply the two parts of the detector to an arbitrary sequence. -/
def detectorSum (J : Instance) (f : ℕ → ℝ) :=
  let X := K J ^ dl.a
  (∑ p ∈ primes (X^2), (if 1/100 ≤ time X p ∧ time X p ≤ 3/2
    then alpha J.D p * b₁ (time X p) else 0) * f p) +
  ∑ p ∈ primes (X^2), ∑ r ∈ primes (X^2),
    (if Region (time X p) (time X r)
      then alpha J.D (p*r) * b₂ (time X p) (time X r) else 0) * f (p*r)

theorem U_eq_sum (J : Instance) (i : Fin J.F.d) :
    U J i = detectorSum J (eigen J.F i) := by
  simp only [U,primesPart,semi,detectorSum,ite_mul,zero_mul]

theorem detector_interchange (J : Instance) (G : Fin J.F.d → ℝ) :
    mean J.F (fun i => G i * U J i) =
      detectorSum J (fun n => mean J.F (fun i => G i * eigen J.F i n)) := by
  simp only [U_eq_sum,detectorSum,mean,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

theorem region_b₂_bound {t u : ℝ} (h : Region t u) : |b₂ t u| ≤ 1 := by
  rcases h with ⟨ht,hu,hv⟩|⟨ht,hu,hv,hw⟩|⟨ht,hu,hv,hw⟩
  · rw [b₂_overlap (by linarith) hv (by linarith),abs_le]
    constructor <;> linarith
  · rw [b₂_separated (by linarith) (by linarith) hv.le,abs_le]
    constructor <;> linarith
  · rw [b₂_overlap (by linarith) hw (by linarith),abs_le]
    constructor <;> linarith

theorem time_range {X : ℝ} (hX : 1 < X) {n : ℕ} (hn : 0 < n)
    (hl : 1/100 ≤ time X n) (hu : time X n ≤ 2) :
    X ^ (1/100:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X^2 := by
  have hx := zero_lt_one.trans hX
  have hlog := log_pos hX
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold time at hl hu
  rw [le_div_iff₀ hlog] at hl
  rw [div_le_iff₀ hlog] at hu
  rw [← log_le_log_iff (by positivity) hn',← log_le_log_iff hn' (by positivity),
    log_rpow hx,log_pow]
  exact ⟨hl,by simpa using hu⟩

theorem semi_range {X : ℝ} (hX : 1 < X) {p r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (h : Region (time X p) (time X r)) :
    X ^ (1/100:ℝ) ≤ ((p*r:ℕ):ℝ) ∧ ((p*r:ℕ):ℝ) ≤ X^2 := by
  have he : time X (p*r) = time X p + time X r := by
    rw [time,time,time,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]
  obtain ⟨hl,ht,_,hu⟩ := support h
  exact time_range hX (Nat.mul_pos hp hr) (by rw [he]; linarith) (he.trans_le hu)

private theorem cap (S : Finset ℕ) (f : ℕ → ℝ) {E : ℝ} (hf : ∀ n ∈ S, |f n| ≤ E) :
    |∑ n ∈ S, f n| ≤ (S.card:ℝ) * E := by
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun n => |f n|) E hf)

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- A bound for a sequence on the actual support suffices. -/
theorem detector_bound (J : Instance) (f : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hf : ∀ n : ℕ, 0 < n → (K J ^ dl.a) ^ (1/100:ℝ) ≤ (n:ℝ) →
      (n:ℝ) ≤ (K J ^ dl.a)^2 → |f n| ≤ E) :
    |detectorSum J f| ≤ 6 * K J ^ 2 * E := by
  let X := K J ^ dl.a
  let P := primes (X^2)
  have hk := weight_gt J
  have hX : 1 < X := one_lt_rpow hk (by linarith only [dl.pos,dl.lt])
  have hx : X^2 ≤ K J := by
    unfold X
    rw [← Real.rpow_mul_natCast (zero_lt_one.trans hk).le]
    exact Real.rpow_le_self_of_one_le hk.le (by norm_num; linarith only [dl.pos,dl.lt])
  have hc : (P.card:ℝ) ≤ 2 * K J := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (sq_nonneg X)]
  have ha : (P.card:ℝ) * E + P.card * (P.card * E) ≤ 6 * K J ^ 2 * E := by
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ hE
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    nlinarith
  unfold detectorSum
  apply (abs_add_le _ _).trans
  refine (add_le_add ?_ ?_).trans ha
  · refine cap P _ fun p hp => ?_
    have hp' := (mem_filter.mp hp).2.pos
    split
    · rename_i h
      have h₁ : |b₁ (time X p)| ≤ 1 := by
        rw [b₁,abs_of_nonneg (le_min (by linarith [h.1]) zero_le_one)]
        exact min_le_right _ _
      have hh := time_range hX hp' h.1 (by linarith [h.2])
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
        (FirstMoment.character _ _) (abs_nonneg _) h₁)).trans (hf p hp' hh.1 hh.2)
    · simpa using hE
  · refine cap P _ fun p hp => cap P _ fun r hr => ?_
    have hp' := (mem_filter.mp hp).2.pos
    have hr' := (mem_filter.mp hr).2.pos
    split
    · rename_i h
      have hh := semi_range hX hp' hr' h
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
        (FirstMoment.character _ _) (abs_nonneg _) (region_b₂_bound h))).trans
          (hf _ (Nat.mul_pos hp' hr') hh.1 hh.2)
    · simpa using hE

/-- The bound is uniform even for varying positive test indices below
the first possible prime. No Hecke relation or twist sign enters. -/
theorem detector_mean_uniform (H : Petersson.Inputs) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ s : ℕ, 0 < s →
      (s:ℝ) < (K J ^ dl.a) ^ (1/100:ℝ) →
        |mean J.F (fun i => eigen J.F i s * U J i)| ≤ C * K J ^ (-(3:ℝ)) := by
  obtain ⟨C,K₀,hC,ht⟩ := Petersson.estimates 2 1 (by norm_num) (by norm_num) H
  have hc := zero_lt_one.trans_le hC
  refine ⟨6*C,K₀,by positivity,?_⟩
  intro J hj s hs hsmall
  have hK := weight_gt J
  have hk := zero_lt_one.trans hK
  rw [detector_interchange]
  have hh (n : ℕ) (hn : 0 < n) (hl : (K J ^ dl.a) ^ (1/100:ℝ) ≤ (n:ℝ))
      (hu : (n:ℝ) ≤ (K J ^ dl.a)^2) :
      |trace J s n| ≤ C * K J ^ (-(1:ℝ)-4) := by
    have hne : n ≠ s := by
      intro he
      exact (hsmall.trans_le hl).ne (by rw [he])
    have hp : (s:ℝ)*n ≤ K J ^ ((2:ℝ)-2/2) := by
      apply (mul_le_mul hsmall.le hu (Nat.cast_nonneg _) (by positivity)).trans
      rw [← Real.rpow_mul hk.le,← Real.rpow_mul_natCast hk.le,← Real.rpow_add hk]
      exact Real.rpow_le_rpow_of_exponent_le hK.le (by norm_num; linarith only [dl.pos,dl.lt])
    have hg := (ht J hj).2 s n (by exact_mod_cast hs) hn hp
    rwa [off,if_neg hne,sub_zero] at hg
  refine (detector_bound J (trace J s) (by positivity) hh).trans_eq ?_
  rw [show -(3:ℝ) = (↑(2:ℕ):ℝ) + (-1-4) by norm_num,Real.rpow_add hk,Real.rpow_natCast]
  ring

theorem detector_mean (J : ℕ → Instance) (H : Petersson.Inputs)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (s : ℕ) (hs : 0 < s) :
    Tendsto (fun k => mean (J k).F fun i => eigen (J k).F i s * U (J k) i)
      atTop (𝓝 0) := by
  obtain ⟨C,K₀,_,hh⟩ := detector_mean_uniform H
  have hX := (tendsto_rpow_atTop (show 0 < dl.a by linarith only [dl.pos,dl.lt])).comp hw
  have hx := (tendsto_rpow_atTop (show (0:ℝ) < 1/100 by norm_num)).comp hX
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 3 by norm_num)).comp hw).const_mul C
  rw [mul_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hx.eventually (eventually_gt_atTop (s:ℝ))] with k hk hk'
  exact hh (J k) hk s hs hk'

end QuadraticTwists.Arithmetic.Joint
