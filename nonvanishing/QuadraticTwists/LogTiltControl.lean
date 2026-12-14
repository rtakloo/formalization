import QuadraticTwists.LogTiltMoment

/-! # Normalization and the exceptional short-prime set for §17 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical Gaussian

variable (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ)

def coord : Coordinate (fun k => (J k).F.d) where
  σ k := √(B (K (J k)))
  d k := B (K (J k))/2
  j k := degree (K (J k))
  L k := central (J k)
  S k := sumAt (J k) P a

def law (hω : ∀ k i, 0 < weight (J k).F i) : Laws (fun k => (J k).F.d) :=
  fun k => Transfer.tilted (J k).F 1 (hω k)

variable {a} (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i)

include H hw in
theorem mass_limit : Tendsto (fun k => Transfer.total (J k).F 1) atTop (𝓝 1) := by
  simpa only [Transfer.total,Transfer.raw_one,Transfer.index_zero,mean,mul_one,if_pos rfl] using
    Transfer.fixed_gram J H hw 0 0

include E H hh ha ha' hw in
theorem control : (coord J P a).Control (law J hω) := by
  have ht := B_top.comp hw
  obtain ⟨C,hC,h⟩ := prime_second J P E H hh ha ha' hw
  constructor
  · change Tendsto (fun k => √(B (K (J k)))) atTop atTop
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ht
  · filter_upwards [ht.eventually (eventually_ge_atTop 2)] with k hk
    exact ⟨(degree_bounds _ hk).1,(degree_bounds _ hk).2.1⟩
  · have hu := (tendsto_const_nhds (x := C)).div_atTop ht
    apply squeeze_zero' (Eventually.of_forall fun k =>
      div_nonneg ((law J hω k).sq_nonneg' _ _) (Nat.cast_nonneg _)) _ hu
    filter_upwards [h,ht.eventually (eventually_ge_atTop 2),
      (mass_limit J H hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hr hm
    let r := B (K (J k))
    have hr' : 2 ≤ r := hr
    have hd := degree_bounds (K (J k)) hr
    have hd' : (0:ℝ) < degree (K (J k)) := by exact_mod_cast hd.1
    have hb := (harmonic_average_le _ _ (hω k) hm.le (fun i => sq_nonneg (sumAt (J k) P a i))).trans
      (mul_le_mul_of_nonneg_left hk (by norm_num))
    refine (div_le_div_of_nonneg_right hb hd'.le).trans ?_
    change 2*(C*r)/(degree (K (J k)):ℝ) ≤ C/r
    rw [div_le_div_iff₀ hd' (by linarith : 0 < r)]
    exact le_trans (by ring_nf; exact le_rfl : 2*(C*r)*r ≤ C*(2*r^2))
      (mul_le_mul_of_nonneg_left hd.2.2.2.1 hC.le)

theorem fixed_conductor (hd : ∀ k, (J k).D = (J 0).D) :
    ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ (J 0).D.q * K (J k) ^ (0:ℝ) :=
  Eventually.of_forall fun k => by rw [hd k,rpow_zero,mul_one]

include E ha hw in
theorem mass_factor (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (hd : ∀ k, (J k).D = (J 0).D) (D : Transfer.Ramanujan) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ i,
      |test (J k) P i / (2*(box (J k) P a).normalizer)| ≤ C / log (K (J k)) := by
  let c := ∏ p ∈ P, (1-1/(p:ℝ))
  have hc : 0 < c := by
    refine prod_pos fun p h => sub_pos.mpr ?_
    have hl : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
    exact (div_lt_one (by positivity)).mpr hl
  have hq : (0:ℝ) < (J 0).D.q := by exact_mod_cast (J 0).D.positive
  have ht := (normalizers J P E hp le_rfl hq ha hw (fixed_conductor J hd)).1
  refine ⟨4^P.card * ((1/a+1)/c),by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const (lt_add_one (1/a))] with k hk
  intro i
  let Q := box (J k) P a
  have hH := Q.normalizer_pos (valid _ _ ha)
  have he : Q.c = c := by simp only [Q,Box.c,box,factor,hP,c]
  change Q.c * log (K (J k)) / Q.normalizer < _ at hk
  rw [he,div_lt_iff₀ hH] at hk
  have hl := log_pos (weight_gt (J k))
  change |test (J k) P i / (2*Q.normalizer)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Q.normalizer)]
  refine (div_le_div₀ (by positivity) (Transfer.test_bound D _ P hp i) hH
    (by linarith : Q.normalizer ≤ 2*Q.normalizer)).trans ?_
  rw [div_le_div_iff₀ hH hl]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm _ c]
  exact hk.le

end QuadraticTwists.Arithmetic.Joint.LogTilt
