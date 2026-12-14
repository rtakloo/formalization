import QuadraticTwists.MovingUpper

/-! # The moving normalizer and lower comparison in §18 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical Gaussian
open scoped Classical

theorem absorb_four {C : ℝ} (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, C * exp (B k + 4*root k) ≤ exp (B k + ε*√(B k)) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp B_top
  filter_upwards [B_top.eventually (eventually_ge_atTop 0),
    ht.eventually (eventually_ge_atTop (log C)),
    ht.eventually (eventually_ge_atTop (5/ε))] with k hb hl hr
  have h : √(B k) = root k ^ 2 := by
    rw [sqrt_eq_rpow,root,← rpow_mul_natCast hb]
    norm_num
  have hn : 0 ≤ root k := Real.rpow_nonneg hb _
  rw [h,← exp_log hc,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hr) hn]

variable (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Transfer.Ramanujan)

include E hp hd hm hw hq ha D

theorem moving_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ i,
      |test (J k) P i / (2*(box (J k) P a).normalizer)| ≤
        C * exp (root (K (J k))) / log (K (J k)) := by
  have ht := (normalizers J P E hp hd hm ha hw hq).1
  refine ⟨4^P.card * (1/a+1),by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const (lt_add_one (1/a)),
    moving_factor J P E hp hd hm hw hq] with k hk hf
  intro i
  let Q := box (J k) P a
  have hH := Q.normalizer_pos (valid _ _ ha)
  have hl := log_pos (weight_gt (J k))
  change factor (J k) P * log (K (J k)) / Q.normalizer < _ at hk
  rw [div_lt_iff₀ hH] at hk
  have he := (mul_le_mul_of_nonneg_right hf hl.le).trans hk.le
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  change |test (J k) P i / (2*Q.normalizer)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Q.normalizer)]
  refine (div_le_div₀ (by positivity) (Transfer.test_bound D _ P hp i) hH
    (by linarith : Q.normalizer ≤ 2*Q.normalizer)).trans ?_
  rw [div_le_div_iff₀ hH hl]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4:ℝ)^P.card)).trans_eq (by ring)

include ha'

theorem moving_weighted (H : Petersson.Inputs) (hh : SecondStart.Hecke) (j : ℕ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, (law J hω k).sq univ
      ((coord J P a).weightedM (fun l => (box (J l) P a).smooth j) k) ≤
      exp (B (K (J k)) + ε*√(B (K (J k)))) := by
  obtain ⟨C,hC,hf⟩ := moving_mass J P E hp hd hm hw hq ha D
  obtain ⟨A,hA,ht⟩ := taper_second J P E H hh ha (by linarith) hw j
  filter_upwards [hf,ht,hw.eventually (absorb_four (by positivity : 0 < 2*C^2*A) he),
    (mass_limit J H hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hu hb hm
  let I := J k
  let Q := box I P a
  let v := (coord J P a).weightedM (fun l => (box (J l) P a).smooth j) k
  have hl := log_pos (weight_gt I)
  have hc : mean I.F (fun i => v i ^ 2) ≤
      (C*exp (root (K I))/log (K I))^2 * mean I.F (fun i => tiltedAt I P a j i ^ 2) := by
    rw [mean,mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hv : v i = test I P i / (2*Q.normalizer) * tiltedAt I P a j i := by
      change Q.smooth j i * amp (degree (K I)) (sumAt I P a i) = _
      rw [smooth_raw,rawTaper,rawTaperOf,tiltedAt,tapered]
      dsimp only [Q,box]
      ring
    rw [hv,mul_pow,mul_left_comm ((C*exp (root (K I))/log (K I))^2)]
    apply mul_le_mul_of_nonneg_left _ (hω k i).le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine (harmonic_average_le I.F (fun i => v i ^ 2) (hω k) hm.le
    (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans (le_of_eq ?_) hb)
  change 2*((C*exp (root (K I))/log (K I))^2*(A*exp (3*B (K I)+2*root (K I)))) =
    2*C^2*A*exp (B (K I)+4*root (K I))
  rw [show 3*B (K I)+2*root (K I) = 2*B (K I)+(B (K I)+2*root (K I)) by ring,
    show B (K I)+4*root (K I) = 2*root (K I)+(B (K I)+2*root (K I)) by ring,
    exp_add,exp_add (2*root (K I)),Gaussian.exp_double,Gaussian.exp_double,
    show exp (B (K I)) = log (K I) from exp_log hl]
  field_simp
  ring

theorem moving_smooth (H : SquareTrace.External) (F : Active.Fourier)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    (coord J P a).Smooth (law J hω) (fun k => (box (J k) P a).value) := by
  obtain ⟨e,he,ht⟩ := taper_cost J P E H F hp hd hm ha ha' hw hs hq hω
  intro δ hδ
  obtain ⟨j,hj⟩ := (he.eventually_lt_const hδ).exists
  refine ⟨fun k => (box (J k) P a).smooth j, (ht j).mono (fun k hk => hk.trans hj.le),?_⟩
  intro ε hε
  filter_upwards [moving_weighted J P E hp hd hm hw hq ha ha' hω D H.first.petersson H.hecke j ε hε]
    with k hk
  simpa only [coord,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hk

def movingLow (J : ℕ → Instance) (P : Finset ℕ) (a ξ b : ℝ) (k : ℕ) :=
  univ.filter fun i => b ≤ |(box (J k) P a).value i| ∧
    ((J k).X.central i = 0 ∨ centralLog (J k) i < (coord J P a).Z k i - ξ)

include hω in
theorem moving_loglo (H : SquareTrace.External) (F : Active.Fourier)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) :
    Tendsto (fun k => ∑ i ∈ movingLow J P a ξ b k, weight (J k).F i) atTop (𝓝 0) := by
  have ht := control J P E H.first.petersson H.hecke ha (by linarith) hw hω
  have ht' := moving_smooth J P E hp hd hm hw hq ha ha' hω D H F hs
  apply raw_of_rare J H.first.petersson hw hω
  apply (Coordinate.control_low_rare ht ht' hξ hb).sub
  filter_upwards with k
  intro i hi
  obtain ⟨hv,hg⟩ := (mem_filter.mp hi).2
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  by_cases hz : central (J k) i = 0
  · exact Or.inl hz
  right
  have hn : (J k).X.central i ≠ 0 := by
    intro he
    exact hz (by rw [central,he,Complex.zero_re])
  refine lt_of_le_of_lt ?_ (hg.resolve_left hn)
  exact div_le_div_of_nonneg_right (add_le_add
    (log_le_log (abs_pos.mpr hz) (Complex.abs_re_le_norm _)) le_rfl) (sqrt_nonneg _)

end QuadraticTwists.Arithmetic.Joint.LogTilt
