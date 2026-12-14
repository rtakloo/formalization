import QuadraticTwists.LogTiltControl

/-! # The smooth mollifier estimate on the central logarithm scale (§17) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical Gaussian

theorem absorb {C : ℝ} (hc : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, C * exp (B k + 2*root k) ≤ exp (B k + ε*√(B k)) := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp B_top
  filter_upwards [B_top.eventually (eventually_ge_atTop 0),
    ht.eventually (eventually_ge_atTop (log C)),
    ht.eventually (eventually_ge_atTop (3/ε))] with k hb hl hr
  have h : √(B k) = root k ^ 2 := by
    rw [sqrt_eq_rpow,root,← rpow_mul_natCast hb]
    norm_num
  have hn : 0 ≤ root k := Real.rpow_nonneg hb _
  rw [h,← exp_log hc,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hr) hn]

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Transfer.Ramanujan)

include E hp hP ha ha' hw hd D

theorem weighted_bound (H : Petersson.Inputs) (hh : SecondStart.Hecke) (j : ℕ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, (law J hω k).sq univ
      ((coord J P a).weightedM (fun l => (box (J l) P a).smooth j) k) ≤
      exp (B (K (J k)) + ε*√(B (K (J k)))) := by
  obtain ⟨C,hC,hf⟩ := mass_factor J P E ha hw hp hP hd D
  obtain ⟨A,hA,ht⟩ := taper_second J P E H hh ha ha' hw j
  filter_upwards [hf,ht,hw.eventually (absorb (by positivity : 0 < 2*C^2*A) he),
    (mass_limit J H hw).eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with k hk hu hb hm
  let I := J k
  let Q := box I P a
  let v := (coord J P a).weightedM (fun l => (box (J l) P a).smooth j) k
  have hl := log_pos (weight_gt I)
  have hc : mean I.F (fun i => v i ^ 2) ≤
      (C/log (K I))^2 * mean I.F (fun i => tiltedAt I P a j i ^ 2) := by
    rw [mean,mean,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hv : v i = test I P i / (2*Q.normalizer) * tiltedAt I P a j i := by
      change Q.smooth j i * amp (degree (K I)) (sumAt I P a i) = _
      rw [smooth_raw,rawTaper,rawTaperOf,tiltedAt,tapered]
      dsimp only [Q,box]
      ring
    rw [hv,mul_pow,mul_left_comm ((C/log (K I))^2)]
    apply mul_le_mul_of_nonneg_left _ (hω k i).le
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine (harmonic_average_le I.F (fun i => v i ^ 2) (hω k) hm.le
    (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans (le_of_eq ?_) hb)
  change 2*((C/log (K I))^2*(A*exp (3*B (K I)+2*root (K I)))) =
    2*C^2*A*exp (B (K I)+2*root (K I))
  rw [show 3*B (K I)+2*root (K I) = 2*B (K I)+(B (K I)+2*root (K I)) by ring,
    exp_add,Gaussian.exp_double,show exp (B (K I)) = log (K I) from exp_log hl]
  field_simp
  ring

theorem smooth (H : SquareTrace.External) (F : Active.Fourier)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1) :
    (coord J P a).Smooth (law J hω) (fun k => (box (J k) P a).value) := by
  have hq : (0:ℝ) < (J 0).D.q := by exact_mod_cast (J 0).D.positive
  obtain ⟨e,he,ht⟩ := taper_cost J P E H F hp le_rfl hq ha (by simpa using ha') hw hs
    (fixed_conductor J hd) hω
  intro δ hδ
  obtain ⟨j,hj⟩ := (he.eventually_lt_const hδ).exists
  refine ⟨fun k => (box (J k) P a).smooth j, (ht j).mono (fun k hk => hk.trans hj.le),?_⟩
  intro ε hε
  filter_upwards [weighted_bound J P E hp hP ha ha' hw hd hω D H.first.petersson H.hecke j ε hε]
    with k hk
  simpa only [coord,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hk

end QuadraticTwists.Arithmetic.Joint.LogTilt
