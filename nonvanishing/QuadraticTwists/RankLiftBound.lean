import QuadraticTwists.RankDiagonalGrowth

/-!
# Explicit constants for the growth of the Laurent tower

The contour move of §21.1 needs no more than the existence of a
polynomial bound, but the estimate on the shifted line has to be
uniform over the family: the constant may depend on the shift and on
the order of the tower, never on the instance.  This file therefore
repeats the three steps of [RankStripGrowth](RankStripGrowth.lean) with
the constant and the degree carried along, so that the tower of order
`b` is bounded on a strip by an explicit multiple of the bound on the
strip widened by `b`.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankLiftBound
open Complex Set Metric
open QuadraticTwists.Arithmetic.RankStripGrowth

/-- An explicit polynomial bound on the strip of real parts between
`s` and `t`. -/
def boundOn (s t C : ℝ) (d : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z.re ∈ Icc s t → ‖f z‖ ≤ C*(1+‖z‖^d)

variable {s t C C' : ℝ} {d e : ℕ} {f h : ℂ → ℂ}

theorem bound_growth (hC : 0 ≤ C) (hb : boundOn s t C d f) : growthOn s t f :=
  ⟨C,d,hC,hb⟩

theorem bound_mono (hb : boundOn s t C d f) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) :
    boundOn s' t' C d f :=
  fun z hz => hb z ⟨hs.trans hz.1,hz.2.trans ht⟩

/-- Raising the degree costs a factor two. -/
theorem bound_deg (hC : 0 ≤ C) (hde : d ≤ e) (hb : boundOn s t C d f) :
    boundOn s t (2*C) e f := by
  intro z hz
  have h1 := hb z hz
  have h2 : ‖z‖^d ≤ 1 + ‖z‖^e := pow_le_aux (norm_nonneg z) hde
  have h3 : (0:ℝ) ≤ ‖z‖^e := pow_nonneg (norm_nonneg z) e
  nlinarith

theorem bound_add (hf : boundOn s t C d f) (hg : boundOn s t C' d h) :
    boundOn s t (C+C') d (fun z => f z + h z) := by
  intro z hz
  have h1 := hf z hz
  have h2 := hg z hz
  have h3 := norm_add_le (f z) (h z)
  have h4 : (C+C')*(1+‖z‖^d) = C*(1+‖z‖^d) + C'*(1+‖z‖^d) := by ring
  rw [h4]
  linarith

theorem bound_sub (hf : boundOn s t C d f) (hg : boundOn s t C' d h) :
    boundOn s t (C+C') d (fun z => f z - h z) := by
  intro z hz
  have h1 := hf z hz
  have h2 := hg z hz
  have h3 := norm_sub_le (f z) (h z)
  have h4 : (C+C')*(1+‖z‖^d) = C*(1+‖z‖^d) + C'*(1+‖z‖^d) := by ring
  rw [h4]
  linarith

theorem bound_const_mul (c : ℂ) (hf : boundOn s t C d f) :
    boundOn s t (‖c‖*C) d (fun z => c * f z) := by
  intro z hz
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf z hz) (norm_nonneg c)

/-- Multiplying by the variable raises the degree by one and costs a
factor two. -/
theorem bound_id_mul (hC : 0 ≤ C) (hf : boundOn s t C d f) :
    boundOn s t (2*C) (d+1) (fun z => z * f z) := by
  intro z hz
  have hn := norm_nonneg z
  have h1 := hf z hz
  have h2 : ‖z‖ ≤ 1 + ‖z‖^(d+1) := by
    have := pow_le_aux hn (show 1 ≤ d+1 by omega)
    rwa [pow_one] at this
  have h3 : (0:ℝ) ≤ ‖z‖^(d+1) := pow_nonneg hn _
  have he : ‖z‖*(C*(1+‖z‖^d)) = C*(‖z‖ + ‖z‖^(d+1)) := by
    rw [pow_succ']
    ring
  rw [norm_mul]
  calc ‖z‖*‖f z‖ ≤ ‖z‖*(C*(1+‖z‖^d)) := mul_le_mul_of_nonneg_left h1 hn
    _ = C*(‖z‖ + ‖z‖^(d+1)) := he
    _ ≤ 2*C*(1+‖z‖^(d+1)) := by nlinarith

/-- **The Cauchy estimate, with the constant.** -/
theorem deriv_bound (hf : Differentiable ℂ f) (hC : 0 ≤ C)
    (hb : boundOn (s-1) (t+1) C d f) : boundOn s t (C*(1+2^d)) d (deriv f) := by
  intro z hz
  have hz0 : (0:ℝ) ≤ ‖z‖ := norm_nonneg z
  have hpd : (0:ℝ) ≤ ‖z‖^d := pow_nonneg hz0 d
  have hsphere : ∀ w ∈ sphere z 1, ‖f w‖ ≤ C*(1+(‖z‖+1)^d) := by
    intro w hw
    have hd : ‖w - z‖ = 1 := by simpa [Complex.dist_eq] using hw
    have hwz : (w - z).re = w.re - z.re := by simp
    have hre : |w.re - z.re| ≤ 1 := by
      rw [← hwz,← hd]; exact Complex.abs_re_le_norm _
    obtain ⟨hl,hu⟩ := abs_le.mp hre
    have h1 : w.re ∈ Icc (s-1) (t+1) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    refine (hb w h1).trans ?_
    have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ = ‖z‖ + 1 := by rw [hd]
    have hpow := pow_le_pow_left₀ (norm_nonneg w) hwn d
    nlinarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z)
    (R := 1) (C := C*(1+(‖z‖+1)^d)) zero_lt_one hf.diffContOnCl hsphere
  rw [div_one] at hcauchy
  refine hcauchy.trans ?_
  have hpow : (‖z‖+1)^d ≤ 2^d*(1+‖z‖^d) := by
    rcases le_or_lt ‖z‖ 1 with h|h
    · have h1 : (‖z‖+1)^d ≤ (2:ℝ)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
      nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) d]
    · have h1 : (‖z‖+1)^d ≤ (2*‖z‖)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
      rw [mul_pow] at h1
      nlinarith [pow_nonneg (show (0:ℝ) ≤ 2 by norm_num) d]
  have h2 : (0:ℝ) ≤ (2:ℝ)^d := pow_nonneg (by norm_num) d
  nlinarith

/-- The factor the tower of order `b` costs, at degree `d`. -/
def ladder (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | b+1 => ladder d b * (2*((b:ℝ)+1) + 2*(1+2^(d+b)))

theorem ladder_nonneg (d b : ℕ) : 0 ≤ ladder d b := by
  induction b with
  | zero => norm_num [ladder]
  | succ b ih =>
    simp only [ladder]
    exact mul_nonneg ih (by positivity)

/-- **The Laurent tower on a strip, with the constant.** -/
theorem lift_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hC : 0 ≤ C) :
    ∀ (b : ℕ) (s t : ℝ), boundOn (s-b) (t+b) C d G →
      boundOn s t (C*ladder d b) (d+b) (DiffTrace.lift G b) := by
  intro b
  induction b with
  | zero =>
    intro s t hb
    have h0 : boundOn s t C d G := by
      refine bound_mono hb ?_ ?_ <;> simp
    simpa only [ladder,mul_one,Nat.add_zero,DiffTrace.lift] using h0
  | succ b ih =>
    intro s t hb
    have h1 : boundOn s t (C*ladder d b) (d+b) (DiffTrace.lift G b) := by
      refine ih s t (bound_mono hb ?_ ?_) <;> push_cast <;> linarith
    have h2 : boundOn (s-1) (t+1) (C*ladder d b) (d+b) (DiffTrace.lift G b) := by
      refine ih (s-1) (t+1) (bound_mono hb ?_ ?_) <;> push_cast <;> linarith
    have hc : (0:ℝ) ≤ C*ladder d b := mul_nonneg hC (ladder_nonneg d b)
    have hdiff : Differentiable ℂ (DiffTrace.lift G b) :=
      fun z => (DiffTrace.lift_analytic (hG.analyticAt z) b).differentiableAt
    have h3 := deriv_bound hdiff hc h2
    have h4 := bound_id_mul (by positivity) h3
    have hnorm : ‖((b:ℂ)+1)‖ = (b:ℝ)+1 := by
      rw [show ((b:ℂ)+1) = ((b+1 : ℕ):ℂ) by push_cast; ring,Complex.norm_natCast]
      push_cast
      ring
    have h5 := bound_const_mul ((b:ℂ)+1) h1
    rw [hnorm] at h5
    have h6 := bound_deg (by positivity) (show d+b ≤ d+b+1 by omega) h5
    have h7 := bound_sub h6 h4
    intro z hz
    have hval := h7 z hz
    have heq : C*ladder d (b+1) = 2*(((b:ℝ)+1)*(C*ladder d b)) +
        2*(C*ladder d b*(1+2^(d+b))) := by
      simp only [ladder]
      ring
    rw [heq]
    exact hval

end QuadraticTwists.Arithmetic.RankLiftBound
