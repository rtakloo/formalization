import QuadraticTwists.RankLiftBound

/-!
# The Laurent tower in the variable of the manuscript

The numerator of the §21.1 diagonal carries the tower of the stripped
zeta function evaluated at `T z`.  The manuscript works in the variable
`s` of the Dirichlet series, where the left line is a fixed line and the
cost of the shift is a fixed power of the conductor.  Here the two are
reconciled: the tower commutes with the scaling of its argument and with
a constant factor, so the whole tower at `T z` is the tower in `z` of

    c_Q · Z_q(T z) = z · ζ(1+z) · ∏_{p ∣ q}(1-p^(-1-z)),

whose bound on a strip to the left of the origin is uniform in both the
conductor and the tilt, apart from the single power of the conductor
that §5 already isolated.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankScaledTower
open Complex Set
open QuadraticTwists.Arithmetic.RankLiftBound
open QuadraticTwists.Arithmetic.RankStripGrowth
open QuadraticTwists.Arithmetic.RankDiagonalGrowth
open QuadraticTwists.Arithmetic.RankZetaGrowth

/-- Replacing the constant in a bound by an equal one. -/
theorem bound_eq {s t C C' : ℝ} {d : ℕ} {f : ℂ → ℂ} (h : C = C')
    (hb : boundOn s t C d f) : boundOn s t C' d f := h ▸ hb

/-- **The tower is linear.** -/
theorem lift_const_mul (c : ℂ) (G : ℂ → ℂ) : ∀ (b : ℕ) (z : ℂ),
    DiffTrace.lift (fun w => c * G w) b z = c * DiffTrace.lift G b z := by
  intro b
  induction b with
  | zero => intro z; rfl
  | succ b ih =>
    intro z
    have hfun : DiffTrace.lift (fun w => c * G w) b = fun w => c * DiffTrace.lift G b w :=
      funext ih
    have hd : deriv (DiffTrace.lift (fun w => c * G w) b) z
        = c * deriv (DiffTrace.lift G b) z := by
      rw [hfun]
      exact deriv_const_mul_field _
    show ((b:ℂ)+1) * DiffTrace.lift (fun w => c * G w) b z
        - z * deriv (DiffTrace.lift (fun w => c * G w) b) z = _
    rw [hd,ih z]
    show _ = c * (((b:ℂ)+1) * DiffTrace.lift G b z - z * deriv (DiffTrace.lift G b) z)
    ring

/-- **The tower commutes with a scaling of the argument.** -/
theorem lift_scale {G : ℂ → ℂ} (hG : Differentiable ℂ G) (c : ℂ) : ∀ (b : ℕ) (z : ℂ),
    DiffTrace.lift (fun w => G (c*w)) b z = DiffTrace.lift G b (c*z) := by
  intro b
  induction b with
  | zero => intro z; rfl
  | succ b ih =>
    intro z
    have hdiff : Differentiable ℂ (DiffTrace.lift G b) :=
      fun w => (DiffTrace.lift_analytic (hG.analyticAt w) b).differentiableAt
    have hfun : DiffTrace.lift (fun w => G (c*w)) b = fun w => DiffTrace.lift G b (c*w) :=
      funext ih
    have hcomp : ((DiffTrace.lift G b) ∘ (fun w : ℂ => c*w))
        = fun w => DiffTrace.lift G b (c*w) := rfl
    have hinner : HasDerivAt (fun w : ℂ => c*w) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have h := (hdiff (c*z)).hasDerivAt.comp z hinner
    have hd : deriv (DiffTrace.lift (fun w => G (c*w)) b) z
        = deriv (DiffTrace.lift G b) (c*z) * c := by
      rw [hfun,← hcomp,h.deriv]
    show ((b:ℂ)+1) * DiffTrace.lift (fun w => G (c*w)) b z
        - z * deriv (DiffTrace.lift (fun w => G (c*w)) b) z = _
    rw [hd,ih z]
    show _ = ((b:ℂ)+1) * DiffTrace.lift G b (c*z) - (c*z) * deriv (DiffTrace.lift G b) (c*z)
    ring

/-- The stripped zeta function in the variable of the manuscript, with
the normalizing constant of the mollifier included. -/
def tower (q : ℕ) (T : ℝ) (z : ℂ) : ℂ :=
  Exceptions.PairEuler.cQ q.primeFactors * DiffTrace.stripped q T ((T:ℂ)*z)

theorem tower_diff (q : ℕ) (T : ℝ) : Differentiable ℂ (tower q T) := by
  intro z
  have h : DifferentiableAt ℂ (fun w : ℂ => DiffTrace.stripped q T ((T:ℂ)*w)) z :=
    ((DiffTrace.stripped_diff q T) _).comp z (by fun_prop)
  exact h.const_mul _

/-- **Away from the origin the tower is the incomplete zeta function**
in the variable of the Dirichlet series. -/
theorem tower_eq {T : ℝ} (hT : T ≠ 0) (q : ℕ) {z : ℂ} (hz : z ≠ 0) :
    tower q T z = z * DiffTrace.incomplete q (1+z) := by
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT
  have hcQ : Exceptions.PairEuler.cQ q.primeFactors ≠ 0 := cQ_ne q
  have hzT : (T:ℂ)*z ≠ 0 := mul_ne_zero hTc hz
  have hn := DiffTrace.normalized hT q hzT
  rw [mul_div_cancel_left₀ z hTc] at hn
  rw [tower,hn]
  field_simp
  ring

/-- **The tower is bounded on every strip left of the origin**, with the
conductor entering through a fixed power and with no dependence on the
tilt. -/
theorem tower_bound (H : ZetaGrowth) {s t : ℝ} (hs : s < 0) {M : ℕ} (hM : 0 < M)
    (hsM : -(M:ℝ) ≤ s) (ht : t < 0) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ T : ℝ, T ≠ 0 →
      boundOn s t (C*(q:ℝ)^M) d (tower q T) := by
  obtain ⟨C,d,hC,hb⟩ := H (1+s) (1+t) (by linarith)
  refine ⟨C*2^(d+1),d,by positivity,fun q hq T hT z hz => ?_⟩
  have hzre : z.re < 0 := lt_of_le_of_lt hz.2 ht
  have hzne : z ≠ 0 := fun h => by rw [h] at hzre; simp at hzre
  have hw : (1+z).re ∈ Icc (1+s) (1+t) := by
    rw [Complex.add_re,Complex.one_re]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hre : -(M:ℝ) ≤ ((1+z)-1).re := by
    rw [Complex.sub_re,Complex.add_re,Complex.one_re]
    linarith [hz.1]
  have hfac : ‖(1+z) * DiffTrace.incomplete q (1+z)
      - DiffTrace.incomplete q (1+z)‖ ≤ C*(1+‖1+z‖^d)*(q:ℝ)^M := by
    have he : (1+z) * DiffTrace.incomplete q (1+z) - DiffTrace.incomplete q (1+z)
        = ((1+z)-1) * riemannZeta (1+z) *
          ∏ p ∈ q.primeFactors, (1 - Complex.exp (-(Real.log p:ℂ)*(1+z))) := by
      rw [DiffTrace.incomplete]
      ring
    rw [he,norm_mul]
    exact mul_le_mul (hb _ hw) (euler_bound q hq hM hre) (norm_nonneg _) (by positivity)
  have hz1 : z * DiffTrace.incomplete q (1+z)
      = (1+z) * DiffTrace.incomplete q (1+z) - DiffTrace.incomplete q (1+z) := by ring
  have hn : ‖(1:ℂ)+z‖ ≤ 1 + ‖z‖ := by
    simpa using norm_add_le (1:ℂ) z
  have hpow : ‖(1:ℂ)+z‖^d ≤ 2^d*(1+‖z‖^d) :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) hn d) (shift_pow (norm_nonneg z) d)
  have hq' : (0:ℝ) ≤ (q:ℝ)^M := by positivity
  have h2 : (1:ℝ) ≤ 2^d*(1+‖z‖^d) := by
    have h1 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have h3 : (0:ℝ) ≤ ‖z‖^d := pow_nonneg (norm_nonneg z) d
    nlinarith
  rw [tower_eq hT q hzne,hz1]
  refine hfac.trans ?_
  have hstep : C*(1+‖1+z‖^d) ≤ C*2^(d+1)*(1+‖z‖^d) := by
    have := mul_le_mul_of_nonneg_left (add_le_add h2 hpow) hC
    calc C*(1+‖1+z‖^d) ≤ C*(2^d*(1+‖z‖^d) + 2^d*(1+‖z‖^d)) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact add_le_add h2 hpow
      _ = C*2^(d+1)*(1+‖z‖^d) := by rw [pow_succ]; ring
  calc C*(1+‖1+z‖^d)*(q:ℝ)^M ≤ (C*2^(d+1)*(1+‖z‖^d))*(q:ℝ)^M :=
        mul_le_mul_of_nonneg_right hstep hq'
    _ = C*2^(d+1)*(q:ℝ)^M*(1+‖z‖^d) := by ring

/-- **The whole tower of order `b` is bounded on a strip left of the
origin**, uniformly in the conductor and the tilt. -/
theorem lift_tower_bound (H : ZetaGrowth) (b : ℕ) {s t : ℝ} {M : ℕ} (hM : 0 < M)
    (hs : s - b < 0) (ht : t + b < 0) (hsM : -(M:ℝ) ≤ s - b) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ T : ℝ, T ≠ 0 →
      boundOn s t (C*(q:ℝ)^M) D (DiffTrace.lift (tower q T) b) := by
  obtain ⟨C,d,hC,hb⟩ := tower_bound H hs hM hsM ht
  refine ⟨C*ladder d b,d+b,mul_nonneg hC (ladder_nonneg d b),fun q hq T hT => ?_⟩
  have hq' : (0:ℝ) ≤ (q:ℝ)^M := by positivity
  have h := lift_bound (tower_diff q T) (mul_nonneg hC hq') b s t (hb q hq T hT)
  exact bound_eq (by ring) h

end QuadraticTwists.Arithmetic.RankScaledTower
