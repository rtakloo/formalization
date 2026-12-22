import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Taylor coefficients as iterated difference quotients

The residue at a pole of order `j+1` is a Taylor coefficient of the
numerator, and the numerator here is a product.  Mathlib has no Leibniz
rule for `iteratedDeriv`, so the coefficients are taken as iterated
difference quotients instead: `rem f k` is `dslope` applied `k` times at
the origin and `coeff f k` is its value there.  Three facts carry the
whole argument: the expansion `peel`, which holds identically and needs
no hypothesis, the uniqueness `coeff_eq_of_expansion`, and the Cauchy
product `coeff_mul` that follows from the two.  `coeff_eq_deriv`
reconciles the definition with `iteratedDeriv`.
-/
noncomputable section
namespace QuadraticTwists.Taylor
open Complex Set Filter Topology Finset

/-- `f` with the difference quotient at the origin taken `k` times. -/
def rem (f : ℂ → ℂ) (k : ℕ) : ℂ → ℂ := (fun g => dslope g 0)^[k] f

/-- The `k`-th Taylor coefficient of `f` at the origin. -/
def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := rem f k 0

@[simp]
theorem rem_zero (f : ℂ → ℂ) : rem f 0 = f := rfl

theorem rem_succ (f : ℂ → ℂ) (k : ℕ) : rem f (k+1) = dslope (rem f k) 0 :=
  Function.iterate_succ_apply' _ _ _

theorem rem_succ' (f : ℂ → ℂ) (k : ℕ) : rem f (k+1) = rem (dslope f 0) k :=
  Function.iterate_succ_apply _ _ _

@[simp]
theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := rfl

theorem coeff_succ (f : ℂ → ℂ) (k : ℕ) : coeff f (k+1) = coeff (dslope f 0) k := by
  unfold coeff; rw [rem_succ']

/-- The step that makes the expansion work, with no hypothesis on `f`:
`dslope` is built so that this holds at the origin too. -/
theorem rem_step (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    rem f k z = coeff f k + z * rem f (k+1) z := by
  have h := sub_smul_dslope (rem f k) 0 z
  simp only [sub_zero, smul_eq_mul] at h
  show rem f k z = rem f k 0 + z * rem f (k+1) z
  rw [rem_succ]
  linear_combination -h

/-- **The expansion to order `m`.** An identity, valid at every point. -/
theorem peel (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    f z = (∑ k ∈ range m, coeff f k * z^k) + z^m * rem f m z := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      rw [rem_step f m z] at ih
      rw [ih]
      ring

/-- Each difference quotient keeps the disc of differentiability. -/
theorem rem_diffOn {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (k : ℕ) :
    DifferentiableOn ℂ (rem f k) (Metric.ball 0 r) := by
  have hmem : Metric.ball (0:ℂ) r ∈ 𝓝 (0:ℂ) :=
    Metric.ball_mem_nhds _ hr
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [rem_succ]; exact (Complex.differentiableOn_dslope hmem).2 ih

theorem rem_continuousAt {r : ℝ} {f : ℂ → ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (k : ℕ) :
    ContinuousAt (rem f k) 0 :=
  ((rem_diffOn hr hf k).differentiableAt (Metric.ball_mem_nhds _ hr)).continuousAt

/-- A polynomial of degree below `m` that is `z^m` times something
continuous at the origin vanishes. -/
theorem poly_eq_zero {m : ℕ} {d : ℕ → ℂ} {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : ContinuousAt H 0)
    (h : ∀ z ∈ Metric.ball (0:ℂ) r, z ≠ 0 →
      (∑ k ∈ range m, d k * z^k) = z^m * H z) :
    ∀ k ∈ range m, d k = 0 := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
      have hball : Metric.ball (0:ℂ) r ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hr
      have hpun : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ Metric.ball (0:ℂ) r ∧ z ≠ 0 :=
        (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem hball
          fun z hz => hz)).and self_mem_nhdsWithin
      -- the constant term, by letting `z` tend to the origin
      have hL : Tendsto (fun z : ℂ => ∑ k ∈ range (m+1), d k * z^k) (𝓝[≠] 0) (𝓝 (d 0)) := by
        have : ContinuousAt (fun z : ℂ => ∑ k ∈ range (m+1), d k * z^k) 0 := by fun_prop
        have h0 : (∑ k ∈ range (m+1), d k * (0:ℂ)^k) = d 0 := by
          rw [Finset.sum_eq_single 0] <;> simp +contextual [pow_eq_zero_iff]
        exact (h0 ▸ this.tendsto).mono_left nhdsWithin_le_nhds
      have hR : Tendsto (fun z : ℂ => z^(m+1) * H z) (𝓝[≠] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℂ => z^(m+1) * H z) 0 :=
          (by fun_prop : ContinuousAt (fun z : ℂ => z^(m+1)) 0).mul hH
        have h0 : ((0:ℂ)^(m+1) * H 0) = 0 := by simp
        exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
      have hd0 : d 0 = 0 :=
        tendsto_nhds_unique (hL.congr' (hpun.mono fun z hz => (h z hz.1 hz.2))) hR
      -- divide by `z` and recurse
      have hstep : ∀ z ∈ Metric.ball (0:ℂ) r, z ≠ 0 →
          (∑ k ∈ range m, d (k+1) * z^k) = z^m * H z := by
        intro z hz hz0
        have he := h z hz hz0
        rw [Finset.sum_range_succ'] at he
        simp only [pow_zero, mul_one, hd0, zero_mul, add_zero] at he
        have hmul : (∑ k ∈ range m, d (k+1) * z^k) * z = z^m * H z * z := by
          calc (∑ k ∈ range m, d (k+1) * z^k) * z
              = ∑ k ∈ range m, d (k+1) * z^(k+1) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
            _ = z^(m+1) * H z := he
            _ = z^m * H z * z := by ring
        exact mul_right_cancel₀ hz0 hmul
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]; exact hd0
      · obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
        exact ih (d := fun k => d (k+1)) hstep k' (mem_range.2 (by simpa using mem_range.1 hk))

/-- **Uniqueness of the expansion.**  An expansion to order `m` with a
remainder continuous at the origin has the Taylor coefficients. -/
theorem coeff_eq_of_expansion {f G : ℂ → ℂ} {r : ℝ} {m : ℕ} {c : ℕ → ℂ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (hG : ContinuousAt G 0)
    (h : ∀ z ∈ Metric.ball (0:ℂ) r, z ≠ 0 →
      f z = (∑ k ∈ range m, c k * z^k) + z^m * G z) :
    ∀ k ∈ range m, coeff f k = c k := by
  have key : ∀ z ∈ Metric.ball (0:ℂ) r, z ≠ 0 →
      (∑ k ∈ range m, (coeff f k - c k) * z^k) = z^m * (G z - rem f m z) := by
    intro z hz hz0
    have h1 := peel f m z
    have h2 := h z hz hz0
    have hsum : (∑ k ∈ range m, (coeff f k - c k) * z^k)
        = (∑ k ∈ range m, coeff f k * z^k) - (∑ k ∈ range m, c k * z^k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]
    linear_combination h2 - h1
  have := poly_eq_zero hr (hG.sub (rem_continuousAt hr hf m)) key
  intro k hk
  exact sub_eq_zero.mp (this k hk)

section
open Polynomial

/-- The product of two truncations, split at order `N`: the low part is
the convolution and the rest is `z^N` times a polynomial. -/
theorem prod_truncate (a b : ℕ → ℂ) (N : ℕ) :
    ∃ W : ℂ → ℂ, Continuous W ∧ ∀ z : ℂ,
      (∑ k ∈ range N, a k * z^k) * (∑ l ∈ range N, b l * z^l)
        = (∑ n ∈ range N, (∑ k ∈ range (n+1), a k * b (n-k)) * z^n) + z^N * W z := by
  classical
  set P : ℂ[X] := ∑ k ∈ range N, C (a k) * X^k with hP
  set Q : ℂ[X] := ∑ l ∈ range N, C (b l) * X^l with hQ
  have hcoeff : ∀ (c : ℕ → ℂ) (k : ℕ),
      (∑ i ∈ range N, C (c i) * X^i : ℂ[X]).coeff k = if k < N then c k else 0 := by
    intro c k
    rw [finset_sum_coeff]
    by_cases hk : k < N
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [coeff_C_mul, coeff_X_pow, Ne.symm hik]
      · intro hmem; exact absurd (mem_range.2 hk) hmem
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : ¬ (i = k) := fun h => hk (h ▸ mem_range.1 hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hik h.symm), mul_zero]
  have hev : ∀ (c : ℕ → ℂ) (z : ℂ),
      (∑ i ∈ range N, C (c i) * X^i : ℂ[X]).eval z = ∑ i ∈ range N, c i * z^i := by
    intro c z; simp [eval_finset_sum]
  set M : ℕ := max N ((P*Q).natDegree+1) with hM
  refine ⟨fun z => ∑ n ∈ Finset.Ico N M, (P*Q).coeff n * z^(n-N), by
    exact continuous_finset_sum _ fun n _ => by fun_prop, fun z => ?_⟩
  have hsplit : (P*Q).eval z = ∑ n ∈ range M, (P*Q).coeff n * z^n :=
    eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) z
  have hNM : N ≤ M := le_max_left _ _
  have hIco : ∑ n ∈ range M, (P*Q).coeff n * z^n
      = (∑ n ∈ range N, (P*Q).coeff n * z^n)
        + ∑ n ∈ Finset.Ico N M, (P*Q).coeff n * z^n := by
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le N) hNM]
  have hlow : ∀ n ∈ range N, (P*Q).coeff n * z^n
      = (∑ k ∈ range (n+1), a k * b (n-k)) * z^n := by
    intro n hn
    congr 1
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hn' := mem_range.1 hn
    have h1 : k < N := by omega
    have h2 : n - k < N := by omega
    rw [hP, hQ, hcoeff, hcoeff, if_pos h1, if_pos h2]
  have htail : ∀ n ∈ Finset.Ico N M, (P*Q).coeff n * z^n
      = z^N * ((P*Q).coeff n * z^(n-N)) := by
    intro n hn
    have hle : N ≤ n := (Finset.mem_Ico.1 hn).1
    have hz : z^N * z^(n-N) = z^n := by rw [← pow_add, Nat.add_sub_cancel' hle]
    calc (P*Q).coeff n * z^n = (P*Q).coeff n * (z^N * z^(n-N)) := by rw [hz]
      _ = z^N * ((P*Q).coeff n * z^(n-N)) := by ring
  rw [← hev a z, ← hev b z, ← eval_mul, hsplit, hIco,
    Finset.sum_congr rfl hlow, Finset.sum_congr rfl htail, ← Finset.mul_sum]

end

/-- **The Cauchy product of Taylor coefficients.** -/
theorem coeff_mul' {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (j : ℕ) :
    coeff (fun z => f z * g z) j
      = ∑ k ∈ range (j+1), coeff f k * coeff g (j-k) := by
  obtain ⟨W, hW, hWz⟩ := prod_truncate (coeff f) (coeff g) (j+1)
  have hfg : DifferentiableOn ℂ (fun z => f z * g z) (Metric.ball 0 r) := hf.mul hg
  have key : ∀ z ∈ Metric.ball (0:ℂ) r, z ≠ 0 →
      f z * g z = (∑ n ∈ range (j+1), (∑ k ∈ range (n+1), coeff f k * coeff g (n-k)) * z^n)
        + z^(j+1) * (W z + ((∑ k ∈ range (j+1), coeff f k * z^k) * rem g (j+1) z
          + rem f (j+1) z * (∑ l ∈ range (j+1), coeff g l * z^l)
          + z^(j+1) * (rem f (j+1) z * rem g (j+1) z))) := by
    intro z _ _
    have h1 := peel f (j+1) z
    have h2 := peel g (j+1) z
    have h3 := hWz z
    rw [h1, h2]
    linear_combination h3
  have hcont : ContinuousAt (fun z : ℂ => W z + ((∑ k ∈ range (j+1), coeff f k * z^k) *
      rem g (j+1) z + rem f (j+1) z * (∑ l ∈ range (j+1), coeff g l * z^l)
      + z^(j+1) * (rem f (j+1) z * rem g (j+1) z))) 0 := by
    have hcf := rem_continuousAt hr hf (j+1)
    have hcg := rem_continuousAt hr hg (j+1)
    have hp1 : ContinuousAt (fun z : ℂ => ∑ k ∈ range (j+1), coeff f k * z^k) 0 := by fun_prop
    have hp2 : ContinuousAt (fun z : ℂ => ∑ l ∈ range (j+1), coeff g l * z^l) 0 := by fun_prop
    exact hW.continuousAt.add (((hp1.mul hcg).add (hcf.mul hp2)).add
      ((by fun_prop : ContinuousAt (fun z : ℂ => z^(j+1)) 0).mul (hcf.mul hcg)))
  have := coeff_eq_of_expansion hr hfg hcont key j (mem_range.2 (Nat.lt_succ_self j))
  exact this

section

/-- Every derivative of a holomorphic function is analytic on the disc. -/
theorem analytic_iteratedDeriv {h : ℂ → ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 r)) {x : ℂ}
    (hx : x ∈ Metric.ball (0:ℂ) r) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k h) x := by
  induction k with
  | zero => simpa using (hh.analyticOnNhd Metric.isOpen_ball) x hx
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem diff_iteratedDeriv {h : ℂ → ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 r)) {x : ℂ}
    (hx : x ∈ Metric.ball (0:ℂ) r) (k : ℕ) :
    DifferentiableAt ℂ (iteratedDeriv k h) x :=
  (analytic_iteratedDeriv hh hx k).differentiableAt

/-- Leibniz for the one factor that matters: multiplication by `z`
raises the order by one and leaves a factor `n+1`. -/
theorem iteratedDeriv_id_mul {h : ℂ → ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 r)) :
    ∀ (n : ℕ), ∀ x ∈ Metric.ball (0:ℂ) r,
      iteratedDeriv (n+1) (fun z => z * h z) x
        = (n+1) * iteratedDeriv n h x + x * iteratedDeriv (n+1) h x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      rw [iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one,
        deriv_mul differentiableAt_id' (diff_iteratedDeriv hh hx 0 |>.congr_of_eventuallyEq
          (by filter_upwards with y using (iteratedDeriv_zero (f := h) ▸ rfl)))]
      simp
  | succ n ih =>
      intro x hx
      have hball : Metric.ball (0:ℂ) r ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
      have heq : iteratedDeriv (n+1) (fun z => z * h z) =ᶠ[𝓝 x]
          fun y => (n+1) * iteratedDeriv n h y + y * iteratedDeriv (n+1) h y := by
        filter_upwards [hball] with y hy using ih y hy
      rw [iteratedDeriv_succ, heq.deriv_eq]
      have h1 : DifferentiableAt ℂ (iteratedDeriv n h) x := diff_iteratedDeriv hh hx n
      have h2 : DifferentiableAt ℂ (iteratedDeriv (n+1) h) x := diff_iteratedDeriv hh hx (n+1)
      rw [deriv_add (h1.const_mul _) (differentiableAt_id'.mul h2),
        deriv_const_mul _ h1, deriv_mul differentiableAt_id' h2,
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]
      simp only [deriv_id'', one_mul]
      push_cast
      ring

/-- The coefficients are the Taylor coefficients. -/
theorem coeff_eq_deriv {r : ℝ} (hr : 0 < r) :
    ∀ (k : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball 0 r) →
      coeff f k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  intro k
  induction k with
  | zero => intro f _; simp [coeff, rem]
  | succ k ih =>
      intro f hf
      have hmem : Metric.ball (0:ℂ) r ∈ 𝓝 (0:ℂ) := Metric.ball_mem_nhds _ hr
      have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self hr
      have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 r) :=
        (Complex.differentiableOn_dslope hmem).2 hf
      -- the step identity for the iterated derivative
      have hid : (fun z : ℂ => z * dslope f 0 z) = fun z : ℂ => f z - f 0 := by
        funext z
        have := sub_smul_dslope f 0 z
        simpa [sub_zero, smul_eq_mul] using this
      have hsub : iteratedDeriv (k+1) (fun z : ℂ => f z - f 0) 0 = iteratedDeriv (k+1) f 0 := by
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        congr 1
        funext z
        exact deriv_sub_const _
      have hL := iteratedDeriv_id_mul hd k 0 h0
      rw [hid, hsub] at hL
      have hfac : ((k+1).factorial : ℂ) = (k+1) * (k.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have hk1 : ((k:ℂ)+1) ≠ 0 := by
        have h' : ((k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
        simpa using h'
      rw [coeff_succ, ih _ hd, hfac]
      rw [div_eq_div_iff hk (mul_ne_zero hk1 hk)]
      linear_combination (-(k.factorial : ℂ)) * hL

end

section

/-- An even sum of powers, read off the even indices. -/
theorem sum_even_pow (b : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    (∑ i ∈ range (2*m), (if 2 ∣ i then b (i/2) else 0) * s^i)
      = ∑ n ∈ range m, b n * s^(2*n) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h2 : 2*(m+1) = (2*m+1)+1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hodd : ¬ (2 ∣ (2*m+1)) := by omega
      have heven : (2:ℕ) ∣ 2*m := ⟨m, rfl⟩
      rw [if_neg hodd, if_pos heven]
      simp [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]

/-- A weighted sum over the even indices. -/
theorem sum_even_weight (u v : ℕ → ℂ) (m : ℕ) :
    (∑ k ∈ range (2*m), (if 2 ∣ k then u (k/2) else 0) * v k)
      = ∑ n ∈ range m, u n * v (2*n) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h2 : 2*(m+1) = (2*m+1)+1 := by ring
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hodd : ¬ (2 ∣ (2*m+1)) := by omega
      have heven : (2:ℕ) ∣ 2*m := ⟨m, rfl⟩
      rw [if_neg hodd, if_pos heven]
      simp [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]

/-- The coefficients of `s ↦ B (s^2)` sit on the even indices. -/
theorem coeff_comp_sq {B : ℂ → ℂ} (hB : Differentiable ℂ B) (k : ℕ) :
    coeff (fun s => B (s^2)) k = if 2 ∣ k then coeff B (k/2) else 0 := by
  have hr : (0:ℝ) < 1 := one_pos
  have hf : DifferentiableOn ℂ (fun s : ℂ => B (s^2)) (Metric.ball 0 1) :=
    fun z _ => ((hB (z^2)).comp z (by fun_prop)).differentiableWithinAt
  have hG : ContinuousAt (fun s : ℂ => rem B (k+1) (s^2)) 0 := by
    have h1 : ContinuousAt (rem B (k+1)) 0 := rem_continuousAt hr hB.differentiableOn (k+1)
    have h2 : Tendsto (fun s : ℂ => s^2) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
      have h := (by fun_prop : ContinuousAt (fun s : ℂ => s^2) (0:ℂ)).tendsto
      simpa using h
    have h3 := h1.tendsto.comp h2
    simpa [ContinuousAt, Function.comp] using h3
  have hexp : ∀ z ∈ Metric.ball (0:ℂ) 1, z ≠ 0 →
      B (z^2) = (∑ i ∈ range (2*(k+1)), (if 2 ∣ i then coeff B (i/2) else 0) * z^i)
        + z^(2*(k+1)) * rem B (k+1) (z^2) := by
    intro z _ _
    rw [sum_even_pow]
    have h := peel B (k+1) (z^2)
    rw [h]
    congr 1
    · exact Finset.sum_congr rfl fun n _ => by rw [← pow_mul]
    · rw [← pow_mul]
  have := coeff_eq_of_expansion hr hf hG hexp k (mem_range.2 (by omega))
  exact this

theorem coeff_exp (m : ℕ) : coeff Complex.exp m = 1/(m.factorial : ℂ) := by
  have hd : DifferentiableOn ℂ Complex.exp (Metric.ball 0 1) :=
    Complex.differentiable_exp.differentiableOn
  rw [coeff_eq_deriv one_pos m Complex.exp hd]
  have hiter : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := by
    intro n
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  rw [hiter m]
  simp

theorem coeff_poly (p : ℕ → ℂ) (H : ℕ) {i : ℕ} (hi : i < H) :
    coeff (fun w => ∑ h ∈ range H, p h * w^h) i = p i := by
  have hf : DifferentiableOn ℂ (fun w : ℂ => ∑ h ∈ range H, p h * w^h)
      (Metric.ball 0 1) := by
    apply DifferentiableOn.sum
    intro h _
    exact (differentiable_const _ |>.mul ((differentiable_id).pow h)).differentiableOn
  exact coeff_eq_of_expansion (G := fun _ => 0) one_pos hf continuousAt_const
    (fun z _ _ => by rw [mul_zero, add_zero]) i (mem_range.2 hi)

end

end QuadraticTwists.Taylor
