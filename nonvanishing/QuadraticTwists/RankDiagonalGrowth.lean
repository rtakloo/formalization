import QuadraticTwists.RankStripGrowth
import QuadraticTwists.RankDiagonalKernel
import QuadraticTwists.DiffTraceReality

/-!
# The factors of the diagonal numerator on a strip

The numerator of the diagonal integrand is the archimedean factor, the
divisor, and the Laurent tower of the stripped zeta function.  Here the
first two are shown to be bounded on every strip inside the half plane
where the Gamma factor is regular, together with two general facts about
polynomial growth: it may be read off away from a single point, and it
survives a real scaling of the argument.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalGrowth
open Complex Set
open QuadraticTwists.Arithmetic.RankStripGrowth

/-- A bound away from one point is a bound everywhere. -/
theorem growth_of_punctured {s t : ℝ} {f : ℂ → ℂ} {w : ℂ} {C : ℝ} {d : ℕ} (hC : 0 ≤ C)
    (h : ∀ z : ℂ, z.re ∈ Icc s t → z ≠ w → ‖f z‖ ≤ C*(1+‖z‖^d)) :
    growthOn s t f := by
  refine ⟨max C ‖f w‖,d,le_max_of_le_left hC,fun z hz => ?_⟩
  have hd : (0:ℝ) ≤ ‖z‖^d := pow_nonneg (norm_nonneg z) d
  have hmax : (0:ℝ) ≤ max C ‖f w‖ := le_max_of_le_left hC
  by_cases hzw : z = w
  · subst hzw
    have h1 : ‖f z‖ ≤ max C ‖f z‖ := le_max_right _ _
    nlinarith
  · have h1 := h z hz hzw
    have h2 : C ≤ max C ‖f w‖ := le_max_left _ _
    nlinarith

/-- Polynomial growth survives a positive real scaling of the argument. -/
theorem growth_scale {s t c : ℝ} (hc : 0 < c) {f : ℂ → ℂ}
    (h : growthOn (c*s) (c*t) f) : growthOn s t (fun z => f ((c:ℂ)*z)) := by
  obtain ⟨C,d,hC,hb⟩ := h
  refine ⟨C*(1+c^d),d,by positivity,fun z hz => ?_⟩
  have hre : ((c:ℂ)*z).re = c*z.re := by simp
  have hmem : ((c:ℂ)*z).re ∈ Icc (c*s) (c*t) := by
    rw [hre]
    exact ⟨by nlinarith [hz.1],by nlinarith [hz.2]⟩
  have hn : ‖(c:ℂ)*z‖ = c*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
  have hb' := hb _ hmem
  rw [hn,mul_pow] at hb'
  have hd : (0:ℝ) ≤ ‖z‖^d := pow_nonneg (norm_nonneg z) d
  have hcd : (0:ℝ) ≤ c^d := pow_nonneg hc.le d
  calc ‖f ((c:ℂ)*z)‖ ≤ C*(1+c^d*‖z‖^d) := hb'
    _ ≤ C*(1+c^d)*(1+‖z‖^d) := by nlinarith

variable (J : Instance)

/-- **The archimedean factor is bounded on every strip** inside the half
plane where the Gamma factor is regular. -/
theorem factor_growth {s t : ℝ} (hst : s ≤ t) (hs : 0 < MellinBounds.ell J + s) :
    growthOn s t (MellinBounds.factor J 1) := by
  have hcont : ContinuousOn (MellinBounds.envelope J 1) (Icc s t) := fun a ha =>
    (MellinBounds.envelope_cont J one_pos (by linarith [ha.1])).continuousWithinAt
  obtain ⟨a,ha,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst) hcont
  have hpos : 0 ≤ MellinBounds.envelope J 1 a := by
    refine le_trans (norm_nonneg (MellinBounds.factor J 1 (a:ℂ))) ?_
    have := MellinBounds.factor_norm J one_pos (a:ℂ) (by
      simpa using (by linarith [ha.1] : 0 < MellinBounds.ell J + a))
    simpa using this
  refine ⟨MellinBounds.envelope J 1 a,0,hpos,fun z hz => ?_⟩
  have h1 : ‖MellinBounds.factor J 1 z‖ ≤ MellinBounds.envelope J 1 z.re :=
    MellinBounds.factor_norm J one_pos z (by linarith [hz.1])
  have h2 : MellinBounds.envelope J 1 z.re ≤ MellinBounds.envelope J 1 a := hmax hz
  simp only [pow_zero]
  nlinarith

/-- **The divisor factor is bounded on every strip.** -/
theorem exp_growth {s t : ℝ} {u : ℕ} (hu : 0 < u) :
    growthOn s t (fun z => Complex.exp (-z * ((Real.log (u:ℝ)):ℂ))) := by
  have hlog : 0 ≤ Real.log (u:ℝ) := Real.log_nonneg (by exact_mod_cast hu)
  refine ⟨Real.exp ( |s| * Real.log (u:ℝ)),0,(Real.exp_pos _).le,fun z hz => ?_⟩
  have hre : (-z * ((Real.log (u:ℝ)):ℂ)).re = -z.re*Real.log (u:ℝ) := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [Complex.norm_exp,hre]
  have hz1 : -z.re ≤ |s| := by
    have h1 := hz.1
    have h2 := neg_le_abs s
    linarith
  have hle : -z.re*Real.log (u:ℝ) ≤ |s| * Real.log (u:ℝ) :=
    mul_le_mul_of_nonneg_right hz1 hlog
  have := Real.exp_le_exp.mpr hle
  simp only [pow_zero]
  nlinarith [(Real.exp_pos ( |s| * Real.log (u:ℝ))).le]

/-- One plus a nonnegative number, raised to a power. -/
theorem shift_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : (1+x)^d ≤ 2^d*(1+x^d) := by
  have hd : (0:ℝ) ≤ x^d := pow_nonneg hx d
  have h2 : (0:ℝ) ≤ (2:ℝ)^d := pow_nonneg (by norm_num) d
  rcases le_or_lt x 1 with h|h
  · have h1 : (1+x)^d ≤ (2:ℝ)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
    nlinarith
  · have h1 : (1+x)^d ≤ (2*x)^d := pow_le_pow_left₀ (by linarith) (by linarith) d
    rw [mul_pow] at h1
    nlinarith

/-- The finite Euler product at one does not vanish. -/
theorem cQ_ne (q : ℕ) : Exceptions.PairEuler.cQ q.primeFactors ≠ 0 := by
  rw [Exceptions.PairEuler.cQ]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpc : ((p:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : ((p:ℕ):ℂ) ≠ 1 := by
    intro h
    have hp1 : p = 1 := by exact_mod_cast h
    omega
  intro h
  apply hne
  field_simp at h
  linear_combination h

/-- **The stripped zeta function grows polynomially on a strip** whose
real parts lie to the right of `-mT`.  The scale `T` turns the strip of
the zeta function into this one, and the power `m` of the conductor is
the width the shift costs. -/
theorem stripped_growth (H : RankZetaGrowth.ZetaGrowth) (q : ℕ) (hq : 0 < q)
    {T : ℝ} (hT : 1 ≤ T) {m : ℕ} (hm : 0 < m) {s t : ℝ} (hs0 : s < 0)
    (hsT : -(m:ℝ)*T ≤ s) :
    growthOn s t (DiffTrace.stripped q T) := by
  have hT0 : 0 < T := by linarith
  have hTc : (T:ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
  obtain ⟨C,d,hC,hb⟩ := RankZetaGrowth.incomplete_growth H q hq
    (a := 1 + s/T) (b := 1 + t/T) (by
      have hneg : s/T < 0 := div_neg_of_neg_of_pos hs0 hT0
      linarith)
    (m := m) hm (by
      have hge : -(m:ℝ) ≤ s/T := by
        rw [le_div_iff₀ hT0]
        linarith
      linarith)
  have hY : (0:ℝ) < ‖Exceptions.PairEuler.cQ q.primeFactors * (T:ℂ)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (cQ_ne q) hTc)
  have h2d : (0:ℝ) ≤ (2:ℝ)^d := pow_nonneg (by norm_num) d
  have hCq : (0:ℝ) ≤ C*(q:ℝ)^m := by positivity
  refine growth_of_punctured (w := 0) (d := d)
    (C := T*(C*(q:ℝ)^m)*(1+2^d)/‖Exceptions.PairEuler.cQ q.primeFactors * (T:ℂ)‖)
    (by
      apply div_nonneg _ (norm_nonneg _)
      exact mul_nonneg (mul_nonneg hT0.le hCq) (by linarith)) ?_
  intro z hz hz0
  have hmem : ((1:ℂ) + z/(T:ℂ)).re ∈ Icc (1 + s/T) (1 + t/T) := by
    have hre : ((1:ℂ) + z/(T:ℂ)).re = 1 + z.re/T := by simp
    rw [hre]
    refine ⟨?_,?_⟩
    · have hle : s/T ≤ z.re/T := by
        apply div_le_div_of_nonneg_right hz.1 hT0.le
      linarith
    · have hle : z.re/T ≤ t/T := div_le_div_of_nonneg_right hz.2 hT0.le
      linarith
  have key := hb _ hmem
  have heq : z * DiffTrace.incomplete q ((1:ℂ)+z/(T:ℂ))
      = (T:ℂ) * (((1:ℂ)+z/(T:ℂ) - 1) * DiffTrace.incomplete q ((1:ℂ)+z/(T:ℂ))) := by
    field_simp
  have hnz : ‖z * DiffTrace.incomplete q ((1:ℂ)+z/(T:ℂ))‖
      ≤ T*(C*(q:ℝ)^m*(1+‖(1:ℂ)+z/(T:ℂ)‖^d)) := by
    rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
    exact mul_le_mul_of_nonneg_left key hT0.le
  have hsn : ‖(1:ℂ)+z/(T:ℂ)‖ ≤ 1 + ‖z‖ := by
    have h1 : ‖z/(T:ℂ)‖ = ‖z‖/T := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT0]
    calc ‖(1:ℂ)+z/(T:ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖z/(T:ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖z‖/T := by rw [norm_one,h1]
      _ ≤ 1 + ‖z‖ := by
          have := div_le_self (norm_nonneg z) hT
          linarith
  have hz0' : (0:ℝ) ≤ ‖z‖^d := pow_nonneg (norm_nonneg z) d
  have hshift : (1+‖(1:ℂ)+z/(T:ℂ)‖^d) ≤ (1+2^d)*(1+‖z‖^d) := by
    have h1 : ‖(1:ℂ)+z/(T:ℂ)‖^d ≤ (1+‖z‖)^d :=
      pow_le_pow_left₀ (norm_nonneg _) hsn d
    have h2 := shift_pow (norm_nonneg z) d
    nlinarith
  have hfinal : ‖z * DiffTrace.incomplete q ((1:ℂ)+z/(T:ℂ))‖
      ≤ T*(C*(q:ℝ)^m)*(1+2^d)*(1+‖z‖^d) := by
    refine hnz.trans ?_
    have hmul : C*(q:ℝ)^m*(1+‖(1:ℂ)+z/(T:ℂ)‖^d) ≤ C*(q:ℝ)^m*((1+2^d)*(1+‖z‖^d)) :=
      mul_le_mul_of_nonneg_left hshift hCq
    nlinarith
  rw [DiffTrace.normalized hT0.ne' q hz0,norm_div]
  calc ‖z * DiffTrace.incomplete q ((1:ℂ)+z/(T:ℂ))‖ /
        ‖Exceptions.PairEuler.cQ q.primeFactors * (T:ℂ)‖
      ≤ (T*(C*(q:ℝ)^m)*(1+2^d)*(1+‖z‖^d)) /
        ‖Exceptions.PairEuler.cQ q.primeFactors * (T:ℂ)‖ := by
        apply div_le_div_of_nonneg_right hfinal hY.le
    _ = _ := by ring

end QuadraticTwists.Arithmetic.RankDiagonalGrowth
