import QuadraticTwists.RankDiagonalShift
import QuadraticTwists.DiffTraceLaurent
import Mathlib.Analysis.Complex.Liouville

/-!
# Polynomial growth on a strip, and the Laurent tower

The contour move of §21.1 asks for polynomial growth of the numerator
across the strip.  The numerator carries the Laurent tower of the
stripped zeta function, whose members are built from derivatives, so a
bound on a wider strip has to be carried to the derivatives on a narrower
one.  That is the Cauchy estimate on unit circles, and the tower then
follows by induction on its index.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankStripGrowth
open Complex Set Metric

/-- Polynomial growth on the strip of real parts between `s` and `t`. -/
def growthOn (s t : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc s t → ‖f z‖ ≤ C*(1+‖z‖^d)

/-- A lower power is dominated by one plus a higher power. -/
theorem pow_le_aux {x : ℝ} (hx : 0 ≤ x) {e E : ℕ} (he : e ≤ E) : x^e ≤ 1 + x^E := by
  rcases le_or_lt x 1 with h|h
  · have h1 : x^e ≤ 1 := pow_le_one₀ hx h
    nlinarith [pow_nonneg hx E]
  · have h1 : x^e ≤ x^E := pow_le_pow_right₀ h.le he
    nlinarith [pow_nonneg hx E]

theorem growth_mono {s t s' t' : ℝ} {f : ℂ → ℂ} (h : growthOn s t f)
    (hs : s ≤ s') (ht : t' ≤ t) : growthOn s' t' f := by
  obtain ⟨C,d,hC,hb⟩ := h
  exact ⟨C,d,hC,fun z hz => hb z ⟨hs.trans hz.1,hz.2.trans ht⟩⟩

theorem growth_const {s t : ℝ} (c : ℂ) : growthOn s t (fun _ => c) := by
  refine ⟨‖c‖,0,norm_nonneg _,fun z _ => ?_⟩
  simp only [pow_zero]
  nlinarith [norm_nonneg c]

theorem growth_id {s t : ℝ} : growthOn s t (fun z => z) := by
  refine ⟨1,1,zero_le_one,fun z _ => ?_⟩
  simp only [pow_one,one_mul]
  linarith

theorem growth_add {s t : ℝ} {f g : ℂ → ℂ} (hf : growthOn s t f) (hg : growthOn s t g) :
    growthOn s t (fun z => f z + g z) := by
  obtain ⟨C,d,hC,hb⟩ := hf
  obtain ⟨C',d',hC',hb'⟩ := hg
  refine ⟨2*C+2*C',max d d',by positivity,fun z hz => ?_⟩
  have hz0 : (0:ℝ) ≤ ‖z‖ := norm_nonneg z
  have h1 : ‖z‖^d ≤ 1 + ‖z‖^(max d d') := pow_le_aux hz0 (le_max_left _ _)
  have h2 : ‖z‖^d' ≤ 1 + ‖z‖^(max d d') := pow_le_aux hz0 (le_max_right _ _)
  have h3 : (0:ℝ) ≤ ‖z‖^(max d d') := pow_nonneg hz0 _
  have hf' := hb z hz
  have hg' := hb' z hz
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C*(1+‖z‖^d) + C'*(1+‖z‖^d') := add_le_add hf' hg'
    _ ≤ (2*C+2*C')*(1+‖z‖^(max d d')) := by nlinarith

theorem growth_mul {s t : ℝ} {f g : ℂ → ℂ} (hf : growthOn s t f) (hg : growthOn s t g) :
    growthOn s t (fun z => f z * g z) := by
  obtain ⟨C,d,hC,hb⟩ := hf
  obtain ⟨C',d',hC',hb'⟩ := hg
  refine ⟨4*(C*C'),d+d',by positivity,fun z hz => ?_⟩
  have hz0 : (0:ℝ) ≤ ‖z‖ := norm_nonneg z
  have hsum : ‖z‖^d*‖z‖^d' = ‖z‖^(d+d') := by rw [← pow_add]
  have h1 : ‖z‖^d ≤ 1 + ‖z‖^(d+d') := pow_le_aux hz0 (by omega)
  have h2 : ‖z‖^d' ≤ 1 + ‖z‖^(d+d') := pow_le_aux hz0 (by omega)
  have h3 : (0:ℝ) ≤ ‖z‖^(d+d') := pow_nonneg hz0 _
  have hp : (1+‖z‖^d)*(1+‖z‖^d') ≤ 4*(1+‖z‖^(d+d')) := by nlinarith
  calc ‖f z * g z‖ = ‖f z‖*‖g z‖ := norm_mul _ _
    _ ≤ (C*(1+‖z‖^d))*(C'*(1+‖z‖^d')) :=
        mul_le_mul (hb z hz) (hb' z hz) (norm_nonneg _) (by positivity)
    _ = (C*C')*((1+‖z‖^d)*(1+‖z‖^d')) := by ring
    _ ≤ (C*C')*(4*(1+‖z‖^(d+d'))) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

/-- **The Cauchy estimate carries the growth to the derivative.** -/
theorem deriv_growth {s t : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : growthOn (s-1) (t+1) f) : growthOn s t (deriv f) := by
  obtain ⟨C,d,hC,hb⟩ := h
  refine ⟨C*(1+2^d),d,by positivity,fun z hz => ?_⟩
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

/-- **The Laurent tower grows polynomially on every narrower strip.** -/
theorem lift_growth {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ∀ (b : ℕ) (s t : ℝ), growthOn (s - b) (t + b) G →
      growthOn s t (DiffTrace.lift G b) := by
  intro b
  induction b with
  | zero =>
    intro s t h
    have h0 : growthOn s t G := growth_mono h (by simp) (by simp)
    exact h0
  | succ b ih =>
    intro s t h
    have hb : growthOn (s - b) (t + b) G :=
      growth_mono h (by push_cast; linarith) (by push_cast; linarith)
    have hb' : growthOn ((s-1) - b) ((t+1) + b) G :=
      growth_mono h (by push_cast; linarith) (by push_cast; linarith)
    have h1 : growthOn s t (DiffTrace.lift G b) := ih s t hb
    have h2 : growthOn (s-1) (t+1) (DiffTrace.lift G b) := ih (s-1) (t+1) hb'
    have hdiff : Differentiable ℂ (DiffTrace.lift G b) :=
      fun z => (DiffTrace.lift_analytic (hG.analyticAt z) b).differentiableAt
    have h3 : growthOn s t (deriv (DiffTrace.lift G b)) := deriv_growth hdiff h2
    have hsum := growth_add (growth_mul (growth_const ((b:ℂ)+1)) h1)
      (growth_mul (growth_const (-1)) (growth_mul growth_id h3))
    obtain ⟨C,d,hC,hbd⟩ := hsum
    refine ⟨C,d,hC,fun z hz => ?_⟩
    have hval := hbd z hz
    rw [DiffTrace.lift]
    calc ‖((b:ℂ)+1) * DiffTrace.lift G b z - z * deriv (DiffTrace.lift G b) z‖
        = ‖((b:ℂ)+1) * DiffTrace.lift G b z +
          (-1) * (z * deriv (DiffTrace.lift G b) z)‖ := by ring_nf
      _ ≤ C*(1+‖z‖^d) := hval

/-- Growth on the strip in the form the contour move asks for. -/
theorem stripGrowth_of {a : ℝ} {F : ℂ → ℂ} (ha : a ≤ 2) (h : growthOn a 2 F) :
    DiffTrace.stripGrowth a F := by
  obtain ⟨C,d,hC,hb⟩ := h
  refine ⟨C,d,hC,fun z hz => hb z ?_⟩
  rwa [uIcc_of_ge ha] at hz

end QuadraticTwists.Arithmetic.RankStripGrowth
