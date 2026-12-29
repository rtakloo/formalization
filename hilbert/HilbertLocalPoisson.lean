import HilbertUniformPhase
import HilbertProductIntegral

/-! §27. Fourier estimates using only local phase smoothness.
The lattice identity is an input with frequencies in radians. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open Finset MeasureTheory Phase Set
open scoped ContDiff
variable {V α : Type*} [Fintype V] {L C : V → ℝ} {b : ℕ}

structure LocalAxis (l c : ℝ) (order : ℕ) where
  p : ℝ → ℝ
  f : ℝ → ℂ
  compact : HasCompactSupport f
  smooth : ContDiff ℝ ∞ f
  regular : ∀ s ∈ tsupport f, ContDiffAt ℝ ∞ p s
  basic : (∫ s, ‖f s‖) ≤ c
  zero : 1 < l → ‖osc p f‖ ≤ c/l
  last : (∫ s, ‖iteratedDeriv order (wave p * f) s‖) ≤ c*l^order

def shiftedAxis {x h j U W k c : ℝ} {f : ℝ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hu : 0 < U) (hw : 0 < W)
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, x+t*h+u*j ∈ Icc (U/4) (4*U))
    (hy : ∀ s ∈ tsupport f, ∀ t ∈ Icc (0:ℝ) 1, W*s-t*h ∈ Icc (W/4) (4*W))
    (h0 : (∫ s, ‖f s‖) ≤ c)
    (h1 : ((∫ s, ‖deriv f s‖) + ∫ s, ‖f s‖) * 12582912 ≤ c)
    (hb : (∫ s, ‖iteratedDeriv b (wave (fun v => k * diff phase h j x (W*v)) * f) s‖) ≤
      c*(max 1 (scale k h j U W))^b) : LocalAxis (max 1 (scale k h j U W)) c b where
  p v := k * diff phase h j x (W*v)
  f := f
  compact := hc
  smooth := hf
  regular s hs := smooth_shift k smooth_phase hu hw hx (hy s hs)
  basic := h0
  last := hb
  zero := by
    intro hl
    have hp : 1 < scale k h j U W := (lt_max_iff.mp hl).resolve_left (lt_irrefl _)
    rw [max_eq_right hp.le]
    apply (box_parts hc (by simpa using contDiff_infty.mp hf 1) hu hw hx hy
      (zero_lt_one.trans hp)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (zero_le_one.trans hp.le)

def localCoeff {l c : ℝ} (a : LocalAxis l c b) (q : ℝ) :=
  osc (fun x => q*x) (wave a.p * a.f)

theorem local_basic {l c : ℝ} (a : LocalAxis l c b) (q : ℝ) : ‖localCoeff a q‖ ≤ c := by
  apply (trivial_bound _ _).trans
  simp only [Pi.mul_apply,norm_mul,wave_norm,one_mul]
  exact a.basic

theorem local_zero {l c : ℝ} (a : LocalAxis l c b) (hl : 1 ≤ l) : ‖localCoeff a 0‖ ≤ c/l := by
  rcases hl.eq_or_lt with h | h
  · simpa [← h] using local_basic a 0
  have he : localCoeff a 0 = osc a.p a.f := by simp [localCoeff,osc,wave]
  rw [he]
  exact a.zero h

theorem local_decay (a : ∀ j, LocalAxis (L j) (C j) b) (hc : ∀ j, 0 ≤ C j)
    (q : V → ℝ) (j : V) :
    ‖∏ i, localCoeff (a i) (q i)‖ * |q j|^b ≤ (∏ i, C i) * L j^b := by
  classical
  rw [norm_prod, ← prod_erase_mul _ _ (mem_univ j),
    ← prod_erase_mul _ C (mem_univ j), mul_assoc, mul_assoc]
  apply mul_le_mul (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => local_basic (a i) (q i))) _ (by positivity) (prod_nonneg fun i _ => hc i)
  exact (localized_tower (a j).compact (a j).smooth (a j).regular (q j) b).trans (a j).last

/-- The frequencies X are in radians. The nonnegative scale R includes
the Jacobian and covolume of the chosen lattice measure. -/
theorem local_poisson [DecidableEq V] (v : V) (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) (X : α → V → ℝ) (total : ℂ) {R D c : ℝ}
    (hr : 0 ≤ R) (hd : 0 < D) (hc : 0 < c) (hC : ∀ j, 0 ≤ C j)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 1 ≤ L j) (hb : Fintype.card V+1 ≤ b)
    (cap : D^Fintype.card V * (∏ j, L j) < c * ∏ j, W j)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |X x j-X y j|)
    (hn : ∀ x, c ≤ ∏ j, |X x j|)
    (eq : total = (R:ℂ) * (∏ j, localCoeff (a j) 0) +
      ∑' x, (R:ℂ) * ∏ j, localCoeff (a j) (X x j * W j)) :
    ‖total‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)/D^b) := by
  have hA := mul_nonneg hr (prod_nonneg (s := univ) (f := C) fun i _ => hC i)
  refine (Boxes.poisson_bound v W L X _ total _ hd hA hc hw
    (fun i => lt_of_lt_of_le zero_lt_one (hl i)) hb cap sep hn ?_ ?_ eq).2
  · intro x j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr
    simpa only [abs_mul, abs_of_pos (hw j)] using local_decay a hC (fun i => X x i * W i) j
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      norm_prod,mul_div_assoc,← prod_div_distrib]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => local_zero (a i) (hl i))) hr

end QuadraticTwists.Hilbert.Oscillation
