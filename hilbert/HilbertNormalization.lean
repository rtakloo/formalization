import Mathlib.Data.Real.Pi.Bounds
import HilbertUniformAxis
import HilbertPowerSaving
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! §27. Poisson with the character exp(-2πi ξw), ordinary Lebesgue
measure and the covolume of the embedded lattice. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory Finset Real
variable {V α : Type*} [Fintype V] {L C : V → ℝ} {b : ℕ}

def fourierAxis {l c : ℝ} (a : LocalAxis l c b) (W ξ : ℝ) :=
  ∫ w : ℝ, Complex.exp ((↑(-2*π*ξ*w) : ℂ)*Complex.I) * (wave a.p * a.f) (w/W)

theorem fourier_scale {l c W : ℝ} (a : LocalAxis l c b) (hw : 0 < W) (ξ : ℝ) :
    fourierAxis a W ξ = (W:ℂ)*localCoeff a (-2*π*ξ*W) := by
  have h := Measure.integral_comp_div
    (fun s : ℝ => wave (fun x => -2*π*ξ*W*x) s * (wave a.p * a.f) s) W
  rw [abs_of_pos hw,Complex.real_smul] at h
  apply Eq.trans _ h
  unfold fourierAxis
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have he : -2*π*ξ*W*(w/W) = -2*π*ξ*w := by field_simp; ring
  simp only [wave,he]

theorem tensor_scale (a : ∀ j, LocalAxis (L j) (C j) b) (W ξ : V → ℝ)
    (hw : ∀ j, 0 < W j) (cov : ℝ) :
    (∏ j, fourierAxis (a j) (W j) (ξ j)) / (cov:ℂ) =
      (↑((∏ j, W j)/cov):ℂ) * ∏ j, localCoeff (a j) (-2*π*ξ j*W j) := by
  simp_rw [fourier_scale _ (hw _)]
  rw [prod_mul_distrib,Complex.ofReal_div,Complex.ofReal_prod]
  ring

theorem radian_norm (ξ : V → ℝ) : (∏ j, |ξ j|) ≤ ∏ j, |-2*π*ξ j| := by
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by
    rw [abs_of_neg (by have := pi_pos; linarith : -2*π < 0)]
    linarith [pi_gt_three])

theorem normalized_poisson [DecidableEq V] (v : V) (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) (ξ : α → V → ℝ) (total : ℂ) {cov K τ B c : ℝ}
    (hr : 0 < cov) (hk : 1 ≤ K) (hc : 0 < c) (hC : ∀ j, 0 ≤ C j)
    (hw : ∀ j, 0 < W j) (hl : ∀ j, 1 ≤ L j) (hb : Fintype.card V+1 ≤ b)
    (cap : K^τ * (∏ j, L j) ≤ ∏ j, W j)
    (small : 1 < c*K^(τ/2:ℝ)) (order : B ≤ τ/(2*Fintype.card V) * b)
    (sep : ∀ x y, x ≠ y → c ≤ ∏ j, |ξ x j-ξ y j|)
    (hn : ∀ x, c ≤ ∏ j, |ξ x j|)
    (eq : total = (∏ j, fourierAxis (a j) (W j) 0)/(cov:ℂ) +
      ∑' x, (∏ j, fourierAxis (a j) (W j) (ξ x j))/(cov:ℂ)) :
    let R := (∏ j, W j)/cov
    ‖total‖ ≤ R*(∏ j, C j)/(∏ j, L j) +
      2 * ((4:ℝ)^Fintype.card V+1) * (R*(∏ j, C j)*K^(-B)) := by
  apply poisson_saving v a W (fun x j => -2*π*ξ x j) total
    (div_nonneg (prod_nonneg fun j _ => (hw j).le) hr.le) hk hc hC hw hl hb cap small order
  · intro x y h
    simpa only [mul_sub] using (sep x y h).trans (radian_norm (fun j => ξ x j-ξ y j))
  · exact fun x => (hn x).trans (radian_norm (ξ x))
  rw [eq,tensor_scale a W (fun _ => 0) hw]
  simp only [tensor_scale a W _ hw,mul_zero,zero_mul]

end QuadraticTwists.Hilbert.Oscillation
