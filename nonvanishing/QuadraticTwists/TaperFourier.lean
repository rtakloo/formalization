import QuadraticTwists.TypicalBase

/-! # Fourier expansion of a tapered mollifier and its weighted second moment

First prove the finite weighted estimate by duality, then expand the
Euler product and integrate each term at its exact logarithmic index. -/
noncomputable section
namespace QuadraticTwists.Typical
open Finset Real MeasureTheory Arithmetic Arithmetic.Sieve Squarefree
open scoped ContDiff

def Inversion : Prop :=
  ∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ t : ℝ, (w t : ℂ) =
      ∫ u : ℝ, g u * Complex.exp ((↑(u*t) : ℂ) * Complex.I)

namespace Fourier

variable {n : ℕ} {g : ℝ → ℂ}

theorem dual (μ : Law n) (W T : Fin n → ℝ) (Z : Fin n → ℂ)
    (hW : ∀ i, 0 ≤ W i) {M : ℝ} (hm : μ.avg (fun i => W i * ‖Z i‖^2) ≤ M) :
    ‖∑ i, ((μ.w i * W i * T i : ℝ):ℂ) * Z i‖ ≤
      √(μ.avg (fun i => W i * T i ^ 2) * M) := by
  apply (norm_sum_le _ _).trans
  refine Real.le_sqrt_of_sq_le ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (mul_nonneg (hW i) (sq_nonneg _))))
  unfold Law.avg
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (μ.nonneg i) (mul_nonneg (hW i) (sq_nonneg _))
  · exact fun i _ => mul_nonneg (μ.nonneg i) (mul_nonneg (hW i) (sq_nonneg _))
  · intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem invert_sum (μ : Law n) (W T : Fin n → ℝ) (Z : Fin n → ℝ → ℂ)
    (hi : ∀ i, Integrable (fun u => g u * Z i u))
    (hT : ∀ i, (T i : ℂ) = ∫ u, g u * Z i u) :
    (μ.avg (fun i => W i * T i ^ 2) : ℂ) =
      ∫ u, g u * ∑ i, ((μ.w i * W i * T i : ℝ):ℂ) * Z i u := by
  let c := fun i => ((μ.w i * W i * T i : ℝ):ℂ)
  have hs (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun u => g u * (c i * Z i u)) := by
    simp_rw [mul_left_comm _ (c i)]
    exact (hi i).const_mul _
  simp_rw [Finset.mul_sum]
  rw [Law.avg,Complex.ofReal_sum,integral_finset_sum univ hs]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm _ (c i),integral_const_mul,← hT]
  unfold c
  push_cast
  ring

theorem weighted (hg : Integrable g) (μ : Law n) (W T : Fin n → ℝ) (Z : Fin n → ℝ → ℂ)
    (hW : ∀ i, 0 ≤ W i) {M : ℝ}
    (hi : ∀ i, Integrable (fun u => g u * Z i u))
    (hT : ∀ i, (T i : ℂ) = ∫ u, g u * Z i u)
    (hm : ∀ u, μ.avg (fun i => W i * ‖Z i u‖^2) ≤ M) :
    μ.avg (fun i => W i * T i ^ 2) ≤ ((∫ u, ‖g u‖)^2 + 1) * M := by
  let X := μ.avg (fun i => W i * T i ^ 2)
  let L := ∫ u, ‖g u‖
  have hx : 0 ≤ X :=
    sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (mul_nonneg (hW i) (sq_nonneg _))
  have hp : 0 ≤ M := le_trans
    (sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (mul_nonneg (hW i) (sq_nonneg _))) (hm 0)
  have h : X ≤ L * √(X*M) := by
    conv_lhs =>
      rw [← abs_of_nonneg hx,← Real.norm_eq_abs,← Complex.norm_real]
      rw [show (X:ℂ) = _ from invert_sum μ W T Z hi hT]
    apply (norm_integral_le_of_norm_le (hg.norm.mul_const (√(X*M)))
      (Filter.Eventually.of_forall fun u => ?_)).trans_eq
    · rw [integral_mul_const]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (dual μ W T (fun i => Z i u) hW (hm u)) (norm_nonneg _)
  have hs := pow_le_pow_left₀ hx h 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hx hp)] at hs
  change X ≤ (L^2+1)*M
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_left _ h0
  nlinarith [mul_nonneg hx hp]

def amplitude (B : Box) (l : ℕ → ℝ) (p : B.Place) :=
  (2 - B.p p * (alpha B.J.D p.val * l p.val))/(B.p p-1)

def coeffAt (B : Box) (l : ℕ → ℝ) (d : Divisor B.Place) :=
  ∏ p : B.Place, if d p then amplitude B l p else 1

theorem rotations (B : Box) (d : Divisor B.Place) (u : ℝ) :
    ∏ p : B.Place, (if d p then rotation B.X u (B.p p) else 1) =
      rotation B.X u (index B.p d) := by
  have h (p : B.Place) (_ : p ∈ univ) : (if d p then B.p p else 1) ≠ 0 := by
    split
    · exact (zero_lt_one.trans (B.prime_gt p)).ne'
    · exact one_ne_zero
  rw [index,rotation,Real.log_prod _ _ h,Finset.sum_div,Finset.mul_sum,Complex.ofReal_sum,
    Finset.sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro p _
  split <;> simp [rotation]

theorem expansion (B : Box) (u : ℝ) (l : ℕ → ℝ) :
    euler B u l = ∑ d : Divisor B.Place,
      rotation B.X u (index B.p d) * (coeffAt B l d:ℂ) := by
  let F : B.Place → Bool → ℂ := fun p b =>
    (if b then rotation B.X u (B.p p) else 1) *
      ((if b then amplitude B l p else 1 : ℝ):ℂ)
  have hp : euler B u l = ∏ p, ∑ b, F p b := by
    unfold euler
    apply prod_congr rfl
    intro p _
    rw [Fintype.sum_bool]
    simp only [F,amplitude,if_true,Bool.false_eq_true,if_false,Complex.ofReal_one,one_mul,add_comm]
  rw [hp,Fintype.prod_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [F,prod_mul_distrib,rotations,coeffAt,Complex.ofReal_prod]

theorem profile_eq (B : Box) (hx : 1 < B.X)
    (w : ℝ → ℝ) (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) (d : Divisor B.Place) :
    profileOf B w d = w (log (index B.p d)/log B.X) := by
  unfold profileOf cut
  split
  · exact one_mul _
  · rename_i h
    have hl := log_le_log (zero_lt_one.trans hx) (not_le.mp h).le
    rw [hs _ ((one_le_div (log_pos hx)).mpr hl),mul_zero]

theorem tapered_eq (B : Box) (hx : 1 < B.X)
    (w : ℝ → ℝ) (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) (l : ℕ → ℝ) :
    taperedOf B w l = ∑ d : Divisor B.Place,
      w (log (index B.p d)/log B.X) * coeffAt B l d := by
  unfold taperedOf
  rw [polynomial B.p (profileOf B w) (fun p => alpha B.J.D p.val * l p.val)]
  simp only [profile_eq B hx w hs,coeffAt,amplitude]

theorem rotation_integrable (hg : Integrable g) (X x : ℝ) :
    Integrable (fun u => g u * rotation X u x) := by
  have hc : Continuous (fun u => rotation X u x) := by unfold rotation; fun_prop
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun u => by
    rw [Pi.mul_apply,norm_mul,rotation,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem integral_eq (B : Box) (hx : 1 < B.X)
    (w : ℝ → ℝ) (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) (l : ℕ → ℝ)
    (hg : Integrable g) (hw : ∀ t : ℝ, (w t : ℂ) =
      ∫ u : ℝ, g u * Complex.exp ((↑(u*t) : ℂ) * Complex.I)) :
    Integrable (fun u => g u * euler B u l) ∧
    (taperedOf B w l : ℂ) = ∫ u, g u * euler B u l := by
  have hd (d : Divisor B.Place) (_ : d ∈ univ) :
      Integrable (fun u => g u * rotation B.X u (index B.p d) * (coeffAt B l d:ℂ)) :=
    (rotation_integrable hg _ _).mul_const _
  simp_rw [expansion,Finset.mul_sum,← mul_assoc]
  refine ⟨integrable_finset_sum _ hd,?_⟩
  rw [integral_finset_sum _ hd,tapered_eq B hx w hs,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [integral_mul_const,Complex.ofReal_mul,hw]
  rfl

theorem taper_compact (j : ℕ) : HasCompactSupport (taper j) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
  intro t ht
  refine ⟨le_of_not_gt fun h => ht (taper_support j t (Or.inl h.le)),
    le_of_not_gt fun h => ht (taper_support j t (Or.inr h.le))⟩

end Fourier

/-- The bound only depends on the taper. No independence of the law or
assumption about the signs of the Hecke variables is needed here. -/
theorem transfer_for (H : Inversion) (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (hs : ∀ t : ℝ, 1 ≤ t → w t = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Sieve.Box), 1 < B.X →
      ∀ {n : ℕ} (μ : Law n) (l : Fin n → ℕ → ℝ) (W : Fin n → ℝ) (M : ℝ),
      (∀ i, 0 ≤ W i) → (∀ u : ℝ, μ.avg (fun i => W i * ‖euler B u (l i)‖^2) ≤ M) →
      μ.avg (fun i => W i * (taperedOf B w (l i))^2) ≤ C * M := by
  obtain ⟨g,hg,hw⟩ := H w hd hc
  refine ⟨(∫ u, ‖g u‖)^2+1,by positivity,?_⟩
  intro B hx n μ l W M hW hm
  exact Fourier.weighted hg μ W (fun i => taperedOf B w (l i))
    (fun i u => euler B u (l i)) hW
    (fun i => (Fourier.integral_eq B hx w hs (l i) hg hw).1)
    (fun i => (Fourier.integral_eq B hx w hs (l i) hg hw).2) hm

theorem transfer (H : Inversion) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Sieve.Box), 1 < B.X →
      ∀ {n : ℕ} (μ : Law n) (l : Fin n → ℕ → ℝ) (W : Fin n → ℝ) (M : ℝ),
      (∀ i, 0 ≤ W i) → (∀ u : ℝ, μ.avg (fun i => W i * ‖euler B u (l i)‖^2) ≤ M) →
      μ.avg (fun i => W i * (tapered B j (l i))^2) ≤ C * M :=
  transfer_for H (taper j) (taper_smooth j) (Fourier.taper_compact j)
    (fun t ht => taper_support j t (Or.inr ht))

end QuadraticTwists.Typical
