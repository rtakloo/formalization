import HilbertTilt
import QuadraticTwists.TaperInversion

/-! §28. Fourier inversion is used only in the finite comparison law.
All squarefree selections are indexed by subsets of prime ideals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Primes
open Finset Real MeasureTheory QuadraticTwists.Typical QuadraticTwists.Squarefree
open scoped ContDiff
variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} (M : Model P n)

def amplitude (i : Fin n) (j : P) := (2-M.p j*(M.a j*M.T j i))/(M.p j-1)
def row (i : Fin n) (d : Divisor P) := ∏ j, if d j then amplitude M i j else 1
def euler (X : ℝ) (i : Fin n) (u : ℝ) :=
  ∏ j, (1 + rotation X u (M.p j) * (amplitude M i j : ℂ))
def smooth (X : ℝ) (w : ℝ → ℝ) (i : Fin n) :=
  ∑ m : Divisor P, coeff M.p (fun d => w (log (index M.p d)/log X)) m *
    ∏ j, if m j then M.a j*M.T j i else 1

omit [DecidableEq P] in
theorem rotate (d : Divisor P) (X u : ℝ) :
    ∏ j, (if d j then rotation X u (M.p j) else 1) =
      rotation X u (index M.p d) := by
  have hn (j : P) (_ : j ∈ univ) : (if d j then M.p j else 1) ≠ 0 := by
    split
    · linarith [M.size j]
    exact one_ne_zero
  rw [index,rotation,Real.log_prod _ _ hn,Finset.sum_div,Finset.mul_sum,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro j _
  split <;> simp [rotation]

theorem expand (X u : ℝ) (i : Fin n) :
    euler M X i u = ∑ d : Divisor P, rotation X u (index M.p d) * (row M i d : ℂ) := by
  let f : P → Bool → ℂ := fun j b => (if b then rotation X u (M.p j) else 1) *
    ((if b then amplitude M i j else 1 : ℝ):ℂ)
  have he : euler M X i u = ∏ j, ∑ b, f j b := by
    unfold euler
    apply prod_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp [f,add_comm]
  rw [he,Fintype.prod_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [f,prod_mul_distrib,rotate,row,Complex.ofReal_prod]

theorem invert (X : ℝ) (w : ℝ → ℝ) (i : Fin n) {g : ℝ → ℂ} (hg : Integrable g)
    (hw : ∀ t : ℝ, (w t : ℂ) = ∫ u : ℝ, g u * Complex.exp ((↑(u*t) : ℂ) * Complex.I)) :
    Integrable (fun u => g u * euler M X i u) ∧
      (smooth M X w i : ℂ) = ∫ u, g u * euler M X i u := by
  have hd (d : Divisor P) (_ : d ∈ univ) :
      Integrable (fun u => g u * rotation X u (index M.p d) * (row M i d:ℂ)) :=
    (Fourier.rotation_integrable hg _ _).mul_const _
  simp_rw [expand,Finset.mul_sum,← mul_assoc]
  refine ⟨integrable_finset_sum _ hd,?_⟩
  unfold smooth
  rw [integral_finset_sum _ hd,polynomial M.p _ (fun j => M.a j*M.T j i),Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [integral_mul_const,Complex.ofReal_mul,hw]
  rfl

/-- Uniform in the number and norms of the places and in the quadrature
size. The constant depends only on the smooth profile and prime estimates. -/
theorem model_typical (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Type} [Fintype Q] [DecidableEq Q] {m : ℕ}
      (N : Model Q m) (r : Finset Q) (X R : ℝ) (J : ℕ),
      1 ≤ R → 2*R ≤ J → mass N univ ≤ R+A → mass N (univ \ r) ≤ 4*log R+A →
      remainder N univ ≤ A →
      N.μ.avg (fun i => (smooth N X w i * amp J (short N r i))^2) ≤
        C * exp (3*R) * R^8 := by
  obtain ⟨g,hg,hw⟩ := inversion w hd hc
  refine ⟨((∫ u, ‖g u‖)^2+1)*(2*exp (12*A)),by positivity,?_⟩
  intro Q _ _ m N r X R J hr hj hs hu he
  have h (u : ℝ) : N.μ.avg (fun i => (amp J (short N r i))^2 * ‖euler N X i u‖^2) ≤
      2*exp (12*A)*exp (3*R)*R^8 := by
    have h₀ := tilt_bound N (subset_univ r) (fun j => rotation X u (N.p j))
      (fun _ _ => Complex.norm_exp_ofReal_mul_I _) hr ha hj hs hu he
    simpa only [euler,norm_prod,← prod_pow,square,localSquare,amplitude] using h₀
  have H := Fourier.weighted hg N.μ (fun i => amp J (short N r i)^2)
    (smooth N X w) (euler N X) (fun _ => sq_nonneg _)
    (fun i => (invert N X w i hg hw).1) (fun i => (invert N X w i hg hw).2) h
  simp only [mul_pow,mul_comm (smooth N X w _ ^ 2),mul_assoc] at H ⊢
  exact H

end QuadraticTwists.Hilbert.Primes
