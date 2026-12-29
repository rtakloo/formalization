import HilbertArchLattice
import Mathlib.MeasureTheory.Integral.Pi

/-! §27. Start with the ordinary full Poisson identity, in cycles.
Factor the Euclidean transform and separate the origin. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open Real MeasureTheory Finset
variable {V : Type} [Fintype V] {L C : V → ℝ} {b : ℕ}

def packet (a : ∀ j, LocalAxis (L j) (C j) b) (W w : V → ℝ) :=
  ∏ j, (wave (a j).p * (a j).f) (w j/W j)

def transform (f : (V → ℝ) → ℂ) (ξ : V → ℝ) :=
  ∫ w : V → ℝ, Complex.exp ((↑(-2*π*(∑ j, ξ j*w j)) : ℂ)*Complex.I) * f w

theorem transform_packet (a : ∀ j, LocalAxis (L j) (C j) b) (W ξ : V → ℝ) :
    transform (packet a W) ξ = ∏ j, fourierAxis (a j) (W j) (ξ j) := by
  let g := fun j (x : ℝ) => Complex.exp ((↑(-2*π*ξ j*x):ℂ)*Complex.I) *
    (wave (a j).p * (a j).f) (x/W j)
  refine Eq.trans ?_ (integral_fintype_prod_eq_prod V (E := fun _ => ℝ) g)
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  unfold g packet
  dsimp only
  rw [prod_mul_distrib,← Complex.exp_sum,← sum_mul,← Complex.ofReal_sum,mul_sum]
  simp only [mul_assoc]

theorem split_poisson {G : Type} [Zero G] (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) (ξ : G → V → ℝ) (hξ : ξ 0 = 0) (cov : ℝ) (total : ℂ)
    (h : HasSum (fun x => transform (packet a W) (ξ x) / (cov:ℂ)) total) :
    total = (∏ j, fourierAxis (a j) (W j) 0)/(cov:ℂ) +
      ∑' x : {x : G // x ≠ 0}, (∏ j, fourierAxis (a j) (W j) (ξ x j))/(cov:ℂ) := by
  classical
  simp_rw [transform_packet] at h
  rw [← h.tsum_eq,h.summable.tsum_eq_add_tsum_ite 0,hξ]
  congr 1
  refine Eq.trans ?_ ( _root_.tsum_subtype {x : G | x ≠ 0} (fun x => (∏ j, fourierAxis (a j) (W j) (ξ x j))/(cov:ℂ))).symm
  apply tsum_congr
  intro x
  by_cases hx : x = 0 <;> simp [Set.indicator,hx]

end QuadraticTwists.Hilbert.Oscillation
