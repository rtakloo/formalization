import QuadraticTwists.CentralWindows
import QuadraticTwists.LocalConditions

/-! # Fixed local tests for the central logarithm event in Theorem 1.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical

def rate (I J : Set ℝ) := normalMass I * normalMass J / 10^16

theorem rate_nonneg (I J : Set ℝ) : 0 ≤ rate I J := by
  have h (A : Set ℝ) : 0 ≤ normalMass A :=
    div_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  exact div_nonneg (mul_nonneg (h I) (h J)) (by norm_num)

theorem surplus_of_liminf {x y : ℕ → ℝ} {ρ m : ℝ}
    (hx : ∀ k, 0 ≤ x k) (hxy : ∀ k, x k ≤ y k) (ht : Tendsto y atTop (𝓝 m))
    (hl : ρ*m ≤ liminf x atTop) :
    Moments.Lower (fun k => x k - ρ*y k) 0 := by
  have hu : ∀ᶠ k in atTop, x k ≤ m+1 :=
    (ht.eventually_lt_const (lt_add_one m)).mono fun k hk => (hxy k).trans hk.le
  have h := (le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall hx))).mp hl
  intro p hp
  filter_upwards [h (ρ*m+p/2) (by linarith),
    (ht.const_mul ρ).eventually_lt_const (show ρ*m < ρ*m-p/2 by linarith)] with k hk hk'
  linarith

/-- A continuous function of the local coordinates realizes the square-index
observable exactly, even if some of its primes occur in the original test. -/
def cubeObs (Q : Finset ℕ) (N : ℕ) (z : Cube Q) :=
  ∑ m ∈ range N, u m * basis ((m+1)^2) z

theorem cubeObs_cont (Q : Finset ℕ) (N : ℕ) : Continuous (cubeObs Q N) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (basis_continuous Q _)

theorem cubeObs_eval (Q : Finset ℕ) (hq : ∀ p ∈ Q, Nat.Prime p)
    (D : Ramanujan) (H : SecondStart.Hecke) (N : ℕ) (hs : places N ⊆ Q)
    (X : Population) (i : Fin X.d) :
    cubeObs Q N (coords Q hq D X i) = observable X N i := by
  apply sum_congr rfl
  intro m hm
  have hr := local_square N hm
  exact congrArg (fun z => u m * z) (basis_coords Q hq D H
    (r := (m+1)^2) ⟨hr.1,fun p hp hd => hs (hr.2 p hp hd)⟩ X i)

variable (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (T : Transfer.Inputs (fun k => (U k).F)) (D : Ramanujan) (M : MethodOfMoments)
    (hn₁ : CentralNonnegative (Joint.left U)) (hn₂ : CentralNonnegative (Joint.right U))
    (I J : Set ℝ) (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J)

include E H F d hw h₁ h₂ T M hn₁ hn₂ hI hJ hoi hoj

theorem harmonic_surplus (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    Moments.Lower (fun k =>
      (∑ i ∈ centralWindow (U k) I J, density P hp D G (Joint.left U) k i) -
      rate I J * (∑ i, density P hp D G (Joint.left U) k i)) 0 := by
  let Q := P ∪ ((U 0).D₁.q.primeFactors ∪ (U 0).D₂.q.primeFactors)
  have hs : P ⊆ Q := subset_union_left
  have hq : ∀ p ∈ Q, Nat.Prime p := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact hp p h
    rcases mem_union.mp h with h|h <;> exact (Nat.mem_primeFactors.mp h).1
  have hf (k) : forbidden (first (U k)) Q = Q := by
    rw [forbidden_eq]
    change Q ∪ (U k).D₁.q.primeFactors = Q
    rw [h₁]
    exact union_eq_left.mpr (subset_union_left.trans subset_union_right)
  have hg (k) : forbidden (second (U k)) Q = Q := by
    rw [forbidden_eq]
    change Q ∪ (U k).D₂.q.primeFactors = Q
    rw [h₂]
    exact union_eq_left.mpr (subset_union_right.trans subset_union_right)
  let g : Cube Q → ℝ := fun z => G (fun p => z ⟨p.val,hs p.property⟩)
  have hcg : Continuous g := hc.comp (continuous_pi fun _ => continuous_apply _)
  have hl := harmonic_windows U Q E H F d hq hw h₁ h₂ hf hg T.pos D g hcg
    (fun _ => hG _) M hn₁ hn₂ I J hI hJ hoi hoj
  letI := satoTate_probability
  have ht := harmonic_vertical (Joint.left U) Q hq D H.hecke H.first.petersson hw T.pos
    satoTate satoTate_ortho g hcg
  simp only [mul_one] at ht
  have hn (k i) : 0 ≤ density Q hq D g (Joint.left U) k i := mul_nonneg (T.pos k i).le (hG _)
  refine surplus_of_liminf (fun k => sum_nonneg fun i _ => hn k i)
    (fun k => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn k i)) ht ?_
  refine le_trans (le_of_eq ?_) hl
  unfold rate localMass
  ring

end QuadraticTwists.Arithmetic.Joint.Intervals
