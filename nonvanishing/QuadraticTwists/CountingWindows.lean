import QuadraticTwists.WindowSurplus

/-! # Counting measure for simultaneous central logarithms, Theorem 1.2 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability satoTate_openPos satoTate_noAtoms
variable (U : ℕ → Pair) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (T : Transfer.Inputs (fun k => (U k).F)) (D : Ramanujan) (M : MethodOfMoments)
    (hn₁ : CentralNonnegative (Joint.left U)) (hn₂ : CentralNonnegative (Joint.right U))
    (I J : Set ℝ) (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J)

include E H F d hw h₁ h₂ T M hn₁ hn₂ hI hJ hoi hoj

theorem ordinary_surplus (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    let x := fun k => coords P hp D (U k).F
    Moments.Lower (fun k =>
      (∑ i ∈ centralWindow (U k) I J, (1 / ((U k).F.d:ℝ)) * G (x k i)) -
      rate I J * (∑ i, (1 / ((U k).F.d:ℝ)) * G (x k i))) 0 := by
  intro x
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hb (k i) : |G (x k i)| ≤ |C| := by
    rw [abs_of_nonneg (hG _)]
    exact (hC (Set.mem_range_self _)).trans (le_abs_self C)
  suffices hh : Moments.Lower (fun k =>
      (∑ i ∈ centralWindow (U k) I J, G (x k i)) / (U k).F.d -
      rate I J * ((∑ i, G (x k i)) / (U k).F.d)) 0 by
    simpa only [← mul_sum,mul_one,div_eq_inv_mul] using hh
  refine natural_test T (fun k => centralWindow (U k) I J) (fun k i => G (x k i))
    (abs_nonneg C) hb ?_
  intro N
  let Q := P ∪ places N
  have hq : ∀ p ∈ Q, Nat.Prime p :=
    fun p h => (mem_union.mp h).elim (hp p) (places_prime N p)
  let g : Cube Q → ℝ := fun z => G (fun p => z ⟨p.val,mem_union_left _ p.property⟩)
  have hg : Continuous g := hc.comp (continuous_pi fun _ => continuous_apply _)
  let B := fun z => g z * max (cubeObs Q N z) 0
  have ht := harmonic_surplus U E H F d hw h₁ h₂ T D M hn₁ hn₂ I J hI hJ hoi hoj Q hq B
    (hg.mul ((cubeObs_cont Q N).max continuous_const))
    (fun _ => mul_nonneg (hG _) (le_max_right _ _))
  have eq (k i) : density Q hq D B (Joint.left U) k i = raw (U k).F N i * G (x k i) := by
    unfold density B raw
    rw [cubeObs_eval Q hq D H.hecke N subset_union_right]
    change weight (U k).F i * (G (x k i) * max (observable (U k).F N i) 0) = _
    ring
  simpa only [eq] using ht

/-- Both local laws, including the conditional bound within interval boxes. -/
theorem window_laws (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let x := fun k => coords P hp D (U k).F
    let s := fun k => centralWindow (U k) I J
    LocalResult satoTate P (fun _ => 1) x (fun k => weight (U k).F) s (rate I J) ∧
    LocalResult satoTate P (cubeDensity P) x (fun k _ => 1 / ((U k).F.d:ℝ)) s (rate I J) := by
  intro x s
  constructor
  · exact local_result satoTate P _ continuous_const (fun _ => zero_lt_one)
      x _ (fun k i => (T.pos k i).le) s (rate_nonneg I J)
      (harmonic_vertical (Joint.left U) P hp D H.hecke H.first.petersson hw T.pos satoTate satoTate_ortho)
      (harmonic_surplus U E H F d hw h₁ h₂ T D M hn₁ hn₂ I J hI hJ hoi hoj P hp)
  · exact local_result satoTate P _ (density_continuous P hp) (density_pos P hp)
      x _ (fun k _ => by positivity) s (rate_nonneg I J)
      (ordinary_vertical (Joint.left U) P hp D H.hecke H.first.petersson hw T satoTate satoTate_ortho)
      (ordinary_surplus U E H F d hw h₁ h₂ T D M hn₁ hn₂ I J hI hJ hoi hoj P hp)

omit T in
/-- Theorem 1.2 for every fixed finite prime set, with counting probability.
The analytic and arithmetic inputs are hypotheses of the implication. -/
theorem theorem_1_2 (hω : ∀ k i, 0 < weight (U k).F i)
    {L : ∀ k, Fin (U k).F.d → ℝ} {A : ℤ → ℝ}
    (heich : EichlerSelberg (fun k => (U k).F) A)
    (hsym : SymmetricSquare (fun k => (U k).F) L)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z) :
    (∫ z, G z * cubeDensity P z ∂(Measure.pi fun _ : ↥P => satoTate)) *
        (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralWindow (U k) I J,
        (1 / ((U k).F.d:ℝ)) * G (coords P hp D (U k).F i)) atTop := by
  have ht := (window_laws U E H F d hw h₁ h₂
    (from_formulas (Joint.left U) H.first.petersson hw hω heich hsym)
    D M hn₁ hn₂ I J hI hJ hoi hoj P hp).2
  let m := ∫ z, G z * cubeDensity P z ∂(Measure.pi fun _ : ↥P => satoTate)
  let w := fun k (i : Fin (U k).F.d) =>
    (1 / ((U k).F.d:ℝ)) * G (coords P hp D (U k).F i)
  let s := fun k => centralWindow (U k) I J
  have hn (k i) : 0 ≤ w k i := mul_nonneg (by positivity) (hG _)
  have hu : ∀ᶠ k in atTop, ∑ i ∈ s k, w k i ≤ m+1 :=
    ((ht.continuous_limit G hc).eventually_lt_const (lt_add_one m)).mono fun k hk =>
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn k i)).trans hk.le
  have hl : ∀ᶠ k in atTop, 0 ≤ ∑ i ∈ s k, w k i :=
    Eventually.of_forall fun k => sum_nonneg fun i _ => hn k i
  refine le_trans (b := rate I J * m) (le_of_eq ?_)
    ((le_liminf_iff (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_ge hl)).mpr (ht.continuous_lower G hc hG))
  unfold rate m
  ring

end QuadraticTwists.Arithmetic.Joint.Intervals
