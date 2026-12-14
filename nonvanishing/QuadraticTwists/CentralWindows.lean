import QuadraticTwists.LogWindow
import QuadraticTwists.CentralRays

/-! # Simultaneous central logarithms in open rectangles (§17) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical

def centralWindow (R : Pair) (I J : Set ℝ) :=
  univ.filter fun i => R.X.central i ≠ 0 ∧ centralLog (first R) i ∈ I ∧
    R.Y.central i ≠ 0 ∧ centralLog (second R) i ∈ J

def bad (J : ℕ → Instance) (P : Finset ℕ) (a ξ b : ℝ) (k : ℕ) :=
  lowerEvent J P a ξ b k ∪ upperEvent J P ξ k

theorem bad_limit (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ} (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ k, forbidden (J k) P = P)
    (ha : 0 < a) (ha' : a < 1/3) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Transfer.Ramanujan)
    (hn : CentralNonnegative J) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b) :
    Tendsto (fun k => ∑ i ∈ bad J P a ξ b k, weight (J k).F i) atTop (𝓝 0) := by
  have he := loglo J P E H F hp hP ha ha' hw hd hs hω D hξ hb
  have hj := loghi J P E H.first H.hecke hP hw hd hs hω D hn hξ
  have ht := he.add hj
  rw [add_zero] at ht
  refine squeeze_zero (fun k => sum_nonneg fun i _ => (hω k i).le) ?_ ht
  intro k
  exact (le_add_of_nonneg_right (sum_nonneg (s := lowerEvent J P a ξ b k ∩ upperEvent J P ξ k)
    (fun i _ => (hω k i).le))).trans_eq (sum_union_inter (f := weight (J k).F))

theorem window_pass (J : ℕ → Instance) (P : Finset ℕ) (k : ℕ) (i : Fin (J k).F.d)
    {a ξ b : ℝ} {I : Set ℝ} (hi : I.OrdConnected)
    (hs : ShortGaussian.Z J P (J 0).D k i ∈ Gaussian.inset I ξ)
    (hv : b ≤ |(box (J k) P a).value i|) (he : i ∉ bad J P a ξ b k) :
    (J k).X.central i ≠ 0 ∧ centralLog (J k) i ∈ I := by
  have h : ¬ ((J k).X.central i = 0 ∨ centralLog (J k) i < ShortGaussian.Z J P (J 0).D k i - ξ) :=
    fun hh => he (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,hh⟩))
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  refine ⟨h₁,hi.out hs.1 hs.2 ⟨le_of_not_gt h₂,le_of_not_gt ?_⟩⟩
  exact fun h' => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₁,h'⟩))

variable (U : ℕ → Pair) (P : Finset ℕ)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P)
    (hω : ∀ k t, 0 < weight (U k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)

include E H F d hp hw h₁ h₂ hf hg hω D hc hG M

/-- Harmonic measure, with an arbitrary nonnegative continuous local test.
Each central value is required to be nonzero. -/
theorem harmonic_windows (hn₁ : CentralNonnegative (Joint.left U))
    (hn₂ : CentralNonnegative (Joint.right U)) (I J : Set ℝ)
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J) :
    localMass P G * (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralWindow (U k) I J, density P hp D G (Joint.left U) k i) atTop := by
  let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
  let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
  let ρ := density P hp D G (Joint.left U)
  let ω := fun k => weight (U k).F
  let T := fun k => centralWindow (U k) I J
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hn (k i) : 0 ≤ ρ k i := mul_nonneg (hω k i).le (hG _)
  have hb (k i) : ρ k i ≤ C * ω k i := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (hω k i).le
  letI := satoTate_probability
  have ht := harmonic_vertical (Joint.left U) P hp D H.hecke H.first.petersson hw hω
    satoTate satoTate_ortho G hc
  simp only [mul_one] at ht
  have hu : ∀ᶠ k in atTop, ∑ i, ρ k i ≤ localMass P G + 1 :=
    (ht.eventually_lt_const (lt_add_one (localMass P G))).mono fun _ h => h.le
  apply le_of_tendsto ((((normal_inset hI hoi).mul (normal_inset hJ hoj)).const_mul (localMass P G)).div_const (10^16))
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  change 0 < ξ at hξ
  obtain ⟨L,hL,hz⟩ := joint_cutoff U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M
    (inset I ξ) (inset J ξ) (inset_connected hI ξ) (inset_connected hJ ξ)
  apply hz.trans
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with b hcut
  change 0 < b at hcut
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ < 1/3 := by norm_num [θ]
  have he := bad_limit (Joint.left U) P E H F hp hf hθ hθ' hw h₁
    (Eventually.of_forall fun k => (U k).admissible₁) hω D hn₁ hξ hcut
  have hj := bad_limit (Joint.right U) P E H F hp hg hθ hθ' hw h₂
    (Eventually.of_forall fun k => (U k).admissible₂) hω D hn₂ hξ hcut
  let A := fun k => Gaussian.window x y (inset I ξ) (inset J ξ) k ∩
    (univ.filter fun i => b ≤ min |LeftV U P k i| |RightV U P k i|)
  refine loss_liminf (n := fun k => (U k).F.d) ρ ω A T (bad (Joint.left U) P θ ξ b)
    (bad (Joint.right U) P θ ξ b) hn hb hu he hj ?_
  intro k i hi
  obtain ⟨hw',hv⟩ := mem_inter.mp hi
  obtain ⟨hx,hy⟩ := Gaussian.mem_window.mp hw'
  obtain ⟨ha,ha'⟩ := le_min_iff.mp (mem_filter.mp hv).2
  by_cases h₃ : i ∈ bad (Joint.left U) P θ ξ b k
  · exact mem_union_left _ (mem_union_right _ h₃)
  by_cases h₄ : i ∈ bad (Joint.right U) P θ ξ b k
  · exact mem_union_right _ h₄
  obtain ⟨h₅,h₆⟩ := window_pass (Joint.left U) P k i hI hx ha h₃
  obtain ⟨h₇,h₈⟩ := window_pass (Joint.right U) P k i hJ hy ha' h₄
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₅,h₆,h₇,h₈⟩))

end QuadraticTwists.Arithmetic.Joint.Intervals
