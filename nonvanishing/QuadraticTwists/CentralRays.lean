import QuadraticTwists.LogTransfer

/-! # Simultaneous central logarithms above two fixed thresholds (§17) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Projection
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical

def centralRays (R : Pair) (l r : ℝ) :=
  univ.filter fun i => R.X.central i ≠ 0 ∧ l < centralLog (first R) i ∧
    R.Y.central i ≠ 0 ∧ r < centralLog (second R) i

theorem ray_pass (J : ℕ → Instance) (P : Finset ℕ) (k : ℕ) (i : Fin (J k).F.d)
    {a ξ b l : ℝ} (hs : l+ξ < ShortGaussian.Z J P (J 0).D k i)
    (hv : b ≤ |(box (J k) P a).value i|) (he : i ∉ lowerEvent J P a ξ b k) :
    (J k).X.central i ≠ 0 ∧ l < centralLog (J k) i := by
  have h : ¬ ((J k).X.central i = 0 ∨ centralLog (J k) i < ShortGaussian.Z J P (J 0).D k i - ξ) :=
    fun hh => he (mem_filter.mpr ⟨mem_univ _,hv,hh⟩)
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  exact ⟨h₁,by linarith⟩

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
theorem harmonic_rays (l r : ℝ) :
    localMass P G * (normalMass (Set.Ioi l) * normalMass (Set.Ioi r)) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralRays (U k) l r, density P hp D G (Joint.left U) k i) atTop := by
  let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
  let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
  let ρ := density P hp D G (Joint.left U)
  let ω := fun k => weight (U k).F
  let T := fun k => centralRays (U k) l r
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
  apply le_of_tendsto ((((normal_ray l).mul (normal_ray r)).const_mul (localMass P G)).div_const (10^16))
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  change 0 < ξ at hξ
  obtain ⟨L,hL,hz⟩ := joint_cutoff U P E H F d hp hw h₁ h₂ hf hg hω D G hc hG M
    (Set.Ioi (l+ξ)) (Set.Ioi (r+ξ)) Set.ordConnected_Ioi Set.ordConnected_Ioi
  apply hz.trans
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with b hcut
  change 0 < b at hcut
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ < 1/3 := by norm_num [θ]
  have he := loglo (Joint.left U) P E H F hp hf hθ hθ' hw h₁
    (Eventually.of_forall fun k => (U k).admissible₁) hω D hξ hcut
  have hj := loglo (Joint.right U) P E H F hp hg hθ hθ' hw h₂
    (Eventually.of_forall fun k => (U k).admissible₂) hω D hξ hcut
  let A := fun k => Gaussian.window x y (Set.Ioi (l+ξ)) (Set.Ioi (r+ξ)) k ∩
    (univ.filter fun i => b ≤ min |LeftV U P k i| |RightV U P k i|)
  refine loss_liminf (n := fun k => (U k).F.d) ρ ω A T (lowerEvent (Joint.left U) P θ ξ b)
    (lowerEvent (Joint.right U) P θ ξ b) hn hb hu he hj ?_
  intro k i hi
  obtain ⟨hw',hv⟩ := mem_inter.mp hi
  obtain ⟨hx,hy⟩ := Gaussian.mem_window.mp hw'
  obtain ⟨ha,ha'⟩ := le_min_iff.mp (mem_filter.mp hv).2
  by_cases h₃ : i ∈ lowerEvent (Joint.left U) P θ ξ b k
  · exact mem_union_left _ (mem_union_right _ h₃)
  by_cases h₄ : i ∈ lowerEvent (Joint.right U) P θ ξ b k
  · exact mem_union_right _ h₄
  obtain ⟨h₅,h₆⟩ := ray_pass (Joint.left U) P k i (l := l) hx ha h₃
  obtain ⟨h₇,h₈⟩ := ray_pass (Joint.right U) P k i (l := r) hy ha' h₄
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₅,h₆,h₇,h₈⟩))

end QuadraticTwists.Arithmetic.Joint.Intervals
