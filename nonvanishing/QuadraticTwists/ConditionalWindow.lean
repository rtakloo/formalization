import QuadraticTwists.WindowProjection
import QuadraticTwists.DetectorCubic

/-! # Conditional simultaneous nonvanishing on short-prime rectangles -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Intervals
open Finset Filter Topology Sieve TraceError ShortGaussian Gaussian Transfer Projection

theorem raw_window (R : ℕ → Pair) (P : Finset ℕ)
    {x y ρ : Vector (fun k => (R k).F.d)} {m : ℝ} (r : WindowData x y ρ m)
    (h : PairData (fun k => row (R k) (r.law k) P)) :
    ∀ᶠ k in atTop, inside x y ρ r.I r.J k / 10^16 <
      ∑ i ∈ Gaussian.window x y r.I r.J k ∩ (R k).simultaneous, ρ k i := by
  obtain ⟨a,ha,ht⟩ := h.positive_threshold
  filter_upwards [ht,r.mass_pos] with k hk he
  have hs : (row (R k) (r.law k) P).good a ⊆ (R k).simultaneous := by
    intro i hi
    obtain ⟨hv,hw⟩ := le_min_iff.mp (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,fun hz => ?_⟩
    rcases mul_eq_zero.mp hz with hx|hy
    · change a ≤ |((R k).X.central i).re * _| at hv
      rw [hx,Complex.zero_re,zero_mul,abs_zero] at hv
      exact not_le_of_gt ha hv
    · change a ≤ |((R k).Y.central i).re * _| at hw
      rw [hy,Complex.zero_re,zero_mul,abs_zero] at hw
      exact not_le_of_gt ha hw
  have hb := hk.trans_le ((r.law k).mass_mono hs)
  unfold Gaussian.inside at he ⊢
  change 1 / 10^16 < (r.law k).mass (R k).simultaneous at hb
  simp only [Law.mass,WindowData.law,restrictLaw,dif_pos he] at hb
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,← sum_div,lt_div_iff₀ he] at hb
  exact lt_of_eq_of_lt (by ring) hb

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

/-- The remaining arithmetic input is independent of the choice of rectangle. -/
theorem conditional_window
    (hd : DetectorRows U P (ShortGaussian.Z (Joint.left U) P (U 0).D₁)
      (ShortGaussian.Z (Joint.left U) P (U 0).D₂) (density P hp D G (Joint.left U)) (localMass P G))
    (I J : Set ℝ) (hi : I.OrdConnected) (hj : J.OrdConnected)
    (hz : 0 < localMass P G * (normalMass I * normalMass J)) :
    let x := ShortGaussian.Z (Joint.left U) P (U 0).D₁
    let y := ShortGaussian.Z (Joint.left U) P (U 0).D₂
    let ρ := density P hp D G (Joint.left U)
    let μ := restrictLaw (n := fun k => (U k).F.d) (fun k => uniform (U k).F)
      ρ (fun k i => mul_nonneg (hω k i).le (hG _)) (Gaussian.window x y I J)
    ProjectedEstimates U μ P ∧
    (∀ᶠ k in atTop, (μ k).moment 3 (row (U k) (μ k) P).t ≤ 10^3) ∧
    (∀ᶠ k in atTop, inside x y ρ I J k / 10^16 <
      ∑ i ∈ Gaussian.window x y I J k ∩ (U k).simultaneous, ρ k i) := by
  intro x y ρ μ
  have h := lemma_16_1 U P E H F d hp (a := θ) (by norm_num [θ]) (by norm_num [θ])
    hw h₁ h₂ hf hg hω D G hc hG M
  let r : WindowData (n := fun k => (U k).F.d) x y ρ (localMass P G) :=
    ⟨fun k => uniform (U k).F,fun k i => mul_nonneg (hω k i).le (hG _),
      I,J,hi,hj,hz,h.plain.intervals⟩
  have e := projection U P r M h hd
  exact ⟨e,(components U μ P e).mono fun _ hk => hk.cubic,
    raw_window U P r (window_pair U P r M h hd)⟩

end QuadraticTwists.Arithmetic.Joint.Intervals
