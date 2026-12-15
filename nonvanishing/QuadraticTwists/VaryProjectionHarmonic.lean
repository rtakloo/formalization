import QuadraticTwists.VaryProjectionBad
import QuadraticTwists.VarySquareSix

/-! Moving analogue of the harmonic lower bound in CentralWindows. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
open LogTilt MeasureTheory
open scoped Classical
variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hω : ∀ k t, 0 < weight (R k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G)
include sw hA hw h₁ h₂ hq E H F hω D hc

variable (hG : ∀ v, 0 ≤ G v) (M : MethodOfMoments)
    (hm : VarySquare.MixedTests R P (fun k => trim (R k) P)
      (fun k => ShortGaussian.coeff (R k).D₁ (K (first (R k))))
      (fun k => ShortGaussian.coeff (R k).D₂ (K (first (R k)))) θ)
include hG M hm

theorem harmonic_windows (hn₁ : CentralNonnegative (Joint.left R))
    (hn₂ : CentralNonnegative (Joint.right R)) (I J : Set ℝ)
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hoi : IsOpen I) (hoj : IsOpen J) :
    localMass P G * (normalMass I * normalMass J) / 10^16 ≤
      liminf (fun k => ∑ i ∈ centralWindow (R k) I J, density P hp D G (Joint.left R) k i) atTop := by
  let S := fun k => trim (R k) P
  have hr := VaryRows.rows R P hp E sw hA hw h₁ h₂ hq
  have hθ : 0 < θ := by norm_num [θ]
  have hθ' : θ < 1/3 := by norm_num [θ]
  have hsub := VarySquare.short_trim R P hw hθ
  have h := VarySquare.six_of_mixed R P E H F hp hθ hθ' hw h₁ h₂ hr hm hω D G hc hG M
  let x := z (Joint.left R) R P (fun k => (R k).D₁)
  let y := z (Joint.left R) R P (fun k => (R k).D₂)
  let ρ := density P hp D G (Joint.left R)
  let ω := fun k => weight (R k).F
  let T := fun k => centralWindow (R k) I J
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  have hn (k i) : 0 ≤ ρ k i := mul_nonneg (hω k i).le (hG _)
  have hb (k i) : ρ k i ≤ C * ω k i := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (hω k i).le
  letI := satoTate_probability
  have ht := harmonic_vertical (Joint.left R) P hp D H.hecke H.first.petersson hw hω
    satoTate satoTate_ortho G hc
  simp only [mul_one] at ht
  have hu : ∀ᶠ k in atTop, ∑ i, ρ k i ≤ localMass P G + 1 :=
    (ht.eventually_lt_const (lt_add_one (localMass P G))).mono fun _ h => h.le
  apply le_of_tendsto ((((normal_inset hI hoi).mul (normal_inset hJ hoj)).const_mul (localMass P G)).div_const (10^16))
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  change 0 < ξ at hξ
  obtain ⟨L,hL,hz⟩ := joint_cutoff R P hp sw hA hw h₁ h₂ hq E H F hω D G hc hG M h
    (inset I ξ) (inset J ξ) (inset_connected hI ξ) (inset_connected hJ ξ)
  apply hz.trans
  apply le_of_tendsto hL
  filter_upwards [self_mem_nhdsWithin] with b hcut
  change 0 < b at hcut
  have he := bad_limit (Joint.left R) P E H F hp hθ hθ' hw h₁
    (Eventually.of_forall fun k => (R k).admissible₁) hω D hn₁ hξ hcut S (hsub.mono fun _ h => h.1) hr.self₁
  have hj := bad_limit (Joint.right R) P E H F hp hθ hθ' hw h₂
    (Eventually.of_forall fun k => (R k).admissible₂) hω D hn₂ hξ hcut S (hsub.mono fun _ h => h.2) hr.self₂
  let A := fun k => Gaussian.window x y (inset I ξ) (inset J ξ) k ∩
    (univ.filter fun i => b ≤ min |LeftV R P k i| |RightV R P k i|)
  refine loss_liminf (n := fun k => (R k).F.d) ρ ω A T (bad (Joint.left R) P S θ ξ b)
    (bad (Joint.right R) P S θ ξ b) hn hb hu he hj ?_
  intro k i hi
  obtain ⟨hw',hv⟩ := mem_inter.mp hi
  obtain ⟨hx,hy⟩ := Gaussian.mem_window.mp hw'
  obtain ⟨ha,ha'⟩ := le_min_iff.mp (mem_filter.mp hv).2
  by_cases h₃ : i ∈ bad (Joint.left R) P S θ ξ b k
  · exact mem_union_left _ (mem_union_right _ h₃)
  by_cases h₄ : i ∈ bad (Joint.right R) P S θ ξ b k
  · exact mem_union_right _ h₄
  obtain ⟨h₅,h₆⟩ := window_pass (Joint.left R) P S k i hI hx ha h₃
  obtain ⟨h₇,h₈⟩ := window_pass (Joint.right R) P S k i hJ hy ha' h₄
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h₅,h₆,h₇,h₈⟩))


end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
