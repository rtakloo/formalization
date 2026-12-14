import QuadraticTwists.MovingWindow
import QuadraticTwists.SharpSizeLaw

/-! # Sending the interval margin and the mollifier length to their limits -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt
open Sieve Transfer TraceError Finset Filter Topology Gaussian MeasureTheory
open scoped Classical
attribute [local instance] satoTate_probability

def fraction (δ : ℝ) := (1-2*δ)/(4+δ)

variable (J : ℕ → Instance) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) {δ M : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (T : Inputs (fun k => (J k).F)) (D : Ramanujan) (hn : CentralNonnegative J)
    (L : MethodOfMoments) (I : Set ℝ) (hi : I.OrdConnected) (ho : IsOpen I)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (G : Cube P → ℝ) (hc : Continuous G) (hG : ∀ z, 0 ≤ G z)

include E H F hd hm hw hq hs T hn L hi ho hc hG

theorem fixed_length {a : ℝ} (ha : 0 < a) (ha' : a < (1-2*δ)/3) :
    let w := fun k t => weight (J k).F t * G (coords P hp D (J k).F t)
    let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    Moments.Lower (fun k => ∑ t ∈ logWindow J I k, w k t)
      (a/(1+δ+a) * (m * normalMass I)) := by
  intro w m
  let r := a/(1+δ+a)
  have hr : 0 < r := by unfold r; positivity
  have ht : Tendsto (fun k => ∑ t, w k t) atTop (𝓝 m) := by
    simpa only [mul_one] using harmonic_vertical J P hp D H.hecke H.first.petersson hw T.pos
      satoTate satoTate_ortho G hc
  have h₀ : Tendsto (fun ξ : ℝ => ξ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (((normal_inset hi ho).const_mul m).const_mul r).sub ((h₀.const_mul (2*r)).mul_const m)
  rw [mul_zero,zero_mul,sub_zero] at hl
  apply Moments.lower_of_limit hl
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  change 0 < ξ at hξ
  obtain ⟨h₁,h₂⟩ := localized_moments J P E hp hd hm ha ha' hw hq hs H F T.pos D G hc hG
    L (inset I ξ) (inset_connected hi ξ)
  obtain ⟨C,hC⟩ := (isCompact_range hc).bddAbove
  let g := fun k t => G (coords P hp D (J k).F t)
  have hb (k t) : |g k t| ≤ C := by
    rw [abs_of_nonneg (show 0 ≤ g k t from hG _)]
    exact hC (Set.mem_range_self _)
  have he := (moving_comparison J T D P E H F hp hd hm ha ha' hw hq hs hn hξ hξ).1 g C hb
  have hv : Tendsto (fun k => ∑ t ∈ losses J P a ξ k, w k t) atTop (𝓝 0) := by
    have hu := (mass_limit J H.first.petersson hw).mul he
    rw [mul_zero] at hu
    apply hu.congr
    intro k
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [law,← mul_assoc,Transfer.scaled,raw_one]
  have hv' := (((h₁.const_mul (2*r)).sub (h₂.const_mul (r^2))).sub hv).sub (ht.const_mul (2*r*ξ))
  have heq (x : ℝ) : 2*r*x-r^2*(ceilingTwo δ a*x) = r*x := by
    unfold r ceilingTwo
    field_simp
    ring
  rw [heq,sub_zero] at hv'
  intro p h
  filter_upwards [hv'.eventually_const_lt h] with k hk
  exact hk.trans_le (window_inequality J P δ a hr hξ k hi (w k)
    (fun t => mul_nonneg (T.pos k t).le (hG _)))

include hd' in
theorem interval_surplus :
    let w := fun k t => weight (J k).F t * G (coords P hp D (J k).F t)
    Moments.Lower (fun k => (∑ t ∈ logWindow J I k, w k t) -
      (fraction δ * normalMass I) * ∑ t, w k t) 0 := by
  intro w
  let m := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
  have ht : Tendsto (fun k => ∑ t, w k t) atTop (𝓝 m) := by
    simpa only [mul_one] using harmonic_vertical J P hp D H.hecke H.first.petersson hw T.pos
      satoTate satoTate_ortho G hc
  let A := (1-2*δ)/3
  have hA : 0 < A := by unfold A; linarith
  have hu : Tendsto (fun x : ℝ => x) (𝓝[<] A) (𝓝 A) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (hu.div (hu.const_add (1+δ)) (by positivity)).mul_const (m * normalMass I)
  rw [show A/(1+δ+A) = fraction δ by unfold fraction; rw [div_eq_div_iff (by positivity) (by positivity)]; unfold A; ring] at hl
  have hb : Moments.Lower (fun k => ∑ t ∈ logWindow J I k, w k t)
      (fraction δ * (m * normalMass I)) := by
    apply Moments.lower_of_limit hl
    filter_upwards [self_mem_nhdsWithin,hu.eventually_const_lt hA] with a ha' ha
    exact fixed_length J E H F hd hm hw hq hs T D hn L I hi ho P hp G hc hG ha ha'
  intro p h
  have hv := (ht.const_mul (fraction δ * normalMass I)).const_add p
  have hlt : p + fraction δ * normalMass I * m < fraction δ * (m * normalMass I) := by linarith
  obtain ⟨q,h₁,h₂⟩ := exists_between hlt
  filter_upwards [hv.eventually_lt_const h₁,hb q h₂] with k hk hk'
  exact lt_sub_iff_add_lt.mpr (hk.trans hk')

end QuadraticTwists.Arithmetic.Joint.LogTilt
