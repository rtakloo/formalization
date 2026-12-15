import QuadraticTwists.VaryProjectionPure
import QuadraticTwists.VaryProjectionWeighted
import QuadraticTwists.VaryProjectionCross

/-! The full detector row for §20.3 with the common trimmed short sums. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
variable [dl : DetectorLength]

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


theorem detector_rows :
    DetectorRows R P (z (Joint.left R) R P (fun k => (R k).D₁))
      (z (Joint.left R) R P (fun k => (R k).D₂))
      (density P hp D G (Joint.left R)) (localMass P G) := by
  have pure := pure_rows R P hp sw hA hw h₁ h₂ hq E H.first.petersson H.hecke hω D G hc
  have major := component_rows R P hp sw hA hw h₁ h₂ hq E H.first.petersson H.hecke hω D G hc
  have h := VaryRows.rows R P hp E sw hA hw h₁ h₂ hq
  have t := VarySquare.pair_tests R P E H F hp dl.pos dl.lt hw h₁ h₂ h
  have hv := detector_correlations R P hp sw hA hw h₁ h₂ hq E H.first H.hecke
  have hu := detector_products R P hp sw hA hw h₁ h₂ hq E H.first.petersson H.hecke
  have ha := detected_square R P (LeftU R) hu.uu
  have hb := detected_square R P (RightU R) hu.vv
  have hd (k : ℕ) : Disjoint (trim (R k) P) (R k).D₁.q.primeFactors ∧
      Disjoint (trim (R k) P) (R k).D₂.q.primeFactors := by
    have hm : Disjoint (trim (R k) P) ((R k).D₁.q * (R k).D₂.q).primeFactors :=
      disjoint_left.mpr fun p h => (mem_sdiff.mp h).2
    rw [Nat.primeFactors_mul (R k).D₁.positive.ne' (R k).D₂.positive.ne',
      disjoint_union_right] at hm
    exact hm
  have l := correlation_rows (Joint.left R) P R E hp (fun _ => sdiff_subset) (fun k => (hd k).1)
    hw h₁ (fun k => (R k).admissible₁) h
  have r := correlation_rows (Joint.right R) P R E hp (fun _ => sdiff_subset) (fun k => (hd k).2)
    hw h₂ (fun k => (R k).admissible₂)
    ⟨h.toDiffuse,h.cost₁,h.cost₂,h.short,h.outside,h.self₁,h.self₂,h.cross⟩
  let A := fun k => (R k).D₁
  let B := fun k => (R k).D₂
  refine Intervals.assemble R P pure ⟨l A (v := c) hv.xu H t.1.2 hω D G hc ha,?_,?_,
    r B (v := c) hv.yv H t.2.2 hω D G hc hb,major.lp,major.rp,major.ls,major.rs⟩
  · simpa only [zero_mul] using l B (v := 0) hv.xv H t.1.2 hω D G hc hb
  · simpa only [zero_mul] using r A (v := 0) hv.yu H t.2.2 hω D G hc ha

end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
