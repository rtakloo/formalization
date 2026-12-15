import QuadraticTwists.VaryProjectionInsert
import QuadraticTwists.VaryProjectionMajorant
import QuadraticTwists.CorrelationWindow

/-! Pure detector rows and all four high-moment majorants on the trimmed set. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset Gaussian Intervals
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
variable [dl : DetectorLength]

theorem gram_trace (J : ℕ → Instance) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (A B : ℕ → Twist) {z : ℝ} (hz : z^2 = z) (h : Windows (fun k => K (J k)^dl.a) A B z) :
    TraceLimit J (fun k i => UAt (J k) (A k) i * UAt (J k) (B k) i) (z*c) :=
  ⟨_,small_second J H hh hw A B,VaryProjection.scalar_limit J _ _ hw hz h⟩

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (h₂ : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
    (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hω : ∀ k t, 0 < weight (R k).F t) (D : Ramanujan)
    (G : Cube P → ℝ) (hc : Continuous G)
include sw hA hw h₁ h₂ hq E H hh hω D hc

theorem pure_rows :
    PureRows R (z (Joint.left R) R P (fun k => (R k).D₁))
      (z (Joint.left R) R P (fun k => (R k).D₂))
      (density P hp D G (Joint.left R)) (localMass P G) := by
  have hu : TraceLimit (Joint.left R) (LeftU R) 0 :=
    ⟨_,small_first (Joint.left R) H hw,tendsto_const_nhds⟩
  have hv : TraceLimit (Joint.left R) (RightU R) 0 :=
    ⟨_,small_first (Joint.right R) H hw,tendsto_const_nhds⟩
  let A := fun k => (R k).D₁
  let B := fun k => (R k).D₂
  have ha := gram_trace (Joint.left R) H hh hw A A (by norm_num : (1:ℝ)^2=1)
    (VaryProjection.self_windows (Joint.left R) E hw h₁ dl.pos)
  have hb := gram_trace (Joint.left R) H hh hw B B (by norm_num : (1:ℝ)^2=1)
    (VaryProjection.self_windows (Joint.right R) E hw h₂ dl.pos)
  have ht := gram_trace (Joint.left R) H hh hw A B (by norm_num : (0:ℝ)^2=0)
    (cross_windows R P hp sw hA hw h₁ h₂ hq dl.pos)
  rw [one_mul] at ha hb
  rw [zero_mul] at ht
  have h := VaryRows.rows R P hp E sw hA hw h₁ h₂ hq
  have huu : TraceLimit (Joint.left R) (prod (LeftU R) (LeftU R)) c := ha
  have hvv : TraceLimit (Joint.left R) (prod (RightU R) (RightU R)) c := hb
  have huv : TraceLimit (Joint.left R) (prod (LeftU R) (RightU R)) 0 := ht
  refine ⟨first_detector (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc hu huu,
    first_detector (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc hv hvv,?_,?_,?_⟩
  · rw [show square (LeftU R) = prod (LeftU R) (LeftU R) by funext k i; exact pow_two _]
    exact second_detector (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc huu huu huu
  · rw [show square (RightU R) = prod (RightU R) (RightU R) by funext k i; exact pow_two _]
    exact second_detector (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc hvv hvv hvv
  · simpa only [zero_mul] using second_detector (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc huu hvv huv

theorem component_rows :
    ComponentRows R (z (Joint.left R) R P (fun k => (R k).D₁))
      (z (Joint.left R) R P (fun k => (R k).D₂)) (density P hp D G (Joint.left R)) (localMass P G) := by
  have h := VaryRows.rows R P hp E sw hA hw h₁ h₂ hq
  have a := transfer_rows (Joint.left R) R P (fun _ => rfl) H hh hw h hω D hp G hc
  have b := transfer_rows (Joint.right R) R P (fun _ => rfl) H hh hw
    ⟨h.toDiffuse,h.cost₁,h.cost₂,h.short,h.outside,h.self₁,h.self₂,h.cross⟩ hω D hp G hc
  have h4 : 3*(0.91:ℝ)^2 < 1.26^4 := by norm_num
  have h3 : (2.04:ℝ)^3 < 2.29^3 := by norm_num
  exact ⟨Majorant.Upper.strict (prime_fourth E H hh hw a h₁) h4,
    Majorant.Upper.strict (prime_fourth (J := Joint.right R) E H hh hw b h₂) h4,
    Majorant.Upper.strict (combined E H hh D hw a h₁) h3,
    Majorant.Upper.strict (combined (J := Joint.right R) E H hh D hw b h₂) h3⟩

end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
