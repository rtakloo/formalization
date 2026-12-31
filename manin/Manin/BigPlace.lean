import Manin.BigDelete
import Manin.BigCompact

/-! Theorem 10.1. Local product data give a uniform bound for bad
projections by integrating the volume with that place omitted. -/
namespace Manin
open MeasureTheory Set Filter Topology
open scoped ENNReal

universe u v
variable {G : Type*} [MeasurableSpace G] (μ : Measure G) (V : ℝ → Set G)

/-- A single place and the remaining adeles. S is the set where the
base projection leaves the integral points and U is the inserted unit set. -/
structure BigPlace (P : Set G) (a w : ℝ) where
  X : Type u
  Z : Type v
  [mx : MeasurableSpace X]
  [mz : MeasurableSpace Z]
  localMass : Measure X
  rest : Measure Z
  [sf : SFinite rest]
  g : G → X × Z
  mg : Measurable g
  law : μ.map g = localMass.prod rest
  H : X → ℝ
  h : Z → ℝ
  D : ℝ → Set (X × Z)
  md : ∀ B, MeasurableSet (D B)
  height : ∀ B x z, (x,z) ∈ D B ↔ H x * h z ≤ B
  ball : ∀ B, g ⁻¹' D B = V B
  U : Set X
  mass : localMass U = 1
  unit : ∀ x ∈ U, H x = 1
  S : Set X
  bad : g ⁻¹' (Prod.fst ⁻¹' S) = P
  ms : MeasurableSet S
  lower : ∀ x ∈ S, 1 ≤ H x
  localTail : ∫⁻ x in S, ENNReal.ofReal (H x ^ (-a)) ∂localMass ≤ ENNReal.ofReal w

attribute [local instance] BigPlace.mx BigPlace.mz BigPlace.sf

variable {μ V} {P : Set G} {a w : ℝ} (d : BigPlace μ V P a w)

theorem big_place_ball (B : ℝ) :
    (d.localMass.prod d.rest) (d.D B) = μ (V B) := by
  rw [← d.law,Measure.map_apply d.mg (d.md B),d.ball]

include d in
theorem big_place_bound {C B : ℝ} (hc : 0 < C) (hw : 0 ≤ w)
    (hf : ∀ R, μ (V R) ≠ ∞)
    (hr : ∀ t : ℝ, 1 ≤ t → μ.real (V (B/t)) ≤ C * t^(-a) * μ.real (V B)) :
    μ.real (V B ∩ P) ≤ C * w * μ.real (V B) := by
  have he (R : ℝ) : (d.localMass.prod d.rest).real (d.D R) = μ.real (V R) :=
    congrArg ENNReal.toReal (big_place_ball d R)
  have ht := big_product_tail d.localMass d.rest d.H d.h d.D d.height d.mass d.unit
    hc hw (fun R => (big_place_ball d R).trans_ne (hf R)) (d.md B)
    (fun t h => by rw [he,he]; exact hr t h) d.S d.ms d.lower d.localTail
  rw [he,measureReal_def,← d.law,Measure.map_apply d.mg
    ((d.md B).inter (measurable_fst d.ms)),preimage_inter,d.ball,d.bad] at ht
  exact ht

end Manin
