import Manin.EtaleSeparated
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Ultrafilter

/-! §6. Pointwise continuity of lifts on a fixed residue fiber.
The topological and ideal-adic separation conditions are independent. -/

namespace Manin

open Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]
    {O : Type*} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] {I : Ideal O} [IsHausdorff I O]
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallyUnramified R A]

/-- Compactness supplies simultaneous limits, without a finite generation
assumption on the base. Uniqueness on the residue fiber identifies them. -/
theorem continuous_of_formally_unramified (hc : IsClosed (I : Set O)) (f : X → A →+* O)
    (hI : ∀ s t a, f s a - f t a ∈ I)
    (hR : ∀ r : R, Continuous (fun t => f t (algebraMap R A r))) (a : A) :
    Continuous (fun t => f t a) := by
  apply continuous_iff_ultrafilter.mpr
  intro t u hu
  let g := fun b : A => (u.map (fun s => f s b)).lim
  have hg (b : A) : Tendsto (fun s => f s b) u (𝓝 (g b)) :=
    (u.map (fun s => f s b)).le_nhds_lim
  let G : A →+* O := {
    toFun := g
    map_zero' := tendsto_nhds_unique (hg 0) (by simpa only [map_zero] using
      (tendsto_const_nhds (x := (0 : O)) (f := (u : Filter X))))
    map_one' := tendsto_nhds_unique (hg 1) (by simpa only [map_one] using
      (tendsto_const_nhds (x := (1 : O)) (f := (u : Filter X))))
    map_add' := fun b c => tendsto_nhds_unique (hg (b + c))
      (by simpa only [map_add] using (hg b).add (hg c))
    map_mul' := fun b c => tendsto_nhds_unique (hg (b * c))
      (by simpa only [map_mul] using (hg b).mul (hg c)) }
  have hi (b : A) : G b - f t b ∈ I :=
    hc.mem_of_tendsto ((hg b).sub_const (f t b)) (Eventually.of_forall fun s => hI s t b)
  have he : G = f t := unramified_fiber_injective hi fun r : R =>
    tendsto_nhds_unique (hg (algebraMap R A r)) ((hR r).tendsto t |>.mono_left hu)
  have h : Tendsto (fun s => f s a) u (𝓝 (G a)) := hg a
  rw [he] at h
  exact h

end Manin
