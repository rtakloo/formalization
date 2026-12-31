import Manin.AffineTopology
import Mathlib.Topology.Constructions

/-! Lemma 6.2. Rational points on an affine model chart carry the
topology of pointwise evaluation on its coordinate algebra. -/
namespace Manin
universe v₄
variable {O A K : Type v₄} [CommRing O] [CommRing A] [CommRing K] [Algebra O A]

structure AffineValue (O A K : Type v₄) [CommRing O] [CommRing A] [CommRing K]
    [Algebra O A] [Algebra O K] where
  hom : A →+* K
  constants : ∀ r, hom (algebraMap O A r) = algebraMap O K r

variable [Algebra O K] [TopologicalSpace K]

noncomputable instance : TopologicalSpace (AffineValue O A K) :=
  TopologicalSpace.induced (fun x : AffineValue O A K => (x.hom : A → K)) inferInstance

theorem affine_value_continuous (a : A) : Continuous fun x : AffineValue O A K => x.hom a :=
  (continuous_apply a).comp (continuous_induced_dom
    (f := fun x : AffineValue O A K => (x.hom : A → K)))

variable {k : Type v₄} [CommRing k] {r : O →+* k} {g : A →+* k}

theorem affine_value_open [Algebra.FiniteType O A]
    (he : Function.Injective (algebraMap O K))
    (ho : ∀ c, IsOpen (algebraMap O K '' {s | r s = c}))
    (hg : ∀ a, g (algebraMap O A a) = r a) :
    IsOpen {x : AffineValue O A K | ∃ f : A →+* O,
      (algebraMap O K).comp f = x.hom ∧ r.comp f = g} :=
  isOpen_affine_residue_fiber he ho (x := fun x : AffineValue O A K => x.hom)
    affine_value_continuous (fun x => x.constants) hg

end Manin
