import Manin.HomHaarUnique
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Proposition 13.1, Steps 3–4. A fundamental domain D for left
multiplication by the rational group Γ on the logarithm kernel K gives
the domain {k t(r) : k ∈ D} for Γ on the whole stabilizer, and the
domain {ι(k t(r)) σ(y) : k ∈ D} on the adelic group. Only D is assumed
to have finite mass. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

variable {H A : Type*} [Group H] [AddCommGroup A] (L : H →* Multiplicative A)

/-- The kernel coordinate k of h = k t(r). -/
def homHaarKer {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (h : H) : L.ker :=
  ⟨h * (t (L h).toAdd)⁻¹, hom_haar_kernel_mem L hLt h⟩

/-- The kernel coordinate commutes with left translation by the kernel. -/
theorem hom_haar_ker_mul {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (k : L.ker) (h : H) :
    homHaarKer L hLt (k.val * h) = k * homHaarKer L hLt h := by
  apply Subtype.ext
  change k.val * h * (t (L (k.val * h)).toAdd)⁻¹ = k.val * (h * (t (L h).toAdd)⁻¹)
  rw [map_mul, MonoidHom.mem_ker.mp k.property, one_mul, mul_assoc]

/-- The kernel coordinate of k t(r) is k. -/
theorem hom_haar_ker_section {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (k : L.ker) (r : A) :
    homHaarKer L hLt (k.val * t r) = k := by
  rw [hom_haar_ker_mul]
  have h1 : homHaarKer L hLt (t r) = 1 := by
    apply Subtype.ext
    change t r * (t (L (t r)).toAdd)⁻¹ = 1
    rw [hLt, mul_inv_cancel]
  rw [h1, mul_one]

/-- The points k t(r) with k in D. -/
def homHaarDomain {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (D : Set L.ker) : Set H :=
  homHaarKer L hLt ⁻¹' D

/-- The preimage description agrees with the set of products k t(r). -/
theorem hom_haar_domain_eq {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (D : Set L.ker) :
    homHaarDomain L hLt D = {h | ∃ k ∈ D, ∃ r, k.val * t r = h} := by
  ext h
  constructor
  · intro hh
    exact ⟨homHaarKer L hLt h, hh, (L h).toAdd, inv_mul_cancel_right _ _⟩
  · rintro ⟨k, hk, r, rfl⟩
    change homHaarKer L hLt _ ∈ D
    rwa [hom_haar_ker_section]

variable [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace A]
    (hL : Measurable fun h => (L h).toAdd) {t : A → H} (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r)

include hL ht in
theorem hom_haar_ker_measurable : Measurable (homHaarKer L hLt) :=
  (measurable_id.mul (ht.comp hL).inv).subtype_mk

variable (da : Measure A) (muK : Measure L.ker)

include hL ht in
theorem hom_haar_ker_quasi :
    Measure.QuasiMeasurePreserving (homHaarKer L hLt) (homHaarMeasure L da muK t) muK := by
  have hm : Measurable fun x : A × L.ker => x.2.val * t x.1 :=
    (homHaarEquiv L hL ht hLt).measurable
  have hq := hom_haar_ker_measurable L hL ht hLt
  refine ⟨hq, ?_⟩
  rw [homHaarMeasure, Measure.map_map hq hm]
  have he : homHaarKer L hLt ∘ (fun x : A × L.ker => x.2.val * t x.1) = Prod.snd := by
    funext x
    exact hom_haar_ker_section L hLt x.2 x.1
  rw [he]
  exact Measure.quasiMeasurePreserving_snd.absolutelyContinuous

include hL ht in
/-- Step B3 on the stabilizer: the full preimage of D is a fundamental
domain for left multiplication by Γ. -/
theorem hom_haar_domain_stabilizer (Γ : Subgroup L.ker) {D : Set L.ker}
    (hD : IsFundamentalDomain Γ D muK) :
    IsFundamentalDomain (Γ.map L.ker.subtype) (homHaarDomain L hLt D)
      (homHaarMeasure L da muK t) := by
  refine hD.preimage_of_equiv (hom_haar_ker_quasi L hL ht hLt da muK)
    (Γ.equivMapOfInjective L.ker.subtype L.ker.subtype_injective).bijective ?_
  intro γ h
  exact hom_haar_ker_mul L hLt γ.val h

end Manin
