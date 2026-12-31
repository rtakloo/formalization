import Manin.RayKernel
import Manin.RayOrientation

/-! Milne, Class Field Theory V, Proposition 4.6(a,b).
Transfer the two modulus-subgroup statements to the full idèle quotient. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

/-- The consequences of V.4.6 on the subgroup I_m. Part (a) gives
the surjective ideal-class map, its kernel, and its values when the
ideal is integral. Part (b) gives a representative modulo Kˣ. -/
def MilneModulus (q : (Ideal (𝓞 K))⁰) : Prop :=
  (∃ f : rayAlignedGroup q →* NarrowClass q, Function.Surjective f ∧
    (∀ x, f x = 1 ↔ ∃ a : Kˣ, NarrowLocal q a ∧ ∃ z, NarrowLocalUnits q z ∧
      narrowDiagonal K a * z = x.val) ∧
    ∀ (x : rayAlignedGroup q) (I : PrimeToIdeal q),
      (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.val.2 v) = Multiplicative.ofAdd
        (-(FractionalIdeal.count K v (I.val : FractionalIdeal (𝓞 K)⁰ K)))) →
        f x = narrowClass I) ∧
  ∀ x : NarrowIdele K, ∃ a : Kˣ, RayAligned q (x / narrowDiagonal K a)

noncomputable def rayAlignedMap (q : (Ideal (𝓞 K))⁰) :
    rayAlignedGroup q →* (NarrowIdele K ⧸ narrowKernel q) :=
  (QuotientGroup.mk' (narrowKernel q)).comp (rayAlignedGroup q).subtype

theorem ray_aligned_surjective
    (h : ∀ x : NarrowIdele K, ∃ a : Kˣ, RayAligned q (x / narrowDiagonal K a)) :
    Function.Surjective (rayAlignedMap q) := by
  intro c
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (narrowKernel q) c
  obtain ⟨a,ha⟩ := h x
  refine ⟨⟨_,ha⟩,?_⟩
  have hd : QuotientGroup.mk' (narrowKernel q) (narrowDiagonal K a) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨a,rfl⟩)
  change QuotientGroup.mk' (narrowKernel q) (x / narrowDiagonal K a) = _
  rw [map_div,hd,div_one]

theorem ray_milne_comparison (h : MilneModulus q) : NarrowMilne q := by
  obtain ⟨⟨f,hf,hk,hi⟩,hs⟩ := h
  let g := rayAlignedMap q
  have he : g.ker = f.ker := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,hk]
    change QuotientGroup.mk x.val = (1 : NarrowIdele K ⧸ narrowKernel q) ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact ray_kernel_iff x.property
  let u := QuotientGroup.quotientKerEquivOfSurjective g (ray_aligned_surjective hs)
  let v := QuotientGroup.quotientKerEquivOfSurjective f hf
  refine ⟨u.symm.trans ((QuotientGroup.quotientMulEquivOfEq he).trans v),?_⟩
  intro P x hx
  let y : rayAlignedGroup q := ⟨x,ray_uniformizer_aligned P hx⟩
  change v (QuotientGroup.quotientMulEquivOfEq he (u.symm (u (QuotientGroup.mk y)))) = _
  rw [u.symm_apply_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  exact hi y (primeToIdealOfPrime P) (ray_uniformizer_count P hx)

end Manin
