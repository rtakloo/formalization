import Manin.HomHaarDomain
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Proposition 13.1, Step 1. A measurable section σ of the orbit map
gives coordinates g = ι(h) σ(y) on the adelic group. The inverse is
measurable because the spaces are standard Borel. The last map below is
the coordinate system g = ι(k t(r)) σ(y) used for the disintegration. -/

namespace Manin
open MeasureTheory Function

variable {G H Y : Type*} [Group G] [Group H] (ι : H →* G) {y : G → Y} {σ : Y → G}

/-- The coordinates g = ι(h) σ(u), from injectivity of ι, the fibers of
the orbit map and measurability of ι and σ. -/
noncomputable def homHaarOrbit [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace.CountablySeparated G] [MeasurableSpace H] [StandardBorelSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] (hι : Injective ι) (hιm : Measurable ι)
    (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g') (hσ : ∀ u, y (σ u) = u)
    (hσm : Measurable σ) : Y × H ≃ᵐ G :=
  have hm : Measurable fun p : Y × H => ι p.2 * σ p.1 :=
    (hιm.comp measurable_snd).mul (hσm.comp measurable_fst)
  have hu : ∀ p : Y × H, y (ι p.2 * σ p.1) = p.1 := fun p =>
    ((hy (σ p.1) _).mpr ⟨p.2, rfl⟩).trans (hσ p.1)
  have hi : Injective fun p : Y × H => ι p.2 * σ p.1 := by
    rintro ⟨u, h⟩ ⟨u', h'⟩ he
    have h1 : u = u' := (hu (u, h)).symm.trans ((congrArg y he).trans (hu (u', h')))
    subst h1
    exact Prod.ext rfl (hι (mul_right_cancel he))
  have hs : Surjective fun p : Y × H => ι p.2 * σ p.1 := by
    intro g
    obtain ⟨h, hh⟩ := (hy (σ (y g)) g).mp (hσ (y g)).symm
    exact ⟨(y g, h), hh⟩
  { toEquiv := Equiv.ofBijective _ ⟨hi, hs⟩
    measurable_toFun := hm
    measurable_invFun := fun S hS => by
      change MeasurableSet ((Equiv.ofBijective _ ⟨hi, hs⟩).symm ⁻¹' S)
      rw [← Equiv.image_eq_preimage]
      exact (hm.measurableEmbedding hi).measurableSet_image.mpr hS }

theorem hom_haar_orbit_apply [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace.CountablySeparated G] [MeasurableSpace H] [StandardBorelSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] (hι : Injective ι) (hιm : Measurable ι)
    (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g') (hσ : ∀ u, y (σ u) = u)
    (hσm : Measurable σ) (p : Y × H) :
    homHaarOrbit ι hι hιm hy hσ hσm p = ι p.2 * σ p.1 := rfl

section Coordinates
variable [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace Y]
    (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)

include he in
/-- The orbit coordinate is unchanged by left translation by H. -/
theorem hom_haar_orbit_fst (h : H) (g : G) : (e.symm (ι h * g)).1 = (e.symm g).1 ∧
    (e.symm (ι h * g)).2 = h * (e.symm g).2 := by
  have h1 : ι h * g = e ((e.symm g).1, h * (e.symm g).2) := by
    rw [he, map_mul, mul_assoc]
    congr 1
    rw [← he (e.symm g), e.apply_symm_apply]
  rw [h1, e.symm_apply_apply]
  exact ⟨rfl, rfl⟩

include he in
/-- The first coordinate is the orbit point. -/
theorem hom_haar_orbit_point (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (hσ : ∀ u, y (σ u) = u) (g : G) : (e.symm g).1 = y g := by
  conv_rhs => rw [← e.apply_symm_apply g, he]
  exact ((hy (σ (e.symm g).1) _).mpr ⟨_, rfl⟩).trans (hσ _) |>.symm

include he in
/-- Measurability of the orbit map follows from the coordinates. -/
theorem hom_haar_orbit_measurable (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g')
    (hσ : ∀ u, y (σ u) = u) : Measurable y := by
  have h : y = fun g => (e.symm g).1 :=
    funext fun g => (hom_haar_orbit_point ι e he hy hσ g).symm
  rw [h]
  exact measurable_fst.comp e.symm.measurable

end Coordinates

section Domain
variable {A : Type*} [AddCommGroup A] (L : H →* Multiplicative A) {t : A → H}
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
    [MeasurableSpace Y] [MeasurableSpace A]
    (hL : Measurable fun h => (L h).toAdd) (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)

/-- The points ι(k t(r)) σ(u) with k in D. -/
def homHaarGroupDomain (D : Set L.ker) : Set G :=
  {g | (e.symm g).2 ∈ homHaarDomain L hLt D}

omit [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace A] in
include he in
theorem hom_haar_group_domain_eq (D : Set L.ker) :
    homHaarGroupDomain L hLt e D = {g | ∃ k ∈ D, ∃ r u, ι (k.val * t r) * σ u = g} := by
  ext g
  constructor
  · intro hg
    change (e.symm g).2 ∈ homHaarDomain L hLt D at hg
    rw [hom_haar_domain_eq] at hg
    obtain ⟨k, hk, r, h⟩ := hg
    refine ⟨k, hk, r, (e.symm g).1, ?_⟩
    rw [h, ← he (e.symm g), e.apply_symm_apply]
  · rintro ⟨k, hk, r, u, rfl⟩
    change (e.symm _).2 ∈ homHaarDomain L hLt D
    rw [← he (u, k.val * t r), e.symm_apply_apply, hom_haar_domain_eq]
    exact ⟨k, hk, r, rfl⟩

omit [Group G] in
include hL ht in
theorem hom_haar_group_domain_measurable {D : Set L.ker} (hD : MeasurableSet D) :
    MeasurableSet (homHaarGroupDomain L hLt e D) :=
  (hom_haar_ker_measurable L hL ht hLt).comp (measurable_snd.comp e.symm.measurable) hD

/-- The rational stabilizer as a subgroup of the adelic group. -/
abbrev homHaarRational (Γ : Subgroup L.ker) : Subgroup G := Γ.map (ι.comp L.ker.subtype)

include hL ht he in
/-- Step B3 on the group: a fundamental domain for Γ on the kernel gives
one for Γ acting by left multiplication on the adelic group. -/
theorem hom_haar_domain_group (hι : Injective ι) (ν : Measure Y) (da : Measure A)
    (muK : Measure L.ker) (Γ : Subgroup L.ker) {D : Set L.ker}
    (hD : IsFundamentalDomain Γ D muK) {dg : Measure G}
    (hdg : dg ≪ (ν.prod (homHaarMeasure L da muK t)).map e) :
    IsFundamentalDomain (homHaarRational ι L Γ) (homHaarGroupDomain L hLt e D) dg := by
  have hinj : Injective (ι.comp L.ker.subtype) := hι.comp L.ker.subtype_injective
  have hq : Measure.QuasiMeasurePreserving (fun g => homHaarKer L hLt (e.symm g).2)
      ((ν.prod (homHaarMeasure L da muK t)).map e) muK :=
    (hom_haar_ker_quasi L hL ht hLt da muK).comp
      (Measure.quasiMeasurePreserving_snd.comp
        ((e.measurable.measurePreserving _).symm e).quasiMeasurePreserving)
  refine IsFundamentalDomain.mono ?_ hdg
  refine hD.preimage_of_equiv hq (Γ.equivMapOfInjective _ hinj).bijective ?_
  intro γ g
  change homHaarKer L hLt (e.symm (ι γ.val.val * g)).2 = γ.val * homHaarKer L hLt (e.symm g).2
  rw [(hom_haar_orbit_fst ι e he _ g).2, hom_haar_ker_mul]

end Domain

end Manin
