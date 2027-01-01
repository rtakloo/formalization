import Manin.HomHaarPeriod
import Manin.HomApply

/-! Proposition 13.1. The local density identity (13.5), written with
the full right Haar measure of the stabilizer, gives the disintegration
over the normalized kernel law on a fundamental domain. This is the
hypothesis hd of HomApply, for the restriction of dg to that domain. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

variable {G H Y A : Type*} [Group G] [Group H] [AddCommGroup A] (ι : H →* G)
    (L : H →* Multiplicative A) {σ : Y → G} {t : A → H}
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
    [MeasurableSpace Y] [MeasurableSpace A]

/-- The coordinates ((u,r),k) ↦ ι(k t(r)) σ(u). -/
def homHaarPoint (σ : Y → G) (t : A → H) (x : (Y × A) × L.ker) : G :=
  ι (x.2.val * t x.1.2) * σ x.1.1

/-- The density statement (13.5): dg = exp(h) dν d_r h. -/
def HomHaarDensity (σ : Y → G) (ν : Measure Y) (muH : Measure H) (h : G → ℝ)
    (dg : Measure G) : Prop :=
  dg = ((ν.prod muH).map fun p => ι p.2 * σ p.1).withDensity
    fun g => ENNReal.ofReal (Real.exp (h g))

omit [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace A] in
theorem hom_haar_law_probability {muK : Measure L.ker} {D : Set L.ker} (h0 : muK D ≠ 0)
    (h1 : muK D ≠ ∞) : IsProbabilityMeasure (homHaarLaw muK D) :=
  ⟨by rw [homHaarLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 h1]⟩

omit [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace A] in
theorem hom_haar_law_smul {muK : Measure L.ker} {D : Set L.ker} (h0 : muK D ≠ 0)
    (h1 : muK D ≠ ∞) : muK D • homHaarLaw muK D = muK.restrict D := by
  rw [homHaarLaw, smul_smul, ENNReal.mul_inv_cancel h0 h1, one_smul]

variable (hL : Measurable fun h => (L h).toAdd) (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)

include hL ht hLt he in
theorem hom_haar_point_measurable : Measurable (homHaarPoint ι L σ t) := by
  have h : homHaarPoint ι L σ t =
      e ∘ fun x : (Y × A) × L.ker => (x.1.1, homHaarEquiv L hL ht hLt (x.1.2, x.2)) := by
    funext x
    exact (he (x.1.1, x.2.val * t x.1.2)).symm
  rw [h]
  exact e.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    ((homHaarEquiv L hL ht hLt).measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

variable (ν : Measure Y) [SFinite ν] (da : Measure A) [SFinite da]
    (muK : Measure L.ker) [SFinite muK]

include hL ht hLt he in
/-- The product of ν and right Haar measure in the coordinates u, r, k. -/
theorem hom_haar_point_map :
    (ν.prod (homHaarMeasure L da muK t)).map (fun p => ι p.2 * σ p.1) =
      ((ν.prod da).prod muK).map (homHaarPoint ι L σ t) := by
  have hm : Measurable fun x : A × L.ker => x.2.val * t x.1 :=
    (homHaarEquiv L hL ht hLt).measurable
  have hp := Measure.map_prod_map ν (da.prod muK) measurable_id hm
  rw [Measure.map_id] at hp
  have he' : (fun p : Y × H => ι p.2 * σ p.1) = e := funext fun p => (he p).symm
  rw [homHaarMeasure, hp, he', Measure.map_map e.measurable (measurable_id.prodMap hm),
    ← Measure.prodAssoc_prod, Measure.map_map (e.measurable.comp (measurable_id.prodMap hm))
      MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext x
  exact he (x.1.1, x.2.val * t x.1.2)

include hL ht he in
/-- Step B4, first half: (13.5) gives the disintegration required by
hom_apply_nonneg, for the restriction of dg to the fundamental domain. -/
theorem hom_haar_disintegration {h : G → ℝ} {dg : Measure G}
    (hdg : HomHaarDensity ι σ ν (homHaarMeasure L da muK t) h dg)
    {D : Set L.ker} (hDm : MeasurableSet D) (h0 : muK D ≠ 0) (h1 : muK D ≠ ∞) :
    dg.restrict (homHaarGroupDomain L hLt e D) =
      (muK D • (((ν.prod da).prod (homHaarLaw muK D)).map (homHaarPoint ι L σ t))).withDensity
        fun g => ENNReal.ofReal (Real.exp (h g)) := by
  have hF := hom_haar_group_domain_measurable L hL ht hLt e hDm
  have hs := hom_haar_point_measurable ι L hL ht hLt e he
  have hpre : homHaarPoint ι L σ t ⁻¹' homHaarGroupDomain L hLt e D = Set.univ ×ˢ D := by
    ext x
    change homHaarKer L hLt (e.symm (ι (x.2.val * t x.1.2) * σ x.1.1)).2 ∈ D ↔ _
    rw [← he (x.1.1, x.2.val * t x.1.2), e.symm_apply_apply, hom_haar_ker_section]
    simp
  haveI : SFinite (homHaarLaw muK D) := by unfold homHaarLaw; infer_instance
  rw [hdg, restrict_withDensity hF, hom_haar_point_map ι L hL ht hLt e he ν da muK,
    Measure.restrict_map hs hF, hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    ← hom_haar_law_smul L h0 h1, hom_haar_prod_smul, Measure.map_smul]

end Manin
