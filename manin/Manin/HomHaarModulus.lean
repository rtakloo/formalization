import Manin.HomHaarForced
import Manin.HomHaarUnfold

/-! Proposition 13.1, Step 4. Given (13.5) and left invariance of dg, the
scaling of right Haar measure under left translation can be read off from
the exponent h. On the kernel of the logarithm the exponent is unchanged,
so the kernel measure is also left invariant. This is the unimodularity
used for the period. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

variable {G H Y : Type*} [Group G] [Group H] (ι : H →* G) {σ : Y → G}
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableSpace Y] (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)
    (ν : Measure Y) [SigmaFinite ν] (hν : ν ≠ 0) {h : G → ℝ} (hh : Measurable h) {dg : Measure G}

include he hν hh in
/-- Left translation by x scales right Haar measure by the same factor
as the density exp(h). -/
theorem hom_haar_modulus (muH : Measure H) [SFinite muH] (hdg : HomHaarDensity ι σ ν muH h dg)
    (x : H) (hx : dg.map (fun g => ι x * g) = dg) {ℓ : ℝ} (hℓ : ∀ g, h (ι x * g) = h g + ℓ) :
    muH.map (fun k => x * k) = ENNReal.ofReal (Real.exp ℓ) • muH := by
  let c := ENNReal.ofReal (Real.exp ℓ)
  have hT : Measurable fun p : Y × H => (p.1, x * p.2) :=
    measurable_fst.prodMk (measurable_snd.const_mul x)
  have he' : (fun p : Y × H => ι p.2 * σ p.1) = e := funext fun p => (he p).symm
  have hN : dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-h g))) = (ν.prod muH).map e := by
    have h1 := hom_density_cancel hh hdg
    rwa [he'] at h1
  have h1 := hom_haar_density_map (μ := dg) (measurable_const_mul (ι x))
    (ρ := fun g => ENNReal.ofReal (Real.exp (-h g))) hh.neg.exp.ennreal_ofReal (c := c) ?_
  · rw [hx, hN, Measure.map_map (measurable_const_mul (ι x)) e.measurable] at h1
    have h2 : (fun g => ι x * g) ∘ e = e ∘ fun p : Y × H => (p.1, x * p.2) := by
      funext p
      change ι x * e p = e (p.1, x * p.2)
      rw [he, he, map_mul, mul_assoc]
    rw [h2, ← Measure.map_map e.measurable hT, ← Measure.map_smul] at h1
    have h3 := e.map_measurableEquiv_injective h1
    have h4 := Measure.map_prod_map ν muH measurable_id (measurable_const_mul x)
    rw [Measure.map_id] at h4
    refine hom_haar_prod_cancel ν hν ?_
    rw [h4, hom_haar_prod_smul]
    exact h3
  · intro g
    change ENNReal.ofReal (Real.exp (-h g)) =
      ENNReal.ofReal (Real.exp ℓ) * ENNReal.ofReal (Real.exp (-h (ι x * g)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hℓ]
    congr 2
    ring

variable {A : Type*} [AddCommGroup A] [MeasurableInv H] [MeasurableSpace A]
    (L : H →* Multiplicative A) {t : A → H} (hL : Measurable fun h => (L h).toAdd)
    (ht : Measurable t) (hLt : ∀ r, (L (t r)).toAdd = r) (da : Measure A) [SigmaFinite da]
    (ha : da ≠ 0) (muK : Measure L.ker) [SFinite muK]

include he hν hh hL ht hLt ha in
/-- The kernel measure is invariant under left translation by every
kernel element which preserves dg and h. -/
theorem hom_haar_kernel_unimodular
    (hdg : HomHaarDensity ι σ ν (homHaarMeasure L da muK t) h dg) (k : L.ker)
    (hk : dg.map (fun g => ι k.val * g) = dg) (hhk : ∀ g, h (ι k.val * g) = h g) :
    muK.map (fun x => k * x) = muK := by
  haveI : SFinite (homHaarMeasure L da muK t) := by unfold homHaarMeasure; infer_instance
  refine hom_haar_kernel_left L hL ht hLt da ha muK k ?_
  have h1 := hom_haar_modulus ι e he ν hν hh _ hdg k.val hk (ℓ := 0)
    fun g => by rw [hhk, add_zero]
  rwa [Real.exp_zero, ENNReal.ofReal_one, one_smul] at h1

end Manin
