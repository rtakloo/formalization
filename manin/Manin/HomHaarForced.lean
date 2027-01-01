import Manin.HomHaarPeriod
import Manin.HomDensity
import Mathlib.MeasureTheory.Group.LIntegral

/-! Equation (13.5), direction of the density. Suppose left translation
by x in the stabilizer multiplies exp(h) by exp(ℓ(x)), and the image of
right Haar measure under left translation by x is exp(ℓ(x)) times itself.
Then every measure dg invariant under left translation by the stabilizer
is exp(h) dν d_r h for some measure ν on the orbit. The measure ν is not
identified here with the metric measure of the manuscript. -/

namespace Manin
open MeasureTheory Function
open scoped ENNReal

/-- A measure on Y × H which scales under left translation like right
Haar measure is a product with right Haar measure. -/
theorem hom_haar_forced_product {Y H : Type*} [MeasurableSpace Y] [Group H] [MeasurableSpace H]
    [MeasurableMul₂ H] [MeasurableInv H] (M : Measure (Y × H)) [SFinite M]
    (muR : Measure H) [SigmaFinite muR] [muR.IsMulRightInvariant] (hR0 : muR ≠ 0)
    {w : H → ℝ≥0∞} (hw : Measurable w) (hw1 : w 1 = 1) (hwm : ∀ x x', w (x * x') = w x * w x')
    (hM : ∀ x, M.map (fun p => (p.1, x * p.2)) = w x • M)
    (hR : ∀ x, muR.map (fun h => x * h) = w x • muR) :
    ∃ ν : Measure Y, SFinite ν ∧ M = ν.prod muR := by
  obtain ⟨f₀, hf0, hfm, hfi⟩ := exists_pos_lintegral_lt_of_sigmaFinite muR one_ne_zero
  have hf : Measurable fun x => (f₀ x : ℝ≥0∞) := hfm.coe_nnreal_ennreal
  set C := ∫⁻ x, (f₀ x : ℝ≥0∞) ∂muR with hC
  have hC1 : C ≠ ∞ := (hfi.trans ENNReal.one_lt_top).ne
  have hC0 : C ≠ 0 := by
    intro h
    have h1 := (lintegral_eq_zero_iff hf).mp h
    refine hR0 (Measure.measure_univ_eq_zero.mp ?_)
    refine measure_mono_null (fun x _ => ?_) h1
    exact ENNReal.coe_ne_zero.mpr (hf0 x).ne'
  let f : H → ℝ≥0∞ := fun x => w x * f₀ x⁻¹
  have hfm' : Measurable f := hw.mul (hf.comp measurable_inv)
  have hinner : ∀ h, ∫⁻ x, w x * f (x⁻¹ * h) ∂muR = C := by
    intro h
    have h1 : ∀ x, w x * f (x⁻¹ * h) = w h * f₀ (h⁻¹ * x) := by
      intro x
      change w x * (w (x⁻¹ * h) * f₀ (x⁻¹ * h)⁻¹) = _
      rw [← mul_assoc, ← hwm, mul_inv_cancel_left, mul_inv_rev, inv_inv]
    simp_rw [h1]
    have h2 : Measurable fun x => (f₀ (h⁻¹ * x) : ℝ≥0∞) := hf.comp (measurable_const_mul h⁻¹)
    rw [lintegral_const_mul _ h2, ← lintegral_map hf (measurable_const_mul h⁻¹), hR,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← hwm, mul_inv_cancel, hw1, one_mul]
  let ν₀ : Measure Y := (M.withDensity fun p => f p.2).map Prod.fst
  have key : C • M = ν₀.prod muR := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hL : ∫⁻ x, ∫⁻ p, g (p.1, x * p.2) * f p.2 ∂M ∂muR = C * ∫⁻ p, g p ∂M := by
      have h1 : ∀ x, ∫⁻ p, g (p.1, x * p.2) * f p.2 ∂M =
          ∫⁻ p, g p * (w x * f (x⁻¹ * p.2)) ∂M := by
        intro x
        have hT : Measurable fun p : Y × H => (p.1, x * p.2) :=
          measurable_fst.prodMk (measurable_snd.const_mul x)
        have hF : Measurable fun p : Y × H => g p * f (x⁻¹ * p.2) :=
          hg.mul (hfm'.comp (measurable_snd.const_mul x⁻¹))
        have h2 := lintegral_map (μ := M) hF hT
        rw [hM, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hF] at h2
        simp only [inv_mul_cancel_left] at h2
        rw [← h2]
        exact lintegral_congr fun p => mul_left_comm _ _ _
      simp_rw [h1]
      rw [lintegral_lintegral_swap]
      · rw [← lintegral_const_mul _ hg]
        refine lintegral_congr fun p => ?_
        rw [lintegral_const_mul, hinner, mul_comm]
        exact hw.mul (hfm'.comp (measurable_inv.mul_const p.2))
      · exact ((hg.comp measurable_snd).mul ((hw.comp measurable_fst).mul
          (hfm'.comp (measurable_fst.inv.mul (measurable_snd.comp measurable_snd))))).aemeasurable
    have hRt : ∫⁻ x, ∫⁻ p, g (p.1, x * p.2) * f p.2 ∂M ∂muR = ∫⁻ p, g p ∂ν₀.prod muR := by
      rw [lintegral_lintegral_swap]
      · have hG : Measurable fun u => ∫⁻ x, g (u, x) ∂muR := hg.lintegral_prod_right'
        have hG1 : Measurable fun p : Y × H => ∫⁻ x, g (p.1, x) ∂muR := hG.comp measurable_fst
        have hf2 : Measurable fun p : Y × H => f p.2 := hfm'.comp measurable_snd
        rw [lintegral_prod _ hg.aemeasurable, lintegral_map hG measurable_fst,
          lintegral_withDensity_eq_lintegral_mul _ hf2 hG1]
        refine lintegral_congr fun p => ?_
        have hg1 : Measurable fun x => g (p.1, x * p.2) :=
          hg.comp (measurable_const.prodMk (measurable_mul_const p.2))
        rw [lintegral_mul_const _ hg1,
          lintegral_mul_right_eq_self (fun x => g (p.1, x)) p.2, mul_comm]
        rfl
      · exact ((hg.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.mul (measurable_snd.comp measurable_snd)))).mul
            (hfm'.comp (measurable_snd.comp measurable_snd))).aemeasurable
    rw [lintegral_smul_measure, smul_eq_mul, ← hL, hRt]
  refine ⟨C⁻¹ • ν₀, inferInstance, ?_⟩
  ext S hS
  rw [Measure.prod_apply hS, lintegral_smul_measure, ← Measure.prod_apply hS, ← key,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hC0 hC1,
    one_mul]

/-- A weight which is multiplied by a constant under a map changes the
image of a measure by the same constant. -/
theorem hom_haar_density_map {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}
    (hT : Measurable T) {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) {c : ℝ≥0∞}
    (hc : ∀ x, ρ x = c * ρ (T x)) :
    (μ.withDensity ρ).map T = c • (μ.map T).withDensity ρ := by
  ext S hS
  have h1 : Measurable fun x => ρ (T x) := hρ.comp hT
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), Measure.smul_apply,
    withDensity_apply _ hS, setLIntegral_map hS hρ hT, smul_eq_mul,
    ← lintegral_const_mul _ h1]
  exact lintegral_congr fun x => hc x

variable {G H Y : Type*} [Group G] [Group H] (ι : H →* G) {σ : Y → G}
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace H] [MeasurableMul₂ H]
    [MeasurableInv H] [MeasurableSpace Y]
    (e : Y × H ≃ᵐ G) (he : ∀ p, e p = ι p.2 * σ p.1)

include he in
/-- Step B5: the exponent in (13.5) is forced by left invariance of dg,
up to the choice of the measure on the orbit. -/
theorem hom_haar_density_forced (hιm : Measurable ι) {dg : Measure G} [SFinite dg]
    (hdg : ∀ x : H, dg.map (fun g => ι x * g) = dg)
    (muH : Measure H) [SigmaFinite muH] [muH.IsMulRightInvariant] (hH : muH ≠ 0)
    {h : G → ℝ} (hh : Measurable h) {ℓ : H → ℝ} (hℓ : ∀ x g, h (ι x * g) = h g + ℓ x)
    (hmod : ∀ x, muH.map (fun k => x * k) = ENNReal.ofReal (Real.exp (ℓ x)) • muH) :
    ∃ ν : Measure Y, SFinite ν ∧
      dg = ((ν.prod muH).map fun p => ι p.2 * σ p.1).withDensity
        fun g => ENNReal.ofReal (Real.exp (h g)) := by
  let ρ : G → ℝ≥0∞ := fun g => ENNReal.ofReal (Real.exp (-h g))
  have hρ : Measurable ρ := hh.neg.exp.ennreal_ofReal
  let N := dg.withDensity ρ
  have hN : ∀ x : H, N.map (fun g => ι x * g) = ENNReal.ofReal (Real.exp (ℓ x)) • N := by
    intro x
    have h1 := hom_haar_density_map (μ := dg) (measurable_const_mul (ι x)) hρ
      (c := ENNReal.ofReal (Real.exp (ℓ x))) ?_
    · rwa [hdg] at h1
    · intro g
      change ENNReal.ofReal (Real.exp (-h g)) = _ * ENNReal.ofReal (Real.exp (-h (ι x * g)))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hℓ]
      congr 2
      ring
  have hℓe : ∀ x, ℓ x = h (ι x) - h 1 := fun x => by
    have h1 := hℓ x 1
    rw [mul_one] at h1
    rw [h1, add_sub_cancel_left]
  have hℓm : Measurable ℓ := by
    rw [show ℓ = fun x => h (ι x) - h 1 from funext hℓe]
    exact (hh.comp hιm).sub_const _
  have hℓa : ∀ x x', ℓ (x * x') = ℓ x + ℓ x' := by
    intro x x'
    have h1 := hℓ x (ι x')
    rw [hℓe (x * x'), map_mul, h1, hℓe x']
    ring
  have hℓ1 : ℓ 1 = 0 := by rw [hℓe, map_one, sub_self]
  have hMx : ∀ x : H, (N.map e.symm).map (fun p => (p.1, x * p.2)) =
      ENNReal.ofReal (Real.exp (ℓ x)) • N.map e.symm := by
    intro x
    have hT : Measurable fun p : Y × H => (p.1, x * p.2) :=
      measurable_fst.prodMk (measurable_snd.const_mul x)
    rw [Measure.map_map hT e.symm.measurable, ← Measure.map_smul, ← hN,
      Measure.map_map e.symm.measurable (measurable_const_mul (ι x))]
    congr 1
    funext g
    have h1 := hom_haar_orbit_fst ι e he x g
    exact Prod.ext h1.1.symm h1.2.symm
  obtain ⟨ν, hν, hM⟩ := hom_haar_forced_product (N.map e.symm) muH hH
    (w := fun x => ENNReal.ofReal (Real.exp (ℓ x))) hℓm.exp.ennreal_ofReal
    (by simp only [hℓ1, Real.exp_zero, ENNReal.ofReal_one])
    (fun x x' => by
      simp only [hℓa, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]) hMx hmod
  · refine ⟨ν, hν, ?_⟩
    have he' : (fun p : Y × H => ι p.2 * σ p.1) = e := funext fun p => (he p).symm
    have h1 : (ν.prod muH).map e = N := by
      rw [← hM, Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
    rw [he', h1]
    have h2 := hom_density_cancel (h := fun g => -h g) (dg := N) (μ := dg) hh.neg rfl
    simp only [neg_neg] at h2
    exact h2.symm

end Manin
