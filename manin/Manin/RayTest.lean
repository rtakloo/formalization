import Manin.Translated
import Manin.Transverse
import Mathlib.MeasureTheory.Integral.Prod

/-! The test in the transverse integral on p. 31 is a translate
of a fixed compactly supported function on the height space. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P A V W : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : CountingData P A V} (e : V ≃L[ℝ] W × ℝ)
    {q : ℝ → ℝ} {ρ : W → ℝ}

noncomputable def rayTest (q : ℝ → ℝ) (ρ : W → ℝ) (w : V) : ℝ :=
  ρ (e w).1 * q (e w).2

omit [MeasurableSpace V] in
theorem continuous_rayTest (hq : Continuous q) (hρ : Continuous ρ) :
    Continuous (rayTest e q ρ) :=
  (hρ.comp e.continuous.fst).mul (hq.comp e.continuous.snd)

omit [MeasurableSpace V] in
theorem compact_rayTest (hq : HasCompactSupport q) (hρ : HasCompactSupport ρ) :
    HasCompactSupport (rayTest e q ρ) := by
  have h : IsCompact (tsupport ρ ×ˢ tsupport q) := (show IsCompact (tsupport ρ) from hρ).prod hq
  refine exists_compact_iff_hasCompactSupport.mp ⟨_, h.image e.symm.continuous, fun w hw => ?_⟩
  contrapose! hw
  obtain ⟨hr, hz⟩ := mul_ne_zero_iff.mp hw
  exact ⟨e w, ⟨subset_closure hr, subset_closure hz⟩, e.symm_apply_apply w⟩

/-- The splitting of the lattice measure fixes the Haar normalization.
No coordinate determinant is inserted into the limiting coefficient. -/
theorem integral_rayTest [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] {dt : Measure V} {ν : Measure W} [ν.IsAddHaarMeasure]
    (hdt : dt.map e = ν.prod volume)
    (hq : Continuous q) (hρ : Continuous ρ) (hn : (∫ w, ρ w ∂ν) = 1) :
    (∫ w, rayTest e q ρ w ∂dt) = ∫ z, q z := by
  have h : Continuous (fun p : W × ℝ => ρ p.1 * q p.2) :=
    (hρ.comp continuous_fst).mul (hq.comp continuous_snd)
  rw [show (∫ w, rayTest e q ρ w ∂dt) = ∫ p, ρ p.1 * q p.2 ∂dt.map e from
    (integral_map_of_stronglyMeasurable e.continuous.measurable h.stronglyMeasurable).symm,
    hdt, integral_prod_mul, hn, one_mul]

theorem translatedWeight_rayTest (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (φ : A → ℂ) (q : ℝ → ℝ) (ρ : W → ℝ) (B : ℝ) (v : W) (x : P) :
    translatedWeight D φ (rayTest e q ρ) (Real.log B • e.symm (v,1)) x =
      φ (D.adelic x) * ((q (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ) *
      (ρ ((e (D.multiheight x)).1 - Real.log B • v) : ℂ) := by
  simp only [translatedWeight, rayTest, map_sub, map_smul, e.apply_symm_apply, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, he, smul_eq_mul, mul_one,
    Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem transverseSum_eq_sum (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ) (ρ : W → ℝ) (R B : ℝ) (v : W) :
    transverseSum D e φ ψ q ρ R B v = ∑ x ∈ D.window (B * Real.exp R),
      ψ ((Real.log B)⁻¹ • D.multiheight x) *
        translatedWeight D φ (rayTest e q ρ) (Real.log B • e.symm (v,1)) x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [translatedWeight_rayTest e he]
  ring

/-- All terms of the untruncated translated sum lie within the same height
window. This includes terms at the upper displacement endpoint. -/
theorem tsum_rayTest_eq_sum (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (φ : A → ℂ) (ρ : W → ℝ) {R B : ℝ} (hR : ∀ z, R < z → q z = 0)
    (hB : 1 < B) (v : W) :
    (∑' x, translatedWeight D φ (rayTest e q ρ) (Real.log B • e.symm (v,1)) x) =
      ∑ x ∈ D.window (B * Real.exp R),
        translatedWeight D φ (rayTest e q ρ) (Real.log B • e.symm (v,1)) x := by
  refine tsum_eq_sum fun x hx => ?_
  rw [mem_exp_window_iff D hB, not_le] at hx
  rw [translatedWeight_rayTest e he]
  simp [hR _ hx]

end Manin
