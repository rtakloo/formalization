import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Support

/-! Proposition 8.4. The section and boundary coordinates combine the
two compact tests into one test for a translated box. The lattice
index enters the integral through the given measure identity. -/

namespace Manin

open MeasureTheory Set

variable {W V L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : W ≃L[ℝ] V × L) {ψ : V → ℂ} {g : L → ℂ}

noncomputable def torusWindow (ψ : V → ℂ) (g : L → ℂ) (w : W) : ℂ :=
  ψ (e w).1 * g (e w).2

theorem continuous_torusWindow (hψ : Continuous ψ) (hg : Continuous g) :
    Continuous (torusWindow e ψ g) :=
  (hψ.comp e.continuous.fst).mul (hg.comp e.continuous.snd)

theorem compact_torusWindow (hψ : HasCompactSupport ψ) (hg : HasCompactSupport g) :
    HasCompactSupport (torusWindow e ψ g) := by
  have h : IsCompact (tsupport ψ ×ˢ tsupport g) := (show IsCompact (tsupport ψ) from hψ).prod hg
  refine exists_compact_iff_hasCompactSupport.mp ⟨_, h.image e.symm.continuous, fun w hw => ?_⟩
  by_contra hn
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hn
  exact hw ⟨e w, ⟨subset_closure h₁, subset_closure h₂⟩, e.symm_apply_apply w⟩

@[simp]
theorem torusWindow_translate (ψ : V → ℂ) (g : L → ℂ) (w : W) (t : V) :
    torusWindow e ψ g (w - e.symm (t, 0)) = ψ ((e w).1 - t) * g (e w).2 := by
  simp only [torusWindow, map_sub, e.apply_symm_apply, Prod.fst_sub, Prod.snd_sub, sub_zero]

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace L] [BorelSpace L] {du : Measure W} {dt : Measure V} {dℓ : Measure L}
    [SFinite dt] [SFinite dℓ]

theorem integral_torusWindow {i : ℕ}
    (h : du.map e = ENNReal.ofReal (i : ℝ) • dt.prod dℓ)
    (hψ : Continuous ψ) (hg : Continuous g) :
    (∫ w, torusWindow e ψ g w ∂du) =
      (i : ℂ) * (∫ t, ψ t ∂dt) * (∫ l, g l ∂dℓ) := by
  have he : Measurable e := e.continuous.fst.measurable.prodMk e.continuous.snd.measurable
  have hm : Measurable (fun z : V × L => ψ z.1 * g z.2) :=
    (hψ.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  rw [show (∫ w, torusWindow e ψ g w ∂du) = ∫ z, ψ z.1 * g z.2 ∂du.map e from
    (integral_map_of_stronglyMeasurable he hm.stronglyMeasurable).symm,
    h, integral_smul_measure, ENNReal.toReal_ofReal (Nat.cast_nonneg i), Complex.real_smul,
    Complex.ofReal_natCast, integral_prod_mul ψ g, mul_assoc]

end Manin
