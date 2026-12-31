import Manin.Period
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Proposition 8.4. Transport the nonnegative periodization integral
by translating the first variable of the product measure. The identity
holds before establishing finiteness of either side. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

variable {G N : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace N]

theorem torus_transport (dg : Measure G) (dn : Measure N)
    [SFinite dg] [SFinite dn] [dg.IsMulLeftInvariant]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] (hΓ : IsClosed (Γ : Set G))
    {f : G → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    {g : G × N → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (periodize Γ f p.1) * g p ∂dg.prod dn) =
      ∫⁻ p, ∑' γ : Γ, ENNReal.ofReal (f p.1) * g ((γ : G) * p.1, p.2) ∂dg.prod dn := by
  let F := fun (γ : Γ) (p : G × N) => ENNReal.ofReal (f ((γ : G)⁻¹ * p.1)) * g p
  let H := fun (γ : Γ) (p : G × N) => ENNReal.ofReal (f p.1) * g ((γ : G) * p.1, p.2)
  have hF (γ : Γ) : Measurable (F γ) :=
    (hf.measurable.comp ((measurable_const_mul (γ : G)⁻¹).comp measurable_fst)).ennreal_ofReal.mul hg
  have hH (γ : Γ) : Measurable (H γ) :=
    (hf.measurable.comp measurable_fst).ennreal_ofReal.mul
      (hg.comp (((measurable_const_mul (γ : G)).comp measurable_fst).prodMk measurable_snd))
  have hp (p : G × N) : ENNReal.ofReal (periodize Γ f p.1) * g p = ∑' γ : Γ, F γ p := by
    have hs : Summable (fun γ : Γ => f ((γ : G) * p.1)) :=
      summable_of_finite_support (finite_periodize_support hΓ hk p.1)
    have hi : Summable (fun γ : Γ => f ((γ : G)⁻¹ * p.1)) :=
      ((Equiv.inv Γ).summable_iff (f := fun γ : Γ => f ((γ : G) * p.1))).mpr hs
    rw [← periodize_inv_tsum, ENNReal.ofReal_tsum_of_nonneg (fun _ => hn _) hi]
    exact ENNReal.tsum_mul_right.symm
  have he (γ : Γ) : (∫⁻ p, F γ p ∂dg.prod dn) = ∫⁻ p, H γ p ∂dg.prod dn := by
    have hT : MeasurePreserving (fun p : G × N => ((γ : G) * p.1, p.2))
        (dg.prod dn) (dg.prod dn) :=
      (measurePreserving_mul_left dg (γ : G)).prod (MeasurePreserving.id dn)
    rw [← hT.lintegral_comp (hF γ)]
    simp only [F, H, inv_mul_cancel_left]
  simp_rw [hp]
  rw [lintegral_tsum (fun γ => (hF γ).aemeasurable),
    lintegral_tsum (fun γ => (hH γ).aemeasurable)]
  exact tsum_congr he

end Manin
