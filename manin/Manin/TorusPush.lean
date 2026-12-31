import Manin.TorusTransport
import Manin.TorusConjugate

/-! Proposition 8.4. The transport equality holds for measures, including
the nonnegative integrands needed to bound enlarged windows. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

variable {G N : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [WeaklyLocallyCompactSpace G]
    [MeasurableSpace N]

theorem torus_push (dg : Measure G) (dn : Measure N)
    [SFinite dg] [SFinite dn] [dg.IsMulLeftInvariant]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] [MeasurableSingletonClass Γ]
    (hΓ : IsClosed (Γ : Set G))
    {f : G → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    {c : G → N → N} {j : G → ℝ≥0∞}
    (hc : Measurable (Function.uncurry c)) (hj : Measurable j)
    (hmap : ∀ k, j k • dn.map (c k) = dn) :
    (dg.prod dn).withDensity (fun p => ENNReal.ofReal (periodize Γ f p.1)) =
      ((((Measure.count : Measure Γ).prod dn).prod
          (dg.withDensity (fun k => ENNReal.ofReal (f k)))).withDensity
            (fun p => j p.2)).map (fun p => ((p.1.1 : G) * p.2, c p.2 p.1.2)) := by
  let P (p : (Γ × N) × G) := ((p.1.1 : G) * p.2, c p.2 p.1.2)
  have hP : Measurable P :=
    ((measurable_subtype_coe.comp measurable_fst.fst).mul measurable_snd).prodMk
      (hc.comp (measurable_snd.prodMk measurable_fst.snd))
  have hd : Measurable (fun p : G × N => ENNReal.ofReal (periodize Γ f p.1)) := ((continuous_periodize hΓ hf hk).measurable.comp
    (measurable_fst : Measurable (Prod.fst : G × N → G))).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  refine (lintegral_withDensity_eq_lintegral_mul (dg.prod dn) hd hg).trans ?_
  refine Eq.trans ?_ (lintegral_map hg hP).symm
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (hj.comp measurable_snd)
    (hg.comp hP)).symm
  refine (torus_transport dg dn hΓ hf hk hn hg).trans ?_
  let F (p : Γ × G × N) := g ((p.1 : G) * p.2.1,p.2.2)
  have hF : Measurable F :=
    hg.comp (((measurable_subtype_coe.comp measurable_fst).mul measurable_snd.fst).prodMk
      measurable_snd.snd)
  exact torus_conjugate dn dg hf.measurable.ennreal_ofReal hc hj hmap hF

end Manin
