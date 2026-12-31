import Manin.BigRestrictedDensity

/-! Transfer an exceptional block and a restricted product to the group
or fiber. The measure identity is assumed for the unweighted Haar
measure. The tilted identity follows from factorization of the height. -/
namespace Manin
open MeasureTheory Filter Set

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {R : ∀ i, Set (X i)}
    {m : Measure ↥(restrictedSpace R)}
    {A : Type*} [Fintype A] {Z : A → Type*} [∀ j, MeasurableSpace (Z j)]
    {Y : Type*} [MeasurableSpace Y]

theorem big_density_map
    (dg : ∀ i, Measure (X i)) [∀ i, SigmaFinite (dg i)] (w : ∀ i, X i → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i x, 0 ≤ w i x)
    (hi : ∀ i, Integrable (w i) (dg i))
    (hR : ∀ i, MeasurableSet (R i)) (hu : ∀ i, ∀ x ∈ R i, w i x = 1)
    (hm : ∀ n, (m.restrict (bigStage R n)).map (bigPrefix R n) =
      Measure.pi (fun i : Fin n => dg i))
    {μ : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    (he : ∀ i, μ i = bumpMeasure (dg i) (w i)) (hunit : ∀ i, μ i (R i) = 1)
    (hp : ∀ i, μ i (R i) ≠ 0) (hs : Summable fun i => ‖(μ i).real (R i) - 1‖)
    (dz : ∀ j, Measure (Z j)) [∀ j, SigmaFinite (dz j)] (v : ∀ j, Z j → ℝ)
    (hv : ∀ j, Measurable (v j)) (hvn : ∀ j z, 0 ≤ v j z)
    (hvi : ∀ j, Integrable (v j) (dz j))
    {ν : ∀ j, Measure (Z j)} (hν : ∀ j, ν j = bumpMeasure (dz j) (v j))
    {p : ↥(restrictedSpace R) × (∀ j, Z j) → Y} {dy : Measure Y} {W : Y → ℝ}
    (hπ : Measurable p) (hy : dy = (m.prod (Measure.pi dz)).map p)
    (hW : Measurable W)
    (hprod : ∀ x, W (p x) = (∏' i, w i (x.1.val i)) * ∏ j, v j (x.2 j)) :
    bumpMeasure dy W = ((restrictedMeasure hp hR hs).prod (Measure.pi ν)).map p := by
  have hν' : Measure.pi ν = bumpMeasure (Measure.pi dz) (fun z => ∏ j, v j (z j)) := by
    rw [big_pi_density dz v hvi hvn,funext hν]
  have hv' : Measurable (fun z : ∀ j, Z j => ∏ j, v j (z j)) :=
    Finset.measurable_prod _ fun j _ => (hv j).comp (measurable_pi_apply j)
  rw [hy,big_map_density hπ hW,hν',← big_restricted_density dg w hw hn hi hR hu hm he hunit hp hs]
  unfold bumpMeasure
  rw [prod_withDensity (big_stage_measurable w hw hu).ennreal_ofReal hv'.ennreal_ofReal]
  apply congrArg (Measure.map p)
  apply congrArg (m.prod (Measure.pi dz)).withDensity
  funext x
  have hpos : 0 ≤ ∏' i, w i (x.1.val i) := by
    obtain ⟨n,hx⟩ := eventually_atTop.mp x.1.property
    rw [big_stage_product w hu (x := x.1) (n := n) hx]
    exact Finset.prod_nonneg fun i _ => hn i _
  dsimp only [Function.comp_apply]
  rw [hprod,ENNReal.ofReal_mul hpos]

end Manin
