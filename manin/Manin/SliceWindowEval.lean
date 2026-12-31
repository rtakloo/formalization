import Manin.SliceWindow
import Manin.SliceContinuous
import Mathlib.MeasureTheory.Group.Measure

/-! §6.1, Step 2. Use the translated local orbit average on L² and
its continuous representative to obtain the two pointwise identities
required for the weighted chart. -/

namespace Manin

open MeasureTheory ProbabilityTheory

/-- In the chart, η identifies the selected coordinate with a local
group point. Away from the chosen tube the operator is the identity.
Inside, the action transports the evaluation at g to the point t of
the same slice, so the translated operator gives the slice integral. -/
theorem sliceSplit_of_window_action {D W ι X : Type*} {Y : ι → Type*} {Z G : Type}
    [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [OpensMeasurableSpace G] {dg : Measure D} {m : Measure Z} {μ : Measure G}
    [SFinite m] [SFinite μ] [μ.IsHaarMeasure]
    (π : Measure X) [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    {d : Z × G → D} {H : D → ℝ} {u : D → W} {ψ : W → ℝ} {U : Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {A : ∀ v, Y v → Lp ℂ 2 π → Lp ℂ 2 π}
    {P : Finset ι → Lp ℂ 2 π → Prop} {v : ι} {η : G → Y v}
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hH : Measurable H) (hH₀ : ∀ g, 0 ≤ H g)
    (hu : Measurable u) (hψ : Continuous ψ) (hψ₀ : ∀ w, 0 ≤ ψ w)
    (ho : IsOpen U) (hc : IsCompact U)
    (hHc : ∀ z, ∀ g ∈ U, ∀ k ∈ U, H (d (z,g)) = H (d (z,k)))
    (huc : ∀ z, ∀ g ∈ U, ∀ k ∈ U, u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (hη : Function.Injective η) (hyη : ∀ z g, y (d (z,g)) v = η g)
    (hrep : ∀ S w, P S w → ∃ f : C(X,ℂ), w = ContinuousMap.toLp 2 π ℂ f)
    (hout : ∀ b ∉ η '' U, A v b = id)
    (hformula : ∀ g ∈ U, ∀ w, A v (η g) w = B g⁻¹ (∫ k, B k w ∂cond μ U))
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ (f : C(X,ℂ)) k, B k (ContinuousMap.toLp 2 π ℂ f) =
      ContinuousMap.toLp 2 π ℂ (f.comp (T k)))
    (hact : ∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k))) (t : W) :
    SliceSplit ((dg.withDensity (fun g => ENNReal.ofReal (H g))).withDensity
      (fun g => ENNReal.ofReal (ψ (u g - t)))) x y (fun w => ⇑(sliceRep π w)) A P v := by
  refine sliceSplit_of_window (U := fun _ => U) hd hmap hH hH₀ hu hψ hψ₀
    (fun _ => ho.measurableSet) (fun _ => hc.measure_lt_top.ne) hHc huc hy ?_ t
  intro S _ w hw z g
  rw [hyη]
  constructor
  · intro hg
    have hn : η g ∉ η '' U := by
      rintro ⟨k, hk, hkg⟩
      exact hg (hη hkg ▸ hk)
    exact congrFun (hout _ hn) w
  · intro hg
    obtain ⟨f, rfl⟩ := hrep S w hw
    simp only [hformula g hg, sliceRep_toLp]
    exact (slice_eval_of_action π B (d := fun k => x (d (z,k))) (μ := μ) (S := U)
      (g := g) f hT (hr f) (hact z g)).2

end Manin
