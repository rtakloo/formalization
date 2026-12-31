import Manin.SliceLocal
import Manin.SliceTubeAction
import Manin.SliceWindowEval
import Manin.NilScalar

/-! Corollary 6.4. At a good place only a product chart for Haar
measure and the group action are needed in addition to the local data. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {D W ι X C : Type*} {Y : ι → Type*} {Z G : Type}
    [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [BorelSpace G] [MeasurableMul G] {dg : Measure D} {m : Measure Z} {μ : Measure G}
    [SFinite m] [SFinite μ] [μ.IsHaarMeasure]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)]
    {T : G → C(X,X)} {d : Z × G → D} {κ : W →L[ℝ] ℝ} {u : D → W} {ψ : W → ℝ} {U : Set G}
    {x : D → X} {y : D → (∀ v, Y v)} {v : ι} {η : G → Y v}
    {R : C → X → X} {χ : C → ℂ} {L : ι → Set (X → X)}
    {bad : Finset ι} {ρ : ℝ} {ν : Measure D}

theorem sliceAt_of_tube (B : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-κ (u g)))))
    (hu : Measurable u) (hψ : Continuous ψ) (hn : ∀ w, 0 ≤ ψ w)
    (hd : Measurable d) (hmap : (m.prod μ).map d = dg)
    (hc : IsCompact U) (ho : IsOpen U) (hi : Function.Injective η)
    (he : IsOpenMap η) (hη : Continuous η) (hv : v ∉ bad) (hρ : 0 ≤ ρ)
    (huc : ∀ z, ∀ g ∈ U, ∀ k ∈ U, u (d (z,g)) = u (d (z,k)))
    (hy : ∀ z g k j, j ≠ v → y (d (z,g)) j = y (d (z,k)) j)
    (hyη : ∀ z g, y (d (z,g)) v = η g)
    (hT : Continuous (fun p : G × X => T p.1 p.2))
    (hr : ∀ t f, B t (ContinuousMap.toLp 2 π ℂ f) = ContinuousMap.toLp 2 π ℂ (f.comp (T t)))
    (hact : ∀ z g k, T (g⁻¹*k) (x (d (z,g))) = x (d (z,k)))
    (hphase : ∀ t z a, ∃ z', χ z' = χ z ∧ T t (R z a) = R z' (T t a))
    (hcomm : ∀ i ∉ bad, i ≠ v → ∀ F ∈ L i, ∀ t a, T t (F a) = F (T t a))
    (hsq : U.Nonempty → ∀ f : C(X,ℂ), (∀ z a, f (R z a) = χ z * f a) → sliceLevel L v f →
      ‖∫ t, B t (ContinuousMap.toLp 2 π ℂ f) ∂cond μ U‖ ^ 2 ≤
        ‖ContinuousMap.toLp 2 π ℂ f‖ ^ 2 * ρ ^ 2) :
    SliceAt π x y (nilWindow ν u ψ) R χ L bad ρ v (η '' U) := by
  obtain ⟨A,hA,hout,hf,hstep⟩ := exists_tube_operator B hc ho hi he hη hv hρ hT hr hphase hcomm hsq
  refine ⟨A,hA,hstep,fun F hF t => ?_⟩
  subst ν
  have hH : Measurable (fun g => Real.exp (-κ (u g))) :=
    Real.measurable_exp.comp (κ.continuous.measurable.comp hu).neg
  refine sliceSplit_of_window_action π B hd hmap hH (fun _ => (Real.exp_pos _).le) hu hψ hn
    ho hc ?_ huc hy hi hyη ?_ (by rw [hF]; exact hout) (by rw [hF]; exact hf) hT
    (fun f k => hr k f) hact t
  · intro z g hg k hk
    rw [huc z g hg k hk]
  · intro S w hw
    obtain ⟨f,h,_⟩ := admissible_phase hw
    exact ⟨f,h⟩

end Manin
