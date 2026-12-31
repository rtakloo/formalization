import Manin.NilFromPlaces
import Manin.NilSplitTubes

/-! End of §6. The split place estimates for the nontrivial characters
are independent of both the real window and the central eigenfunction. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped NNReal ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {I Arch : Type} [DecidableEq I] [Fintype Arch]
    (F : I → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    {D : Type} {E X G : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D] [MeasurableMul D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)] {ν : Measure D} {u : D → (E →L[ℝ] ℝ)}
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {x : D → X}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {Y : NilPlace K Arch → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [BorelSpace (∀ v, Y v)]
    [∀ v, BorelSpace (Y v)] [TopologicalSpace.PseudoMetrizableSpace (∀ v, Y v)]
    {O : NilPlace K Arch → Type} [∀ v, Nonempty (O v)] [∀ v, MeasurableSpace (O v)]
    [∀ v, TopologicalSpace (O v)] [∀ v, BorelSpace (O v)]
    [∀ v, Group (O v)] [∀ v, IsTopologicalGroup (O v)]
    [∀ v, SecondCountableTopology (O v)] [∀ v, MeasurableMul (O v)]
    {μ : ∀ v, Measure (O v)} [∀ v, IsFiniteMeasure (μ v)] [∀ v, (μ v).IsOpenPosMeasure]
    {η : ∀ v, O v → Y v} {ρ : I → ℝ} {w : ∀ v, O v → I → ℝ}
    {y : D → (∀ v, Y v)}
    {Γ : Subgroup D} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ D]
    {dg : Measure D} [dg.IsMulLeftInvariant] [SMulInvariantMeasure Γ D dg]
    [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure] {s : Set D}
    {T : CountingData Γ (∀ v, Y v) (E →L[ℝ] ℝ)} {a : E} {C : Set E} {b : I → E}
    {act : D × (∀ v, Y v) → (∀ v, Y v)}

theorem nil_distribution_of_split_tubes {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ)) (hcoord : ∀ t i, e t i = t (b i))
    (hbnd : ∀ i, b i ∈ C ∧ b i ≠ 0) (hdt : dt.map e = volume)
    (hH : GroupHeight T (ContinuousLinearMap.apply ℝ ℝ a) u y)
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-u g a))))
    (hΓ : IsClosed (Γ : Set D)) (hp : IsOpenMap x) (hx : Continuous x)
    (hs : Function.Surjective x) (hinv : ∀ (γ : Γ) g, x (γ • g) = x g)
    (hfiber : ∀ g g', x g = x g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map x)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g h, y (g*h) = act (h, y g))
    (hρ : ∀ j, 0 < ρ j) (hη : ∀ v, IsOpenEmbedding (η v)) (hdense : ∀ v, DenseRange (η v))
    (hw : ∀ v, Measurable (w v)) (hpres : ∀ S, NilPresentation F ρ μ η w ν (e ∘ u) y S)
    (loc : ∀ v, D → O v) (hloc : ∀ g v, y g v = η v (loc v g))
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (L : NilPlace K Arch → Set (X → X))
    (hL : ∀ U, Level U → ∀ᶠ i in cofinite, ∀ g ∈ L i, ∃ k ∈ U, g = V k)
    (ht : ∀ n < d, ∀ f ∈ phaseCharacters (H n), (∃ z, conj (f (q n z)) ≠ 1) →
      NilSplitTubes dg π x y u (R n) (fun z => conj (f (q n z))) L μ η)
    (hω : T.omega =
      letI : ∀ v, IsProbabilityMeasure (peyreProbability (nilCorrected F μ η v)) :=
        fun v => @peyreProbability_isProbabilityMeasure _ _ _ (nil_corrected_finite F v)
          (nil_corrected_ne_zero F (fun i => (hη i).continuous) v)
      (Real.toNNReal (∏ j, ρ j) * nilLocalMass F μ η) •
        Measure.infinitePi (fun v => peyreProbability (nilCorrected F μ η v)))
    (hβ : T.beta = 1)
    (j : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (T.b-1) → ℝ) × ℝ)) (hj : ∀ t, (j t).2 = t a)
    (hσ : T.sigma = quotientSlice dt j C) (hint : a ∈ interior C)
    {S : Finset E}
    (hgen : C ⊆ closure {z | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ z = ∑ g ∈ S, c g • g})
    (hpos : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g)
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ γ, L ≤ T.multiheight γ g)
    {J : Finset (NilPlace K Arch)} {f : ∀ v, O v → ℂ}
    (hf : ∀ v ∈ J, IsLocallyConstant (f v)) (hbound : ∀ v ∈ J, ∃ C : ℝ, ∀ z, ‖f v z‖ ≤ C)
    {φ : (∀ v, Y v) → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
      let Φ := nilLocalTest J φ (fun v => nilOrbitTest (hη v) (f v))
      TranslatedAlong T dt (deepFilter C) id ∧ CompactTranslated T dt C ∧
      Formula5 T ∧ closure (range T.adelic) = univ ∧ 0 < T.alpha * T.beta * T.tau ∧
      Asymptotics.IsEquivalent atTop (fun B : ℝ => ((T.window B).card : ℝ))
        (fun B => T.alpha * T.beta * T.tau * scale T.b B) ∧
      (∀ g, Φ (y g) = φ (y g) * ∏ v ∈ J, f v (loc v g)) ∧
      Integrable Φ T.omega ∧
      TendstoUniformly (fun B k => nilAngular
        (nilShift T (ContinuousLinearMap.apply ℝ ℝ a) u y hH k) Φ ψ B)
        (fun _ => testConstant T Φ ψ) atTop ∧
      ∀ W : ℝ → ℂ, ContinuousOn W (Ioi 0) → HasCompactSupport (fun r : Ioi (0:ℝ) => W r) →
        ∃ L : ℝ, 0 < L ∧ (∀ z > L, W (Real.exp z) = 0) ∧
          TendstoUniformly (fun B k => nilSmooth
            (nilShift T (ContinuousLinearMap.apply ℝ ℝ a) u y hH k) Φ ψ W L B)
            (fun _ => (∫ r in Ioi 0, W r) * testConstant T Φ ψ) atTop := by
  let m := fun v => peyreProbability (nilCorrected F μ η v)
  have hc := fun v => (hη v).continuous
  letI : ∀ v, IsFiniteMeasure (nilCorrected F μ η v) := fun v => nil_corrected_finite F v
  letI : ∀ v, IsProbabilityMeasure (m v) :=
    fun v => peyreProbability_isProbabilityMeasure (nil_corrected_ne_zero F hc v)
  have hu := continuous_groupHeight hH
  obtain ⟨_,hb,_⟩ := nil_volume_of_presentations F hρ hc hw
    (e.continuous.comp hu).measurable hH.continuous.measurable hpres
  refine nil_distribution_of_presentations F dt V Level R q e hcoord hbnd hdt hH hν hΓ hp hx
    hs hinv hfiber hd hπ ha h1 he hρ hη hdense hw hpres loc hloc htrans hlast hR hlev hact
    ?_ hω hβ j hj hσ hint hgen hpos hlow hf hbound hφ hψ
  intro ψ' hψ' hk hn n hnd K' hK
  exact nil_phase_of_tubes (κ := ContinuousLinearMap.apply ℝ ℝ a) (a := fun v => (nilArtin F v)⁻¹)
    (μ := μ) m (fun _ => rfl) (fun v => inv_pos.mpr (nilArtin_pos F v)) hη hν
    (volumeBoxBound_of_coordinates e hb) hu.measurable hψ' hk hn hL hK (ht n hnd)

end Manin
