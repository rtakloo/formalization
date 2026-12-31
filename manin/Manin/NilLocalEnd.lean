import Manin.NilTranslates
import Manin.NilNull
import Manin.NilLocalTest

/-! End of §6. Include bounded locally constant factors on finitely
many open orbits whose complements have probability zero. -/
namespace Manin
open MeasureTheory Filter Topology Set
open scoped NNReal

variable {D E X G I : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [MeasurableSpace D] [BorelSpace D] [MeasurableMul D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)] {ν : Measure D} {u : D → (E →L[ℝ] ℝ)}
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure] {dw : Measure (I → ℝ)} {M : ℝ≥0}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {x : D → X}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : G → X → X) (Level : Subgroup G → Prop)
    {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, CompactSpace (Y v)] [∀ v, T2Space (Y v)] [BorelSpace (∀ v, Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)] {y : D → (∀ v, Y v)}
    {Γ : Subgroup D} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ D]
    {dg : Measure D} [dg.IsMulLeftInvariant] [SMulInvariantMeasure Γ D dg]
    [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure] {s : Set D}
    {T : CountingData Γ (∀ v, Y v) (E →L[ℝ] ℝ)} {a : E} {C : Set E} {b : I → E}
    {act : D × (∀ v, Y v) → (∀ v, Y v)}

theorem nil_local_tests_of_actions {Z H : ℕ → Type*}
    [∀ n, Group (Z n)] [∀ n, TopologicalSpace (Z n)]
    [∀ n, Group (H n)] [∀ n, TopologicalSpace (H n)] [∀ n, IsTopologicalGroup (H n)]
    [∀ n, CompactSpace (H n)] [∀ n, T2Space (H n)] [∀ n, SecondCountableTopology (H n)]
    (R : ∀ n, Z n → X → X) (q : ∀ n, Z n →* H n) {d : ℕ}
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ)) (hcoord : ∀ t i, e t i = t (b i))
    (hbnd : ∀ i, b i ∈ C ∧ b i ≠ 0) (hdt : dt.map e = dw)
    (hH : GroupHeight T (ContinuousLinearMap.apply ℝ ℝ a) u y)
    (hν : ν = dg.withDensity (fun g => ENNReal.ofReal (Real.exp (-u g a))))
    (hΓ : IsClosed (Γ : Set D)) (hp : IsOpenMap x) (hx : Continuous x)
    (hs : Function.Surjective x) (hinv : ∀ (γ : Γ) g, x (γ • g) = x g)
    (hfiber : ∀ g g', x g = x g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map x)
    (ha : Continuous act) (h1 : ∀ z, act (1,z) = z)
    (he : ∀ g h, y (g*h) = act (h, y g))
    (hb : VolumeBoxBound ν (e ∘ u)) (hv : UntwistedLimit ν y (e ∘ u) (M • Measure.infinitePi m) dw)
    (htrans : ∀ w z, ∃ g, R 0 g w = z) (hlast : ∀ g w, R d g w = w)
    (hR : ∀ n < d, ∀ g, MeasurePreserving (R n g) π π)
    (hlev : LevelAction V Level)
    (hact : ∀ n < d, CentralAction V (R n) (R (n+1)) (q n))
    (hph : ∀ f : (E →L[ℝ] ℝ) → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0 ≤ f w) →
      ∀ n < d, ∀ K ∈ centralGenerators (R n) (R (n+1)) V Level (q n),
        PhaseSlices m π x y (nilWindow ν u f) (R n) K)
    (hω : T.omega = M • Measure.infinitePi m) (hM : 0 < M)
    [∀ v, (m v).IsOpenPosMeasure] [∀ v, OpensMeasurableSpace (Y v)]
    (hβ : T.beta = 1)
    (j : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (T.b-1) → ℝ) × ℝ)) (hj : ∀ t, (j t).2 = t a)
    (hσ : T.sigma = quotientSlice dt j C) (hint : a ∈ interior C)
    {S : Finset E}
    (hgen : C ⊆ closure {z | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ z = ∑ g ∈ S, c g • g})
    (hpos : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g)
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ γ, L ≤ T.multiheight γ g)
    [T.omega.OuterRegular]
    {J : Finset ι} {U : ∀ v, Set (Y v)} {f : ∀ v, U v → ℂ}
    (hU : ∀ v ∈ J, IsOpen (U v)) (hnull : ∀ v ∈ J, m v (U v)ᶜ = 0)
    (hf : ∀ v ∈ J, IsLocallyConstant (f v)) (hbound : ∀ v ∈ J, ∃ C : ℝ, ∀ z, ‖f v z‖ ≤ C)
    {φ : (∀ v, Y v) → ℂ} {ψ : (E →L[ℝ] ℝ) → ℂ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
      Integrable (nilLocalTest J φ f) T.omega ∧
      TendstoUniformly (fun B k => nilAngular
        (nilShift T (ContinuousLinearMap.apply ℝ ℝ a) u y hH k) (nilLocalTest J φ f) ψ B)
        (fun _ => testConstant T (nilLocalTest J φ f) ψ) atTop ∧
      ∀ W : ℝ → ℂ, ContinuousOn W (Ioi 0) → HasCompactSupport (fun r : Ioi (0:ℝ) => W r) →
        ∃ L : ℝ, 0 < L ∧ (∀ z > L, W (Real.exp z) = 0) ∧
          TendstoUniformly (fun B k => nilSmooth
            (nilShift T (ContinuousLinearMap.apply ℝ ℝ a) u y hH k) (nilLocalTest J φ f) ψ W L B)
            (fun _ => (∫ r in Ioi 0, W r) * testConstant T (nilLocalTest J φ f) ψ) atTop := by
  have ht := nil_translates_of_actions dt V Level m R q e hcoord hbnd hdt hH hν hΓ hp hx hs hinv
    hfiber hd hπ ha h1 he hb hv htrans hlast hR hlev hact hph hω hM hβ j hj hσ hint hgen hpos hlow
  have hZ := isClosed_nilLocalBad hU
  have hz : T.omega (nilLocalBad J U) = 0 := by
    rw [hω]
    exact measure_nilLocalBad m M hU hnull
  have hcont := continuousOn_nilLocalTest hφ hf
  obtain ⟨C,_,hC⟩ := bounded_nilLocalTest hφ hbound
  letI := T.omega_finite
  let F := nilShift T (ContinuousLinearMap.apply ℝ ℝ a) u y hH
  refine ⟨integrable_nil_boundary hZ hz hcont ⟨C,hC⟩,
    nil_angular_null F hZ hz hcont ⟨C,hC⟩ hψ (fun g χ hg hχ => (ht g χ hg hχ).1), ?_⟩
  intro W hW hk
  obtain ⟨L,hL,hcut⟩ := exists_nil_exp_cutoff hk
  exact ⟨L,hL,hcut,nil_smooth_null F hZ hz hcont ⟨C,hC⟩ hψ hW hk hcut
    (fun g χ hg hχ => (ht g χ hg hχ).2)⟩

end Manin
