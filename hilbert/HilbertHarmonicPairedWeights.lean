import HilbertHarmonicShellEndpoints

/-! §29, lines 6965–6976. Switch the signed comparison on a paired
packet to the full product filter. Tests and events are allowed to vary
with both cutoffs and the coefficients may use other representatives. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

local notation "P" => FinitePlace F

section Product
variable {V : Type} [Fintype V]

def harmonicProductFilter (V : Type) [Fintype V] : Filter (V → ℕ) :=
  Filter.comap (fun h : V → ℕ => ∏ j, 2*(h j:ℝ)) atTop ⊓ 𝓟 {h | ∀ j, 2 ≤ h j}

theorem harmonic_product_cutoff (p : (V → ℕ) → Prop) :
    (∀ᶠ h in harmonicProductFilter V, p h) ↔
      ∃ B : ℝ, ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → B ≤ ∏ j, 2*(h j:ℝ) → p h := by
  rw [harmonicProductFilter,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun h hh k => hB _ k h rfl hh⟩
  rintro ⟨B,hB⟩
  exact ⟨B,fun y hy h e hh => hB h hh (hy.trans_eq e.symm)⟩

/-- Every admissible tuple occurs, and the finitely many exceptions to
an eventual assertion have bounded product. -/
theorem harmonic_product_filter (H : ℕ → V → ℕ) (hh : ∀ n j, 2 ≤ H n j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (covers : ∀ h : V → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h) :
    Filter.map H atTop = harmonicProductFilter V := by
  apply Filter.ext'
  intro p
  rw [eventually_map,harmonic_product_cutoff]
  constructor
  · intro hp
    obtain ⟨m,hm⟩ := eventually_atTop.mp hp
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    obtain ⟨a,ha⟩ := ((Set.finite_Iio m).image K).bddAbove
    refine ⟨a+1,?_⟩
    intro h hmin
    obtain ⟨n,rfl⟩ := covers h hmin
    intro hn
    apply hm n
    by_contra! lt
    have small : K n ≤ a := ha ⟨n,lt,rfl⟩
    exact not_le_of_gt (lt_add_one a) (hn.trans small)
  rintro ⟨B,hB⟩
  exact (hK.eventually (eventually_ge_atTop B)).mono fun n hn => hB (H n) (hh n) hn

end Product

/-- Matching masses on the original row suffice for the exact supremum
over events. No information on its complement is needed. -/
theorem harmonic_paired_event (s : Finset ι) (f : ι → ι) (hf : Function.Involutive f)
    (r : ℝ) (d m : ι → ℝ) (eq : ∀ i ∈ s, d i = m (f i)) :
    adjointEventError s r d = adjointEventError (s.image f) r m := by
  have le (t : Finset ι) (a b : ι → ℝ) (e : ∀ i ∈ t, a i = b (f i)) :
      adjointEventError t r a ≤ adjointEventError (t.image f) r b := by
    apply Finset.sup'_le
    intro u hu
    have sub := mem_powerset.mp hu
    have h := adjoint_event_le (t.image f) (u.image f) r b (image_subset_image sub)
    rw [card_image_of_injective _ hf.injective,sum_image hf.injective.injOn] at h
    have sums : ∑ i ∈ u, a i = ∑ i ∈ u, b (f i) := sum_congr rfl fun i hi => e i (sub hi)
    rw [sums]
    exact h
  apply le_antisymm (le s d m eq)
  have back : (s.image f).image f = s := by
    rw [image_image,show f ∘ f = id from funext hf,image_id]
  have rev : ∀ i ∈ s.image f, m i = d (f i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [hf j,eq j hj]
  simpa only [back] using le _ m d rev

def harmonicSignedTest (s : Finset ι) (r : ℝ) (d : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ u : ι → ℂ, (∀ i ∈ s, ‖u i‖ ≤ 1) →
    ‖(r:ℂ) * ∑ i ∈ s, u i - ∑ i ∈ s, u i * (d i:ℂ)‖ < ε

theorem harmonic_paired_tests (s : Finset ι) (f : ι → ι) (hf : Function.Involutive f)
    (r : ℝ) (d m : ι → ℝ) (eq : ∀ i ∈ s, d i = m (f i))
    (ε : ℝ) (tests : harmonicSignedTest (s.image f) r m ε) :
    harmonicSignedTest s r d ε ∧ ∀ t ⊆ s, |r * t.card - ∑ i ∈ t, d i| < ε := by
  constructor
  · intro u hu
    have b : ∀ i ∈ s.image f, ‖u (f i)‖ ≤ 1 := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [hf j]
      exact hu j hj
    have h := tests (fun i => u (f i)) b
    rw [sum_image hf.injective.injOn,sum_image hf.injective.injOn] at h
    simp only [show ∀ i, f (f i) = i from hf] at h
    have sums : ∑ i ∈ s, u i * (d i:ℂ) = ∑ i ∈ s, u i * (m (f i):ℂ) := by
      exact sum_congr rfl fun i hi => by rw [eq i hi]
    rw [sums]
    exact h
  intro t ht
  have h := adjoint_indicator_sup (s.image f) (s.image f) (Subset.refl _) r m ε tests
  rw [← harmonic_paired_event s f hf r d m eq] at h
  exact (adjoint_event_le s t r d ht).trans_lt h

/-- The coefficients can be selected independently for each tuple and
cutoff. The supremum is taken inside the weight limsup. -/
def harmonicPairedLaw (E : Finset P) (H : ℕ → InfinitePlace F → ℕ)
    (ρ : ℕ → Finset ι) (f : ι → ι) (C : ℝ)
    (occ : ℕ → ι → Finset P → ℂ → Prop) : Prop :=
  let idx := Function.invFun H
  let row := fun h => ρ (idx h)
  let r := fun h : InfinitePlace F → ℕ => C / (∏ j, ((↑(2*h j:ℕ):ℝ)-1))
  let actual := fun a : ℝ → (InfinitePlace F → ℕ) → ι → ℂ =>
    ∀ᶠ R in atTop, ∀ᶠ h in harmonicProductFilter (InfinitePlace F), ∀ i ∈ row h,
      occ (idx h) (f i) (adjointCutoff E R) (a R h i)
  (∃ a, actual a) ∧ ∀ a, actual a →
    let d := fun R h i => adjointMass (fun _ => ‖a R h i‖^2) (harmonicScale h) (adjointCutoff E R)
    Tendsto (fun R => limsup (fun h => adjointEventError (row h) (r h) (d R h))
      (harmonicProductFilter (InfinitePlace F))) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop,
      ∃ B : ℝ, ∀ h : InfinitePlace F → ℕ, (∀ j, 2 ≤ h j) → B ≤ ∏ j, 2*(h j:ℝ) →
        harmonicSignedTest (row h) (r h) (d R h) ε ∧
        ∀ t ⊆ row h, |r h * t.card - ∑ i ∈ t, d R h i| < ε

/-- Start from the two selected packets for each image member and the
analytic lift. Both comparisons use the same twist and field constant. -/
theorem harmonic_paired_weights {Λ Χ : Type}
    (H : ℕ → InfinitePlace F → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (inj : Function.Injective H)
    (covers : ∀ h : InfinitePlace F → ℕ, (∀ j, 2 ≤ h j) → ∃ n, H n = h)
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
    (E : Finset P) (r c : P → ℕ) (adm : ℕ → ι → Prop)
    (ρ : ℕ → Finset ι) (tw : ι → ι) (ht : Function.Involutive tw)
    (bound : adjointCarrierBound E c r adm (fun w i => (D w).label (x w i)) tw ρ)
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))

    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ L x H α₀ W block D hh₀ adm L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ L x H α₀ W block D hh₀ adm (L₁ R) B k)
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C) (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
    (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (onePair : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s L H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂)
    :
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W block
    0 < c₁ ∧ harmonicPairedLaw E H ρ tw c₁ occ ∧
      harmonicPairedLaw E H (fun n => (ρ n).image tw) id c₁ occ := by
  intro c₁ occ
  obtain ⟨pos,_,B₀,L₂,signed⟩ :=
    harmonic_shell_endpoints (Χ:=Χ) H hh₀ L D x E r c adm ρ tw bound η v cover ξ s axis ha₀
      α₀ W block η₁ m μ hm₁ hμ L₀ sep L₁ base large C M HD HX HU family full lifts onePair
  obtain ⟨a,sel,_,eq⟩ := harmonic_coefficient_selection η ξ s L x H α₀ W block sep
  have ready := signed id tendsto_id (fun n i U => ‖a n i U‖^2)
    (fun n i _ U z => eq n i U z)
  let mass := fun n i U => adjointMass (fun T => ‖a n i T‖^2) (harmonicScale (H n)) U
  let imageRow := fun n => (ρ n).image tw
  let k := fun n j => 2 * H n j
  let K := fun n => ∏ j, 2*(H n j:ℝ)
  obtain ⟨limit,tests,_⟩ := adjoint_signed_endpoints (Χ:=Χ) E C M hc B₀ L₂ c₁ HD HX HU
    pos.le family full A ha analytic tz K hK k imageRow mass ready
  have filt := harmonic_product_filter H hh₀ hK covers
  have law (σ : ℕ → Finset ι) (f : ι → ι) (hf : Function.Involutive f)
      (matchRow : ∀ n, (σ n).image f = imageRow n) :
      harmonicPairedLaw E H σ f c₁ occ := by
    unfold harmonicPairedLaw
    intro idx row scal actual
    have idxH : ∀ n, idx (H n) = n := Function.leftInverse_invFun inj
    have rowH (n) : row (H n) = σ n := congrArg σ (idxH n)
    refine ⟨⟨fun R h i => a (idx h) (f i) (adjointCutoff E R),?_⟩,?_⟩
    · filter_upwards [onePair] with R hR
      rw [← filt,eventually_map]
      filter_upwards [hR] with n hn
      rw [idxH,rowH]
      intro i hi
      have mem : f i ∈ imageRow n := by
        rw [← matchRow]
        exact mem_image_of_mem f hi
      obtain ⟨b,_,_,_,_,_,_,_,_,ψ,_⟩ := hn (f i) mem
      exact sel n (f i) _ ⟨b n (f i) _,ψ.1⟩
    intro z hz d
    have same : ∀ᶠ R in atTop, ∀ᶠ n in atTop, ∀ i ∈ σ n,
        d R (H n) i = mass n (f i) (adjointCutoff E R) := by
      filter_upwards [hz] with R hR
      rw [← filt,eventually_map] at hR
      filter_upwards [hR] with n hn
      rw [rowH,idxH] at hn
      intro i hi
      exact congrArg (fun t : ℝ => t /
        (harmonicScale (H n) * ∏ w ∈ adjointCutoff E R, adjointZetaOne w))
        (eq n (f i) _ _ (hn i hi)).symm
    constructor
    · refine limit.congr' ?_
      filter_upwards [same] with R hR
      rw [← filt,Filter.limsup,Filter.limsup,Filter.map_map]
      apply congrArg Filter.limsSup
      apply Filter.map_congr
      filter_upwards [hR] with n hn
      simp only [Function.comp_apply,rowH]
      have e := harmonic_paired_event (σ n) f hf (scal (H n)) (d R (H n))
        (fun i => mass n i (adjointCutoff E R)) hn
      rw [matchRow] at e
      exact e.symm
    intro ε he
    filter_upwards [tests ε he,same] with R htst hR
    apply (harmonic_product_cutoff _).mp
    rw [← filt,eventually_map]
    filter_upwards [htst,hR] with n hn hmatch
    rw [rowH]
    apply harmonic_paired_tests (σ n) f hf _ _ (fun i => mass n i (adjointCutoff E R)) hmatch
    rw [matchRow]
    exact hn
  exact ⟨pos,law ρ tw ht (fun _ => rfl),law imageRow id (fun _ => rfl) (fun _ => image_id)⟩

end QuadraticTwists.Hilbert.Hecke
