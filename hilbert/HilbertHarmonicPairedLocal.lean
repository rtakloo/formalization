import HilbertHarmonicMainLocal

/-! §29, lines 6987–7019. Transfer from the selected two-shell model
on the image to local tests on the original family. The same two-shell
hypothesis controls the continuous means and the conditional lower bounds. -/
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
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F

set_option quotPrecheck false
local notation "k₀" => (fun k j => 2 * H k j)
local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))
set_option maxRecDepth 5000

open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

local notation "W₀" => (fun k => harmonicLevelSum η (n₀ k))

/-- Only one pair of packets and its joint integral model are needed per
image index at a given cutoff. Local coordinates are those of the original
classes, while the central event uses the twisted function. -/
theorem harmonic_paired_local {Λ Χ : Type}
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = localExponent N w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (ρ : ℕ → Finset ι) (tw : ι → ι) (G : ι → ℂ → ℂ)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (ν₀ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν₀ w).IsHaarMeasure]
    (mass : ∀ w, ν₀ w (Units.val ⁻¹' unitShell w) = 1)
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (box : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (paired : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B E j (inc G E j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s L H α₀ x W₀ (fun _ => Q) a B (adjointCutoff E cut) j (inc G (adjointCutoff E cut) j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) :
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    ∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
    ∀ (T : Finset P), Disjoint E T →
    let yρ := fun (_ : ℕ) i (v : T) => Set.projIcc (-2:ℝ) 2 (by norm_num)
      (harmonicEigen v.val (L v.val) (D v.val) (x v.val i))
    let νT := Measure.pi fun v : T => harmonicModel (Ideal.absNorm v.val.maximalIdeal.asIdeal)
    (∀ n, ∀ i ∈ ρ n, ∀ v : T, (yρ n i v).val =
      harmonicEigen v.val (L v.val) (D v.val) (x v.val i)) ∧
    harmonicLocalConclusion positive ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z) yρ νT := by
  intro K phase positive Z
  let c := localExponent N
  let W := fun k => harmonicLevelSum η (n₀ k)
  let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q)
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  have hl (w : P) (h : w ∉ E) : c w = 0 := by
    by_contra hn
    exact h (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp hn))
  have le (k i) (hi : adm k i) (w) (h : w ∉ E) :
      ((D w).label (x w (tw i))).1 ≤ ((D w).label (x w i)).1 := by
    rw [classes k i hi w]
    simpa [hr w h] using bls w (x w i)
  have hu (k i) (hi : adm k i) (w) (h : w ∉ E) :
      ((D w).label (x w (tw i))).1 = ((D w).label (x w i)).1 := by
    apply le_antisymm (le k i hi w h)
    simpa only [ht i] using le k (tw i) ((hw k i).mp hi) w h
  have tensor (T : Finset P) (sub : E ⊆ T) (k i) (hi : adm k i)
      (off : ∀ w ∉ T, ((D w).label (x w i)).1 = 0) :=
    harmonic_product_disk T η Y₀ x H D Q k i (prod T sub k i hi off)
  have slices := (harmonic_block_slices E η Y₀ x H D Q ram tensor).1
  have disks (T : Finset P) (sub : E ⊆ T) : ∀ᶠ k in atTop,
      harmonicDiskTensors T η Y₀ x H D Q k :=
    Eventually.of_forall fun k =>
      (harmonic_block_disk_realization T η Y₀ x H D Q k spec.orth (tensor T sub k)).1
  obtain ⟨sepBlock,_,base,large⟩ := harmonic_disk_shell E η Y₀ x H D Q v hh₀ ξ s axis box G
    spec (fun k i hi w => slices w i k hi) analytic principal ind (fun w _ => exh w)
    irr bern dim model disks
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  obtain ⟨bound,_,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  let L₁ := fun cut => inc G (adjointCutoff E cut)
  obtain ⟨pos,_,B₀,L₂,signed⟩ :=
    harmonic_shell_endpoints (Χ:=Χ) H hh₀ L D x E r c adm ρ tw bound η v cover ξ s axis box
      α₀ W (fun _ => Q) η₁ m μ hm₁ hμ
      (inc G E) sepBlock L₁ base large C M HD HX HU family full lifts paired
  let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
  let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
  have compatible (w : P) (hw' : w ∈ E) :=
    (harmonic_joint_compatible E Y₀ D t r c γ e d w hw' (data w)).1.mp (compat w hw')
  have means := harmonic_image_means E η Y₀ x H D Q G hh₀ t r c γ e d ρ tw data hl ht hw
    classes hu original compatible hK v cover ξ s axis box spec ram prod analytic principal ind
    bern dim model scal (by
      refine fun a eq => ?_
      have ready := signed id tendsto_id (fun n i U => ‖a n i U‖^2)
        (fun n i _ U z => eq n i U z)
      exact (adjoint_signed_endpoints (Χ:=Χ) E C M hc
        B₀ L₂ c₁ HD HX HU pos.le family full A ha series tz K hK k₀
        (fun n => (ρ n).image tw)
        (fun n i U => adjointMass (fun V => ‖a n i V‖^2) (harmonicScale (H n)) U) ready).2.1)
  intro h₀ hh₀'
  let h := h₀ ∘ K
  have hh : Tendsto h atTop atTop := hh₀'.comp hK
  haveI := adelic_local F
  obtain ⟨_,ρ₀,μ₀,_,_,_,haar,_,_,hr₀,hm,_⟩ := mixed_haar_exists F
  letI := haar
  letI := mixed_real_units_haar
  have hm' : μ₀ (mixedIdeleStd F) = ∏ _v : InfinitePlace F,
      mixedRealUnitsMeasure (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) := by
    simp only [hm,hr₀,mixed_real_unit_window_mass]
  obtain ⟨⟨u,_,hu₀⟩,_⟩ := mixed_axis_domains F
  have weighted := harmonic_positive_box E η Y₀ x H D Q G hh₀ t r c γ e d ρ tw
    data hl ht hw classes hu original h hK hh ν₀ mixedRealUnitsMeasure μ₀ mass hm'
    mixed_real_unit_window_mass v u (hu₀ μ₀) cover ξ s axis box spec ram prod analytic
    principal ind bern dim model
  intro T' dis yρ νT
  obtain ⟨prob,coord,mean,boxes⟩ := harmonic_original_means E Y₀ x D t r hr χ hs fc V inter
    c hl γ e d adm ρ original tw ht classes means T' dis
  have localLaw (f : ℕ → ℕ) (hf : StrictMono f) (ok : ∀ n, positive (f n)) :=
    harmonic_exact_local (Χ:=Χ) E Y₀ x D t r hr χ hs fc V inter sep exh fell irr bls
      c hl γ e d compat adm ρ original tw ht hw classes G H h hK occ weighted
      C M hc c₁ HD HX HU pos.le family full A ha series tz
      ⟨B₀,L₂,fun a eq g hg => signed g hg (fun n i U => ‖a (g n) i U‖^2)
        (fun n i _ U z => eq (g n) i U z)⟩ f hf (Eventually.of_forall ok) T' dis
  refine ⟨coord,prob,mean,?_,?_⟩
  · intro g hg
    apply harmonic_eligible_lower
    intro f hf ok
    exact (localLaw f hf ok).2.2.2.2.2 g hg
  intro lo hi lh low high J inner outer S boxRow hits
  obtain ⟨massBox,limit⟩ := boxes lo hi lh low high J inner outer
  refine ⟨massBox,limit,harmonic_eligible_density positive (1/4) boxRow hits ?_⟩
  intro f hf ok
  exact ((localLaw f hf ok).2.2.2.1 lo hi lh low high J inner outer).2.2

end QuadraticTwists.Hilbert.Hecke
