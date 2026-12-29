import HilbertHarmonicTotallyRealQuarter
import HilbertHarmonicTotallyRealClasses
import HilbertHarmonicJointIndex

/-! §22, lines 5057–5069. Choose the exact family and the actual twist
before the Euler objects, endpoint identities and lift estimates. -/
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
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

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

omit [Countable F] in
/-- The conductor bound is needed only for the given twist permutation. -/
theorem harmonic_character_relative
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
    : ∀ w, harmonicRelativeInput w (L w) (D w) (t w) (r w) := by
  obtain ⟨ν,sq,cont,_,_,val⟩ := harmonic_det_components χ hs E r hr fc
  intro w
  have act (i g z) :
      (L w).D.ρ (t w i) (originalEquiv w (L w) g) (V w i z) =
        harmonicLocalDet (ν w) (sq w) g • V w i ((L w).D.ρ i (originalEquiv w (L w) g) z) := by
    obtain ⟨m,rfl⟩ := pglAt_surj w g
    have eq : originalEquiv w (L w) (pglAtHomeo w (projAt w m)) = (L w).H.e (projAt w m) := by
      change (L w).H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m))) = _
      rw [Homeomorph.symm_apply_apply]
    obtain ⟨y,hy,hv,ho⟩ := adjoint_local_idele w (harmonicUnitDet (detUnit m))
    have pos : ∀ j, 0 < (mellinRealUnit j y).val := by simp [hy]
    have he := val w y pos ho
    rw [hv] at he
    rw [eq,inter w i m y pos (congrArg Units.val hv) ho]
    exact congrArg (fun u : ℂ => u • V w i ((L w).D.ρ i ((L w).H.e (projAt w m)) z)) he.symm
  refine ⟨ν w,sq w,sep w,cont w,exh w,fell w,irr w,?_,fun i => ⟨V w i,act i⟩⟩
  intro i j U hu
  rw [harmonic_twist_separated w (L w) (ν w) (sq w) (sep w) i j (t w i) U (V w i) hu (act i)]
  exact bls w i

/-- Counts and the strict central-value event on the selected weights. -/
def harmonicFamilyEstimate
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (ρ : ℕ → Finset ι) (tw : ι → ι)
    (G : ι → ℂ → ℂ) (h : ℕ → ℝ) (f : ℕ → ℕ) : Prop :=
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
    let lo := b * (3 / 4) ^ Fintype.card (InfinitePlace F) / (2 * c₁)
    let hi := 2 * b / c₁
    let Z := fun (_ : ℕ) i => G i (1/2)
    let Yval := fun (_ : ℕ) i => G (tw i) (1/2)
    let T := harmonicFullEvent K h (fun (n : ℕ) => Finset.image tw (ρ n)) Z
    let U := harmonicFullEvent K h ρ Yval
    0 < b ∧ 0 < c₁ ∧ 0 < lo ∧ 0 < hi ∧
    Tendsto (fun n => scal (f n) * (ρ (f n)).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, lo * K (f n) ≤ ((ρ (f n)).card:ℝ) ∧ ((ρ (f n)).card:ℝ) ≤ hi * K (f n)) ∧
    (∀ n i, i ∈ U (f n) ↔ tw i ∈ T (f n)) ∧
    Lower (fun n => scal (f n) * (U (f n)).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((U (f n)).card : ℝ) / (ρ (f n)).card) atTop

theorem harmonic_totally_real_family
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
    (c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (hl : ∀ w ∉ E, c w = 0)
    (compat : ∀ w ∈ E, ∃ a, ((D w).label a).1 = c w ∧
      harmonicPrescribe γ e d w ((D w).label (t w a)) ((D w).label a))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ₀)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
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
    :
    ∃ (ρ : ℕ → Finset ι) (tw : ι → ι) (f₀ : TraceQuotient F → ℂ)
      (U : Lp ℂ 2 (traceVolume m₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume m₀ η)),
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) ∧
      Function.Involutive tw ∧ Function.Involutive U ∧ Continuous f₀ ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume m₀ η, U z y = f₀ y * z y) ∧
      (∀ y : Yˣ, f₀ (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, adm k i ↔ adm k (tw i)) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (∀ k i, i ∈ ρ k ↔ harmonicSelected E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k (tw i)) ∧
      ∀ (G : ι → ℂ → ℂ),
      let inc := fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i)
      ∀ {Λ Χ : Type}
    (_analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (R : ℕ → ι → P → ℂ → ℂ) (Z₁ : ℕ → ι → ℂ → ℂ) (z : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicIndexedEuler E H α₀ k i (R k i) (Z₁ k i) (z k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (R k i) (Z₁ k i) (z k i)
        E (inc E k i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (R k i) (Z₁ k i) (z k i)
        (adjointCutoff E cut) (inc (adjointCutoff E cut) k i))
    (C : ℝ) (M : ℕ) (_hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (_lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (h : ℕ → ℝ) (_hh : Tendsto h atTop atTop),
    let positive := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w)) = 1
    let est := harmonicFamilyEstimate E η Y₀ H D t c γ e d η₁ ρ tw G h
    (∀ f : ℕ → ℕ, StrictMono f → (∀ᶠ n in atTop, positive (f n)) → est f) ∧
    ((∀ᶠ n in atTop, positive n) → est id) := by
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  obtain ⟨slices,_,compatible,_,_,ρ,_,original,_,_⟩ :=
    harmonic_joint_index E η Y₀ x H D Q t r c γ e d ξ s spec ram prod model dim hl
      (fun w _ => data w) compat
  obtain ⟨tw,f₀,U,_,cont,ht,iu,mem,mul,diag,_,_,_,_,classes,hw,labels,away⟩ :=
    harmonic_totally_real_classes η Q ξ s spec χ hs E r hr fc L D t irr V inter x H slices sep
  have hu := fun k i hi w hw => (away k i hi w hw).1
  have change := harmonic_index_change E c γ e d adm (fun w i => (D w).label (x w i))
    (fun w i => (D w).label (t w (x w i))) hl tw ht hw labels hu
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,
    fun k i => (original k i).trans (change k i),?_⟩
  intro G inc Λ Χ analytic R Z₁ z completed first last C M hc HD HX HU family full A ha
    series tz lifts h hh positive est
  have through (f : ℕ → ℕ) (hf : StrictMono f) (pos : ∀ᶠ n in atTop, positive (f n)) : est f :=
    harmonic_totally_real_quarter (Χ:=Χ) E η Y₀ x H D Q G hh₀ t r c γ e d ρ tw data hl
      ht hw classes hu original compatible h hK hh ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀
      η₁ m μ hm₁ hμ spec ram prod analytic principal ind bern dim model R Z₁ z completed first last
      C M hc HD HX HU family full A ha series tz lifts f hf pos
  exact ⟨through,through id strictMono_id⟩

end QuadraticTwists.Hilbert.Hecke
