import HilbertHarmonicTotallyRealFamily
import HilbertHarmonicTotallyRealVanishing
import HilbertHarmonicPowerDensity

/-! §22, 5040–5071. One ideal-level row for vanishing and all threshold choices. -/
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

set_option quotPrecheck false
local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "Δ" => (NumberField.discr F : ℝ)
local notation "k₀" => (fun k j => 2 * H k j)

theorem harmonic_totally_real_density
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
    let c := localExponent N
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let positive := fun k => phase k = 1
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
      (∀ k, ∀ i ∈ ρ k,
        let B := fun w => (D w).label (x w (tw i))
        0 < harmonicStandardConductor Δ q₀ B ∧
        harmonicStandardRoot (k₀ k) B = (phase k : ℂ) ∧
        ∀ G : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) B G →
          phase k = -1 → G (1/2) = 0) ∧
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
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j)),
    let Z := fun (_ : ℕ) i => G (tw i) (1/2)
    (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ n in atTop, positive n →
      lo * K n ≤ ((ρ n).card : ℝ) ∧ ((ρ n).card : ℝ) ≤ hi * K n) ∧
    (∀ h₀ : ℝ → ℝ, Tendsto h₀ atTop atTop →
      harmonicEligibleDensity positive (1/4) ρ (harmonicFullEvent K (h₀ ∘ K) ρ Z)) ∧
    ∀ ε : ℝ, 0 < ε → harmonicLogDensity positive (1/4) ρ Z K ε := by
  intro c K phase positive
  have out (w : P) (hw : w ∉ E) : c w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  obtain ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,est⟩ :=
    harmonic_totally_real_family E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      c γ e d out compat ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ spec ram
      prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,?_,?_⟩
  · intro k i hi B
    obtain ⟨pos,sign,zero⟩ := harmonic_totally_real_root E η Y₀ x H D Q t N γ e d k (tw i)
      ((selected k i).mp hi)
    have eq : (∏ j, Complex.I ^ (2 * H k j)) * (∏ w ∈ E, (labelSign (γ w):ℂ)) =
        (phase k : ℂ) := by
      simp [phase,pow_mul,Complex.I_sq,Complex.ofReal_prod]
    refine ⟨pos,sign.trans eq,?_⟩
    intro G fe neg
    exact zero G fe (hh₀ k) (eq.trans (by rw [neg]; norm_num))
  intro G inc Λ Χ analytic R Z₁ z completed first last C M hc HD HX HU family full A ha
    series tz lifts Z
  have estimates := est G (Λ:=Λ) (Χ:=Χ) analytic R Z₁ z completed first last C M hc HD HX HU
    family full A ha series tz lifts
  have bound (h : ℕ → ℝ) (hh : Tendsto h atTop atTop) (g : ℕ → ℕ) (hg : StrictMono g)
      (hp : ∀ j, positive (g j)) :
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h ρ Z (g j)).card : ℝ) /
        (ρ (g j)).card) atTop :=
    ((estimates h hh).1 g hg (Eventually.of_forall hp)).2.2.2.2.2.2.2.2
  refine ⟨?_,fun h₀ h₀t => harmonic_eligible_density positive _ ρ _
    (bound (h₀ ∘ K) (h₀t.comp hK)),harmonic_power_density positive _ ρ Z K hK bound⟩
  by_cases hpos : ∃ᶠ k in atTop, positive k
  · obtain ⟨f,hf,hpf⟩ := extraction_of_frequently_atTop hpos
    have all := (estimates K hK).1
    obtain ⟨_,_,lo,hi,_⟩ := all f hf (Eventually.of_forall hpf)
    refine ⟨_,_,lo,hi,?_⟩
    by_contra bad
    obtain ⟨g,hg,fail⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    have ok (j) : positive (g j) := by
      by_contra hn
      exact fail j (fun hj => (hn hj).elim)
    obtain ⟨j,hj⟩ := (all g hg (Eventually.of_forall ok)).2.2.2.2.2.1.exists
    exact fail j (fun _ => hj)
  · exact ⟨1,1,one_pos,one_pos,(not_frequently.mp hpos).mono fun _ hn hp => (hn hp).elim⟩

end QuadraticTwists.Hilbert.Hecke
