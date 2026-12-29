import HilbertHarmonicRationalEighth
import HilbertHarmonicRationalClasses

/-! §30, 7040–7058. Sign proportions for the spectral involution. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

local notation "B₀" => D.natAbs.primeFactors
local notation "W₀" => harmonicRatPlace
include hN in
theorem harmonic_automorphic_eighth {Λ Χ : Type}
    (hres : 1 < ∏ p ∈ S, p)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W₀ p)).D.ρ (t (W₀ p) i) ((M (W₀ p)).H.e (projAt (W₀ p) m)) (V (W₀ p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W₀ p) i ((M (W₀ p)).D.ρ i ((M (W₀ p)).H.e (projAt (W₀ p) m)) z))

    (H : ℕ → InfinitePlace ℚ → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (x : ∀ v, ι → (M v).D.Ω)
    (s₀ : ℕ → Finset ι)
    (norm : ∀ v ∉ E, (M v).D.μ ((A v).family.levels 0) = 1)
    (H_eq : ∀ n j, H n j = n+2)
  (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ν : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 ℚ) ℚ)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd ℚ) = (∏ _v : InfinitePlace ℚ, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace ℚ)
    (u : Set (AdeleRing (𝓞 ℚ) ℚ)ˣ) (hu₀ : IsAddFundamentalDomain (Additive ℚˣ) u μ₀)

    (cover : ∀ w : FinitePlace ℚ, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 ℚ) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ)) (axis : IsAddFundamentalDomain ℚ s ξ)
    (ha₀ : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (α₀ : ℕ → ι → FinitePlace ℚ → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))

    (η₁ : Measure (TraceGroup ℚ)) [η₁.IsHaarMeasure]
    (m : InfinitePlace ℚ → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 ℚ))) w)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (sepBlock : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (slices : ∀ w i k, harmonicWeight F₀ η (Q i) k →
      harmonicHasSlice w (M w) F₀ η (Q i) (x w i))
    (sep : ∀ w i b, ∀ T : (M w).D.X i ≃ₗᵢ[ℂ] (M w).D.X b,
      (∀ g z, (M w).D.ρ b g (T z) = T ((M w).D.ρ i g z)) → i = b)
    (original : ∀ n i, i ∈ s₀ n ↔ harmonicWeight F₀ η (Q i) (fun j => 2*H n j-1) ∧
      ∀ w, ((A w).label (x w i)).1 = l w)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (Z Y : ℕ → ι → ℂ) :
    let adm := fun n i => harmonicWeight F₀ η (Q i) (fun j => 2*H n j-1)
    ∃ (tw : ι → ι) (χ : ℤˣ) (f : TraceQuotient ℚ → ℂ)
      (U : Lp ℂ 2 (traceVolume F₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume F₀ η)),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume F₀ η, U z y = f y * z y) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD v (y:mellinClass ℚ)).val) ∧
      (∀ k i, harmonicWeight F₀ η (Q i) k → ∀ w, x w (tw i) = t w (x w i)) ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
      ∀
    (_base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ M x H α₀ W block A hh₀ adm L₀ B k)
    (_large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ M x H α₀ W block A hh₀ adm (L₁ R) B k)
    (_estimates : ∀ e : ↥S → ℤˣ,
      let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
      let ρ := patternRow s₀ lab e
      ∃ (C : ℝ) (d : ℕ) (HD HX HU : ℝ) (family : ℝ → Finset Λ)
        (full : Λ → ℂ → ℂ) (a : ℝ), 0 ≤ C ∧ 0 ≤ a ∧
      (∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
        ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (full u s)) ∧
      (∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
          a * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) ∧
      ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C d HD HX HU family full
        (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (_central :
      ∀ n, ∀ i ∈ s₀ n, Z n (tw i) = Y n i)
    (_fullRay :
      ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw, ∃ (M : ℂ → ℂ) (a d : FinitePlace ℚ → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1))
    (_onePair :
      ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (s₀ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace ℚ) → ℂ) (B : ∀ w, SpectralTest (M w).D (M w).h)
        (φ ψ : TraceQuotient ℚ → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace ℚ, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace ℚ → RealPGL → ℂ),
        harmonicRayPacket η ξ s M H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s M H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s M H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂)
    ,
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let root := fun n : ℕ => patternRoot χ (n+1)
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = 1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = -1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    (∀ n, ∀ i ∈ s₀ n, root n * ∏ p, lab n i p = -1 →
      harmonicComparedValue η N D M A x i (n+1) (Y n i) → Y n i = 0) ∧
    1/8 ≤ liminf (fun n => ((harmonicFullEvent K h s₀ Y n).card : ℝ) / (s₀ n).card) atTop := by
  intro adm
  obtain ⟨σ,hb,hs,_⟩ := harmonic_pattern_phases N D hN hD
  let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
  let χ := ∏ w ∈ E, σ w
  have hχ := (harmonic_pattern_eligibility N D hN hD σ hb hs s₀ lab).1
  have localInputs := data
  choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using localInputs
  obtain ⟨tw,f,U,ψ,ht,iu,mem,mul,tor,un',ram',_,component,classes,hw,hp,hu,_⟩ :=
    harmonic_rational_classes N D hN hD σ hb hs F₀ η v Q ξ s spec M A t irr V un ram
      x slices sep (fun n j => 2*H n j-1) s₀ original
  refine ⟨tw,χ,f,U,ht,iu,mem,mul,tor,classes,hχ,?_⟩
  intro base large estimates central fullRay onePair
  have sq (w : P) (z : (fieldAt w)ˣ) : ψ w z.val ^ 2 = 1 :=
    (component w).1 _ z.ne_zero
  have act : ∀ w i g z, (M w).D.ρ (t w i) (originalEquiv w (M w) g) (V w i z) =
      harmonicLocalDet ((ψ w).toMonoidHom.comp (Units.coeHom _)) (sq w) g •
        V w i ((M w).D.ρ i (originalEquiv w (M w) g) z) := by
    intro w i g z
    obtain ⟨a,rfl⟩ := (pglAtHomeo w).surjective g
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    have eq (a : ProjectiveAt w) : originalEquiv w (M w) (pglAtHomeo w a) = (M w).H.e a := by
      change (M w).H.e ((pglAtHomeo w).symm (pglAtHomeo w a)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [eq]
    exact (component w).2 i b z
  have hK : Tendsto (fun n => ∏ j : R₀, 2*(H n j:ℝ)) atTop atTop := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    simp only [Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact harmonic_rational_eighth (Λ:=Λ) (Χ:=Χ) N D hN hD hres M A t r data ψ sq V act
    un' (fun p hp => ram' ⟨p,hp⟩) H hh₀ x adm s₀ tw ht hw hp hu original norm H_eq hK
    η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock
    L₁ base large h hh Z Y χ hχ estimates central fullRay onePair

end QuadraticTwists.Hilbert.Hecke
