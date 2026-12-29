import HilbertHarmonicIndexedPair
import HilbertHarmonicPacketCompared
import HilbertHarmonicRationalEighth
import HilbertHarmonicRationalClasses

/-! §30, 7040–7058. Classical comparison and proportions for one common spectral action. -/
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
set_option maxHeartbeats 30000000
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
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
include hN in
theorem harmonic_spectral_eighth {Λ Χ : Type}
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
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (model : ∀ n j, harmonicDiskModel (η j) (2*(n+1)+1))
    (packets : ∀ n, ∀ i ∈ s₀ n,
      let σ := fun w => x w i
      let a := fun w : E => harmonicAxisNew M A σ w
      ∃ (p : Finset ι) (hi : i ∈ p) (B : Set (Ideal (𝓞 ℚ))) (K : ℝ)
        (d : Places B K → ℕ) (b : ι → Places B K → ℝ)
        (T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
          p d b η (fun _ => 2*(n+1)+1) (Lp ℂ 2 (traceVolume F₀ η))),
        T.ρ = traceRight F₀ η ∧ (∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B) ∧
        T.vector ⟨i,hi⟩ (fun w => (‖a w‖ : ℂ)⁻¹ • a w) ∈ Q i ∧
        ∀ w : E, harmonicAdmissible (M w).D (σ w))
    (G : ℕ → ι → ℂ → ℂ)
    (full : ∀ n i, harmonicWeight F₀ η (Q i) (fun j => 2*H n j-1) →
      Differentiable ℂ (G n i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G n i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w)) :
    let α₀ := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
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
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H α₀ k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H α₀ x η₁ block m μ k i (D₀ k i) (L k i) (c k i) E (L₀ k i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H α₀ x η₁ block m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) (L₁ cut k i)),
    let Y := fun n i => G n (tw i) (1/2)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let root := fun n : ℕ => patternRoot χ (n+1)
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = 1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (((s₀ n).filter fun i => root n * ∏ p, lab n i p = -1).card:ℝ) /
      (s₀ n).card) atTop (𝓝 (1/2)) ∧
    (∀ n, ∀ i ∈ s₀ n, harmonicComparedValue η N D M A x i (n+1) (Y n i) ∧
      (root n * ∏ p, lab n i p = -1 → Y n i = 0)) ∧
    (∀ e : ↥S → ℤˣ, ∀ f : ℕ → ℕ, StrictMono f →
      (∀ j, root (f j) * ∏ p, e p = 1) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (patternRow s₀ lab e) Y (f j)).card : ℝ) /
        (patternRow s₀ lab e (f j)).card) atTop) ∧
    1/8 ≤ liminf (fun n => ((harmonicFullEvent K h s₀ Y n).card : ℝ) / (s₀ n).card) atTop := by
  intro α₀ adm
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
  intro base large estimates D₀ L c completed first last Y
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
  have sel (n) (i) (hi : i ∈ s₀ n) : adm n (tw i) ∧
      ∀ w ∉ E, ((A w).label (x w (tw i))).1 = 0 := by
    obtain ⟨a,b⟩ := (original n i).mp hi
    exact ⟨(hw n i).mp a,fun w h' => (hu n i a w h').trans
      ((b w).trans (harmonic_rat_outside N D hN hD w h'))⟩
  have bound : adjointCarrierBound E l r adm (fun w i => (A w).label (x w i)) tw s₀ := by
    intro n i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    refine ⟨sel n j hj,?_⟩
    intro w _
    obtain ⟨a,b⟩ := (original n j).mp hj
    rw [hp n j a w]
    obtain ⟨U₁,hU⟩ := maps w (x w j)
    have hb' := bls w _ _ U₁ hU
    rw [b w] at hb'
    exact hb'.trans ((max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (le_max_right _ _))
  have fullRay := (harmonic_class_packet M A x E s₀ tw adm G full sel).1
  have onePair := (harmonic_indexed_pair E η v cover ξ s axis ha₀ M A H hh₀ α₀ adm l r x
    tw s₀ L₀ η₁ W block m μ sepBlock bound L₁ base large D₀ L c completed first last).1
  let Z := fun n i => G n i (1/2)
  have central : ∀ n, ∀ i ∈ s₀ n, Z n (tw i) = Y n i := fun _ _ _ => rfl
  obtain ⟨pos,neg,zero,eighth⟩ := harmonic_rational_eighth (Λ:=Λ) (Χ:=Χ) N D hN hD hres M A t r data ψ sq V act
    un' (fun p hp => ram' ⟨p,hp⟩) H hh₀ x adm s₀ tw ht hw hp hu original norm H_eq hK
    η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock
    L₁ base large h hh Z Y χ hχ estimates central fullRay onePair

  refine ⟨pos,neg,?_,?_,eighth⟩
  · intro n i hi
    obtain ⟨p,hi',B,K,d,b,T,hr,bad,image,ad⟩ := packets n i hi
    obtain ⟨a,cond⟩ := (original n i).mp hi
    obtain ⟨diff,c₁,d₁,ray,roots⟩ := full n (tw i) (sel n i hi).1
    have ray' := harmonic_class_ray M A (fun w => x w (tw i)) roots ray
    have hc := (harmonic_packet_compared η N D hN hD M A x ⟨i,hi'⟩ (n+1) T hr bad v
      exh (fun w => fell w _) irr ind principal cond (Q i) ⟨spec.closed i,spec.inv i⟩
      (fun T h₁ h₂ h₃ => spec.irr i T h₁ h₂ h₃.1 h₃.2) image ad (model n)
      (fun w _ => slices w i _ a) χ hχ tw t (classes _ i a) V un ram (G n (tw i)) diff ray').1
    exact ⟨hc,fun hn => zero n i hi hn hc⟩
  intro e
  have sub (k : ℕ) : (patternRow s₀ lab e k).image tw ⊆ (s₀ k).image tw :=
    image_mono tw (filter_subset _ _)
  exact harmonic_rational_quarter (Λ:=Λ) (Χ:=Χ) N D hN hD M A t r data ψ sq V act un' (fun p hp => ram' ⟨p,hp⟩) H hh₀
    x adm s₀ tw ht hw hp hu original norm H_eq hK η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis
    ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock L₁ base large h hh Z Y χ hχ e (estimates e)
    (fun n i hi => central n i (mem_filter.mp hi).1)
    (fullRay.mono fun k hk i hi => hk i (sub k hi))
    (onePair.mono fun _ hcut => hcut.mono fun j hj i hi => hj i (sub j hi))

end QuadraticTwists.Hilbert.Hecke
