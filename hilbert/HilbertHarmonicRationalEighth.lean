import HilbertHarmonicPacketCentral
import HilbertHarmonicRationalQuarter

/-! §30, lines 7040–7058. Both root-number proportions and the whole-level lower bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
section Comparison
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace



local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v))
variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) (i : ι) (n : ℕ) (Y : ℂ)
local notation "σ₀" => (fun w => component w i)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun v : E => (‖u₁ v‖ : ℂ)⁻¹ • u₁ v)
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))

/-- Packet and Dirichlet series data identifying a specified central value. -/
def harmonicComparedValue : Prop :=
  ∃ (L₀ : Finset ι) (hi : i ∈ L₀) (B : Set (Ideal (𝓞 ℚ))) (K : ℝ)
    (r : Places B K → ℕ) (x : ι → Places B K → ℝ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (_j : InfinitePlace ℚ) (T : Submodule ℂ H) (l : ℕ → ℂ)
    (c d : P → ℂ) (U : Finset P) (z : P → ℂˣ) (L : ℂ → ℂ),
    (Q.ρ = R) ∧
    (∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B) ∧
    (∀ w, harmonicExhaustiveTemperedDual w (M w)) ∧
    (∀ w, harmonicFell (M w).D (σ₀ w)) ∧
    (∀ w i, harmonicHilbertIrred (M w).D i) ∧
    (∀ w, harmonicUnitaryInductionCriterion w (M w)) ∧
    (∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y) ∧
    (∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v)) ∧
    (harmonicReducing ν T) ∧
    (∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T) ∧
    (Q.vector ⟨i,hi⟩ u₂ ∈ T) ∧
    (∀ i : E, harmonicAdmissible (M i).D (σ₀ i)) ∧
    (Q.vector ⟨i,hi⟩ u₂ ∈ harmonicArchSpace ν (fun _ => 2*n+1)) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (Q.vector ⟨i,hi⟩ u₂) = ((Real.sqrt p:ℂ)*l p) • Q.vector ⟨i,hi⟩ u₂) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2) ∧
    harmonicRayRoots Nlev D l signs (c ∘ W) (d ∘ W) ∧
    (∀ v ∉ U, ‖(z v:ℂ)‖ = 1) ∧
    (∀ v ∉ U, c v + d v = (z v:ℂ)+(z v:ℂ)⁻¹ ∧ c v * d v = 1) ∧
    (∀ v ∈ U, ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1) ∧
    Differentiable ℂ L ∧ harmonicFullRay c d L ∧ Y = L (1/2)

include hN hD in
theorem harmonic_compared_negative (χ : ℤˣ)
    (hχ : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (hc : harmonicComparedValue ν Nlev D M J component i n Y)
    (neg : patternRoot χ n *
      ∏ p : S, squarefreeUnit ((J (W p)).label (σ₀ (W p))).2 = -1) : Y = 0 := by
  obtain ⟨L₀,hi,B,K,r,x,Q,j,T,l,c,d,U,z,L,hr,bad,exh,fell,ir,ind,principal,cond,
    red,irr,image,adm,sm,base,bound,roots,unit,good,ram,diff,ray,eq⟩ := hc
  let η := fun p => squarefreeUnit ((J (W p)).label (σ₀ (W p))).2
  have sign : ∀ p : ℕ, p.Prime → p ∣ Nlev → signs p = ((η p:ℤ):ℂ) := by
    intro p _ _
    dsimp [η]
    cases ((J (W p)).label (σ₀ (W p))).2 <;> norm_num [labelSign,squarefreeUnit]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,compare⟩ :=
    harmonic_packet_central ν Nlev D hN hD η M J component ⟨i,hi⟩ n Q hr bad j exh fell
      ir ind principal cond sign T red irr image adm sm l base bound χ hχ
  obtain ⟨_,_,_,_,_,zero⟩ := compare c d roots U z unit good ram L diff ray
  exact eq.trans (zero neg)
end Comparison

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

include hN in
theorem harmonic_rational_eighth {Λ Χ : Type}
    (hres : 1 < ∏ p ∈ S, p)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (sq : ∀ v (x : (fieldAt v)ˣ), ψ v x.val ^ 2 = 1)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i g z, (M v).D.ρ (t v i) (originalEquiv v (M v) g) (V v i z) =
      harmonicLocalDet ((ψ v).toMonoidHom.comp (Units.coeHom _)) (sq v) g •
        V v i ((M v).D.ρ i (originalEquiv v (M v) g) z))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (harmonicRatPlace p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x))
    (H : ℕ → InfinitePlace ℚ → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (x : ∀ v, ι → (M v).D.Ω)
    (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι) (tw : ι → ι)
    (ht : Function.Involutive tw) (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, (A v).label (x v (tw i)) = (A v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((A v).label (x v (tw i))).1 = ((A v).label (x v i)).1)
    (original : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v)
    (norm : ∀ v ∉ E, (M v).D.μ ((A v).family.levels 0) = 1)
    (H_eq : ∀ n j, H n j = n+2)
    (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace ℚ, 2*(H n j:ℝ)) atTop atTop)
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
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ M x H α₀ W block A hh₀ adm L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ M x H α₀ W block A hh₀ adm (L₁ R) B k)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (Z Y : ℕ → ι → ℂ)
    (χ : ℤˣ) (hχ : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (estimates : ∀ e : ↥S → ℤˣ,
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
    (central :
      ∀ n, ∀ i ∈ s₀ n, Z n (tw i) = Y n i)
    (fullRay :
      ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw, ∃ (M : ℂ → ℂ) (a d : FinitePlace ℚ → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1))
    (onePair :
      ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (s₀ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace ℚ) → ℂ) (B : ∀ w, SpectralTest (M w).D (M w).h)
        (φ ψ : TraceQuotient ℚ → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace ℚ, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace ℚ → RealPGL → ℂ),
        harmonicRayPacket η ξ s M H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s M H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s M H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂)
    :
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
  intro lab K root
  have models := adjoint_paired_model E η ξ s M x H α₀ W block η₁ m μ sepBlock L₀ L₁ s₀ tw onePair
  obtain ⟨_,_,_,all⟩ := harmonic_unsigned_distribution (Λ:=Λ) (Χ:=Χ) N D hN hD hres
    M A t r data ψ sq V act un ram H hh₀ x adm s₀ tw ht hw hp hu original norm hK η v cover
    ξ s axis ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock L₁ base large estimates models
  obtain ⟨half,eighth⟩ := all root
  refine ⟨half,?_,?_,eighth h Y ?_⟩
  · simpa only [neg_mul, neg_eq_iff_eq_neg] using (all (fun n => -root n)).1
  · intro n i _ neg hc
    exact harmonic_compared_negative η N D hN hD M A x i (n+1) (Y n i) χ hχ hc neg
  intro e
  have sub (k : ℕ) : (patternRow s₀ lab e k).image tw ⊆ (s₀ k).image tw :=
    image_mono tw (filter_subset _ _)
  exact harmonic_rational_quarter (Λ:=Λ) (Χ:=Χ) N D hN hD M A t r data ψ sq V act un ram H hh₀
    x adm s₀ tw ht hw hp hu original norm H_eq hK η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis
    ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock L₁ base large h hh Z Y χ hχ e (estimates e)
    (fun n i hi => central n i (mem_filter.mp hi).1)
    (fullRay.mono fun k hk i hi => hk i (sub k hi))
    (onePair.mono fun _ hcut => hcut.mono fun j hj i hi => hj i (sub j hi))

end QuadraticTwists.Hilbert.Hecke
