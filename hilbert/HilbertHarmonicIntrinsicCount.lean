import HilbertHarmonicIndexedCount
import HilbertAdjointIntrinsicTransport
import HilbertHarmonicDiagonalShell

/-! Lines 5057–5069. Use one coefficient system for both analytic arguments
on the image of the original indexed packet. -/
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
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

theorem harmonic_intrinsic_count {Λ Χ : Type}
    (H : ℕ → InfinitePlace F → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (γ : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i)
    (compatible : ∀ v ∈ E, ∃ y, (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) y))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (ε : ℝ) (sign : ε * (∏ v ∈ E, labelSign (γ v)) = 1)
    (h : ℕ → ℝ) (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop) (hh : Tendsto h atTop atTop)
    (Z Y : ℕ → ι → ℂ) (central : ∀ n, ∀ i ∈ ρ n, Z n (tw i) = Y n i)
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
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
    (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*H k j-1+1)/2)) = ε)
    (fullRay : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, ∃ (M : ℂ → ℂ) (a d : FinitePlace F → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1))
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (analytic : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (models : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∀ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (L w).D (L w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s L H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ →
        harmonicRayPacket η ξ s L H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ →
        adjointImageModel E ξ s L H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) :
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, (((fun (n : ℕ) (j : InfinitePlace F) => 2*H n j) n u:ℝ)-1))
    let lo := b * (3 / 4) ^ Fintype.card (InfinitePlace F) / (2 * c₁)
    let hi := 2 * b / c₁
    let T := harmonicFullEvent (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) h (fun (n : ℕ) => Finset.image tw (ρ n)) Z
    let U := harmonicFullEvent (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) h ρ Y
    0 < b ∧ 0 < c₁ ∧ 0 < lo ∧ 0 < hi ∧
    Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, lo * (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) n ≤ ((ρ n).card:ℝ) ∧ ((ρ n).card:ℝ) ≤ hi * (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) n) ∧
    (∀ n i, i ∈ U n ↔ tw i ∈ T n) ∧
    Lower (fun n => scal n * (U n).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((U n).card : ℝ) / (ρ n).card) atTop := by
  intro c₁
  let K := fun n => ∏ j, 2*(H n j:ℝ)
  let Ω := fun n => (ρ n).image tw
  obtain ⟨bound,event,_⟩ := harmonic_indexed_carrier (F:=F) (ι:=ι) L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  obtain ⟨a,sel,_,_,tr⟩ := harmonic_raw_diagonal_rows (F:=F) (ι:=ι) E η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀
    cover ξ s axis ha₀ L x H α₀ W block D hh₀ adm L₀ sep L₁ base large ε phase Ω Z r c event fullRay
  have size : ∀ᶠ j in atTop, (∏ u, (↑(2*H j u : ℕ) : ℝ)) = K j := by
    filter_upwards with j
    simp [K]
  obtain ⟨B₀,L₂,a',B,φ,Z',R,pos,ready,rows⟩ := adjoint_intrinsic_transport
    (F:=F) (ι:=ι) (Χ:=Χ) E η v cover ξ s axis ha₀ L D H hh₀ α₀ adm c r x tw ρ L₀ η₁
    W block m μ hm₁ hμ sep bound L₁ base large C M HD HX HU family full K size lifts
  specialize rows (by
    filter_upwards [ready,models] with cut hr hd
    filter_upwards [hr,hd] with j hj hj'
    intro i hi
    exact hj' i hi a' B _ _ _ _ _ _ (hj i hi).1 (hj i hi).2)
  refine harmonic_indexed_count (F:=F) (ι:=ι) (Χ:=Χ) H (fun n i U => ‖a n i U‖^2)
    L D x E t r c γ e d adm ρ tw data hl ht hw hp hu original compatible norm ε sign h hK hh
    Z Y central tr C M hc B₀ L₂ c₁ HD HX HU pos.le family full A ha analytic tz ?_
  filter_upwards [rows] with cut hr
  filter_upwards [hr] with j hj
  have eq : (fun i T => adjointWeightedMass (fun u => 2*H j u-1) (a j) T i) =
      fun i T => adjointMass (fun U => ‖a j i U‖^2) (harmonicScale (H j)) T := rfl
  have out := hj (a j) (fun i _ U _ => sel j i U)
  rw [eq] at out
  exact out

end QuadraticTwists.Hilbert.Hecke
