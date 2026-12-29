import HilbertHarmonicUnsignedShell
import HilbertAdjointPairedModel
import HilbertAdjointImageBoxLaw

/-! §29, lines 7016–7021. Signed endpoints at the shell normalization.
The full and enlarged rows use one pair of local models per index. -/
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

local notation "P" => FinitePlace F

theorem harmonic_shell_endpoints {Λ Χ : Type}
    (H : ℕ → InfinitePlace F → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
    (E : Finset P) (r c : P → ℕ) (adm : ℕ → ι → Prop)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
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
    (C : ℝ) (M : ℕ) (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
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
    let k := fun n j => 2 * H n j
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    0 < c₁ ∧
    (∀ n, 0 < c₁ / (∏ j, ((k n j:ℝ)-1)) ∧
      c₁ / (∏ j, ((k n j:ℝ)-1)) = c₁ / (∏ j, (↑(2*H n j-1:ℕ):ℝ))) ∧
    ∃ B₀ L₂ : ℝ, ∀ f : ℕ → ℕ, Tendsto f atTop atTop →
      ∀ b₀ : ℕ → ι → Finset P → ℝ,
      (∀ n, ∀ i ∈ (ρ (f n)).image tw, ∀ U z, occ (f n) i U z → b₀ n i U = ‖z‖^2) →
      ∀ᶠ cut in atTop, ∀ᶠ n in atTop,
        adjointSignedEndpointRow (Χ:=Χ) E C M B₀ L₂ c₁ HD HX HU family full
          (K (f n)) (k (f n)) ((ρ (f n)).image tw)
          (fun i U => adjointMass (b₀ n i) (harmonicScale (H (f n))) U) cut := by
  intro c₁ occ k K
  have models := adjoint_paired_model E η ξ s L x H α₀ W block η₁ m μ sep L₀ L₁ ρ tw onePair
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
  refine ⟨pos,?_,B₀,L₂,?_⟩
  · intro n
    constructor
    · refine div_pos pos (prod_pos fun j _ => sub_pos.mpr ?_)
      have h : 1 < k n j := by unfold k; have := hh₀ n j; omega
      exact_mod_cast h
    congr 1
    apply prod_congr rfl
    intro j _
    rw [Nat.cast_sub (by have := hh₀ n j; omega),Nat.cast_one]
  intro f hf b₀ eq
  filter_upwards [ready,rows] with cut hr hs
  filter_upwards [hf.eventually hr,hf.eventually hs] with n hn hrow
  apply adjoint_signed_endpoint_transport (hrow (a' (f n)) (fun i hi U hu _ => (by
    rcases hu with rfl|rfl
    · exact (hn i hi).1.1
    · exact (hn i hi).2.1)))
  intro i hi
  have transfer (U : Finset P) (hu : occ (f n) i U (a' (f n) i U)) :
      adjointWeightedMass (fun j => 2*H (f n) j-1) (a' (f n)) U i =
        adjointMass (b₀ n i) (harmonicScale (H (f n))) U := by
    unfold adjointWeightedMass adjointMass harmonicScale
    rw [eq n i hi U _ hu]
  exact ⟨transfer E (hn i hi).1.1,transfer _ (hn i hi).2.1⟩

end QuadraticTwists.Hilbert.Hecke
