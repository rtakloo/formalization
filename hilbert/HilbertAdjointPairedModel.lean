import HilbertHarmonicIntrinsicCount

/-! §29, lines 6753–6767. One pair of completed norm identities suffices.
Transport uses equality of squared norms and diagonal restrictions only. -/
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


variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL)
    [∀ j, (η j).IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w : FinitePlace F, ι → (N w).D.Ω)
    (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ)
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)

include sep in
theorem adjoint_packet_integral
    (k : ℕ) (i : ι) (U : Finset (FinitePlace F)) (sub : E ⊆ U)
    (g : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
    (agree : ∀ w hw, (g w hw).α = α k i w)
    (D : FinitePlace F → ℂ → ℂ) (r : ℂ)
    {a b : ℕ → ι → Finset (FinitePlace F) → ℂ}
    {B C : ∀ w, SpectralTest (N w).D (N w).h} {L L' : ι → ℂ → ℂ}
    {φ ψ : TraceQuotient F → ℂ} {Z Y : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ}
    {R S : InfinitePlace F → RealPGL → ℂ}
    (src : harmonicRayPacket η ξ s N H α x W block a B U k L i φ Z R)
    (dst : harmonicRayPacket η ξ s N H α x W block b C U k L' i ψ Y S)
    (law : adjointImageIntegral E ξ s N H η₁ m μ g k B D r U φ Z R) :
    adjointImageIntegral E ξ s N H η₁ m μ g k C D r U ψ Y S := by
  obtain ⟨ha,⟨_,_,unit,coef,_,prof,sh,tab⟩,_⟩ := src
  obtain ⟨hb,⟨_,_,unit',coef',_,prof',sh',tab'⟩,_⟩ := dst
  let T := fun w (_ : w ∈ U) => { N w with B := B w }
  let T' := fun w (_ : w ∈ U) => { N w with B := C w }
  have eq : ‖ttLineCoefficient U T' ξ s ψ‖^2 = ‖ttLineCoefficient U T ξ s φ‖^2 :=
    coef'.symm.trans ((harmonic_coefficient_unique η ξ s N x H α W block sep hb ha).trans coef)
  have diag (w : FinitePlace F) (y : (fieldAt w)ˣ) :
      Y w (shiftAt w y.val y.ne_zero) = Z w (shiftAt w y.val y.ne_zero) := by
    by_cases hw : w ∈ U
    · exact (sh' w hw _ _).trans (sh w hw _ _).symm
    have ho : w ∉ E := fun h => hw (sub h)
    exact (adjoint_selected_diagonal w (Y w) (g w ho)
      (by rw [agree]; exact tab' w hw) y).trans
        (adjoint_selected_diagonal w (Z w) (g w ho) (by rw [agree]; exact tab w hw) y).symm
  let Γ := MonoidHom.range (diagonalPGL F)
  let η₀ := Measure.prod (finitePGLHaar F) (Measure.pi η)
  have dom : (∫ z in leftDomain Γ, ‖ψ (leftProjection Γ z)‖^2 ∂η₁) =
      ∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁ := by
    rw [adjoint_haar_domain η₀ η₁,adjoint_haar_domain η₀ η₁ _ (fun z => φ (leftProjection Γ z)),
      unit',unit]
  obtain ⟨v₀,law⟩ := law
  refine ⟨v₀,?_⟩
  have arch (v : InfinitePlace F) (y : ℝˣ) :
      ‖(if v = v₀ then ttLineCoefficient U T' ξ s ψ else 1) * S v (mellinDiag y.val y.ne_zero)‖^2 =
      ‖(if v = v₀ then ttLineCoefficient U T ξ s φ else 1) * R v (mellinDiag y.val y.ne_zero)‖^2 := by
    rw [prof',prof,norm_mul,norm_mul,mul_pow,mul_pow]
    split <;> simp only [eq]
  unfold T T' at arch
  unfold Γ at dom
  dsimp only at law ⊢
  simp only [adjointSelectedRatio,diag,dom,arch] at law ⊢
  exact law


/- The two packets sharing the completed model may be chosen separately
at each cutoff and index. Their test and coefficient choices need not agree
with those chosen later by the ambient argument. -/
include sep in
theorem adjoint_paired_model
    (L₀ : ℕ → ι → ℂ → ℂ) (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (onePair : ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s N H α x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s N H α x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s N H α η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂) :
    ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∀ (a : ℕ → ι → Finset (FinitePlace F) → ℂ) (B : ∀ w, SpectralTest (N w).D (N w).h)
        (φ ψ : TraceQuotient F → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace F → RealPGL → ℂ),
        harmonicRayPacket η ξ s N H α x W block a B E j (L₀ j) i φ Z₁ R₁ →
        harmonicRayPacket η ξ s N H α x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ →
        adjointImageModel E ξ s N H α η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂ := by
  filter_upwards [onePair] with cut hcut
  filter_upwards [hcut] with j hj
  intro i hi b C φ' ψ' Y₁ Y₂ S₁ S₂ first second
  obtain ⟨a,B,φ,ψ,Z₁,Z₂,R₁,R₂,p,q,g,D,L,c,mer,agree,bad,pole,factor,mv₁,mv₂⟩ := hj i hi
  refine ⟨g,D,L,c,mer,agree,bad,pole,factor,?_,?_⟩
  · exact adjoint_packet_integral E η ξ s N x H α W block η₁ m μ sep j i E
      (Finset.Subset.refl _) g agree D _ p first mv₁
  exact adjoint_packet_integral E η ξ s N x H α W block η₁ m μ sep j i (adjointCutoff E cut)
    subset_union_left g agree D _ q second mv₂

end QuadraticTwists.Hilbert.Hecke
