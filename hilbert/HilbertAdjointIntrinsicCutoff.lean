import HilbertAdjointIntrinsicEnlarge

/-! §29, lines 6753–6767. Identify the cutoff correction on two actual packet
masses and retain the norm and ray for any matching squared traces. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)

variable (l r : FinitePlace F → ℕ) (x : ∀ w, ι → (N w).D.Ω)
    (tw : ι → ι) (s₀ : ℕ → Finset ι) (L₀ : ℕ → ι → ℂ → ℂ)
local notation "carrier" => fun k => Finset.image tw (s₀ k)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ
variable (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "occ" => harmonicCoefficientAt η ξ s N x h α W block
local notation "law" => harmonicCarrierCompleted E η ξ s N x h α block
local notation "FV" => TraceQuotient F → ℂ
local notation "FR" => V → RealPGL → ℂ


local notation "Γ" => MonoidHom.range (diagonalPGL F)
variable (a : ℕ → ι → Finset (FinitePlace F) → ℂ)
  (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
  (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
  (g : ∀ w : FinitePlace F, w ∉ E → AdjointGoodData w)
  (k : ℕ) (i : ι) (same : ∀ w hw, (g w hw).α = α k i w)


local notation "K₀" => idealClassResidue F
local notation "C" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) K₀
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include v hm hμ sep same in
theorem adjoint_intrinsic_cutoff (R : ℝ) (weight : ∀ u, 2 ≤ h k u)
    (D : P → ℂ → ℂ)
    (models : ∀ w ∈ E, ∃ (I : Type) (ρ : I → M) (N : M) (g : Mˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : M) * ρ i * (g : M) = ρ j)
      (back : (↑g⁻¹ : M) * N * (g : M) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
      IsNilpotent N ∧
      (N = 0 → ∃ (S : Mˣ) (d : Fin 2 → ℂ),
        (S : M) * (g : M) * (↑S⁻¹ : M) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ x : ℂ, D w x = LinearMap.det (LinearMap.id - x •
        adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ N g hi ⟨_,back⟩)))
    (L : ℂ → ℂ) (c : ℂ) (hmer : MeromorphicAt L 1)
    (ho : hmer.order = ((-1 : ℤ) : WithTop ℤ))
    (matchL : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      L z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E g w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z)))
    (base : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) E)
    (added : adjointInsertionLaw E η ξ s N h α x η₁ W block m μ a g k i D
      (limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c) (adjointCutoff E R)) :

    let J := limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c /
      adjointGammaFactor (fun u => 2*h k u-1+1) 1 / (K₀ : ℂ) *
      ∏ w ∈ E, (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹)⁻¹ *
        D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
    let d := fun T => adjointWeightedMass (wt k) (a k) T i
    let A := adjointNormLocal E g (fun _ => 1)
    let WE := J.re / adjointDeletedTwo E
    let cF := adjointFieldConstant C (fun _ : V => Real.pi)
    let κ := fun u => 2 * h k u
    0 < cF ∧ 0 < d E ∧ 0 < WE ∧ 0 < d (adjointCutoff E R) ∧
    (∀ u, 4 ≤ κ u) ∧ d E * WE = cF / ∏ u, ((κ u : ℝ) - 1) ∧
    ∀ y : P → ℝ, (∀ w ∉ E, (y w)^2 = adjointTraceSq (α k i w)) →
      adjointRayValue E (fun w => (y w)^2) ((WE:ℂ) * adjointZetaDen E 0) ∧
      (∀ w ∉ E, HasSum (fun n => QuadraticTwists.Typical.U (2*n)
          (2 * (α k i w:ℂ).re) * (adjointQ w)⁻¹ ^ n)
          (adjointWeight (adjointQ w) (y w)) ∧
        adjointWeight (adjointQ w) (y w) = A w / adjointZetaTwo w) ∧
      d (adjointCutoff E R) = d E * adjointCorrection E R y := by
  intro J d A WE cF κ
  obtain ⟨ray,hc,hd,hu,hw,_,hz,_,norm,_,ratio,_⟩ :=
    adjoint_intrinsic_enlarge E η v ξ s N h α x η₁ W block m μ a hm hμ sep g k i same
      (adjointCutoff E R) subset_union_left weight D models L c hmer ho matchL base added
  change 0 < d E at hd
  change (WE:ℂ) * adjointZetaDen E 0 = J at hz
  have hk (u : V) : 4 ≤ κ u := by
    have := weight u
    unfold κ
    omega
  refine ⟨hc,hd,hw,hu,hk,?_,?_⟩
  · have cast (u : V) : (↑(2*h k u-1 : ℕ) : ℝ) = (κ u : ℝ) - 1 := by
      change (↑(κ u-1 : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by have := hk u; omega),Nat.cast_one]
    simp only [cast] at norm
    exact norm
  intro y hy
  have series (w : P) (out : w ∉ E) :
      HasSum (fun n => QuadraticTwists.Typical.U (2*n) (2 * (α k i w:ℂ).re) *
        (adjointQ w)⁻¹ ^ n) (adjointWeight (adjointQ w) (y w)) ∧
      adjointWeight (adjointQ w) (y w) = A w / adjointZetaTwo w := by
    have eq : adjointWeight (adjointQ w) (y w) =
        adjointWeight (adjointQ w) (2 * (α k i w:ℂ).re) := by
      unfold adjointWeight
      rw [hy w out]
      rfl
    rw [eq,← same w out]
    exact adjoint_even_series w (g w out) (A w)
      (adjoint_norm_local_value E g (fun _ => 1) w out)
  refine ⟨?_,series,?_⟩
  · rw [hz]
    obtain ⟨b,β,H,matchB,rest⟩ := ray
    refine ⟨b,β,H,?_,rest⟩
    intro w out
    obtain ⟨unit,agree⟩ := matchB w out
    exact ⟨unit,agree.trans (hy w out).symm⟩
  · change d (adjointCutoff E R) / d E =
      ∏ w ∈ adjointCutoff E R \ E, A w / adjointZetaTwo w at ratio
    rw [(div_eq_iff hd.ne').mp ratio,mul_comm]
    apply congrArg (d E * ·)
    exact prod_congr rfl (fun w hw' => (series w (mem_sdiff.mp hw').2).2.symm)

end QuadraticTwists.Hilbert.Hecke
