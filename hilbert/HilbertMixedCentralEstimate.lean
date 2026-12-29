import HilbertMixedSpectralEstimate
import HilbertKLPeriodNormalization

/-! §§24–25, v1 lines 5500–5550 and 5669–5766. Use the same Satake
parameters for the Hecke polynomial and the Euler product. Only active
indices need Mellin data, even in the full spectral sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F


variable [IsTotallyReal F] [Countable F]
attribute [local instance] mixedIdeleMeas mixedIdeleBorel
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right

attribute [local instance] mixedUnitBorel mixedUnitCountable mixedTorusAction mixedTorusVAdd mixedPlaneAction
open Oscillation

def MixedCentralInputs (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    (dm : Measure (mellinClass F)) (μ : Measure U) (s : Set U)
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : FinitePlace F → ℂˣ)
    (φ : TraceQuotient F → ℂ) (Lfin : ℂ → ℂ) : Prop :=
  let ψ := mixedDomainChar (F:=F) mixedTraceChar
  let ν₀ := fun w : {w : FinitePlace F // w ∉ E} => (ν w.val).map Units.val
  let a := fun w : {w : FinitePlace F // w ∉ E} => (α w.val : ℂ)
  ∃ (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (B C : ℝ) (bands : ℕ → Set (mellinClass F)) (M D : ℝ),
    (∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
    (∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker ((n v+1)/2) y) ∧
    (∀ w : {w : FinitePlace F // w ∉ E}, ∀ z : ℂ, B < z.re →
      goodMellin w.val (W w.val) (ν₀ w) (z - 1/2) = goodEuler w.val (a w) (a w)⁻¹ z) ∧
    (∀ z : ℂ, B < z.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (a w) (a w)⁻¹ z) (Lfin z)) ∧
    (∀ w ∉ E, ∀ k ∈ unitAt w, W w k = 1) ∧
    Differentiable ℂ (mellinPeriod dm φ) ∧ Differentiable ℂ Lfin ∧
    (∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) →
      ∀ z : ℂ, C < z.re →
        mellinPeriod dm φ (z - 1/2) = r * mellinProduct E mixedTraceChar L W R ν₀ (z - 1/2)) ∧
    (∃ r : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) ∧
    AEStronglyMeasurable (fun y => φ (mellinPoint (F:=F) y)) dm ∧
    (⋃ k, bands k) = Set.univ ∧ (∀ k, MeasurableSet (bands k)) ∧
    0 ≤ D ∧ (∀ k, dm (bands k) ≤ ENNReal.ofReal M) ∧
    ∀ k, ∀ y ∈ bands k, ‖φ (mellinPoint (F:=F) y)‖ ≤ D * (1/2 : ℝ)^k

set_option maxHeartbeats 9000000 in
theorem mixed_central_estimate {ι : Type} (v : V)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (ξ : Measure Uˣ) [ξ.IsHaarMeasure]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ξ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hr : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (u : Set Uˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (ha : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (bad : Finset (FinitePlace F))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ bad)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (family : ∀ w hw, MixedFamily w (data w hw)) {ε : ℝ} (hε : 0 < ε) :
    let S := mixedPrimeSet bad
    let bad_eq := fun w => (mixed_prime_mem bad w).symm
    let τ := mixedTraceChar (F:=F)
    let ψ := mixedDomainChar τ
    let dm := (ξ.restrict u).map (fun y : Uˣ => (y : mellinClass F))
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : V → ℕ) (_hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j + 1))
      (K : ℝ) (_hK : (∏ j, mixedWeights n j) = K) (l : Finset ι)
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (_unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (_kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (_hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (_support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (_exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R))),
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let active := l.filter (fun i => (A i : ℂ) * lam i ≠ 0)

    let W := fun i => ∫ b in s, conj (ψ b) * φ i (traceAxis bad τ data b) ∂μ
    let coeff := fun i => W i / (spectralExp F : ℂ)
    ∀ Lfin : ι → ℂ → ℂ,
    (∀ i ∈ active, MixedCentralInputs ν dm μ s bad data (fun w hw => component w hw i)
      n (α i) (φ i) (Lfin i)) →
    let Z := spectralSum bad n l coeff (fun i => (A i : ℂ)) (fun i => lam i * Lfin i (1/2))
    Z = mixedTraceIntegral ξ μ bad data u s n K I / (mixedDen bad n : ℂ) ∧
    ‖Z -
      mixedBPlus n (mixedBProduct bad τ data false) (mixedBProduct bad τ data true) *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
      C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  intro S bad_eq τ ψ dm

  obtain ⟨C,hC,bound⟩ := mixed_spectral_estimate (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family hε
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A I hl hI cop lam active W coeff Lfin inputs Z
  let T := fun i y => φ i (mellinPoint (F:=F) y)
  let J := fun i => ∫ y, T i y ∂dm
  let H := fun i => (spectralMass bad n (coeff i) : ℂ) * Lfin i (1/2)
  have line (i) (hi : i ∈ active) :
      Integrable (T i) dm ∧ J i * conj (W i) / (mixedDen bad n : ℂ) = H i := by
    obtain ⟨Wf,R,B,G,bands,M,D,shell,profile,localEq,prod,good,hp,hf,law',eul,meas,
      allBands,measBands,hd,vol,decay⟩ := inputs i hi
    have pos (j) : 0 < (n j+1)/2 := by have := hn j; omega
    have e := kl_line_normalization dm (φ i) bad τ data (fun w hw => component w hw i)
      (mixed_different_support bad cover) (different_norm_discriminant F) Wf shell R
      (fun j => (n j+1)/2) pos profile (fun w => (ν w.val).map Units.val)
      (fun w => (α i w.val : ℂ)) (fun w => (α i w.val : ℂ)⁻¹) B localEq
      (fun w => mul_inv_cancel₀ (α i w.val).ne_zero) (Lfin i) prod ψ μ s good hp hf G
      law' eul n hn meas bands allBands measBands M D hd vol decay
    exact ⟨e.1,e.2.2⟩
  obtain ⟨hval,hest⟩ := bound n hn even K hK l component α unitary kl (levels:=levels)
    hMass (P:=P) powers regular support law low exhaust dim reps I hl hI cop
    (fun i hi => (line i hi).1)
  have div := kl_active_period_sum active (fun i => (A i : ℂ)) lam J W H
    (mixedDen bad n : ℂ) _ hval.symm (fun i hi => (line i hi).2)
  have eq : Z = mixedTraceIntegral ξ μ bad data u s n K I / (mixedDen bad n : ℂ) := by
    rw [div]
    calc
      Z = ∑ i ∈ l, (A i : ℂ) * lam i * H i := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [H]
        ring
      _ = _ := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro i hi hn'
        have hz : (A i : ℂ) * lam i = 0 :=
          Classical.byContradiction fun hne => hn' (mem_filter.mpr ⟨hi,hne⟩)
        rw [hz,zero_mul]
  refine ⟨eq,?_⟩
  rw [eq,← hval]
  exact hest

end QuadraticTwists.Hilbert.Hecke
