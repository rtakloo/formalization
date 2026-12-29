import HilbertMixedWtRow
import HilbertMixedBPlusReal
import HilbertAdjointPacketSieve
import HilbertHarmonicTraceQuarter

/-! §§24–25, lines 5455–5472 and 5663–5767, and §28, lines 6464–6487.
Take the real part of the signed mixed main term before fixing ε = 1/10.
Transfer to an ambient harmonic packet by matching only the lines with
nonzero local test. The coefficient comparison uses the Hecke window
through K, so no choice of Satake roots beyond this window is shared. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]

theorem mixed_first_packet_transfer {ι κ : Type} (E : Finset (FinitePlace F))
    (n : InfinitePlace F → ℕ) {K C B : ℝ} (l : Finset ι)
    (coeff : ι → ℂ) (A L : ι → ℝ) (α : ι → FinitePlace F → ℂˣ)
    (unit : ∀ i ∈ l, ∀ w ∉ E, ‖(α i w : ℂ)‖ = 1)
    (wt : firstWtHyp (mixedPrimeSet E) K C B l
      (fun i => spectralMass E n (coeff i) * A i) (fun _ => 1) L
      (fun i => harmonicTraceCoeff E (α i)))
    (p : Finset κ) (T V : κ → ℝ) (b : κ → Finset (FinitePlace F) → ℝ)
    (β : κ → FinitePlace F → ℂˣ) (j : κ → ι)
    (hinj : Set.InjOn j ↑(p.filter (fun i => T i ≠ 0)))
    (himage : (p.filter (fun i => T i ≠ 0)).image j = l.filter (fun i => A i ≠ 0))
    (hmatch : ∀ i ∈ p, T i ≠ 0 → T i = A (j i) ∧ b i E = ‖coeff (j i)‖^2 ∧
      (coeff (j i) ≠ 0 → V i = L (j i) ∧
        (∀ w ∉ E, ‖(β i w : ℂ)‖ = 1) ∧
        ∀ q : Places (mixedPrimeSet E) K,
          (β i (goodPlace q) : ℂ).re = (α (j i) (goodPlace q) : ℂ).re)) :
    firstWtHyp (mixedPrimeSet E) K C B p
      (fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) E * T i)
      (fun _ => 1) V (fun i => harmonicTraceCoeff E (β i)) := by
  intro m hm
  refine le_trans (le_of_eq ?_) (wt m hm)
  congr 2
  let t := p.filter (fun i => T i ≠ 0)
  let u := l.filter (fun i => A i ≠ 0)
  let x := fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) E *
    T i * 1 * (harmonicTraceCoeff E (β i) m * V i)
  let y := fun i => spectralMass E n (coeff i) * A i * 1 *
    (harmonicTraceCoeff E (α i) m * L i)
  change (∑ i ∈ p, x i) = ∑ i ∈ l, y i
  have left : (∑ i ∈ t, x i) = ∑ i ∈ p, x i := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi ho
    have hz : T i = 0 := Classical.byContradiction fun h => ho (mem_filter.mpr ⟨hi,h⟩)
    simp only [x,hz,mul_zero,zero_mul]
  have right : (∑ i ∈ u, y i) = ∑ i ∈ l, y i := by
    refine sum_subset (filter_subset _ _) ?_
    intro i hi ho
    have hz : A i = 0 := Classical.byContradiction fun h => ho (mem_filter.mpr ⟨hi,h⟩)
    simp only [y,hz,mul_zero,zero_mul]
  rw [← left,← right,show u = t.image j from himage.symm,sum_image hinj]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hip,hit⟩ := mem_filter.mp hi
  have hji : j i ∈ l := by
    have h : j i ∈ t.image j := mem_image_of_mem j hi
    rw [show t.image j = u from himage] at h
    exact (mem_filter.mp h).1
  obtain ⟨ht,hb,hv⟩ := hmatch i hip hit
  unfold x y
  rw [adjoint_packet_mass E n (b i) (coeff (j i)) hb,ht]
  by_cases hz : coeff (j i) = 0
  · simp [spectralMass,hz]
  obtain ⟨hl,hu,hq⟩ := hv hz
  let sat := fun q : Places (mixedPrimeSet E) K => 2 * (α (j i) (goodPlace q) : ℂ).re
  have eq := (adjoint_packet_coeff E sat (β i) hu
    (fun q => congrArg (fun t : ℝ => 2*t) (hq q).symm) hm).trans
    (adjoint_packet_coeff E sat (α (j i)) (unit _ hji) (fun _ => rfl) hm).symm
  rw [hl,harmonicTraceCoeff,harmonicTraceCoeff,eq]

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

set_option maxHeartbeats 9000000 in
theorem mixed_central_first_row {ι : Type} (v : InfinitePlace F)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 F) F)ˣ) [ξ.IsHaarMeasure]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ξ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hr : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set (AdeleRing (𝓞 F) F))
    (axis : IsAddFundamentalDomain F s μ)
    (ha : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (bad : Finset (FinitePlace F))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ bad)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (family : ∀ w hw, MixedFamily w (data w hw))
    {ε : ℝ} (hε : 0 < ε) :
    let S := mixedPrimeSet bad
    let bad_eq := fun w => (mixed_prime_mem bad w).symm
    let τ := mixedTraceChar (F:=F)
    let ψ := mixedDomainChar τ
    let dm := (ξ.restrict u).map (fun y : (AdeleRing (𝓞 F) F)ˣ => (y : mellinClass F))
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : InfinitePlace F → ℕ) (_hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j + 1))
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
    let W := fun i => ∫ b in s, conj (ψ b) * φ i (traceAxis bad τ data b) ∂μ
    let coeff := fun i => W i / (spectralExp F : ℂ)
    let a := fun i m => (wwEulerCoeff bad (fun w => (α i w : ℂ)) m).re
    ∀ (Lfin : ι → ℂ → ℂ),
    (∀ i ∈ l, A i ≠ 0 → MixedCentralInputs ν dm μ s bad data (fun w hw => component w hw i)
      n (α i) (φ i) (Lfin i)) →
    let plus := (∏ w ∈ bad, if hw : w ∈ bad then ∫ x, (data w hw).B.A x ∂(data w hw).pl else 1) +
      (∏ j, (-1:ℝ)^((n j+1)/2)) * (∏ w ∈ bad, if hw : w ∈ bad then
        ∫ x, (data w hw).B.A x * labelSign ((family w hw).label x).2 ∂(data w hw).pl else 1)
    let central := fun i => (Lfin i (1/2)).re
    generalWtHyp S K ε C plus l (fun i => spectralMass bad n (coeff i) * A i)
      (fun _ => 1) central a ∧
    (ε = 1/10 →
      firstWtHyp S K C plus l (fun i => spectralMass bad n (coeff i) * A i)
        (fun _ => 1) central a ∧
      ∀ {κ : Type} (p : Finset κ) (T V : κ → ℝ) (b : κ → Finset (FinitePlace F) → ℝ)
        (β : κ → FinitePlace F → ℂˣ) (j : κ → ι),
      Set.InjOn j ↑(p.filter (fun i => T i ≠ 0)) →
      (p.filter (fun i => T i ≠ 0)).image j = l.filter (fun i => A i ≠ 0) →
      (∀ i ∈ p, T i ≠ 0 → T i = A (j i) ∧ b i bad = ‖coeff (j i)‖^2 ∧
        (coeff (j i) ≠ 0 → V i = central (j i) ∧
          (∀ w ∉ bad, ‖(β i w : ℂ)‖ = 1) ∧
          ∀ q : Places S K,
            (β i (goodPlace q) : ℂ).re = (α (j i) (goodPlace q) : ℂ).re)) →
      firstWtHyp S K C plus p
        (fun i => adjointMass (b i) (Real.sqrt (absDiscWW F) * ∏ v, projMass (n v)) bad * T i)
        (fun _ => 1) V (fun i => harmonicTraceCoeff bad (β i))) := by
  intro S bad_eq τ ψ dm
  obtain ⟨C,hC,rows⟩ := mixed_central_wt_row (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family hε
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A W coeff a Lfin inputs plus central
  have r2 := (rows n hn even K hK l component α unitary kl (levels:=levels)
    hMass (P:=P) powers regular support law low exhaust dim reps Lfin inputs).2
  have hb := (mixed_bplus_real bad (mixedTraceChar (F:=F)) data n even (fun w _ => mixed_trace_exact w) family).2.1
  rw [hb] at r2
  refine ⟨r2,fun h1 => ?_⟩
  have wt : firstWtHyp S K C plus l (fun i => spectralMass bad n (coeff i) * A i)
      (fun _ => 1) central a := by
    intro m hm
    have h2 := r2 m hm
    rw [h1,show (-3:ℝ)/2+1/10 = -7/5 by norm_num,
      show (5:ℝ)/2+1/10 = 13/5 by norm_num] at h2
    exact h2
  refine ⟨wt,?_⟩
  intro κ p T V b β j hinj himage hmatch
  exact mixed_first_packet_transfer bad n l coeff A central α unitary wt p T V b β j
    hinj himage hmatch

end QuadraticTwists.Hilbert.Hecke
