import HilbertMollifierFirstError
import HilbertMixedCentralEstimate
import HilbertWWSatakeTable
import HilbertSpectralReality

/-! §§25,28. Project the calibrated mixed estimate to the real axis.
The central values are real on active components by Euler continuation.
The main term uses the real part of the mixed constant explicitly. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F

theorem first_euler_real (bad : Finset (FinitePlace F)) (α : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ bad, ‖(α w : ℂ)‖ = 1) (m : Ideal (𝓞 F)) :
    (wwEulerCoeff bad (fun w => (α w : ℂ)) m).im = 0 := by
  by_cases h : m = 0
  · simp [wwEulerCoeff,h]
  have hs := wwEulerCoeff_support bad (fun w => (α w : ℂ)) h
  rw [wwEulerCoeff,if_neg h,finprod_eq_prod_of_mulSupport_subset _ (s:=hs.toFinset) (by simp)]
  let g := fun w => wwEulerFactor bad (fun v => (α v : ℂ)) w (localExponent m w)
  have eq : ∏ w ∈ hs.toFinset, g w = ((∏ w ∈ hs.toFinset, (g w).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun w _ => ?_
    by_cases hw : w ∈ bad
    · simp [g,wwEulerFactor,hw]
    have ht := ww_real_prime_power bad α w hw (ha w hw) (localExponent m w)
    rw [wwEulerCoeff_pow] at ht
    simp [g,ht]
  exact congrArg Complex.im eq

theorem first_spectral_real {ι : Type} (bad : Finset (FinitePlace F)) (n : V → ℕ)
    (l : Finset ι) (coeff : ι → ℂ) (A : ι → ℝ) (α : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    (L : ι → ℂ) (B : ℂ) (K C : ℝ)
    (tr : ∀ m : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm m : ℝ) → (Ideal.absNorm m : ℝ) ≤ K →
      (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ m) →
      ‖spectralSum bad n l coeff (fun i => (A i : ℂ))
        (fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) m * L i) -
        B * (↑((Ideal.absNorm m:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
        C * K^(-3/2+(1:ℝ)/10) * (Ideal.absNorm m:ℝ)^(5/2+(1:ℝ)/10)) :
    firstWtHyp (mixedPrimeSet bad) K C B.re l (fun i => spectralMass bad n (coeff i))
      A (fun i => (L i).re) (fun i m => (wwEulerCoeff bad (fun w => (α i w : ℂ)) m).re) := by
  intro m hm
  obtain ⟨h0,hk,hc⟩ := (awayIdeals_mem _).mp hm
  have hl : 1 ≤ (Ideal.absNorm m : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
  have ht := (Complex.abs_re_le_norm _).trans
    (tr m hl hk (fun w hw => hc _ ((mixed_prime_mem bad w).mpr hw)))
  rw [show (-3:ℝ)/2+1/10 = -7/5 by norm_num,show (5:ℝ)/2+1/10 = 13/5 by norm_num] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [spectralSum,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,neg_div,Real.rpow_neg (by linarith : 0 ≤ (Ideal.absNorm m:ℝ)),
    ← Real.sqrt_eq_rpow,div_eq_mul_inv]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  simp [Complex.mul_re,Complex.mul_im,first_euler_real bad (α i) (ha i hi)]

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

omit [Countable F] in
theorem first_central_real (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    (dm : Measure (mellinClass F)) (μ : Measure U) (s : Set U)
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : FinitePlace F → ℂˣ)
    (φ : TraceQuotient F → ℂ) (Lfin : ℂ → ℂ)
    (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1) (h : MixedCentralInputs ν dm μ s E L σ n α φ Lfin) :
    conj (Lfin (1/2)) = Lfin (1/2) := by
  obtain ⟨W,R,B,C,bands,M,D,_,_,_,prod,_,_,hf,_⟩ := h
  have ht := spectralReality E (fun w => (α w.val : ℂ))
    (fun w => (α w.val).ne_zero) (fun w => by rw [ww_unitary_trace _ (ha _ w.property),
      Complex.conj_ofReal]) Lfin hf B prod (1/2)
  simpa using ht

set_option maxHeartbeats 9000000 in
theorem spectral_sharp_first {ι : Type} (v : V)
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
    (family : ∀ w hw, MixedFamily w (data w hw)) :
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
    let W := fun i => ∫ b in s, conj (ψ b) * φ i (traceAxis bad τ data b) ∂μ
    let coeff := fun i => W i / (spectralExp F : ℂ)
    let B := mixedBPlus n (mixedBProduct bad τ data false) (mixedBProduct bad τ data true)
    let a := fun i m => (wwEulerCoeff bad (fun w => (α i w : ℂ)) m).re
    ∀ (Lfin : ι → ℂ → ℂ),
    (∀ i ∈ l, A i ≠ 0 → MixedCentralInputs ν dm μ s bad data (fun w hw => component w hw i)
      n (α i) (φ i) (Lfin i)) →
    ∀ {θ κ D δ M : ℝ}, 1 ≤ K → θ ≤ 1/3 → 2 ≤ K^θ → 0 < δ → 0 ≤ D →
    (∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ D * Y ^ (1 - δ)) →
    (∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - Real.log Y| ≤ M) →
    let hS : S.Finite := bad.finite_toSet.image (fun w : FinitePlace F => w.maximalIdeal.asIdeal)
    |(∑ i ∈ l, spectralMass bad n (coeff i) * A i *
      sharpValue S (K^θ) a (fun i => (Lfin i (1/2)).re) i) - B.re * idealHarmonic S (K^θ)| ≤
      (|κ|+D)*coefficientConstant S hS M (1/10)*C*K^((-4:ℝ)/15) := by
  intro S bad_eq τ ψ dm
  obtain ⟨C,hC,bound⟩ := mixed_central_estimate (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family (ε:=1/10) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A W coeff B a Lfin inputs θ κ D δ M hk ht hx hd hc count mert hS
  have hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime := by
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime⟩
  refine sharp_first_power hS hs l _ A _ a hC hk ht hx hd hc count mert
    (first_spectral_real bad n l coeff A α unitary (fun i => Lfin i (1/2)) B K C ?_)
  intro m hl hmk cop
  refine (bound n hn even K hK l component α unitary kl (levels:=levels)
    hMass (P:=P) powers regular support law low exhaust dim reps m hl hmk cop Lfin ?_).2
  intro i hi
  exact inputs i (mem_filter.mp hi).1 (fun hzero => (mem_filter.mp hi).2
    (by change (A i : ℂ) * _ = 0; rw [hzero,Complex.ofReal_zero,zero_mul]))

end QuadraticTwists.Hilbert.Hecke
