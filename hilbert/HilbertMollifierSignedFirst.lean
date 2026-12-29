import HilbertMollifierSpectralFirst
import HilbertMixedPositiveSign

/-! §§24,28. Positive sign Plancherel mass in the sharp first moment. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F


attribute [local instance] localMeas localBorel localProper hHaar
section
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    {d : FinitePlace F → ℕ} (L : ∀ w ∈ E, TracePlace w (τ w) (d w))
variable (D : ∀ w hw, MixedFamily w (L w hw)) (n : InfinitePlace F → ℕ)

def positiveRealWeight (σ : ∀ w : E, (L w.val w.property).D.Ω) : ℝ :=
  if mixedInfinitySign n *
      (∏ w : E, (labelSign ((D w.val w.property).label (σ w)).2:ℂ)) = 1 then
    ∏ w : E, (L w.val w.property).B.A (σ w)
  else 0

theorem positive_real_support (σ : ∀ w : E, (L w.val w.property).D.Ω) :
    positiveRealWeight E τ L D n σ ≠ 0 ↔
      mixedInfinitySign n * (∏ w : E, (labelSign ((D w.val w.property).label (σ w)).2:ℂ)) = 1 ∧
      ∀ w : E, (L w.val w.property).B.A (σ w) ≠ 0 := by
  unfold positiveRealWeight
  split
  · next h => simp only [h,true_and,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
  · next h => simp only [h,false_and,ne_eq,not_true_eq_false]

def positiveRealMass : ℝ :=
  ∫ σ, positiveRealWeight E τ L D n σ ∂Measure.pi (fun w : E => (L w.val w.property).pl)

theorem positive_real_mass (hc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (he : ∀ j, Even (n j+1)) :
    Integrable (positiveRealWeight E τ L D n) (Measure.pi fun w : E => (L w.val w.property).pl) ∧
    mixedBPlus n (mixedBProduct E τ L false) (mixedBProduct E τ L true) =
      ((2 * positiveRealMass E τ L D n : ℝ) : ℂ) := by
  obtain ⟨hi,eq⟩ := mixed_positive_sign E τ L D n hc he
  have hw : mixedPositiveWeight E τ L D n = fun σ => (positiveRealWeight E τ L D n σ : ℂ) := by
    funext σ
    unfold mixedPositiveWeight positiveRealWeight
    split <;> simp [Complex.ofReal_prod]
  rw [hw] at hi eq
  exact ⟨by simpa using hi.re, by rw [eq,integral_complex_ofReal,Complex.ofReal_mul,
    Complex.ofReal_ofNat,positiveRealMass]⟩

include D in
theorem positive_real_bounds (hc : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (d w))
    (he : ∀ j, Even (n j+1)) (ha : ∀ w hw x, 0 ≤ (L w hw).B.A x) :
    let B := mixedBProduct E τ L false
    let R := mixedBPlus n B (mixedBProduct E τ L true)
    0 ≤ R.re ∧ R.re ≤ 2 * B.re := by
  intro B R
  let μ := fun w : E => (L w.val w.property).pl
  letI : ∀ w : E, SigmaFinite (μ w) := fun w =>
    mixed_plancherel_sigma w.val (L w.val w.property) (D w.val w.property) (hc w.val w.property)
  let A := fun (w : E) (x : (L w.val w.property).D.Ω) => ((L w.val w.property).B.A x:ℂ)
  obtain ⟨hi,eq⟩ := mixed_pi_integral μ A (fun w =>
    mixed_weight_integrable w.val (L w.val w.property) (D w.val w.property) (hc w.val w.property) false)
  let T := fun σ : ∀ w : E, (L w.val w.property).D.Ω => ∏ w : E, (L w.val w.property).B.A (σ w)
  have ht : (fun σ : ∀ w : E, (L w.val w.property).D.Ω => ∏ w : E, A w (σ w)) =
      fun σ => (T σ : ℂ) := by funext σ; simp [T,A,Complex.ofReal_prod]
  rw [ht] at hi eq
  rw [integral_complex_ofReal] at eq
  have hb : B = ((∫ σ, T σ ∂Measure.pi μ : ℝ) : ℂ) := by
    rw [eq]
    exact mixed_b_product E τ L hc D false
  have hp (σ) : 0 ≤ positiveRealWeight E τ L D n σ ∧ positiveRealWeight E τ L D n σ ≤ T σ := by
    have h : 0 ≤ T σ := prod_nonneg fun w _ => ha _ _ _
    unfold positiveRealWeight
    split
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  obtain ⟨hj,hr⟩ := positive_real_mass E τ L D n hc he
  unfold R B
  rw [hr,Complex.ofReal_re,show mixedBProduct E τ L false = _ from hb,Complex.ofReal_re]
  exact ⟨mul_nonneg (by norm_num) (integral_nonneg fun σ => (hp σ).1),
    mul_le_mul_of_nonneg_left (integral_mono hj (by simpa using hi.re) fun σ => (hp σ).2)
      (by norm_num)⟩
end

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
theorem spectral_signed_first {ι : Type} (v : V)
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
    let mass := positiveRealMass bad τ data family n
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
      sharpValue S (K^θ) a (fun i => (Lfin i (1/2)).re) i) - 2 * mass * idealHarmonic S (K^θ)| ≤
      (|κ|+D)*coefficientConstant S hS M (1/10)*C*K^((-4:ℝ)/15) := by
  intro S bad_eq τ ψ dm
  obtain ⟨C,hC,bound⟩ := spectral_sharp_first (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A W coeff mass a Lfin inputs θ κ D δ M hk ht hx hd hc count mert hS
  have eq := (positive_real_mass bad τ data family n (fun w _ => mixed_trace_exact w) even).2
  have hb := bound n hn even K hK l component α unitary kl (levels:=levels) hMass (P:=P) powers
    regular support law low exhaust dim reps Lfin inputs hk ht hx hd hc count mert
  rw [eq,Complex.ofReal_re] at hb
  exact hb

end QuadraticTwists.Hilbert.Hecke
