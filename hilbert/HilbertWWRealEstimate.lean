import HilbertRealFourierOne
import HilbertSelectedWW
import HilbertMixedSelfDual
import HilbertDifferentDiscriminant
import HilbertBesselUnit
import HilbertBesselFactorial
import HilbertWWSatakeTable

/-! §§24–25. WW estimate on incomplete Euler coefficients with the trace
character and the Fourier coefficient of the actual shell vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000
theorem ww_bessel_bounds : BesselBounds :=
  fun n r hr => ⟨jSeries_unit_bound n r,
    bessel_factorial_bound (fun x _ => jSeries_unit_bound 0 x) n hr⟩

set_option maxHeartbeats 9000000 in
theorem ww_real_estimate (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K ε : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (he : 0 < ε)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {sat : ι → Places S K → ℝ}
    (hx : ∀ i ∈ l, ∀ j, sat i j = 2 * (α i (goodPlace j) : ℂ).re)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad mixedTraceChar data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad mixedTraceChar data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    :
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let δ := min ε (1/2)
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    let D := Real.sqrt (absDiscWW F) * zetaWW bad
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
    (∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let r := heckeExponents (S:=S) (K:=K) I
    let test := eulerTest n r bad t
    let u := openOrbital ψ test (↑(Z*E*E):ℂ)
    let m := (Ideal.absNorm I:ℝ)
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    Summable M ∧
    ‖spectralSum bad n l ρ (fun i => (A i : ℂ)) lam -
      (((∏ w ∈ bad, familyIntegral bad mixedTraceChar data w) * (if I = ⊤ then 1 else 0) : ℝ) : ℂ)‖ ≤
      wwCost (Fintype.card V) (C*divisorCost F (δ/2)) (Ideal.absNorm L) (δ/2) * K^(-3+ε) * m^(3/2+ε) := by
  intro ψ δ vec point evalAt t A D Z E phase ev W L d C ν ρ I hl hu cop lam r test u m M
  have coeff (i : ι) (_ : i ∈ l) : (∫ x, W i x ∂ν) = ρ i * (E : ℂ) :=
    (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')).symm
  obtain ⟨hsum,hbound⟩ := twisted_ww (P:=P) (levels:=levels) real_fourier_one ww_bessel_bounds
    v n hn even weight he bad bad_eq μ s axis vol l ρ mixedTraceChar mixed_trace_exact data
    component kl hMass powers regular support law low exhaust dim reps
    (different_norm_discriminant F) hbad hm ψ mixed_trace_diagonal (fun _ => rfl) coeff I hl hu cop
  refine ⟨hsum,?_⟩
  have eq (q : Places S K) : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  have hq (q : Places S K) : goodPlace q ∉ bad :=
    fun e => q.property.2.2.1 (eq q ▸ (bad_eq _).mp e)
  have eig (i : ι) (hi : i ∈ l) : (Primes.basis r (sat i) : ℂ) = lam i := by
    let a := fun w => (α i w : ℂ)
    refine hecke_basis_ideal (wwEulerCoeff bad a) (wwEulerCoeff_one bad a)
      (wwEulerCoeff_mul bad a) (sat i) (fun j => a (goodPlace j))
      (fun j => (α i (goodPlace j)).ne_zero)
      (fun j => by rw [hx i hi]; exact ww_unitary_trace _ (ha i hi _ (hq j)))
      ?_ I hl hu (fun w hw => cop w ((bad_eq w).mpr hw))
    intro q k
    have H := wwEulerCoeff_pow bad a (goodPlace q) k
    rw [eq] at H
    exact H.trans (if_neg (hq q))
  have hcast : spectralSum bad n l ρ (fun i => (A i : ℂ)) lam =
      ((∑ i ∈ l, mass Z (ρ i) * A i * Primes.basis r (sat i) : ℝ) : ℂ) := by
    rw [spectralSum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_mul,eig i hi]
    rfl
  rw [hcast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hbound

end QuadraticTwists.Hilbert.Hecke
