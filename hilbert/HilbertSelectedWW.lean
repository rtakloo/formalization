import HilbertTwistedWW

import HilbertSpectralSelection
import HilbertSpectralReality

/-! §24. Select one coefficient per shell vector from the two period
identities before varying the Hecke ideal. The complex spectral sum
then satisfies the original WW estimate with the same majorant. -/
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
set_option maxHeartbeats 9000000 in
theorem selected_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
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
    (l : Finset ι) [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F))
    (Zcentral : ι → ℂ)
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places S K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0) sat η n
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
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let δ := min ε (1/2)
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let point := traceAxis bad τ data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad τ data
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    let D := Real.sqrt (absDiscWW F) * zetaWW bad
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let φ := fun i y => evalAt y (vec i)
    let half := fun j => (n j + 1) / 2
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    (∀ i ∈ l, ∃! r : ℂ,
      (∫ x, conj (ψ x) * φ i (point x) ∂ν) = r * (spectralExp F : ℂ) ∧
      (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = r * (spectralGamma half : ℂ) * Zcentral i) →
    ∃ ρ : ι → ℂ, (∀ i ∉ l, ρ i = 0) ∧
    (∀ i ∈ l, (∫ x, conj (ψ x) * φ i (point x) ∂ν) = ρ i * (spectralExp F : ℂ)) ∧
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) =
      ρ i * (spectralGamma half : ℂ) * Zcentral i) ∧
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I:ℝ) → (Ideal.absNorm I:ℝ) ≤ K →
    (∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => Primes.basis (heckeExponents (S:=S) (K:=K) I) (sat i)
    let r := heckeExponents (S:=S) (K:=K) I
    let test := eulerTest n r bad t
    let u := openOrbital ψ test (↑(Z*E*E):ℂ)
    let m := (Ideal.absNorm I:ℝ)
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    Summable M ∧
    ‖spectralSum bad n l ρ (fun i => (A i : ℂ)) (fun i => (lam i : ℂ)) -
      (((∏ w ∈ bad, familyIntegral bad τ data w) * (if I = ⊤ then 1 else 0) : ℝ) : ℂ)‖ ≤
      wwCost (Fintype.card V) (C*divisorCost F (δ/2)) (Ideal.absNorm L) (δ/2) * K^(-3+ε) * m^(3/2+ε) := by
  intro δ vec point evalAt t A D Z E φ half L d C ν pair
  obtain ⟨ρ,⟨hoff,hW,hT⟩,_⟩ := spectralSelection bad τ data ψ μ s dm half l φ Zcentral pair
  refine ⟨ρ,hoff,hW,hT,?_⟩
  have heq : spectralExp F = E := by
    simp only [spectralExp,E,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,IsTotallyReal.finrank F]
  have coeff (i : ι) (hi : i ∈ l) :
      (∫ x, conj (ψ x) * φ i (point x) ∂ν) = ρ i * (E : ℂ) := by
    rw [← heq]
    exact hW i hi
  have hall := twisted_ww (P:=P) (levels:=levels) hf hj v n hn even weight he bad bad_eq
    μ s axis vol l ρ τ hc data component kl hMass powers regular support law low exhaust
    dim reps hD hbad hm ψ hpψ productψ coeff
  intro I hmin hmax hcop lam r test u m M
  obtain ⟨hsum,hbound⟩ := hall I hmin hmax hcop
  refine ⟨hsum,?_⟩
  have hcast : spectralSum bad n l ρ (fun i => (A i : ℂ)) (fun i => (lam i : ℂ)) =
      ((∑ i ∈ l, mass Z (ρ i) * A i * lam i : ℝ) : ℂ) := by
    rw [spectralSum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_mul]
    rfl
  rw [hcast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hbound

end QuadraticTwists.Hilbert.Hecke
