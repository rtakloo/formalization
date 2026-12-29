import HilbertWWRealEstimate
import HilbertWWCommonVector
import HilbertTraceCovolume
import HilbertRegularDifferent
import HilbertMixedBoxCalibration
import HilbertIdealTrace

/-! §24. Produce the ideal WW input and the Hecke relation for
the sieve from the first-shell bound on the common packet. -/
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

omit [IsTotallyReal F] [Countable F] in
theorem ww_euler_index {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (α : FinitePlace F → ℂˣ) (ha : ∀ w, ‖(α w : ℂ)‖ = 1)
    {X : ℝ} (k : Places S X → ℕ) :
    let a := wwEulerCoeff bad (fun w => (α w : ℂ))
    a (idealIndex k) = (Primes.basis k (fun q => (a q.val).re) : ℂ) := by
  intro a
  have hp (q : Places S X) (r : ℕ) : a (q.val^r) =
      (Typical.U r (2 * (α (goodPlace q) : ℂ).re) : ℂ) := by
    have eq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
      congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
    have hq : goodPlace q ∉ bad := fun e => q.property.2.2.1 (eq ▸ (bad_eq _).mp e)
    have H := ww_real_prime_power bad α (goodPlace q) hq (ha _) r
    rw [eq] at H
    exact H
  rw [hecke_index_product a (wwEulerCoeff_one _ _) (wwEulerCoeff_mul _ _),Primes.basis,
    Complex.ofReal_prod]
  refine prod_congr rfl fun q _ => ?_
  have h1 := hp q 1
  rw [pow_one,Typical.U] at h1
  rw [hp,h1,Complex.ofReal_re]

set_option maxHeartbeats 9000000 in
theorem ww_calibrated_estimate (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (l : Finset ι)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places S K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad mixedTraceChar data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad mixedTraceChar data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (hb : ∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    :
    ∃ (μ : Measure U) (s : Set U) (α : ι → FinitePlace F → ℂˣ),
    μ.IsAddHaarMeasure ∧ μ.Regular ∧ IsAddFundamentalDomain F s μ ∧ μ s = 1 ∧
    (∀ i w, ‖(α i w : ℂ)‖ = 1) ∧
    (∀ i ∈ l, ∀ j, sat i j = 2 * (α i (goodPlace j) : ℂ).re) ∧
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)

    let a := fun i I => (wwEulerCoeff bad (fun w => (α i w : ℂ)) I).re
    let B := ∏ w ∈ bad, familyIntegral bad mixedTraceChar data w
    let cost := wwCost (Fintype.card V) (C * divisorCost F (1/8)) (Ideal.absNorm L) (1/8)
    (∀ X : ℝ, ∀ i ∈ l, ∀ k : Places S X → ℕ,
      a i (idealIndex k) = Primes.basis k (fun q => a i q.val)) ∧
    WW S K B cost l (fun i => spectralMass bad n (ρ i) * A i) a := by
  obtain ⟨_,_,_,μ,hμ,hreg,_,hm,_⟩ := regular_different F
  have hs := trace_domain_fundamental μ
  generalize hs' : traceProjection ⁻¹' ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F) ∩
    cylinder (F:=F) ∅ = s at hs
  have hv := trace_domain_mass_one μ hm hs
  have vol : (μ.restrict s).real Set.univ = 1 := by simp [measureReal_def,hv]
  obtain ⟨α,ha,hx⟩ := (ww_unitary_shell_iff P powers).mp hb
  refine ⟨μ,s,α,hμ,hreg,hs,hv,ha,hx,?_⟩
  intro ψ vec point evalAt t A E phase ev W L d C ν ρ a B cost
  constructor
  · intro X i _ k
    exact congrArg Complex.re (ww_euler_index bad bad_eq (α i) (ha i) k)
  intro I hl hu hc
  have cop (w : FinitePlace F) (hw : w ∈ bad) := hc _ ((bad_eq w).mp hw)
  have H := (ww_real_estimate (P:=P) (levels:=levels) v n hn even weight
    (show (0:ℝ) < 1/4 by norm_num) bad bad_eq μ s hs vol l data component α
    (fun i _ w _ => ha i w) hx kl hMass powers regular support law low exhaust dim reps hbad
    (hm.trans (mixed_different_mass bad hbad).symm) I hl hu cop).2
  have H' := (Complex.abs_re_le_norm _).trans H
  rw [show min (1/4:ℝ) (1/2) / 2 = 1/8 by norm_num] at H'
  simp only [Complex.sub_re,Complex.ofReal_re,spectralSum,Complex.re_sum,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at H'
  exact H'

end QuadraticTwists.Hilbert.Hecke
