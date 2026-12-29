import HilbertWWFixedSieve
import HilbertAdjointFiniteSeries
import HilbertAdjointWeightCutoff

/-! §29, lines 6810–6834. Restrict the base conductor packet to Ω.
Only Satake traces in the WW window affect the sieve. The family
may use its own unitary parameters at all places outside the base. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal

section
variable {F : Type} [Field F] [NumberField F]

theorem adjoint_packet_coeff (E : Finset (FinitePlace F)) {K : ℝ}
    (sat : Places (mixedPrimeSet E) K → ℝ) (α : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (hx : ∀ q, sat q = 2 * (α (goodPlace q) : ℂ).re)
    {m : Ideal (𝓞 F)} (hm : m ∈ awayIdeals (mixedPrimeSet E) K) :
    wwEulerCoeff E (fun w => (α w : ℂ)) m =
      (Primes.basis (heckeExponents m) sat : ℂ) := by
  let a := fun w => (α w : ℂ)
  let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) m
  have he : idealIndex r = m := ww_away_index hm
  calc
    _ = wwEulerCoeff E a (idealIndex r) := congrArg (wwEulerCoeff E a) he.symm
    _ = _ := by
      rw [hecke_index_product (wwEulerCoeff E a) (wwEulerCoeff_one E a)
        (wwEulerCoeff_mul E a),Primes.basis,Complex.ofReal_prod]
      refine prod_congr rfl fun q _ => ?_
      have eq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
        congrArg HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
      have hq : goodPlace q ∉ E := fun h => q.property.2.2.1 ⟨_,h,eq⟩
      have H := ww_real_prime_power E α (goodPlace q) hq (ha _ hq) (r q)
      rw [eq,← hx q] at H
      exact H

theorem adjoint_packet_mass (E : Finset (FinitePlace F)) (n : InfinitePlace F → ℕ)
    (b : Finset (FinitePlace F) → ℝ) (ρ : ℂ) (hb : b E = ‖ρ‖^2) :
    adjointMass b (Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)) E =
      spectralMass E n ρ := by
  rw [adjointMass,hb,spectralMass,spectralDen,zetaWW]
  simp only [adjointZetaOne]
  rw [mul_right_comm (Real.sqrt (absDiscWW F))]

end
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
theorem adjoint_packet_sieve (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (bad : Finset (FinitePlace F))
    (J : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J * Y)
    (l : Finset ι)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places (mixedPrimeSet bad) K → ℝ}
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
    (cond : ∀ w (hw : w ∈ bad), (data w hw).D.Ω → ℕ)
    (bound : FinitePlace F → ℕ)
    (cut : ∀ w (hw : w ∈ bad) σ, (data w hw).B.A σ =
      if cond w hw σ ≤ bound w then 1 else 0) :
    ∃ (μ : Measure U) (s : Set U),
    μ.IsAddHaarMeasure ∧ μ.Regular ∧ IsAddFundamentalDomain F s μ ∧ μ s = 1 ∧
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let vec := P.shellIn levels regular (fun w => (mixed_prime_mem bad w).mpr) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)


    let Z := Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)
    let B := ∏ w ∈ bad, familyIntegral bad mixedTraceChar data w
    let cost := wwCost (Fintype.card V) (C * divisorCost F (1/8)) (Ideal.absNorm L) (1/8)
    ∀ Ω : Finset ι, Ω ⊆ l →
    (∀ i ∈ Ω, ∀ w (hw : w ∈ bad), cond w hw (component w hw i) ≤ bound w) →
    ∀ (b : ι → Finset (FinitePlace F) → ℝ), (∀ i ∈ Ω, b i bad = ‖ρ i‖^2) →
    ∀ α : ι → FinitePlace F → ℂˣ, (∀ i ∈ Ω, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1) →
    (∀ i ∈ Ω, ∀ q, sat i q = 2 * (α i (goodPlace q) : ℂ).re) →
    let d₀ := fun i => adjointMass (b i) Z bad
    let a := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ))
    (∀ i ∈ Ω, 0 ≤ d₀ i) ∧
    (∀ i ∈ Ω, ∀ m ∈ awayIdeals (mixedPrimeSet bad) K,
      a i m = (Primes.basis (heckeExponents m) (sat i) : ℂ)) ∧
    ∀ T : Finset (Ideal (𝓞 F)), T ⊆ awayIdeals (mixedPrimeSet bad) (K^(1/4:ℝ)) →
    ∀ x : Ideal (𝓞 F) → ℂ,
      ∑ i ∈ Ω, d₀ i * ‖∑ m ∈ T, x m * a i m‖^2 ≤
        (B + cost * J^2) * ∑ m ∈ T, ‖x m‖^2 := by
  obtain ⟨μ,s,β,hμ,hr,hdom,hvol,hβ,hx,hsieve⟩ :=
    ww_fixed_sieve (P:=P) (levels:=levels) v n hn even weight bad
      (fun w => (mixed_prime_mem bad w).symm) (adjoint_base_primes bad) J count l
      data component kl hMass powers hb regular support law low exhaust dim reps hbad
  refine ⟨μ,s,hμ,hr,hdom,hvol,?_⟩
  intro ψ vec point evalAt t E phase ev W L d C ν ρ Z B cost Ω sub cover b hcoeff α ha hα d₀ a
  have mass (i) (hi : i ∈ Ω) : d₀ i = spectralMass bad n (ρ i) :=
    adjoint_packet_mass bad n (b i) (ρ i) (hcoeff i hi)
  have pos (i) : 0 ≤ spectralMass bad n (ρ i) :=
    div_nonneg (sq_nonneg _) (spectralDen_pos bad n hn).le
  have eig (i) (hi : i ∈ Ω) (m) (hm : m ∈ awayIdeals (mixedPrimeSet bad) K) :
      a i m = (Primes.basis (heckeExponents m) (sat i) : ℂ) :=
    adjoint_packet_coeff bad (sat i) (α i) (ha i hi) (hα i hi) hm
  refine ⟨fun i hi => (pos i).trans_eq (mass i hi).symm,eig,?_⟩
  intro T ht x
  have hk : 1 ≤ K := by
    rw [← weight]
    simpa using (prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=fun j => (n j:ℝ)+1) (fun _ _ => zero_le_one) (fun _ _ => by simp))
  have hT (m) (hm : m ∈ T) : m ∈ awayIdeals (mixedPrimeSet bad) K := by
    obtain ⟨h,u,o⟩ := (awayIdeals_mem _).mp (ht hm)
    exact (awayIdeals_mem _).mpr ⟨h,u.trans (Real.rpow_le_self_of_one_le hk (by norm_num)),o⟩
  let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then
    (data w hw).B.A (component w hw i) else 1
  have major (i) (_ : i ∈ l) : (if i ∈ Ω then d₀ i else 0) ≤ spectralMass bad n (ρ i) * A i := by
    by_cases hi : i ∈ Ω
    · have hA : A i = 1 := by
        refine prod_eq_one fun w hw => ?_
        rw [dif_pos hw,cut,if_pos (cover i hi w hw)]
      rw [if_pos hi,mass i hi,hA,mul_one]
    · rw [if_neg hi]
      refine mul_nonneg (pos i) (prod_nonneg fun w hw => ?_)
      rw [dif_pos hw,cut]
      split <;> norm_num
  refine le_trans (le_of_eq ?_) (hsieve Ω sub d₀ major T ht x)
  refine sum_congr rfl fun i hi => ?_
  have he : (∑ m ∈ T, x m * a i m) =
      ∑ m ∈ T, x m * wwEulerCoeff bad (fun w => (β i w : ℂ)) m := by
    refine sum_congr rfl fun m hm => congrArg (x m * ·) ?_
    exact (eig i hi m (hT m hm)).trans
      (adjoint_packet_coeff bad (sat i) (β i) (fun w _ => hβ i w)
        (hx i (sub hi)) (hT m hm)).symm
  rw [he]

end QuadraticTwists.Hilbert.Hecke
