import HilbertWWIdealFamily
import HilbertLevelIdeal

/-! §24, lines 5487–5540. The incomplete Euler coefficients are
defined independently of the norm cutoff. Exceptional places contribute
one. Only ideals prime to the exceptional set enter the four traces. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical ENNReal
section
variable {F : Type} [Field F] [NumberField F]
  (E : Finset (FinitePlace F)) (α : FinitePlace F → ℂ)

def wwEulerFactor (w : FinitePlace F) (r : ℕ) : ℂ :=
  if w ∈ E then 1 else ∑ j ∈ range (r+1), α w ^ (2*(j:ℤ)-(r:ℤ))

theorem wwEulerFactor_zero (w : FinitePlace F) : wwEulerFactor E α w 0 = 1 := by
  simp [wwEulerFactor]

def wwEulerCoeff (I : Ideal (𝓞 F)) : ℂ :=
  if I = 0 then 0 else ∏ᶠ w, wwEulerFactor E α w (localExponent I w)

theorem wwEulerCoeff_support {I : Ideal (𝓞 F)} (hi : I ≠ 0) :
    (Function.mulSupport (fun w => wwEulerFactor E α w (localExponent I w))).Finite := by
  obtain ⟨T,hT,_⟩ := ideal_places hi
  refine T.finite_toSet.subset fun w hw => ?_
  by_contra hn
  exact hw (by dsimp only; rw [hT w hn,wwEulerFactor_zero])

theorem wwEulerCoeff_one : wwEulerCoeff E α 1 = 1 := by
  have h (w : FinitePlace F) : localExponent 1 w = 0 := by
    simpa using exponent_prime_pow w w 0
  rw [wwEulerCoeff,if_neg one_ne_zero]
  simp only [h,wwEulerFactor_zero,finprod_one]

theorem wwEulerCoeff_mul (I J : Ideal (𝓞 F)) (hc : IsCoprime I J) :
    wwEulerCoeff E α (I*J) = wwEulerCoeff E α I * wwEulerCoeff E α J := by
  by_cases hi : I = 0
  · simp [hi,wwEulerCoeff]
  by_cases hj : J = 0
  · simp [hj,wwEulerCoeff]
  rw [wwEulerCoeff,if_neg (mul_ne_zero hi hj),wwEulerCoeff,if_neg hi,wwEulerCoeff,if_neg hj,
    ← finprod_mul_distrib (wwEulerCoeff_support E α hi) (wwEulerCoeff_support E α hj)]
  refine finprod_congr fun w => ?_
  have hp := w.maximalIdeal.irreducible
  have h : localExponent (I*J) w = localExponent I w + localExponent J w := by
    unfold localExponent
    rw [← Associates.mk_mul_mk,Associates.count_mul (Associates.mk_ne_zero.mpr hi)
      (Associates.mk_ne_zero.mpr hj) (Associates.irreducible_mk.mpr hp)]
  rw [h]
  by_cases hx : localExponent I w = 0
  · rw [hx,zero_add,wwEulerFactor_zero,one_mul]
  have hy : localExponent J w = 0 := by
    by_contra hn
    exact hp.not_isUnit (hc.isUnit_of_dvd' ((Associates.count_ne_zero_iff_dvd hi hp).mp hx)
      ((Associates.count_ne_zero_iff_dvd hj hp).mp hn))
  rw [hy,add_zero,wwEulerFactor_zero,mul_one]

theorem wwEulerCoeff_pow (v : FinitePlace F) (n : ℕ) :
    wwEulerCoeff E α (v.maximalIdeal.asIdeal ^ n) = wwEulerFactor E α v n := by
  rw [wwEulerCoeff,if_neg (pow_ne_zero n v.maximalIdeal.irreducible.ne_zero),
    finprod_eq_prod_of_mulSupport_subset _ (s := {v}),prod_singleton,exponent_prime_pow,if_pos rfl]
  intro w hw
  by_contra hn
  have h : v ≠ w := fun e => hn (by simp [e])
  exact hw (by dsimp only; rw [exponent_prime_pow,if_neg h,wwEulerFactor_zero])

end
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem kl_ww_euler_family (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ}
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (ρ : ι → ℂ) (L : ι → ℝ)
    [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F)) [SFinite dm]
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    {sat : ι → Places S K → ℝ}
    (α : ι → FinitePlace F → ℂ)
    (nonzero : ∀ i ∈ l, ∀ q : Places S K, α i (goodPlace q) ≠ 0)
    (trace : ∀ i ∈ l, ∀ q, α i (goodPlace q) + (α i (goodPlace q))⁻¹ = (sat i q : ℂ))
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
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    (∀ i ∈ l, (∫ x in s, conj (ψ x) * φ i (traceAxis bad τ data x) ∂μ) =
      ρ i * (spectralExp F : ℂ)) →
    (∀ i ∈ l, Integrable (fun x => φ i (mellinPoint (F:=F) x)) dm) →
    (∀ i ∈ l, (∫ x, φ i (mellinPoint (F:=F) x) ∂dm) =
      ρ i * (spectralGamma (fun j => (n j + 1) / 2) : ℂ) * L i) →
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let r := heckeExponents (S:=S) (K:=K) I
    let test := traceTests bad τ data
    let term := geometricTerm (eulerTest n r bad test) (euler_scalar n even r bad test)
    let kern := packetSeries (wwGroupTest bad τ data r n even)
    let ν := μ.restrict s
    idealIndex r = I ∧
    (∀ z : U × U, HasSum (term z)
       (kern (traceAxis bad τ data z.1) (traceAxis bad τ data z.2))) ∧
    let Z := spectralDen bad n
    let g := spectralGamma (fun j => (n j + 1) / 2)
    let e := spectralExp F
    let WW := fun z : U × U => conj (ψ z.1) * ψ z.2 * (∑' γ, term z γ)
    let TT := spectralAxisTT kern
    let TW := spectralAxisTW bad kern τ data ψ
    let WT := fun z : U × mellinClass F =>
      conj (ψ z.1) * kern (traceAxis bad τ data z.1) (mellinPoint (F:=F) z.2)
    let B := fun i => mass Z (ρ i) * A i
    let M := ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (α i) I * (L i : ℂ)
    Integrable WW (ν.prod ν) ∧ Integrable TT (dm.prod dm) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (α i) I ∧
    (∫ z, TT z ∂dm.prod dm) / (↑(Z*g^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (α i) I * (L i : ℂ)^2 ∧
    Integrable TW (dm.prod ν) ∧ Integrable WT (ν.prod dm) ∧
    (∫ z, TW z ∂dm.prod ν) / (↑(Z*g*e):ℂ) = M ∧
    (∫ z, WT z ∂ν.prod dm) / (↑(Z*g*e):ℂ) = M := by
  refine kl_ww_ideal_family (P:=P) (levels:=levels) v n hn even bad bad_eq μ s axis vol
    l ρ L dm τ hc data component (fun i => wwEulerCoeff bad (α i)) (fun i q => α i (goodPlace q))
    (fun i _ => wwEulerCoeff_one bad (α i)) (fun i _ => wwEulerCoeff_mul bad (α i))
    nonzero trace ?_ kl hMass powers regular support law low exhaust dim reps hbad ψ hpψ productψ
  intro i _ q r
  have eq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  have hq : goodPlace q ∉ bad := fun h => q.property.2.2.1 (eq ▸ (bad_eq _).mp h)
  have H := wwEulerCoeff_pow bad (α i) (goodPlace q) r
  rw [eq] at H
  exact H.trans (if_neg hq)

end QuadraticTwists.Hilbert.Hecke
