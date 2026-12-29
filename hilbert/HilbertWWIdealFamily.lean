import HilbertWWCommonFamily
import HilbertHeckeIdentification

/-! §24 (kernel and divisions). For a genuine good ideal, replace every
spectral multiplier by its complex ideal coefficient without assuming
that coefficient real. All four periods use the same Hecke ideal. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical ENNReal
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
omit [IsTotallyReal F] [Countable F] in
theorem ideal_weighted_moment {S : Set (Ideal (𝓞 F))} {K : ℝ}
    (l : Finset ι) (sat : ι → Places S K → ℝ)
    (a : ι → Ideal (𝓞 F) → ℂ) (α : ι → Places S K → ℂ)
    (one : ∀ i ∈ l, a i 1 = 1)
    (mult : ∀ i ∈ l, ∀ I J, IsCoprime I J → a i (I*J) = a i I * a i J)
    (nonzero : ∀ i ∈ l, ∀ q, α i q ≠ 0)
    (trace : ∀ i ∈ l, ∀ q, α i q + (α i q)⁻¹ = (sat i q : ℂ))
    (localFactor : ∀ i ∈ l, ∀ q : Places S K, ∀ r : ℕ,
      a i (q.val ^ r) = ∑ j ∈ range (r+1), α i q ^ (2*(j:ℤ)-(r:ℤ)))
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I : ℝ)) (hu : (Ideal.absNorm I : ℝ) ≤ K)
    (cop : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I)
    (B C : ι → ℝ) :
    (↑(∑ i ∈ l, B i * (Primes.basis (heckeExponents I) (sat i) * C i)) : ℂ) =
      ∑ i ∈ l, (B i : ℂ) * a i I * (C i : ℂ) := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,hecke_basis_ideal (a i) (one i hi)
    (mult i hi) (sat i) (α i) (nonzero i hi) (trace i hi) (localFactor i hi) I hl hu cop,
    mul_assoc]

set_option maxHeartbeats 9000000 in
theorem kl_ww_ideal_family (v : V)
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
    (a : ι → Ideal (𝓞 F) → ℂ) (α : ι → Places S K → ℂ)
    (one : ∀ i ∈ l, a i 1 = 1)
    (mult : ∀ i ∈ l, ∀ I J, IsCoprime I J → a i (I*J) = a i I * a i J)
    (nonzero : ∀ i ∈ l, ∀ q, α i q ≠ 0)
    (trace : ∀ i ∈ l, ∀ q, α i q + (α i q)⁻¹ = (sat i q : ℂ))
    (localFactor : ∀ i ∈ l, ∀ q : Places S K, ∀ r : ℕ,
      a i (q.val ^ r) = ∑ j ∈ range (r+1), α i q ^ (2*(j:ℤ)-(r:ℤ)))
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
    let M := ∑ i ∈ l, (B i : ℂ) * a i I * (L i : ℂ)
    Integrable WW (ν.prod ν) ∧ Integrable TT (dm.prod dm) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * a i I ∧
    (∫ z, TT z ∂dm.prod dm) / (↑(Z*g^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * a i I * (L i : ℂ)^2 ∧
    Integrable TW (dm.prod ν) ∧ Integrable WT (ν.prod dm) ∧
    (∫ z, TW z ∂dm.prod ν) / (↑(Z*g*e):ℂ) = M ∧
    (∫ z, WT z ∂ν.prod dm) / (↑(Z*g*e):ℂ) = M := by
  intro vec evalAt φ A hW it ht
  intro I hl hu cop r test term kern ν
  have hcI (w : FinitePlace F) (hw : w.maximalIdeal.asIdeal ∈ S) :=
    cop w ((bad_eq w).mpr hw)
  have h := kl_ww_common_family (P:=P) (levels:=levels) v n hn even bad bad_eq μ s axis vol
    l ρ L dm τ hc data component kl hMass powers regular support law low exhaust dim reps hbad
    ψ hpψ productψ hW it ht I
  obtain ⟨hs,iw,it',ww,tt,im,ir,tw,wt⟩ := h
  refine ⟨full_index hl hu hcI,hs,?_⟩
  intro Z g e WW TT TW WT B M
  have conv := ideal_weighted_moment l sat a α one mult nonzero trace localFactor I hl hu hcI B
  refine ⟨iw,it',ww.trans ?_,tt.trans ?_,im,ir,tw.trans (conv L),wt.trans (conv L)⟩
  · simpa only [mul_one,Complex.ofReal_one] using conv (fun _ => 1)
  · refine (conv (fun i => L i ^ 2)).trans ?_
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_pow]

end QuadraticTwists.Hilbert.Hecke
