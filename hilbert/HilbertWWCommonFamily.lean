import HilbertKLSeries
import HilbertPacketDiagonalOrders
import HilbertSpectralJoint

/-! §§24–25 (v1 lines 5495–5540). On both translated axes, the
rational Euler-test series converges to the quotient packet kernel.
Integrate the weighted sum itself using the same zero-power family
for every Hecke ideal. Torus moments use the same family. -/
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
set_option maxHeartbeats 3000000 in
omit [Countable F] in
theorem ww_axes_four_orders
    (bad : Finset (FinitePlace F)) (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F)) [SFinite dm]
    (ν : Measure U) [SFinite ν] (ψ : U → ℂ)
    (l : Finset ι) (ρ : ι → ℂ) (A lam L : ι → ℝ)
    (φ : ι → TraceQuotient F → ℂ) (kern : TraceQuotient F → TraceQuotient F → ℂ)
    (hk : ∀ x y, kern x y = ∑ i ∈ l, (A i : ℂ) * (lam i : ℂ) * (φ i x * conj (φ i y)))
    (term : U × U → RationalPGL F → ℂ)
    (hs : ∀ z : U × U, HasSum (term z)
       (kern (traceAxis bad τ data z.1) (traceAxis bad τ data z.2)))
    (iw : ∀ i ∈ l, Integrable (fun y => conj (ψ y) * φ i (traceAxis bad τ data y)) ν)
    (hw : ∀ i ∈ l, (∫ y, conj (ψ y) * φ i (traceAxis bad τ data y) ∂ν) =
      ρ i * (spectralExp F : ℂ))
    (it : ∀ i ∈ l, Integrable (fun x => φ i (mellinPoint (F:=F) x)) dm)
    (ht : ∀ i ∈ l, (∫ x, φ i (mellinPoint (F:=F) x) ∂dm) =
      ρ i * (spectralGamma (fun j => (n j + 1) / 2) : ℂ) * L i) :
    let Z := spectralDen bad n
    let g := spectralGamma (fun j => (n j + 1) / 2)
    let e := spectralExp F
    let WW := fun z : U × U => conj (ψ z.1) * ψ z.2 * (∑' γ, term z γ)
    let TT := spectralAxisTT kern
    let TW := spectralAxisTW bad kern τ data ψ
    let WT := fun z : U × mellinClass F =>
      conj (ψ z.1) * kern (traceAxis bad τ data z.1) (mellinPoint (F:=F) z.2)
    let M := ∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i)
    Integrable WW (ν.prod ν) ∧ Integrable TT (dm.prod dm) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * lam i) ∧
    (∫ z, TT z ∂dm.prod dm) / (↑(Z*g^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i ^ 2)) ∧
    Integrable TW (dm.prod ν) ∧ Integrable WT (ν.prod dm) ∧
    (∫ z, TW z ∂dm.prod ν) / (↑(Z*g*e):ℂ) = ↑M ∧
    (∫ z, WT z ∂ν.prod dm) / (↑(Z*g*e):ℂ) = ↑M := by
  intro Z g e WW TT TW WT M
  have eq : WW = spectralAxisWW bad kern τ data ψ := by
    funext z
    exact congrArg (fun b : ℂ => conj (ψ z.1) * ψ z.2 * b) (hs z).tsum_eq
  rw [eq]
  have hl (j : V) : 0 < (n j + 1) / 2 := by
    have := hn j
    omega
  let R := fun i x => (↑(A i * lam i):ℂ) * φ i x
  let c := fun i j : ι => if i = j then (1 : ℂ) else 0
  refine packet_four_orders l l A lam φ φ R c kern ?_ ?_ ?_ dm ν (mellinPoint (F:=F))
    (traceAxis bad τ data) ψ ρ L (spectralDen_pos bad n hn).ne'
    (spectralGamma_pos _ hl).ne' (spectralExp_pos F).ne' it iw ht hw
  · intro x y
    simp only [hk,R,Complex.ofReal_mul,mul_assoc]
  · intro j hj x
    rw [sum_eq_single_of_mem j hj]
    · simp [c,R]
    · intro i _ h
      simp [c,h]
  · intro i hi y
    rw [sum_eq_single_of_mem i hi]
    · simp [c]
    · intro j _ h
      simp [c,Ne.symm h]

set_option maxHeartbeats 9000000 in
theorem kl_ww_common_family (v : V)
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
    ∀ I : Ideal (𝓞 F),
    let r := heckeExponents (S:=S) (K:=K) I
    let lam := fun i => Primes.basis r (sat i)
    let test := traceTests bad τ data
    let term := geometricTerm (eulerTest n r bad test) (euler_scalar n even r bad test)
    let kern := packetSeries (wwGroupTest bad τ data r n even)
    let ν := μ.restrict s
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
    let M := ∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i)
    Integrable WW (ν.prod ν) ∧ Integrable TT (dm.prod dm) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * lam i) ∧
    (∫ z, TT z ∂dm.prod dm) / (↑(Z*g^2):ℂ) =
      ↑(∑ i ∈ l, mass Z (ρ i) * A i * (lam i * L i ^ 2)) ∧
    Integrable TW (dm.prod ν) ∧ Integrable WT (ν.prod dm) ∧
    (∫ z, TW z ∂dm.prod ν) / (↑(Z*g*e):ℂ) = ↑M ∧
    (∫ z, WT z ∂ν.prod dm) / (↑(Z*g*e):ℂ) = ↑M := by
  intro vec evalAt φ A hW it ht
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have iw (i : ι) (_ : i ∈ l) :=
    twisted_axis_integrable v bad τ data hc hbad ψ hpψ productψ μ s axis vol (φ i)
      (evaluation_cont (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps (vec i))
  intro I r lam test term kern ν
  have hs (z : U × U) : HasSum (term z)
      (kern (traceAxis bad τ data z.1) (traceAxis bad τ data z.2)) := by
    apply (axis_hasSum_iff bad τ data S K I n even z _).mp
    exact kl_series_hasSum (P:=P) (A:=levels) I hn even kl hMass bad_eq powers regular
      support law low exhaust dim reps (translatedAxis bad τ data z.1) (translatedAxis bad τ data z.2)
  refine ⟨hs,ww_axes_four_orders bad n hn τ data dm ν ψ l ρ A lam L φ kern ?_ term hs iw hW it ht⟩
  exact kl_series (P:=P) (A:=levels) I hn even kl hMass bad_eq powers regular support law low
    exhaust dim reps

end QuadraticTwists.Hilbert.Hecke
