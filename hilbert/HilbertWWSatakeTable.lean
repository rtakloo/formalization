import HilbertWWIdealCoefficient
import HilbertAdjointSphericalVector

/-! §24, lines 5487–5540. For unitary reciprocal parameters the
trace is twice the real part. Identify the unramified Kirillov
values with the same Euler coefficients used in all four periods.
The table and the first shell normalization are explicit inputs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical ENNReal

theorem ww_unitary_trace (α : ℂˣ) (ha : ‖(α : ℂ)‖ = 1) :
    (α : ℂ) + (α : ℂ)⁻¹ = ((2 * (α : ℂ).re : ℝ) : ℂ) := by
  have h : (α : ℂ)⁻¹ = conj (α : ℂ) := by
    apply mul_left_cancel₀ α.ne_zero
    rw [mul_inv_cancel₀ α.ne_zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    simp
  rw [h,Complex.add_conj]

section
variable {F : Type} [Field F] [NumberField F]
  (bad : Finset (FinitePlace F)) (α : FinitePlace F → ℂˣ)
  (w : FinitePlace F) (hw : w ∉ bad)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

include hw in
theorem ww_table_prime_power {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} (T : NewvectorTable X h 0) (hq : T.q = q)
    (hb : T.b = ((α w : ℂ) + (α w : ℂ)⁻¹) * (Real.sqrt q : ℂ)⁻¹)
    (n : ℕ) (u : T.ι) :
    T.kir (T.W 0) (n : ℤ) u =
      (shellWeight w n : ℂ) * wwEulerCoeff bad (fun v => (α v : ℂ)) (w.maximalIdeal.asIdeal ^ n) := by
  have hp : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  rw [T.values,Nat.cast_zero,sub_zero,
    mixed_unram_value T rfl (by rw [hq]; exact hp) (α w) (α w : ℂ)⁻¹
      (mul_inv_cancel₀ (α w).ne_zero) (by rw [hq]; exact hb),hq,
    ← adjoint_spherical_value w (α w) n,wwEulerCoeff_pow,wwEulerFactor,if_neg hw]
  rfl

include hw in
theorem ww_real_prime_power (ha : ‖(α w : ℂ)‖ = 1) (n : ℕ) :
    wwEulerCoeff bad (fun v => (α v : ℂ)) (w.maximalIdeal.asIdeal ^ n) =
      (Typical.U n (2 * (α w : ℂ).re) : ℂ) := by
  rw [wwEulerCoeff_pow,wwEulerFactor,if_neg hw]
  exact (satake_laurent _ (α w).ne_zero n).symm.trans
    (satake_polynomial _ _ (mul_inv_cancel₀ (α w).ne_zero) _ (ww_unitary_trace _ ha) n)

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
theorem kl_ww_unitary_family (v : V)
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
    (α : ι → FinitePlace F → ℂˣ)
    (unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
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
    let M := ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (fun w => (α i w : ℂ)) I * (L i : ℂ)
    Integrable WW (ν.prod ν) ∧ Integrable TT (dm.prod dm) ∧
    (∫ z, WW z ∂ν.prod ν) / (↑(Z*e^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (fun w => (α i w : ℂ)) I ∧
    (∫ z, TT z ∂dm.prod dm) / (↑(Z*g^2):ℂ) =
      ∑ i ∈ l, (B i : ℂ) * wwEulerCoeff bad (fun w => (α i w : ℂ)) I * (L i : ℂ)^2 ∧
    Integrable TW (dm.prod ν) ∧ Integrable WT (ν.prod dm) ∧
    (∫ z, TW z ∂dm.prod ν) / (↑(Z*g*e):ℂ) = M ∧
    (∫ z, WT z ∂ν.prod dm) / (↑(Z*g*e):ℂ) = M := by
  refine kl_ww_euler_family (P:=P) (levels:=levels) v n hn even bad bad_eq μ s axis vol
    l ρ L dm τ hc data component (fun i w => (α i w : ℂ)) (fun i _ q => (α i (goodPlace q)).ne_zero)
    ?_ kl hMass powers regular support law low exhaust dim reps hbad ψ hpψ productψ
  intro i hi q
  have eq : (goodPlace q).maximalIdeal.asIdeal = q.val :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
  have hq : goodPlace q ∉ bad := fun h => q.property.2.2.1 (eq ▸ (bad_eq _).mp h)
  exact ww_unitary_trace _ (unitary i hi _ hq)

end QuadraticTwists.Hilbert.Hecke
