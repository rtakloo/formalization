import HilbertKernelExpansion

/-! §24. Replace the spectral expansion premise of coefficient_ww by
operator and compact-window hypotheses on the ambient quotient Y.
Its measure νY is distinct from the self-dual additive measure μ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate InnerProductSpace Classical nonZeroDivisors ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (F × F)
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv

set_option maxHeartbeats 9000000 in
theorem window_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K ε : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hiK : (Ideal.absNorm I:ℝ) ≤ K)
    (coprime : ∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (νY : Measure Y) [IsFiniteMeasureOnCompacts νY] [νY.IsOpenPosMeasure] [SFinite νY]
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 νY)
    (R : Lp ℂ 2 νY →ₗ[ℂ] Lp ℂ 2 νY)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (point : U → Y) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (rep : ∀ v, ∀ᵐ y ∂νY, emb v y = evalAt y v)
    (conv : ∀ (b : Set Y) (hb : IsCompact b), ∀ᵐ x ∂νY,
      R (indicatorConstLp 2 hb.measurableSet (hb.measure_lt_top (μ := νY)).ne (1 : ℂ)) x =
        ∫ y in b, kernel (x,y) ∂νY)
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (levels : TraceLevels bad τ data component l)
    {Z₀ : Type} [MeasurableSpace Z₀] (ξ : Measure Z₀) [SFinite ξ]
    (T : TraceCoefficients bad τ data component l lam op levels ξ)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let vec := (tensorFromPlaces bad τ data component l lam op levels ξ T).line
    let t := traceTests bad τ data
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    let r := heckeExponents (S:=S) (K:=K) I
    let test := eulerTest n r bad t
    let scalar := euler_scalar n even r bad t
    let D := Real.sqrt (absDiscWW F) * zetaWW bad
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let u := openOrbital ψ test (↑(Z*E*E):ℂ)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let m := (Ideal.absNorm I:ℝ)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (W i) ν) →
    (∀ᵐ z ∂ν.prod ν, kernel (point z.1,point z.2) = ∑' g, geometricTerm test scalar z g) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - (∏ w ∈ bad, familyIntegral bad τ data w) * (if I = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  exact coefficient_ww hf hj v n hn even weight he hu bad bad_eq I hl hiK coprime μ s
    axis vol l lam ρ op basis (νY.prod νY) point evalAt kernel cont evalCont
    (Filter.Eventually.of_forall
      (kernel_expansion emb basis R op action kill evalAt rep evalCont kernel cont conv))
    τ hc data component levels ξ T hD hbad hm ψ hpψ productψ

end QuadraticTwists.Hilbert.Hecke
