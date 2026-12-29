import HilbertRawProductWW
import HilbertEulerScalar
import HilbertEulerSupport

/-! §§24–25. The adelic product test is explicit. Fixed finite conjugation
is absorbed in t. The raw product, Bruhat reindexing, scalar invariance,
positivity, omitted factors and contraction are all deductions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "G" => (F × F)
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv

set_option maxHeartbeats 9000000 in
theorem euler_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K ε B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hiK : (Ideal.absNorm I:ℝ) ≤ K)
    (coprime : ∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I)
    (μ : Measure U) [SFinite μ] [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (axis : IsAddFundamentalDomain F s μ) [IsFiniteMeasure (μ.restrict s)]
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (vec : ι → X) (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace (Y × Y)]
    (ω : Measure (Y × Y)) [ω.IsOpenPosMeasure]
    (point : U → Y) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (expansion : ∀ᵐ z ∂ω, kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)))
    (Q : Places S K → Type)
    [∀ q, AddGroup (Q q)] [∀ q, MeasurableSpace (Q q)] [∀ q, MeasurableAdd (Q q)]
    (η : ∀ q, Measure (Q q)) [∀ q, (η q).IsAddLeftInvariant]
    (χ : ∀ q, Q q → ℂ) (c : Places S K → ℂ)
    (hχ : ∀ q x y, χ q (x+y) = χ q x * χ q y)
    (h0 : ∀ q, heckeExponents I q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q : Places S K, ∀ a, 0 < a → heckeExponents I q = 2*a → ∃ x, χ q x ≠ 1)
    (t : LocalTests F) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w) ∧ ∀ z, ‖τ w z‖ = 1)
    (hτ0 : ∀ w ∉ bad, ∀ z ∈ w.maximalIdeal.adicCompletionIntegers F, τ w z = 1)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (unitψ : ∀ z, ‖ψ z‖ = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let r := heckeExponents (S:=S) (K:=K) I
    let test := eulerTest n r bad t
    let scalar := euler_scalar n even r bad t
    let D := Real.sqrt (absDiscWW F) * zetaWW bad
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let f := upperOrbital test (↑(Z*E*E):ℂ)
    let u := openOrbital ψ test (↑(Z*E*E):ℂ)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let a := fun i => upperSeries ψ (f i) i
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let m := (Ideal.absNorm I:ℝ)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x (reflectPlane z)‖ ∂μ.prod μ
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (W i) ν) →
    (∀ i ∈ l, ∀ j ∈ l, inner (𝕜 := ℂ) (vec i) (vec j) = if i = j then 1 else 0) →
    (∀ y, op y ∈ Submodule.span ℂ (vec '' (l : Set ι))) →
    (∀ i ∈ l, ∀ y, inner (𝕜 := ℂ) (vec i) (op y) =
      (↑(A i * lam i):ℂ) * inner (𝕜 := ℂ) (vec i) y) →
    (∀ i, Integrable (fun x => ψ (-x) * f i x) μ) →
    (∀ i, AEStronglyMeasurable (a i) (ν.prod ν)) →
    (∀ i, (∫ z, ‖f i z‖ ∂μ) ≠ 0 →
      (∀ j, 0 < coords i j) ∧ (i:F)⁻¹ ∈ (1:J)/(H:J) ∧
      ∃ g : V → ℝ → ℂ, (∀ j, AEStronglyMeasurable (g j) volume) ∧
        (∀ j (x : ℝ), ‖g j x‖ ≤ ((coords i j)⁻¹)^(((n j:ℝ)+1)/2) /
          ‖((1+(coords i j)⁻¹:ℝ):ℂ) + x*Complex.I‖^(n j+1)) ∧
        (∫ z, ‖f i z‖ ∂μ) ≤ Cu * massIntegral volume
          (fun y : V → ℝ => ∏ j, g j (y j))) →
    (∫ z, ψ (-z) * f 1 z ∂μ) =
      (↑(D*B):ℂ) * (∏ j, realUpper (n j)) * (∏ q, localTerm q) / (↑(Z*E*E):ℂ) →
    (∀ h : U, ∃ τ : U → U, MeasurePreserving τ ν ν ∧
      ∀ᵐ x ∂ν, ∃ b : F, τ x = x + h + algebraMap F U b) →
    (∀ᵐ z ∂ν.prod ν, Summable (geometricTerm test scalar z) ∧
      kernel (point z.1,point z.2) = ∑' g, geometricTerm test scalar z g) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if I = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro r test scalar D Z E f u phase ev a W L d C localTerm m ν M
  refine raw_product_ww (B:=B) hf hj v n hn weight he hu bad bad_eq I hl hiK coprime μ s hdom
    axis vol l A lam ρ vec op basis ω point evalAt kernel cont evalCont expansion Q η χ c hχ h0
    hcond test scalar t (phasePair τ) ?_ ?_ hbad hm ψ ha hpψ hnψ H hH hCu unitψ
    (fun x => Filter.Eventually.of_forall (euler_open n r bad t ψ τ hτ0 productψ x))
  · intro w
    exact ⟨(hτ w).1.comp (continuous_fst.add continuous_snd),fun z => (hτ w).2 _⟩
  · intro w hw z hz
    exact hτ0 w hw _ (add_mem hz.1 hz.2)

end QuadraticTwists.Hilbert.Hecke
