import HilbertDiagonalWW
import HilbertGeometricAbsolute
import HilbertGlobalCharacter
import HilbertDomainSquare

/-! §§24–25. Absolute convergence and the global diagonal for the
explicit product test. The identification of the automorphic kernel
with the rational kernel and the spectral data remain inputs. -/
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
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv

set_option maxHeartbeats 9000000 in
theorem absolute_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K ε B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hiK : (Ideal.absNorm I:ℝ) ≤ K)
    (coprime : ∀ w : FinitePlace F, w ∈ bad → ¬ w.maximalIdeal.asIdeal ∣ I)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (vec : ι → X) (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace (Y × Y)]
    (ω : Measure (Y × Y)) [ω.IsOpenPosMeasure]
    (point : U → Y) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (expansion : ∀ᵐ z ∂ω, kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)))
    (t : LocalTests F) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w) ∧ ∀ z, ‖τ w z‖ = 1)
    (hτ0 : ∀ w ∉ bad, ∀ z ∈ w.maximalIdeal.adicCompletionIntegers F, τ w z = 1)
    (conduct : ∀ w ∉ bad, ∃ y, ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ∧ τ w y ≠ 1)
    (b : FinitePlace F → ℂ) (hb : exceptionalIdentity bad t τ b) (hB : (∏ w ∈ bad, b w) = B)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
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
    (∀ i ∈ l, ∀ j ∈ l, inner (𝕜 := ℂ) (vec i) (vec j) = if i = j then 1 else 0) →
    (∀ y, op y ∈ Submodule.span ℂ (vec '' (l : Set ι))) →
    (∀ i ∈ l, ∀ y, inner (𝕜 := ℂ) (vec i) (op y) =
      (↑(A i * lam i):ℂ) * inner (𝕜 := ℂ) (vec i) y) →
    (∀ᵐ z ∂ν.prod ν, kernel (point z.1,point z.2) = ∑' g, geometricTerm test scalar z g) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if I = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro r test scalar D Z E u phase ev W L d C m ν M hρ hW hvec hop hinner
  intro hkernel
  letI := adelic_sigma F
  letI := adelic_local F
  haveI : IsFiniteMeasure (μ.restrict s) := by
    constructor
    apply lt_top_iff_ne_top.mpr
    intro e
    rw [measureReal_def,e,ENNReal.toReal_top] at vol
    exact zero_ne_one vol
  have hdom := domain_square axis
  obtain ⟨hnψ,unitψ⟩ := product_character v bad ψ τ (by simpa using hpψ 0)
    (fun w => (hτ w).2) hτ0 productψ
  have hg := geometric_absolute v n hn r bad (fun w => (bad_eq w).mp)
    μ s hdom axis t τ hτ hτ0 hbad hm ψ unitψ productψ scalar
  exact diagonal_ww (B:=B) hf hj v n hn even weight he hu bad bad_eq I hl hiK coprime μ s hdom
    axis vol l A lam ρ vec op basis ω point evalAt kernel cont evalCont expansion
    t τ hτ hτ0 conduct b hb hB hD hbad hm ψ ha hpψ hnψ unitψ productψ
    hρ hW hvec hop hinner (domain_translations axis) (hg.and hkernel)

end QuadraticTwists.Hilbert.Hecke
