import HilbertFamilyWW
import HilbertFixedTensor

/-! §§24–25. The exceptional-component tensor factorization supplies
the three global line identities in family_ww. The trivialization by
the fixed inverse-different translation is part of the chosen tensor
identification. The basis of the finite invariant space need not be
the family of distinguished lines. -/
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

section Components
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (bad : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)

abbrev TraceTensor (l : Finset ι) (lam : ι → ℝ) (op : X →ₗ[ℂ] X) :=
  FixedTensor (fun w : ↥bad => (data w.val w.property).D)
    (fun w => (data w.val w.property).h) (fun w => (data w.val w.property).B)
    (fun i w => component w.val w.property i) l lam op

omit [IsTotallyReal F] [Countable F] in
theorem trace_tensor_product (i : ι) :
    (∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1) =
      ∏ w : ↥bad, (data w.val w.property).B.A (component w.val w.property i) := by
  rw [prod_subtype bad (p:=fun w => w ∈ bad) (fun _ => Iff.rfl)]
  exact prod_congr rfl (fun w _ => dif_pos w.property)

end Components

set_option maxHeartbeats 9000000 in
theorem tensor_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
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
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace (Y × Y)]
    (ω : Measure (Y × Y)) [ω.IsOpenPosMeasure]
    (point : U → Y) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (expansion : ∀ᵐ z ∂ω, kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (T : TraceTensor bad τ data component l lam op)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let vec := T.line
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
  intro vec t A r test scalar D Z E u phase ev W L d C m ν M coeff integ geom
  have hunit := fun (w : ↥bad) => (data w.val w.property).H.unit
  refine family_ww hf hj v n hn even weight he hu bad bad_eq I hl hiK coprime μ s
    axis vol l lam ρ vec op basis ω point evalAt kernel cont evalCont expansion τ hc
    data component hD hbad hm ψ hpψ productψ coeff integ (T.orthonormal hunit)
    T.range_on_lines ?_ geom
  intro i hi y
  dsimp only
  rw [trace_tensor_product bad τ data component i]
  exact T.adjoint hunit i hi y

end QuadraticTwists.Hilbert.Hecke
