import HilbertUpperWW
import HilbertSignedDiagonal

/-! §§24–25. The WW theorem with the signed diagonal proved from
the local exceptional formula and the conductor and different data. -/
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
theorem diagonal_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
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
    (t : LocalTests F) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hτ : ∀ w, Continuous (τ w) ∧ ∀ z, ‖τ w z‖ = 1)
    (hτ0 : ∀ w ∉ bad, ∀ z ∈ w.maximalIdeal.adicCompletionIntegers F, τ w z = 1)
    (conduct : ∀ w ∉ bad, ∃ y, ‖y‖ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ∧ τ w y ≠ 1)
    (b : FinitePlace F → ℂ) (hb : exceptionalIdentity bad t τ b) (hB : (∏ w ∈ bad, b w) = B)
    (hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (NumberField.discr F).natAbs)
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (unitψ : ∀ z, ‖ψ z‖ = 1)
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
    (∀ h : U, ∃ τ : U → U, MeasurePreserving τ ν ν ∧
      ∀ᵐ x ∂ν, ∃ b : F, τ x = x + h + algebraMap F U b) →
    (∀ᵐ z ∂ν.prod ν, Summable (geometricTerm test scalar z) ∧
      kernel (point z.1,point z.2) = ∑' g, geometricTerm test scalar z g) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if I = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro r test scalar D Z E u phase ev W L d C m ν M hρ hW hvec hop hinner
  have hψ : ψ 0 = 1 := by simpa using hpψ 0
  have hE : ∀ w ∈ bad, w.maximalIdeal.asIdeal ∈ S := fun w => (bad_eq w).mp
  have hw (q : Places S K) : goodPlace q ∉ bad := fun h =>
    Finset.disjoint_left.mp (good_disjoint bad hE K) h (mem_image.mpr ⟨q,mem_univ _,rfl⟩)
  let y := fun q : Places S K => (conduct _ (hw q)).choose
  have hy (q : Places S K) : ψ (singlePlace (goodPlace q) (y q)) ≠ 1 := by
    rw [single_character bad ψ τ hψ hτ0 productψ _ (hw q)]
    exact (conduct _ (hw q)).choose_spec.2
  let Q := fun q : Places S K => ↥(axisIntegers (goodPlace q))
  let η := fun q : Places S K => axisProb (goodPlace q)
  let χ := fun q : Places S K => axisChar (goodPlace q) ψ (y q) (r q)
  letI : ∀ q : Places S K, (η q).IsAddLeftInvariant := fun q => axis_inv _
  have h0 (q : Places S K) (hq : heckeExponents I q = 0) :
      (1:ℂ) = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1 :=
    ⟨rfl,axis_prob _,fun x => by simp [χ,axisChar,r,hq]⟩
  have hcond (q : Places S K) (a : ℕ) (ha' : 0 < a) (he' : r q = 2*a) :
      ∃ x, χ q x ≠ 1 := axis_char_nontrivial _ _ _ (hy q) _ (by omega)
  refine upper_ww (B:=B) hf hj v n hn even weight he hu bad bad_eq I hl hiK coprime μ s hdom
    axis vol l A lam ρ vec op basis ω point evalAt kernel cont evalCont expansion Q η χ
    (fun _ => 1) (fun q => axis_char_add _ ψ ha (y q) (r q)) h0 hcond
    t τ hτ hτ0 hbad hm ψ ha hpψ hnψ unitψ productψ hρ hW hvec hop hinner ?_
  have ht (q : Places S K) :
      (1:ℂ) * (if Even (r q) then ∫ x, χ q x ∂η q else 0) = if r q = 0 then 1 else 0 := by
    rw [one_mul]
    exact axis_local _ _ ha _ (hy q) (r q)
  rw [prod_congr (s₁:=univ) rfl (fun q _ => ht q)]
  exact signed_diagonal μ n r bad hE hbad hD hm t _ ψ τ ha hψ (fun w => (hτ w).1)
    hτ0 productψ conduct B b hb hB

end QuadraticTwists.Hilbert.Hecke
