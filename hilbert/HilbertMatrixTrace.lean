import HilbertAdelicTrace
import HilbertMatrixPacket
import HilbertUpperCharacter
import HilbertBasisAction

/-! WW with matrix support, an upper series and a finite spectral operator.
The kernel expansion is required on the tested domain. -/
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

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas

set_option maxHeartbeats 5000000 in
theorem matrix_ww_trace (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {K ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [μ.IsAddLeftInvariant]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (vec : ι → X) (op : X →ₗ[ℂ] X) (basis : OrthonormalBasis β ℂ X)
    (ev : U → X →ₗ[ℂ] ℂ)
    (k : U × U → ℂ) (Q : Places S K → Type)
    [∀ q, AddGroup (Q q)] [∀ q, MeasurableSpace (Q q)] [∀ q, MeasurableAdd (Q q)]
    (η : ∀ q, Measure (Q q)) [∀ q, (η q).IsAddLeftInvariant]
    (χ : ∀ q, Q q → ℂ) (c : Places S K → ℂ)
    (hχ : ∀ q x y, χ q (x+y) = χ q x * χ q y)
    (h0 : ∀ q, r q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q a, 0 < a → r q = 2*a → ∃ x, χ q x ≠ 1)
    (u : Fˣ → U × U → ℂ)
    (bad : Finset (FinitePlace F)) (t : ∀ w : FinitePlace F, FixedTest w)
    (scale : FinitePlace F → ℝ≥0∞) (hu' : ∀ w ∉ bad, scale w = 1)
    (hc : ∀ w, scale w ≤ 1) (hp : ∀ w, scale w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, scale w)
    (pres : ∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ matrixData μ n r bad t x (u x))
    (ψ : U → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1) (hnψ : ∃ y, ψ y ≠ 1)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (f : Fˣ → U → ℂ) :
    let a := fun i => upperSeries ψ (f i) i
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t
    let d := fun w => coverCost w (t w).indices (t w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let m := (Ideal.absNorm (idealIndex r):ℝ)
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x z‖ ∂μ.prod μ
    Z ≠ 0 →
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (W i) ν) →
    (∀ᵐ z ∂ν.prod ν, k z = ∑ j, ev z.1 (op (basis j)) * conj (ev z.2 (basis j))) →
    (∀ i ∈ l, ∀ j ∈ l, inner (𝕜 := ℂ) (vec i) (vec j) = if i = j then 1 else 0) →
    (∀ y, op y ∈ Submodule.span ℂ (vec '' (l : Set ι))) →
    (∀ i ∈ l, ∀ y, inner (𝕜 := ℂ) (vec i) (op y) =
      (↑(A i * lam i):ℂ) * inner (𝕜 := ℂ) (vec i) y) →
    (∀ i, Integrable (a i) (ν.prod ν)) →
    (∀ i, (∫ z, ‖a i z‖ ∂ν.prod ν) ≠ 0 →
      (∀ j, 0 < coords i j) ∧ (i:F)⁻¹ ∈ (1:J)/(H:J) ∧
      ∃ g : V → ℝ → ℂ, (∀ j, AEStronglyMeasurable (g j) volume) ∧
        (∀ j (x : ℝ), ‖g j x‖ ≤ ((coords i j)⁻¹)^(((n j:ℝ)+1)/2) /
          ‖((1+(coords i j)⁻¹:ℝ):ℂ) + x*Complex.I‖^(n j+1)) ∧
        (∫ z, ‖a i z‖ ∂ν.prod ν) ≤ Cu * massIntegral volume
          (fun y : V → ℝ => ∏ j, g j (y j))) →
    (∫ z, a 1 z ∂ν.prod ν) =
      (↑(D*B):ℂ) * (∏ j, realUpper (n j)) * (∏ q, localTerm q) / (↑(Z*E*E):ℂ) →
    (∀ h : U, ∃ τ : U → U, MeasurePreserving τ ν ν ∧
      ∀ᵐ x ∂ν, ∃ b : F, τ x = x + h + algebraMap F U b) →
    (∀ᵐ z ∂ν.prod ν, k z / (↑(Z*E*E):ℂ) =
      (∑' i, a i z) + ∑' p : Fˣ × G, u p.1 (p.2 +ᵥ z)) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro a W L d C localTerm m Z E ν M hz hw hi expansion orth ran eig hai hbound hone rep split
  refine adelic_ww_trace hf hj v n hn L weight hk (cover_positive bad t) he hu r hm1
    μ s hdom l A lam ρ W k Q η χ c hχ h0 hcond u bad d scale hu' hc hp hm
    (fun x hx => ⟨(pres x hx).1,matrix_packet scale hx (pres x hx).2⟩)
    univ (fun j x => ev x (basis j)) (fun j x => ev x (op (basis j)))
    (fun i j => basis.repr (vec i) j) H hH hCu a hz hw hi expansion
    (fun j _ => basis_action l vec op A lam orth ran eig basis ev j)
    (fun i _ => basis_line (vec i) basis ev) hai hbound hone
    (fun i h => upper_character ψ (f i) ha hpψ hnψ rep i h) split

end QuadraticTwists.Hilbert.Hecke
