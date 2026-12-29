import HilbertWWLocalTrace
import HilbertAdeleWW
import HilbertAdelicPacket

/-! §§24–25. The WW estimate over the number field's adelic ring.
The finite absolute values, integer rings, measures and projections are
now fixed. The inputs concern the tests, kernel and fundamental domain. -/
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

local instance addA : MeasurableAdd U :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
local instance addAA : MeasurableAdd (U × U) :=
  ⟨fun x => ((measurable_const_add x.1).comp measurable_fst).prodMk
    ((measurable_const_add x.2).comp measurable_snd),
   fun x => ((measurable_add_const x.1).comp measurable_fst).prodMk
    ((measurable_add_const x.2).comp measurable_snd)⟩
local instance rationalInv (μ : Measure U) [SFinite μ] [μ.IsAddLeftInvariant] :
    VAddInvariantMeasure G (U × U) (μ.prod μ) :=
  ⟨fun g s _ => measure_preimage_add (μ.prod μ)
    (algebraMap F U g.1,algebraMap F U g.2) s⟩
local instance rationalConst : MeasurableConstVAdd G (U × U) :=
  ⟨fun g => measurable_const_add (algebraMap F U g.1,algebraMap F U g.2)⟩
local instance rationalMeas : MeasurableVAdd G (U × U) :=
  ⟨fun _ => measurable_of_countable _⟩

set_option maxHeartbeats 2500000 in
theorem adelic_ww_trace (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (L : Ideal (𝓞 F)) {K ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (hb : 0 < (Ideal.absNorm L : ℝ)) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [μ.IsAddLeftInvariant]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) (W : ι → U → ℂ)
    (k : U × U → ℂ) (Q : Places S K → Type)
    [∀ q, AddGroup (Q q)] [∀ q, MeasurableSpace (Q q)] [∀ q, MeasurableAdd (Q q)]
    (η : ∀ q, Measure (Q q)) [∀ q, (η q).IsAddLeftInvariant]
    (χ : ∀ q, Q q → ℂ) (c : Places S K → ℂ)
    (hχ : ∀ q x y, χ q (x+y) = χ q x * χ q y)
    (h0 : ∀ q, r q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q a, 0 < a → r q = 2*a → ∃ x, χ q x ≠ 1)
    (u : Fˣ → U × U → ℂ)
    (bad : Finset (FinitePlace F)) (d : FinitePlace F → ℝ)
    (scale : FinitePlace F → ℝ≥0∞) (hu' : ∀ w ∉ bad, scale w = 1)
    (hc : ∀ w, scale w ≤ 1) (hp : ∀ w, scale w ≠ 0)
    (hm : μ (stdBox F) = ∏ w ∈ bad, scale w)
    (pres : ∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ adelicData μ n r L scale bad d x (u x))
    {β : Type} (basis : Finset β) (P R : β → U → ℂ) (coef : ι → β → ℂ)
    (H : Ideal (𝓞 F)) (hH : 0 < (Ideal.absNorm H:ℝ)) {Cu : ℝ} (hCu : 0 ≤ Cu)
    (a : Fˣ → U × U → ℂ) :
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
    (∀ᵐ z ∂ν.prod ν, k z = ∑ j ∈ basis, R j z.1 * conj (P j z.2)) →
    (∀ j ∈ basis, ∀ x, R j x = ∑ i ∈ l, (↑(A i * lam i):ℂ) * W i x * conj (coef i j)) →
    (∀ i ∈ l, ∀ y, W i y = ∑ j ∈ basis, coef i j * P j y) →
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
    (∀ i, i ≠ 1 → ∃ (τ : U × U → U × U) (c : ℂ),
      MeasurePreserving τ (ν.prod ν) (ν.prod ν) ∧ c ≠ 1 ∧
      ∀ᵐ z ∂ν.prod ν, a i (τ z) = c * a i z) →
    (∀ᵐ z ∂ν.prod ν, k z / (↑(Z*E*E):ℂ) =
      (∑' i, a i z) + ∑' p : Fˣ × G, u p.1 (p.2 +ᵥ z)) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) (C*divisorCost F (ε/2)) (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  letI : ∀ w : FinitePlace F, MeasureSpace (pairAt w) := planeSpace scale
  letI : ∀ w : FinitePlace F, SigmaFinite (volume : Measure (pairAt w)) :=
    fun w => scaled_sigma scale (fun j => ((hc j).trans_lt ENNReal.one_lt_top).ne) w
  refine local_ww_trace («G» := G) hf hj v n hn L weight hk hb he hu r hm1 μ s hdom
    l A lam ρ W k Q η χ c hχ h0 hcond u pairAt bad d ?_ basis P R coef H hH hCu a
  intro x hx
  exact ⟨(pres x hx).1,adelic_packet hu' hc hp hm hx (pres x hx).2⟩

end QuadraticTwists.Hilbert.Hecke
