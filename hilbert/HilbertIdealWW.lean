import HilbertAssembleWW
import HilbertWWSeparation

/-! §25. Specialize to the totally real family. The orbit parameter
is b ∈ Fˣ and the lattice parameter is b⁻¹. Local diagonal factors
allow an arbitrary prefactor at positive valuation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical
open Oscillation
open scoped nonZeroDivisors
variable {U G ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  [AddGroup G] [MeasurableSpace G] [Countable G]
  [MeasurableSpace U] [AddAction G (U × U)] [MeasurableVAdd G (U × U)]

local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

set_option maxHeartbeats 800000 in
theorem ideal_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (L : Ideal (𝓞 F)) {K C ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (hb : 0 < (Ideal.absNorm L : ℝ)) (hc : 0 ≤ C) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [VAddInvariantMeasure G (U × U) (μ.prod μ)]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) (W : ι → U → ℂ)
    (k : U × U → ℂ) (Q : Places S K → Type)
    [∀ q, AddGroup (Q q)] [∀ q, MeasurableSpace (Q q)] [∀ q, MeasurableAdd (Q q)]
    (η : ∀ q, Measure (Q q)) [∀ q, (η q).IsAddLeftInvariant]
    (χ : ∀ q, Q q → ℂ) (c : Places S K → ℂ)
    (hχ : ∀ q x y, χ q (x+y) = χ q x * χ q y)
    (h0 : ∀ q, r q = 0 → c q = 1 ∧ (η q).real Set.univ = 1 ∧ ∀ x, χ q x = 1)
    (hcond : ∀ q a, 0 < a → r q = 2*a → ∃ x, χ q x ≠ 1)
    (u : Fˣ → U × U → ℂ) (g : Fˣ → ℂ) (Cabs : ℝ) (ha : 0 ≤ Cabs) :
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let t := fun x : Fˣ => arch IsTotallyReal.isReal (x:F)⁻¹
    let m := (Ideal.absNorm (idealIndex r):ℝ)
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x z‖ ∂μ.prod μ
    let f := fun x => ∫ z, u x z ∂μ.prod μ
    Z ≠ 0 →
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (fun z : U × U => W i z.1 * conj (W i z.2)) (ν.prod ν)) →
    (∀ᵐ z ∂ν.prod ν, k z = ∑ i ∈ l, (↑(A i * lam i):ℂ) * (W i z.1 * conj (W i z.2))) →
    (∫ z, k z ∂ν.prod ν) / (↑(Z*E*E):ℂ) =
      (↑(D*B):ℂ) * (∏ j, realUpper (n j)) * (∏ q, localTerm q) / (↑(Z*E*E):ℂ) +
      (∫ z in s ×ˢ s, ∑' p : Fˣ × G, u p.1 (p.2 +ᵥ z) ∂μ.prod μ) →
    (∀ x, Integrable (u x) (μ.prod μ)) →
    (∀ x, M x ≠ 0 → ∀ j, 0 < t x j) →
    (∀ x, M x ≠ 0 → (x:F)⁻¹ ∈ (1:J)/((L * idealIndex r : Ideal (𝓞 F)):J)) →
    (∀ x, M x ≠ 0 → M x ≤ Cabs * ∏ j, min 1 (t x j^(-3/2:ℝ))) →
    (∀ x, f x ≠ 0 → f x = g x * ∏ j, realFactor (n j) (1/√(t x j))) →
    (∀ x, f x ≠ 0 → ‖g x‖ ≤ C*m^(ε/2)*(∏ j, √(t x j))) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) C (Ideal.absNorm L) (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro localTerm t m Z E ν M f hz hw hi hspec split hi' ht hL major eg hg
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  refine assemble_ww hf hj v n hn weight hk hb hc he hu r hm1 μ s hdom l A lam ρ W k
    localTerm u t g Cabs ha hz hw hi hspec ?_ split hi' ht ?_ ?_ major eg hg
  · intro q
    unfold localTerm
    rw [local_ww (η q) (χ q) (r q) (hχ q) (fun h => (h0 q h).2) (hcond q)]
    by_cases h : r q = 0
    · simp [h,(h0 q h).1]
    simp [h]
  · intro x hx y hy hxy
    exact inverse_sep IsTotallyReal.isReal L (idealIndex r) hb (zero_lt_one.trans_le hm1)
      (hL x hx) (hL y hy) (fun e => hxy (Units.ext (inv_injective e)))
  · intro x hx
    have hp : 0 < (Ideal.absNorm (L * idealIndex r):ℝ) := by
      rw [map_mul,Nat.cast_mul]
      exact mul_pos hb (zero_lt_one.trans_le hm1)
    simpa only [map_mul,Nat.cast_mul,t] using inverse_min IsTotallyReal.isReal _
      hp (inv_ne_zero x.ne_zero) (hL x hx)

end QuadraticTwists.Hilbert.Hecke
