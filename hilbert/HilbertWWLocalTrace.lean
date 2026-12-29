import HilbertWWProjected
import HilbertWWLocalPacket
import HilbertWWSpectral
import HilbertUpperReal

/-! §§24–25. Relative WW trace from a finite spectral basis, a local
spherical cover, determinant support and local upper-cell bounds.
The auxiliary upper ideal and constant may depend on the test. -/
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

set_option maxHeartbeats 1800000 in
theorem local_ww_trace (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (L : Ideal (𝓞 F)) {K ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (hb : 0 < (Ideal.absNorm L : ℝ)) (he : 0 < ε) (hu : ε < 1)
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
    (u : Fˣ → U × U → ℂ)
    (Y : FinitePlace F → Type) [∀ w, MeasureSpace (Y w)]
    [∀ w, SigmaFinite (volume : Measure (Y w))]

    (bad : Finset (FinitePlace F)) (d : FinitePlace F → ℝ)
    (pres : ∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ detSupport L r x ∧
      localPacket Y (μ.prod μ) n r bad d x (u x))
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
  intro C localTerm m Z E ν M hz hw hi hbase hact hlines hai hub hone hratio hsplit
  have hC : 0 ≤ C := prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)
  have hL : L ≠ ⊥ := by
    intro h
    simp [h] at hb
  have hspec := spectral_lines (ν := ν) l basis A lam W P R coef k hbase hact hlines
  have has := upper_mass v H hH (fun j => (n j:ℝ)+1)
    (fun j => by have h : (3:ℝ) ≤ n j := by exact_mod_cast hn j
                 dsimp; linarith only [h])
    (fun i => ∫ z, ‖a i z‖ ∂ν.prod ν) (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (mul_nonneg hCu (pow_nonneg Real.pi_pos.le (Fintype.card V)))
    (fun i h => (hub i h).1) (fun i h => (hub i h).2.1) (fun i h => by
      obtain ⟨ht,_,g,hg,he,hb'⟩ := hub i h
      have hm := (upper_factors (fun j => (coords i j)⁻¹) (fun j => inv_pos.mpr (ht j))
        n hn g hg he).2
      rw [mul_assoc]
      exact hb'.trans (mul_le_mul_of_nonneg_left hm hCu))
  refine projected_ww hf hj v n hn L weight hk hb hC he hu r hm1 μ s hdom l A lam ρ W k
    Q η χ c hχ h0 hcond u Y goodPlace good_inj ?_ a hz hw
    (fun i h => line_integrability (hi i h)) hspec hai has hone hratio hsplit
  intro x hx
  obtain ⟨hp,hd,hp'⟩ := pres x hx
  exact ⟨hp,index_support L r hL x hd,present_local Y hp'⟩

end QuadraticTwists.Hilbert.Hecke
