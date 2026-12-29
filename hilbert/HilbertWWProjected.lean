import HilbertIdealWW
import HilbertUpperSplit
import HilbertWWCylinder

/-! §25. WW from the pre-integration decomposition and local presentations.
No scalar factorization, integrated split or global L¹ bound is an input. -/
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
theorem projected_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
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
    (u : Fˣ → U × U → ℂ)
    (Y : FinitePlace F → Type) [∀ w, MeasureSpace (Y w)]
    [∀ w, SigmaFinite (volume : Measure (Y w))]
    (place : Places S K → FinitePlace F) (hv : Function.Injective place)
    (pres : ∀ x, ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) →
      (∀ j, 0 < coords x j) ∧ (x:F)⁻¹ ∈ (1:J)/((L * idealIndex r : Ideal (𝓞 F)):J) ∧
      Presentation Y (μ.prod μ) n r place C x (u x))
    (a : Fˣ → U × U → ℂ) :
    let localTerm := fun q => c q * (if Even (r q) then ∫ x, χ q x ∂η q else 0)
    let m := (Ideal.absNorm (idealIndex r):ℝ)
    let Z := D * ∏ j, projMass (n j)
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let ν := μ.restrict s
    let M := fun x => ∫ z, ‖u x z‖ ∂μ.prod μ
    Z ≠ 0 →
    (∀ i ∈ l, (∫ x, W i x ∂ν) = ρ i * E) →
    (∀ i ∈ l, Integrable (fun z : U × U => W i z.1 * conj (W i z.2)) (ν.prod ν)) →
    (∀ᵐ z ∂ν.prod ν, k z = ∑ i ∈ l, (↑(A i * lam i):ℂ) * (W i z.1 * conj (W i z.2))) →

    (∀ i, Integrable (a i) (ν.prod ν)) →
    (Summable fun i => ∫ z, ‖a i z‖ ∂ν.prod ν) →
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
  intro localTerm m Z E ν M hz hw hi hspec hai has hone hratio hsplit
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  let t := fun x : Fˣ => coords x
  let f := fun x => ∫ z, u x z ∂μ.prod μ
  let C' := C * divisorCost F (ε/2)
  have hc' : 0 ≤ C' := by unfold C' divisorCost lossBase; positivity
  let H := C'*m^(ε/2)
  have hh : 0 ≤ H := by unfold H; positivity
  have hmass (x) (h : M x ≠ 0) : ¬ (u x =ᵐ[μ.prod μ] fun _ => 0) := by
    intro e
    apply h
    unfold M
    have en : (fun z => ‖u x z‖) =ᵐ[μ.prod μ] fun _ => (0 : ℝ) := by
      filter_upwards [e] with z ez
      simp [ez]
    rw [integral_congr_ae en]
    simp
  have data (x) : ∃ b : ℂ, Integrable (u x) (μ.prod μ) ∧
      (M x ≠ 0 → M x ≤ absCost n H * ∏ j, min 1 (t x j^(-3/2:ℝ))) ∧
      (f x ≠ 0 → f x = b * ∏ j, realFactor (n j) (1/√(t x j))) ∧
      (f x ≠ 0 → ‖b‖ ≤ H * ∏ j, √(t x j)) := by
    by_cases e : u x =ᵐ[μ.prod μ] fun _ => 0
    · have ef : f x = 0 := (integral_congr_ae e).trans (integral_zero _ _)
      exact ⟨0,(integrable_zero _ _ _).congr e.symm,fun h => (hmass x h e).elim,
        fun h => (h ef).elim,fun h => (h ef).elim⟩
    obtain ⟨ht,_,hp⟩ := pres x e
    obtain ⟨h,b,g,eg,hg⟩ := cylinder_bound Y n hn r place hv hc (half_pos he) x ht _ hp
    exact ⟨g,h,fun _ => b,fun _ => eg,fun _ => hg⟩
  choose g hg using data
  have hcost : 0 ≤ absCost n H :=
    mul_nonneg hh (prod_nonneg fun j _ => by unfold archLoss; positivity)
  refine ideal_ww hf hj v n hn L weight hk hb hc' he hu r hm1 μ s hdom l A lam ρ W k
    Q η χ c hχ h0 hcond u g _ hcost hz hw hi hspec ?_ (fun x => (hg x).1)
    (fun x h => (pres x (hmass x h)).1) (fun x h => (pres x (hmass x h)).2.1)
    (fun x => (hg x).2.1) (fun x => (hg x).2.2.1) (fun x => (hg x).2.2.2)
  have hki : Integrable k (ν.prod ν) :=
    (integrable_finset_sum l fun i h => (hi i h).const_mul (↑(A i * lam i):ℂ)).congr (hspec.mono fun _ h => h.symm)
  rw [← Measure.prod_restrict]
  exact upper_split k _ _ _ a hki hai has hone hratio hsplit

end QuadraticTwists.Hilbert.Hecke
