import HilbertKernelPeriods
import HilbertRealWW
import HilbertOrbitMass
import HilbertUniformWW

/-! §§24–25, (ww). Input conventions follow (kernel), (coeff),
(localWW) and (divisions). The geometric input is a split into an
upper cell and a periodization, before interchanging any open sums.
The local absolute constant may depend on the weight. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical
variable {U V G α ι F : Type} [Fintype V] [Field F] [NumberField F]
  [AddGroup G] [MeasurableSpace G] [Countable G] [Countable α]
  [MeasurableSpace U] [AddAction G (U × U)] [MeasurableVAdd G (U × U)]

set_option maxHeartbeats 800000 in
theorem assemble_ww (hf : FourierOne) (hj : BesselBounds) (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    {K b C ε D B : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hk : 0 < K) (hb : 0 < b) (hc : 0 ≤ C) (he : 0 < ε) (hu : ε < 1)
    {S : Set (Ideal (𝓞 F))} (r : Places S K → ℕ)
    (hm1 : 1 ≤ (Ideal.absNorm (idealIndex r):ℝ))
    (μ : Measure U) [SFinite μ] [VAddInvariantMeasure G (U × U) (μ.prod μ)]
    (s : Set U) (hdom : IsAddFundamentalDomain G (s ×ˢ s) (μ.prod μ))
    (l : Finset ι) (A lam : ι → ℝ) (ρ : ι → ℂ) (W : ι → U → ℂ)
    (k : U × U → ℂ) (localTerm : Places S K → ℂ)
    (u : α → U × U → ℂ) (t : α → V → ℝ) (g : α → ℂ) (Cabs : ℝ) (ha : 0 ≤ Cabs) :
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
    (∀ q, localTerm q = if r q = 0 then 1 else 0) →
    (∫ z, k z ∂ν.prod ν) / (↑(Z*E*E):ℂ) =
      (↑(D*B):ℂ) * (∏ j, realUpper (n j)) * (∏ q, localTerm q) / (↑(Z*E*E):ℂ) +
      (∫ z in s ×ˢ s, ∑' p : α × G, u p.1 (p.2 +ᵥ z) ∂μ.prod μ) →
    (∀ x, Integrable (u x) (μ.prod μ)) →
    (∀ x, M x ≠ 0 → ∀ j, 0 < t x j) →
    (∀ x, M x ≠ 0 → ∀ y, M y ≠ 0 → x ≠ y → 1/(b*m) ≤ ∏ j, |t x j-t y j|) →
    (∀ x, M x ≠ 0 → 1/(b*m) ≤ ∏ j, |t x j|) →
    (∀ x, M x ≠ 0 → M x ≤ Cabs * ∏ j, min 1 (t x j^(-3/2:ℝ))) →
    (∀ x, f x ≠ 0 → f x = g x * ∏ j, realFactor (n j) (1/√(t x j))) →
    (∀ x, f x ≠ 0 → ‖g x‖ ≤ C*m^(ε/2)*(∏ j, √(t x j))) →
    Summable M ∧
    |(∑ i ∈ l, mass Z (ρ i) * A i * lam i) - B * (if idealIndex r = ⊤ then 1 else 0)| ≤
      wwCost (Fintype.card V) C b (ε/2) * K^(-3+ε) * m^(3/2:ℝ) := by
  intro m Z E ν M f hz hw hi hspec hl split hi' ht sep low major eg hg
  have hp := zero_lt_one.trans_le hm1
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have spec := kernel_periods ν ν l A lam (fun _ => 1) ρ W W k hz hE hE
    (fun i h => by simpa using hw i h) hw hi hspec
  simp only [mul_one] at spec
  obtain ⟨hM,unf⟩ := open_absolute v hdom u hi' t (mul_pos hb hp) ha ht sep low major
  have hnz (x) (h : f x ≠ 0) : M x ≠ 0 :=
    ((norm_pos_iff.mpr h).trans_le (norm_integral_le_integral_norm _)).ne'
  have h := (uniform_open hf hj v n hn weight hk hp hb hc (half_pos he)
    (by linarith : ε/2 < 1/2) t g f (fun x hx => ht x (hnz x hx))
    (fun x hx y hy => sep x (hnz x hx) y (hnz y hy))
    (fun x hx => low x (hnz x hx)) eg hg).2
  rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at h
  have den : (↑(Z*E*E):ℂ) = ↑D * 1 * ↑(∏ j, projMass (n j)) * (E:ℂ)^2 := by
    unfold Z
    push_cast
    ring
  have hd := ww_diagonal r localTerm B D 1 (↑(∏ j, projMass (n j)):ℂ) E
    (by rw [← den]; exact_mod_cast mul_ne_zero (mul_ne_zero hz hE) hE) hl
  rw [spec,unf,arch_upper hf n hn,den,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_pow] at split
  simp only [mul_one] at hd split
  rw [hd] at split
  refine ⟨hM,?_⟩
  have heq : (↑((∑ i ∈ l, mass Z (ρ i) * A i * lam i) -
      B * (if idealIndex r = ⊤ then 1 else 0)):ℂ) = ∑' x, f x := by
    rw [Complex.ofReal_sub,split,Complex.ofReal_mul]
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,add_sub_cancel_left]
    rfl
  rw [← heq,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
