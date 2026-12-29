import HilbertOrbitalBessel
import HilbertWWUnfolded

/-! §§24–25. Apply the real integral evaluation inside the first trace.
The two classical bounds refer to J_n(4πr) in its series convention. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Boxes
open scoped Classical

def jSeries (n : ℕ) (r : ℝ) := ∑' m, besselTerm n (freq*r) m

def BesselBounds : Prop := ∀ (n : ℕ) (r : ℝ), 0 < r →
  ‖jSeries n r‖ ≤ 1 ∧ ‖jSeries n r‖ ≤ (2*π*r)^n / n.factorial

def realFactor (n : ℕ) (r : ℝ) := ((r:ℂ)^(n+1)/realDiagonal n) * orbital n r

theorem factor_norm (hf : FourierOne) (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ‖realFactor n r‖ = 2*π*r*‖jSeries n r‖ := by
  rw [realFactor,orbital_bessel hf n hn r,norm_mul,norm_mul]
  simp [freq,jSeries,norm_mul,Real.pi_pos.le,abs_of_pos hr]

theorem ww_orbitals (hf : FourierOne) (hj : BesselBounds) {F V α ι : Type} [Field F] [NumberField F] [Fintype V]
    [DecidableEq V] (v₀ : V) (S : Set (Ideal (𝓞 F))) (s : Finset ι)
    (v : ι → ℝ) (a : ι → Ideal (𝓞 F) → ℝ) {B C b K : ℝ}
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hb : 0 < b) (hc : 0 ≤ C) (hk : 1 ≤ K)
    (cells : ∀ m : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm m:ℝ) → (Ideal.absNorm m:ℝ) ≤ K →
      (∀ q ∈ S, ¬ q ∣ m) →
      let N := (Ideal.absNorm m:ℝ)
      ∃ (T : (V → ℤ) → Finset α) (t : α → V → ℝ) (f : α → ℂ),
        ((↑((∑ i ∈ s, v i * a i m) - B * (if m = ⊤ then 1 else 0)) : ℂ) =
          ∑' z, ∑ x ∈ T z, f x) ∧
        (∀ z x, x ∈ T z → ∀ j, ((n j:ℝ)+1)^2*t x j ≤ side (z j) ∧
          side (z j) ≤ 2*((n j:ℝ)+1)^2*t x j) ∧
        (∀ x y, x ≠ y → 1/(b*N) ≤ ∏ j, |t x j-t y j|) ∧
        (∀ x, 1/(b*N) ≤ ∏ j, |t x j|) ∧
        (∀ x j, 0 < t x j) ∧
        (∃ g : α → ℂ, (∀ x, f x = g x * ∏ j, realFactor (n j) (1/√(t x j))) ∧
          ∀ x, ‖g x‖ ≤ C*N^(1/8:ℝ)*(∏ j, √(t x j)))) :
    ∃ D : ℝ, 0 ≤ D ∧ WW S K B D s v a := by
  apply ww_unfolded (α := α) v₀ S s v a n hn weight hb hc hk
  intro m h1 h2 hs N
  obtain ⟨T,t,f,he,box,sep,hmin,ht,g,eg,hg⟩ := cells m h1 h2 hs
  have hr (x j) : 0 < 1/√(t x j) := by have := ht x j; positivity
  refine ⟨T,t,f,fun x j => jSeries (n j) (1/√(t x j)),he,box,sep,hmin,ht,?_,?_,?_⟩
  · exact fun x j => (hj _ _ (hr x j)).1
  · intro x j
    simpa only [← mul_div_assoc,mul_one] using (hj (n j) _ (hr x j)).2
  · intro x
    rw [eg,norm_mul,norm_prod]
    refine mul_le_mul (hg x) (le_of_eq ?_) (by positivity) (by positivity)
    refine prod_congr rfl fun j _ => ?_
    rw [factor_norm hf _ (by have := hn j; omega) (hr x j),← mul_div_assoc,mul_one]

end QuadraticTwists.Hilbert.Hecke
