import HilbertWWFactors

/-! §§24–25. WW from the unfolded Bessel expansion on the positive
cone. The norm separation hypotheses here are in the original
coordinates. No relative growth of the weights is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Boxes
open scoped Classical

theorem scale_separation {V : Type*} [Fintype V] (k t : V → ℝ)
    {K Q : ℝ} (hk : ∏ j, k j = K)
    (h : 1/Q ≤ ∏ j, |t j|) :
    1/(Q/K^2) ≤ ∏ j, |(k j)^2*t j| := by
  simp only [abs_mul,abs_of_nonneg (sq_nonneg (_ : ℝ)),prod_mul_distrib,prod_pow,hk]
  rw [div_div_eq_mul_div,one_mul]
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h (sq_nonneg K)

theorem ww_unfolded {F V α ι : Type} [Field F] [NumberField F] [Fintype V]
    [DecidableEq V] (v₀ : V) (S : Set (Ideal (𝓞 F))) (s : Finset ι)
    (v : ι → ℝ) (a : ι → Ideal (𝓞 F) → ℝ) {B C b K : ℝ}
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j) (weight : ∏ j, ((n j:ℝ)+1) = K)
    (hb : 0 < b) (hc : 0 ≤ C) (hk : 1 ≤ K)
    (cells : ∀ m : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm m:ℝ) → (Ideal.absNorm m:ℝ) ≤ K →
      (∀ q ∈ S, ¬ q ∣ m) →
      let N := (Ideal.absNorm m:ℝ)
      ∃ (T : (V → ℤ) → Finset α) (t : α → V → ℝ) (f : α → ℂ) (J : α → V → ℂ),
        ((↑((∑ i ∈ s, v i * a i m) - B * (if m = ⊤ then 1 else 0)) : ℂ) =
          ∑' z, ∑ x ∈ T z, f x) ∧
        (∀ z x, x ∈ T z → ∀ j, ((n j:ℝ)+1)^2*t x j ≤ side (z j) ∧
          side (z j) ≤ 2*((n j:ℝ)+1)^2*t x j) ∧
        (∀ x y, x ≠ y → 1/(b*N) ≤ ∏ j, |t x j-t y j|) ∧
        (∀ x, 1/(b*N) ≤ ∏ j, |t x j|) ∧
        (∀ x j, 0 < t x j) ∧
        (∀ x j, ‖J x j‖ ≤ 1) ∧
        (∀ x j, ‖J x j‖ ≤ (2*π/√(t x j))^(n j) / (n j).factorial) ∧
        (∀ x, ‖f x‖ ≤ C*N^(1/8:ℝ)*(∏ j, √(t x j)) * ∏ j, 2*π/√(t x j) * ‖J x j‖)) :
    ∃ D : ℝ, 0 ≤ D ∧ WW S K B D s v a := by
  apply ww_from_cells (α := α) v₀ S s v a hb
    (show 0 ≤ C*archCost^Fintype.card V by unfold archCost; positivity) hk
  intro m h1 h2 hs N M
  obtain ⟨T,t,f,J,he,box,sep,hnorm,ht,h0,hj,hf⟩ := cells m h1 h2 hs
  refine ⟨T,fun x j => ((n j:ℝ)+1)^2*t x j,f,he,?_,?_,?_,?_⟩
  · intro z x hx j
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (ht x j).le)]
    exact (box z x hx j).1
  · intro x y h
    simpa only [mul_sub] using scale_separation _ (fun j => t x j-t y j) weight (sep x y h)
  · exact fun x => scale_separation _ _ weight (hnorm x)
  · exact fun z x hx => cell_majorant hc (zero_lt_one.trans_le h1) z (t x) n (J x) (f x)
      (ht x) hn (fun j => (box z x hx j).2) (h0 x) (hj x) (hf x)

end QuadraticTwists.Hilbert.Hecke
