import Manin.PadicEstimate

/-! Lemma 6.3. Use one fixed local additive character for every pole
and every probability measure at a given rational prime. -/
namespace Manin
open MeasureTheory

theorem exists_padic_estimates (p : ℕ) [Fact p.Prime] :
    ∃ θ : AddChar ℚ_[p] ℂ, Continuous θ ∧ (∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) ∧
      (∀ (a : ℤ) (n : ℕ), θ ((a : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        Complex.exp (((a : ℂ) / (p : ℂ) ^ n) * (2 * Real.pi * Complex.I))) ∧
      ∀ {D I : Type} [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
        {m : ℕ} {J : Finset I} {T : I → Set D} {C : ℝ} {f : D → ℚ_[p]},
        0 < m → m < p → 2 * (C + 2) ≤ p →
        Set.PairwiseDisjoint (↑J) T → (∀ i ∈ J, MeasurableSet (T i)) →
        μ.real (⋃ i ∈ J, T i)ᶜ ≤ C / p →
        AEStronglyMeasurable (fun x => θ (f x)) μ →
        (∀ i ∈ J, PadicPoint μ f m (T i)) →
        (∀ u, μ.real {x | ‖f x - u‖ ≤ 1} ≤ (C + 2*m)/p) ∧
          ‖∫ x, θ (f x) ∂μ‖ ≤ 1/2 := by
  obtain ⟨θ,hθ,he,h1,hc⟩ := exists_standard_padic_character p
  refine ⟨θ,hc,hθ,he,?_⟩
  intro D I _ μ _ m J T C f hm hlt hlarge hd hT hb hi h
  exact padic_shell_estimates hm hlt hlarge hθ h1 hd hT hb
    ((integrable_const (1 : ℝ)).mono' hi (Filter.Eventually.of_forall fun x => (h1 (f x)).le)) h

end Manin
