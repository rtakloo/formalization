import Manin.PadicReduction
import Manin.PadicCharacter

/-! Lemma 6.3. Both conclusions for p-adic pole charts with an exceptional set. -/
namespace Manin
open MeasureTheory

variable {p m : ℕ} [hp : Fact p.Prime] {D I : Type*} [MeasurableSpace D]
    {μ : Measure D} [IsProbabilityMeasure μ] {f : D → ℚ_[p]} {θ : AddChar ℚ_[p] ℂ}
    {J : Finset I} {T : I → Set D} {C : ℝ}

theorem padic_shell_estimates (hm : 0 < m) (hlt : m < p) (hlarge : 2 * (C + 2) ≤ p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (h1 : ∀ x, ‖θ x‖ = 1)
    (hd : Set.PairwiseDisjoint (↑J) T) (hT : ∀ i ∈ J, MeasurableSet (T i))
    (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ C / p)
    (hi : Integrable (fun x => θ (f x)) μ) (h : ∀ i ∈ J, PadicPoint μ f m (T i)) :
    (∀ u, μ.real {x | ‖f x - u‖ ≤ 1} ≤ (C + 2*m)/p) ∧
    ‖∫ x, θ (f x) ∂μ‖ ≤ 1/2 := by
  obtain ⟨ψ,Ψ,hmk,hpow,hne,hker,hcompat,hψ,hΨ⟩ := exists_padic_shell_parameters hθ hm hlt
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  exact shell_two_estimates hp' (by rw [ZMod.card]) hlarge hm hmk hpow hne hker hcompat
    hd hT hb hi (fun x => (h1 (f x)).le) (fun i hi => shell_point_of_padic hm hψ hΨ (h i hi))

end Manin
