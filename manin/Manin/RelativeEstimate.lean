import Manin.RelativeWeighted
import Manin.RelativeShift
import Manin.RelativeCritical
import Manin.RelativeCoset

/-! Proposition 9.2, Step 4. A common bound for all pole orders,
with a single cutoff N chosen before the split prime. -/

namespace Manin
open MeasureTheory Set

variable {X Z : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [Fintype Z] [Nonempty Z] {μ : Measure X} {T : Set X} {D : Z → Set X} {M C : ℝ}
    {p m N : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    [MeasurableAdd ℤ_[p]] {θ : AddChar ℚ_[p] ℂ} {f : X → ℚ_[p]} {c : ℚ_[p]} {L : Z → ZMod p}

theorem relative_two_estimates
    (hT : T = ⋃ z, D z) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ z, MeasurableSet (D z)) (hM : 0 < M) (he : ∀ z, μ.real (D z) = M)
    (hf : Continuous f) (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (hm' : 0 < m) (h : RelativeResidue f c m D L)
    (hcap : ∀ b, ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z ≤ C / p)
    (hC : 4 * C ≤ N) (hn : 0 < N) (hnp : N ≤ p)
    (hh : 1 < m → ∃ E : Finset Z, (E.card : ℝ) / Fintype.card Z ≤ C / p ∧
      ∀ z ∉ E, ∃ (r : X → ℤ_[p]) (σ : Measure ℤ_[p]), σ.IsAddLeftInvariant ∧
        Measurable r ∧ (∀ x ∈ D z, (r x : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f x - c)) ∧
        (μ.restrict (D z)).map r = σ.restrict {a | PadicInt.toZMod a = L z}) :
    (∀ u, (ProbabilityTheory.cond μ T).real {x | f x - u ∈ (PadicInt.subring p).toAddSubgroup}
      ≤ C / p) ∧
    ‖∫ x, θ (f x) ∂ProbabilityTheory.cond μ T‖ ≤ 1 - 1 / (8 * (N : ℝ)^2) := by
  refine ⟨relative_coset hT hd hm hM he hm' h hcap,?_⟩
  have hi := padic_phase_integrable hθ hf μ T
  rcases (show 1 ≤ m from hm').eq_or_lt with h1 | h2
  · subst m
    obtain ⟨ψ,hψ,hu,hg⟩ := relative_residue_phase hθ h
    exact relative_weighted hT hd hm hM he hi L ψ hψ hu (padic_phase_norm hθ c) hg hcap hC hn hnp
  obtain ⟨E,hE,hr⟩ := hh h2
  refine (relative_critical hT hd hm hM he hi (fun x => (padic_phase_norm hθ (f x)).le)
    E hE ?_).trans ?_
  · intro z hz
    obtain ⟨r,σ,hσ,hmr,heq,hlaw⟩ := hr z hz
    exact relative_shift hθ h2 (hm z) hmr heq σ (L z) hlaw
  · have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
    have hnp' : (N : ℝ) ≤ p := by exact_mod_cast hnp
    have hp : (0 : ℝ) < p := by linarith
    have h₁ : C / p ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
    have h₂ : 1 / (8 * (N : ℝ)^2) ≤ 1/8 :=
      (div_le_iff₀ (by positivity : 0 < 8 * (N : ℝ)^2)).mpr (by nlinarith)
    linarith

end Manin
