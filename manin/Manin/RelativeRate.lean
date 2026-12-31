import Manin.RelativeEstimate
import Manin.RelativeCounts
import Manin.RelativeLayer

/-! Proposition 9.2. The number of charts and their common point bound
determine the rate before the prime and slice are chosen. -/

namespace Manin
open MeasureTheory ProbabilityTheory Set

noncomputable def relativeRate (N : ℕ) : ℝ := max (1 - 1 / (8 * (N : ℝ)^2)) (1 / 2)

theorem relative_rate {N : ℕ} (hn : 0 < N) :
    0 < relativeRate N ∧ relativeRate N < 1 ∧
    1 - 1 / (8 * (N : ℝ)^2) ≤ relativeRate N ∧
    ∀ C q : ℝ, 0 < q → 4 * C ≤ q → C / q ≤ relativeRate N ^ 2 :=
  common_slice_rate (sub_lt_self _ (by positivity))

variable {G X Z J I ι : Type*} [Fintype Z] [Nonempty Z] [Fintype J]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [SecondCountableTopology G]
    (A : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π)) {T : G → C(X,X)}
    {R : I → X → X} {χ : I → ℂ} {L : ι → Set (X → X)} {v : ι}
    {μ : Measure G} [μ.IsHaarMeasure] {U : Set G} {D : Z → Set G} {M B : ℝ}
    {p r m N : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    [MeasurableAdd ℤ_[p]] {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]} {c : ℚ_[p]}
    {l : Z → ZMod p} {W : J → Set Z}

theorem relative_square
    (hA : ∀ t φ, A t (ContinuousMap.toLp 2 π ℂ φ) = ContinuousMap.toLp 2 π ℂ (φ.comp (T t)))
    (hT : Continuous (fun a : G × X => T a.1 a.2))
    (hc : IsCompact U) (ho : IsOpen U)
    (hs : NilLayerAt T R χ (L v) θ f (PadicInt.subring p).toAddSubgroup)
    (hU : U = ⋃ z, D z) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ z, MeasurableSet (D z)) (hM : 0 < M) (he : ∀ z, μ.real (D z) = M)
    (hf : Continuous f) (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (hm' : 0 < m) (h : RelativeResidue f c m D l)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hZ : (p : ℝ) ^ r / 2 ≤ (Fintype.card Z : ℝ))
    (hcov : ∀ z, ∃ j, z ∈ W j)
    (hL : ∀ j b, ({z ∈ W j | l z = b}.ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1))
    (hcut : 4 * (2 * (Fintype.card J : ℝ) * B) ≤ N) (hn : 0 < N) (hnp : N ≤ p)
    (hh : 1 < m → ∃ E : Finset Z,
      (∀ j, ((W j ∩ (E : Set Z)).ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) ∧
      ∀ z ∉ E, ∃ (y : G → ℤ_[p]) (σ : Measure ℤ_[p]), σ.IsAddLeftInvariant ∧
        Measurable y ∧ (∀ x ∈ D z, (y x : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f x - c)) ∧
        (μ.restrict (D z)).map y = σ.restrict {a | PadicInt.toZMod a = l z})
    (hne : U.Nonempty) (φ : C(X,ℂ)) (heig : ∀ z x, φ (R z x) = χ z * φ x)
    (hl : sliceLevel L v φ) :
    ‖∫ t, A t (ContinuousMap.toLp 2 π ℂ φ) ∂cond μ U‖ ^ 2 ≤
      ‖ContinuousMap.toLp 2 π ℂ φ‖ ^ 2 * relativeRate N ^ 2 := by
  have hp := (Fact.out : p.Prime).pos
  have hcap := relative_level_fraction hp hr hB hZ hcov l hL
  have hest := relative_two_estimates hU hd hm hM he hf hθ hm' h hcap hcut hn hnp
    (fun ht => by
      obtain ⟨E,hE,hy⟩ := hh ht
      exact ⟨E,relative_chart_fraction hp hr hB hZ hcov E hE,hy⟩)
  obtain ⟨_,_,h₁,h₂⟩ := relative_rate hn
  have hq := h₂ _ _ (Nat.cast_pos.mpr hp) (hcut.trans (Nat.cast_le.mpr hnp))
  exact relative_layer_square A hA hT hc ho hs (fun u => (hest.1 u).trans hq)
    (hest.2.trans h₁) hne φ heig hl

end Manin
