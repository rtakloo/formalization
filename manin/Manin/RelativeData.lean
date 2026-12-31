import Manin.RelativeRate

/-! Proposition 9.2. The geometric data on a fixed nonempty slice use
the same additive form at every parameter. Only the constant correction
and the charts may depend on the parameter. -/
namespace Manin
open MeasureTheory Set ProbabilityTheory

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {G : Type} [MeasurableSpace G]

def RelativeCells (μ : Measure G) (U : Set G) (f : G → ℚ_[p]) (m N : ℕ) : Prop :=
  ∃ (Z J : Type) (_ : Fintype Z) (_ : Nonempty Z) (_ : Fintype J) (D : Z → Set G)
    (r : ℕ) (M B : ℝ) (c : ℚ_[p]) (l : Z → ZMod p) (W : J → Set Z),
    U = (⋃ z, D z) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
    (∀ z, MeasurableSet (D z)) ∧ 0 < M ∧ (∀ z, μ.real (D z) = M) ∧
    RelativeResidue f c m D l ∧ 1 ≤ r ∧ 0 ≤ B ∧
    (p : ℝ) ^ r / 2 ≤ (Fintype.card Z : ℝ) ∧ (∀ z, ∃ j, z ∈ W j) ∧
    (∀ j b, ({z ∈ W j | l z = b}.ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) ∧
    4 * (2 * (Fintype.card J : ℝ) * B) ≤ N ∧
    (1 < m → ∃ E : Finset Z,
      (∀ j, ((W j ∩ (E : Set Z)).ncard : ℝ) ≤ B * (p : ℝ) ^ (r - 1)) ∧
      ∀ z ∉ E, ∃ (y : G → ℤ_[p]) (σ : Measure ℤ_[p]), σ.IsAddLeftInvariant ∧
        Measurable y ∧ (∀ x ∈ D z, (y x : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f x - c)) ∧
        (μ.restrict (D z)).map y = σ.restrict {a | PadicInt.toZMod a = l z})

variable {X I ι : Type*} [Group G] [TopologicalSpace G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] [MeasurableAdd ℤ_[p]]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π]
    {T : G → C(X,X)} {R : I → X → X} {χ : I → ℂ} {L : ι → Set (X → X)} {v : ι}
    {μ : Measure G} [μ.IsHaarMeasure] {U : Set G} {N m : ℕ}
    {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]}

theorem relative_cells_square (A : G →* (Lp ℂ 2 π ≃ₗᵢ[ℂ] Lp ℂ 2 π))
    (hA : ∀ t φ, A t (ContinuousMap.toLp 2 π ℂ φ) = ContinuousMap.toLp 2 π ℂ (φ.comp (T t)))
    (hT : Continuous (fun a : G × X => T a.1 a.2))
    (hc : IsCompact U) (ho : IsOpen U)
    (hs : NilLayerAt T R χ (L v) θ f (PadicInt.subring p).toAddSubgroup)
    (hf : Continuous f) (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (hm : 0 < m) (hn : 0 < N) (hnp : N ≤ p)
    (hcell : RelativeCells μ U f m N) (hne : U.Nonempty) (φ : C(X,ℂ))
    (heig : ∀ z x, φ (R z x) = χ z * φ x) (hl : sliceLevel L v φ) :
    ‖∫ t, A t (ContinuousMap.toLp 2 π ℂ φ) ∂cond μ U‖ ^ 2 ≤
      ‖ContinuousMap.toLp 2 π ℂ φ‖ ^ 2 * relativeRate N ^ 2 := by
  obtain ⟨Z,J,hZ,hz,hJ,D,r,M,B,c,l,W,hU,hd,hmeas,hM,he,hres,hr,hB,hcard,hcov,hL,hcut,hh⟩ := hcell
  exact relative_square A hA hT hc ho hs hU hd hmeas hM he hf hθ hm hres
    hr hB hcard hcov hL hcut hn hnp hh hne φ heig hl

end Manin
