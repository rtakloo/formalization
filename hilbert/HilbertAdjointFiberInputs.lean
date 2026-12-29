import HilbertAdjointDihedralBound

/-! §29, v1 lines 6840–6855 and 6889–6895. The three counting clauses of
`adjointAnalyticRow` consumed by F392 (`D.card ≤ H`, the twist list and
the fiber property of the lift) for the dihedral set itself. The
discarded set is the set of rows with a nontrivial self-twist. Its
extension label is chosen from that self-twist, lies in the fixed twist
list, and the bound on its cardinality and the twist list are fixed
before the rows and the weights. No arithmetic hypothesis remains. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_fiber_inputs {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (E : Finset (FinitePlace F))
    (K₀ : (mellinClass F →* ℂˣ) → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (T : ∀ e, Finset (FinitePlace (K₀ e)))
    (m : ∀ e, FinitePlace (K₀ e) → ℕ) (hm : ∀ e, ∀ w ∉ T e, m e w = 0) :
    ∃ (X : Finset (mellinClass F →* ℂˣ)) (B : ℕ), (1 : mellinClass F →* ℂˣ) ∈ X ∧
    ∀ (ι Λ : Type) (Ω : Finset ι) (lift : ι → Λ)
      (ω : ι → (mellinClass F →* ℂˣ)) (twisted : (mellinClass F →* ℂˣ) → ι → ι → Prop)
      (agree : ι → ι → FinitePlace F → Prop),
    let D := Ω.filter (fun i => ∃ χ : mellinClass F →* ℂˣ, χ ≠ 1 ∧ twisted χ i i)
    (∀ i ∈ Ω, ∀ j ∈ Ω, ω i = ω j) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, (∀ᶠ w in cofinite, agree i j w) → ∃ χ, twisted χ i j) →
    (∀ χ i j k, twisted χ i j → twisted χ i k → j = k) →
    (∀ χ i j, i ∈ Ω → j ∈ Ω → twisted χ i j →
      (∀ x, ω j x = ω i x * χ x ^ 2) ∧
      ∃ ν : ∀ w : FinitePlace F, (fieldAt w)ˣ →* ℂˣ,
        (∀ y : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
          χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
        ∀ w ∉ E, ∃ μ₁ μ₂, adjointCharConductor w μ₁ = 0 ∧ adjointCharConductor w μ₂ = 0 ∧
          adjointCharConductor w (μ₁ * ν w) + adjointCharConductor w (μ₂ * ν w) = 0) →
    ∀ (sign : ι → InfinitePlace F → Bool),
    (∀ ext : ι → (mellinClass F →* ℂˣ), (∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i) →
      ∀ e ∈ (X.erase 1),
      let s := D.filter (fun i => ext i = e)
      ∃ (χ : ι → mellinClass (K₀ e) →* ℂˣ)
        (arch : (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ e) → ℂˣ)
        (ν : ι → ∀ w : FinitePlace (K₀ e), (fieldAt w)ˣ →* ℂˣ),
        Set.InjOn χ s ∧
        (∀ i ∈ s, ∀ y : (AdeleRing (𝓞 (K₀ e)) (K₀ e))ˣ,
          χ i (y : mellinClass (K₀ e)) =
            arch (sign i) y.val.1 * ∏ᶠ w, ν i w (mellinFiniteUnit w y)) ∧
        (∀ i ∈ s, ∀ w, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 →
          ‖u.val - 1‖ ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)⁻¹)^(m e w) →
          ν i w u = 1)) →
    D.card ≤ B ∧
    ∃ tw : (mellinClass F →* ℂˣ) → ι → ι,
      (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) ∧
      ∀ t : Finset Λ, ((Ω \ D).filter (fun i => lift i ∈ t)).card ≤ t.card * X.card := by
  obtain ⟨X,h1,hX⟩ := adjoint_lift_fiber_narrow E
  obtain ⟨B,hB⟩ := adjoint_dihedral_bound X K₀ T m hm
  refine ⟨X,B,h1,?_⟩
  intro ι Λ Ω lift ω twisted agree D central same ram unique localData sign induce
  obtain ⟨hself,fib⟩ := hX ι Λ Ω D lift ω twisted agree central same ram unique localData
  refine ⟨?_,fib⟩
  let ext : ι → (mellinClass F →* ℂˣ) := fun i =>
    if h : ∃ χ : mellinClass F →* ℂˣ, χ ≠ 1 ∧ twisted χ i i then h.choose else 1
  have self : ∀ i ∈ D, ext i ≠ 1 ∧ twisted (ext i) i i := by
    intro i hi
    have h : ∃ χ : mellinClass F →* ℂˣ, χ ≠ 1 ∧ twisted χ i i := (mem_filter.mp hi).2
    have e : ext i = h.choose := dif_pos h
    rw [e]
    exact h.choose_spec
  exact hB ι Ω twisted hself D (filter_subset _ _) ext self sign (induce ext self)

end QuadraticTwists.Hilbert.Hecke
