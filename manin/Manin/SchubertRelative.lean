import Manin.SchubertCell
import Manin.SchubertOpen
import Manin.SchubertDescent

/-! Section 12. Apply Theorem 10.1 on the rational group underlying
the cell. The relative case counts critical orbits on the geometric
base change of the chosen resolution over the ground field. -/
namespace Manin
open Set Filter Asymptotics

variable {G : Type*} [Group G] (P Q : Subgroup G) (w : G) (N : Subgroup G)
    (hn : N ≤ Q) (hst : ∀ n ∈ N, w*n*w⁻¹ ∈ P → n = 1)
    (hf : ∀ q ∈ Q, ∃ n ∈ N, w*(q*n⁻¹)*w⁻¹ ∈ P)
    (W : Set ↥(schubertCell P Q w)) {H : ↥(schubertCell P Q w) → ℝ} {h : N → ℝ}
    {J : Type*} [Fintype J] [Nonempty J] {ℓ κ : J → ℝ}

/-- The count on the group is required only for the inverse image
of the given open. Its nonemptiness comes from the principal open. -/
theorem schubert_cell_count {K ι : Type*} [Field K] [Infinite K]
    (a : (ι → K) → N) (p : MvPolynomial ι K) (hp : p ≠ 0)
    (ha : ∀ x, MvPolynomial.eval x p ≠ 0 → schubertCellEquiv P Q w N hn hst hf (a x) ∈ W)
    (hh : ∀ n, h n = H (schubertCellEquiv P Q w N hn hst hf n))
    (hc : let U := schubertCellEquiv P Q w N hn hst hf ⁻¹' W
          U.Nonempty → ∃ c : ℝ, 0 < c ∧ (∀ s, {n ∈ U | h n ≤ s}.Finite) ∧
            (fun s => ({n ∈ U | h n ≤ s}.ncard : ℝ)) ~[atTop]
              (fun s => c * bigScale (bigA ℓ κ) (bigB ℓ κ) s)) :
    ∃ c : ℝ, 0 < c ∧ (∀ s, {x ∈ W | H x ≤ s}.Finite) ∧
      (fun s => ({x ∈ W | H x ≤ s}.ncard : ℝ)) ~[atTop]
        (fun s => c * bigScale (bigA ℓ κ) (bigB ℓ κ) s) := by
  obtain ⟨x,hx⟩ := schubert_affine_open p hp
  obtain ⟨c,hc₀,hfin,hlim⟩ := hc ⟨a x,ha x hx⟩
  exact ⟨c,hc₀,schubert_count _ W hh hfin hlim⟩

theorem schubert_relative_count {Γ I : Type*} [Group Γ] [MulAction Γ I]
    [Fintype I] [Nonempty I] {p : I → J} {L K : I → ℝ}
    (hp : Function.Surjective p)
    (horb : ∀ i i', p i = p i' ↔ MulAction.orbitRel Γ I i i')
    (hℓ : ∀ i, ℓ (p i) = L i) (hκ : ∀ i, κ (p i) = K i)
    (hc : ∃ c : ℝ, 0 < c ∧ (∀ s, {x ∈ W | H x ≤ s}.Finite) ∧
      (fun s => ({x ∈ W | H x ≤ s}.ncard : ℝ)) ~[atTop]
        (fun s => c * bigScale (bigA ℓ κ) (bigB ℓ κ) s)) :
    ∃ c : ℝ, 0 < c ∧ (∀ s, {x ∈ W | H x ≤ s}.Finite) ∧
      (fun s => ({x ∈ W | H x ≤ s}.ncard : ℝ)) ~[atTop]
        (fun s => c * bigScale (bigA L K) (Nat.card ↥(schubertCriticalOrbits Γ L K)) s) := by
  rw [schubert_bigA hp hℓ hκ,← schubert_bigB hp horb hℓ hκ]
  exact hc

end Manin
