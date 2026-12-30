import Manin.EulerWindow
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

/-! §3. Finite Euler indexing from a single global factorization. -/

namespace Manin

open Filter

/-- Restriction to the first n places is an exhaustion because each global
exponent vector has finite support. The shift and weight identities restrict
to the finite vector by extension by zero. -/
theorem eulerIndexing_of_finsupp {α W : Type*} [NormedAddCommGroup W]
    {L : α → W} {weight : α → ℂ} {m : ℕ → ℕ} {w : ℕ → ℕ → W} {z : ℕ → ℕ → ℂ}
    (e : α ≃ ((Σ v : ℕ, Fin (m v)) →₀ ℕ))
    (hL : ∀ i, L i = (e i).sum (fun p n => n • w p.1 p.2))
    (hw : ∀ i, weight i = (e i).prod (fun p n => z p.1 p.2 ^ n)) :
    EulerIndexing L weight m w z := by
  classical
  let j : ∀ n : ℕ, (Σ v : Fin n, Fin (m v)) ↪ (Σ v : ℕ, Fin (m v)) :=
    fun _ => Function.Embedding.sigmaMap Fin.valEmbedding
      (fun v => Function.Embedding.refl (Fin (m v)))
  let ix : ∀ n : ℕ, (∀ v : Fin n, Fin (m v) → ℕ) → α := fun n k =>
    e.symm (Finsupp.embDomain (j n)
      (Finsupp.equivFunOnFinite.symm (fun p => k p.1 p.2)))
  refine ⟨fun n i => i ∈ Set.range (ix n), ?_, ?_⟩
  · intro a
    have hfin : ∀ᶠ n in atTop, ∀ p ∈ (e a).support, p.1 < n :=
      (eventually_all_finset _).mpr fun p _ => eventually_gt_atTop p.1
    filter_upwards [hfin] with n hn
    refine ⟨fun v i => e a ⟨v, i⟩, ?_⟩
    apply e.injective
    unfold ix
    rw [Equiv.apply_symm_apply]
    ext p
    by_cases hp : p ∈ Set.range (j n)
    · obtain ⟨q, rfl⟩ := hp
      rw [Finsupp.embDomain_apply]
      rfl
    · rw [Finsupp.embDomain_notin_range _ _ _ hp]
      symm
      apply Finsupp.not_mem_support_iff.mp
      intro h
      exact hp ⟨⟨⟨p.1, hn p h⟩, p.2⟩, rfl⟩
  · intro n
    have hinj : Function.Injective (ix n) := by
      intro k l h
      have he := Finsupp.embDomain_injective (j n) (e.symm.injective h)
      have hh := Finsupp.equivFunOnFinite.symm.injective he
      funext v i
      exact congrFun hh ⟨v, i⟩
    refine ⟨Equiv.ofInjective (ix n) hinj, ?_⟩
    intro k
    change L (ix n k) = _ ∧ weight (ix n k) = _
    rw [hL, hw]
    unfold ix
    rw [Equiv.apply_symm_apply, Finsupp.sum_embDomain, Finsupp.prod_embDomain,
      Finsupp.sum_fintype, Finsupp.prod_fintype,
      Fintype.sum_sigma, Fintype.prod_sigma]
    · exact ⟨rfl, rfl⟩
    · simp
    · simp

end Manin
