import Mathlib.Topology.Algebra.RestrictedProduct

/-! §24. Coordinatewise continuous maps carrying integral points
to distinguished subsets define a continuous map on restricted
products, also after reindexing by an injection. -/
namespace QuadraticTwists.Hilbert.Hecke
open Filter RestrictedProduct
open scoped Filter

theorem restricted_reindex_cont {ι κ : Type} {X : ι → Type} {Y : κ → Type}
    [∀ i, TopologicalSpace (X i)] [∀ j, TopologicalSpace (Y j)]
    (A : ∀ i, Set (X i)) (B : ∀ j, Set (Y j))
    (p : κ → ι) (hp : Function.Injective p)
    (f : ∀ j, X (p j) → Y j)
    (hf : ∀ j, Continuous (f j)) (hb : ∀ j, Set.MapsTo (f j) (A (p j)) (B j))
    (g : RestrictedProduct X A cofinite → RestrictedProduct Y B cofinite)
    (hg : ∀ x j, g x j = f j (x (p j))) : Continuous g := by
  apply continuous_dom.mpr
  intro S hS
  have ht : cofinite ≤ 𝓟 (p ⁻¹' S) := by
    rw [le_principal_iff,mem_cofinite] at hS ⊢
    exact hS.preimage hp.injOn
  let a : RestrictedProduct X A (𝓟 S) → RestrictedProduct Y B (𝓟 (p ⁻¹' S)) :=
    fun x => ⟨fun j => f j (x (p j)),eventually_principal.mpr fun j hj =>
      hb j (eventually_principal.mp x.2 (p j) hj)⟩
  have ha : Continuous a := by
    apply continuous_rng_of_principal.mpr
    exact continuous_pi fun j => (hf j).comp ((continuous_apply (p j)).comp continuous_coe)
  have he : g ∘ inclusion X A hS = inclusion Y B ht ∘ a := by
    funext x
    exact Subtype.ext (funext fun j => hg _ j)
  rw [he]
  exact (continuous_inclusion ht).comp ha

end QuadraticTwists.Hilbert.Hecke
