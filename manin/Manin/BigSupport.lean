import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Proposition 11.1. Enlarge the exceptional block to include a finite
product test and pad the remaining factors by one. The formula for its
local integrals does not divide by any test value. -/

namespace Manin

open MeasureTheory Set
open scoped BoundedContinuousFunction

theorem big_support {D Ω G U : Type*} [Fintype D] [MeasurableSpace G]
    {X : Ω → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, MeasurableSpace (X v)]
    [∀ v, OpensMeasurableSpace (X v)]
    (e : (D ⊕ ℕ) ≃ Ω) (t : Finset Ω) (π : ∀ v, G → X v)
    (p : U × (∀ j, X (e (.inl j))) → G) (m : ∀ v, Measure (X v))
    (f : ∀ v, X v →ᵇ ℝ) (hm : ∀ v, Measurable (π v))
    (hπ : ∀ x j, π (e (.inl j)) (p x) = x.2 j)
    (ht : ∀ n, e (.inr n) ∉ t) :
    ∃ (φ : ∀ j, X (e (.inl j)) → ℝ) (C : D → ℝ) (T : Ω → ℝ),
      (∀ j, Measurable (φ j)) ∧
      (∀ j x, ‖φ j x‖ ≤ C j) ∧
      Measurable (fun g => ∏ v ∈ t, f v (π v g)) ∧
      (∃ c : ℝ, ∀ g, ‖∏ v ∈ t, f v (π v g)‖ ≤ c) ∧
      (fun g => ∏ v ∈ t, f v (π v g)) ∘ p = (fun x => ∏ j, φ j (x.2 j)) ∧
      (∀ j, T (e (.inl j)) = ∫ x, φ j x ∂m (e (.inl j))) ∧
      (∀ n, T (e (.inr n)) = (m (e (.inr n))).real univ) ∧
      (∀ v ∉ t, T v = (m v).real univ) ∧
      (∀ v ∈ t, T v = ∫ x, f v x ∂m v) := by
  classical
  let b : ∀ v, X v →ᵇ ℝ := fun v => if v ∈ t then f v else 1
  let T := fun v => ∫ x, b v x ∂m v
  have hoff (v) (hv : v ∉ t) : T v = (m v).real univ := by
    simp only [T,b,if_neg hv,BoundedContinuousFunction.coe_one,Pi.one_apply,integral_const,
      smul_eq_mul,mul_one]
  refine ⟨fun j => ⇑(b (e (.inl j))),fun j => ‖b (e (.inl j))‖,T,
    fun j => (b (e (.inl j))).continuous.measurable,
    fun j x => (b (e (.inl j))).norm_coe_le_norm x,
    ?_,?_,?_,fun _ => rfl,fun n => hoff _ (ht n),hoff,?_⟩
  · exact Finset.measurable_prod (f := fun v g => f v (π v g)) t fun v _ =>
      (f v).continuous.measurable.comp (hm v)
  · refine ⟨∏ v ∈ t, ‖f v‖,fun g => ?_⟩
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun v _ => (f v).norm_coe_le_norm _
  · let k : D ↪ Ω := ⟨fun j => e (.inl j),fun _ _ h => Sum.inl.inj (e.injective h)⟩
    have hs : t ⊆ Finset.univ.map k := by
      intro v hv
      obtain ⟨j | n,rfl⟩ := e.surjective v
      · exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      · exact (ht n hv).elim
    funext x
    calc
      _ = ∏ v ∈ t, b v (π v (p x)) := Finset.prod_congr rfl fun v hv => by simp [b,hv]
      _ = ∏ v ∈ Finset.univ.map k, b v (π v (p x)) :=
        Finset.prod_subset hs fun v _ hv => by simp [b,hv]
      _ = ∏ j, b (e (.inl j)) (x.2 j) := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun j _ => congrArg (b (e (.inl j))) (hπ x j)
  · intro v hv
    simp only [T,b,if_pos hv]

end Manin
