import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-! §24. Algebraic passage from local uniqueness to a single scalar
on restricted pure tensors. The predicate on local forms must describe
the class for which uniqueness is available. No uniqueness assertion
on the entire dual of the global representation is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped Classical

variable {I X : Type} {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [AddCommGroup X] [Module ℂ X]

def restrictedTuple (e x : ∀ i, V i) : Prop :=
  ∃ s : Finset I, ∀ i ∉ s, x i = e i

/-- Only the values of T on restricted tuples are constrained or used.
The global action is indexed here only by one-place unipotents. -/
structure WhittakerSlices (e : ∀ i, V i) (ℓ : ∀ i, V i →ₗ[ℂ] ℂ)
    (T : (∀ i, V i) → X) (W : X →ₗ[ℂ] ℂ) where
  B : I → Type
  χ : ∀ i, B i → ℂ
  act : ∀ i, B i → V i →ₗ[ℂ] V i
  globalAct : ∀ i, B i → X →ₗ[ℂ] X
  admissible : ∀ i, (V i →ₗ[ℂ] ℂ) → Prop
  normalized : ∀ i, ℓ i (e i) = 1
  local_admissible : ∀ i, admissible i (ℓ i)
  local_equivariant : ∀ i b z, ℓ i (act i b z) = χ i b * ℓ i z
  unique : ∀ i (f : V i →ₗ[ℂ] ℂ), admissible i f →
    (∀ b z, f (act i b z) = χ i b * f z) → ∃ c : ℂ, f = c • ℓ i
  ins : ∀ i x, restrictedTuple e x → V i →ₗ[ℂ] X
  insert_apply : ∀ i x hx z, ins i x hx z = T (Function.update x i z)
  slice_admissible : ∀ i x hx, admissible i (W.comp (ins i x hx))
  intertwine : ∀ i x hx b z, ins i x hx (act i b z) = globalAct i b (ins i x hx z)
  global_equivariant : ∀ i b u, W (globalAct i b u) = χ i b * W u

variable {e : ∀ i, V i} {ℓ : ∀ i, V i →ₗ[ℂ] ℂ}
    {T : (∀ i, V i) → X} {W : X →ₗ[ℂ] ℂ} (H : WhittakerSlices e ℓ T W)

theorem whittakerSlice_equivariant (i : I) (x : ∀ j, V j) (hx : restrictedTuple e x)
    (b : H.B i) (z : V i) :
    (W.comp (H.ins i x hx)) (H.act i b z) = H.χ i b * (W.comp (H.ins i x hx)) z := by
  rw [LinearMap.comp_apply,H.intertwine,H.global_equivariant,LinearMap.comp_apply]

include H

theorem whittakerSlice_replace (i : I) (x : ∀ j, V j) (hx : restrictedTuple e x) :
    W (T x) = W (T (Function.update x i (e i))) * ℓ i (x i) := by
  obtain ⟨c,hc⟩ := H.unique i _ (H.slice_admissible i x hx)
    (whittakerSlice_equivariant H i x hx)
  have h (z : V i) := LinearMap.congr_fun hc z
  simp only [LinearMap.comp_apply,H.insert_apply,LinearMap.smul_apply,smul_eq_mul] at h
  rw [h (e i),H.normalized,mul_one]
  simpa only [Function.update_eq_self] using h (x i)

theorem whittakerSlice_product (s : Finset I) (x : ∀ j, V j) (hx : ∀ i ∉ s, x i = e i) :
    W (T x) = W (T e) * ∏ i ∈ s, ℓ i (x i) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = e := funext fun i => hx i (by simp)
    rw [he,Finset.prod_empty,mul_one]
  | @insert i s hi ih =>
    let y := Function.update x i (e i)
    have hy (j : I) (hj : j ∉ s) : y j = e j := by
      by_cases h : j = i
      · subst j
        exact Function.update_self _ _ _
      rw [show y j = x j from Function.update_of_ne h _ _]
      exact hx j (by simp [h,hj])
    have he : (∏ j ∈ s, ℓ j (y j)) = ∏ j ∈ s, ℓ j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have h : j ≠ i := fun he => hi (he ▸ hj)
      rw [show y j = x j from Function.update_of_ne h _ _]
    rw [whittakerSlice_replace H i x ⟨insert i s,hx⟩,ih y hy,he,Finset.prod_insert hi,
      mul_assoc,mul_comm _ (ℓ i (x i))]

theorem whittakerSlice_finprod (x : ∀ i, V i) (hx : restrictedTuple e x) :
    W (T x) = W (T e) * ∏ᶠ i, ℓ i (x i) := by
  obtain ⟨s,hs⟩ := hx
  have ht : Function.mulSupport (fun i => ℓ i (x i)) ⊆ (s : Set I) := by
    intro i hi
    by_contra h
    exact hi ((congrArg (ℓ i) (hs i h)).trans (H.normalized i))
  rw [finprod_eq_prod_of_mulSupport_subset _ ht]
  exact whittakerSlice_product H s x hs

/-- Agreement at the normalized tensor determines agreement on the
algebraic span, even when both values at that tensor vanish. -/
theorem whittakerSlice_span {U : X →ₗ[ℂ] ℂ} (K : WhittakerSlices e ℓ T U)
    (h : W (T e) = U (T e)) {u : X}
    (hu : u ∈ Submodule.span ℂ (T '' {x | restrictedTuple e x})) : W u = U u := by
  refine LinearMap.eqOn_span (R:=ℂ) (f:=W) (g:=U) ?_ hu
  rintro _ ⟨x,hx,rfl⟩
  rw [whittakerSlice_finprod H x hx,whittakerSlice_finprod K x hx,h]

end QuadraticTwists.Hilbert.Hecke
