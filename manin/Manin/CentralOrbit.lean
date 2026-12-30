import Manin.StageInduction

/-! §6.1. Descent of an orbit to the compact quotient of one layer.
No action of that quotient on the entire space X is required. -/

namespace Manin
open Topology

variable {Z W G H X : Type*} [Group Z] [Group H] [TopologicalSpace H] [TopologicalSpace Z]
    [TopologicalSpace X] {R : Z → X → X} {A : W → X → X}
    {V : G → X → X} {q : Z →* H} {f : C(X,ℂ)} {S : Set G}

theorem exists_central_orbit (hc : Continuous (Function.uncurry R))
    (hr : ∀ x, R 1 x = x) (hmul : ∀ z t x, R t (R z x) = R (z*t) x)
    (hq : IsQuotientMap q)
    (hs : ∀ z t, q z = q t → ∀ x, ∃ w, R z x = A w (R t x))
    (hn : ∀ z w x, ∃ u, R z (A w x) = A u (R z x))
    (hcomm : ∀ z g x, ∃ u, R z (V g x) = A u (V g (R z x)))
    (hf : f ∈ stageInvariant A) (hfix : ∀ g ∈ S, ∀ x, f (V g x) = f x) :
    ∃ Φ : H → C(X,ℂ), Continuous Φ ∧ Φ 1 = f ∧
      (∀ z h x, Φ h (R z x) = Φ (q z * h) x) ∧
      (∀ h w x, Φ h (A w x) = Φ h x) ∧
      (∀ h g, g ∈ S → ∀ x, Φ h (V g x) = Φ h x) := by
  let F : C(Z,C(X,ℂ)) := (f.comp ⟨Function.uncurry R,hc⟩).curry
  choose s hsec using hq.surjective
  let Φ : H → C(X,ℂ) := fun h => F (s h)
  have he (z) : Φ (q z) = F z := by
    ext x
    change f (R (s (q z)) x) = f (R z x)
    obtain ⟨w,h⟩ := hs (s (q z)) z (hsec (q z)) x
    rw [h]
    exact hf w _
  refine ⟨Φ,hq.continuous_iff.mpr ?_,?_,?_,?_,?_⟩
  · rw [show Φ ∘ q = ⇑F from funext he]
    exact F.continuous
  · rw [← map_one q, he]
    ext x
    exact congrArg f (hr x)
  · intro z h x
    obtain ⟨t,rfl⟩ := hq.surjective h
    rw [← map_mul, he, he]
    exact congrArg f (hmul z t x)
  · intro h w x
    obtain ⟨u,hu⟩ := hn (s h) w x
    exact (congrArg f hu).trans (hf u _)
  · intro h g hg x
    obtain ⟨u,hu⟩ := hcomm (s h) g x
    exact (congrArg f hu).trans ((hf u _).trans (hfix g hg _))

end Manin
