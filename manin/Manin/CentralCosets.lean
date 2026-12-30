import Mathlib.Algebra.Group.Hom.Defs

/-! §6.1. Right translations on a left quotient. The subgroup at one
level commutes with the ambient group modulo the next, and elements
of the rational lattice act trivially on the left. -/
namespace Manin

variable {B Z W H X : Type*} [Group B] [Group Z] [Group W]
    {p : B → X} {e : Z →* B} {j : W →* B} {q : Z → H}
    {T : B → X → X}

theorem right_normalizes (hT : ∀ g k x, T g (T k x) = T (k*g) x)
    (hn : ∀ w b, ∃ u, j w * b = b * j u) (b : B) (w : W) (x : X) :
    ∃ u, T b (T (j w) x) = T (j u) (T b x) := by
  obtain ⟨u,hu⟩ := hn w b
  exact ⟨u,by rw [hT,hu,hT]⟩

theorem central_action_commutes (hT : ∀ g k x, T g (T k x) = T (k*g) x)
    (hc : ∀ b z, ∃ u, b * e z = e z * b * j u) (b : B) (z : Z) (x : X) :
    ∃ u, T (e z) (T b x) = T (j u) (T b (T (e z) x)) := by
  obtain ⟨u,hu⟩ := hc b z
  exact ⟨u,by rw [hT,hu,hT b,hT]⟩

theorem central_coset_fiber (hp : Function.Surjective p)
    (hT : ∀ b a, T b (p a) = p (a*b))
    (hn : ∀ w b, ∃ u, j w * b = b * j u)
    (hc : ∀ b z, ∃ u, b * e z = e z * b * j u)
    (hker : ∀ z t, q z = q t → ∃ r : Z, (∀ b, p (e r * b) = p b) ∧
      ∃ w : W, e z = e r * e t * j w)
    (z t : Z) (he : q z = q t) (x : X) :
    ∃ w, T (e z) x = T (j w) (T (e t) x) := by
  obtain ⟨a,rfl⟩ := hp x
  obtain ⟨r,hr,w,hw⟩ := hker z t he
  obtain ⟨u,hu⟩ := hc a r
  obtain ⟨v,hv⟩ := hn u (e t)
  refine ⟨v*w,?_⟩
  rw [hT,hT,hT,hw,← mul_assoc,← mul_assoc,hu,mul_assoc (e r * a),hv,
    ← mul_assoc (e r * a),mul_assoc _ (j v),← map_mul,mul_assoc (e r) a,
    mul_assoc (e r),hr]

end Manin
