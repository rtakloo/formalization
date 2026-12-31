import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Complex.Circle
import Manin.Brauer
import Manin.TorusPair

/-! Conclusion in (S). On the points of the partial sum the compact
quotient coordinate is the identity. The evaluation diagram therefore
places every sample in the Brauer set. -/

namespace Manin
open Set

theorem relative_brauer {K N H L Z B E : Type*} [Group K] [CommGroup H]
    [TopologicalSpace H] {Γ : Subgroup K} {q : K → H × L} {a : K × N → H}
    {ξ : K × N → Z} {σ : E → (H →ₜ* Circle)} {ev : B → Z → ℂ}
    (p : B → E) (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hrel : ∀ y : K × N, (q y.1).1 = a y) (h1 : (q 1).1 = 1)
    (heval : ∀ b y, ev b (ξ y) = (σ (p b) (a y) : ℂ)) (z : Γ × N) :
    ξ (torusBase z) ∈ brauerSet ev := by
  intro b
  have he := hinv z.1 1
  change q ((z.1 : K) * 1) = q 1 at he
  rw [mul_one] at he
  rw [heval,← hrel]
  change (σ (p b) (q (z.1 : K)).1 : ℂ) = 1
  rw [he,h1,map_one]
  rfl

end Manin
