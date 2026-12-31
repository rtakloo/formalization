import Manin.TorusAverages
import Manin.TorusRemove
import Manin.TorusMotion

/-! Proposition 8.4. In product coordinates the inverse modulus and the
inverse height have a joint continuous ratio. Its exponential uses the
full boundary displacement, before projection. -/

namespace Manin

open MeasureTheory Filter Topology

variable {K A N V : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace A]
    [NormedAddCommGroup V] {Γ : Subgroup K} {j : K → ℝ} {c : K → N → N}
    {w : K × N → ℝ} {u : K × N → V} {ξ : K × N → A}
    {act : K × A → A} {F : K × A → V} {R : K × A → ℝ}

noncomputable def torusBase (z : Γ × N) : K × N := (z.1,z.2)

noncomputable def torusPoint (c : K → N → N) (k : K) (p : K × N) : K × N :=
  (p.1 * k,c k p.2)

omit [TopologicalSpace A] in
theorem torus_pair (Γ : Subgroup K)
    (he : ∀ᶠ k in 𝓝 (1 : K), ∀ p, u (torusPoint c k p) = u p + F (k,ξ p) ∧
      j k * w (torusPoint c k p) = w p * R (k,ξ p))
    (ha : ∀ k p, ξ (torusPoint c k p) = act (k,ξ p)) (φ : A → ℂ) (ψ : V → ℂ) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ (t : V) (z : Γ × N),
      (j k * w ((z.1 : K) * k,c k z.2)) •
        (φ (ξ ((z.1 : K) * k,c k z.2)) * ψ (u ((z.1 : K) * k,c k z.2) - t)) =
      torusPerturbed (w ∘ torusBase) (u ∘ torusBase) (ξ ∘ torusBase) act F R φ ψ t (z,k) := by
  filter_upwards [he] with k hk t z
  change (j k * w (torusPoint c k (torusBase z))) •
    (φ (ξ (torusPoint c k (torusBase z))) * ψ (u (torusPoint c k (torusBase z)) - t)) = _
  rw [(hk _).1,(hk _).2,ha,add_sub_right_comm,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  rfl

omit [TopologicalSpace A] in
theorem torus_pair_bound (Γ : Subgroup K)
    (he : ∀ᶠ k in 𝓝 (1 : K), ∀ p, u (torusPoint c k p) = u p + F (k,ξ p) ∧
      j k * w (torusPoint c k p) = w p * R (k,ξ p)) (b : V → ℝ) :
    ∀ᶠ k in 𝓝 (1 : K), ∀ (t : V) (z : Γ × N),
      (j k * w ((z.1 : K) * k,c k z.2)) • b (u ((z.1 : K) * k,c k z.2) - t) =
      torusMovingWeight (w ∘ torusBase) (u ∘ torusBase) (ξ ∘ torusBase) F R b t (z,k) := by
  filter_upwards [he] with k hk t z
  change (j k * w (torusPoint c k (torusBase z))) •
    b (u (torusPoint c k (torusBase z)) - t) = _
  rw [(hk _).1,(hk _).2,add_sub_right_comm,smul_eq_mul,mul_assoc]
  rfl

end Manin
