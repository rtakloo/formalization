import Manin.RelativeDegree
import Manin.RelativeFiber

/-! Lemma 9.1, Step 2. For the family f − c a^χ use m c for its
pole order truncated at zero. A constant on the identity fiber can
be cancelled only once. The weight and strict order drop are local
leading-form data. -/

namespace Manin

variable {T U K : Type*} [Group T] [Field K] [CharZero K]

theorem relative_correction (act : U → T → U) (π : U → T)
    (h1 : ∀ u, act u 1 = u) (hmul : ∀ u a b, act (act u a) b = act u (a*b))
    (hπ : ∀ u a, π (act u a) = π u * a) (χ : T →* K)
    (half : U → U) (m : K → ℕ) (F : K → U → K)
    (hne : ∀ c, 0 < m c → ∃ u, F c u ≠ 0)
    (hwt : ∀ c, 0 < m c → ∀ u b, F c (act u b) = χ b * F c u)
    (hdeg : ∀ c, 0 < m c → ∀ u, F c (half u) = (2 : K)^(m c) * F c u)
    (hdrop : ∀ c, 0 < m c → ∀ b, (∀ u, F c u = b * χ (π u)) → m (c+b) < m c) :
    ∃ c, m c ≤ m 0 ∧
      (0 < m c → ¬ ∃ b : K, ∀ z : {u // π u = 1}, F c z.val = b) := by
  classical
  have hfac (c : K) (hc : 0 < m c) (b : K)
      (hb : ∀ z : {u // π u = 1}, F c z.val = b) (u : U) :
      F c u = b * χ (π u) := by
    rw [relative_weight_factor act π h1 hmul hπ χ (hwt c hc) u, hb, mul_comm]
  by_cases h : 0 < m 0
  · by_cases hconst : ∃ b : K, ∀ z : {u // π u = 1}, F 0 z.val = b
    · obtain ⟨b,hb⟩ := hconst
      have hl := hdrop 0 h b (hfac 0 h b hb)
      refine ⟨0+b,Nat.le_of_lt hl,?_⟩
      rintro hm ⟨a,ha⟩
      exact (Nat.ne_of_lt hl) (relative_degree_unique half (hne _ hm) (hne _ h)
        (hfac _ hm a ha) (hfac _ h b hb) (hdeg _ hm) (hdeg _ h))
    · exact ⟨0,le_rfl,fun _ => hconst⟩
  · exact ⟨0,le_rfl,fun hp => (h hp).elim⟩

end Manin
