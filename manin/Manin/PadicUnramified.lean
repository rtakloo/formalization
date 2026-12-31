import Manin.EtaleSeparated
import Mathlib.NumberTheory.Padics.RingHoms

/-! Lemma 6.3. Every integral regular function in an unramified chart
preserves all congruences on a single residue disk. -/
namespace Manin
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FormallyUnramified R A]

theorem padic_unramified_eval {f g : A →+* ℤ_[p]}
    (hr : ∀ a, PadicInt.toZMod (f a) = PadicInt.toZMod (g a))
    {S : Type*} [CommRing S] (π : ℤ_[p] →+* S)
    (h : ∀ x : R, π (f (algebraMap R A x)) = π (g (algebraMap R A x))) :
    ∀ a, π (f a) = π (g a) := by
  have hI (a : A) : f a - g a ∈ maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, hr, sub_self]
  have hk (x : R) : f (algebraMap R A x) - g (algebraMap R A x) ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  intro a
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  by_cases he : RingHom.ker π = ⊥
  · have hz : f = g := by
      apply unramified_fiber_injective (R := R) hI
      intro x
      have hx := hk x
      rwa [he, Ideal.mem_bot, sub_eq_zero] at hx
    rw [hz, sub_self]
    exact Ideal.zero_mem _
  obtain ⟨n,hn⟩ := PadicInt.ideal_eq_span_pow_p he
  rw [← Ideal.span_singleton_pow, ← PadicInt.maximalIdeal_eq_span_p] at hn
  rw [hn]
  exact formally_unramified_congr hI (fun x => hn ▸ hk x) a

end Manin
