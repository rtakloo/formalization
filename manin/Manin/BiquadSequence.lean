import Manin.BiquadBoundary
import Mathlib.Algebra.Group.TypeTags.Finite

/-! Example 9.3. The exact sequence of geometric units, boundary
divisors and the geometric Picard group in explicit coordinates.
A function on the four embeddings represents a character modulo
constants, and its chosen representative vanishes at zero. -/
namespace Manin
open Multiplicative

structure BiquadSequence (S P : Type*) [MulAction (Multiplicative BiquadFour) S]
    [AddCommGroup P] where
  L : S → (BiquadFour → ℤ) →+ ℤ
  π : (S → ℤ) →+ P
  act : BiquadFour → P →+ P
  onto : Function.Surjective π
  zero : ∀ z, π z = 0 ↔ ∃ b : BiquadFour → ℤ, b 0 = 0 ∧ ∀ s, L s b = z s
  inj : ∀ b d : BiquadFour → ℤ, b 0 = 0 → d 0 = 0 → (∀ s, L s b = L s d) → b = d
  equiv : ∀ s (g : BiquadFour) (b : BiquadFour → ℤ), b 0 = 0 →
    L s (fun x => b (x+g) - b g) = L ((ofAdd g)⁻¹ • s) b
  map : ∀ (g : BiquadFour) (z : S → ℤ),
    π (fun s => z ((ofAdd g)⁻¹ • s)) = act g (π z)

variable {S P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)

theorem biquad_action_zero (p : P) : D.act 0 p = p := by
  obtain ⟨z,rfl⟩ := D.onto p
  rw [← D.map]
  simp

theorem biquad_action_add (g h : BiquadFour) (p : P) :
    D.act (g+h) p = D.act g (D.act h p) := by
  obtain ⟨z,rfl⟩ := D.onto p
  rw [← D.map,← D.map,← D.map]
  change D.π (fun s => z ((ofAdd g * ofAdd h)⁻¹ • s)) = _
  simp only [mul_inv_rev,mul_smul]

abbrev BiquadPicardCrossed :=
  {f : BiquadFour → P // f 0 = 0 ∧ ∀ g h, f (g+h) = f g + D.act g (f h)}

noncomputable def biquadPicardClasses : Setoid (BiquadPicardCrossed D) where
  r f h := ∃ p : P, ∀ g, f.val g - h.val g = D.act g p - p
  iseqv := by
    constructor
    · exact fun f => ⟨0,fun g => by simp⟩
    · rintro f h ⟨p,hp⟩
      refine ⟨-p,fun g => ?_⟩
      rw [map_neg,← neg_sub (f.val g) (h.val g),hp]
      abel
    · rintro f h k ⟨p,hp⟩ ⟨q,hq⟩
      refine ⟨p+q,fun g => ?_⟩
      rw [map_add,← sub_add_sub_cancel (f.val g) (h.val g) (k.val g),hp,hq]
      abel

end Manin
