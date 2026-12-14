import QuadraticTwists.Span
import QuadraticTwists.SemiPowers

/-! # The quotient action and cusp spectrum in Corollary 1.3

A plus form is represented by its Fourier expansion. The operators are
indexed by primes away from 2. We use only T⁺(9) for separation.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.PlusSpace
open Finset Sieve Transfer TraceError Real
open scoped Classical

structure System where
  V : Submodule ℂ (ℕ → ℂ)
  T : ℕ → V →ₗ[ℂ] V

namespace System
variable (S : System)

def c : S.V →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp S.V.subtype

/-- Normalize by the first nonzero Fourier coefficient. -/
def chosen (v : S.V) := ∃ n, v.val n = 1 ∧ ∀ m < n, v.val m = 0

def lines := {v : S.V // v ≠ 0 ∧ (if S.c v = 0 then S.chosen v else S.c v = 1) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ a : ℂ, S.T p v = a • v}

def cusp := {v : S.lines // S.c v.val = 0}

def amplitude (F : Population) := (3:ℝ)^((F.halfWeight:ℝ)-1/2)
def quotient (F : Population) : ℂ := 1 + 3^(2*F.halfWeight-1)

theorem scale_sq (F : Population) :
    (amplitude F)^2 = (3:ℝ)^(2*F.halfWeight-1) := by
  have hp := F.weight_pos
  rw [amplitude,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
    ← Real.rpow_natCast 3 (2*F.halfWeight-1),Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

theorem separated (F : Population) (x : ℝ) (hx : |x| ≤ 2) :
    quotient F ≠ ((amplitude F * x : ℝ) : ℂ) := by
  have ht : 1 < amplitude F := by
    have h : (1:ℝ) ≤ F.halfWeight := by exact_mod_cast F.weight_pos
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) (zero_le_one.trans ht.le)
  have hs := Plus.separated ht
  rw [scale_sq] at hs
  intro he
  have hr : 1 + (3:ℝ)^(2*F.halfWeight-1) = amplitude F*x := by
    apply Complex.ofReal_injective
    simpa [quotient] using he
  linarith

/-- Kohnen's cuspidal correspondence and intertwining at 3, the
Kohnen–Zagier formulas, and Su's constant coefficient formula.
Coordinates are the cuspidal basis coordinates extended linearly. -/
structure Data (R : Pair) where
  corr : Fin R.F.d ≃ S.cusp
  kz₁ : ∀ i, ∃ A : ℝ, 0 < A ∧
    ‖(corr i).val.val.val R.D₁.q‖^2 = A * central (Joint.first R) i
  kz₂ : ∀ i, ∃ A : ℝ, 0 < A ∧
    ‖(corr i).val.val.val R.D₂.q‖^2 = A * central (Joint.second R) i
  coord : Fin R.F.d → S.V →ₗ[ℂ] ℂ
  complete : ∀ v, S.c v = 0 → (∀ i, coord i v = 0) → v = 0
  hecke : ∀ v, S.c v = 0 → ∀ i, coord i (S.T 3 v) =
    ((amplitude R.F * eigen R.F i 3 : ℝ) : ℂ) * coord i v
  zero_term : ∀ v, S.c (S.T 3 v) =
    S.c v + 0 + 3^(2*R.F.halfWeight-1) * S.c v

variable {S} {R : Pair} (B : S.Data R) (D : Ramanujan)
include B D

theorem gap (v : S.V) (hc : S.c v = 0) (he : S.T 3 v = quotient R.F • v) : v = 0 := by
  apply B.complete v hc
  intro i
  have h := B.hecke v hc i
  rw [he,map_smul,smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (separated R.F _ (D _ i 3 (by decide)))

theorem outside (v w : S.lines) (hv : S.c v.val ≠ 0) (hw : S.c w.val ≠ 0) : v = w := by
  apply Subtype.ext
  exact Plus.unique_line S.c (S.T 3) (quotient R.F)
    (fun x => by rw [B.zero_term,quotient]; ring) (gap B D) _ _
    (by simpa [hv] using v.property.2.1) (by simpa [hw] using w.property.2.1)
    (v.property.2.2 3 (by decide) (by decide)) (w.property.2.2 3 (by decide) (by decide))

def encode (v : S.lines) : Option (Fin R.F.d) :=
  if hv : S.c v.val = 0 then some (B.corr.symm ⟨v,hv⟩) else none

theorem encode_injective : Function.Injective (encode B) := by
  intro v w h
  by_cases hv : S.c v.val = 0
  · by_cases hw : S.c w.val = 0
    · simp only [encode,dif_pos hv,dif_pos hw,Option.some.injEq] at h
      exact congrArg Subtype.val (B.corr.symm.injective h)
    · simp [encode,hv,hw] at h
  · by_cases hw : S.c w.val = 0
    · simp [encode,hv,hw] at h
    · exact outside B D v w hv hw

def finiteLines (B : S.Data R) (D : Ramanujan) : Fintype S.lines :=
  Fintype.ofInjective (encode B) (encode_injective B D)

end System
end QuadraticTwists.Arithmetic.PlusSpace
