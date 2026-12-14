import QuadraticTwists.SaddleMellin
import QuadraticTwists.MobiusBox

/-! # Signed lattice coordinates for the leading dual sum -/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox SaddleSum Poisson Finset

def signed (s : Bool) (a : ℕ) : ℤ := if s then (a:ℤ) else -(a:ℤ)
def triple (g : ℕ) (s : Bool) (r : MobiusBox.Row) : Triple :=
  (g*r.2.1.1,(g:ℤ)*signed s r.1.1,(g:ℤ)*signed s r.1.2)

/-- Simultaneous finite separation for all lengths. The scalar allows the
fixed-period residue expansion to be used with the same lattice estimate. -/
def Factors {Q : ℕ} {D E : Primitive} (i : Period Q D) (j : Period Q E) (B : ℝ) : Prop :=
  ∀ g ∈ Q.divisors, ∀ s : Bool,
    ∃ (n : ℕ) (w : ℂ) (G : Pair → Pair → ℕ → ℂ),
      Separation.Split n G ∧ ‖w‖ * (n:ℝ) ≤ B * g ∧
      ∀ N : ℕ, ∀ r ∈ domain (Q/g) N, free (Q/g) r → primitive r →
        ((g*r.2.1.1:ℕ):ℂ) * Q * coefficient i j r.2.2 (triple g s r) =
          w * G r.1 r.2.1 r.2.2

@[simp]
theorem signed_abs (s : Bool) (a : ℕ) : (signed s a).natAbs = a := by
  cases s <;> simp [signed]

theorem x_triple (g : ℕ) (s : Bool) (r : MobiusBox.Row) :
    x (triple g s r) = g^2 * size r.1 := by
  simp only [x,triple,Int.natAbs_mul,signed_abs,Int.natAbs_natCast,size]
  ring

theorem y_triple {Q g N : ℕ} {r : MobiusBox.Row} (hd : g ∣ Q) (s : Bool) (hr : r ∈ domain (Q/g) N) :
    y (Q^2*r.2.2) (triple g s r) = g^2 * size r.2.1 := by
  rw [SaddleSum.y,x_triple,show Q^2*r.2.2 = g^2*(size r.1+size r.2.1) by
    rw [(mem_domain.mp hr).2.2.2.2,← mul_assoc,← mul_pow,Nat.mul_div_cancel' hd],
    mul_add,Nat.add_sub_cancel_left]

theorem sign_triple {g q N : ℕ} {r : MobiusBox.Row} (hg : 0 < g) (s : Bool) (hr : r ∈ domain q N) :
    signOf (triple g s r) = (if s then 1 else -1) := by
  have ha : 0 < r.1.1 := Nat.pos_of_mul_pos_right (mem_domain.mp hr).1
  have h : 0 < (g:ℤ)*r.1.1 := by positivity
  cases s <;> simp [signOf,triple,signed,h,h.le]

open Real

def bill (K C T l R B : ℝ) :=
  T * 2 * ((8*π / √(2*π*(K-1))) * B * (boxCount K * price K C T l R 1 1 * Aggregate.Z^2))

end QuadraticTwists.Scaled
