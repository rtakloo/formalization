import QuadraticTwists.FiniteBounds
import QuadraticTwists.ScaledTotal

/-! # The finite separation in the form used by the lattice estimate

Lemma 7.1 separates the Poisson coefficient on signed integer
coordinates. The lattice sum runs over rows of natural numbers with a
sign attached, so the two statements differ only by a reindexing.
-/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox Poisson Finset Real Arithmetic Arithmetic.TraceError
open SaddleSum (coefficient Triple)
open scoped Classical

/-- Signed products ignore the sign. -/
theorem signed_mul (s : Bool) (a b : ℕ) : signed s a * signed s b = ((a*b:ℕ):ℤ) := by
  cases s
  · show (-(a:ℤ))*(-(b:ℤ)) = ((a*b:ℕ):ℤ)
    push_cast; ring
  · show ((a:ℤ))*((b:ℤ)) = ((a*b:ℕ):ℤ)
    push_cast; ring

/-- Coprimality is insensitive to the sign. -/
theorem signed_coprime {s : Bool} {a c : ℕ} (h : a.Coprime c) :
    IsCoprime (signed s a) ((c:ℕ):ℤ) := by
  have h' : IsCoprime ((a:ℕ):ℤ) ((c:ℕ):ℤ) := Nat.isCoprime_iff_coprime.mpr h
  cases s
  · exact (show signed false a = -(a:ℤ) from rfl) ▸ h'.neg_left
  · exact (show signed true a = (a:ℤ) from rfl) ▸ h'

/-- **The separation of §7, as a hypothesis of the lattice estimate.** -/
theorem factors (D : Twist) {ε : ℝ} (hε : 0 < ε) :
    Factors (individual (Gauss.data D)) (individual (Gauss.data D))
      ((4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * (D.q:ℝ)^ε) := by
  intro g hg s
  haveI : NeZero g := ⟨(Nat.pos_of_mem_divisors hg).ne'⟩
  obtain ⟨n,G,hsplit,hn,hid⟩ := lemma_7_1 D hg hε
  refine ⟨n,1,fun p q v => G (signed s p.1,signed s p.2) (q.1,(q.2:ℤ)) (v:ℤ),
    hsplit.pull _ _ _, by rw [norm_one,one_mul]; exact hn.trans_eq (by ring), ?_⟩
  intro N r hr hfree hprim
  have hd := mem_domain.mp hr
  haveI : NeZero r.2.1.1 := ⟨(Nat.pos_of_mul_pos_right hd.2.1).ne'⟩
  have hgp := Nat.pos_of_mem_divisors hg
  have hcp := Nat.pos_of_mul_pos_right hd.2.1
  haveI : NeZero (triple g s r).1 := ⟨by
    show g*r.2.1.1 ≠ 0
    positivity⟩
  have heq : signed s r.1.1 * signed s r.1.2 + (r.2.1.1:ℤ)*(r.2.1.2:ℤ)
      = ((D.q/g:ℕ):ℤ)^2*(r.2.2:ℤ) := by
    have h2 := hd.2.2.2.2
    unfold size at h2
    rw [signed_mul]
    exact_mod_cast h2
  have := hid (signed s r.1.1) (signed s r.1.2) r.2.1.1 (r.2.1.2:ℤ) (r.2.2:ℤ)
    (Nat.isCoprime_iff_coprime.mpr hfree) (signed_coprime hprim) heq
  rw [SaddleSum.coefficient_eq (t := triple g s r),one_mul]
  exact this

end QuadraticTwists.Scaled
