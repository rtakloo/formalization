import QuadraticTwists.LeadingSums

/-! # The complete finite estimates in §§3 and 7 -/
noncomputable section
namespace QuadraticTwists.Lattice
open Real Finset

/-- Coordinates are (x,m) with y=Qm−x. The box is determined by its
membership predicate. The same constant works for both signs. -/
theorem lemma_3_1 :
    ∃ B : ℝ, 0 < B ∧ ∀ {Q : ℤ} {K U V : ℝ}, 1 ≤ (Q:ℝ) → 2 ≤ K → 1 ≤ U → U ≤ V →
    V ≤ K^(2/3:ℝ)*(Q:ℝ)^(1/3:ℝ) →
    ∃ s : Finset Pt, (∀ p, p ∈ s ↔ InBox Q U V p) ∧
    ∀ {a b l : ℤ → ℂ}, bounded a → bounded b → bounded l →
    ∀ M : ℝ, M = K ∨ M = 2-K →
    ‖S s Q M a b l‖ ≤ B * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(3/4:ℝ) * √(log (2*U)) ∧
    ‖W s Q M a b l‖ ≤ B * K^(1/6:ℝ) * (Q:ℝ)^(-(2/3):ℝ) * (U*V)^(1/2:ℝ) * √(log (2*U)) := by
  obtain ⟨C,hc,cf⟩ := firstDerivative
  refine ⟨240*C,by linarith,?_⟩
  intro Q K U V hq hk hu hv h
  obtain ⟨s,d⟩ := box_exists hq hk hu hv
  exact ⟨s,d.box,fun ha hb hl _ sign => trilinear d differencing cf hc h ha hb hl sign⟩

end QuadraticTwists.Lattice

namespace QuadraticTwists.Scaled
open Arithmetic Poisson

/-- A single expansion on the whole signed integer domain (7.1).
Its coefficients may all be taken equal to one. For the support
assertion preceding (7.1) see support and covered. -/
theorem lemma_7_1 (D : Twist) {g : ℕ} [NeZero g] (hg : g ∈ D.q.divisors)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : ℤ × ℤ → ℕ × ℤ → ℤ → ℂ), Separation.Split n G ∧
      (n:ℝ) ≤ (4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * g * (D.q:ℝ)^ε ∧
    ∀ (A B : ℤ) (C : ℕ) [NeZero C] (L v : ℤ),
      IsCoprime (C:ℤ) ((D.q/g:ℕ):ℤ) → IsCoprime B (C:ℤ) →
      A*B+C*L=((D.q/g:ℕ):ℤ)^2*v →
      ((g*C:ℕ):ℂ) * D.q * P (g*C) (individual (Gauss.data D))
        (individual (Gauss.data D)) v (g*A) (g*B) = G (A,B) (C,L) v := by
  obtain ⟨a,d,ha,hd,S,hS,e,T,F,χ,hpow,hdg,haq,hg',hχ⟩ := primary D g hg
  have hpos : ∀ p ∈ S, 1 ≤ p := fun p hp => (hS ⟨p,hp⟩).out.pos
  have hq := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hg).1).symm
  exact full_separation (D := Gauss.data D) hq S hpos hg'
    (fun p : S => ZMod.card p.val) e T F χ hpow hdg haq hχ hε

end QuadraticTwists.Scaled
