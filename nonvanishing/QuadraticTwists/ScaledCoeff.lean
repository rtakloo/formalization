import QuadraticTwists.Scaled
import Mathlib.Algebra.Field.ZMod

/-! # Character costs on the scaled positive lattice

The integer factors in the CRT and fixed-period identities are pulled
back to the two signed copies of the positive domain.  The identities
hold on every admissible row, including zero coefficients.
-/
noncomputable section
namespace QuadraticTwists.Scaled
open MobiusBox SaddleSum Poisson Finset Separation Separation.CRT CommonPeriod

/-- Primary components of a quadratic character. Here a is the dyadic
conductor, d its part in g, and S consists of the odd primes in g.
The other odd primes are collected in F. -/
def Primary (D : Primitive) : Prop :=
  ∀ g ∈ D.q.divisors, ∃ (a d : ℕ) (_ : NeZero a) (_ : NeZero d)
    (S : Finset ℕ) (hS : ∀ p : S, Fact p.val.Prime)
    (_ : ZMod g ≃+* ZMod d × (∀ p : S, ZMod p.val))
    (T : Two a d) (F : Extra ↑(D.q/g)),
    letI := hS
    ∃ χ : ∀ p : S, Quad (ZMod p.val),
    (∃ α : ℕ, a = 2^α) ∧ d ∣ g ∧ (a:ℤ) ∣ ((D.q/g:ℕ):ℤ)*d ∧
    (∏ p ∈ S, p) ≤ g ∧ CharacterProduct D.χ T F χ

variable {Q q N g : ℕ} {D E : Primitive} {r : MobiusBox.Row}

/-- Both signs preserve the constraint and the coprimality conditions. -/
def signedDatum (s : Bool) (hr : r ∈ domain q N) (hf : free q r) (hp : primitive r) :
    Datum q where
  A := signed s r.1.1
  B := signed s r.1.2
  C := r.2.1.1
  L := r.2.1.2
  v := r.2.2
  nz := ⟨(Nat.pos_of_mul_pos_right (mem_domain.mp hr).2.1).ne'⟩
  hq := Nat.Coprime.isCoprime hf
  hb := by
    have h := Nat.Coprime.isCoprime hp
    cases s
    · exact h.neg_left
    · exact h
  he := by
    have h := (mem_domain.mp hr).2.2.2.2
    unfold size at h
    cases s <;> simp only [signed,Bool.false_eq_true,↓reduceIte,neg_mul_neg] <;> exact_mod_cast h

theorem signed_coeff [NeZero g] (i : Period Q D) (j : Period Q E)
    (s : Bool) (hr : r ∈ domain q N) (hf : free q r) (hp : primitive r) :
    ((g*r.2.1.1:ℕ):ℂ) * Q * coefficient i j r.2.2 (triple g s r) =
    (signedDatum s hr hf hp).coeff g i j := by
  letI : NeZero r.2.1.1 := (signedDatum s hr hf hp).nz
  letI : NeZero (triple g s r).1 := inferInstanceAs (NeZero (g*r.2.1.1))
  rw [coefficient_eq]
  rfl

/-- The fixed common period costs at most Q³ terms with scalar Q². -/
theorem mixed_factors (i : Period Q D) (j : Period Q E) : Factors i j ((Q:ℝ)^5) := by
  intro g hg s
  have hgp := Nat.pos_of_mem_divisors hg
  obtain ⟨hd,hQ⟩ := Nat.mem_divisors.mp hg
  letI : NeZero Q := ⟨hQ⟩
  letI : NeZero g := ⟨hgp.ne'⟩
  have he : (Q:ℤ) = (g:ℤ) * ((Q/g:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
  obtain ⟨G,hG,hval⟩ := Datum.separated i j he
  refine ⟨Q^3,(Q:ℂ)^2,_,hG.pull
    (fun z : Pair => (signed s z.1,signed s z.2))
    (fun z : Pair => (z.1,(z.2:ℤ))) (fun v : ℕ => (v:ℤ)),?_,?_⟩
  · rw [norm_pow, Complex.norm_natCast, Nat.cast_pow, ← pow_add]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hgp)
  intro N r hr hf hp
  rw [signed_coeff i j s hr hf hp]
  exact hval (signedDatum s hr hf hp)

/-- In the square case the primary calculation saves all but g times
a subpower of the conductor, uniformly across the positive domain. -/
theorem square_factors (hD : Primary D) {ε : ℝ} (hε : 0 < ε) :
    Factors (individual D) (individual D) ((4096 * 4^⌈(4:ℝ)^ε⁻¹⌉₊) * (D.q:ℝ)^ε) := by
  intro g hg s
  letI : NeZero g := ⟨(Nat.pos_of_mem_divisors hg).ne'⟩
  obtain ⟨a,d,ha,hd,S,hS,e,T,F,χ,hpow,hdg,haq,hg',hχ⟩ := hD g hg
  have hpos : ∀ p ∈ S, 1 ≤ p := fun p hp => (hS ⟨p,hp⟩).out.pos
  have hq := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hg).1).symm
  obtain ⟨n,G,hG,hn,hval⟩ := full_separation hq S hpos hg'
    (fun p : S => ZMod.card p.val) e T F χ hpow hdg haq hχ hε
  refine ⟨n,1,_,hG.pull
    (fun z : Pair => (signed s z.1,signed s z.2))
    (fun z : Pair => (z.1,(z.2:ℤ))) (fun v : ℕ => (v:ℤ)),?_,?_⟩
  · rw [norm_one,one_mul,mul_right_comm]
    exact hn
  intro N r hr hf hp
  rw [signed_coeff _ _ s hr hf hp,one_mul]
  let x := signedDatum s hr hf hp
  letI : NeZero x.C := x.nz
  exact hval x.A x.B x.C x.L x.v x.hq x.hb x.he

end QuadraticTwists.Scaled
