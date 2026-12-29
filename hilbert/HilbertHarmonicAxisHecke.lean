import HilbertHarmonicAxisHolomorphic
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! §22, v1 lines 5090–5093. Classical Hecke comparison for the rational twist.
Use positive Fourier indices, so the first coefficient of the axis is at index zero
in the expansion of F671. The exponent k below is the weight minus one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Set
open scoped Topology
set_option maxHeartbeats 800000

def harmonicClassicalT (k p : ℕ) (b : ℕ → ℂ) (e : ℂ) : Prop :=
  ∀ m : ℕ, 0 < m →
    b (p*m) + (if p ∣ m then (p:ℂ)^k * b (m/p) else 0) = e * b m

variable {q k : ℕ} {χ : DirichletCharacter ℂ q} {c a eig : ℕ → ℂ}

/-- Twisting the ordinary T equation commutes with the second term precisely
because the quadratic character squares to one on a good prime. -/
theorem harmonic_classical_twist_T (hχ : χ.IsQuadratic)
    {p : ℕ} (hp : p.Prime) (hg : ¬ p ∣ q) {e : ℂ}
    (hc : harmonicClassicalT k p c e) (A : ℂ) :
    harmonicClassicalT k p (fun m => A * χ m * c m) (χ p * e) := by
  intro m hm
  have sq : χ p ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ (by decide : (2:ℕ) ≠ 0), hχ.sq_eq_one,
      MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).mpr hg)]
  have t := hc m hm
  dsimp only
  rw [Nat.cast_mul, map_mul]
  by_cases d : p ∣ m
  · rw [if_pos d] at t ⊢
    have h : χ p * χ m = χ (↑(m/p)) := by
      have hm' : χ m = χ p * χ (↑(m/p)) := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' d]
      rw [hm', ← mul_assoc, ← pow_two, sq, one_mul]
    rw [← h, eq_sub_of_add_eq t]
    ring
  · rw [if_neg d, add_zero] at t ⊢
    rw [t]
    ring

/-- Equality at one and the same local equations determine every positive
coefficient. At the bad primes the equation used is U_p = 0. -/
theorem harmonic_classical_unique {b : ℕ → ℂ}
    (one : a 1 = b 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      harmonicClassicalT k p a (eig p) ∧ harmonicClassicalT k p b (eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → ∀ m : ℕ, 0 < m →
      a (p*m) = 0 ∧ b (p*m) = 0) (n : ℕ) (hn : 0 < n) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact h.symm ▸ one
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    by_cases d : p ∣ q
    · obtain ⟨ha,hb⟩ := bad p hp d m hm
      exact ha.trans hb.symm
    obtain ⟨ha,hb⟩ := good p hp d
    have ta := ha m hm
    have tb := hb m hm
    rw [ih m lt hm] at ta
    by_cases hd : p ∣ m
    · rw [if_pos hd, ih _ (lt_of_le_of_lt (Nat.div_le_self m p) lt)
        (Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos)] at ta
      rw [if_pos hd] at tb
      exact add_right_cancel (ta.trans tb.symm)
    · rw [if_neg hd, add_zero] at ta tb
      exact ta.trans tb.symm


/-- Good eigenvalues are compared in classical weight normalization. No
division by the first coefficient or by a character value is required. -/
theorem harmonic_classical_twist_coeff (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      harmonicClassicalT k p c (eig p) ∧ harmonicClassicalT k p a (χ p * eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → ∀ m : ℕ, 0 < m → a (p*m) = 0)
    (n : ℕ) (hn : 0 < n) :
    a n = a 1 * χ n * c n := by
  refine harmonic_classical_unique (q:=q) (k:=k) (eig:=fun p => χ p * eig p)
    (b:=fun m => a 1 * χ m * c m) ?_ ?_ ?_ n hn
  · simp [hc]
  · intro p hp hg
    obtain ⟨h₁,h₂⟩ := good p hp hg
    exact ⟨h₂, harmonic_classical_twist_T hχ hp hg h₁ _⟩
  · intro p hp hd m hm
    refine ⟨bad p hp hd m hm, ?_⟩
    have zero : χ p = 0 := χ.map_nonunit
      (fun hu => (ZMod.isUnit_prime_iff_not_dvd hp).mp hu hd)
    simp [Nat.cast_mul, map_mul, zero]

/-- Positive indices in the classical T and U operators. -/
def harmonicAxisPositive (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  harmonicQCoefficient f (m-1)

variable {f L : ℂ → ℂ} {F : ℝ → ℂ} {r : ℕ} {N : ℝ} {e : ℂ}

/-- The classical Dirichlet series is specified only on a right half-plane.
Continue it with its original classical argument. The first coefficient
remains visible even if the chosen tensor has not yet been normalized. -/
theorem harmonic_classical_twist_axis
    (hχ : χ.IsQuadratic) (hc : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ q →
      harmonicClassicalT (2*r-1) p c (eig p) ∧
      harmonicClassicalT (2*r-1) p (harmonicAxisPositive f) (χ p * eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ q → ∀ m : ℕ, 0 < m →
      harmonicAxisPositive f (p*m) = 0)
    (hf : harmonicFourierAxis (harmonicQCoefficient f) F)
    (hn : 0 < N) (fr : harmonicFrickeAxis F N r e)
    (hL : Differentiable ℂ L) (B : ℝ)
    (dir : ∀ s : ℂ, B < s.re → HasSum
      (fun i : ℕ => χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^s) (L s)) :
    harmonicAxisContinuation F r =
      fun z => harmonicQCoefficient f 0 * L (z + ((r:ℂ)-1/2)) := by
  have ha : Differentiable ℂ (fun z : ℂ =>
      harmonicQCoefficient f 0 * L (z + ((r:ℂ)-1/2))) :=
    (hL.comp (differentiable_id.add_const _)).const_mul _
  have hb := harmonic_axis_entire hf hn fr
  let z₀ : ℂ := ↑(max B 1 + 2)
  have hz₀ : 1 < z₀.re := by
    simp only [z₀, Complex.ofReal_re]
    linarith [le_max_right B 1]
  have hu₀ : B < (z₀ + ((r:ℂ)-1/2)).re := by
    simp [z₀]
    linarith [le_max_left B 1, Nat.cast_nonneg (α:=ℝ) r]
  apply (hb.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (ha.differentiableOn.analyticOnNhd isOpen_univ) (z₀:=z₀)
  filter_upwards [(show ∀ᶠ z : ℂ in 𝓝 z₀, 1 < z.re from Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz₀)),
    (show ∀ᶠ z : ℂ in 𝓝 z₀, B < (z + ((r:ℂ)-1/2)).re from
      ((Complex.continuous_re.comp (continuous_id.add (continuous_const (y:=((r:ℂ)-1/2))))).continuousAt).eventually (lt_mem_nhds hu₀))] with z hz hu
  apply harmonic_axis_series hf hz
  have hs := (dir _ hu).mul_left (harmonicQCoefficient f 0)
  convert hs using 1
  funext i
  have coeff := harmonic_classical_twist_coeff hχ hc good bad (i+1) (Nat.succ_pos i)
  simp only [harmonicAxisPositive, Nat.add_sub_cancel] at coeff
  rw [coeff]
  ring

end QuadraticTwists.Hilbert.Hecke
