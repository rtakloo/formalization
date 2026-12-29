import HilbertHarmonicAxisTranslate
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! §22, lines 5100–5107. The ramified classical translate law
for the additive realization of a Dirichlet twist, including p = 2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Function.Periodic
set_option maxHeartbeats 1000000

theorem harmonic_translate_off (p : ℕ) (hp : 0 < p) (n : ℕ) (hn : ¬p ∣ n) :
    ∑ j ∈ Finset.range p, qParam 1 ((j:ℂ)/p)^n = 0 := by
  let ξ := exp (2 * Real.pi * I / p)
  have hξ : IsPrimitiveRoot ξ p := Complex.isPrimitiveRoot_exp p hp.ne'
  have he (j : ℕ) : qParam 1 ((j:ℂ)/p)^n = (ξ^n)^j := by
    rw [← pow_mul, mul_comm n j, pow_mul]
    congr 1
    unfold qParam ξ
    rw [ofReal_one]
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (mt (hξ.pow_eq_one_iff_dvd n).mp hn))
  rw [geom_sum_mul, ← pow_mul, mul_comm n p, pow_mul, hξ.pow_eq_one, one_pow, sub_self]

theorem harmonic_twisted_U {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hs : ∀ z : ℂ, 0 < z.im →
      HasSum (fun n : ℕ => χ n * a n * qParam 1 z ^ n) (f z))
    (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : harmonicTranslateLaw f p 0 0 := by
  intro w hw
  have hu (j : ℕ) : HasSum
      (fun n : ℕ => (χ n * a n * qParam 1 (w/p)^n) * qParam 1 ((j:ℂ)/p)^n)
      (f ((w+j)/p)) := by
    have h : 0 < ((w+j)/p).im := by
      have hp' := hp.pos
      simp [Complex.div_im]
      positivity
    convert hs _ h using 1
    funext n
    have he : qParam 1 ((w+j)/p) = qParam 1 (w/p)*qParam 1 ((j:ℂ)/p) := by
      unfold qParam
      rw [← exp_add]
      congr 1
      ring
    rw [he,mul_pow,mul_assoc]
  have ht := hasSum_sum (s:=Finset.range p) (fun j _ => hu j)
  have hzero : χ p = 0 := χ.map_nonunit
    (fun h => (ZMod.isUnit_prime_iff_not_dvd hp).mp h hd)
  have hsum : ∑ j ∈ Finset.range p, f ((w+j)/p) = 0 := by
    apply ht.unique
    convert (hasSum_zero (β:=ℕ) (α:=ℂ)) using 1
    funext n
    rw [← Finset.mul_sum]
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      simp [Nat.cast_mul, map_mul, hzero]
    · simp [harmonic_translate_off p hp.pos n h]
  simp [hsum]

/-- The unnormalized Gauss translate sends a frequency n to the inverse
character at n times the same Gauss sum, including nonunits. -/
theorem harmonic_gauss_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ => a n * qParam 1 z ^ n) (f z))
    (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun n : ℕ => χ⁻¹ n * (gaussSum χ ZMod.stdAddChar * a n) * qParam 1 z ^ n)
      (∑ j : ZMod q, χ j * f (z + (j.val:ℂ)/q)) := by
  have hu (j : ZMod q) : HasSum
      (fun n : ℕ => χ j * (ZMod.stdAddChar.mulShift (n : ZMod q)) j *
        (a n * qParam 1 z ^ n)) (χ j * f (z + (j.val:ℂ)/q)) := by
    have h : 0 < (z + (j.val:ℂ)/q).im := by
      generalize j.val = k
      simpa [Complex.div_im] using hz
    convert (hs _ h).mul_left (χ j) using 1
    funext n
    have he : qParam 1 (z + (j.val:ℂ)/q)^n =
        (ZMod.stdAddChar.mulShift (n : ZMod q)) j * qParam 1 z ^ n := by
      have hh : (n : ZMod q) * j = ((n * j.val : ℕ) : ZMod q) := by simp
      rw [AddChar.mulShift_apply, hh, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
      unfold qParam
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      push_cast
      congr 1
      ring
    rw [he]
    ring
  convert hasSum_sum (s:=Finset.univ) (fun j _ => hu j) using 1
  funext n
  rw [← Finset.sum_mul, ← gaussSum, gaussSum_mulShift_of_isPrimitive _ hχ]
  ring

theorem harmonic_gauss_upper_U {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (f : ℂ → ℂ) (a : ℕ → ℂ)
    (hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n : ℕ => a n * qParam 1 z ^ n) (f z))
    (p : ℕ) (hp : p.Prime) (hd : p ∣ q) :
    harmonicTranslateLaw (fun z => ∑ j : ZMod q, χ j * f (z + (j.val:ℂ)/q)) p 0 0 :=
  harmonic_twisted_U χ⁻¹ _ (fun n => gaussSum χ ZMod.stdAddChar * a n)
    (harmonic_gauss_upper χ hχ f a hs) p hp hd

end QuadraticTwists.Hilbert.Hecke
