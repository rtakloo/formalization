import QuadraticTwists.DiagonalMellin
import QuadraticTwists.DiffTraceLaurent
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The lifted pole of §21.1 is a logarithmic Dirichlet series

The diagonal model of §21.1 carries the factor `lift (stripped q T) b`,
the `b`-th member of the Laurent tower of `Z_q(1+z/T)`.  Here that factor
is identified, on the right half plane, with the Dirichlet series
`Σ_{(m,q)=1} (log m)^b m^(-1-z/T)` that the arithmetic diagonal produces.
The removal of the Euler factors at the primes dividing `q` is the sieve
of §5; only the ordinary Dirichlet series of the Riemann zeta function is
used, so nothing is assumed here.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalZeta
open Complex LSeries Filter Topology
open scoped Classical
open Arithmetic.DiagonalMellin QuadraticTwists.DiffTrace

/-- The sieve of §5 against an arbitrary value of the zeta series. -/
theorem sift_of {z W : ℂ} (hW : HasSum (LSeries.term 1 (1+z)) W)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    HasSum (sift S z) ((∏ p ∈ S, prime p z) * W) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,one_mul]
    exact hW.congr_fun fun n => by simp [sift,accepted]
  | @insert p S hn ih =>
    have hp := hs p (Finset.mem_insert_self p _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have h₁ := ih hs'
    let F := fun n => if p ∣ n then sift S z n else 0
    have hi : Function.Injective (fun n => p*n) :=
      fun m n h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have ho : ∀ n, n ∉ Set.range (fun t => p*t) → F n = 0 := by
      intro n hn'
      exact if_neg (fun ⟨t,h⟩ => hn' ⟨t,h.symm⟩)
    have h₂ : HasSum F ((p:ℂ)^(-1-z) * ((∏ q ∈ S, prime q z) * W)) := by
      apply (hi.hasSum_iff ho).mp
      apply (h₁.mul_left _).congr_fun
      intro n
      simp only [Function.comp_apply,F,dvd_mul_right,if_true,sift_mul hs' hp hn]
    rw [Finset.prod_insert hn,prime,sub_mul,one_mul,sub_mul,mul_assoc]
    apply (h₁.sub h₂).congr_fun
    intro n
    simp only [F,sift,accepted,Finset.forall_mem_insert]
    by_cases h : p ∣ n <;> simp [h]

/-- The Euler factors of `q` are stripped from the zeta series. -/
theorem principal_zeta (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 0 < z.re) :
    HasSum (LSeries.term (unitCoeff q) (1+z))
      (removed q z * riemannZeta (1+z)) := by
  have hre : 1 < (1+z).re := by simpa using hz
  have hz' := sift_of (LSeriesHasSum_one hre) q.primeFactors
    (fun _ h => (Nat.mem_primeFactors.mp h).1)
  apply hz'.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,sift]
  have he : accepted q.primeFactors n ↔ IsUnit (n : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    constructor
    · intro h
      by_contra hc
      obtain ⟨p,hp,hd,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (Nat.mem_primeFactors.mpr ⟨hp,hq',hq.ne'⟩) hd
    · intro h p hp hd
      have ht := Nat.mem_primeFactors.mp hp
      exact Nat.not_coprime_of_dvd_of_dvd ht.1.one_lt hd ht.2.1 h
  simp only [sift,LSeries.term_of_ne_zero hn,unitCoeff,Pi.one_apply,ite_div,zero_div]
  exact (if_congr he rfl rfl).symm

/-- The stripped zeta function of §21.1 is the series of the units. -/
theorem incomplete_eq (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 0 < z.re) :
    incomplete q (1+z) = LSeries (unitCoeff q) (1+z) := by
  have hp : ∀ p ∈ q.primeFactors,
      (1 - Complex.exp (-(Real.log p:ℂ)*(1+z))) = prime p z := by
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have hpos : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp'.pos
    have hcast : ((p:ℕ):ℂ) = ((p:ℝ):ℂ) := by push_cast; rfl
    have h0 : (((p:ℝ)):ℂ) ≠ 0 := by
      rw [← hcast]; exact Nat.cast_ne_zero.mpr hp'.ne_zero
    rw [prime,hcast,Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_log hpos.le]
    ring_nf
  rw [incomplete,Finset.prod_congr rfl hp,← removed,mul_comm,
    ← (principal_zeta q hq hz).tsum_eq]
  rfl

/-- The series of the units converges absolutely to the right of one. -/
theorem abscissa_le (q : ℕ) : abscissaOfAbsConv (unitCoeff q) ≤ 1 := by
  apply abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
  intro y hy
  apply LSeriesSummable_of_bounded_of_one_lt_re (m := 1)
  · intro n _
    unfold unitCoeff
    split <;> simp
  · simpa using EReal.coe_lt_coe_iff.mp hy

/-- **The lifted pole is the logarithmic Dirichlet series.**  Each step of
the Laurent tower differentiates the series once, which multiplies the
coefficients by `-log m/T`. -/
theorem pole_series {T : ℝ} (ht : 0 < T) (q : ℕ) (hq : 0 < q) (b : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv b (fun w => incomplete q (1+w/T)) z
      = (-1/(T:ℂ))^b * LSeries (logMul^[b] (unitCoeff q)) (1+z/T) := by
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hder : ∀ (g : ℕ → ℂ), abscissaOfAbsConv g ≤ 1 → ∀ w : ℂ, 0 < w.re →
      HasDerivAt (fun y : ℂ => LSeries g (1+y/T))
        (-LSeries (logMul g) (1+w/T) * (1/T)) w := by
    intro g hg w hw
    have hre : abscissaOfAbsConv g < (1+w/T).re := by
      refine lt_of_le_of_lt hg ?_
      have : (1+w/T).re = 1 + w.re/T := by
        simp [Complex.add_re,Complex.div_re,Complex.normSq_ofReal]
        field_simp
        ring
      rw [this]
      exact_mod_cast (by nlinarith [div_pos hw ht] : (1:ℝ) < 1 + w.re/T)
    have h₁ : HasDerivAt (fun y : ℂ => 1+y/T) (1/T) w := by
      simpa using ((hasDerivAt_id w).div_const (T:ℂ)).const_add 1
    exact (LSeries_hasDerivAt hre).comp w h₁
  induction b generalizing z with
  | zero =>
    simpa using incomplete_eq q hq (by simpa using div_pos hz (by exact_mod_cast ht) :
      0 < (z/T).re)
  | succ b ih =>
    have hev : (fun w => iteratedDeriv b (fun y => incomplete q (1+y/T)) w)
        =ᶠ[𝓝 z] fun w => (-1/(T:ℂ))^b * LSeries (logMul^[b] (unitCoeff q)) (1+w/T) := by
      filter_upwards [hopen.mem_nhds hz] with w hw using ih hw
    have habs : abscissaOfAbsConv (logMul^[b] (unitCoeff q)) ≤ 1 := by
      rw [absicssaOfAbsConv_logPowMul]
      exact abscissa_le q
    have hd := ((hder _ habs z hz).const_mul ((-1/(T:ℂ))^b)).deriv
    rw [iteratedDeriv_succ,hev.deriv_eq,hd,Function.iterate_succ',Function.comp_apply]
    field_simp
    ring

/-- Dividing by a constant commutes with iterated differentiation. -/
theorem iterated_div (F : ℂ → ℂ) (c : ℂ) (b : ℕ) (z : ℂ) :
    iteratedDeriv b (fun w => F w / c) z = iteratedDeriv b F z / c := by
  induction b generalizing z with
  | zero => simp
  | succ b ih =>
    have he : iteratedDeriv b (fun w => F w / c) = fun y => iteratedDeriv b F y / c :=
      funext ih
    rw [iteratedDeriv_succ,iteratedDeriv_succ,he,deriv_div_const]

/-- **The Laurent tower of §21.1 against the arithmetic diagonal.**  The
`b`-th member of the tower, divided by the pole of order `b+1`, is the
Dirichlet series of the `b`-th power of the logarithm over the residues
prime to the conductor. -/
theorem lifted_series {T : ℝ} (ht : 0 < T) (q : ℕ) (hq : 0 < q) (b : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    lift (stripped q T) b z / z^(b+1) =
      (1/(T:ℂ))^b * LSeries (logMul^[b] (unitCoeff q)) (1+z/T) /
        (Exceptions.PairEuler.cQ q.primeFactors * T) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : ((-1:ℂ))^b * ((-1:ℂ)/(T:ℂ))^b = (1/(T:ℂ))^b := by
    rw [← mul_pow]
    congr 1
    ring
  rw [lifted_pole ht q b hz0,iterated_div,pole_series ht q hq b hz,
    ← mul_div_assoc,← mul_assoc,h1]

end QuadraticTwists.Arithmetic.RankDiagonalZeta
