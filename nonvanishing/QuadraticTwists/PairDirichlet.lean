import QuadraticTwists.PairEuler
import QuadraticTwists.RamifiedFactors
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Dirichlet series of F and its factorization (§20.3)

Manuscript TeX 3765–3795 (and §8, TeX 2438–2463). For a Dirichlet character ψ and
local entries α_p = F(p,1), α'_p = F(1,p), γ_p = F(p,p) with |·| ≤ C/p, and
Re s, Re v > 0:

  ∑_{d,e} F(d,e) d^{-s} e^{-v}
    = ζ(1+s) ζ(1+v) L(1+s+v,ψ) / (L(1+s,ψ) L(1+v,ψ)) · 𝒢(s,v),

where 𝒢(s,v) = ∏_p 𝒢_p is a convergent Euler product (`HasProd`) with

  𝒢_p = (1 + α_p x + α'_p y + γ_p xy) (1-x/p)(1-y/p)(1-bxy/p) / ((1-bx/p)(1-by/p)),

x = p^{-s}, y = p^{-v}, b = ψ(p) (`pair_factorization`). The double series converges
absolutely (`pairD_summable`), and the passage from finite to infinite products is the
`HasProd` statement itself (`PairEuler.pair_euler`).

`twist_entries` records the manuscript's local entries for two twists and
`gfac_types` matches each local factor of 𝒢 with `Gloc` (unramified), `fB`
(p dividing exactly one conductor), `fC` (common conductor prime) and `fD` (p ∈ P).
`local_entries` derives F(p,1), F(1,p), F(p,p) from the §8 moment functional.
-/

noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Nat Finset Complex

/-- n ↦ n^{-s} as a monoid hom. -/
def npow (s : ℂ) : ℕ →* ℂ where
  toFun n := (n:ℂ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    push_cast
    simpa using Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)

lemma npow_sqf (s : ℂ) {d : ℕ} (hd : Squarefree d) :
    (d:ℂ) ^ (-s) = ∏ p ∈ d.primeFactors, (p:ℂ) ^ (-s) := by
  have h := map_prod (npow s) (fun p => p) d.primeFactors
  simp only [Nat.prod_primeFactors_of_squarefree hd] at h
  exact h

lemma pf_filter_left {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (d*e).primeFactors.filter (· ∣ d) = d.primeFactors := by
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, hd, he, or_self,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, dvd_mul_of_dvd_left h e⟩, h⟩

lemma pf_filter_right {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (d*e).primeFactors.filter (· ∣ e) = e.primeFactors := by
  rw [mul_comm]; exact pf_filter_left he hd

/-- Absorbing d^{-s}e^{-v} into the local data. -/
theorem pairF_twist (α α' γ : ℕ → ℂ) (s v : ℂ) (d e : ℕ) :
    pairF α α' γ d e * (d:ℂ)^(-s) * (e:ℂ)^(-v) =
      pairF (fun p => α p * (p:ℂ)^(-s)) (fun p => α' p * (p:ℂ)^(-v))
        (fun p => γ p * ((p:ℂ)^(-s) * (p:ℂ)^(-v))) d e := by
  unfold pairF
  split_ifs with h
  · obtain ⟨hd, he⟩ := h
    rw [npow_sqf s hd, npow_sqf v he,
      ← pf_filter_left hd.ne_zero he.ne_zero, ← pf_filter_right hd.ne_zero he.ne_zero,
      prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpd : p ∣ d ∨ p ∣ e := (Nat.prime_of_mem_primeFactors hp).dvd_mul.mp
      (Nat.dvd_of_mem_primeFactors hp)
    unfold locw
    by_cases h1 : p ∣ d <;> by_cases h2 : p ∣ e <;> simp [h1, h2] at hpd ⊢ <;> ring_nf
  · simp

/-- Absolute convergence of ∑ F(d,e)d^{-s}e^{-v} for Re s, Re v > 0. -/
theorem pairD_summable {α α' γ : ℕ → ℂ} {C : ℝ}
    (hb : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ C/p ∧ ‖α' p‖ ≤ C/p ∧ ‖γ p‖ ≤ C/p)
    {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    Summable fun p : Nat.Primes => ‖α p * (p:ℂ)^(-s)‖ + ‖α' p * (p:ℂ)^(-v)‖ +
      ‖γ p * ((p:ℂ)^(-s) * (p:ℂ)^(-v))‖ := by
  set σ := min s.re v.re
  have hσ : 0 < σ := lt_min hs hv
  have hsum : Summable fun n : ℕ => (n:ℝ) ^ (-(1+σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsumP : Summable fun p : Nat.Primes => ((p:ℕ):ℝ) ^ (-(1+σ)) :=
    hsum.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun p => ?_) (hsumP.mul_left (3*|C|))
  have hp := p.2
  have hp1 : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℝ) < (p:ℕ) := by linarith
  have hn : ∀ w : ℂ, σ ≤ w.re → ‖((p:ℕ):ℂ)^(-w)‖ ≤ ((p:ℕ):ℝ)^(-σ) := by
    intro w hw
    rw [show ((p:ℕ):ℂ) = (((p:ℕ):ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
  have hns := hn s (min_le_left _ _)
  have hnv := hn v (min_le_right _ _)
  have h1 : ((p:ℕ):ℝ)^(-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
  have hpow : C/((p:ℕ):ℝ) * ((p:ℕ):ℝ)^(-σ) ≤ |C| * ((p:ℕ):ℝ)^(-(1+σ)) := by
    rw [show -(1+σ) = -1 + -σ by ring, Real.rpow_add hp0, Real.rpow_neg_one]
    have : C/((p:ℕ):ℝ) ≤ |C| * ((p:ℕ):ℝ)⁻¹ := by
      rw [div_eq_mul_inv]; gcongr; exact le_abs_self C
    calc C/((p:ℕ):ℝ) * ((p:ℕ):ℝ)^(-σ) ≤ |C| * ((p:ℕ):ℝ)⁻¹ * ((p:ℕ):ℝ)^(-σ) := by gcongr
      _ = _ := by ring
  obtain ⟨b1, b2, b3⟩ := hb p hp
  have nα := norm_nonneg (α p); have nα' := norm_nonneg (α' p); have nγ := norm_nonneg (γ p)
  simp only [norm_mul]
  have e1 : ‖α p‖ * ‖((p:ℕ):ℂ)^(-s)‖ ≤ C/((p:ℕ):ℝ) * ((p:ℕ):ℝ)^(-σ) :=
    mul_le_mul b1 hns (norm_nonneg _) (le_trans nα b1)
  have e2 : ‖α' p‖ * ‖((p:ℕ):ℂ)^(-v)‖ ≤ C/((p:ℕ):ℝ) * ((p:ℕ):ℝ)^(-σ) :=
    mul_le_mul b2 hnv (norm_nonneg _) (le_trans nα' b2)
  have e3 : ‖γ p‖ * (‖((p:ℕ):ℂ)^(-s)‖ * ‖((p:ℕ):ℂ)^(-v)‖) ≤ C/((p:ℕ):ℝ) * ((p:ℕ):ℝ)^(-σ) := by
    apply mul_le_mul b3 _ (by positivity) (le_trans nγ b3)
    calc ‖((p:ℕ):ℂ)^(-s)‖ * ‖((p:ℕ):ℂ)^(-v)‖ ≤ ((p:ℕ):ℝ)^(-σ) * 1 :=
          mul_le_mul hns (le_trans hnv h1) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  linarith

/-- HasProd of reciprocals. -/
lemma hasProd_inv {ι : Type*} {f : ι → ℂ} {a : ℂ} (h : HasProd f a) (ha : a ≠ 0) :
    HasProd (fun i => (f i)⁻¹) a⁻¹ := by
  unfold HasProd at h ⊢
  have := h.inv₀ ha
  simpa [Finset.prod_inv_distrib] using this

/-- The local factor of 𝒢 at p, with x = p^{-s}, y = p^{-v}, b = ψ(p). -/
def gfac (p : ℕ) (α α' γ b x y : ℂ) : ℂ :=
  (1 + α*x + α'*y + γ*(x*y)) * (1 - x/p) * (1 - y/p) * (1 - b*x*y/p) /
    ((1 - b*x/p) * (1 - b*y/p))

lemma cpow_shift {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (p:ℂ)^(-(1+s)) = (p:ℂ)^(-s) / p := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [neg_add, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  field_simp

/-- **The factorization of the F-series** (TeX 3786–3791 and 2450–2455). -/
theorem pair_factorization {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    {α α' γ : ℕ → ℂ} {C : ℝ}
    (hb : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ C/p ∧ ‖α' p‖ ≤ C/p ∧ ‖γ p‖ ≤ C/p)
    {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    ∃ G : ℂ, HasProd (fun p : Nat.Primes => gfac p (α p) (α' p) (γ p) (ψ p)
        ((p:ℂ)^(-s)) ((p:ℂ)^(-v))) G ∧
      ∑' x : ℕ × ℕ, pairF α α' γ x.1 x.2 * (x.1:ℂ)^(-s) * (x.2:ℂ)^(-v) =
        riemannZeta (1+s) * riemannZeta (1+v) * DirichletCharacter.LFunction ψ (1+s+v) /
          (DirichletCharacter.LFunction ψ (1+s) * DirichletCharacter.LFunction ψ (1+v)) * G := by
  have r1s : 1 < (1+s).re := by simp; linarith
  have r1v : 1 < (1+v).re := by simp; linarith
  have r1sv : 1 < (1+s+v).re := by simp; linarith
  -- the F-series Euler product
  have hE := pair_euler (fun p => α p * (p:ℂ)^(-s)) (fun p => α' p * (p:ℂ)^(-v))
    (fun p => γ p * ((p:ℂ)^(-s) * (p:ℂ)^(-v))) (pairD_summable hb hs hv)
  set S := ∑' x : ℕ × ℕ, pairF α α' γ x.1 x.2 * (x.1:ℂ)^(-s) * (x.2:ℂ)^(-v)
  have hS : (∑' x : ℕ × ℕ, pairF (fun p => α p * (p:ℂ)^(-s)) (fun p => α' p * (p:ℂ)^(-v))
        (fun p => γ p * ((p:ℂ)^(-s) * (p:ℂ)^(-v))) x.1 x.2) = S :=
    tsum_congr fun x => (pairF_twist α α' γ s v x.1 x.2).symm
  rw [hS] at hE
  have hZs := riemannZeta_eulerProduct_hasProd r1s
  have hZv := riemannZeta_eulerProduct_hasProd r1v
  have hLs := ψ.LSeries_eulerProduct_hasProd r1s
  have hLv := ψ.LSeries_eulerProduct_hasProd r1v
  have hLsv := ψ.LSeries_eulerProduct_hasProd r1sv
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ r1s] at hLs
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ r1v] at hLv
  rw [← DirichletCharacter.LFunction_eq_LSeries ψ r1sv] at hLsv
  have nZs := riemannZeta_ne_zero_of_one_lt_re r1s
  have nZv := riemannZeta_ne_zero_of_one_lt_re r1v
  have nLs := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)) r1s.le
  have nLv := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)) r1v.le
  have nLsv := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr (by
    intro h; have := congrArg Complex.re h; simp at this; linarith)) r1sv.le
  have hprod := (((hE.mul (hasProd_inv hZs nZs)).mul (hasProd_inv hZv nZv)).mul
    (hasProd_inv hLsv nLsv)).mul hLs |>.mul hLv
  set ZL := riemannZeta (1+s) * riemannZeta (1+v) * DirichletCharacter.LFunction ψ (1+s+v) /
    (DirichletCharacter.LFunction ψ (1+s) * DirichletCharacter.LFunction ψ (1+v))
  have hZL : ZL ≠ 0 := by
    simp only [ZL]; exact div_ne_zero (mul_ne_zero (mul_ne_zero nZs nZv) nLsv) (mul_ne_zero nLs nLv)
  refine ⟨S / ZL, ?_, by field_simp⟩
  convert hprod using 1
  · funext p
    have hp := p.2
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [inv_inv]
    rw [cpow_shift hp, cpow_shift hp, show (1+s+v) = 1 + (s+v) by ring, cpow_shift hp,
      show -(s+v) = -s + -v by ring, Complex.cpow_add _ _ hp0]
    simp only [gfac, div_eq_mul_inv, mul_inv]
    ring
  · simp only [ZL]; field_simp; ring

/-! ### The manuscript's local entries -/

open Polynomial in
/-- **Derivation of the local entries from §8** (TeX 2371–2383, 2438–2447, 3777–3784).
Let Λ be the local second-moment functional at p ∉ P (the integral against
ρ_{12,p}), normalized as in the manuscript by Λ(𝒰₀) = 1, Λ(𝒰₁) = a₁ + a₂ and
Λ(𝒰₂) = a₁² + a₁a₂ + a₂², where 𝒰₁ = t, 𝒰₂ = t² − 1 and a_i = χ_i(p)/√p.
With d_i(t) = (2 − χ_i(p)√p t)/(p−1) and χ_i(p)² = 1 (p ∤ q₁q₂), one gets
Λ(d₁) = Λ(d₂) = (1−e)/(p−1) and Λ(d₁d₂) = ((p−2)e+1)/(p−1)², e = χ₁(p)χ₂(p). -/
theorem local_entries {p : ℝ} (hp : 1 < p) {χ₁ χ₂ : ℝ} (h₁ : χ₁ = 1 ∨ χ₁ = -1)
    (h₂ : χ₂ = 1 ∨ χ₂ = -1)
    (Λ : ℝ[X] →ₗ[ℝ] ℝ) (h0 : Λ 1 = 1)
    (hU1 : Λ X = χ₁/√p + χ₂/√p)
    (hU2 : Λ (X^2 - 1) = (χ₁/√p)^2 + (χ₁/√p)*(χ₂/√p) + (χ₂/√p)^2) :
    let d : ℝ → ℝ[X] := fun χ => (2/(p-1)) • (1:ℝ[X]) - (χ*√p/(p-1)) • X
    Λ (d χ₁) = (1 - χ₁*χ₂)/(p-1) ∧ Λ (d χ₂) = (1 - χ₁*χ₂)/(p-1) ∧
      Λ (d χ₁ * d χ₂) = ((p-2)*(χ₁*χ₂) + 1)/(p-1)^2 := by
  intro d
  have hp1 : p - 1 ≠ 0 := by linarith
  have hs : √p ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hss : √p^2 = p := Real.sq_sqrt (by linarith)
  have hX2 : Λ (X^2) = 1 + ((χ₁/√p)^2 + (χ₁/√p)*(χ₂/√p) + (χ₂/√p)^2) := by
    have := hU2; rw [map_sub, h0] at this; linarith
  have hd : ∀ χ, Λ (d χ) = 2/(p-1) - χ*√p/(p-1) * (χ₁/√p + χ₂/√p) := by
    intro χ; simp only [d, map_sub, map_smul, smul_eq_mul, h0, hU1, mul_one]
  have hdd : d χ₁ * d χ₂ = ((2/(p-1))*(2/(p-1))) • (1:ℝ[X]) -
      ((2/(p-1))*(χ₂*√p/(p-1)) + (χ₁*√p/(p-1))*(2/(p-1))) • X +
      ((χ₁*√p/(p-1))*(χ₂*√p/(p-1))) • (X^2) := by
    simp only [d, sub_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, sq]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]; rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> field_simp <;> ring
  · rw [hd]; rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> field_simp <;> ring
  · rw [hdd]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, h0, hU1, hX2, mul_one]
    rw [div_pow, div_pow, hss]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> field_simp <;> ring_nf

open Polynomial in
/-- **The ramified entry** (TeX 3781–3783). If p | q_i, p ∤ q_j and p ∉ P, then
ψ(p) = 0, the law at p is R_{j,p} with Λ(𝒰₁) = a_j = χ_j(p)/√p, and the only
nonconstant entry is F(1,p) = Λ(d_j) = 1/(p−1). -/
theorem local_entry_ram {p : ℝ} (hp : 1 < p) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1)
    (Λ : ℝ[X] →ₗ[ℝ] ℝ) (h0 : Λ 1 = 1) (hU1 : Λ X = χ/√p) :
    Λ ((2/(p-1)) • (1:ℝ[X]) - (χ*√p/(p-1)) • X) = 1/(p-1) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hs : √p ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [map_sub, map_smul, smul_eq_mul, h0, hU1, mul_one]
  rcases hχ with rfl | rfl <;> field_simp <;> ring

/-- Local entries (F(p,1), F(1,p), F(p,p)) for the twists i, j at p (TeX 3771–3784):
unramified p: ((1−b)/(p−1), (1−b)/(p−1), ((p−2)b+1)/(p−1)²); p | q_i only, p ∉ P:
(0, 1/(p−1), 0); p | q_j only, p ∉ P: (1/(p−1), 0, 0); common conductor primes and
p ∈ P: only the constant. -/
def entries (qi qj : ℕ) (P : Finset ℕ) (b : ℂ) (p : ℕ) : ℂ × ℂ × ℂ :=
  if p ∈ P ∨ (p ∣ qi ∧ p ∣ qj) then (0, 0, 0)
  else if p ∣ qi then (0, 1/((p:ℂ) - 1), 0)
  else if p ∣ qj then (1/((p:ℂ) - 1), 0, 0)
  else (Ratio.F1 p b, Ratio.F1 p b, Ratio.F2 p b)

/-- **Matching the local factors of 𝒢** with `Gloc`, `fB`, `fC`, `fD`. Here b = ψ(p),
which vanishes at the conductor primes. -/
theorem gfac_types (qi qj : ℕ) (P : Finset ℕ) {p : ℕ} (b x y : ℂ)
    (hb : p ∣ qi * qj → b = 0) :
    let E := entries qi qj P b p
    gfac p E.1 E.2.1 E.2.2 b x y =
      if p ∈ P then Ratio.fD p b x y
      else if p ∣ qi ∧ p ∣ qj then Ratio.fC p x y
      else if p ∣ qi then Ratio.fB p x y
      else if p ∣ qj then Ratio.fB p y x
      else Ratio.Gloc p b x y := by
  intro E
  by_cases hP : p ∈ P
  · have hE : E = (0, 0, 0) := by simp [E, entries, hP]
    rw [hE, if_pos hP]; simp only [gfac, Ratio.fD]; push_cast; ring
  by_cases hc : p ∣ qi ∧ p ∣ qj
  · have h0 : b = 0 := hb (Nat.mul_dvd_mul hc.1 hc.2 |> dvd_trans ⟨p, rfl⟩)
    have hE : E = (0, 0, 0) := by simp [E, entries, hc]
    rw [hE, if_neg hP, if_pos hc, h0]; simp only [gfac, Ratio.fC]; push_cast; ring
  by_cases hi : p ∣ qi
  · have hj : ¬ p ∣ qj := fun h => hc ⟨hi, h⟩
    have h0 : b = 0 := hb (dvd_mul_of_dvd_left hi qj)
    have hE : E = (0, 1/((p:ℂ) - 1), 0) := by simp [E, entries, hP, hi, hj]
    rw [hE, if_neg hP, if_neg hc, if_pos hi, h0]; simp only [gfac, Ratio.fB]; push_cast; ring
  by_cases hj : p ∣ qj
  · have h0 : b = 0 := hb (dvd_mul_of_dvd_right hj qi)
    have hE : E = (1/((p:ℂ) - 1), 0, 0) := by simp [E, entries, hP, hi, hj]
    rw [hE, if_neg hP, if_neg hc, if_neg hi, if_pos hj, h0]; simp only [gfac, Ratio.fB]
    push_cast; ring
  · have hE : E = (Ratio.F1 p b, Ratio.F1 p b, Ratio.F2 p b) := by
      simp [E, entries, hP, hi, hj]
    rw [hE, if_neg hP, if_neg hc, if_neg hi, if_neg hj]
    simp only [gfac, Ratio.Gloc, Ratio.Eloc]; push_cast; ring

end QuadraticTwists.Exceptions.PairEuler
