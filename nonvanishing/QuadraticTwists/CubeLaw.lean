import QuadraticTwists.CubeBasis
import QuadraticTwists.CubeEuler
import QuadraticTwists.VerticalTrace
import Mathlib.MeasureTheory.Integral.Pi

/-! # The two product laws on a fixed set of primes

The one-coordinate orthogonality of the Sato–Tate polynomials determines
the harmonic moments. Tilting by the product of the local Euler densities
recovers the square-index limit of the ordinary moments in §11.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open Finset MeasureTheory Sieve

theorem local_pow_product {P : Finset ℕ} {r : ℕ} (hr : LocalIndex P r) :
    (∏ p : ↥P, p.val ^ r.factorization p.val) = r := by
  have hs : r.primeFactors ⊆ P := by
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact hr.2 _ hp hd
  rw [prod_coe_sort P (fun p => p ^ r.factorization p)]
  refine Eq.trans (b := ∏ p ∈ r.primeFactors, p ^ r.factorization p)
    (Finset.prod_subset hs ?_).symm (Nat.factorization_prod_pow_eq_self hr.1.ne')
  intro p _ h
  have hz : r.factorization p = 0 := by
    by_contra hne
    exact h (by rw [← Nat.support_factorization,Finsupp.mem_support_iff]; exact hne)
  rw [hz,pow_zero]

theorem local_square_iff {P : Finset ℕ} {r : ℕ} (hr : LocalIndex P r) :
    IsSquare r ↔ ∀ p : ↥P, Even (r.factorization p.val) := by
  constructor
  · rintro ⟨m,hm⟩ p
    rw [hm,← sq,Nat.factorization_pow,two_smul,Finsupp.add_apply]
    exact ⟨_,rfl⟩
  · intro he
    choose e he' using (show ∀ p : ↥P, ∃ k, r.factorization p.val = k + k from he)
    refine ⟨∏ p : ↥P, p.val ^ e p, ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact (local_pow_product hr).symm.trans
      (Finset.prod_congr rfl (fun p _ => by rw [he' p,pow_add]))

theorem local_sqrt_product {P : Finset ℕ} {r : ℕ} (hr : LocalIndex P r) :
    (∏ p : ↥P, Real.sqrt p.val ^ r.factorization p.val) = Real.sqrt r := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg r)
    (Finset.prod_nonneg fun p _ => pow_nonneg (Real.sqrt_nonneg _) _)).mpr
  rw [← Finset.prod_pow]
  calc
    (r:ℝ) = ∏ p : ↥P, (p.val:ℝ) ^ r.factorization p.val := by
      exact_mod_cast (local_pow_product hr).symm
    _ = _ := Finset.prod_congr rfl fun p _ => by
      rw [← pow_mul,mul_comm, pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem local_target_product {P : Finset ℕ} {r : ℕ} (hr : LocalIndex P r) :
    (∏ p : ↥P, if Even (r.factorization p.val) then
      1 / Real.sqrt p.val ^ r.factorization p.val else 0) = target r := by
  unfold target
  by_cases hs : IsSquare r
  · rw [if_pos hs]
    have he := (local_square_iff hr).mp hs
    simp only [if_pos (he _),Finset.prod_div_distrib,Finset.prod_const_one,
      local_sqrt_product hr]
  · rw [if_neg hs]
    obtain ⟨p,hp⟩ := not_forall.mp (mt (local_square_iff hr).mpr hs)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

def cubeDensity (P : Finset ℕ) (x : Cube P) : ℝ :=
  ∏ p : ↥P, densityAt p.val (x p).val

theorem density_pos (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (x : Cube P) :
    0 < cubeDensity P x :=
  Finset.prod_pos fun p _ => densityAt_pos (hp _ p.property) (x p)

theorem density_continuous (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Continuous (cubeDensity P) :=
  continuous_finset_prod _ fun p _ =>
    (densityAt_continuous (hp _ p.property)).comp (continuous_apply p)

variable (μ : Measure (Set.Icc (-2:ℝ) 2)) [IsProbabilityMeasure μ]

theorem cube_integral_prod (P : Finset ℕ) (f : ↥P → Set.Icc (-2:ℝ) 2 → ℝ) :
    (∫ x : Cube P, ∏ p : ↥P, f p (x p) ∂(Measure.pi fun _ : ↥P => μ)) =
      ∏ p : ↥P, ∫ x, f p x ∂μ := by
  letI : MeasureSpace (Set.Icc (-2:ℝ) 2) := ⟨μ⟩
  letI : SigmaFinite (volume : Measure (Set.Icc (-2:ℝ) 2)) :=
    inferInstanceAs (SigmaFinite μ)
  exact integral_fintype_prod_eq_prod ↥P (E := fun _ => Set.Icc (-2:ℝ) 2) f

variable (ortho : ∀ m n : ℕ, (∫ x, Typical.U m x.val * Typical.U n x.val ∂μ) =
    if m = n then (1:ℝ) else 0)

include ortho in
theorem basis_integral (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r) :
    (∫ x : Cube P, basis r x ∂(Measure.pi fun _ : ↥P => μ)) =
      if r = 1 then (1:ℝ) else 0 := by
  have h (k : ℕ) : (∫ x, Typical.U k x.val ∂μ) = if k = 0 then (1:ℝ) else 0 := by
    simpa only [Typical.U,mul_one] using ortho k 0
  simp_rw [basis_product hr]
  rw [cube_integral_prod μ P (fun p x => Typical.U (r.factorization p.val) x.val)]
  by_cases ho : r = 1
  · simp [ho,h]
  rw [if_neg ho]
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd ho
  have hmem := hr.2 p hp' hd
  apply Finset.prod_eq_zero (Finset.mem_univ (⟨p,hmem⟩ : ↥P))
  rw [h,if_neg ((hp p hmem).factorization_pos_of_dvd hr.1.ne' hd).ne']

include ortho in
theorem basis_density_integral (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r) :
    (∫ x : Cube P, basis r x * cubeDensity P x ∂(Measure.pi fun _ : ↥P => μ)) =
      target r := by
  simp_rw [basis_product hr,cubeDensity,← Finset.prod_mul_distrib]
  rw [cube_integral_prod μ P (fun p x =>
    Typical.U (r.factorization p.val) x.val * densityAt p.val x.val)]
  refine Eq.trans ?_ (local_target_product hr)
  exact Finset.prod_congr rfl fun p _ =>
    density_integral μ ortho (hp _ p.property) _

include ortho in
theorem density_mass (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    (∫ x : Cube P, cubeDensity P x ∂(Measure.pi fun _ : ↥P => μ)) = 1 := by
  have h : LocalIndex P 1 := ⟨one_pos, fun p h hd =>
    (h.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩
  simpa only [basis_one,one_mul,target,if_pos (show IsSquare (1:ℕ) from ⟨1,rfl⟩),
    Nat.cast_one,Real.sqrt_one,div_one] using basis_density_integral μ ortho P hp h

end QuadraticTwists.Arithmetic.Transfer
