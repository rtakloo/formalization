import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-!
# The dyadic polynomial difference identity

The rising factorial polynomials form a monic polynomial basis.  In this basis,
the `(m - 1)`-st unit forward difference of a degree-`m` vector polynomial is
affine, with slope `m!` times its leading vector coefficient.  The paper uses
this identity for the degree-`m` logarithm of a unipotent element.  The
polynomial representation and the comparison with that logarithm are separate.
-/

namespace Manin

open Function Polynomial Finset

private noncomputable def rising (K : Type*) [Field K] (i : ℕ) (t : K) : K :=
  (ascPochhammer K i).eval t

private lemma rising_zero (K : Type*) [Field K] (t : K) : rising K 0 t = 1 := by
  simp [rising]

private lemma rising_one (K : Type*) [Field K] (t : K) : rising K 1 t = t := by
  simp [rising]

private lemma rising_diff (K : Type*) [Field K] (i : ℕ) :
    fwdDiff (1 : K) (rising K (i + 1)) =
      fun t : K => (i + 1 : K) * rising K i (t + 1) := by
  funext t
  have h := congrArg (fun P : K[X] => P.eval t)
    (ascPochhammer_succ_comp_X_add_one (S := K) i)
  have h' : rising K (i + 1) (t + 1) =
      rising K (i + 1) t + (i + 1 : K) * rising K i (t + 1) := by
    simpa [rising, eval_comp, nsmul_eq_mul] using h
  dsimp [fwdDiff]
  rw [h']
  ring

private lemma iter_shift {K V : Type*} [Field K] [AddCommGroup V]
    (f : K → V) (n : ℕ) :
    (fwdDiff (1 : K))^[n] (fun t => f (t + 1)) =
      fun t => ((fwdDiff (1 : K))^[n] f) (t + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      ext t
      simp [fwdDiff, add_assoc]

private lemma iter_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : K → K) (v : V) (n : ℕ) :
    (fwdDiff (1 : K))^[n] (fun t => f t • v) =
      fun t => ((fwdDiff (1 : K))^[n] f t) • v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      funext t
      simp [fwdDiff, sub_smul]

private lemma iter_mul {K : Type*} [Field K] (f : K → K) (c : K) (n : ℕ) :
    (fwdDiff (1 : K))^[n] (fun t => c * f t) =
      fun t => c * ((fwdDiff (1 : K))^[n] f t) := by
  simpa [smul_eq_mul, mul_comm] using iter_scalar f c n

private lemma rising_iter_const {K : Type*} [Field K] (i : ℕ) :
    (fwdDiff (1 : K))^[i] (rising K i) = fun _ => (i.factorial : K) := by
  induction i with
  | zero => funext t; simp [rising_zero]
  | succ i ih =>
      rw [iterate_succ_apply, rising_diff, iter_mul, iter_shift, ih]
      funext t
      simp [Nat.factorial_succ, mul_comm]

private lemma rising_iter_succ {K : Type*} [Field K] (i : ℕ) :
    (fwdDiff (1 : K))^[i] (rising K (i + 1)) =
      fun t => ((i + 1).factorial : K) * (t + i) := by
  induction i with
  | zero => funext t; simp [rising_one]
  | succ i ih =>
      rw [iterate_succ_apply, rising_diff, iter_mul, iter_shift, ih]
      funext t
      simp only [Function.comp_apply]
      simp only [Nat.factorial_succ]
      push_cast
      ring

private lemma iter_rising_pair_eq {K : Type*} [Field K] (i k : ℕ) (hik : i ≤ k)
    (t u : K) :
    ((fwdDiff (1 : K))^[k] (rising K i)) t =
      ((fwdDiff (1 : K))^[k] (rising K i)) u := by
  induction k, hik using Nat.le_induction generalizing t u with
  | base => simp [rising_iter_const]
  | succ k hik ih =>
      simp only [iterate_succ_apply']
      change ((fwdDiff (1 : K))^[k] (rising K i)) (t + 1) -
        ((fwdDiff (1 : K))^[k] (rising K i)) t =
        ((fwdDiff (1 : K))^[k] (rising K i)) (u + 1) -
          ((fwdDiff (1 : K))^[k] (rising K i)) u
      rw [ih (t + 1) (u + 1), ih t u]

/-- A vector polynomial written in the monic rising-factorial basis. -/
noncomputable def unitaryRisingVectorPolynomial {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (m : ℕ) (v : ℕ → V) (t : K) : V :=
  ∑ i ∈ range (m + 1), rising K i t • v i

/-- The ordinary power-basis vector polynomial. -/
noncomputable def unitaryPowerVectorPolynomial {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (m : ℕ) (v : ℕ → V) (t : K) : V :=
  ∑ i ∈ range (m + 1), t ^ i • v i

/-- The degree-`m` rising-factorial basis element has leading coefficient one.
Thus `v m` is the usual power-basis leading vector coefficient. -/
theorem unitary_rising_basis_monic {K : Type*} [Field K] (m : ℕ) :
    (ascPochhammer K m).Monic := monic_ascPochhammer K m

private lemma power_minus_rising_eval {K : Type*} [Field K] (n : ℕ) (t : K) :
    let q : K[X] := X ^ n - ascPochhammer K n
    t ^ n = rising K n t + ∑ i ∈ range n, q.coeff i * t ^ i := by
  let q : K[X] := X ^ n - ascPochhammer K n
  have hd : (X ^ n : K[X]).degree = (ascPochhammer K n).degree := by
    rw [degree_X_pow, degree_eq_natDegree (unitary_rising_basis_monic n).ne_zero,
      ascPochhammer_natDegree]
  have hqdeg : q.degree < (n : WithBot ℕ) := by
    unfold q
    convert degree_sub_lt hd (monic_X_pow n).ne_zero
      (by simpa only [Monic] using
        (monic_X_pow n).trans (unitary_rising_basis_monic n).symm) using 1
    rw [degree_X_pow]
  have hqeval : q.eval t = ∑ i ∈ range n, q.coeff i * t ^ i := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hq0).mpr hqdeg) t
  calc
    t ^ n = rising K n t + q.eval t := by simp [q, rising]
    _ = _ := by rw [hqeval]

/-- A power-basis polynomial admits a rising-factorial expansion with exactly
the same top vector coefficient. -/
theorem unitary_power_to_rising_exists {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (m : ℕ) (v : ℕ → V) :
    ∃ w : ℕ → V, w m = v m ∧
      unitaryPowerVectorPolynomial (K := K) m v =
        unitaryRisingVectorPolynomial (K := K) m w := by
  induction m generalizing v with
  | zero =>
      refine ⟨v, rfl, ?_⟩
      funext t
      simp [unitaryPowerVectorPolynomial, unitaryRisingVectorPolynomial, rising_zero]
  | succ m ih =>
      let q : K[X] := X ^ (m + 1) - ascPochhammer K (m + 1)
      let v' : ℕ → V := fun i => v i + q.coeff i • v (m + 1)
      obtain ⟨w', hw', hrep⟩ := ih v'
      let w : ℕ → V := fun i => if i = m + 1 then v (m + 1) else w' i
      refine ⟨w, by simp [w], ?_⟩
      funext t
      have hq : t ^ (m + 1) =
          rising K (m + 1) t + ∑ i ∈ range (m + 1), q.coeff i * t ^ i :=
        power_minus_rising_eval (m + 1) t
      have hqsmul : t ^ (m + 1) • v (m + 1) =
          rising K (m + 1) t • v (m + 1) +
            ∑ i ∈ range (m + 1), t ^ i • (q.coeff i • v (m + 1)) := by
        rw [hq, add_smul, Finset.sum_smul]
        congr 1
        apply sum_congr rfl
        intro i hi
        simp [mul_smul, mul_comm]
      have hwlow (i : ℕ) (hi : i ∈ range (m + 1)) : w i = w' i := by
        have him : i < m + 1 := mem_range.mp hi
        have hne : i ≠ m + 1 := by omega
        simp [w, hne]
      calc
        unitaryPowerVectorPolynomial (m + 1) v t =
            unitaryPowerVectorPolynomial m v' t +
              rising K (m + 1) t • v (m + 1) := by
          change (∑ i ∈ range ((m + 1) + 1), t ^ i • v i) =
            (∑ i ∈ range (m + 1), t ^ i • v' i) +
              rising K (m + 1) t • v (m + 1)
          rw [sum_range_succ]
          rw [hqsmul]
          simp only [v', smul_add, sum_add_distrib]
          abel
        _ = unitaryRisingVectorPolynomial m w' t +
              rising K (m + 1) t • v (m + 1) := by rw [hrep]
        _ = unitaryRisingVectorPolynomial (m + 1) w t := by
          change (∑ i ∈ range (m + 1), rising K i t • w' i) +
              rising K (m + 1) t • v (m + 1) =
            ∑ i ∈ range ((m + 1) + 1), rising K i t • w i
          conv_rhs => rw [sum_range_succ]
          rw [sum_congr rfl (fun i hi => congrArg (fun x => rising K i t • x) (hwlow i hi))]
          simp [w]

/-- The pointwise final difference identity, with the factorial scalar intact.
No characteristic-zero assumption is needed for the equality itself. -/
theorem unitary_dyadic_rising_polynomial_difference
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (m : ℕ) (hm : 0 < m) (v : ℕ → V) (t : K) :
    ((fwdDiff (1 : K))^[m - 1] (unitaryRisingVectorPolynomial m v)) t -
      ((fwdDiff (1 : K))^[m - 1] (unitaryRisingVectorPolynomial m v)) 0 =
      (((m.factorial : K) * t) • v m) := by
  let k := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm
  have hfun : unitaryRisingVectorPolynomial m v =
      (∑ i ∈ range m, fun u : K => rising K i u • v i) +
        (fun u : K => rising K m u • v m) := by
    ext u
    simp [unitaryRisingVectorPolynomial, sum_range_succ, Pi.add_apply]
  have hlow (i : ℕ) (hi : i ∈ range m) :
      ((fwdDiff (1 : K))^[k] (fun u : K => rising K i u • v i)) t =
        ((fwdDiff (1 : K))^[k] (fun u : K => rising K i u • v i)) 0 := by
    have hik : i ≤ k := by
      have him : i < m := mem_range.mp hi
      dsimp [k]
      omega
    simp only [iter_scalar]
    exact congrArg (fun c : K => c • v i) (iter_rising_pair_eq i k hik t 0)
  have hlow_sum :
      (∑ i ∈ range m,
        ((fwdDiff (1 : K))^[k] (fun u : K => rising K i u • v i)) t) =
      (∑ i ∈ range m,
        ((fwdDiff (1 : K))^[k] (fun u : K => rising K i u • v i)) 0) := by
    apply sum_congr rfl
    intro i hi
    exact hlow i hi
  have htop (u : K) :
      ((fwdDiff (1 : K))^[k] (rising K m)) u =
        (m.factorial : K) * (u + (k : K)) := by
    simpa only [hmk] using congrFun (rising_iter_succ (K := K) k) u
  have htop_pair :
      ((fwdDiff (1 : K))^[k] (fun u : K => rising K m u • v m)) t -
        ((fwdDiff (1 : K))^[k] (fun u : K => rising K m u • v m)) 0 =
        (((m.factorial : K) * t) • v m) := by
    simp only [iter_scalar, htop]
    rw [← sub_smul]
    congr 1
    ring
  change ((fwdDiff (1 : K))^[k] (unitaryRisingVectorPolynomial m v)) t -
      ((fwdDiff (1 : K))^[k] (unitaryRisingVectorPolynomial m v)) 0 = _
  rw [hfun, fwdDiff_iter_add, Pi.add_apply, Pi.add_apply,
    fwdDiff_iter_finset_sum, Finset.sum_apply, Finset.sum_apply]
  rw [hlow_sum]
  abel_nf at htop_pair ⊢
  exact htop_pair

/-- The paper's power-basis polynomial identity. The preceding triangular
conversion proves that the rising basis has the same top vector coefficient. -/
theorem unitary_dyadic_power_polynomial_difference
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (m : ℕ) (hm : 0 < m) (v : ℕ → V) (t : K) :
    ((fwdDiff (1 : K))^[m - 1] (unitaryPowerVectorPolynomial m v)) t -
      ((fwdDiff (1 : K))^[m - 1] (unitaryPowerVectorPolynomial m v)) 0 =
      (((m.factorial : K) * t) • v m) := by
  obtain ⟨w, hw, hrep⟩ := unitary_power_to_rising_exists (K := K) m v
  rw [hrep]
  simpa only [hw] using unitary_dyadic_rising_polynomial_difference m hm w t

end Manin
