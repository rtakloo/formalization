import Manin.PlaceAsymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Real

/-! §7, equation (solmeas), and §8, Lemma 8.3 (v1 lines 2450–2465 and
2611–2647). The input is a smooth integral torus model with a primitivized
invariant top form at each good place. The reduction tubes are indexed by
the points of its special fiber. In the application the lattice basis is
that of the geometric character lattice, and the matrices represent the
unramified Frobenius action on that lattice, extended to real scalars.
The identification of these data with the geometric model is separate.

The finite-torus order input is Bitan, *The Discriminant of an Algebraic
Torus*, arXiv:1105.3938, Definition 2.7 and Theorem 2.8, p. 7, attributed
there to Voskresensky, Theorem 14.3/3. For an unramified splitting field
the character lattice is fixed by inertia. The source's order divided by
the residue cardinality to the power of the dimension equals the inverse
local Artin factor. We state the equivalent unscaled determinant formula
and prove the scaling below. The first-contact law is independent. -/

namespace Manin

open MeasureTheory IsDedekindDomain Asymptotics Filter
open scoped NumberField Function ENNReal

variable {J : Type} [Fintype J] [DecidableEq J] {A B : Type}
    [MeasurableSpace A] [Fintype B]

/-- For the integral locus, the absolute top form has mass `q⁻¹ ^ d`
on each residue tube. Here `B` is the set of special-fiber points. -/
def UnitaryTorusReduction (q : ℝ) (d : ℕ) (μ : Measure A) (U : Set A)
    (red : A → B) : Prop :=
  ∀ b, MeasurableSet (U ∩ red ⁻¹' {b}) ∧ μ (U ∩ red ⁻¹' {b}) ≠ ∞ ∧
    μ.real (U ∩ red ⁻¹' {b}) = q⁻¹ ^ d

/-- The finite-torus order theorem on the given special fiber and its
character lattice, using the same Frobenius as the local Artin factor. -/
def UnitaryTorusOrder (q : ℝ) (M : Matrix J J ℝ) (B : Type) [Fintype B] : Prop :=
  (Fintype.card B : ℝ) = (q • (1 : Matrix J J ℝ) - M).det

/-- The unramified Artin factor at one, in the prescribed basis. -/
noncomputable def unitaryTorusFactor (q : ℝ) (M : Matrix J J ℝ) : ℝ :=
  (1 - q⁻¹ • M).det⁻¹

/-- Dividing the finite order by the residue cardinality to the power of
the dimension gives the determinant of the normalized Frobenius factor. -/
theorem unitary_torus_order_scale {q : ℝ} {M : Matrix J J ℝ} (hq : 0 < q)
    (hord : UnitaryTorusOrder q M B) :
    (Fintype.card B : ℝ) * q⁻¹ ^ Fintype.card J = (1 - q⁻¹ • M).det := by
  unfold UnitaryTorusOrder at hord
  rw [hord, mul_comm, ← Matrix.det_smul, smul_sub, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]

/-- Count all integral reduction tubes before inserting the Artin factor. -/
theorem unitary_torus_form_mass {q : ℝ} {μ : Measure A} {U : Set A} {red : A → B}
    {M : Matrix J J ℝ} (hq : 0 < q)
    (hred : UnitaryTorusReduction q (Fintype.card J) μ U red)
    (hord : UnitaryTorusOrder q M B) :
    μ.real U = (1 - q⁻¹ • M).det := by
  let T (b : B) := U ∩ red ⁻¹' {b}
  have hU : (⋃ b, T b) = U := by
    ext a
    simp [T]
  have hd : Pairwise (Disjoint on T) := by
    intro b c hbc
    change Disjoint (T b) (T c)
    rw [Set.disjoint_left]
    exact fun _ hb hc ↦ hbc (hb.2.symm.trans hc.2)
  rw [← hU, measureReal_iUnion_fintype hd (fun b ↦ (hred b).1)
    (fun b ↦ (hred b).2.1)]
  simp only [T, fun b ↦ (hred b).2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact unitary_torus_order_scale hq hord

/-- The invariant differential on the integral torus must be multiplied
by the local Artin factor for its integral locus to have mass one. -/
theorem unitary_torus_reference_mass [Nonempty B] {q : ℝ} {μ : Measure A}
    {U : Set A} {red : A → B} {M : Matrix J J ℝ} (hq : 0 < q)
    (hred : UnitaryTorusReduction q (Fintype.card J) μ U red)
    (hord : UnitaryTorusOrder q M B) :
    0 < unitaryTorusFactor q M ∧
      (ENNReal.ofReal (unitaryTorusFactor q M) • μ).real U = 1 := by
  have hm := unitary_torus_form_mass hq hred hord
  have hp : 0 < (1 - q⁻¹ • M).det := by
    rw [← unitary_torus_order_scale hq hord]
    positivity
  have hf : 0 < unitaryTorusFactor q M := inv_pos.mpr hp
  refine ⟨hf, ?_⟩
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hf.le, hm]
  exact inv_mul_cancel₀ hp.ne'

/-- A bound for all remaining coefficients of the reverse characteristic
polynomial, also valid for dimension zero. -/
private theorem torus_trace_bound (M : Matrix J J ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ‖(1 - x • M).det - (1 - x * M.trace)‖ ≤ C * x ^ 2 := by
  let p := M.charpolyRev
  refine ⟨∑ k ∈ Finset.range p.natDegree, ‖p.coeff (k + 2)‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x hx h₁ ↦ ?_⟩
  have he : p.eval x = (1 - x • M).det := by
    rw [show p = M.charpolyRev from rfl, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij] <;> exact mul_comm _ _
  have hc : p.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Matrix.eval_charpolyRev
  have ht : p.coeff 1 = -M.trace := M.coeff_charpolyRev_eq_neg_trace
  rw [← he, Polynomial.eval_eq_sum_range' (n := p.natDegree + 2) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ', hc, ht, pow_zero, pow_one]
  rw [show (∑ k ∈ Finset.range p.natDegree, p.coeff (k + 2) * x ^ (k + 2)) +
      -M.trace * x + 1 * 1 - (1 - x * M.trace) =
      ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 2) * x ^ (k + 2) by ring]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx h₁ (by omega)) (norm_nonneg _)

variable {F : Type} [Field F] [NumberField F] {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {Γ : Type} [Fintype Γ] [Group Γ] (ρ : Γ →* Matrix J J ℝ) (fr : ℕ → Γ)

/-- The order error is quadratic uniformly in the finite splitting group.
At each place the linear term uses the trace of its own Frobenius. -/
theorem unitary_torus_trace_error {B : ℕ → Type} [∀ n, Fintype (B n)]
    (hord : ∀ n, UnitaryTorusOrder (placeNorm V n) (ρ (fr n)) (B n)) :
    (fun n ↦ (Fintype.card (B n) : ℝ) * (placeNorm V n)⁻¹ ^ Fintype.card J -
      (1 - (placeNorm V n)⁻¹ * (ρ (fr n)).trace)) =O[atTop]
        (fun n ↦ (placeNorm V n)⁻¹ ^ 2) := by
  choose C hC hb using fun g ↦ torus_trace_bound (ρ g)
  apply isBigO_of_le' (c := ∑ g, C g)
  intro n
  have hq := one_lt_placeNorm V n
  have hp := zero_lt_one.trans hq
  rw [unitary_torus_order_scale hp (hord n), Real.norm_of_nonneg (sq_nonneg _)]
  exact (hb (fr n) _ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ hq.le)).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun g _ ↦ hC g) (Finset.mem_univ (fr n))) (sq_nonneg _))

/-- Group the absolutely summable quadratic errors above each rational
prime. The sum is over the actual places in the injective enumeration,
including places of residue degree greater than one. -/
theorem unitary_torus_rational_groups (hV : Function.Injective V)
    {e : ℕ → ℝ} (he : e =O[atTop] (fun n ↦ (placeNorm V n)⁻¹ ^ 2)) :
    Summable (fun n ↦ ‖e n‖) ∧
    Summable (fun p : ℕ ↦ ∑' n : {n // rationalPrimeBelow (V n) = p}, ‖e n.val‖) ∧
    (∑' p : ℕ, ∑' n : {n // rationalPrimeBelow (V n) = p}, e n.val) = ∑' n, e n := by
  have hs := summable_of_isBigO_nat (summable_inv_placeNorm_sq hV) he
  let f := fun n ↦ rationalPrimeBelow (V n)
  exact ⟨hs.norm, (hs.norm.hasSum.tsum_fiberwise f).summable,
    (hs.hasSum.tsum_fiberwise f).tsum_eq⟩

/-- Even the sum of absolute errors over a rational prime has quadratic
decay, using the absolute degree of the base field as the fiber bound. -/
theorem unitary_torus_rational_error (hV : Function.Injective V)
    {e : ℕ → ℝ} (he : e =O[atTop] (fun n ↦ (placeNorm V n)⁻¹ ^ 2)) :
    ∃ C > 0, ∀ p : ℕ,
      (∑' n : {n // rationalPrimeBelow (V n) = p}, ‖e n.val‖) ≤ C * (p : ℝ)⁻¹ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_of_isBigO_nat_atTop he
  refine ⟨(Module.finrank ℚ F : ℝ) * C,
    mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hC, fun p ↦ ?_⟩
  let s := {n | rationalPrimeBelow (V n) = p}
  have hd : s.encard ≤ Module.finrank ℚ F := primeFiber_encard_le_finrank hV p
  letI : Fintype s := (Set.finite_of_encard_le_coe hd).fintype
  have hc : Fintype.card s ≤ Module.finrank ℚ F := by
    rw [Set.encard, ENat.card_eq_coe_fintype_card] at hd
    exact Nat.cast_le.mp hd
  change (∑' n : s, ‖e n.val‖) ≤ _
  rw [tsum_fintype, mul_assoc]
  calc
    _ ≤ ∑ _n : s, C * (p : ℝ)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hq := zero_lt_one.trans (one_lt_placeNorm V n.val)
      have hp : (p : ℝ) ≤ placeNorm V n.val := by
        rw [← show rationalPrimeBelow (V n.val) = p from n.property]
        exact rationalPrimeBelow_le_absNorm (V n.val)
      have hp' : 0 < (p : ℝ) := by
        rw [← show rationalPrimeBelow (V n.val) = p from n.property]
        exact Nat.cast_pos.mpr (rationalPrimeBelow_prime (V n.val)).pos
      specialize h (x := n.val) (pow_ne_zero _ (inv_ne_zero hq.ne'))
      rw [Real.norm_of_nonneg (sq_nonneg _)] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hq.le) ((inv_le_inv₀ hq hp').mpr hp) _) hC.le)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg hC.le (sq_nonneg _))

end Manin
