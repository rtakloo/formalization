import Manin.UnitaryContactVariation
import Manin.PrimeSummability
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Indicator

/-! §35, v1 lines 7910–7923. Expand the replacement about the original
masses so every complementary product uses the original measure. The same
test on tag tuples represents both products by the common conditional laws.
The complementary bound must be uniform in the changed set and its tags.
For a family of finite sets, the same constants must work for every set.
Passing from these finite products to the measured exhaustion is separate. -/

namespace Manin

open Finset

variable {F : Finset ℕ} {A : ↥F → Type*} [∀ p, Fintype (A p)]

/-- The test is the conditional mean for the given tuple of tags. -/
noncomputable def unitaryContactTest (m : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ) : ℂ :=
  ∑ x, (↑(∏ p, m p (x p)) : ℂ) * f x

/-- A single term of the expansion. On the changed primes we use the signed
difference, while the other primes still have the original masses. -/
noncomputable def unitaryContactTerm (m n : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ)
    (D : Finset ↥F) : ℂ :=
  ∑ x, (↑((∏ p ∈ D, (n p (x p) - m p (x p))) * ∏ p ∈ Dᶜ, m p (x p)) : ℂ) * f x

/-- The empty set gives the original test, including when there are no primes. -/
theorem unitary_contact_expansion (m n : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ) :
    unitaryContactTest n f - unitaryContactTest m f =
      ∑ D ∈ (univ : Finset ↥F).powerset.erase ∅, unitaryContactTerm m n f D := by
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset (univ : Finset ↥F)))]
  have h : ∑ D ∈ (univ : Finset ↥F).powerset, unitaryContactTerm m n f D =
      unitaryContactTest n f := by
    unfold unitaryContactTerm unitaryContactTest
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_mul, ← Complex.ofReal_sum]
    apply congrArg (· * f x)
    apply congrArg Complex.ofReal
    simpa only [sub_add_cancel, compl_eq_univ_sdiff] using
      (Finset.prod_add (fun p ↦ n p (x p) - m p (x p)) (fun p ↦ m p (x p)) univ).symm
  rw [h]
  simp [unitaryContactTerm, unitaryContactTest]

/-- With the tags on D fixed, take the absolute test on the remaining
coordinates. The geometric comparison must supply this bound for all D. -/
def UnitaryContactBox (m : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ) (M : ℝ) : Prop :=
  ∀ D : Finset ↥F, D.Nonempty → ∀ a : ∀ p : ↥D, A p,
    ∑ b : ∀ p : {p // p ∉ D}, A p, (∏ p : {p // p ∉ D}, m p (b p)) *
      ‖f ((Equiv.piEquivPiSubtypeProd (· ∈ D) A).symm (a, b))‖ ≤ M

/-- Fix the changed tags first, then take the product of the local variation sums. -/
theorem unitary_contact_term_bound (m n : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ)
    {M : ℝ} (hm : ∀ p x, 0 ≤ m p x) (hb : UnitaryContactBox m f M)
    (D : Finset ↥F) (hD : D.Nonempty) :
    ‖unitaryContactTerm m n f D‖ ≤ M * ∏ p ∈ D, ∑ x, |n p x - m p x| := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ D) A
  let w := fun (a : ∀ p : ↥D, A p) ↦ ∏ p : ↥D, |n p (a p) - m p (a p)|
  have hw : ∑ a, w a = ∏ p ∈ D, ∑ x, |n p x - m p x| := by
    rw [← D.prod_coe_sort (fun p ↦ ∑ x, |n p x - m p x|)]
    exact (Fintype.prod_sum (fun (p : ↥D) (x : A p) ↦ |n p x - m p x|)).symm
  unfold unitaryContactTerm
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, ← hw, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm M]
  have ha0 : 0 ≤ w a := prod_nonneg fun _ _ ↦ abs_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb D hD a) ha0)
  rw [mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  let x := e.symm (a, b)
  have ha (p : ↥D) : x p = a p := congrFun (congrArg Prod.fst (e.apply_symm_apply (a, b))) p
  have hc (p : {p // p ∉ D}) : x p = b p :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (a, b))) p
  change ‖(↑((∏ p ∈ D, (n p (x p) - m p (x p))) * ∏ p ∈ Dᶜ, m p (x p)) : ℂ) *
    f x‖ ≤ w a * ((∏ p : {p // p ∉ D}, m p (b p)) * ‖f x‖)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (prod_nonneg fun p _ ↦ hm p (x p)), ← mul_assoc,
    ← D.prod_coe_sort (fun p ↦ n p (x p) - m p (x p)),
    prod_subtype Dᶜ (p := fun p ↦ p ∉ D) (F := inferInstance) (by simp)
      (fun p ↦ m p (x p)), abs_prod]
  simp only [ha, hc, w, mul_assoc, le_refl]

/-- Sum only over nonempty changed sets. No upper bound on the total mass
of the individual original factors is needed. -/
theorem unitary_contact_product_bound (m n : ∀ p, A p → ℝ) (f : (∀ p, A p) → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ p x, 0 ≤ m p x) (hb : UnitaryContactBox m f M)
    (r : ↥F → ℝ) (hr : ∀ p, ∑ x, |n p x - m p x| ≤ r p) :
    ‖unitaryContactTest n f - unitaryContactTest m f‖ ≤
      M * ((∏ p, (1 + r p)) - 1) := by
  have h : (∏ p, (1 + r p)) - 1 =
      ∑ D ∈ (univ : Finset ↥F).powerset.erase ∅, ∏ p ∈ D, r p := by
    rw [prod_one_add, sum_erase_eq_sub (mem_powerset.mpr (empty_subset (univ : Finset ↥F))),
      prod_empty]
  rw [unitary_contact_expansion, h, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun D hD ↦ ?_)
  refine (unitary_contact_term_bound m n f hm hb D
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hD).1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (fun p _ ↦ hr p)) hM

/-- The power used in the first-contact estimate at rational primes. -/
noncomputable def unitaryContactPower (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 + (1 / 2 : ℝ)))

theorem unitary_contact_power_summable : Summable unitaryContactPower :=
  Real.summable_nat_rpow.mpr (by norm_num)

/-- A uniform constant for every finite set of primes above the cutoff.
The sum on the right runs over all rational primes above that cutoff. -/
theorem unitary_contact_prime_tail {R : ℕ} (hF : ∀ p ∈ F, p.Prime ∧ R < p)
    {c : ℝ} (hc : 0 ≤ c) :
    (∏ p : ↥F, (1 + c * unitaryContactPower p)) - 1 ≤
      Real.exp (c * ∑' p, unitaryContactPower p) *
        (c * ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p) := by
  let s : Set ℕ := {p | p.Prime ∧ R < p}
  let u := unitaryContactPower
  have hu (p : ℕ) : 0 ≤ u p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs : Summable (s.indicator u) := unitary_contact_power_summable.indicator s
  have hsum : ∑ p : ↥F, u p ≤ ∑' p : s, u p := by
    rw [sum_coe_sort F u, _root_.tsum_subtype]
    refine le_trans ?_ (hs.sum_le_tsum F fun _ _ ↦ Set.indicator_nonneg (fun p _ ↦ hu p) _)
    exact le_of_eq (sum_congr rfl fun p hp ↦ (Set.indicator_of_mem (s := s) (hF p hp) u).symm)
  let t := c * ∑ p : ↥F, u p
  have ht : 0 ≤ t := mul_nonneg hc (sum_nonneg fun p _ ↦ hu p)
  have ht' : t ≤ c * ∑' p, u p := by
    rw [show t = c * ∑ p : ↥F, u p from rfl, sum_coe_sort F u]
    exact mul_le_mul_of_nonneg_left
      (unitary_contact_power_summable.sum_le_tsum F fun p _ ↦ hu p) hc
  calc
    _ ≤ Real.exp t - 1 := by
      rw [show t = c * ∑ p : ↥F, u p from rfl, mul_sum, Real.exp_sum]
      exact sub_le_sub_right (prod_le_prod
        (fun (p : ↥F) _ ↦ add_nonneg zero_le_one (mul_nonneg hc (hu p)))
        (fun p _ ↦ by simpa only [add_comm] using Real.add_one_le_exp (c * u p))) _
    _ ≤ Real.exp t * t := by
      have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg t) (Real.exp_pos t).le
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact sub_le_comm.mp h
    _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr ht') (mul_le_mul_of_nonneg_left hsum hc)
      ht (Real.exp_pos _).le

/-- Apply the one-prime estimate to the finite product. The test is common
to the two laws, and the complementary bound only involves the original masses. -/
theorem unitary_contact_replacement {T : ↥F → Type*} [∀ p, Fintype (T p)]
    {R d : ℕ} (hF : ∀ p ∈ F, p.Prime ∧ R < p)
    (k o : ↥F → ℝ) (m : ∀ p, T p → ℝ) (f : (∀ p, Option (Option (T p))) → ℂ)
    {M C D E : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hd : ∀ p, Fintype.card (T p) ≤ d)
    (hk : ∀ p, |k p - 1| ≤ D * ((p.val : ℝ)⁻¹) ^ 2)
    (ho : ∀ p, |o p| ≤ E * ((p.val : ℝ)⁻¹) ^ 2)
    (ht : ∀ p t, |m p t - (p.val : ℝ)⁻¹| ≤
      C * ((p.val : ℝ)⁻¹ * Real.sqrt (p.val : ℝ)⁻¹))
    (hm : ∀ p a, 0 ≤ unitaryContactMass (k p) (o p) (m p) a)
    (hb : UnitaryContactBox (fun p ↦ unitaryContactMass (k p) (o p) (m p)) f M) :
    let c := E + (d : ℝ) * (C + D)
    ‖unitaryContactTest (fun p ↦ unitaryReplacementMass p.val (k p)) f -
      unitaryContactTest (fun p ↦ unitaryContactMass (k p) (o p) (m p)) f‖ ≤
      M * (Real.exp (c * ∑' p, unitaryContactPower p) *
        (c * ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p)) := by
  intro c
  have hc : 0 ≤ c := add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hC hD))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unitary_contact_prime_tail hF hc) hM)
  refine unitary_contact_product_bound _ _ f hM hm hb (fun p ↦ c * unitaryContactPower p)
    fun p ↦ ?_
  refine le_trans (le_of_eq (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)) ?_
  exact unitary_contact_variation (m p) (by exact_mod_cast (hF _ p.property).1.one_lt.le)
    (hd p) hC hD hE (hk p) (ho p) (ht p)

end Manin
