import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! Provisional A202, §29 (v1 lines 6840–6853).

The finite-field moment vanishing includes the constant term.  The group
calculation below works in an arbitrary level-two extension presented by an
additive kernel map, a chosen root lift, and its conjugation law.  Identifying
these data with the manuscript's root group remains a separate input.
-/

namespace Manin

open Finset

/-- Every vector polynomial with all exponents below `|F|-1`, including its
constant term, has zero sum over a finite field. -/
theorem unitary_finite_field_vector_polynomial_sum_zero
    {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    (d : ℕ) (hd : d ≤ Fintype.card F - 1) (v : ℕ → V) :
    ∑ t : F, (∑ i ∈ range d, t ^ i • v i) = 0 := by
  classical
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← sum_smul]
  have hi' : i < Fintype.card F - 1 := lt_of_lt_of_le (mem_range.mp hi) hd
  rw [FiniteField.sum_pow_lt_card_sub_one F i hi', zero_smul]

/-- The same identity indexed by the `q` successive powers of a root lift.
For prime `q`, their indices enumerate the prime field `ZMod q`. -/
theorem unitary_zmod_polynomial_orbit_sum_zero
    {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (d : ℕ) (hd : d ≤ q - 1) (v : ℕ → V) :
    ∑ i ∈ range q, (∑ j ∈ range d, ((i : ZMod q) ^ j) • v j) = 0 := by
  classical
  have hsum := unitary_finite_field_vector_polynomial_sum_zero
    (F := ZMod q) d (by simpa using hd) v
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin q, ∑ j ∈ range d, ((i : ZMod q) ^ j) • v j) =
      ∑ t : ZMod q, (∑ j ∈ range d, t ^ j • v j) := by
        cases q with
        | zero => exact (Nat.not_prime_zero (Fact.out : Nat.Prime 0)).elim
        | succ n =>
            have hcast (i : Fin (n + 1)) :
                ((i : ℕ) : ZMod (n + 1)) = (ZMod.finEquiv (n + 1)) i := by
              change (i.val : ZMod (n + 1)) = i
              exact ZMod.natCast_zmod_val (n := n + 1) i
            simp_rw [hcast]
            exact Equiv.sum_comp (ZMod.finEquiv (n + 1)).toEquiv
              (fun t : ZMod (n + 1) => ∑ j ∈ range d, t ^ j • v j)
    _ = 0 := hsum

/-- Multiplicative presentation of an additive level-two kernel. -/
structure UnitaryRootLiftData (V G : Type*) [AddCommGroup V] [Group G] where
  kernel : V → G
  kernel_zero : kernel 0 = 1
  kernel_add : ∀ u v, kernel (u + v) = kernel u * kernel v
  kernel_injective : Function.Injective kernel
  root : G
  orbit : ℕ → V → V
  conjugation : ∀ n v, root ^ n * kernel v = kernel (orbit n v) * root ^ n

/-- The exact coefficient of the `n`-th power of a lift in the level-two
presentation.  The orbit may later be identified with an adjoint polynomial. -/
theorem unitary_root_lift_power
    {V G : Type*} [AddCommGroup V] [Group G]
    (D : UnitaryRootLiftData V G) (v : V) (n : ℕ) :
    (D.kernel v * D.root) ^ n =
      D.kernel (∑ i ∈ range n, D.orbit i v) * D.root ^ n := by
  induction n with
  | zero => simp [D.kernel_zero]
  | succ n ih =>
      calc
        (D.kernel v * D.root) ^ (n + 1) =
            D.kernel (∑ i ∈ range n, D.orbit i v) * D.root ^ n *
              (D.kernel v * D.root) := by rw [pow_succ, ih]
        _ = D.kernel (∑ i ∈ range n, D.orbit i v) *
              (D.root ^ n * D.kernel v) * D.root := by group
        _ = D.kernel (∑ i ∈ range n, D.orbit i v) *
              (D.kernel (D.orbit n v) * D.root ^ n) * D.root := by
                rw [D.conjugation n v]
        _ = D.kernel (∑ i ∈ range (n + 1), D.orbit i v) *
              D.root ^ (n + 1) := by
                rw [sum_range_succ, D.kernel_add, pow_succ]
                group

/-- If the `q`-th power of the root lift is the nonzero kernel element `e`, a
vanishing orbit sum forces every lift in its kernel coset to have nontrivial
`q`-th power. -/
theorem unitary_root_lift_pow_ne_one
    {V G : Type*} [AddCommGroup V] [Group G]
    (D : UnitaryRootLiftData V G) (q : ℕ) (e v : V)
    (he : e ≠ 0) (hroot : D.root ^ q = D.kernel e)
    (horbit : ∑ i ∈ range q, D.orbit i v = 0) :
    (D.kernel v * D.root) ^ q ≠ 1 := by
  rw [unitary_root_lift_power D v q, horbit, D.kernel_zero, one_mul, hroot]
  intro h
  exact he (D.kernel_injective (h.trans D.kernel_zero.symm))

/-- An order-`q` section value cannot lie above the chosen root generator
when every lift in that fiber is a kernel translate of the root lift. -/
theorem unitary_root_lift_section_obstruction
    {V G : Type*} [AddCommGroup V] [Group G]
    (D : UnitaryRootLiftData V G) (q : ℕ) (e : V)
    (he : e ≠ 0) (hroot : D.root ^ q = D.kernel e)
    (horbit : ∀ v, ∑ i ∈ range q, D.orbit i v = 0)
    (sectionValue : G)
    (hfiber : ∃ v, sectionValue = D.kernel v * D.root) :
    sectionValue ^ q ≠ 1 := by
  obtain ⟨v, rfl⟩ := hfiber
  exact unitary_root_lift_pow_ne_one D q e v he hroot (horbit v)

/-- Under a degree bound strictly below `q-1`, the polynomial adjoint orbit
contributes zero to the `q`-th power.  The remaining coefficient is exactly
the root lift's own `q`-th power coefficient `e`. -/
theorem unitary_root_lift_prime_power_coefficient
    {q : ℕ} [Fact q.Prime]
    {V G : Type*} [AddCommGroup V] [Module (ZMod q) V] [Group G]
    (D : UnitaryRootLiftData V G) (e : V)
    (hroot : D.root ^ q = D.kernel e)
    (d : ℕ) (hd : d ≤ q - 1) (coeff : V → ℕ → V)
    (hpoly : ∀ v i, i < q →
      D.orbit i v = ∑ j ∈ range d, ((i : ZMod q) ^ j) • coeff v j)
    (v : V) :
    (D.kernel v * D.root) ^ q = D.kernel e := by
  have horbit : ∑ i ∈ range q, D.orbit i v = 0 := by
    calc
      ∑ i ∈ range q, D.orbit i v =
          ∑ i ∈ range q, (∑ j ∈ range d, ((i : ZMod q) ^ j) • coeff v j) := by
            apply sum_congr rfl
            intro i hi
            exact hpoly v i (mem_range.mp hi)
      _ = 0 := unitary_zmod_polynomial_orbit_sum_zero d hd (coeff v)
  rw [unitary_root_lift_power D v q, horbit, D.kernel_zero, one_mul, hroot]

/-- No order-`q` section value can lift the root generator in this level-two
presentation.  The fiber description and the adjoint polynomial are explicit
geometric inputs; the polynomial sum and power calculation are discharged. -/
theorem unitary_root_lift_prime_section_obstruction
    {q : ℕ} [Fact q.Prime]
    {V G : Type*} [AddCommGroup V] [Module (ZMod q) V] [Group G]
    (D : UnitaryRootLiftData V G) (e : V) (he : e ≠ 0)
    (hroot : D.root ^ q = D.kernel e)
    (d : ℕ) (hd : d ≤ q - 1) (coeff : V → ℕ → V)
    (hpoly : ∀ v i, i < q →
      D.orbit i v = ∑ j ∈ range d, ((i : ZMod q) ^ j) • coeff v j)
    (sectionValue : G) (hfiber : ∃ v, sectionValue = D.kernel v * D.root) :
    sectionValue ^ q ≠ 1 := by
  obtain ⟨v, rfl⟩ := hfiber
  rw [unitary_root_lift_prime_power_coefficient D e hroot d hd coeff hpoly v]
  intro h
  exact he (D.kernel_injective (h.trans D.kernel_zero.symm))

end Manin
