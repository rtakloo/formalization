import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! Provisional A212. Checked algebraic prerequisites for simultaneous
diagonalization of a finite abelian complex linear action. The common
eigenbasis construction remains to be supplied. -/

namespace Manin

/-- Every operator in a finite-group linear action has finite order. -/
theorem unitary_finite_action_operator_order
    {A C V : Type*} [Group A] [Finite A] [Field C]
    [AddCommGroup V] [Module C V]
    (ρ : A →* Module.End C V) (a : A) :
    ρ a ^ orderOf a = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

/-- Operators from an abelian group action commute. -/
theorem unitary_abelian_action_operators_commute
    {A C V : Type*} [CommGroup A] [Field C]
    [AddCommGroup V] [Module C V]
    (ρ : A →* Module.End C V) (a b : A) :
    Commute (ρ a) (ρ b) := by
  change ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, mul_comm a b]

/-- A finite-order operator in characteristic zero has the squarefree
annihilator `X^n-1`, hence is semisimple. -/
theorem unitary_finite_order_operator_semisimple
    {C V : Type*} [Field C] [CharZero C] [AddCommGroup V]
    [Module C V] [FiniteDimensional C V]
    (f : Module.End C V) (n : ℕ) (hn : n ≠ 0)
    (hpow : f ^ n = 1) : f.IsSemisimple := by
  have hnC : (n : C) ≠ 0 := by exact_mod_cast hn
  have hsep : (Polynomial.X ^ n - Polynomial.C (1 : C)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 hnC one_ne_zero
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
  simp [hpow]

/-- Every operator of a finite characteristic-zero linear action is
semisimple. Together with commutation this is the input for a common
eigenbasis theorem. -/
theorem unitary_finite_action_operators_semisimple
    {A C V : Type*} [Group A] [Finite A] [Field C] [CharZero C]
    [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (ρ : A →* Module.End C V) (a : A) :
    (ρ a).IsSemisimple := by
  exact unitary_finite_order_operator_semisimple (ρ a) (orderOf a)
    (orderOf_pos a).ne' (unitary_finite_action_operator_order ρ a)

/-- The common character eigenspaces of a finite abelian action span the
whole complex representation. This is the simultaneous diagonalization
statement at the subspace level. -/
theorem unitary_finite_abelian_joint_eigenspaces_span
    {A C V : Type*} [CommGroup A] [Finite A]
    [Field C] [CharZero C] [IsAlgClosed C]
    [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (ρ : A →* Module.End C V) :
    ⨆ χ : A → C, ⨅ a : A, (ρ a).eigenspace (χ a) = ⊤ := by
  have hpair : Pairwise (fun a b : A => Commute (ρ a) (ρ b)) := by
    intro a b _
    exact unitary_abelian_action_operators_commute ρ a b
  have hgen :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun a => ρ a) hpair (fun a => Module.End.iSup_maxGenEigenspace_eq_top (ρ a))
  have hspace (a : A) (μ : C) :
      (ρ a).maxGenEigenspace μ = (ρ a).eigenspace μ :=
    (unitary_finite_action_operators_semisimple ρ a).isFinitelySemisimple
      |>.maxGenEigenspace_eq_eigenspace μ
  simpa only [hspace] using hgen

/-- A nontrivial finite abelian action has a nonzero common eigenvector on
which at least one group element has nontrivial eigenvalue. -/
theorem unitary_finite_abelian_nontrivial_joint_weight
    {A C V : Type*} [CommGroup A] [Finite A]
    [Field C] [CharZero C] [IsAlgClosed C]
    [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (ρ : A →* Module.End C V)
    (hnontrivial : ∃ a : A, ρ a ≠ 1) :
    ∃ (χ : A → C) (v : V), v ≠ 0 ∧
      (∀ a : A, ρ a v = χ a • v) ∧ ∃ a : A, χ a ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := hnontrivial
  have hpoint : ∃ x : V, ρ a x ≠ x := by
    by_contra h
    push_neg at h
    apply ha
    ext x
    exact h x
  obtain ⟨x, hx⟩ := hpoint
  let p : Submodule C V := LinearMap.ker (ρ a - 1)
  have hspan := unitary_finite_abelian_joint_eigenspaces_span ρ
  have hnot : ¬ ∀ χ : A → C,
      (⨅ u : A, (ρ u).eigenspace (χ u)) ≤ p := by
    intro hall
    have htop : (⊤ : Submodule C V) ≤ p := by
      rw [← hspan]
      exact iSup_le hall
    have hxp : x ∈ p := htop (Submodule.mem_top)
    have heq : ρ a x = x := by
      have hz : (ρ a - 1) x = 0 := LinearMap.mem_ker.mp hxp
      simpa using sub_eq_zero.mp (by simpa using hz)
    exact hx heq
  obtain ⟨χ, hχ⟩ := not_forall.mp hnot
  obtain ⟨v, hv, hvp⟩ := SetLike.not_le_iff_exists.mp hχ
  have hvne : v ≠ 0 := by
    intro heq
    subst v
    exact hvp (Submodule.zero_mem p)
  have heigen (u : A) : ρ u v = χ u • v :=
    Module.End.mem_eigenspace_iff.mp
      (((Submodule.mem_iInf (fun u : A => (ρ u).eigenspace (χ u))).mp hv) u)
  have hχa : χ a ≠ 1 := by
    intro heq
    have heqv : ρ a v = v := by simpa [heq] using heigen a
    apply hvp
    change (ρ a - 1) v = 0
    simpa using sub_eq_zero.mpr heqv
  exact ⟨χ, v, hvne, heigen, a, hχa⟩

/-- A nontrivial finite abelian complex linear action has a nontrivial
multiplicative character weight. This closes the abstract character
extraction required by A211 without first constructing a common basis. -/
theorem unitary_finite_abelian_nontrivial_character
    {A C V : Type*} [CommGroup A] [Finite A]
    [Field C] [CharZero C] [IsAlgClosed C]
    [AddCommGroup V] [Module C V] [FiniteDimensional C V]
    (ρ : A →* Module.End C V)
    (hnontrivial : ∃ a : A, ρ a ≠ 1) :
    ∃ ψ : A →* C, ψ ≠ 1 := by
  obtain ⟨χ, v, hv, heigen, a, ha⟩ :=
    unitary_finite_abelian_nontrivial_joint_weight ρ hnontrivial
  have hone : χ 1 = 1 := by
    apply smul_left_injective C hv
    calc
      χ 1 • v = ρ 1 v := (heigen 1).symm
      _ = (1 : C) • v := by simp
  have hmul (x y : A) : χ (x * y) = χ x * χ y := by
    apply smul_left_injective C hv
    calc
      χ (x * y) • v = ρ (x * y) v := (heigen (x * y)).symm
      _ = ρ x (ρ y v) := by rw [map_mul]; rfl
      _ = (χ x * χ y) • v := by
        rw [heigen y, map_smul, heigen x, smul_smul]
        rw [mul_comm]
  let ψ : A →* C :=
    { toFun := χ
      map_one' := hone
      map_mul' := hmul }
  refine ⟨ψ, ?_⟩
  intro hψ
  have hval := congrArg (fun f : A →* C => f a) hψ
  exact ha (by simpa [ψ] using hval)

end Manin
