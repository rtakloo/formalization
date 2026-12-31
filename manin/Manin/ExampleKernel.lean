import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel

/-! Examples 9.3 and 9.4. Finite range rules out nonzero translations
of torsion-free coefficients along the powers of a group element. -/
namespace Manin

variable {G : Type*} [Group G]

/-- For an element acting trivially, the values on its powers grow
linearly. A finite image in a torsion-free lattice forces zero. -/
theorem example_cocycle_kernel {M : Type*} [AddCommGroup M]
    [NoZeroSMulDivisors ℤ M] {f : G → M} (hf : (Set.range f).Finite)
    (g : G) (hg : ∀ x, f (g*x) = f g + f x) : f g = 0 := by
  have hp (n : ℕ) : f (g^n) = (n : ℤ) • f g + f 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',hg,ih,Nat.cast_succ,add_smul,one_smul]
      abel
  letI : Finite (Set.range f) := hf.to_subtype
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨f (g^n), g^n, rfl⟩ : Set.range f))
  have h : f (g^i) = f (g^j) := congrArg Subtype.val he
  rw [hp,hp] at h
  by_contra hne
  have hc : (i : ℤ) = j := smul_left_injective ℤ hne (add_right_cancel h)
  exact hij (Int.ofNat_injective hc)

end Manin
