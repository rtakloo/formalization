import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Example 9.4. In the geometric boundary lattice, list the two zero
divisors, the two poles and the relative hyperplane. The involution
swaps the two entries in each of the first two blocks. Over the ground
field those blocks are replaced by their diagonal copies of ℤ. -/

namespace Manin

/-- Use M = ℤ × ℤ before taking invariants, and M = ℤ afterwards. -/
noncomputable def unitary_example_divisor (M : Type*) [AddCommGroup M] :
    M →+ M × M × ℤ where
  toFun x := (x,-x,0)
  map_zero' := by simp
  map_add' := by intro x y; simp [neg_add, add_comm]

noncomputable def unitary_example_picard (M : Type*) [AddCommGroup M] :
    M × M × ℤ →+ M × ℤ where
  toFun d := (d.1 + d.2.1,d.2.2)
  map_zero' := by simp
  map_add' := by
    intro x y
    exact Prod.ext (add_add_add_comm x.1 y.1 x.2.1 y.2.1) rfl

noncomputable def unitary_example_section (M : Type*) [AddCommGroup M] :
    M × ℤ →+ M × M × ℤ where
  toFun d := (d.1,0,d.2)
  map_zero' := rfl
  map_add' := by intro x y; simp

theorem unitary_example_exact (M : Type*) [AddCommGroup M] :
    Function.Exact (unitary_example_divisor M) (unitary_example_picard M) := by
  rintro ⟨x,y,n⟩
  constructor
  · intro h
    change (x+y,n) = (0,0) at h
    obtain ⟨hxy,hn⟩ := Prod.mk.inj h
    refine ⟨x,?_⟩
    change (x,-x,(0 : ℤ)) = (x,y,n)
    rw [← hn, neg_eq_of_add_eq_zero_right hxy]
  · rintro ⟨a,ha⟩
    rw [← ha]
    change (a + -a,(0 : ℤ)) = (0,0)
    rw [add_neg_cancel]

theorem unitary_example_injective (M : Type*) [AddCommGroup M] :
    Function.Injective (unitary_example_divisor M) :=
  fun _ _ h => congrArg Prod.fst h

theorem unitary_example_rightInverse (M : Type*) [AddCommGroup M] :
    Function.RightInverse (unitary_example_section M) (unitary_example_picard M) := by
  rintro ⟨x,n⟩
  change (x+0,n) = (x,n)
  rw [add_zero]

theorem unitary_example_surjective (M : Type*) [AddCommGroup M] :
    Function.Surjective (unitary_example_picard M) :=
  (unitary_example_rightInverse M).surjective

/-- The principal divisor and Picard maps respect the two conjugate rulings. -/
theorem unitary_example_conjugate (x y : ℤ × ℤ) (n : ℤ) :
    unitary_example_divisor (ℤ × ℤ) x.swap = (x.swap,(-x).swap,0) ∧
    unitary_example_picard (ℤ × ℤ) (x.swap,y.swap,n) = ((x+y).swap,n) := by
  exact ⟨rfl,rfl⟩

theorem unitary_example_fixed (x : ℤ × ℤ) :
    x.swap = x ↔ ∃ a : ℤ, x = (a,a) := by
  rcases x with ⟨a,b⟩
  constructor
  · intro h
    have hba : b = a := congrArg Prod.fst h
    exact ⟨a,by rw [hba]⟩
  · rintro ⟨z,hz⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj hz
    change (b,a) = (a,b)
    rw [ha,hb]

theorem unitary_example_invariant_maps (a b n : ℤ) :
    unitary_example_divisor (ℤ × ℤ) (a,a) = ((a,a),(-a,-a),0) ∧
    unitary_example_picard (ℤ × ℤ) ((a,a),(b,b),n) = ((a+b,a+b),n) ∧
    unitary_example_divisor ℤ a = (a,-a,0) ∧
    unitary_example_picard ℤ (a,b,n) = (a+b,n) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Every cyclic order-two cocycle in the geometric Picard lattice
is an explicit coboundary. The same holds on the character summand. -/
theorem unitary_example_coboundary (x : ℤ × ℤ) (n : ℤ) :
    (x,n) + (x.swap,n) = 0 ↔ ∃ y : ℤ × ℤ, (x,n) = (y.swap,0) - (y,0) := by
  rcases x with ⟨a,b⟩
  constructor
  · intro h
    change ((a+b,b+a),n+n) = ((0,0),0) at h
    obtain ⟨hab,hn⟩ := Prod.mk.inj h
    have h₁ := (Prod.mk.inj hab).1
    have h₂ : n = 0 := by omega
    refine ⟨(0,a),?_⟩
    change ((a,b),n) = ((a-0,0-a),0-0)
    rw [sub_zero,zero_sub,sub_zero,h₂,neg_eq_of_add_eq_zero_right h₁]
  · rintro ⟨⟨c,d⟩,h⟩
    change ((a,b),n) = ((d-c,c-d),0-0) at h
    obtain ⟨hab,hn⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj hab
    change ((a+b,b+a),n+n) = ((0,0),0)
    rw [ha,hb,hn]
    simp

/-- Dual coordinates from the chosen section. The last component is
the boundary map V_D, so its kernel consists of (a,a,c). -/
noncomputable def unitary_example_dual (R : Type*) [CommRing R] :
    (R × R × R) ≃ₗ[R] (R × R) × R where
  toFun t := ((t.1,t.2.2),t.1-t.2.1)
  invFun t := (t.1.1,t.1.1-t.2,t.1.2)
  left_inv := by rintro ⟨x,y,z⟩; simp
  right_inv := by rintro ⟨⟨x,y⟩,z⟩; simp
  map_add' := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩
    refine Prod.ext rfl ?_
    change (x+a)-(y+b) = (x-y)+(a-b)
    ring
  map_smul' := by
    rintro a ⟨x,y,z⟩
    refine Prod.ext rfl ?_
    change a*x-a*y = a*(x-y)
    ring

theorem unitary_example_dual_kernel {R : Type*} [CommRing R] (t : R × R × R) :
    (unitary_example_dual R t).2 = 0 ↔ t.1 = t.2.1 :=
  sub_eq_zero

theorem unitary_example_dual_pair (a b c x : ℤ) :
    a*x + b*(-x) + c*0 = (unitary_example_dual ℤ (a,b,c)).2 * x := by
  change a*x + b*(-x) + c*0 = (a-b)*x
  ring

/-- The geometric weights are interchanged by the quadratic involution.
Their index-three determinant concerns the two weights, not the
surjective boundary-to-Picard map. -/
theorem unitary_example_weights :
    ((2,-1) : ℤ × ℤ).swap = (-1,2) ∧
    ((2,-1) : ℤ × ℤ) ≠ (-1,2) ∧
    Matrix.det !![(2 : ℤ), -1; -1, 2] = 3 := by
  refine ⟨rfl,?_,?_⟩
  · intro h
    have he : (2 : ℤ) = -1 := congrArg Prod.fst h
    norm_num at he
  · norm_num [Matrix.det_fin_two_of]

/-- The projective bundle formula supplies the base term 2A, the
determinant term 3A, and the relative term 4Δ. -/
theorem unitary_example_class :
    Module.finrank ℤ (ℤ × ℤ) = 2 ∧
    ((2,0) : ℤ × ℤ) + (3,0) + (0,4) = (5,4) := by
  constructor
  · rw [Module.finrank_prod,Module.finrank_self]
  · norm_num

end Manin
