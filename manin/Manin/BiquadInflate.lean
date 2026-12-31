import Manin.ExampleKernel
import Mathlib.Topology.LocallyConstant.Basic

/-! Example 9.3. Inflation reflects coboundaries in degree two.
Local constancy is continuity into discrete coefficients. Only the
source of the surjection needs a topology for descent. -/
namespace Manin

variable {P G A : Type*} [Group P] [Group G] [TopologicalSpace P] [CompactSpace P]
    [AddCommGroup A] [NoZeroSMulDivisors ℤ A]
    (q : P →* G) (hq : Function.Surjective q) (act : G → A →+ A)
    {c : G → G → A} {f : P → A}

/-- Subtracting the value at 1 avoids any normalization hypothesis. -/
theorem biquad_inflation_fiber (hf : IsLocallyConstant f)
    (hδ : ∀ x y, c (q x) (q y) = f x + act (q x) (f y) - f (x*y))
    (x y : P) (hxy : q x = q y) : f x = f y := by
  let k := x * y⁻¹
  have hk : q k = 1 := by simp [k,hxy]
  have hstep (z : P) : f (k*z) - f 1 = (f k - f 1) + (f z - f 1) := by
    have h := hδ k z
    have h' := hδ 1 z
    rw [hk] at h
    rw [map_one,one_mul] at h'
    calc
      _ = f k + act 1 (f z) - (f k + act 1 (f z) - f (k*z)) - f 1 := by abel
      _ = _ := by rw [h.symm.trans h']; abel
  have hf' : IsLocallyConstant (fun z => f z - f 1) := hf.comp (fun a => a - f 1)
  have hzero : f k - f 1 = 0 := example_cocycle_kernel hf'.range_finite k hstep
  have h := hstep y
  rw [hzero,zero_add,show k*y = x by simp [k]] at h
  rw [sub_eq_add_neg,sub_eq_add_neg] at h
  exact add_right_cancel h

include hq

theorem biquad_inflation_descend (hf : IsLocallyConstant f)
    (hδ : ∀ x y, c (q x) (q y) = f x + act (q x) (f y) - f (x*y)) :
    ∃ b : G → A, (∀ x, f x = b (q x)) ∧
      ∀ g h, c g h = b g + act g (b h) - b (g*h) := by
  choose s hs using hq
  let b : G → A := fun g => f (s g)
  have hb (x : P) : f x = b (q x) :=
    biquad_inflation_fiber q act hf hδ x (s (q x)) (hs _).symm
  refine ⟨b,hb,fun g h => ?_⟩
  have he := hδ (s g) (s h)
  rw [hb (s g * s h),map_mul,hs,hs] at he
  exact he

theorem biquad_inflation_normalized (h1 : ∀ a, act 1 a = a) (hc : c 1 1 = 0)
    (hf : IsLocallyConstant f)
    (hδ : ∀ x y, c (q x) (q y) = f x + act (q x) (f y) - f (x*y)) :
    ∃ b : G → A, b 1 = 0 ∧ (∀ x, f x = b (q x)) ∧
      ∀ g h, c g h = b g + act g (b h) - b (g*h) := by
  obtain ⟨b,hb,he⟩ := biquad_inflation_descend q hq act hf hδ
  refine ⟨b,?_,hb,he⟩
  rw [he,h1,one_mul,add_sub_cancel_right] at hc
  exact hc

/-- For a locally constant quotient map, the difference of two inflated
cochains is continuously exact precisely when the original difference
is exact. This applies in particular to two normalized cocycles. -/
theorem biquad_inflation_injective (hl : IsLocallyConstant q) (c d : G → G → A) :
    (∃ f : P → A, IsLocallyConstant f ∧
      ∀ x y, c (q x) (q y) - d (q x) (q y) = f x + act (q x) (f y) - f (x*y)) ↔
    (∃ b : G → A, ∀ g h, c g h - d g h = b g + act g (b h) - b (g*h)) := by
  constructor
  · rintro ⟨f,hf,hδ⟩
    obtain ⟨b,_,hb⟩ := biquad_inflation_descend q hq act
      (c := fun g h => c g h - d g h) hf hδ
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    refine ⟨b ∘ q,hl.comp b,fun x y => ?_⟩
    rw [hb,Function.comp_apply,Function.comp_apply,Function.comp_apply,map_mul]

end Manin
