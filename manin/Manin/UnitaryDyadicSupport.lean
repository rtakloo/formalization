import Manin.UnitaryDyadicConvolution
import Manin.UnitaryDyadicSupportRate
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.Coset.Basic

/-! Provisional A200. §29, v1 lines 6817–6828. This module turns the
triple-convolution pointwise estimate into full support of a left coset.
It uses the actual ordered convolution and right subgroup projection of
A139/A136. The finite Galois reduction and later Lie-layer lifting are
separate application inputs. -/

namespace Manin

open Finset Real
open scoped Classical Pointwise

variable {G : Type} [Group G] [Fintype G]

/-- Counting probability on a nonempty finite subset. -/
noncomputable def unitaryUniformSubset (A : Finset G) (g : G) : ℝ :=
  if g ∈ A then (A.card : ℝ)⁻¹ else 0

omit [Group G] [Fintype G] in
theorem unitary_uniform_subset_nonneg (A : Finset G) (g : G) :
    0 ≤ unitaryUniformSubset A g := by
  unfold unitaryUniformSubset
  split_ifs <;> positivity

omit [Group G] in
theorem unitary_uniform_subset_mass (A : Finset G) (hA : A.Nonempty) :
    (∑ g : G, unitaryUniformSubset A g) = 1 := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  simp only [unitaryUniformSubset, ← sum_filter, Finset.filter_univ_mem,
    sum_const, nsmul_eq_mul]
  field_simp

omit [Group G] in
/-- The counting L² norm of the uniform law has the exact cardinal scale. -/
theorem unitary_uniform_subset_l2 (A : Finset G) (hA : A.Nonempty) :
    unitaryCountingL2 (unitaryUniformSubset A) = (A.card : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hsq : (∑ g : G, unitaryUniformSubset A g ^ 2) =
      (A.card : ℝ)⁻¹ := by
    simp only [unitaryUniformSubset, ite_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ← sum_filter, Finset.filter_univ_mem, sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [unitaryCountingL2, hsq, Real.sqrt_eq_rpow]
  rw [Real.inv_rpow hp.le]
  rw [← Real.rpow_neg hp.le]
  ring

private theorem support_convolution_nonneg (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g) (g : G) :
    0 ≤ unitaryFiniteConvolution μ ν g := by
  unfold unitaryFiniteConvolution
  exact sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (hν _)

private theorem support_convolution_mass (μ ν : G → ℝ) :
    (∑ g, unitaryFiniteConvolution μ ν g) = (∑ x, μ x) * (∑ y, ν y) := by
  calc
    _ = ∑ x, μ x * ∑ g, ν (x⁻¹ * g) := by
      unfold unitaryFiniteConvolution
      rw [sum_comm]
      simp only [mul_sum]
    _ = ∑ x, μ x * ∑ y, ν y := by
      refine sum_congr rfl fun x _ ↦ ?_
      exact congrArg (μ x * ·) (Equiv.sum_comp (Equiv.mulLeft x⁻¹) ν)
    _ = _ := by rw [sum_mul]

/-- A positive convolution value has a factorization with positive weights.
The product order is significant when the group is noncommutative. -/
private theorem support_convolution_pos (μ ν : G → ℝ)
    (hμ : ∀ g, 0 ≤ μ g) (hν : ∀ g, 0 ≤ ν g)
    {g : G} (hg : 0 < unitaryFiniteConvolution μ ν g) :
    ∃ x y : G, 0 < μ x ∧ 0 < ν y ∧ x * y = g := by
  classical
  unfold unitaryFiniteConvolution at hg
  have hex : ∃ x : G, 0 < μ x * ν (x⁻¹ * g) := by
    by_contra hn
    have hz (x : G) : μ x * ν (x⁻¹ * g) = 0 := by
      exact le_antisymm (le_of_not_gt (not_exists.mp hn x))
        (mul_nonneg (hμ x) (hν _))
    simp [hz] at hg
  obtain ⟨x, hx⟩ := hex
  have hleft : 0 < μ x := by
    by_contra hn
    have hz : μ x = 0 := le_antisymm (le_of_not_gt hn) (hμ x)
    simp [hz] at hx
  have hright : 0 < ν (x⁻¹ * g) := by
    by_contra hn
    have hz : ν (x⁻¹ * g) = 0 := le_antisymm (le_of_not_gt hn) (hν _)
    simp [hz] at hx
  refine ⟨x, x⁻¹ * g, hleft, hright, ?_⟩
  simp

private theorem support_triple_pos (μ : G → ℝ) (hμ : ∀ g, 0 ≤ μ g)
    {g : G} (hg : 0 < unitaryFiniteConvolution
      (unitaryFiniteConvolution μ μ) μ g) :
    ∃ x y z : G, 0 < μ x ∧ 0 < μ y ∧ 0 < μ z ∧ (x * y) * z = g := by
  obtain ⟨t, z, ht, hz, htz⟩ := support_convolution_pos
    (unitaryFiniteConvolution μ μ) μ
      (support_convolution_nonneg μ μ hμ hμ) hμ hg
  obtain ⟨x, y, hx, hy, hxy⟩ := support_convolution_pos μ μ hμ hμ ht
  exact ⟨x, y, z, hx, hy, hz, by rw [hxy, htz]⟩

omit [Group G] [Fintype G] in
private theorem uniform_pos_mem (A : Finset G) {g : G}
    (hg : 0 < unitaryUniformSubset A g) : g ∈ A := by
  by_contra h
  simp [unitaryUniformSubset, h] at hg

/-- The left coset `gH` has exactly one subgroup point above each of its
elements. Summing a law supported there through A136's projection keeps
its full mass, even for a noncommutative group. -/
theorem unitary_contact_projection_coset (H : Subgroup G) (σ : G → ℝ)
    (g : G) (hmass : (∑ x, σ x) = 1)
    (hsupport : ∀ x, x ∉ g • (H : Set G) → σ x = 0) :
    unitaryContactProjection H σ g = 1 / (Fintype.card H : ℝ) := by
  let p : G → Prop := fun x ↦ x ∈ g • (H : Set G)
  let e : H ≃ {x : G // p x} :=
    (Equiv.inv H).trans (H.leftCosetEquivSubgroup g).symm
  have hcoset : (∑ h : H, σ (g * (h : G)⁻¹)) =
      ∑ x : {x : G // p x}, σ x.val := by
    exact Fintype.sum_equiv e _ _ fun h ↦ by
      simp [e, p, Subgroup.leftCosetEquivSubgroup]
  have hfull : (∑ x : G, σ x) = ∑ x : {x : G // p x}, σ x.val := by
    calc
      _ = (∑ x : {x : G // p x}, σ x.val) +
            (∑ x : {x : G // ¬p x}, σ x.val) :=
        (Fintype.sum_subtype_add_sum_subtype p σ).symm
      _ = _ := by
        have hz : (∑ x : {x : G // ¬p x}, σ x.val) = 0 := by
          apply sum_eq_zero
          intro x _
          exact hsupport x.val x.property
        rw [hz, add_zero]
  unfold unitaryContactProjection
  rw [hcoset, ← hfull, hmass]

/-- A positive triple of elements of one `aH` coset lies in `a³H`.
Normality is needed precisely for the quotient product calculation. -/
theorem unitary_uniform_triple_coset (H : Subgroup G) [H.Normal]
    (A : Finset G) (a g : G)
    (hA : ∀ x ∈ A, x ∈ a • (H : Set G))
    (hg : 0 < unitaryFiniteConvolution
      (unitaryFiniteConvolution (unitaryUniformSubset A) (unitaryUniformSubset A))
      (unitaryUniformSubset A) g) :
    g ∈ a ^ (3 : ℕ) • (H : Set G) := by
  let μ := unitaryUniformSubset A
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ :=
    support_triple_pos μ (unitary_uniform_subset_nonneg A) hg
  have hqx (v : G) (hv : v ∈ A) :
      QuotientGroup.mk' H v = QuotientGroup.mk' H a := by
    have hmem : a⁻¹ * v ∈ H := (mem_leftCoset_iff a).mp (hA v hv)
    symm
    apply (QuotientGroup.mk'_eq_mk' H).mpr
    exact ⟨a⁻¹ * v, hmem, by group⟩
  have hq : QuotientGroup.mk' H (a ^ (3 : ℕ)) = QuotientGroup.mk' H g := by
    rw [← hxyz]
    simp only [map_mul, map_pow, hqx x (uniform_pos_mem A hx),
      hqx y (uniform_pos_mem A hy), hqx z (uniform_pos_mem A hz)]
    simp [pow_succ, pow_two, mul_assoc]
  obtain ⟨h, hh, heq⟩ := (QuotientGroup.mk'_eq_mk' H).mp hq
  apply (mem_leftCoset_iff (a ^ (3 : ℕ))).mpr
  simpa [← heq] using hh

/-- Under the strict §29 threshold the triple law is positive at every
point of `a³H`, so this whole coset lies in the ordered triple product of
`A`. The pointwise triple estimate is the independent A139 input. -/
theorem unitary_dyadic_triple_coset_support (H : Subgroup G) [H.Normal]
    (A : Finset G) (a : G) (q : ℝ)
    (hA : A.Nonempty) (hcoset : ∀ x ∈ A, x ∈ a • (H : Set G))
    (htriple : UnitaryDyadicTriple q H)
    (hthreshold : √(2 * (Fintype.card G : ℝ) / (q - 1)) *
      (A.card : ℝ) ^ (-(3 / 2 : ℝ)) < 1 / (Fintype.card H : ℝ)) :
    a ^ (3 : ℕ) • (H : Set G) ⊆ (A : Set G) ^ (3 : ℕ) := by
  let μ := unitaryUniformSubset A
  let σ := unitaryFiniteConvolution (unitaryFiniteConvolution μ μ) μ
  have hμ (x : G) : 0 ≤ μ x := unitary_uniform_subset_nonneg A x
  have hm : (∑ x : G, μ x) = 1 := unitary_uniform_subset_mass A hA
  have hσnonneg (x : G) : 0 ≤ σ x :=
    support_convolution_nonneg _ μ
      (support_convolution_nonneg μ μ hμ hμ) hμ x
  have hσmass : (∑ x : G, σ x) = 1 := by
    rw [support_convolution_mass, support_convolution_mass, hm]
    ring
  have hL2 : unitaryCountingL2 μ = (A.card : ℝ) ^ (-(1 : ℝ) / 2) :=
    unitary_uniform_subset_l2 A hA
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hrate : √(2 * (Fintype.card G : ℝ) / (q - 1)) *
        unitaryCountingL2 μ * unitaryCountingL2 μ * unitaryCountingL2 μ =
      √(2 * (Fintype.card G : ℝ) / (q - 1)) *
        (A.card : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [hL2]
    calc
      _ = √(2 * (Fintype.card G : ℝ) / (q - 1)) *
            ((A.card : ℝ) ^ (-(1 : ℝ) / 2) *
              (A.card : ℝ) ^ (-(1 : ℝ) / 2) *
              (A.card : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 1
        ring
  have hσcoset (x : G) (hx : σ x ≠ 0) : x ∈ a ^ (3 : ℕ) • (H : Set G) := by
    have hpos : 0 < σ x := lt_of_le_of_ne (hσnonneg x) (Ne.symm hx)
    exact unitary_uniform_triple_coset H A a x hcoset hpos
  intro g hg
  have hσsupport (x : G) (hx : x ∉ g • (H : Set G)) : σ x = 0 := by
    classical
    by_contra hn
    have hx' := hσcoset x hn
    have hg0 : (a ^ (3 : ℕ))⁻¹ * g ∈ H := (mem_leftCoset_iff _).mp hg
    have hx0 : (a ^ (3 : ℕ))⁻¹ * x ∈ H := (mem_leftCoset_iff _).mp hx'
    apply hx
    apply (mem_leftCoset_iff g).mpr
    have hh := H.mul_mem (H.inv_mem hg0) hx0
    convert hh using 1; group
  have hproj : unitaryContactProjection H σ g = 1 / (Fintype.card H : ℝ) :=
    unitary_contact_projection_coset H σ g hσmass hσsupport
  have hbound := htriple μ μ μ hμ hμ hμ hm hm hm g
  change |σ g - unitaryContactProjection H σ g| ≤ _ at hbound
  rw [hproj, hrate] at hbound
  have hpos : 0 < σ g := by
    have hlo := (abs_le.mp hbound).1
    linarith
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := support_triple_pos μ hμ hpos
  have hxA : x ∈ A := uniform_pos_mem A hx
  have hyA : y ∈ A := uniform_pos_mem A hy
  have hzA : z ∈ A := uniform_pos_mem A hz
  rw [show (A : Set G) ^ (3 : ℕ) =
    ((A : Set G) * (A : Set G)) * (A : Set G) by rw [pow_succ, pow_two]]
  exact ⟨x * y, ⟨x, hxA, y, hyA, rfl⟩, z, hzA, hxyz⟩

/-- Feed the quantitative source hypotheses into the strict support
threshold. The largest-coset cardinal lower bound is kept explicit for
the separate coset-counting theorem. -/
theorem unitary_dyadic_triple_coset_of_rate (H : Subgroup G) [H.Normal]
    (A : Finset G) (a : G) {q C M n : ℝ}
    (hA : A.Nonempty) (hcoset : ∀ x ∈ A, x ∈ a • (H : Set G))
    (htriple : UnitaryDyadicTriple q H)
    (hq : 2 ≤ q) (hC : 0 < C) (hM : 0 < M)
    (hG : (Fintype.card G : ℝ) ≤ C * q ^ n)
    (hAsize : q ^ (n - 1 / 6) ≤ M * (A.card : ℝ))
    (hlarge : 16 * (C * M) ^ (6 : ℕ) < q) :
    a ^ (3 : ℕ) • (H : Set G) ⊆ (A : Set G) ^ (3 : ℕ) := by
  have hgpos : 0 < (Fintype.card G : ℝ) := by positivity
  have hhpos : 0 < (Fintype.card H : ℝ) := by positivity
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hHle : (Fintype.card H : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_subtype_le (fun g : G ↦ g ∈ H)
  exact unitary_dyadic_triple_coset_support H A a q hA hcoset htriple
    (unitary_dyadic_support_rate hq hC hM hgpos hhpos hApos
      hG hHle hAsize hlarge)

/-- The portion of a finite reduction set in the left coset `aH`. -/
noncomputable def unitaryDyadicCosetPart (H : Subgroup G) (S : Finset G) (a : G) :
    Finset G := S.filter (fun x ↦ x ∈ a • (H : Set G))

/-- Choose a largest occupied `H` coset without assuming the reduction map
is onto. Nonemptiness is explicit; it follows from `1 ∈ Σ` for the paper's
reduction set. -/
theorem unitary_dyadic_largest_coset (H : Subgroup G) (S : Finset G)
    (hS : S.Nonempty) :
    ∃ a : G, (unitaryDyadicCosetPart H S a).Nonempty ∧
      ∀ b : G, (unitaryDyadicCosetPart H S b).card ≤
        (unitaryDyadicCosetPart H S a).card := by
  obtain ⟨a, _, hmax⟩ :=
    (Finset.univ : Finset G).exists_max_image
      (fun a ↦ (unitaryDyadicCosetPart H S a).card)
      ⟨1, Finset.mem_univ 1⟩
  obtain ⟨x, hx⟩ := hS
  have hxpart : x ∈ unitaryDyadicCosetPart H S x := by
    exact Finset.mem_filter.mpr ⟨hx, (mem_leftCoset_iff x).mpr (by simpa using H.one_mem)⟩
  have hpositive : 0 < (unitaryDyadicCosetPart H S a).card :=
    (Finset.card_pos.mpr ⟨x, hxpart⟩).trans_le (hmax x (Finset.mem_univ x))
  exact ⟨a, Finset.card_pos.mp hpositive, fun b ↦ hmax b (Finset.mem_univ b)⟩

end Manin
