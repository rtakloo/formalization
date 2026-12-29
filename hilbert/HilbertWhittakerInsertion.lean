import HilbertWhittakerBaire
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! §24. A single variable in the pure tensor pairing. As in
HilbertPairMultilinear, test the linearity defect against itself.
Distances then depend continuously on the local Hilbert realization
even if the product of the other squared norms vanishes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped InnerProductSpace Topology

variable {Z E H : Type} [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : Z →ₗ[ℂ] E) (T : Z → H) {c : ℂ}
    (pair : ∀ z w, ⟪T z,T w⟫_ℂ = c * ⟪j z,j w⟫_ℂ)

def pairedInsertionMap : Z →ₗ[ℂ] H where
  toFun := T
  map_add' := by
    intro z w
    have he (x : Z) : ⟪T x,T (z+w) - (T z + T w)⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_add_right,pair,pair,pair,map_add,inner_add_right,mul_add,sub_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_left,inner_add_left,he,he,he,add_zero,sub_zero]
  map_smul' := by
    intro a z
    change T (a • z) = a • T z
    have he (x : Z) : ⟪T x,T (a • z) - a • T z⟫_ℂ = 0 := by
      rw [inner_sub_right,inner_smul_right,pair,pair,map_smul,inner_smul_right,mul_left_comm,sub_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    rw [inner_sub_left,inner_smul_left,he,he,mul_zero,sub_zero]

variable (V : Submodule ℂ H) (hv : ∀ z, T z ∈ V)

def pairedInsertion : Z →ₗ[ℂ] V :=
  (pairedInsertionMap j T pair).codRestrict V hv

theorem pairedInsertion_val (z : Z) : (pairedInsertion j T pair V hv z).val = T z := rfl

variable [TopologicalSpace Z] (hj : Continuous j)
include pair hj in
theorem pairedInsertionMap_cont : Continuous T := by
  have hd (z : Z) : Continuous (fun w => dist (T w) (T z)) := by
    have hh : Continuous (fun w => j w - j z) := hj.sub continuous_const
    have ha : Continuous (fun w => c * ⟪j w - j z,j w - j z⟫_ℂ) :=
      continuous_const.mul (hh.inner hh)
    refine (Complex.continuous_re.comp ha).sqrt.congr ?_
    intro w
    change Real.sqrt (c * ⟪j w - j z,j w - j z⟫_ℂ).re = dist (T w) (T z)
    rw [← map_sub,← pair,dist_eq_norm]
    change Real.sqrt (⟪pairedInsertionMap j T pair (w-z),pairedInsertionMap j T pair (w-z)⟫_ℂ).re =
      ‖pairedInsertionMap j T pair w - pairedInsertionMap j T pair z‖
    rw [map_sub]
    exact (norm_eq_sqrt_re_inner (𝕜:=ℂ) _).symm
  refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_dist_tendsto_zero.mpr ?_
  simpa only [dist_self] using (hd z).tendsto z

include hj in
theorem pairedInsertion_cont : Continuous (pairedInsertion j T pair V hv) :=
  (pairedInsertionMap_cont j T pair hj).subtype_mk hv

end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open Finset Function MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : ℂ} (P : (∀ i, X i) → H)
    (pair : ∀ x y, ⟪P x,P y⟫_ℂ = c * ∏ j, ⟪x j,y j⟫_ℂ)

/- Freeze the two finite blocks in the packet pairing (their contribution
is c), and vary a single archimedean coordinate. -/
include pair in
theorem archInsertion_pair (x : ∀ j, X j) (i : I) (u v : X i) :
    ⟪P (update x i u),P (update x i v)⟫_ℂ =
      (c * ∏ j ∈ univ.erase i, ⟪x j,x j⟫_ℂ) * ⟪u,v⟫_ℂ := by
  rw [pair,← prod_erase_mul _ _ (mem_univ i),update_self,update_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1,
    update_of_ne (mem_erase.mp hj).1]

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    (x : ∀ j, X j) (i : I) (j : Z →ₗ[ℂ] X i) (V : Submodule ℂ H)
    (hv : ∀ z, P (update x i (j z)) ∈ V)

def archInsertion : Z →ₗ[ℂ] V :=
  pairedInsertion j (fun z => P (update x i (j z)))
    (fun z w => archInsertion_pair P pair x i (j z) (j w)) V hv

omit [TopologicalSpace Z] in
theorem archInsertion_val (z : Z) :
    (archInsertion P pair x i j V hv z).val = P (update x i (j z)) := rfl

theorem archInsertion_cont (hj : Continuous j) :
    Continuous (archInsertion P pair x i j V hv) :=
  pairedInsertion_cont j _ _ V hv hj

theorem archInsertion_period
    {Y Z : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] {Ω : Measure Y} [Ω.IsOpenPosMeasure]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousSMul ℂ Z] [FirstCountableTopology Z] [BaireSpace Z]
    (V : Submodule ℂ (Lp ℂ 2 Ω)) (h : ContinuousReps V)
    {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
    {c : ℂ} (P : (∀ i, X i) → Lp ℂ 2 Ω)
    (pair : ∀ x y, ⟪P x,P y⟫_ℂ = c * ∏ k, ⟪x k,y k⟫_ℂ)
    (x : ∀ k, X k) (i : I) (j : Z →ₗ[ℂ] X i) (hj : Continuous j)
    (hv : ∀ z, P (Function.update x i (j z)) ∈ V)
    {Γ G : Type} [AddGroup Γ] [Countable Γ] [MeasurableSpace Γ]
    [AddCommGroup G] [MeasurableSpace G] [AddAction Γ G] [MeasurableVAdd Γ G]
    [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G]
    [BorelSpace G] [MeasurableAdd G]
    {μ : Measure G} [VAddInvariantMeasure Γ G μ] [μ.IsAddLeftInvariant] [μ.Regular]
    {s : Set G} (hs : IsAddFundamentalDomain Γ s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (shift : ∀ (γ : Γ) (x y : G), γ +ᵥ (x+y) = (γ +ᵥ x)+y)
    {ψ : G → ℂ} (hm : Measurable ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    {a : G → Y} (ha : Continuous a) (hp : ∀ (γ : Γ) x, a (γ +ᵥ x) = a x)
    (W : V →ₗ[ℂ] ℂ)
    (hW : ∀ u, W u = ∫ x in s, conj (ψ x) * evaluation V h (a x) u ∂μ) :
    Continuous (W.comp (archInsertion P pair x i j V hv)) :=
  whittakerSlice_continuous V h _ (archInsertion_cont P pair x i j V hv hj)
    hs vol shift hm hn ha hp W hW

end QuadraticTwists.Hilbert.Hecke
