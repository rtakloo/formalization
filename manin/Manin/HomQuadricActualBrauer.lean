import Manin.HomQuadricBrauerOrbit
import Manin.HomQuadricSchemeOrbit
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Matrix.Notation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! The Brauer quotient Br(U)/Br(F) of U = T\SL₂ and its evaluation on U(𝔸) (issue #83).

Source: arXiv:2612.37749v1, Lemma 13.3 and (13.6), for the split example. `HomQuadricBrauerOrbit`
(#60) derives (13.6) from a premise `HomQboComparison` on an arbitrary group `Br` and arbitrary
evaluations. Here the group is the actual one. T is the split diagonal torus, and
F[U] = F[x, y, z, w]/(x + w − 1, xw − yz).

* `HomQabBr R` is the group of Azumaya algebras over a commutative ring R modulo Brauer equivalence.
  It is a functor of R.
* `hom_qab_patch`: an Azumaya algebra that splits over two principal open sets splits, if their
  intersection is a factorial domain.
* `hom_qab_injective`: a class of Br(U) that vanishes on two affine planes that cover U is zero.
* `HomQabQuotient F` is Br(U)/Br(F), and `homQabEval` is its evaluation on U(𝔸), normalized at z₀.
* `hom_qab_comparison`: `HomQboComparison` for this group, from Br(F[s, q]) = Br(F).

The statement Br(F[s, q]) = Br(F) is a premise. `hom_qab_plane_constant` derives it from two
instances and one consequence of theorems of Auslander and Goldman, which are not proved here. The mass τ(T) = 1 is a
separate premise, as in #60. The full Brauer group is used, not only its algebraic part.

`homQabScheme` and `hom_qab_scheme_point` identify Spec F[U] and its points with the open orbit in
ℙ¹ × ℙ¹ of `HomQuadricSchemeOrbit` (#81).

Not treated: the local invariants (the characters χ_v are arbitrary), étale cohomology, and Azumaya
algebras over schemes. -/

namespace Manin

universe u

section

open scoped TensorProduct
open MulOpposite

/-! ### Progenerators -/

section Pro

variable (R : Type*) [CommRing R] (P : Type*) [AddCommGroup P] [Module R P]

/-- P is a progenerator: finite, projective and faithful. -/
structure HomQabPro : Prop where
  finite : Module.Finite R P
  projective : Module.Projective R P
  faithful : FaithfulSMul R P

/-- A finite dual basis of a finite projective module. -/
theorem hom_qab_dual_basis [Module.Finite R P] [Module.Projective R P] :
    ∃ (n : ℕ) (m : Fin n → P) (l : Fin n → P →ₗ[R] R), ∀ p, ∑ i, l i p • m i = p := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  exact ⟨n, fun i => f fun j => if i = j then 1 else 0, fun i => LinearMap.proj i ∘ₗ g, fun p =>
    (LinearMap.pi_apply_eq_sum_univ f (g p)).symm.trans (LinearMap.congr_fun h p)⟩

variable {R P}

/-- A progenerator is a generator: the functionals take values that generate R. -/
theorem hom_qab_generator (h : HomQabPro R P) :
    ∃ (n : ℕ) (m : Fin n → P) (l : Fin n → P →ₗ[R] R), ∑ i, l i (m i) = 1 := by
  haveI := h.finite
  haveI := h.projective
  haveI := h.faithful
  obtain ⟨n, m, l, hml⟩ := hom_qab_dual_basis R P
  let J : Ideal R := Ideal.span {a | ∃ (f : P →ₗ[R] R) (p : P), f p = a}
  have h1 : (⊤ : Submodule R P) ≤ J • ⊤ := by
    intro p _
    rw [← hml p]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul
      (Ideal.subset_span ⟨l i, p, rfl⟩) trivial
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J
    (⊤ : Submodule R P) Module.Finite.fg_top h1
  have h2 : r = 0 := FaithfulSMul.eq_of_smul_eq_smul (α := P) fun p => by
    rw [hr0 p trivial, zero_smul]
  have h3 : (1 : R) ∈ J := by
    have := J.neg_mem hr
    simpa [h2] using this
  obtain ⟨k, a, v, hv⟩ := (Submodule.mem_span_set' (R := R)).1 h3
  choose f p hfp using fun i => (v i).2
  refine ⟨k, p, fun i => a i • f i, ?_⟩
  simpa [hfp] using hv

/-- A finite projective module with values of functionals generating R is a progenerator. -/
theorem hom_qab_pro_of_generator [hf : Module.Finite R P] [hp : Module.Projective R P] {ι : Type*}
    [Fintype ι] {m : ι → P} {l : ι → P →ₗ[R] R} (h : ∑ i, l i (m i) = 1) : HomQabPro R P :=
  ⟨hf, hp, ⟨fun {a b} hab => by
    have h1 (c : R) : c = ∑ i, l i (c • m i) := by simp [← Finset.mul_sum, h]
    rw [h1 a, h1 b]
    exact Finset.sum_congr rfl fun i _ => by rw [hab]⟩⟩

theorem hom_qab_pro_self : HomQabPro R R :=
  ⟨inferInstance, inferInstance, inferInstance⟩

theorem hom_qab_pro_pi (n : ℕ) : HomQabPro R (Fin (n + 1) → R) :=
  hom_qab_pro_of_generator (ι := Unit) (m := fun _ => Pi.single 0 1)
    (l := fun _ => LinearMap.proj 0) (by simp)

theorem hom_qab_pro_tensor {Q : Type*} [AddCommGroup Q] [Module R Q] (hP : HomQabPro R P)
    (hQ : HomQabPro R Q) : HomQabPro R (P ⊗[R] Q) := by
  haveI := hP.finite
  haveI := hP.projective
  haveI := hQ.finite
  haveI := hQ.projective
  obtain ⟨n, m, l, h⟩ := hom_qab_generator hP
  obtain ⟨n', m', l', h'⟩ := hom_qab_generator hQ
  refine hom_qab_pro_of_generator (ι := Fin n × Fin n') (m := fun i => m i.1 ⊗ₜ m' i.2)
    (l := fun i => LinearMap.mul' R R ∘ₗ TensorProduct.map (l i.1) (l' i.2)) ?_
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, h, h']

theorem hom_qab_pro_base (S : Type*) [CommRing S] [Algebra R S] (hP : HomQabPro R P) :
    HomQabPro S (S ⊗[R] P) := by
  haveI := hP.finite
  haveI := hP.projective
  obtain ⟨n, m, l, h⟩ := hom_qab_generator hP
  refine hom_qab_pro_of_generator (m := fun i => 1 ⊗ₜ m i)
    (l := fun i => (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ
      (l i).baseChange S) ?_
  simp [← Finset.sum_smul, h]

end Pro

/-! ### Endomorphism algebras -/

section End

variable {R : Type*} [CommRing R] {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
  [Module R Q]

/-- An endomorphism in terms of a dual basis. -/
theorem hom_qab_end_basis {ι : Type*} [Fintype ι] {m : ι → P} {l : ι → P →ₗ[R] R}
    (h : ∀ p, ∑ i, l i p • m i = p) (f : Module.End R P) :
    ∑ i, ∑ j, l j (f (m i)) • (l i).smulRight (m j) = f := by
  ext p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
  conv_rhs => rw [← h p, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [map_smul, ← h (f (m i)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- End(P) ⊗ End(Q) = End(P ⊗ Q), for finite projective modules. -/
theorem hom_qab_end_tensor [Module.Finite R P] [Module.Projective R P] [Module.Finite R Q]
    [Module.Projective R Q] : Function.Bijective
      (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := P) (N := Q)) := by
  obtain ⟨n, m, l, h⟩ := hom_qab_dual_basis R P
  obtain ⟨n', m', l', h'⟩ := hom_qab_dual_basis R Q
  let L (i : Fin n × Fin n') : P ⊗[R] Q →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map (l i.1) (l' i.2)
  let M (i : Fin n × Fin n') : P ⊗[R] Q := m i.1 ⊗ₜ m' i.2
  have hL (p : P ⊗[R] Q) : ∑ i, L i p • M i = p := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
    | tmul p q =>
      conv_rhs => rw [← h p, ← h' q]
      simp only [Fintype.sum_prod_type]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TensorProduct.smul_tmul_smul]
      rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    have h1 (t : Module.End R P ⊗[R] Module.End R Q) :
        ∑ i, ∑ j, L j (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) t (M i)) •
        ((l i.1).smulRight (m j.1) ⊗ₜ[R] (l' i.2).smulRight (m' j.2)) = t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]
      | tmul f g =>
        conv_rhs => rw [← hom_qab_end_basis h f, ← hom_qab_end_basis h' g]
        simp only [Fintype.sum_prod_type]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [TensorProduct.smul_tmul_smul]
        rfl
    rw [← h1 t, ht]
    simp
  · intro T
    refine ⟨∑ i, ∑ j, L j (T (M i)) •
      ((l i.1).smulRight (m j.1) ⊗ₜ[R] (l' i.2).smulRight (m' j.2)), ?_⟩
    conv_rhs => rw [← hom_qab_end_basis hL T]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact TensorProduct.ext' fun p q => TensorProduct.smul_tmul_smul _ _ _ _

theorem hom_qab_end_base_tmul (S : Type*) [CommRing S] [Algebra R S] (s t : S)
    (f : Module.End R P) (p : P) :
    LinearMap.tensorProductEnd R S P (s ⊗ₜ f) (t ⊗ₜ p) = (s * t) ⊗ₜ f p := by
  show s • (t ⊗ₜ[R] f p) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- S ⊗ End(P) = End(S ⊗ P), for a finite projective module. -/
theorem hom_qab_end_base (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R P]
    [Module.Projective R P] : Function.Bijective (LinearMap.tensorProductEnd R S P) := by
  obtain ⟨n, m, l, h⟩ := hom_qab_dual_basis R P
  let L (i : Fin n) : S ⊗[R] P →ₗ[S] S :=
    (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ (l i).baseChange S
  have hLt (i) (s : S) (p : P) : L i (s ⊗ₜ p) = l i p • s := by simp [L]
  have hL (p : S ⊗[R] P) : ∑ i, L i p • ((1 : S) ⊗ₜ[R] m i) = p := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
    | tmul s p =>
      conv_rhs => rw [← h p]
      simp only [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hLt, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    have h1 (t : S ⊗[R] Module.End R P) :
        ∑ i, ∑ j, L j (LinearMap.tensorProductEnd R S P t (1 ⊗ₜ m i)) •
        ((1 : S) ⊗ₜ[R] (l i).smulRight (m j)) = t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]
      | tmul s f =>
        conv_rhs => rw [← hom_qab_end_basis h f]
        simp only [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hom_qab_end_base_tmul, mul_one, hLt, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          TensorProduct.smul_tmul]
    rw [← h1 t, ht]
    simp
  · intro T
    refine ⟨∑ i, ∑ j, L j (T (1 ⊗ₜ m i)) • ((1 : S) ⊗ₜ[R] (l i).smulRight (m j)), ?_⟩
    conv_rhs => rw [← hom_qab_end_basis hL T]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    ext p
    show LinearMap.tensorProductEnd R S P (1 ⊗ₜ _) (1 ⊗ₜ p) = L i (1 ⊗ₜ p) • (1 ⊗ₜ m j)
    rw [hom_qab_end_base_tmul, hLt, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_one,
      LinearMap.smulRight_apply, TensorProduct.smul_tmul]

/-- The isomorphism End(P) ⊗ End(Q) = End(P ⊗ Q). -/
noncomputable def homQabEndTensor (hP : HomQabPro R P) (hQ : HomQabPro R Q) :
    Module.End R P ⊗[R] Module.End R Q ≃ₐ[R] Module.End R (P ⊗[R] Q) :=
  haveI := hP.finite
  haveI := hP.projective
  haveI := hQ.finite
  haveI := hQ.projective
  AlgEquiv.ofBijective _ hom_qab_end_tensor

/-- The isomorphism S ⊗ End(P) = End(S ⊗ P). -/
noncomputable def homQabEndBase (S : Type*) [CommRing S] [Algebra R S] (hP : HomQabPro R P) :
    S ⊗[R] Module.End R P ≃ₐ[S] Module.End S (S ⊗[R] P) :=
  haveI := hP.finite
  haveI := hP.projective
  AlgEquiv.ofBijective _ (hom_qab_end_base S)

end End

/-! ### Operations on Azumaya algebras -/

section Azumaya

variable {R : Type*} [CommRing R] {X Y : Type*} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y]

/-- An Azumaya algebra is a progenerator. -/
theorem hom_qab_az_pro (h : IsAzumaya R X) : HomQabPro R X :=
  ⟨h.toFinite, h.toProjective, h.toFaithfulSMul⟩

/-- X ⊗ Y is an Azumaya algebra. -/
theorem hom_qab_az_tensor (hX : IsAzumaya R X) (hY : IsAzumaya R Y) : IsAzumaya R (X ⊗[R] Y) := by
  have hp := hom_qab_pro_tensor (hom_qab_az_pro hX) (hom_qab_az_pro hY)
  haveI := hp.finite
  haveI := hp.projective
  haveI := hp.faithful
  let e : (X ⊗[R] Xᵐᵒᵖ) ⊗[R] (Y ⊗[R] Yᵐᵒᵖ) ≃ₐ[R] (X ⊗[R] Y) ⊗[R] (X ⊗[R] Y)ᵐᵒᵖ :=
    (Algebra.TensorProduct.tensorTensorTensorComm R R X Xᵐᵒᵖ Y Yᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.opAlgEquiv R R X Y))
  let d : (X ⊗[R] Xᵐᵒᵖ) ⊗[R] (Y ⊗[R] Yᵐᵒᵖ) ≃ₐ[R] Module.End R (X ⊗[R] Y) :=
    (Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ hX.bij)
      (AlgEquiv.ofBijective _ hY.bij)).trans
      (homQabEndTensor (hom_qab_az_pro hX) (hom_qab_az_pro hY))
  have h1 : ((AlgHom.mulLeftRight R (X ⊗[R] Y)).comp e.toAlgHom).toLinearMap =
      d.toAlgHom.toLinearMap := by
    refine TensorProduct.ext_fourfold' fun a a' b b' => TensorProduct.ext' fun x y => ?_
    have he : e ((a ⊗ₜ a') ⊗ₜ (b ⊗ₜ b')) = (a ⊗ₜ b) ⊗ₜ op (a'.unop ⊗ₜ b'.unop) := rfl
    show AlgHom.mulLeftRight R (X ⊗[R] Y) (e ((a ⊗ₜ a') ⊗ₜ (b ⊗ₜ b'))) (x ⊗ₜ y) =
      AlgHom.mulLeftRight R X (a ⊗ₜ a') x ⊗ₜ AlgHom.mulLeftRight R Y (b ⊗ₜ b') y
    rw [he, AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply,
      unop_op, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  refine ⟨?_⟩
  have h2 : ⇑(AlgHom.mulLeftRight R (X ⊗[R] Y)) ∘ e = d := funext fun t => LinearMap.congr_fun h1 t
  exact (Function.Bijective.of_comp_iff _ e.bijective).1 (h2 ▸ d.bijective)

/-- The opposite of an Azumaya algebra is an Azumaya algebra. -/
theorem hom_qab_az_op (hX : IsAzumaya R X) : IsAzumaya R Xᵐᵒᵖ := by
  haveI := hX.toFinite
  haveI := hX.toProjective
  haveI := hX.toFaithfulSMul
  haveI : Module.Projective R Xᵐᵒᵖ := Module.Projective.of_equiv (opLinearEquiv R)
  haveI : Module.Finite R Xᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv R)
  haveI : FaithfulSMul R Xᵐᵒᵖ := ⟨fun {a b} h => FaithfulSMul.eq_of_smul_eq_smul (α := X)
    fun x => op_injective (h (op x))⟩
  let e : X ⊗[R] Xᵐᵒᵖ ≃ₐ[R] Xᵐᵒᵖ ⊗[R] Xᵐᵒᵖᵐᵒᵖ :=
    (Algebra.TensorProduct.comm R X Xᵐᵒᵖ).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.opOp R X))
  let d : X ⊗[R] Xᵐᵒᵖ ≃ₐ[R] Module.End R Xᵐᵒᵖ :=
    (AlgEquiv.ofBijective _ hX.bij).trans ((opLinearEquiv R (M := X)).algConj R)
  have h1 : (AlgHom.mulLeftRight R Xᵐᵒᵖ).comp e.toAlgHom = d.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun a b => LinearMap.ext fun x => ?_
    simp [e, d, LinearEquiv.algConj, LinearEquiv.conj_apply, mul_assoc]
  refine ⟨?_⟩
  have h2 : ⇑(AlgHom.mulLeftRight R Xᵐᵒᵖ) ∘ e = d := congrArg DFunLike.coe h1
  exact (Function.Bijective.of_comp_iff _ e.bijective).1 (h2 ▸ d.bijective)

/-- A linear map from S ⊗ (X ⊗ Y) is multiplicative if it is so on pure tensors. -/
theorem hom_qab_mul_of_tmul {X Y S T : Type*} [Semiring X] [Algebra R X] [Semiring Y]
    [Algebra R Y] [CommRing S] [Algebra R S] [Semiring T] [Algebra S T]
    (f : S ⊗[R] (X ⊗[R] Y) →ₗ[S] T) (h : ∀ (s t : S) (x x' : X) (y y' : Y),
      f ((s * t) ⊗ₜ ((x * x') ⊗ₜ (y * y'))) = f (s ⊗ₜ (x ⊗ₜ y)) * f (t ⊗ₜ (x' ⊗ₜ y')))
    (s t : S) (a b : X ⊗[R] Y) : f ((s * t) ⊗ₜ (a * b)) = f (s ⊗ₜ a) * f (t ⊗ₜ b) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [zero_mul, TensorProduct.tmul_zero, map_zero]
  | add a a' ha ha' => simp only [add_mul, TensorProduct.tmul_add, map_add, ha, ha']
  | tmul x y =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [mul_zero, TensorProduct.tmul_zero, map_zero]
    | add a a' ha ha' => simp only [mul_add, TensorProduct.tmul_add, map_add, ha, ha']
    | tmul x' y' => rw [Algebra.TensorProduct.tmul_mul_tmul, h]

/-- S ⊗ (X ⊗ Y) = (S ⊗ X) ⊗ (S ⊗ Y), over S on the right side. -/
noncomputable def homQabBaseTensor (S : Type*) [CommRing S] [Algebra R S] (X Y : Type*)
    [Semiring X] [Algebra R X] [Semiring Y] [Algebra R Y] :
    S ⊗[R] (X ⊗[R] Y) ≃ₐ[S] (S ⊗[R] X) ⊗[S] (S ⊗[R] Y) :=
  AlgEquiv.ofBijective (Algebra.TensorProduct.algHomOfLinearMapTensorProduct
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S X Y).toLinearMap
    (fun s t a b => hom_qab_mul_of_tmul _ (fun s t x x' y y' =>
      ((congrArg₂ (fun (p : S ⊗[R] X) (q : S ⊗[R] Y) => p ⊗ₜ[S] q)
        (Algebra.TensorProduct.tmul_mul_tmul s t x x').symm
        ((congrArg (fun c : S => c ⊗ₜ[R] (y * y')) (mul_one (1 : S)).symm).trans
          (Algebra.TensorProduct.tmul_mul_tmul (1 : S) 1 y y').symm)).trans
        (Algebra.TensorProduct.tmul_mul_tmul (R := S) (s ⊗ₜ[R] x) (t ⊗ₜ[R] x')
          ((1 : S) ⊗ₜ[R] y) ((1 : S) ⊗ₜ[R] y')).symm)) s t a b) rfl)
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S X Y).bijective

/-- The base change of an Azumaya algebra is an Azumaya algebra. -/
theorem hom_qab_az_base (S : Type*) [CommRing S] [Algebra R S] (hX : IsAzumaya R X) :
    IsAzumaya S (S ⊗[R] X) := by
  have hp := hom_qab_pro_base S (hom_qab_az_pro hX)
  haveI := hp.finite
  haveI := hp.projective
  haveI := hp.faithful
  let d : S ⊗[R] (X ⊗[R] Xᵐᵒᵖ) ≃ₐ[S] Module.End S (S ⊗[R] X) :=
    (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofBijective _ hX.bij)).trans
      (homQabEndBase S (hom_qab_az_pro hX))
  let e : S ⊗[R] (X ⊗[R] Xᵐᵒᵖ) ≃ₐ[S] (S ⊗[R] X) ⊗[S] (S ⊗[R] X)ᵐᵒᵖ :=
    (homQabBaseTensor S X Xᵐᵒᵖ).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl ((Algebra.TensorProduct.congr
      (AlgEquiv.toOpposite S S) AlgEquiv.refl).trans (Algebra.TensorProduct.opAlgEquiv R S S X)))
  have h1 : (AlgHom.mulLeftRight S (S ⊗[R] X)).comp e.toAlgHom = d.toAlgHom := by
    refine Algebra.TensorProduct.ext (by ext) (Algebra.TensorProduct.ext' fun a b => ?_)
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring
      (LinearMap.ext fun x => ?_))
    have he : e (1 ⊗ₜ (a ⊗ₜ b)) = (1 ⊗ₜ a) ⊗ₜ op (1 ⊗ₜ b.unop) := rfl
    show AlgHom.mulLeftRight S (S ⊗[R] X) (e (1 ⊗ₜ (a ⊗ₜ b))) (1 ⊗ₜ x) =
      LinearMap.tensorProductEnd R S X (1 ⊗ₜ AlgHom.mulLeftRight R X (a ⊗ₜ b)) (1 ⊗ₜ x)
    rw [he, hom_qab_end_base_tmul, AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply, unop_op,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have h2 : ⇑(AlgHom.mulLeftRight S (S ⊗[R] X)) ∘ e = d := congrArg DFunLike.coe h1
  exact ⟨(Function.Bijective.of_comp_iff _ e.bijective).1 (h2 ▸ d.bijective)⟩

/-- T ⊗ (S ⊗ X) = T ⊗ X. -/
noncomputable def homQabCancel (S T : Type*) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (X : Type*) [Ring X] [Algebra R X] :
    T ⊗[R] X ≃ₐ[T] T ⊗[S] (S ⊗[R] X) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T X).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp)

theorem hom_qab_cancel_tmul (S T : Type*) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (t : T) (x : X) :
    homQabCancel (R := R) S T X (t ⊗ₜ x) = t ⊗ₜ (1 ⊗ₜ x) := rfl

end Azumaya

/-! ### Brauer equivalence -/

section Congr

variable {R : Type*} [CommRing R] {A B C D E E' G G' : Type*} [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [Semiring D] [Algebra R D] [Semiring E]
  [Algebra R E] [Semiring E'] [Algebra R E'] [Semiring G] [Algebra R G] [Semiring G'] [Algebra R G']

/-- The tensor product of two isomorphisms. -/
noncomputable def homQabCongr (e : A ≃ₐ[R] C) (f : B ≃ₐ[R] D) : A ⊗[R] B ≃ₐ[R] C ⊗[R] D :=
  Algebra.TensorProduct.congr e f

/-- The base change of an isomorphism. -/
noncomputable def homQabCongrBase (S : Type*) [CommRing S] [Algebra R S] (f : B ≃ₐ[R] D) :
    S ⊗[R] B ≃ₐ[S] S ⊗[R] D :=
  Algebra.TensorProduct.congr AlgEquiv.refl f

theorem hom_qab_congr_base_tmul (S : Type*) [CommRing S] [Algebra R S] (f : B ≃ₐ[R] D) (s : S)
    (b : B) : homQabCongrBase S f (s ⊗ₜ b) = s ⊗ₜ f b := rfl

/-- The rearrangement that proves transitivity. -/
noncomputable def homQabCongrTrans (e : A ⊗[R] E ≃ₐ[R] B ⊗[R] E') (f : B ⊗[R] G ≃ₐ[R] C ⊗[R] G') :
    A ⊗[R] (E ⊗[R] G) ≃ₐ[R] C ⊗[R] (G' ⊗[R] E') :=
  (Algebra.TensorProduct.assoc R A E G).symm.trans <|
  (homQabCongr e AlgEquiv.refl).trans <|
  (Algebra.TensorProduct.assoc R B E' G).trans <|
  (homQabCongr AlgEquiv.refl (Algebra.TensorProduct.comm R E' G)).trans <|
  (Algebra.TensorProduct.assoc R B G E').symm.trans <|
  (homQabCongr f AlgEquiv.refl).trans (Algebra.TensorProduct.assoc R C G' E')

/-- The rearrangement for tensor products. -/
noncomputable def homQabCongrTensor (e : A ⊗[R] E ≃ₐ[R] B ⊗[R] E') (f : C ⊗[R] G ≃ₐ[R] D ⊗[R] G') :
    (A ⊗[R] C) ⊗[R] (E ⊗[R] G) ≃ₐ[R] (B ⊗[R] D) ⊗[R] (E' ⊗[R] G') :=
  (Algebra.TensorProduct.tensorTensorTensorComm R R A C E G).trans <|
  (homQabCongr e f).trans (Algebra.TensorProduct.tensorTensorTensorComm R R B E' D G')

/-- The rearrangement for an algebra with trivial class. -/
noncomputable def homQabCongrSplit (e : A ⊗[R] E ≃ₐ[R] R ⊗[R] E') :
    A ⊗[R] (E ⊗[R] G) ≃ₐ[R] E' ⊗[R] G :=
  (Algebra.TensorProduct.assoc R A E G).symm.trans <|
  homQabCongr (e.trans (Algebra.TensorProduct.lid R E')) AlgEquiv.refl

/-- The rearrangement for base change. -/
noncomputable def homQabCongrChange (S : Type*) [CommRing S] [Algebra R S]
    (e : A ⊗[R] E ≃ₐ[R] B ⊗[R] E') :
    (S ⊗[R] A) ⊗[S] (S ⊗[R] E) ≃ₐ[S] (S ⊗[R] B) ⊗[S] (S ⊗[R] E') :=
  (homQabBaseTensor (R := R) S A E).symm.trans <|
  (homQabCongrBase (R := R) S e).trans (homQabBaseTensor (R := R) S B E')

end Congr

section Equivalence

variable (R : Type u) [CommRing R]

/-- Brauer equivalence over a commutative ring (Auslander–Goldman): X ⊗ End(P) ≅ Y ⊗ End(Q) for
progenerators P and Q. -/
def HomQabEqv (X Y : Type u) [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] : Prop :=
  ∃ (P Q : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : AddCommGroup Q) (_ : Module R Q),
    HomQabPro R P ∧ HomQabPro R Q ∧
      Nonempty (X ⊗[R] Module.End R P ≃ₐ[R] Y ⊗[R] Module.End R Q)

variable {R} {X Y Z W : Type u} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] [Ring Z]
  [Algebra R Z] [Ring W] [Algebra R W]

theorem hom_qab_eqv_of_equiv (e : X ≃ₐ[R] Y) : HomQabEqv R X Y :=
  ⟨R, R, _, _, _, _, hom_qab_pro_self, hom_qab_pro_self,
    ⟨homQabCongr e AlgEquiv.refl⟩⟩

theorem hom_qab_eqv_symm (h : HomQabEqv R X Y) : HomQabEqv R Y X := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, ⟨e⟩⟩ := h
  exact ⟨Q, P, _, _, _, _, hQ, hP, ⟨e.symm⟩⟩

theorem hom_qab_eqv_trans (h : HomQabEqv R X Y) (h' : HomQabEqv R Y Z) : HomQabEqv R X Z := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, ⟨e⟩⟩ := h
  obtain ⟨P', Q', _, _, _, _, hP', hQ', ⟨e'⟩⟩ := h'
  refine ⟨P ⊗[R] P', Q' ⊗[R] Q, _, _, _, _, hom_qab_pro_tensor hP hP', hom_qab_pro_tensor hQ' hQ,
    ⟨?_⟩⟩
  exact (homQabCongr AlgEquiv.refl (homQabEndTensor hP hP').symm).trans <|
    (homQabCongrTrans e e').trans <| homQabCongr AlgEquiv.refl (homQabEndTensor hQ' hQ)

theorem hom_qab_eqv_tensor (h : HomQabEqv R X Y) (h' : HomQabEqv R Z W) :
    HomQabEqv R (X ⊗[R] Z) (Y ⊗[R] W) := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, ⟨e⟩⟩ := h
  obtain ⟨P', Q', _, _, _, _, hP', hQ', ⟨e'⟩⟩ := h'
  refine ⟨P ⊗[R] P', Q ⊗[R] Q', _, _, _, _, hom_qab_pro_tensor hP hP', hom_qab_pro_tensor hQ hQ',
    ⟨?_⟩⟩
  exact (homQabCongr AlgEquiv.refl (homQabEndTensor hP hP').symm).trans <|
    (homQabCongrTensor e e').trans <| homQabCongr AlgEquiv.refl (homQabEndTensor hQ hQ')

theorem hom_qab_eqv_base (S : Type u) [CommRing S] [Algebra R S] (h : HomQabEqv R X Y) :
    HomQabEqv S (S ⊗[R] X) (S ⊗[R] Y) := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, ⟨e⟩⟩ := h
  refine ⟨S ⊗[R] P, S ⊗[R] Q, _, _, _, _, hom_qab_pro_base S hP, hom_qab_pro_base S hQ, ⟨?_⟩⟩
  exact (homQabCongr AlgEquiv.refl (homQabEndBase S hP).symm).trans <|
    (homQabCongrChange S e).trans <|
    homQabCongr AlgEquiv.refl (homQabEndBase S hQ)

/-- The algebra End(R) is R. -/
noncomputable def homQabEndSelf (R : Type*) [CommRing R] : R ≃ₐ[R] Module.End R R :=
  AlgEquiv.ofBijective (Algebra.ofId R _) ⟨fun a b h => by
    simpa [Algebra.ofId_apply] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, by ext; simp [Algebra.ofId_apply]⟩⟩

/-- End(P) is trivial in the Brauer group. -/
theorem hom_qab_eqv_end {P : Type u} [AddCommGroup P] [Module R P] (hP : HomQabPro R P) :
    HomQabEqv R (Module.End R P) R :=
  ⟨R, P, _, _, _, _, hom_qab_pro_self, hP, ⟨(Algebra.TensorProduct.comm R _ _).trans
    (homQabCongr (homQabEndSelf R).symm AlgEquiv.refl)⟩⟩

/-- The class of the opposite algebra is the inverse class. -/
theorem hom_qab_eqv_op_mul (hX : IsAzumaya R X) : HomQabEqv R (Xᵐᵒᵖ ⊗[R] X) R :=
  hom_qab_eqv_trans (hom_qab_eqv_of_equiv
    ((Algebra.TensorProduct.comm R _ _).trans (AlgEquiv.ofBijective _ hX.bij)))
    (hom_qab_eqv_end (hom_qab_az_pro hX))

/-- Brauer equivalence passes to the opposite algebras. -/
theorem hom_qab_eqv_op (hX : IsAzumaya R X) (hY : IsAzumaya R Y) (h : HomQabEqv R X Y) :
    HomQabEqv R Xᵐᵒᵖ Yᵐᵒᵖ := by
  have hr {A : Type u} [Ring A] [Algebra R A] : HomQabEqv R A A :=
    hom_qab_eqv_of_equiv AlgEquiv.refl
  have h1 : HomQabEqv R (Y ⊗[R] Yᵐᵒᵖ) R := hom_qab_eqv_trans
    (hom_qab_eqv_of_equiv (Algebra.TensorProduct.comm R Y Yᵐᵒᵖ)) (hom_qab_eqv_op_mul hY)
  have a1 : HomQabEqv R Xᵐᵒᵖ (Xᵐᵒᵖ ⊗[R] R) :=
    hom_qab_eqv_of_equiv (Algebra.TensorProduct.rid R R Xᵐᵒᵖ).symm
  have a2 : HomQabEqv R (Xᵐᵒᵖ ⊗[R] R) (Xᵐᵒᵖ ⊗[R] (Y ⊗[R] Yᵐᵒᵖ)) :=
    hom_qab_eqv_tensor hr (hom_qab_eqv_symm h1)
  have a3 : HomQabEqv R (Xᵐᵒᵖ ⊗[R] (Y ⊗[R] Yᵐᵒᵖ)) ((Xᵐᵒᵖ ⊗[R] Y) ⊗[R] Yᵐᵒᵖ) :=
    hom_qab_eqv_of_equiv (Algebra.TensorProduct.assoc R Xᵐᵒᵖ Y Yᵐᵒᵖ).symm
  have a4 : HomQabEqv R ((Xᵐᵒᵖ ⊗[R] Y) ⊗[R] Yᵐᵒᵖ) ((Xᵐᵒᵖ ⊗[R] X) ⊗[R] Yᵐᵒᵖ) :=
    hom_qab_eqv_tensor (hom_qab_eqv_tensor hr (hom_qab_eqv_symm h)) hr
  have a5 : HomQabEqv R ((Xᵐᵒᵖ ⊗[R] X) ⊗[R] Yᵐᵒᵖ) (R ⊗[R] Yᵐᵒᵖ) :=
    hom_qab_eqv_tensor (hom_qab_eqv_op_mul hX) hr
  have a6 : HomQabEqv R (R ⊗[R] Yᵐᵒᵖ) Yᵐᵒᵖ :=
    hom_qab_eqv_of_equiv (Algebra.TensorProduct.lid R Yᵐᵒᵖ)
  exact hom_qab_eqv_trans a1 <| hom_qab_eqv_trans a2 <| hom_qab_eqv_trans a3 <|
    hom_qab_eqv_trans a4 <| hom_qab_eqv_trans a5 a6

/-- **An Azumaya algebra with trivial class is End(P)** for a progenerator P. -/
theorem hom_qab_split (hX : IsAzumaya R X) (h : HomQabEqv R X R) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P), HomQabPro R P ∧
      Nonempty (X ≃ₐ[R] Module.End R P) := by
  obtain ⟨P, Q, _, _, _, _, hP, hQ, ⟨e⟩⟩ := h
  -- a progenerator `V` with a vector `i` and a functional `l` such that `l i = 1`
  obtain ⟨V, _, _, i, l, hil, ⟨Q', _, _, hQ', ⟨T⟩⟩⟩ : ∃ (V : Type u) (_ : AddCommGroup V)
      (_ : Module R V) (i : V) (l : V →ₗ[R] R), l i = 1 ∧ ∃ (Q' : Type u) (_ : AddCommGroup Q')
      (_ : Module R Q'), HomQabPro R Q' ∧
        Nonempty (X ⊗[R] Module.End R V ≃ₐ[R] Module.End R Q') := by
    obtain ⟨n, m, l, h⟩ := hom_qab_generator hP
    have hU : HomQabPro R (ULift.{u} (Fin (n + 1)) → R) := by
      refine hom_qab_pro_of_generator (ι := Unit) (m := fun _ => Pi.single ⟨0⟩ 1)
        (l := fun _ => LinearMap.proj ⟨0⟩) (by simp)
    refine ⟨P ⊗[R] (ULift.{u} (Fin (n + 1)) → R), _, _,
      ∑ k : Fin n, m k ⊗ₜ Pi.single ⟨k.castSucc⟩ 1,
      ∑ k : Fin n, LinearMap.mul' R R ∘ₗ TensorProduct.map (l k) (LinearMap.proj ⟨k.castSucc⟩),
      ?_, Q ⊗[R] (ULift.{u} (Fin (n + 1)) → R), _, _, hom_qab_pro_tensor hQ hU, ⟨?_⟩⟩
    · simp [LinearMap.sum_apply, Pi.single_apply, ULift.ext_iff, h]
    · exact (homQabCongr AlgEquiv.refl (homQabEndTensor hP hU).symm).trans <|
        (homQabCongrSplit e).trans <| homQabEndTensor hQ hU
  haveI := hQ'.finite
  haveI := hQ'.projective
  haveI := hX.toFaithfulSMul
  let c : Module.End R V := l.smulRight i
  have hc (f : Module.End R V) : c * f * c = l (f i) • c := by
    ext v
    simp [c, smul_smul, mul_comm]
  have hcc : c * c = c := by simpa [hil] using hc 1
  -- the map `a ⊗ f ↦ l (f i) a`
  let r : X ⊗[R] Module.End R V →ₗ[R] X :=
    TensorProduct.rid R X ∘ₗ (l ∘ₗ LinearMap.applyₗ i).lTensor X
  have hr (a f) : r (a ⊗ₜ f) = l (f i) • a := by simp [r]
  have hrc (t : X ⊗[R] Module.End R V) :
      ((1 : X) ⊗ₜ[R] c) * t * ((1 : X) ⊗ₜ[R] c) = r t ⊗ₜ[R] c := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [mul_add, add_mul, ha, hb, map_add, TensorProduct.add_tmul]
    | tmul a f =>
      rw [hr, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hc,
        one_mul, mul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  let p : Module.End R Q' := T (1 ⊗ₜ c)
  have hp : p * p = p := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcc]
  have hT1 (a : X) : p * T (a ⊗ₜ c) = T (a ⊗ₜ c) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcc]
  have hT2 (a : X) : T (a ⊗ₜ c) * p = T (a ⊗ₜ c) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hcc]
  let L := LinearMap.range p
  have hpL (q : L) : p q = q := by
    obtain ⟨_, q, rfl⟩ := q
    exact LinearMap.congr_fun hp q
  let pr : Q' →ₗ[R] L := p.rangeRestrict
  have hpr : pr ∘ₗ L.subtype = LinearMap.id := by
    ext q
    exact hpL q
  have hpr' : L.subtype ∘ₗ pr = p := by ext; rfl
  haveI : Module.Finite R L := Module.Finite.range p
  haveI : Module.Projective R L := Module.Projective.of_split _ _ hpr
  let g : X →ₐ[R] Module.End R L := AlgHom.ofLinearMap
    { toFun := fun a => pr ∘ₗ T (a ⊗ₜ c) ∘ₗ L.subtype
      map_add' := fun a b => by
        rw [TensorProduct.add_tmul, map_add, LinearMap.add_comp, LinearMap.comp_add]
      map_smul' := fun a b => by
        rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl }
    (by
      ext q
      show p (p q) = q
      rw [hpL, hpL])
    (fun a b => by
      have k : T ((a * b) ⊗ₜ c) = T (a ⊗ₜ c) * (p * T (b ⊗ₜ c)) := by
        rw [hT1, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hcc]
      show pr ∘ₗ T ((a * b) ⊗ₜ c) ∘ₗ L.subtype =
        pr ∘ₗ T (a ⊗ₜ c) ∘ₗ (L.subtype ∘ₗ pr) ∘ₗ T (b ⊗ₜ c) ∘ₗ L.subtype
      rw [k, hpr']
      rfl)
  have hg (a : X) : L.subtype ∘ₗ g a ∘ₗ pr = T (a ⊗ₜ c) := by
    show (L.subtype ∘ₗ pr) ∘ₗ T (a ⊗ₜ c) ∘ₗ L.subtype ∘ₗ pr = _
    rw [hpr', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, hT2, hT1]
  have hb : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      have h1 := hg a
      rw [ha, LinearMap.zero_comp, LinearMap.comp_zero] at h1
      have h2 : a ⊗ₜ[R] c = 0 := T.injective (by rw [← h1, map_zero])
      simpa [hr, c, hil] using congrArg r h2
    · intro f
      let y : Module.End R Q' := L.subtype ∘ₗ f ∘ₗ pr
      have hy : p * y * p = y := by
        rw [← hpr']
        show L.subtype ∘ₗ (pr ∘ₗ L.subtype) ∘ₗ f ∘ₗ (pr ∘ₗ L.subtype) ∘ₗ pr = y
        rw [hpr]
        rfl
      refine ⟨r (T.symm y), ?_⟩
      have h1 : T (r (T.symm y) ⊗ₜ c) = y := by
        rw [← hrc, map_mul, map_mul, T.apply_symm_apply, hy]
      show pr ∘ₗ T (r (T.symm y) ⊗ₜ c) ∘ₗ L.subtype = f
      rw [h1]
      show (pr ∘ₗ L.subtype) ∘ₗ f ∘ₗ (pr ∘ₗ L.subtype) = f
      rw [hpr]
      rfl
  refine ⟨L, _, _, ⟨inferInstance, inferInstance, ⟨fun {a b} hab => ?_⟩⟩,
    ⟨AlgEquiv.ofBijective g hb⟩⟩
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => hb.1 ?_
  rw [map_smul, map_smul]
  ext q
  exact congrArg Subtype.val (hab (g x q))

end Equivalence

/-! ### The Brauer group of a commutative ring -/

section Group

/-- An Azumaya algebra over R, in the universe of R. -/
structure HomQabAz (R : Type u) [CommRing R] where
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra R carrier]
  azumaya : IsAzumaya R carrier

attribute [instance] HomQabAz.ring HomQabAz.algebra

/-- Brauer equivalence of Azumaya algebras. -/
def homQabSetoid (R : Type u) [CommRing R] : Setoid (HomQabAz R) where
  r X Y := HomQabEqv R X.carrier Y.carrier
  iseqv := ⟨fun _ => hom_qab_eqv_of_equiv AlgEquiv.refl, hom_qab_eqv_symm, hom_qab_eqv_trans⟩

/-- **The Brauer group Br(R) of a commutative ring**: Azumaya algebras modulo Brauer equivalence. -/
def HomQabBr (R : Type u) [CommRing R] : Type (u + 1) := Quotient (homQabSetoid R)

variable {R : Type u} [CommRing R]

/-- The class of an Azumaya algebra. -/
def homQabClass (X : HomQabAz R) : HomQabBr R := Quotient.mk (homQabSetoid R) X

theorem hom_qab_class_eq {X Y : HomQabAz R} :
    homQabClass X = homQabClass Y ↔ HomQabEqv R X.carrier Y.carrier :=
  Quotient.eq (r := homQabSetoid R)

noncomputable instance : Add (HomQabBr R) where
  add := Quotient.map₂ (fun X Y => ⟨X.carrier ⊗[R] Y.carrier,
    hom_qab_az_tensor X.azumaya Y.azumaya⟩) fun _ _ h _ _ h' => hom_qab_eqv_tensor h h'

instance : Zero (HomQabBr R) where
  zero := homQabClass ⟨R, IsAzumaya.id R⟩

instance : Neg (HomQabBr R) where
  neg := Quotient.map (fun X => ⟨X.carrierᵐᵒᵖ, hom_qab_az_op X.azumaya⟩) fun X Y h =>
    hom_qab_eqv_op X.azumaya Y.azumaya h

/-- The group structure: the sum is the tensor product, zero is R, and the inverse is the opposite
algebra. -/
noncomputable instance homQabGroup : AddCommGroup (HomQabBr R) where
  add_assoc := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.assoc R _ _ _))
  zero_add := by
    rintro ⟨X⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.lid R _))
  add_zero := by
    rintro ⟨X⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.rid R R _))
  add_comm := by
    rintro ⟨X⟩ ⟨Y⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.comm R _ _))
  neg_add_cancel := by
    rintro ⟨X⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_op_mul X.azumaya)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-! ### Functoriality -/

section Map

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The base change Br(R) → Br(S), X ↦ S ⊗ X, for an R-algebra S. -/
noncomputable def homQabBase : HomQabBr R →+ HomQabBr S where
  toFun := Quotient.map (fun X => ⟨S ⊗[R] X.carrier, hom_qab_az_base S X.azumaya⟩)
    fun _ _ h => hom_qab_eqv_base S h
  map_zero' := hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.rid R S S))
  map_add' := by
    rintro ⟨X⟩ ⟨Y⟩
    exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (homQabBaseTensor S _ _))

variable {R S}

/-- **The functorial map Br(R) → Br(S)** of a ring homomorphism. -/
noncomputable def homQabMap (f : R →+* S) : HomQabBr R →+ HomQabBr S :=
  letI := f.toAlgebra
  homQabBase R S

theorem hom_qab_map_algebra : homQabMap (algebraMap R S) = homQabBase R S := by
  have h : (algebraMap R S).toAlgebra = ‹Algebra R S› := Algebra.algebra_ext _ _ fun _ => rfl
  unfold homQabMap
  rw [h]

theorem hom_qab_map_id : homQabMap (RingHom.id R) = AddMonoidHom.id _ := by
  have h := hom_qab_map_algebra (R := R) (S := R)
  rw [Algebra.id.map_eq_id] at h
  rw [h]
  refine AddMonoidHom.ext ?_
  rintro ⟨X⟩
  exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (Algebra.TensorProduct.lid R _))

omit [Algebra R S] in
/-- Br is a functor. -/
theorem hom_qab_map_comp {T : Type u} [CommRing T] (g : S →+* T) (f : R →+* S) (b : HomQabBr R) :
    homQabMap (g.comp f) b = homQabMap g (homQabMap f b) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨X⟩ := b
  exact hom_qab_class_eq.2 (hom_qab_eqv_of_equiv (homQabCancel S T _))

end Map

end Group

/-! ### Primitive vectors -/

section Primitive

/-- Every nonzero finite family over B is a multiple d·u of a primitive family u. A factorial ring
and its localizations have this property. It replaces Pic(B) = 0. -/
def HomQabPrimitive (B : Type*) [CommRing B] : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → B), w ≠ 0 → ∃ (d : B) (u : ι → B), (∀ i, w i = d * u i) ∧
    ∀ b c, (∀ i, b ∣ c * u i) → b ∣ c

theorem hom_qab_primitive_ufd (C : Type*) [CommRing C] [IsDomain C] [UniqueFactorizationMonoid C] :
    HomQabPrimitive C := by
  intro ι _ w hw
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid C) := inferInstance
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hw
  obtain ⟨u, h1, h2⟩ := Finset.extract_gcd w (s := Finset.univ) ⟨i0, Finset.mem_univ _⟩
  refine ⟨_, u, fun i => h1 i (Finset.mem_univ _), fun b c h => ?_⟩
  have h3 := Finset.dvd_gcd (s := Finset.univ) (f := fun i => c * u i) fun i _ => h i
  rw [Finset.gcd_mul_left, h2, mul_one] at h3
  exact h3.trans (normalize_associated c).dvd

theorem hom_qab_primitive_localization {C : Type*} [CommRing C] [IsDomain C]
    (hC : HomQabPrimitive C) (S : Submonoid C) (hS : S ≤ nonZeroDivisors C) (B : Type*)
    [CommRing B] [Algebra C B] [IsLocalization S B] : HomQabPrimitive B := by
  intro ι _ w hw
  have hinj := IsLocalization.injective B hS
  have hu (s : S) : IsUnit (algebraMap C B s) := IsLocalization.map_units B s
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S w
  choose v hv using hs
  have hv0 : v ≠ 0 := by
    rintro rfl
    refine hw (funext fun i => (hu s).mul_right_injective ?_)
    have := hv i
    simp only [Pi.zero_apply, map_zero, Algebra.smul_def] at this
    simp [← this]
  obtain ⟨d, u, h1, h2⟩ := hC ι v hv0
  obtain ⟨t, ht⟩ := hu s
  refine ⟨↑t⁻¹ * algebraMap C B d, fun i => algebraMap C B (u i), fun i => ?_, fun b c h => ?_⟩
  · have := hv i
    rw [h1, Algebra.smul_def, map_mul, ← ht] at this
    rw [mul_assoc, this, Units.inv_mul_cancel_left]
  · obtain ⟨⟨b0, s0⟩, hb⟩ := IsLocalization.surj S b
    obtain ⟨⟨c0, t0⟩, hc⟩ := IsLocalization.surj S c
    simp only at hb hc
    have h3 (i) : ∃ r, algebraMap C B b0 * r = algebraMap C B c0 * algebraMap C B (u i) := by
      obtain ⟨r, hr⟩ := h i
      obtain ⟨s', hs'⟩ := hu s0
      refine ⟨↑s'⁻¹ * r * algebraMap C B t0, ?_⟩
      rw [← hb, ← hc, ← hs']
      calc b * s' * (↑s'⁻¹ * r * algebraMap C B t0)
          = (s' * ↑s'⁻¹) * (b * r) * algebraMap C B t0 := by ring
        _ = _ := by rw [← hr, Units.mul_inv]; ring
    choose r hr using h3
    obtain ⟨s1, hs1⟩ := IsLocalization.exist_integer_multiples_of_finite S r
    choose r' hr' using hs1
    have h4 : b0 ∣ s1 * c0 := h2 _ _ fun i => ⟨r' i, hinj (by
      rw [map_mul, map_mul, map_mul, mul_assoc, ← hr, hr', Algebra.smul_def]; ring)⟩
    have h5 := (algebraMap C B).map_dvd h4
    rw [map_mul, (hu s1).dvd_mul_left, ← hb, (hu s0).mul_right_dvd, ← hc,
      (hu t0).dvd_mul_right] at h5
    exact h5

end Primitive

/-! ### The theorem of Skolem and Noether for endomorphism algebras -/

section Noether

variable {B : Type*} [CommRing B] [IsDomain B] {M N : Type*} [AddCommGroup M] [Module B M]
  [AddCommGroup N] [Module B N]

/-- If B has primitive vectors, an isomorphism End(M) ≅ End(N) comes from an isomorphism M ≅ N. -/
theorem hom_qab_noether (hB : HomQabPrimitive B) (hM : HomQabPro B M) (hN : HomQabPro B N)
    (φ : Module.End B M ≃ₐ[B] Module.End B N) :
    ∃ θ : M ≃ₗ[B] N, ∀ a m, θ (a m) = φ a (θ m) := by
  haveI := hM.finite
  haveI := hM.projective
  haveI := hN.finite
  haveI := hN.projective
  obtain ⟨n, e, l, hel⟩ := hom_qab_generator hM
  obtain ⟨r, f, ξ, hf⟩ := hom_qab_dual_basis B N
  obtain ⟨r', f', ξ', hf'⟩ := hom_qab_dual_basis B M
  have hN0 {c : B} {x : N} (h : c • x = 0) (hc : c ≠ 0) : x = 0 := by
    rw [← hf x]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := congrArg (ξ j) h
    rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h1
    rw [h1.resolve_left hc, zero_smul]
  have hN1 {c : B} {x : N} (h : c • x = 0) (hx : x ≠ 0) : c = 0 := by
    exact Classical.byContradiction fun hc => hx (hN0 h hc)
  let E (k j : Fin n) : Module.End B M := (l j).smulRight (e k)
  have hE (k j k' j' : Fin n) (ψ : Module.End B M) :
      E k j * ψ * E k' j' = l j (ψ (e k')) • E k j' := by
    ext m
    simp [E, smul_smul, mul_comm]
  obtain ⟨k0, j0, a, ha⟩ : ∃ k j a, φ (E k j) a ≠ 0 := by
    refine Classical.byContradiction fun h => ?_
    push_neg at h
    have h1 (k j) : E k j = 0 := φ.injective (by ext a; simp [h k j a])
    have h2 (k) : l k (e k) = 0 := by
      have := congrArg (l k) (LinearMap.congr_fun (h1 k k) (e k))
      simpa [E] using this
    simp [h2] at hel
  let w (k : Fin n) : N := φ (E k j0) a
  let W (i : Fin n × Fin r) : B := ξ i.2 (w i.1)
  obtain ⟨i0, hi0⟩ : ∃ i, ξ i (w k0) ≠ 0 := by
    refine Classical.byContradiction fun h => ?_
    push_neg at h
    refine ha ?_
    show w k0 = 0
    rw [← hf (w k0)]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, zero_smul]
  have hW : W ≠ 0 := fun h => hi0 (congrFun h (k0, i0))
  obtain ⟨d, u, hd, hu⟩ := hB _ W hW
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hi0 ((hd (k0, i0)).trans (zero_mul _))
  let v (k : Fin n) : N := ∑ j, u (k, j) • f j
  have hv (k) : d • v k = w k := by
    conv_rhs => rw [← hf (w k)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← hd (k, j)]
  have hξ (k j) : ξ j (v k) = u (k, j) := by
    have h1 : d * ξ j (v k) = d * u (k, j) := by
      rw [← smul_eq_mul, ← map_smul, hv, ← hd (k, j)]
    exact mul_left_cancel₀ hd0 h1
  have hv0 : v k0 ≠ 0 := fun h => ha (by
    show w k0 = 0
    rw [← hv, h, smul_zero])
  have hμ (j : Fin n) (x : N) : ∃ c : B, ∀ k, φ (E k j) x = c • v k := by
    let ψ := φ.symm ((ξ i0).smulRight x)
    have h1 (k) : ξ i0 (w k0) • φ (E k j) x = (l j (ψ (e k0)) * d) • v k := by
      have h2 := LinearMap.congr_fun (congrArg φ (hE k j k0 j0 ψ)) a
      rw [map_mul, map_mul, map_smul, φ.apply_symm_apply] at h2
      rw [mul_smul, hv]
      refine Eq.trans ?_ h2
      exact (map_smul (φ (E k j)) _ _).symm
    obtain ⟨c, hc⟩ := hu (ξ i0 (w k0)) (l j (ψ (e k0)) * d) fun i =>
      ⟨ξ i.2 (φ (E i.1 j) x), by
        have := congrArg (ξ i.2) (h1 i.1)
        rw [map_smul, map_smul, hξ, smul_eq_mul, smul_eq_mul] at this
        exact this.symm⟩
    refine ⟨c, fun k => sub_eq_zero.1 (hN0 (c := ξ i0 (w k0)) ?_ hi0)⟩
    rw [smul_sub, h1, hc, mul_smul, sub_self]
  choose μ hμ using hμ
  have hsum (k) : ∑ j, φ (E k j) (v j) = v k := by
    refine sub_eq_zero.1 (hN0 (c := d) ?_ hd0)
    rw [smul_sub, Finset.smul_sum, hv, sub_eq_zero]
    have h1 : ∑ j, E k j * E j j0 = E k j0 := by
      have h2 (j) : E k j * E j j0 = l j (e j) • E k j0 := by simpa using hE k j j j0 1
      rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.sum_smul, hel, one_smul]
    have h3 := LinearMap.congr_fun (congrArg φ h1) a
    rw [map_sum, LinearMap.sum_apply] at h3
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h3
    rw [← map_smul, hv, map_mul]
    rfl
  have hone : ∑ j, μ j (v j) = 1 := by
    refine sub_eq_zero.1 (hN1 (x := v k0) ?_ hv0)
    rw [sub_smul, Finset.sum_smul, one_smul, sub_eq_zero]
    exact (Finset.sum_congr rfl fun j _ => (hμ j (v j) k0).symm).trans (hsum k0)
  let θ : M →ₗ[B] N := ∑ k, LinearMap.applyₗ (v k) ∘ₗ φ.toLinearMap ∘ₗ
    (LinearMap.smulRightₗ (l k))
  have hθ (m) : θ m = ∑ k, φ ((l k).smulRight m) (v k) := by
    simp only [θ, LinearMap.sum_apply]
    rfl
  have h1 (a m) : θ (a m) = φ a (θ m) := by
    rw [hθ, hθ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (l k).smulRight (a m) = a * (l k).smulRight m := by ext; simp
    rw [this, map_mul]
    rfl
  have h2 (k) : θ (e k) = v k := (hθ _).trans (hsum k)
  have hμl (j) (x y : N) (c : B) : μ j (c • x + y) = c * μ j x + μ j y := by
    refine sub_eq_zero.1 (hN1 (x := v k0) ?_ hv0)
    rw [sub_smul, ← hμ, add_smul, mul_smul, ← hμ, ← hμ, map_add, map_smul, sub_self]
  let μ' (j) : N →ₗ[B] B :=
    { toFun := μ j
      map_add' := fun x y => by simpa using hμl j x y 1
      map_smul' := fun c x => by
        have h0 : μ j 0 = 0 := by simpa using hμl j 0 0 1
        simpa [h0] using hμl j x 0 c }
  refine ⟨LinearEquiv.ofBijective θ ⟨?_, fun x => ?_⟩, h1⟩
  · rw [injective_iff_map_eq_zero]
    intro m hm
    rw [← hf' m]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 := h1 ((ξ' i).smulRight (e k0)) m
    rw [hm, map_zero, LinearMap.smulRight_apply, map_smul, h2] at h3
    rw [hN1 h3 hv0, zero_smul]
  · refine ⟨∑ k, φ.symm ((μ' k).smulRight x) (e k), ?_⟩
    rw [map_sum]
    have h3 (k) : θ (φ.symm ((μ' k).smulRight x) (e k)) = μ k (v k) • x := by
      rw [h1, φ.apply_symm_apply, h2]
      rfl
    rw [Finset.sum_congr rfl fun k _ => h3 k, ← Finset.sum_smul, hone, one_smul]

end Noether

/-! ### Patching over two principal open sets -/

section Patch

variable {R : Type u} [CommRing R]

/-- A vector is in N if multiples by powers of f and of g are in N, and (f, g) = 1. -/
theorem hom_qab_mem_cover {M : Type*} [AddCommGroup M] [Module R M] {f g : R}
    (hfg : Ideal.span {f, g} = ⊤) (N : Submodule R M) (m : M) (h1 : ∃ n : ℕ, f ^ n • m ∈ N)
    (h2 : ∃ n : ℕ, g ^ n • m ∈ N) : m ∈ N := by
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N {f, g} hfg m ?_
  rintro ⟨_, rfl | rfl⟩
  · exact h1
  · exact h2

/-- Local generators of a module with a finite localization. -/
theorem hom_qab_local_fg {P P₁ : Type*} {A : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup P₁] [Module R P₁] [CommRing A] [Algebra R A] [Module A P₁]
    [IsScalarTower R A P₁] (f : R)
    [IsLocalization.Away f A] (j : P →ₗ[R] P₁) [IsLocalizedModule (Submonoid.powers f) j]
    [hP : Module.Finite A P₁] :
    ∃ s : Finset P, ∀ p, ∃ n : ℕ, f ^ n • p ∈ Submodule.span R (s : Set P) := by
  classical
  obtain ⟨s, hs⟩ := hP.1
  refine ⟨IsLocalizedModule.finsetIntegerMultiple (Submonoid.powers f) j s, fun x => ?_⟩
  obtain ⟨⟨_, n₁, rfl⟩, hn₁⟩ := multiple_mem_span_of_mem_localization_span (Submonoid.powers f) A
    (s : Set P₁) (IsLocalizedModule.mk' j x (1 : Submonoid.powers f)) (by rw [hs]; trivial)
  rw [Submonoid.smul_def, ← IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_one] at hn₁
  obtain ⟨⟨_, n₂, rfl⟩, hn₂⟩ := IsLocalizedModule.smul_mem_finsetIntegerMultiple_span
    (Submonoid.powers f) j _ s hn₁
  rw [Submonoid.smul_def] at hn₂
  refine ⟨n₂ + n₁, ?_⟩
  rw [pow_add, mul_smul]
  exact hn₂

variable {X : Type*} [Ring X] [Algebra R X]

/-- The action of X on a module P is locally faithful and full if this holds after localization. -/
theorem hom_qab_local_end {P P₁ A : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P]
    [AddCommGroup P₁] [Module R P₁] [CommRing A] [Algebra R A] [Module A P₁]
    [IsScalarTower R A P₁] (f : R) [IsLocalization.Away f A] (j : P →ₗ[R] P₁)
    [IsLocalizedModule (Submonoid.powers f) j] (ρ : A ⊗[R] X ≃ₐ[A] Module.End A P₁)
    (Ξ : X →ₐ[R] Module.End R P) (h : ∀ x p, j (Ξ x p) = ρ (1 ⊗ₜ x) (j p)) :
    (∀ x, Ξ x = 0 → ∃ n : ℕ, f ^ n • x = 0) ∧ ∀ φ, ∃ (n : ℕ) (x : X), Ξ x = f ^ n • φ := by
  let S := Submonoid.powers f
  constructor
  · intro x hx
    have h1 : ρ (1 ⊗ₜ x) = 0 := by
      ext q
      obtain ⟨⟨p, s⟩, hp⟩ := IsLocalizedModule.surj S j q
      refine IsLocalizedModule.smul_injective j s ?_
      simp only [LinearMap.zero_apply, smul_zero]
      have h2 : s • ρ (1 ⊗ₜ x) q = ρ (1 ⊗ₜ x) (s • q) := by
        rw [Submonoid.smul_def, Submonoid.smul_def, ← algebraMap_smul A (s : R) q, map_smul,
          algebraMap_smul]
      rw [h2, hp]
      simp only
      rw [← h, hx, LinearMap.zero_apply, map_zero]
    have h2 : TensorProduct.mk R A X 1 x = 0 := ρ.injective (h1.trans (map_zero ρ).symm)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk R A X 1)).1 h2
    exact ⟨n, hn⟩
  · intro φ
    let φ₁ : Module.End A P₁ := (IsLocalizedModule.map S j j φ).extendScalarsOfIsLocalization S A
    have hφ (p) : φ₁ (j p) = j (φ p) := IsLocalizedModule.map_apply S j j φ p
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj S (TensorProduct.mk R A X 1) (ρ.symm φ₁)
    simp only [TensorProduct.mk_apply] at hx
    have h1 (p) : j (Ξ x p) = j ((s : R) • φ p) := by
      rw [h, ← hx, Submonoid.smul_def, ← algebraMap_smul A (s : R) (ρ.symm φ₁), map_smul,
        ρ.apply_symm_apply, LinearMap.smul_apply, hφ, map_smul, algebraMap_smul]
    obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := R) (M := P)
    choose c hc using fun i => IsLocalizedModule.exists_of_eq (S := S) (h1 (b i))
    have h2 : ((∏ i, c i : S) : R) • Ξ x = ((∏ i, c i : S) : R) • (s : R) • φ := by
      refine LinearMap.ext_on_range hb fun i => ?_
      have h3 : ((∏ i, c i : S) : R) = (∏ i ∈ Finset.univ.erase i, (c i : R)) * c i := by
        rw [Submonoid.coe_finset_prod, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, h3, mul_smul, mul_smul]
      exact congrArg _ (hc i)
    obtain ⟨n, hn⟩ := (∏ i, c i * s : S).2
    obtain ⟨n, hn⟩ := ((∏ i, c i) * s : S).2
    refine ⟨n, ((∏ i, c i : S) : R) • x, ?_⟩
    rw [map_smul, h2, smul_smul]
    simp only at hn
    rw [hn]
    rfl

/-- A patched module localizes to its first piece. Here `Q` is the set of pairs that agree over
the intersection B. -/
theorem hom_qab_patch_local {A A' B Q P₁ P₂ : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra A B] [Algebra A' B] [IsScalarTower R A B]
    [IsScalarTower R A' B] [AddCommGroup Q] [Module R Q] [AddCommGroup P₁] [Module R P₁]
    [Module A P₁] [IsScalarTower R A P₁] [AddCommGroup P₂] [Module R P₂] [Module A' P₂]
    [IsScalarTower R A' P₂] (f : R) [IsLocalization.Away f A]
    [IsLocalization.Away (algebraMap R A' f) B] (j₁ : Q →ₗ[R] P₁) (j₂ : Q →ₗ[R] P₂)
    (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) (hj : ∀ q q', j₁ q = j₁ q' → j₂ q = j₂ q' → q = q')
    (h1 : ∀ q, θ (1 ⊗ₜ j₁ q) = 1 ⊗ₜ j₂ q)
    (h2 : ∀ p₁ p₂, θ (1 ⊗ₜ p₁) = 1 ⊗ₜ p₂ → ∃ q, j₁ q = p₁ ∧ j₂ q = p₂) :
    IsLocalizedModule (Submonoid.powers f) j₁ := by
  let S := Submonoid.powers (algebraMap R A' f)
  refine ⟨?_, fun p => ?_, fun {q q'} h => ?_⟩
  · intro s
    have hs := IsLocalization.map_units A s
    rw [Module.End.isUnit_iff]
    have h3 : ⇑(algebraMap R (Module.End R P₁) s) = fun p => algebraMap R A s • p := by
      ext p
      simp
    rw [h3]
    exact hs.smul_bijective
  · obtain ⟨⟨p₂, ⟨_, n, rfl⟩⟩, hp⟩ :=
      IsLocalizedModule.surj S (TensorProduct.mk A' B P₂ 1) (θ (1 ⊗ₜ p))
    have h3 : θ (1 ⊗ₜ (f ^ n • p)) = 1 ⊗ₜ p₂ := by
      refine Eq.trans ?_ hp
      rw [Submonoid.smul_def, ← algebraMap_smul A (f ^ n) p, TensorProduct.tmul_smul,
        ← algebraMap_smul B (algebraMap R A (f ^ n)), map_smul,
        ← algebraMap_smul B (algebraMap R A' f ^ n), ← IsScalarTower.algebraMap_apply, ← map_pow,
        ← IsScalarTower.algebraMap_apply]
    obtain ⟨q, hq, -⟩ := h2 _ _ h3
    exact ⟨(q, ⟨_, n, rfl⟩), hq.symm⟩
  · have h3 : TensorProduct.mk A' B P₂ 1 (j₂ q) = TensorProduct.mk A' B P₂ 1 (j₂ q') := by
      simp only [TensorProduct.mk_apply]
      rw [← h1, ← h1, h]
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := S) h3
    refine ⟨⟨_, n, rfl⟩, hj _ _ ?_ ?_⟩
    · rw [Submonoid.smul_def, Submonoid.smul_def, map_smul, map_smul, h]
    · rw [Submonoid.smul_def, Submonoid.smul_def, map_smul, map_smul]
      simpa only [Submonoid.smul_def, ← map_pow, algebraMap_smul] using hn

/-! The setting of the next results: R[1/f] = A, R[1/g] = A' and R[1/fg] = B. -/

variable {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B] [Algebra R A] [Algebra R A']
  [Algebra R B] [Algebra A B] [Algebra A' B] [IsScalarTower R A B] [IsScalarTower R A' B]
  {P₁ P₂ : Type u} [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₂] [Module A' P₂]

/-- Two splittings of X agree over the intersection, by an isomorphism of modules over X. -/
theorem hom_qab_patch_iso [IsDomain B] (hB : HomQabPrimitive B) (hP₁ : HomQabPro A P₁)
    (hP₂ : HomQabPro A' P₂) (ρ₁ : A ⊗[R] X ≃ₐ[A] Module.End A P₁)
    (ρ₂ : A' ⊗[R] X ≃ₐ[A'] Module.End A' P₂) :
    ∃ θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂, ∀ (x : X) (p₁ : P₁) (p₂ : P₂), θ (1 ⊗ₜ p₁) = 1 ⊗ₜ p₂ →
      θ (1 ⊗ₜ ρ₁ (1 ⊗ₜ x) p₁) = 1 ⊗ₜ ρ₂ (1 ⊗ₜ x) p₂ := by
  let φ : Module.End B (B ⊗[A] P₁) ≃ₐ[B] Module.End B (B ⊗[A'] P₂) :=
    (homQabEndBase B hP₁).symm.trans <|
    (homQabCongrBase (R := A) B ρ₁.symm).trans <|
    (homQabCancel (R := R) A B X).symm.trans <| (homQabCancel (R := R) A' B X).trans <|
    (homQabCongrBase (R := A') B ρ₂).trans (homQabEndBase B hP₂)
  have hφ (x : X) : φ ((ρ₁ (1 ⊗ₜ x)).baseChange B) = (ρ₂ (1 ⊗ₜ x)).baseChange B := by
    have h3 : homQabEndBase B hP₁ (1 ⊗ₜ ρ₁ (1 ⊗ₜ x)) = (ρ₁ (1 ⊗ₜ x)).baseChange B := by
      ext y
      show LinearMap.tensorProductEnd A B P₁ (1 ⊗ₜ ρ₁ (1 ⊗ₜ x)) (1 ⊗ₜ y) =
        1 ⊗ₜ ρ₁ (1 ⊗ₜ x) y
      rw [hom_qab_end_base_tmul, mul_one]
    have h4 : homQabEndBase B hP₂ (1 ⊗ₜ ρ₂ (1 ⊗ₜ x)) = (ρ₂ (1 ⊗ₜ x)).baseChange B := by
      ext y
      show LinearMap.tensorProductEnd A' B P₂ (1 ⊗ₜ ρ₂ (1 ⊗ₜ x)) (1 ⊗ₜ y) =
        1 ⊗ₜ ρ₂ (1 ⊗ₜ x) y
      rw [hom_qab_end_base_tmul, mul_one]
    rw [← h3, ← h4]
    have h5 : (homQabCancel (R := R) A B X).symm (1 ⊗ₜ (1 ⊗ₜ x)) = 1 ⊗ₜ x := by
      rw [← hom_qab_cancel_tmul, AlgEquiv.symm_apply_apply]
    simp only [φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hom_qab_congr_base_tmul, h5,
      hom_qab_cancel_tmul]
  obtain ⟨θ, hθ⟩ := hom_qab_noether hB (hom_qab_pro_base B hP₁) (hom_qab_pro_base B hP₂) φ
  refine ⟨θ, fun x p₁ p₂ h => ?_⟩
  have h3 := hθ ((ρ₁ (1 ⊗ₜ x)).baseChange B) (1 ⊗ₜ p₁)
  rw [hφ, h] at h3
  exact h3

variable [Module R P₁] [IsScalarTower R A P₁] [Module R P₂] [IsScalarTower R A' P₂]

/-- The patched module: the pairs that agree over the intersection. -/
def homQabGlue (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) : Submodule R (P₁ × P₂) where
  carrier := {q | θ (1 ⊗ₜ q.1) = 1 ⊗ₜ q.2}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add,
      ha, hb]
  smul_mem' := fun r q hq => by
    simp only [Set.mem_setOf_eq] at hq ⊢
    rw [Prod.smul_fst, Prod.smul_snd, ← algebraMap_smul A r q.1, ← algebraMap_smul A' r q.2,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← algebraMap_smul B (algebraMap R A r),
      map_smul, hq, ← algebraMap_smul B (algebraMap R A' r),
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The first projection of the patched module. -/
def homQabFst (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) : homQabGlue (R := R) θ →ₗ[R] P₁ :=
  LinearMap.fst R P₁ P₂ ∘ₗ (homQabGlue θ).subtype

/-- The second projection of the patched module. -/
def homQabSnd (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) : homQabGlue (R := R) θ →ₗ[R] P₂ :=
  LinearMap.snd R P₁ P₂ ∘ₗ (homQabGlue θ).subtype

theorem hom_qab_fst_local (f : R) [IsLocalization.Away f A]
    [IsLocalization.Away (algebraMap R A' f) B] (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) :
    IsLocalizedModule (Submonoid.powers f) (homQabFst (R := R) θ) :=
  hom_qab_patch_local f (homQabFst θ) (homQabSnd θ) θ
    (fun _ _ h h' => Subtype.ext (Prod.ext h h')) (fun q => q.2)
    fun p₁ p₂ h => ⟨⟨(p₁, p₂), h⟩, rfl, rfl⟩

theorem hom_qab_snd_local (g : R) [IsLocalization.Away g A']
    [IsLocalization.Away (algebraMap R A g) B] (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) :
    IsLocalizedModule (Submonoid.powers g) (homQabSnd (R := R) θ) :=
  hom_qab_patch_local g (homQabSnd θ) (homQabFst θ) θ.symm
    (fun _ _ h h' => Subtype.ext (Prod.ext h' h)) (fun q => θ.symm_apply_eq.2 q.2.symm)
    fun p₂ p₁ h => ⟨⟨(p₁, p₂), (θ.symm_apply_eq.1 h).symm⟩, rfl, rfl⟩

section Cover

variable (f g : R) [IsLocalization.Away f A] [IsLocalization.Away g A']
  [IsLocalization.Away (algebraMap R A g) B] [IsLocalization.Away (algebraMap R A' f) B]

include f g

/-- The patched module is finite. -/
theorem hom_qab_glue_finite (hfg : Ideal.span {f, g} = ⊤) [Module.Finite A P₁]
    [Module.Finite A' P₂] (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) :
    Module.Finite R (homQabGlue (R := R) θ) := by
  classical
  haveI := hom_qab_fst_local f θ
  haveI := hom_qab_snd_local g θ
  obtain ⟨s, hs⟩ := hom_qab_local_fg (A := A) f (homQabFst (R := R) θ)
  obtain ⟨t, ht⟩ := hom_qab_local_fg (A := A') g (homQabSnd (R := R) θ)
  refine ⟨⟨s ∪ t, eq_top_iff.2 fun q _ => ?_⟩⟩
  exact hom_qab_mem_cover hfg _ q
    ((hs q).imp fun n hn => Submodule.span_mono (s := s) (by simp) hn)
    ((ht q).imp fun n hn => Submodule.span_mono (s := t) (by simp) hn)

/-- The patched module is projective. -/
theorem hom_qab_glue_projective [IsNoetherianRing R] (hfg : Ideal.span {f, g} = ⊤)
    [Module.Finite A P₁] [Module.Finite A' P₂] [Module.Projective A P₁] [Module.Projective A' P₂]
    (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂) : Module.Projective R (homQabGlue (R := R) θ) := by
  haveI := hom_qab_glue_finite f g hfg θ
  haveI := hom_qab_fst_local f θ
  haveI := hom_qab_snd_local g θ
  haveI : Module.Flat R (homQabGlue (R := R) θ) := by
    refine Module.flat_of_localized_span R (homQabGlue (R := R) θ) {f, g} hfg ?_
    rintro ⟨r, hr⟩
    rcases hr with hr | hr
    · subst hr
      haveI : Module.Flat R A := IsLocalization.flat A (Submonoid.powers r)
      haveI : Module.Flat R P₁ := Module.Flat.trans R A P₁
      exact Module.Flat.of_linearEquiv
        (IsLocalizedModule.iso (Submonoid.powers r) (homQabFst (R := R) θ))
    · have hr : r = g := hr
      subst hr
      haveI : Module.Flat R A' := IsLocalization.flat A' (Submonoid.powers r)
      haveI : Module.Flat R P₂ := Module.Flat.trans R A' P₂
      exact Module.Flat.of_linearEquiv
        (IsLocalizedModule.iso (Submonoid.powers r) (homQabSnd (R := R) θ))
  haveI : Module.FinitePresentation R (homQabGlue (R := R) θ) :=
    Module.finitePresentation_of_finite R _
  exact Module.Flat.projective_of_finitePresentation

end Cover

/-- The action of x ∈ X on the patched module. -/
noncomputable def homQabAct (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂)
    (ρ₁ : A ⊗[R] X ≃ₐ[A] Module.End A P₁)
    (ρ₂ : A' ⊗[R] X ≃ₐ[A'] Module.End A' P₂)
    (h : ∀ (x : X) (p₁ : P₁) (p₂ : P₂), θ (1 ⊗ₜ p₁) = 1 ⊗ₜ p₂ →
      θ (1 ⊗ₜ ρ₁ (1 ⊗ₜ x) p₁) = 1 ⊗ₜ ρ₂ (1 ⊗ₜ x) p₂) (x : X) :
    Module.End R (homQabGlue (R := R) θ) where
  toFun q := ⟨(ρ₁ (1 ⊗ₜ x) q.1.1, ρ₂ (1 ⊗ₜ x) q.1.2), h x _ _ q.2⟩
  map_add' a b := Subtype.ext (Prod.ext (map_add (ρ₁ (1 ⊗ₜ x)) a.1.1 b.1.1)
    (map_add (ρ₂ (1 ⊗ₜ x)) a.1.2 b.1.2))
  map_smul' r a := Subtype.ext (Prod.ext
    (LinearMap.map_smul_of_tower (ρ₁ (1 ⊗ₜ x)) r a.1.1)
    (LinearMap.map_smul_of_tower (ρ₂ (1 ⊗ₜ x)) r a.1.2))

/-- The laws of an action of X, evaluated at a vector. -/
theorem hom_qab_act_laws {A₀ P₀ : Type u} [CommRing A₀] [Algebra R A₀] [AddCommGroup P₀]
    [Module A₀ P₀] [Module R P₀] [IsScalarTower R A₀ P₀] (ρ : A₀ ⊗[R] X ≃ₐ[A₀] Module.End A₀ P₀)
    (p : P₀) : (∀ x y, ρ (1 ⊗ₜ (x + y)) p = ρ (1 ⊗ₜ x) p + ρ (1 ⊗ₜ y) p) ∧
      (∀ (r : R) x, ρ (1 ⊗ₜ (r • x)) p = r • ρ (1 ⊗ₜ x) p) ∧ ρ (1 ⊗ₜ 1) p = p ∧
      ∀ x y, ρ (1 ⊗ₜ (x * y)) p = ρ (1 ⊗ₜ x) (ρ (1 ⊗ₜ y) p) := by
  refine ⟨fun x y => ?_, fun r x => ?_, ?_, fun x y => ?_⟩
  · rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
  · rw [TensorProduct.tmul_smul, ← algebraMap_smul A₀ r, map_smul, LinearMap.smul_apply,
      algebraMap_smul]
  · rw [← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply]
  · rw [← Module.End.mul_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The action of X on the patched module, as a homomorphism of algebras. -/
noncomputable def homQabActHom (θ : B ⊗[A] P₁ ≃ₗ[B] B ⊗[A'] P₂)
    (ρ₁ : A ⊗[R] X ≃ₐ[A] Module.End A P₁)
    (ρ₂ : A' ⊗[R] X ≃ₐ[A'] Module.End A' P₂)
    (h : ∀ (x : X) (p₁ : P₁) (p₂ : P₂), θ (1 ⊗ₜ p₁) = 1 ⊗ₜ p₂ →
      θ (1 ⊗ₜ ρ₁ (1 ⊗ₜ x) p₁) = 1 ⊗ₜ ρ₂ (1 ⊗ₜ x) p₂) :
    X →ₐ[R] Module.End R (homQabGlue (R := R) θ) :=
  AlgHom.ofLinearMap
    { toFun := homQabAct θ ρ₁ ρ₂ h
      map_add' := fun x y => LinearMap.ext fun q => Subtype.ext
        (Prod.ext ((hom_qab_act_laws ρ₁ q.1.1).1 x y) ((hom_qab_act_laws ρ₂ q.1.2).1 x y))
      map_smul' := fun r x => LinearMap.ext fun q => Subtype.ext
        (Prod.ext ((hom_qab_act_laws ρ₁ q.1.1).2.1 r x) ((hom_qab_act_laws ρ₂ q.1.2).2.1 r x)) }
    (LinearMap.ext fun q => Subtype.ext
      (Prod.ext (hom_qab_act_laws ρ₁ q.1.1).2.2.1 (hom_qab_act_laws ρ₂ q.1.2).2.2.1))
    fun x y => LinearMap.ext fun q => Subtype.ext
      (Prod.ext ((hom_qab_act_laws ρ₁ q.1.1).2.2.2 x y) ((hom_qab_act_laws ρ₂ q.1.2).2.2.2 x y))

end Patch

/-- **Patching.** Let f, g generate the unit ideal of a noetherian ring R, and let the ring
B = R[1/fg] be a domain with primitive vectors. An Azumaya algebra over R that is trivial over
R[1/f] and over R[1/g] is trivial. -/
theorem hom_qab_patch {R A A' B : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A]
    [CommRing A'] [CommRing B] [IsDomain B]
    [Algebra R A] [Algebra R A'] [Algebra R B] [Algebra A B] [Algebra A' B] [IsScalarTower R A B]
    [IsScalarTower R A' B] (f g : R) (hfg : Ideal.span {f, g} = ⊤) [IsLocalization.Away f A]
    [IsLocalization.Away g A'] [IsLocalization.Away (algebraMap R A g) B]
    [IsLocalization.Away (algebraMap R A' f) B] (hB : HomQabPrimitive B) {X : Type u} [Ring X]
    [Algebra R X] (hX : IsAzumaya R X) (h1 : HomQabEqv A (A ⊗[R] X) A)
    (h2 : HomQabEqv A' (A' ⊗[R] X) A') : HomQabEqv R X R := by
  obtain ⟨P₁, _, _, hP₁, ⟨ρ₁⟩⟩ := hom_qab_split (hom_qab_az_base A hX) h1
  obtain ⟨P₂, _, _, hP₂, ⟨ρ₂⟩⟩ := hom_qab_split (hom_qab_az_base A' hX) h2
  letI : Module R P₁ := Module.compHom P₁ (algebraMap R A)
  letI : Module R P₂ := Module.compHom P₂ (algebraMap R A')
  haveI : IsScalarTower R A P₁ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R A' P₂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI := hP₁.finite
  haveI := hP₂.finite
  haveI := hP₁.projective
  haveI := hP₂.projective
  haveI := hX.toFaithfulSMul
  obtain ⟨θ, hθ⟩ := hom_qab_patch_iso hB hP₁ hP₂ ρ₁ ρ₂
  haveI := hom_qab_glue_finite f g hfg θ
  haveI := hom_qab_glue_projective f g hfg θ
  haveI := hom_qab_fst_local f θ
  haveI := hom_qab_snd_local g θ
  let Ξ := homQabActHom θ ρ₁ ρ₂ hθ
  obtain ⟨i1, s1⟩ := hom_qab_local_end f (homQabFst θ) ρ₁ Ξ fun _ _ => rfl
  obtain ⟨i2, s2⟩ := hom_qab_local_end g (homQabSnd θ) ρ₂ Ξ fun _ _ => rfl
  have hΞ : Function.Bijective Ξ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact (Submodule.mem_bot R).1 (hom_qab_mem_cover hfg ⊥ x
        ((i1 x hx).imp fun _ h => (Submodule.mem_bot R).2 h)
        ((i2 x hx).imp fun _ h => (Submodule.mem_bot R).2 h))
    · intro ψ
      exact hom_qab_mem_cover hfg (Subalgebra.toSubmodule Ξ.range) ψ (s1 ψ) (s2 ψ)
  refine hom_qab_eqv_trans (hom_qab_eqv_of_equiv (AlgEquiv.ofBijective Ξ hΞ))
    (hom_qab_eqv_end ⟨inferInstance, inferInstance, ⟨fun {a b} hab => ?_⟩⟩)
  refine FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => hΞ.1 ?_
  rw [map_smul, map_smul]
  exact LinearMap.ext fun q => hab (Ξ x q)

end

section

open scoped TensorProduct
open Polynomial

/-! ### The coordinate ring of U -/

section Ring

/-- The matrix of four independent variables. -/
noncomputable def homQabGen (F : Type u) [CommRing F] :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) F) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- **The coordinate ring F[U] = F[x, y, z, w]/(x + w − 1, xw − yz)** of the matrices
(x, y; z, w) of trace one and determinant zero. The presentation is that of `HomQsoA` in #81. -/
abbrev HomQabRing (F : Type u) [CommRing F] : Type u := MvPolynomial (Fin 2 × Fin 2) F ⧸
  (Ideal.span {(homQabGen F).trace - 1, (homQabGen F).det} :
    Ideal (MvPolynomial (Fin 2 × Fin 2) F))

variable {F : Type u} [CommRing F]

/-- The four coordinates x, y, z, w. -/
noncomputable def homQabCoord (F : Type u) [CommRing F] (i : Fin 4) : HomQabRing F :=
  Ideal.Quotient.mk _ (MvPolynomial.X ((![(0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → _) i))

theorem hom_qab_trace : homQabCoord F 0 + homQabCoord F 3 = 1 := by
  have e : (homQabGen F).trace - 1 = MvPolynomial.X (0, 0) + MvPolynomial.X (1, 1) - 1 := by
    rw [Matrix.trace_fin_two]; rfl
  have h : Ideal.Quotient.mk (Ideal.span {(homQabGen F).trace - 1, (homQabGen F).det})
      (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 1) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (e ▸ Ideal.subset_span (Set.mem_insert _ _))
  rw [map_sub, map_add, map_one, sub_eq_zero] at h
  exact h

theorem hom_qab_det :
    homQabCoord F 0 * homQabCoord F 3 = homQabCoord F 1 * homQabCoord F 2 := by
  have e : (homQabGen F).det = MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
    rw [Matrix.det_fin_two]; rfl
  have h : Ideal.Quotient.mk (Ideal.span {(homQabGen F).trace - 1, (homQabGen F).det})
      (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    nth_rw 1 [← e]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
  exact h

variable {S : Type*} [CommRing S]

/-- Evaluation of polynomials at the matrix (x, y; z, w). -/
noncomputable def homQabPoly (φ : F →+* S) (x y z w : S) :
    MvPolynomial (Fin 2 × Fin 2) F →+* S :=
  MvPolynomial.eval₂Hom φ fun p => !![x, y; z, w] p.1 p.2

theorem hom_qab_poly_gen (φ : F →+* S) (x y z w : S) (i j : Fin 2) :
    homQabPoly φ x y z w (homQabGen F i j) = !![x, y; z, w] i j :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The ring homomorphism F[U] → S of a matrix (x, y; z, w) over S of trace one and determinant
zero. -/
noncomputable def homQabLift (φ : F →+* S) (x y z w : S) (h1 : x + w = 1) (h2 : x * w = y * z) :
    HomQabRing F →+* S :=
  Ideal.Quotient.lift _ (homQabPoly φ x y z w) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (homQabPoly φ x y z w))).2 ?_ ha
    rintro _ (rfl | rfl)
    · refine RingHom.mem_ker.2 ?_
      rw [map_sub, Matrix.trace_fin_two, map_add, hom_qab_poly_gen, hom_qab_poly_gen, map_one]
      exact sub_eq_zero.2 h1
    · refine RingHom.mem_ker.2 ?_
      rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, hom_qab_poly_gen, hom_qab_poly_gen,
        hom_qab_poly_gen, hom_qab_poly_gen]
      exact sub_eq_zero.2 h2

section Lift

variable (φ : F →+* S) (x y z w : S) (h1 : x + w = 1) (h2 : x * w = y * z)

@[simp]
theorem hom_qab_lift_zero : homQabLift φ x y z w h1 h2 (homQabCoord F 0) = x :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp]
theorem hom_qab_lift_one : homQabLift φ x y z w h1 h2 (homQabCoord F 1) = y :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp]
theorem hom_qab_lift_two : homQabLift φ x y z w h1 h2 (homQabCoord F 2) = z :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp]
theorem hom_qab_lift_three : homQabLift φ x y z w h1 h2 (homQabCoord F 3) = w :=
  MvPolynomial.eval₂Hom_X' _ _ _

@[simp]
theorem hom_qab_lift_base (c : F) :
    homQabLift φ x y z w h1 h2 (algebraMap F (HomQabRing F) c) = φ c := by
  exact MvPolynomial.eval₂Hom_C _ _ _

end Lift

/-- Homomorphisms from F[U] are determined on F and on the coordinates. -/
theorem hom_qab_ring_ext {f g : HomQabRing F →+* S}
    (h : ∀ c, f (algebraMap F _ c) = g (algebraMap F _ c))
    (h' : ∀ i, f (homQabCoord F i) = g (homQabCoord F i)) : f = g := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h ?_)
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact h' 0
  · exact h' 1
  · exact h' 2
  · exact h' 3

end Ring

/-! ### Two affine planes that cover U -/

section Plane

/-- The homomorphism F[s][q] → S with given values of s and q. -/
noncomputable def homQabPlane {F : Type u} [CommRing F] {S : Type*} [CommRing S] (φ : F →+* S)
    (s q : S) : F[X][X] →+* S := eval₂RingHom (eval₂RingHom φ s) q

section Lemmas

variable {F : Type u} [CommRing F] {S : Type*} [CommRing S]

@[simp]
theorem hom_qab_plane_s (φ : F →+* S) (s q : S) : homQabPlane φ s q (C X) = s := by
  simp [homQabPlane]

@[simp]
theorem hom_qab_plane_q (φ : F →+* S) (s q : S) : homQabPlane φ s q X = q := by
  simp [homQabPlane]

@[simp]
theorem hom_qab_plane_base (φ : F →+* S) (s q : S) (c : F) :
    homQabPlane φ s q (C (C c)) = φ c := by
  simp [homQabPlane]

theorem hom_qab_plane_ext {f g : F[X][X] →+* S} (h : ∀ c, f (C (C c)) = g (C (C c)))
    (hs : f (C X) = g (C X)) (hq : f X = g X) : f = g :=
  ringHom_ext' (ringHom_ext' (RingHom.ext h) hs) hq

end Lemmas

variable (F : Type u) [CommRing F]

/-- The constants F → F[s][q]. -/
noncomputable def homQabConst : F →+* F[X][X] := C.comp C

/-- The first plane in U: (s, q) ↦ (1 − sq, q; s(1 − sq), sq). Its image is the set x ≠ 0 or y ≠ 0,
where the column space is not the line (0; 1). -/
noncomputable def homQabChart : HomQabRing F →+* F[X][X] :=
  homQabLift (homQabConst F) (1 - C X * X) X (C X * (1 - C X * X)) (C X * X) (by ring) (by ring)

/-- The second plane in U: (s, q) ↦ (sq, s(1 − sq); q, 1 − sq). Its image is the set z ≠ 0 or
w ≠ 0. -/
noncomputable def homQabChart' : HomQabRing F →+* F[X][X] :=
  homQabLift (homQabConst F) (C X * X) (C X * (1 - C X * X)) X (1 - C X * X) (by ring) (by ring)

end Plane

/-! ### Localizations of the coordinate ring -/

section Local

/-- Localization at a product in two steps. -/
theorem hom_qab_away {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A']
    [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] (x w : A) [IsLocalization.Away w A']
    [IsLocalization.Away (x * w) B] : IsLocalization.Away (algebraMap A A' x) B := by
  have hu : IsUnit (algebraMap A B (x * w)) := IsLocalization.Away.algebraMap_isUnit _
  have hw' : IsUnit (algebraMap A A' w) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hu
  obtain ⟨hx, hw⟩ := hu
  refine ⟨?_, fun b => ?_, fun {p q} h => ?_⟩
  · rintro ⟨_, n, rfl⟩
    simpa [← IsScalarTower.algebraMap_apply] using hx.pow n
  · obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (x * w)) b
    obtain ⟨t, ht⟩ := hw'.pow n
    refine ⟨(algebraMap A A' a * ↑t⁻¹, ⟨_, n, rfl⟩), ?_⟩
    simp only at h ⊢
    refine ((hw.pow n).mul_left_inj).1 ?_
    have h1 : algebraMap A' B ↑t⁻¹ * algebraMap A B w ^ n = 1 := by
      rw [IsScalarTower.algebraMap_apply A A' B, ← map_pow, ← ht, ← map_mul, Units.inv_mul, map_one]
    have h2 : algebraMap A' B (algebraMap A A' x ^ n) = algebraMap A B x ^ n := by
      rw [map_pow, ← IsScalarTower.algebraMap_apply]
    rw [map_pow, map_mul, mul_pow] at h
    rw [h2, map_mul, ← IsScalarTower.algebraMap_apply]
    linear_combination h - algebraMap A B a * h1
  · obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers w) p
    obtain ⟨⟨a', _, m, rfl⟩, ha'⟩ := IsLocalization.surj (Submonoid.powers w) q
    simp only at ha ha'
    have e1 := congrArg (algebraMap A' B) ha
    have e2 := congrArg (algebraMap A' B) ha'
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at e1 e2
    have h1 : algebraMap A B (a * w ^ m) = algebraMap A B (a' * w ^ n) := by
      rw [map_mul, map_mul, ← e1, ← e2, h]
      ring
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (x * w)) h1
    refine ⟨⟨_, k, rfl⟩, ?_⟩
    have h2 := congrArg (algebraMap A A') hk
    simp only [map_mul, map_pow, mul_pow] at h2 ha ha' ⊢
    rw [← ha, ← ha'] at h2
    refine ((hw'.pow (k + n + m)).mul_left_inj).1 ?_
    linear_combination h2

variable {F : Type u} [CommRing F] {S : Type*} [CommRing S]

/-- Over the set x ≠ 0 the first plane has a section. -/
theorem hom_qab_chart_section (g : HomQabRing F →+* S) (i : S)
    (hi : g (homQabCoord F 0) * i = 1) : ∃ r : F[X][X] →+* S, r.comp (homQabChart F) = g := by
  have e1 := congrArg g (hom_qab_det (F := F))
  have e2 := congrArg g (hom_qab_trace (F := F))
  rw [map_mul, map_mul] at e1
  rw [map_add, map_one] at e2
  have e3 : g (homQabCoord F 2) * i * g (homQabCoord F 1) = g (homQabCoord F 3) := by
    linear_combination (-i) * e1 + g (homQabCoord F 3) * hi
  refine ⟨homQabPlane (g.comp (algebraMap F _)) (g (homQabCoord F 2) * i) (g (homQabCoord F 1)),
    hom_qab_ring_ext (fun c => ?_) fun j => ?_⟩
  · simp only [RingHom.comp_apply, homQabChart, hom_qab_lift_base, homQabConst, hom_qab_plane_base]
  · fin_cases j
    · show homQabPlane _ _ _ (homQabChart F (homQabCoord F 0)) = g (homQabCoord F 0)
      simp only [homQabChart, hom_qab_lift_zero, map_sub, map_mul, map_one, hom_qab_plane_s,
        hom_qab_plane_q, e3]
      linear_combination -e2
    · show homQabPlane _ _ _ (homQabChart F (homQabCoord F 1)) = g (homQabCoord F 1)
      simp only [homQabChart, hom_qab_lift_one, hom_qab_plane_q]
    · show homQabPlane _ _ _ (homQabChart F (homQabCoord F 2)) = g (homQabCoord F 2)
      simp only [homQabChart, hom_qab_lift_two, map_sub, map_mul, map_one, hom_qab_plane_s,
        hom_qab_plane_q, e3]
      linear_combination g (homQabCoord F 2) * hi - g (homQabCoord F 2) * i * e2
    · show homQabPlane _ _ _ (homQabChart F (homQabCoord F 3)) = g (homQabCoord F 3)
      simp only [homQabChart, hom_qab_lift_three, map_mul, hom_qab_plane_s, hom_qab_plane_q, e3]

/-- Over the set w ≠ 0 the second plane has a section. -/
theorem hom_qab_chart_section' (g : HomQabRing F →+* S) (i : S)
    (hi : g (homQabCoord F 3) * i = 1) : ∃ r : F[X][X] →+* S, r.comp (homQabChart' F) = g := by
  have e1 := congrArg g (hom_qab_det (F := F))
  have e2 := congrArg g (hom_qab_trace (F := F))
  rw [map_mul, map_mul] at e1
  rw [map_add, map_one] at e2
  have e3 : g (homQabCoord F 1) * i * g (homQabCoord F 2) = g (homQabCoord F 0) := by
    linear_combination (-i) * e1 + g (homQabCoord F 0) * hi
  refine ⟨homQabPlane (g.comp (algebraMap F _)) (g (homQabCoord F 1) * i) (g (homQabCoord F 2)),
    hom_qab_ring_ext (fun c => ?_) fun j => ?_⟩
  · simp only [RingHom.comp_apply, homQabChart', hom_qab_lift_base, homQabConst, hom_qab_plane_base]
  · fin_cases j
    · show homQabPlane _ _ _ (homQabChart' F (homQabCoord F 0)) = g (homQabCoord F 0)
      simp only [homQabChart', hom_qab_lift_zero, map_mul, hom_qab_plane_s, hom_qab_plane_q, e3]
    · show homQabPlane _ _ _ (homQabChart' F (homQabCoord F 1)) = g (homQabCoord F 1)
      simp only [homQabChart', hom_qab_lift_one, map_sub, map_mul, map_one, hom_qab_plane_s,
        hom_qab_plane_q, e3]
      linear_combination g (homQabCoord F 1) * hi - g (homQabCoord F 1) * i * e2
    · show homQabPlane _ _ _ (homQabChart' F (homQabCoord F 2)) = g (homQabCoord F 2)
      simp only [homQabChart', hom_qab_lift_two, hom_qab_plane_q]
    · show homQabPlane _ _ _ (homQabChart' F (homQabCoord F 3)) = g (homQabCoord F 3)
      simp only [homQabChart', hom_qab_lift_three, map_sub, map_mul, map_one, hom_qab_plane_s,
        hom_qab_plane_q, e3]
      linear_combination -e2

end Local

section Overlap

variable {F : Type u} [Field F]

/-- The function xw in the coordinates of the first plane is not zero. -/
theorem hom_qab_overlap_ne : homQabChart F (homQabCoord F 0 * homQabCoord F 3) ≠ 0 := by
  have hh : homQabChart F (homQabCoord F 0 * homQabCoord F 3) = (1 - C X * X) * (C X * X) := by
    rw [map_mul, homQabChart, hom_qab_lift_zero, hom_qab_lift_three]
  rw [hh]
  refine mul_ne_zero (fun h0 => ?_) fun h0 => ?_
  · have h1 := congrArg (homQabPlane (RingHom.id F) 0 0) h0
    rw [map_sub, map_mul, map_one, hom_qab_plane_s, map_zero, zero_mul, sub_zero] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (homQabPlane (RingHom.id F) 1 1) h0
    rw [map_mul, hom_qab_plane_s, hom_qab_plane_q, map_zero, mul_one] at h1
    exact one_ne_zero h1

/-- **The overlap xw ≠ 0 is a localization of the plane.** So its ring is a domain with primitive
vectors. This is used in place of the statement that its Picard group is zero. -/
theorem hom_qab_overlap {B : Type u} [CommRing B] [Algebra (HomQabRing F) B]
    [IsLocalization.Away (homQabCoord F 0 * homQabCoord F 3) B] (β : F[X][X] →+* B)
    (hβ : β.comp (homQabChart F) = algebraMap (HomQabRing F) B) :
    IsDomain B ∧ HomQabPrimitive B := by
  have hβ' (a : HomQabRing F) : β (homQabChart F a) = algebraMap _ B a := RingHom.congr_fun hβ a
  obtain ⟨h, hh⟩ : ∃ h, h = homQabChart F (homQabCoord F 0 * homQabCoord F 3) := ⟨_, rfl⟩
  have hh0 : h ≠ 0 := hh ▸ hom_qab_overlap_ne
  letI : Algebra F[X][X] B := β.toAlgebra
  have hS : Submonoid.powers h ≤ nonZeroDivisors F[X][X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh0
  haveI : IsLocalization (Submonoid.powers h) B := by
    let G := Localization.Away h
    have hG : IsUnit (((algebraMap F[X][X] G).comp (homQabChart F))
        (homQabCoord F 0 * homQabCoord F 3)) := by
      rw [RingHom.comp_apply, ← hh]
      exact IsLocalization.Away.algebraMap_isUnit h
    obtain ⟨γ, hγ⟩ : ∃ γ : B →+* G, ∀ a, γ (algebraMap (HomQabRing F) B a) =
        algebraMap F[X][X] G (homQabChart F a) :=
      ⟨IsLocalization.Away.lift (homQabCoord F 0 * homQabCoord F 3) hG,
        fun a => IsLocalization.Away.lift_eq _ hG a⟩
    have hγβ : γ.comp β = algebraMap F[X][X] G := by
      have hx : IsUnit (algebraMap F[X][X] G (homQabChart F (homQabCoord F 0))) := by
        have h3 := hG
        rw [map_mul] at h3
        exact isUnit_of_mul_isUnit_left h3
      refine hom_qab_plane_ext (fun c => ?_) ?_ ?_
      · have h3 : C (C c) = homQabChart F (algebraMap F _ c) :=
          (hom_qab_lift_base (homQabConst F) _ _ _ _ _ _ c).symm
        rw [h3, RingHom.comp_apply, hβ', hγ]
      · refine (hx.mul_left_inj).1 ?_
        have h3 : C X * homQabChart F (homQabCoord F 0) = homQabChart F (homQabCoord F 2) := by
          rw [homQabChart, hom_qab_lift_zero, hom_qab_lift_two]
        rw [← map_mul, h3, ← hγ, ← hγ, ← hβ', ← hβ', RingHom.comp_apply, ← map_mul, ← map_mul, h3]
      · have h3 : X = homQabChart F (homQabCoord F 1) := by
          rw [homQabChart, hom_qab_lift_one]
        rw [h3, RingHom.comp_apply, hβ', hγ]
    refine ⟨?_, fun b => ?_, fun {p q} hpq => ?_⟩
    · rintro ⟨_, n, rfl⟩
      show IsUnit (β (h ^ n))
      rw [map_pow, hh, hβ']
      exact (IsLocalization.Away.algebraMap_isUnit _).pow n
    · obtain ⟨⟨a, _, n, rfl⟩, hb⟩ :=
        IsLocalization.surj (Submonoid.powers (homQabCoord F 0 * homQabCoord F 3)) b
      refine ⟨(homQabChart F a, ⟨_, n, rfl⟩), ?_⟩
      show b * β (h ^ n) = β (homQabChart F a)
      rw [map_pow, hh, hβ', hβ', ← map_pow]
      exact hb
    · refine IsLocalization.exists_of_eq (S := G) ?_
      rw [← hγβ]
      exact congrArg γ hpq
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors F[X][X] hS,
    hom_qab_primitive_localization (hom_qab_primitive_ufd F[X][X]) (Submonoid.powers h) hS B⟩

/-- The injectivity theorem, for given models of the three localizations. -/
theorem hom_qab_injective_aux {Ax Aw B : Type u} [CommRing Ax] [CommRing Aw] [CommRing B]
    [Algebra (HomQabRing F) Ax] [Algebra (HomQabRing F) Aw] [Algebra (HomQabRing F) B]
    [hAx : IsLocalization.Away (homQabCoord F 0) Ax]
    [hAw : IsLocalization.Away (homQabCoord F 3) Aw]
    [hB0 : IsLocalization.Away (homQabCoord F 0 * homQabCoord F 3) B]
    (b : HomQabBr (HomQabRing F)) (h1 : homQabMap (homQabChart F) b = 0)
    (h2 : homQabMap (homQabChart' F) b = 0) : b = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = homQabCoord F 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = homQabCoord F 3 := ⟨_, rfl⟩
  have ht : x + w = 1 := by rw [hx, hw, hom_qab_trace]
  haveI : IsNoetherianRing (HomQabRing F) :=
    isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  rw [← hx] at hAx hB0
  rw [← hw] at hAw hB0
  have hB : IsUnit (algebraMap (HomQabRing F) B (x * w)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, IsUnit.mul_iff] at hB
  letI : Algebra Ax B := (IsLocalization.Away.lift x hB.1).toAlgebra
  letI : Algebra Aw B := (IsLocalization.Away.lift w hB.2).toAlgebra
  haveI : IsScalarTower (HomQabRing F) Ax B := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq x hB.1 a).symm
  haveI : IsScalarTower (HomQabRing F) Aw B := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq w hB.2 a).symm
  haveI : IsLocalization.Away (w * x) B := by rw [mul_comm]; exact hB0
  haveI : IsLocalization.Away (algebraMap (HomQabRing F) Ax w) B := hom_qab_away w x
  haveI : IsLocalization.Away (algebraMap (HomQabRing F) Aw x) B := hom_qab_away x w
  obtain ⟨r, hr⟩ := hom_qab_chart_section (algebraMap (HomQabRing F) Ax)
    (IsLocalization.Away.invSelf x) (by rw [← hx]; exact IsLocalization.Away.mul_invSelf x)
  obtain ⟨r', hr'⟩ := hom_qab_chart_section' (algebraMap (HomQabRing F) Aw)
    (IsLocalization.Away.invSelf w) (by rw [← hw]; exact IsLocalization.Away.mul_invSelf w)
  have hp : IsDomain B ∧ HomQabPrimitive B := by
    haveI : IsLocalization.Away (homQabCoord F 0 * homQabCoord F 3) B := by
      rw [← hx, ← hw]; exact hB0
    refine hom_qab_overlap ((algebraMap Ax B).comp r) ?_
    rw [RingHom.comp_assoc, hr, ← IsScalarTower.algebraMap_eq]
  haveI := hp.1
  have hspan : Ideal.span {x, w} = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← ht]
    exact add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have k1 : homQabBase (HomQabRing F) Ax b = 0 := by
    rw [← hom_qab_map_algebra, ← hr, hom_qab_map_comp, h1, map_zero]
  have k2 : homQabBase (HomQabRing F) Aw b = 0 := by
    rw [← hom_qab_map_algebra, ← hr', hom_qab_map_comp, h2, map_zero]
  obtain ⟨Y⟩ := b
  exact hom_qab_class_eq.2 (hom_qab_patch (A := Ax) (A' := Aw) (B := B) x w hspan hp.2 Y.azumaya
    (hom_qab_class_eq.1 k1) (hom_qab_class_eq.1 k2))

/-- **The injectivity theorem.** A class of Br(F[U]) that vanishes on both planes is zero.
No premise is used. -/
theorem hom_qab_injective (b : HomQabBr (HomQabRing F)) (h1 : homQabMap (homQabChart F) b = 0)
    (h2 : homQabMap (homQabChart' F) b = 0) : b = 0 :=
  hom_qab_injective_aux (Ax := Localization.Away (homQabCoord F 0))
    (Aw := Localization.Away (homQabCoord F 3))
    (B := Localization.Away (homQabCoord F 0 * homQabCoord F 3)) b h1 h2

end Overlap

/-! ### The Brauer group of the plane and of U -/

section Constant

/-- The premise Br(k[t]) = Br(k): every class over k[t] is constant. -/
def HomQabLine (k : Type u) [Field k] : Prop := Function.Surjective (homQabMap (C : k →+* k[X]))

/-- The premise that Br(F[s][q]) → Br(F(s)[q]) is injective. -/
def HomQabGeneric (F : Type u) [Field F] : Prop :=
  Function.Injective (homQabMap (mapRingHom (algebraMap F[X] (FractionRing F[X]))))

variable {F : Type u} [Field F]

/-- **Br(F[s, q]) = Br(F)**, from the line over F and over F(s) and the injectivity. -/
theorem hom_qab_plane_constant (h1 : HomQabLine F) (h2 : HomQabLine (FractionRing F[X]))
    (h3 : HomQabGeneric F) : Function.Surjective (homQabMap (homQabConst F)) := by
  intro b
  obtain ⟨c, hc⟩ := h1 (homQabMap (evalRingHom 0) b)
  refine ⟨c, h3 ?_⟩
  obtain ⟨e, he⟩ := h2 (homQabMap (mapRingHom (algebraMap F[X] (FractionRing F[X]))) b)
  have h4 : e = homQabMap (algebraMap F[X] (FractionRing F[X])) (homQabMap (evalRingHom 0) b) := by
    have h5 := congrArg (homQabMap (evalRingHom 0)) he
    rw [← hom_qab_map_comp, ← hom_qab_map_comp] at h5
    have h6 : (evalRingHom (0 : FractionRing F[X])).comp C = RingHom.id _ := by ext; simp
    have h7 : (evalRingHom (0 : FractionRing F[X])).comp
        (mapRingHom (algebraMap F[X] (FractionRing F[X]))) =
        (algebraMap F[X] (FractionRing F[X])).comp (evalRingHom 0) := by
      refine ringHom_ext (fun a => ?_) ?_ <;> simp
    rw [h6, h7, hom_qab_map_id, hom_qab_map_comp] at h5
    exact h5
  rw [← he, h4, ← hc, homQabConst, ← hom_qab_map_comp, ← hom_qab_map_comp, ← hom_qab_map_comp]
  congr 2
  refine RingHom.ext fun a => ?_
  simp

/-- The point diag(1, 0) of U, as a homomorphism F[U] → F. -/
noncomputable def homQabOrigin (F : Type u) [Field F] : HomQabRing F →+* F :=
  homQabLift (RingHom.id F) 1 0 0 0 (by simp) (by simp)

/-- **Every class of Br(U) is constant** if every class of the plane F[s, q] is constant. The
constant is the value at the base point. -/
theorem hom_qab_constant (h : Function.Surjective (homQabMap (homQabConst F)))
    (b : HomQabBr (HomQabRing F)) :
    b = homQabMap (algebraMap F _) (homQabMap (homQabOrigin F) b) := by
  have hs (b : HomQabBr (HomQabRing F)) (hb : homQabMap (homQabOrigin F) b = 0) : b = 0 := by
    have key (f : HomQabRing F →+* F[X][X]) (s q : F)
        (h0 : homQabMap ((homQabPlane (RingHom.id F) s q).comp f) b = 0) : homQabMap f b = 0 := by
      obtain ⟨c, hc⟩ := h (homQabMap f b)
      rw [hom_qab_map_comp, ← hc, ← hom_qab_map_comp] at h0
      have h1 : (homQabPlane (RingHom.id F) s q).comp (homQabConst F) = RingHom.id F := by
        ext a; simp [homQabConst]
      rw [h1, hom_qab_map_id] at h0
      have h2 : c = 0 := h0
      rw [← hc, h2, map_zero]
    have k1 : homQabMap (homQabChart F) b = 0 := by
      refine key _ 0 0 ?_
      have h1 : (homQabPlane (RingHom.id F) 0 0).comp (homQabChart F) = homQabOrigin F := by
        refine hom_qab_ring_ext (fun c => by simp [homQabChart, homQabOrigin, homQabConst])
          fun i => ?_
        fin_cases i <;> simp [homQabChart, homQabOrigin]
      rw [h1, hb]
    refine hom_qab_injective b k1 (key _ 1 1 ?_)
    -- the point (1, 0; 1, 0) is on both planes
    have h1 : (homQabPlane (RingHom.id F) 1 1).comp (homQabChart' F) =
        (homQabPlane (RingHom.id F) 1 0).comp (homQabChart F) := by
      refine hom_qab_ring_ext (fun c => by simp [homQabChart, homQabChart', homQabConst])
        fun i => ?_
      fin_cases i <;> simp [homQabChart, homQabChart']
    rw [h1, hom_qab_map_comp, k1, map_zero]
  refine sub_eq_zero.1 (hs _ ?_)
  have h1 : (homQabOrigin F).comp (algebraMap F _) = RingHom.id F := by
    ext a; simp [homQabOrigin]
  rw [map_sub, ← hom_qab_map_comp _ (algebraMap F _), h1, hom_qab_map_id]
  exact sub_self _

end Constant

end

section

open Polynomial Filter Function

/-! ### Points, the Brauer quotient and its evaluation -/

section Points

variable {F L : Type u} [Field F] [Field L]

/-- The homomorphism F[U] → L of a point of U(L), over an embedding φ : F → L. -/
noncomputable def homQabPoint (φ : F →+* L) (M : HomOhcQuadric L) : HomQabRing F →+* L :=
  homQabLift φ (M.1 0 0) (M.1 0 1) (M.1 1 0) (M.1 1 1)
    (by rw [← Matrix.trace_fin_two, M.2.1]) (by
      have h := M.2.2
      rw [Matrix.det_fin_two, sub_eq_zero] at h
      exact h)

/-- **U(L) is the set of homomorphisms F[U] → L over φ.** -/
theorem hom_qab_point_bijective (φ : F →+* L) : Bijective fun M : HomOhcQuadric L =>
    (⟨homQabPoint φ M, RingHom.ext fun c => by simp [homQabPoint]⟩ :
      {f : HomQabRing F →+* L // f.comp (algebraMap F _) = φ}) := by
  constructor
  · intro M N h
    have h1 (i) : homQabPoint φ M (homQabCoord F i) = homQabPoint φ N (homQabCoord F i) :=
      RingHom.congr_fun (congrArg Subtype.val h) _
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j
    · simpa [homQabPoint] using h1 0
    · simpa [homQabPoint] using h1 1
    · simpa [homQabPoint] using h1 2
    · simpa [homQabPoint] using h1 3
  · rintro ⟨f, rfl⟩
    have h1 := congrArg f (hom_qab_trace (F := F))
    have h2 := congrArg f (hom_qab_det (F := F))
    rw [map_add, map_one] at h1
    rw [map_mul, map_mul] at h2
    refine ⟨⟨!![f (homQabCoord F 0), f (homQabCoord F 1); f (homQabCoord F 2),
      f (homQabCoord F 3)], by simpa [Matrix.trace_fin_two] using h1,
      by rw [Matrix.det_fin_two_of, h2, sub_self]⟩, Subtype.ext ?_⟩
    refine hom_qab_ring_ext (fun c => by simp [homQabPoint]) fun i => ?_
    fin_cases i <;> simp [homQabPoint]

/-- The homomorphism of a rational point, extended to L. -/
theorem hom_qab_point_map (φ : F →+* L) (M : HomOhcQuadric F) :
    φ.comp (homQabPoint (RingHom.id F) M) = homQabPoint φ (homOhcQuadricMap φ M) := by
  refine hom_qab_ring_ext (fun c => by simp [homQabPoint]) fun i => ?_
  fin_cases i <;> simp [homQabPoint, homOhcQuadricMap]

/-- The base point z₀ = diag(1, 0) is the origin of the first plane. -/
theorem hom_qab_point_base : homQabPoint (RingHom.id F) (homOhcBase F).pt = homQabOrigin F := by
  refine hom_qab_ring_ext (fun c => by simp [homQabPoint, homQabOrigin]) fun i => ?_
  fin_cases i <;> simp [homQabPoint, homQabOrigin, homOhcBase]

variable (F)

/-- **The Brauer quotient Br(U)/Br(F)** of U = Spec F[U]. -/
abbrev HomQabQuotient : Type (u + 1) :=
  HomQabBr (HomQabRing F) ⧸ (homQabMap (algebraMap F (HomQabRing F))).range

/-- A rational point splits Br(F) → Br(U). -/
theorem hom_qab_section (M : HomOhcQuadric F) (c : HomQabBr F) :
    homQabMap (homQabPoint (RingHom.id F) M) (homQabMap (algebraMap F _) c) = c := by
  have h : (homQabPoint (RingHom.id F) M).comp (algebraMap F _) = RingHom.id F :=
    RingHom.ext fun c => by simp [homQabPoint]
  rw [← hom_qab_map_comp, h, hom_qab_map_id]
  rfl

/-- The quotient Br(U)/Br(F) is trivial if and only if every class of Br(U) is constant. -/
theorem hom_qab_quotient_iff : Subsingleton (HomQabQuotient F) ↔
    Surjective (homQabMap (algebraMap F (HomQabRing F))) := by
  constructor
  · intro h b
    have h1 : (QuotientAddGroup.mk b : HomQabQuotient F) = 0 := Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff b).1 h1
  · intro h
    refine ⟨fun p q => ?_⟩
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact QuotientAddGroup.eq.2 (h _)

end Points

section Evaluation

variable {F : Type u} [Field F] {I : Type*} {K : I → Type u} [∀ v, Field (K v)]
  (Pl : HomOhcPlaces F K)

/-- **The local evaluation at y ∈ U(𝔸), normalized at z₀**: the class b goes to
b(y_v) − b(z₀) in Br(F_v). It is defined on Br(U)/Br(F), because constant classes go to zero. -/
noncomputable def homQabLocal (y : HomOhcAdelicQuadric Pl) (v : I) :
    HomQabQuotient F →+ HomQabBr (K v) :=
  QuotientAddGroup.lift _ (homQabMap (homQabPoint (Pl.emb v) (y.1 v)) -
    (homQabMap (Pl.emb v)).comp (homQabMap (homQabPoint (RingHom.id F) (homOhcBase F).pt))) <| by
    rintro _ ⟨c, rfl⟩
    have h : (homQabPoint (Pl.emb v) (y.1 v)).comp (algebraMap F _) = Pl.emb v :=
      RingHom.ext fun c => by simp [homQabPoint]
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hom_qab_section,
      ← hom_qab_map_comp, h, sub_self]

theorem hom_qab_local_mk (y : HomOhcAdelicQuadric Pl) (v : I) (b : HomQabBr (HomQabRing F)) :
    homQabLocal Pl y v (QuotientAddGroup.mk b) = homQabMap (homQabPoint (Pl.emb v) (y.1 v)) b -
      homQabMap (Pl.emb v) (homQabMap (homQabPoint (RingHom.id F) (homOhcBase F).pt) b) := rfl

/-- **The evaluation e_b(y) = ∏_v χ_v(b(y_v) − b(z₀))** of b ∈ Br(U)/Br(F) at y ∈ U(𝔸). Here χ_v
is a character of Br(F_v). In the manuscript it is exp(2πi·inv_v). -/
noncomputable def homQabEval (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ) (b : HomQabQuotient F)
    (y : HomOhcAdelicQuadric Pl) : ℂ := ∏ᶠ v, χ v (homQabLocal Pl y v b)

/-- The evaluation is one at the base point. -/
theorem hom_qab_eval_base (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ) (b : HomQabQuotient F) :
    homQabEval Pl χ b (homQohDiag Pl (homOhcBase F).pt) = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  have h : homQabPoint (Pl.emb v) ((homQohDiag Pl (homOhcBase F).pt).1 v) =
      (Pl.emb v).comp (homQabPoint (RingHom.id F) (homOhcBase F).pt) :=
    (hom_qab_point_map _ _).symm
  rw [hom_qab_local_mk, h, hom_qab_map_comp, sub_self, AddChar.map_zero_eq_one]

/-- **The normalization at z₀ changes nothing when reciprocity holds.** Let the class
c = b(z₀) ∈ Br(F) satisfy ∏_v χ_v(c) = 1, with finite support, and let b(y_v) have finite
support. Then e_b(y) = ∏_v χ_v(b(y_v)). -/
theorem hom_qab_eval_raw (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ) (b : HomQabBr (HomQabRing F))
    (y : HomOhcAdelicQuadric Pl)
    (hb : (mulSupport fun v => χ v (homQabMap (homQabPoint (Pl.emb v) (y.1 v)) b)).Finite)
    (hc : (mulSupport fun v => χ v (homQabMap (Pl.emb v)
      (homQabMap (homQabPoint (RingHom.id F) (homOhcBase F).pt) b))).Finite)
    (hr : ∏ᶠ v, χ v (homQabMap (Pl.emb v)
      (homQabMap (homQabPoint (RingHom.id F) (homOhcBase F).pt) b)) = 1) :
    homQabEval Pl χ (QuotientAddGroup.mk b) y =
      ∏ᶠ v, χ v (homQabMap (homQabPoint (Pl.emb v) (y.1 v)) b) := by
  unfold homQabEval
  simp only [hom_qab_local_mk, AddChar.map_sub_eq_div]
  rw [finprod_div_distrib hb hc, hr, div_one]

/-- **The comparison of #60 for the actual group and evaluation** holds if and only if every class
of Br(U) is constant. -/
theorem hom_qab_comparison_iff (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ) :
    HomQboComparison Pl (homQabEval Pl χ) ↔
      Surjective (homQabMap (algebraMap F (HomQabRing F))) := by
  rw [hom_qbo_comparison_iff, hom_qab_quotient_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun b y => ?_⟩⟩
  haveI := (hom_qab_quotient_iff F).2 h
  rw [Subsingleton.elim b 0]
  exact finprod_eq_one_of_forall_eq_one fun v => by rw [map_zero, AddChar.map_zero_eq_one]

/-- **The comparison of #60 for the actual Br(U)/Br(F)**, from Br(F[s, q]) = Br(F). -/
theorem hom_qab_comparison (h : Surjective (homQabMap (homQabConst F)))
    (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ) : HomQboComparison Pl (homQabEval Pl χ) :=
  (hom_qab_comparison_iff Pl χ).2 fun b => ⟨_, (hom_qab_constant h b).symm⟩

/-- **(13.6) for U = T\SL₂ with the actual Brauer quotient.** The premises are
Br(F[s, q]) = Br(F) and τ(T) = 1. -/
theorem hom_qab_orbit_identity [CharZero F] [∀ v, CharZero (K v)]
    (h : Surjective (homQabMap (homQabConst F))) (χ : ∀ v, AddChar (HomQabBr (K v)) ℂ)
    {τ : HomQboOrbits F → ℝ} (hτ : τ (homQboIndex (homOhcBase F).pt) = 1) :
    Subsingleton (HomQabQuotient F) ∧
      ∀ y, HasSum (homQboTerm Pl τ y) (∑ᶠ b, homQabEval Pl χ b y) :=
  hom_qbo_brauer Pl (hom_qab_comparison Pl h χ) hτ

end Evaluation

section NumberField

open NumberField

attribute [local instance] hom_qbo_completion_char

/-- **(13.6) for U = T\SL₂ over a number field**, with the actual Br(U)/Br(F) and its evaluation on
U(𝔸). The premises are two instances of Br(k[t]) = Br(k), for k = F and k = F(s), the injectivity of
Br(F[s][q]) → Br(F(s)[q]), and τ(T) = 1. -/
theorem hom_qab_number_field (F : Type u) [Field F] [NumberField F] (h1 : HomQabLine F)
    (h2 : HomQabLine (FractionRing F[X])) (h3 : HomQabGeneric F)
    (χ : ∀ v, AddChar (HomQabBr (HomOhcCompletion F v)) ℂ) {τ : HomQboOrbits F → ℝ}
    (hτ : τ (homQboIndex (homOhcBase F).pt) = 1) :
    HomQboComparison (homOhcNumberField F) (homQabEval (homOhcNumberField F) χ) ∧
    Subsingleton (HomQabQuotient F) ∧ ∀ y, HasSum (homQboTerm (homOhcNumberField F) τ y)
      (∑ᶠ b, homQabEval (homOhcNumberField F) χ b y) :=
  have h := hom_qab_plane_constant h1 h2 h3
  ⟨hom_qab_comparison _ h χ, hom_qab_orbit_identity _ h χ hτ⟩

end NumberField

end

section

open AlgebraicGeometry CategoryTheory

/-! ### The scheme U -/

section Scheme

variable (F : Type u) [Field F]

/-- **Spec F[U] is the open orbit in ℙ¹ × ℙ¹**, the complement of the diagonal. This is `homQsoIso`
of #81; the two presentations of F[U] are the same. -/
noncomputable def homQabScheme : Spec (.of (HomQabRing F)) ≅ (homQsoU F).toScheme := homQsoIso F

/-- The isomorphism is over F. -/
theorem hom_qab_scheme_over :
    (homQabScheme F).hom ≫ homQsoUStr F = homQsoStr F (HomQabRing F) := hom_qso_iso_over F

variable {F}

/-- The homomorphism of a point is the one of #81. -/
theorem hom_qab_point_eq {L : Type u} [Field L] (φ : F →+* L) (M : HomOhcQuadric L) :
    homQabPoint φ M = homQsoOfPt φ M := by
  have h (i j : Fin 2) :
      homQsoOfPt φ M (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) = M.1 i j :=
    MvPolynomial.eval₂Hom_X' φ (fun p : Fin 2 × Fin 2 => M.1 p.1 p.2) (i, j)
  refine hom_qab_ring_ext (fun c => ?_) fun i => ?_
  · exact (by simp [homQabPoint] : homQabPoint φ M (algebraMap F _ c) = φ c).trans
      (RingHom.congr_fun (hom_qso_of_pt_base φ M) c).symm
  · fin_cases i
    · exact (by simp [homQabPoint] : homQabPoint φ M (homQabCoord F 0) = M.1 0 0).trans
        (h 0 0).symm
    · exact (by simp [homQabPoint] : homQabPoint φ M (homQabCoord F 1) = M.1 0 1).trans
        (h 0 1).symm
    · exact (by simp [homQabPoint] : homQabPoint φ M (homQabCoord F 2) = M.1 1 0).trans
        (h 1 0).symm
    · exact (by simp [homQabPoint] : homQabPoint φ M (homQabCoord F 3) = M.1 1 1).trans
        (h 1 1).symm

/-- **The points used in the evaluation are the points of the scheme U.** -/
theorem hom_qab_scheme_point {L : Type u} [Field L] (φ : F →+* L) (M : HomOhcQuadric L) :
    (homQsoFieldPts φ M).1 =
      Spec.map (CommRingCat.ofHom (homQabPoint φ M)) ≫ (homQabScheme F).hom := by
  rw [hom_qab_point_eq]
  rfl

end Scheme

end

end Manin
