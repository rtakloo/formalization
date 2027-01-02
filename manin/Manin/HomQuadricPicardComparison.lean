import Manin.HomQuadricProductSchemeIso
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Invertible module gluing on the four split quadric charts

Compare the group of transitions on the scheme opens of #69, modulo
isomorphism in frames, with the rational Čech model of #48. On each chart
an arbitrary tensor-invertible module admits a frame. The comparison uses
sections and restrictions on the affine pieces. Descent to a Picard group
of sheaves of modules on the whole scheme remains separate.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ### Linear algebra in frames -/

section Lines
variable {R S : Type u} [CommRing R] [CommRing S]

/-- Multiplication by a unit is a transition of the free rank-one module. -/
def homQpiMul (a : Rˣ) : R ≃ₗ[R] R := LinearEquiv.smulOfUnit a

theorem hom_qpi_apply (a : Rˣ) (x : R) : homQpiMul a x = (a : R) * x := rfl

theorem hom_qpi_scalar (e : R ≃ₗ[R] R) (x : R) : e x = x * e 1 :=
  calc e x = e (x • (1 : R)) := by rw [smul_eq_mul, mul_one]
       _ = _ := e.map_smul x 1

/-- Every linear automorphism of the rank-one module gives a unit. -/
def homQpiAut (R : Type u) [CommRing R] : Rˣ ≃ (R ≃ₗ[R] R) where
  toFun := homQpiMul
  invFun e := Units.mkOfMulEqOne (e 1) (e.symm 1) (by
    rw [← hom_qpi_scalar e.symm, e.symm_apply_apply])
  left_inv a := Units.ext (mul_one (a : R))
  right_inv e := by
    ext x
    change e 1 * x = e x
    rw [mul_comm, ← hom_qpi_scalar]

/-- Extension along a ring restriction is scalar extension on free lines. -/
theorem hom_qpi_base_change [Algebra R S] (a : Rˣ) (t : S ⊗[R] R) :
    TensorProduct.rid R S (LinearEquiv.baseChange R S R R (homQpiMul a) t) =
      homQpiMul (Units.map (algebraMap R S).toMonoidHom a) (TensorProduct.rid R S t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s r =>
    change TensorProduct.rid R S (s ⊗ₜ[R] homQpiMul a r) = _
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, hom_qpi_apply, hom_qpi_apply,
      mul_smul, Algebra.smul_def]
    rfl

/-- Under R ⊗ R ≃ R the tensor product of the transitions multiplies the units. -/
theorem hom_qpi_tensor (a b : Rˣ) (t : R ⊗[R] R) :
    TensorProduct.lid R R (TensorProduct.congr (homQpiMul a) (homQpiMul b) t) =
      homQpiMul (a * b) (TensorProduct.lid R R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.congr_tmul, TensorProduct.lid_tmul, hom_qpi_apply,
      Units.val_mul, smul_eq_mul]
    ac_rfl

/-- In the same direction the dual transition is the transpose of the inverse. -/
theorem hom_qpi_dual (a : Rˣ) (φ : Module.Dual R R) :
    (homQpiMul a).symm.dualMap φ 1 = homQpiMul a⁻¹ (φ 1) := by
  rw [LinearEquiv.dualMap_apply]
  change φ (((a⁻¹ : Rˣ) : R) • (1 : R)) = _
  exact φ.map_smul _ _

end Lines

section Restrict
variable {R T S M N : Type u} [CommRing R] [CommRing T] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module T N]
    [Algebra R S] [Algebra T S]

/-- A frame of a chart module induces a frame of its restriction. -/
def homQpiRestrict (S : Type u) [CommRing S] [Algebra R S] (e : R ≃ₗ[R] M) :
    S ≃ₗ[S] S ⊗[R] M :=
  (TensorProduct.AlgebraTensorModule.rid R S S).symm.trans (LinearEquiv.baseChange R S R M e)

/-- Coordinate extraction on any two tensor extensions of framed modules. -/
def homQpiTransition (S : Type u) [CommRing S] [Algebra R S] [Algebra T S]
    (a : R ≃ₗ[R] M) (b : T ≃ₗ[T] N) :
    (S ⊗[T] N ≃ₗ[S] S ⊗[R] M) ≃ Sˣ where
  toFun f := (homQpiAut S).symm
    (((homQpiRestrict S b).trans f).trans (homQpiRestrict S a).symm)
  invFun u := (((homQpiRestrict S b).symm.trans (homQpiMul u)).trans (homQpiRestrict S a))
  left_inv f := by
    change (((homQpiRestrict S b).symm.trans (homQpiAut S ((homQpiAut S).symm _))).trans _) = f
    rw [Equiv.apply_symm_apply]
    ext x
    simp
  right_inv u := by
    apply (homQpiAut S).injective
    rw [Equiv.apply_symm_apply]
    ext x
    simp [homQpiAut]

theorem hom_qpi_transition (a : R ≃ₗ[R] M) (b : T ≃ₗ[T] N)
    (f : S ⊗[T] N ≃ₗ[S] S ⊗[R] M) (x : S) :
    f (homQpiRestrict S b x) =
      homQpiRestrict S a (homQpiMul (homQpiTransition S a b f) x) := by
  have h := congrArg (fun e : S ⊗[T] N ≃ₗ[S] S ⊗[R] M => e (homQpiRestrict S b x))
    ((homQpiTransition S a b).symm_apply_apply f)
  symm
  simpa only [homQpiTransition, Equiv.coe_fn_symm_mk, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply] using h

end Restrict

/-! ### Restriction of sections on the product cover -/


section Sections
variable {k : Type u} [Field k]

/-- Actual global sections of an affine piece of the four-chart cover. -/
abbrev HomQpiR (A : Subalgebra k (HomQpgLaurent k)) := ↥Γ(Spec (.of A), ⊤)

/-- Restrict units along the indicated scheme morphism. -/
def homQpiRes {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) :
    (HomQpiR A)ˣ →* (HomQpiR B)ˣ :=
  Units.map (homQscRes h).appTop.hom.toMonoidHom

theorem hom_qpi_base {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) (a : (HomQpiR A)ˣ) :
    letI := (homQscRes h).appTop.hom.toAlgebra
    ∀ t : HomQpiR B ⊗[HomQpiR A] HomQpiR A,
      TensorProduct.rid (HomQpiR A) (HomQpiR B)
        (LinearEquiv.baseChange _ _ _ _ (homQpiMul a) t) =
      homQpiMul (homQpiRes h a) (TensorProduct.rid (HomQpiR A) (HomQpiR B) t) := by
  letI := (homQscRes h).appTop.hom.toAlgebra
  exact hom_qpi_base_change (S := HomQpiR B) a

end Sections

section Rational
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

def homQpiValue (A : Subalgebra k (HomQpgLaurent k)) : HomQpiR A →+* F :=
  (A.map (homQpgIncl k F)).val.toRingHom.comp (homQscSections k F A).hom.hom

def homQpiUnit (A : Subalgebra k (HomQpgLaurent k)) : (HomQpiR A)ˣ →* Fˣ :=
  Units.map (homQpiValue k F A).toMonoidHom

theorem hom_qpi_injective (A : Subalgebra k (HomQpgLaurent k)) :
    Function.Injective (homQpiValue k F A) :=
  fun _ _ h => (homQscSections k F A).commRingCatIsoToRingEquiv.injective (Subtype.ext h)

theorem hom_qpi_unit_injective (A : Subalgebra k (HomQpgLaurent k)) :
    Function.Injective (homQpiUnit k F A) :=
  Units.map_injective (hom_qpi_injective k F A)

theorem hom_qpi_restrict {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) (a : HomQpiR A) :
    homQpiValue k F B ((homQscRes h).appTop.hom a) = homQpiValue k F A a :=
  congrArg Subtype.val (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (hom_qsc_sections k F h)) a)

theorem hom_qpi_res {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) (a : (HomQpiR A)ˣ) :
    homQpiUnit k F B (homQpiRes h a) = homQpiUnit k F A a :=
  Units.ext (hom_qpi_restrict k F h a)

theorem hom_qpi_image (A : Subalgebra k (HomQpgLaurent k)) (u : Fˣ) :
    u ∈ homQpgUnits (A.map (homQpgIncl k F)) ↔ ∃ a, homQpiUnit k F A a = u := by
  let e := (homQscSections k F A).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨hu, hu'⟩
    let v : (A.map (homQpgIncl k F))ˣ :=
      Units.mkOfMulEqOne ⟨u, hu⟩ ⟨_, hu'⟩ (Subtype.ext u.mul_inv)
    refine ⟨Units.map e.symm.toMonoidHom v, Units.ext ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply v)
  · rintro ⟨a, rfl⟩
    exact ⟨(e a).property, (e ((a⁻¹ : (HomQpiR A)ˣ) : HomQpiR A)).property⟩

theorem hom_qpi_chart_image (i : I₄) (u : Fˣ) :
    u ∈ homQpgUnits ((homQpgX4 k F).ring i i) ↔ ∃ a, homQpiUnit k F (homQpgChart k i) a = u := by
  change u ∈ homQpgUnits ((homQpgOverlap k i i).map (homQpgIncl k F)) ↔ _
  rw [hom_qpg_overlap_self, hom_qpi_image]

end Rational

/-! ### Gluing and isomorphism classes -/

section Glue
variable (k : Type u) [Field k]

abbrev HomQpiChart (i : I₄) := HomQpiR (homQpgChart k i)
abbrev HomQpiPair (i j : I₄) := HomQpiR (homQpgOverlap k i j)
abbrev HomQpiTriple (i j l : I₄) := HomQpiR (homQscTriple k i j l)

def homQpiLeft (i j : I₄) : (HomQpiChart k i)ˣ →* (HomQpiPair k i j)ˣ :=
  homQpiRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)

def homQpiRight (i j : I₄) : (HomQpiChart k j)ˣ →* (HomQpiPair k i j)ˣ :=
  homQpiRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)

def homQpiAB (i j l : I₄) : (HomQpiPair k i j)ˣ →* (HomQpiTriple k i j l)ˣ :=
  homQpiRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left)

def homQpiBC (i j l : I₄) : (HomQpiPair k j l)ˣ →* (HomQpiTriple k i j l)ˣ :=
  homQpiRes (show homQpgOverlap k j l ≤ homQscTriple k i j l from
    sup_le (le_sup_right.trans le_sup_left) le_sup_right)

def homQpiAC (i j l : I₄) : (HomQpiPair k i l)ˣ →* (HomQpiTriple k i j l)ˣ :=
  homQpiRes (hom_qsc_third k i j l)

/-- Transition of the j frame to the i frame. The equation lives in the
sections on the triple intersection. No function field enters here. -/
def homQpiGlue : Subgroup (∀ i j, (HomQpiPair k i j)ˣ) where
  carrier := {g | ∀ i j l, homQpiAB k i j l (g i j) * homQpiBC k i j l (g j l) =
    homQpiAC k i j l (g i l)}
  one_mem' i j l := by simp
  mul_mem' {g g'} hg hg' i j l := by
    simp only [Pi.mul_apply, map_mul]
    rw [mul_mul_mul_comm, hg, hg']
  inv_mem' {g} hg i j l := by
    simp only [Pi.inv_apply, map_inv]
    rw [← mul_inv, hg]

/-- The subgroup of frame changes on the four chart modules. -/
def homQpiChanges : Subgroup (homQpiGlue k) where
  carrier := {g | ∃ b : ∀ i, (HomQpiChart k i)ˣ,
    ∀ i j, homQpiRight k i j (b j) / homQpiLeft k i j (b i) = g.1 i j}
  one_mem' := ⟨1, fun i j => by simp⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun i j => ?_⟩
    simp only [Pi.mul_apply, map_mul, Subgroup.coe_mul]
    rw [mul_div_mul_comm, ha, hb]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, fun i j => ?_⟩
    simp only [Pi.inv_apply, map_inv, Subgroup.coe_inv]
    rw [← ha, inv_div_inv, inv_div]

/-- Isomorphism classes for the explicit trivialized cover. -/
abbrev HomQpiPic := homQpiGlue k ⧸ homQpiChanges k
abbrev homQpiClass : homQpiGlue k →* HomQpiPic k := QuotientGroup.mk' _

end Glue

section Cover
variable (k : Type u) [Field k]

/-- Geometric locations of the data and the cocycle as a composite of
linear maps on the actual triple intersection. -/
theorem hom_qpi_cover (g : homQpiGlue k) :
    (∀ x : homQpsX k, ∃ i, x ∈ Set.range (homQpsChart k i).base) ∧
    (∀ i j, IsPullback
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
      (homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right))
      (homQpsChart k i) (homQpsChart k j)) ∧
    ∀ i j l, IsPullback
      (homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left))
      (homQscRes (show homQpgChart k l ≤ homQscTriple k i j l from le_sup_right))
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫ homQpsChart k i)
      (homQpsChart k l) ∧
      ∀ x : HomQpiTriple k i j l,
        homQpiMul (homQpiAB k i j l (g.1 i j)) (homQpiMul (homQpiBC k i j l (g.1 j l)) x) =
          homQpiMul (homQpiAC k i j l (g.1 i l)) x := by
  refine ⟨hom_qps_cover k, hom_qps_pair_pullback k,
    fun i j l => ⟨hom_qps_triple_pullback k i j l, fun x => ?_⟩⟩
  rw [hom_qpi_apply, hom_qpi_apply, hom_qpi_apply, ← mul_assoc, ← Units.val_mul, g.2]

end Cover

section Isomorphism
variable (k : Type u) [Field k]

theorem hom_qpi_square {R : Type u} [CommRing R] (a b g h : Rˣ) :
    b / a = g⁻¹ * h ↔ ∀ x : R, homQpiMul a (homQpiMul h x) = homQpiMul g (homQpiMul b x) := by
  rw [mul_comm g⁻¹, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, mul_comm b, mul_comm h]
  constructor
  · intro e x
    rw [hom_qpi_apply, hom_qpi_apply, hom_qpi_apply, hom_qpi_apply, ← mul_assoc, ← mul_assoc,
      ← Units.val_mul, ← Units.val_mul, e]
  · intro e
    exact Units.ext (by simpa only [hom_qpi_apply, mul_one] using (e 1).symm)

/-- An actual isomorphism in frames. The chart isomorphisms from h to g
give commuting squares of linear maps after scalar extension. -/
def HomQpiIso (g h : homQpiGlue k) : Prop :=
  ∃ e : ∀ i, HomQpiChart k i ≃ₗ[HomQpiChart k i] HomQpiChart k i,
    ∀ i j (x : HomQpiPair k i j),
      homQpiMul (homQpiLeft k i j ((homQpiAut _).symm (e i))) (homQpiMul (h.1 i j) x) =
      homQpiMul (g.1 i j) (homQpiMul (homQpiRight k i j ((homQpiAut _).symm (e j))) x)

theorem hom_qpi_iso (g h : homQpiGlue k) :
    homQpiClass k g = homQpiClass k h ↔ HomQpiIso k g h := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => homQpiAut _ (a i), fun i j => ?_⟩
    rw [← hom_qpi_square, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ha i j
  · rintro ⟨e, he⟩
    refine ⟨fun i => (homQpiAut _).symm (e i), fun i j => ?_⟩
    exact (hom_qpi_square _ _ _ _).mpr (he i j)

end Isomorphism

/-! ### Triviality of tensor-invertible modules on these affine charts -/

section Free
open scoped Pointwise
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- A tensor inverse detects zero vectors. -/
theorem hom_qpi_detect (p : M ⊗[R] N ≃ₗ[R] R) (x : M)
    (h : ∀ y : N, p (x ⊗ₜ[R] y) = 0) : x = 0 := by
  have hm (z : M ⊗[R] N) : p z • x = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul]
    | add _ _ h₁ h₂ => rw [map_add, add_smul, h₁, h₂, add_zero]
    | tmul a b =>
      have hx : x ⊗ₜ[R] b = 0 := p.injective ((h b).trans (map_zero p).symm)
      let f := TensorProduct.curry p.toLinearMap a
      have e := congrArg (TensorProduct.map (LinearMap.id (R := R) (M := M)) f) hx
      rw [TensorProduct.map_tmul, map_zero] at e
      have h' := congrArg (TensorProduct.rid R M) e
      rw [TensorProduct.rid_tmul, map_zero] at h'
      exact h'
  simpa using hm (p.symm 1)

/-- A nonzero value of the tensor pairing gives a rank-one factorization. -/
theorem hom_qpi_cross [IsDomain R] (p : M ⊗[R] N ≃ₗ[R] R) (a : M) (b : N)
    (h : p (a ⊗ₜ[R] b) ≠ 0) (x : M) (y : N) :
    p (x ⊗ₜ[R] b) * p (a ⊗ₜ[R] y) = p (x ⊗ₜ[R] y) * p (a ⊗ₜ[R] b) := by
  have ht : p (a ⊗ₜ[R] b) • (x ⊗ₜ[R] y) = p (x ⊗ₜ[R] y) • (a ⊗ₜ[R] b) := by
    apply p.injective
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  let e := TensorProduct.curry p.toLinearMap
  let t := (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map (e.flip b) (e a))
  have he (x : M) (y : N) : t (x ⊗ₜ[R] y) = p (x ⊗ₜ[R] b) * p (a ⊗ₜ[R] y) := by
    unfold t
    rw [LinearMap.comp_apply, TensorProduct.map_tmul]
    rfl
  have hs := congrArg t ht
  rw [map_smul, map_smul, he, he, smul_eq_mul, smul_eq_mul, mul_left_comm (p (x ⊗ₜ[R] y))] at hs
  exact mul_left_cancel₀ h hs

theorem hom_qpi_embedding [IsDomain R] (p : M ⊗[R] N ≃ₗ[R] R) :
    ∃ (a : M) (b : N), p (a ⊗ₜ[R] b) ≠ 0 ∧
      Function.Injective (fun x : M => p (x ⊗ₜ[R] b)) := by
  have h : ∃ (a : M) (b : N), p (a ⊗ₜ[R] b) ≠ 0 := by
    by_contra! h
    have h0 (z : M ⊗[R] N) : p z = 0 := by
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul a b => exact h a b
      | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    exact one_ne_zero ((p.apply_symm_apply 1).symm.trans (h0 _))
  obtain ⟨a,b,h⟩ := h
  refine ⟨a, b, h, fun x x' hx => sub_eq_zero.mp (hom_qpi_detect p (x - x') fun y => ?_)⟩
  rw [TensorProduct.sub_tmul, map_sub, sub_eq_zero]
  change p (x ⊗ₜ[R] b) = p (x' ⊗ₜ[R] b) at hx
  apply mul_right_cancel₀ h
  rw [← hom_qpi_cross p a b h, ← hom_qpi_cross p a b h, hx]

end Free

section Frame
open scoped Pointwise
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- Transfer the computation of invertible fractional submodules to arbitrary
tensor-invertible modules. No embedding of the given module is assumed. -/
theorem hom_qpi_frame {k F : Type*} [Field k] [Field F] [Algebra k F]
    {T : Subalgebra k F} (e : R ≃+* T) (hT : HomQpgTrivial T)
    (p : M ⊗[R] N ≃ₗ[R] R) : Nonempty (R ≃ₗ[R] M) := by
  let φ : R →+* F := T.val.toRingHom.comp e.toRingHom
  have hφ : Function.Injective φ := fun _ _ h => e.injective (Subtype.ext h)
  letI : IsDomain R := Function.Injective.isDomain φ hφ
  obtain ⟨a,b,h,hb⟩ := hom_qpi_embedding p
  let f (x : M) := φ (p (x ⊗ₜ[R] b))
  let g (y : N) := φ (p (a ⊗ₜ[R] y)) / φ (p (a ⊗ₜ[R] b))
  have hinj : Function.Injective f := hφ.comp hb
  have hf (r : R) (x : M) : f (r • x) = φ r * f x := by
    unfold f
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, map_mul]
  have hg (x : M) (y : N) : f x * g y = φ (p (x ⊗ₜ[R] y)) := by
    unfold f g
    rw [← mul_div_assoc, div_eq_iff (fun hz => h (hφ (hz.trans (map_zero φ).symm))),
      ← map_mul φ, ← map_mul φ, hom_qpi_cross p a b h]
  let J : Submodule T F := {
    carrier := Set.range f
    zero_mem' := ⟨0, by simp [f]⟩
    add_mem' := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x + y, by simp only [f, TensorProduct.add_tmul, map_add]⟩
    smul_mem' := by
      rintro r _ ⟨x,rfl⟩
      refine ⟨e.symm r • x, ?_⟩
      rw [hf]
      change (e (e.symm r) : F) * f x = _
      rw [e.apply_symm_apply]
      rfl }
  let K := Submodule.span T (Set.range g)
  have hJK : J * K = 1 := by
    have hj : J = Submodule.span T (Set.range f) := (Submodule.span_eq J).symm
    rw [hj, show K = Submodule.span T (Set.range g) from rfl, Submodule.span_mul_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
      change f x * g y ∈ (1 : Submodule T F)
      rw [hg]
      exact Submodule.mem_one.mpr ⟨e _,rfl⟩
    · refine Submodule.one_le.mpr ?_
      have hm (z : M ⊗[R] N) : φ (p z) ∈ Submodule.span T (Set.range f * Set.range g) := by
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
        | add _ _ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
        | tmul x y => exact Submodule.subset_span ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,hg x y⟩
      simpa using hm (p.symm 1)
  obtain ⟨u,hu⟩ := hT (Units.mkOfMulEqOne J K hJK)
  have hs : Submodule.span T {(u : F)} = J := congrArg Units.val hu
  have huJ : (u : F) ∈ J := hs ▸ Submodule.mem_span_singleton_self _
  obtain ⟨v,hv⟩ : ∃ v, f v = (u : F) := huJ
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M v) ⟨?_,?_⟩⟩
  · intro r s hrs
    have he : f (r • v) = f (s • v) := congrArg f hrs
    rw [hf, hf, hv] at he
    exact hφ (mul_right_cancel₀ u.ne_zero he)
  · intro x
    have hx : f x ∈ J := ⟨x,rfl⟩
    rw [← hs, Submodule.mem_span_singleton] at hx
    obtain ⟨r,hr⟩ := hx
    refine ⟨e.symm r, hinj ?_⟩
    change f (e.symm r • v) = f x
    rw [hf, hv]
    change (e (e.symm r) : F) * (u : F) = _
    rw [e.apply_symm_apply]
    exact hr

/-- Every tensor-invertible module on each actual affine chart admits a frame. -/
theorem hom_qpi_chart_frame (k : Type u) [Field k] (i : I₄)
    {M N : Type*} [AddCommGroup M] [Module (HomQpiChart k i) M]
    [AddCommGroup N] [Module (HomQpiChart k i) N]
    (p : M ⊗[HomQpiChart k i] N ≃ₗ[HomQpiChart k i] HomQpiChart k i) :
    Nonempty (HomQpiChart k i ≃ₗ[HomQpiChart k i] M) := by
  let F := FractionRing (HomQpgLaurent k)
  let e := (Scheme.ΓSpecIso (CommRingCat.of (homQpgChart k i))).commRingCatIsoToRingEquiv
  exact hom_qpi_frame (e.trans (homQscChartIso k F i).toRingEquiv) (hom_qpg_chart_trivial i) p

end Frame

/-! ### Equivalence with the Čech group -/

section Comparison
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- The triple condition is detected in F because sections inject there. -/
theorem hom_qpi_cycle_iff (g : ∀ i j, (HomQpiPair k i j)ˣ) :
    g ∈ homQpiGlue k ↔ ∀ i j l,
      homQpiUnit k F (homQpgOverlap k i j) (g i j) *
        homQpiUnit k F (homQpgOverlap k j l) (g j l) =
          homQpiUnit k F (homQpgOverlap k i l) (g i l) := by
  change (∀ i j l, homQpiAB k i j l (g i j) * homQpiBC k i j l (g j l) =
    homQpiAC k i j l (g i l)) ↔ _
  refine forall_congr' fun i => ?_
  refine forall_congr' fun j => ?_
  refine forall_congr' fun l => ?_
  rw [← (hom_qpi_unit_injective k F (homQscTriple k i j l)).eq_iff, map_mul,
    homQpiAB, homQpiBC, homQpiAC, hom_qpi_res, hom_qpi_res, hom_qpi_res]

def homQpiToCocycle : homQpiGlue k →* homQpgCocycles (homQpgX4 k F) where
  toFun g := ⟨fun i j => homQpiUnit k F (homQpgOverlap k i j) (g.1 i j),
    fun i j => (hom_qpi_image k F _ _).mpr ⟨g.1 i j, rfl⟩, (hom_qpi_cycle_iff k F g.1).mp g.2⟩
  map_one' := Subtype.ext (funext fun i => funext fun j =>
    map_one (homQpiUnit k F (homQpgOverlap k i j)))
  map_mul' g h := Subtype.ext (funext fun i => funext fun j =>
    map_mul (homQpiUnit k F (homQpgOverlap k i j)) (g.1 i j) (h.1 i j))

theorem hom_qpi_cocycle (g : homQpiGlue k) (i j : I₄) :
    (homQpiToCocycle k F g).1 i j = homQpiUnit k F (homQpgOverlap k i j) (g.1 i j) := rfl

theorem hom_qpi_bijective : Function.Bijective (homQpiToCocycle k F) := by
  constructor
  · intro g h he
    exact Subtype.ext (funext fun i => funext fun j =>
      hom_qpi_unit_injective k F (homQpgOverlap k i j) (congrFun (congrFun
        (congrArg Subtype.val he) i) j))
  · intro c
    choose a ha using fun i j => (hom_qpi_image k F (homQpgOverlap k i j) (c.1 i j)).mp (c.2.1 i j)
    have h : a ∈ homQpiGlue k := by
      rw [hom_qpi_cycle_iff k F]
      intro i j l
      rw [ha, ha, ha, c.2.2]
    exact ⟨⟨a, h⟩, Subtype.ext (funext fun i => funext fun j => ha i j)⟩

def homQpiMap : homQpiGlue k →* HomQpgCech (homQpgX4 k F) :=
  (homQpgClass _).comp (homQpiToCocycle k F)

theorem hom_qpi_kernel : homQpiChanges k = (homQpiMap k F).ker := by
  ext g
  rw [MonoidHom.mem_ker, homQpiMap, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => homQpiUnit k F (homQpgChart k i) (a i),
      fun i => (hom_qpi_chart_image k F i _).mpr ⟨a i, rfl⟩, ?_⟩
    funext i j
    rw [hom_qpg_delta_apply, hom_qpi_cocycle, ← ha i j, map_div, homQpiRight, homQpiLeft,
      hom_qpi_res, hom_qpi_res]
  · rintro ⟨u, hu, he⟩
    choose a ha using fun i => (hom_qpi_chart_image k F i _).mp (hu i)
    refine ⟨a, fun i j => hom_qpi_unit_injective k F (homQpgOverlap k i j) ?_⟩
    rw [map_div, homQpiRight, homQpiLeft, hom_qpi_res, hom_qpi_res, ha, ha]
    exact congrFun (congrFun he i) j

theorem hom_qpi_onto : Function.Surjective (homQpiMap k F) :=
  (QuotientGroup.mk'_surjective _).comp (hom_qpi_bijective k F).2

/-- Comparison for the four affine opens of the scheme product. -/
def homQpiCompare : HomQpiPic k ≃* HomQpgCech (homQpgX4 k F) :=
  (QuotientGroup.quotientMulEquivOfEq (hom_qpi_kernel k F)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (hom_qpi_onto k F))

theorem hom_qpi_compare (g : homQpiGlue k) :
    homQpiCompare k F (homQpiClass k g) =
      homQpgClass _ (homQpiToCocycle k F g) := rfl

end Comparison

/-! ### Changes of frames for arbitrary chart modules -/

section Change
variable {R T S M N : Type u} [CommRing R] [CommRing T] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module T N]
    [Algebra R S] [Algebra T S]

def homQpiScale (a a' : R ≃ₗ[R] M) : Rˣ := (homQpiAut R).symm (a'.trans a.symm)

theorem hom_qpi_scale (a a' : R ≃ₗ[R] M) (x : S) :
    homQpiRestrict S a' x = homQpiRestrict S a
      (homQpiMul (Units.map (algebraMap R S).toMonoidHom (homQpiScale a a')) x) := by
  have h : a' 1 = (homQpiScale a a' : R) • a 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (a.apply_symm_apply (a' 1)).symm
  change x ⊗ₜ[R] a' 1 = ((algebraMap R S (homQpiScale a a')) * x) ⊗ₜ[R] a 1
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]

/-- Changing the two chart frames alters transition coordinates by the
quotient of the restricted frame changes. -/
theorem hom_qpi_change (a a' : R ≃ₗ[R] M) (b b' : T ≃ₗ[T] N)
    (f : S ⊗[T] N ≃ₗ[S] S ⊗[R] M) :
    Units.map (algebraMap T S).toMonoidHom (homQpiScale b b') /
      Units.map (algebraMap R S).toMonoidHom (homQpiScale a a') =
      (homQpiTransition S a b f)⁻¹ * homQpiTransition S a' b' f := by
  rw [hom_qpi_square]
  intro x
  apply (homQpiRestrict S a).injective
  rw [← hom_qpi_scale, ← hom_qpi_transition, ← hom_qpi_transition, ← hom_qpi_scale]

end Change

section Modules
variable (k : Type u) [Field k]
variable (M : I₄ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module (HomQpiChart k i) (M i)]

/-- Pair maps between the actual scalar extensions of the chart modules. -/
abbrev HomQpiMaps := ∀ i j : I₄,
  letI := (homQscRes
    (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom.toAlgebra
  letI := (homQscRes
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom.toAlgebra
  HomQpiPair k i j ⊗[HomQpiChart k j] M j ≃ₗ[HomQpiPair k i j]
    HomQpiPair k i j ⊗[HomQpiChart k i] M i

abbrev HomQpiFrames := ∀ i, HomQpiChart k i ≃ₗ[HomQpiChart k i] M i

/-- The coordinates of the pair isomorphisms in a system of frames. -/
def homQpiCoords (a : HomQpiFrames k M) (f : HomQpiMaps k M) (i j : I₄) :
    (HomQpiPair k i j)ˣ :=
  letI := (homQscRes
    (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom.toAlgebra
  letI := (homQscRes
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom.toAlgebra
  homQpiTransition _ (a i) (a j) (f i j)

/-- The class extracted from pair maps satisfying the triple equation is
independent of the chosen local frames. -/
theorem hom_qpi_independent (a b : HomQpiFrames k M) (f : HomQpiMaps k M)
    (ha : homQpiCoords k M a f ∈ homQpiGlue k)
    (hb : homQpiCoords k M b f ∈ homQpiGlue k) :
    homQpiClass k ⟨_, ha⟩ = homQpiClass k ⟨_, hb⟩ := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  refine ⟨fun i => homQpiScale (a i) (b i), fun i j => ?_⟩
  letI := (homQscRes
    (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom.toAlgebra
  letI := (homQscRes
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom.toAlgebra
  exact hom_qpi_change (a i) (b i) (a j) (b j) (f i j)

end Modules

section Normalization
variable (k : Type u) [Field k]
variable (M : I₄ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module (HomQpiChart k i) (M i)]

theorem hom_qpi_factor (a b : HomQpiFrames k M) (f : HomQpiMaps k M) (i j : I₄) :
    homQpiCoords k M b f i j = homQpiCoords k M a f i j *
      (homQpiRight k i j (homQpiScale (a j) (b j)) /
        homQpiLeft k i j (homQpiScale (a i) (b i))) := by
  letI := (homQscRes
    (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom.toAlgebra
  letI := (homQscRes
    (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom.toAlgebra
  rw [← inv_mul_eq_iff_eq_mul]
  exact (hom_qpi_change (a i) (b i) (a j) (b j) (f i j)).symm

/-- The triple equation in any one choice of frames suffices. -/
theorem hom_qpi_compatible (a b : HomQpiFrames k M) (f : HomQpiMaps k M)
    (ha : homQpiCoords k M a f ∈ homQpiGlue k) :
    homQpiCoords k M b f ∈ homQpiGlue k := by
  let F := FractionRing (HomQpgLaurent k)
  rw [hom_qpi_cycle_iff k F] at ha ⊢
  intro i j l
  rw [hom_qpi_factor k M a b, hom_qpi_factor k M a b, hom_qpi_factor k M a b]
  simp only [map_mul, map_div, homQpiRight, homQpiLeft, hom_qpi_res]
  rw [mul_mul_mul_comm, ha]
  congr 1
  exact div_mul_div_cancel' _ _ _

end Normalization

/-! ### The diagonal and the first tautological line -/

section Data
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- Lift a family of rational frames to its unique transition data in sections. -/
def homQpiLift (a : homQpgData (homQpgX4 k F)) : homQpiGlue k :=
  (MulEquiv.ofBijective (homQpiToCocycle k F) (hom_qpi_bijective k F)).symm
    (homQpgDataCocycle _ a)

theorem hom_qpi_lift (a : homQpgData (homQpgX4 k F)) :
    homQpiToCocycle k F (homQpiLift k F a) = homQpgDataCocycle _ a :=
  (MulEquiv.ofBijective _ (hom_qpi_bijective k F)).apply_symm_apply _

theorem hom_qpi_ratio (a : homQpgData (homQpgX4 k F)) (i j : I₄) :
    homQpiValue k F (homQpgOverlap k i j) ((homQpiLift k F a).1 i j) =
      (a.1 j : F) / (a.1 i : F) := by
  change ((homQpiUnit k F _ ((homQpiLift k F a).1 i j)) : F) = _
  rw [← hom_qpi_cocycle, hom_qpi_lift]
  exact Units.val_div_eq_div_val _ _

abbrev homQpiDiagonal : homQpiGlue k := homQpiLift k F (homQpgDiagonalData k F)
abbrev homQpiLine : homQpiGlue k := homQpiLift k F (homQpgLineData k F)

/-- The bidegree on actual transition classes. -/
def homQpiDegree : HomQpiPic k ≃* Multiplicative (ℤ × ℤ) :=
  (homQpiCompare k F).trans (homQpgBidegree k F)

theorem hom_qpi_degrees :
    homQpiDegree k F (homQpiClass k (homQpiDiagonal k F)) = .ofAdd (1, 1) ∧
    homQpiDegree k F (homQpiClass k (homQpiLine k F)) = .ofAdd (-1, 0) := by
  simp only [homQpiDegree, MulEquiv.trans_apply, hom_qpi_compare, homQpiDiagonal, homQpiLine,
    hom_qpi_lift]
  exact hom_qpg_bidegrees k F

theorem hom_qpi_transport {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (x a b : G) (h : ∃! m : ℤ × ℤ, e x = e a ^ m.1 * e b ^ m.2) :
    ∃! m : ℤ × ℤ, x = a ^ m.1 * b ^ m.2 := by
  simpa only [← map_zpow, ← map_mul, e.injective.eq_iff] using h

theorem hom_qpi_basis (x : HomQpiPic k) : ∃! m : ℤ × ℤ,
    x = homQpiClass k (homQpiDiagonal k F) ^ m.1 * homQpiClass k (homQpiLine k F) ^ m.2 := by
  refine hom_qpi_transport (homQpiCompare k F) x (homQpiClass k (homQpiDiagonal k F))
    (homQpiClass k (homQpiLine k F)) ?_
  simp only [hom_qpi_compare, homQpiDiagonal, homQpiLine, hom_qpi_lift]
  exact hom_qpg_basis k F (homQpiCompare k F x)

end Data

section Actual
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- The coordinate ring identification for the actual affine chart. -/
def homQpiCoord (i : I₄) : HomQpiChart k i ≃+* homQpgChart k i :=
  (Scheme.ΓSpecIso (.of (homQpgChart k i))).commRingCatIsoToRingEquiv

def homQpiEq (i : I₄) : HomQpiChart k i := (homQpiCoord k i).symm (homQscEq k i)

theorem hom_qpi_ker {R T S : Type u} [CommRing R] [CommRing T] [CommRing S]
    (e : R ≃+* T) (f : T →+* S) (t : T) (h : RingHom.ker f = Ideal.span {t}) :
    RingHom.ker (f.comp e.toRingHom) = Ideal.span {e.symm t} := by
  ext x
  change e x ∈ RingHom.ker f ↔ _
  rw [h, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro hd
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm hd
  · intro hd
    simpa only [RingEquiv.apply_symm_apply] using map_dvd e hd

/-- Kernel for the diagonal pulled back to the chart, in its ring of sections. -/
theorem hom_qpi_diagonal_kernel (i : I₄) :
    RingHom.ker ((homQpsDiag k i).comp (homQpiCoord k i).toRingHom) =
      Ideal.span {homQpiEq k i} :=
  hom_qpi_ker (homQpiCoord k i) (homQpsDiag k i) _ (hom_qps_diag_kernel k i)

theorem hom_qpi_eval (i : I₄) (x : homQpgChart k i) :
    homQpiValue k F (homQpgChart k i) ((homQpiCoord k i).symm x) =
      homQpgIncl k F x :=
  congrArg (fun t : homQpgChart k i => homQpgIncl k F t)
    ((homQpiCoord k i).apply_symm_apply x)

theorem hom_qpi_eq_value (i : I₄) :
    homQpiValue k F (homQpgChart k i) (homQpiEq k i) = (homQpgLocalF k F i : F) :=
  (hom_qpi_eval k F i (homQscEq k i)).trans (hom_qpg_localF_val i).symm

end Actual

section Geometry
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- The coordinates of the diagonal section glue on the scheme overlaps. -/
theorem hom_qpi_diagonal (i j : I₄) :
    (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom
        (homQpiEq k i) =
      ((homQpiDiagonal k F).1 i j : HomQpiPair k i j) *
        (homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom
          (homQpiEq k j) := by
  apply hom_qpi_injective k F (homQpgOverlap k i j)
  rw [map_mul (homQpiValue k F (homQpgOverlap k i j)), hom_qpi_restrict, hom_qpi_restrict, hom_qpi_eq_value, hom_qpi_eq_value,
    homQpiDiagonal, hom_qpi_ratio]
  change _ = ((homQpgLocalF k F j)⁻¹ : Fˣ).val / ((homQpgLocalF k F i)⁻¹ : Fˣ).val * _
  rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_div_inv,
    div_mul_cancel₀ _ (homQpgLocalF k F j).ne_zero]

/-- The normalized frame of the first tautological line on the chart. -/
def homQpiRow (i : I₄) (m : Fin 2) : HomQpiChart k i :=
  (homQpiCoord k i).symm (if m = i.1 then 1 else homQscU k i)

theorem hom_qpi_row_one (i : I₄) : homQpiRow k i i.1 = 1 := by
  rw [homQpiRow, if_pos rfl, map_one]

theorem hom_qpi_row_value (i : I₄) (m : Fin 2) :
    homQpiValue k F (homQpgChart k i) (homQpiRow k i m) =
      ((homQpgLineData k F).1 i : F) * (homQpgX F k (.ofAdd (m.val, 0)) : F) := by
  rw [homQpiRow, hom_qpi_eval]
  change _ = (homQpgX F k (.ofAdd (-((i.1.val : ℤ)), 0)) : F) * _
  rw [← Units.val_mul, ← map_mul (homQpgX F k), ← ofAdd_add]
  split
  · rename_i h
    subst m
    have he : (-(i.1.val : ℤ), (0 : ℤ)) + ((i.1.val : ℤ), 0) = 0 := by
      exact Prod.ext (neg_add_cancel _) (add_zero _)
    rw [he, ofAdd_zero, map_one, Units.val_one, Subalgebra.coe_one, map_one]
  · rename_i h
    have he : (-(i.1.val : ℤ), (0 : ℤ)) + ((m.val : ℤ), 0) = (homQpgSign i.1, 0) := by
      refine Prod.ext ?_ (add_zero _)
      change -(i.1.val : ℤ) + (m.val : ℤ) = 1 - 2 * (i.1.val : ℤ)
      omega
    rw [he]
    rfl

/-- The j frame, restricted to the overlap, is gᵢⱼ times the i frame. -/
theorem hom_qpi_line (i j : I₄) (m : Fin 2) :
    (homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)).appTop.hom
        (homQpiRow k j m) =
      ((homQpiLine k F).1 i j : HomQpiPair k i j) *
        (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).appTop.hom
          (homQpiRow k i m) := by
  apply hom_qpi_injective k F (homQpgOverlap k i j)
  rw [map_mul (homQpiValue k F (homQpgOverlap k i j)), hom_qpi_restrict, hom_qpi_restrict, hom_qpi_row_value, hom_qpi_row_value,
    homQpiLine, hom_qpi_ratio, ← mul_assoc, div_mul_cancel₀ _ ((homQpgLineData k F).1 i).ne_zero]

end Geometry

end
end Manin
