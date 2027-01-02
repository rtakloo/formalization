import Manin.HomQuadricEffectiveCone
import Manin.HomQuadricSheafPullback
import Manin.HomQuadricGaloisPicard
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Testing split quadric classes on integral curves

Compute projection degrees using the maps on the actual generic stalks.
Keep the comparison with a degree theory for restricted invertible sheaves
separate from the projection calculation.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Multiplicative
attribute [local instance] MvPolynomial.gradedAlgebra homQatGroup hom_qon_line
universe u

section Projection
variable {C P : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral P]

/-- On an integral scheme, dimension one by chains of specializations. -/
def HomQniDimOne (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C] : Prop :=
  (∃ x : C, x ≠ genericPoint C) ∧ ∀ x y : C, x ⤳ y → x ≠ y → x = genericPoint C

/-- Generic stalk homomorphism of a dominant morphism. -/
def homQniMap (f : C ⟶ P) (h : f.base (genericPoint C) = genericPoint P) :
    P.functionField →+* C.functionField :=
  (eqToHom (congrArg P.presheaf.stalk h.symm) ≫ f.stalkMap (genericPoint C)).hom

def HomQniFinite (f : C ⟶ P) : Prop :=
  ∀ h : f.base (genericPoint C) = genericPoint P,
    letI := (homQniMap f h).toAlgebra
    Module.Finite P.functionField C.functionField

/-- Degree of the pushforward of the fundamental cycle to the target line.
The finite-extension proof is required, so an infinite-dimensional extension
can never be silently assigned degree zero by `finrank`. -/
def homQniDegree (f : C ⟶ P) (_ : HomQniFinite f) : ℕ := by
  classical
  exact if h : f.base (genericPoint C) = genericPoint P then
    letI := (homQniMap f h).toAlgebra
    Module.finrank P.functionField C.functionField
  else 0

theorem hom_qni_positive (f : C ⟶ P) (hf : HomQniFinite f) :
    0 < homQniDegree f hf ↔ f.base (genericPoint C) = genericPoint P := by
  classical
  unfold homQniDegree
  split
  next h =>
    letI := (homQniMap f h).toAlgebra
    letI := hf h
    exact iff_of_true Module.finrank_pos h
  next h => simp [h]

theorem hom_qni_map_id (h : (𝟙 C : C ⟶ C).base (genericPoint C) = genericPoint C) :
    homQniMap (𝟙 C) h = RingHom.id _ := by
  unfold homQniMap
  rw [Scheme.stalkMap_id]
  rfl

theorem hom_qni_finite_id (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C] :
    HomQniFinite (𝟙 C) := by
  intro h
  rw [hom_qni_map_id]
  exact Module.Finite.self _

theorem hom_qni_degree_id (hf : HomQniFinite (𝟙 C)) :
    homQniDegree (𝟙 C) hf = 1 := by
  classical
  rw [homQniDegree, dif_pos (show (𝟙 C : C ⟶ C).base (genericPoint C) = genericPoint C from rfl),
    hom_qni_map_id]
  exact Module.finrank_self _

end Projection

section FunctionFields
variable (k : Type u) [Field k]

/-- The function field of a curve is finitely generated and of transcendence degree one. -/
def HomQniOne (L : Type u) [Field L] [Algebra k L] : Prop :=
  Algebra.trdeg k L = 1 ∧ (⊤ : IntermediateField k L).FG

theorem hom_qni_rational (L : Type u) [Field L] [Algebra k L] [Algebra (Polynomial k) L]
    [IsScalarTower k (Polynomial k) L] [IsFractionRing (Polynomial k) L] : HomQniOne k L := by
  constructor
  · haveI : Algebra.IsAlgebraic (Polynomial k) L :=
      (IsFractionRing.comap_isAlgebraic_iff (A := Polynomial k) (C := L) (K := L)).mpr inferInstance
    rw [← trdeg_add_eq k (Polynomial k), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
  · let x := algebraMap (Polynomial k) L Polynomial.X
    refine IntermediateField.fg_def.mpr ⟨{x}, Set.finite_singleton _, eq_top_iff.mpr ?_⟩
    intro z _
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) z
    apply (IntermediateField.mem_adjoin_simple_iff k _).mpr
    exact ⟨p,q,by simp only [x, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]⟩

theorem hom_qni_algebraic (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (hK : HomQniOne k K) (hL : HomQniOne k L) :
    Algebra.IsAlgebraic K L := by
  have e := trdeg_add_eq k K (A := L)
  rw [hK.1,hL.1] at e
  rw [← trdeg_eq_zero_iff]
  by_contra hn
  have h := add_le_add_left (Cardinal.one_le_iff_ne_zero.mpr hn) 1
  rw [e, one_add_one_eq_two] at h
  exact not_le_of_gt Cardinal.one_lt_two h

theorem hom_qni_adjoin (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (t : Set L) (he : IntermediateField.adjoin k t = ⊤) :
    IntermediateField.adjoin K t = ⊤ := by
  have h : IntermediateField.adjoin k t ≤ (IntermediateField.adjoin K t).restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin K t)
  rw [he] at h
  exact eq_top_iff.mpr fun _ _ => h trivial

theorem hom_qni_top (K L : Type u) [Field K] [Field L] [Algebra K L]
    (h : Module.Finite K (⊤ : IntermediateField K L)) : Module.Finite K L :=
  letI := h
  Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv

theorem hom_qni_fin_adj (K L : Type u) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (t : Set L) (ht : t.Finite) (e : IntermediateField.adjoin K t = ⊤) :
    Module.Finite K L := by
  apply hom_qni_top
  rw [← e]
  letI := ht.fintype
  exact IntermediateField.finiteDimensional_adjoin (K := K) (S := t)
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)

/-- The tower may be inseparable. We use total extension degree. -/
theorem hom_qni_tower (K L : Type u) [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (hK : HomQniOne k K) (hL : HomQniOne k L) :
    Module.Finite K L := by
  haveI := hom_qni_algebraic k K L hK hL
  obtain ⟨t,ht,he⟩ := IntermediateField.fg_def.mp hL.2
  exact hom_qni_fin_adj K L t ht (hom_qni_adjoin k K L t he)

variable {k} {C P : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral P]

/-- Ground-field map induced by the given structure morphism. -/
def homQniBase (s : C ⟶ Spec (.of k)) : k →+* C.functionField :=
  (StructureSheaf.toStalk k (s.base (genericPoint C)) ≫ s.stalkMap (genericPoint C)).hom

theorem hom_qni_base_comp (f : C ⟶ P) (s : P ⟶ Spec (.of k))
    (h : f.base (genericPoint C) = genericPoint P) :
    homQniBase (f ≫ s) = (homQniMap f h).comp (homQniBase s) := by
  have e (x : C) (y : P) (hy : f.base x = y) :
      StructureSheaf.toStalk k ((f ≫ s).base x) ≫ (f ≫ s).stalkMap x =
      (StructureSheaf.toStalk k (s.base y) ≫ s.stalkMap y) ≫
      eqToHom (congrArg P.presheaf.stalk hy.symm) ≫ f.stalkMap x := by
    subst y
    rw [Scheme.stalkMap_comp, eqToHom_refl, Category.id_comp, Category.assoc]
    rfl
  exact congrArg CommRingCat.Hom.hom (e _ _ h)

/-- Function field hypothesis with the actual k-structure of C. -/
def HomQniFunctionCurve (s : C ⟶ Spec (.of k)) : Prop :=
  letI := (homQniBase s).toAlgebra
  HomQniOne k C.functionField

theorem hom_qni_finite (f : C ⟶ P) (s : P ⟶ Spec (.of k))
    (hP : HomQniFunctionCurve s) (hC : HomQniFunctionCurve (f ≫ s)) :
    HomQniFinite f := by
  intro h
  letI := (homQniBase s).toAlgebra
  letI := (homQniBase (f ≫ s)).toAlgebra
  letI := (homQniMap f h).toAlgebra
  letI : IsScalarTower k P.functionField C.functionField :=
    IsScalarTower.of_algebraMap_eq' (hom_qni_base_comp f s h)
  exact hom_qni_tower k _ _ hP hC

variable (k)

theorem hom_qni_chart_field :
    HomQniFunctionCurve (homQpcStruct k) := by
  let A := Spec (.of (Polynomial k))
  letI : Algebra (Polynomial k) A.functionField :=
    (StructureSheaf.toStalk (Polynomial k) (genericPoint A)).hom.toAlgebra
  letI : IsFractionRing (Polynomial k) A.functionField :=
    functionField_isFractionRing_of_affine (.of (Polynomial k))
  let p := homQpcStruct k
  let j := homQpcChart k 0
  let h := genericPoint_eq_of_isOpenImmersion j
  letI := (homQniBase p).toAlgebra
  let K := (homQpcZ k).functionField
  let e : K ≃+* A.functionField :=
    (eqToIso (congrArg (homQpcZ k).presheaf.stalk h.symm) ≪≫
      asIso (j.stalkMap (genericPoint A))).commRingCatIsoToRingEquiv
  letI : Algebra (Polynomial k) K := (e.symm.toRingHom.comp
    (algebraMap (Polynomial k) A.functionField)).toAlgebra
  haveI : IsFractionRing (Polynomial k) K :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (Polynomial k))
      (show A.functionField ≃ₐ[Polynomial k] K from { e.symm with commutes' := fun _ => rfl })
  haveI : IsScalarTower k (Polynomial k) K := by
    apply IsScalarTower.of_algebraMap_eq'
    change homQniBase p = (e.symm.toRingHom.comp _).comp (algebraMap k (Polynomial k))
    have eq : (homQniMap j h).comp (homQniBase p) =
        (algebraMap (Polynomial k) A.functionField).comp (algebraMap k (Polynomial k)) := by
      rw [← hom_qni_base_comp, show j ≫ p = _ from hom_qpc_chart_base k 0]
      exact congrArg CommRingCat.Hom.hom (stalkMap_toStalk
        (CommRingCat.ofHom (algebraMap k (Polynomial k))) (genericPoint A))
    ext a
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm (DFunLike.congr_fun eq a))
  exact hom_qni_rational k K

end FunctionFields

section Lines
variable (k : Type u) [Field k]

abbrev homQniFst : homQpsX k ⟶ homQpcZ k := pullback.fst _ _
abbrev homQniSnd : homQpsX k ⟶ homQpcZ k := pullback.snd _ _

/-- The origin in the standard affine chart. -/
def homQniOrigin : Spec (.of k) ⟶ homQpcZ k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) ≫ homQpcChart k 0

theorem hom_qni_section : homQniOrigin k ≫ homQpcStruct k = 𝟙 _ := by
  rw [homQniOrigin, Category.assoc, hom_qpc_chart_base, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact Polynomial.eval_C

def homQniConst := homQpcStruct k ≫ homQniOrigin k

theorem hom_qni_nondominant :
    (homQniConst k).base (genericPoint (homQpcZ k)) ≠ genericPoint (homQpcZ k) := by
  intro h
  rw [homQniConst, homQniOrigin, Scheme.comp_base_apply, Scheme.comp_base_apply,
    ← genericPoint_eq_of_isOpenImmersion (homQpcChart k 0), genericPoint_eq_bot_of_affine] at h
  have e := (homQpcChart k 0).isOpenEmbedding.injective h
  let z := (homQpcStruct k).base ((homQpcChart k 0).base (⊥ : PrimeSpectrum (Polynomial k)))
  have hx : (Polynomial.X : Polynomial k) ∈
      (PrimeSpectrum.comap (Polynomial.evalRingHom 0) z).asIdeal := by
    change Polynomial.evalRingHom (0 : k) Polynomial.X ∈ z.asIdeal
    simp
  change PrimeSpectrum.comap (Polynomial.evalRingHom 0) z = ⊥ at e
  rw [e] at hx
  exact Polynomial.X_ne_zero hx

theorem hom_qni_finite_const : HomQniFinite (homQniConst k) :=
  fun h => (hom_qni_nondominant k h).elim

theorem hom_qni_degree_const (hf : HomQniFinite (homQniConst k)) :
    homQniDegree (homQniConst k) hf = 0 :=
  Nat.eq_zero_of_not_pos (mt (hom_qni_positive _ hf).mp (hom_qni_nondominant k))

theorem hom_qni_line : HomQniDimOne (homQpcZ k) := by
  refine ⟨⟨_,hom_qni_nondominant k⟩,?_⟩
  intro x y h ne
  obtain ⟨i,t,rfl⟩ := hom_qps_cover_one k y
  let j := homQpcChart k i
  obtain ⟨s,rfl⟩ := h.mem_open j.isOpenEmbedding.isOpen_range (Set.mem_range_self t)
  rw [← genericPoint_eq_of_isOpenImmersion j, genericPoint_eq_bot_of_affine]
  apply congrArg (fun p => j.base p)
  apply PrimeSpectrum.ext
  by_contra hn
  have hs := s.isPrime.isMaximal hn
  have ht : s ⤳ t := j.isOpenEmbedding.isInducing.specializes_iff.mp h
  have he : t = s := ht.mem_closed ((PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr hs)
    (Set.mem_singleton s)
  exact ne (congrArg (fun p => j.base p) he.symm)

theorem hom_qni_const_over : homQniConst k ≫ homQpcStruct k = homQpcStruct k := by
  rw [homQniConst, Category.assoc, hom_qni_section, Category.comp_id]

/-- The horizontal ruling, with the second coordinate fixed. -/
def homQniH : homQpcZ k ⟶ homQpsX k :=
  pullback.lift (𝟙 _) (homQniConst k) (by rw [Category.id_comp, hom_qni_const_over])

/-- The vertical ruling, with the first coordinate fixed. -/
def homQniV : homQpcZ k ⟶ homQpsX k :=
  pullback.lift (homQniConst k) (𝟙 _) (by rw [Category.id_comp, hom_qni_const_over])

theorem hom_qni_horizontal : IsClosedImmersion (homQniH k) := by
  letI : AlgebraicGeometry.IsSeparated (homQpcStruct k) := ⟨hom_qdi_closed k⟩
  haveI : IsClosedImmersion (homQniH k ≫ homQniFst k) := by
    rw [homQniH, homQniFst, pullback.lift_fst]
    infer_instance
  haveI : AlgebraicGeometry.IsSeparated (homQniFst k) :=
    MorphismProperty.pullback_fst (P := @AlgebraicGeometry.IsSeparated) _ _ inferInstance
  exact IsClosedImmersion.of_comp _ (homQniFst k)

theorem hom_qni_vertical : IsClosedImmersion (homQniV k) := by
  letI : AlgebraicGeometry.IsSeparated (homQpcStruct k) := ⟨hom_qdi_closed k⟩
  haveI : IsClosedImmersion (homQniV k ≫ homQniSnd k) := by
    rw [homQniV, homQniSnd, pullback.lift_snd]
    infer_instance
  haveI : AlgebraicGeometry.IsSeparated (homQniSnd k) :=
    MorphismProperty.pullback_snd (P := @AlgebraicGeometry.IsSeparated) _ _ inferInstance
  exact IsClosedImmersion.of_comp _ (homQniSnd k)

end Lines

section Curves
variable (k : Type u) [Field k]

/-- Closed integral curves in the quadric. We record the topological
dimension and the function field condition explicitly, since we do not
invoke a scheme dimension formula. -/
structure HomQniCurve where
  source : Scheme.{u}
  integral : AlgebraicGeometry.IsIntegral source
  incl : source ⟶ homQpsX k
  closed : IsClosedImmersion incl
  dim : HomQniDimOne source
  field : HomQniFunctionCurve (incl ≫ homQpsStructure k)

attribute [local instance] HomQniCurve.integral

def homQniHorizontal : HomQniCurve k where
  source := homQpcZ k
  integral := hom_qon_line k
  incl := homQniH k
  closed := hom_qni_horizontal k
  dim := hom_qni_line k
  field := by
    rw [homQpsStructure, ← Category.assoc, homQniH, pullback.lift_fst, Category.id_comp]
    exact hom_qni_chart_field k

def homQniVertical : HomQniCurve k where
  source := homQpcZ k
  integral := hom_qon_line k
  incl := homQniV k
  closed := hom_qni_vertical k
  dim := hom_qni_line k
  field := by
    rw [homQpsStructure, ← Category.assoc, homQniV, pullback.lift_fst, hom_qni_const_over]
    exact hom_qni_chart_field k

def homQniDiagonal : HomQniCurve k where
  source := homQpcZ k
  integral := hom_qon_line k
  incl := homQdiDelta k
  closed := hom_qdi_closed k
  dim := hom_qni_line k
  field := by
    rw [homQpsStructure, ← Category.assoc, homQdiDelta, pullback.diagonal_fst, Category.id_comp]
    exact hom_qni_chart_field k

variable {k} (C : HomQniCurve k)

theorem hom_qni_finite_fst : HomQniFinite (C.incl ≫ homQniFst k) := by
  apply hom_qni_finite _ _ (hom_qni_chart_field k)
  rw [Category.assoc]
  exact C.field

theorem hom_qni_finite_snd : HomQniFinite (C.incl ≫ homQniSnd k) := by
  apply hom_qni_finite _ _ (hom_qni_chart_field k)
  rw [Category.assoc, homQniSnd, ← pullback.condition]
  exact C.field

def homQniDegrees : ℕ × ℕ :=
  (homQniDegree _ (hom_qni_finite_fst C), homQniDegree _ (hom_qni_finite_snd C))

theorem hom_qni_eq {P Q : Scheme.{u}} [AlgebraicGeometry.IsIntegral P]
    [AlgebraicGeometry.IsIntegral Q] {f g : P ⟶ Q} (e : f = g) (hf : HomQniFinite f)
    (hg : HomQniFinite g) : homQniDegree f hf = homQniDegree g hg := by
  subst g
  rfl

variable (k)

theorem hom_qni_degrees_h : homQniDegrees (homQniHorizontal k) = (1,0) := by
  apply Prod.ext
  · exact (hom_qni_eq (pullback.lift_fst _ _ _)
      (hom_qni_finite_fst (homQniHorizontal k)) (hom_qni_finite_id _)).trans
      (hom_qni_degree_id _)
  · exact (hom_qni_eq (pullback.lift_snd _ _ _)
      (hom_qni_finite_snd (homQniHorizontal k)) (hom_qni_finite_const k)).trans
      (hom_qni_degree_const k _)

theorem hom_qni_degrees_v : homQniDegrees (homQniVertical k) = (0,1) := by
  apply Prod.ext
  · exact (hom_qni_eq (pullback.lift_fst _ _ _)
      (hom_qni_finite_fst (homQniVertical k)) (hom_qni_finite_const k)).trans
      (hom_qni_degree_const k _)
  · exact (hom_qni_eq (pullback.lift_snd _ _ _)
      (hom_qni_finite_snd (homQniVertical k)) (hom_qni_finite_id _)).trans
      (hom_qni_degree_id _)

theorem hom_qni_degrees_d : homQniDegrees (homQniDiagonal k) = (1,1) := by
  apply Prod.ext
  · exact (hom_qni_eq (pullback.diagonal_fst (homQpcStruct k))
      (hom_qni_finite_fst (homQniDiagonal k)) (hom_qni_finite_id _)).trans
      (hom_qni_degree_id _)
  · exact (hom_qni_eq (pullback.diagonal_snd (homQpcStruct k))
      (hom_qni_finite_snd (homQniDiagonal k)) (hom_qni_finite_id _)).trans
      (hom_qni_degree_id _)

end Curves

section Intersections
variable {k : Type u} [Field k]

/-- Intersection by pushing the curve to each projective line, in the
integral ruling basis of the intrinsic Picard group. -/
def homQniIntersection (x : HomQgpIntrinsic k) (C : HomQniCurve k) : ℤ :=
  (homQatDegree k x).toAdd.1 * (homQniDegrees C).1 +
  (homQatDegree k x).toAdd.2 * (homQniDegrees C).2

theorem hom_qni_mul (x y : HomQgpIntrinsic k) (C : HomQniCurve k) :
    homQniIntersection (x * y) C = homQniIntersection x C + homQniIntersection y C := by
  simp only [homQniIntersection, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

theorem hom_qni_row (x : HomQgpIntrinsic k) :
    homQniIntersection x (homQniHorizontal k) = (homQatDegree k x).toAdd.1 ∧
    homQniIntersection x (homQniVertical k) = (homQatDegree k x).toAdd.2 ∧
    homQniIntersection x (homQniDiagonal k) =
      (homQatDegree k x).toAdd.1 + (homQatDegree k x).toAdd.2 := by
  simp [homQniIntersection,hom_qni_degrees_h,hom_qni_degrees_v,hom_qni_degrees_d]

/-- Columns are the horizontal ruling, vertical ruling, diagonal, in that
order. The first row is the class (1,0), i.e. a fiber of the first projection. -/
theorem hom_qni_table (k : Type u) [Field k] :
    let row := fun x : HomQgpIntrinsic k =>
      (homQniIntersection x (homQniHorizontal k),homQniIntersection x (homQniVertical k),
        homQniIntersection x (homQniDiagonal k))
    row (homQecClass k (1,0)) = (1,0,1) ∧
    row (homQecClass k (0,1)) = (0,1,1) ∧
    row (homQodDiagonal k) = (1,1,2) := by
  norm_num [homQniIntersection,hom_qni_degrees_h,hom_qni_degrees_v,hom_qni_degrees_d,
    hom_qec_degree,hom_qod_degree]

def homQniReal (p : ℝ × ℝ) (C : HomQniCurve k) : ℝ :=
  p.1 * (homQniDegrees C).1 + p.2 * (homQniDegrees C).2

theorem hom_qni_real (x : HomQgpIntrinsic k) (C : HomQniCurve k) :
    homQniReal (homQecReal k x) C = (homQniIntersection x C : ℝ) := by
  simp [homQniReal, homQecReal, homQniIntersection]

def homQniNef (k : Type u) [Field k] : Set (ℝ × ℝ) :=
  {p | ∀ C : HomQniCurve k, 0 ≤ homQniReal p C}

theorem hom_qni_quadrant (k : Type u) [Field k] : homQniNef k = homQecQuadrant := by
  ext p
  constructor
  · intro h
    exact ⟨by simpa [homQniReal,hom_qni_degrees_h] using h (homQniHorizontal k),
      by simpa [homQniReal,hom_qni_degrees_v] using h (homQniVertical k)⟩
  · intro hp C
    exact add_nonneg (mul_nonneg hp.1 (Nat.cast_nonneg _)) (mul_nonneg hp.2 (Nat.cast_nonneg _))

theorem hom_qni_nef (k : Type u) [Field k] : homQniNef k = homQecNef k := by
  rw [hom_qni_quadrant,hom_qec_nef]

theorem hom_qni_criterion (x : HomQgpIntrinsic k) :
    (∀ C : HomQniCurve k, 0 ≤ homQniIntersection x C) ↔ homQecReal k x ∈ homQecNef k := by
  rw [← hom_qni_nef]
  simp [homQniNef,hom_qni_real]

/-- Test the coefficient extension of a class over any extension field.
This includes all integral curves over an algebraic closure with the
recorded function-field condition. -/
theorem hom_qni_extension {K : Type u} [Field K] (σ : k →+* K) (x : HomQgpIntrinsic k) :
    (∀ C : HomQniCurve K, 0 ≤ homQniIntersection (homQgvBaseX σ x) C) ↔
      homQecReal k x ∈ homQecNef k := by
  rw [hom_qni_criterion, hom_qec_nef, hom_qec_nef, homQecReal, hom_qgv_degree_x]
  rfl

end Intersections

section Pullbacks
local notation "I₄" => Fin 2 × Fin 2

variable {Y : Scheme.{u}} {U : I₄ → Y.Opens}

/-- Change from j-to-i to i-to-j coordinate conventions. -/
def homQniLaw (g : HomQgpCycle U) : HomQgcLaw U where
  t W i j a b := g.g j i W b a
  res h i j a b := g.res j i _ _ b a h
  self W i a := g.self i W a
  tri W i j l a b c := g.mul l j i W c b a

def homQniFrame (g : HomQgpCycle U) : HomQidFrame U (homQgpSheaf g) :=
  ⟨(homQgpLocal g).coord, (homQgpLocal g).natural⟩

theorem hom_qni_matches (g : HomQgpCycle U) : HomQidMatches (homQniLaw g) (homQniFrame g) :=
  fun i j _ a b => hom_qgp_transition g j i b a

def homQniLocal (T : HomQgcLaw U) : HomQgpFrame U (homQgcSheaf T) where
  coord _ _ a := homQgcLocal T a
  natural _ _ _ a h s := (hom_qgc_local_res T a h s).symm

variable {k : Type u} [Field k] (i : Y ⟶ homQpsX k)

def homQniPullLaw (n : ℤ × ℤ) :=
  homQgaPullLaw i (homQniLaw (homQgpCycle k (homQecGlue k n)))

abbrev homQniLine (n : ℤ × ℤ) := homQgcSheaf (homQniPullLaw i n)

/-- The restricted twist is the line glued by pulling back the actual transitions. -/
def homQniPullIso (n : ℤ × ℤ) :
    (homQspPull i).obj (homQecTwist k n) ≅ homQniLine i n :=
  homQspIso i (homQniFrame _) (hom_qni_matches _) (hom_qgp_cover k)

theorem hom_qni_rank (n : ℤ × ℤ) : HomQgpRankOne (homQniLine i n) :=
  hom_qgp_rank (hom_qsp_cover i (hom_qgp_cover k)) (homQniLocal (homQniPullLaw i n))

theorem hom_qni_pull_rank {M : (homQpsX k).Modules} (hm : HomQgpRankOne M) :
    HomQgpRankOne ((homQspPull i).obj M) := by
  let n := (homQatDegree k (homQatClass k hm)).toAdd
  have he : homQatClass k hm = homQecClass k n :=
    (homQatDegree k).injective (hom_qec_degree k n).symm
  obtain ⟨e⟩ : Nonempty (M ≅ homQecTwist k n) := Quotient.exact he
  exact hom_qat_rank_iso (hom_qsp_cover i (hom_qgp_cover k)) (homQniLocal (homQniPullLaw i n))
    (((homQspPull i).mapIso e ≪≫ homQniPullIso i n).symm)

variable (a b : ℤ × ℤ)

theorem hom_qni_glue (k : Type u) [Field k] :
    homQecGlue k (a + b) = homQecGlue k a * homQecGlue k b := by
  rw [homQecGlue, ofAdd_add, map_mul, map_mul]
  rfl

theorem hom_qni_law_mul (W : Y.Opens) (j l : I₄)
    (hj : W ≤ i ⁻¹ᵁ homQgpOpen k j) (hl : W ≤ i ⁻¹ᵁ homQgpOpen k l) :
    (homQniPullLaw i (a + b)).t W j l hj hl =
    (homQniPullLaw i a).t W j l hj hl * (homQniPullLaw i b).t W j l hj hl := by
  simp only [homQniPullLaw,homQgaPullLaw,homQniLaw,hom_qni_glue,hom_qgp_cycle_mul,map_mul]

def homQniTimes (W : Y.Opens) (s : HomQgcSec (homQniPullLaw i a) W)
    (t : HomQgcSec (homQniPullLaw i b) W) : HomQgcSec (homQniPullLaw i (a+b)) W :=
  ⟨fun j => s.val j * t.val j, by
    intro V e j l hj hl
    rw [map_mul, map_mul, s.property V e j l hj hl, t.property V e j l hj hl,
      hom_qni_law_mul, mul_mul_mul_comm]⟩

def homQniProduct : HomQatPair (homQniLine i a) (homQniLine i b) (homQniLine i (a+b)) where
  app W :=
    { toFun := fun s =>
        { toFun := homQniTimes i a b W s
          map_add' := fun t u => Subtype.ext (funext fun j => mul_add (s.val j) (t.val j) (u.val j))
          map_smul' := fun r t => Subtype.ext (funext fun j =>
            mul_left_comm (s.val j) (homQgcRes inf_le_left r) (t.val j)) }
      map_add' := fun s t => LinearMap.ext fun u => Subtype.ext (funext fun j =>
        add_mul (s.val j) (t.val j) (u.val j))
      map_smul' := fun r s => LinearMap.ext fun t => Subtype.ext (funext fun j =>
        mul_assoc (homQgcRes inf_le_left r) (s.val j) (t.val j)) }
  res _ _ h s t := Subtype.ext (funext fun j =>
    map_mul (homQgcRes (inf_le_inf_right (i ⁻¹ᵁ homQgpOpen k j) h)) (s.val j) (t.val j))

/-- Universal tensor property on the test scheme, including negative twists. -/
theorem hom_qni_tensor : HomQatTensor (homQniProduct i a b) := by
  apply hom_qat_rank_one _ (hom_qsp_cover i (hom_qgp_cover k)) (homQniLocal (homQniPullLaw i a))
    (homQniLocal (homQniPullLaw i b)) (homQniLocal (homQniPullLaw i (a+b)))
  intro j W hj s t
  exact map_mul (homQgcRes (le_inf le_rfl hj)) (s.val j) (t.val j)

end Pullbacks

section Restriction
variable {k : Type u} [Field k] (C : HomQniCurve k)

/-- A numerical function on actual pullbacks. Only its values on restrictions
of invertible sheaves will matter. -/
def homQniPullValue (d : C.source.Modules → ℤ) (n : ℤ × ℤ) : ℤ :=
  d ((homQspPull C.incl).obj (homQecTwist k n))

/-- Sufficient comparison hypotheses. The last two are the degree formula
for pullbacks of the hyperplane bundle along the two projections. -/
structure HomQniComparison (d : C.source.Modules → ℤ) : Prop where
  iso : ∀ {M N : C.source.Modules}, (M ≅ N) → d M = d N
  tensor : ∀ {M N P : C.source.Modules}, HomQgpRankOne M → HomQgpRankOne N → HomQgpRankOne P →
    ∀ p : HomQatPair M N P, HomQatTensor p → d P = d M + d N
  fst : homQniPullValue C d (1,0) = (homQniDegrees C).1
  snd : homQniPullValue C d (0,1) = (homQniDegrees C).2

theorem hom_qni_add (d : C.source.Modules → ℤ) (h : HomQniComparison C d) (a b : ℤ × ℤ) :
    homQniPullValue C d (a+b) = homQniPullValue C d a + homQniPullValue C d b := by
  unfold homQniPullValue
  rw [h.iso (homQniPullIso C.incl (a+b)),h.iso (homQniPullIso C.incl a),
    h.iso (homQniPullIso C.incl b)]
  exact h.tensor (hom_qni_rank _ _) (hom_qni_rank _ _) (hom_qni_rank _ _)
    (homQniProduct C.incl a b) (hom_qni_tensor C.incl a b)

theorem hom_qni_twists (d : C.source.Modules → ℤ) (h : HomQniComparison C d)
    (n : ℤ × ℤ) : homQniPullValue C d n = homQniIntersection (homQecClass k n) C := by
  let D : (ℤ × ℤ) →+ ℤ := {
    toFun := homQniPullValue C d
    map_add' := hom_qni_add C d h
    map_zero' := by
      have a := hom_qni_add C d h 0 0
      rw [zero_add] at a
      omega }
  have e : n = n.1 • ((1,0) : ℤ × ℤ) + n.2 • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  change D n = _
  conv => lhs; rw [e, map_add, map_zsmul, map_zsmul]
  simp [D, homQniIntersection, hom_qec_degree, h.fst, h.snd,zsmul_eq_mul]

/-- Conditional comparison for every actual invertible sheaf, by transport
of an isomorphism through the sheaf pullback functor. -/
theorem hom_qni_restriction (d : C.source.Modules → ℤ) (h : HomQniComparison C d)
    {M : (homQpsX k).Modules} (hm : HomQgpRankOne M) :
    d ((homQspPull C.incl).obj M) = homQniIntersection (homQatClass k hm) C := by
  let n := (homQatDegree k (homQatClass k hm)).toAdd
  have he : homQatClass k hm = homQecClass k n :=
    (homQatDegree k).injective (hom_qec_degree k n).symm
  obtain ⟨e⟩ : Nonempty (M ≅ homQecTwist k n) := Quotient.exact he
  rw [he, ← hom_qni_twists C d h]
  exact h.iso ((homQspPull C.incl).mapIso e)

variable (k) in
theorem hom_qni_restricted_criterion (d : ∀ C : HomQniCurve k, C.source.Modules → ℤ)
    (h : ∀ C, HomQniComparison C (d C)) {M : (homQpsX k).Modules} (hm : HomQgpRankOne M) :
    (∀ C : HomQniCurve k, 0 ≤ d C ((homQspPull C.incl).obj M)) ↔
      homQecReal k (homQatClass k hm) ∈ homQecNef k := by
  simp_rw [fun C => hom_qni_restriction C (d C) (h C) hm]
  exact hom_qni_criterion _

end Restriction

end
end Manin
