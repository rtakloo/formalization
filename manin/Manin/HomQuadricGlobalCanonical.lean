import Manin.HomQuadricCanonicalSheaf

/-!
# Descent on the actual product of two projective lines

The objects below are sheaves of modules over the structure sheaf of
`homQpsX k`. The construction uses regular two-forms and powers of the
diagonal ideal on the four affine charts. Coordinates live on all open
subsets. The duality theorem identifies the reciprocal transition law
with compatible families of linear functionals on all subopens.
-/
namespace Manin
open AlgebraicGeometry CategoryTheory Opposite
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section
variable {X : Scheme.{u}} {O : I₄ → X.Opens}

/-! ## Descent on the ringed space -/

abbrev homQgcRes {V U : X.Opens} (h : V ≤ U) : Γ(X,U) →+* Γ(X,V) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem hom_qgc_comp {V U W : X.Opens} (h : V ≤ U) (g : U ≤ W) (s : Γ(X,W)) :
    homQgcRes h (homQgcRes g s) = homQgcRes (h.trans g) s := by
  change X.presheaf.map (homOfLE h).op (X.presheaf.map (homOfLE g).op s) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem hom_qgc_id {V : X.Opens} (s : Γ(X,V)) : homQgcRes le_rfl s = s := by
  change X.presheaf.map (𝟙 (op V)) s = _
  rw [X.presheaf.map_id]
  rfl

/-- Transition of coordinates from chart i to chart j, on any common open. -/
structure HomQgcLaw (O : I₄ → X.Opens) where
  t (V : X.Opens) (i j : I₄) : V ≤ O i → V ≤ O j → Γ(X,V)
  res {V W : X.Opens} (h : W ≤ V) (i j : I₄) (a : V ≤ O i) (b : V ≤ O j) :
    homQgcRes h (t V i j a b) = t W i j (h.trans a) (h.trans b)
  self (V : X.Opens) (i : I₄) (a : V ≤ O i) : t V i i a a = 1
  tri (V : X.Opens) (i j l : I₄) (a : V ≤ O i) (b : V ≤ O j) (c : V ≤ O l) :
    t V j l b c * t V i j a b = t V i l a c

variable (T : HomQgcLaw O)

def homQgcMatch (U : X.Opens) : AddSubgroup (∀ i, Γ(X,U ⊓ O i)) where
  carrier := {s | ∀ (V : X.Opens) (e : V ≤ U) (i j : I₄) (a : V ≤ O i) (b : V ≤ O j),
    homQgcRes (le_inf e b) (s j) = T.t V i j a b * homQgcRes (le_inf e a) (s i)}
  zero_mem' := by intro V e i j a b; simp
  add_mem' := by
    intro s r hs hr V e i j a b
    simp only [Pi.add_apply, map_add, hs V e i j a b, hr V e i j a b, mul_add]
  neg_mem' := by
    intro s hs V e i j a b
    simp only [Pi.neg_apply, map_neg, hs V e i j a b, mul_neg]

abbrev HomQgcSec (U : X.Opens) := ↥(homQgcMatch T U)

instance homQgcSmul (U : X.Opens) : SMul Γ(X,U) (HomQgcSec T U) where
  smul x s := ⟨fun i => homQgcRes inf_le_left x * s.val i, by
    intro V e i j a b
    rw [map_mul, map_mul, hom_qgc_comp, hom_qgc_comp, s.property V e i j a b]
    exact mul_left_comm _ _ _⟩

theorem hom_qgc_smul {U : X.Opens} (r : Γ(X,U)) (s : HomQgcSec T U) (i : I₄) :
    (r • s).val i = homQgcRes inf_le_left r * s.val i := rfl

instance homQgcModule (U : X.Opens) : Module Γ(X,U) (HomQgcSec T U) where
  one_smul s := Subtype.ext (funext fun i => by rw [hom_qgc_smul, map_one, one_mul])
  mul_smul a b s := Subtype.ext (funext fun i => by
    rw [hom_qgc_smul, hom_qgc_smul, hom_qgc_smul, map_mul, mul_assoc])
  smul_zero a := Subtype.ext (funext fun i => by rw [hom_qgc_smul]; exact mul_zero _)
  smul_add a s r := Subtype.ext (funext fun i => by rw [hom_qgc_smul]; exact mul_add _ _ _)
  add_smul a b s := Subtype.ext (funext fun i => by rw [hom_qgc_smul, map_add]; exact add_mul _ _ _)
  zero_smul s := Subtype.ext (funext fun i => by rw [hom_qgc_smul, map_zero]; exact zero_mul _)

def homQgcRestrict {U V : X.Opens} (h : V ≤ U) (s : HomQgcSec T U) : HomQgcSec T V :=
  ⟨fun i => homQgcRes (inf_le_inf h le_rfl) (s.val i), by
    intro W e i j a b
    rw [hom_qgc_comp, hom_qgc_comp]
    exact s.property W (e.trans h) i j a b⟩

def homQgcPre : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X,U.unop) (HomQgcSec T U.unop)
  map {U V} f := ConcreteCategory.ofHom (C := ModuleCat (Γ(X,U.unop))) {
    toFun := homQgcRestrict T f.unop.le
    map_add' := fun s r => Subtype.ext (funext fun i => map_add _ _ _)
    map_smul' := fun a s => Subtype.ext (funext fun i => by
      change homQgcRes (inf_le_inf f.unop.le le_rfl) (homQgcRes inf_le_left a * s.val i) =
        homQgcRes inf_le_left (homQgcRes f.unop.le a) * homQgcRes (inf_le_inf f.unop.le le_rfl) (s.val i)
      rw [map_mul, hom_qgc_comp, hom_qgc_comp]) }
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (funext fun i => hom_qgc_id _)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (funext fun i => (hom_qgc_comp _ _ _).symm)

theorem hom_qgc_glue {J : Type u} (U : J → X.Opens) (s : ∀ a, HomQgcSec T (U a))
    (hs : ∀ a b, homQgcRestrict T (inf_le_left (a := U a) (b := U b)) (s a) =
      homQgcRestrict T inf_le_right (s b)) :
    ∃! r : HomQgcSec T (iSup U), ∀ a, homQgcRestrict T (le_iSup U a) r = s a := by
  have loc (i : I₄) : ∃! r : Γ(X, iSup U ⊓ O i), ∀ a,
      homQgcRes (inf_le_inf (le_iSup U a) le_rfl) r = (s a).val i := by
    refine X.sheaf.existsUnique_gluing' (fun a => U a ⊓ O i) _
      (fun a => homOfLE (inf_le_inf (le_iSup U a) le_rfl))
      (iSup_inf_eq U (O i)).le (fun a => (s a).val i) ?_
    intro a b
    let W := U a ⊓ O i ⊓ (U b ⊓ O i)
    have h : W ≤ U a ⊓ U b ⊓ O i :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    have e := congrArg (fun y => homQgcRes h (y.val i)) (hs a b)
    change homQgcRes h (homQgcRes (inf_le_inf inf_le_left le_rfl) ((s a).val i)) =
      homQgcRes h (homQgcRes (inf_le_inf inf_le_right le_rfl) ((s b).val i)) at e
    rw [hom_qgc_comp, hom_qgc_comp] at e
    exact e
  choose r hr hu using loc
  have rel (V : X.Opens) (e : V ≤ iSup U) (i j : I₄) (a : V ≤ O i) (b : V ≤ O j) :
      homQgcRes (le_inf e b) (r j) = T.t V i j a b * homQgcRes (le_inf e a) (r i) := by
    apply X.sheaf.eq_of_locally_eq' (fun x => V ⊓ U x) V (fun _ => homOfLE inf_le_left)
      ((le_inf le_rfl e).trans (inf_iSup_eq V U).le)
    intro x
    have localize (l : I₄) (hl : V ≤ O l) :
        homQgcRes (inf_le_left (a := V) (b := U x)) (homQgcRes (le_inf e hl) (r l)) =
        homQgcRes (le_inf inf_le_right (inf_le_left.trans hl)) ((s x).val l) := by
      rw [← hr l x, hom_qgc_comp, hom_qgc_comp]
    change homQgcRes (inf_le_left (a := V) (b := U x)) _ = homQgcRes inf_le_left _
    rw [map_mul, T.res, localize j b, localize i a]
    exact (s x).property _ inf_le_right i j _ _
  refine ⟨⟨r, rel⟩, fun a => Subtype.ext (funext fun i => hr i a), ?_⟩
  intro t ht
  exact Subtype.ext (funext fun i => hu i (t.val i) fun a =>
    congrArg (fun y => y.val i) (ht a))

def homQgcSheaf : X.Modules where
  val := homQgcPre T
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (homQgcPre T).presheaf).mpr
    intro J U s hs
    exact hom_qgc_glue T U s hs

/-- On every subopen of a chart, a matching family is determined by its
single coordinate. The inverse multiplies by the transition functions. -/
def homQgcLocal {i : I₄} {U : X.Opens} (a : U ≤ O i) :
    HomQgcSec T U ≃ₗ[Γ(X,U)] Γ(X,U) where
  toFun s := homQgcRes (le_inf le_rfl a) (s.val i)
  map_add' _ _ := map_add _ _ _
  map_smul' x s := by
    change homQgcRes (le_inf le_rfl a) ((x • s).val i) = x * _
    rw [hom_qgc_smul, map_mul, hom_qgc_comp, hom_qgc_id]
  invFun x := ⟨fun j => T.t (U ⊓ O j) i j (inf_le_left.trans a) inf_le_right *
      homQgcRes inf_le_left x, by
    intro V e j l b c
    rw [map_mul, map_mul, T.res, T.res, hom_qgc_comp, hom_qgc_comp, ← mul_assoc, T.tri]⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    have h := s.property (U ⊓ O j) inf_le_left i j (inf_le_left.trans a) inf_le_right
    rw [hom_qgc_id] at h
    exact (congrArg (T.t (U ⊓ O j) i j (inf_le_left.trans a) inf_le_right * ·)
      (hom_qgc_comp inf_le_left (le_inf le_rfl a) (s.val i))).trans h.symm
  right_inv x := by
    change homQgcRes (le_inf le_rfl a)
      (T.t _ i i _ _ * homQgcRes inf_le_left x) = x
    rw [T.self, one_mul, hom_qgc_comp, hom_qgc_id]

theorem hom_qgc_local_res {i : I₄} {U V : X.Opens} (a : U ≤ O i) (h : V ≤ U)
    (s : HomQgcSec T U) :
    homQgcLocal T (h.trans a) (homQgcRestrict T h s) = homQgcRes h (homQgcLocal T a s) :=
  (hom_qgc_comp (le_inf le_rfl (h.trans a)) (inf_le_inf h le_rfl) (s.val i)).trans
    (hom_qgc_comp h (le_inf le_rfl a) (s.val i)).symm

/-! ## Pulling actual affine coordinates back to arbitrary subopens -/

def homQgcEval {U : X.Opens} {A : Type u} [CommRing A] (p : U.toScheme ⟶ Spec (.of A)) :
    A →+* Γ(X,U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ U.topIso.hom).hom

theorem hom_qgc_eval_map {U : X.Opens} {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (p : U.toScheme ⟶ Spec (.of B)) (a : A) :
    homQgcEval p (f a) = homQgcEval (p ≫ Spec.map (CommRingCat.ofHom f)) a := by
  have h : CommRingCat.ofHom f ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ p.appTop ≫ U.topIso.hom =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (p ≫ Spec.map (CommRingCat.ofHom f)).appTop ≫ U.topIso.hom := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Scheme.comp_appTop]
    simp only [Category.assoc]
  exact CategoryTheory.congr_fun h a

theorem hom_qgc_eval_res {U V : X.Opens} (h : V ≤ U) {A : Type u} [CommRing A]
    (p : U.toScheme ⟶ Spec (.of A)) (a : A) :
    homQgcRes h (homQgcEval p a) = homQgcEval (X.homOfLE h ≫ p) a := by
  have he : U.topIso.hom ≫ X.presheaf.map (homOfLE h).op =
      (X.homOfLE h).appTop ≫ V.topIso.hom := by
    rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have he' : (Scheme.ΓSpecIso (.of A)).inv ≫ p.appTop ≫ U.topIso.hom ≫
      X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso (.of A)).inv ≫ (X.homOfLE h ≫ p).appTop ≫ V.topIso.hom := by
    rw [he, Scheme.comp_appTop, Category.assoc]
  exact CategoryTheory.congr_fun he' a

variable (k : Type u) [Field k]

def homQgcOpen (i : I₄) := (homQpsChart k i).opensRange

theorem hom_qgc_cover : iSup (homQgcOpen k) = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr (hom_qps_cover k x)

variable {k} {U V : (homQpsX k).Opens} {i j l : I₄}

def homQgcLift (a : U ≤ homQgcOpen k i) : U.toScheme ⟶ homQpsA k i :=
  IsOpenImmersion.lift (homQpsChart k i) U.ι (by rw [U.range_ι]; exact a)

theorem hom_qgc_lift (a : U ≤ homQgcOpen k i) :
    homQgcLift a ≫ homQpsChart k i = U.ι := IsOpenImmersion.lift_fac _ _ _

def homQgcValue (a : U ≤ homQgcOpen k i) : homQpgChart k i →+* Γ(homQpsX k,U) :=
  homQgcEval (homQgcLift a)

theorem hom_qgc_value_res (a : U ≤ homQgcOpen k i) (h : V ≤ U) (x : homQpgChart k i) :
    homQgcRes h (homQgcValue a x) = homQgcValue (h.trans a) x := by
  have e : (homQpsX k).homOfLE h ≫ homQgcLift a = homQgcLift (h.trans a) := by
    rw [← cancel_mono (homQpsChart k i), Category.assoc, hom_qgc_lift,
      Scheme.homOfLE_ι, hom_qgc_lift]
  rw [homQgcValue, hom_qgc_eval_res, e]
  rfl

theorem hom_qgc_pair_value (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j) :
    ∃ f : homQpgOverlap k i j →+* Γ(homQpsX k,U),
      (∀ x, f (homQcsL k i j x) = homQgcValue a x) ∧
      (∀ y, f (homQcsR k i j y) = homQgcValue b y) := by
  let p := hom_qps_pair_pullback k i j
  let w := (hom_qgc_lift a).trans (hom_qgc_lift b).symm
  let t := p.lift (homQgcLift a) (homQgcLift b) w
  refine ⟨homQgcEval t, fun x => ?_, fun y => ?_⟩
  · exact (hom_qgc_eval_map (homQcsL k i j).toRingHom t x).trans
      (congrArg (fun q => homQgcEval q x) (p.lift_fst _ _ w))
  · exact (hom_qgc_eval_map (homQcsR k i j).toRingHom t y).trans
      (congrArg (fun q => homQgcEval q y) (p.lift_snd _ _ w))

open Multiplicative

theorem hom_qgc_mono (k : Type u) [Field k] (i j l : I₄) :
    (homQscDen k i j : HomQpgLaurent k) * (homQscDen k j l : HomQpgLaurent k) =
      (homQscDen k i l : HomQpgLaurent k) := by
  rw [hom_qsc_den k i j, hom_qsc_den k j l, hom_qsc_den k i l,
    ← Units.val_mul, ← map_mul (homQpgMono k), ← ofAdd_add]
  rw [show homQpgVec j - homQpgVec i + (homQpgVec l - homQpgVec j) =
    homQpgVec l - homQpgVec i by abel]

theorem hom_qgc_product {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (p : A → C) (q : B → C) (f : C →+* D) (x : A →+* D) (y : B →+* D)
    (hx : ∀ a, f (p a) = x a) (hy : ∀ b, f (q b) = y b)
    (a c : A) (b : B) (h : p a = p c * q b) : x a = x c * y b := by
  rw [← hx a, ← hx c, ← hy, h, map_mul]

theorem hom_qgc_den (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j) (l : I₄) :
    homQgcValue a (homQscDen k i j) * homQgcValue b (homQscDen k j l) =
      homQgcValue a (homQscDen k i l) :=
  (hom_qgc_pair_value a b).elim fun f h =>
    (hom_qgc_product (homQcsL k i j) (homQcsR k i j) f (homQgcValue a) (homQgcValue b) h.1 h.2
      (homQscDen k i l) (homQscDen k i j) (homQscDen k j l)
      (hom_qcs_pair_eq k (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
        (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right)
        (homQscDen k i l) (homQscDen k j l) (homQscDen k i j) (hom_qgc_mono k i j l).symm)).symm

theorem hom_qgc_equation (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j) :
    homQgcValue a (homQscEq k i) =
      homQgcValue a (homQscDen k i j) * homQgcValue b (homQscEq k j) :=
  (hom_qgc_pair_value a b).elim fun f h =>
    hom_qgc_product (homQcsL k i j) (homQcsR k i j) f (homQgcValue a) (homQgcValue b) h.1 h.2
      (homQscEq k i) (homQscDen k i j) (homQscEq k j) (hom_qcs_cartier_change k i j)

/-- Coordinates of a functional on powers of the actual diagonal ideal
transform by the ratio of the new equation to the old one. -/
def homQgcDiv (k : Type u) [Field k] (n : ℕ) : HomQgcLaw (homQgcOpen k) where
  t _ i j _ b := homQgcValue b (homQscDen k j i) ^ n
  res _ _ _ _ _ := by rw [map_pow, hom_qgc_value_res]
  self _ i _ := by simp only [homQscDen, if_true, one_mul, map_one, one_pow]
  tri _ i j l _ b c := by rw [← mul_pow, hom_qgc_den c b i]

def homQgcDual : HomQgcLaw O where
  t V i j a b := T.t V j i b a
  res h i j a b := T.res h j i b a
  self V i a := T.self V i a
  tri V i j l a b c := (mul_comm _ _).trans (T.tri V l j i c b a)

theorem hom_qgc_square (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j) :
    (homQgcDual (homQgcDiv k 2)).t U i j a b =
      (homQgcDual (homQgcDiv k 1)).t U i j a b *
        (homQgcDual (homQgcDiv k 1)).t U i j a b := by
  simp only [homQgcDual, homQgcDiv, pow_one, pow_two]

theorem hom_qgc_sign {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (i : I₄) :
    f (homQcsEps A i : A) = (homQcsEps B i : B) := by
  unfold homQcsEps homQcsSign
  split_ifs <;> simp

abbrev homQgcE (U : X.Opens) (i : I₄) := (homQcsEps Γ(X,U) i).val

def homQgcTwist : HomQgcLaw O where
  t V i j a b := homQgcE V j * homQgcE V i * T.t V i j a b
  res h i j a b := by
    unfold homQgcE
    rw [map_mul, map_mul, hom_qgc_sign, hom_qgc_sign, T.res]
  self V i a := by rw [T.self, mul_one, homQgcE, hom_qcs_eps]
  tri V i j l a b c := by
    calc
      _ = homQgcE V l * homQgcE V i * (homQgcE V j * homQgcE V j) *
          (T.t V j l b c * T.t V i j a b) := by ac_rfl
      _ = _ := by rw [T.tri, homQgcE, homQgcE, homQgcE, hom_qcs_eps, mul_one]

def homQgcJacob (k : Type u) [Field k] := homQgcTwist (homQgcDiv k 2)

theorem hom_qgc_jacobian (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j)
    (f : homQpgOverlap k i j →+* Γ(homQpsX k,U))
    (hf : ∀ y, f (homQcsR k i j y) = homQgcValue b y) :
    (homQgcJacob k).t U i j a b = f (homQcsJac k i j).val := by
  rw [hom_qcs_jac_val, map_mul, map_mul, map_pow, hf, hom_qgc_sign, hom_qgc_sign,
    mul_comm (homQcsEps _ i).val]
  rfl

/-! ## Descent of the signed affine isomorphisms -/

theorem hom_qgc_balance {R : Type u} [CommRing R] (i j : I₄) (x y z : R) :
    y = (homQcsEps R j).val * (homQcsEps R i).val * z * x ↔
      (homQcsEps R j).val * y = z * ((homQcsEps R i).val * x) := by
  have h : (homQcsEps R j).val * ((homQcsEps R j).val * (homQcsEps R i).val * z * x) =
      z * ((homQcsEps R i).val * x) := by
    calc
      _ = ((homQcsEps R j).val * (homQcsEps R j).val) *
          (z * ((homQcsEps R i).val * x)) := by ac_rfl
      _ = _ := by rw [hom_qcs_eps, one_mul]
  rw [← h]
  exact (homQcsEps R j).isUnit.mul_right_inj.symm

def homQgcIsoApp (W : X.Opens) :
    HomQgcSec (homQgcTwist T) W ≃ₗ[Γ(X,W)] HomQgcSec T W where
  toFun s := ⟨fun i => homQgcE (W ⊓ O i) i * s.val i, by
    intro V e i j a b
    unfold homQgcE
    rw [map_mul, map_mul, hom_qgc_sign, hom_qgc_sign]
    exact (hom_qgc_balance i j _ _ _).mp (s.property V e i j a b)⟩
  map_add' s t := Subtype.ext (funext fun i => mul_add _ _ _)
  map_smul' x s := Subtype.ext (funext fun i => mul_left_comm _ _ _)
  invFun s := ⟨fun i => homQgcE (W ⊓ O i) i * s.val i, by
    intro V e i j a b
    unfold homQgcE
    rw [map_mul, map_mul, hom_qgc_sign, hom_qgc_sign, s.property V e i j a b]
    apply (hom_qgc_balance i j _ _ (T.t V i j a b)).mpr
    rw [← mul_assoc, hom_qcs_eps, one_mul, ← mul_assoc (homQcsEps _ i).val, hom_qcs_eps,
      one_mul]⟩
  left_inv s := Subtype.ext (funext fun i => by
    change homQgcE _ i * (homQgcE _ i * s.val i) = _
    rw [← mul_assoc, homQgcE, hom_qcs_eps, one_mul])
  right_inv s := Subtype.ext (funext fun i => by
    change homQgcE _ i * (homQgcE _ i * s.val i) = _
    rw [← mul_assoc, homQgcE, hom_qcs_eps, one_mul])

def homQgcIso : homQgcSheaf (homQgcTwist T) ≅ homQgcSheaf T := by
  let e : homQgcPre (homQgcTwist T) ≅ homQgcPre T :=
    PresheafOfModules.isoMk (fun W => (homQgcIsoApp T W.unop).toModuleIso) (by
      intro W Z f
      apply ConcreteCategory.hom_ext
      intro s
      apply Subtype.ext
      funext i
      change homQgcE _ i * homQgcRes (inf_le_inf f.unop.le le_rfl) _ =
        homQgcRes (inf_le_inf f.unop.le le_rfl) (homQgcE _ i * _)
      rw [map_mul, homQgcE, homQgcE, hom_qgc_sign])
  exact ⟨⟨e.hom⟩, ⟨e.inv⟩, SheafOfModules.hom_ext e.hom_inv_id,
    SheafOfModules.hom_ext e.inv_hom_id⟩

theorem hom_qgc_iso_local {W : X.Opens} (a : W ≤ O i) (s : HomQgcSec (homQgcTwist T) W) :
    homQgcLocal T a ((homQgcIso T).hom.val.app (op W) s) =
      homQgcE W i * homQgcLocal (homQgcTwist T) a s := by
  change homQgcRes (le_inf le_rfl a) (homQgcE _ i * s.val i) = _
  rw [map_mul, homQgcE, hom_qgc_sign]
  rfl

def homQgcOmega (k : Type u) [Field k] : (homQpsX k).Modules :=
  homQgcSheaf (homQgcDual (homQgcJacob k))

def homQgcAnti (k : Type u) [Field k] : (homQpsX k).Modules :=
  homQgcSheaf (homQgcJacob k)

def homQgcCartier (k : Type u) [Field k] (n : ℕ) : (homQpsX k).Modules :=
  homQgcSheaf (homQgcDiv k n)

def homQgcIdeal (k : Type u) [Field k] (n : ℕ) : (homQpsX k).Modules :=
  homQgcSheaf (homQgcDual (homQgcDiv k n))

def homQgcGlobal (k : Type u) [Field k] : homQgcAnti k ≅ homQgcCartier k 2 :=
  homQgcIso (homQgcDiv k 2)

section Free
open TopologicalSpace
variable {A : Type u} [CommRing A]

def homQgcLoc (S : Submonoid A) : LocalizedModule S A ≃ₗ[Localization S] Localization S :=
  IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S A)
    (Algebra.linearMap A (Localization S)) (Localization S) (LinearEquiv.refl A A)

theorem hom_qgc_frac (S : Submonoid A) (x : LocalizedModule S A) (s r : A) :
    homQgcLoc S x * algebraMap A (Localization S) s = algebraMap A (Localization S) r ↔
      s • x = LocalizedModule.mkLinearMap S A r := by
  have h : homQgcLoc S (LocalizedModule.mkLinearMap S A r) =
      algebraMap A (Localization S) r :=
    IsLocalizedModule.map_apply S (LocalizedModule.mkLinearMap S A)
      (Algebra.linearMap A (Localization S)) (LinearMap.id : A →ₗ[A] A) r
  have hs : homQgcLoc S (s • x) = s • homQgcLoc S x :=
    ((homQgcLoc S).restrictScalars A).map_smul s x
  rw [mul_comm, ← Algebra.smul_def, ← h, ← hs, (homQgcLoc S).injective.eq_iff]

def homQgcFreeSections (A : Type u) [CommRing A] (U : (Opens (PrimeSpectrum.Top A))ᵒᵖ) :
    (ModuleCat.of A A).tildeInType.val.obj U ≃ₗ[(Spec (.of A)).ringCatSheaf.val.obj U]
      (Spec (.of A)).ringCatSheaf.val.obj U where
  toFun t := by
    refine ⟨fun p => homQgcLoc p.1.asIdeal.primeCompl (t.1 p), ?_⟩
    intro x
    obtain ⟨V,hx,i,r,s,hs⟩ := t.2 x
    exact ⟨V,hx,i,r,s,fun p => ⟨(hs p).1, (hom_qgc_frac _ _ _ _).mpr (hs p).2⟩⟩
  invFun t := by
    refine ⟨fun p => (homQgcLoc p.1.asIdeal.primeCompl).symm (t.1 p), ?_⟩
    intro x
    obtain ⟨V,hx,i,r,s,hs⟩ := t.2 x
    refine ⟨V,hx,i,r,s,fun p => ⟨(hs p).1, (hom_qgc_frac _ _ _ _).mp ?_⟩⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (hs p).2
  left_inv t := Subtype.ext (funext fun p => (homQgcLoc _).symm_apply_apply (t.1 p))
  right_inv t := Subtype.ext (funext fun p => (homQgcLoc _).apply_symm_apply (t.1 p))
  map_add' s t := Subtype.ext (funext fun p =>
    map_add (homQgcLoc p.1.asIdeal.primeCompl) (s.1 p) (t.1 p))
  map_smul' r t := Subtype.ext (funext fun p =>
    map_smul (homQgcLoc p.1.asIdeal.primeCompl)
      (show Localization p.1.asIdeal.primeCompl from r.1 p) (t.1 p))

def homQgcFree (A : Type u) [CommRing A] :
    (ModuleCat.of A A).tilde ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf := by
  let a : (ModuleCat.of A A).tilde.val ≅
      (SheafOfModules.unit (Spec (.of A)).ringCatSheaf).val :=
    PresheafOfModules.isoMk (fun U => (homQgcFreeSections A U).toModuleIso) (by intros; rfl)
  exact ⟨⟨a.hom⟩, ⟨a.inv⟩, SheafOfModules.hom_ext a.hom_inv_id,
    SheafOfModules.hom_ext a.inv_hom_id⟩

end Free

/-! ## Actual restrictions to affine schemes

An affine presentation is an additive bijection on **every** subopen,
linear through the ring isomorphism of the open immersion, natural for
restriction. This avoids any choice of a sheafification of a presheaf tensor.
-/

section
variable {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

structure HomQgcOn (M : Y.Modules) where
  e (W : Y.Opens) : M.val.obj (op W) ≃+ HomQgcSec T (f ''ᵁ W)
  smul (W : Y.Opens) (r : Γ(Y,W)) (s : M.val.obj (op W)) :
    e W ((show Y.ringCatSheaf.val.obj (op W) from r) • s) = (f.appIso W).inv r • e W s
  natural {W Z : Y.Opens} (h : Z ≤ W) (s : M.val.obj (op W)) :
    e Z (M.val.map (homOfLE h).op s) =
      homQgcRestrict T (f.image_le_image_of_le h) (e W s)

def homQgcOn (i : I₄) (hf : f.opensRange ≤ O i) {M : Y.Modules}
    (t : M ≅ SheafOfModules.unit Y.ringCatSheaf) : HomQgcOn T f M := by
  let a : ∀ W : Y.Opens, f ''ᵁ W ≤ O i :=
    fun W => (f.image_le_image_of_le le_top).trans (f.image_top_eq_opensRange.le.trans hf)
  let b (W : Y.Opens) : M.val.obj (op W) ≃+ Γ(Y,W) :=
    { toFun := (t.hom.val.app (op W)).hom
      invFun := (t.inv.val.app (op W)).hom
      map_add' := map_add _
      left_inv := fun s => by
        have e := congrArg (fun p : M ⟶ M => p.val.app (op W)) t.hom_inv_id
        exact CategoryTheory.congr_fun e s
      right_inv := fun s => by
        have e := congrArg (fun p : SheafOfModules.unit Y.ringCatSheaf ⟶
          SheafOfModules.unit Y.ringCatSheaf => p.val.app (op W)) t.inv_hom_id
        exact CategoryTheory.congr_fun e s }
  let c (W : Y.Opens) : Γ(Y,W) ≃+ Γ(X, f ''ᵁ W) :=
    (f.appIso W).symm.commRingCatIsoToRingEquiv.toAddEquiv
  refine ⟨fun W => (b W).trans ((c W).trans (homQgcLocal T (a W)).symm.toAddEquiv), ?_, ?_⟩
  · intro W r s
    have h : b W ((show Y.ringCatSheaf.val.obj (op W) from r) • s) = r * b W s :=
      map_smul (t.hom.val.app (op W)).hom (show Y.ringCatSheaf.val.obj (op W) from r) s
    change (homQgcLocal T (a W)).symm ((f.appIso W).inv (b W _)) =
      (f.appIso W).inv r • (homQgcLocal T (a W)).symm ((f.appIso W).inv (b W s))
    rw [h, map_mul]
    exact map_smul (homQgcLocal T (a W)).symm ((f.appIso W).inv r) ((f.appIso W).inv (b W s))
  · intro W Z h s
    apply (homQgcLocal T (a Z)).injective
    change homQgcLocal T (a Z) ((homQgcLocal T (a Z)).symm ((f.appIso Z).inv (b Z _))) =
      homQgcLocal T (a Z) (homQgcRestrict T _ ((homQgcLocal T (a W)).symm _))
    have e : b Z (M.val.map (homOfLE h).op s) = homQgcRes h (b W s) :=
      PresheafOfModules.naturality_apply t.hom.val _ _
    rw [LinearEquiv.apply_symm_apply, e, hom_qgc_local_res T (a W),
      LinearEquiv.apply_symm_apply]
    exact CategoryTheory.congr_fun (f.appIso_inv_naturality (homOfLE h).op) (b W s)

end

section
variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]

def homQgcFunctional (b : A ≃ₗ[A] M) : Module.Dual A M ≃ₗ[A] A where
  toFun t := t (b 1)
  invFun a := a • b.symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv t := (hom_qcs_dual_frame b t).symm
  right_inv a := by
    change a * b.symm (b 1) = _
    rw [LinearEquiv.symm_apply_apply, mul_one]

def homQgcAssociate (b : M ≃ₗ[A] A) :
    (ModuleCat.of A M).tilde ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf :=
  homQcsTilde b ≪≫ homQgcFree A

end

section
variable (k) (A : Type u) [CommRing A]

abbrev homQgcDetTilde [Algebra k A] :=
  (ModuleCat.of A (HomQcsDet k A)).tilde

abbrev homQgcIdealTilde (I : Ideal A) :=
  (ModuleCat.of A I).tilde

variable {A}

def homQgcDetFree [Algebra k A] (b : HomQcsLine k A) :
    homQgcDetTilde k A ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf :=
  homQgcAssociate b.symm

def homQgcIdealFree {I : Ideal A} (b : HomQcsPrincipal I) :
    homQgcIdealTilde A I ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf :=
  homQgcAssociate b.symm

def homQgcAntiFree [Algebra k A] (b : HomQcsLine k A) :
    homQcsSource k A ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf :=
  homQgcAssociate (homQgcFunctional b)

def homQgcCartierFree {I : Ideal A} (b : HomQcsPrincipal I) :
    homQcsTarget I ≅ SheafOfModules.unit (Spec (.of A)).ringCatSheaf :=
  homQgcAssociate (homQgcFunctional b)

end

variable (k) (i : I₄)

def homQgcOnDet :
    HomQgcOn (homQgcDual (homQgcJacob k)) (homQpsChart k i)
      (homQgcDetTilde k (homQpgChart k i)) :=
  homQgcOn _ _ i le_rfl (homQgcDetFree k (homQcsFrame k i))

def homQgcOnIdeal (n : ℕ) :
    HomQgcOn (homQgcDual (homQgcDiv k n)) (homQpsChart k i)
      (homQgcIdealTilde (homQpgChart k i) (homQcsIdeal k i n)) :=
  homQgcOn _ _ i le_rfl (homQgcIdealFree (homQcsIdealFrame k i n))

def homQgcOnAnti :
    HomQgcOn (homQgcJacob k) (homQpsChart k i) (homQcsSource k (homQpgChart k i)) :=
  homQgcOn _ _ i le_rfl (homQgcAntiFree k (homQcsFrame k i))

def homQgcOnCartier (n : ℕ) :
    HomQgcOn (homQgcDiv k n) (homQpsChart k i) (homQcsTarget (homQcsIdeal k i n)) :=
  homQgcOn _ _ i le_rfl (homQgcCartierFree (homQcsIdealFrame k i n))

/-! ## Base change on the overlap algebras -/

section
open Module
open scoped KaehlerDifferential

theorem hom_qgc_basis {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (s : A)
    (hs : letI := f.toRingHom.toAlgebra; IsLocalization.Away s B)
    (x y : A) (b : Basis (Fin 2) A (Ω[A⁄k]))
    (hb : ⇑b = ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) :
    ∃ d : Basis (Fin 2) B (Ω[B⁄k]),
      ⇑d = ![KaehlerDifferential.D k B (f x), KaehlerDifferential.D k B (f y)] := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  haveI : IsLocalization.Away s B := hs
  refine ⟨b.ofIsLocalizedModule B (Submonoid.powers s) (KaehlerDifferential.map k k A B), ?_⟩
  funext a
  rw [Basis.ofIsLocalizedModule_apply, hb]
  fin_cases a <;> exact KaehlerDifferential.map_D k k A B _

theorem hom_qgc_triple_frame (j l : I₄) :
    let f := (homQcsL k i j)
    let g := Subalgebra.inclusion (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left)
    ∃ c : HomQcsLine k (homQscTriple k i j l),
      c 1 = homQcsRes k g (homQcsRes k f (homQcsFrame k i 1)) ∧
      c 1 = homQcsRes k (g.comp f) (homQcsFrame k i 1) := by
  intro f g
  obtain ⟨b,hb⟩ := hom_qgc_basis k f (homQscDen k i j)
    (hom_qsc_localization (homQpgChart k i) i j le_rfl) _ _ _ (hom_qcs_basis k i).choose_spec
  obtain ⟨c,hc⟩ := hom_qcs_local_frame k g (f (homQscDen k i l))
    (hom_qsc_localization (homQpgOverlap k i j) i l le_sup_left) _ _ b hb
  rw [hom_qcs_frame, hom_qcs_res, hom_qcs_res, hom_qcs_res]
  exact ⟨c,hc,hc⟩

end

/-- Every overlap map, on every subopen, has multiplier equal to the
Jacobian computed using actual regular relative differentials. -/
theorem hom_qgc_regular (j : I₄) {W : (homQpsX k).Opens}
    (a : W ≤ homQgcOpen k i) (b : W ≤ homQgcOpen k j) :
    ∃ f : homQpgOverlap k i j →+* Γ(homQpsX k,W),
      (∀ x, f (homQcsL k i j x) = homQgcValue a x) ∧
      (∀ y, f (homQcsR k i j y) = homQgcValue b y) ∧
      (homQgcJacob k).t W i j a b = f (homQcsJac k i j).val ∧
      homQcsRes k (homQcsR k i j) (homQcsFrame k j 1) =
        homQcsScale k (homQcsJac k i j).val
          (homQcsRes k (homQcsL k i j) (homQcsFrame k i 1)) := by
  obtain ⟨f,hx,hy⟩ := hom_qgc_pair_value a b
  exact ⟨f,hx,hy,hom_qgc_jacobian a b f hy,hom_qcs_regular_change k i j⟩

theorem hom_qgc_diagonal (j : I₄) {W : (homQpsX k).Opens}
    (a : W ≤ homQgcOpen k i) (b : W ≤ homQgcOpen k j) (n : ℕ) :
    homQcsIdeal k i n = Ideal.span {homQscEq k i ^ n} ∧
      homQgcValue a (homQscEq k i) ^ n =
      (homQgcDual (homQgcDiv k n)).t W i j a b * homQgcValue b (homQscEq k j) ^ n := by
  refine ⟨hom_qcs_ideal k i n, ?_⟩
  exact (congrArg (· ^ n) (hom_qgc_equation a b)).trans (mul_pow _ _ n)

theorem hom_qgc_global_app {W : (homQpsX k).Opens} (a : W ≤ homQgcOpen k i)
    (s : HomQgcSec (homQgcJacob k) W) :
    homQgcLocal (homQgcDiv k 2) a ((homQgcGlobal k).hom.val.app (op W) s) =
      homQgcValue a (homQcsEps (homQpgChart k i) i).val * homQgcLocal (homQgcJacob k) a s := by
  rw [hom_qgc_sign]
  exact hom_qgc_iso_local (homQgcDiv k 2) a s

/-! ## The dual on all open sets -/

section Duality
variable {W Z : X.Opens} {a b : I₄} (cover : iSup O = ⊤)

theorem hom_qgc_coord (e : Z ≤ W) (ha : Z ≤ O a) (s : HomQgcSec T W) :
    homQgcLocal T ha (homQgcRestrict T e s) = homQgcRes (le_inf e ha) (s.val a) :=
  hom_qgc_comp _ _ _

theorem hom_qgc_change (ha : Z ≤ O a) (hb : Z ≤ O b) (s : HomQgcSec T Z) :
    homQgcLocal T hb s = T.t Z a b ha hb * homQgcLocal T ha s :=
  s.property Z le_rfl a b ha hb

include cover in
theorem hom_qgc_union (W : X.Opens) : W ≤ ⨆ a, W ⊓ O a := by
  rw [← inf_iSup_eq, cover, inf_top_eq]

include cover in
theorem hom_qgc_test {x y : Γ(X,W)} (h : ∀ a,
    homQgcRes (show W ⊓ O a ≤ W from inf_le_left) x = homQgcRes inf_le_left y) : x = y :=
  X.sheaf.eq_of_locally_eq' _ _ (fun _ => homOfLE inf_le_left)
    (hom_qgc_union cover W) x y h

include cover in
theorem hom_qgc_pair_exists (t : HomQgcSec (homQgcDual T) W) (s : HomQgcSec T W) :
    ∃! r : Γ(X,W), ∀ a, homQgcRes (show W ⊓ O a ≤ W from inf_le_left) r = t.val a * s.val a := by
  refine X.sheaf.existsUnique_gluing' _ _ (fun _ => homOfLE inf_le_left)
    (hom_qgc_union cover W) (fun a => t.val a * s.val a) ?_
  intro i j
  let V := W ⊓ O i ⊓ (W ⊓ O j)
  have e : V ≤ W := inf_le_left.trans inf_le_left
  have hi : V ≤ O i := inf_le_left.trans inf_le_right
  have hj : V ≤ O j := inf_le_right.trans inf_le_right
  change homQgcRes (le_inf e hi) (t.val i * s.val i) =
    homQgcRes (le_inf e hj) (t.val j * s.val j)
  rw [map_mul, map_mul, t.property V e j i hj hi, s.property V e i j hi hj]
  change T.t V i j hi hj * _ * _ = _ * (T.t V i j hi hj * _)
  ac_rfl

def homQgcPair (t : HomQgcSec (homQgcDual T) W) (s : HomQgcSec T W) : Γ(X,W) :=
  (hom_qgc_pair_exists T cover t s).choose

theorem hom_qgc_pair_chart (t : HomQgcSec (homQgcDual T) W) (s : HomQgcSec T W) (i : I₄) :
    homQgcRes (show W ⊓ O i ≤ W from inf_le_left) (homQgcPair T cover t s) = t.val i * s.val i :=
  (hom_qgc_pair_exists T cover t s).choose_spec.1 i

theorem hom_qgc_pair_res (t : HomQgcSec (homQgcDual T) W) (s : HomQgcSec T W) (e : Z ≤ W) :
    homQgcRes e (homQgcPair T cover t s) =
      homQgcPair T cover (homQgcRestrict (homQgcDual T) e t) (homQgcRestrict T e s) := by
  apply hom_qgc_test cover
  intro i
  rw [hom_qgc_pair_chart]
  change _ = homQgcRes (inf_le_inf e le_rfl) (t.val i) * homQgcRes (inf_le_inf e le_rfl) (s.val i)
  rw [← map_mul, ← hom_qgc_pair_chart T cover t s i, hom_qgc_comp, hom_qgc_comp]

def homQgcPairMap (t : HomQgcSec (homQgcDual T) W) :
    HomQgcSec T W →ₗ[Γ(X,W)] Γ(X,W) where
  toFun := homQgcPair T cover t
  map_add' x y := by
    apply hom_qgc_test cover
    intro i
    rw [map_add, hom_qgc_pair_chart, hom_qgc_pair_chart, hom_qgc_pair_chart]
    exact mul_add _ _ _
  map_smul' r s := by
    apply hom_qgc_test cover
    intro i
    change _ = homQgcRes _ (r * homQgcPair T cover t s)
    rw [map_mul, hom_qgc_pair_chart, hom_qgc_pair_chart, hom_qgc_smul, mul_left_comm]

/-- Sections of the internal Hom to the structure sheaf over W. -/
structure HomQgcDualFamily (W : X.Opens) where
  app : ∀ Z : X.Opens, Z ≤ W → HomQgcSec T Z →ₗ[Γ(X,Z)] Γ(X,Z)
  res : ∀ {Z V : X.Opens} (h : V ≤ Z) (e : Z ≤ W) (s : HomQgcSec T Z),
    homQgcRes h (app Z e s) = app V (h.trans e) (homQgcRestrict T h s)

def homQgcPairFamily (t : HomQgcSec (homQgcDual T) W) : HomQgcDualFamily T W where
  app _ e := homQgcPairMap T cover (homQgcRestrict (homQgcDual T) e t)
  res h e s := by
    have hr : homQgcRestrict (homQgcDual T) h (homQgcRestrict (homQgcDual T) e t) =
        homQgcRestrict (homQgcDual T) (h.trans e) t :=
      Subtype.ext (funext fun i => hom_qgc_comp _ _ _)
    exact (hom_qgc_pair_res T cover _ s h).trans (by rw [hr]; rfl)

def homQgcPairCoeff (L : HomQgcDualFamily T W) (i : I₄) : Γ(X,W ⊓ O i) :=
  L.app _ inf_le_left ((homQgcLocal T inf_le_right).symm 1)

theorem hom_qgc_apply (L : HomQgcDualFamily T W) (e : Z ≤ W) (ha : Z ≤ O a)
    (s : HomQgcSec T Z) :
    L.app Z e s = homQgcRes (le_inf e ha) (homQgcPairCoeff T L a) * homQgcLocal T ha s := by
  let m : HomQgcSec T (W ⊓ O a) := (homQgcLocal T inf_le_right).symm 1
  have hs : s = homQgcLocal T ha s • homQgcRestrict T (le_inf e ha) m := by
    apply (homQgcLocal T ha).injective
    rw [map_smul, hom_qgc_local_res T inf_le_right (le_inf e ha)]
    simp only [m, LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]
  unfold homQgcPairCoeff
  rw [L.res, mul_comm]
  exact (congrArg (L.app Z e) hs).trans (map_smul _ _ _)

def homQgcPairSection (L : HomQgcDualFamily T W) : HomQgcSec (homQgcDual T) W :=
  ⟨homQgcPairCoeff T L, by
    intro Z e i j hi hj
    let s := (homQgcLocal T hj).symm 1
    have h := (hom_qgc_apply T L e hj s).symm.trans (hom_qgc_apply T L e hi s)
    rw [hom_qgc_change T hj hi, show homQgcLocal T hj s = 1 from
      LinearEquiv.apply_symm_apply _ _, mul_one, mul_one, mul_comm] at h
    exact h⟩

theorem hom_qgc_family_apply (t : HomQgcSec (homQgcDual T) W) (e : Z ≤ W) (ha : Z ≤ O a)
    (s : HomQgcSec T Z) :
    (homQgcPairFamily T cover t).app Z e s =
      homQgcRes (le_inf e ha) (t.val a) * homQgcLocal T ha s := by
  let u := homQgcRestrict (homQgcDual T) e t
  have h := congrArg (homQgcRes (le_inf (le_refl Z) ha)) (hom_qgc_pair_chart T cover u s a)
  rw [hom_qgc_comp, hom_qgc_id, map_mul] at h
  exact h.trans (congrArg (· * homQgcLocal T ha s)
    (hom_qgc_coord (homQgcDual T) e ha t))

/-- Over every open W, reversing transition functions represents all natural
linear functionals on all the subopens of W. -/
def homQgcDuality (W : X.Opens) :
    HomQgcSec (homQgcDual T) W ≃ HomQgcDualFamily T W where
  toFun := homQgcPairFamily T cover
  invFun := homQgcPairSection T
  left_inv t := by
    apply Subtype.ext
    funext i
    change homQgcPairCoeff T (homQgcPairFamily T cover t) i = _
    rw [homQgcPairCoeff, hom_qgc_family_apply T cover t inf_le_left
      (show W ⊓ O i ≤ O i from inf_le_right), LinearEquiv.apply_symm_apply,
      mul_one, hom_qgc_id]
  right_inv L := by
    have h : (homQgcPairFamily T cover (homQgcPairSection T L)).app = L.app := by
      funext Z e
      apply LinearMap.ext
      intro s
      apply hom_qgc_test cover
      intro i
      rw [HomQgcDualFamily.res, L.res, hom_qgc_family_apply T cover _ _
        (show Z ⊓ O i ≤ O i from inf_le_right), hom_qgc_apply T L _
        (show Z ⊓ O i ≤ O i from inf_le_right)]
      rfl
    have ext {P Q : HomQgcDualFamily T W} (he : P.app = Q.app) : P = Q := by
      cases P
      cases Q
      cases he
      rfl
    exact ext h

theorem hom_qgc_duality_res (e : Z ≤ W) (t : HomQgcSec (homQgcDual T) W)
    (V : X.Opens) (h : V ≤ Z) (s : HomQgcSec T V) :
    (homQgcDuality T cover Z (homQgcRestrict (homQgcDual T) e t)).app V h s =
      (homQgcDuality T cover W t).app V (h.trans e) s :=
  congrArg (fun x => homQgcPair T cover x s)
    (show homQgcRestrict (homQgcDual T) h (homQgcRestrict (homQgcDual T) e t) =
      homQgcRestrict (homQgcDual T) (h.trans e) t from
        Subtype.ext (funext fun _ => hom_qgc_comp _ _ _))

theorem hom_qgc_duality_add (t u : HomQgcSec (homQgcDual T) W)
    (e : Z ≤ W) (s : HomQgcSec T Z) :
    (homQgcDuality T cover W (t+u)).app Z e s =
      (homQgcDuality T cover W t).app Z e s + (homQgcDuality T cover W u).app Z e s := by
  apply hom_qgc_test cover
  intro i
  change homQgcRes _ (homQgcPair T cover _ _) =
    homQgcRes _ (homQgcPair T cover _ _ + homQgcPair T cover _ _)
  rw [map_add, hom_qgc_pair_chart, hom_qgc_pair_chart, hom_qgc_pair_chart]
  change homQgcRes (inf_le_inf e le_rfl) (t.val i + u.val i) * s.val i = _
  rw [map_add, add_mul]
  rfl

theorem hom_qgc_duality_mul (t : HomQgcSec (homQgcDual T) W)
    (r : Γ(X,W)) (e : Z ≤ W) (s : HomQgcSec T Z) :
    (homQgcDuality T cover W (r • t)).app Z e s =
      homQgcRes e r * (homQgcDuality T cover W t).app Z e s := by
  apply hom_qgc_test cover
  intro i
  change homQgcRes _ (homQgcPair T cover _ _) =
    homQgcRes _ (homQgcRes e r * homQgcPair T cover _ _)
  rw [map_mul, hom_qgc_pair_chart, hom_qgc_pair_chart]
  change homQgcRes (inf_le_inf e le_rfl) ((r • t).val i) * s.val i = _
  rw [hom_qgc_smul, map_mul, hom_qgc_comp, hom_qgc_comp, mul_assoc]
  rfl

end Duality

end

noncomputable section

/-! ## Tensor squares of the actual ideal frames -/

section TensorSquares
open scoped TensorProduct

variable {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N]

def homQgcSquare (b : M ≃ₗ[A] A) (c : N ≃ₗ[A] A) :
    M ⊗[A] M ≃ₗ[A] N :=
  ((TensorProduct.congr b b).trans (TensorProduct.lid _ _)).trans c.symm

theorem hom_qgc_square_apply (b : M ≃ₗ[A] A) (c : N ≃ₗ[A] A) (s t : M) :
    c (homQgcSquare b c (s ⊗ₜ[A] t)) = b s * b t := by
  rw [homQgcSquare, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- In a principal frame and its square this is actual multiplication. -/
theorem hom_qgc_square_ideal {I J : Ideal A} (b : HomQcsPrincipal I) (c : HomQcsPrincipal J)
    (h : (c 1).val = (b 1).val ^ 2) (s t : I) :
    (homQgcSquare b.symm c.symm (s ⊗ₜ[A] t)).val = s.val * t.val := by
  have hc : ∀ x : J, x.val = c.symm x * (c 1).val := fun x => by
    have e : c.symm x • c 1 = x := by rw [← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.apply_symm_apply]
    exact (congrArg Subtype.val e).symm
  have hb : ∀ x : I, x.val = b.symm x * (b 1).val := fun x => by
    have e : b.symm x • b 1 = x := by rw [← map_smul, smul_eq_mul, mul_one,
      LinearEquiv.apply_symm_apply]
    exact (congrArg Subtype.val e).symm
  rw [hc, hom_qgc_square_apply, h, hb s, hb t, pow_two, mul_mul_mul_comm]

variable {X : Scheme.{u}} {O : I₄ → X.Opens} {W V : X.Opens}
  (P Q : HomQgcLaw O)
  (h : ∀ (V : X.Opens) i j a b, Q.t V i j a b = P.t V i j a b * P.t V i j a b)

include h in
def homQgcMultiply (s t : HomQgcSec P W) : HomQgcSec Q W :=
  ⟨fun i => s.val i * t.val i, by
    intro V e i j a b
    rw [map_mul, map_mul, s.property V e i j a b, t.property V e i j a b,
        h, mul_mul_mul_comm]⟩

theorem hom_qgc_multiply_res (e : V ≤ W) (s t : HomQgcSec P W) :
    homQgcRestrict Q e (homQgcMultiply P Q h s t) =
      homQgcMultiply P Q h (homQgcRestrict P e s) (homQgcRestrict P e t) :=
  Subtype.ext (funext fun i => map_mul (homQgcRes (inf_le_inf e le_rfl)) (s.val i) (t.val i))

theorem hom_qgc_multiply (a : I₄) (ha : W ≤ O a) (s t : HomQgcSec P W) :
    homQgcSquare (homQgcLocal P ha) (homQgcLocal Q ha) (s ⊗ₜ[Γ(X,W)] t) =
      homQgcMultiply P Q h s t := by
  apply (homQgcLocal Q ha).injective
  rw [hom_qgc_square_apply]
  exact (map_mul (homQgcRes (le_inf le_rfl ha)) (s.val a) (t.val a)).symm

include h in
theorem hom_qgc_multiply_overlap (a b : I₄) (ha : W ≤ O a) (hb : W ≤ O b) :
    homQgcSquare (homQgcLocal P ha) (homQgcLocal Q ha) =
      homQgcSquare (homQgcLocal P hb) (homQgcLocal Q hb) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  exact (hom_qgc_multiply P Q h a ha s t).trans (hom_qgc_multiply P Q h b hb s t).symm

end TensorSquares

section Faces
variable (k : Type u) [Field k] (i : I₄) {B : Subalgebra k (HomQpgLaurent k)}
  (h : homQpgChart k i ≤ B) [IsOpenImmersion (homQscRes h)]

/-- On a face use the extension of the chart equation and the ordered wedge
obtained by the given map of algebras. -/
def homQgcFaceIdeal (n : ℕ) : Ideal B :=
  Ideal.span {Subalgebra.inclusion h (homQscEq k i) ^ n}

def homQgcFacePrincipal (n : ℕ) : HomQcsPrincipal (homQgcFaceIdeal k i h n) :=
  homQcsPrincipal (pow_ne_zero n ((map_ne_zero_iff _ (Subalgebra.inclusion_injective h)).mpr
    (hom_qcs_nonzero k i))) rfl

omit [IsOpenImmersion (homQscRes h)] in
theorem hom_qgc_face_ideal (n : ℕ) :
    homQgcFaceIdeal k i h n = Ideal.map (Subalgebra.inclusion h) (homQcsIdeal k i n) := by
  rw [hom_qcs_ideal, Ideal.map_span, Set.image_singleton, map_pow]
  rfl

theorem hom_qgc_face_range :
    (homQscRes h ≫ homQpsChart k i).opensRange ≤ homQgcOpen k i := by
  rw [Scheme.Hom.opensRange_comp, homQgcOpen, ← (homQpsChart k i).image_top_eq_opensRange]
  exact (homQpsChart k i).image_le_image_of_le le_top

def HomQgcFace : Prop :=
  let p := homQscRes h ≫ homQpsChart k i
  (∃ c : HomQcsLine k B, c 1 = homQcsRes k (Subalgebra.inclusion h) (homQcsFrame k i 1)) ∧
  Nonempty (HomQgcOn (homQgcDual (homQgcJacob k)) p (homQgcDetTilde k B)) ∧
  Nonempty (HomQgcOn (homQgcJacob k) p (homQcsSource k B)) ∧
  ∀ n, Nonempty (HomQgcOn (homQgcDual (homQgcDiv k n)) p
      (homQgcIdealTilde B (homQgcFaceIdeal k i h n))) ∧
    Nonempty (HomQgcOn (homQgcDiv k n) p (homQcsTarget (homQgcFaceIdeal k i h n)))

theorem hom_qgc_face
    (hb : ∃ c : HomQcsLine k B, c 1 = homQcsRes k (Subalgebra.inclusion h) (homQcsFrame k i 1)) :
    HomQgcFace k i h := by
  let r := hom_qgc_face_range k i h
  exact ⟨hb, ⟨homQgcOn _ _ i r (homQgcDetFree k hb.choose)⟩,
    ⟨homQgcOn _ _ i r (homQgcAntiFree k hb.choose)⟩, fun n =>
    ⟨⟨homQgcOn _ _ i r (homQgcIdealFree (homQgcFacePrincipal k i h n))⟩,
      ⟨homQgcOn _ _ i r (homQgcCartierFree (homQgcFacePrincipal k i h n))⟩⟩⟩

theorem hom_qgc_face_pair (j : I₄) :
    letI := hom_qsc_open i j (le_rfl : homQpgChart k i ≤ homQpgChart k i)
    HomQgcFace k i (B := homQpgOverlap k i j) le_sup_left := by
  letI := hom_qsc_open i j (le_rfl : homQpgChart k i ≤ homQpgChart k i)
  exact hom_qgc_face k i _ (hom_qcs_overlap_frame k i j)

theorem hom_qgc_triple_open (j l : I₄) :
    IsOpenImmersion (homQscRes (show homQpgChart k i ≤ homQscTriple k i j l from
      le_sup_left.trans le_sup_left)) := by
  haveI := hom_qsc_open i j (le_rfl : homQpgChart k i ≤ homQpgChart k i)
  haveI := hom_qsc_open i l (le_sup_left : homQpgChart k i ≤ homQpgOverlap k i j)
  have hh : IsOpenImmersion
      (homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left) ≫
        homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)) :=
    IsOpenImmersion.comp _ _
  rw [hom_qsc_comp] at hh
  exact hh

theorem hom_qgc_face_triple (j l : I₄) :
    letI := hom_qgc_triple_open k i j l
    HomQgcFace k i (B := homQscTriple k i j l) (le_sup_left.trans le_sup_left) := by
  letI := hom_qgc_triple_open k i j l
  apply hom_qgc_face
  obtain ⟨c,_,hc⟩ := hom_qgc_triple_frame k i j l
  exact ⟨c,hc⟩

end Faces

/-! ## The affine and global maps commute on every open -/

section AffineSquare
variable {A M N : Type u} [CommRing A] [AddCommGroup M] [AddCommGroup N]
  [Module A M] [Module A N] (i : I₄) (b : M ≃ₗ[A] A) (c : N ≃ₗ[A] A)
  (f : M ≃ₗ[A] N) (hf : ∀ m, c (f m) = (homQcsEps A i).val * b m)
include hf

theorem hom_qgc_loc_square (S : Submonoid A) (x : LocalizedModule S M) :
    homQgcLoc S (LocalizedModule.map S c.toLinearMap (LocalizedModule.map S f.toLinearMap x)) =
      (homQcsEps (Localization S) i).val * homQgcLoc S (LocalizedModule.map S b.toLinearMap x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hf, ← hom_qgc_sign (algebraMap A (Localization S)),
      ← Algebra.smul_def]
    change homQgcLoc S (LocalizedModule.mk ((homQcsEps A i).val • b m) s) = _
    rw [← LocalizedModule.smul'_mk]
    exact ((homQgcLoc S).restrictScalars A).map_smul _ _

theorem hom_qgc_affine_square (W : (Spec (.of A)).Opens)
    (t : (ModuleCat.of A M).tilde.val.obj (op W)) :
    (homQgcAssociate c).hom.val.app (op W) ((homQcsTilde f).hom.val.app (op W) t) =
      (homQcsEps Γ(Spec (.of A),W) i).val * (show Γ(Spec (.of A),W) from
        (homQgcAssociate b).hom.val.app (op W) t) := by
  apply Subtype.ext
  funext p
  let r : Γ(Spec (.of A),W) →+* Localization p.1.asIdeal.primeCompl :=
    (StructureSheaf.openToLocalization A W p p.2).hom
  have e := hom_qgc_loc_square i b c f hf p.1.asIdeal.primeCompl (t.val p)
  rw [← hom_qgc_sign r] at e
  exact e

end AffineSquare

section
variable {X Y : Scheme.{u}} {O : I₄ → X.Opens} (T : HomQgcLaw O)
  (f : Y ⟶ X) [IsOpenImmersion f] (i : I₄) (hf : f.opensRange ≤ O i) {M : Y.Modules}

theorem hom_qgc_triv_app (b : M ≅ SheafOfModules.unit Y.ringCatSheaf) (W : Y.Opens)
    (s : M.val.obj (op W)) (a : f ''ᵁ W ≤ O i) :
    homQgcLocal T a ((homQgcOn T f i hf b).e W s) =
      (f.appIso W).inv (b.hom.val.app (op W) s) :=
  (homQgcLocal T a).apply_symm_apply _

end

section
variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]
    {I : Ideal A} (i : I₄) (b : HomQcsLine k A) (c : HomQcsPrincipal I)

theorem hom_qgc_chart_square (W : (Spec (.of A)).Opens)
    (t : (homQcsSource k A).val.obj (op W)) :
    (homQgcCartierFree c).hom.val.app (op W)
        ((homQcsSheafEquiv k (homQcsEquiv k (homQcsEps A i) b c)).hom.val.app (op W) t) =
      (homQcsEps Γ(Spec (.of A),W) i).val * (show Γ(Spec (.of A),W) from
        (homQgcAntiFree k b).hom.val.app (op W) t) :=
  hom_qgc_affine_square i (homQgcFunctional b) (homQgcFunctional c)
    (homQcsEquiv k (homQcsEps A i) b c) (hom_qcs_equiv k _ _ _) W t

end

section
variable (k : Type u) [Field k] (i : I₄)

set_option maxHeartbeats 550000 in
theorem hom_qgc_restrict_square (W : (Spec (.of (homQpgChart k i))).Opens)
    (s : (homQcsSource k (homQpgChart k i)).val.obj (op W)) :
    (homQgcGlobal k).hom.val.app (op (homQpsChart k i ''ᵁ W)) ((homQgcOnAnti k i).e W s) =
      (homQgcOnCartier k i 2).e W ((homQcsAntiSheaf k i).hom.val.app (op W) s) := by
  have a : homQpsChart k i ''ᵁ W ≤ homQgcOpen k i :=
    ((homQpsChart k i).image_le_image_of_le le_top).trans
      (homQpsChart k i).image_top_eq_opensRange.le
  apply (homQgcLocal (homQgcDiv k 2) a).injective
  rw [hom_qgc_global_app k i a, hom_qgc_sign, homQgcOnAnti, homQgcOnCartier,
    hom_qgc_triv_app, hom_qgc_triv_app]
  have he := hom_qgc_chart_square k i (homQcsFrame k i) (homQcsIdealFrame k i 2) W s
  rw [homQcsAntiSheaf, homQcsAnti, he, map_mul, hom_qgc_sign]

end
end
end Manin
