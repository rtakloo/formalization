import Manin.HomQuadricIntrinsicHeight
import Manin.HomQuadricAffinePicard
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Relative differentials on the split quadric

On the affine basis subordinate to the product charts use relative Kähler modules,
their second exterior powers, and the linear duals. Sections are compatible families
over this basis. Local freeness proves the sheaf condition and computes their
coordinates. The signed transition law enters only in the comparison with #76.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Module
open scoped KaehlerDifferential TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2

section BasisDescent
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {U V W : X.Opens}

/-- Affine opens subordinate to the indicated open cover. -/
def HomQicSmall (O : I₄ → X.Opens) (W : X.Opens) : Prop :=
  IsAffineOpen W ∧ ∃ i, W ≤ O i

theorem hom_qic_cover (U : X.Opens) :
    U ≤ ⨆ a : {V : X.Opens // IsAffineOpen V ∧ V ≤ U}, a.val := by
  intro x hx
  obtain ⟨V, hv, hxv, he⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_affine_open X) hx
  exact Opens.mem_iSup.mpr ⟨⟨V,hv,he⟩,hxv⟩

theorem hom_qic_test {x y : Γ(X,W)} (h : ∀ V : X.Opens, IsAffineOpen V →
    ∀ e : V ≤ W, homQgcRes e x = homQgcRes e y) : x = y :=
  X.sheaf.eq_of_locally_eq' _ _ (fun a => homOfLE a.property.2)
    (hom_qic_cover W) x y fun a => h _ a.property.1 _

theorem hom_qic_glue (W : X.Opens)
    (r : ∀ U : X.Opens, IsAffineOpen U → U ≤ W → Γ(X,U))
    (hr : ∀ U V hu hv (a : U ≤ W) (h : V ≤ U),
      homQgcRes h (r U hu a) = r V hv (h.trans a)) :
    ∃ x : Γ(X,W), ∀ U hu (a : U ≤ W), homQgcRes a x = r U hu a := by
  let I := {V : X.Opens // IsAffineOpen V ∧ V ≤ W}
  let s (i : I) := r i.val i.property.1 i.property.2
  have hs : TopCat.Presheaf.IsCompatible X.sheaf.val (fun i : I => i.val) s := by
    intro i j
    change homQgcRes (show i.val ⊓ j.val ≤ _ from inf_le_left) (s i) =
      homQgcRes inf_le_right (s j)
    apply hom_qic_test
    intro V hv e
    unfold s
    rw [hom_qgc_comp, hom_qgc_comp, hr _ _ _ hv, hr _ _ _ hv]
  obtain ⟨x,hx,_⟩ := X.sheaf.existsUnique_gluing' _ _ (fun i : I => homOfLE i.property.2)
    (hom_qic_cover W) s hs
  exact ⟨x,fun U hu a => hx ⟨U,hu,a⟩⟩

/-- A restriction relation on a basis. The definition does not involve a choice of frame. -/
structure HomQicData (O : I₄ → X.Opens) where
  F : ∀ W : X.Opens, ModuleCat.{u} Γ(X,W)
  rel : ∀ {U V : X.Opens}, V ≤ U → F U → F V → Prop

variable (D : HomQicData O) {n : ℕ}

/-- Local coordinates are evidence about the relation and play no part in its definition. -/
structure HomQicTriv (n : ℕ) where
  c : ∀ i (U : X.Opens), IsAffineOpen U → U ≤ O i →
    D.F U ≃ₗ[Γ(X,U)] (Fin n → Γ(X,U))
  res : ∀ i U V hu hv hi (e : V ≤ U) s t, D.rel e s t ↔
    ∀ l, homQgcRes e (c i U hu hi s l) = c i V hv (e.trans hi) t l

abbrev HomQicAt (O : I₄ → X.Opens) (W : X.Opens) :=
  {U : X.Opens // HomQicSmall O U ∧ U ≤ W}

def HomQicCompat (W : X.Opens) (s : ∀ p : HomQicAt O W, D.F p.val) :=
  ∀ p q : HomQicAt O W, ∀ e : q.val ≤ p.val, D.rel e (s p) (s q)

variable (b : HomQicTriv D n)

def homQicSub (b : HomQicTriv D n) (W : X.Opens) :
    AddSubgroup (∀ p : HomQicAt O W, D.F p.val) where
  carrier := {s | HomQicCompat D W s}
  zero_mem' := by
    intro p q e
    obtain ⟨i,hi⟩ := p.property.1.2
    rw [b.res i _ _ p.property.1.1 q.property.1.1 hi]
    intro l
    simp
  add_mem' := by
    intro s t hs ht p q e
    obtain ⟨i,hi⟩ := p.property.1.2
    rw [b.res i _ _ p.property.1.1 q.property.1.1 hi]
    intro l
    simp only [Pi.add_apply, map_add, (b.res i _ _ p.property.1.1 q.property.1.1 hi e _ _).mp
      (hs p q e) l, (b.res i _ _ p.property.1.1 q.property.1.1 hi e _ _).mp (ht p q e) l]
  neg_mem' := by
    intro s hs p q e
    obtain ⟨i,hi⟩ := p.property.1.2
    rw [b.res i _ _ p.property.1.1 q.property.1.1 hi]
    intro l
    simp only [Pi.neg_apply, map_neg, (b.res i _ _ p.property.1.1 q.property.1.1 hi e _ _).mp
      (hs p q e) l]

end BasisDescent

section BasisDescent
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {U V W : X.Opens}
variable {D : HomQicData O} {n : ℕ} (b : HomQicTriv D n) {i : I₄}

abbrev HomQicSec (W : X.Opens) := ↥(homQicSub D b W)

instance homQicSmul (W : X.Opens) : SMul Γ(X,W) (HomQicSec b W) where
  smul r s := ⟨fun p => homQgcRes p.property.2 r • s.val p, by
    intro p q e
    obtain ⟨j,hj⟩ := p.property.1.2
    have H := b.res j _ _ p.property.1.1 q.property.1.1 hj e
    apply (H _ _).mpr
    intro l
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hom_qgc_comp,
      (H _ _).mp (s.property p q e) l]⟩

theorem hom_qic_smul (r : Γ(X,W)) (s : HomQicSec b W) (p : HomQicAt O W) :
    (r • s).val p = homQgcRes p.property.2 r • s.val p := rfl

instance homQicModule (W : X.Opens) : Module Γ(X,W) (HomQicSec b W) where
  one_smul s := Subtype.ext (funext fun p => by rw [hom_qic_smul, map_one, one_smul])
  mul_smul r t s := Subtype.ext (funext fun p => by
    rw [hom_qic_smul, hom_qic_smul, hom_qic_smul, map_mul, mul_smul])
  smul_zero r := Subtype.ext (funext fun p => by rw [hom_qic_smul]; exact smul_zero _)
  smul_add r s t := Subtype.ext (funext fun p => by rw [hom_qic_smul]; exact smul_add _ _ _)
  add_smul r t s := Subtype.ext (funext fun p => by rw [hom_qic_smul, map_add]; exact add_smul _ _ _)
  zero_smul s := Subtype.ext (funext fun p => by rw [hom_qic_smul, map_zero]; exact zero_smul _ _)

def homQicIncl (h : V ≤ W) (p : HomQicAt O V) : HomQicAt O W :=
  ⟨p.val,p.property.1,p.property.2.trans h⟩

def homQicRestrict (h : V ≤ W) (s : HomQicSec b W) : HomQicSec b V :=
  ⟨fun p => s.val (homQicIncl h p),fun _ _ e => s.property _ _ e⟩

def homQicPre : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X,U.unop) (HomQicSec b U.unop)
  map {U V} f := ConcreteCategory.ofHom (C := ModuleCat (Γ(X,U.unop))) {
    toFun := homQicRestrict b f.unop.le
    map_add' := fun _ _ => rfl
    map_smul' := fun r s => Subtype.ext (funext fun p => by
      change homQgcRes (p.property.2.trans f.unop.le) r • s.val (homQicIncl f.unop.le p) =
        homQgcRes p.property.2 (homQgcRes f.unop.le r) • s.val (homQicIncl f.unop.le p)
      rw [hom_qgc_comp]) }
  map_id _ := by apply ConcreteCategory.hom_ext; intro s; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl

theorem hom_qic_exists (a : W ≤ O i) (s : HomQicSec b W) (l : Fin n) :
    ∃ x : Γ(X,W), ∀ p : HomQicAt O W, homQgcRes p.property.2 x =
      b.c i p.val p.property.1.1 (p.property.2.trans a) (s.val p) l := by
  let r (U : X.Opens) (hu : IsAffineOpen U) (e : U ≤ W) :=
    b.c i U hu (e.trans a) (s.val ⟨U,⟨hu,i,e.trans a⟩,e⟩) l
  suffices ∃ x : Γ(X,W), ∀ U hu (e : U ≤ W), homQgcRes e x = r U hu e from
    ⟨this.choose,fun p => this.choose_spec _ _ _⟩
  apply hom_qic_glue W r
  intro U V hu hv e h
  exact (b.res i U V hu hv (e.trans a) h _ _).mp
    (s.property ⟨U,⟨hu,i,e.trans a⟩,e⟩ ⟨V,⟨hv,i,h.trans (e.trans a)⟩,h.trans e⟩ h) l

def homQicIndex (a : W ≤ O i) (U : X.Opens) (hu : IsAffineOpen U)
    (e : U ≤ W) : HomQicAt O W := ⟨U,⟨hu,i,e.trans a⟩,e⟩

def homQicCoord (a : W ≤ O i) (s : HomQicSec b W) (l : Fin n) : Γ(X,W) :=
  (hom_qic_exists b a s l).choose

theorem hom_qic_coord (a : W ≤ O i) (s : HomQicSec b W) (l : Fin n)
    (p : HomQicAt O W) :
    homQgcRes p.property.2 (homQicCoord b a s l) =
      b.c i p.val p.property.1.1 (p.property.2.trans a) (s.val p) l :=
  (hom_qic_exists b a s l).choose_spec p

theorem hom_qic_at (a : W ≤ O i) (s : HomQicSec b W) (l : Fin n)
    (U : X.Opens) (hu : IsAffineOpen U) (e : U ≤ W) :
    homQgcRes e (homQicCoord b a s l) =
      b.c i U hu (e.trans a) (s.val (homQicIndex a U hu e)) l :=
  hom_qic_coord b a s l (homQicIndex a U hu e)

def homQicLocal (a : W ≤ O i) : HomQicSec b W ≃ₗ[Γ(X,W)] (Fin n → Γ(X,W)) where
  toFun := homQicCoord b a
  invFun r := ⟨fun p => (b.c i _ p.property.1.1 (p.property.2.trans a)).symm
    (fun l => homQgcRes p.property.2 (r l)),by
      intro p q e
      apply (b.res i _ _ p.property.1.1 q.property.1.1 (p.property.2.trans a) e _ _).mpr
      intro l
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hom_qgc_comp]⟩
  left_inv s := Subtype.ext (funext fun p => by
    exact (b.c i _ p.property.1.1 (p.property.2.trans a)).symm_apply_eq.mpr
      (funext fun l => hom_qic_coord b a s l p))
  right_inv r := by
    funext l
    apply hom_qic_test
    intro U hu e
    exact (hom_qic_coord b a _ l (homQicIndex a U hu e)).trans
      (congrFun (LinearEquiv.apply_symm_apply _ _) l)
  map_add' s t := by
    funext l
    apply hom_qic_test
    intro U hu e
    rw [Pi.add_apply, map_add, hom_qic_at b a _ l U hu e,
      hom_qic_at b a s l U hu e, hom_qic_at b a t l U hu e]
    let p := homQicIndex a U hu e
    change b.c i U hu (e.trans a) (s.val p + t.val p) l = _
    rw [map_add]
    rfl
  map_smul' r s := by
    funext l
    apply hom_qic_test
    intro U hu e
    change homQgcRes e (homQicCoord b a (r • s) l) = homQgcRes e (r * homQicCoord b a s l)
    rw [map_mul, hom_qic_at b a _ l U hu e,
      hom_qic_at b a s l U hu e, hom_qic_smul]
    change b.c i U hu (e.trans a) (homQgcRes e r • s.val (homQicIndex a U hu e)) l = _
    rw [map_smul]
    rfl

theorem hom_qic_nat (a : W ≤ O i) (e : V ≤ W) (s : HomQicSec b W) (l : Fin n) :
    homQgcRes e (homQicLocal b a s l) =
      homQicLocal b (e.trans a) (homQicRestrict b e s) l := by
  apply hom_qic_test
  intro U hu f
  rw [hom_qgc_comp]
  exact (hom_qic_at b a s l U hu (f.trans e)).trans
    (hom_qic_coord b (e.trans a) (homQicRestrict b e s) l (homQicIndex (e.trans a) U hu f)).symm

end BasisDescent

section Gluing
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {U V W : X.Opens}
variable {D : HomQicData O} {n : ℕ} (b : HomQicTriv D n) {i : I₄}
variable {J : Type u} (A : J → X.Opens) (s : ∀ j, HomQicSec b (A j))
  (hs : ∀ j k, homQicRestrict b (show A j ⊓ A k ≤ A j from inf_le_left) (s j) =
    homQicRestrict b inf_le_right (s k))

include hs in
theorem hom_qic_on_chart (a : W ≤ O i) (h : W ≤ iSup A) :
    ∃! x : HomQicSec b W, ∀ j (V : X.Opens) (e : V ≤ W) (f : V ≤ A j),
      homQicRestrict b e x = homQicRestrict b f (s j) := by
  have cov : W ≤ ⨆ j, W ⊓ A j := by rw [← inf_iSup_eq, inf_eq_left.mpr h]
  let r (j : J) := homQicLocal b (show W ⊓ A j ≤ O i from inf_le_left.trans a)
    (homQicRestrict b inf_le_right (s j))
  have H (l : Fin n) : ∃! y : Γ(X,W), ∀ j,
      homQgcRes (show W ⊓ A j ≤ W from inf_le_left) y = r j l := by
    refine X.sheaf.existsUnique_gluing' _ _ (fun _ => homOfLE inf_le_left) cov
      (fun j => r j l) ?_
    intro j k
    let Z := W ⊓ A j ⊓ (W ⊓ A k)
    have g : Z ≤ A j ⊓ A k := le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right)
    change homQgcRes (show Z ≤ W ⊓ A j from inf_le_left) (r j l) =
      homQgcRes inf_le_right (r k l)
    unfold r
    rw [hom_qic_nat, hom_qic_nat]
    exact congrArg (fun t => homQicLocal b (show Z ≤ O i from
      inf_le_left.trans (inf_le_left.trans a)) (homQicRestrict b g t) l) (hs j k)
  have H' := fun l => ExistsUnique.exists (H l)
  choose y hy using H'
  refine ⟨(homQicLocal b a).symm y, ?_, ?_⟩
  · intro j V e f
    apply (homQicLocal b (e.trans a)).injective
    funext l
    rw [← hom_qic_nat, LinearEquiv.apply_symm_apply]
    have E := congrArg (homQgcRes (le_inf e f)) (hy l j)
    unfold r at E
    rw [hom_qgc_comp, hom_qic_nat] at E
    exact E
  · intro t ht
    apply (homQicLocal b a).injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    apply (H l).unique _ (hy l)
    intro j
    rw [hom_qic_nat, ht j _ _ inf_le_right]

include hs in
theorem hom_qic_descent :
    ∃! t : HomQicSec b (iSup A), ∀ j, homQicRestrict b (le_iSup A j) t = s j := by
  have H (p : HomQicAt O (iSup A)) :=
    hom_qic_on_chart b A s hs p.property.1.2.choose_spec p.property.2
  let t (p : HomQicAt O (iSup A)) := (H p).choose
  have ht (p : HomQicAt O (iSup A)) := (H p).choose_spec.1
  let r (p : HomQicAt O (iSup A)) := (t p).val ⟨p.val,p.property.1,le_rfl⟩
  have hr : HomQicCompat D _ r := by
    intro p q e
    have eq : t q = homQicRestrict b e (t p) := by
      apply (H q).unique (ht q)
      intro j V f g
      exact ht p j V (f.trans e) g
    unfold r
    rw [eq]
    exact (t p).property ⟨p.val,p.property.1,le_rfl⟩ ⟨q.val,q.property.1,e⟩ e
  refine ⟨⟨r,hr⟩, ?_, ?_⟩
  · intro j
    apply Subtype.ext
    funext p
    exact congrArg (fun v => v.val ⟨p.val,p.property.1,le_rfl⟩)
      (ht (homQicIncl (le_iSup A j) p) j p.val le_rfl p.property.2)
  · intro u hu
    apply Subtype.ext
    funext p
    have eq : homQicRestrict b p.property.2 u = t p := by
      refine (H p).unique ?_ (ht p)
      intro j V f g
      rw [← hu j]
      rfl
    exact congrArg (fun v => v.val ⟨p.val,p.property.1,le_rfl⟩) eq

def homQicSheaf : X.Modules where
  val := homQicPre b
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (homQicPre b).presheaf).mpr
    intro J A s hs
    exact hom_qic_descent b A s hs

end Gluing

section Recognition
variable {X : Scheme.{u}} {O : I₄ → X.Opens} {D : HomQicData O} (b : HomQicTriv D 1)

def homQicLine : HomQidFrame O (homQicSheaf b) where
  coord _ W a := (homQicLocal b a).trans (LinearEquiv.funUnique (Fin 1) Γ(X,W) Γ(X,W))
  natural _ _ _ a h s := hom_qic_nat b a h s 0

theorem hom_qic_matches (T : HomQgcLaw O)
    (h : ∀ i j U hu (a : U ≤ O i) (f : U ≤ O j) s,
      b.c j U hu f s 0 = T.t U i j a f * b.c i U hu a s 0) :
    HomQidMatches T (homQicLine b) := by
  intro i j W a f s
  change homQicCoord b f s 0 = T.t W i j a f * homQicCoord b a s 0
  apply hom_qic_test
  intro U hu e
  rw [map_mul, hom_qic_at b f s 0 U hu e, hom_qic_at b a s 0 U hu e, T.res]
  exact h i j U hu _ _ _

/-- On a basis open the extended module has exactly the originally specified sections. -/
def homQicAffine {D : HomQicData O} {n : ℕ} (b : HomQicTriv D n) {i : I₄}
    {U : X.Opens} (a : U ≤ O i) (hu : IsAffineOpen U) :
    HomQicSec b U ≃ₗ[Γ(X,U)] D.F U :=
  (homQicLocal b a).trans (b.c i U hu a).symm

theorem hom_qic_affine {D : HomQicData O} {n : ℕ} (b : HomQicTriv D n) {i : I₄}
    {U : X.Opens} (a : U ≤ O i) (hu : IsAffineOpen U) (s : HomQicSec b U) :
    homQicAffine b a hu s = s.val (homQicIndex a U hu le_rfl) := by
  apply (b.c i U hu a).injective
  rw [homQicAffine, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext l
  exact (hom_qgc_id _).symm.trans (hom_qic_at b a s l U hu le_rfl)

end Recognition

/-! ## Affine opens in the product charts -/

section Charts

local instance homQicAlg (k : Type u) [Field k] (V : (homQpsX k).Opens) :
    Algebra k Γ(homQpsX k,V) :=
  (homQgcEval (V.ι ≫ homQpsStructure k)).toAlgebra

variable {k : Type u} [Field k] {U V : (homQpsX k).Opens} {i : I₄}

def homQicRes (h : V ≤ U) : Γ(homQpsX k,U) →ₐ[k] Γ(homQpsX k,V) where
  __ := homQgcRes h
  commutes' r := by
    change homQgcRes h (homQgcEval (U.ι ≫ homQpsStructure k) r) =
      homQgcEval (V.ι ≫ homQpsStructure k) r
    rw [hom_qgc_eval_res, ← Category.assoc, Scheme.homOfLE_ι]

def homQicValue (a : U ≤ homQgcOpen k i) : homQpgChart k i →ₐ[k] Γ(homQpsX k,U) where
  __ := homQgcValue a
  commutes' r := by
    change homQgcEval (homQgcLift a) (algebraMap k (homQpgChart k i) r) =
      homQgcEval (U.ι ≫ homQpsStructure k) r
    rw [hom_qgc_eval_map]
    change homQgcEval (homQgcLift a ≫ homQpsLocalBase k (homQpgChart k i)) r = _
    rw [← hom_qps_chart_base, ← Category.assoc, hom_qgc_lift]

/-- A morphism to a scheme has at most one lift through an open immersion. -/
theorem hom_qic_unique {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    (f g : S →ₐ[R] T) : f = g := by
  have e : CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom f.toRingHom =
      CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom g.toRingHom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => (f.commutes r).trans (g.commutes r).symm
  have e' := congrArg Spec.map e
  rw [Spec.map_comp, Spec.map_comp, cancel_mono, Spec.map_injective.eq_iff] at e'
  exact AlgHom.ext fun s => CategoryTheory.congr_fun e' s

/-- An affine open immersion is formally étale. A square-zero thickening has the same
    points, so the structure map still has image in the open and admits a unique lift. -/
theorem hom_qic_etale (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R S)))] :
    Algebra.FormallyEtale R S := by
  constructor
  intro T _ _ I hI
  refine ⟨fun f g _ => hom_qic_unique f g, ?_⟩
  intro f
  have hn : I ≤ nilradical T := by
    intro t ht
    exact mem_nilradical.mpr ⟨2, by simpa [hI] using Ideal.pow_mem_pow ht 2⟩
  let j := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let g := Spec.map (CommRingCat.ofHom f.toRingHom)
  have e : q ≫ p = g ≫ j := by
    unfold q p g j
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => (f.commutes r).symm
  have h : Set.range p.base ⊆ Set.range j.base := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hn).2 x
    change q.base y = x at hy
    refine ⟨g.base y, ?_⟩
    rw [← hy]
    change (g ≫ j).base y = (q ≫ p).base y
    rw [e]
  let l := IsOpenImmersion.lift j p h
  have hl : CommRingCat.ofHom (algebraMap R S) ≫ Spec.preimage l =
      CommRingCat.ofHom (algebraMap R T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact IsOpenImmersion.lift_fac j p h
  let a : S →ₐ[R] T :=
    { __ := (Spec.preimage l).hom
      commutes' := fun r => CategoryTheory.congr_fun hl r }
  exact ⟨a, hom_qic_unique _ _⟩

theorem hom_qic_open (a : U ≤ homQgcOpen k i) (hU : IsAffineOpen U) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (homQgcValue a))) := by
  letI : IsAffine U.toScheme := hU
  letI : IsOpenImmersion (homQgcLift a) := by unfold homQgcLift; infer_instance
  change IsOpenImmersion (Spec.map ((Scheme.ΓSpecIso (.of (homQpgChart k i))).inv ≫
    (homQgcLift a).appTop ≫ U.topIso.hom))
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, ← Scheme.isoSpec_Spec_inv,
    Scheme.isoSpec_inv_naturality]
  infer_instance

/-- The coordinate differentials remain an ordered basis on every affine subopen
    of the chart, by base change along its formally étale restriction. -/
theorem hom_qic_basis (a : U ≤ homQgcOpen k i) (hU : IsAffineOpen U) :
    ∃ b : Basis (Fin 2) Γ(homQpsX k,U) (Ω[↥Γ(homQpsX k,U)⁄k]),
      ⇑b = ![KaehlerDifferential.D k _ (homQgcValue a (homQscU k i)),
        KaehlerDifferential.D k _ (homQgcValue a (homQscV k i))] := by
  letI : Algebra (homQpgChart k i) Γ(homQpsX k,U) := (homQgcValue a).toAlgebra
  letI : IsScalarTower k (homQpgChart k i) Γ(homQpsX k,U) :=
    IsScalarTower.of_algebraMap_eq fun r => ((homQicValue a).commutes r).symm
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (homQpgChart k i) Γ(homQpsX k,U)))) := hom_qic_open a hU
  letI := hom_qic_etale (homQpgChart k i) Γ(homQpsX k,U)
  obtain ⟨b, hb⟩ := hom_qcs_basis k i
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
    k (homQpgChart k i) Γ(homQpsX k,U)
  refine ⟨(b.baseChange Γ(homQpsX k,U)).map e, funext fun j => ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, hb, ← LinearEquiv.eq_symm_apply]
  symm
  fin_cases j
  · exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      k (homQpgChart k i) Γ(homQpsX k,U) (homQscU k i)
  · exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
      k (homQpgChart k i) Γ(homQpsX k,U) (homQscV k i)

end Charts

attribute [local instance] homQicAlg

section Differentials

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]

/-- Pullback of differentials along the restriction of functions. -/
def homQicDiffRes (f : A →ₐ[k] B) : Ω[A⁄k] →ₛₗ[f.toRingHom] Ω[B⁄k] := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  let d := KaehlerDifferential.map k k A B
  exact
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun r x => (d.map_smul r x).trans (IsScalarTower.algebraMap_smul B r (d x)).symm }

theorem hom_qic_diff_res (f : A →ₐ[k] B) (x : A) :
    homQicDiffRes f (KaehlerDifferential.D k A x) = KaehlerDifferential.D k B (f x) := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  exact KaehlerDifferential.map_D k k A B x

theorem hom_qic_coord_iff {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module B N] {n : ℕ} {f : A →+* B} (g : M →ₛₗ[f] N)
    (b : Basis (Fin n) A M) (c : Basis (Fin n) B N) (hc : ∀ i, g (b i) = c i) (s : M) (t : N) :
    g s = t ↔ ∀ l, f (b.equivFun s l) = c.equivFun t l := by
  have e : g s = c.equivFun.symm (fun l => f (b.equivFun s l)) := by
    rw [c.equivFun_symm_apply, ← b.sum_equivFun s, map_sum]
    simp only [map_smulₛₗ, hc, b.sum_equivFun]
  rw [e, LinearEquiv.symm_apply_eq, funext_iff]

/-- The restriction relation uses the canonical map on Kähler differentials. -/
def homQicDiffData (k : Type u) [Field k] : HomQicData (homQgcOpen k) where
  F U := ModuleCat.of Γ(homQpsX k,U) (Ω[↥Γ(homQpsX k,U)⁄k])
  rel h s t := homQicDiffRes (homQicRes h) s = t

def homQicDiffTriv (k : Type u) [Field k] : HomQicTriv (homQicDiffData k) 2 where
  c _ _ hu a := (hom_qic_basis a hu).choose.equivFun
  res i U V hu hv a h s t := by
    refine hom_qic_coord_iff (homQicDiffRes (homQicRes h))
      (hom_qic_basis a hu).choose (hom_qic_basis (h.trans a) hv).choose ?_ s t
    intro l
    rw [(hom_qic_basis a hu).choose_spec, (hom_qic_basis (h.trans a) hv).choose_spec]
    fin_cases l
    · exact (hom_qic_diff_res (homQicRes h) _).trans
        (congrArg (KaehlerDifferential.D k _) (hom_qgc_value_res a h (homQscU k i)))
    · exact (hom_qic_diff_res (homQicRes h) _).trans
        (congrArg (KaehlerDifferential.D k _) (hom_qgc_value_res a h (homQscV k i)))

end Differentials

section Determinant

variable {k : Type u} [Field k] {U V : (homQpsX k).Opens} {i : I₄}

/-- The ordered differential frame of the determinant, on a subordinate affine open. -/
def homQicFrame (a : U ≤ homQgcOpen k i) (hu : IsAffineOpen U) :
    HomQcsLine k Γ(homQpsX k,U) :=
  homQcsTop (hom_qic_basis a hu).choose

theorem hom_qic_frame (a : U ≤ homQgcOpen k i) (hu : IsAffineOpen U) :
    homQicFrame a hu 1 =
      homQcsWedge k (homQgcValue a (homQscU k i)) (homQgcValue a (homQscV k i)) :=
  hom_qcs_wedge_basis k _ _ _ (hom_qic_basis a hu).choose_spec

theorem hom_qic_res_smul {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (r : A) (x : HomQcsDet k A) :
    homQcsRes k f (r • x) = f r • homQcsRes k f x := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  unfold homQcsRes
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul B r _).symm

theorem hom_qic_mul_one {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : R ≃ₗ[R] M) (r : R) : b r = r • b 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

theorem hom_qic_frame_res (a : U ≤ homQgcOpen k i) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (h : V ≤ U) (r : Γ(homQpsX k,U)) :
    homQcsRes k (homQicRes h) (homQicFrame a hu r) =
      homQicFrame (h.trans a) hv (homQgcRes h r) := by
  rw [hom_qic_mul_one (homQicFrame a hu) r, hom_qic_mul_one (homQicFrame (h.trans a) hv),
    hom_qic_res_smul, hom_qic_frame, hom_qic_frame, hom_qcs_res]
  change homQgcRes h r • homQcsWedge k (homQgcRes h (homQgcValue a (homQscU k i)))
    (homQgcRes h (homQgcValue a (homQscV k i))) = _
  rw [hom_qgc_value_res, hom_qgc_value_res]

/-- Restriction on the exterior square is induced by restriction on differentials. -/
def homQicDetData (k : Type u) [Field k] : HomQicData (homQgcOpen k) where
  F U := ModuleCat.of Γ(homQpsX k,U) (HomQcsDet k Γ(homQpsX k,U))
  rel h s t := homQcsRes k (homQicRes h) s = t

def homQicDetTriv (k : Type u) [Field k] : HomQicTriv (homQicDetData k) 1 where
  c _ U hu a := (homQicFrame a hu).symm.trans
    (LinearEquiv.funUnique (Fin 1) Γ(homQpsX k,U) Γ(homQpsX k,U)).symm
  res i U V hu hv a h s t := by
    change homQcsRes k (homQicRes h) s = t ↔
      ∀ _ : Fin 1, homQgcRes h ((homQicFrame a hu).symm s) = (homQicFrame (h.trans a) hv).symm t
    obtain ⟨r,rfl⟩ := (homQicFrame a hu).surjective s
    rw [hom_qic_frame_res a hu hv, LinearEquiv.symm_apply_apply, ← LinearEquiv.eq_symm_apply]
    exact ⟨fun e _ => e, fun e => e 0⟩

theorem hom_qic_det_coord (a : U ≤ homQgcOpen k i) (hu : IsAffineOpen U)
    (s : HomQcsDet k Γ(homQpsX k,U)) (l : Fin 1) :
    (homQicDetTriv k).c i U hu a s l = (homQicFrame a hu).symm s := rfl

/-- In the dual line, the coefficient of a functional is its value on the generator. -/
def homQicDualCoord {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (b : R ≃ₗ[R] M) : Dual R M ≃ₗ[R] R where
  toFun s := s (b 1)
  invFun r := r • b.symm.toLinearMap
  left_inv s := (hom_qcs_dual_frame b s).symm
  right_inv r := by
    change r * b.symm (b 1) = r
    rw [LinearEquiv.symm_apply_apply, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hom_qic_dual_iff {A B M N : Type u} [CommRing A] [CommRing B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (f : A →+* B) (g : M → N) (b : A ≃ₗ[A] M) (c : B ≃ₗ[B] N)
    (e : ∀ r, g (b r) = c (f r)) (s : Dual A M) (t : Dual B N) :
    (∀ x, f (s x) = t (g x)) ↔ ∀ _ : Fin 1, f (s (b 1)) = t (c 1) := by
  constructor
  · intro h _
    simpa only [e, map_one] using h (b 1)
  · intro h x
    obtain ⟨r,rfl⟩ := b.surjective x
    rw [e, hom_qic_mul_one b r, hom_qic_mul_one c (f r), s.map_smul, t.map_smul,
      smul_eq_mul, smul_eq_mul, map_mul, h 0]

/-- The relation is compatibility of the evaluation pairing on every determinant section. -/
def homQicAntiData (k : Type u) [Field k] : HomQicData (homQgcOpen k) where
  F U := ModuleCat.of Γ(homQpsX k,U) (Dual Γ(homQpsX k,U) (HomQcsDet k Γ(homQpsX k,U)))
  rel h s t := ∀ x, homQgcRes h (s x) = t (homQcsRes k (homQicRes h) x)

def homQicAntiTriv (k : Type u) [Field k] : HomQicTriv (homQicAntiData k) 1 where
  c _ U hu a := (homQicDualCoord (homQicFrame a hu)).trans
    (LinearEquiv.funUnique (Fin 1) Γ(homQpsX k,U) Γ(homQpsX k,U)).symm
  res _ _ _ hu hv a h s t :=
    hom_qic_dual_iff (homQgcRes h) (homQcsRes k (homQicRes h)) (homQicFrame a hu)
      (homQicFrame (h.trans a) hv) (hom_qic_frame_res a hu hv h) s t

theorem hom_qic_anti_coord (a : U ≤ homQgcOpen k i) (hu : IsAffineOpen U)
    (s : Dual Γ(homQpsX k,U) (HomQcsDet k Γ(homQpsX k,U))) (l : Fin 1) :
    (homQicAntiTriv k).c i U hu a s l = s (homQicFrame a hu 1) := rfl

end Determinant

section Jacobian
variable {k : Type u} [Field k] {U : (homQpsX k).Opens} {i j : I₄}

/-- Pull the signed reciprocal-square formula back through the actual overlap. -/
theorem hom_qic_jac (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j)
    (hu : IsAffineOpen U) :
    homQicFrame b hu 1 = (homQgcJacob k).t U i j a b • homQicFrame a hu 1 := by
  obtain ⟨f,hl,hr⟩ := hom_qgc_pair_value a b
  let g : homQpgOverlap k i j →ₐ[k] Γ(homQpsX k,U) :=
    { __ := f
      commutes' := fun r => by
        rw [← (homQcsL k i j).commutes]
        refine (hl _).trans ?_
        exact (homQicValue a).commutes r }
  have E := hom_qcs_regular_change k i j
  rw [homQcsScale, hom_qcs_frame, hom_qcs_frame, hom_qcs_res, hom_qcs_res] at E
  replace E := congrArg (homQcsRes k g) E
  rw [hom_qic_res_smul, hom_qcs_res, hom_qcs_res] at E
  have L (x) : g (homQcsL k i j x) = homQgcValue a x := hl x
  have R (x) : g (homQcsR k i j x) = homQgcValue b x := hr x
  rw [L,L,R,R] at E
  rw [hom_qic_frame, hom_qic_frame, hom_qgc_jacobian a b f hr]
  exact E

theorem hom_qic_dual_change (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j)
    (hu : IsAffineOpen U) (s : Dual Γ(homQpsX k,U) (HomQcsDet k Γ(homQpsX k,U))) :
    (homQicAntiTriv k).c j U hu b s 0 =
      (homQgcJacob k).t U i j a b * (homQicAntiTriv k).c i U hu a s 0 := by
  rw [hom_qic_anti_coord, hom_qic_anti_coord, hom_qic_jac a b hu, map_smul, smul_eq_mul]

theorem hom_qic_top_change (a : U ≤ homQgcOpen k i) (b : U ≤ homQgcOpen k j)
    (hu : IsAffineOpen U) (s : HomQcsDet k Γ(homQpsX k,U)) :
    (homQicDetTriv k).c j U hu b s 0 =
      (homQgcDual (homQgcJacob k)).t U i j a b * (homQicDetTriv k).c i U hu a s 0 := by
  change (homQicFrame b hu).symm s =
    (homQgcJacob k).t U j i b a * (homQicFrame a hu).symm s
  apply (homQicFrame b hu).injective
  rw [LinearEquiv.apply_symm_apply, mul_comm, ← smul_eq_mul, map_smul,
    hom_qic_mul_one (homQicFrame b hu), ← hom_qic_jac b a hu,
    ← hom_qic_mul_one, LinearEquiv.apply_symm_apply]

end Jacobian

section Identification
variable (k : Type u) [Field k]

/-- Intrinsic relative forms, their determinant and its dual, extended from the affine basis. -/
def homQicOmegaOne : (homQpsX k).Modules := homQicSheaf (homQicDiffTriv k)
def homQicOmega : (homQpsX k).Modules := homQicSheaf (homQicDetTriv k)
def homQicAnti : (homQpsX k).Modules := homQicSheaf (homQicAntiTriv k)

def homQicOmegaFrame : HomQidFrame (homQgcOpen k) (homQicOmega k) :=
  homQicLine (homQicDetTriv k)

def homQicAntiFrame : HomQidFrame (homQgcOpen k) (homQicAnti k) :=
  homQicLine (homQicAntiTriv k)

theorem hom_qic_omega_matches :
    HomQidMatches (homQgcDual (homQgcJacob k)) (homQicOmegaFrame k) :=
  hom_qic_matches _ _ fun _ _ _ hu a b s => hom_qic_top_change a b hu s

theorem hom_qic_anti_matches : HomQidMatches (homQgcJacob k) (homQicAntiFrame k) :=
  hom_qic_matches _ _ fun _ _ _ hu a b s => hom_qic_dual_change a b hu s

def homQicOmegaIso : homQicOmega k ≅ homQgcOmega k :=
  homQidIso _ (hom_qic_omega_matches k) (hom_qgc_cover k)

def homQicAntiIso : homQicAnti k ≅ homQgcAnti k :=
  homQidIso _ (hom_qic_anti_matches k) (hom_qgc_cover k)

variable {K L : Type u} [Field K] [Field L] {i : I₄} (x : Spec (.of K) ⟶ homQpsX k)

theorem hom_qic_universal {N : Type u} [AddCommGroup N] [Module K N]
    (a : HomQihOn x (homQgcOpen k i)) (f : HomQiuGerms (homQicAnti k) x N) :
    ∃! g : HomQihAnti k x →ₗ[K] N, ∀ W (b : HomQihOn x W) (s : (homQicAnti k).val.obj (op W)),
      g (homQihSection (homQgcJacob k) x a b (homQiuApply (homQgcJacob k)
        (homQicAntiIso k) W s)) = f.app W b s :=
  hom_qiu_universal _ _ _ a f

theorem hom_qic_extension (r : K →+* L) (a : HomQihOn x (homQgcOpen k i))
    {W : (homQpsX k).Opens} (b : HomQihOn x W) (s : (homQicAnti k).val.obj (op W)) :
    homQihExtension (homQgcJacob k) x r a
      (homQihSection (homQgcJacob k) x a b (homQiuApply (homQgcJacob k) (homQicAntiIso k) W s)) =
    homQihSection (homQgcJacob k) _ (hom_qih_extension_on x r a) (hom_qih_extension_on x r b)
      (homQiuApply (homQgcJacob k) (homQicAntiIso k) W s) :=
  hom_qih_extension_section _ _ _ _ _ _

end Identification

section Extension
attribute [local instance] SMulCommClass.of_commMonoid
variable (k K A B : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
    [IsScalarTower k K B] [IsScalarTower k A B]

/-- Scalar extension of two-forms, allowing the ground field to change. -/
def homQicExtend (z : HomQcsDet k A) : HomQcsDet K B := by
  let w := exteriorPower.ιMulti B 2 (M := Ω[B⁄K])
  let v : (Ω[B⁄K]) [⋀^Fin 2]→ₗ[A] HomQcsDet K B :=
    { toMultilinearMap := w.toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := fun m _ _ h hij => w.map_eq_zero_of_eq m h hij }
  exact exteriorPower.alternatingMapLinearEquiv
    (v.compLinearMap (KaehlerDifferential.map k K A B)) z

theorem hom_qic_extend (x y : A) (t : A) :
    homQicExtend k K A B (t • homQcsWedge k x y) =
      algebraMap A B t • homQcsWedge K (algebraMap A B x) (algebraMap A B y) := by
  rw [homQicExtend, map_smul, IsScalarTower.algebraMap_smul B, homQcsWedge,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  congr 1
  change exteriorPower.ιMulti B 2 ((KaehlerDifferential.map k K A B) ∘
    ![KaehlerDifferential.D k A x, KaehlerDifferential.D k A y]) = _
  unfold homQcsWedge
  congr 1
  funext a
  fin_cases a <;> exact KaehlerDifferential.map_D k K A B _

theorem hom_qic_tensor [Algebra.IsPushout k K A B] (x : A) :
    KaehlerDifferential.tensorKaehlerEquiv k K A B
      ((1 : K) ⊗ₜ[k] KaehlerDifferential.D k A x) =
      KaehlerDifferential.D K B (algebraMap A B x) := by
  rw [KaehlerDifferential.tensorKaehlerEquiv_tmul, one_smul, KaehlerDifferential.map_D]
end Extension

open Matrix

section ProjectiveAction
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

def homQicLinear (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (x : A) :=
  algebraMap K A (g.1 c d) + algebraMap K A (g.1 (1-c) d) * x

def homQicSlope (c d : Fin 2) (r : A) :=
  algebraMap K A ((homQccSign K c : K) * (homQccSign K d : K)) * r ^ 2

theorem hom_qic_linear (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (x : A) :
    KaehlerDifferential.D K A (homQicLinear c d g x) =
      algebraMap K A (g.1 (1-c) d) • KaehlerDifferential.D K A x := by
  rw [homQicLinear, map_add, Derivation.leibniz, Derivation.map_algebraMap,
    Derivation.map_algebraMap, smul_zero, add_zero, zero_add]

/-- Algebraic differentiation on the source where the target denominator has inverse r. -/
theorem hom_qic_mobius (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K) (x r : A)
    (h : homQicLinear c d g x * r = 1) :
    KaehlerDifferential.D K A (homQicLinear c (1-d) g x * r) =
      homQicSlope (K := K) c d r • KaehlerDifferential.D K A x := by
  rw [Derivation.leibniz, hom_qcs_inverse_derivative K h, hom_qic_linear, hom_qic_linear,
    smul_smul, smul_smul, smul_smul, ← add_smul, homQicSlope, ← hom_qsm_minor c d g,
    map_sub, map_mul, map_mul]
  congr 1
  unfold homQicLinear at *
  linear_combination -algebraMap K A (g.1 (1-c) (1-d)) * r * h

theorem hom_qic_wedge_action (i j : I₄) (g : SpecialLinearGroup (Fin 2) K) (x y r t : A)
    (h : homQicLinear i.1 j.1 g x * r = 1) (e : homQicLinear i.2 j.2 g y * t = 1) :
    homQcsWedge K (homQicLinear i.1 (1-j.1) g x * r) (homQicLinear i.2 (1-j.2) g y * t) =
      (homQicSlope (K := K) i.1 j.1 r * homQicSlope (K := K) i.2 j.2 t) • homQcsWedge K x y :=
  hom_qcs_wedge_smul K _ _ (hom_qic_mobius _ _ g x r h) (hom_qic_mobius _ _ g y t e)

theorem hom_qic_slope_value (c d : Fin 2) (g : SpecialLinearGroup (Fin 2) K)
    {p : Fin 2 → K} (hp : p c ≠ 0) (hg : (p ᵥ* g.1) d ≠ 0)
    (x r : A) (h : homQicLinear c d g x * r = 1) (f : A →ₐ[K] K)
    (e : f x = p (1-c) / p c) :
    f (homQicSlope (K := K) c d r) = homQsmSlope c d g p := by
  have H := congrArg f h
  rw [homQicLinear, map_mul, map_add, map_mul, f.commutes, f.commutes, e, map_one] at H
  change homQsmLinear c d g (p (1-c) / p c) * f r = 1 at H
  rw [hom_qsm_linear _ _ _ hp] at H
  have hr : f r = p c / (p ᵥ* g.1) d := by
    apply mul_left_cancel₀ (div_ne_zero hg hp)
    rw [H, div_mul_div_cancel₀ hp, div_self hg]
  rw [homQicSlope, map_mul, f.commutes, map_pow, hr]
  rfl
end ProjectiveAction

section JacobianEvaluation
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
variable {p q : Fin 2 → K} {i j : I₄}

/-- Specialization of the universal wedge multiplier is the forward multiplier of #78. -/
theorem hom_qic_multiplier (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (x y r t : A) (h : homQicLinear i.1 j.1 g x * r = 1) (e : homQicLinear i.2 j.2 g y * t = 1)
    (f : A →ₐ[K] K) (hx : f x = p (1-i.1) / p i.1) (hy : f y = q (1-i.2) / q i.2) :
    f (homQicSlope (K := K) i.1 j.1 r * homQicSlope (K := K) i.2 j.2 t) =
      homQsmJac i j g p q := by
  rw [map_mul, hom_qic_slope_value _ _ g hi.1 hj.1 x r h f hx,
    hom_qic_slope_value _ _ g hi.2 hj.2 y t e f hy]
  rfl
end JacobianEvaluation

section Naturality
variable {k : Type u} [Field k] {W V : (homQpsX k).Opens}

/-- The differential of a section on an arbitrary open, evaluated on the affine basis. -/
def homQicD (r : Γ(homQpsX k,W)) : HomQicSec (homQicDiffTriv k) W :=
  ⟨fun p => KaehlerDifferential.D k Γ(homQpsX k,p.val) (homQgcRes p.property.2 r), by
    intro p q h
    refine (hom_qic_diff_res (homQicRes h) (homQgcRes p.property.2 r)).trans ?_
    exact congrArg (KaehlerDifferential.D k Γ(homQpsX k,q.val)) (hom_qgc_comp h p.property.2 r)⟩

theorem hom_qic_d_res (h : V ≤ W) (r : Γ(homQpsX k,W)) :
    homQicRestrict (homQicDiffTriv k) h (homQicD r) = homQicD (homQgcRes h r) :=
  Subtype.ext (funext fun p => congrArg (KaehlerDifferential.D k Γ(homQpsX k,p.val))
    (hom_qgc_comp p.property.2 h r).symm)

theorem hom_qic_d_add (x y : Γ(homQpsX k,W)) : homQicD (x+y) = homQicD x + homQicD y := by
  apply Subtype.ext
  funext p
  change KaehlerDifferential.D k Γ(homQpsX k,p.val) (homQgcRes p.property.2 (x+y)) = _
  rw [map_add, map_add]
  rfl

theorem hom_qic_d_const (W : (homQpsX k).Opens) (c : k) :
    homQicD (algebraMap k Γ(homQpsX k,W) c) = 0 := by
  apply Subtype.ext
  funext p
  change KaehlerDifferential.D k Γ(homQpsX k,p.val)
    (homQicRes p.property.2 (algebraMap k Γ(homQpsX k,W) c)) = 0
  rw [AlgHom.commutes, Derivation.map_algebraMap]

theorem hom_qic_d_mul (x y : Γ(homQpsX k,W)) :
    homQicD (x*y) = x • homQicD y + y • homQicD x := by
  apply Subtype.ext
  funext p
  change KaehlerDifferential.D k Γ(homQpsX k,p.val) (homQgcRes p.property.2 (x*y)) = _
  rw [map_mul, Derivation.leibniz]
  rfl

variable (k) {K L : Type u} [Field K] [Field L] {i j : I₄}
    (x : Spec (.of K) ⟶ homQpsX k)

theorem hom_qic_baseChange (r : K →+* L) (a : HomQihOn x (homQgcOpen k i)) (c : L)
    (b : HomQihOn x W) (s : (homQicAnti k).val.obj (op W)) :
    letI := r.toAlgebra
    homQihBaseChange (homQgcJacob k) x r a
      (c ⊗ₜ[K] homQihSection (homQgcJacob k) x a b (homQiuApply (homQgcJacob k) (homQicAntiIso k) W s)) =
    c • homQihSection (homQgcJacob k) _ (hom_qih_extension_on x r a) (hom_qih_extension_on x r b)
      (homQiuApply (homQgcJacob k) (homQicAntiIso k) W s) := by
  letI := r.toAlgebra
  rw [hom_qih_baseChange, hom_qic_extension]

theorem hom_qic_act [Algebra k K] {A : Type u} [CommRing A] [Algebra K A]
    {p q : Fin 2 → K} (g : SpecialLinearGroup (Fin 2) K)
    (hi : HomQpgOn i p q) (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1))
    (u v r t : A) (h : homQicLinear i.1 j.1 g u * r = 1) (e : homQicLinear i.2 j.2 g v * t = 1)
    (f : A →ₐ[K] K) (hu : f u = p (1-i.1) / p i.1) (hv : f v = q (1-i.2) / q i.2)
    (y : Spec (.of K) ⟶ homQpsX k) (hx : x = homQsmPoint k hi) (hy : y = homQsmPoint k hj)
    (z : HomQihAnti k x) :
    homQihFrame k hj hy (homQihAct k g hi hj hx hy z) =
      f (homQicSlope (K := K) i.1 j.1 r * homQicSlope (K := K) i.2 j.2 t) *
        homQihFrame k hi hx z := by
  rw [hom_qih_act, hom_qic_multiplier g hi hj u v r t h e f hu hv]
end Naturality

end
end Manin
