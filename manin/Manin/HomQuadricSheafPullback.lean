import Manin.HomQuadricGlobalAction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

/-!
# The sheaf pullback of the equivariant lines on the split quadric

The inverse image of opens and the structure morphism of a scheme map give
Mathlib's pushforward of module sheaves. We prove the universal property
of the framed construction against *every* module sheaf on the test scheme.
This identifies the comparison uniquely by its effect on the adjunction unit.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2
local notation "SL" => Matrix.SpecialLinearGroup (Fin 2)

section Sites
variable {T X S : Scheme.{u}} (x : T ⟶ X)

/-- The map of ring sheaves on the open sites. -/
def homQspRings : X.ringCatSheaf ⟶
    ((Opens.map x.base).sheafPushforwardContinuous RingCat.{u} _ _).obj T.ringCatSheaf :=
  ⟨whiskerRight x.c (forget₂ CommRingCat RingCat)⟩

def homQspPush : T.Modules ⥤ X.Modules := SheafOfModules.pushforward.{u} (homQspRings x)

attribute [local instance] Types.instFunLike Types.instConcreteCategory

local instance homQspRight : (SheafOfModules.pushforward.{u} (homQspRings x)).IsRightAdjoint :=
  SheafOfModules.instIsRightAdjointPushforward _

def homQspPull : X.Modules ⥤ T.Modules := SheafOfModules.pullback.{u} (homQspRings x)

def homQspAdj : homQspPull x ⊣ homQspPush x :=
  SheafOfModules.pullbackPushforwardAdjunction (homQspRings x)

variable {M : X.Modules} {N : T.Modules} {U U' : X.Opens} {V W : T.Opens}

/-- Apply the adjoint-side morphism, then restrict on the test scheme. -/
def homQspEval (f : M ⟶ (homQspPush x).obj N) (e : V ≤ x ⁻¹ᵁ U)
    (s : M.val.obj (op U)) : N.val.obj (op V) :=
  homQidMap N e (f.val.app (op U) s)

theorem hom_qsp_eval_res (f : M ⟶ (homQspPush x).obj N) (e : V ≤ x ⁻¹ᵁ U)
    (h : W ≤ V) (s : M.val.obj (op U)) :
    homQidMap N h (homQspEval x f e s) = homQspEval x f (h.trans e) s :=
  hom_qid_comp N e h _

theorem hom_qsp_eval_map (f : M ⟶ (homQspPush x).obj N) (e : V ≤ x ⁻¹ᵁ U)
    (a : U' ≤ U) (b : V ≤ x ⁻¹ᵁ U') (s : M.val.obj (op U)) :
    homQspEval x f b (homQidMap M a s) = homQspEval x f e s := by
  let p := ((Opens.map x.base).map (homOfLE a)).le
  have h : f.val.app (op U') (homQidMap M a s) = homQidMap N p (f.val.app (op U) s) :=
    PresheafOfModules.naturality_apply f.val (homOfLE a).op s
  exact (congrArg (homQidMap N b) h).trans (hom_qid_comp N p b _)

theorem hom_qsp_res_smul (N : T.Modules) (h : W ≤ V) (r : Γ(T,V)) (s : N.val.obj (op V)) :
    homQidMap N h (r • s) = homQgcRes h r • homQidMap N h s :=
  N.val.map_smul (homOfLE h).op r s

theorem hom_qsp_eval_smul (f : M ⟶ (homQspPush x).obj N) (e : V ≤ x ⁻¹ᵁ U)
    (r : Γ(X,U)) (s : M.val.obj (op U)) :
    homQspEval x f e (r • s) = x.appLE U V e r • homQspEval x f e s := by
  let t : N.val.obj (op (x ⁻¹ᵁ U)) := f.val.app (op U) s
  have h : f.val.app (op U) (r • s) = x.app U r • t :=
    map_smul (f.val.app (op U)).hom r s
  exact (congrArg (homQidMap N e) h).trans (hom_qsp_res_smul N e (x.app U r) _)

end Sites

section Descent
variable {T X : Scheme.{u}} {O : I₄ → X.Opens} {M : X.Modules} {N : T.Modules}
  (x : T ⟶ X) {L : HomQgcLaw O} (F : HomQidFrame O M) (hF : HomQidMatches L F)
  (hO : iSup O = ⊤) {i j : I₄} {U : X.Opens} {V W : T.Opens}

theorem hom_qsp_cover (hO : iSup O = ⊤) : (⨆ i, x ⁻¹ᵁ O i) = ⊤ := by
  apply top_unique
  intro t _
  have ht : x.base t ∈ iSup O := by rw [hO]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ht
  exact Opens.mem_iSup.mpr ⟨i,hi⟩

/-- The source frame, used only on its own open. -/
def homQspGen (i : I₄) := (F.coord i (O i) le_rfl).symm 1

theorem hom_qsp_gen (a : U ≤ O i) (s : M.val.obj (op U)) :
    F.coord i U a s • homQidMap M a (homQspGen F i) = s := by
  apply (F.coord i U a).injective
  rw [map_smul, hom_qid_nat F i le_rfl, homQspGen, LinearEquiv.apply_symm_apply,
    map_one, smul_eq_mul, mul_one]

variable (f : M ⟶ (homQspPush x).obj N)

include hF in
theorem hom_qsp_change (a : V ≤ x ⁻¹ᵁ O i) (b : V ≤ x ⁻¹ᵁ O j) :
    (homQgaPullLaw x L).t V i j a b • homQspEval x f b (homQspGen F j) =
      homQspEval x f a (homQspGen F i) := by
  let W := O i ⊓ O j
  have d : V ≤ x ⁻¹ᵁ W := le_inf a b
  have c : W ≤ O i := inf_le_left
  have e : W ≤ O j := inf_le_right
  have h := hom_qsp_gen F e (homQidMap M c (homQspGen F i))
  rw [hF i j W c e, hom_qid_nat F i le_rfl, homQspGen,
    LinearEquiv.apply_symm_apply, map_one, mul_one] at h
  rw [← hom_qsp_eval_map x f b e d, ← hom_qsp_eval_map x f a c d,
    ← hom_qga_pull_law x L d c e, ← hom_qsp_eval_smul, h]
  rfl

/-- All local descriptions of the image in the arbitrary target sheaf. -/
def HomQspImage (s : HomQgcSec (homQgaPullLaw x L) V) (t : N.val.obj (op V)) : Prop :=
  ∀ (W : T.Opens) (h : W ≤ V) (i : I₄) (a : W ≤ x ⁻¹ᵁ O i),
    homQidMap N h t = homQgcRes (le_inf h a) (s.val i) • homQspEval x f a (homQspGen F i)

include hF hO in
theorem hom_qsp_descend (s : HomQgcSec (homQgaPullLaw x L) V) :
    ∃! t, HomQspImage x F f s t := by
  let D (i : I₄) := V ⊓ x ⁻¹ᵁ O i
  let z (i : I₄) : N.val.obj (op (D i)) :=
    s.val i • homQspEval x f inf_le_right (homQspGen F i)
  have hc := hom_qgc_union (hom_qsp_cover x hO) V
  have hz : TopCat.Presheaf.IsCompatible (homQidAb N).val D z := by
    intro i j
    let W := D i ⊓ D j
    have a : W ≤ x ⁻¹ᵁ O i := inf_le_left.trans inf_le_right
    have b : W ≤ x ⁻¹ᵁ O j := inf_le_right.trans inf_le_right
    have h : W ≤ V := inf_le_left.trans inf_le_left
    change homQidMap N (show W ≤ D i from inf_le_left) (z i) = homQidMap N inf_le_right (z j)
    unfold z
    rw [hom_qsp_res_smul, hom_qsp_res_smul, hom_qsp_eval_res, hom_qsp_eval_res,
      s.property W h i j a b, mul_comm, mul_smul, hom_qsp_change x F hF f a b]
  obtain ⟨t,ht,_⟩ := (homQidAb N).existsUnique_gluing' D V (fun _ => homOfLE inf_le_left) hc z hz
  have ht' (W : T.Opens) (h : W ≤ V) (i : I₄) (a : W ≤ x ⁻¹ᵁ O i) :
      homQidMap N h t = homQgcRes (le_inf h a) (s.val i) • homQspEval x f a (homQspGen F i) := by
    have hi : homQidMap N (show D i ≤ V from inf_le_left) t = z i := ht i
    have he := congrArg (homQidMap N (le_inf h a)) hi
    unfold z at he
    rw [hom_qid_comp, hom_qsp_res_smul, hom_qsp_eval_res] at he
    exact he
  refine ⟨t, ht', fun u hu => ?_⟩
  apply (homQidAb N).eq_of_locally_eq' D V (fun _ => homOfLE inf_le_left) hc
  intro i
  exact (hu _ inf_le_left i inf_le_right).trans (ht' _ inf_le_left i inf_le_right).symm

def homQspLiftApp (hF : HomQidMatches L F) (hO : iSup O = ⊤) (V : T.Opens) :
    HomQgcSec (homQgaPullLaw x L) V →ₗ[Γ(T,V)] N.val.obj (op V) where
  toFun s := (hom_qsp_descend x F hF hO f s).choose
  map_add' s t := by
    symm
    apply (hom_qsp_descend x F hF hO f (s + t)).choose_spec.2
    intro W h i a
    have H (u v : N.val.obj (op V)) :
        homQidMap N h (u + v) = homQidMap N h u + homQidMap N h v :=
      map_add _ _ _
    rw [H, (hom_qsp_descend x F hF hO f s).choose_spec.1 W h i a,
      (hom_qsp_descend x F hF hO f t).choose_spec.1 W h i a, ← add_smul, ← map_add]
    rfl
  map_smul' r s := by
    symm
    apply (hom_qsp_descend x F hF hO f (r • s)).choose_spec.2
    intro W h i a
    rw [hom_qsp_res_smul, (hom_qsp_descend x F hF hO f s).choose_spec.1 W h i a,
      hom_qgc_smul, map_mul, hom_qgc_comp, mul_smul, RingHom.id_apply]

def homQspLift (hF : HomQidMatches L F) (hO : iSup O = ⊤) :
    homQgcSheaf (homQgaPullLaw x L) ⟶ N where
  val :=
    { app V := ModuleCat.ofHom (homQspLiftApp x F f hF hO V.unop)
      naturality := by
        intro V W p
        apply ConcreteCategory.hom_ext
        intro s
        change homQspLiftApp x F f hF hO W.unop (homQgcRestrict _ p.unop.le s) =
          homQidMap N p.unop.le (homQspLiftApp x F f hF hO V.unop s)
        symm
        apply (hom_qsp_descend x F hF hO f (homQgcRestrict _ p.unop.le s)).choose_spec.2
        intro Z h i a
        rw [hom_qid_comp]
        change _ = homQgcRes _ (homQgcRes _ _) • _
        rw [hom_qgc_comp]
        exact (hom_qsp_descend x F hF hO f s).choose_spec.1 Z (h.trans p.unop.le) i a }

def homQspFrameUnit (hF : HomQidMatches L F) :
    M ⟶ (homQspPush x).obj (homQgcSheaf (homQgaPullLaw x L)) where
  val :=
    { app U := ConcreteCategory.ofHom (C := ModuleCat (Γ(X,U.unop))) {
        toFun := homQgaPullFrame x L F hF le_rfl
        map_add' := fun s t => map_add _ s t
        map_smul' := by
          intro r s
          have h := map_smulₛₗ (homQgaPullFrame x L F hF (U := U.unop) le_rfl) r s
          exact h.trans (congrArg (fun q : Γ(T,x ⁻¹ᵁ U.unop) =>
            q • homQgaPullFrame x L F hF le_rfl s) (CategoryTheory.congr_fun x.appLE_eq_app r)) }
      naturality := by
        intro U W p
        apply ConcreteCategory.hom_ext
        intro s
        exact (hom_qga_pull_frame_res x L F hF le_rfl p.unop.le
          ((Opens.map x.base).map p.unop).le le_rfl s).symm }

end Descent

section Universal
variable {T X : Scheme.{u}} {O : I₄ → X.Opens} {M : X.Modules} {N : T.Modules}
  (x : T ⟶ X) {L : HomQgcLaw O} (F : HomQidFrame O M) (hF : HomQidMatches L F)
  (hO : iSup O = ⊤) {i : I₄} {U : X.Opens} {V : T.Opens}

theorem hom_qsp_eval_frame (e : V ≤ x ⁻¹ᵁ U) (s : M.val.obj (op U)) :
    homQspEval x (homQspFrameUnit x F hF) e s = homQgaPullFrame x L F hF e s := by
  refine (hom_qga_pull_frame_res x L F hF le_rfl le_rfl e e s).trans ?_
  rw [hom_qid_id]

theorem hom_qsp_eval_comp (f : M ⟶ (homQspPush x).obj N)
    {P : T.Modules} (g : N ⟶ P) (e : V ≤ x ⁻¹ᵁ U) (s : M.val.obj (op U)) :
    homQspEval x (f ≫ (homQspPush x).map g) e s =
      g.val.app (op V) (homQspEval x f e s) :=
  (PresheafOfModules.naturality_apply g.val (homOfLE e).op (f.val.app (op U) s)).symm

include hO in
theorem hom_qsp_lift_unit (f : M ⟶ (homQspPush x).obj N) :
    homQspFrameUnit x F hF ≫ (homQspPush x).map (homQspLift x F f hF hO) = f := by
  apply hom_qgp_unique hO
  intro i U a s
  have b := ((Opens.map x.base).map (homOfLE a)).le
  let t := homQgaPullFrame x L F hF (U := U) le_rfl s
  have h := (hom_qsp_descend x F hF hO f t).choose_spec.1 _ le_rfl i b
  rw [hom_qid_id] at h
  change _ = homQgcLocal (homQgaPullLaw x L) b (homQgaPullFrame x L F hF le_rfl s) • _ at h
  rw [hom_qga_pull_frame x L F hF le_rfl a b,
    ← hom_qsp_eval_map x f b a le_rfl, ← hom_qsp_eval_smul, hom_qsp_gen, homQspEval,
    hom_qid_id] at h
  exact h

theorem hom_qsp_generate (a : V ≤ x ⁻¹ᵁ O i) (s : HomQgcSec (homQgaPullLaw x L) V) :
    s = homQgcLocal (homQgaPullLaw x L) a s •
      homQspEval x (homQspFrameUnit x F hF) a (homQspGen F i) := by
  rw [hom_qsp_eval_frame]
  apply (homQgcLocal (homQgaPullLaw x L) a).injective
  rw [map_smul, hom_qga_pull_frame x L F hF a le_rfl a, homQspGen,
    LinearEquiv.apply_symm_apply, map_one, smul_eq_mul, mul_one]

include hO in
theorem hom_qsp_unique (g h : homQgcSheaf (homQgaPullLaw x L) ⟶ N)
    (e : homQspFrameUnit x F hF ≫ (homQspPush x).map g =
      homQspFrameUnit x F hF ≫ (homQspPush x).map h) : g = h := by
  apply hom_qgp_unique (hom_qsp_cover x hO)
  intro i V a s
  have he := congrArg (fun f => homQspEval x f a (homQspGen F i)) e
  dsimp only at he
  rw [hom_qsp_eval_comp, hom_qsp_eval_comp] at he
  rw [hom_qsp_generate x F hF a s, map_smul, map_smul, he]

/-- The framed module satisfies the pullback universal property, for all targets. -/
def homQspUniversal (hF : HomQidMatches L F) (hO : iSup O = ⊤) (N : T.Modules) :
    (homQgcSheaf (homQgaPullLaw x L) ⟶ N) ≃ (M ⟶ (homQspPush x).obj N) where
  toFun g := homQspFrameUnit x F hF ≫ (homQspPush x).map g
  invFun f := homQspLift x F f hF hO
  left_inv _ := hom_qsp_unique x F hF hO _ _ (hom_qsp_lift_unit x F hF hO _)
  right_inv f := hom_qsp_lift_unit x F hF hO f

/-- The unique comparison with Mathlib's pullback preserving pullback of sections. -/
def homQspIso (hF : HomQidMatches L F) (hO : iSup O = ⊤) :
    (homQspPull x).obj M ≅ homQgcSheaf (homQgaPullLaw x L) where
  hom := ((homQspAdj x).homEquiv _ _).symm (homQspFrameUnit x F hF)
  inv := homQspLift x F ((homQspAdj x).unit.app M) hF hO
  hom_inv_id := by
    apply ((homQspAdj x).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
      hom_qsp_lift_unit, Adjunction.homEquiv_unit, (homQspPush x).map_id]
    exact (Category.comp_id ((homQspAdj x).unit.app M)).symm
  inv_hom_id := by
    apply hom_qsp_unique x F hF hO
    rw [Functor.map_comp, ← Category.assoc, hom_qsp_lift_unit, ← Adjunction.homEquiv_unit (homQspAdj x),
      Equiv.apply_symm_apply, (homQspPush x).map_id, Category.comp_id]

theorem hom_qsp_unit :
    (homQspAdj x).unit.app M ≫ (homQspPush x).map (homQspIso x F hF hO).hom =
      homQspFrameUnit x F hF := by
  exact ((homQspAdj x).homEquiv_unit _ _ (homQspIso x F hF hO).hom).symm.trans
    (((homQspAdj x).homEquiv _ _).apply_symm_apply (homQspFrameUnit x F hF))

/-- The actual adjunction unit on an arbitrary subopen of the inverse image. -/
def homQspSection (e : V ≤ x ⁻¹ᵁ U) (s : M.val.obj (op U)) :=
  homQspEval x ((homQspAdj x).unit.app M) e s

theorem hom_qsp_section (e : V ≤ x ⁻¹ᵁ U) (s : M.val.obj (op U)) :
    (homQspIso x F hF hO).hom.val.app (op V) (homQspSection x e s) =
      homQgaPullFrame x L F hF e s := by
  rw [homQspSection, ← hom_qsp_eval_comp, hom_qsp_unit, hom_qsp_eval_frame]
  rfl

end Universal

section Chain
variable {T X S : Scheme.{u}} {O : I₄ → X.Opens} {M : X.Modules}
    (ρ : S ⟶ T) (x : T ⟶ X) (L : HomQgcLaw O)

/-- The two pushforwards have the same sections and restriction maps. -/
def homQspPushComp : homQspPush ρ ⋙ homQspPush x ≅ homQspPush (ρ ≫ x) :=
  NatIso.ofComponents (fun N =>
    { hom := ⟨{ app := fun U => ConcreteCategory.ofHom (C := ModuleCat Γ(X,U.unop))
                  { toFun := fun s => s
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl }
                naturality := by intros; apply ConcreteCategory.hom_ext; intro; rfl }⟩
      inv := ⟨{ app := fun U => ConcreteCategory.ofHom (C := ModuleCat Γ(X,U.unop))
                  { toFun := fun s => s
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl }
                naturality := by intros; apply ConcreteCategory.hom_ext; intro; rfl }⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ConcreteCategory.hom_ext
        intro s
        rfl
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ConcreteCategory.hom_ext
        intro s
        rfl }) (by
    intro N P f
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    rfl)

def homQspIterAdj : (homQspPull x ⋙ homQspPull ρ) ⊣ homQspPush (ρ ≫ x) :=
  ((homQspAdj x).comp (homQspAdj ρ)).ofNatIsoRight (homQspPushComp ρ x)

/-- Composition of pullbacks from uniqueness of the left adjoint. -/
def homQspComp : homQspPull (ρ ≫ x) ≅ homQspPull x ⋙ homQspPull ρ :=
  (homQspAdj (ρ ≫ x)).leftAdjointUniq (homQspIterAdj ρ x)

theorem hom_qsp_comp_unit (M : X.Modules) :
    (homQspAdj (ρ ≫ x)).unit.app M ≫
      (homQspPush (ρ ≫ x)).map ((homQspComp ρ x).hom.app M) =
      (homQspIterAdj ρ x).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app (homQspAdj (ρ ≫ x)) (homQspIterAdj ρ x) M

theorem hom_qsp_comp_adj {M : X.Modules} {N : S.Modules}
    (f : (homQspPull ρ).obj ((homQspPull x).obj M) ⟶ N) :
    (homQspAdj (ρ ≫ x)).homEquiv M N ((homQspComp ρ x).hom.app M ≫ f) =
      (homQspAdj x).homEquiv _ _ ((homQspAdj ρ).homEquiv _ _ f) ≫
        (homQspPushComp ρ x).hom.app N := by
  have h : (homQspAdj (ρ ≫ x)).homEquiv _ _ ((homQspComp ρ x).hom.app M) =
      (homQspIterAdj ρ x).unit.app M :=
    ((homQspAdj (ρ ≫ x)).homEquiv_unit _ _ _).trans (hom_qsp_comp_unit ρ x M)
  rw [Adjunction.homEquiv_naturality_right, h]
  refine ((homQspIterAdj ρ x).homEquiv_unit M N f).symm.trans ?_
  rw [homQspIterAdj, Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_homEquiv]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.equivHomsetRightOfNatIso_apply]
  rfl

theorem hom_qsp_law :
    homQgaPullLaw ρ (homQgaPullLaw x L) = homQgaPullLaw (ρ ≫ x) L := by
  apply hom_qga_law_ext
  funext W i j a b
  let V := (x ⁻¹ᵁ O i) ⊓ (x ⁻¹ᵁ O j)
  exact CategoryTheory.congr_fun (Scheme.appLE_comp_appLE ρ x (O i ⊓ O j) V W
    le_rfl (le_inf a b)) (L.t _ i j inf_le_left inf_le_right)

/-- The pullback of sections in the explicit presentations along ρ. -/
def homQspTransition : homQgcSheaf (homQgaPullLaw x L) ⟶
    (homQspPush ρ).obj (homQgcSheaf (homQgaPullLaw (ρ ≫ x) L)) where
  val :=
    { app V := ConcreteCategory.ofHom (C := ModuleCat (Γ(T,V.unop))) {
        toFun s := ⟨(homQgaPull ρ (homQgaPullLaw x L) le_rfl s).val, by
          have h := (homQgaPull ρ (homQgaPullLaw x L) le_rfl s).property
          intro W e i j a b
          rw [← hom_qsp_law]
          exact h W e i j a b⟩
        map_add' s t := Subtype.ext (funext fun i => map_add _ _ _)
        map_smul' := by
          intro r s
          refine Subtype.ext (funext fun i => ?_)
          have h := congrArg (fun t : HomQgcSec (homQgaPullLaw ρ (homQgaPullLaw x L))
            (ρ ⁻¹ᵁ V.unop) => t.val i)
            (map_smulₛₗ (homQgaPull ρ (homQgaPullLaw x L) le_rfl) r s)
          dsimp only at h
          rw [hom_qgc_smul] at h
          refine h.trans ?_
          exact congrArg (fun q : Γ(S,ρ ⁻¹ᵁ V.unop) => homQgcRes inf_le_left q *
            (homQgaPull ρ (homQgaPullLaw x L) le_rfl s).val i)
            (CategoryTheory.congr_fun ρ.appLE_eq_app r) }
      naturality := by
        intro V W p
        apply ConcreteCategory.hom_ext
        intro s
        have h := hom_qga_pull_res ρ (homQgaPullLaw x L)
          le_rfl p.unop.le ((Opens.map ρ.base).map p.unop).le le_rfl s
        have h' := congrArg Subtype.val h.symm
        exact Subtype.ext h' }

theorem hom_qsp_transition {V : T.Opens} {i : I₄} (a : V ≤ x ⁻¹ᵁ O i)
    (b : ρ ⁻¹ᵁ V ≤ (ρ ≫ x) ⁻¹ᵁ O i) (s : HomQgcSec (homQgaPullLaw x L) V) :
    homQgcLocal (homQgaPullLaw (ρ ≫ x) L) b
      ((homQspTransition ρ x L).val.app (op V) s) =
      ρ.appLE V _ le_rfl (homQgcLocal (homQgaPullLaw x L) a s) :=
  hom_qga_pull ρ (homQgaPullLaw x L) le_rfl a b s

variable {L} (F : HomQidFrame O M) (hF : HomQidMatches L F) (hO : iSup O = ⊤)

theorem hom_qsp_chain :
    (homQspFrameUnit x F hF ≫ (homQspPush x).map (homQspTransition ρ x L)) ≫
      (homQspPushComp ρ x).hom.app _ =
      homQspFrameUnit (ρ ≫ x) F hF := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  exact Subtype.ext (hom_qga_pull_chain x L ρ le_rfl le_rfl le_rfl
    (homQidEncode F hF U.unop s))

end Chain

section Rebase
variable {T X S : Scheme.{u}} {O : I₄ → X.Opens} {M : X.Modules}
    (ρ : S ⟶ T) (x : T ⟶ X) {L : HomQgcLaw O}
    (F : HomQidFrame O M) (hF : HomQidMatches L F) (hO : iSup O = ⊤)

/-- Naturality of the comparison with respect to a change of test scheme. -/
theorem hom_qsp_base :
    (homQspComp ρ x).hom.app M ≫ (homQspPull ρ).map (homQspIso x F hF hO).hom ≫
        ((homQspAdj ρ).homEquiv _ _).symm (homQspTransition ρ x L) =
      (homQspIso (ρ ≫ x) F hF hO).hom := by
  apply ((homQspAdj (ρ ≫ x)).homEquiv _ _).injective
  have he {W : Scheme.{u}} (w : W ⟶ X) :
      (homQspAdj w).homEquiv _ _ (homQspIso w F hF hO).hom = homQspFrameUnit w F hF :=
    ((homQspAdj w).homEquiv _ _).apply_symm_apply (homQspFrameUnit w F hF)
  rw [hom_qsp_comp_adj, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, he, he, hom_qsp_chain]

variable {x} {y z : T ⟶ X}

/-- Transport a framed isomorphism to the library pullbacks. -/
def homQspAct (hF : HomQidMatches L F) (hO : iSup O = ⊤)
    (α : homQgcSheaf (homQgaPullLaw x L) ≅ homQgcSheaf (homQgaPullLaw y L)) :
    (homQspPull x).obj M ≅ (homQspPull y).obj M :=
  homQspIso x F hF hO ≪≫ α ≪≫ (homQspIso y F hF hO).symm

theorem hom_qsp_compare (α : homQgcSheaf (homQgaPullLaw x L) ≅
    homQgcSheaf (homQgaPullLaw y L)) :
    (homQspAct F hF hO α).hom ≫ (homQspIso y F hF hO).hom =
      (homQspIso x F hF hO).hom ≫ α.hom := by
  simp only [homQspAct, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem hom_qsp_reindex
    (α : homQgcSheaf (homQgaPullLaw x L) ≅ homQgcSheaf (homQgaPullLaw y L))
    (β : homQgcSheaf (homQgaPullLaw (ρ ≫ x) L) ≅ homQgcSheaf (homQgaPullLaw (ρ ≫ y) L))
    (e : α.hom ≫ homQspTransition ρ y L = homQspTransition ρ x L ≫ (homQspPush ρ).map β.hom) :
    (homQspComp ρ x).hom.app M ≫ (homQspPull ρ).map (homQspAct F hF hO α).hom =
      (homQspAct F hF hO β).hom ≫ (homQspComp ρ y).hom.app M := by
  have h : (homQspPull ρ).map α.hom ≫
      ((homQspAdj ρ).homEquiv _ _).symm (homQspTransition ρ y L) =
      ((homQspAdj ρ).homEquiv _ _).symm (homQspTransition ρ x L) ≫ β.hom := by
    apply ((homQspAdj ρ).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, e]
  have hy : (homQspComp ρ y).inv.app M ≫ (homQspIso (ρ ≫ y) F hF hO).hom =
      (homQspPull ρ).map (homQspIso y F hF hO).hom ≫
        ((homQspAdj ρ).homEquiv _ _).symm (homQspTransition ρ y L) := by
    rw [← hom_qsp_base, Iso.inv_hom_id_app_assoc]
  rw [← cancel_mono ((homQspComp ρ y).inv.app M ≫ (homQspIso (ρ ≫ y) F hF hO).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [hom_qsp_compare, hy, ← Category.assoc ((homQspPull ρ).map (homQspAct F hF hO α).hom),
    ← Functor.map_comp, hom_qsp_compare, Functor.map_comp, ← hom_qsp_base ρ x F hF hO]
  simp only [Category.assoc, h]

end Rebase

section Mixed
variable {k : Type u} [Field k] {T S : Scheme.{u}}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)} (ρ : S ⟶ T)

/-- The mixed-chart identities descend to equality of sheaf morphisms. -/
theorem hom_qsp_linear_transition (n : ℕ) (ideal : Bool) (d : homQgaAct x g = y) :
    homQgaLinear n ideal d ≫ homQspTransition ρ y (homQgaPower k n ideal) =
      homQspTransition ρ x (homQgaPower k n ideal) ≫
        (homQspPush ρ).map (homQgaLinear n ideal (hom_qga_reindex ρ d)) := by
  let L := homQgaPower k n ideal
  apply hom_qgp_unique (hom_qga_cover x)
  intro i U h
  apply hom_qga_local_eq (hom_qga_cover y)
  intro j V e b s
  have a := e.trans h
  have a' := ((Opens.map ρ.base).map (homOfLE a)).le
  have b' := ((Opens.map ρ.base).map (homOfLE b)).le
  apply (homQgcLocal (homQgaPullLaw (ρ ≫ y) L) b').injective
  exact (hom_qsp_transition ρ y L b b' ((homQgaLinear n ideal d).val.app (op V) s)).trans
    (hom_qga_linear_base ρ le_rfl n ideal d a b a' b' s
      ((homQspTransition ρ x L).val.app (op V) s) (hom_qsp_transition ρ x L a a' s).symm)

theorem hom_qsp_anti_transition (d : homQgaAct x g = y) :
    (homQgaAntiIso d).hom ≫ homQspTransition ρ y (homQgcJacob k) =
      homQspTransition ρ x (homQgcJacob k) ≫
        (homQspPush ρ).map (homQgaAntiIso (hom_qga_reindex ρ d)).hom := by
  let L := homQgcJacob k
  apply hom_qgp_unique (hom_qga_cover x)
  intro i U h
  apply hom_qga_local_eq (hom_qga_cover y)
  intro j V e b s
  have a := e.trans h
  have a' := ((Opens.map ρ.base).map (homOfLE a)).le
  have b' := ((Opens.map ρ.base).map (homOfLE b)).le
  apply (homQgcLocal (homQgaPullLaw (ρ ≫ y) L) b').injective
  exact (hom_qsp_transition ρ y L b b' ((homQgaAntiIso d).hom.val.app (op V) s)).trans
    (hom_qga_anti_base ρ le_rfl d a b a' b' s
      ((homQspTransition ρ x L).val.app (op V) s) (hom_qsp_transition ρ x L a a' s).symm)

end Mixed

section Action
variable {k : Type u} [Field k] {T S : Scheme.{u}}
  {x y z : T ⟶ homQpsX k} {g h : SL Γ(T,⊤)}

/-- The actual diagonal ideal power or its sheaf dual, in #91's order. -/
abbrev homQspLine (k : Type u) [Field k] (n : ℕ) (ideal : Bool) : (homQpsX k).Modules :=
  if ideal then homQdiPower k n else homQdiDual k n

def homQspFrame (k : Type u) [Field k] (n : ℕ) (ideal : Bool) :
    HomQidFrame (homQgcOpen k) (homQspLine k n ideal) := by
  cases ideal
  · exact homQdiFrame k n
  · exact homQdiPowerFrame k n

theorem hom_qsp_matches (k : Type u) [Field k] (n : ℕ) (ideal : Bool) :
    HomQidMatches (homQgaPower k n ideal) (homQspFrame k n ideal) := by
  cases ideal
  · exact hom_qdi_matches k n
  · exact hom_qdi_power_matches k n

variable (n : ℕ) (ideal : Bool)

def homQspLinearIso (d : homQgaAct x g = y) :
    (homQspPull x).obj (homQspLine k n ideal) ≅ (homQspPull y).obj (homQspLine k n ideal) :=
  homQspAct _ (hom_qsp_matches k n ideal) (hom_qgc_cover k) (homQgaLinearIso n ideal d)

def homQspAntiIso (d : homQgaAct x g = y) :
    (homQspPull x).obj (homQicAnti k) ≅ (homQspPull y).obj (homQicAnti k) :=
  homQspAct _ (hom_qic_anti_matches k) (hom_qgc_cover k) (homQgaAntiIso d)

abbrev homQspLinearCompare (x : T ⟶ homQpsX k) :
    (homQspPull x).obj (homQspLine k n ideal) ≅ homQgaLine n ideal x :=
  homQspIso x _ (hom_qsp_matches k n ideal) (hom_qgc_cover k)

abbrev homQspAntiCompare (x : T ⟶ homQpsX k) :
    (homQspPull x).obj (homQicAnti k) ≅ homQgaAnti x :=
  homQspIso x _ (hom_qic_anti_matches k) (hom_qgc_cover k)

theorem hom_qsp_linear (d : homQgaAct x g = y) :
    (homQspLinearIso n ideal d).hom ≫ (homQspLinearCompare n ideal y).hom =
      (homQspLinearCompare n ideal x).hom ≫ homQgaLinear n ideal d :=
  hom_qsp_compare _ (hom_qsp_matches k n ideal) (hom_qgc_cover k) (homQgaLinearIso n ideal d)

theorem hom_qsp_anti (d : homQgaAct x g = y) :
    (homQspAntiIso d).hom ≫ (homQspAntiCompare y).hom =
      (homQspAntiCompare x).hom ≫ (homQgaAntiIso d).hom :=
  hom_qsp_compare _ (hom_qic_anti_matches k) (hom_qgc_cover k) (homQgaAntiIso d)

theorem hom_qsp_linear_one (x : T ⟶ homQpsX k) :
    (homQspLinearIso n ideal (hom_qga_act_one x)).hom = 𝟙 _ := by
  rw [← cancel_mono (homQspLinearCompare n ideal x).hom, hom_qsp_linear,
    hom_qga_linear_one, Category.comp_id, Category.id_comp]

theorem hom_qsp_linear_mul (d : homQgaAct x g = y) (e : homQgaAct y h = z) :
    (homQspLinearIso n ideal d).hom ≫ (homQspLinearIso n ideal e).hom =
      (homQspLinearIso n ideal (hom_qga_product d e)).hom := by
  rw [← cancel_mono (homQspLinearCompare n ideal z).hom, Category.assoc, hom_qsp_linear,
    ← Category.assoc, hom_qsp_linear, Category.assoc, hom_qga_linear_mul, hom_qsp_linear]

theorem hom_qsp_anti_one (x : T ⟶ homQpsX k) :
    (homQspAntiIso (hom_qga_act_one x)).hom = 𝟙 _ := by
  rw [← cancel_mono (homQspAntiCompare x).hom, hom_qsp_anti,
    hom_qga_anti_one, Category.comp_id, Category.id_comp]

theorem hom_qsp_anti_mul (d : homQgaAct x g = y) (e : homQgaAct y h = z) :
    (homQspAntiIso d).hom ≫ (homQspAntiIso e).hom =
      (homQspAntiIso (hom_qga_product d e)).hom := by
  rw [← cancel_mono (homQspAntiCompare z).hom, Category.assoc, hom_qsp_anti,
    ← Category.assoc, hom_qsp_anti, Category.assoc, hom_qga_anti_mul, hom_qsp_anti]

theorem hom_qsp_linear_base (ρ : S ⟶ T) (d : homQgaAct x g = y) :
    (homQspComp ρ x).hom.app (homQspLine k n ideal) ≫
        (homQspPull ρ).map (homQspLinearIso n ideal d).hom =
      (homQspLinearIso n ideal (hom_qga_reindex ρ d)).hom ≫
        (homQspComp ρ y).hom.app (homQspLine k n ideal) :=
  hom_qsp_reindex ρ _ (hom_qsp_matches k n ideal) (hom_qgc_cover k)
    (homQgaLinearIso n ideal d) (homQgaLinearIso n ideal (hom_qga_reindex ρ d))
    (hom_qsp_linear_transition ρ n ideal d)

theorem hom_qsp_anti_base (ρ : S ⟶ T) (d : homQgaAct x g = y) :
    (homQspComp ρ x).hom.app (homQicAnti k) ≫ (homQspPull ρ).map (homQspAntiIso d).hom =
      (homQspAntiIso (hom_qga_reindex ρ d)).hom ≫ (homQspComp ρ y).hom.app (homQicAnti k) :=
  hom_qsp_reindex ρ _ (hom_qic_anti_matches k) (hom_qgc_cover k)
    (homQgaAntiIso d) (homQgaAntiIso (hom_qga_reindex ρ d)) (hom_qsp_anti_transition ρ d)

/-- Pulling the composition along any test map recovers the product action
under the canonical composition isomorphisms. -/
theorem hom_qsp_linear_cocycle (ρ : S ⟶ T) (d : homQgaAct x g = y)
    (e : homQgaAct y h = z) :
    (homQspComp ρ x).hom.app (homQspLine k n ideal) ≫
      (homQspPull ρ).map (homQspLinearIso n ideal d).hom ≫
      (homQspPull ρ).map (homQspLinearIso n ideal e).hom =
    (homQspLinearIso n ideal (hom_qga_reindex ρ (hom_qga_product d e))).hom ≫
      (homQspComp ρ z).hom.app (homQspLine k n ideal) := by
  rw [← Functor.map_comp, hom_qsp_linear_mul, hom_qsp_linear_base]

theorem hom_qsp_anti_cocycle (ρ : S ⟶ T) (d : homQgaAct x g = y)
    (e : homQgaAct y h = z) :
    (homQspComp ρ x).hom.app (homQicAnti k) ≫
      (homQspPull ρ).map (homQspAntiIso d).hom ≫
      (homQspPull ρ).map (homQspAntiIso e).hom =
    (homQspAntiIso (hom_qga_reindex ρ (hom_qga_product d e))).hom ≫
      (homQspComp ρ z).hom.app (homQicAnti k) := by
  rw [← Functor.map_comp, hom_qsp_anti_mul, hom_qsp_anti_base]

end Action

section Signed
variable {k : Type u} [Field k] {T : Scheme.{u}}
  {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

/-- The signed map in #91 is the actual pullback of the intrinsic isomorphism of #89. -/
theorem hom_qsp_signed (x : T ⟶ homQpsX k) :
    (homQspPull x).map (homQahIso k).hom ≫ (homQspLinearCompare 2 false x).hom =
      (homQspAntiCompare x).hom ≫ (homQgaSigned x).hom := by
  apply ((homQspAdj x).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hd : (homQspAdj x).homEquiv (homQdiDual k 2) (homQgaLine 2 false x)
      (homQspLinearCompare 2 false x).hom = homQspFrameUnit x _ (hom_qdi_matches k 2) :=
    ((homQspAdj x).homEquiv _ _).apply_symm_apply (homQspFrameUnit x _ (hom_qdi_matches k 2))
  have ha : (homQspAdj x).homEquiv (homQicAnti k) (homQgaAnti x)
      (homQspAntiCompare x).hom = homQspFrameUnit x _ (hom_qic_anti_matches k) :=
    ((homQspAdj x).homEquiv _ _).apply_symm_apply (homQspFrameUnit x _ (hom_qic_anti_matches k))
  rw [hd,ha]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  exact (hom_qga_signed_pull (x := x) (U := U.unop) le_rfl s).symm

theorem hom_qsp_equivariant (d : homQgaAct x g = y) :
    (homQspAntiIso d).hom ≫ (homQspPull y).map (homQahIso k).hom =
      (homQspPull x).map (homQahIso k).hom ≫ (homQspLinearIso 2 false d).hom := by
  rw [← cancel_mono (homQspLinearCompare 2 false y).hom, Category.assoc, hom_qsp_signed,
    ← Category.assoc, hom_qsp_anti, Category.assoc, hom_qga_equivariant, Category.assoc,
    hom_qsp_linear, ← Category.assoc _ (homQspLinearCompare 2 false x).hom,
    hom_qsp_signed, Category.assoc]

theorem hom_qsp_invariant (d : homQgaAct x g = y) (V : T.Opens) :
    (homQspAntiIso d).hom.val.app (op V)
      (homQspSection x (M := homQicAnti k) (U := ⊤) le_top (homQahSigma k)) =
      homQspSection y (M := homQicAnti k) (U := ⊤) le_top (homQahSigma k) := by
  let s := homQspSection x (M := homQicAnti k) (U := ⊤) (V := V) le_top (homQahSigma k)
  have h := congrArg (fun f : (homQspPull x).obj (homQicAnti k) ⟶ homQgaAnti y =>
    f.val.app (op V) s) (hom_qsp_anti d)
  apply Function.LeftInverse.injective (show Function.LeftInverse
    ((homQspAntiCompare y).inv.val.app (op V)) ((homQspAntiCompare y).hom.val.app (op V)) from
      hom_qiu_apply_inv _ (homQspAntiCompare y) V)
  exact h.trans ((congrArg ((homQgaAntiIso d).hom.val.app (op V))
    (hom_qsp_section x _ (hom_qic_anti_matches k) (hom_qgc_cover k)
      (U := ⊤) (V := V) le_top (homQahSigma k))).trans ((hom_qga_invariant d V).trans
    (hom_qsp_section y _ (hom_qic_anti_matches k) (hom_qgc_cover k)
      (U := ⊤) (V := V) le_top (homQahSigma k)).symm))

end Signed

end
end Manin
