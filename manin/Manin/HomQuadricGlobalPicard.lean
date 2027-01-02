import Manin.HomQuadricPicardComparison
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Line sheaf descent on the product of projective lines

We work with modules over the structure sheaf on all opens. The affine
triviality step for an arbitrary invertible sheaf is a separate question.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
local notation "I₄" => Fin 2 × Fin 2

section Descent
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {W V T : X.Opens}
abbrev HomQgpR {X : Scheme.{u}} (W : X.Opens) := ↥Γ(X,W)

def homQgpRes (h : V ≤ W) : HomQgpR W →+* HomQgpR V :=
  (X.presheaf.map (homOfLE h).op).hom

theorem hom_qgp_trans (h : V ≤ W) (e : T ≤ V) (a : HomQgpR W) :
    homQgpRes e (homQgpRes h a) = homQgpRes (e.trans h) a := by
  change ((X.presheaf.map (homOfLE h).op ≫ X.presheaf.map (homOfLE e).op).hom a) = _
  rw [← Functor.map_comp]
  rfl

theorem hom_qgp_refl (a : HomQgpR W) : homQgpRes (le_refl W) a = a := by
  unfold homQgpRes
  rw [show (homOfLE (le_refl W)).op = 𝟙 _ from rfl, X.presheaf.map_id]
  rfl

/-- The transition from the j-frame to the i-frame on arbitrary subopens. -/
structure HomQgpCycle (U : I₄ → X.Opens) where
  g : ∀ i j (W : X.Opens), W ≤ U i → W ≤ U j → HomQgpR W
  res : ∀ i j (W V : X.Opens) hi hj (e : V ≤ W),
    homQgpRes e (g i j W hi hj) = g i j V (e.trans hi) (e.trans hj)
  self : ∀ i (W : X.Opens) hi, g i i W hi hi = 1
  mul : ∀ i j l (W : X.Opens) hi hj hl, g i j W hi hj * g j l W hj hl = g i l W hi hl

variable (c : HomQgpCycle U)

def homQgpModule (U : I₄ → X.Opens) (W : X.Opens) (i : I₄) :
    Module (HomQgpR W) (HomQgpR (W ⊓ U i)) :=
  Module.compHom _ (homQgpRes (show W ⊓ U i ≤ W from inf_le_left))

def homQgpSections (W : X.Opens) :
    letI := homQgpModule U W
    Submodule (HomQgpR W) (∀ i, HomQgpR (W ⊓ U i)) :=
  letI := homQgpModule U W
  { carrier := {s | ∀ i j (V : X.Opens) (h : V ≤ W) (hi : V ≤ U i) (hj : V ≤ U j),
      homQgpRes (le_inf h hi) (s i) = c.g i j V hi hj * homQgpRes (le_inf h hj) (s j)}
    zero_mem' := by intros i j V h hi hj; simp
    add_mem' := by
      intro a b ha hb i j V h hi hj
      simp only [Pi.add_apply, map_add, ha i j V h hi hj, hb i j V h hi hj, mul_add]
    smul_mem' := by
      intro a b hb i j V h hi hj
      change homQgpRes (le_inf h hi) (homQgpRes inf_le_left a * b i) =
        c.g i j V hi hj * homQgpRes (le_inf h hj) (homQgpRes inf_le_left a * b j)
      rw [map_mul, map_mul, hom_qgp_trans, hom_qgp_trans, hb i j V h hi hj, mul_left_comm] }

def homQgpRestrict (h : V ≤ W) (s : homQgpSections c W) : homQgpSections c V :=
  ⟨fun i => homQgpRes (inf_le_inf_right _ h) (s.1 i), by
    intro i j T e hi hj
    rw [hom_qgp_trans, hom_qgp_trans]
    exact s.2 i j T (e.trans h) hi hj⟩

def homQgpPre : X.PresheafOfModules where
  obj W := ModuleCat.of _ (homQgpSections c W.unop)
  map {W V} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.val.map f).hom).obj
      (ModuleCat.of _ (homQgpSections c V.unop)))
    { toFun := homQgpRestrict c f.unop.le
      map_add' := by
        intro a b
        exact Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := by
        intro a b
        refine Subtype.ext (funext fun i => ?_)
        change homQgpRes (inf_le_inf_right (U i) f.unop.le) (homQgpRes inf_le_left a * b.1 i) =
          homQgpRes (show V.unop ⊓ U i ≤ V.unop from inf_le_left) (homQgpRes f.unop.le a) * homQgpRes (inf_le_inf_right (U i) f.unop.le) (b.1 i)
        rw [map_mul, hom_qgp_trans, hom_qgp_trans] }
  map_id W := by
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ ?_
    intro s
    exact Subtype.ext (funext fun i => hom_qgp_refl (s.1 i))
  map_comp f g := by
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ ?_
    intro s
    exact Subtype.ext (funext fun i => (hom_qgp_trans (inf_le_inf_right (U i) f.unop.le) (inf_le_inf_right (U i) g.unop.le) (s.1 i)).symm)

theorem hom_qgp_cover_res {ι : Type*} (A : ι → X.Opens) (h : W ≤ iSup A) (T : X.Opens) :
    W ⊓ T ≤ ⨆ i, A i ⊓ T := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (h hx.1)
  exact Opens.mem_iSup.mpr ⟨i, hi, hx.2⟩

theorem hom_qgp_uniq {ι : Type*} (A : ι → X.Opens) (h : W ≤ iSup A) (a b : HomQgpR W)
    (he : ∀ i, homQgpRes (show A i ⊓ W ≤ W from inf_le_right) a =
      homQgpRes (show A i ⊓ W ≤ W from inf_le_right) b) : a = b :=
  X.sheaf.eq_of_locally_eq' (fun i => A i ⊓ W) W (fun _ => homOfLE inf_le_right)
    (le_inf le_rfl le_rfl |>.trans (hom_qgp_cover_res A h W)) a b he

/-- Effective descent. Matching twisted coordinates are a sheaf on every open,
by first gluing in the structure sheaf and then checking the twist locally. -/
def homQgpSheaf : X.Modules where
  val := homQgpPre c
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
      (X := X) (homQgpPre c).presheaf).mpr
    intro ι A s hs
    change ∀ a b, homQgpRestrict c (show A a ⊓ A b ≤ A a from inf_le_left) (s a) =
      homQgpRestrict c inf_le_right (s b) at hs
    have hx (i : I₄) : ∃ t : HomQgpR (iSup A ⊓ U i), ∀ a,
        homQgpRes (inf_le_inf_right (U i) (le_iSup A a)) t = (s a).1 i := by
      apply ExistsUnique.exists
      refine X.sheaf.existsUnique_gluing' (fun a => A a ⊓ U i) _
        (fun a => homOfLE (inf_le_inf_right (U i) (le_iSup A a)))
        (hom_qgp_cover_res A le_rfl _) (fun a => (s a).1 i) ?_
      intro a b
      have e := congrArg (fun t : homQgpSections c (A a ⊓ A b) => t.1 i) (hs a b)
      let h : (A a ⊓ U i) ⊓ (A b ⊓ U i) ≤ (A a ⊓ A b) ⊓ U i :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have e' := congrArg (homQgpRes h) e
      simp only [homQgpRestrict, hom_qgp_trans] at e'
      exact e'
    choose t ht using hx
    have hmem : t ∈ homQgpSections c (iSup A) := by
      intro i j V h hi hj
      apply hom_qgp_uniq A h
      intro a
      have he (l : I₄) (hl : V ≤ U l) :
          homQgpRes (le_inf (inf_le_right.trans h) (inf_le_right.trans hl) :
            A a ⊓ V ≤ iSup A ⊓ U l) (t l) =
          homQgpRes (le_inf inf_le_left (inf_le_right.trans hl)) ((s a).1 l) := by
        rw [← ht, hom_qgp_trans]
      rw [map_mul, hom_qgp_trans, hom_qgp_trans, c.res, he i hi, he j hj]
      exact (s a).2 i j _ inf_le_left (inf_le_right.trans hi) (inf_le_right.trans hj)
    refine ⟨⟨t,hmem⟩, fun a => Subtype.ext (funext fun i => ht i a), ?_⟩
    intro b hb
    refine Subtype.ext (funext fun i => ?_)
    refine X.sheaf.eq_of_locally_eq' (fun a => A a ⊓ U i) _
      (fun a => homOfLE (inf_le_inf_right (U i) (le_iSup A a)))
      (hom_qgp_cover_res A le_rfl _) _ _ ?_
    intro a
    exact (congrArg (fun v : homQgpSections c (A a) => v.1 i) (hb a)).trans (ht i a).symm

/-- A frame over a chart is an equivalence on *all* its subopens, natural
for restriction. This condition is imposed directly on a sheaf on X. -/
structure HomQgpFrame (U : I₄ → X.Opens) (M : X.Modules) where
  coord : ∀ i (W : X.Opens), W ≤ U i → M.val.obj (op W) ≃ₗ[HomQgpR W] HomQgpR W
  natural : ∀ i (W V : X.Opens) hi (h : V ≤ W) s, homQgpRes h (coord i W hi s) =
    coord i V (h.trans hi) (M.val.map (homOfLE h).op s)

def homQgpEval (i : I₄) (hi : W ≤ U i) (s : homQgpSections c W) : HomQgpR W :=
  homQgpRes (le_inf le_rfl hi) (s.1 i)

theorem hom_qgp_eval_res (i : I₄) (hi : W ≤ U i) (s : homQgpSections c W) (h : V ≤ W) :
    homQgpRes h (homQgpEval c i hi s) = homQgpEval c i (h.trans hi) (homQgpRestrict c h s) := by
  simp only [homQgpEval, homQgpRestrict, hom_qgp_trans]

def homQgpExtend (i : I₄) (hi : W ≤ U i) (x : HomQgpR W) : homQgpSections c W :=
  ⟨fun j => c.g j i (W ⊓ U j) inf_le_right (inf_le_left.trans hi) * homQgpRes inf_le_left x, by
    intro j l V h hj hl
    rw [map_mul, map_mul, hom_qgp_trans, hom_qgp_trans, c.res, c.res, ← mul_assoc, c.mul]⟩

def homQgpLocal : HomQgpFrame U (homQgpSheaf c) where
  coord i W hi :=
    { toFun := homQgpEval c i hi
      invFun := homQgpExtend c i hi
      left_inv := by
        intro s
        refine Subtype.ext (funext fun j => ?_)
        change c.g j i _ _ _ * homQgpRes inf_le_left (homQgpEval c i hi s) = s.1 j
        unfold homQgpEval
        rw [hom_qgp_trans, ← s.2 j i _ inf_le_left inf_le_right (inf_le_left.trans hi)]
        exact hom_qgp_refl _
      right_inv := by
        intro x
        simp only [homQgpEval, homQgpExtend, c.self, one_mul, hom_qgp_trans, hom_qgp_refl]
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := by
        intro a b
        change homQgpRes (le_inf le_rfl hi) (homQgpRes inf_le_left a * b.1 i) =
          a * homQgpRes (le_inf le_rfl hi) (b.1 i)
        rw [map_mul, hom_qgp_trans, hom_qgp_refl] }
  natural i _ _ hi h s := hom_qgp_eval_res c i hi s h

theorem hom_qgp_transition (i j : I₄) (hi : W ≤ U i) (hj : W ≤ U j)
    (s : (homQgpSheaf c).val.obj (op W)) :
    (homQgpLocal c).coord i W hi s = c.g i j W hi hj * (homQgpLocal c).coord j W hj s :=
  s.2 i j W le_rfl hi hj

end Descent

section Opens
variable {A B X : Scheme.{u}} (p : A ⟶ X) [IsOpenImmersion p]
    {U V : X.Opens}

theorem hom_qgp_pre (hp : p.opensRange = U) : ⊤ ≤ p ⁻¹ᵁ U := by
  subst U
  exact fun x _ => ⟨x,rfl⟩

/-- Sections identified by pullback along an open immersion onto U. -/
def homQgpPull (hp : p.opensRange = U) : HomQgpR U ≃+* HomQgpR (⊤ : A.Opens) :=
  have h : IsIso (p.appLE U ⊤ (hom_qgp_pre p hp)) := by
    have he := p.image_top_eq_opensRange.trans hp
    suffices ∀ (e : ⊤ ≤ p ⁻¹ᵁ U), IsIso (p.appLE U ⊤ e) from this _
    clear hp
    subst U
    intro e
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  (asIso (p.appLE U ⊤ (hom_qgp_pre p hp))).commRingCatIsoToRingEquiv

theorem hom_qgp_pull_res (hp : p.opensRange = U) (q : B ⟶ X) [IsOpenImmersion q]
    (hq : q.opensRange = V) (r : B ⟶ A) (e : r ≫ p = q) (h : V ≤ U) (s : HomQgpR U) :
    homQgpPull q hq (homQgpRes h s) = r.appTop.hom (homQgpPull p hp s) := by
  subst q
  change (X.presheaf.map (homOfLE h).op ≫ (r ≫ p).appLE V ⊤ _).hom s =
    (p.appLE U ⊤ _ ≫ r.app ⊤).hom s
  rw [Scheme.Hom.map_appLE, r.app_eq_appLE, Scheme.appLE_comp_appLE]
  rfl

theorem hom_qgp_range {C : Scheme.{u}} (q : B ⟶ X) [IsOpenImmersion q]
    {a : C ⟶ A} {b : C ⟶ B} [IsOpenImmersion a] (h : IsPullback a b p q) :
    (a ≫ p).opensRange = p.opensRange ⊓ q.opensRange := by
  apply SetLike.coe_injective
  change Set.range (a ≫ p).base = Set.range p.base ∩ Set.range q.base
  rw [← Scheme.Pullback.range_fst_comp, ← hom_qps_iso_range h.isoPullback, ← Category.assoc,
    IsPullback.isoPullback_hom_fst]

end Opens

section Quadric
variable (k : Type u) [Field k]

abbrev homQgpOpen (i : I₄) := (homQpsChart k i).opensRange

abbrev homQgpPair (i j : I₄) :=
  homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫ homQpsChart k i

abbrev homQgpTriple (i j l : I₄) :=
  homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left) ≫ homQgpPair k i j

instance homQgpPairOpen (i j : I₄) : IsOpenImmersion (homQgpPair k i j) := by
  haveI := hom_qsc_open (k := k) i j le_rfl
  unfold homQgpPair
  infer_instance

instance homQgpTripleOpen (i j l : I₄) : IsOpenImmersion (homQgpTriple k i j l) := by
  haveI := hom_qsc_open (k := k) i l (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
  unfold homQgpTriple
  infer_instance

theorem hom_qgp_pair (i j : I₄) :
    (homQgpPair k i j).opensRange = homQgpOpen k i ⊓ homQgpOpen k j := by
  haveI := hom_qsc_open (k := k) i j le_rfl
  exact hom_qgp_range _ _ (hom_qps_pair_pullback k i j)

theorem hom_qgp_triple (i j l : I₄) :
    (homQgpTriple k i j l).opensRange = homQgpOpen k i ⊓ homQgpOpen k j ⊓ homQgpOpen k l := by
  haveI := hom_qsc_open (k := k) i l (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)
  rw [← hom_qgp_pair]
  exact hom_qgp_range (homQgpPair k i j) _ (hom_qps_triple_pullback k i j l)

abbrev homQgpE (i j : I₄) := homQgpPull (homQgpPair k i j) (hom_qgp_pair k i j)
abbrev homQgpA (i : I₄) := homQgpPull (homQpsChart k i) rfl

theorem hom_qgp_cycle_iff (g : ∀ i j, (HomQpiPair k i j)ˣ) :
    g ∈ homQpiGlue k ↔ ∀ i j l,
    let V := homQgpOpen k i ⊓ homQgpOpen k j ⊓ homQgpOpen k l
    homQgpRes (show V ≤ _ from inf_le_left) ((homQgpE k i j).symm (g i j)) *
      homQgpRes (show V ≤ _ from le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        ((homQgpE k j l).symm (g j l)) =
      homQgpRes (show V ≤ _ from le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        ((homQgpE k i l).symm (g i l)) := by
  change (∀ i j l, homQpiAB k i j l (g i j) * homQpiBC k i j l (g j l) =
    homQpiAC k i j l (g i l)) ↔ _
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun l => ?_
  let r := homQgpTriple k i j l
  let b := homQscRes (show homQpgOverlap k j l ≤ homQscTriple k i j l from
    sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  let a := homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left)
  let t := homQscRes (hom_qsc_third k i j l)
  have hb : b ≫ homQgpPair k j l = r := by
    unfold b homQgpPair r homQgpTriple
    rw [← Category.assoc, hom_qsc_comp, ← Category.assoc, hom_qsc_comp]
    exact hom_qps_common k _ _
  have ht : t ≫ homQgpPair k i l = r := by
    unfold t homQgpPair r homQgpTriple
    rw [← Category.assoc, hom_qsc_comp, ← Category.assoc, hom_qsc_comp]
  rw [← (homQgpPull r (hom_qgp_triple k i j l)).injective.eq_iff, map_mul,
    hom_qgp_pull_res _ (hom_qgp_pair k i j) _ _ a rfl, hom_qgp_pull_res _ (hom_qgp_pair k j l) _ _ b hb,
    hom_qgp_pull_res _ (hom_qgp_pair k i l) _ _ t ht]
  simp only [homQgpE, RingEquiv.apply_symm_apply]
  exact ⟨fun he => congrArg Units.val he, fun he => Units.ext he⟩

def homQgpCycle (g : homQpiGlue k) : HomQgpCycle (homQgpOpen k) where
  g i j _ hi hj := homQgpRes (le_inf hi hj) ((homQgpE k i j).symm (g.1 i j))
  res _ _ _ _ _ _ _ := hom_qgp_trans _ _ _
  self i W hi := by
    have e : g.1 i i = 1 := by
      let F := FractionRing (HomQpgLaurent k)
      have h := (hom_qpi_cycle_iff k F g.1).mp g.2 i i i
      apply hom_qpi_unit_injective k F (homQpgOverlap k i i)
      rw [map_one]
      exact mul_left_cancel (h.trans (mul_one _).symm)
    rw [e, Units.val_one, map_one, map_one]
  mul i j l W hi hj hl := by
    have h := (hom_qgp_cycle_iff k g.1).mp g.2 i j l
    have e := congrArg (homQgpRes (le_inf (le_inf hi hj) hl)) h
    simp only [map_mul, hom_qgp_trans] at e
    exact e

def homQgpRealize (g : homQpiGlue k) : (homQpsX k).Modules := homQgpSheaf (homQgpCycle k g)

theorem hom_qgp_coeff (g : homQpiGlue k) (i j : I₄) :
    homQgpE k i j ((homQgpCycle k g).g i j _ inf_le_left inf_le_right) = g.1 i j := by
  simp only [homQgpCycle, hom_qgp_refl, RingEquiv.apply_symm_apply]
end Quadric

section Isomorphisms
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {M N : X.Modules} {V W T : X.Opens}

/-- Restrict a section along an inclusion of opens. -/
def homQgpMap (M : X.Modules) (h : V ≤ W) (s : M.val.obj (op W)) : M.val.obj (op V) :=
  M.val.map (homOfLE h).op s

theorem hom_qgp_comp (M : X.Modules) (h : V ≤ W) (e : T ≤ V) (s : M.val.obj (op W)) :
    homQgpMap M e (homQgpMap M h s) = homQgpMap M (e.trans h) s := by
  change (M.val.presheaf.map (homOfLE h).op ≫ M.val.presheaf.map (homOfLE e).op).hom s = _
  rw [← M.val.presheaf.map_comp]
  rfl

theorem hom_qgp_nat (a : HomQgpFrame U M) (i : I₄) (hi : W ≤ U i) (h : V ≤ W)
    (s : M.val.obj (op W)) :
    a.coord i V (h.trans hi) (homQgpMap M h s) = homQgpRes h (a.coord i W hi s) :=
  (a.natural i W V hi h s).symm

def homQgpAb (M : X.Modules) : TopCat.Sheaf AddCommGrp.{u} X :=
  ⟨M.val.presheaf, M.isSheaf⟩

variable (a : HomQgpFrame U M) (b : HomQgpFrame U N)

def homQgpOn (W : X.Opens) (e : M ≅ N) :
    M.val.obj (op W) ≃ₗ[HomQgpR W] N.val.obj (op W) :=
  ((SheafOfModules.evaluation _ (op W)).mapIso e).toLinearEquiv

def homQgpUnit (i : I₄) (hi : W ≤ U i) (j : I₄) (hj : W ≤ U j)
    (e : M ≅ N) : (HomQgpR W)ˣ :=
  (homQpiAut _).symm (((a.coord i W hi).symm.trans
    (homQgpOn W e)).trans (b.coord j W hj))

theorem hom_qgp_unit (i : I₄) (hi : W ≤ U i) (j : I₄) (hj : W ≤ U j)
    (e : M ≅ N) (s : M.val.obj (op W)) :
    b.coord j W hj (e.hom.val.app (op W) s) =
    (homQgpUnit a b i hi j hj e : HomQgpR W) * a.coord i W hi s := by
  let z := ((a.coord i W hi).symm.trans
    (homQgpOn W e)).trans (b.coord j W hj)
  have h := hom_qpi_scalar z (a.coord i W hi s)
  rw [mul_comm] at h
  dsimp only [z, LinearEquiv.trans_apply] at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

theorem hom_qgp_unit_res (i : I₄) (hi : W ≤ U i) (j : I₄) (hj : W ≤ U j)
    (e : M ≅ N) (h : V ≤ W) :
    homQgpRes h (homQgpUnit a b i hi j hj e) =
      (homQgpUnit a b i (h.trans hi) j (h.trans hj) e : HomQgpR V) := by
  let s := (a.coord i W hi).symm 1
  have hs : a.coord i W hi s = 1 := (a.coord i W hi).apply_symm_apply _
  have hn : e.hom.val.app (op V) (homQgpMap M h s) =
      homQgpMap N h (e.hom.val.app (op W) s) :=
    PresheafOfModules.naturality_apply _ _ _
  have he := congrArg (b.coord j V (h.trans hj)) hn
  rw [hom_qgp_unit, hom_qgp_nat, hom_qgp_nat, hom_qgp_unit, hs, map_one, mul_one, mul_one] at he
  exact he.symm


def HomQgpMatches (c : HomQgpCycle U) (a : HomQgpFrame U M) : Prop :=
  ∀ i j (W : X.Opens) hi hj s, a.coord i W hi s = c.g i j W hi hj * a.coord j W hj s

theorem hom_qgp_sheaf_matches (c : HomQgpCycle U) : HomQgpMatches c (homQgpLocal c) :=
  fun i j _ hi hj => hom_qgp_transition c i j hi hj

variable {c : HomQgpCycle U} (ha : HomQgpMatches c a)
include ha in
theorem hom_qgp_section (W : X.Opens) (s : M.val.obj (op W)) :
    (fun i => a.coord i (W ⊓ U i) inf_le_right (homQgpMap M inf_le_left s)) ∈ homQgpSections c W := by
  intro i j V h hi hj
  rw [← hom_qgp_nat, ← hom_qgp_nat, hom_qgp_comp, hom_qgp_comp]
  exact ha i j V hi hj _

def homQgpEncode (ha : HomQgpMatches c a) (W : X.Opens) :
    M.val.obj (op W) →ₗ[HomQgpR W] homQgpSections c W where
  toFun s := ⟨_,hom_qgp_section a ha W s⟩
  map_add' s t := by
    refine Subtype.ext (funext fun i => ?_)
    simp only [homQgpMap, map_add, Pi.add_apply]
    rfl
  map_smul' r s := by
    refine Subtype.ext (funext fun i => ?_)
    let h : W ⊓ U i ≤ W := inf_le_left
    change a.coord i _ inf_le_right (homQgpMap M h (r • s)) =
      homQgpRes h r * a.coord i _ inf_le_right (homQgpMap M h s)
    have he : homQgpMap M h (r • s) = homQgpRes h r • homQgpMap M h s :=
      M.val.map_smul (homOfLE h).op r s
    rw [he, map_smul, smul_eq_mul]

include ha in
theorem hom_qgp_encode_res (h : V ≤ W) (s : M.val.obj (op W)) :
    homQgpEncode a ha V (homQgpMap M h s) =
      homQgpRestrict c h (homQgpEncode a ha W s) := by
  refine Subtype.ext (funext fun i => ?_)
  change a.coord i _ inf_le_right (homQgpMap M inf_le_left (homQgpMap M h s)) =
    homQgpRes (inf_le_inf_right (U i) h) (a.coord i _ inf_le_right (homQgpMap M inf_le_left s))
  rw [← hom_qgp_nat, hom_qgp_comp, hom_qgp_comp]

include ha in
theorem hom_qgp_bijective (hu : iSup U = ⊤) (W : X.Opens) :
    Function.Bijective (homQgpEncode a ha W) := by
  have hc : W ≤ ⨆ i, W ⊓ U i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  constructor
  · intro s t h
    refine (homQgpAb M).eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) hc s t ?_
    intro i
    exact (a.coord i _ inf_le_right).injective
      (congrArg (fun v : homQgpSections c W => v.1 i) h)
  · intro t
    let y (i : I₄) := (a.coord i (W ⊓ U i) inf_le_right).symm (t.1 i)
    have he (i : I₄) : a.coord i _ inf_le_right (y i) = t.1 i :=
      LinearEquiv.apply_symm_apply _ _
    have hs : TopCat.Presheaf.IsCompatible (homQgpAb M).val (fun i => W ⊓ U i) y := by
      intro i j
      let V := (W ⊓ U i) ⊓ (W ⊓ U j)
      let hi : V ≤ U i := inf_le_left.trans inf_le_right
      let hj : V ≤ U j := inf_le_right.trans inf_le_right
      change homQgpMap M (show V ≤ _ from inf_le_left) (y i) = homQgpMap M inf_le_right (y j)
      apply (a.coord i V hi).injective
      rw [ha i j V hi hj (homQgpMap M _ (y j)), hom_qgp_nat, hom_qgp_nat, he, he]
      exact t.2 i j V (inf_le_left.trans inf_le_left) hi hj
    obtain ⟨s,h,_⟩ := (homQgpAb M).existsUnique_gluing' _ _ (fun _ => homOfLE inf_le_left) hc y hs
    refine ⟨s,Subtype.ext (funext fun i => ?_)⟩
    exact (congrArg (a.coord i _ inf_le_right) (h i)).trans (he i)

def homQgpIso (ha : HomQgpMatches c a) (hu : iSup U = ⊤) : M ≅ homQgpSheaf c :=
  (SheafOfModules.forget _).preimageIso (PresheafOfModules.isoMk
    (fun W => (LinearEquiv.ofBijective (homQgpEncode a ha W.unop)
      (hom_qgp_bijective a ha hu W.unop)).toModuleIso) (by
    intro W V h
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ ?_
    intro s
    exact hom_qgp_encode_res a ha h.unop.le s))

end Isomorphisms

section Classification
variable (k : Type u) [Field k]
variable {M N : (homQpsX k).Modules}
variable (a : HomQgpFrame (homQgpOpen k) M) (b : HomQgpFrame (homQgpOpen k) N)

theorem hom_qgp_cover : iSup (homQgpOpen k) = ⊤ :=
  top_unique fun x _ => Opens.mem_iSup.mpr (hom_qps_cover k x)

def homQgpRead (i j : I₄) : (HomQpiPair k i j)ˣ :=
  Units.map (homQgpE k i j).toMonoidHom
    (homQgpUnit a a j inf_le_right i inf_le_left (Iso.refl M))

theorem hom_qgp_read (i j : I₄) (W : (homQpsX k).Opens) (hi : W ≤ homQgpOpen k i)
    (hj : W ≤ homQgpOpen k j) (s : M.val.obj (op W)) :
    a.coord i W hi s = homQgpRes (le_inf hi hj)
      ((homQgpE k i j).symm (homQgpRead k a i j)) * a.coord j W hj s := by
  change _ = homQgpRes _ ((homQgpE k i j).symm (homQgpE k i j _)) * _
  rw [RingEquiv.symm_apply_apply, hom_qgp_unit_res]
  exact hom_qgp_unit a a j hj i hi (Iso.refl M) s

def homQgpData : homQpiGlue k :=
  ⟨homQgpRead k a, by
    rw [hom_qgp_cycle_iff k]
    intro i j l
    let V := homQgpOpen k i ⊓ homQgpOpen k j ⊓ homQgpOpen k l
    let hi : V ≤ homQgpOpen k i := inf_le_left.trans inf_le_left
    let hj : V ≤ homQgpOpen k j := inf_le_left.trans inf_le_right
    let hl : V ≤ homQgpOpen k l := inf_le_right
    let s := (a.coord l V hl).symm 1
    have e := hom_qgp_read k a i l V hi hl s
    rw [hom_qgp_read k a i j V hi hj s, hom_qgp_read k a j l V hj hl s,
      show a.coord l V hl s = 1 from LinearEquiv.apply_symm_apply _ _, mul_one, mul_one] at e
    exact e⟩

theorem hom_qgp_matches : HomQgpMatches (homQgpCycle k (homQgpData k a)) a :=
  hom_qgp_read k a

def homQgpReconstruct : M ≅ homQgpRealize k (homQgpData k a) :=
  homQgpIso a (hom_qgp_matches k a) (hom_qgp_cover k)

theorem hom_qgp_roundtrip (g : homQpiGlue k) :
    homQgpData k (homQgpLocal (homQgpCycle k g)) = g := by
  refine Subtype.ext (funext fun i => funext fun j => Units.ext ?_)
  let T := homQgpOpen k i ⊓ homQgpOpen k j
  let u := homQgpLocal (homQgpCycle k g)
  let s := (u.coord j T inf_le_right).symm 1
  have e := hom_qgp_matches k u i j T inf_le_left inf_le_right s
  rw [hom_qgp_transition, show u.coord j T inf_le_right s = 1 from
    LinearEquiv.apply_symm_apply _ _, mul_one, mul_one] at e
  rw [← hom_qgp_coeff k (homQgpData k u) i j, ← hom_qgp_coeff k g i j, e]

theorem hom_qgp_left (i j : I₄) (x : (HomQgpR (homQgpOpen k i))ˣ) :
    homQgpE k i j (homQgpRes inf_le_left x) =
    (homQpiLeft k i j (Units.map (homQgpA k i).toMonoidHom x) : HomQpiPair k i j) :=
  hom_qgp_pull_res (homQpsChart k i) rfl _ (hom_qgp_pair k i j)
    (homQscRes le_sup_left) rfl inf_le_left x

theorem hom_qgp_right (i j : I₄) (x : (HomQgpR (homQgpOpen k j))ˣ) :
    homQgpE k i j (homQgpRes inf_le_right x) =
    (homQpiRight k i j (Units.map (homQgpA k j).toMonoidHom x) : HomQpiPair k i j) :=
  hom_qgp_pull_res (homQpsChart k j) rfl _ (hom_qgp_pair k i j)
    (homQscRes le_sup_right) (hom_qps_pair k i j).symm inf_le_right x

/-- Chart changes give all and only the global isomorphisms of classes. -/
def HomQgpGauge (g h : homQpiGlue k) (r : ∀ i, (HomQgpR (homQgpOpen k i))ˣ) : Prop :=
  ∀ i j (W : (homQpsX k).Opens) hi hj,
    homQgpRes hi (r i) * (homQgpCycle k h).g i j W hi hj =
      (homQgpCycle k g).g i j W hi hj * homQgpRes hj (r j)

theorem hom_qgp_gauge (g h : homQpiGlue k) :
    homQpiClass k g = homQpiClass k h ↔ ∃ r, HomQgpGauge k g h r := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have step (r : ∀ i, (HomQgpR (homQgpOpen k i))ˣ) (i j : I₄) :
      homQpiRight k i j (Units.map (homQgpA k j).toMonoidHom (r j)) /
        homQpiLeft k i j (Units.map (homQgpA k i).toMonoidHom (r i)) =
          (g.1 i j)⁻¹ * h.1 i j ↔
      homQgpRes (show homQgpOpen k i ⊓ homQgpOpen k j ≤ _ from inf_le_left) (r i) *
          (homQgpCycle k h).g i j _ inf_le_left inf_le_right =
        (homQgpCycle k g).g i j _ inf_le_left inf_le_right * homQgpRes inf_le_right (r j) := by
    rw [← (homQgpE k i j).injective.eq_iff, map_mul, map_mul, hom_qgp_left, hom_qgp_right,
      hom_qgp_coeff, hom_qgp_coeff, hom_qpi_square]
    simp only [hom_qpi_apply, ← mul_assoc]
    exact ⟨fun e => by simpa using e 1, fun e x => by rw [e]⟩
  constructor
  · rintro ⟨u,hu⟩
    let r (i : I₄) := Units.map (homQgpA k i).symm.toMonoidHom (u i)
    have hr (i : I₄) : Units.map (homQgpA k i).toMonoidHom (r i) = u i :=
      Units.ext ((homQgpA k i).apply_symm_apply _)
    refine ⟨r, fun i j W hi hj => ?_⟩
    have e := (step r i j).mp (by rw [hr, hr]; exact hu i j)
    have eq := congrArg (homQgpRes (le_inf hi hj)) e
    simp only [map_mul, hom_qgp_trans, HomQgpCycle.res] at eq
    exact eq
  · rintro ⟨r,hr⟩
    exact ⟨fun i => Units.map (homQgpA k i).toMonoidHom (r i),
      fun i j => (step r i j).mpr (hr i j _ inf_le_left inf_le_right)⟩
def homQgpScale (r : ∀ i, (HomQgpR (homQgpOpen k i))ˣ) :
    HomQgpFrame (homQgpOpen k) M where
  coord i W hi := (a.coord i W hi).trans
    (homQpiMul (Units.map (homQgpRes hi).toMonoidHom (r i)))
  natural i W V hi e s := by
    change homQgpRes e (homQgpRes hi (r i) * a.coord i W hi s) =
      homQgpRes (e.trans hi) (r i) * a.coord i V (e.trans hi) (homQgpMap M e s)
    rw [map_mul, hom_qgp_trans, hom_qgp_nat]

theorem hom_qgp_equiv :
    homQpiClass k (homQgpData k b) = homQpiClass k (homQgpData k a) ↔ Nonempty (M ≅ N) := by
  rw [hom_qgp_gauge]
  constructor
  · rintro ⟨r,hr⟩
    have h : HomQgpMatches (homQgpCycle k (homQgpData k b)) (homQgpScale k a r) := by
      intro i j W hi hj s
      change homQgpRes hi (r i) * a.coord i W hi s = _ * (homQgpRes hj (r j) * a.coord j W hj s)
      rw [hom_qgp_matches k a i j W hi hj, ← mul_assoc, ← mul_assoc, hr]
    exact ⟨homQgpIso _ h (hom_qgp_cover k) ≪≫ (homQgpReconstruct k b).symm⟩
  · rintro ⟨e⟩
    refine ⟨fun i => homQgpUnit a b i le_rfl i le_rfl e, ?_⟩
    intro i j W hi hj
    let s := (a.coord j W hj).symm 1
    have hs : a.coord j W hj s = 1 := LinearEquiv.apply_symm_apply _ _
    have eq := hom_qgp_matches k b i j W hi hj (e.hom.val.app (op W) s)
    rw [hom_qgp_unit a b i hi i hi e s, hom_qgp_unit a b j hj j hj e s, hom_qgp_matches k a i j W hi hj s, hs,
      mul_one, mul_one] at eq
    rw [hom_qgp_unit_res, hom_qgp_unit_res]
    exact eq

/-- Global sheaves on the product admitting a frame on each standard chart.
A frame is not part of the object. -/
abbrev HomQgpLine := {M : (homQpsX k).Modules // Nonempty (HomQgpFrame (homQgpOpen k) M)}

def homQgpIsoRel : Setoid (HomQgpLine k) where
  r A B := Nonempty (A.val ≅ B.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev HomQgpPic := Quotient (homQgpIsoRel k)

def homQgpClass (L : HomQgpLine k) : HomQpiPic k :=
  homQpiClass k (homQgpData k L.property.some)

def homQgpCompare : HomQgpPic k ≃ HomQpiPic k :=
  Equiv.ofBijective (Quotient.lift (homQgpClass k)
    (fun A B e => ((hom_qgp_equiv k A.property.some B.property.some).mpr
      (show Nonempty (A.val ≅ B.val) from e)).symm))
    (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with | _ A =>
        induction y using Quotient.inductionOn with | _ B =>
        intro he
        exact Quotient.sound ((hom_qgp_equiv k A.property.some B.property.some).mp he.symm)
      · intro x
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (homQpiChanges k) x
        let L : HomQgpLine k := ⟨homQgpRealize k g, ⟨homQgpLocal (homQgpCycle k g)⟩⟩
        refine ⟨Quotient.mk _ L, ?_⟩
        have he := (hom_qgp_equiv k (homQgpLocal (homQgpCycle k g)) L.property.some).mpr
          ⟨Iso.refl _⟩
        rw [hom_qgp_roundtrip] at he
        exact he)

instance homQgpGroup : CommGroup (HomQgpPic k) := (homQgpCompare k).commGroup

def homQgpEquiv : HomQgpPic k ≃* HomQpiPic k := (homQgpCompare k).mulEquiv

def homQgpBundle (g : homQpiGlue k) : HomQgpPic k :=
  Quotient.mk _ ⟨homQgpRealize k g, ⟨homQgpLocal (homQgpCycle k g)⟩⟩

theorem hom_qgp_bundle (g : homQpiGlue k) :
    homQgpEquiv k (homQgpBundle k g) = homQpiClass k g := by
  let L : HomQgpLine k := ⟨homQgpRealize k g, ⟨homQgpLocal (homQgpCycle k g)⟩⟩
  have he := (hom_qgp_equiv k (homQgpLocal (homQgpCycle k g)) L.property.some).mpr
    ⟨Iso.refl _⟩
  rw [hom_qgp_roundtrip] at he
  exact he

theorem hom_qgp_mul (g h : homQpiGlue k) :
    homQgpBundle k g * homQgpBundle k h = homQgpBundle k (g * h) := by
  apply (homQgpEquiv k).injective
  rw [map_mul, hom_qgp_bundle, hom_qgp_bundle, hom_qgp_bundle, map_mul]

theorem hom_qgp_inv (g : homQpiGlue k) :
    (homQgpBundle k g)⁻¹ = homQgpBundle k g⁻¹ := by
  apply (homQgpEquiv k).injective
  rw [map_inv, hom_qgp_bundle, hom_qgp_bundle, map_inv]

variable (F : Type u) [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

def homQgpDegree : HomQgpPic k ≃* Multiplicative (ℤ × ℤ) :=
  (homQgpEquiv k).trans (homQpiDegree k F)

theorem hom_qgp_degrees :
    homQgpDegree k F (homQgpBundle k (homQpiDiagonal k F)) = .ofAdd (1, 1) ∧
    homQgpDegree k F (homQgpBundle k (homQpiLine k F)) = .ofAdd (-1, 0) := by
  simp only [homQgpDegree, MulEquiv.trans_apply, hom_qgp_bundle]
  exact hom_qpi_degrees k F

theorem hom_qgp_basis (x : HomQgpPic k) : ∃! m : ℤ × ℤ,
    x = homQgpBundle k (homQpiDiagonal k F) ^ m.1 * homQgpBundle k (homQpiLine k F) ^ m.2 := by
  apply hom_qpi_transport (homQgpEquiv k)
  rw [hom_qgp_bundle, hom_qgp_bundle]
  exact hom_qpi_basis k F _

end Classification

section Tensor
open scoped TensorProduct
variable {k : Type u} [Field k] (g h : homQpiGlue k)
    {W V : (homQpsX k).Opens}

theorem hom_qgp_cycle_mul (i j : I₄) (hi : W ≤ homQgpOpen k i) (hj : W ≤ homQgpOpen k j) :
    (homQgpCycle k (g * h)).g i j W hi hj =
      (homQgpCycle k g).g i j W hi hj * (homQgpCycle k h).g i j W hi hj := by
  simp only [homQgpCycle, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, map_mul]

/-- Pair arbitrary sections of the realized sheaves, on arbitrary opens. -/
def homQgpProduct (W : (homQpsX k).Opens) (s : homQgpSections (homQgpCycle k g) W)
    (t : homQgpSections (homQgpCycle k h) W) :
    homQgpSections (homQgpCycle k (g * h)) W :=
  ⟨fun i => s.1 i * t.1 i, by
    intro i j V e hi hj
    rw [map_mul, map_mul, s.2 i j V e hi hj, t.2 i j V e hi hj,
      hom_qgp_cycle_mul, mul_mul_mul_comm]⟩

theorem hom_qgp_product_res (e : V ≤ W) (s : homQgpSections (homQgpCycle k g) W)
    (t : homQgpSections (homQgpCycle k h) W) :
    homQgpRestrict _ e (homQgpProduct g h W s t) =
      homQgpProduct g h V (homQgpRestrict _ e s) (homQgpRestrict _ e t) :=
  Subtype.ext (funext fun i => map_mul (homQgpRes (inf_le_inf_right (homQgpOpen k i) e)) _ _)

def homQgpTensor (i : I₄) (hi : W ≤ homQgpOpen k i) :
    homQgpSections (homQgpCycle k g) W ⊗[HomQgpR W] homQgpSections (homQgpCycle k h) W ≃ₗ[HomQgpR W]
      homQgpSections (homQgpCycle k (g * h)) W :=
  ((TensorProduct.congr ((homQgpLocal (homQgpCycle k g)).coord i W hi)
      ((homQgpLocal (homQgpCycle k h)).coord i W hi)).trans
      (TensorProduct.lid _ _)).trans ((homQgpLocal (homQgpCycle k (g * h))).coord i W hi).symm

set_option maxHeartbeats 850000 in
theorem hom_qgp_tensor (i : I₄) (hi : W ≤ homQgpOpen k i)
    (s : homQgpSections (homQgpCycle k g) W) (t : homQgpSections (homQgpCycle k h) W) :
    homQgpTensor g h i hi (s ⊗ₜ[HomQgpR W] t) = homQgpProduct g h W s t := by
  let a := (homQgpLocal (homQgpCycle k g)).coord i W hi
  let b := (homQgpLocal (homQgpCycle k h)).coord i W hi
  let z := (homQgpLocal (homQgpCycle k (g * h))).coord i W hi
  refine z.symm_apply_eq.mpr ?_
  have he := congrArg (TensorProduct.lid (HomQgpR W) (HomQgpR W))
    (TensorProduct.congr_tmul a b s t)
  exact he.trans (map_mul (homQgpRes (le_inf le_rfl hi)) (s.1 i) (t.1 i)).symm

theorem hom_qgp_tensor_overlap (i j : I₄) (hi : W ≤ homQgpOpen k i) (hj : W ≤ homQgpOpen k j) :
    homQgpTensor g h i hi = homQgpTensor g h j hj := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  exact (hom_qgp_tensor g h i hi s t).trans (hom_qgp_tensor g h j hj s t).symm

end Tensor

section Unique
variable {X : Scheme.{u}} {U : I₄ → X.Opens} {M N : X.Modules}

/-- A global morphism is determined by its restrictions to the four charts. -/
theorem hom_qgp_unique (hu : iSup U = ⊤) (e f : M ⟶ N)
    (h : ∀ i (W : X.Opens), W ≤ U i → ∀ s, e.val.app (op W) s = f.val.app (op W) s) :
    e = f := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ ?_
  intro s
  have hc : W.unop ≤ ⨆ i, W.unop ⊓ U i := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  refine (homQgpAb N).eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) hc _ _ ?_
  intro i
  let p := (homOfLE (show W.unop ⊓ U i ≤ W.unop from inf_le_left)).op
  exact (PresheafOfModules.naturality_apply e.val p s).symm.trans
    ((h i _ inf_le_right _).trans (PresheafOfModules.naturality_apply f.val p s))

end Unique

section Divisor
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

def homQgpEquation (i : I₄) := (homQgpA k i).symm (homQpiEq k i)
def homQgpRow (i : I₄) (m : Fin 2) := (homQgpA k i).symm (homQpiRow k i m)

theorem hom_qgp_diag (i j : I₄) (W : (homQpsX k).Opens) (hi : W ≤ homQgpOpen k i)
    (hj : W ≤ homQgpOpen k j) :
    homQgpRes hi (homQgpEquation k i) =
    (homQgpCycle k (homQpiDiagonal k F)).g i j W hi hj * homQgpRes hj (homQgpEquation k j) := by
  have e : homQgpRes (show homQgpOpen k i ⊓ homQgpOpen k j ≤ _ from inf_le_left)
      (homQgpEquation k i) = (homQgpCycle k (homQpiDiagonal k F)).g i j _ inf_le_left inf_le_right *
      homQgpRes inf_le_right (homQgpEquation k j) := by
    apply (homQgpE k i j).injective
    rw [map_mul, hom_qgp_coeff, homQgpE, hom_qgp_pull_res (homQpsChart k i) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
        (homQscRes le_sup_left) rfl, hom_qgp_pull_res (homQpsChart k j) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
        (homQscRes le_sup_right) (hom_qps_pair k i j).symm]
    simp only [homQgpEquation, homQgpA, RingEquiv.apply_symm_apply]
    exact hom_qpi_diagonal k F i j
  have e' := congrArg (homQgpRes (le_inf hi hj)) e
  simp only [map_mul, hom_qgp_trans, HomQgpCycle.res] at e'
  exact e'

/-- A genuine global section whose local coordinates are the four diagonal equations. -/
def homQgpDiagonalSection :
    (homQgpRealize k (homQpiDiagonal k F)).val.obj (op ⊤) :=
  ⟨fun i => homQgpRes inf_le_right (homQgpEquation k i), by
    intro i j V _ hi hj
    rw [hom_qgp_trans, hom_qgp_trans]
    exact hom_qgp_diag k F i j V hi hj⟩

theorem hom_qgp_diag_coord (i : I₄) (V : (homQpsX k).Opens) (hi : V ≤ homQgpOpen k i) :
    (homQgpLocal (homQgpCycle k (homQpiDiagonal k F))).coord i V hi
      (homQgpMap _ le_top (homQgpDiagonalSection k F)) = homQgpRes hi (homQgpEquation k i) := by
  change homQgpRes (le_inf le_rfl hi) (homQgpRes (inf_le_inf_right _ le_top)
    (homQgpRes inf_le_right (homQgpEquation k i))) = _
  rw [hom_qgp_trans, hom_qgp_trans]

theorem hom_qgp_off_diagonal (i : I₄) (V : (homQpsX k).Opens)
    (h : V ≤ (homQpsX k).basicOpen (homQgpEquation k i)) :
    Function.Bijective (fun r : HomQgpR V =>
      r • homQgpMap _ (le_top : V ≤ ⊤) (homQgpDiagonalSection k F)) := by
  let hi := h.trans ((homQpsX k).basicOpen_le (homQgpEquation k i))
  have hu : IsUnit (homQgpRes hi (homQgpEquation k i)) := by
    have e := ((homQpsX k).toRingedSpace.isUnit_res_basicOpen (homQgpEquation k i)).map
      (homQgpRes h)
    change IsUnit (homQgpRes h (homQgpRes _ (homQgpEquation k i))) at e
    rw [hom_qgp_trans] at e
    exact e
  let u := (homQgpLocal (homQgpCycle k (homQpiDiagonal k F))).coord i V hi
  have he : (fun r : HomQgpR V =>
      r • homQgpMap _ (le_top : V ≤ ⊤) (homQgpDiagonalSection k F)) =
      ⇑((homQpiMul hu.unit).trans u.symm) := by
    funext r
    apply u.injective
    rw [map_smul, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, smul_eq_mul,
      hom_qpi_apply, mul_comm]
    exact congrArg (· * r) (hom_qgp_diag_coord k F i V hi)
  rw [he]
  exact LinearEquiv.bijective _


/-- The normalized row on the j-chart is the transition times the i-row. -/
theorem hom_qgp_row (i j : I₄) (m : Fin 2) (W : (homQpsX k).Opens) (hi : W ≤ homQgpOpen k i)
    (hj : W ≤ homQgpOpen k j) :
    homQgpRes hj (homQgpRow k j m) =
    (homQgpCycle k (homQpiLine k F)).g i j W hi hj * homQgpRes hi (homQgpRow k i m) := by
  have e : homQgpRes (show homQgpOpen k i ⊓ homQgpOpen k j ≤ _ from inf_le_right)
      (homQgpRow k j m) = (homQgpCycle k (homQpiLine k F)).g i j _ inf_le_left inf_le_right *
      homQgpRes inf_le_left (homQgpRow k i m) := by
    apply (homQgpE k i j).injective
    rw [map_mul, hom_qgp_coeff, homQgpE,
        hom_qgp_pull_res (homQpsChart k i) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
          (homQscRes le_sup_left) rfl,
        hom_qgp_pull_res (homQpsChart k j) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
          (homQscRes le_sup_right) (hom_qps_pair k i j).symm]
    simp only [homQgpRow, homQgpA, RingEquiv.apply_symm_apply]
    exact hom_qpi_line k F i j m
  have e' := congrArg (homQgpRes (le_inf hi hj)) e
  simp only [map_mul, hom_qgp_trans, HomQgpCycle.res] at e'
  exact e'

end Divisor

section AffineStep
open scoped TensorProduct
variable {X : Scheme.{u}}

/-- The intrinsic rank-one condition makes no reference to the fixed cover. -/
def HomQgpRankOne (M : X.Modules) : Prop :=
  ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (HomQgpFrame (fun _ => V) M)

theorem hom_qgp_rank {U : I₄ → X.Opens} {M : X.Modules}
    (hu : iSup U = ⊤) (a : HomQgpFrame U M) : HomQgpRankOne M := by
  intro x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial)
  exact ⟨U i, hi, ⟨⟨fun _ => a.coord i, fun _ => a.natural i⟩⟩⟩

variable (k : Type u) [Field k]

/-- The missing affine comparison. An invertible sheaf and its dual have
tensor-inverse sections on each chart. Any basis there restricts to a
basis on every subopen. Only the fixed polynomial affines occur here. -/
def HomQgpAffineStep : Prop :=
  ∀ (M : (homQpsX k).Modules), HomQgpRankOne M → ∀ i : I₄,
    let W := homQgpOpen k i
    (∃ (N : ModuleCat.{u} (HomQgpR W)),
      Nonempty (M.val.obj (op W) ⊗[HomQgpR W] N ≃ₗ[HomQgpR W] HomQgpR W)) ∧
    ∀ (a : HomQgpR W ≃ₗ[HomQgpR W] M.val.obj (op W)) (V : (homQpsX k).Opens) (h : V ≤ W),
      Function.Bijective (fun r : HomQgpR V => r • homQgpMap M h (a 1))

theorem hom_qgp_affine (step : HomQgpAffineStep k) (M : (homQpsX k).Modules) :
    HomQgpRankOne M ↔ Nonempty (HomQgpFrame (homQgpOpen k) M) := by
  refine ⟨fun h => ?_, fun ⟨a⟩ => hom_qgp_rank (hom_qgp_cover k) a⟩
  let F := FractionRing (HomQpgLaurent k)
  have he (i : I₄) : Nonempty (HomQgpR (homQgpOpen k i) ≃ₗ[HomQgpR (homQgpOpen k i)]
      M.val.obj (op (homQgpOpen k i))) := by
    obtain ⟨N,⟨p⟩⟩ := (step M h i).1
    exact hom_qpi_frame (((homQgpA k i).trans (homQpiCoord k i)).trans
      (homQscChartIso k F i).toRingEquiv) (hom_qpg_chart_trivial i) p
  let a (i : I₄) := (he i).some
  let z (i : I₄) (V : (homQpsX k).Opens) (hv : V ≤ homQgpOpen k i) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton (HomQgpR V) _ (homQgpMap M hv (a i 1)))
      ((step M h i).2 (a i) V hv)
  refine ⟨⟨fun i V hv => (z i V hv).symm, ?_⟩⟩
  intro i W V hi hv s
  obtain ⟨r,rfl⟩ := (z i W hi).surjective s
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
  change homQgpRes hv r • homQgpMap M _ (a i 1) =
    homQgpMap M hv (r • homQgpMap M hi (a i 1))
  rw [← hom_qgp_comp M hi hv]
  exact (M.val.map_smul (homOfLE hv).op r (homQgpMap M hi (a i 1))).symm


/-- Isomorphism classes of locally free rank-one sheaves on the actual scheme,
with arbitrary local trivializing opens. -/
def homQgpIntrinsicRel :
    Setoid {M : (homQpsX k).Modules // HomQgpRankOne M} where
  r A B := Nonempty (A.val ≅ B.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev HomQgpIntrinsic := Quotient (homQgpIntrinsicRel k)

def homQgpIntrinsicComparison (step : HomQgpAffineStep k) : HomQgpIntrinsic k ≃ HomQgpPic k :=
  Quotient.congr (Equiv.subtypeEquivRight (hom_qgp_affine k step)) (fun _ _ => Iff.rfl)

def homQgpIntrinsicDegree (step : HomQgpAffineStep k) :
    HomQgpIntrinsic k ≃ Multiplicative (ℤ × ℤ) :=
  (homQgpIntrinsicComparison k step).trans
    (homQgpDegree k (FractionRing (HomQpgLaurent k))).toEquiv

end AffineStep
end
end Manin
