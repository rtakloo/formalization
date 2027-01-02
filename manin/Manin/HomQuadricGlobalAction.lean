import Manin.HomQuadricActualAnticanonicalHeight

/-!
# The diagonal right action on the product of two projective lines

We glue morphisms on arbitrary test schemes. Each row is normalized only
on a principal open where the chosen entry is invertible. All coordinate
equalities below hold in rings of sections, including on nonreduced tests.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Matrix CategoryTheory.Limits
open scoped RightActions
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
local notation "SL" => SpecialLinearGroup (Fin 2)

section Points
variable {T S : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

def homQgaSpec (r : A →+* Γ(T,⊤)) : T ⟶ Spec (.of A) :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom r)

def homQgaEval (x : T ⟶ Spec (.of A)) : A →+* Γ(T,⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ x.appTop).hom

theorem hom_qga_spec (x : T ⟶ Spec (.of A)) : homQgaSpec (homQgaEval x) = x := by
  rw [homQgaSpec, homQgaEval, CommRingCat.ofHom_hom, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem hom_qga_eval (r : A →+* Γ(T,⊤)) : homQgaEval (homQgaSpec r) = r := by
  rw [homQgaSpec, homQgaEval, Scheme.comp_appTop, Scheme.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, CommRingCat.hom_ofHom]

theorem hom_qga_pre (ρ : S ⟶ T) (r : A →+* Γ(T,⊤)) :
    ρ ≫ homQgaSpec r = homQgaSpec (ρ.appTop.hom.comp r) := by
  rw [homQgaSpec, homQgaSpec, ← Category.assoc, Scheme.toSpecΓ_naturality,
    Category.assoc, ← Spec.map_comp, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]

theorem hom_qga_post (r : A →+* Γ(T,⊤)) (f : B →+* A) :
    homQgaSpec r ≫ Spec.map (CommRingCat.ofHom f) = homQgaSpec (r.comp f) := by
  rw [homQgaSpec, homQgaSpec, Category.assoc, ← Spec.map_comp, CommRingCat.ofHom_comp]

theorem hom_qga_inj {r s : A →+* Γ(T,⊤)} (h : homQgaSpec r = homQgaSpec s) : r = s :=
  (hom_qga_eval r).symm.trans ((congrArg homQgaEval h).trans (hom_qga_eval s))

variable {k : Type u} [Field k] {i j : Fin 2}

def homQgaPoint (i : Fin 2) (f : Polynomial k →+* Γ(T,⊤)) : T ⟶ homQpcZ k :=
  homQgaSpec f ≫ homQpcChart k i

theorem hom_qga_point_pre (ρ : S ⟶ T) (i : Fin 2) (f : Polynomial k →+* Γ(T,⊤)) :
    ρ ≫ homQgaPoint i f = homQgaPoint i (ρ.appTop.hom.comp f) := by
  rw [homQgaPoint, homQgaPoint, ← Category.assoc, hom_qga_pre]

theorem hom_qga_point_base (f : Polynomial k →+* Γ(T,⊤)) (i : Fin 2) :
    homQgaPoint i f ≫ homQpcStruct k = homQgaSpec (f.comp Polynomial.C) := by
  rw [homQgaPoint, Category.assoc, hom_qpc_chart_base, hom_qga_post]
  rfl

/-- Equality of normalized projective rows, without choosing a global
trivialization of a projective point. -/
def HomQgaRow (p : Fin 2 → A) (j : Fin 2) (b : A) : Prop :=
  ∀ d, p d = p j * homQdiRow j b d

theorem hom_qga_change (f r : Polynomial k →+* Γ(T,⊤))
    (h : homQgaPoint i f = homQgaPoint j r) :
    HomQgaRow (homQdiRow i (f Polynomial.X)) j (r Polynomial.X) := by
  by_cases e : i = j
  · subst j
    have e' := hom_qga_inj ((cancel_mono (homQpcChart k i)).mp h)
    subst r
    intro d
    simp [homQdiRow]
  let P := hom_qpc_poly_pullback k i j
  let w := P.lift (homQgaSpec f) (homQgaSpec r) h
  let l := homQgaEval w
  have hl : l.comp (homQpcLeft k i j) = f := by
    apply hom_qga_inj
    rw [← hom_qga_post, hom_qga_spec]
    exact P.lift_fst _ _ h
  have hr : l.comp (homQpcRight k i j) = r := by
    apply hom_qga_inj
    rw [← hom_qga_post, hom_qga_spec]
    exact P.lift_snd _ _ h
  have hi := congrArg l (hom_qpc_poly_inverse k e)
  rw [map_mul, ← RingHom.comp_apply, hl, ← RingHom.comp_apply, hr, map_one] at hi
  intro d
  fin_cases i <;> fin_cases j <;> fin_cases d <;> first | exact (e rfl).elim | simp [homQdiRow, hi]

theorem hom_qga_same (f r : Polynomial k →+* Γ(T,⊤))
    (hb : homQgaPoint i f ≫ homQpcStruct k = homQgaPoint j r ≫ homQpcStruct k)
    (h : HomQgaRow (homQdiRow i (f Polynomial.X)) j (r Polynomial.X)) :
    homQgaPoint i f = homQgaPoint j r := by
  rw [hom_qga_point_base, hom_qga_point_base] at hb
  have hc (a : k) := RingHom.congr_fun (hom_qga_inj hb) a
  have ht : if i = j then f Polynomial.X = r Polynomial.X
      else f Polynomial.X * r Polynomial.X = 1 := by
    have h₀ := h 0
    have h₁ := h 1
    fin_cases i <;> fin_cases j <;> simp [homQdiRow] at h₀ h₁ ⊢ <;> first | assumption | symm; assumption
  obtain ⟨l,hl,hr⟩ := hom_qps_lift k i j f r hc ht
  rw [homQgaPoint, homQgaPoint, ← hl, ← hr, ← hom_qga_post, ← hom_qga_post,
    Category.assoc, Category.assoc, (hom_qpc_poly_pullback k i j).w]

end Points

section Rows
variable {A B : Type u} [CommRing A] [CommRing B]
  {p q r : Fin 2 → A} {g h : SL A} {i j : Fin 2} {a b : A}

def HomQgaStep (p : Fin 2 → A) (g : SL A) (q : Fin 2 → A) : Prop :=
  ∃ u : Aˣ, p ᵥ* g.1 = u.val • q

theorem hom_qga_step (e : HomQgaStep p g q) (d : HomQgaStep q h r) :
    HomQgaStep p (g*h) r := by
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := d
  exact ⟨u*v, by rw [SpecialLinearGroup.coe_mul, ← vecMul_vecMul, hu, vecMul_smul,
    hv, smul_smul, Units.val_mul]⟩

theorem hom_qga_back (e : HomQgaStep p g q) : HomQgaStep q g⁻¹ p := by
  obtain ⟨u,hu⟩ := e
  refine ⟨u⁻¹, ?_⟩
  have he := congrArg (fun v => v ᵥ* (g⁻¹).1) hu
  dsimp only at he
  rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
    SpecialLinearGroup.coe_one, vecMul_one, vecMul_smul] at he
  rw [he, smul_smul, Units.inv_mul, one_smul]

theorem hom_qga_row (e : HomQgaStep p g (homQdiRow j b)) :
    HomQgaRow (p ᵥ* g.1) j b ∧ IsUnit ((p ᵥ* g.1) j) := by
  obtain ⟨u,hu⟩ := e
  rw [hu]
  simp [HomQgaRow, homQdiRow]

theorem hom_qga_normal (e : HomQgaRow (homQdiRow i a ᵥ* g.1) j b) :
    HomQgaStep (homQdiRow i a) g (homQdiRow j b) := by
  let p := homQdiRow i a
  have he : p ᵥ* g.1 = (p ᵥ* g.1) j • homQdiRow j b := funext e
  have hu : IsUnit ((p ᵥ* g.1) j) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(homQdiRow j b ᵥ* (g⁻¹).1) i, ?_⟩
    have h := congrArg (fun v => (v ᵥ* (g⁻¹).1) i) he
    dsimp only at h
    rw [vecMul_vecMul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
      vecMul_one, vecMul_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    simp [p, homQdiRow]
  exact ⟨hu.unit, he⟩

theorem hom_qga_map_row (f : A →+* B) (i : Fin 2) (a : A) :
    homQdiRow i (f a) = f ∘ homQdiRow i a := by
  funext d
  simp only [homQdiRow, Function.comp_apply, apply_ite f, map_one]

theorem hom_qga_map_step (f : A →+* B) (e : HomQgaStep (homQdiRow i a) g (homQdiRow j b)) :
    HomQgaStep (homQdiRow i (f a)) (SpecialLinearGroup.map f g) (homQdiRow j (f b)) := by
  obtain ⟨u,hu⟩ := e
  refine ⟨Units.map f.toMonoidHom u, ?_⟩
  funext d
  rw [hom_qga_map_row, hom_qga_map_row, hom_qah_row_map, hu, Pi.smul_apply,
    smul_eq_mul, map_mul]
  rfl

end Rows

section Patches
variable {T S : Scheme.{u}} {k : Type u} [Field k] {x y z : T ⟶ homQpcZ k}
  {g h : SL Γ(T,⊤)} {i j : Fin 2} {f r : Polynomial k →+* Γ(T,⊤)}

abbrev homQgaReindex (ρ : S ⟶ T) := SpecialLinearGroup.map (n := Fin 2) ρ.appTop.hom

theorem hom_qga_reindex_comp {W : Scheme.{u}} (σ : W ⟶ S) (ρ : S ⟶ T) (g : SL Γ(T,⊤)) :
    homQgaReindex σ (homQgaReindex ρ g) = homQgaReindex (σ ≫ ρ) g := by
  rw [homQgaReindex, homQgaReindex, homQgaReindex, Scheme.comp_appTop]
  rfl

def HomQgaPatch (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) (y : T ⟶ homQpcZ k) : Prop :=
  x ≫ homQpcStruct k = y ≫ homQpcStruct k ∧
    ∃ (i j : Fin 2) (f r : Polynomial k →+* Γ(T,⊤)),
      x = homQgaPoint i f ∧ y = homQgaPoint j r ∧
        HomQgaStep (homQdiRow i (f Polynomial.X)) g (homQdiRow j (r Polynomial.X))

theorem hom_qga_patch_pre (e : HomQgaPatch x g y) (ρ : S ⟶ T) :
    HomQgaPatch (ρ ≫ x) (homQgaReindex ρ g) (ρ ≫ y) := by
  obtain ⟨hb,i,j,f,r,hx,hy,hs⟩ := e
  refine ⟨by rw [Category.assoc, Category.assoc, hb], i,j,ρ.appTop.hom.comp f,
    ρ.appTop.hom.comp r, by rw [hx,hom_qga_point_pre], by rw [hy,hom_qga_point_pre],
    hom_qga_map_step ρ.appTop.hom hs⟩

theorem hom_qga_reframe (e : homQgaPoint i f = homQgaPoint j r) :
    HomQgaStep (homQdiRow i (f Polynomial.X)) 1 (homQdiRow j (r Polynomial.X)) := by
  apply hom_qga_normal
  rw [SpecialLinearGroup.coe_one, vecMul_one]
  exact hom_qga_change f r e

theorem hom_qga_patch_step (e : HomQgaPatch x g y) (hx : x = homQgaPoint i f)
    (hy : y = homQgaPoint j r) :
    HomQgaStep (homQdiRow i (f Polynomial.X)) g (homQdiRow j (r Polynomial.X)) := by
  obtain ⟨_,_,_,_,_,a,b,c⟩ := e
  simpa only [one_mul,mul_one] using hom_qga_step
    (hom_qga_step (hom_qga_reframe (hx.symm.trans a)) c) (hom_qga_reframe (b.symm.trans hy))

theorem hom_qga_patch_mul (e : HomQgaPatch x g y) (d : HomQgaPatch y h z) :
    HomQgaPatch x (g*h) z := by
  obtain ⟨hb,i,j,f,r,a,b,c⟩ := e
  obtain ⟨hc,_,l,_,t,a',b',c'⟩ := d
  refine ⟨hb.trans hc,i,l,f,t,a,b',?_⟩
  simpa only [mul_one] using hom_qga_step (hom_qga_step c (hom_qga_reframe (b.symm.trans a'))) c'

theorem hom_qga_patch_unique (e : HomQgaPatch x g y) (d : HomQgaPatch x g z) : y = z := by
  obtain ⟨hb,i,j,f,r,a,b,c⟩ := e
  obtain ⟨hc,_,l,_,t,a',b',c'⟩ := d
  have hs := hom_qga_step (hom_qga_step (hom_qga_back c)
    (hom_qga_reframe (a.symm.trans a'))) c'
  rw [mul_one, inv_mul_cancel] at hs
  have hr := (hom_qga_row hs).1
  rw [SpecialLinearGroup.coe_one, vecMul_one] at hr
  rw [b,b']
  exact hom_qga_same r t (by rw [← b, ← b', ← hb, hc]) hr


theorem hom_qga_target (i j : Fin 2) (f : Polynomial k →+* Γ(T,⊤)) (g : SL Γ(T,⊤))
    (hu : IsUnit ((homQdiRow i (f Polynomial.X) ᵥ* g.1) j)) :
    ∃ y, HomQgaPatch (homQgaPoint i f) g y := by
  let p := homQdiRow i (f Polynomial.X) ᵥ* g.1
  let b := (hu.unit⁻¹).val * p (1-j)
  let r := Polynomial.eval₂RingHom (f.comp Polynomial.C) b
  refine ⟨homQgaPoint j r, ?_, i,j,f,r,rfl,rfl,hu.unit,?_⟩
  · rw [hom_qga_point_base, hom_qga_point_base]
    congr 1
    exact RingHom.ext fun a => (Polynomial.eval₂_C (f.comp Polynomial.C) b).symm
  · have hr : r Polynomial.X = b := Polynomial.eval₂_X _ _
    rw [hr, show homQdiRow j b = _ from hom_qdi_normalize p j hu.unit rfl]
    funext d
    change p d = hu.unit.val * ((hu.unit⁻¹).val * p d)
    rw [← mul_assoc, Units.mul_inv, one_mul]

theorem hom_qga_basic (a : Γ(T,⊤)) :
    IsUnit ((T.basicOpen a).ι.appTop a) := by
  let U := T.basicOpen a
  have e : U.ι.appTop = T.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
      U.topIso.inv := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, ← Functor.map_comp]
    rfl
  rw [e, CommRingCat.comp_apply]
  exact (U.topIso.inv.hom).isUnit_map (RingedSpace.isUnit_res_basicOpen _ a)

theorem hom_qga_local (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) (t : T) :
    ∃ (W : Scheme.{u}) (ρ : W ⟶ T), IsOpenImmersion ρ ∧ t ∈ Set.range ρ.base ∧
      ∃ y, HomQgaPatch (ρ ≫ x) (homQgaReindex ρ g) y := by
  obtain ⟨i,hi⟩ := hom_qps_cover_one k (x.base t)
  let U := x ⁻¹ᵁ (homQpcChart k i).opensRange
  let s : U.toScheme := ⟨t, hi⟩
  let v := IsOpenImmersion.lift (homQpcChart k i) (U.ι ≫ x)
    (by rintro _ ⟨z,rfl⟩; exact z.property)
  let f := homQgaEval v
  have hf : U.ι ≫ x = homQgaPoint i f := by
    rw [homQgaPoint, hom_qga_spec]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  let G := homQgaReindex U.ι g
  let m := IsLocalRing.maximalIdeal (U.toScheme.presheaf.stalk s)
  let η := (U.toScheme.presheaf.germ ⊤ s trivial).hom
  let I := Ideal.comap η m
  have hI : I ≠ ⊤ := by
    intro h
    have h' : η 1 ∈ m := show (1 : Γ(U.toScheme,⊤)) ∈ I from h.symm ▸ Submodule.mem_top
    rw [map_one] at h'
    exact (show ¬IsUnit (1 : U.toScheme.presheaf.stalk s) from h') isUnit_one
  obtain ⟨j,hj⟩ := hom_qah_unimodular G i (f Polynomial.X) I hI
  let a := (homQdiRow i (f Polynomial.X) ᵥ* G.1) j
  let V := U.toScheme.basicOpen a
  have hs : s ∈ V := (U.toScheme.mem_basicOpen_top a s).mpr (not_not.mp hj)
  refine ⟨V.toScheme,V.ι ≫ U.ι,inferInstance,⟨⟨s,hs⟩,rfl⟩,?_⟩
  rw [Category.assoc, hf, hom_qga_point_pre, ← hom_qga_reindex_comp]
  apply hom_qga_target i j
  rw [RingHom.comp_apply, hom_qga_map_row]
  exact (hom_qah_row_map V.ι.appTop.hom (homQdiRow i (f Polynomial.X)) G j).symm ▸
    hom_qga_basic a

def HomQgaMoves (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) (y : T ⟶ homQpcZ k) : Prop :=
  ∃ D : Scheme.OpenCover.{u} T, ∀ d, HomQgaPatch (D.map d ≫ x) (homQgaReindex (D.map d) g) (D.map d ≫ y)

theorem hom_qga_exists (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) :
    ∃ y, HomQgaMoves x g y := by
  choose W ρ ho ht y hy using hom_qga_local x g
  let D : Scheme.OpenCover.{u} T := ⟨T,W,ρ,id,ht,ho⟩
  have he : ∀ a b, pullback.fst (D.map a) (D.map b) ≫ y a = pullback.snd _ _ ≫ y b := by
    intro a b
    have ha := hom_qga_patch_pre (hy a) (pullback.fst (ρ a) (ρ b))
    have hb := hom_qga_patch_pre (hy b) (pullback.snd (ρ a) (ρ b))
    rw [← Category.assoc, hom_qga_reindex_comp, pullback.condition] at ha
    rw [← Category.assoc, hom_qga_reindex_comp] at hb
    exact hom_qga_patch_unique ha hb
  exact ⟨D.glueMorphisms y he,D,fun d => by rw [D.ι_glueMorphisms]; exact hy d⟩

theorem hom_qga_moves_pre (e : HomQgaMoves x g y) (ρ : S ⟶ T) :
    HomQgaMoves (ρ ≫ x) (homQgaReindex ρ g) (ρ ≫ y) := by
  obtain ⟨D,d⟩ := e
  refine ⟨D.pullbackCover ρ,fun i => ?_⟩
  have a := hom_qga_patch_pre (d i) (D.pullbackHom ρ i)
  rw [← Category.assoc, ← Category.assoc _ _ y, hom_qga_reindex_comp, D.pullbackHom_map] at a
  rw [← Category.assoc, ← Category.assoc _ _ y, hom_qga_reindex_comp]
  exact a


theorem hom_qga_moves_step (e : HomQgaMoves x g y) (hx : x = homQgaPoint i f)
    (hy : y = homQgaPoint j r) :
    HomQgaStep (homQdiRow i (f Polynomial.X)) g (homQdiRow j (r Polynomial.X)) := by
  obtain ⟨D,d⟩ := e
  apply hom_qga_normal
  intro l
  apply Scheme.OpenCover.ext_elem _ _ D
  intro a
  have e₁ := hom_qga_patch_step (d a) (by rw [hx, hom_qga_point_pre])
    (by rw [hy, hom_qga_point_pre])
  have e₂ := (hom_qga_row e₁).1 l
  simp only [RingHom.comp_apply, hom_qga_map_row (D.map a).appTop.hom, homQgaReindex, hom_qah_row_map,
    Function.comp_apply] at e₂
  exact e₂.trans (map_mul (D.map a).appTop.hom _ _).symm

theorem hom_qga_unique (e : HomQgaMoves x g y) (d : HomQgaMoves x g z) : y = z := by
  obtain ⟨C,c⟩ := e
  apply C.hom_ext
  intro i
  obtain ⟨D,h⟩ := hom_qga_moves_pre d (C.map i)
  apply D.hom_ext
  intro j
  exact hom_qga_patch_unique (hom_qga_patch_pre (c i) (D.map j)) (h j)

def homQgaRight (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) : T ⟶ homQpcZ k :=
  (hom_qga_exists x g).choose

theorem hom_qga_moves (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) :
    HomQgaMoves x g (homQgaRight x g) := (hom_qga_exists x g).choose_spec

theorem hom_qga_base (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) :
    homQgaRight x g ≫ homQpcStruct k = x ≫ homQpcStruct k := by
  obtain ⟨C,c⟩ := hom_qga_moves x g
  apply C.hom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc _ x]
  exact (c i).1.symm

theorem hom_qga_natural (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) (ρ : S ⟶ T) :
    ρ ≫ homQgaRight x g = homQgaRight (ρ ≫ x) (homQgaReindex ρ g) :=
  hom_qga_unique (hom_qga_moves_pre (hom_qga_moves x g) ρ) (hom_qga_moves _ _)

theorem hom_qga_patch_right (e : HomQgaPatch x g y) : homQgaRight x g = y := by
  obtain ⟨C,c⟩ := hom_qga_moves x g
  apply C.hom_ext
  intro i
  exact hom_qga_patch_unique (c i) (hom_qga_patch_pre e (C.map i))

theorem hom_qga_one (x : T ⟶ homQpcZ k) : homQgaRight x 1 = x := by
  obtain ⟨C,c⟩ := hom_qga_moves x 1
  apply C.hom_ext
  intro a
  have e := c a
  rw [map_one] at e
  obtain ⟨hb,i,j,f,r,hx,hy,hs⟩ := e
  have hr := (hom_qga_row hs).1
  rw [SpecialLinearGroup.coe_one, vecMul_one] at hr
  rw [hy,hx]
  exact (hom_qga_same f r (by rw [← hx,← hy,hb]) hr).symm

theorem hom_qga_mul (x : T ⟶ homQpcZ k) (g h : SL Γ(T,⊤)) :
    homQgaRight (homQgaRight x g) h = homQgaRight x (g*h) := by
  obtain ⟨C,c⟩ := hom_qga_moves x g
  apply C.hom_ext
  intro i
  obtain ⟨D,d⟩ := hom_qga_moves_pre (hom_qga_moves (homQgaRight x g) h) (C.map i)
  apply D.hom_ext
  intro j
  rw [hom_qga_natural x, hom_qga_natural (C.map i ≫ x), map_mul, map_mul]
  exact (hom_qga_patch_right (hom_qga_patch_mul (hom_qga_patch_pre (c i) (D.map j)) (d j))).symm

end Patches

section Represent
variable (k : Type u) [Field k]
local notation "V" => Fin 2 × Fin 2
open MvPolynomial

def homQgaRelation : MvPolynomial V k :=
  X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1

def homQgaIdeal : Ideal (MvPolynomial V k) := Ideal.span {homQgaRelation k}
abbrev HomQgaRing := MvPolynomial V k ⧸ homQgaIdeal k
def homQgaCoeff : k →+* HomQgaRing k := (Ideal.Quotient.mk (homQgaIdeal k)).comp C

def homQgaGeneric : SpecialLinearGroup (Fin 2) (HomQgaRing k) := by
  let q := Ideal.Quotient.mk (homQgaIdeal k)
  refine ⟨Matrix.of (fun i j => q (X (i,j))),?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ← map_mul, ← map_sub]
  apply sub_eq_zero.mp
  rw [← map_one q, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (homQgaRelation k)))

theorem hom_qga_ring {A : Type u} [CommRing A] (p : k →+* A)
    (g : SpecialLinearGroup (Fin 2) A) :
    ∃! f : HomQgaRing k →+* A, f.comp (homQgaCoeff k) = p ∧
      SpecialLinearGroup.map f (homQgaGeneric k) = g := by
  let u := eval₂Hom p (fun ij : V => g ij.1 ij.2)
  have hu : homQgaIdeal k ≤ RingHom.ker u := by
    rw [homQgaIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp only [homQgaRelation, u, map_sub, map_mul, eval₂Hom_X', map_one]
    exact sub_eq_zero.mpr ((Matrix.det_fin_two _).symm.trans g.property)
  let f := Ideal.Quotient.lift _ u hu
  have a : f.comp (homQgaCoeff k) = p := RingHom.ext fun x => eval₂Hom_C _ _ _
  have b : SpecialLinearGroup.map f (homQgaGeneric k) = g :=
    SpecialLinearGroup.ext _ _ fun i j => eval₂Hom_X' p (fun ij : V => g ij.1 ij.2) (i,j)
  refine ⟨f,⟨a,b⟩,?_⟩
  rintro h ⟨hc,hx⟩
  let q := Ideal.Quotient.mk (homQgaIdeal k)
  have he : h.comp q = f.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (hc.trans a.symm) r
    · rintro ⟨i,j⟩
      exact congrArg (fun z : SpecialLinearGroup (Fin 2) A => z i j) (hx.trans b.symm)
  apply RingHom.ext
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun he x

def homQgaGroup : Scheme.{u} := Spec (.of (HomQgaRing k))
def homQgaStruct : homQgaGroup k ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (homQgaCoeff k))
def homQgaUniversal : SpecialLinearGroup (Fin 2) Γ(homQgaGroup k,⊤) :=
  SpecialLinearGroup.map (Scheme.ΓSpecIso (.of (HomQgaRing k))).inv.hom (homQgaGeneric k)

def homQgaRead {R : CommRingCat.{u}} {T : Scheme.{u}} (y : T ⟶ Spec R) : R →+* Γ(T,⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ y.appTop).hom

theorem hom_qga_read {R : CommRingCat.{u}} {T : Scheme.{u}} (y z : T ⟶ Spec R) :
    homQgaRead y = homQgaRead z ↔ y = z := by
  refine ⟨fun h => ext_of_isAffine ?_,fun h => congrArg _ h⟩
  exact (cancel_epi (Scheme.ΓSpecIso R).inv).mp (CommRingCat.hom_ext h)

theorem hom_qga_universal (T : Scheme.{u}) (p : T ⟶ Spec (.of k))
    (g : SpecialLinearGroup (Fin 2) Γ(T,⊤)) :
    ∃! y : T ⟶ homQgaGroup k, y ≫ homQgaStruct k = p ∧
      SpecialLinearGroup.map y.appTop.hom (homQgaUniversal k) = g := by
  obtain ⟨f,hf,hu⟩ := hom_qga_ring k (homQgaRead p) g
  let y := T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hy : homQgaRead y = f := by
    unfold homQgaRead y
    rw [Scheme.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  have h (z : T ⟶ homQgaGroup k) : z ≫ homQgaStruct k = p ↔
      (homQgaRead z).comp (homQgaCoeff k) = homQgaRead p := by
    rw [← hom_qga_read, homQgaStruct]
    unfold homQgaRead
    rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  refine ⟨y,⟨(h y).mpr (by rw [hy]; exact hf.1),?_⟩,?_⟩
  · change SpecialLinearGroup.map (homQgaRead y) (homQgaGeneric k) = g
    rw [hy, hf.2]
  · rintro z ⟨hz,hg⟩
    apply (hom_qga_read _ _).mp
    exact (hu _ ⟨(h z).mp hz,hg⟩).trans hy.symm

end Represent

section Action
variable {k : Type u} [Field k] {T S : Scheme.{u}}
local notation "π₁" => pullback.fst (homQpcStruct k) (homQpcStruct k)
local notation "π₂" => pullback.snd (homQpcStruct k) (homQpcStruct k)

def homQgaAct (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) : T ⟶ homQpsX k :=
  pullback.lift (homQgaRight (x ≫ π₁) g) (homQgaRight (x ≫ π₂) g)
    (by rw [hom_qga_base, hom_qga_base, Category.assoc, Category.assoc, pullback.condition])

theorem hom_qga_fst (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) :
    homQgaAct x g ≫ π₁ = homQgaRight (x ≫ π₁) g := pullback.lift_fst _ _ _

theorem hom_qga_snd (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) :
    homQgaAct x g ≫ π₂ = homQgaRight (x ≫ π₂) g := pullback.lift_snd _ _ _

theorem hom_qga_over (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) :
    homQgaAct x g ≫ homQpsStructure k = x ≫ homQpsStructure k := by
  rw [homQpsStructure, ← Category.assoc, hom_qga_fst, hom_qga_base, Category.assoc]

theorem hom_qga_act_pre (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) (ρ : S ⟶ T) :
    ρ ≫ homQgaAct x g = homQgaAct (ρ ≫ x) (homQgaReindex ρ g) := by
  apply pullback.hom_ext
  · rw [Category.assoc, hom_qga_fst, hom_qga_natural, hom_qga_fst, Category.assoc]
  · rw [Category.assoc, hom_qga_snd, hom_qga_natural, hom_qga_snd, Category.assoc]

theorem hom_qga_act_one (x : T ⟶ homQpsX k) : homQgaAct x 1 = x := by
  apply pullback.hom_ext
  · rw [hom_qga_fst, hom_qga_one]
  · rw [hom_qga_snd, hom_qga_one]

theorem hom_qga_act_mul (x : T ⟶ homQpsX k) (g h : SL Γ(T,⊤)) :
    homQgaAct (homQgaAct x g) h = homQgaAct x (g*h) := by
  apply pullback.hom_ext
  · rw [hom_qga_fst, hom_qga_fst, hom_qga_fst, hom_qga_mul]
  · rw [hom_qga_snd, hom_qga_snd, hom_qga_snd, hom_qga_mul]

theorem hom_qga_diagonal (x : T ⟶ homQpcZ k) (g : SL Γ(T,⊤)) :
    homQgaAct (x ≫ homQdiDelta k) g = homQgaRight x g ≫ homQdiDelta k := by
  apply pullback.hom_ext
  · rw [hom_qga_fst]
    simp [homQdiDelta]
  · rw [hom_qga_snd]
    simp [homQdiDelta]

/-- Scheme-theoretic invariance by the factorization criterion on
all test schemes, without passing to underlying point sets. -/
theorem hom_qga_subscheme (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) :
    (∃ y, homQgaAct x g = y ≫ homQdiDelta k) ↔ ∃ y, x = y ≫ homQdiDelta k := by
  constructor
  · rintro ⟨y,e⟩
    exact ⟨homQgaRight y g⁻¹, by rw [← hom_qga_diagonal, ← e, hom_qga_act_mul,
      mul_inv_cancel, hom_qga_act_one]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,hom_qga_diagonal _ _⟩

abbrev homQgaProduct (k : Type u) [Field k] := pullback (homQpsStructure k) (homQgaStruct k)

def homQgaAction (k : Type u) [Field k] : homQgaProduct k ⟶ homQpsX k :=
  homQgaAct (pullback.fst _ _) (homQgaReindex (pullback.snd _ _) (homQgaUniversal k))

theorem hom_qga_action (x : T ⟶ homQpsX k) (y : T ⟶ homQgaGroup k)
    (w : x ≫ homQpsStructure k = y ≫ homQgaStruct k) :
    pullback.lift x y w ≫ homQgaAction k =
      homQgaAct x (homQgaReindex y (homQgaUniversal k)) := by
  rw [homQgaAction, hom_qga_act_pre, hom_qga_reindex_comp, pullback.lift_fst, pullback.lift_snd]

def homQgaInsert (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) : T ⟶ homQgaProduct k :=
  let p := hom_qga_universal k T (x ≫ homQpsStructure k) g
  pullback.lift x p.exists.choose p.exists.choose_spec.1.symm

theorem hom_qga_insert (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) :
    homQgaInsert x g ≫ homQgaAction k = homQgaAct x g := by
  let p := hom_qga_universal k T (x ≫ homQpsStructure k) g
  rw [homQgaInsert, hom_qga_action, homQgaReindex, p.exists.choose_spec.2]

theorem hom_qga_action_one (x : T ⟶ homQpsX k) :
    homQgaInsert x 1 ≫ homQgaAction k = x := by rw [hom_qga_insert, hom_qga_act_one]

theorem hom_qga_action_mul (x : T ⟶ homQpsX k) (g h : SL Γ(T,⊤)) :
    homQgaInsert (homQgaInsert x g ≫ homQgaAction k) h ≫ homQgaAction k =
      homQgaInsert x (g*h) ≫ homQgaAction k := by
  rw [hom_qga_insert, hom_qga_insert, hom_qga_insert, hom_qga_act_mul]

end Action


section Chart
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j l : I₄}
  {V W : T.Opens} {x y z : T ⟶ homQpsX k} {g h : SL Γ(T,⊤)}

abbrev homQgaOpen (x : T ⟶ homQpsX k) (i : I₄) := x ⁻¹ᵁ homQgcOpen k i

theorem hom_qga_cover (x : T ⟶ homQpsX k) : iSup (homQgaOpen x) = ⊤ := by
  apply top_unique
  intro t _
  exact TopologicalSpace.Opens.mem_iSup.mpr (hom_qps_cover k (x.base t))

def homQgaValue (x : T ⟶ homQpsX k) (a : V ≤ homQgaOpen x i) :
    homQpgChart k i →+* Γ(T,V) :=
  (x.appLE (homQgcOpen k i) V a).hom.comp (homQgcValue le_rfl)

theorem hom_qga_value (a : V ≤ homQgaOpen x i) (e : W ≤ V) (r : homQpgChart k i) :
    homQgcRes e (homQgaValue x a r) = homQgaValue x (e.trans a) r :=
  CategoryTheory.congr_fun (x.appLE_map a (homOfLE e).op) (homQgcValue le_rfl r)

theorem hom_qga_factor (a : V ≤ homQgaOpen x i) :
    V.ι ≫ x = homQgaSpec (V.topIso.inv.hom.comp (homQgaValue x a)) ≫ homQpsChart k i := by
  let U := homQgcOpen k i
  let ρ := IsOpenImmersion.lift U.ι (V.ι ≫ x)
    (by rw [U.range_ι]; rintro _ ⟨t,rfl⟩; exact a t.property)
  have hρ : ρ ≫ U.ι = V.ι ≫ x := IsOpenImmersion.lift_fac _ _ _
  have e : U.topIso.hom ≫ x.appLE U V a ≫ V.topIso.inv = ρ.appTop := by
    have eV : V.topIso.inv = V.ι.appLE V ⊤ V.ι_preimage_self.ge := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    have eU : U.topIso.hom ≫ U.ι.appLE U ⊤ U.ι_preimage_self.ge = 𝟙 _ := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      exact (homQpsX k).presheaf.map_id _
    rw [eV, Scheme.appLE_comp_appLE]
    have eρ : (V.ι ≫ x).appLE U ⊤ (fun t _ => a t.property) =
        (ρ ≫ U.ι).appLE U ⊤ (by rw [hρ]; exact fun t _ => a t.property) := by
      congr 1
      exact hρ.symm
    rw [eρ, ← Scheme.appLE_comp_appLE ρ U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_rfl,
      ← Category.assoc, eU, Category.id_comp]
    exact ρ.appLE_eq_app
  let p := homQgcLift (show U ≤ homQgcOpen k i from le_rfl)
  have he : V.topIso.inv.hom.comp (homQgaValue x a) = homQgaEval (ρ ≫ p) := by
    change ((Scheme.ΓSpecIso (.of (homQpgChart k i))).inv ≫ p.appTop ≫
      U.topIso.hom ≫ x.appLE U V a ≫ V.topIso.inv).hom = _
    rw [e, homQgaEval, Scheme.comp_appTop]
  rw [he, hom_qga_spec, Category.assoc, hom_qgc_lift, hρ]

abbrev homQgaMatrix (g : SL Γ(T,⊤)) (V : T.Opens) :=
  SpecialLinearGroup.map (homQgcRes (show V ≤ ⊤ from le_top)) g

theorem hom_qga_patch_from_equality {c d : Fin 2} {f r : Polynomial k →+* Γ(T,⊤)}
    (e : homQgaRight (homQgaPoint c f) g = homQgaPoint d r) :
    HomQgaStep (homQdiRow c (f Polynomial.X)) g (homQdiRow d (r Polynomial.X)) :=
  hom_qga_moves_step (hom_qga_moves _ _) rfl e

theorem hom_qga_pair_step {A : Type u} [CommRing A]
    (f : homQpgChart k i →+* Γ(T,⊤)) (r : homQpgChart k j →+* Γ(T,⊤))
    (p : Γ(T,⊤) →+* A) (e : homQgaAct (homQgaSpec f ≫ homQpsChart k i) g =
      homQgaSpec r ≫ homQpsChart k j) :
    HomQgaStep (homQdiRow i.1 (p (f (homQscU k i)))) (SpecialLinearGroup.map p g)
      (homQdiRow j.1 (p (r (homQscU k j)))) ∧
    HomQgaStep (homQdiRow i.2 (p (f (homQscV k i)))) (SpecialLinearGroup.map p g)
      (homQdiRow j.2 (p (r (homQscV k j)))) := by
  constructor
  · have hf := hom_qga_fst (homQgaSpec f ≫ homQpsChart k i) g
    rw [e,Category.assoc,hom_qps_fst,Category.assoc,hom_qps_fst,
      ← Category.assoc, ← Category.assoc (homQgaSpec f)] at hf
    unfold homQpsU at hf
    rw [hom_qga_post, hom_qga_post] at hf
    have hs := hom_qga_patch_from_equality hf.symm
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X] at hs
    exact hom_qga_map_step p hs
  · have hf := hom_qga_snd (homQgaSpec f ≫ homQpsChart k i) g
    rw [e,Category.assoc,hom_qps_snd,Category.assoc,hom_qps_snd,
      ← Category.assoc, ← Category.assoc (homQgaSpec f)] at hf
    unfold homQpsV at hf
    rw [hom_qga_post, hom_qga_post] at hf
    have hs := hom_qga_patch_from_equality hf.symm
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X] at hs
    exact hom_qga_map_step p hs


def homQgaU (x : T ⟶ homQpsX k) (a : V ≤ homQgaOpen x i) :=
  homQdiRow i.1 (homQgaValue x a (homQscU k i))

def homQgaV (x : T ⟶ homQpsX k) (a : V ≤ homQgaOpen x i) :=
  homQdiRow i.2 (homQgaValue x a (homQscV k i))

theorem hom_qga_chart (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) :
    HomQgaStep (homQgaU x a) (homQgaMatrix g V) (homQgaU y b) ∧
    HomQgaStep (homQgaV x a) (homQgaMatrix g V) (homQgaV y b) := by
  have he := (hom_qga_act_pre x g V.ι).symm.trans (congrArg (V.ι ≫ ·) e)
  dsimp only at he
  rw [hom_qga_factor a, hom_qga_factor b] at he
  have hs := hom_qga_pair_step _ _ V.topIso.hom.hom he
  have hV (z : Γ(T,V)) : V.topIso.hom.hom (V.topIso.inv.hom z) = z :=
    CategoryTheory.congr_fun V.topIso.inv_hom_id z
  have hg : SpecialLinearGroup.map V.topIso.hom.hom (homQgaReindex V.ι g) =
      homQgaMatrix g V := by
    have h : V.ι.appTop ≫ V.topIso.hom = T.presheaf.map (homOfLE le_top).op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      rfl
    exact SpecialLinearGroup.ext _ _ fun c d => CategoryTheory.congr_fun h (g.1 c d)
  simp only [RingHom.comp_apply,hV,hg] at hs
  exact hs

def homQgaDen (x : T ⟶ homQpsX k) (g : SL Γ(T,⊤)) (a : V ≤ homQgaOpen x i) (j : I₄) :=
  (homQgaU x a ᵥ* (homQgaMatrix g V).1) j.1 * (homQgaV x a ᵥ* (homQgaMatrix g V).1) j.2

theorem hom_qga_den_res (a : V ≤ homQgaOpen x i) (e : W ≤ V) (g : SL Γ(T,⊤)) (j : I₄) :
    homQgcRes e (homQgaDen x g a j) = homQgaDen x g (e.trans a) j := by
  have hg : SpecialLinearGroup.map (homQgcRes e) (homQgaMatrix g V) = homQgaMatrix g W :=
    SpecialLinearGroup.ext _ _ fun c d => hom_qgc_comp e le_top (g.1 c d)
  unfold homQgaDen homQgaU homQgaV
  rw [map_mul, ← hom_qah_row_map, ← hom_qah_row_map, hg,
    ← hom_qga_map_row, ← hom_qga_map_row, hom_qga_value, hom_qga_value]

theorem hom_qga_den_one (a : V ≤ homQgaOpen x i) (j : I₄) :
    homQgaDen x 1 a j = homQgaValue x a (homQscDen k i j) := by
  rw [homQgaDen, homQgaMatrix, map_one, SpecialLinearGroup.coe_one, vecMul_one, vecMul_one,
    homQgaU, homQgaV, homQscDen, map_mul, homQdiRow, homQdiRow]
  simp only [eq_comm (a := j.1) (b := i.1), eq_comm (a := j.2) (b := i.2),
    apply_ite (homQgaValue x a), map_one]

theorem hom_qga_den_self (a : V ≤ homQgaOpen x i) : homQgaDen x 1 a i = 1 := by
  simp only [hom_qga_den_one,homQscDen,if_true,one_mul,map_one]

theorem hom_qga_den_mul (e : homQgaAct x g = y) (h : SL Γ(T,⊤)) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (l : I₄) :
    homQgaDen x g a j * homQgaDen y h b l = homQgaDen x (g*h) a l := by
  have aux {p : Fin 2 → Γ(T,V)} {c d : Fin 2} {w : Γ(T,V)}
      (hs : HomQgaStep p (homQgaMatrix g V) (homQdiRow c w)) :
      (p ᵥ* (homQgaMatrix g V).1) c * (homQdiRow c w ᵥ* (homQgaMatrix h V).1) d =
        (p ᵥ* (homQgaMatrix (g*h) V).1) d := by
    obtain ⟨u,hu⟩ := hs
    rw [show homQgaMatrix (g*h) V = homQgaMatrix g V * homQgaMatrix h V from map_mul _ _ _,
      SpecialLinearGroup.coe_mul, ← vecMul_vecMul, hu, vecMul_smul, Pi.smul_apply,
      smul_eq_mul, Pi.smul_apply, smul_eq_mul]
    simp [homQdiRow]
  have hs := hom_qga_chart e a b
  rw [homQgaDen, homQgaDen, homQgaDen, mul_mul_mul_comm]
  exact congrArg₂ (· * ·) (aux hs.1) (aux hs.2)

end Chart

section Mixed
open TopologicalSpace
variable {X : Scheme.{u}} {O P Q : I₄ → X.Opens}

/-- Coefficients of a linear map between two systems of frames, on mixed intersections. -/
structure HomQgaMix (L : HomQgcLaw O) (M : HomQgcLaw P) where
  d (V : X.Opens) (i j : I₄) : V ≤ O i → V ≤ P j → Γ(X,V)
  res {V W : X.Opens} (h : W ≤ V) (i j : I₄) (a : V ≤ O i) (b : V ≤ P j) :
    homQgcRes h (d V i j a b) = d W i j (h.trans a) (h.trans b)
  mix (V : X.Opens) (i i' j j' : I₄) (a : V ≤ O i) (a' : V ≤ O i')
      (b : V ≤ P j) (b' : V ≤ P j') :
    d V i' j' a' b' * L.t V i i' a a' = M.t V j j' b b' * d V i j a b

variable {L : HomQgcLaw O} {M : HomQgcLaw P} {N : HomQgcLaw Q}
    (D : HomQgaMix L M) (hO : iSup O = ⊤) {U V : X.Opens}

/-- The result characterized in every mixed frame. -/
def HomQgaSent (s : HomQgcSec L U) (z : HomQgcSec M U) : Prop :=
  ∀ (V : X.Opens) (e : V ≤ U) (i j : I₄) (a : V ≤ O i) (b : V ≤ P j),
    homQgcRes (le_inf e b) (z.val j) = D.d V i j a b * homQgcRes (le_inf e a) (s.val i)

include hO in
theorem hom_qga_send (s : HomQgcSec L U) : ∃! z, HomQgaSent D s z := by
  have h (V : X.Opens) : V ≤ iSup O := by rw [hO]; exact le_top
  have loc (j : I₄) : ∃ z : Γ(X,U ⊓ P j), ∀ (V : X.Opens) (e : V ≤ U)
      (i : I₄) (a : V ≤ O i) (b : V ≤ P j),
      homQgcRes (le_inf e b) z = D.d V i j a b * homQgcRes (le_inf e a) (s.val i) := by
    let W (i : I₄) := O i ⊓ (U ⊓ P j)
    let t (i : I₄) := D.d (W i) i j inf_le_left (inf_le_right.trans inf_le_right) *
      homQgcRes (le_inf (inf_le_right.trans inf_le_left) inf_le_left) (s.val i)
    have hc : TopCat.Presheaf.IsCompatible X.presheaf W t := by
      intro i l
      let Z := W i ⊓ W l
      let a : Z ≤ O i := inf_le_left.trans inf_le_left
      let c : Z ≤ O l := inf_le_right.trans inf_le_left
      let b : Z ≤ P j := inf_le_left.trans (inf_le_right.trans inf_le_right)
      let e : Z ≤ U := inf_le_left.trans (inf_le_right.trans inf_le_left)
      change homQgcRes (show Z ≤ W i from inf_le_left) (t i) = homQgcRes inf_le_right (t l)
      unfold t
      have hm := D.mix Z i l j j a c b b
      rw [M.self,one_mul] at hm
      rw [map_mul,map_mul,D.res,D.res,hom_qgc_comp,hom_qgc_comp,
        s.property Z e i l a c, ← mul_assoc,hm]
    obtain ⟨z,hz,_⟩ := X.sheaf.existsUnique_gluing' W (U ⊓ P j)
      (fun _ => homOfLE inf_le_right)
      ((le_inf le_rfl le_rfl).trans (hom_qgp_cover_res O (h _) _)) t hc
    refine ⟨z,fun V e i a b => ?_⟩
    have hi : homQgcRes (show W i ≤ U ⊓ P j from inf_le_right) z = t i := hz i
    have eq := congrArg (homQgcRes (show V ≤ W i from le_inf a (le_inf e b))) hi
    unfold t at eq
    rw [hom_qgc_comp, map_mul, D.res, hom_qgc_comp] at eq
    exact eq
  choose z hz using loc
  have rel (V : X.Opens) (e : V ≤ U) (j l : I₄) (b : V ≤ P j) (c : V ≤ P l) :
      homQgcRes (le_inf e c) (z l) = M.t V j l b c * homQgcRes (le_inf e b) (z j) := by
    apply X.sheaf.eq_of_locally_eq' (fun i => O i ⊓ V) V (fun _ => homOfLE inf_le_right)
      ((le_inf le_rfl le_rfl).trans (hom_qgp_cover_res O (h V) V))
    intro i
    let Z := O i ⊓ V
    let w : Z ≤ V := inf_le_right
    have hm := D.mix Z i i j l inf_le_left inf_le_left (w.trans b) (w.trans c)
    rw [L.self,mul_one] at hm
    change homQgcRes w _ = homQgcRes w _
    rw [map_mul,M.res,hom_qgc_comp,hom_qgc_comp,hz l Z (w.trans e) i inf_le_left (w.trans c),
      hz j Z (w.trans e) i inf_le_left (w.trans b),hm,mul_assoc]
  refine ⟨⟨z,rel⟩,fun V e i j a b => hz j V e i a b,?_⟩
  intro y hy
  apply Subtype.ext
  funext j
  refine hom_qgp_uniq O (h _) _ _ (fun i => ?_)
  exact (hy _ (inf_le_right.trans inf_le_left) i j inf_le_left
    (inf_le_right.trans inf_le_right)).trans (hz j _ (inf_le_right.trans inf_le_left) i inf_le_left (inf_le_right.trans inf_le_right)).symm

def homQgaApp (U : X.Opens) : HomQgcSec L U →ₗ[Γ(X,U)] HomQgcSec M U where
  toFun s := (hom_qga_send D hO s).choose
  map_add' s t := by
    symm
    apply (hom_qga_send D hO (s + t)).choose_spec.2
    intro V e i j a b
    change homQgcRes (le_inf e b) (((hom_qga_send D hO s).choose.val j) +
      ((hom_qga_send D hO t).choose.val j)) = D.d V i j a b * homQgcRes (le_inf e a) (s.val i + t.val i)
    rw [map_add,map_add,(hom_qga_send D hO s).choose_spec.1 V e i j a b,
      (hom_qga_send D hO t).choose_spec.1 V e i j a b,mul_add]
  map_smul' r s := by
    symm
    apply (hom_qga_send D hO (r • s)).choose_spec.2
    intro V e i j a b
    rw [RingHom.id_apply,hom_qgc_smul,hom_qgc_smul,map_mul,map_mul,hom_qgc_comp,hom_qgc_comp,
      (hom_qga_send D hO s).choose_spec.1 V e i j a b,mul_left_comm]

def homQgaMap : homQgcSheaf L ⟶ homQgcSheaf M where
  val :=
    { app W := ModuleCat.ofHom (homQgaApp D hO W.unop)
      naturality := by
        intro W Z f
        apply ConcreteCategory.hom_ext
        intro s
        change homQgaApp D hO _ (homQgcRestrict L f.unop.le s) =
          homQgcRestrict M f.unop.le (homQgaApp D hO _ s)
        symm
        apply (hom_qga_send D hO (homQgcRestrict L f.unop.le s)).choose_spec.2
        intro V e i j a b
        change homQgcRes _ (homQgcRes _ _) = _ * homQgcRes _ (homQgcRes _ _)
        rw [hom_qgc_comp,hom_qgc_comp]
        exact (hom_qga_send D hO s).choose_spec.1 V (e.trans f.unop.le) i j a b }

theorem hom_qga_map {V : X.Opens} {i j : I₄} (a : V ≤ O i) (b : V ≤ P j) (s : HomQgcSec L V) :
    homQgcLocal M b ((homQgaMap D hO).val.app (op V) s) =
      D.d V i j a b * homQgcLocal L a s :=
  (hom_qga_send D hO s).choose_spec.1 V le_rfl i j a b

theorem hom_qga_local_eq {A B : X.Modules} (hP : iSup P = ⊤) (e f : A ⟶ B)
    (h : ∀ j (W : X.Opens), W ≤ U → W ≤ P j →
      ∀ s, e.val.app (op W) s = f.val.app (op W) s) (s : A.val.obj (op U)) :
    e.val.app (op U) s = f.val.app (op U) s := by
  have hc : U ≤ ⨆ j, U ⊓ P j := by rw [← inf_iSup_eq, hP, inf_eq_left.mpr le_top]
  refine (homQgpAb B).eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) hc _ _ ?_
  intro j
  let p := (homOfLE (show U ⊓ P j ≤ U from inf_le_left)).op
  exact (PresheafOfModules.naturality_apply e.val p s).symm.trans
    ((h j _ inf_le_left inf_le_right _).trans (PresheafOfModules.naturality_apply f.val p s))

theorem hom_qga_map_id (A : HomQgaMix L L) (hO : iSup O = ⊤)
    (ha : ∀ V i a, A.d V i i a a = 1) :
    homQgaMap A hO = 𝟙 (homQgcSheaf L) := by
  apply hom_qgp_unique hO
  intro i V a s
  apply (homQgcLocal L a).injective
  rw [hom_qga_map A hO a a, ha, one_mul]
  rfl

theorem hom_qga_map_comp (E : HomQgaMix M N) (F : HomQgaMix L N)
    (hP : iSup P = ⊤) (hQ : iSup Q = ⊤)
    (he : ∀ V i j l a b c, E.d V j l b c * D.d V i j a b = F.d V i l a c) :
    homQgaMap D hO ≫ homQgaMap E hP = homQgaMap F hO := by
  apply hom_qgp_unique hO
  intro i U a
  apply hom_qga_local_eq hP
  intro j W t b
  apply hom_qga_local_eq hQ
  intro l V e c s
  let p := e.trans (t.trans a)
  let q := e.trans b
  apply (homQgcLocal N c).injective
  change homQgcLocal N c ((homQgaMap E hP).val.app (op V)
    ((homQgaMap D hO).val.app (op V) s)) = _
  rw [hom_qga_map E hP q c, hom_qga_map D hO p q, hom_qga_map F hO p c, ← mul_assoc,he]
end Mixed

section Pullback
variable {X T : Scheme.{u}} {O : I₄ → X.Opens} (x : T ⟶ X) (L : HomQgcLaw O)
  {U U' : X.Opens} {V V' : T.Opens} {i j : I₄}

theorem hom_qga_res_app (e : V ≤ x ⁻¹ᵁ U) (h : U' ≤ U) (g : V' ≤ V)
    (e' : V' ≤ x ⁻¹ᵁ U') (s : Γ(X,U)) :
    homQgcRes g (x.appLE U V e s) = x.appLE U' V' e' (homQgcRes h s) :=
  CategoryTheory.congr_fun ((x.appLE_map e (homOfLE g).op).trans
    (x.map_appLE e' (homOfLE h).op).symm) _

theorem hom_qga_trans_app (e : V ≤ x ⁻¹ᵁ U) (a : U ≤ O i) (b : U ≤ O j)
    (c : V ≤ x ⁻¹ᵁ O i) (d : V ≤ x ⁻¹ᵁ O j) :
    x.appLE U V e (L.t U i j a b) =
      x.appLE (O i ⊓ O j) V (le_inf c d) (L.t _ i j inf_le_left inf_le_right) := by
  have h := CategoryTheory.congr_fun (x.map_appLE e (homOfLE (le_inf a b)).op)
    (L.t _ i j inf_le_left inf_le_right)
  change x.appLE U V e (homQgcRes (le_inf a b) _) = _ at h
  rw [L.res] at h
  exact h

def homQgaPullLaw : HomQgcLaw (fun i => x ⁻¹ᵁ O i) where
  t V i j a b := x.appLE (O i ⊓ O j) V (le_inf a b) (L.t _ i j inf_le_left inf_le_right)
  res h i j a b := CategoryTheory.congr_fun
    (x.appLE_map (U := O i ⊓ O j) (le_inf a b) (homOfLE h).op) _
  self V i a := by rw [L.self, map_one]
  tri V i j l a b c := by
    let W := O i ⊓ O j ⊓ O l
    have e : V ≤ x ⁻¹ᵁ W := le_inf (le_inf a b) c
    have hi : W ≤ O i := inf_le_left.trans inf_le_left
    have hj : W ≤ O j := inf_le_left.trans inf_le_right
    have hl : W ≤ O l := inf_le_right
    rw [← hom_qga_trans_app x L e hj hl b c, ← hom_qga_trans_app x L e hi hj a b,
      ← hom_qga_trans_app x L e hi hl a c, ← map_mul, L.tri]

theorem hom_qga_pull_law (e : V ≤ x ⁻¹ᵁ U) (a : U ≤ O i) (b : U ≤ O j)
    (c : V ≤ x ⁻¹ᵁ O i) (d : V ≤ x ⁻¹ᵁ O j) :
    x.appLE U V e (L.t U i j a b) = (homQgaPullLaw x L).t V i j c d :=
  hom_qga_trans_app x L e a b c d

/-- A section pulls back chart by chart without requiring U or V
to lie in any single chart. -/
def homQgaPull (e : V ≤ x ⁻¹ᵁ U) :
    HomQgcSec L U →ₛₗ[(x.appLE U V e).hom] HomQgcSec (homQgaPullLaw x L) V where
  toFun s := ⟨fun i => x.appLE (U ⊓ O i) (V ⊓ x ⁻¹ᵁ O i) (inf_le_inf e le_rfl) (s.val i), by
    intro W h i j a b
    let D := U ⊓ O i ⊓ O j
    have hd : W ≤ x ⁻¹ᵁ D := le_inf (le_inf (h.trans e) a) b
    have hu : D ≤ U := inf_le_left.trans inf_le_left
    have hi : D ≤ O i := inf_le_left.trans inf_le_right
    have hj : D ≤ O j := inf_le_right
    rw [hom_qga_res_app x _ (le_inf hu hj) _ hd, hom_qga_res_app x _ (le_inf hu hi) _ hd,
      s.property D hu i j hi hj, map_mul, hom_qga_pull_law x L hd hi hj a b]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' r s := by
    refine Subtype.ext (funext fun i => ?_)
    have he : V ⊓ x ⁻¹ᵁ O i ≤ x ⁻¹ᵁ (U ⊓ O i) := inf_le_inf e le_rfl
    change x.appLE (U ⊓ O i) (V ⊓ x ⁻¹ᵁ O i) he ((r • s).val i) =
      homQgcRes inf_le_left (x.appLE U V e r) * x.appLE _ _ he (s.val i)
    rw [hom_qgc_smul, map_mul, hom_qga_res_app x e inf_le_left inf_le_left he]

theorem hom_qga_pull (e : V ≤ x ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ x ⁻¹ᵁ O i)
    (s : HomQgcSec L U) :
    homQgcLocal (homQgaPullLaw x L) b (homQgaPull x L e s) =
      x.appLE U V e (homQgcLocal L a s) :=
  hom_qga_res_app x (show V ⊓ x ⁻¹ᵁ O i ≤ x ⁻¹ᵁ (U ⊓ O i) from inf_le_inf e le_rfl)
    (le_inf le_rfl a) (le_inf le_rfl b) e (s.val i)

theorem hom_qga_pull_res (e : V ≤ x ⁻¹ᵁ U) (h : U' ≤ U) (g : V' ≤ V)
    (e' : V' ≤ x ⁻¹ᵁ U') (s : HomQgcSec L U) :
    homQgcRestrict (homQgaPullLaw x L) g (homQgaPull x L e s) =
      homQgaPull x L e' (homQgcRestrict L h s) := by
  refine Subtype.ext (funext fun i => ?_)
  exact hom_qga_res_app x
    (show V ⊓ x ⁻¹ᵁ O i ≤ x ⁻¹ᵁ (U ⊓ O i) from inf_le_inf e le_rfl)
    (inf_le_inf h le_rfl) (inf_le_inf g le_rfl)
    (show V' ⊓ x ⁻¹ᵁ O i ≤ x ⁻¹ᵁ (U' ⊓ O i) from inf_le_inf e' le_rfl) (s.val i)

theorem hom_qga_pull_chart (e : V ≤ x ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ x ⁻¹ᵁ O i) :
    homQgaPull x L e = homQihPull x L (homQgaPullLaw x L) e a b := by
  apply LinearMap.ext
  intro s
  apply (homQgcLocal (homQgaPullLaw x L) b).injective
  rw [hom_qga_pull x L e a b, hom_qih_pull]

section Frame
variable {M : X.Modules} (F : HomQidFrame O M) (hF : HomQidMatches L F)

/-- Pull back a framed module directly, using its compatible coordinates. -/
def homQgaPullFrame (e : V ≤ x ⁻¹ᵁ U) :
    M.val.obj (op U) →ₛₗ[(x.appLE U V e).hom] HomQgcSec (homQgaPullLaw x L) V where
  toFun s := homQgaPull x L e (homQidEncode F hF U s)
  map_add' r s := by rw [map_add, map_add]
  map_smul' r s := by rw [map_smul, map_smulₛₗ]

theorem hom_qga_pull_frame (e : V ≤ x ⁻¹ᵁ U) (a : U ≤ O i) (b : V ≤ x ⁻¹ᵁ O i)
    (s : M.val.obj (op U)) :
    homQgcLocal (homQgaPullLaw x L) b (homQgaPullFrame x L F hF e s) =
      x.appLE U V e (F.coord i U a s) := by
  refine (hom_qga_pull x L e a b (homQidEncode F hF U s)).trans ?_
  apply congrArg (x.appLE U V e)
  change homQgcRes (le_inf le_rfl a)
    (F.coord i (U ⊓ O i) inf_le_right (homQidMap M inf_le_left s)) = _
  rw [← hom_qid_nat, hom_qid_comp, hom_qid_id]

theorem hom_qga_pull_frame_res (e : V ≤ x ⁻¹ᵁ U) (h : U' ≤ U) (g : V' ≤ V)
    (e' : V' ≤ x ⁻¹ᵁ U') (s : M.val.obj (op U)) :
    homQgcRestrict (homQgaPullLaw x L) g (homQgaPullFrame x L F hF e s) =
      homQgaPullFrame x L F hF e' (homQidMap M h s) := by
  refine (hom_qga_pull_res x L e h g e' (homQidEncode F hF U s)).trans ?_
  exact congrArg (homQgaPull x L e') (hom_qid_encode_res F hF h s).symm

end Frame

theorem hom_qga_law_ext {L R : HomQgcLaw O} (h : L.t = R.t) : L = R := by
  cases L
  cases R
  cases h
  rfl

theorem hom_qga_twist_pull :
    homQgaPullLaw x (homQgcTwist L) = homQgcTwist (homQgaPullLaw x L) := by
  apply hom_qga_law_ext
  funext V i j a b
  change (x.appLE (O i ⊓ O j) V (le_inf a b)).hom
    (homQgcE _ j * homQgcE _ i * L.t _ i j inf_le_left inf_le_right) =
      homQgcE V j * homQgcE V i * (homQgaPullLaw x L).t V i j a b
  unfold homQgcE
  rw [map_mul, map_mul, hom_qgc_sign, hom_qgc_sign]
  rfl

theorem hom_qga_transport_val {L R : HomQgcLaw O} (h : L = R) (s : HomQgcSec L U) :
    ((eqToIso (congrArg homQgcSheaf h)).hom.val.app (op U) s : HomQgcSec R U).val =
      s.val := by
  subst R
  rfl

def homQgaCompare :
    homQgcSheaf (homQgaPullLaw x (homQgcTwist L)) ≅ homQgcSheaf (homQgaPullLaw x L) :=
  eqToIso (congrArg homQgcSheaf (hom_qga_twist_pull x L)) ≪≫ homQgcIso (homQgaPullLaw x L)

theorem hom_qga_compare_val (s : HomQgcSec (homQgaPullLaw x (homQgcTwist L)) V) (i : I₄) :
    ((homQgaCompare x L).hom.val.app (op V) s : HomQgcSec (homQgaPullLaw x L) V).val i =
      homQgcE (V ⊓ x ⁻¹ᵁ O i) i * s.val i :=
  congrArg (fun t => homQgcE (V ⊓ x ⁻¹ᵁ O i) i * t i)
    (hom_qga_transport_val (hom_qga_twist_pull x L) s)

theorem hom_qga_compare (a : V ≤ x ⁻¹ᵁ O i)
    (s : HomQgcSec (homQgaPullLaw x (homQgcTwist L)) V) :
    homQgcLocal (homQgaPullLaw x L) a ((homQgaCompare x L).hom.val.app (op V) s) =
      homQgcE V i * homQgcLocal (homQgaPullLaw x (homQgcTwist L)) a s := by
  refine (congrArg (homQgcRes (le_inf le_rfl a)) (hom_qga_compare_val x L s i)).trans ?_
  rw [map_mul, homQgcE, hom_qgc_sign]
  rfl

theorem hom_qga_compare_pull (e : V ≤ x ⁻¹ᵁ U) (s : HomQgcSec (homQgcTwist L) U) :
    (homQgaCompare x L).hom.val.app (op V) (homQgaPull x (homQgcTwist L) e s) =
      homQgaPull x L e ((homQgcIso L).hom.val.app (op U) s) := by
  refine Subtype.ext (funext fun i => ?_)
  refine (hom_qga_compare_val x L _ i).trans ?_
  have hi : V ⊓ x ⁻¹ᵁ O i ≤ x ⁻¹ᵁ (U ⊓ O i) := inf_le_inf e le_rfl
  change homQgcE _ i * (x.appLE _ _ hi).hom (s.val i) =
    (x.appLE _ _ hi).hom (homQgcE _ i * s.val i)
  unfold homQgcE
  rw [map_mul, hom_qgc_sign]

theorem hom_qga_pull_chain {S : Scheme.{u}} (y : S ⟶ T) {W : S.Opens}
    (e : V ≤ x ⁻¹ᵁ U) (f : W ≤ y ⁻¹ᵁ V) (d : W ≤ (y ≫ x) ⁻¹ᵁ U) (s : HomQgcSec L U) :
    (homQgaPull y (homQgaPullLaw x L) f (homQgaPull x L e s)).val =
      (homQgaPull (y ≫ x) L d s).val := by
  funext i
  exact CategoryTheory.congr_fun (Scheme.appLE_comp_appLE y x
    (U ⊓ O i) (V ⊓ x ⁻¹ᵁ O i) (W ⊓ (y ≫ x) ⁻¹ᵁ O i)
    (inf_le_inf e le_rfl) (inf_le_inf f le_rfl)) (s.val i)

end Pullback

section Linearization
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j l : I₄}
  {V W : T.Opens} {x y z : T ⟶ homQpsX k} {g h : SL Γ(T,⊤)}

theorem hom_qga_value_app {U : (homQpsX k).Opens} (e : V ≤ x ⁻¹ᵁ U)
    (a : U ≤ homQgcOpen k i) (b : V ≤ homQgaOpen x i) (r : homQpgChart k i) :
    x.appLE U V e (homQgcValue a r) = homQgaValue x b r := by
  rw [← hom_qgc_value_res le_rfl a]
  exact CategoryTheory.congr_fun (x.map_appLE e (homOfLE a).op) _

theorem hom_qga_inverse (e : homQgaAct x g = y) : homQgaAct y g⁻¹ = x := by
  rw [← e, hom_qga_act_mul, mul_inv_cancel, hom_qga_act_one]

theorem hom_qga_product (e : homQgaAct x g = y) (f : homQgaAct y h = z) :
    homQgaAct x (g*h) = z := by rw [← hom_qga_act_mul,e,f]

/-- The two directions are the ideal power (true) and its dual (false). -/
def homQgaPower (k : Type u) [Field k] (n : ℕ) (ideal : Bool) :=
  if ideal then homQgcDual (homQgcDiv k n) else homQgcDiv k n

def homQgaScale (n : ℕ) (ideal : Bool) (x y : T ⟶ homQpsX k) (g : SL Γ(T,⊤))
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j) : Γ(T,V) :=
  if ideal then homQgaDen x g a j ^ n else homQgaDen y g⁻¹ b i ^ n

variable (n : ℕ) (ideal : Bool)

theorem hom_qga_power (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen x j) :
    (homQgaPullLaw x (homQgaPower k n ideal)).t V i j a b =
      homQgaScale n ideal x x 1 a b := by
  have e : V ≤ x ⁻¹ᵁ (homQgcOpen k i ⊓ homQgcOpen k j) := le_inf a b
  cases ideal
  · change x.appLE _ V e (homQgcValue inf_le_right (homQscDen k j i) ^ n) =
      homQgaDen x 1⁻¹ b i ^ n
    rw [map_pow, hom_qga_value_app e _ b, inv_one, hom_qga_den_one]
  · change x.appLE _ V e (homQgcValue inf_le_left (homQscDen k i j) ^ n) =
      homQgaDen x 1 a j ^ n
    rw [map_pow, hom_qga_value_app e _ a, hom_qga_den_one]

theorem hom_qga_scale_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j) (c : V ≤ homQgaOpen z l) :
    homQgaScale n ideal y z h b c * homQgaScale n ideal x y g a b =
      homQgaScale n ideal x z (g*h) a c := by
  cases ideal
  · change homQgaDen z h⁻¹ c j ^ n * homQgaDen y g⁻¹ b i ^ n = homQgaDen z (g*h)⁻¹ c i ^ n
    rw [← mul_pow,hom_qga_den_mul (hom_qga_inverse f) _ c b, _root_.mul_inv_rev]
  · change homQgaDen y h b l ^ n * homQgaDen x g a j ^ n = homQgaDen x (g*h) a l ^ n
    rw [mul_comm, ← mul_pow, hom_qga_den_mul e _ a b]

def homQgaTransition (e : homQgaAct x g = y) :
    HomQgaMix (homQgaPullLaw x (homQgaPower k n ideal))
      (homQgaPullLaw y (homQgaPower k n ideal)) where
  d _ _ _ a b := homQgaScale n ideal x y g a b
  res h _ _ _ _ := by
    cases ideal <;> simp only [homQgaScale, Bool.false_eq_true, if_false, if_true,
      map_pow, hom_qga_den_res]
  mix _ _ _ _ _ a a' b b' := by
    rw [hom_qga_power,hom_qga_power,
      hom_qga_scale_mul n ideal (hom_qga_act_one x) e a a' b',
      hom_qga_scale_mul n ideal e (hom_qga_act_one y) a b b', one_mul, mul_one]

abbrev homQgaLine (x : T ⟶ homQpsX k) :=
  homQgcSheaf (homQgaPullLaw x (homQgaPower k n ideal))

def homQgaLinear (e : homQgaAct x g = y) : homQgaLine n ideal x ⟶ homQgaLine n ideal y :=
  homQgaMap (homQgaTransition n ideal e) (hom_qga_cover x)

theorem hom_qga_linear_one (x : T ⟶ homQpsX k) :
    homQgaLinear n ideal (hom_qga_act_one x) = 𝟙 (homQgaLine n ideal x) := by
  apply hom_qga_map_id
  intro V i a
  change homQgaScale n ideal x x 1 a a = 1
  rw [← hom_qga_power, HomQgcLaw.self]

theorem hom_qga_linear_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z) :
    homQgaLinear n ideal e ≫ homQgaLinear n ideal f =
      homQgaLinear n ideal (hom_qga_product e f) :=
  hom_qga_map_comp _ _ _ _ _ (hom_qga_cover z)
    (fun _ _ _ _ a b c => hom_qga_scale_mul n ideal e f a b c)

def homQgaLinearIso (e : homQgaAct x g = y) : homQgaLine n ideal x ≅ homQgaLine n ideal y where
  hom := homQgaLinear n ideal e
  inv := homQgaLinear n ideal (hom_qga_inverse e)
  hom_inv_id := by
    rw [hom_qga_linear_mul]
    convert hom_qga_linear_one n ideal x using 2
    exact mul_inv_cancel _
  inv_hom_id := by
    rw [hom_qga_linear_mul]
    convert hom_qga_linear_one n ideal y using 2
    exact inv_mul_cancel _

end Linearization

section Tests
variable {k A R : Type u} [Field k] [CommRing A] [Algebra k A] {i j : I₄}

def homQgaTest (f : homQpgChart k i →ₐ[k] A) : Spec (.of A) ⟶ homQpsX k :=
  Spec.map (CommRingCat.ofHom f.toRingHom) ≫ homQpsChart k i

abbrev homQgaParam (g : SL A) := SpecialLinearGroup.map (Scheme.ΓSpecIso (.of A)).inv.hom g

theorem hom_qga_spec_map (f : homQpgChart k i →ₐ[k] A) :
    Spec.map (CommRingCat.ofHom f.toRingHom) =
      homQgaSpec ((Scheme.ΓSpecIso (.of A)).inv.hom.comp f.toRingHom) := by
  rw [homQgaSpec, ← SpecMap_ΓSpecIso_hom, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_hom, ← Spec.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem hom_qga_test_base (f : homQpgChart k i →ₐ[k] A) :
    homQgaTest f ≫ homQpsStructure k = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [homQgaTest, Category.assoc, hom_qps_chart_base, homQpsLocalBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact congrArg (fun r : k →+* A => Spec.map (CommRingCat.ofHom r)) (RingHom.ext f.commutes)

theorem hom_qga_test (f : homQpgChart k i →ₐ[k] A) (r : homQpgChart k j →ₐ[k] A) (g : SL A)
    (hu : HomQgaStep (homQdiRow i.1 (f (homQscU k i))) g (homQdiRow j.1 (r (homQscU k j))))
    (hv : HomQgaStep (homQdiRow i.2 (f (homQscV k i))) g (homQdiRow j.2 (r (homQscV k j)))) :
    homQgaAct (homQgaTest f) (homQgaParam g) = homQgaTest r := by
  have hb := (hom_qga_test_base f).trans (hom_qga_test_base r).symm
  apply pullback.hom_ext
  · rw [hom_qga_fst]
    apply hom_qga_patch_right
    refine ⟨by rw [Category.assoc, Category.assoc]; exact hb, ?_⟩
    rw [homQgaTest,homQgaTest,Category.assoc,Category.assoc,hom_qps_fst,hom_qps_fst,
      hom_qga_spec_map,hom_qga_spec_map, ← Category.assoc, ← Category.assoc (homQgaSpec _)
        (homQpsU k j)]
    unfold homQpsU
    rw [hom_qga_post,hom_qga_post]
    refine ⟨i.1,j.1,_,_,rfl,rfl,?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X]
    exact hom_qga_map_step _ hu
  · rw [hom_qga_snd]
    apply hom_qga_patch_right
    refine ⟨by rw [Category.assoc, Category.assoc, ← pullback.condition]; exact hb, ?_⟩
    rw [homQgaTest,homQgaTest,Category.assoc,Category.assoc,hom_qps_snd,hom_qps_snd,
      hom_qga_spec_map,hom_qga_spec_map, ← Category.assoc, ← Category.assoc (homQgaSpec _)
        (homQpsV k j)]
    unfold homQpsV
    rw [hom_qga_post,hom_qga_post]
    refine ⟨i.2,j.2,_,_,rfl,rfl,?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X]
    exact hom_qga_map_step _ hv

theorem hom_qga_normalized {p q : Fin 2 → A} (g : SL A) (u : Aˣ)
    (h : q = fun d => (u⁻¹).val * (p ᵥ* g.1) d) : HomQgaStep p g q := by
  refine ⟨u,?_⟩
  funext d
  rw [h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]

/-- The chart calculation of the relative differential is for the
morphism just constructed, with arbitrary parameter ring R. -/
theorem hom_qga_wedge (R : Type u) [CommRing R] [Algebra R A]
    (f : homQpgChart k i →ₐ[k] A) (g : SL R) (j : I₄) (u v : Aˣ)
    (hu : (homQdiRow i.1 (f (homQscU k i)) ᵥ*
      (SpecialLinearGroup.map (algebraMap R A) g).1) j.1 = u.val)
    (hv : (homQdiRow i.2 (f (homQscV k i)) ᵥ*
      (SpecialLinearGroup.map (algebraMap R A) g).1) j.2 = v.val) :
    ∃ t : homQpgChart k j →ₐ[k] A,
      homQgaAct (homQgaTest f) (homQgaParam (SpecialLinearGroup.map (algebraMap R A) g)) =
        homQgaTest t ∧
      homQahWedge R (t (homQscU k j)) (t (homQscV k j)) =
        (homQcsSigned i j (u*v)).val • homQahWedge R (f (homQscU k i)) (f (homQscV k i)) ∧
      t (homQscEq k j ^ 2) = ((u*v)⁻¹).val ^ 2 * f (homQscEq k i ^ 2) := by
  obtain ⟨t,h₁,h₂,hw,hd,_⟩ := hom_qah_action R f g j u v hu hv
  exact ⟨t, hom_qga_test f t _ (hom_qga_normalized _ u h₁)
    (hom_qga_normalized _ v h₂), hw, hd⟩

end Tests


section Comparison
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄}
  {V W : T.Opens} {x y z : T ⟶ homQpsX k} {g h : SL Γ(T,⊤)}

abbrev homQgaAnti (x : T ⟶ homQpsX k) :=
  homQgcSheaf (homQgaPullLaw x (homQgcJacob k))

abbrev homQgaSigned (x : T ⟶ homQpsX k) : homQgaAnti x ≅ homQgaLine 2 false x :=
  homQgaCompare x (homQgcDiv k 2)

/-- Transport the dual ideal action through the signed comparison.
Its coefficient will be identified with the relative differential. -/
def homQgaAntiIso (e : homQgaAct x g = y) : homQgaAnti x ≅ homQgaAnti y :=
  homQgaSigned x ≪≫ homQgaLinearIso 2 false e ≪≫ (homQgaSigned y).symm

theorem hom_qga_equivariant (e : homQgaAct x g = y) :
    (homQgaAntiIso e).hom ≫ (homQgaSigned y).hom =
      (homQgaSigned x).hom ≫ homQgaLinear 2 false e := by
  simp only [homQgaAntiIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

theorem hom_qga_anti_one (x : T ⟶ homQpsX k) :
    (homQgaAntiIso (hom_qga_act_one x)).hom = 𝟙 (homQgaAnti x) := by
  rw [← cancel_mono (homQgaSigned x).hom, hom_qga_equivariant, hom_qga_linear_one,
    Category.id_comp,Category.comp_id]

theorem hom_qga_anti_mul (e : homQgaAct x g = y) (f : homQgaAct y h = z) :
    (homQgaAntiIso e).hom ≫ (homQgaAntiIso f).hom = (homQgaAntiIso (hom_qga_product e f)).hom := by
  rw [← cancel_mono (homQgaSigned z).hom,Category.assoc, hom_qga_equivariant f,
    ← Category.assoc, hom_qga_equivariant e, Category.assoc,
    hom_qga_linear_mul, hom_qga_equivariant]

theorem hom_qga_signed_pull {U : (homQpsX k).Opens} (e : V ≤ x ⁻¹ᵁ U)
    (s : (homQicAnti k).val.obj (op U)) :
    (homQgaSigned x).hom.val.app (op V)
      (homQgaPullFrame x (homQgcJacob k) (homQicAntiFrame k) (hom_qic_anti_matches k) e s) =
    homQgaPullFrame x (homQgcDiv k 2) (homQdiFrame k 2) (hom_qdi_matches k 2) e
      ((homQahIso k).hom.val.app (op U) s) := by
  refine (hom_qga_compare_pull x (homQgcDiv k 2) e
    (homQiuApply (homQgcJacob k) (homQicAntiIso k) U s)).trans ?_
  exact congrArg (homQgaPull x (homQgcDiv k 2) e) (hom_qah_square k s).symm

theorem hom_qga_linear (n : ℕ) (ideal : Bool) (e : homQgaAct x g = y)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j)
    (s : HomQgcSec (homQgaPullLaw x (homQgaPower k n ideal)) V) :
    homQgcLocal (homQgaPullLaw y (homQgaPower k n ideal)) b
      ((homQgaLinear n ideal e).val.app (op V) s) =
    homQgaScale n ideal x y g a b * homQgcLocal (homQgaPullLaw x (homQgaPower k n ideal)) a s :=
  hom_qga_map (homQgaTransition n ideal e) (hom_qga_cover x) a b s

theorem hom_qga_anti (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) (s : HomQgcSec (homQgaPullLaw x (homQgcJacob k)) V) :
    homQgcLocal (homQgaPullLaw y (homQgcJacob k)) b ((homQgaAntiIso e).hom.val.app (op V) s) =
    (homQgcE V i * homQgcE V j * homQgaDen y g⁻¹ b i ^ 2) *
      homQgcLocal (homQgaPullLaw x (homQgcJacob k)) a s := by
  let L := homQgcDiv k 2
  have hh : (homQgaSigned y).hom.val.app (op V) ((homQgaAntiIso e).hom.val.app (op V) s) =
      (homQgaLinear 2 false e).val.app (op V) ((homQgaSigned x).hom.val.app (op V) s) :=
    congrArg (fun f : homQgaAnti x ⟶ homQgaLine 2 false y => f.val.app (op V) s)
      (hom_qga_equivariant e)
  have ht := hom_qga_compare y L b ((homQgaAntiIso e).hom.val.app (op V) s)
  have hs := hom_qga_compare x L a s
  have hd := hom_qga_linear 2 false e a b ((homQgaSigned x).hom.val.app (op V) s)
  have he := ht.symm.trans ((congrArg (homQgcLocal (homQgaPullLaw y L) b) hh).trans
    (hd.trans (congrArg (_ * ·) hs)))
  apply (homQcsEps Γ(T,V) j).isUnit.mul_right_inj.mp
  refine he.trans ?_
  change homQgaDen y g⁻¹ b i ^ 2 * (homQgcE V i * _) = homQgcE V j * _
  calc
    _ = homQgcE V j * homQgcE V j * (homQgaDen y g⁻¹ b i ^ 2 *
          (homQgcE V i * homQgcLocal (homQgaPullLaw x (homQgcJacob k)) a s)) := by
      rw [homQgcE,hom_qcs_eps,one_mul]
      rfl
    _ = _ := by ac_rfl

theorem hom_qga_equation (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) :
    homQgaValue y b (homQscEq k j) =
      homQgaDen y g⁻¹ b i * homQgaValue x a (homQscEq k i) := by
  obtain ⟨hu,hv⟩ := hom_qga_chart (hom_qga_inverse e) b a
  have h₁ := (hom_qga_row hu).1
  have h₂ := (hom_qga_row hv).1
  rw [hom_qdi_det_eval,hom_qdi_det_eval]
  change homQdiDet (homQgaU y b) (homQgaV y b) =
    homQgaDen y g⁻¹ b i * homQdiDet (homQgaU x a) (homQgaV x a)
  rw [← hom_qdi_det _ _ (homQgaMatrix g⁻¹ V)]
  unfold homQdiDet homQgaDen
  rw [h₁ 0,h₁ 1,h₂ 0,h₂ 1]
  unfold homQgaU homQgaV
  ring

end Comparison

section Sections
variable {k : Type u} [Field k] {T : Scheme.{u}} {i j : I₄}
  {V W : T.Opens} {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}

/-- The action on the actual ideal powers agrees on their image in
the structure sheaf, including when that image vanishes. -/
theorem hom_qga_ideal (n : ℕ) (e : homQgaAct x g = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) {U : (homQpsX k).Opens} (c : U ≤ homQgcOpen k i)
    (d : V ≤ x ⁻¹ᵁ U) (s : HomQdiSec (homQdiDelta k) n U) :
    homQgaValue y b (homQscEq k j) ^ n *
      homQgcLocal (homQgaPullLaw y (homQgcDual (homQgcDiv k n))) b
        ((homQgaLinear n true e).val.app (op V)
          (homQgaPullFrame x _ (homQdiPowerFrame k n) (hom_qdi_power_matches k n) d s)) =
      x.appLE U V d s.val := by
  have h := hom_qga_linear n true e a b
    (homQgaPullFrame x _ (homQdiPowerFrame k n) (hom_qdi_power_matches k n) d s)
  refine (congrArg (_ * ·) h).trans ?_
  change _ * (homQgaDen x g a j ^ n * homQgcLocal (homQgaPullLaw x (homQgcDual (homQgcDiv k n))) a
    (homQgaPullFrame x _ (homQdiPowerFrame k n) (hom_qdi_power_matches k n) d s)) = _
  have he := hom_qga_equation (hom_qga_inverse e) b a
  rw [inv_inv] at he
  rw [hom_qga_pull_frame x _ _ _ d c a, ← mul_assoc, ← mul_pow, mul_comm _ (homQgaDen _ _ _ _),
    ← he]
  rw [← hom_qga_value_app d c a, ← map_pow, ← map_mul]
  exact congrArg (x.appLE U V d) (hom_qdi_coord n c s)

def homQgaDelta (x : T ⟶ homQpsX k) (V : T.Opens) :
    HomQgcSec (homQgaPullLaw x (homQgcDiv k 2)) V :=
  homQgaPullFrame x _ (homQdiFrame k 2) (hom_qdi_matches k 2)
    (U := ⊤) le_top (homQdiSection k 2)

def homQgaSigma (x : T ⟶ homQpsX k) (V : T.Opens) :
    HomQgcSec (homQgaPullLaw x (homQgcJacob k)) V :=
  homQgaPullFrame x _ (homQicAntiFrame k) (hom_qic_anti_matches k)
    (U := ⊤) le_top (homQahSigma k)

theorem hom_qga_delta_coord (x : T ⟶ homQpsX k) (h : W ≤ V) (a : W ≤ homQgaOpen x i) :
    homQgcRes (le_inf h a) ((homQgaDelta x V).val i) =
      homQgaValue x a (homQscEq k i) ^ 2 := by
  let H : V ⊓ homQgaOpen x i ≤ x ⁻¹ᵁ (⊤ ⊓ homQgcOpen k i) := inf_le_inf le_top le_rfl
  change homQgcRes (le_inf h a) (x.appLE _ _ H
    ((homQdiFrame k 2).coord i _ inf_le_right
      (homQidMap (homQdiDual k 2) inf_le_left (homQdiSection k 2)))) = _
  rw [hom_qdi_section_coord,homQdiGen, map_pow, hom_qga_value_app H _ inf_le_right,
    map_pow,hom_qga_value]

theorem hom_qga_delta (e : homQgaAct x g = y) (V : T.Opens) :
    (homQgaLinear 2 false e).val.app (op V) (homQgaDelta x V) = homQgaDelta y V := by
  let H := hom_qga_send (homQgaTransition 2 false e) (hom_qga_cover x) (homQgaDelta x V)
  symm
  apply H.choose_spec.2
  intro W h i j a b
  change homQgcRes (le_inf h b) ((homQgaDelta y V).val j) =
    homQgaDen y g⁻¹ b i ^ 2 * homQgcRes (le_inf h a) ((homQgaDelta x V).val i)
  rw [hom_qga_delta_coord y h b, hom_qga_delta_coord x h a, hom_qga_equation e a b, mul_pow]

theorem hom_qga_sigma (x : T ⟶ homQpsX k) (V : T.Opens) :
    (homQgaSigned x).hom.val.app (op V) (homQgaSigma x V) = homQgaDelta x V := by
  rw [homQgaSigma, hom_qga_signed_pull, hom_qah_section]
  rfl

theorem hom_qga_invariant (e : homQgaAct x g = y) (V : T.Opens) :
    (homQgaAntiIso e).hom.val.app (op V) (homQgaSigma x V) = homQgaSigma y V := by
  have hh : (homQgaSigned y).hom.val.app (op V)
      ((homQgaAntiIso e).hom.val.app (op V) (homQgaSigma x V)) =
      (homQgaLinear 2 false e).val.app (op V)
        ((homQgaSigned x).hom.val.app (op V) (homQgaSigma x V)) :=
    congrArg (fun f : homQgaAnti x ⟶ homQgaLine 2 false y =>
      f.val.app (op V) (homQgaSigma x V)) (hom_qga_equivariant e)
  rw [hom_qga_sigma, hom_qga_delta e, ← hom_qga_sigma y] at hh
  exact (hom_qiu_apply_inv _ (homQgaSigned y) V _).symm.trans
    ((congrArg ((homQgaSigned y).inv.val.app (op V)) hh).trans
      (hom_qiu_apply_inv _ (homQgaSigned y) V _))

end Sections

section Field
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {i j : I₄}
    {p q : Fin 2 → K} {x y : Spec (.of K) ⟶ homQpsX k}

theorem hom_qga_eval_u (k : Type u) [Field k] [Algebra k K] (hi : HomQpgOn i p q) :
    homQdiRow i.1 (homQsmEval k hi (homQscU k i)) = (p i.1)⁻¹ • p := by
  funext d
  have e := hom_qip_u k hi d
  rw [div_eq_inv_mul] at e
  rw [Pi.smul_apply,smul_eq_mul, ← e,homQdiRow]
  simp only [eq_comm (a := d), apply_ite (homQsmEval k hi), map_one]

theorem hom_qga_eval_v (k : Type u) [Field k] [Algebra k K] (hi : HomQpgOn i p q) :
    homQdiRow i.2 (homQsmEval k hi (homQscV k i)) = (q i.2)⁻¹ • q := by
  funext d
  have e := hom_qip_v k hi d
  rw [div_eq_inv_mul] at e
  rw [Pi.smul_apply,smul_eq_mul, ← e,homQdiRow]
  simp only [eq_comm (a := d), apply_ite (homQsmEval k hi), map_one]

theorem hom_qga_field (g : SL K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) :
    homQgaAct x (homQgaParam g) = y := by
  have aux (v : Fin 2 → K) (c d : Fin 2) (hc : v c ≠ 0) (hd : (v ᵥ* g.1) d ≠ 0) :
      HomQgaStep ((v c)⁻¹ • v) g (((v ᵥ* g.1) d)⁻¹ • (v ᵥ* g.1)) := by
    refine ⟨(Units.mk0 (v c) hc)⁻¹ * Units.mk0 ((v ᵥ* g.1) d) hd, ?_⟩
    rw [vecMul_smul, smul_smul, Units.val_mul, Units.val_mk0, mul_assoc, mul_inv_cancel₀ hd, mul_one]
    rfl
  rw [hx,hy]
  apply hom_qga_test (homQsmEval k hi) (homQsmEval k hj) g
  · rw [hom_qga_eval_u k hi, hom_qga_eval_u k hj]
    exact aux _ _ _ hi.1 hj.1
  · rw [hom_qga_eval_v k hi, hom_qga_eval_v k hj]
    exact aux _ _ _ hi.2 hj.2

theorem hom_qga_right_points (x : HomQipOver k K) (g : SL K) :
    homQgaInsert x.val (homQgaParam g) ≫ homQgaAction k = (homQipRight k x g).val := by
  obtain ⟨_,_,_,_,hi,hj,hx,hy⟩ := hom_qip_moves k x g
  rw [hom_qga_insert,hom_qga_field g hi hj hx hy]

theorem hom_qga_on (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    ⊤ ≤ homQgaOpen x i :=
  fun t _ => hom_qih_on k hi hx ⟨t,rfl⟩

theorem hom_qga_field_den (g : SL K) (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi)
    (j : I₄) :
    (Scheme.ΓSpecIso (.of K)).hom.hom (homQgaDen x (homQgaParam g) (hom_qga_on hi hx) j) =
      ((p ᵥ* g.1) j.1 * (q ᵥ* g.1) j.2) / (p i.1 * q i.2) := by
  let f := (Scheme.ΓSpecIso (.of K)).hom.hom
  have hf (z : homQpgChart k i) :
      f (homQgaValue x (hom_qga_on hi hx) z) = homQsmEval k hi z :=
    hom_qih_value k hi hx (hom_qih_on k hi hx) le_rfl z
  have hg : SpecialLinearGroup.map f (homQgaMatrix (homQgaParam g) ⊤) = g := by
    apply SpecialLinearGroup.ext
    intro c d
    change f (homQgcRes le_rfl ((Scheme.ΓSpecIso (.of K)).inv (g.1 c d))) = _
    rw [hom_qgc_id]
    exact CategoryTheory.congr_fun (Scheme.ΓSpecIso (.of K)).inv_hom_id (g.1 c d)
  change f _ = _
  rw [homQgaDen,map_mul,← hom_qah_row_map,← hom_qah_row_map,hg,homQgaU,homQgaV,
    ← hom_qga_map_row, ← hom_qga_map_row, hf, hf,hom_qga_eval_u k hi,hom_qga_eval_v k hi,
    vecMul_smul,vecMul_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    div_eq_inv_mul,mul_inv]
  ac_rfl

theorem hom_qga_field_factor (g : SL K)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hy : y = homQsmPoint k hj) (i : I₄) :
    (Scheme.ΓSpecIso (.of K)).hom.hom
        (homQgaDen y (homQgaParam g)⁻¹ (hom_qga_on hj hy) i) =
      homQsmFactor i j g p q := by
  rw [homQgaParam, ← map_inv, hom_qga_field_den g⁻¹ hj hy, hom_ohc_vec_cancel,
    hom_ohc_vec_cancel]
  rfl

end Field

section Fibers
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {i j : I₄}
    {p q : Fin 2 → K} {x y : Spec (.of K) ⟶ homQpsX k}

/-- Compare the action on the whole pulled-back line over Spec K with
the intrinsic action on arbitrary fibers, even over the diagonal. -/
theorem hom_qga_fiber (g : SL K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihAnti k x)
    (s : HomQgcSec (homQgaPullLaw x (homQgcJacob k)) ⊤)
    (hs : (Scheme.ΓSpecIso (.of K)).hom.hom
      (homQgcLocal (homQgaPullLaw x (homQgcJacob k)) (hom_qga_on hi hx) s) =
        homQihFrame k hi hx z) :
    (Scheme.ΓSpecIso (.of K)).hom.hom
      (homQgcLocal (homQgaPullLaw y (homQgcJacob k)) (hom_qga_on hj hy)
        ((homQgaAntiIso (hom_qga_field g hi hj hx hy)).hom.val.app (op ⊤) s)) =
      homQihFrame k hj hy (homQihAct k g hi hj hx hy z) := by
  rw [hom_qga_anti (hom_qga_field g hi hj hx hy) (hom_qga_on hi hx) (hom_qga_on hj hy),
    map_mul, hs, map_mul, map_mul, map_pow, homQgcE, homQgcE, hom_qgc_sign, hom_qgc_sign,
    hom_qga_field_factor g hj hy, hom_qih_act, hom_qsm_jac_action]
  rfl

theorem hom_qga_cartier_fiber (g : SL K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) (z : HomQihFiber (homQgcDiv k 2) x)
    (s : HomQgcSec (homQgaPullLaw x (homQgcDiv k 2)) ⊤)
    (hs : (Scheme.ΓSpecIso (.of K)).hom.hom
      (homQgcLocal (homQgaPullLaw x (homQgcDiv k 2)) (hom_qga_on hi hx) s) =
        homQihCoord (homQgcDiv k 2) x (hom_qih_on k hi hx) z) :
    (Scheme.ΓSpecIso (.of K)).hom.hom
      (homQgcLocal (homQgaPullLaw y (homQgcDiv k 2)) (hom_qga_on hj hy)
        ((homQgaLinear 2 false (hom_qga_field g hi hj hx hy)).val.app (op ⊤) s)) =
      homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy) (homQihCartierAct k g hi hj hx hy z) := by
  have e := hom_qga_linear 2 false (hom_qga_field g hi hj hx hy)
    (hom_qga_on hi hx) (hom_qga_on hj hy) s
  refine (congrArg (Scheme.ΓSpecIso (.of K)).hom.hom e).trans ?_
  change (Scheme.ΓSpecIso (.of K)).hom.hom
    (homQgaDen y (homQgaParam g)⁻¹ (hom_qga_on hj hy) i ^ 2 *
      homQgcLocal (homQgaPullLaw x (homQgcDiv k 2)) (hom_qga_on hi hx) s) = _
  rw [map_mul, map_pow, hom_qga_field_factor g hj hy, hs, hom_qih_cartier_act]

end Fibers

section Relative
variable {k : Type u} [Field k] {T S : Scheme.{u}} {i j : I₄}
  {V : T.Opens} {x y : T ⟶ homQpsX k}

theorem hom_qga_coordinate {A : Type u} [CommRing A] {p : Fin 2 → A} {c : Fin 2}
    {u : Aˣ} {g : SL A} {v w : A}
    (e : HomQgaStep p g (homQdiRow c v)) (hu : (p ᵥ* g.1) c = u.val)
    (hw : homQdiRow c w = fun d => (u⁻¹).val * (p ᵥ* g.1) d) :
    w = v := by
  have h := congrFun hw (1-c)
  rw [(hom_qga_row e).1, hu, ← mul_assoc, Units.inv_mul, one_mul] at h
  fin_cases c <;> simpa [homQdiRow] using h

set_option maxHeartbeats 1200000 in
/-- Allow the matrix to vary along S. On every common chart of T, the
coefficient of the dual determinant map is the Jacobian of the relative
two-form. This applies to the projection from X × SL₂ to SL₂ itself. -/
theorem hom_qga_relative (ρ : T ⟶ S) (g : SL Γ(S,⊤))
    (e : homQgaAct x (homQgaReindex ρ g) = y) (a : V ≤ homQgaOpen x i)
    (b : V ≤ homQgaOpen y j) :
    letI := (ρ.appLE ⊤ V le_top).hom.toAlgebra
    homQahWedge Γ(S,⊤) (homQgaValue y b (homQscU k j)) (homQgaValue y b (homQscV k j)) =
      (homQgcE V i * homQgcE V j * homQgaDen y (homQgaReindex ρ g)⁻¹ b i ^ 2) •
        homQahWedge Γ(S,⊤) (homQgaValue x a (homQscU k i)) (homQgaValue x a (homQscV k i)) := by
  letI := (ρ.appLE ⊤ V le_top).hom.toAlgebra
  letI := ((homQgaValue x a).comp (algebraMap k (homQpgChart k i))).toAlgebra
  let f : homQpgChart k i →ₐ[k] Γ(T,V) := ⟨homQgaValue x a,fun _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hom_qga_chart e a b
  let u := (hom_qga_row h₁).2.unit
  let v := (hom_qga_row h₂).2.unit
  obtain ⟨t,ht,ht',hw,_⟩ := hom_qah_action Γ(S,⊤) f g j u v rfl rfl
  have hU : t (homQscU k j) = homQgaValue y b (homQscU k j) :=
    hom_qga_coordinate (u := u) h₁ rfl ht
  have hV : t (homQscV k j) = homQgaValue y b (homQscV k j) :=
    hom_qga_coordinate (u := v) h₂ rfl ht'
  have hd : ((u*v)⁻¹).val = homQgaDen y (homQgaReindex ρ g)⁻¹ b i := by
    apply (u*v).isUnit.mul_right_inj.mp
    rw [Units.mul_inv]
    change 1 = homQgaDen x (homQgaReindex ρ g) a j * _
    rw [hom_qga_den_mul e _ a b, mul_inv_cancel,hom_qga_den_self]
  rw [hU,hV,homQcsSigned,Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val,hd] at hw
  exact hw

end Relative

section Reindex
variable {k : Type u} [Field k] {T S : Scheme.{u}} {i j : I₄}
  {V : T.Opens} {W : S.Opens} {x y : T ⟶ homQpsX k} {g : SL Γ(T,⊤)}
  (ρ : S ⟶ T) (e : W ≤ ρ ⁻¹ᵁ V)

theorem hom_qga_den_base (g : SL Γ(T,⊤)) (a : V ≤ homQgaOpen x i)
    (a' : W ≤ homQgaOpen (ρ ≫ x) i) (j : I₄) :
    (ρ.appLE V W e).hom (homQgaDen x g a j) =
      homQgaDen (ρ ≫ x) (homQgaReindex ρ g) a' j := by
  have ha (r : homQpgChart k i) :
      (ρ.appLE V W e).hom (homQgaValue x a r) = homQgaValue (ρ ≫ x) a' r :=
    CategoryTheory.congr_fun (Scheme.appLE_comp_appLE ρ x (homQgcOpen k i) V W a e)
      (homQgcValue le_rfl r)
  have hg : SpecialLinearGroup.map (ρ.appLE V W e).hom (homQgaMatrix g V) =
      homQgaMatrix (homQgaReindex ρ g) W := by
    have he : T.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ≫ ρ.appLE V W e =
        ρ.appTop ≫ S.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op := by
      rw [ρ.map_appLE]
      rfl
    exact SpecialLinearGroup.ext _ _ fun c d => CategoryTheory.congr_fun he (g.1 c d)
  rw [homQgaDen,homQgaDen,map_mul,← hom_qah_row_map,← hom_qah_row_map,hg]
  unfold homQgaU homQgaV
  rw [← hom_qga_map_row, ← hom_qga_map_row, ha, ha]

theorem hom_qga_scale_base (n : ℕ) (ideal : Bool) (g : SL Γ(T,⊤))
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j)
    (a' : W ≤ homQgaOpen (ρ ≫ x) i) (b' : W ≤ homQgaOpen (ρ ≫ y) j) :
    (ρ.appLE V W e).hom (homQgaScale n ideal x y g a b) =
      homQgaScale n ideal (ρ ≫ x) (ρ ≫ y) (homQgaReindex ρ g) a' b' := by
  cases ideal
  · change (ρ.appLE V W e).hom (homQgaDen y g⁻¹ b i ^ n) =
      homQgaDen (ρ ≫ y) (homQgaReindex ρ g)⁻¹ b' i ^ n
    rw [map_pow, hom_qga_den_base ρ e _ b b', map_inv]
  · change (ρ.appLE V W e).hom (homQgaDen x g a j ^ n) =
      homQgaDen (ρ ≫ x) (homQgaReindex ρ g) a' j ^ n
    rw [map_pow, hom_qga_den_base ρ e _ a a']

theorem hom_qga_reindex (d : homQgaAct x g = y) :
    homQgaAct (ρ ≫ x) (homQgaReindex ρ g) = ρ ≫ y :=
  (hom_qga_act_pre x g ρ).symm.trans (congrArg (ρ ≫ ·) d)

theorem hom_qga_linear_base (n : ℕ) (ideal : Bool) (d : homQgaAct x g = y)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j)
    (a' : W ≤ homQgaOpen (ρ ≫ x) i) (b' : W ≤ homQgaOpen (ρ ≫ y) j)
    (s : HomQgcSec (homQgaPullLaw x (homQgaPower k n ideal)) V)
    (t : HomQgcSec (homQgaPullLaw (ρ ≫ x) (homQgaPower k n ideal)) W)
    (hs : (ρ.appLE V W e).hom (homQgcLocal (homQgaPullLaw x (homQgaPower k n ideal)) a s) =
      homQgcLocal (homQgaPullLaw (ρ ≫ x) (homQgaPower k n ideal)) a' t) :
    (ρ.appLE V W e).hom (homQgcLocal (homQgaPullLaw y (homQgaPower k n ideal)) b
      ((homQgaLinear n ideal d).val.app (op V) s)) =
    homQgcLocal (homQgaPullLaw (ρ ≫ y) (homQgaPower k n ideal)) b'
      ((homQgaLinear n ideal (hom_qga_reindex ρ d)).val.app (op W) t) := by
  rw [hom_qga_linear n ideal d a b, hom_qga_linear n ideal _ a' b', map_mul,
    hom_qga_scale_base ρ e n ideal g a b a' b',hs]

theorem hom_qga_anti_base (d : homQgaAct x g = y)
    (a : V ≤ homQgaOpen x i) (b : V ≤ homQgaOpen y j)
    (a' : W ≤ homQgaOpen (ρ ≫ x) i) (b' : W ≤ homQgaOpen (ρ ≫ y) j)
    (s : HomQgcSec (homQgaPullLaw x (homQgcJacob k)) V)
    (t : HomQgcSec (homQgaPullLaw (ρ ≫ x) (homQgcJacob k)) W)
    (hs : (ρ.appLE V W e).hom (homQgcLocal (homQgaPullLaw x (homQgcJacob k)) a s) =
      homQgcLocal (homQgaPullLaw (ρ ≫ x) (homQgcJacob k)) a' t) :
    (ρ.appLE V W e).hom (homQgcLocal (homQgaPullLaw y (homQgcJacob k)) b
      ((homQgaAntiIso d).hom.val.app (op V) s)) =
    homQgcLocal (homQgaPullLaw (ρ ≫ y) (homQgcJacob k)) b'
      ((homQgaAntiIso (hom_qga_reindex ρ d)).hom.val.app (op W) t) := by
  rw [hom_qga_anti d a b, hom_qga_anti _ a' b',map_mul,hs,map_mul,map_pow,
    hom_qga_den_base ρ e g⁻¹ b b', map_inv, map_mul]
  unfold homQgcE
  rw [hom_qgc_sign,hom_qgc_sign]

end Reindex

end
end Manin
