import Manin.HomQuadricIntrinsicHeight
import Manin.HomQuadricAffinePicard
import Mathlib.AlgebraicGeometry.IdealSheaf
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The ideal of the relative diagonal on the product of projective lines

We compute the kernel of the actual diagonal morphism, extend its powers
from affine opens by local membership, and take the sheaf of all compatible
linear functionals. Evaluation on a generator gives the coordinates of
#78, including at points on the diagonal.
-/

namespace Manin
open AlgebraicGeometry CategoryTheory Opposite CategoryTheory.Limits TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2
noncomputable section

section Diagonal
variable (k : Type u) [Field k]
abbrev homQdiDelta : homQpcZ k ⟶ homQpsX k := pullback.diagonal (homQpcStruct k)

theorem hom_qdi_closed : IsClosedImmersion (homQdiDelta k) := by
  let C : (homQpsX k).OpenCover := {
    J := I₄
    obj := homQpsA k
    map := homQpsChart k
    f x := (hom_qps_cover k x).choose
    covers x := (hom_qps_cover k x).choose_spec }
  refine IsLocalAtTarget.of_openCover (P := @IsClosedImmersion) C fun i => ?_
  change IsClosedImmersion (pullback.snd (homQdiDelta k) (homQpsChart k i))
  let P : MorphismProperty Scheme := @IsClosedImmersion
  change P (pullback.snd (pullback.diagonal (homQpcStruct k)) (homQpsChart k i))
  rw [← show P _ ↔ P _ from P.cancel_left_of_respectsIso
    (hom_qps_diagonal k i).isoPullback.hom (pullback.snd _ _),
    (hom_qps_diagonal k i).isoPullback_hom_snd]
  exact hom_qps_diag_closed k i

theorem hom_qdi_le {X Y : Scheme.{u}} {f g : Y ⟶ X} (e : f = g)
    {U : X.Opens} {V : Y.Opens} {a : V ≤ f ⁻¹ᵁ U} {b : V ≤ g ⁻¹ᵁ U} :
    f.appLE U V a = g.appLE U V b := by subst g; rfl

theorem hom_qdi_pull {X Y A B : Scheme.{u}} {f : Y ⟶ X} {q : B ⟶ A} {j : B ⟶ Y}
    {p : A ⟶ X} [IsOpenImmersion p] (H : IsPullback j q f p)
    (s : Γ(X,p.opensRange)) :
    (f.app p.opensRange).hom s = 0 ↔ q.appTop.hom (homQgpPull p rfl s) = 0 := by
  have : IsOpenImmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have hp : j.opensRange = f ⁻¹ᵁ p.opensRange := by
    simpa only [show q ⁻¹ᵁ ⊤ = ⊤ from rfl, Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H.flip ⊤
  rw [← (homQgpPull j hp).injective.eq_iff, map_zero]
  change (f.app p.opensRange ≫ j.appLE _ ⊤ _).hom s =
    0 ↔ (p.appLE _ ⊤ _ ≫ q.app ⊤).hom s = 0
  rw [f.app_eq_appLE, q.app_eq_appLE, Scheme.appLE_comp_appLE, Scheme.appLE_comp_appLE]
  exact iff_of_eq (congrArg (fun z : Γ(X,p.opensRange) ⟶ Γ(B,⊤) => z.hom s = 0) (hom_qdi_le H.w))

theorem hom_qdi_value (i : I₄) (r : homQpgChart k i) :
    homQgpA k i (homQgcValue (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl) r) =
    (Scheme.ΓSpecIso (.of (homQpgChart k i))).inv.hom r := by
  let U := homQgcOpen k i
  let a : U ≤ homQgcOpen k i := le_rfl
  let p := homQpsChart k i
  let j := homQgcLift a
  let t := IsOpenImmersion.lift U.ι p (by rw [U.range_ι]; exact le_rfl)
  have ht : t ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have e : t ≫ j = 𝟙 _ := by
    rw [← cancel_mono p, Category.assoc, show j ≫ p = U.ι from hom_qgc_lift a,
      ht, Category.id_comp]
  have et : U.topIso.hom ≫ p.appLE U ⊤ (hom_qgp_pre p rfl) = t.appTop := by
    rw [← Iso.eq_inv_comp]
    have eι : U.ι.appLE U ⊤ (by exact fun x _ => x.property) = U.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
    have e' : (t ≫ U.ι).appLE U ⊤ (by exact fun x _ => (t.base x).property) =
        U.topIso.inv ≫ t.appTop := by
      rw [← eι, Scheme.Hom.appTop, t.app_eq_appLE, Scheme.appLE_comp_appLE]
      rfl
    exact (hom_qdi_le ht.symm).trans e'
  change ((Scheme.ΓSpecIso _).inv ≫ j.appTop ≫ U.topIso.hom ≫ p.appLE U ⊤ _).hom r = _
  rw [et, ← Scheme.comp_appTop, e, Scheme.id_appTop, Category.comp_id]

abbrev homQdiF (i : I₄) := homQgcValue (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl)
  (homQscEq k i)

theorem hom_qdi_ne (i : I₄) : homQdiF k i ≠ 0 := by
  apply (map_ne_zero_iff _ (homQgpA k i).injective).mp
  rw [homQdiF, hom_qdi_value]
  exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1).mpr (hom_qcs_nonzero k i)

theorem hom_qdi_chart (i : I₄) :
    RingHom.ker ((homQdiDelta k).app (homQgcOpen k i)).hom = Ideal.span {homQdiF k i} := by
  let e := (homQgpA k i).trans (Scheme.ΓSpecIso (.of (homQpgChart k i))).commRingCatIsoToRingEquiv
  have he (s) : (Scheme.ΓSpecIso (.of (homQpgChart k i))).inv.hom (e s) = homQgpA k i s :=
    (Scheme.ΓSpecIso (.of (homQpgChart k i))).commRingCatIsoToRingEquiv.symm_apply_apply _
  have hf : e (homQdiF k i) = homQscEq k i := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (homQpgChart k i))).inv).1
    exact (he _).trans (hom_qdi_value k i _)
  ext s
  have hd : e (homQdiF k i) ∣ e s ↔ homQdiF k i ∣ s := by
    refine ⟨fun h => ?_,map_dvd e⟩
    simpa only [RingEquiv.symm_apply_apply] using map_dvd e.symm h
  erw [RingHom.mem_ker, hom_qdi_pull (hom_qps_diagonal k i), Ideal.mem_span_singleton,
    ← hd, hf, ← Ideal.mem_span_singleton, ← hom_qps_diag_kernel, RingHom.mem_ker]
  erw [← show (Scheme.ΓSpecIso (.of (homQpgChart k i))).inv.hom (e s) =
    homQgpPull (homQpsChart k i) rfl s from he s, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp, RingHom.comp_apply]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1

end Diagonal

section Powers
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) {V W U : X.Opens}

abbrev homQdiK (W : X.Opens) := RingHom.ker (f.app W).hom

theorem hom_qdi_restrict (h : V ≤ W) {s : Γ(X,W)} (hs : s ∈ homQdiK f W ^ n) :
    homQgcRes h s ∈ homQdiK f V ^ n := by
  have e : Ideal.map (homQgcRes h) (homQdiK f W) ≤ homQdiK f V := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change (f.app W).hom r = 0 at hr
    change (X.presheaf.map (homOfLE h).op ≫ f.app V).hom r = 0
    rw [Scheme.Hom.naturality, CommRingCat.hom_comp, RingHom.comp_apply, hr, map_zero]
  have t := Ideal.mem_map_of_mem (homQgcRes h) hs
  rw [Ideal.map_pow] at t
  exact Ideal.pow_right_mono e n t

/-- The power of the kernel as a sheaf. Products need only exist locally. -/
def homQdiIdeal (W : X.Opens) : Ideal Γ(X,W) where
  carrier := {s | ∀ x : W, ∃ V : X.Opens, ∃ h : V ≤ W,
    x.val ∈ V ∧ homQgcRes h s ∈ homQdiK f V ^ n}
  zero_mem' := fun x => ⟨W,le_rfl,x.property,by rw [map_zero]; exact Ideal.zero_mem _⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V,h,hx,a⟩ := hs x
    obtain ⟨U,g,hx',b⟩ := ht x
    refine ⟨V ⊓ U,inf_le_left.trans h,⟨hx,hx'⟩,?_⟩
    rw [map_add]
    apply Ideal.add_mem
    · simpa only [hom_qgc_comp] using hom_qdi_restrict f n (inf_le_left (a := V) (b := U)) a
    · simpa only [hom_qgc_comp] using hom_qdi_restrict f n (inf_le_right (a := V) (b := U)) b
  smul_mem' := by
    intro r s hs x
    obtain ⟨V,h,hx,a⟩ := hs x
    refine ⟨V,h,hx,?_⟩
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ a

theorem hom_qdi_res (h : V ≤ W) {s : Γ(X,W)} (hs : s ∈ homQdiIdeal f n W) :
    homQgcRes h s ∈ homQdiIdeal f n V := by
  intro x
  obtain ⟨U,g,hx,a⟩ := hs ⟨x.val,h x.property⟩
  refine ⟨V ⊓ U,inf_le_left,⟨x.property,hx⟩,?_⟩
  rw [hom_qgc_comp]
  simpa only [hom_qgc_comp] using hom_qdi_restrict f n (inf_le_right (a := V) (b := U)) a

theorem hom_qdi_mem {s : Γ(X,W)} (hs : s ∈ homQdiK f W ^ n) :
    s ∈ homQdiIdeal f n W :=
  fun x => ⟨W,le_rfl,x.property,by rw [hom_qgc_id]; exact hs⟩

theorem hom_qdi_one (W : X.Opens) : homQdiIdeal f 1 W = homQdiK f W := by
  apply le_antisymm _ (fun s hs => hom_qdi_mem f 1 (by rwa [pow_one]))
  intro s hs
  choose U h hx ha using hs
  have hc : f ⁻¹ᵁ W ≤ ⨆ x, f ⁻¹ᵁ U x := fun y hy =>
    Opens.mem_iSup.mpr ⟨⟨f.base y,hy⟩,hx ⟨f.base y,hy⟩⟩
  change (f.app W).hom s = 0
  apply Y.sheaf.eq_of_locally_eq' _ _ (fun x => (Opens.map f.base).map (homOfLE (h x))) hc
  intro x
  have hy := ha x
  rw [pow_one] at hy
  change (X.presheaf.map (homOfLE (h x)).op ≫ f.app (U x)).hom s = 0 at hy
  rw [Scheme.Hom.naturality, CommRingCat.hom_comp, RingHom.comp_apply] at hy
  exact hy.trans (map_zero _).symm

abbrev HomQdiSec (W : X.Opens) := ↥(homQdiIdeal f n W)

def homQdiRes (h : V ≤ W) (s : HomQdiSec f n W) : HomQdiSec f n V :=
  ⟨_,hom_qdi_res f n h s.property⟩

def homQdiPre : X.PresheafOfModules where
  obj W := ModuleCat.of Γ(X,W.unop) (HomQdiSec f n W.unop)
  map {W V} h := ConcreteCategory.ofHom (C := ModuleCat (Γ(X,W.unop))) {
    toFun := homQdiRes f n h.unop.le
    map_add' := fun s t => Subtype.ext (map_add _ _ _)
    map_smul' := fun r s => Subtype.ext (map_mul _ _ _) }
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (hom_qgc_id _)
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Subtype.ext (hom_qgc_comp _ _ _).symm

def homQdiSheaf : X.Modules where
  val := homQdiPre f n
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (homQdiPre f n).presheaf).mpr
    intro J U s hs
    let t : ∀ i, HomQdiSec f n (U i) := s
    obtain ⟨r,hr,hu⟩ := X.sheaf.existsUnique_gluing' U (iSup U)
      (fun i => homOfLE (le_iSup U i)) le_rfl (fun i => (t i).val)
      (fun i j => congrArg (fun w : HomQdiSec f n (U i ⊓ U j) => w.val) (hs i j))
    have hm : r ∈ homQdiIdeal f n (iSup U) := by
      intro x
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp x.property
      obtain ⟨V,h,hx,hv⟩ := (t i).property ⟨x.val,hi⟩
      refine ⟨V,h.trans (le_iSup U i),hx,?_⟩
      rw [← hom_qgc_comp h (le_iSup U i), show homQgcRes (le_iSup U i) r = _ from hr i]
      exact hv
    refine ⟨show HomQdiSec f n _ from ⟨r,hm⟩,fun i => Subtype.ext (hr i),?_⟩
    intro v hv
    exact Subtype.ext (hu _ fun i =>
      congrArg (fun w : HomQdiSec f n (U i) => w.val) (hv i))
end Powers

section Frames
variable {k : Type u} [Field k] {W V : (homQpsX k).Opens} {i j : I₄} (n : ℕ)

abbrev homQdiPower (k : Type u) [Field k] (n : ℕ) := homQdiSheaf (homQdiDelta k) n
abbrev homQdiGen (a : W ≤ homQgcOpen k i) := homQgcValue a (homQscEq k i) ^ n

theorem hom_qdi_gen_res (a : W ≤ homQgcOpen k i) (h : V ≤ W) :
    homQgcRes h (homQdiGen n a) = homQdiGen n (h.trans a) := by
  rw [homQdiGen, map_pow, hom_qgc_value_res]

theorem hom_qdi_affine (a : W ≤ homQgcOpen k i) (hw : IsAffineOpen W) :
    homQdiK (homQdiDelta k) W ^ n = Ideal.span {homQdiGen n a} := by
  letI := hom_qdi_closed k
  let U : (homQpsX k).affineOpens :=
    ⟨homQgcOpen k i,isAffineOpen_opensRange (homQpsChart k i)⟩
  have e := (homQdiDelta k).ker.map_ideal (U := ⟨W,hw⟩) (V := U) a
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at e
  change Ideal.map (homQgcRes a) (RingHom.ker ((homQdiDelta k).app (homQgcOpen k i)).hom) =
    homQdiK (homQdiDelta k) W at e
  rw [← e, hom_qdi_chart, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    homQdiF, hom_qgc_value_res]

/-- The equation and each power are regular even after restriction to a
non-affine open. This formulation includes the empty open. -/
theorem hom_qdi_regular (a : W ≤ homQgcOpen k i) :
    Function.Injective (fun r => homQdiGen n a * r) := by
  let X := homQpsX k
  let U := homQgcOpen k i
  have hU : IsAffineOpen U := isAffineOpen_opensRange (homQpsChart k i)
  letI : IsDomain Γ(X,U) := hom_qap_chart_domain k i
  intro s t e
  change homQdiGen n a * s = homQdiGen n a * t at e
  choose g h hx using fun x : W => hU.exists_basicOpen_le (V := W) x (a x.property)
  refine X.sheaf.eq_of_locally_eq' (fun x => X.basicOpen (g x)) W (fun x => homOfLE (h x))
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩) s t ?_
  intro x
  have hg : g x ≠ 0 := by
    intro he
    have h' := hx x
    rw [he, Scheme.basicOpen_zero] at h'
    exact h'
  letI : IsDomain Γ(X,X.basicOpen (g x)) := hom_qap_sub hU hg rfl
  have hn : homQgcRes ((h x).trans a) (homQdiF k i) ≠ 0 :=
    (map_ne_zero_iff _ (hom_qap_inj hU hg _ rfl)).mpr (hom_qdi_ne k i)
  rw [homQdiF, hom_qgc_value_res] at hn
  have eq := congrArg (homQgcRes (h x)) e
  rw [map_mul, map_mul, hom_qdi_gen_res] at eq
  change homQgcRes (h x) s = homQgcRes (h x) t
  exact mul_left_cancel₀ (pow_ne_zero n hn) eq

theorem hom_qdi_principal (a : W ≤ homQgcOpen k i) :
    homQdiIdeal (homQdiDelta k) n W = Ideal.span {homQdiGen n a} := by
  let X := homQpsX k
  have hU : IsAffineOpen (homQgcOpen k i) := isAffineOpen_opensRange (homQpsChart k i)
  apply le_antisymm
  · intro s hs
    have aux (x : W) : ∃ D : X.Opens, ∃ h : D ≤ W, x.val ∈ D ∧
        ∃ r : Γ(X,D), homQgcRes h s = homQdiGen n (h.trans a) * r := by
      obtain ⟨V,h,hx,hv⟩ := hs x
      obtain ⟨g,hg,hx'⟩ := hU.exists_basicOpen_le (V := V) ⟨x.val,hx⟩ (a x.property)
      refine ⟨X.basicOpen g,hg.trans h,hx',?_⟩
      have e := hom_qdi_restrict _ _ hg hv
      rw [hom_qdi_affine n ((hg.trans h).trans a) (hU.basicOpen g), Ideal.mem_span_singleton,
        hom_qgc_comp] at e
      exact e
    choose D h hx r hr using aux
    have hc : W ≤ iSup D := fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
    have he : TopCat.Presheaf.IsCompatible X.sheaf.val D r := by
      intro x y
      let p : D x ⊓ D y ≤ D x := inf_le_left
      let q : D x ⊓ D y ≤ D y := inf_le_right
      apply hom_qdi_regular n ((p.trans (h x)).trans a)
      have u := congrArg (homQgcRes p) (hr x)
      have v := congrArg (homQgcRes q) (hr y)
      rw [hom_qgc_comp, map_mul, hom_qdi_gen_res] at u v
      exact u.symm.trans v
    obtain ⟨t,ht,_⟩ := X.sheaf.existsUnique_gluing' D W (fun x => homOfLE (h x)) hc r he
    rw [Ideal.mem_span_singleton]
    refine ⟨t,X.sheaf.eq_of_locally_eq' D W (fun x => homOfLE (h x)) hc _ _ ?_⟩
    intro x
    change homQgcRes (h x) s = homQgcRes (h x) (homQdiGen n a * (show Γ(X,W) from t))
    rw [hr x, map_mul, hom_qdi_gen_res, show homQgcRes (h x) t = r x from ht x]
  · apply Ideal.span_le.mpr
    rintro _ ⟨rfl⟩
    have b : homQdiGen n (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl) ∈
        homQdiK (homQdiDelta k) (homQgcOpen k i) ^ n := by
      rw [hom_qdi_affine n le_rfl hU]
      exact Ideal.subset_span (Set.mem_singleton _)
    have e := hom_qdi_restrict _ _ a b
    rw [hom_qdi_gen_res] at e
    exact hom_qdi_mem _ _ e

theorem hom_qdi_kernel (a : W ≤ homQgcOpen k i) :
    RingHom.ker ((homQdiDelta k).app W).hom = Ideal.span {homQgcValue a (homQscEq k i)} := by
  simpa only [hom_qdi_one, homQdiGen, pow_one] using hom_qdi_principal 1 a

def homQdiMul (a : W ≤ homQgcOpen k i) :
    Γ(homQpsX k,W) →ₗ[Γ(homQpsX k,W)] HomQdiSec (homQdiDelta k) n W where
  toFun r := ⟨homQdiGen n a * r,by
    rw [hom_qdi_principal n a, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _⟩
  map_add' r t := Subtype.ext (mul_add _ r t)
  map_smul' r t := Subtype.ext (mul_left_comm _ r t)

def homQdiCoord (a : W ≤ homQgcOpen k i) :
    HomQdiSec (homQdiDelta k) n W ≃ₗ[Γ(homQpsX k,W)] Γ(homQpsX k,W) := by
  refine (LinearEquiv.ofBijective (homQdiMul n a) ⟨?_,?_⟩).symm
  · exact fun _ _ h => hom_qdi_regular n a (congrArg Subtype.val h)
  · intro s
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ((hom_qdi_principal n a).le s.property)
    exact ⟨r,Subtype.ext hr.symm⟩

theorem hom_qdi_coord (a : W ≤ homQgcOpen k i) (s : HomQdiSec (homQdiDelta k) n W) :
    homQdiGen n a * homQdiCoord n a s = s.val :=
  congrArg Subtype.val ((homQdiCoord n a).symm_apply_apply s)

theorem hom_qdi_coord_res (a : W ≤ homQgcOpen k i) (h : V ≤ W)
    (s : HomQdiSec (homQdiDelta k) n W) :
    homQgcRes h (homQdiCoord n a s) =
      homQdiCoord n (h.trans a) (homQdiRes (homQdiDelta k) n h s) := by
  apply hom_qdi_regular n (h.trans a)
  dsimp only
  rw [hom_qdi_coord, ← hom_qdi_gen_res n a h, ← map_mul, hom_qdi_coord]
  rfl

def homQdiPowerFrame (k : Type u) [Field k] (n : ℕ) :
    HomQidFrame (homQgcOpen k) (homQdiPower k n) where
  coord _ _ a := homQdiCoord n a
  natural _ _ _ a h s := hom_qdi_coord_res n a h s

theorem hom_qdi_power_matches (k : Type u) [Field k] (n : ℕ) :
    HomQidMatches (homQgcDual (homQgcDiv k n)) (homQdiPowerFrame k n) := by
  intro i j W a b s
  change homQdiCoord n b s = homQgcValue a (homQscDen k i j) ^ n * homQdiCoord n a s
  apply hom_qdi_regular n b
  dsimp only
  rw [hom_qdi_coord, ← mul_assoc, mul_comm (homQdiGen n b), homQdiGen, ← mul_pow,
    ← hom_qgc_equation a b, hom_qdi_coord]

def homQdiPowerIso (k : Type u) [Field k] (n : ℕ) :
    homQdiPower k n ≅ homQgcSheaf (homQgcDual (homQgcDiv k n)) :=
  homQidIso _ (hom_qdi_power_matches k n) (hom_qgc_cover k)

end Frames

section Functionals
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) {V W Z : X.Opens}

/-- Linear functionals on the actual sheaf power, simultaneously on all
subopens. This definition uses no trivializations. -/
def homQdiFunc (W : X.Opens) : AddSubgroup
    (∀ V : Set.Iic W, HomQdiSec f n V.val →ₗ[Γ(X,V.val)] Γ(X,V.val)) where
  carrier := {L | ∀ (V Z : X.Opens) (e : V ≤ W) (h : Z ≤ V) (s : HomQdiSec f n V),
    homQgcRes h (L ⟨V,e⟩ s) = L ⟨Z,h.trans e⟩ (homQdiRes f n h s)}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := by
    intro s t hs ht V Z e h r
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hs V Z e h r, ht V Z e h r]
  neg_mem' := by
    intro s hs V Z e h r
    simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg, hs V Z e h r]

abbrev HomQdiFunctional (W : X.Opens) := ↥(homQdiFunc f n W)

theorem hom_qdi_ext {L M : HomQdiFunctional f n W}
    (h : ∀ V e s, L.val ⟨V,e⟩ s = M.val ⟨V,e⟩ s) : L = M :=
  Subtype.ext (funext fun V => LinearMap.ext (h V.val V.property))

instance homQdiSmul (W : X.Opens) : SMul Γ(X,W) (HomQdiFunctional f n W) where
  smul r L := ⟨fun V => homQgcRes V.property r • L.val V, by
    intro V Z e h s
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, hom_qgc_comp, L.property V Z e h s]
    rfl⟩

theorem hom_qdi_smul (r : Γ(X,W)) (L : HomQdiFunctional f n W) (V) (e : V ≤ W) (s) :
    (r • L).val ⟨V,e⟩ s = homQgcRes e r * L.val ⟨V,e⟩ s := rfl

instance homQdiModule (W : X.Opens) : Module Γ(X,W) (HomQdiFunctional f n W) where
  one_smul L := hom_qdi_ext f n fun V e s => by rw [hom_qdi_smul, map_one, one_mul]
  mul_smul r t L := hom_qdi_ext f n fun V e s => by
    rw [hom_qdi_smul, hom_qdi_smul, hom_qdi_smul, map_mul, mul_assoc]
  smul_zero r := hom_qdi_ext f n fun V e s => by rw [hom_qdi_smul]; exact mul_zero _
  smul_add r L M := hom_qdi_ext f n fun V e s => by rw [hom_qdi_smul]; exact mul_add _ _ _
  add_smul r t L := hom_qdi_ext f n fun V e s => by rw [hom_qdi_smul, map_add]; exact add_mul _ _ _
  zero_smul L := hom_qdi_ext f n fun V e s => by rw [hom_qdi_smul, map_zero]; exact zero_mul _

def homQdiFunRes (h : V ≤ W) (L : HomQdiFunctional f n W) : HomQdiFunctional f n V :=
  ⟨fun Z => L.val ⟨Z.val,Z.property.trans h⟩,fun Z T e g s => L.property Z T (e.trans h) g s⟩

def homQdiFunPre : X.PresheafOfModules where
  obj W := ModuleCat.of Γ(X,W.unop) (HomQdiFunctional f n W.unop)
  map {W V} h := ConcreteCategory.ofHom (C := ModuleCat (Γ(X,W.unop))) {
    toFun := homQdiFunRes f n h.unop.le
    map_add' := fun _ _ => rfl
    map_smul' := fun r L => hom_qdi_ext f n fun Z e s => by
      change homQgcRes (e.trans h.unop.le) r * L.val ⟨Z,e.trans h.unop.le⟩ s =
        homQgcRes e (homQgcRes h.unop.le r) * L.val ⟨Z,e.trans h.unop.le⟩ s
      rw [hom_qgc_comp] }
  map_id _ := by apply ConcreteCategory.hom_ext; intro s; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro s; rfl

theorem hom_qdi_fun_glue {J : Type u} (U : J → X.Opens) (L : ∀ i, HomQdiFunctional f n (U i))
    (hl : ∀ i j, homQdiFunRes f n (inf_le_left (a := U i) (b := U j)) (L i) =
      homQdiFunRes f n inf_le_right (L j)) :
    ∃! M : HomQdiFunctional f n (iSup U), ∀ i, homQdiFunRes f n (le_iSup U i) M = L i := by
  have hc (V : X.Opens) (e : V ≤ iSup U) : V ≤ ⨆ i, V ⊓ U i :=
    (le_inf le_rfl e).trans (inf_iSup_eq V U).le
  have loc (V : X.Opens) (e : V ≤ iSup U) (s : HomQdiSec f n V) :
      ∃ r : Γ(X,V), ∀ i, homQgcRes (inf_le_left (a := V) (b := U i)) r =
        (L i).val ⟨V ⊓ U i,show V ⊓ U i ≤ U i from inf_le_right⟩ (homQdiRes f n inf_le_left s) := by
    refine (X.sheaf.existsUnique_gluing' _ _ (fun i => homOfLE inf_le_left) (hc V e)
      (fun i => (L i).val ⟨V ⊓ U i,show V ⊓ U i ≤ U i from inf_le_right⟩ (homQdiRes f n inf_le_left s)) ?_).exists
    intro i j
    let Z := V ⊓ U i ⊓ (V ⊓ U j)
    let a : Z ≤ V ⊓ U i := inf_le_left
    let b : Z ≤ V ⊓ U j := inf_le_right
    let h : Z ≤ U i ⊓ U j := le_inf (a.trans inf_le_right) (b.trans inf_le_right)
    have eq : homQdiRes f n a (homQdiRes f n inf_le_left s) =
        homQdiRes f n b (homQdiRes f n inf_le_left s) :=
      Subtype.ext ((hom_qgc_comp _ _ _).trans (hom_qgc_comp _ _ _).symm)
    exact ((L i).property _ _ inf_le_right a _).trans (by
      rw [eq]
      exact (congrArg (fun N : HomQdiFunctional f n (U i ⊓ U j) =>
        N.val ⟨Z,h⟩ (homQdiRes f n b (homQdiRes f n inf_le_left s))) (hl i j)).trans
        ((L j).property _ _ inf_le_right b _).symm)
  choose r hr using loc
  let localApp (V : X.Opens) (e : V ≤ iSup U) : HomQdiSec f n V →ₗ[Γ(X,V)] Γ(X,V) :=
    { toFun := r V e
      map_add' := by
        intro s t
        refine X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) (hc V e) _ _ ?_
        intro i
        let a : V ⊓ U i ≤ V := inf_le_left
        change homQgcRes a (r V e (s+t)) = homQgcRes a (r V e s + r V e t)
        have eq : homQdiRes f n a (s+t) = homQdiRes f n a s + homQdiRes f n a t :=
          Subtype.ext (map_add _ _ _)
        rw [map_add, hr, hr, hr, eq, map_add]
      map_smul' := by
        intro c s
        refine X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) (hc V e) _ _ ?_
        intro i
        let a : V ⊓ U i ≤ V := inf_le_left
        change homQgcRes a (r V e (c • s)) = homQgcRes a (c * r V e s)
        have eq : homQdiRes f n a (c • s) = homQgcRes a c • homQdiRes f n a s :=
          Subtype.ext (map_mul _ _ _)
        rw [map_mul, hr, hr, eq, map_smul, smul_eq_mul] }
  let app (V : Set.Iic (iSup U)) := localApp V.val V.property
  have hm : app ∈ homQdiFunc f n (iSup U) := by
    intro V Z e h s
    refine X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) (hc Z (h.trans e)) _ _ ?_
    intro i
    let a : Z ⊓ U i ≤ Z := inf_le_left
    let b : Z ⊓ U i ≤ V ⊓ U i := inf_le_inf h le_rfl
    change homQgcRes a (homQgcRes h (r V e s)) =
      homQgcRes a (r Z (h.trans e) (homQdiRes f n h s))
    rw [hom_qgc_comp, ← hom_qgc_comp b inf_le_left, hr, hr, (L i).property _ _ _ b]
    exact congrArg ((L i).val ⟨Z ⊓ U i,show Z ⊓ U i ≤ U i from inf_le_right⟩) (Subtype.ext
      ((hom_qgc_comp _ _ _).trans (hom_qgc_comp _ _ _).symm))
  refine ⟨⟨app,hm⟩,?_,?_⟩
  · intro i
    refine hom_qdi_ext f n fun V e s => ?_
    change r V (e.trans (le_iSup U i)) s = (L i).val ⟨V,e⟩ s
    have h := congrArg (homQgcRes (le_inf le_rfl e)) (hr V (e.trans (le_iSup U i)) s i)
    rw [hom_qgc_comp, hom_qgc_id, (L i).property] at h
    exact h.trans (congrArg ((L i).val ⟨V,e⟩) (Subtype.ext
      ((hom_qgc_comp _ _ _).trans (hom_qgc_id _))))
  · intro N hn
    refine hom_qdi_ext f n fun V e s =>
      X.sheaf.eq_of_locally_eq' _ _ (fun i => homOfLE inf_le_left) (hc V e) _ _ ?_
    intro i
    exact (N.property V (V ⊓ U i) e inf_le_left s).trans
      ((congrArg (fun P : HomQdiFunctional f n (U i) =>
        P.val ⟨V ⊓ U i,show V ⊓ U i ≤ U i from inf_le_right⟩ (homQdiRes f n inf_le_left s)) (hn i)).trans
        (hr V e s i).symm)

def homQdiHom : X.Modules where
  val := homQdiFunPre f n
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (homQdiFunPre f n).presheaf).mpr
    intro J U s hs
    exact hom_qdi_fun_glue f n U s hs

end Functionals

section Inverse
variable {k : Type u} [Field k] {W V : (homQpsX k).Opens} {i j : I₄} (n : ℕ)

abbrev homQdiDual (k : Type u) [Field k] (n : ℕ) := homQdiHom (homQdiDelta k) n

def homQdiBasis (a : W ≤ homQgcOpen k i) : HomQdiSec (homQdiDelta k) n W :=
  ⟨homQdiGen n a,(hom_qdi_principal n a).ge (Ideal.subset_span (Set.mem_singleton _))⟩

theorem hom_qdi_basis_res (a : W ≤ homQgcOpen k i) (h : V ≤ W) :
    homQdiRes (homQdiDelta k) n h (homQdiBasis n a) = homQdiBasis n (h.trans a) :=
  Subtype.ext (hom_qdi_gen_res n a h)

theorem hom_qdi_basis_coord (a : W ≤ homQgcOpen k i) :
    homQdiCoord n a (homQdiBasis n a) = 1 :=
  hom_qdi_regular n a ((hom_qdi_coord n a _).trans (mul_one _).symm)

def homQdiEval (a : W ≤ homQgcOpen k i) :
    HomQdiFunctional (homQdiDelta k) n W →ₗ[Γ(homQpsX k,W)] Γ(homQpsX k,W) where
  toFun L := L.val ⟨W,show W ≤ W from le_rfl⟩ (homQdiBasis n a)
  map_add' _ _ := rfl
  map_smul' r L := by
    change homQgcRes le_rfl r * _ = r * _
    rw [hom_qgc_id]

theorem hom_qdi_eval (a : W ≤ homQgcOpen k i) (L : HomQdiFunctional (homQdiDelta k) n W)
    (e : V ≤ W) (s : HomQdiSec (homQdiDelta k) n V) :
    L.val ⟨V,e⟩ s = homQdiCoord n (e.trans a) s * homQgcRes e (homQdiEval n a L) := by
  have hs : homQdiCoord n (e.trans a) s • homQdiBasis n (e.trans a) = s :=
    Subtype.ext ((mul_comm _ _).trans (hom_qdi_coord n (e.trans a) s))
  have hr := L.property W V le_rfl e (homQdiBasis n a)
  rw [hom_qdi_basis_res] at hr
  exact (congrArg (L.val ⟨V,e⟩) hs.symm).trans
    ((map_smul _ _ _).trans (congrArg (homQdiCoord n (e.trans a) s * ·) hr.symm))

def homQdiDualCoord (a : W ≤ homQgcOpen k i) :
    HomQdiFunctional (homQdiDelta k) n W ≃ₗ[Γ(homQpsX k,W)] Γ(homQpsX k,W) := by
  refine LinearEquiv.ofBijective (homQdiEval n a) ⟨?_,?_⟩
  · intro L M h
    refine hom_qdi_ext _ _ fun V e s => ?_
    rw [hom_qdi_eval n a L, hom_qdi_eval n a M, h]
  · intro r
    let L : HomQdiFunctional (homQdiDelta k) n W :=
      ⟨fun V => homQgcRes V.property r • (homQdiCoord n (V.property.trans a)).toLinearMap, by
        intro V Z e h s
        change homQgcRes h (homQgcRes e r * homQdiCoord n (e.trans a) s) =
          homQgcRes (h.trans e) r * homQdiCoord n ((h.trans e).trans a) _
        rw [map_mul, hom_qgc_comp, hom_qdi_coord_res]⟩
    refine ⟨L,?_⟩
    change homQgcRes le_rfl r * homQdiCoord n a (homQdiBasis n a) = r
    rw [hom_qgc_id, hom_qdi_basis_coord, mul_one]

def homQdiFrame (k : Type u) [Field k] (n : ℕ) :
    HomQidFrame (homQgcOpen k) (homQdiDual k n) where
  coord _ _ a := homQdiDualCoord n a
  natural i W V a h s := by
    let L : HomQdiFunctional (homQdiDelta k) n W := s
    have e := L.property W V le_rfl h (homQdiBasis n a)
    rw [hom_qdi_basis_res] at e
    exact e

theorem hom_qdi_matches (k : Type u) [Field k] (n : ℕ) :
    HomQidMatches (homQgcDiv k n) (homQdiFrame k n) := by
  intro i j W a b s
  let L : HomQdiFunctional (homQdiDelta k) n W := s
  have e : homQdiBasis n b = homQgcValue b (homQscDen k j i) ^ n • homQdiBasis n a := by
    apply Subtype.ext
    change homQgcValue b (homQscEq k j) ^ n =
      homQgcValue b (homQscDen k j i) ^ n * homQgcValue a (homQscEq k i) ^ n
    rw [hom_qgc_equation b a, mul_pow]
  exact (congrArg (L.val ⟨W,show W ≤ W from le_rfl⟩) e).trans (map_smul _ _ _)

def homQdiIso (k : Type u) [Field k] (n : ℕ) :
    homQdiDual k n ≅ homQgcSheaf (homQgcDiv k n) :=
  homQidIso _ (hom_qdi_matches k n) (hom_qgc_cover k)

/-- The canonical section is the inclusion of the sheaf power itself. -/
def homQdiSection (k : Type u) [Field k] (n : ℕ) :
    HomQdiFunctional (homQdiDelta k) n ⊤ :=
  ⟨fun V => (homQdiIdeal (homQdiDelta k) n V.val).subtype,fun _ _ _ _ _ => rfl⟩

theorem hom_qdi_section_coord (a : W ≤ homQgcOpen k i) :
    (homQdiFrame k n).coord i W a
      (homQidMap (homQdiDual k n) le_top (homQdiSection k n)) = homQdiGen n a := rfl

theorem hom_qdi_section (k : Type u) [Field k] :
    homQiuApply (homQgcDiv k 2) (homQdiIso k 2) ⊤ (homQdiSection k 2) = homQihDiagonal k :=
  Subtype.ext (funext fun _ => rfl)

end Inverse

section Tensor
variable (k : Type u) [Field k] (m n : ℕ) {W : (homQpsX k).Opens}

def homQdiGpPower : HomQgpFrame (homQgpOpen k) (homQdiPower k n) :=
  ⟨(homQdiPowerFrame k n).coord,(homQdiPowerFrame k n).natural⟩

def homQdiGpDual : HomQgpFrame (homQgpOpen k) (homQdiDual k n) :=
  ⟨(homQdiFrame k n).coord,(homQdiFrame k n).natural⟩

def homQdiTimes (s : HomQdiSec (homQdiDelta k) m W) (t : HomQdiSec (homQdiDelta k) n W) :
    HomQdiSec (homQdiDelta k) (m+n) W :=
  ⟨s.val * t.val,by
    intro x
    obtain ⟨V,h,hx,hv⟩ := s.property x
    obtain ⟨Z,g,hx',hz⟩ := t.property x
    refine ⟨V ⊓ Z,inf_le_left.trans h,⟨hx,hx'⟩,?_⟩
    rw [map_mul, pow_add]
    apply Ideal.mul_mem_mul
    · simpa only [hom_qgc_comp] using
        hom_qdi_restrict _ _ (inf_le_left (a := V) (b := Z)) hv
    · simpa only [hom_qgc_comp] using
        hom_qdi_restrict _ _ (inf_le_right (a := V) (b := Z)) hz⟩

def homQdiProduct :
    HomQatPair (homQdiPower k m) (homQdiPower k n) (homQdiPower k (m+n)) where
  app _ :=
    { toFun := fun s =>
        { toFun := homQdiTimes k m n s
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (mul_left_comm _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (add_mul _ _ _)
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (mul_assoc _ _ _) }
  res _ _ _ _ _ := Subtype.ext (map_mul _ _ _)

/-- Ideal multiplication represents tensor product for all powers. -/
theorem hom_qdi_tensor : HomQatTensor (homQdiProduct k m n) := by
  refine hom_qat_rank_one _ (hom_qgp_cover k) (homQdiGpPower k m)
    (homQdiGpPower k n) (homQdiGpPower k (m+n)) ?_
  intro i V a s t
  let b : V ≤ homQgcOpen k i := a
  change homQdiCoord (m+n) b (homQdiTimes k m n s t) = homQdiCoord m b s * homQdiCoord n b t
  apply hom_qdi_regular (m+n) b
  dsimp only
  rw [hom_qdi_coord]
  change (show HomQdiSec _ _ _ from s).val * (show HomQdiSec _ _ _ from t).val = _
  rw [homQdiGen, pow_add, mul_mul_mul_comm, hom_qdi_coord, hom_qdi_coord]

/-- The inverse pairing is literal evaluation of a functional. -/
def homQdiPair :
    HomQatPair (homQdiDual k n) (homQdiPower k n) (homQatUnit (homQpsX k)) where
  app V :=
    { toFun := fun L => (show HomQdiFunctional (homQdiDelta k) n V from L).val
        ⟨V,show V ≤ V from le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r L
        apply LinearMap.ext
        intro s
        let P : HomQdiFunctional (homQdiDelta k) n V := L
        change homQgcRes le_rfl r * P.val ⟨V,show V ≤ V from le_rfl⟩ s = r * _
        rw [hom_qgc_id]
        rfl }
  res V Z h L s := (show HomQdiFunctional (homQdiDelta k) n V from L).property V Z le_rfl h s

theorem hom_qdi_inverse : HomQatTensor (homQdiPair k n) := by
  refine hom_qat_rank_one _ (hom_qgp_cover k) (homQdiGpDual k n)
    (homQdiGpPower k n) (homQatTrivial (homQgpOpen k)) ?_
  intro i V a L s
  let b : V ≤ homQgcOpen k i := a
  have e := hom_qdi_eval n b L le_rfl s
  rw [hom_qgc_id, mul_comm] at e
  exact e

theorem hom_qdi_product_section (s : HomQdiSec (homQdiDelta k) m W)
    (t : HomQdiSec (homQdiDelta k) n W) :
    (homQdiSection k (m+n)).val ⟨W,show W ≤ ⊤ from le_top⟩ (homQdiTimes k m n s t) =
      (homQdiSection k m).val ⟨W,show W ≤ ⊤ from le_top⟩ s *
        (homQdiSection k n).val ⟨W,show W ≤ ⊤ from le_top⟩ t := rfl

end Tensor

section ScalarExtension
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000
open scoped TensorProduct
variable (k K : Type u) [Field k] [Field K] [Algebra k K] (i j : I₄)

/-- Scalar extension of the product affine algebra in the two #69 coordinates. -/
def homQdiTensor : K ⊗[k] ↥(homQpgChart k i) ≃ₐ[K] ↥(homQpgChart K i) :=
  ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
    (hom_qsc_polynomial k i).choose.symm).trans
      (MvPolynomial.algebraTensorAlgEquiv k K)).trans (hom_qsc_polynomial K i).choose

def homQdiBase : homQpgChart k i →+* homQpgChart K i :=
  (homQdiTensor k K i).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight : ↥(homQpgChart k i) →ₐ[k] K ⊗[k] ↥(homQpgChart k i)).toRingHom

theorem hom_qdi_variables :
    homQdiBase k K i (homQscU k i) = homQscU K i ∧
    homQdiBase k K i (homQscV k i) = homQscV K i := by
  have h (t : Fin 2) :
      homQdiBase k K i ((hom_qsc_polynomial k i).choose (MvPolynomial.X t)) =
        (hom_qsc_polynomial K i).choose (MvPolynomial.X t) := by
    change homQdiTensor k K i (1 ⊗ₜ[k] (hom_qsc_polynomial k i).choose (MvPolynomial.X t)) = _
    simp [homQdiTensor]
  exact ⟨(congrArg (homQdiBase k K i) (hom_qsc_polynomial k i).choose_spec.1.symm).trans
      ((h 0).trans (hom_qsc_polynomial K i).choose_spec.1),
    (congrArg (homQdiBase k K i) (hom_qsc_polynomial k i).choose_spec.2.symm).trans
      ((h 1).trans (hom_qsc_polynomial K i).choose_spec.2)⟩

theorem hom_qdi_base_eq :
    homQdiBase k K i (homQscEq k i) = homQscEq K i := by
  simp only [hom_qsc_equation, map_sub, map_mul, apply_ite (homQdiBase k K i),
    map_one, (hom_qdi_variables k K i).1, (hom_qdi_variables k K i).2]

theorem hom_qdi_base_den :
    homQdiBase k K i (homQscDen k i j) = homQscDen K i j := by
  simp only [homQscDen, map_mul, apply_ite (homQdiBase k K i),
    map_one, (hom_qdi_variables k K i).1, (hom_qdi_variables k K i).2]

theorem hom_qdi_base_kernel (n : ℕ) :
    Ideal.map (homQdiBase k K i) (RingHom.ker (homQpsDiag k i) ^ n) =
      RingHom.ker (homQpsDiag K i) ^ n := by
  rw [Ideal.map_pow, hom_qps_diag_kernel, hom_qps_diag_kernel, Ideal.map_span,
    Set.image_singleton, hom_qdi_base_eq]

/-- Coordination of the geometric chart ring with its polynomial model. -/
def homQdiChart : Γ(homQpsX k,homQgcOpen k i) ≃+* homQpgChart k i :=
  (homQgpA k i).trans (Scheme.ΓSpecIso (.of (homQpgChart k i))).commRingCatIsoToRingEquiv

theorem hom_qdi_chart_value (r : homQpgChart k i) :
    homQdiChart k i (homQgcValue (show homQgcOpen k i ≤ homQgcOpen k i from le_rfl) r) = r := by
  erw [homQdiChart, RingEquiv.trans_apply, hom_qdi_value]
  exact (Scheme.ΓSpecIso (.of (homQpgChart k i))).commRingCatIsoToRingEquiv.apply_symm_apply _

def homQdiScalar :
    Γ(homQpsX k,homQgcOpen k i) →+* Γ(homQpsX K,homQgcOpen K i) :=
  (homQdiChart K i).symm.toRingHom.comp ((homQdiBase k K i).comp (homQdiChart k i).toRingHom)

theorem hom_qdi_scalar (n : ℕ) :
    Ideal.map (homQdiScalar k K i) (homQdiIdeal (homQdiDelta k) n (homQgcOpen k i)) =
      homQdiIdeal (homQdiDelta K) n (homQgcOpen K i) := by
  have he : homQdiScalar k K i (homQdiF k i) = homQdiF K i := by
    apply (homQdiChart K i).injective
    change homQdiChart K i ((homQdiChart K i).symm (homQdiBase k K i
      (homQdiChart k i (homQdiF k i)))) = _
    rw [RingEquiv.apply_symm_apply, homQdiF, homQdiF, hom_qdi_chart_value, hom_qdi_chart_value,
      hom_qdi_base_eq]
  rw [hom_qdi_principal n (le_refl (homQgcOpen k i)), hom_qdi_principal n (le_refl (homQgcOpen K i)),
    Ideal.map_span, Set.image_singleton, homQdiGen, map_pow]
  exact congrArg (fun x => Ideal.span {x ^ n}) he

end ScalarExtension

section ChartAction
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000
open Matrix
open scoped RightActions
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {i : I₄}

def homQdiRow (c : Fin 2) (r : R) : Fin 2 → R := fun d => if d = c then 1 else r

def homQdiDet (p q : Fin 2 → R) := p 0 * q 1 - p 1 * q 0

theorem hom_qdi_det (p q : Fin 2 → R) (g : SpecialLinearGroup (Fin 2) R) :
    homQdiDet (p ᵥ* g.1) (q ᵥ* g.1) = homQdiDet p q := by
  have h := g.2
  rw [det_fin_two] at h
  simp only [homQdiDet, vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (p 0 * q 1 - p 1 * q 0) * h

theorem hom_qdi_det_eval (f : homQpgChart k i →+* R) :
    f (homQscEq k i) = homQdiDet (homQdiRow i.1 (f (homQscU k i)))
      (homQdiRow i.2 (f (homQscV k i))) := by
  rw [hom_qsc_equation, map_sub, map_mul, map_mul]
  obtain ⟨c,d⟩ := i
  fin_cases c <;> fin_cases d <;> simp [homQdiDet, homQdiRow]

theorem hom_qdi_normalize (p : Fin 2 → R) (c : Fin 2) (u : Rˣ) (h : p c = u.val) :
    homQdiRow c ((u⁻¹).val * p (1 - c)) = fun d => (u⁻¹).val * p d := by
  funext d
  by_cases he : d = c
  · rw [he, homQdiRow, if_pos rfl, h, Units.inv_mul]
  · have hd : 1 - c = d := by fin_cases c <;> fin_cases d <;> first | rfl | exact (he rfl).elim
    rw [homQdiRow, if_neg he, hd]

/-- Action on a chart test map over an arbitrary coefficient algebra.
The two chosen target coordinates must be units. The source coordinates
are already normalized. The conclusion is equality of extended ideals,
including on tests with nilpotents. -/
theorem hom_qdi_chart_action [Algebra k R] (f : homQpgChart k i →ₐ[k] R)
    (g : SpecialLinearGroup (Fin 2) R) (j : I₄) (u v : Rˣ)
    (hu : (homQdiRow i.1 (f (homQscU k i)) ᵥ* g.1) j.1 = u.val)
    (hv : (homQdiRow i.2 (f (homQscV k i)) ᵥ* g.1) j.2 = v.val) :
    ∃ t : homQpgChart k j →ₐ[k] R,
      homQdiRow j.1 (t (homQscU k j)) =
        (fun d => (u⁻¹).val * (homQdiRow i.1 (f (homQscU k i)) ᵥ* g.1) d) ∧
      homQdiRow j.2 (t (homQscV k j)) =
        (fun d => (v⁻¹).val * (homQdiRow i.2 (f (homQscV k i)) ᵥ* g.1) d) ∧
      t (homQscEq k j) = ((u⁻¹).val * (v⁻¹).val) * f (homQscEq k i) ∧
      ∀ n : ℕ, Ideal.map t.toRingHom (RingHom.ker (homQpsDiag k j) ^ n) =
        Ideal.map f.toRingHom (RingHom.ker (homQpsDiag k i) ^ n) := by
  let p := homQdiRow i.1 (f (homQscU k i))
  let q := homQdiRow i.2 (f (homQscV k i))
  let a := (u⁻¹).val * (p ᵥ* g.1) (1 - j.1)
  let b := (v⁻¹).val * (q ᵥ* g.1) (1 - j.2)
  obtain ⟨e,he,hf⟩ := hom_qsc_polynomial k j
  let t := (MvPolynomial.aeval (R := k) ![a,b]).comp e.symm.toAlgHom
  have ha : t (homQscU k j) = a := by
    rw [← he]
    simp [t]
  have hb : t (homQscV k j) = b := by
    rw [← hf]
    simp [t]
  have h₁ : homQdiRow j.1 (t (homQscU k j)) = fun d => (u⁻¹).val * (p ᵥ* g.1) d := by
    rw [ha]; exact hom_qdi_normalize _ _ _ hu
  have h₂ : homQdiRow j.2 (t (homQscV k j)) = fun d => (v⁻¹).val * (q ᵥ* g.1) d := by
    rw [hb]; exact hom_qdi_normalize _ _ _ hv
  have h : t (homQscEq k j) = ((u⁻¹).val * (v⁻¹).val) * f (homQscEq k i) := by
    change t.toRingHom (homQscEq k j) = _ * f.toRingHom (homQscEq k i)
    rw [hom_qdi_det_eval, hom_qdi_det_eval]
    change homQdiDet (homQdiRow j.1 (t (homQscU k j))) (homQdiRow j.2 (t (homQscV k j))) =
      _ * homQdiDet p q
    rw [h₁, h₂, ← hom_qdi_det p q g]
    unfold homQdiDet
    ring
  refine ⟨t,h₁,h₂,h,fun n => ?_⟩
  rw [Ideal.map_pow, Ideal.map_pow, hom_qps_diag_kernel, hom_qps_diag_kernel,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
  change Ideal.span {t (homQscEq k j)} ^ n = Ideal.span {f (homQscEq k i)} ^ n
  rw [h, Ideal.span_singleton_mul_left_unit ((u⁻¹).isUnit.mul (v⁻¹).isUnit)]

end ChartAction

section Fibers
open Matrix
open scoped RightActions TensorProduct
variable (k : Type u) [Field k] {K L : Type u} [Field K] [Field L]
    {x y : Spec (.of K) ⟶ homQpsX k} {i j : I₄} {p q : Fin 2 → K}

/-- The fiber used below represents semilinear evaluation of germs of
functionals on the actual ideal power. -/
theorem hom_qdi_universal (n : ℕ) (a : HomQihOn x (homQgcOpen k i))
    {N : Type*} [AddCommMonoid N] [Module K N] (f : HomQiuGerms (homQdiDual k n) x N) :
    ∃! g : HomQihFiber (homQgcDiv k n) x →ₗ[K] N,
      ∀ (W : (homQpsX k).Opens) (b : HomQihOn x W) (s : HomQdiFunctional (homQdiDelta k) n W),
      g (homQihSection (homQgcDiv k n) x a b
        (homQiuApply (homQgcDiv k n) (homQdiIso k n) W s)) = f.app W b s :=
  hom_qiu_universal _ (homQdiIso k n) x a f

def homQdiAt (n : ℕ) (a : HomQihOn x (homQgcOpen k i)) :
    HomQihFiber (homQgcDiv k n) x :=
  homQihSection (W := ⊤) (homQgcDiv k n) x a (fun _ _ => trivial)
    (homQiuApply (homQgcDiv k n) (homQdiIso k n) ⊤ (homQdiSection k n))

theorem hom_qdi_extend (n : ℕ) (r : K →+* L) (a : HomQihOn x (homQgcOpen k i)) (c : L) :
    letI := r.toAlgebra
    homQihBaseChange (homQgcDiv k n) x r a (c ⊗ₜ[K] homQdiAt k n a) =
      c • homQdiAt k n (hom_qih_extension_on x r a) := by
  letI := r.toAlgebra
  rw [hom_qih_baseChange, homQdiAt, hom_qih_extension_section]
  rfl

variable [Algebra k K]

theorem hom_qdi_at (n : ℕ) (hi : HomQpgOn i p q) (hx : x = homQsmPoint k hi) :
    homQihCoord (homQgcDiv k n) x (hom_qih_on k hi hx)
      (homQdiAt k n (hom_qih_on k hi hx)) = homQcmLocal i p q ^ n := by
  rw [homQdiAt, hom_qih_section_value]
  let a := hom_qih_inf x (show HomQihOn x ⊤ from fun _ _ => trivial) (hom_qih_on k hi hx)
  let b : ⊤ ⊓ homQgcOpen k i ≤ homQgcOpen k i := inf_le_right
  change homQihEval x a (homQgcValue b (homQscEq k i) ^ n) = _
  rw [map_pow, hom_qih_value k hi hx, hom_qsm_eq]

theorem hom_qdi_action (n : ℕ) (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) :
    homQihCoord (homQgcDiv k n) y (hom_qih_on k hj hy) (homQdiAt k n (hom_qih_on k hj hy)) =
      homQsmFactor i j g p q ^ n *
        homQihCoord (homQgcDiv k n) x (hom_qih_on k hi hx) (homQdiAt k n (hom_qih_on k hi hx)) := by
  rw [hom_qdi_at k n hj hy, hom_qdi_at k n hi hx, hom_qsm_diagonal_action g hi, mul_pow]

theorem hom_qdi_invariant (g : SpecialLinearGroup (Fin 2) K) (hi : HomQpgOn i p q)
    (hj : HomQpgOn j (p ᵥ* g.1) (q ᵥ* g.1)) (hx : x = homQsmPoint k hi)
    (hy : y = homQsmPoint k hj) :
    homQihCartierAct k g hi hj hx hy (homQdiAt k 2 (hom_qih_on k hi hx)) =
      homQdiAt k 2 (hom_qih_on k hj hy) := by
  apply (homQihCoord (homQgcDiv k 2) y (hom_qih_on k hj hy)).injective
  rw [hom_qih_cartier_act, hom_qdi_action k 2 g hi hj hx hy]

end Fibers

end
end Manin
