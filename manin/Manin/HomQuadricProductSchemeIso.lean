import Manin.HomQuadricProjCharts
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Identify the scheme glued from the four Laurent subalgebras with the fiber
product of the projective lines. The range computation identifies where to glue
the inverse. The diagonal is compared by a pullback square of schemes. -/

namespace Manin
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
local notation "I₄" => Fin 2 × Fin 2
variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Product opens and projections -/

abbrev homQpsX := pullback (homQpcStruct k) (homQpcStruct k)

abbrev homQpsA (i : I₄) := Spec (.of (homQpgChart k i))

abbrev homQpsU (i : I₄) : homQpsA k i ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscU k i)).toRingHom)

abbrev homQpsV (i : I₄) : homQpsA k i ⟶ Spec (.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscV k i)).toRingHom)

/-- The pullback with the actual composites from the two open immersions. -/
theorem hom_qps_product (i : I₄) :
    IsPullback (homQpsU k i) (homQpsV k i)
      (homQpcChart k i.1 ≫ homQpcStruct k) (homQpcChart k i.2 ≫ homQpcStruct k) := by
  rw [hom_qpc_chart_base, hom_qpc_chart_base]
  exact hom_qsc_affine_product k i

def homQpsChartIso (i : I₄) : homQpsA k i ≅
    pullback (homQpcChart k i.1 ≫ homQpcStruct k) (homQpcChart k i.2 ≫ homQpcStruct k) :=
  (hom_qps_product k i).isoPullback

def homQpsChart (i : I₄) : homQpsA k i ⟶ homQpsX k :=
  (homQpsChartIso k i).hom ≫ pullback.map _ _ _ _ (homQpcChart k i.1)
    (homQpcChart k i.2) (𝟙 _) (Category.comp_id _) (Category.comp_id _)

theorem hom_qps_fst (i : I₄) :
    homQpsChart k i ≫ pullback.fst _ _ = homQpsU k i ≫ homQpcChart k i.1 := by
  simp [homQpsChart, homQpsChartIso]

theorem hom_qps_snd (i : I₄) :
    homQpsChart k i ≫ pullback.snd _ _ = homQpsV k i ≫ homQpcChart k i.2 := by
  simp [homQpsChart, homQpsChartIso]

theorem hom_qps_open_map {X Y Z A B : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (i : A ⟶ X) (j : B ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j] :
    IsOpenImmersion (pullback.map (i ≫ f) (j ≫ g) f g i j (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)) := by
  rw [pullback_map_eq_pullbackFstFstIso_inv]
  infer_instance

instance homQpsChartOpen (i : I₄) : IsOpenImmersion (homQpsChart k i) := by
  haveI := hom_qps_open_map (homQpcStruct k) (homQpcStruct k)
    (homQpcChart k i.1) (homQpcChart k i.2)
  unfold homQpsChart
  infer_instance

theorem hom_qps_iso_range {A B C : Scheme.{u}} (e : A ≅ B) (p : B ⟶ C) :
    Set.range (e.hom ≫ p).base = Set.range p.base := by
  rw [Scheme.comp_base, TopCat.coe_comp]
  refine Function.Surjective.range_comp ?_ _
  intro b
  exact ⟨e.inv.base b, by rw [← Scheme.comp_base_apply, Iso.inv_hom_id]; rfl⟩

theorem hom_qps_range (i : I₄) :
    Set.range (homQpsChart k i).base =
      (pullback.fst (homQpcStruct k) (homQpcStruct k)).base ⁻¹'
        Set.range (homQpcChart k i.1).base ∩
      (pullback.snd (homQpcStruct k) (homQpcStruct k)).base ⁻¹'
        Set.range (homQpcChart k i.2).base := by
  rw [homQpsChart, hom_qps_iso_range, Scheme.Pullback.range_map]

theorem hom_qps_cover_one (x : homQpcZ k) :
    ∃ c, x ∈ Set.range (homQpcChart k c).base := by
  have h : x ∈ (⨆ c : Fin 2, (homQpcChart k c).opensRange) := by
    rw [hom_qpc_chart_cover]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

theorem hom_qps_cover (x : homQpsX k) : ∃ i, x ∈ Set.range (homQpsChart k i).base := by
  obtain ⟨a, ha⟩ := hom_qps_cover_one k ((pullback.fst (homQpcStruct k) (homQpcStruct k)).base x)
  obtain ⟨b, hb⟩ := hom_qps_cover_one k ((pullback.snd (homQpcStruct k) (homQpcStruct k)).base x)
  refine ⟨(a,b), ?_⟩
  rw [hom_qps_range]
  exact ⟨ha,hb⟩

/-! ### Intersections cut out by the coordinate denominators -/

theorem hom_qps_one_range {i j : Fin 2} (h : i ≠ j) :
    (homQpcChart k i).base ⁻¹' Set.range (homQpcChart k j).base =
      (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)).1 := by
  rw [← Scheme.Pullback.range_fst]
  have e := hom_qpc_poly_pullback k i j
  rw [← hom_qps_iso_range e.isoPullback, IsPullback.isoPullback_hom_fst]
  letI := (homQpcLeft k i j).toAlgebra
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) (HomQpcW k i j) :=
    hom_qpc_poly_left k h
  exact PrimeSpectrum.localization_away_comap_range (HomQpcW k i j) Polynomial.X

theorem hom_qps_coordinate {A : Type u} [CommRing A] [Algebra k A]
    (t : A) (i j : Fin 2) (x : PrimeSpectrum A)
    (h : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) t).toRingHom) ≫
      homQpcChart k i).base x ∈ Set.range (homQpcChart k j).base) :
    x ∈ PrimeSpectrum.basicOpen (if i = j then 1 else t) := by
  split
  next => simp
  next h' =>
    have hx : PrimeSpectrum.comap (Polynomial.aeval (R := k) t).toRingHom x ∈
        (homQpcChart k i).base ⁻¹' Set.range (homQpcChart k j).base := h
    rw [hom_qps_one_range k h'] at hx
    change PrimeSpectrum.comap (Polynomial.aeval (R := k) t).toRingHom x ∈
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) at hx
    rw [PrimeSpectrum.mem_basicOpen,
      PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hx
    rw [PrimeSpectrum.mem_basicOpen]
    change Polynomial.aeval (R := k) t Polynomial.X ∉ x.asIdeal at hx
    rwa [Polynomial.aeval_X] at hx

theorem hom_qps_pair_range (i j : I₄) :
    Set.range (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).base =
      (PrimeSpectrum.basicOpen (homQscDen k i j)).1 := by
  letI := (Subalgebra.inclusion
    (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).toRingHom.toAlgebra
  haveI : IsLocalization.Away (homQscDen k i j) (homQpgOverlap k i j) :=
    hom_qsc_localization (homQpgChart k i) i j le_rfl
  exact PrimeSpectrum.localization_away_comap_range (homQpgOverlap k i j) (homQscDen k i j)

/-- No extra points of a product chart lie over another chart. -/
theorem hom_qps_intersection (i j : I₄) (x : homQpsA k i)
    (hx : (homQpsChart k i).base x ∈ Set.range (homQpsChart k j).base) :
    x ∈ Set.range (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left)).base := by
  rw [hom_qps_range, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage,
    ← Scheme.comp_base_apply, ← Scheme.comp_base_apply, hom_qps_fst, hom_qps_snd] at hx
  rw [hom_qps_pair_range, homQscDen, PrimeSpectrum.basicOpen_mul]
  exact ⟨hom_qps_coordinate k (homQscU k i) i.1 j.1 x hx.1,
    hom_qps_coordinate k (homQscV k i) i.2 j.2 x hx.2⟩

/-! ### The universal property of the homogeneous overlap -/

/-- A map from the polynomial chart extends over the left restriction
when the chosen denominator has invertible image. -/
theorem hom_qps_extend {A W B : Type u} [CommRing A] [CommRing W] [CommRing B]
    (e : Polynomial k →+* A) (d : A →+* Polynomial k) (he : d.comp e = RingHom.id _)
    (L : A →+* W) (D : A) (hL : letI := L.toAlgebra; IsLocalization.Away D W)
    (f : Polynomial k →+* B) (hu : IsUnit (f (d D))) :
    ∃ l : W →+* B, l.comp (L.comp e) = f := by
  letI := L.toAlgebra
  haveI : IsLocalization.Away D W := hL
  let l := IsLocalization.Away.lift D (S := W) (g := f.comp d) hu
  have hl : l.comp L = f.comp d :=
    RingHom.ext fun a => IsLocalization.Away.lift_eq (S := W) (g := f.comp d) D hu a
  exact ⟨l, by rw [← RingHom.comp_assoc, hl, RingHom.comp_assoc, he, RingHom.comp_id]⟩

/-- A pair of affine coordinates agreeing on constants and related by
identity or inversion factors through the actual homogeneous overlap. -/
theorem hom_qps_lift (i j : Fin 2) {B : Type u} [CommRing B] (f g : Polynomial k →+* B)
    (hc : ∀ a : k, f (Polynomial.C a) = g (Polynomial.C a))
    (ht : if i = j then f Polynomial.X = g Polynomial.X else f Polynomial.X * g Polynomial.X = 1) :
    ∃ l : HomQpcW k i j →+* B, l.comp (homQpcLeft k i j) = f ∧
      l.comp (homQpcRight k i j) = g := by
  have hu : IsUnit (f (homQpcDehom k i (homQpcDen k i j))) := by
    by_cases h : i = j
    · rw [homQpcDen, if_pos h, map_one, map_one]
      exact isUnit_one
    · rw [if_neg h] at ht
      rw [homQpcDen, if_neg h, hom_qpc_dehom_t]
      exact isUnit_iff_exists_inv.mpr ⟨_, ht⟩
  obtain ⟨l, hf⟩ := hom_qps_extend k _ _ (hom_qpc_left k i) (homQpcL k i j) _
    (hom_qpc_localization_left k i j) f hu
  change l.comp (homQpcLeft k i j) = f at hf
  refine ⟨l, hf, Polynomial.ringHom_ext (fun a => ?_) ?_⟩
  · rw [RingHom.comp_apply, ← hom_qpc_poly_coeff]
    exact (RingHom.congr_fun hf _).trans (hc a)
  · by_cases h : i = j
    · rw [if_pos h] at ht
      subst j
      exact (RingHom.congr_fun hf _).trans ht
    · rw [if_neg h] at ht
      have he := congrArg l (hom_qpc_poly_inverse k h)
      rw [map_mul, map_one, ← RingHom.comp_apply, hf] at he
      exact (isUnit_iff_exists_inv.mpr ⟨_, ht⟩).mul_right_inj.mp (he.trans ht.symm)

/-! ### Agreement of both coordinate maps -/

/-- Agreement of two maps into the projective line on an affine overlap,
tested on the images of the two chosen coordinates. -/
theorem hom_qps_compat (i j : Fin 2) {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C] (F : A →ₐ[k] C) (G : B →ₐ[k] C) (x : A) (y : B)
    (ht : if i = j then F x = G y else F x * G y = 1) :
    Spec.map (CommRingCat.ofHom F.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) x).toRingHom) ≫ homQpcChart k i =
    Spec.map (CommRingCat.ofHom G.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) y).toRingHom) ≫ homQpcChart k j := by
  let f := F.toRingHom.comp (Polynomial.aeval (R := k) x).toRingHom
  let g := G.toRingHom.comp (Polynomial.aeval (R := k) y).toRingHom
  have hc (a : k) : f (Polynomial.C a) = g (Polynomial.C a) := by
    change F (Polynomial.aeval x (Polynomial.C a)) = G (Polynomial.aeval y (Polynomial.C a))
    rw [Polynomial.aeval_C, Polynomial.aeval_C, F.commutes, G.commutes]
  have hx : f Polynomial.X = F x := congrArg F (Polynomial.aeval_X (R := k) x)
  have hy : g Polynomial.X = G y := congrArg G (Polynomial.aeval_X (R := k) y)
  obtain ⟨l, hl, hr⟩ := hom_qps_lift k i j f g hc (by rw [hx, hy]; exact ht)
  unfold f at hl
  unfold g at hr
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← hl, ← hr,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, (hom_qpc_poly_pullback k i j).w]

theorem hom_qps_compat_u (i j : I₄) :
    homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscU k i)).toRingHom) ≫
        homQpcChart k i.1 =
    homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscU k j)).toRingHom) ≫
        homQpcChart k j.1 :=
  hom_qps_compat k i.1 j.1
    (Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
    (Subalgebra.inclusion (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right))
    (homQscU k i) (homQscU k j) (hom_qsc_transition k i j).1

theorem hom_qps_compat_v (i j : I₄) :
    homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscV k i)).toRingHom) ≫
        homQpcChart k i.2 =
    homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (homQscV k j)).toRingHom) ≫
        homQpcChart k j.2 :=
  hom_qps_compat k i.2 j.2
    (Subalgebra.inclusion (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
    (Subalgebra.inclusion (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right))
    (homQscV k i) (homQscV k j) (hom_qsc_transition k i j).2

/-! ### Gluing the inverse on an open cover -/

/-- Compatible open charts identify the glued scheme with their target
when they cover it and the prescribed overlaps contain every intersection. -/
theorem hom_qps_glue (D : Scheme.GlueData.{u}) {X : Scheme.{u}}
    (p : ∀ i, D.U i ⟶ X) [∀ i, IsOpenImmersion (p i)]
    (hc : ∀ i j, D.t i j ≫ D.f j i ≫ p j = D.f i j ≫ p i)
    (hs : ∀ x : X, ∃ i, x ∈ Set.range (p i).base)
    (hr : ∀ i j (x : D.U i), (p i).base x ∈ Set.range (p j).base →
      x ∈ Set.range (D.f i j).base) :
    ∃ e : D.glued ≅ X, ∀ i, D.ι i ≫ e.hom = p i := by
  let C : X.OpenCover := {
    J := D.J
    obj := D.U
    map := p
    f x := (hs x).choose
    covers x := (hs x).choose_spec }
  let g : D.glued ⟶ X := by
    fapply Multicoequalizer.desc
    · exact p
    rintro ⟨i, j⟩
    change D.f i j ≫ p i = (D.t i j ≫ D.f j i) ≫ p j
    rw [Category.assoc, hc]
  have hg (i) : D.ι i ≫ g = p i := Multicoequalizer.π_desc _ _ _ _ _
  have compat (i j) :
      pullback.fst (p i) (p j) ≫ D.ι i = pullback.snd _ _ ≫ D.ι j := by
    have h : Set.range (pullback.fst (p i) (p j)).base ⊆ Set.range (D.f i j).base := by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      exact hr i j
    let l := IsOpenImmersion.lift (D.f i j) _ h
    have hl : l ≫ D.f i j = pullback.fst (p i) (p j) := IsOpenImmersion.lift_fac _ _ _
    have hl' : l ≫ D.t i j ≫ D.f j i = pullback.snd (p i) (p j) := by
      rw [← cancel_mono (p j), Category.assoc, Category.assoc, hc, ← Category.assoc,
        hl, pullback.condition]
    rw [← hl, ← hl', Category.assoc, Category.assoc, Category.assoc, D.glue_condition]
  let r : X ⟶ D.glued := C.glueMorphisms D.ι compat
  have hp (i) : p i ≫ r = D.ι i := C.ι_glueMorphisms D.ι compat i
  refine ⟨⟨g, r, ?_, ?_⟩, hg⟩
  · apply D.openCover.hom_ext
    intro i
    change D.ι i ≫ g ≫ r = D.ι i ≫ 𝟙 _
    rw [← Category.assoc, hg, hp, Category.comp_id]
  · apply C.hom_ext
    intro i
    change p i ≫ r ≫ g = p i ≫ 𝟙 _
    rw [← Category.assoc, hp, hg, Category.comp_id]

/-! ### The structure maps over the field -/

/-- The structure map on the glued scheme comes directly from the affine k-algebras. -/
def homQpsLocalBase (A : Subalgebra k (HomQpgLaurent k)) :
    Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))

theorem hom_qps_res_base {A B : Subalgebra k (HomQpgLaurent k)} (h : A ≤ B) :
    homQscRes h ≫ homQpsLocalBase k A = homQpsLocalBase k B := by
  rw [homQscRes, homQpsLocalBase, homQpsLocalBase, ← Spec.map_comp]
  congr 1

def homQpsBase : (homQscGlue k).glued ⟶ Spec (.of k) := by
  fapply Multicoequalizer.desc
  · exact fun i => homQpsLocalBase k (homQpgChart k i.down)
  rintro ⟨i, j⟩
  change homQscRes le_sup_left ≫ homQpsLocalBase k (homQpgChart k i.down) =
    (homQscRes (show homQpgOverlap k j.down i.down ≤ homQpgOverlap k i.down j.down
      from le_of_eq (sup_comm _ _)) ≫ homQscRes le_sup_left) ≫
        homQpsLocalBase k (homQpgChart k j.down)
  rw [Category.assoc, hom_qps_res_base, hom_qps_res_base, hom_qps_res_base]
  rfl

theorem hom_qps_base_local (i : (homQscGlue k).J) :
    (homQscGlue k).ι i ≫ homQpsBase k = homQpsLocalBase k (homQpgChart k i.down) :=
  Multicoequalizer.π_desc _ _ _ _ _

def homQpsStructure : homQpsX k ⟶ Spec (.of k) :=
  pullback.fst (homQpcStruct k) (homQpcStruct k) ≫ homQpcStruct k

theorem hom_qps_chart_base (i : I₄) :
    homQpsChart k i ≫ homQpsStructure k = homQpsLocalBase k (homQpgChart k i) := by
  rw [homQpsStructure, ← Category.assoc, hom_qps_fst, Category.assoc, hom_qpc_chart_base,
    homQpsU, ← Spec.map_comp, homQpsLocalBase]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (Polynomial.aeval (R := k) (homQscU k i)).commutes

/-! ### The comparison on the glued scheme -/

theorem hom_qps_pair (i j : I₄) :
    homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫ homQpsChart k i =
    homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right) ≫ homQpsChart k j := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hom_qps_fst, hom_qps_fst]
    exact hom_qps_compat_u k i j
  · rw [Category.assoc, Category.assoc, hom_qps_snd, hom_qps_snd]
    exact hom_qps_compat_v k i j

/-- Passing to any larger subalgebra preserves both descriptions of the point of the product. -/
theorem hom_qps_common {A : Subalgebra k (HomQpgLaurent k)} {i j : I₄}
    (a : homQpgChart k i ≤ A) (b : homQpgChart k j ≤ A) :
    homQscRes a ≫ homQpsChart k i = homQscRes b ≫ homQpsChart k j := by
  have h := congrArg (homQscRes (sup_le a b) ≫ ·) (hom_qps_pair k i j)
  dsimp only at h
  rw [← Category.assoc, ← Category.assoc, hom_qsc_comp, hom_qsc_comp] at h
  exact h

theorem hom_qps_triple (i j l : I₄) :
    let a : homQpgChart k i ≤ homQscTriple k i j l := le_sup_left.trans le_sup_left
    let b : homQpgChart k j ≤ homQscTriple k i j l := le_sup_right.trans le_sup_left
    let c : homQpgChart k l ≤ homQscTriple k i j l := le_sup_right
    (homQscRes a ≫ homQpsChart k i = homQscRes b ≫ homQpsChart k j) ∧
    (homQscRes b ≫ homQpsChart k j = homQscRes c ≫ homQpsChart k l) :=
  ⟨hom_qps_common k _ _, hom_qps_common k _ _⟩

theorem hom_qps_glue_compat (i j : (homQscGlue k).J) :
    (homQscGlue k).t i j ≫ (homQscGlue k).f j i ≫ homQpsChart k j.down =
      (homQscGlue k).f i j ≫ homQpsChart k i.down := by
  change homQscRes (show homQpgOverlap k j.down i.down ≤ homQpgOverlap k i.down j.down
    from le_of_eq (sup_comm _ _)) ≫ homQscRes le_sup_left ≫ homQpsChart k j.down =
    homQscRes le_sup_left ≫ homQpsChart k i.down
  rw [← Category.assoc, hom_qsc_comp]
  exact (hom_qps_pair k i.down j.down).symm

/-- The global comparison is obtained by gluing both ways. -/
theorem hom_qps_exists :
    ∃ e : (homQscGlue k).glued ≅ homQpsX k,
      ∀ i : (homQscGlue k).J, (homQscGlue k).ι i ≫ e.hom = homQpsChart k i.down := by
  let p : ∀ i : (homQscGlue k).J, (homQscGlue k).U i ⟶ homQpsX k :=
    fun i => homQpsChart k i.down
  haveI : ∀ i, IsOpenImmersion (p i) := fun i => homQpsChartOpen k i.down
  refine hom_qps_glue (homQscGlue k) p (hom_qps_glue_compat k) ?_ ?_
  · intro x
    obtain ⟨i,h⟩ := hom_qps_cover k x
    exact ⟨ULift.up i, h⟩
  · exact fun i j => hom_qps_intersection k i.down j.down

def homQpsIso : (homQscGlue k).glued ≅ homQpsX k := (hom_qps_exists k).choose

abbrev homQpsIn (i : I₄) : homQpsA k i ⟶ (homQscGlue k).glued :=
  (homQscGlue k).ι (ULift.up i)

theorem hom_qps_iso_chart (i : I₄) :
    homQpsIn k i ≫ (homQpsIso k).hom = homQpsChart k i :=
  (hom_qps_exists k).choose_spec (ULift.up i)

/-! ### The determinant on each diagonal chart -/

/-- The two chart coordinates determine a map on the whole chart. -/
theorem hom_qps_chart_lift (i : I₄) {B : Type u} [CommRing B]
    (f g : Polynomial k →+* B) (h : ∀ a : k, f (Polynomial.C a) = g (Polynomial.C a)) :
    ∃! l : homQpgChart k i →+* B,
      l.comp (Polynomial.aeval (R := k) (homQscU k i)).toRingHom = f ∧
      l.comp (Polynomial.aeval (R := k) (homQscV k i)).toRingHom = g := by
  obtain ⟨e, hu, hv⟩ := hom_qsc_polynomial k i
  rw [← hu, ← hv]
  exact hom_qsc_product_lift k e f g (RingHom.ext h)

/-- Restrict both affine coordinates to the common open of the projective line. -/
def homQpsDiag (i : I₄) : homQpgChart k i →+* HomQpcW k i.1 i.2 :=
  (hom_qps_chart_lift k i (homQpcLeft k i.1 i.2) (homQpcRight k i.1 i.2)
    (hom_qpc_poly_coeff k i.1 i.2)).exists.choose

theorem hom_qps_diag_u (i : I₄) :
    (homQpsDiag k i).comp (Polynomial.aeval (R := k) (homQscU k i)).toRingHom =
      homQpcLeft k i.1 i.2 :=
  (hom_qps_chart_lift k i (homQpcLeft k i.1 i.2) (homQpcRight k i.1 i.2)
    (hom_qpc_poly_coeff k i.1 i.2)).exists.choose_spec.1

theorem hom_qps_diag_v (i : I₄) :
    (homQpsDiag k i).comp (Polynomial.aeval (R := k) (homQscV k i)).toRingHom =
      homQpcRight k i.1 i.2 :=
  (hom_qps_chart_lift k i (homQpcLeft k i.1 i.2) (homQpcRight k i.1 i.2)
    (hom_qpc_poly_coeff k i.1 i.2)).exists.choose_spec.2

/-- Vanishing of the local determinant means equal or reciprocal coordinates. -/
theorem hom_qps_equation_iff (i : I₄) {B : Type u} [CommRing B]
    (f : homQpgChart k i →+* B) :
    f (homQscEq k i) = 0 ↔
      if i.1 = i.2 then f (homQscU k i) = f (homQscV k i)
      else f (homQscU k i) * f (homQscV k i) = 1 := by
  rw [hom_qsc_equation, map_sub, map_mul, map_mul, sub_eq_zero]
  simp only [apply_ite f, map_one]
  generalize f (homQscU k i) = u
  generalize f (homQscV k i) = v
  obtain ⟨c, d⟩ := i
  fin_cases c <;> fin_cases d <;> simp [eq_comm]

theorem hom_qps_diag_eq_zero (i : I₄) :
    homQpsDiag k i (homQscEq k i) = 0 := by
  have hu : homQpsDiag k i (homQscU k i) = homQpcLeft k i.1 i.2 Polynomial.X :=
    (congrArg (homQpsDiag k i) (Polynomial.aeval_X (R := k) _)).symm.trans
      (RingHom.congr_fun (hom_qps_diag_u k i) _)
  have hv : homQpsDiag k i (homQscV k i) = homQpcRight k i.1 i.2 Polynomial.X :=
    (congrArg (homQpsDiag k i) (Polynomial.aeval_X (R := k) _)).symm.trans
      (RingHom.congr_fun (hom_qps_diag_v k i) _)
  rw [hom_qps_equation_iff, hu, hv]
  split
  next h =>
    obtain ⟨c, d⟩ := i
    change c = d at h
    subst d
    rfl
  next h => exact hom_qpc_poly_inverse k h

/-- A map killing the determinant factors through the diagonal restriction. -/
theorem hom_qps_diag_factor (i : I₄) {B : Type u} [CommRing B]
    (f : homQpgChart k i →+* B) (hf : f (homQscEq k i) = 0) :
    ∃ l : HomQpcW k i.1 i.2 →+* B, l.comp (homQpsDiag k i) = f := by
  let u := f.comp (Polynomial.aeval (R := k) (homQscU k i)).toRingHom
  let v := f.comp (Polynomial.aeval (R := k) (homQscV k i)).toRingHom
  have hc (a : k) : u (Polynomial.C a) = v (Polynomial.C a) :=
    congrArg f ((Polynomial.aeval_C _ a).trans (Polynomial.aeval_C _ a).symm)
  have ht : if i.1 = i.2 then u Polynomial.X = v Polynomial.X
      else u Polynomial.X * v Polynomial.X = 1 := by
    have hu : u Polynomial.X = f (homQscU k i) := congrArg f (Polynomial.aeval_X (R := k) _)
    have hv : v Polynomial.X = f (homQscV k i) := congrArg f (Polynomial.aeval_X (R := k) _)
    rw [hu, hv]
    exact (hom_qps_equation_iff k i f).mp hf
  obtain ⟨l, hl, hr⟩ := hom_qps_lift k i.1 i.2 u v hc ht
  refine ⟨l, (hom_qps_chart_lift k i u v hc).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
  · rw [RingHom.comp_assoc, hom_qps_diag_u, hl]
  · rw [RingHom.comp_assoc, hom_qps_diag_v, hr]

/-- The scheme-theoretic diagonal has precisely the local determinant ideal. -/
theorem hom_qps_diag_kernel (i : I₄) :
    RingHom.ker (homQpsDiag k i) = Ideal.span {homQscEq k i} := by
  apply le_antisymm
  · let r := ((homQpgRestrict k).comp (homQpgChart k i).val).toRingHom
    have hk : RingHom.ker r = Ideal.span {homQscEq k i} := hom_qsc_kernel k i
    have hr : r (homQscEq k i) = 0 := by
      rw [← RingHom.mem_ker, hk]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨l, hl⟩ := hom_qps_diag_factor k i r hr
    rw [← hk, ← hl]
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · exact (Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr (hom_qps_diag_eq_zero k i))

/-! ### The closed immersion on each chart -/

/-- A map onto the base ring and the inverse of the denominator generates
the whole localization. -/
theorem hom_qps_local_surjective {A B W : Type u} [CommRing A] [CommRing B] [CommRing W]
    (L : A →+* W) (D : A) (hL : letI := L.toAlgebra; IsLocalization.Away D W)
    (f : B →+* W) (g : A →+* B) (hg : f.comp g = L)
    (hi : ∃ b : B, L D * f b = 1) : Function.Surjective f := by
  letI := L.toAlgebra
  haveI : IsLocalization.Away D W := hL
  obtain ⟨b, hb⟩ := hi
  intro z
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj D z
  change z * L D ^ n = L a at ha
  refine ⟨g a * b ^ n, ?_⟩
  rw [map_mul, map_pow, ← RingHom.comp_apply, hg, ← ha, mul_assoc, ← mul_pow, hb, one_pow,
    mul_one]

/-- On mixed charts the other coordinate supplies the inverse denominator. -/
theorem hom_qps_diag_surjective (i : I₄) : Function.Surjective (homQpsDiag k i) := by
  refine hom_qps_local_surjective (homQpcL k i.1 i.2) (homQpcDen k i.1 i.2)
    (hom_qpc_localization_left k i.1 i.2) _ (homQpcU k i) ?_ ?_
  · rw [homQpcU, ← RingHom.comp_assoc, hom_qps_diag_u, homQpcLeft, RingHom.comp_assoc,
      hom_qpc_right, RingHom.comp_id]
  · by_cases h : i.1 = i.2
    · exact ⟨1, by rw [homQpcDen, if_pos h, map_one, map_one, one_mul]⟩
    · refine ⟨homQpcV k i (homQpcT k i.2), ?_⟩
      rw [homQpcDen, if_neg h, ← RingHom.comp_apply, homQpcV, ← RingHom.comp_assoc,
        hom_qps_diag_v, homQpcRight, RingHom.comp_assoc, hom_qpc_right, RingHom.comp_id]
      exact hom_qpc_inverse k h

theorem hom_qps_diag_closed (i : I₄) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (homQpsDiag k i))) :=
  IsClosedImmersion.spec_of_surjective _ (hom_qps_diag_surjective k i)

/-- The determinant quotient is canonically the ring of the projective overlap. -/
def homQpsDiagQuotient (i : I₄) :
    (↥(homQpgChart k i) ⧸ Ideal.span {homQscEq k i}) ≃+* HomQpcW k i.1 i.2 :=
  (Ideal.quotEquivOfEq (hom_qps_diag_kernel k i).symm).trans
    (RingHom.quotientKerEquivOfSurjective (hom_qps_diag_surjective k i))

@[simp]
theorem hom_qps_diag_quotient_mk (i : I₄) (x : homQpgChart k i) :
    homQpsDiagQuotient k i (Ideal.Quotient.mk _ x) = homQpsDiag k i x := rfl

/-! ### Pullback of the relative diagonal -/

/-- A coordinate description of the pullback of a relative diagonal.
The two squares at the top are given by their universal properties. -/
theorem hom_qps_diagonal_square {U V Z S W A : Scheme.{u}}
    {i : U ⟶ Z} {j : V ⟶ Z} {s : Z ⟶ S}
    {l : W ⟶ U} {r : W ⟶ V} {a : A ⟶ U} {b : A ⟶ V}
    (p : IsPullback l r i j) (q : IsPullback a b (i ≫ s) (j ≫ s))
    (d : W ⟶ A) (hu : d ≫ a = l) (hv : d ≫ b = r) :
    IsPullback (l ≫ i) d (pullback.diagonal s)
      (q.isoPullback.hom ≫ pullback.map _ _ _ _ i j (𝟙 _) (Category.comp_id _)
        (Category.comp_id _)) := by
  refine (pullback_map_diagonal_isPullback i j s).of_iso p.isoPullback.symm
    (Iso.refl _) q.isoPullback.symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq]
    apply pullback.hom_ext <;> simp [hu,hv]
  · simp
  · simp

/-- Pullback of the scheme diagonal on each of the four standard product opens. -/
theorem hom_qps_diagonal (i : I₄) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcLeft k i.1 i.2)) ≫ homQpcChart k i.1)
      (Spec.map (CommRingCat.ofHom (homQpsDiag k i)))
      (pullback.diagonal (homQpcStruct k)) (homQpsChart k i) := by
  refine hom_qps_diagonal_square (hom_qpc_poly_pullback k i.1 i.2)
    (hom_qps_product k i) _ ?_ ?_
  · rw [homQpsU, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qps_diag_u]
  · rw [homQpsV, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hom_qps_diag_v]

/-! ### Global comparison over the field, intersections and diagonal -/

theorem hom_qps_over :
    (homQpsIso k).hom ≫ homQpsStructure k = homQpsBase k := by
  apply (homQscGlue k).openCover.hom_ext
  intro i
  change (homQscGlue k).ι i ≫ _ = (homQscGlue k).ι i ≫ homQpsBase k
  rw [← Category.assoc, hom_qps_base_local]
  exact (congrArg (· ≫ homQpsStructure k) ((hom_qps_exists k).choose_spec i)).trans
    (hom_qps_chart_base k i.down)

/-- The affine intersection used for gluing is the scheme pullback in the actual product. -/
theorem hom_qps_pair_pullback (i j : I₄) :
    IsPullback
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
      (homQscRes (show homQpgChart k j ≤ homQpgOverlap k i j from le_sup_right))
      (homQpsChart k i) (homQpsChart k j) := by
  have h : IsPullback
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left))
      (homQscRes (show homQpgOverlap k j i ≤ homQpgOverlap k i j from le_of_eq (sup_comm _ _)) ≫
        homQscRes le_sup_left)
      (homQpsIn k i) (homQpsIn k j) :=
    IsPullback.of_isLimit ((homQscGlue k).vPullbackConeIsLimit (ULift.up i) (ULift.up j))
  rw [hom_qsc_comp] at h
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (homQpsIso k)
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (by rw [Iso.refl_hom, Category.id_comp, hom_qps_iso_chart])
    (by rw [Iso.refl_hom, Category.id_comp, hom_qps_iso_chart])

/-- Intersect a pair open with any third product chart. -/
theorem hom_qps_triple_pullback (i j l : I₄) :
    IsPullback
      (homQscRes (show homQpgOverlap k i j ≤ homQscTriple k i j l from le_sup_left))
      (homQscRes (show homQpgChart k l ≤ homQscTriple k i j l from le_sup_right))
      (homQscRes (show homQpgChart k i ≤ homQpgOverlap k i j from le_sup_left) ≫ homQpsChart k i)
      (homQpsChart k l) := by
  have h := (hom_qsc_pullback k i j l).paste_vert (hom_qps_pair_pullback k i l)
  rw [hom_qsc_comp] at h
  exact h

/-- The diagonal pullback and its kernel, stated using the comparison from the glued scheme. -/
theorem hom_qps_glued_diagonal (i : I₄) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcLeft k i.1 i.2)) ≫ homQpcChart k i.1)
      (Spec.map (CommRingCat.ofHom (homQpsDiag k i)))
      (pullback.diagonal (homQpcStruct k)) (homQpsIn k i ≫ (homQpsIso k).hom) ∧
    RingHom.ker (homQpsDiag k i) = Ideal.span {homQscEq k i} := by
  rw [hom_qps_iso_chart]
  exact ⟨hom_qps_diagonal k i, hom_qps_diag_kernel k i⟩

end
end Manin
