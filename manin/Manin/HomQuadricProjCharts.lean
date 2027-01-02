import Manin.HomQuadricSchemeCharts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The standard two-chart cover of Proj k[P₀,P₁]. Work directly in the degree-zero
localizations, then transport their pullback squares to polynomial coordinates.
The last comparison uses the two projections of the four affine charts. -/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [Field k]

/-! ### The standard grading and coordinates -/

abbrev HomQpcS := MvPolynomial (Fin 2) k
abbrev homQpcG := MvPolynomial.homogeneousSubmodule (Fin 2) k
abbrev homQpcP (c : Fin 2) : HomQpcS k := MvPolynomial.X c

theorem hom_qpc_deg (c : Fin 2) : homQpcP k c ∈ homQpcG k 1 :=
  MvPolynomial.isHomogeneous_X k c

abbrev HomQpcRing (c : Fin 2) := Away (homQpcG k) (homQpcP k c)

def homQpcT (c : Fin 2) : HomQpcRing k c :=
  Away.mk (homQpcG k) (hom_qpc_deg k c) 1 (homQpcP k (1-c))
    (by simpa using hom_qpc_deg k (1-c))

/-! ### The base field and cover -/

/-- The constants identify the ground field with the degree-zero subring. -/
def homQpcZero : k ≃+* ↥(homQpcG k 0) :=
  RingEquiv.ofBijective (algebraMap k ↥(homQpcG k 0)) (by
    constructor
    · intro a b h
      exact MvPolynomial.C_injective (Fin 2) k (congrArg Subtype.val h)
    · intro p
      refine ⟨p.val.coeff 0, Subtype.ext ?_⟩
      exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 2)).mpr p.property)).symm)

@[simp]
theorem hom_qpc_zero_val (a : k) : (homQpcZero k a).val = MvPolynomial.C a := rfl

/-- Every monomial in an element of the irrelevant ideal contains a coordinate. -/
theorem hom_qpc_irrelevant_le :
    (HomogeneousIdeal.irrelevant (homQpcG k)).toIdeal ≤ Ideal.span (Set.range (homQpcP k)) := by
  intro p hp
  change (MvPolynomial.decomposition.decompose' p 0 : HomQpcS k) = 0 at hp
  rw [MvPolynomial.decomposition.decompose'_apply, MvPolynomial.homogeneousComponent_zero,
    MvPolynomial.C_eq_zero] at hp
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact MvPolynomial.mem_support_iff.mp hm hp
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
  exact ⟨i, Set.mem_univ i, hi⟩

/-- The two standard coordinate opens cover the projective line. -/
theorem hom_qpc_cover :
    (⨆ c : Fin 2, Proj.basicOpen (homQpcG k) (homQpcP k c)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top (homQpcG k) (homQpcP k) (hom_qpc_irrelevant_le k)

/-! ### Evaluation on homogeneous fractions -/

open MvPolynomial in
/-- Rescaling the two variables of a homogeneous numerator. -/
theorem hom_qpc_scale {B : Type*} [CommRing B] (f : k →+* B) (g : Fin 2 → B)
    (r : B) (a : HomQpcS k) {n : ℕ} (ha : a ∈ homQpcG k n) :
    eval₂Hom f (fun i => r * g i) a = r ^ n * eval₂Hom f g a := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact ha (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change _ * (r ^ d.degree * _) = _
  rw [h, mul_left_comm]

/-- Full localization, used only for fraction calculations. -/
abbrev HomQpcFull (c : Fin 2) := Localization.Away (homQpcP k c)

abbrev homQpcInc (c : Fin 2) : HomQpcS k →+* HomQpcFull k c :=
  algebraMap _ _

abbrev homQpcVal (c : Fin 2) : HomQpcRing k c →+* HomQpcFull k c :=
  algebraMap _ _

/-- The coefficient map factors through the degree-zero part. -/
def homQpcCoeff (c : Fin 2) : k →+* HomQpcRing k c :=
  (fromZeroRingHom (homQpcG k) (.powers (homQpcP k c))).comp
    (algebraMap k ↥(homQpcG k 0))

theorem hom_qpc_coeff (c : Fin 2) (a : k) :
    homQpcVal k c (homQpcCoeff k c a) = homQpcInc k c (MvPolynomial.C a) := rfl

theorem hom_qpc_fraction (c : Fin 2) (n : ℕ) (a : HomQpcS k)
    (ha : a ∈ homQpcG k (n • (1 : ℕ))) :
    homQpcVal k c (Away.mk (homQpcG k) (hom_qpc_deg k c) n a ha) *
      homQpcInc k c (homQpcP k c) ^ n = homQpcInc k c a := by
  rw [← map_pow]
  change (Away.mk (homQpcG k) (hom_qpc_deg k c) n a ha).val * _ = _
  rw [Away.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

theorem hom_qpc_ratio (c : Fin 2) :
    homQpcVal k c (homQpcT k c) * homQpcInc k c (homQpcP k c) =
      homQpcInc k c (homQpcP k (1-c)) := by
  simpa only [pow_one] using hom_qpc_fraction k c 1 (homQpcP k (1-c))
    (by simpa using hom_qpc_deg k (1-c))

def homQpcSub (c : Fin 2) : HomQpcS k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = c then 1 else Polynomial.X)

theorem hom_qpc_sub_self (c : Fin 2) : homQpcSub k c (homQpcP k c) = 1 := by
  simp [homQpcSub, homQpcP]

/-- Set the chosen coordinate equal to 1 and the other equal to T. -/
def homQpcDehom (c : Fin 2) : HomQpcRing k c →+* Polynomial k :=
  (IsLocalization.Away.lift (homQpcP k c) (S := HomQpcFull k c) (g := homQpcSub k c)
    (by rw [hom_qpc_sub_self]; exact isUnit_one)).comp (homQpcVal k c)

theorem hom_qpc_dehom_mul (c : Fin 2) (z : HomQpcRing k c) (n : ℕ) (a : HomQpcS k)
    (h : homQpcVal k c z * homQpcInc k c (homQpcP k c) ^ n = homQpcInc k c a) :
    homQpcDehom k c z = homQpcSub k c a := by
  let e := IsLocalization.Away.lift (homQpcP k c) (S := HomQpcFull k c) (g := homQpcSub k c)
    (by rw [hom_qpc_sub_self]; exact isUnit_one)
  have he (b : HomQpcS k) : e (homQpcInc k c b) = homQpcSub k c b :=
    IsLocalization.Away.lift_eq _ _ _
  have hh := congrArg e h
  rw [map_mul, map_pow, he, he, hom_qpc_sub_self, one_pow, mul_one] at hh
  exact hh

theorem hom_qpc_dehom_t (c : Fin 2) : homQpcDehom k c (homQpcT k c) = Polynomial.X := by
  rw [hom_qpc_dehom_mul k c _ 1 (homQpcP k (1-c)) (by rw [pow_one, hom_qpc_ratio])]
  have h : ∀ i : Fin 2, 1 - i ≠ i := by decide
  simp [homQpcSub, homQpcP, h c]

theorem hom_qpc_dehom_coeff (c : Fin 2) (a : k) :
    homQpcDehom k c (homQpcCoeff k c a) = Polynomial.C a := by
  rw [hom_qpc_dehom_mul k c _ 0 (MvPolynomial.C a) (by rw [pow_zero, mul_one, hom_qpc_coeff])]
  exact MvPolynomial.eval₂Hom_C _ _ _

/-! ### Reconstruction and the algebra equivalence -/

/-- The map from the affine line's coordinate ring, with its chosen generator. -/
def homQpcEval (c : Fin 2) : Polynomial k →+* HomQpcRing k c :=
  Polynomial.eval₂RingHom (homQpcCoeff k c) (homQpcT k c)

theorem hom_qpc_eval_c (c : Fin 2) (a : k) :
    homQpcEval k c (Polynomial.C a) = homQpcCoeff k c a :=
  Polynomial.eval₂_C _ _

theorem hom_qpc_eval_x (c : Fin 2) :
    homQpcEval k c Polynomial.X = homQpcT k c :=
  Polynomial.eval₂_X _ _

theorem hom_qpc_left (c : Fin 2) :
    (homQpcDehom k c).comp (homQpcEval k c) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, hom_qpc_eval_c, hom_qpc_dehom_coeff, RingHom.id_apply]
  · rw [RingHom.comp_apply, hom_qpc_eval_x, hom_qpc_dehom_t, RingHom.id_apply]

/-- Replacing a coordinate by one and rescaling by its former value
recovers every homogeneous numerator in the full localization. -/
theorem hom_qpc_reconstruct (c : Fin 2) (n : ℕ) (a : HomQpcS k)
    (ha : a ∈ homQpcG k (n • (1 : ℕ))) :
    homQpcVal k c (homQpcEval k c (homQpcSub k c a)) *
      homQpcInc k c (homQpcP k c) ^ n = homQpcInc k c a := by
  let e := (homQpcVal k c).comp (homQpcEval k c)
  let g := e.comp (homQpcSub k c)
  let r := homQpcInc k c (homQpcP k c)
  let b := g.comp MvPolynomial.C
  let v := fun i => g (homQpcP k i)
  have h₁ : MvPolynomial.eval₂Hom b v = g := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
  have h₂ : MvPolynomial.eval₂Hom b (fun i => r * v i) = homQpcInc k c := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [MvPolynomial.eval₂Hom_C]
      change homQpcVal k c (homQpcEval k c (homQpcSub k c (MvPolynomial.C x))) = _
      rw [homQpcSub, MvPolynomial.eval₂Hom_C, hom_qpc_eval_c, hom_qpc_coeff]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      change r * homQpcVal k c (homQpcEval k c (homQpcSub k c (MvPolynomial.X i))) = _
      rw [homQpcSub, MvPolynomial.eval₂Hom_X']
      split
      next h => subst i; rw [map_one, map_one, mul_one]
      next h =>
        have hi : i = 1-c := (show ∀ i c : Fin 2, i ≠ c → i = 1-c by decide) i c h
        rw [hi, hom_qpc_eval_x, mul_comm, hom_qpc_ratio]
  have eq := hom_qpc_scale k b v r a (n := n) (by simpa using ha)
  rw [h₁, h₂, mul_comm] at eq
  exact eq.symm

theorem hom_qpc_right (c : Fin 2) :
    (homQpcEval k c).comp (homQpcDehom k c) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (homQpcG k) (hom_qpc_deg k c) z
  rw [RingHom.comp_apply, RingHom.id_apply, hom_qpc_dehom_mul k c _ n a
    (hom_qpc_fraction k c n a ha)]
  apply HomogeneousLocalization.val_injective
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := HomQpcFull k c)
    (homQpcP k c)).pow n
  exact hu.mul_left_inj.mp ((hom_qpc_reconstruct k c n a ha).trans (hom_qpc_fraction k c n a ha).symm)

/-- The k-algebra structure here is restriction of scalars along the constants. -/
def homQpcAlgebra (c : Fin 2) : Algebra k (HomQpcRing k c) := (homQpcCoeff k c).toAlgebra

attribute [local instance] homQpcAlgebra

def homQpcEquiv (c : Fin 2) : Polynomial k ≃ₐ[k] HomQpcRing k c :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.ofHomInv (homQpcEval k c) (homQpcDehom k c)
    (hom_qpc_left k c) (hom_qpc_right k c)) (hom_qpc_eval_c k c)

theorem hom_qpc_equiv_x (c : Fin 2) :
    homQpcEquiv k c Polynomial.X = homQpcT k c := hom_qpc_eval_x k c

/-! ### The open immersions over k -/

abbrev homQpcZ := Proj (homQpcG k)

def homQpcStruct : homQpcZ k ⟶ Spec (.of k) :=
  Proj.toSpecZero (homQpcG k) ≫ Spec.map (CommRingCat.ofHom (homQpcZero k).toRingHom)

def homQpcAffine (c : Fin 2) : Spec (.of (HomQpcRing k c)) ≅ Spec (.of (Polynomial k)) :=
  Scheme.Spec.mapIso (homQpcEquiv k c).toRingEquiv.toCommRingCatIso.op

/-- Both homogeneous coordinate opens are affine lines. -/
def homQpcOpen (c : Fin 2) :
    (Proj.basicOpen (homQpcG k) (homQpcP k c)).toScheme ≅ Spec (.of (Polynomial k)) :=
  Proj.basicOpenIsoSpec (homQpcG k) _ (hom_qpc_deg k c) one_pos ≪≫ homQpcAffine k c

def homQpcChart (c : Fin 2) : Spec (.of (Polynomial k)) ⟶ homQpcZ k :=
  (homQpcAffine k c).inv ≫ Proj.awayι (homQpcG k) _ (hom_qpc_deg k c) one_pos

instance homQpcChartOpen (c : Fin 2) : IsOpenImmersion (homQpcChart k c) := by
  unfold homQpcChart
  infer_instance

theorem hom_qpc_chart_eq (c : Fin 2) :
    homQpcChart k c = (homQpcOpen k c).inv ≫ (Proj.basicOpen (homQpcG k) (homQpcP k c)).ι := by
  simp only [homQpcChart, homQpcOpen, Iso.trans_inv, Category.assoc, Proj.awayι]

theorem hom_qpc_chart_range (c : Fin 2) :
    (homQpcChart k c).opensRange = Proj.basicOpen (homQpcG k) (homQpcP k c) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

theorem hom_qpc_chart_cover : (⨆ c : Fin 2, (homQpcChart k c).opensRange) = ⊤ := by
  simp only [hom_qpc_chart_range, hom_qpc_cover]

theorem hom_qpc_away_base (c : Fin 2) :
    Proj.awayι (homQpcG k) _ (hom_qpc_deg k c) one_pos ≫ homQpcStruct k =
      Spec.map (CommRingCat.ofHom (homQpcCoeff k c)) := by
  rw [homQpcStruct, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

theorem hom_qpc_chart_base (c : Fin 2) :
    homQpcChart k c ≫ homQpcStruct k = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [homQpcChart, Category.assoc, hom_qpc_away_base, Iso.inv_comp_eq]
  change _ = Spec.map (CommRingCat.ofHom (homQpcEval k c)) ≫ _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact (hom_qpc_eval_c k c a).symm

/-! ### Pairs and triples of homogeneous basic opens -/

/-- The overlap D₊(Pᵢ Pⱼ), with the two restriction homomorphisms. -/
abbrev HomQpcW (i j : Fin 2) := Away (homQpcG k) (homQpcP k i * homQpcP k j)

def homQpcL (i j : Fin 2) : HomQpcRing k i →+* HomQpcW k i j :=
  awayMap (homQpcG k) (hom_qpc_deg k j) rfl

def homQpcR (i j : Fin 2) : HomQpcRing k j →+* HomQpcW k i j :=
  awayMap (homQpcG k) (hom_qpc_deg k i) (mul_comm _ _)

def homQpcDen (i j : Fin 2) : HomQpcRing k i :=
  if i = j then 1 else homQpcT k i

theorem hom_qpc_den (i j : Fin 2) :
    homQpcDen k i j = Away.isLocalizationElem (hom_qpc_deg k i) (hom_qpc_deg k j) := by
  apply HomogeneousLocalization.val_injective
  by_cases h : i = j
  · subst j
    rw [homQpcDen, if_pos rfl, val_one, Away.isLocalizationElem, Away.val_mk,
      ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  · have he : 1 - i = j := by revert i j; decide
    rw [homQpcDen, if_neg h, homQpcT, Away.isLocalizationElem, Away.val_mk, Away.val_mk,
      he, pow_one (homQpcP k j)]

theorem hom_qpc_localization_left (i j : Fin 2) :
    letI := (homQpcL k i j).toAlgebra
    IsLocalization.Away (homQpcDen k i j) (HomQpcW k i j) := by
  letI := (homQpcL k i j).toAlgebra
  rw [hom_qpc_den]
  exact Away.isLocalization_mul (hom_qpc_deg k i) (hom_qpc_deg k j) rfl one_ne_zero

theorem hom_qpc_localization_right (i j : Fin 2) :
    letI := (homQpcR k i j).toAlgebra
    IsLocalization.Away (homQpcDen k j i) (HomQpcW k i j) := by
  letI := (homQpcR k i j).toAlgebra
  rw [hom_qpc_den]
  exact Away.isLocalization_mul (hom_qpc_deg k j) (hom_qpc_deg k i) (mul_comm _ _) one_ne_zero

theorem hom_qpc_self (i : Fin 2) : homQpcL k i i = homQpcR k i i := rfl

/-- On a change of chart the restricted affine coordinates are mutual inverses. -/
theorem hom_qpc_inverse {i j : Fin 2} (h : i ≠ j) :
    homQpcL k i j (homQpcT k i) * homQpcR k i j (homQpcT k j) = 1 := by
  have he : ∀ a b : Fin 2, a ≠ b → 1 - a = b := by decide
  apply HomogeneousLocalization.val_injective
  simp only [homQpcL, homQpcR, homQpcT, val_mul, val_one, awayMap_mk, Away.val_mk,
    Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one, he i j h, he j i h.symm]
  ring

/-- Basic opens intersect by multiplying their equations. -/
theorem hom_qpc_basic_pullback {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {f g : A} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e) :
    IsPullback (Spec.map (CommRingCat.ofHom (awayMap 𝒜 (f := f) hg rfl)))
      (Spec.map (CommRingCat.ofHom (awayMap 𝒜 hf (mul_comm f g))))
      (Proj.awayι 𝒜 _ hf hd) (Proj.awayι 𝒜 _ hg he) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ (Proj.pullbackAwayιIso 𝒜 hf hd hg he rfl).symm ?_ ?_
  · rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
    rfl
  · exact Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ rfl
  · exact Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ rfl

/-- The two restrictions give the scheme pullback of the Proj charts. -/
theorem hom_qpc_pullback (i j : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcL k i j)))
      (Spec.map (CommRingCat.ofHom (homQpcR k i j)))
      (Proj.awayι (homQpcG k) _ (hom_qpc_deg k i) one_pos)
      (Proj.awayι (homQpcG k) _ (hom_qpc_deg k j) one_pos) :=
  hom_qpc_basic_pullback k _ (hom_qpc_deg k i) (hom_qpc_deg k j) one_pos one_pos

/-- The coordinate ring of D₊(Pᵢ Pⱼ Pₗ). -/
abbrev HomQpcW3 (i j l : Fin 2) :=
  Away (homQpcG k) (homQpcP k i * homQpcP k j * homQpcP k l)

def homQpcAB (i j l : Fin 2) : HomQpcW k i j →+* HomQpcW3 k i j l :=
  awayMap (homQpcG k) (hom_qpc_deg k l) rfl

def homQpcAC (i j l : Fin 2) : HomQpcW k i l →+* HomQpcW3 k i j l :=
  awayMap (homQpcG k) (hom_qpc_deg k j) (mul_right_comm _ _ _)

def homQpcBC (i j l : Fin 2) : HomQpcW k j l →+* HomQpcW3 k i j l :=
  awayMap (homQpcG k) (hom_qpc_deg k i) ((mul_assoc _ _ _).trans (mul_comm _ _))

/-- Commuting two successive restrictions, with prescribed products. -/
theorem hom_qpc_restrict_twice {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {f g h x y z : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1)
    (hx : x = f * g) (hy : y = f * h) (hx' : z = x * h) (hy' : z = y * g) :
    (awayMap 𝒜 hh hx').comp (awayMap 𝒜 hg hx) =
      (awayMap 𝒜 hg hy').comp (awayMap 𝒜 hh hy) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hf a
  apply HomogeneousLocalization.val_injective
  simp only [RingHom.comp_apply, awayMap_mk, Away.val_mk]
  rw [mul_right_comm b]

/-- The two ways of restricting from each vertex to the triple agree on
every element of the chart ring, including when chart indices coincide. -/
theorem hom_qpc_triple (i j l : Fin 2) :
    (homQpcAB k i j l).comp (homQpcL k i j) = (homQpcAC k i j l).comp (homQpcL k i l) ∧
    (homQpcAB k i j l).comp (homQpcR k i j) = (homQpcBC k i j l).comp (homQpcL k j l) ∧
    (homQpcAC k i j l).comp (homQpcR k i l) = (homQpcBC k i j l).comp (homQpcR k j l) := by
  have h : homQpcP k i * homQpcP k j * homQpcP k l =
      homQpcP k j * homQpcP k l * homQpcP k i := (mul_assoc _ _ _).trans (mul_comm _ _)
  exact ⟨hom_qpc_restrict_twice k _ (hom_qpc_deg k i) (hom_qpc_deg k j)
      (hom_qpc_deg k l) rfl rfl rfl (mul_right_comm _ _ _),
    hom_qpc_restrict_twice k _ (hom_qpc_deg k j) (hom_qpc_deg k i)
      (hom_qpc_deg k l) (mul_comm _ _) rfl rfl h,
    hom_qpc_restrict_twice k _ (hom_qpc_deg k l) (hom_qpc_deg k i)
      (hom_qpc_deg k j) (mul_comm _ _) (mul_comm _ _) (mul_right_comm _ _ _) h⟩

/-- Pull back two basic overlaps over their common chart. -/
theorem hom_qpc_basic_triple {A : Type u} [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] {f g h : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1) :
    IsPullback (Spec.map (CommRingCat.ofHom (awayMap 𝒜 (f := f * g) hh rfl)))
      (Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg (mul_right_comm f g h))))
      (Spec.map (CommRingCat.ofHom (awayMap 𝒜 (f := f) hg rfl)))
      (Spec.map (CommRingCat.ofHom (awayMap 𝒜 (f := f) hh rfl))) := by
  refine IsPullback.of_bot ?_ ?_ (hom_qpc_basic_pullback k 𝒜 hf hh one_pos one_pos)
  · have h' := SetLike.mul_mem_graded hf hg
    have eq : Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg (mul_right_comm f g h))) ≫
          Spec.map (CommRingCat.ofHom (awayMap 𝒜 hf (mul_comm f h))) =
        Spec.map (CommRingCat.ofHom (awayMap 𝒜 h' (mul_comm (f * g) h))) := by
      apply (cancel_mono (Proj.awayι 𝒜 h hh one_pos)).mp
      rw [Category.assoc, Proj.SpecMap_awayMap_awayι,
        Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
    rw [eq, Proj.SpecMap_awayMap_awayι]
    exact hom_qpc_basic_pullback k 𝒜 h' hh (by decide) one_pos
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hom_qpc_restrict_twice k 𝒜 hf hg hh rfl rfl rfl (mul_right_comm f g h)]

/-- The triple is the fiber product of D₊(PᵢPⱼ) and D₊(PᵢPₗ) over D₊(Pᵢ). -/
theorem hom_qpc_triple_pullback (i j l : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcAB k i j l)))
      (Spec.map (CommRingCat.ofHom (homQpcAC k i j l)))
      (Spec.map (CommRingCat.ofHom (homQpcL k i j)))
      (Spec.map (CommRingCat.ofHom (homQpcL k i l))) :=
  hom_qpc_basic_triple k _ (hom_qpc_deg k i) (hom_qpc_deg k j) (hom_qpc_deg k l)

/-! ### Restrictions in polynomial coordinates -/

def homQpcLeft (i j : Fin 2) : Polynomial k →+* HomQpcW k i j :=
  (homQpcL k i j).comp (homQpcEval k i)

def homQpcRight (i j : Fin 2) : Polynomial k →+* HomQpcW k i j :=
  (homQpcR k i j).comp (homQpcEval k j)

theorem hom_qpc_poly_coeff (i j : Fin 2) (a : k) :
    homQpcLeft k i j (Polynomial.C a) = homQpcRight k i j (Polynomial.C a) := by
  rw [homQpcLeft, homQpcRight, RingHom.comp_apply, RingHom.comp_apply, hom_qpc_eval_c,
    hom_qpc_eval_c, homQpcCoeff, homQpcCoeff, RingHom.comp_apply, RingHom.comp_apply,
    homQpcL, homQpcR, awayMap_fromZeroRingHom, awayMap_fromZeroRingHom]

theorem hom_qpc_poly_inverse {i j : Fin 2} (h : i ≠ j) :
    homQpcLeft k i j Polynomial.X * homQpcRight k i j Polynomial.X = 1 := by
  rw [homQpcLeft, homQpcRight, RingHom.comp_apply, RingHom.comp_apply,
    hom_qpc_eval_x, hom_qpc_eval_x, hom_qpc_inverse k h]

theorem hom_qpc_local_poly (i j : Fin 2) (h : i ≠ j) {B : Type u} [CommRing B]
    (φ : HomQpcRing k i →+* B)
    (hl : letI := φ.toAlgebra
          IsLocalization.Away (homQpcDen k i j) B) :
    letI := (φ.comp (homQpcEval k i)).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial k) B := by
  letI := φ.toAlgebra
  rw [homQpcDen, if_neg h] at hl
  letI : IsLocalization (Submonoid.powers (homQpcT k i)) B := hl
  have e := IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers (homQpcT k i)) B
    (homQpcEquiv k i).symm.toRingEquiv
  rw [Submonoid.map_powers] at e
  have hx : (homQpcEquiv k i).symm.toRingEquiv (homQpcT k i) = Polynomial.X :=
    hom_qpc_dehom_t k i
  rw [hx] at e
  exact e

theorem hom_qpc_poly_left {i j : Fin 2} (h : i ≠ j) :
    letI := (homQpcLeft k i j).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial k) (HomQpcW k i j) :=
  hom_qpc_local_poly k i j h _ (hom_qpc_localization_left k i j)

theorem hom_qpc_poly_right {i j : Fin 2} (h : i ≠ j) :
    letI := (homQpcRight k i j).toAlgebra
    IsLocalization.Away (Polynomial.X : Polynomial k) (HomQpcW k i j) :=
  hom_qpc_local_poly k j i h.symm _ (hom_qpc_localization_right k i j)

/-- The intersection computed with the polynomial coordinates, with both legs specified. -/
theorem hom_qpc_poly_pullback (i j : Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcLeft k i j)))
      (Spec.map (CommRingCat.ofHom (homQpcRight k i j)))
      (homQpcChart k i) (homQpcChart k j) := by
  refine (hom_qpc_pullback k i j).of_iso (Iso.refl _) (homQpcAffine k i)
    (homQpcAffine k j) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, homQpcLeft, CommRingCat.ofHom_comp, Spec.map_comp]
    rfl
  · rw [Iso.refl_hom, Category.id_comp, homQpcRight, CommRingCat.ofHom_comp, Spec.map_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, homQpcChart, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, homQpcChart, Iso.hom_inv_id_assoc]

/-! ### The coordinate maps of the affine product -/

/-- Pull back a regular function on the first projective chart to the product chart. -/
def homQpcU (i : Fin 2 × Fin 2) : HomQpcRing k i.1 →+* homQpgChart k i :=
  (Polynomial.aeval (R := k) (homQscU k i)).toRingHom.comp (homQpcDehom k i.1)

/-- Pull back a regular function on the second projective chart to the product chart. -/
def homQpcV (i : Fin 2 × Fin 2) : HomQpcRing k i.2 →+* homQpgChart k i :=
  (Polynomial.aeval (R := k) (homQscV k i)).toRingHom.comp (homQpcDehom k i.2)

theorem hom_qpc_u_t (i : Fin 2 × Fin 2) :
    homQpcU k i (homQpcT k i.1) = homQscU k i := by
  rw [homQpcU, RingHom.comp_apply, hom_qpc_dehom_t]
  exact Polynomial.aeval_X _

theorem hom_qpc_v_t (i : Fin 2 × Fin 2) :
    homQpcV k i (homQpcT k i.2) = homQscV k i := by
  rw [homQpcV, RingHom.comp_apply, hom_qpc_dehom_t]
  exact Polynomial.aeval_X _

theorem hom_qpc_u_eval (i : Fin 2 × Fin 2) :
    (homQpcU k i).comp (homQpcEval k i.1) =
      (Polynomial.aeval (R := k) (homQscU k i)).toRingHom := by
  rw [homQpcU, RingHom.comp_assoc, hom_qpc_left, RingHom.comp_id]

theorem hom_qpc_v_eval (i : Fin 2 × Fin 2) :
    (homQpcV k i).comp (homQpcEval k i.2) =
      (Polynomial.aeval (R := k) (homQscV k i)).toRingHom := by
  rw [homQpcV, RingHom.comp_assoc, hom_qpc_left, RingHom.comp_id]

/-- The product chart is the fiber product of the two standard affine charts over k. -/
theorem hom_qpc_affine_product (i : Fin 2 × Fin 2) :
    IsPullback (Spec.map (CommRingCat.ofHom (homQpcU k i)))
      (Spec.map (CommRingCat.ofHom (homQpcV k i)))
      (Spec.map (CommRingCat.ofHom (homQpcCoeff k i.1)))
      (Spec.map (CommRingCat.ofHom (homQpcCoeff k i.2))) := by
  let e := fun c => Scheme.Spec.mapIso (homQpcEquiv k c).toRingEquiv.symm.toCommRingCatIso.op
  have he (c : Fin 2) : (e c).hom = Spec.map (CommRingCat.ofHom (homQpcDehom k c)) := rfl
  have hb (c : Fin 2) : Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
      (e c).hom ≫ Spec.map (CommRingCat.ofHom (homQpcCoeff k c)) := by
    rw [he, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => (hom_qpc_dehom_coeff k c a).symm
  refine (hom_qsc_affine_product k i).of_iso (Iso.refl _) (e i.1) (e i.2) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [he, ← Spec.map_comp, Iso.refl_hom, Category.id_comp]
    rfl
  · rw [he, ← Spec.map_comp, Iso.refl_hom, Category.id_comp]
    rfl
  · rw [Iso.refl_hom, Category.comp_id, hb i.1]
  · rw [Iso.refl_hom, Category.comp_id, hb i.2]

end
end Manin
