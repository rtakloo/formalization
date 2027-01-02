import Manin.HomQuadricDiagonalIdeal

/-!
# Intrinsic Picard group of the complement of the diagonal

We prove the restriction sequence directly. An arbitrary invertible sheaf
on the open admits frames on the four principal opens. Their actual
transition units and changes of frame evaluate in the common function
field used for the earlier Čech calculation. Lifting a class and its
change of frame constructs a global extension up to isomorphism.

The main results are `hom_qop_surjective`, `hom_qop_kernel`,
`homQopQuotient`, `homQopDegree`, `hom_qop_restrict` and `hom_qop_basis`.
The proofs of tensor compatibility are `hom_qoq_exists` and `hom_qoq_mul`
applied to `hom_qop_exact`.
-/

namespace Manin
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
local notation "I₄" => Fin 2 × Fin 2

/-! ## The actual complement and localization on subopens -/

section Complement
variable (k : Type u) [Field k]

def homQopU : (homQpsX k).Opens :=
  ⟨(Set.range (homQdiDelta k).base)ᶜ, by
    letI := hom_qdi_closed k
    exact (homQdiDelta k).isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem hom_qop_eq (i : I₄) : homQgpEquation k i = homQdiF k i := by
  apply (homQdiChart k i).injective
  change homQpiCoord k i (homQgpA k i ((homQgpA k i).symm (homQpiEq k i))) = _
  rw [RingEquiv.apply_symm_apply,homQdiF,hom_qdi_chart_value,homQpiEq,RingEquiv.apply_symm_apply]

theorem hom_qop_basic (i : I₄) :
    homQopU k ⊓ homQgpOpen k i = (homQpsX k).basicOpen (homQgpEquation k i) := by
  letI := hom_qdi_closed k
  have h := (homQdiDelta k).ker.coe_support_inter
    ⟨homQgpOpen k i,isAffineOpen_opensRange (homQpsChart k i)⟩
  rw [Scheme.Hom.support_ker, (homQdiDelta k).isClosedEmbedding.isClosed_range.closure_eq,
    Scheme.Hom.ker_apply] at h
  change Set.range (homQdiDelta k).base ∩ (homQgpOpen k i : Set _) =
    (homQpsX k).zeroLocus (U := homQgpOpen k i)
      (RingHom.ker ((homQdiDelta k).app (homQgpOpen k i)).hom) ∩ (homQgpOpen k i : Set _) at h
  erw [hom_qdi_chart k i, ← hom_qop_eq, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h
  apply Opens.ext
  have hle : (homQpsX k).basicOpen (homQgpEquation k i) ≤ homQgpOpen k i :=
    (homQpsX k).basicOpen_le _
  change (Set.range (homQdiDelta k).base)ᶜ ∩ (homQgpOpen k i : Set _) = _
  exact Set.ext fun x => by
    have e := Set.ext_iff.mp h x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff] at e ⊢
    exact ⟨fun h => Classical.byContradiction fun h0 => h.1 (e.mpr ⟨h0,h.2⟩).1,
      fun hx => ⟨fun h0 => (e.mp ⟨h0,hle hx⟩).1 hx, hle hx⟩⟩

theorem hom_qop_sub (i : I₄) {W : (homQpsX k).Opens} (e : W ≤ homQgpOpen k i) :
    homQopU k ⊓ W = (homQpsX k).basicOpen (homQgpRes e (homQgpEquation k i)) := by
  rw [show (homQpsX k).basicOpen (homQgpRes e (homQgpEquation k i)) =
    W ⊓ (homQpsX k).basicOpen (homQgpEquation k i) from
    (homQpsX k).basicOpen_res (homQgpEquation k i) (homOfLE e).op, ← hom_qop_basic,
    inf_left_comm, inf_eq_left.mpr e]

theorem hom_qop_affine (i : I₄) : IsAffineOpen (homQopU k ⊓ homQgpOpen k i) := by
  rw [hom_qop_basic]
  exact (isAffineOpen_opensRange (homQpsChart k i)).basicOpen _

end Complement

section Lift
variable {X : Scheme.{u}} {W V T : X.Opens} {F : Type u} [Field F]

structure HomQopInput (T W : X.Opens) (F : Type u) [Field F] where
  aff : IsAffineOpen W
  f : HomQgpR W
  eqn : T ⊓ W = X.basicOpen f
  val : HomQgpR W →+* F
  inj : Function.Injective val
  nz : val f ≠ 0

variable (A : HomQopInput T W F)

def homQopLift : HomQgpR (T ⊓ W) →+* F := by
  letI := (homQgpRes (show T ⊓ W ≤ W from inf_le_right)).toAlgebra
  letI := A.aff.isLocalization_of_eq_basicOpen A.f (homOfLE (show T ⊓ W ≤ W from inf_le_right))
    A.eqn
  exact IsLocalization.Away.lift A.f (isUnit_iff_ne_zero.mpr A.nz)

theorem hom_qop_lift (x : HomQgpR W) : homQopLift A (homQgpRes inf_le_right x) = A.val x := by
  letI := (homQgpRes (show T ⊓ W ≤ W from inf_le_right)).toAlgebra
  letI := A.aff.isLocalization_of_eq_basicOpen A.f (homOfLE (show T ⊓ W ≤ W from inf_le_right))
    A.eqn
  exact IsLocalization.Away.lift_eq (S := HomQgpR (T ⊓ W)) A.f (isUnit_iff_ne_zero.mpr A.nz) x

theorem hom_qop_inj : Function.Injective (homQopLift A) := by
  letI := (homQgpRes (show T ⊓ W ≤ W from inf_le_right)).toAlgebra
  letI := A.aff.isLocalization_of_eq_basicOpen A.f (homOfLE (show T ⊓ W ≤ W from inf_le_right))
    A.eqn
  unfold homQopLift IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact ⟨fun h => (hom_qop_lift A x).symm.trans
    ((congrArg (homQopLift A) h).trans (hom_qop_lift A y)),
    fun h => congrArg _ (A.inj h)⟩

theorem hom_qop_nat (B : HomQopInput T V F) (h : V ≤ W)
    (e : ∀ x, B.val (homQgpRes h x) = A.val x) (x : HomQgpR (T ⊓ W)) :
    homQopLift B (homQgpRes (inf_le_inf le_rfl h) x) = homQopLift A x := by
  letI := (homQgpRes (show T ⊓ W ≤ W from inf_le_right)).toAlgebra
  letI := A.aff.isLocalization_of_eq_basicOpen A.f (homOfLE (show T ⊓ W ≤ W from inf_le_right))
    A.eqn
  suffices (homQopLift B).comp (homQgpRes (inf_le_inf le_rfl h)) = homQopLift A from
    DFunLike.congr_fun this x
  apply IsLocalization.ringHom_ext (Submonoid.powers A.f)
  apply RingHom.ext
  intro y
  change homQopLift B (homQgpRes _ (homQgpRes inf_le_right y)) =
    homQopLift A (homQgpRes inf_le_right y)
  rw [hom_qgp_trans, ← hom_qgp_trans h inf_le_right, hom_qop_lift, hom_qop_lift, e]

theorem hom_qop_image (z : F) : (∃ x, homQopLift A x = z) ↔
    ∃ (n : ℕ) (a : HomQgpR W), A.val a = z * A.val A.f ^ n := by
  letI := (homQgpRes (show T ⊓ W ≤ W from inf_le_right)).toAlgebra
  letI := A.aff.isLocalization_of_eq_basicOpen A.f (homOfLE (show T ⊓ W ≤ W from inf_le_right))
    A.eqn
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,a,e⟩ := IsLocalization.Away.surj A.f x
    refine ⟨n,a,?_⟩
    change x * homQgpRes inf_le_right A.f ^ n = homQgpRes inf_le_right a at e
    rw [← hom_qop_lift A a, ← e, map_mul, map_pow, hom_qop_lift]
  · rintro ⟨n,a,e⟩
    let u := (IsLocalization.Away.algebraMap_isUnit (S := HomQgpR (T ⊓ W)) A.f).unit
    refine ⟨homQgpRes inf_le_right a * (u⁻¹).val ^ n, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero n A.nz)
    conv_lhs => rhs; rw [← hom_qop_lift A A.f]
    rw [← map_pow, ← map_mul, mul_assoc]
    change homQopLift A (homQgpRes inf_le_right a * ((u⁻¹).val ^ n * u.val ^ n)) = _
    rw [← mul_pow, Units.inv_mul, one_pow, mul_one, hom_qop_lift, e]

end Lift

/-! ## Local rings and irreducibility -/

section LocalRings
open CategoryTheory.Limits
variable (k : Type u) [Field k]

/-- Every point of the product and of every open subscheme has local ring
a prime localization of the polynomial ring in two variables. -/
theorem hom_qon_poly {Y : Scheme.{u}} (j : Y ⟶ homQpsX k) [IsOpenImmersion j] (x : Y) :
    ∃ p : PrimeSpectrum (MvPolynomial (Fin 2) k),
      Nonempty (Y.presheaf.stalk x ≃+* Localization.AtPrime p.asIdeal) := by
  obtain ⟨i,hi⟩ := hom_qps_cover k (j.base x)
  let R := MvPolynomial (Fin 2) k
  let e : homQpsA k i ≅ Spec (.of R) :=
    Scheme.Spec.mapIso (hom_qsc_polynomial k i).choose.toRingEquiv.toCommRingCatIso.op
  rw [← hom_qps_iso_range e.symm] at hi
  obtain ⟨p,hp⟩ := hi
  let f := e.symm.hom ≫ homQpsChart k i
  refine ⟨p,⟨?_⟩⟩
  exact ((asIso (j.stalkMap x)).symm ≪≫
    eqToIso (congrArg (homQpsX k).presheaf.stalk hp.symm) ≪≫
    asIso (f.stalkMap p) ≪≫ StructureSheaf.stalkIso R p).commRingCatIsoToRingEquiv

theorem hom_qon_local {R S : Type u} [CommRing R] [CommRing S] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (p : PrimeSpectrum R)
    (e : S ≃+* Localization.AtPrime p.asIdeal) :
    IsDomain S ∧ IsNoetherianRing S ∧ IsIntegrallyClosed S := by
  letI := (e.symm.toRingHom.comp (algebraMap R (Localization.AtPrime p.asIdeal))).toAlgebra
  letI : IsLocalization p.asIdeal.primeCompl S :=
    (IsLocalization.isLocalization_iff_of_ringEquiv p.asIdeal.primeCompl e.symm).mp inferInstance
  letI : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors R p.asIdeal.primeCompl_le_nonZeroDivisors,
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance,
    isIntegrallyClosed_of_isLocalization _ _ p.asIdeal.primeCompl_le_nonZeroDivisors⟩

/-- Normality at every stalk, uniformly for all open subschemes. -/
theorem hom_qon_stalk {Y : Scheme.{u}} (j : Y ⟶ homQpsX k) [IsOpenImmersion j] (x : Y) :
    IsDomain (Y.presheaf.stalk x) ∧ IsNoetherianRing (Y.presheaf.stalk x) ∧
      IsIntegrallyClosed (Y.presheaf.stalk x) := by
  obtain ⟨p,⟨e⟩⟩ := hom_qon_poly k j x
  exact hom_qon_local p e

theorem hom_qon_range {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X] :
    IsIrreducible (Set.range f.base) := by
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ X).image f.base f.base.hom.continuous.continuousOn

/-- The product is covered by irreducible open charts, all containing
the pair of points with both homogeneous coordinates equal to one. -/
theorem hom_qon_irreducible : IrreducibleSpace (homQpsX k) := by
  have a (i : I₄) : HomQpgOn i (fun _ => (1 : k)) (fun _ => (1 : k)) :=
    ⟨one_ne_zero,one_ne_zero⟩
  let q := homQsmPoint k (a (0,0))
  let z : Spec (.of k) := Classical.arbitrary _
  have hz (i : I₄) : q.base z ∈ homQgcOpen k i :=
    hom_qih_on k (a i) (hom_qsm_point k (a (0,0)) (a i)) ⟨z,rfl⟩
  have hir (i : I₄) : IsIrreducible (homQgcOpen k i : Set (homQpsX k)) :=
    hom_qon_range (homQpsChart k i)
  apply (irreducibleSpace_def _).mpr
  refine ⟨⟨q.base z,trivial⟩,?_⟩
  rintro U V hU hV ⟨x,_,hx⟩ ⟨y,_,hy⟩
  obtain ⟨i,hi⟩ := hom_qps_cover k x
  obtain ⟨j,hj⟩ := hom_qps_cover k y
  obtain ⟨w,_,hu,hw'⟩ := (hir i).2 _ _ hU (homQgcOpen k j).isOpen
    ⟨x,hi,hx⟩ ⟨_,hz i,hz j⟩
  obtain ⟨t,_,ht⟩ := (hir j).2 _ _ hU hV ⟨w,hw',hu⟩ ⟨y,hj,hy⟩
  exact ⟨t,trivial,ht⟩

/-- The first projection admits the diagonal as a section. -/
theorem hom_qon_source : IrreducibleSpace (homQpcZ k) := by
  letI := hom_qon_irreducible k
  let f := pullback.fst (homQpcStruct k) (homQpcStruct k)
  have h : Function.Surjective f.base := by
    intro x
    refine ⟨(homQdiDelta k).base x,?_⟩
    unfold f
    rw [← Scheme.comp_base_apply, homQdiDelta, pullback.diagonal_fst]
    rfl
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (homQpcZ k))
  rw [← h.range_eq]
  exact hom_qon_range f

theorem hom_qon_diagonal : IsIrreducible (Set.range (homQdiDelta k).base) := by
  letI := hom_qon_source k
  exact hom_qon_range _

theorem hom_qon_integral : AlgebraicGeometry.IsIntegral (homQpsX k) := by
  letI := hom_qon_irreducible k
  letI (x : homQpsX k) : IsDomain ((homQpsX k).presheaf.stalk x) :=
    (hom_qon_stalk k (𝟙 (homQpsX k)) x).1
  letI := isReduced_of_isReduced_stalk (homQpsX k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The source of the closed diagonal immersion is itself integral. -/
theorem hom_qon_line : AlgebraicGeometry.IsIntegral (homQpcZ k) := by
  letI := hom_qon_source k
  letI (x : homQpcZ k) : IsDomain ((homQpcZ k).presheaf.stalk x) := by
    obtain ⟨i,p,rfl⟩ := hom_qps_cover_one k x
    exact (hom_qon_local (R := Polynomial k) p
      (asIso ((homQpcChart k i).stalkMap p) ≪≫
        StructureSheaf.stalkIso (Polynomial k) p).commRingCatIsoToRingEquiv).1
  letI := isReduced_of_isReduced_stalk (homQpcZ k)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem hom_qon_open {V : (homQpsX k).Opens} (i : I₄)
    (h : (homQpsX k).basicOpen (homQdiF k i) ≤ V) :
    AlgebraicGeometry.IsIntegral V.toScheme := by
  letI := hom_qon_integral k
  have hn : (homQpsX k).basicOpen (homQdiF k i) ≠ ⊥ :=
    mt (basicOpen_eq_bot_iff _).mp (hom_qdi_ne k i)
  obtain ⟨x,hx⟩ := (Opens.ne_bot_iff_nonempty _).mp hn
  letI : Nonempty V.toScheme := ⟨⟨x,h hx⟩⟩
  exact isIntegral_of_isOpenImmersion V.ι

end LocalRings

/-! ## Class of the Cartier diagonal -/

section DiagonalClass
variable (k : Type u) [Field k]

/-- The intrinsic class of the dual of the actual diagonal ideal. -/
def homQodDiagonal : HomQgpIntrinsic k :=
  homQatClass k (hom_qgp_rank (hom_qgp_cover k) (homQdiGpDual k 1))

theorem hom_qod_equation {i : I₄} {W : (homQpsX k).Opens} (a : W ≤ homQgpOpen k i) :
    homQgpRes a (homQgpEquation k i) = homQdiGen 1 a := by
  rw [hom_qop_eq]
  change homQgcRes a (homQdiF k i) = _
  erw [homQdiF, hom_qgc_value_res, homQdiGen, pow_one]

variable (F : Type u) [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- On each double overlap the inclusion section has coordinates given by
the diagonal equations. Regularity permits cancellation along the diagonal. -/
theorem hom_qod_data :
    homQgpData k (homQdiGpDual k 1) = homQpiDiagonal k F := by
  refine Subtype.ext (funext fun i => funext fun j => Units.ext ?_)
  let W := homQgpOpen k i ⊓ homQgpOpen k j
  let a : W ≤ homQgpOpen k i := inf_le_left
  let b : W ≤ homQgpOpen k j := inf_le_right
  let s := homQidMap (homQdiDual k 1) (show W ≤ ⊤ from le_top) (homQdiSection k 1)
  have h := hom_qgp_matches k (homQdiGpDual k 1) i j W a b s
  change homQdiGen 1 a = (homQgpCycle k (homQgpData k (homQdiGpDual k 1))).g i j W a b *
    homQdiGen 1 b at h
  have e := hom_qgp_diag k F i j W a b
  rw [hom_qod_equation, hom_qod_equation] at e
  rw [← hom_qgp_coeff k (homQgpData k (homQdiGpDual k 1)) i j,
    ← hom_qgp_coeff k (homQpiDiagonal k F) i j]
  apply congrArg (homQgpE k i j)
  apply hom_qdi_regular 1 b
  exact (mul_comm _ _).trans (h.symm.trans (e.trans (mul_comm _ _)))

theorem hom_qod_class :
    homQodDiagonal k = homQatBundle k (homQpiDiagonal k F) := by
  letI := homQatGroup k
  apply (homQatComparison k).injective
  rw [homQodDiagonal, hom_qat_class k _ (homQdiGpDual k 1), hom_qat_bundle, hom_qod_data k F]

theorem hom_qod_degree : homQatDegree k (homQodDiagonal k) = .ofAdd (1,1) := by
  rw [hom_qod_class k (FractionRing (HomQpgLaurent k))]
  exact (hom_qat_degrees k).1

end DiagonalClass

/-! ## Restriction to an actual open subscheme -/

section Restrict
variable {X : Scheme.{u}} (V : X.Opens) {M N : X.Modules} {U : I₄ → X.Opens}

theorem hom_qor_le {W : V.toScheme.Opens} {T : X.Opens} (h : W ≤ V.ι ⁻¹ᵁ T) :
    V.ι ''ᵁ W ≤ T := Set.image_subset_iff.mpr h

theorem hom_qor_image (T : X.Opens) : V.ι ''ᵁ V.ι ⁻¹ᵁ T = V ⊓ T := by
  rw [V.ι.image_preimage_eq_opensRange_inter, V.opensRange_ι]

theorem hom_qor_inf (W Z : V.toScheme.Opens) :
    V.ι ''ᵁ (W ⊓ Z) = V.ι ''ᵁ W ⊓ V.ι ''ᵁ Z := by
  apply Opens.ext
  exact Set.image_inter V.ι.isOpenEmbedding.injective

def homQorPre (M : X.Modules) : V.toScheme.PresheafOfModules where
  obj W := M.val.obj (op (V.ι ''ᵁ W.unop))
  map h := M.val.map (V.ι.opensFunctor.map h.unop).op
  map_id W := M.val.map_id (op (V.ι ''ᵁ W.unop))
  map_comp h g := M.val.map_comp (V.ι.opensFunctor.map h.unop).op
    (V.ι.opensFunctor.map g.unop).op

/-- The sections of the restricted sheaf on W are the original sections
on the image of W under the canonical open immersion. -/
def homQorRestrict (M : X.Modules) : V.toScheme.Modules where
  val := homQorPre V M
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (homQorPre V M).presheaf).mpr
    intro J W s hs
    let A (i : J) := V.ι ''ᵁ W i
    let t : ∀ i, M.val.obj (op (A i)) := s
    have he : TopCat.Presheaf.IsCompatible (homQgpAb M).val A t := by
      intro i j
      let h := (hom_qor_inf V (W i) (W j)).ge
      have e : homQgpMap M (V.ι.image_le_image_of_le
          (inf_le_left (a := W i) (b := W j))) (t i) =
        homQgpMap M (V.ι.image_le_image_of_le inf_le_right) (t j) := hs i j
      have e' := congrArg (homQgpMap M h) e
      rw [hom_qgp_comp, hom_qgp_comp] at e'
      exact e'
    exact (homQgpAb M).existsUnique_gluing' A (V.ι ''ᵁ iSup W)
      (fun i => homOfLE (V.ι.image_le_image_of_le (le_iSup W i))) (V.ι.image_iSup W).le t he

def homQorMap (f : M ⟶ N) : homQorRestrict V M ⟶ homQorRestrict V N where
  val :=
    { app := fun W => f.val.app (op (V.ι ''ᵁ W.unop))
      naturality := by
        intro W Z h
        exact f.val.naturality (V.ι.opensFunctor.map h.unop).op }

def homQorFunctor : X.Modules ⥤ V.toScheme.Modules where
  obj := homQorRestrict V
  map f := homQorMap V f
  map_id _ := by apply SheafOfModules.hom_ext; ext; rfl
  map_comp _ _ := by apply SheafOfModules.hom_ext; ext; rfl

def homQorFrame (a : HomQgpFrame U M) :
    HomQgpFrame (fun i => V.ι ⁻¹ᵁ U i) (homQorRestrict V M) where
  coord i W h := a.coord i (V.ι ''ᵁ W) (hom_qor_le V h)
  natural i _ _ h e s := a.natural i _ _ (hom_qor_le V h) (V.ι.image_le_image_of_le e) s

theorem hom_qor_rank (h : HomQgpRankOne M) : HomQgpRankOne (homQorRestrict V M) := by
  intro x
  obtain ⟨W,hx,⟨a⟩⟩ := h (V.ι.base x)
  exact ⟨V.ι ⁻¹ᵁ W,hx,⟨homQorFrame V a⟩⟩

def homQorRel : Setoid {M : V.toScheme.Modules // HomQgpRankOne M} where
  r A B := Nonempty (A.val ≅ B.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

abbrev HomQorPic := Quotient (homQorRel V)

def homQorCycle (c : HomQgpCycle U) : HomQgpCycle (fun i => V.ι ⁻¹ᵁ U i) where
  g i j W a b := c.g i j (V.ι ''ᵁ W) (hom_qor_le V a) (hom_qor_le V b)
  res i j _ _ _ _ h := c.res i j _ _ _ _ (V.ι.image_le_image_of_le h)
  self i _ _ := c.self i _ _
  mul i j l _ _ _ _ := c.mul i j l _ _ _ _

theorem hom_qor_matches {a : HomQgpFrame U M} {c : HomQgpCycle U} (h : HomQgpMatches c a) :
    HomQgpMatches (homQorCycle V c) (homQorFrame V a) :=
  fun i j _ hi hj s => h i j _ (hom_qor_le V hi) (hom_qor_le V hj) s

end Restrict

section OpenClasses
variable (k : Type u) [Field k] (V : (homQpsX k).Opens) {M N : (homQpsX k).Modules}

def homQorPic : HomQgpIntrinsic k → HomQorPic V :=
  Quotient.map (fun L => ⟨homQorRestrict V L.val,hom_qor_rank V L.property⟩)
    (fun _ _ ⟨e⟩ => ⟨(homQorFunctor V).mapIso e⟩)

theorem hom_qor_pic_iff (a : HomQgpRankOne M) (b : HomQgpRankOne N) :
    homQorPic k V (Quotient.mk _ ⟨M,a⟩) = homQorPic k V (Quotient.mk _ ⟨N,b⟩) ↔
      Nonempty (homQorRestrict V M ≅ homQorRestrict V N) :=
  Quotient.eq

/-- A change of frame on the part of each chart contained in V. The
equation is imposed on every common subopen. -/
def HomQorGauge (g h : homQpiGlue k)
    (r : ∀ i, (HomQgpR (V ⊓ homQgpOpen k i))ˣ) : Prop :=
  ∀ i j (W : (homQpsX k).Opens) (e : W ≤ V) hi hj,
    homQgpRes (le_inf e hi) (r i) * (homQgpCycle k h).g i j W hi hj =
      (homQgpCycle k g).g i j W hi hj * homQgpRes (le_inf e hj) (r j)

variable (a : HomQgpFrame (homQgpOpen k) M) (b : HomQgpFrame (homQgpOpen k) N)

def homQorScale (r : ∀ i, (HomQgpR (V ⊓ homQgpOpen k i))ˣ) :
    HomQgpFrame (fun i => V.ι ⁻¹ᵁ homQgpOpen k i) (homQorRestrict V M) where
  coord i W hi := ((homQorFrame V a).coord i W hi).trans
    (homQpiMul (Units.map (homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V hi))).toMonoidHom (r i)))
  natural i W Z hi h s := by
    let q := V.ι.image_le_image_of_le h
    change homQgpRes q (homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V hi)) (r i) *
      a.coord i _ _ s) =
      homQgpRes (le_inf (V.ι_image_le Z) (hom_qor_le V (h.trans hi))) (r i) *
        a.coord i _ _ (homQgpMap M q s)
    rw [map_mul, hom_qgp_trans, hom_qgp_nat]

def homQorUnit (e : homQorRestrict V M ≅ homQorRestrict V N) (i : I₄) :
    (HomQgpR (V ⊓ homQgpOpen k i))ˣ :=
  let u := homQgpUnit (homQorFrame V a) (homQorFrame V b) i le_rfl i le_rfl e
  Units.map (homQgpRes (hom_qor_image V (homQgpOpen k i)).ge).toMonoidHom u

theorem hom_qor_unit (e : homQorRestrict V M ≅ homQorRestrict V N)
    (i : I₄) (W : V.toScheme.Opens) (h : W ≤ V.ι ⁻¹ᵁ homQgpOpen k i) :
    homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V h)) (homQorUnit k V a b e i) =
      (homQgpUnit (homQorFrame V a) (homQorFrame V b) i h i h e : HomQgpR W) := by
  let A := homQorFrame V a
  let B := homQorFrame V b
  change homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V h))
    (homQgpRes (hom_qor_image V (homQgpOpen k i)).ge (homQgpUnit A B i le_rfl i le_rfl e).val) = _
  rw [hom_qgp_trans]
  exact hom_qgp_unit_res A B i le_rfl i le_rfl e h

theorem hom_qor_gauge (e : homQorRestrict V M ≅ homQorRestrict V N) :
    HomQorGauge k V (homQgpData k b) (homQgpData k a) (homQorUnit k V a b e) := by
  intro i j Z h hi hj
  obtain ⟨W,rfl⟩ : ∃ W : V.toScheme.Opens, V.ι ''ᵁ W = Z :=
    ⟨V.ι ⁻¹ᵁ Z,(hom_qor_image V Z).trans (inf_eq_right.mpr h)⟩
  let ai : W ≤ V.ι ⁻¹ᵁ homQgpOpen k i := fun x hx => hi ⟨x,hx,rfl⟩
  let aj : W ≤ V.ι ⁻¹ᵁ homQgpOpen k j := fun x hx => hj ⟨x,hx,rfl⟩
  let A := homQorFrame V a
  let B := homQorFrame V b
  let s := (A.coord j W aj).symm 1
  have hs : A.coord j W aj s = 1 := LinearEquiv.apply_symm_apply _ _
  have eq := hom_qor_matches V (hom_qgp_matches k b) i j W ai aj (e.hom.val.app (op W) s)
  rw [hom_qgp_unit A B i ai i ai e s, hom_qgp_unit A B j aj j aj e s,
    hom_qor_matches V (hom_qgp_matches k a) i j W ai aj s, hs, mul_one, mul_one] at eq
  rw [hom_qor_unit k V a b e i W ai, hom_qor_unit k V a b e j W aj]
  exact eq

theorem hom_qor_equiv :
    (∃ r, HomQorGauge k V (homQgpData k b) (homQgpData k a) r) ↔
      Nonempty (homQorRestrict V M ≅ homQorRestrict V N) := by
  constructor
  · rintro ⟨r,hr⟩
    have h : HomQgpMatches (homQorCycle V (homQgpCycle k (homQgpData k b)))
        (homQorScale k V a r) := by
      intro i j W hi hj s
      let p := hom_qor_le V hi
      let q := hom_qor_le V hj
      let d := V.ι_image_le W
      change homQgpRes (le_inf d p) (r i) * a.coord i _ p s =
        (homQgpCycle k (homQgpData k b)).g i j _ p q *
          (homQgpRes (le_inf d q) (r j) * a.coord j _ q s)
      rw [hom_qgp_matches k a i j _ p q s, ← mul_assoc, ← mul_assoc, hr i j _ d p q]
    have hu := V.ι.preimage_iSup_eq_top (hom_qgp_cover k)
    exact ⟨homQgpIso _ h hu ≪≫ (homQgpIso _ (hom_qor_matches V (hom_qgp_matches k b)) hu).symm⟩
  · rintro ⟨e⟩
    exact ⟨_,hom_qor_gauge k V a b e⟩

end OpenClasses

section OpenDescent
variable (k : Type u) [Field k] (V : (homQpsX k).Opens) {M : V.toScheme.Modules}
    (a : HomQgpFrame (fun i => V.ι ⁻¹ᵁ homQgpOpen k i) M)

/-- Write an open of the ambient scheme lying in V as the image of
an open of the open subscheme. -/
theorem hom_qor_open {W : (homQpsX k).Opens} (h : W ≤ V) :
    ∃ Z : V.toScheme.Opens, V.ι ''ᵁ Z = W :=
  ⟨V.ι ⁻¹ᵁ W,(hom_qor_image V W).trans (inf_eq_right.mpr h)⟩

theorem hom_qor_pre {W : V.toScheme.Opens} {T : (homQpsX k).Opens}
    (h : V.ι ''ᵁ W ≤ V ⊓ T) : W ≤ V.ι ⁻¹ᵁ T :=
  fun x hx => (h (show V.ι.base x ∈ V.ι ''ᵁ W from ⟨x,hx,rfl⟩)).2

theorem hom_qor_double {i j : I₄} {W : (homQpsX k).Opens}
    (hi : W ≤ V ⊓ homQgpOpen k i) (hj : W ≤ V ⊓ homQgpOpen k j) :
    W ≤ V.ι ''ᵁ (V.ι ⁻¹ᵁ homQgpOpen k i ⊓ V.ι ⁻¹ᵁ homQgpOpen k j) := by
  rw [hom_qor_inf,hom_qor_image,hom_qor_image]
  exact le_inf hi hj

def homQorRead (i j : I₄) (W : (homQpsX k).Opens)
    (hi : W ≤ V ⊓ homQgpOpen k i) (hj : W ≤ V ⊓ homQgpOpen k j) : HomQgpR W :=
  let u := homQgpUnit a a j inf_le_right i inf_le_left (Iso.refl M)
  homQgpRes (hom_qor_double k V hi hj) u.val

theorem hom_qor_read (i j : I₄) (W : V.toScheme.Opens)
    (hi : V.ι ''ᵁ W ≤ V ⊓ homQgpOpen k i) (hj : V.ι ''ᵁ W ≤ V ⊓ homQgpOpen k j)
    (s : M.val.obj (op W)) :
    a.coord i W (hom_qor_pre k V hi) s =
      (show HomQgpR W from homQorRead k V a i j _ hi hj) * a.coord j W (hom_qor_pre k V hj) s := by
  let p := hom_qor_pre k V hi
  let q := hom_qor_pre k V hj
  have h : (show HomQgpR W from homQorRead k V a i j _ hi hj) =
      (homQgpUnit a a j q i p (Iso.refl M)).val :=
    hom_qgp_unit_res a a j inf_le_right i inf_le_left (Iso.refl M) (le_inf p q)
  rw [h]
  exact hom_qgp_unit a a j q i p (Iso.refl M) s

/-- The cycle read from a frame on the open subscheme, with its coefficients
in the ambient rings of sections on precisely the truncated opens. -/
def homQorData : HomQgpCycle (fun i => V ⊓ homQgpOpen k i) where
  g := homQorRead k V a
  res _ _ _ _ _ _ _ := hom_qgp_trans _ _ _
  self i W hi := by
    obtain ⟨Z,rfl⟩ := hom_qor_open k V (hi.trans inf_le_left)
    let s := (a.coord i Z (hom_qor_pre k V hi)).symm 1
    have h := hom_qor_read k V a i i Z hi hi s
    rw [show a.coord i Z _ s = 1 from LinearEquiv.apply_symm_apply _ _,mul_one] at h
    exact h.symm
  mul i j l W hi hj hl := by
    obtain ⟨Z,rfl⟩ := hom_qor_open k V (hi.trans inf_le_left)
    let s := (a.coord l Z (hom_qor_pre k V hl)).symm 1
    have h := hom_qor_read k V a i l Z hi hl s
    rw [hom_qor_read k V a i j Z hi hj s, hom_qor_read k V a j l Z hj hl s,
      show a.coord l Z _ s = 1 from LinearEquiv.apply_symm_apply _ _,mul_one,mul_one] at h
    exact h

def HomQorExtends (c : HomQgpCycle (fun i => V ⊓ homQgpOpen k i)) (g : homQpiGlue k)
    (r : ∀ i, (HomQgpR (V ⊓ homQgpOpen k i))ˣ) : Prop :=
  ∀ i j (W : (homQpsX k).Opens) (hi : W ≤ V ⊓ homQgpOpen k i) (hj : W ≤ V ⊓ homQgpOpen k j),
    homQgpRes hi (r i) * c.g i j W hi hj =
      (homQgpCycle k g).g i j W (hi.trans inf_le_right) (hj.trans inf_le_right) *
        homQgpRes hj (r j)

def homQorAdjust (r : ∀ i, (HomQgpR (V ⊓ homQgpOpen k i))ˣ) :
    HomQgpFrame (fun i => V.ι ⁻¹ᵁ homQgpOpen k i) M where
  coord i W hi := (a.coord i W hi).trans
    (homQpiMul (Units.map (homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V hi))).toMonoidHom (r i)))
  natural i W Z hi h s := by
    let q := V.ι.image_le_image_of_le h
    change homQgpRes q (homQgpRes (le_inf (V.ι_image_le W) (hom_qor_le V hi)) (r i) *
      (show HomQgpR (V.ι ''ᵁ W) from a.coord i W hi s)) =
      homQgpRes (le_inf (V.ι_image_le Z) (hom_qor_le V (h.trans hi))) (r i) *
        (show HomQgpR (V.ι ''ᵁ Z) from a.coord i Z (h.trans hi) (homQgpMap M h s))
    have he := hom_qgp_nat a i hi h s
    rw [map_mul, hom_qgp_trans, he]
    rfl

theorem hom_qor_lift (g : homQpiGlue k) (r : ∀ i, (HomQgpR (V ⊓ homQgpOpen k i))ˣ)
    (h : HomQorExtends k V (homQorData k V a) g r) :
    Nonempty (M ≅ homQorRestrict V (homQgpRealize k g)) := by
  have hm : HomQgpMatches (homQorCycle V (homQgpCycle k g)) (homQorAdjust k V a r) := by
    intro i j W hi hj s
    let p := le_inf (V.ι_image_le W) (hom_qor_le V hi)
    let q := le_inf (V.ι_image_le W) (hom_qor_le V hj)
    change homQgpRes p (r i) * (show HomQgpR (V.ι ''ᵁ W) from a.coord i W hi s) =
      (homQgpCycle k g).g i j (V.ι ''ᵁ W) (p.trans inf_le_right) (q.trans inf_le_right) *
        (homQgpRes q (r j) * (show HomQgpR (V.ι ''ᵁ W) from a.coord j W hj s))
    have hr := h i j (V.ι ''ᵁ W) p q
    change homQgpRes p (r i) * homQorRead k V a i j _ p q = _ at hr
    have hs := hom_qor_read k V a i j W p q s
    change (show HomQgpR (V.ι ''ᵁ W) from a.coord i W hi s) =
      homQorRead k V a i j _ p q * (show HomQgpR (V.ι ''ᵁ W) from a.coord j W hj s) at hs
    rw [hs, ← mul_assoc, ← mul_assoc, hr]
  have hu := V.ι.preimage_iSup_eq_top (hom_qgp_cover k)
  exact ⟨homQgpIso _ hm hu ≪≫
    (homQgpIso _ (hom_qor_matches V (hom_qgp_sheaf_matches (homQgpCycle k g))) hu).symm⟩

end OpenDescent

/-! ## Local triviality on the four punctured charts -/

/-- An arbitrary rank-one sheaf on the open has compatible coordinates
on every subopen of each punctured chart. -/
theorem hom_qof_frames {X : Scheme.{u}} {O : I₄ → X.Opens} {V : X.Opens}
    (h : ∀ i, IsAffineOpen (V ⊓ O i)) {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Algebra (HomQpgLaurent k) F] [IsScalarTower k (HomQpgLaurent k) F]
    [IsFractionRing (HomQpgLaurent k) F]
    (e : ∀ i, HomQgpR (V ⊓ O i) ≃+* ↥((homQpgU4 k F).ring i i))
    (M : V.toScheme.Modules) (hM : HomQgpRankOne M) :
    Nonempty (HomQgpFrame (fun i => V.ι ⁻¹ᵁ O i) M) := by
  let U (i : I₄) := V.ι ⁻¹ᵁ O i
  have ha (i : I₄) : IsAffineOpen (U i) := by
    unfold U
    rw [← V.ι.isAffineOpen_iff_of_isOpenImmersion, hom_qor_image]
    exact h i
  have d (i : I₄) : HomQgpR (U i) ≃+* ↥((homQpgU4 k F).ring i i) := by
    change HomQgpR (V.ι ''ᵁ V.ι ⁻¹ᵁ O i) ≃+* _
    rw [hom_qor_image]
    exact e i
  letI (i : I₄) : IsDomain (HomQgpR (U i)) := MulEquiv.isDomain _ (d i).toMulEquiv
  have a (i : I₄) : Nonempty (HomQgpR (U i) ≃ₗ[HomQgpR (U i)] HomQapSec M (U i)) := by
    obtain ⟨p⟩ := (hom_qap_sections (ha i) hM).2.2
    exact hom_qpi_frame (d i) (hom_qpg_open_trivial i) p
  let z (i : I₄) (W : V.toScheme.Opens) (b : W ≤ U i) :=
    homQapRestrict (ha i) hM (a i).some b
  refine ⟨⟨fun i W b => (z i W b).symm, ?_⟩⟩
  intro i W Z b g s
  obtain ⟨r,rfl⟩ := (z i W b).surjective s
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
  exact (hom_qap_restrict (ha i) hM (a i).some b g r).symm

/-! ## The tensor pairing on the open subscheme -/

section RestrictPairs
variable {X : Scheme.{u}} {M N P A B : X.Modules}

/-- Restriction of bilinear maps to the open subscheme. -/
def homQorPair (V : X.Opens) (p : HomQatPair M N P) :
    HomQatPair (homQorRestrict V M) (homQorRestrict V N) (homQorRestrict V P) where
  app W := p.app (V.ι ''ᵁ W)
  res _ _ h s t := p.res _ _ (V.ι.image_le_image_of_le h) s t

/-- Transport the input sheaves of a bilinear pairing. -/
def homQorPull (e : A ≅ M) (f : B ≅ N) (p : HomQatPair M N P) : HomQatPair A B P where
  app W :=
    { toFun := fun s => (p.app W (homQgpOn W e s)).comp (homQgpOn W f).toLinearMap
      map_add' := by
        intro s t
        apply LinearMap.ext
        intro u
        rw [map_add,map_add]
        rfl
      map_smul' := by
        intro r s
        apply LinearMap.ext
        intro u
        rw [map_smul,map_smul]
        rfl }
  res W Z h s t := by
    change homQgpMap P h (p.app W (e.hom.val.app (op W) s) (f.hom.val.app (op W) t)) =
      p.app Z (e.hom.val.app (op Z) (homQgpMap A h s))
        (f.hom.val.app (op Z) (homQgpMap B h t))
    have he : e.hom.val.app (op Z) (homQgpMap A h s) =
      homQgpMap M h (e.hom.val.app (op W) s) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op s
    have hf : f.hom.val.app (op Z) (homQgpMap B h t) =
      homQgpMap N h (f.hom.val.app (op W) t) :=
      PresheafOfModules.naturality_apply f.hom.val (homOfLE h).op t
    rw [p.res,he,hf]

def homQorPullFrame {U : I₄ → X.Opens} (e : A ≅ M) (a : HomQgpFrame U M) :
    HomQgpFrame U A where
  coord i W hi := (homQgpOn W e).trans (a.coord i W hi)
  natural i W Z hi h s := by
    change homQgpRes h (a.coord i W hi (e.hom.val.app (op W) s)) =
      a.coord i Z _ (e.hom.val.app (op Z) (homQgpMap A h s))
    rw [a.natural]
    exact congrArg (a.coord i Z _) (PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op s).symm

end RestrictPairs

section OpenTensor
variable (k : Type u) [Field k] (V : (homQpsX k).Opens) {M N : (homQpsX k).Modules}
    (a : HomQgpFrame (homQgpOpen k) M) (b : HomQgpFrame (homQgpOpen k) N)
    {A B C : V.toScheme.Modules}

theorem hom_qor_tensor : HomQatTensor (homQorPair V (homQatProd k a b)) :=
  hom_qat_rank_one _ (V.ι.preimage_iSup_eq_top (hom_qgp_cover k)) (homQorFrame V a)
    (homQorFrame V b)
    (homQorFrame V (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b))))
    (fun i W h => hom_qat_value k a b (V.ι ''ᵁ W) i (hom_qor_le V h))

variable (e : A ≅ homQorRestrict V M) (f : B ≅ homQorRestrict V N)

theorem hom_qor_transport :
    HomQatTensor (homQorPull e f (homQorPair V (homQatProd k a b))) :=
  hom_qat_rank_one _ (V.ι.preimage_iSup_eq_top (hom_qgp_cover k))
    (homQorPullFrame e (homQorFrame V a)) (homQorPullFrame f (homQorFrame V b))
    (homQorFrame V (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b))))
    (fun i W h s t => hom_qat_value k a b (V.ι ''ᵁ W) i (hom_qor_le V h)
      (homQgpOn W e s) (homQgpOn W f t))

include e f in
theorem hom_qor_unique {p : HomQatPair A B C} (hp : HomQatTensor p) :
    Nonempty (C ≅ homQorRestrict V (homQatLine k a b)) := by
  obtain ⟨l,_⟩ := hom_qat_unique hp (hom_qor_transport k V a b e f)
  exact ⟨l⟩

end OpenTensor

/-! ## Embedding chart and overlap sections in the common field -/

section Rings
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

/-- The chart and intersection section rings as subrings of a common function field. -/
def homQopA (i : I₄) : HomQopInput (homQopU k) (homQgpOpen k i) F where
  aff := isAffineOpen_opensRange (homQpsChart k i)
  f := homQgpEquation k i
  eqn := hom_qop_basic k i
  val := (homQpiValue k F (homQpgChart k i)).comp (homQgpA k i).toRingHom
  inj := (hom_qpi_injective k F _).comp (homQgpA k i).injective
  nz := by
    change homQpiValue k F (homQpgChart k i) (homQgpA k i (homQgpEquation k i)) ≠ 0
    rw [homQgpEquation, RingEquiv.apply_symm_apply, hom_qpi_eq_value]
    exact Units.ne_zero _

def homQopB (i j : I₄) : HomQopInput (homQopU k) (homQgpOpen k i ⊓ homQgpOpen k j) F where
  aff := (hom_qgp_pair k i j) ▸ isAffineOpen_opensRange (homQgpPair k i j)
  f := homQgpRes inf_le_left (homQgpEquation k i)
  eqn := hom_qop_sub k i inf_le_left
  val := (homQpiValue k F (homQpgOverlap k i j)).comp (homQgpE k i j).toRingHom
  inj := (hom_qpi_injective k F _).comp (homQgpE k i j).injective
  nz := by
    change homQpiValue k F _ (homQgpE k i j (homQgpRes inf_le_left (homQgpEquation k i))) ≠ 0
    rw [homQgpE, hom_qgp_pull_res (homQpsChart k i) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
      (homQscRes le_sup_left) rfl, hom_qpi_restrict]
    exact (homQopA k F i).nz

theorem hom_qop_left (i j : I₄) (x : HomQgpR (homQgpOpen k i)) :
    (homQopB k F i j).val (homQgpRes inf_le_left x) = (homQopA k F i).val x := by
  change homQpiValue k F _ (homQgpE k i j (homQgpRes inf_le_left x)) = _
  rw [homQgpE, hom_qgp_pull_res (homQpsChart k i) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
    (homQscRes le_sup_left) rfl, hom_qpi_restrict]
  rfl

theorem hom_qop_right (i j : I₄) (x : HomQgpR (homQgpOpen k j)) :
    (homQopB k F i j).val (homQgpRes inf_le_right x) = (homQopA k F j).val x := by
  change homQpiValue k F _ (homQgpE k i j (homQgpRes inf_le_right x)) = _
  rw [homQgpE, hom_qgp_pull_res (homQpsChart k j) rfl (homQgpPair k i j) (hom_qgp_pair k i j)
    (homQscRes le_sup_right) (hom_qps_pair k i j).symm, hom_qpi_restrict]
  rfl

def homQopC (i j l : I₄) :
    HomQopInput (homQopU k) (homQgpOpen k i ⊓ homQgpOpen k j ⊓ homQgpOpen k l) F where
  aff := (hom_qgp_triple k i j l) ▸ isAffineOpen_opensRange (homQgpTriple k i j l)
  f := homQgpRes inf_le_left (homQopB k F i j).f
  eqn := by
    change _ = (homQpsX k).basicOpen (homQgpRes inf_le_left (homQgpRes inf_le_left
      (homQgpEquation k i)))
    rw [hom_qgp_trans, hom_qop_sub k i (inf_le_left.trans inf_le_left)]
  val := (homQpiValue k F (homQscTriple k i j l)).comp
    (homQgpPull (homQgpTriple k i j l) (hom_qgp_triple k i j l)).toRingHom
  inj := (hom_qpi_injective k F _).comp (homQgpPull (homQgpTriple k i j l) (hom_qgp_triple k i j l)).injective
  nz := by
    change homQpiValue k F _ (homQgpPull (homQgpTriple k i j l) (hom_qgp_triple k i j l)
      (homQgpRes inf_le_left (homQopB k F i j).f)) ≠ 0
    rw [hom_qgp_pull_res _ (hom_qgp_pair k i j) (homQgpTriple k i j l) (hom_qgp_triple k i j l) (homQscRes le_sup_left) rfl,
      hom_qpi_restrict]
    exact (homQopB k F i j).nz

theorem hom_qop_faces (i j l : I₄) :
    (∀ x, (homQopC k F i j l).val (homQgpRes inf_le_left x) = (homQopB k F i j).val x) ∧
    (∀ x, (homQopC k F i j l).val (homQgpRes (le_inf (inf_le_left.trans inf_le_right)
      inf_le_right) x) = (homQopB k F j l).val x) ∧
    (∀ x, (homQopC k F i j l).val (homQgpRes (le_inf (inf_le_left.trans inf_le_left)
      inf_le_right) x) = (homQopB k F i l).val x) := by
  let r := homQgpTriple k i j l
  let b := homQscRes (show homQpgOverlap k j l ≤ homQscTriple k i j l from
    sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  let t := homQscRes (hom_qsc_third k i j l)
  have hb : b ≫ homQgpPair k j l = r := by
    unfold b homQgpPair r homQgpTriple
    rw [← Category.assoc, hom_qsc_comp, ← Category.assoc, hom_qsc_comp]
    exact hom_qps_common k _ _
  have ht : t ≫ homQgpPair k i l = r := by
    unfold t homQgpPair r homQgpTriple
    rw [← Category.assoc, hom_qsc_comp, ← Category.assoc, hom_qsc_comp]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (congrArg (homQpiValue k F _) (hom_qgp_pull_res _ (hom_qgp_pair k i j)
      r (hom_qgp_triple k i j l) (homQscRes le_sup_left) rfl inf_le_left x)).trans
      (hom_qpi_restrict k F le_sup_left _)
  · exact (congrArg (homQpiValue k F _) (hom_qgp_pull_res _ (hom_qgp_pair k j l)
      r (hom_qgp_triple k i j l) b hb (le_inf (inf_le_left.trans inf_le_right) inf_le_right) x)).trans
      (hom_qpi_restrict k F (sup_le (le_sup_right.trans le_sup_left) le_sup_right) _)
  · exact (congrArg (homQpiValue k F _) (hom_qgp_pull_res _ (hom_qgp_pair k i l)
      r (hom_qgp_triple k i j l) t ht (le_inf (inf_le_left.trans inf_le_left) inf_le_right) x)).trans
      (hom_qpi_restrict k F (hom_qsc_third k i j l) _)

theorem hom_qop_f (i : I₄) :
    (homQopA k F i).val (homQopA k F i).f = (homQpgLocalF k F i : F) := by
  change homQpiValue k F (homQpgChart k i) (homQgpA k i (homQgpEquation k i)) = _
  rw [homQgpEquation, RingEquiv.apply_symm_apply, hom_qpi_eq_value]

theorem hom_qop_raw {W : (homQpsX k).Opens} {A : Subalgebra k (HomQpgLaurent k)}
    (e : HomQgpR W ≃+* HomQpiR A) (z : F) :
    (∃ x, homQpiValue k F A (e x) = z) ↔ z ∈ A.map (homQpgIncl k F) := by
  let E := e.trans (homQscSections k F A).commRingCatIsoToRingEquiv
  exact ⟨by rintro ⟨x,rfl⟩; exact (E x).property,fun h =>
    ⟨E.symm ⟨z,h⟩,congrArg Subtype.val (E.apply_symm_apply ⟨z,h⟩)⟩⟩

theorem hom_qop_chart (i : I₄) (z : F) :
    (∃ x, homQopLift (homQopA k F i) x = z) ↔ z ∈ (homQpgU4 k F).ring i i := by
  rw [hom_qop_image, hom_qop_f]
  change (∃ n : ℕ, ∃ x, homQpiValue k F (homQpgChart k i) (homQgpA k i x) =
    z * (homQpgLocalF k F i : F) ^ n) ↔
      ∃ n : ℕ, z * (homQpgLocalF k F i : F) ^ n ∈ (homQpgOverlap k i i).map (homQpgIncl k F)
  rw [hom_qpg_overlap_self]
  exact exists_congr fun n => hom_qop_raw k F (homQgpA k i) _

theorem hom_qop_pair (i j : I₄) (z : F) :
    (∃ x, homQopLift (homQopB k F i j) x = z) ↔ z ∈ (homQpgU4 k F).ring i j := by
  have hf : (homQopB k F i j).val (homQopB k F i j).f = (homQpgLocalF k F i : F) :=
    (hom_qop_left k F i j (homQgpEquation k i)).trans (hom_qop_f k F i)
  rw [hom_qop_image, hf]
  change _ ↔ ∃ n : ℕ, z * (homQpgLocalF k F i : F) ^ n ∈ (homQpgOverlap k i j).map (homQpgIncl k F)
  exact exists_congr fun n => hom_qop_raw k F (homQgpE k i j) _

def homQopEquiv (i : I₄) :
    HomQgpR (homQopU k ⊓ homQgpOpen k i) ≃+* ↥((homQpgU4 k F).ring i i) :=
  let f := homQopLift (homQopA k F i)
  let e : HomQgpR (homQopU k ⊓ homQgpOpen k i) →+* ↥((homQpgU4 k F).ring i i) :=
    { toFun := fun x => ⟨f x, (hom_qop_chart k F i _).mp ⟨x,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun x y => Subtype.ext (map_add f x y)
      map_mul' := fun x y => Subtype.ext (map_mul f x y) }
  RingEquiv.ofBijective e ⟨fun _ _ h => hom_qop_inj _ (congrArg Subtype.val h),
    fun z => (hom_qop_chart k F i _).mpr z.property |>.imp fun _ h => Subtype.ext h⟩
end Rings

/-! ## Actual transition units as a Čech cocycle -/

abbrev homQopCover (k : Type u) [Field k] (i : I₄) := homQopU k ⊓ homQgpOpen k i
abbrev homQopW (k : Type u) [Field k] (i j : I₄) :=
  homQopU k ⊓ (homQgpOpen k i ⊓ homQgpOpen k j)

section Cech
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

theorem hom_qop_i (i j : I₄) : homQopW k i j ≤ homQopCover k i :=
  inf_le_inf le_rfl inf_le_left
theorem hom_qop_j (i j : I₄) : homQopW k i j ≤ homQopCover k j :=
  inf_le_inf le_rfl inf_le_right

def homQopEntry (c : HomQgpCycle (homQopCover k)) (i j : I₄) : (HomQgpR (homQopW k i j))ˣ :=
  Units.mkOfMulEqOne (c.g i j _ (hom_qop_i k i j) (hom_qop_j k i j))
    (c.g j i _ (hom_qop_j k i j) (hom_qop_i k i j))
    ((c.mul i j i _ _ _ _).trans (c.self _ _ _))

/-- Evaluate the actual transition units in the common field. The three
maps to a triple intersection agree with restriction before evaluation. -/
def homQopZ (c : HomQgpCycle (homQopCover k)) : homQpgCocycles (homQpgU4 k F) := by
  refine ⟨fun i j => Units.map (homQopLift (homQopB k F i j)).toMonoidHom
    (homQopEntry k c i j), fun i j => ?_, fun i j l => ?_⟩
  · exact ⟨(hom_qop_pair k F i j _).mp ⟨(homQopEntry k c i j).val,rfl⟩,
      (hom_qop_pair k F i j _).mp ⟨(homQopEntry k c i j)⁻¹ |>.val,rfl⟩⟩
  · apply Units.ext
    change homQopLift (homQopB k F i j) (c.g i j _ (hom_qop_i k i j) (hom_qop_j k i j)) *
        homQopLift (homQopB k F j l) (c.g j l _ (hom_qop_i k j l) (hom_qop_j k j l)) =
      homQopLift (homQopB k F i l) (c.g i l _ (hom_qop_i k i l) (hom_qop_j k i l))
    obtain ⟨a,b,t⟩ := hom_qop_faces k F i j l
    rw [← hom_qop_nat _ _ inf_le_left a,
      ← hom_qop_nat _ _ (le_inf (inf_le_left.trans inf_le_right) inf_le_right) b,
      ← hom_qop_nat _ _ (le_inf (inf_le_left.trans inf_le_left) inf_le_right) t,
      ← map_mul, c.res, c.res, c.res, c.mul]

def homQopUnit (i : I₄) : (HomQgpR (homQopCover k i))ˣ →* Fˣ :=
  Units.map (homQopLift (homQopA k F i)).toMonoidHom

theorem hom_qop_unit (i : I₄) (u : Fˣ) :
    u ∈ homQpgUnits ((homQpgU4 k F).ring i i) ↔ ∃ a, homQopUnit k F i a = u := by
  let e := homQopEquiv k F i
  constructor
  · rintro ⟨hu, hu'⟩
    let v : ((homQpgU4 k F).ring i i)ˣ :=
      Units.mkOfMulEqOne ⟨u, hu⟩ ⟨_, hu'⟩ (Subtype.ext u.mul_inv)
    refine ⟨Units.map e.symm.toMonoidHom v, Units.ext ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply v)
  · rintro ⟨a, rfl⟩
    exact ⟨(e a).property, (e ((a⁻¹ : (HomQgpR (homQopCover k i))ˣ) : _)).property⟩

theorem hom_qop_global (g : homQpiGlue k) (i j : I₄) :
    homQopLift (homQopB k F i j) ((homQgpCycle k g).g i j (homQopW k i j)
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) =
        ((homQpiToCocycle k F g).1 i j : F) := by
  change homQopLift (homQopB k F i j) (homQgpRes inf_le_right
    ((homQgpE k i j).symm (g.1 i j))) = _
  rw [hom_qop_lift]
  change homQpiValue k F _ (homQgpE k i j ((homQgpE k i j).symm (g.1 i j))) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

end Cech

/-! ## Lifting a change of frame on the complement -/

section Gauge
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]

theorem hom_qop_step (g : homQpiGlue k) (c : HomQgpCycle (homQopCover k))
    (r : ∀ i, (HomQgpR (homQopCover k i))ˣ) (i j : I₄) :
    homQopUnit k F j (r j) / homQopUnit k F i (r i) =
      ((homQpiToCocycle k F g).1 i j)⁻¹ * (homQopZ k F c).1 i j ↔
    homQgpRes (hom_qop_i k i j) (r i) * c.g i j _ (hom_qop_i k i j) (hom_qop_j k i j) =
      (homQgpCycle k g).g i j (homQopW k i j) (inf_le_right.trans inf_le_left)
        (inf_le_right.trans inf_le_right) * homQgpRes (hom_qop_j k i j) (r j) := by
  rw [← (hom_qop_inj (homQopB k F i j)).eq_iff, map_mul, map_mul, hom_qop_global,
    hom_qop_nat _ _ inf_le_left (hom_qop_left k F i j),
    hom_qop_nat _ _ inf_le_right (hom_qop_right k F i j), hom_qpi_square]
  simp only [hom_qpi_apply, ← mul_assoc]
  exact ⟨fun e => by simpa only [mul_one] using e 1, fun e x => congrArg (· * x) e⟩

/-- A class lifts precisely when its transition units are related by honest
open-chart units to the restrictions of the proposed extension's transitions. -/
theorem hom_qop_gauge (g : homQpiGlue k) (c : HomQgpCycle (homQopCover k)) :
    homQpgRes k F (homQpiMap k F g) = homQpgClass _ (homQopZ k F c) ↔
      ∃ r, HomQorExtends k (homQopU k) c g r := by
  rw [homQpiMap, MonoidHom.comp_apply, hom_qpg_res_class, QuotientGroup.mk'_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf, hom_qpg_coboundaries_mem]
  constructor
  · rintro ⟨h,hh,he⟩
    choose r hr using fun i => (hom_qop_unit k F i _).mp (hh i)
    refine ⟨r,fun i j W hi hj => ?_⟩
    have e := (hom_qop_step k F g c r i j).mp (by
      rw [hr, hr]; exact congrFun (congrFun he i) j)
    have t := congrArg (homQgpRes (show W ≤ homQopW k i j from le_inf
      (hi.trans inf_le_left) (le_inf (hi.trans inf_le_right) (hj.trans inf_le_right)))) e
    simp only [map_mul, hom_qgp_trans, HomQgpCycle.res] at t
    exact t
  · rintro ⟨r,hr⟩
    refine ⟨fun i => homQopUnit k F i (r i),fun i =>
      (hom_qop_unit k F i _).mpr ⟨r i,rfl⟩,?_⟩
    funext i j
    exact (hom_qop_step k F g c r i j).mpr (hr i j _ (hom_qop_i k i j) (hom_qop_j k i j))

def homQopSmall (h : homQpiGlue k) : HomQgpCycle (homQopCover k) where
  g i j W hi hj := (homQgpCycle k h).g i j W (hi.trans inf_le_right) (hj.trans inf_le_right)
  res _ _ _ _ _ _ _ := (homQgpCycle k h).res _ _ _ _ _ _ _
  self _ _ _ := (homQgpCycle k h).self _ _ _
  mul _ _ _ _ _ _ _ := (homQgpCycle k h).mul _ _ _ _ _ _ _

theorem hom_qop_small (h : homQpiGlue k) :
    homQopZ k F (homQopSmall k h) =
      Subgroup.inclusion hom_qpg_cocycles_le (homQpiToCocycle k F h) :=
  Subtype.ext (funext fun i => funext fun j => Units.ext (hom_qop_global k F h i j))

theorem hom_qop_equal (g h : homQpiGlue k) :
    homQpgRes k F (homQpiMap k F g) = homQpgRes k F (homQpiMap k F h) ↔
      ∃ r, HomQorGauge k (homQopU k) g h r := by
  have he := hom_qop_gauge k F g (homQopSmall k h)
  rw [hom_qop_small] at he
  refine he.trans (exists_congr fun r => ?_)
  exact ⟨fun e i j W t hi hj => e i j W (le_inf t hi) (le_inf t hj),
    fun e i j W hi hj => e i j W (hi.trans inf_le_left) (hi.trans inf_le_right)
      (hj.trans inf_le_right)⟩
end Gauge

/-! ## From the two restriction calculations to the intrinsic group -/

/-- The two inputs to the quotient construction are separated from
the group law, which must still represent sheaf tensor product. -/
structure HomQoqExact (k : Type u) [Field k] : Prop where
  eq : ∀ x y, homQorPic k (homQopU k) x = homQorPic k (homQopU k) y ↔
    homQpgChar (homQatDegree k x) = homQpgChar (homQatDegree k y)
  onto : Function.Surjective (homQorPic k (homQopU k))

open Multiplicative

section OpenQuotient
attribute [local instance] homQatGroup
variable (k : Type u) [Field k] (h : HomQoqExact k)

def homQoqValue (y : HomQorPic (homQopU k)) : Multiplicative ℤ :=
  homQpgChar (homQatDegree k (h.onto y).choose)

theorem hom_qoq_value (x : HomQgpIntrinsic k) :
    homQoqValue k h (homQorPic k (homQopU k) x) = homQpgChar (homQatDegree k x) :=
  (h.eq _ x).mp (h.onto _).choose_spec

def homQoqEquiv : HomQorPic (homQopU k) ≃ Multiplicative ℤ where
  toFun := homQoqValue k h
  invFun z := homQorPic k (homQopU k) ((homQatDegree k).symm (ofAdd (0,z.toAdd)))
  left_inv y := by
    obtain ⟨x,rfl⟩ := h.onto y
    apply (h.eq _ _).mpr
    rw [hom_qoq_value, MulEquiv.apply_symm_apply, hom_qpg_char_apply, sub_zero, ofAdd_toAdd]
  right_inv z := by
    rw [hom_qoq_value, MulEquiv.apply_symm_apply, hom_qpg_char_apply, sub_zero, ofAdd_toAdd]

def homQoqGroup : CommGroup (HomQorPic (homQopU k)) := (homQoqEquiv k h).commGroup

def homQoqDegree : letI := homQoqGroup k h
    HomQorPic (homQopU k) ≃* Multiplicative ℤ :=
  (homQoqEquiv k h).mulEquiv

theorem hom_qoq_degree (x : HomQgpIntrinsic k) :
    homQoqDegree k h (homQorPic k (homQopU k) x) = homQpgChar (homQatDegree k x) :=
  hom_qoq_value k h x

def homQoqRes : letI := homQatGroup k
    letI := homQoqGroup k h
    HomQgpIntrinsic k →* HomQorPic (homQopU k) := by
  letI := homQatGroup k
  letI := homQoqGroup k h
  refine ⟨⟨homQorPic k (homQopU k),?_⟩,?_⟩
  · apply (homQoqDegree k h).injective
    rw [hom_qoq_degree, map_one, map_one, map_one]
  · intro x y
    apply (homQoqDegree k h).injective
    rw [hom_qoq_degree, map_mul, map_mul, map_mul, hom_qoq_degree, hom_qoq_degree]

theorem hom_qoq_res (x : HomQgpIntrinsic k) :
    homQoqDegree k h (homQoqRes k h x) = homQpgChar (homQatDegree k x) :=
  hom_qoq_degree k h x

theorem hom_qoq_diagonal :
    letI := homQoqGroup k h
    let F := FractionRing (HomQpgLaurent k)
    homQoqRes k h (homQatBundle k (homQpiDiagonal k F)) = 1 := by
  letI := homQoqGroup k h
  apply (homQoqDegree k h).injective
  rw [hom_qoq_res, (hom_qat_degrees k).1, hom_qpg_char_apply, sub_self, ofAdd_zero, map_one]

theorem hom_qoq_row :
    let F := FractionRing (HomQpgLaurent k)
    homQoqDegree k h (homQoqRes k h (homQatBundle k (homQpiLine k F))) = ofAdd (1 : ℤ) := by
  dsimp only
  rw [hom_qoq_res, (hom_qat_degrees k).2, hom_qpg_char_apply]
  norm_num

/-- The restriction kernel consists exactly of integer powers of the diagonal. -/
theorem hom_qoq_kernel (x : HomQgpIntrinsic k) :
    letI := homQatGroup k
    letI := homQoqGroup k h
    let F := FractionRing (HomQpgLaurent k)
    homQoqRes k h x = 1 ↔ ∃ m : ℤ, x = homQatBundle k (homQpiDiagonal k F) ^ m := by
  letI := homQatGroup k
  letI := homQoqGroup k h
  constructor
  · intro hx
    obtain ⟨m,hm,_⟩ := hom_qat_basis k x
    rw [hm, map_mul, map_zpow, map_zpow, hom_qoq_diagonal, one_zpow, one_mul] at hx
    have he := congrArg (homQoqDegree k h) hx
    rw [map_zpow, hom_qoq_row, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, map_one,
      ofAdd_eq_one] at he
    exact ⟨m.1,hm.trans (by rw [he, zpow_zero, mul_one])⟩
  · rintro ⟨m,rfl⟩
    rw [map_zpow, hom_qoq_diagonal, one_zpow]

theorem hom_qoq_basis (y : HomQorPic (homQopU k)) :
    letI := homQoqGroup k h
    let F := FractionRing (HomQpgLaurent k)
    ∃! m : ℤ, y = homQoqRes k h (homQatBundle k (homQpiLine k F)) ^ m := by
  letI := homQoqGroup k h
  refine ⟨(homQoqDegree k h y).toAdd,(homQoqDegree k h).injective ?_,?_⟩
  · rw [map_zpow, hom_qoq_row, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one, ofAdd_toAdd]
  · intro n hn
    rw [hn,map_zpow,hom_qoq_row,← ofAdd_zsmul,zsmul_eq_mul,Int.cast_id,mul_one,toAdd_ofAdd]

theorem hom_qoq_kernel_group :
    letI := homQatGroup k
    letI := homQoqGroup k h
    let F := FractionRing (HomQpgLaurent k)
    (homQoqRes k h).ker = Subgroup.zpowers (homQatBundle k (homQpiDiagonal k F)) := by
  letI := homQatGroup k
  letI := homQoqGroup k h
  ext x
  rw [MonoidHom.mem_ker,Subgroup.mem_zpowers_iff]
  exact (hom_qoq_kernel k h x).trans (exists_congr fun _ => eq_comm)

def homQoqQuotient :
    letI := homQatGroup k
    letI := homQoqGroup k h
    let F := FractionRing (HomQpgLaurent k)
    (HomQgpIntrinsic k ⧸ Subgroup.zpowers (homQatBundle k (homQpiDiagonal k F))) ≃*
      HomQorPic (homQopU k) := by
  letI := homQatGroup k
  letI := homQoqGroup k h
  exact (QuotientGroup.quotientMulEquivOfEq (hom_qoq_kernel_group k h).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (homQoqRes k h) h.onto)

/-- In the bidegree basis the quotient map sends (a,b) to b-a. -/
theorem hom_qoq_char_ker :
    homQpgChar.ker = Subgroup.zpowers (ofAdd ((1,1) : ℤ × ℤ)) := by
  ext z
  obtain ⟨⟨a,b⟩,rfl⟩ := ofAdd.surjective z
  rw [MonoidHom.mem_ker,hom_qpg_char_apply,ofAdd_eq_one,sub_eq_zero,Subgroup.mem_zpowers_iff]
  constructor
  · intro h
    change b = a at h
    subst b
    refine ⟨a,?_⟩
    rw [← ofAdd_zsmul,Prod.smul_mk,zsmul_eq_mul,Int.cast_id,mul_one]
  · rintro ⟨n,hn⟩
    rw [← ofAdd_zsmul] at hn
    have e := ofAdd.injective hn
    simp only [Prod.smul_mk,zsmul_eq_mul,Int.cast_id,mul_one,Prod.mk.injEq] at e
    exact e.2.symm.trans e.1

def homQoqDiagonalQuotient :
    (Multiplicative (ℤ × ℤ) ⧸ Subgroup.zpowers (ofAdd ((1,1) : ℤ × ℤ))) ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq hom_qoq_char_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective homQpgChar (fun z =>
      ⟨ofAdd (0,z.toAdd),by rw [hom_qpg_char_apply,sub_zero,ofAdd_toAdd]⟩))

end OpenQuotient

section TensorClass
variable (k : Type u) [Field k] (h : HomQoqExact k)
    {A B C : (homQopU k).toScheme.Modules}

def homQoqClass (ha : HomQgpRankOne A) : HomQorPic (homQopU k) :=
  Quotient.mk _ ⟨A,ha⟩

include h in
theorem hom_qoq_present (ha : HomQgpRankOne A) :
    ∃ M : (homQpsX k).Modules, Nonempty (HomQgpFrame (homQgpOpen k) M) ∧
      Nonempty (A ≅ homQorRestrict (homQopU k) M) := by
  obtain ⟨x,hx⟩ := h.onto (homQoqClass k ha)
  obtain ⟨⟨M,hm⟩,rfl⟩ := Quotient.exists_rep x
  refine ⟨M,(hom_qap_rank k M).mp hm,?_⟩
  exact Quotient.exact hx.symm

theorem hom_qoq_product (ha : HomQgpRankOne A) (hb : HomQgpRankOne B)
    {M N : (homQpsX k).Modules} (a : HomQgpFrame (homQgpOpen k) M)
    (b : HomQgpFrame (homQgpOpen k) N)
    (e : A ≅ homQorRestrict (homQopU k) M) (f : B ≅ homQorRestrict (homQopU k) N) :
    letI := homQoqGroup k h
    homQoqClass k (hom_qor_rank (homQopU k) (hom_qat_line_rank k a b)) =
      homQoqClass k ha * homQoqClass k hb := by
  letI := homQatGroup k
  letI := homQoqGroup k h
  let hm := hom_qgp_rank (hom_qgp_cover k) a
  let hn := hom_qgp_rank (hom_qgp_cover k) b
  have he : homQoqClass k ha = homQoqRes k h (homQatClass k hm) :=
    Quotient.sound (show Nonempty (A ≅ homQorRestrict (homQopU k) M) from ⟨e⟩)
  have hf : homQoqClass k hb = homQoqRes k h (homQatClass k hn) :=
    Quotient.sound (show Nonempty (B ≅ homQorRestrict (homQopU k) N) from ⟨f⟩)
  obtain ⟨_,hp⟩ := hom_qat_mul k hm hn _ (hom_qat_tensor k a b)
  rw [he,hf,← map_mul,← hp]
  rfl

theorem hom_qoq_exists (ha : HomQgpRankOne A) (hb : HomQgpRankOne B) :
    letI := homQoqGroup k h
    ∃ (P : (homQopU k).toScheme.Modules) (hp : HomQgpRankOne P) (p : HomQatPair A B P),
      HomQatTensor p ∧ homQoqClass k hp = homQoqClass k ha * homQoqClass k hb := by
  obtain ⟨M,⟨a⟩,⟨e⟩⟩ := hom_qoq_present k h ha
  obtain ⟨N,⟨b⟩,⟨f⟩⟩ := hom_qoq_present k h hb
  exact ⟨_,_,_,hom_qor_transport k (homQopU k) a b e f,hom_qoq_product k h ha hb a b e f⟩

theorem hom_qoq_mul (ha : HomQgpRankOne A) (hb : HomQgpRankOne B)
    (p : HomQatPair A B C) (hp : HomQatTensor p) :
    letI := homQoqGroup k h
    ∃ hc : HomQgpRankOne C, homQoqClass k hc = homQoqClass k ha * homQoqClass k hb := by
  obtain ⟨M,⟨a⟩,⟨e⟩⟩ := hom_qoq_present k h ha
  obtain ⟨N,⟨b⟩,⟨f⟩⟩ := hom_qoq_present k h hb
  obtain ⟨l⟩ := hom_qor_unique k (homQopU k) a b e f hp
  let c := homQorFrame (homQopU k) (homQgpLocal (homQgpCycle k (homQgpData k a * homQgpData k b)))
  have hc := hom_qat_rank_iso ((homQopU k).ι.preimage_iSup_eq_top (hom_qgp_cover k)) c l.symm
  refine ⟨hc,?_⟩
  rw [← hom_qoq_product k h ha hb a b e f]
  exact Quotient.sound (show Nonempty (C ≅ homQorRestrict (homQopU k) (homQatLine k a b)) from ⟨l⟩)

end TensorClass

/-! ## Exact restriction sequence and the row generator -/

section Exact
attribute [local instance] homQatGroup
variable (k : Type u) [Field k]

theorem hom_qon_complement : AlgebraicGeometry.IsIntegral (homQopU k).toScheme := by
  apply hom_qon_open k (0,0)
  rw [← hom_qop_eq, ← hom_qop_basic]
  exact inf_le_left

theorem hom_qop_degree {M : (homQpsX k).Modules} (hm : HomQgpRankOne M)
    (a : HomQgpFrame (homQgpOpen k) M) :
    let F := FractionRing (HomQpgLaurent k)
    homQatDegree k (homQatClass k hm) =
      homQpgBidegree k F (homQpiMap k F (homQgpData k a)) := by
  rw [homQatDegree, MulEquiv.trans_apply, hom_qat_class k hm a, homQgpDegree,
    MulEquiv.trans_apply, hom_qgp_bundle]
  rfl

/-- Every intrinsic invertible sheaf on the open extends. Lift its cocycle and
lift the change of frame, then glue the resulting local isomorphisms. -/
theorem hom_qop_surjective : Function.Surjective (homQorPic k (homQopU k)) := by
  let F := FractionRing (HomQpgLaurent k)
  intro y
  obtain ⟨⟨M,hm⟩,rfl⟩ := Quotient.exists_rep y
  obtain ⟨a⟩ := hom_qof_frames (hom_qop_affine k) (homQopEquiv k F) M hm
  let c := homQorData k (homQopU k) a
  obtain ⟨x,hx⟩ := hom_qpg_res_surjective k F (homQpgClass _ (homQopZ k F c))
  obtain ⟨g,rfl⟩ := hom_qpi_onto k F x
  obtain ⟨r,hr⟩ := (hom_qop_gauge k F g c).mp hx
  refine ⟨homQatBundle k g, Eq.symm (Quotient.sound ?_)⟩
  exact hom_qor_lift k (homQopU k) a g r hr

theorem hom_qop_exact : HomQoqExact k := by
  let F := FractionRing (HomQpgLaurent k)
  refine ⟨fun x y => ?_,hom_qop_surjective k⟩
  obtain ⟨⟨M,hm⟩,rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨N,hn⟩,rfl⟩ := Quotient.exists_rep y
  obtain ⟨a⟩ := (hom_qap_rank k M).mp hm
  obtain ⟨b⟩ := (hom_qap_rank k N).mp hn
  obtain ⟨e,he⟩ := hom_qpg_open_equiv k F
  rw [hom_qor_pic_iff, ← hom_qor_equiv k (homQopU k) a b, ← hom_qop_equal k F,
    ← e.injective.eq_iff, he, he]
  change _ ↔ homQpgChar (homQatDegree k (homQatClass k hm)) =
    homQpgChar (homQatDegree k (homQatClass k hn))
  rw [hom_qop_degree k hm a, hom_qop_degree k hn b]
  exact eq_comm

/-- The group law represents tensor product by hom_qoq_exists and hom_qoq_mul
with hom_qop_exact. -/
def homQopGroup : CommGroup (HomQorPic (homQopU k)) := homQoqGroup k (hom_qop_exact k)

attribute [local instance] homQopGroup

def homQopRestriction : HomQgpIntrinsic k →* HomQorPic (homQopU k) :=
  homQoqRes k (hom_qop_exact k)

def homQopDegree : HomQorPic (homQopU k) ≃* Multiplicative ℤ :=
  homQoqDegree k (hom_qop_exact k)

theorem hom_qop_restrict (x : HomQgpIntrinsic k) :
    homQopDegree k (homQopRestriction k x) =
      ofAdd ((homQatDegree k x).toAdd.2 - (homQatDegree k x).toAdd.1) :=
  hom_qoq_res k (hom_qop_exact k) x

theorem hom_qop_kernel :
    (homQopRestriction k).ker = Subgroup.zpowers (homQodDiagonal k) := by
  rw [hom_qod_class k (FractionRing (HomQpgLaurent k))]
  exact hom_qoq_kernel_group k (hom_qop_exact k)

def homQopQuotient : (HomQgpIntrinsic k ⧸ Subgroup.zpowers (homQodDiagonal k)) ≃*
    HomQorPic (homQopU k) :=
  (QuotientGroup.quotientMulEquivOfEq (hom_qop_kernel k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (homQopRestriction k) (hom_qop_surjective k))

def homQopRow : HomQgpIntrinsic k :=
  homQatBundle k (homQpiLine k (FractionRing (HomQpgLaurent k)))

theorem hom_qop_row :
    homQatDegree k (homQopRow k) = ofAdd (-1,0) ∧
      homQopDegree k (homQopRestriction k (homQopRow k)) = ofAdd 1 :=
  ⟨(hom_qat_degrees k).2, hom_qoq_row k (hom_qop_exact k)⟩

theorem hom_qop_basis (y : HomQorPic (homQopU k)) :
    ∃! m : ℤ, y = homQopRestriction k (homQopRow k) ^ m :=
  hom_qoq_basis k (hom_qop_exact k) y

/-- The left map from the free boundary lattice is injective. -/
theorem hom_qop_boundary :
    Function.Injective (fun m : ℤ => homQodDiagonal k ^ m) := by
  intro m n e
  have t := congrArg (homQatDegree k) e
  rw [map_zpow, map_zpow, hom_qod_degree, ← ofAdd_zsmul, ← ofAdd_zsmul] at t
  simpa only [Prod.smul_mk, zsmul_eq_mul, Int.cast_id, mul_one] using
    congrArg Prod.fst (ofAdd.injective t)

/-- Agreement with the exponent on the corresponding twist at the torus base point. -/
theorem hom_qop_character {K : Type*} [Field K] (x : HomQgpIntrinsic k) (t : Kˣ)
    (φ : HomQpgTwist (homQatDegree k x).toAdd.1 (homQatDegree k x).toAdd.2 K)
    (hφ : homQpgBasePoint φ = (homOhcBase K).pt) :
    homQpgAct (homQohTorus K t) φ =
      homQpgScale (t ^ (homQopDegree k (homQopRestriction k x)).toAdd) φ := by
  rw [hom_qop_restrict, toAdd_ofAdd]
  exact hom_qpg_fiber_character t φ hφ

end Exact

end
end Manin
